"""G03 checks for the GENERAL schedule family B[Sigma] (SPEC sections 6-11): interleaved first commitment,
blinded aggregate, recursive code-switching terminal (column-fold sumchecks, unpadded intermediate
commitments, terminal vector in the clear).  B0 is the instance Sigma = (S=1, m0=1).

Stdlib only, deterministic.  Run:  python3 -I evidence/G03/checks/g03_rcs_check.py
Reuses the field / novel-basis / R1CS / exact-law code of g03_spec_check.py (same directory, own code).

  R0  regression: Sigma=(S=1,m0=1) reproduces the B0 class's proof strings and decisions bit for bit
  R1  completeness for several schedules (incl. zero challenges, repeated positions)
  R2  read-count and proof-length formulas (SPEC section 12) for several schedules
  R3  exact law of the complete view for a recursive schedule: real(w1) = real(w2) = simulator
  R4  controls: the recursion adds no read budget on O_s (s>=1) [equal]; reading W1 outside Q0 [differ]
  R5  fold-round inclusion (GF(16), interleaved RS, unique decoding): [!C_{j-1} & C_j] subset MCA u root;
      and dec(O) = v  =>  dec(fold_theta O) = fold_theta(v) for every theta
  R6  switch round (zeta-batched code switch), exhaustive over (Q, zeta): [!D_{s,mu} & D_{s+1,0}] subset
      {all t consistency claims hold} u {zeta-root}, and Pr <= (1-delta)^t + 1/|F|
  R7  SPEC 12.4 tensor shortcut (exact E-pow2 schedule): the verifier's factored kernel representation
      (dense sigma part + list of (point, scalar) terms, each fold multiplying the scalar by
      prod_h((1+theta_{mu-h}) + theta_{mu-h} What_{a+h}(x))) equals the dense kernel at every stage and at the
      terminal, and the terminal decision computed from the factored kernel equals the dense decision
"""
import itertools
import os
import random
import sys
from collections import Counter
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from g03_spec_check import (GF, NovelBasis, Code, Protocol, make_instance, eqf, law, rank)  # noqa: E402

RESULTS = []


def record(name, ok, detail=""):
    RESULTS.append((name, ok))
    print(("  [PASS] " if ok else "  [FAIL] ") + name + ((" -- " + detail) if detail else ""))
    sys.stdout.flush()


def fold_cols(F, cols, th):
    """top-bit-first column fold (rust convention): new[i] = cols[i] + th*(cols[i] + cols[i+m/2])."""
    h = len(cols) // 2
    return [[a ^ F.mul(th, a ^ b) for a, b in zip(cols[i], cols[i + h])] for i in range(h)]


def fold_row(F, row, ths):
    for th in ths:
        h = len(row) // 2
        row = [row[i] ^ F.mul(th, row[i] ^ row[i + h]) for i in range(h)]
    return row[0]


class Stage:
    def __init__(self, mu, code):
        self.mu, self.m, self.code = mu, 1 << mu, code


class RCS(Protocol):
    """Front end identical to the B0 class (rounds 1..l+5); W1/G1 interleaved with m0 columns;
    terminal = schedule of S stages."""

    def __init__(self, F, inst, code0, mu0, code2, stages, t, t2):
        # code0: column code of W1 (kappa0 pads per column); stages: list of Stage for s>=1 (unpadded)
        self.F, self.inst = F, inst
        self.lm = inst.lm
        self.q = inst.q
        self.nmsg1 = inst.q + 3 * self.lm + 1
        self.c0, self.mu0, self.m0 = code0, mu0, 1 << mu0
        self.L0 = code0.K - code0.kappa
        assert self.m0 * self.L0 >= self.nmsg1
        self.c2 = code2
        assert code2.K == code2.kappa + 4
        self.stages = [Stage(mu0, code0)] + stages
        self.S = len(self.stages)
        for s in range(self.S - 1):
            assert self.stages[s].code.K <= self.stages[s + 1].m * self.stages[s + 1].code.K, "reshape fits"
        self.NS = self.stages[-1].code.K
        self.t, self.t2 = t, t2  # t: list per stage
        self.n0, self.n2, self.K0, self.K2 = code0.n, code2.n, code0.K, code2.K
        self.c1 = code0  # for Protocol.sigmas msg_index use with m0 = 1 only (overridden below)
        self.K1 = code0.K
        self.n1 = code0.n
        # round layout after gamma
        self.post = []  # list of ("sc", s, j) or ("sw", s)
        for s, st in enumerate(self.stages):
            for j in range(1, st.mu + 1):
                self.post.append(("sc", s, j))
            self.post.append(("sw", s))
        self.k = self.lm + 5 + len(self.post)

    # ---------- layout ----------
    def r_post(self, idx):
        return self.lm + 6 + idx

    def lens(self):
        L = {1: self.n0 * self.m0, 2: 1}
        for j in range(1, self.lm + 1):
            L[self.r_sc(j)] = 3
        L[self.r_W2] = self.n2
        L[self.r_TU] = 2
        L[self.r_G] = self.n0 * self.m0 + self.n2 + 1
        for idx, kind in enumerate(self.post):
            r = self.r_post(idx)
            if kind[0] == "sc":
                L[r] = 2 + (self.K2 if idx == 0 else 0)
            else:
                s = kind[1]
                body = self.NS if s == self.S - 1 else self.stages[s + 1].m * self.stages[s + 1].code.n
                L[r] = body + (self.K2 if idx == 0 else 0)
        return L

    def unpack(self, rho):
        lm = self.lm
        ch = dict(tau=rho[0], eps=rho[1], alpha=[rho[1 + j] for j in range(1, lm + 1)],
                  lam=rho[lm + 2], eta=rho[lm + 3], gam=rho[lm + 4], theta={}, Q={}, zeta={}, S2=None)
        for idx, kind in enumerate(self.post):
            c = rho[lm + 5 + idx]
            if kind[0] == "sc":
                ch["theta"].setdefault(kind[1], []).append(c)
            else:
                s = kind[1]
                ch["Q"][s] = c[0]
                ch["zeta"][s] = c[1]
                if s == self.S - 1:  # W2 spot checks are sampled with the TERMINAL query challenge
                    ch["S2"] = c[2]
        return ch

    # ---------- W1 interleaved coefficient matrix and sigma1 matrix ----------
    def f1_matrix(self, w, mk, p1):
        msg = self.msg1(w, mk) + [0] * (self.m0 * self.L0 - self.nmsg1)
        return [list(p1[c]) + msg[c * self.L0:(c + 1) * self.L0] for c in range(self.m0)]

    def enc_inter(self, code, cols):
        encs = [code.enc(col) for col in cols]
        out = []
        for s in range(code.n):
            out += [e[s] for e in encs]
        return out  # row-major: cell s*m + c

    def sigma1_matrix(self, s1flat):
        k = self.c0.kappa
        mat = [[0] * self.K0 for _ in range(self.m0)]
        for c in range(self.m0):
            for i in range(self.L0):
                idx = c * self.L0 + i
                if idx < self.nmsg1:
                    mat[c][k + i] = s1flat[idx]
        return mat

    def sig(self, v, ch, T, U, R):
        """sigma1 as m0 x K0 matrix, sigma2, mu (flat sigma1 built with a 1-column view of the message)."""
        save = self.c1
        flat = Code.__new__(Code)
        flat.kappa, flat.K, flat.layout = 0, self.nmsg1, "pad_first"
        self.c1, self.K1 = flat, self.nmsg1
        s1, s2, mu = Protocol.sigmas(self, v, ch, T, U, R)
        self.c1, self.K1 = save, self.K0
        return self.sigma1_matrix(s1), s2, mu

    # ---------- honest terminal prover (deterministic given u1, u2, kernel data, challenges) ----------
    def terminal_messages(self, u1, u2, k0mat, c0val, ch_prefix_post):
        """Yields the list of post-gamma messages given the challenges available so far."""
        F = self.F
        msgs = []
        u, k = [list(c) for c in u1], [list(c) for c in k0mat]
        ths = []
        for idx, kind in enumerate(self.post):
            if kind[0] == "sc":
                h = len(u) // 2
                c0 = sum_xor(F.dot(u[i], k[i]) for i in range(h))
                c2 = sum_xor(F.dot([a ^ b for a, b in zip(u[i], u[i + h])], [a ^ b for a, b in zip(k[i], k[i + h])])
                             for i in range(h))
                m = [c0, c2] + (list(u2) if idx == 0 else [])
                msgs.append(m)
                if idx >= len(ch_prefix_post):
                    return msgs
                th = ch_prefix_post[idx]
                u, k = fold_cols(F, u, th), fold_cols(F, k, th)
                ths.append(th)
            else:
                s = kind[1]
                v, kp = u[0], k[0]
                if s == self.S - 1:
                    m = list(v) + (list(u2) if idx == 0 else [])
                    msgs.append(m)
                    return msgs
                nxt = self.stages[s + 1]
                Ks = nxt.code.K
                vz = list(v) + [0] * (nxt.m * Ks - len(v))  # zero-padded reshape (honest tail = 0)
                cols = [vz[c * Ks:(c + 1) * Ks] for c in range(nxt.m)]
                m = self.enc_inter(nxt.code, cols) + (list(u2) if idx == 0 else [])
                msgs.append(m)
                if idx >= len(ch_prefix_post):
                    return msgs
                Q, zeta = ch_prefix_post[idx][0], ch_prefix_post[idx][1]
                code = self.stages[s].code
                kh = list(kp)
                for x, z in zip(Q, zeta):
                    kh = [a ^ F.mul(z, b) for a, b in zip(kh, code.G[x])]
                u = cols
                kh = kh + [0] * (nxt.m * Ks - len(kh))
                k = [kh[c * Ks:(c + 1) * Ks] for c in range(nxt.m)]
                ths = []
        return msgs

    # ---------- causal honest prover ----------
    def prover_round(self, v, w, coins, i, prefix):
        F, lm = self.F, self.lm
        assert len(prefix) == i - 1
        mk = coins["mask"]
        if i == 1:
            return self.enc_inter(self.c0, self.f1_matrix(w, mk, coins["p1"]))
        if i <= self.r_TU:
            return Protocol.prover_round(self, v, w, coins, i, prefix)
        tau, eps = prefix[0], prefix[1]
        alpha = [prefix[1 + jj] for jj in range(1, lm + 1)]
        (ap, aw), (bp, bw), _ = self.abc(v, w, alpha)
        a, b = ap ^ aw, bp ^ bw
        r1, r2 = coins["r1"], coins["r2"]
        aux = [r1, r2, F.mul(r1, r2), F.mul(r1, b) ^ F.mul(r2, a)]
        f2 = self.c2.coeffs(coins["p2"], aux)
        lam, eta = prefix[lm + 2], prefix[lm + 3]
        T, U = r1 ^ F.mul(lam, a), r2 ^ F.mul(lam, b)
        rows = tuple(self.inst.rowvec(M, v, w) for M in (self.inst.A, self.inst.B, self.inst.C))
        R = self.Q_eval(v, w, mk, tau, eps, alpha, rows)
        ch = dict(tau=tau, eps=eps, alpha=alpha, lam=lam, eta=eta)
        s1, s2, mu = self.sig(v, ch, T, U, R)
        g1, g2 = coins["g1"], coins["g2"]
        if i == self.r_G:
            mup = sum_xor(F.dot(g1[c], s1[c]) for c in range(self.m0)) ^ F.dot(g2, s2)
            return self.enc_inter(self.c0, g1) + self.c2.enc(g2) + [mup]
        gam = prefix[lm + 4]
        f1 = self.f1_matrix(w, mk, coins["p1"])
        u1 = [[gg ^ F.mul(gam, ff) for gg, ff in zip(g1[c], f1[c])] for c in range(self.m0)]
        u2 = [gg ^ F.mul(gam, ff) for gg, ff in zip(g2, f2)]
        post_ch = prefix[lm + 5:]
        msgs = self.terminal_messages(u1, u2, s1, None, post_ch)
        return msgs[i - (lm + 6)]

    def rand_coins(self, rng):
        F = self.F
        R = lambda: rng.randrange(F.q)
        m = [[R(), R(), R()] for _ in range(self.lm)]
        return dict(mask=(m, R()), p1=[[R() for _ in range(self.c0.kappa)] for _ in range(self.m0)],
                    r1=R(), r2=R(), p2=[R() for _ in range(self.c2.kappa)],
                    g1=[[R() for _ in range(self.K0)] for _ in range(self.m0)], g2=[R() for _ in range(self.K2)])

    def rand_rho(self, rng, pattern="random"):
        F, lm = self.F, self.lm
        R = lambda: rng.randrange(F.q)
        z = pattern == "zero"
        rho = [[0 if z else R() for _ in range(lm)], 0 if z else R()] + [0 if z else R() for _ in range(lm)]
        rho += [0 if z else R() for _ in range(3)]
        for kind in self.post:
            if kind[0] == "sc":
                rho.append(0 if z else R())
            else:
                s = kind[1]
                n = self.stages[s].code.n
                Q = tuple((0 if z else rng.randrange(n)) for _ in range(self.t[s]))
                if pattern == "repeat":
                    Q = (Q[0],) * len(Q)
                zeta = tuple((0 if z else R()) for _ in range(self.t[s])) if s < self.S - 1 else ()
                S2 = tuple((0 if z else rng.randrange(self.n2)) for _ in range(self.t2)) if s == self.S - 1 else None
                rho.append((Q, zeta, S2))
        return rho

    # ---------- verifier ----------
    def post_round(self, idx):
        return self.r_post(idx)

    def reads(self, rho, extra=()):
        ch = self.unpack(rho)
        lm = self.lm
        Rl = [(2, 0)]
        for j in range(1, lm + 1):
            Rl += [(self.r_sc(j), t) for t in range(3)]
        Rl += [(self.r_TU, 0), (self.r_TU, 1), (self.r_G, self.n0 * self.m0 + self.n2)]
        first = self.r_post(0)
        off_u2 = 2 if self.post[0][0] == "sc" else (self.NS if self.S == 1 else self.stages[1].m * self.stages[1].code.n)
        Rl += [(first, off_u2 + i) for i in range(self.K2)]
        for idx, kind in enumerate(self.post):
            r = self.r_post(idx)
            if kind[0] == "sc":
                Rl += [(r, 0), (r, 1)]
            elif kind[1] == self.S - 1:
                Rl += [(r, i) for i in range(self.NS)]
        # oracle rows
        for s in range(self.S):
            m = self.stages[s].m
            for x in ch["Q"][s]:
                if s == 0:
                    Rl += [(1, x * m + c) for c in range(m)]
                    Rl += [(self.r_G, x * m + c) for c in range(m)]
                else:
                    rs = self.switch_round(s - 1)
                    Rl += [(rs, x * m + c) for c in range(m)]
        for x in ch["S2"]:
            Rl += [(self.r_W2, x), (self.r_G, self.n0 * self.m0 + x)]
        Rl += list(extra)
        out, seen = [], set()
        for c in Rl:
            if c not in seen:
                seen.add(c)
                out.append(c)
        return out

    def switch_round(self, s):
        return self.r_post(self.post.index(("sw", s)))

    def decide(self, v, rho, ans):
        F = self.F
        ch = self.unpack(rho)
        R = self.reconstruct(ch, ans)
        T, U = ans[(self.r_TU, 0)], ans[(self.r_TU, 1)]
        s1, s2, mu = self.sig(v, ch, T, U, R)
        mup = ans[(self.r_G, self.n0 * self.m0 + self.n2)]
        gam = ch["gam"]
        first = self.r_post(0)
        off_u2 = 2 if self.post[0][0] == "sc" else (self.NS if self.S == 1 else self.stages[1].m * self.stages[1].code.n)
        u2 = [ans[(first, off_u2 + i)] for i in range(self.K2)]
        run = mup ^ F.mul(gam, mu) ^ F.dot(u2, s2)  # c_0 (char 2)
        k = [list(c) for c in s1]
        ok = True
        ths = []
        for idx, kind in enumerate(self.post):
            r = self.r_post(idx)
            if kind[0] == "sc":
                c0, c2 = ans[(r, 0)], ans[(r, 1)]
                c1 = run ^ c2
                th = ch["theta"][kind[1]][kind[2] - 1]
                run = c0 ^ F.mul(c1, th) ^ F.mul(c2, F.mul(th, th))
                k = fold_cols(F, k, th)
                ths.append(th)
                continue
            s = kind[1]
            st = self.stages[s]
            kp = k[0]
            m = st.m
            zs = []
            for x in ch["Q"][s]:
                if s == 0:
                    row = [ans[(1, x * m + c)] for c in range(m)]
                    grow = [ans[(self.r_G, x * m + c)] for c in range(m)]
                    row = [g ^ F.mul(gam, wv) for g, wv in zip(grow, row)]
                else:
                    rs = self.switch_round(s - 1)
                    row = [ans[(rs, x * m + c)] for c in range(m)]
                zs.append(fold_row(F, row, ths))
            if s == self.S - 1:
                vS = [ans[(r, i)] for i in range(self.NS)]
                ok &= F.dot(vS, kp) == run
                for x, zq in zip(ch["Q"][s], zs):
                    ok &= st.code.enc_at(vS, x) == zq
            else:
                kh = list(kp)
                for x, zeta, zq in zip(ch["Q"][s], ch["zeta"][s], zs):
                    kh = [a ^ F.mul(zeta, b) for a, b in zip(kh, st.code.G[x])]
                    run ^= F.mul(zeta, zq)
                nxt = self.stages[s + 1]
                kh = kh + [0] * (nxt.m * nxt.code.K - len(kh))
                k = [kh[c * nxt.code.K:(c + 1) * nxt.code.K] for c in range(nxt.m)]
                ths = []
        for x in ch["S2"]:
            ok &= self.c2.enc_at(u2, x) == (ans[(self.r_G, self.n0 * self.m0 + x)] ^ F.mul(gam, ans[(self.r_W2, x)]))
        return ok

    def run(self, v, rho, pf, extra=()):
        ans = {c: pf[c[0]][c[1]] for c in self.reads(rho, extra)}
        return self.decide(v, rho, ans), ans

    def honest_proof(self, v, w, coins, rho):
        return {i: self.prover_round(v, w, coins, i, rho[: i - 1]) for i in range(1, self.k + 1)}


def sum_xor(it):
    s = 0
    for x in it:
        s ^= x
    return s


# ------------------------------------------------------------------------------------- ZK harness
class RCSHarness:
    def __init__(self, P, v, rho, extra=()):
        self.P, self.v, self.rho, self.extra = P, v, rho, extra
        self.order = P.reads(rho, extra)
        ch = P.unpack(rho)
        self.rows0 = sorted(set(ch["Q"][0]) | {b // P.m0 for (a, b) in extra if a == 1})
        self.s2 = sorted(set(ch["S2"]))

    def ncoins(self):
        P = self.P
        return 3 * P.lm + 1 + P.m0 * P.c0.kappa + P.c2.kappa + P.m0 * P.K0 + P.K2

    def real_vec(self, w, r1, r2, c, seed):
        P = self.P
        it = iter(c)
        coins = dict(seed)
        coins["mask"] = ([[next(it) for _ in range(3)] for _ in range(P.lm)], next(it))
        coins["p1"] = [[next(it) for _ in range(P.c0.kappa)] for _ in range(P.m0)]
        coins["p2"] = [next(it) for _ in range(P.c2.kappa)]
        coins["g1"] = [[next(it) for _ in range(P.K0)] for _ in range(P.m0)]
        coins["g2"] = [next(it) for _ in range(P.K2)]
        coins["r1"], coins["r2"] = r1, r2
        pf = P.honest_proof(self.v, w, coins, self.rho)
        return [pf[a][b] for (a, b) in self.order]

    def ny(self):
        P = self.P
        return 3 * P.lm + 1 + P.m0 * P.K0 + P.K2 + P.m0 * len(self.rows0) + len(self.s2)

    def sim_vec(self, T, U, y):
        """Phi(x, rho, Y): virtual proof from Y = (T_sc, u1, u2, W1 rows at Q0, W2 at S2) and (T,U)."""
        P, F = self.P, self.P.F
        lm = P.lm
        it = iter(y)
        Tsc = [next(it) for _ in range(3 * lm + 1)]
        u1 = [[next(it) for _ in range(P.K0)] for _ in range(P.m0)]
        u2 = [next(it) for _ in range(P.K2)]
        W1 = [0] * (P.n0 * P.m0)
        for x in self.rows0:
            for c in range(P.m0):
                W1[x * P.m0 + c] = next(it)
        W2 = [0] * P.n2
        for x in self.s2:
            W2[x] = next(it)
        ch = P.unpack(self.rho)
        ans_sc = {(2, 0): Tsc[0]}
        for j in range(1, lm + 1):
            for t in range(3):
                ans_sc[(P.r_sc(j), t)] = Tsc[1 + 3 * (j - 1) + t]
        R = P.reconstruct(ch, ans_sc)
        s1, s2, mu = P.sig(self.v, ch, T, U, R)
        gam = ch["gam"]
        pf = {1: W1, 2: [Tsc[0]]}
        for j in range(1, lm + 1):
            pf[P.r_sc(j)] = Tsc[1 + 3 * (j - 1): 1 + 3 * j]
        pf[P.r_W2] = W2
        pf[P.r_TU] = [T, U]
        E1 = P.enc_inter(P.c0, u1)
        G1 = [e ^ F.mul(gam, wv) for e, wv in zip(E1, W1)]
        E2 = P.c2.enc(u2)
        G2 = [e ^ F.mul(gam, wv) for e, wv in zip(E2, W2)]
        mup = sum_xor(F.dot(u1[c], s1[c]) for c in range(P.m0)) ^ F.dot(u2, s2) ^ F.mul(gam, mu)
        pf[P.r_G] = G1 + G2 + [mup]
        msgs = P.terminal_messages(u1, u2, s1, None, self.rho[lm + 5:])
        for idx, m in enumerate(msgs):
            pf[P.r_post(idx)] = m
        return [pf[a][b] for (a, b) in self.order]


def compare(P, v, w1, w2, rho, rng, extra=(), with_sim=True):
    H = RCSHarness(P, v, rho, extra)
    seed = P.rand_coins(rng)
    n = H.ncoins()
    i1, L1 = law(P.F, lambda a, b, c: H.real_vec(w1, a, b, c, seed), n, rng, "rcs real w1")
    i2, L2 = law(P.F, lambda a, b, c: H.real_vec(w2, a, b, c, seed), n, rng, "rcs real w2")
    e12 = i1[0] == i2[0] and L1 == L2
    es = None
    if with_sim:
        iS, LS = law(P.F, lambda a, b, c: H.sim_vec(a, b, c), H.ny(), rng, "rcs sim")
        es = iS[0] == i1[0] and LS == L1
    return e12, es, i1[1], i1[2], n


# ------------------------------------------------------------------------------------- builders
def build_rcs(F, NB, rng, p, q, mu0, kappa0, d0, K0, later, t, t2, kappa2=None, d2=4, inst=None):
    """later: list of (mu_s, d_s, K_s) for s>=1 (unpadded codes)."""
    if inst is None:
        inst, v, w1, w2 = make_instance(F, rng, p, q)
    else:
        inst, v, w1, w2 = inst
    kappa2 = t2 if kappa2 is None else kappa2
    code0 = Code(F, NB, d0, K0, kappa0, NB.beta[d0])
    code2 = Code(F, NB, d2, kappa2 + 4, kappa2, NB.beta[d2])
    stages = [Stage(mu, Code(F, NB, d, K, 0, NB.beta[d])) for (mu, d, K) in later]
    return RCS(F, inst, code0, mu0, code2, stages, t, t2), v, w1, w2, (inst, v, w1, w2)


def formulas(P, rho):
    """SPEC section 12 formulas: proof length and distinct reads (with the realised distinct sets)."""
    ch = P.unpack(rho)
    lm = P.lm
    length = P.m0 * P.n0 + 1 + 3 * lm + P.n2 + 2 + (P.m0 * P.n0 + P.n2 + 1) + P.K2
    length += 2 * sum(st.mu for st in P.stages) + sum(st.m * st.code.n for st in P.stages[1:]) + P.NS
    reads = 1 + 3 * lm + 2 + 1 + P.K2 + 2 * sum(st.mu for st in P.stages) + P.NS
    reads += 2 * P.m0 * len(set(ch["Q"][0])) + sum(P.stages[s].m * len(set(ch["Q"][s])) for s in range(1, P.S))
    reads += 2 * len(set(ch["S2"]))
    rounds = lm + 5 + sum(st.mu + 1 for st in P.stages)
    return length, reads, rounds


def main():
    rng = random.Random(4242)
    F = GF(8, 0x11B, 3)
    NB = NovelBasis(F, [1 << j for j in range(8)])

    # ---- R0: B0 instance regression against the B0 class
    inst, v, w1, w2 = make_instance(F, rng, 2, 3)
    lm = inst.lm
    K1 = 3 + 3 + 3 * lm + 1
    B0 = Protocol(F, inst, Code(F, NB, 5, K1, 3, NB.beta[5]), Code(F, NB, 4, 7, 3, NB.beta[4]), 3, 3)
    Pb, _, _, _, _ = build_rcs(F, NB, rng, 2, 3, 0, 3, 5, K1, [], [3], 3, kappa2=3, d2=4, inst=(inst, v, w1, w2))
    same = True
    for pat in ["random", "zero", "random", "random"]:
        rho = B0.rand_rho(rng, "zero" if pat == "zero" else "random")
        rho_g = rho[:-1] + [(rho[-1][0], (), rho[-1][1])]
        coins = B0.rand_coins(rng)
        cg = dict(coins)
        cg["p1"] = [coins["p1"]]
        cg["g1"] = [coins["g1"]]
        for w in (w1, w2):
            pf = B0.honest_proof(v, w, coins, rho)
            pg = Pb.honest_proof(v, w, cg, rho_g)
            same &= all(pf[i] == pg[i] for i in pf) and set(pf) == set(pg)
            d1, a1 = B0.run(v, rho, pf)
            d2, a2 = Pb.run(v, rho_g, pg)
            same &= d1 == d2 and d1 and set(a1.items()) == set(a2.items())
    record("R0 schedule (S=1, m0=1) reproduces the B0 class: identical strings, reads, answers, decisions", same)

    # ---- schedules for R1-R3 (GF(2^8), p=2, q=3, l=3, N1=13)
    schedules = {
        "m0=4,S=2(m1=2)": dict(mu0=2, kappa0=2, d0=4, K0=6, later=[(1, 3, 3)], t=[2, 2], t2=2),
        "m0=2,S=1": dict(mu0=1, kappa0=2, d0=4, K0=9, later=[], t=[2], t2=2),
        "m0=4,S=3(m1=2,m2=1)": dict(mu0=2, kappa0=2, d0=4, K0=6, later=[(1, 3, 3), (0, 2, 3)], t=[2, 2, 2], t2=2),
        "m0=2,S=2(m1=4)": dict(mu0=1, kappa0=3, d0=4, K0=12, later=[(2, 3, 3)], t=[3, 2], t2=2),
        "m0=4,S=2(m1=2,pad)": dict(mu0=2, kappa0=2, d0=4, K0=7, later=[(1, 3, 4)], t=[2, 2], t2=2),
    }
    builds = {}
    for name, sp in schedules.items():
        P, vv, a1, a2, _ = build_rcs(F, NB, rng, 2, 3, sp["mu0"], sp["kappa0"], sp["d0"], sp["K0"], sp["later"],
                                     sp["t"], sp["t2"])
        builds[name] = (P, vv, a1, a2)
    ok = tot = 0
    for name, (P, vv, a1, a2) in builds.items():
        for pat in ["random", "zero", "repeat", "random"]:
            for w in (a1, a2):
                rho = P.rand_rho(rng, pat)
                coins = P.rand_coins(rng)
                pf = P.honest_proof(vv, w, coins, rho)
                L = P.lens()
                assert all(len(pf[i]) == L[i] for i in pf), name
                d, _ = P.run(vv, rho, pf)
                ok += d
                tot += 1
    record("R1 completeness of B[Sigma] for 5 recursive schedules (incl. zero-padded reshape) (random, zero, repeated positions)", ok == tot,
           "%d/%d" % (ok, tot))

    gf = True
    for name, (P, vv, a1, a2) in builds.items():
        for pat in ["random", "repeat"]:
            rho = P.rand_rho(rng, pat)
            pf = P.honest_proof(vv, a1, P.rand_coins(rng), rho)
            _, ans = P.run(vv, rho, pf)
            length, reads, rounds = formulas(P, rho)
            gf &= length == sum(len(pf[i]) for i in pf) and reads == len(ans) and rounds == P.k
    record("R2 proof length / distinct reads / rounds equal the SPEC section 12 formulas", gf)

    print("R3: exact law of the complete view (coset method, all (rho1,rho2) resp. (T,U))")
    allok = True
    for name in ["m0=4,S=2(m1=2)", "m0=4,S=3(m1=2,m2=1)", "m0=4,S=2(m1=2,pad)"]:
        P, vv, a1, a2 = builds[name]
        for pat in ["random", "zero", "repeat"]:
            rho = P.rand_rho(rng, pat)
            e12, es, rk, N, nc = compare(P, vv, a1, a2, rho, rng)
            print("    %-22s %-7s reads=%d coins=%d rank=%d real(w1)=real(w2): %s real=sim: %s"
                  % (name, pat, N, nc, rk, e12, es))
            allok &= e12 and es
    record("R3 recursive schedules: exact equality real(w1) = real(w2) = simulator (perfect joint HVZK)", allok)

    # ---- R4 controls
    P, vv, a1, a2 = builds["m0=4,S=2(m1=2)"]
    rho = P.rand_rho(rng)
    last = rho[-1 - (len(P.post) - 1 - P.post.index(("sw", 0)))]
    rho[P.lm + 5 + P.post.index(("sw", 0))] = ((3, 7), last[1], last[2])  # two DISTINCT rows = kappa0
    r1 = P.switch_round(0)
    extra_O1 = tuple((r1, i) for i in range(P.stages[1].m * P.stages[1].code.n))  # read ALL of O_1
    e12a, esa, _, _, _ = compare(P, vv, a1, a2, rho, rng, extra=extra_O1)
    Q0 = set(P.unpack(rho)["Q"][0])
    extra_row = next(x for x in range(P.n0) if x not in Q0)
    extra_W1 = tuple((1, extra_row * P.m0 + c) for c in range(P.m0))
    e12b, _, _, _, _ = compare(P, vv, a1, a2, rho, rng, extra=extra_W1, with_sim=False)
    print("    read ALL cells of intermediate oracle O_1 [equal, sim equal]: %s %s" % (e12a, esa))
    print("    read one extra W1 row outside Q0 with kappa0 = t0 [differ]: differ=%s" % (e12b is False))
    record("R4 controls: unpadded O_s (s>=1) may be read freely; W1 read budget still binding", e12a and esa and e12b is False)

    part_fold(rng)
    part_switch(rng)
    part_factored(F, NB, rng)
    bad = [n for n, ok in RESULTS if not ok]
    print("SUMMARY: " + ("ALL CHECKS PASSED (%d)" % len(RESULTS) if not bad else "FAILED: " + "; ".join(bad)))
    return 0 if not bad else 1


def part_fold(rng):
    """R5: one column-fold round of an interleaved RS word (2 columns), GF(16), n=8, K=2, delta=1/4."""
    F = GF(4, 0x13, 2)
    NB = NovelBasis(F, [1, 2, 4, 8])
    code = Code(F, NB, 3, 2, 0, 8)
    n, K = 8, 2
    need = 6  # |T| >= n(1-delta)
    msgs = list(itertools.product(range(F.q), repeat=K))
    cws = [(list(m), code.enc(list(m))) for m in msgs]

    def dec_inter(cols):
        """unique interleaved decoding: codewords per column with a COMMON agreement set of size >= need."""
        found = None
        cands = []
        for col in cols:
            cands.append([(m, e) for m, e in cws if sum(e[i] == col[i] for i in range(n)) >= need - 0])
        for combo in itertools.product(*cands):
            T = [i for i in range(n) if all(e[i] == col[i] for (m, e), col in zip(combo, cols))]
            if len(T) >= need:
                assert found is None, "interleaved uniqueness violated"
                found = ([m for m, e in combo], T)
        return found

    def in_code_on(col, T):
        return any(all(e[i] == col[i] for i in T) for _, e in cws)

    viol = viol_fold = 0
    cause = Counter()
    for trial in range(500):
        mode = trial % 3
        lo_m = [rng.randrange(F.q) for _ in range(K)]
        hi_m = [rng.randrange(F.q) for _ in range(K)]
        lo, hi = code.enc(lo_m), code.enc(hi_m)
        th0 = rng.randrange(1, F.q)
        if mode == 1:  # random errors on rows
            for _ in range(rng.choice([1, 2, 3, 4])):
                x = rng.randrange(n)
                lo[x] ^= rng.randrange(F.q)
                hi[x] ^= rng.randrange(F.q)
        elif mode == 2:  # adversarial: far pair whose fold at th0 is a codeword
            err = [0] * n
            for x in rng.sample(range(n), rng.choice([3, 4, 5])):
                err[x] = rng.randrange(1, F.q)
            # fold = lo + th(lo+hi); choose lo = c_lo + err, hi = c_hi + err*(1+th0)/th0 so err cancels at th0
            f = F.mul(1 ^ th0, F.inv(th0))
            lo = [a ^ e for a, e in zip(lo, err)]
            hi = [a ^ F.mul(f, e) for a, e in zip(hi, err)]
        kern = [[rng.randrange(F.q) for _ in range(K)] for _ in range(2)]
        run = rng.randrange(F.q)
        d0 = dec_inter([lo, hi])
        prev = d0 is not None and (F.dot(d0[0][0], kern[0]) ^ F.dot(d0[0][1], kern[1])) == run
        # true round poly if decodable
        hstar = None
        if d0 is not None:
            vl, vh = d0[0]
            hstar = (F.dot(vl, kern[0]),
                     F.dot(vl, [a ^ b for a, b in zip(kern[0], kern[1])]) ^ F.dot([a ^ b for a, b in zip(vl, vh)], kern[0]),
                     F.dot([a ^ b for a, b in zip(vl, vh)], [a ^ b for a, b in zip(kern[0], kern[1])]))
        # adversarial message: (c0, c2) chosen so that h(0)+h(1) = run and h agrees with hstar at a random point
        c2 = rng.randrange(F.q)
        c0 = rng.randrange(F.q)
        if mode == 2:  # make the far pair's lucky fold at th0 satisfy the next claim
            fold0 = [a ^ F.mul(th0, a ^ b) for a, b in zip(lo, hi)]
            df0 = dec_inter([fold0])
            if df0 is not None:
                kf0 = [a ^ F.mul(th0, a ^ b) for a, b in zip(kern[0], kern[1])]
                val = F.dot(df0[0][0], kf0)
                c0 = val ^ F.mul(run ^ c2, th0) ^ F.mul(c2, F.mul(th0, th0))
        elif hstar is not None and rng.random() < 0.5:
            tgt = rng.randrange(F.q)
            # want c0 + c1 tgt + c2 tgt^2 = hstar(tgt), c1 = run + c2
            hs = hstar[0] ^ F.mul(hstar[1], tgt) ^ F.mul(hstar[2], F.mul(tgt, tgt))
            c0 = hs ^ F.mul(run ^ c2, tgt) ^ F.mul(c2, F.mul(tgt, tgt))
        c1 = run ^ c2
        for th in range(F.q):
            fold = [a ^ F.mul(th, a ^ b) for a, b in zip(lo, hi)]
            kf = [a ^ F.mul(th, a ^ b) for a, b in zip(kern[0], kern[1])]
            df = dec_inter([fold])
            h_th = c0 ^ F.mul(c1, th) ^ F.mul(c2, F.mul(th, th))
            nxt = df is not None and F.dot(df[0][0], kf) == h_th
            if d0 is not None:  # fold of a decodable word decodes to the fold of its message
                vf = [a ^ F.mul(th, a ^ b) for a, b in zip(d0[0][0], d0[0][1])]
                if df is None or df[0][0] != vf:
                    viol_fold += 1
            if nxt and not prev:
                mca = False
                if df is not None:
                    T = df[1]
                    mca = not (in_code_on(lo, T) and in_code_on([a ^ b for a, b in zip(lo, hi)], T))
                root = False
                if hstar is not None:
                    hs = hstar[0] ^ F.mul(hstar[1], th) ^ F.mul(hstar[2], F.mul(th, th))
                    root = hs == h_th and (c0, c1, c2) != hstar
                cause["mca"] += mca
                cause["root"] += root and not mca
                if not (mca or root):
                    viol += 1
    record("R5 fold round: [!C_{j-1} & C_j] subset MCA(lo, lo+hi) u {sumcheck root}; dec(O)=v => dec(fold O)=fold v",
           viol == 0 and viol_fold == 0 and cause["mca"] > 0 and cause["root"] > 0,
           "violations=%d fold-decoding violations=%d over 500 families x 16 theta; explained by MCA=%d, root=%d"
           % (viol, viol_fold, cause["mca"], cause["root"]))


def part_switch(rng):
    """R6: switch round s -> s+1.  Fully folded stage-s word F (n=8 over GF(16), RS K=2, delta=1/4),
    committed next word O' (same code, 1 column, exact reshape K_s = K_{s+1} = 2), kernel k', running value run.
    Exhaustive over Q in (Fin 8)^2 and zeta in F^2."""
    F = GF(4, 0x13, 2)
    NB = NovelBasis(F, [1, 2, 4, 8])
    code = Code(F, NB, 3, 2, 0, 8)
    n, K, t = 8, 2, 2
    need = 6
    cws = [(list(m), code.enc(list(m))) for m in itertools.product(range(F.q), repeat=K)]

    def dec(y):
        hit = [m for m, e in cws if sum(e[i] == y[i] for i in range(n)) >= need]
        assert len(hit) <= 1
        return hit[0] if hit else None

    viol = 0
    worst = Fraction(0)
    tested = 0
    bound = Fraction(6, 8) ** t + Fraction(1, F.q)
    for trial in range(150):
        v = [rng.randrange(F.q) for _ in range(K)]
        Fw = code.enc(v)
        for x in rng.sample(range(n), rng.choice([0, 1, 2, 3, 4, 8])):
            Fw[x] ^= rng.randrange(1, F.q)
        kp = [rng.randrange(F.q) for _ in range(K)]
        run = rng.randrange(F.q)
        dF = dec(Fw)
        if dF is not None and F.dot(dF, kp) == run:
            continue  # prior claim true: no constraint
        mode = trial % 3
        if mode == 0 and dF is not None:
            vv = list(dF)  # consistent next word, false kernel claim
        else:  # next word chosen to satisfy the kernel claim (inconsistent with F)
            vv = [rng.randrange(F.q) for _ in range(K)]
            j = next((i for i in range(K) if kp[i]), None)
            if j is not None:
                cur = F.dot(vv, kp)
                vv[j] ^= F.mul(cur ^ run, F.inv(kp[j]))
        Op = code.enc(vv)
        if rng.random() < 0.3:
            Op[rng.randrange(n)] ^= rng.randrange(1, F.q)  # still decodable (1 error)
        dO = dec(Op)
        tested += 1
        cnt = 0
        for Q in itertools.product(range(n), repeat=t):
            for zeta in itertools.product(range(F.q), repeat=t):
                kh = list(kp)
                rhs = run
                for x, z in zip(Q, zeta):
                    kh = [a ^ F.mul(z, b) for a, b in zip(kh, code.G[x])]
                    rhs ^= F.mul(z, Fw[x])
                nxt = dO is not None and F.dot(dO, kh) == rhs
                if not nxt:
                    continue
                cnt += 1
                cons = all(F.dot(dO, code.G[x]) == Fw[x] for x in Q)
                if not cons:
                    resid = [F.dot(dO, code.G[x]) ^ Fw[x] for x in Q]
                    kres = F.dot(dO, kp) ^ run
                    # next holds => sum zeta_q resid_q = kres: a root of a nonzero affine form in zeta
                    if (sum_xor(F.mul(z, r) for z, r in zip(zeta, resid)) != kres) or all(r == 0 for r in resid):
                        viol += 1
        frac = Fraction(cnt, n ** t * F.q ** t)
        worst = max(worst, frac)
        if frac > bound:
            viol += 1
    record("R6 switch round: [!D_{s,mu} & D_{s+1,0}] subset {consistent on Q} u {zeta-root}; Pr <= (1-delta)^t + 1/|F|",
           viol == 0 and tested > 50,
           "violations=%d over %d false prefixes x %d (Q,zeta); worst Pr=%.4f <= bound %.4f"
           % (viol, tested, n ** t * F.q ** t, float(worst), float(bound)))


def factored_kernel_check(P, NB, v, rho, ans):
    """Recompute the verifier kernel densely (as in RCS.decide) and in factored form; compare."""
    F = P.F
    ch = P.unpack(rho)
    R = P.reconstruct(ch, ans)
    T, U = ans[(P.r_TU, 0)], ans[(P.r_TU, 1)]
    s1, s2, mu = P.sig(v, ch, T, U, R)
    dense = [list(c) for c in s1]
    sig = [list(c) for c in s1]  # sigma part, folded densely (input-derived, V_in)
    terms = []  # (field point, scalar): represents scalar * (basis_j(point))_{j < current column length}
    ok = True
    for idx, kind in enumerate(P.post):
        if kind[0] == "sc":
            s_, j = kind[1], kind[2]
            st = P.stages[s_]
            th = ch["theta"][s_][j - 1]
            m_cur = len(dense)
            dense = fold_cols(F, dense, th)
            sig = fold_cols(F, sig, th)
            # the column bit bound in this round is the current TOP bit h = log2(m_cur) - 1;
            # factor (1+th) + th*What_{a+h}(x), with a = log2(column length)
            Kc = len(dense[0])
            a = Kc.bit_length() - 1
            assert 2 ** a == Kc, "E-pow2 needs power-of-two column length"
            h = m_cur.bit_length() - 2
            newterms = []
            for (x, c) in terms:
                Ws = NB.W_all(x, a + h + 1)
                what = F.mul(Ws[a + h], F.inv(NB.Wb[a + h]))
                newterms.append((x, F.mul(c, (1 ^ th) ^ F.mul(th, what))))
            terms = newterms
            continue
        s_ = kind[1]
        st = P.stages[s_]
        Kc = len(dense[0])
        # dense single-column kernel vs factored representation
        fac = list(sig[0])
        for (x, c) in terms:
            row = NB.basis_row(x, Kc)
            fac = [a_ ^ F.mul(c, b_) for a_, b_ in zip(fac, row)]
        ok &= fac == dense[0]
        if s_ == P.S - 1:
            break
        kh = list(dense[0])
        for xq, zeta in zip(ch["Q"][s_], ch["zeta"][s_]):
            kh = [a_ ^ F.mul(zeta, b_) for a_, b_ in zip(kh, st.code.G[xq])]
            terms.append((st.code.pts[xq], zeta))
        nxt = P.stages[s_ + 1]
        assert len(kh) == nxt.m * nxt.code.K, "exact reshape"
        dense = [kh[c * nxt.code.K:(c + 1) * nxt.code.K] for c in range(nxt.m)]
        sk = list(sig[0]) + [0] * (nxt.m * nxt.code.K - len(sig[0]))
        sig = [sk[c * nxt.code.K:(c + 1) * nxt.code.K] for c in range(nxt.m)]
        # reshape of a basis vector of length m*2^a: column c holds basis_{c 2^a + j} = [prod_{bit h of c} What_{a+h}] basis_j
        # -> represent each term per column: keep a single (x, c) and let the next folds supply the factors
    return ok


def part_factored(F, NB, rng):
    """R7 on exact E-pow2 schedules over GF(2^8)."""
    oks = tot = 0
    for (mu0, kappa0, d0, K0, later, t) in [(2, 2, 4, 8, [(1, 3, 4), (1, 2, 2)], [2, 2, 2]),
                                            (1, 2, 5, 16, [(2, 3, 4)], [2, 2]),
                                            (2, 2, 4, 8, [(2, 2, 2)], [2, 2])]:
        P, vv, a1, a2, _ = build_rcs(F, NB, rng, 2, 3, mu0, kappa0, d0, K0, later, t, 2)
        for pat in ["random", "zero", "repeat", "random"]:
            rho = P.rand_rho(rng, pat)
            pf = P.honest_proof(vv, a1, P.rand_coins(rng), rho)
            dec_, ans = P.run(vv, rho, pf)
            oks += factored_kernel_check(P, NB, vv, rho, ans) and dec_
            tot += 1
    record("R7 SPEC 12.4 tensor shortcut: factored kernel = dense kernel at every stage and terminal (exact E-pow2)",
           oks == tot, "%d/%d schedule x pattern runs" % (oks, tot))


if __name__ == "__main__":
    sys.exit(main())
