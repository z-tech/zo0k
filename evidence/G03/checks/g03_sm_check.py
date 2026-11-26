"""G03 v3 checks for the SMALL-MASK family B^sm[Sigma] (SPEC v3 sections 5-11).  [COMP] regression only.

Independent implementation (own code; reuses only this directory's field / novel-basis / R1CS / exact-law helpers).
The construction checked is SPEC v3's exactly:
  * front end of B0 (rounds 1..l+4), W1 = O_0 an m0-column interleaved novel-basis RS word, PAD-FIRST per column;
  * W2 = Enc2(p2 || rho1, rho2, pi, sigma || fold-mask coins of every stage), pad-first;
  * stage s: masked fold sumcheck on G(X) = <F_X, k_X> + M_s(X) + c * X_1...X_mu (sum-zero degree-2 suffix mask,
    hidden constant c = <f2, sigma2>), messages (c0, c2), top-bit-first column folds;
    after the folds sigma2 := (prod theta) sigma2 + coeff(M_s(theta));
  * levels s >= 1: O_s columns MESSAGE-FIRST with the aligned high pad block: [chunk (2^a_s) | kappa_s fresh pads],
    zero-padded reshape of the folded vector; kernel zero on fresh pads;
  * blinders G_a = Enc_{S-1}(g_a), G2 = Enc2(g2), mu' = <g_a,k'> + <g2,sigma2>; gamma; u_a = g_a + gamma v, u2 = g2 + gamma f2;
    terminal queries (Q_{S-1}, S2).

Run:  python3 -I evidence/G03/checks/g03_sm_check.py
  SM0  B^sm[(S=1, mu0=0)] reproduces the B0 class bit for bit
  SM1  mask lemmas: sum zero (all coins), partial-sum formula, coins -> (c0,c2) bijective and challenge-free
  SM2  completeness for several schedules (random / zero / repeated positions)
  SM3  proof length / distinct reads / rounds = SPEC v3 section 12 formulas (and rounds = l+5+sum(mu)+S)
  SM4  exact law of the complete view: real(w1) = real(w2) = simulator (perfect joint HVZK), 3 schedules x 3 patterns
  SM5  controls: extra O_1 row / extra W1 row / no fold masks / no terminal blinder / kappa_1 < reads -> laws differ
  SM6  masked fold-round inclusion (GF(16)): [!D_{j-1} & D_j] subset MCA u root (mask + hidden constant)
  SM7  verifier kernel: two-piece factored (prefix) representation = dense kernel at every level and at the terminal
SM0-SM7 exercise the SPEC v3 layout (archived variant).  SPEC v3.2 PROPOSED layout (exact reshape + dense pads,
G03_smallmask_review section 4.4; own implementation, class SMdp): every level's column, level 0 included, is
(body B_s | kappa_s fresh pads at the aligned high block [B_s, B_s+kappa_s) | carried C_s), B_s = B_{s-1}/m_s exact,
carried = pad images and carried cells of the level below (and the level-0 message overflow), affine domains:
  SM8  completeness + SPEC 12.2 formulas for the v3.2 layout (4 schedules incl. level-0 overflow, mu_s = 0, S = 1)
  SM9  exact law real(w1) = real(w2) = simulator for the v3.2 layout (high pads at level 0 too)
  SM10 controls for the v3.2 layout: extra rows / kappa < reads / no masks / no blinder / LINEAR domain at level 0 or 1
       (basis(B_s) vanishes at the point 0: high pads need the affine offset) -> laws differ
  SM11 v3.2 verifier kernel: per query point one scalar on the body prefix (product form) + a dense part on pads and
       carried cells = dense kernel at every switch and at the terminal
"""
import itertools
import os
import random
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from g03_spec_check import GF, NovelBasis, Code, Protocol, make_instance, eqf, law  # noqa: E402
from g03_rcs_check import fold_cols, fold_row, sum_xor  # noqa: E402

RESULTS = []


def record(name, ok, detail=""):
    RESULTS.append((name, ok))
    print(("  [PASS] " if ok else "  [FAIL] ") + name + ((" -- " + detail) if detail else ""))
    sys.stdout.flush()


def interp3(F, ys):
    """(c0,c1,c2) of the quadratic through (0,y0),(1,y1),(2,y2)."""
    xs = [0, 1, 2]
    M = [[F.pw(x, e) for e in range(3)] + [y] for x, y in zip(xs, ys)]
    for c in range(3):
        piv = next(i for i in range(c, 3) if M[i][c])
        M[c], M[piv] = M[piv], M[c]
        iv = F.inv(M[c][c])
        M[c] = [F.mul(iv, a) for a in M[c]]
        for i in range(3):
            if i != c and M[i][c]:
                f = M[i][c]
                M[i] = [a ^ F.mul(f, b) for a, b in zip(M[i], M[c])]
    return [M[i][3] for i in range(3)]


def mask_eval(F, mu, mc, X):
    """M(X) = tail + sum_j s_j(X_j) prod_{l>j} X_l, s_1(Y) = m1 (Y^2+Y), s_j(Y) = m_{j,1} Y + m_{j,2} Y^2;
    coins mc = [m1, m21, m22, ..., m_mu1, m_mu2, tail] (2*mu cells); X in round order (X_1 = first bound)."""
    if mu == 0:
        return 0
    tot = mc[-1]
    for j in range(1, mu + 1):
        x = X[j - 1]
        if j == 1:
            sj = F.mul(mc[0], F.mul(x, x) ^ x)
        else:
            a1, a2 = mc[1 + 2 * (j - 2)], mc[2 + 2 * (j - 2)]
            sj = F.mul(a1, x) ^ F.mul(a2, F.mul(x, x))
        for l in range(j + 1, mu + 1):
            sj = F.mul(sj, X[l - 1])
        tot ^= sj
    return tot


def mask_coeffs(F, mu, th):
    """coefficients of M(theta) on the 2*mu coin cells."""
    out = []
    for j in range(1, mu + 1):
        suf = 1
        for l in range(j + 1, mu + 1):
            suf = F.mul(suf, th[l - 1])
        x = th[j - 1]
        if j == 1:
            out.append(F.mul(F.mul(x, x) ^ x, suf))
        else:
            out += [F.mul(x, suf), F.mul(F.mul(x, x), suf)]
    return out + [1]


class SM(Protocol):
    def __init__(self, F, NB, inst, code0, mu0, later, code2, t, t2):
        self.F, self.NB, self.inst = F, NB, inst
        self.lm, self.q = inst.lm, inst.q
        self.nmsg1 = inst.q + 3 * self.lm + 1
        self.c0, self.m0 = code0, 1 << mu0
        self.L0 = code0.K - code0.kappa
        assert self.m0 * self.L0 >= self.nmsg1
        self.stages = [dict(mu=mu0, m=1 << mu0, code=code0, a=None)]
        for (mu, code) in later:
            a = code.K - code.kappa
            assert a & (a - 1) == 0 and code.layout == "msg_first" and code.kappa <= a
            self.stages.append(dict(mu=mu, m=1 << mu, code=code, a=a))
        self.S = len(self.stages)
        for s in range(1, self.S):
            assert self.stages[s]["m"] * self.stages[s]["a"] >= self.stages[s - 1]["code"].K
        self.nmask = sum(2 * st["mu"] for st in self.stages)
        self.mask_off = []
        off = 4
        for st in self.stages:
            self.mask_off.append(off)
            off += 2 * st["mu"]
        self.c2 = code2
        assert code2.K == code2.kappa + 4 + self.nmask
        self.t, self.t2 = t, t2
        self.post = []
        for s, st in enumerate(self.stages):
            self.post += [("sc", s, j) for j in range(1, st["mu"] + 1)]
            if s < self.S - 1:
                self.post.append(("sw", s))
        self.post += [("bl",), ("term",)]
        self.k = self.lm + 4 + len(self.post)
        self.n0, self.n2, self.K0, self.K2 = code0.n, code2.n, code0.K, code2.K
        self.last = self.stages[-1]["code"]
        self.NS = self.last.K
        self.c1, self.K1, self.n1 = code0, code0.K, code0.n

    # ---------------- layout
    def r_post(self, idx):
        return self.lm + 5 + idx

    def ridx(self, kind):
        return self.r_post(self.post.index(kind))

    def lens(self):
        L = {1: self.n0 * self.m0, 2: 1}
        for j in range(1, self.lm + 1):
            L[self.r_sc(j)] = 3
        L[self.r_W2], L[self.r_TU] = self.n2, 2
        for idx, kind in enumerate(self.post):
            r = self.r_post(idx)
            if kind[0] == "sc":
                L[r] = 2
            elif kind[0] == "sw":
                nx = self.stages[kind[1] + 1]
                L[r] = nx["m"] * nx["code"].n
            elif kind[0] == "bl":
                L[r] = self.last.n + self.n2 + 1
            else:
                L[r] = self.NS + self.K2
        return L

    def unpack(self, rho):
        lm = self.lm
        ch = dict(tau=rho[0], eps=rho[1], alpha=[rho[1 + j] for j in range(1, lm + 1)],
                  lam=rho[lm + 2], eta=rho[lm + 3], theta={}, Q={}, zeta={}, gam=None, S2=None)
        for idx, kind in enumerate(self.post):
            c = rho[lm + 4 + idx]
            if kind[0] == "sc":
                ch["theta"].setdefault(kind[1], []).append(c)
            elif kind[0] == "sw":
                ch["Q"][kind[1]], ch["zeta"][kind[1]] = c
            elif kind[0] == "bl":
                ch["gam"] = c
            else:
                ch["Q"][self.S - 1], ch["S2"] = c
        return ch

    # ---------------- messages / algebra
    def f1_matrix(self, w, mk, p1):
        msg = self.msg1(w, mk) + [0] * (self.m0 * self.L0 - self.nmsg1)
        return [list(p1[c]) + msg[c * self.L0:(c + 1) * self.L0] for c in range(self.m0)]

    def enc_inter(self, code, cols):
        encs = [code.enc(col) for col in cols]
        out = []
        for x in range(code.n):
            out += [e[x] for e in encs]
        return out

    def f2(self, v, w, coins, alpha):
        F = self.F
        (ap, aw), (bp, bw), _ = self.abc(v, w, alpha)
        a, b = ap ^ aw, bp ^ bw
        r1, r2 = coins["r1"], coins["r2"]
        aux = [r1, r2, F.mul(r1, r2), F.mul(r1, b) ^ F.mul(r2, a)]
        msg = aux + [x for s in range(self.S) for x in coins["M"][s]]
        return self.c2.coeffs(coins["p2"], msg), a, b

    def sig(self, v, ch, T, U, R):
        save = (self.c1, self.K1)
        flat = Code.__new__(Code)
        flat.kappa, flat.K, flat.layout = 0, self.nmsg1, "pad_first"
        self.c1, self.K1 = flat, self.nmsg1
        s1, s2, mu = Protocol.sigmas(self, v, ch, T, U, R)
        self.c1, self.K1 = save
        k0 = self.c0.kappa
        mat = [[0] * self.K0 for _ in range(self.m0)]
        for c in range(self.m0):
            for i in range(self.L0):
                if c * self.L0 + i < self.nmsg1:
                    mat[c][k0 + i] = s1[c * self.L0 + i]
        return mat, s2, mu

    def reshape(self, vec, s_next, pads=None):
        st = self.stages[s_next]
        a, m = st["a"], st["m"]
        vz = list(vec) + [0] * (m * a - len(vec))
        kap = st["code"].kappa
        return [vz[c * a:(c + 1) * a] + (list(pads[c]) if pads is not None else [0] * kap) for c in range(m)]

    def update_s2(self, s, s2, ths):
        F = self.F
        mu = self.stages[s]["mu"]
        if mu == 0:
            return s2
        prod = 1
        for th in ths:
            prod = F.mul(prod, th)
        out = [F.mul(prod, x) for x in s2]
        for i, cf in enumerate(mask_coeffs(F, mu, ths)):
            idx = self.c2.msg_index(self.mask_off[s] + i)
            out[idx] ^= cf
        return out

    # ---------------- honest prover
    def post_messages(self, f1, f2, s1, s2, coins, ch_post, upto):
        F = self.F
        msgs = []
        Fm, k = [list(c) for c in f1], [list(c) for c in s1]
        ths = []
        c = F.dot(f2, s2)
        ga, g2 = coins["ga"], coins["g2"]
        for idx, kind in enumerate(self.post):
            if kind[0] == "sc":
                s, j = kind[1], kind[2]
                mu = self.stages[s]["mu"]
                mc = coins["M"][s]
                ys = []
                for Y in (0, 1, 2):
                    Fy, ky = fold_cols(F, Fm, Y), fold_cols(F, k, Y)
                    main = sum_xor(F.dot(Fy[i], ky[i]) for i in range(len(Fy)))
                    msum = 0
                    for b in itertools.product((0, 1), repeat=mu - j):
                        msum ^= mask_eval(F, mu, mc, ths + [Y] + list(b))
                    cp = c
                    for th in ths:
                        cp = F.mul(cp, th)
                    ys.append(main ^ msum ^ F.mul(cp, Y))
                c0_, c1_, c2_ = interp3(F, ys)
                msgs.append([c0_, c2_])
                if idx >= upto:
                    return msgs
                th = ch_post[idx]
                Fm, k = fold_cols(F, Fm, th), fold_cols(F, k, th)
                ths.append(th)
                continue
            if kind[0] == "sw":
                s = kind[1]
                s2 = self.update_s2(s, s2, ths)
                c = F.dot(f2, s2)
                v, kp = Fm[0], k[0]
                cols = self.reshape(v, s + 1, coins["p"][s + 1])
                msgs.append(self.enc_inter(self.stages[s + 1]["code"], cols))
                if idx >= upto:
                    return msgs
                Q, zeta = ch_post[idx]
                code = self.stages[s]["code"]
                kh = list(kp)
                for x, z in zip(Q, zeta):
                    kh = [a_ ^ F.mul(z, b_) for a_, b_ in zip(kh, code.G[x])]
                Fm, k = cols, self.reshape(kh, s + 1)
                ths = []
                continue
            if kind[0] == "bl":
                s2 = self.update_s2(self.S - 1, s2, ths)
                v, kp = Fm[0], k[0]
                mup = F.dot(ga, kp) ^ F.dot(g2, s2)
                msgs.append(self.last.enc(ga) + self.c2.enc(g2) + [mup])
                if idx >= upto:
                    return msgs
                gam = ch_post[idx]
                continue
            ua = [g ^ F.mul(gam, x) for g, x in zip(ga, v)]
            u2 = [g ^ F.mul(gam, x) for g, x in zip(g2, f2)]
            msgs.append(ua + u2)
            return msgs
        return msgs

    def prover_round(self, v, w, coins, i, prefix):
        F, lm = self.F, self.lm
        mk = coins["mask"]
        if i == 1:
            return self.enc_inter(self.c0, self.f1_matrix(w, mk, coins["p"][0]))
        if i <= lm + 2:
            return Protocol.prover_round(self, v, w, coins, i, prefix)
        tau, eps = prefix[0], prefix[1]
        alpha = [prefix[1 + jj] for jj in range(1, lm + 1)]
        f2, a, b = self.f2(v, w, coins, alpha)
        if i == self.r_W2:
            return self.c2.enc(f2)
        lam = prefix[lm + 2]
        T, U = coins["r1"] ^ F.mul(lam, a), coins["r2"] ^ F.mul(lam, b)
        if i == self.r_TU:
            return [T, U]
        eta = prefix[lm + 3]
        rows = tuple(self.inst.rowvec(M, v, w) for M in (self.inst.A, self.inst.B, self.inst.C))
        R = self.Q_eval(v, w, mk, tau, eps, alpha, rows)
        ch = dict(tau=tau, eps=eps, alpha=alpha, lam=lam, eta=eta)
        s1, s2, mu = self.sig(v, ch, T, U, R)
        f1 = self.f1_matrix(w, mk, coins["p"][0])
        post = prefix[lm + 4:]
        msgs = self.post_messages(f1, f2, s1, s2, coins, post, len(post))
        return msgs[i - (lm + 5)]

    def honest_proof(self, v, w, coins, rho):
        return {i: self.prover_round(v, w, coins, i, rho[: i - 1]) for i in range(1, self.k + 1)}

    def rand_coins(self, rng, zero_masks=False, zero_ga=False):
        F = self.F
        R = lambda: rng.randrange(F.q)
        m = [[R(), R(), R()] for _ in range(self.lm)]
        p = [[[R() for _ in range(self.stages[s]["code"].kappa)] for _ in range(self.stages[s]["m"])]
             for s in range(self.S)]
        M = [[0 if zero_masks else R() for _ in range(2 * st["mu"])] for st in self.stages]
        return dict(mask=(m, R()), p=p, M=M, r1=R(), r2=R(), p2=[R() for _ in range(self.c2.kappa)],
                    ga=[0 if zero_ga else R() for _ in range(self.NS)], g2=[R() for _ in range(self.K2)])

    def rand_rho(self, rng, pattern="random"):
        F, lm = self.F, self.lm
        z = pattern == "zero"
        R = lambda: 0 if z else rng.randrange(F.q)
        rho = [[R() for _ in range(lm)], R()] + [R() for _ in range(lm)] + [R(), R()]
        for kind in self.post:
            if kind[0] == "sc" or kind[0] == "bl":
                rho.append(R())
            else:
                s = kind[1] if kind[0] == "sw" else self.S - 1
                n = self.stages[s]["code"].n
                Q = tuple((0 if z else rng.randrange(n)) for _ in range(self.t[s]))
                if pattern == "repeat":
                    Q = (Q[0],) * len(Q)
                if kind[0] == "sw":
                    rho.append((Q, tuple(R() for _ in range(self.t[s]))))
                else:
                    rho.append((Q, tuple((0 if z else rng.randrange(self.n2)) for _ in range(self.t2))))
        return rho

    # ---------------- verifier
    def row_cells(self, s, x):
        m = self.stages[s]["m"]
        r = 1 if s == 0 else self.ridx(("sw", s - 1))
        return [(r, x * m + c) for c in range(m)]

    def reads(self, rho, extra=()):
        ch = self.unpack(rho)
        lm = self.lm
        Rl = [(2, 0)] + [(self.r_sc(j), t) for j in range(1, lm + 1) for t in range(3)]
        Rl += [(self.r_TU, 0), (self.r_TU, 1)]
        rb, rt = self.ridx(("bl",)), self.ridx(("term",))
        for idx, kind in enumerate(self.post):
            if kind[0] == "sc":
                Rl += [(self.r_post(idx), 0), (self.r_post(idx), 1)]
        Rl.append((rb, self.last.n + self.n2))
        Rl += [(rt, i) for i in range(self.NS + self.K2)]
        for s in range(self.S):
            for x in ch["Q"][s]:
                Rl += self.row_cells(s, x)
        for x in ch["Q"][self.S - 1]:
            Rl.append((rb, x))
        for x in ch["S2"]:
            Rl += [(self.r_W2, x), (rb, self.last.n + x)]
        Rl += list(extra)
        out, seen = [], set()
        for c_ in Rl:
            if c_ not in seen:
                seen.add(c_)
                out.append(c_)
        return out

    def trace(self, v, rho, ans, factored=False):
        """verifier state through all stages: returns (run, k', sigma2, zlast) and, if factored, the SM7 check."""
        F = self.F
        ch = self.unpack(rho)
        R = self.reconstruct(ch, ans)
        T, U = ans[(self.r_TU, 0)], ans[(self.r_TU, 1)]
        s1, s2, mu = self.sig(v, ch, T, U, R)
        run, k = mu, [list(c) for c in s1]
        sig = [list(c) for c in s1]   # dense sigma part (input-derived)
        terms = []                     # (point, coef, L): coef * (basis_j(point))_{j<L}
        fok = True
        ths = []
        for idx, kind in enumerate(self.post):
            r = self.r_post(idx)
            if kind[0] == "sc":
                s = kind[1]
                c0_, c2_ = ans[(r, 0)], ans[(r, 1)]
                c1_ = run ^ c2_
                th = ch["theta"][s][kind[2] - 1]
                run = c0_ ^ F.mul(c1_, th) ^ F.mul(c2_, F.mul(th, th))
                k, sig = fold_cols(F, k, th), fold_cols(F, sig, th)
                ths.append(th)
                continue
            s = kind[1] if kind[0] == "sw" else self.S - 1
            if kind[0] == "term":
                break
            s2 = self.update_s2(s, s2, ths)
            kp = k[0]
            if factored:
                fok &= self.expand(sig[0], terms, len(kp)) == kp
            zs = [fold_row(F, [ans[c_] for c_ in self.row_cells(s, x)], ths) for x in ch["Q"][s]]
            if kind[0] == "bl":
                return run, kp, s2, zs, fok
            st = self.stages[s]
            kh = list(kp)
            for x, z, zq in zip(ch["Q"][s], ch["zeta"][s], zs):
                kh = [a_ ^ F.mul(z, b_) for a_, b_ in zip(kh, st["code"].G[x])]
                run ^= F.mul(z, zq)
                terms.append((st["code"].pts[x], z, len(kp)))
            k = self.reshape(kh, s + 1)
            sig = self.reshape(sig[0], s + 1)
            if factored:
                terms = self.fold_terms_reshape(terms, s + 1, ch["theta"].get(s + 1, []))
            ths = []
        raise RuntimeError

    # ---- SM7: two-piece factored representation of the code-switch kernel terms
    def what(self, x, i):
        return self.F.mul(self.NB.W_all(x, i + 1)[i], self.F.inv(self.NB.Wb[i]))

    def fold_terms_reshape(self, terms, s_next, thetas):
        """reshape (prefix vectors over [0,K_s)) into stage s_next columns of a = 2^a' message cells, then fold
        with ALL of stage s_next's thetas (top bit first): each term -> <= 2 prefix pieces."""
        F = self.F
        st = self.stages[s_next]
        a, m, mu = st["a"], st["m"], st["mu"]
        abits = a.bit_length() - 1
        out = []
        for (x, cf, L) in terms:
            # f_h(bit) for column bit h (h = 0 is the LSB of the column index); theta_r binds bit mu - r
            f0 = [1 ^ thetas[mu - 1 - h] for h in range(mu)]
            f1 = [F.mul(thetas[mu - 1 - h], self.what(x, abits + h)) for h in range(mu)]
            cstar, r = divmod(L, a)
            if cstar >= m:
                P = 1
                for h in range(mu):
                    P = F.mul(P, f0[h] ^ f1[h])
                out.append((x, F.mul(cf, P), a))
                continue
            # P = sum_{c < cstar} prod_h f_h(bit_h(c)), digit DP from the top bit
            P, pref = 0, 1
            for h in range(mu - 1, -1, -1):
                bit = (cstar >> h) & 1
                if bit:
                    low = 1
                    for hh in range(h):
                        low = F.mul(low, f0[hh] ^ f1[hh])
                    P ^= F.mul(F.mul(pref, f0[h]), low)
                    pref = F.mul(pref, f1[h])
                else:
                    pref = F.mul(pref, f0[h])
            if P:
                out.append((x, F.mul(cf, P), a))
            if r:
                out.append((x, F.mul(cf, pref), r))  # pref = eqw_{c*} * basis(c* 2^a')(x)
        return out

    def expand(self, dense, terms, K):
        F = self.F
        out = list(dense) + [0] * (K - len(dense))
        for (x, cf, L) in terms:
            row = self.NB.basis_row(x, L)
            for j in range(L):
                out[j] ^= F.mul(cf, row[j])
        return out

    def decide(self, v, rho, ans):
        F = self.F
        ch = self.unpack(rho)
        run, kp, s2, zs, _ = self.trace(v, rho, ans)
        rb, rt = self.ridx(("bl",)), self.ridx(("term",))
        gam = ch["gam"]
        mup = ans[(rb, self.last.n + self.n2)]
        ua = [ans[(rt, i)] for i in range(self.NS)]
        u2 = [ans[(rt, self.NS + i)] for i in range(self.K2)]
        ok = (F.dot(ua, kp) ^ F.dot(u2, s2)) == (mup ^ F.mul(gam, run))
        for x, zq in zip(ch["Q"][self.S - 1], zs):
            ok &= self.last.enc_at(ua, x) == (ans[(rb, x)] ^ F.mul(gam, zq))
        for x in ch["S2"]:
            ok &= self.c2.enc_at(u2, x) == (ans[(rb, self.last.n + x)] ^ F.mul(gam, ans[(self.r_W2, x)]))
        return ok

    def run(self, v, rho, pf, extra=()):
        ans = {c_: pf[c_[0]][c_[1]] for c_ in self.reads(rho, extra)}
        return self.decide(v, rho, ans), ans


class SMdp(SM):
    """SPEC v3.2 layout: column of level s = (body B_s | kappa_s pads | carried C_s); exact body reshape."""

    def __init__(self, F, NB, inst, stages, code2, t, t2):
        self.F, self.NB, self.inst = F, NB, inst
        self.lm, self.q = inst.lm, inst.q
        self.nmsg1 = inst.q + 3 * self.lm + 1
        self.stages = stages
        st0 = stages[0]
        self.c0, self.m0, self.B0, self.C0 = st0["code"], st0["m"], st0["B"], st0["C"]
        self.L0 = None
        assert self.m0 * (self.B0 + self.C0) >= self.nmsg1 and self.nmsg1 - self.m0 * self.B0 <= self.m0 * self.C0
        for s, st in enumerate(stages):
            B, kap, K = st["B"], st["code"].kappa, st["code"].K
            assert B & (B - 1) == 0 and 1 <= kap <= B and K == B + kap + st["C"]
            if s:
                pv = stages[s - 1]
                assert pv["B"] == st["m"] * B and st["m"] * st["C"] >= pv["code"].K - pv["B"]
        self.S = len(stages)
        self.nmask = sum(2 * st["mu"] for st in self.stages)
        self.mask_off = []
        off = 4
        for st in self.stages:
            self.mask_off.append(off)
            off += 2 * st["mu"]
        self.c2 = code2
        assert code2.K == code2.kappa + 4 + self.nmask
        self.t, self.t2 = t, t2
        self.post = []
        for s, st in enumerate(self.stages):
            self.post += [("sc", s, j) for j in range(1, st["mu"] + 1)]
            if s < self.S - 1:
                self.post.append(("sw", s))
        self.post += [("bl",), ("term",)]
        self.k = self.lm + 4 + len(self.post)
        self.n0, self.n2, self.K0, self.K2 = self.c0.n, code2.n, self.c0.K, code2.K
        self.last = self.stages[-1]["code"]
        self.NS = self.last.K
        self.c1, self.K1, self.n1 = self.c0, self.c0.K, self.c0.n

    def place0(self, msg, pads):
        B, C, m = self.B0, self.C0, self.m0
        body = (list(msg[:m * B]) + [0] * (m * B))[:m * B]
        over = (list(msg[m * B:]) + [0] * (m * C))[:m * C]
        return [body[c * B:(c + 1) * B] + list(pads[c]) + over[c * C:(c + 1) * C] for c in range(m)]

    def f1_matrix(self, w, mk, p1):
        return self.place0(self.msg1(w, mk), p1)

    def sig(self, v, ch, T, U, R):
        save = (self.c1, self.K1)
        flat = Code.__new__(Code)
        flat.kappa, flat.K, flat.layout = 0, self.nmsg1, "pad_first"
        self.c1, self.K1 = flat, self.nmsg1
        s1, s2, mu = Protocol.sigmas(self, v, ch, T, U, R)
        self.c1, self.K1 = save
        return self.place0(s1, [[0] * self.c0.kappa for _ in range(self.m0)]), s2, mu

    def reshape(self, vec, s_next, pads=None):
        st, pv = self.stages[s_next], self.stages[s_next - 1]
        B, C, m, kap, Bp = st["B"], st["C"], st["m"], st["code"].kappa, pv["B"]
        assert len(vec) == pv["code"].K
        body, rest = list(vec[:Bp]), list(vec[Bp:]) + [0] * (m * C - (len(vec) - Bp))
        return [body[c * B:(c + 1) * B] + (list(pads[c]) if pads is not None else [0] * kap) + rest[c * C:(c + 1) * C]
                for c in range(m)]

    def trace(self, v, rho, ans, factored=False):
        F = self.F
        ch = self.unpack(rho)
        R = self.reconstruct(ch, ans)
        T, U = ans[(self.r_TU, 0)], ans[(self.r_TU, 1)]
        s1, s2, mu = self.sig(v, ch, T, U, R)
        run, k = mu, [list(c) for c in s1]
        sig = [list(c) for c in s1]   # dense part: sigma-derived + pad/carried parts of earlier query points
        terms = []                     # (point, coef): coef * (basis_j(point))_{j < B_s} on the body of level s
        fok = True
        ths = []
        for idx, kind in enumerate(self.post):
            r = self.r_post(idx)
            if kind[0] == "sc":
                s = kind[1]
                c0_, c2_ = ans[(r, 0)], ans[(r, 1)]
                c1_ = run ^ c2_
                th = ch["theta"][s][kind[2] - 1]
                run = c0_ ^ F.mul(c1_, th) ^ F.mul(c2_, F.mul(th, th))
                k, sig = fold_cols(F, k, th), fold_cols(F, sig, th)
                ths.append(th)
                continue
            s = kind[1] if kind[0] == "sw" else self.S - 1
            if kind[0] == "term":
                break
            s2 = self.update_s2(s, s2, ths)
            kp = k[0]
            st = self.stages[s]
            if factored:
                fok &= self.expand_dp(sig[0], terms, len(kp), st["B"]) == kp
            zs = [fold_row(F, [ans[c_] for c_ in self.row_cells(s, x)], ths) for x in ch["Q"][s]]
            if kind[0] == "bl":
                return run, kp, s2, zs, fok
            kh = list(kp)
            dense = list(sig[0])
            for x, z, zq in zip(ch["Q"][s], ch["zeta"][s], zs):
                kh = [a_ ^ F.mul(z, b_) for a_, b_ in zip(kh, st["code"].G[x])]
                run ^= F.mul(z, zq)
                terms.append((st["code"].pts[x], z))
                row = st["code"].G[x]
                for j in range(st["B"], len(kp)):
                    dense[j] ^= F.mul(z, row[j])
            k = self.reshape(kh, s + 1)
            sig = self.reshape(dense, s + 1)
            if factored:
                terms = self.fold_terms_dp(terms, s + 1, ch["theta"].get(s + 1, []))
            ths = []
        raise RuntimeError

    def fold_terms_dp(self, terms, s_next, thetas):
        """exact body reshape into m columns of B (a power of two) then fold with all of stage s_next's thetas:
        sum_c eqw(theta)_c basis(c B)(x) = prod_h ((1+theta) + theta What_{log B + h}(x)) (basis_block_factor)."""
        F = self.F
        st = self.stages[s_next]
        mu, abits = st["mu"], st["B"].bit_length() - 1
        out = []
        for (x, cf) in terms:
            P = 1
            for h in range(mu):
                th = thetas[mu - 1 - h]
                P = F.mul(P, (1 ^ th) ^ F.mul(th, self.what(x, abits + h)))
            out.append((x, F.mul(cf, P)))
        return out

    def expand_dp(self, dense, terms, K, B):
        F = self.F
        out = list(dense) + [0] * (K - len(dense))
        for (x, cf) in terms:
            row = self.NB.basis_row(x, B)
            for j in range(B):
                out[j] ^= F.mul(cf, row[j])
        return out


def build_dp(F, NB, rng, inst_tuple, mu0, B0, kappa0, d0, later, t, t2, kappa2=None, d2=None, linear=()):
    """later: [(mu_s, d_s, kappa_s)]; B_s, C_s derived; linear: levels whose code uses the LINEAR domain (control)."""
    inst = inst_tuple[0]
    nmsg1 = inst.q + 3 * inst.lm + 1
    m0 = 1 << mu0
    C0 = -(-max(0, nmsg1 - m0 * B0) // m0)
    off = lambda s, d: 0 if s in linear else NB.beta[d]
    stages = [dict(mu=mu0, m=m0, B=B0, C=C0, code=Code(F, NB, d0, B0 + kappa0 + C0, kappa0, off(0, d0)))]
    for i, (mu, d, kap) in enumerate(later):
        pv = stages[-1]
        m = 1 << mu
        B = pv["B"] // m
        C = -(-(pv["code"].K - pv["B"]) // m)
        stages.append(dict(mu=mu, m=m, B=B, C=C, code=Code(F, NB, d, B + kap + C, kap, off(i + 1, d))))
    nmask = 2 * sum(st["mu"] for st in stages)
    kappa2 = t2 if kappa2 is None else kappa2
    K2 = kappa2 + 4 + nmask
    if d2 is None:
        d2 = max(3, (K2 - 1).bit_length())
    code2 = Code(F, NB, d2, K2, kappa2, NB.beta[d2])
    return SMdp(F, NB, inst, stages, code2, t, t2)


# ----------------------------------------------------------------------------------- ZK harness
class Harness:
    def __init__(self, P, v, rho, extra=(), zero_masks=False, zero_ga=False):
        self.P, self.v, self.rho, self.extra = P, v, rho, extra
        self.zero_masks, self.zero_ga = zero_masks, zero_ga
        self.order = P.reads(rho, extra)
        ch = P.unpack(rho)
        self.rows = []
        for s in range(P.S):
            rr = set(ch["Q"][s])
            r = 1 if s == 0 else P.ridx(("sw", s - 1))
            rr |= {b // P.stages[s]["m"] for (a, b) in extra if a == r}
            self.rows.append(sorted(rr))
        self.s2 = sorted(set(ch["S2"]))

    def ncoins(self):
        P = self.P
        n = 3 * P.lm + 1 + sum(st["m"] * st["code"].kappa for st in P.stages) + P.c2.kappa + P.K2
        n += 0 if self.zero_masks else P.nmask
        n += 0 if self.zero_ga else P.NS
        return n

    def real_vec(self, w, r1, r2, c, seed):
        P = self.P
        it = iter(c)
        co = dict(seed)
        co["mask"] = ([[next(it) for _ in range(3)] for _ in range(P.lm)], next(it))
        co["p"] = [[[next(it) for _ in range(st["code"].kappa)] for _ in range(st["m"])] for st in P.stages]
        co["M"] = [[0 if self.zero_masks else next(it) for _ in range(2 * st["mu"])] for st in P.stages]
        co["p2"] = [next(it) for _ in range(P.c2.kappa)]
        co["ga"] = [0 if self.zero_ga else next(it) for _ in range(P.NS)]
        co["g2"] = [next(it) for _ in range(P.K2)]
        co["r1"], co["r2"] = r1, r2
        pf = P.honest_proof(self.v, w, co, self.rho)
        return [pf[a][b] for (a, b) in self.order]

    def ny(self):
        P = self.P
        nfold = 2 * sum(st["mu"] for st in P.stages)
        return 3 * P.lm + 1 + sum(P.stages[s]["m"] * len(self.rows[s]) for s in range(P.S)) + nfold \
            + len(self.s2) + P.NS + P.K2

    def sim_vec(self, T, U, y):
        P, F = self.P, self.P.F
        lm = P.lm
        it = iter(y)
        Tsc = [next(it) for _ in range(3 * lm + 1)]
        L = P.lens()
        pf = {r: [0] * L[r] for r in L}
        pf[2] = [Tsc[0]]
        for j in range(1, lm + 1):
            pf[P.r_sc(j)] = Tsc[1 + 3 * (j - 1): 1 + 3 * j]
        pf[P.r_TU] = [T, U]
        for s in range(P.S):
            m = P.stages[s]["m"]
            for x in self.rows[s]:
                for c_, cell in zip(range(m), P.row_cells(s, x)):
                    pf[cell[0]][cell[1]] = next(it)
        for idx, kind in enumerate(P.post):
            if kind[0] == "sc":
                pf[P.r_post(idx)] = [next(it), next(it)]
        for x in self.s2:
            pf[P.r_W2][x] = next(it)
        ua = [next(it) for _ in range(P.NS)]
        u2 = [next(it) for _ in range(P.K2)]
        ch = P.unpack(self.rho)
        ans = {c_: pf[c_[0]][c_[1]] for c_ in P.reads(self.rho, self.extra)}
        run, kp, s2, zs, _ = P.trace(self.v, self.rho, ans)
        gam = ch["gam"]
        rb, rt = P.ridx(("bl",)), P.ridx(("term",))
        for x, zq in zip(ch["Q"][P.S - 1], zs):
            pf[rb][x] = P.last.enc_at(ua, x) ^ F.mul(gam, zq)
        for x in self.s2:
            pf[rb][P.last.n + x] = P.c2.enc_at(u2, x) ^ F.mul(gam, pf[P.r_W2][x])
        pf[rb][P.last.n + P.n2] = F.dot(ua, kp) ^ F.dot(u2, s2) ^ F.mul(gam, run)
        pf[rt] = ua + u2
        return [pf[a][b] for (a, b) in self.order]


def compare(P, v, w1, w2, rho, rng, with_sim=True, **kw):
    H = Harness(P, v, rho, **kw)
    seed = P.rand_coins(rng)
    n = H.ncoins()
    i1, L1 = law(P.F, lambda a, b, c: H.real_vec(w1, a, b, c, seed), n, rng, "sm real w1")
    i2, L2 = law(P.F, lambda a, b, c: H.real_vec(w2, a, b, c, seed), n, rng, "sm real w2")
    e12 = i1[0] == i2[0] and L1 == L2
    es = None
    if with_sim:
        iS, LS = law(P.F, lambda a, b, c: H.sim_vec(a, b, c), H.ny(), rng, "sm sim")
        es = iS[0] == i1[0] and LS == L1
    return e12, es, i1[1], i1[2], n


# ----------------------------------------------------------------------------------- builders and formulas
def build(F, NB, rng, inst_tuple, mu0, kappa0, d0, L0, later, t, t2, kappa2=None, d2=None):
    inst, v, w1, w2 = inst_tuple
    code0 = Code(F, NB, d0, kappa0 + L0, kappa0, NB.beta[d0])
    codes = [(mu, Code(F, NB, d, a + kap, kap, NB.beta[d], layout="msg_first")) for (mu, d, a, kap) in later]
    nmask = 2 * (mu0 + sum(mu for (mu, _, _, _) in later))
    kappa2 = t2 if kappa2 is None else kappa2
    K2 = kappa2 + 4 + nmask
    if d2 is None:
        d2 = max(3, (K2 - 1).bit_length())
    code2 = Code(F, NB, d2, K2, kappa2, NB.beta[d2])
    return SM(F, NB, inst, code0, mu0, codes, code2, t, t2)


def formulas(P, rho):
    ch = P.unpack(rho)
    lm = P.lm
    smu = sum(st["mu"] for st in P.stages)
    oracle = P.m0 * P.n0 + P.n2 + sum(st["m"] * st["code"].n for st in P.stages[1:]) + P.last.n + P.n2
    msgs = 3 * lm + 3 + 2 * smu + 1 + P.NS + P.K2
    reads = 3 * lm + 3 + 2 * smu + sum(P.stages[s]["m"] * len(set(ch["Q"][s])) for s in range(P.S)) \
        + 1 + P.NS + P.K2 + len(set(ch["Q"][P.S - 1])) + 2 * len(set(ch["S2"]))
    rounds = lm + 5 + smu + P.S
    return oracle + msgs, reads, rounds


def main():
    rng = random.Random(31337)
    F = GF(8, 0x11B, 3)
    NB = NovelBasis(F, [1 << j for j in range(8)])
    inst = make_instance(F, rng, 2, 3)  # l = 3, N1 = 13

    # ---- SM0: B0 regression
    lm = inst[0].lm
    K1 = 3 + 3 + 3 * lm + 1
    B0 = Protocol(F, inst[0], Code(F, NB, 5, K1, 3, NB.beta[5]), Code(F, NB, 4, 7, 3, NB.beta[4]), 3, 3)
    Pb = build(F, NB, rng, inst, 0, 3, 5, K1 - 3, [], [3], 3, kappa2=3, d2=4)
    same = True
    _, v, w1, w2 = inst
    for pat in ["random", "zero", "random"]:
        rho = B0.rand_rho(rng, pat)
        rho_g = rho[:lm + 4] + [rho[lm + 4], (rho[-1][0], rho[-1][1])]
        coins = B0.rand_coins(rng)
        cg = dict(mask=coins["mask"], p=[[coins["p1"]]], M=[[]], r1=coins["r1"], r2=coins["r2"], p2=coins["p2"],
                  ga=coins["g1"], g2=coins["g2"])
        for w in (w1, w2):
            pf, pg = B0.honest_proof(v, w, coins, rho), Pb.honest_proof(v, w, cg, rho_g)
            same &= set(pf) == set(pg) and all(pf[i] == pg[i] for i in pf)
            d1, a1 = B0.run(v, rho, pf)
            d2_, a2 = Pb.run(v, rho_g, pg)
            same &= d1 and d1 == d2_ and set(a1.items()) == set(a2.items())
    record("SM0 B^sm[(S=1, mu0=0)] reproduces the B0 class: identical strings, answers, decisions", same)

    # ---- SM1: mask lemmas
    ok1 = ok2 = ok3 = True
    for mu in range(1, 5):
        for _ in range(20):
            mc = [rng.randrange(F.q) for _ in range(2 * mu)]
            ok1 &= sum_xor(mask_eval(F, mu, mc, list(b)) for b in itertools.product((0, 1), repeat=mu)) == 0
            th = [rng.randrange(F.q) for _ in range(mu)]
            for j in range(1, mu + 1):
                vals = []
                for Y in (0, 1, 2):
                    vals.append(sum_xor(mask_eval(F, mu, mc, th[:j - 1] + [Y] + list(b))
                                        for b in itertools.product((0, 1), repeat=mu - j)))
                c = interp3(F, vals)
                # SM2: s_j(Y) + Y*R_{j-1} + [j<mu] s_{j+1}(1) + [j=mu] tail
                Rj = 0
                for i in range(1, j):
                    x = th[i - 1]
                    si = F.mul(mc[0], F.mul(x, x) ^ x) if i == 1 else \
                        F.mul(mc[1 + 2 * (i - 2)], x) ^ F.mul(mc[2 + 2 * (i - 2)], F.mul(x, x))
                    for l in range(i + 1, j):
                        si = F.mul(si, th[l - 1])
                    Rj ^= si
                if j == 1:
                    exp = [0, mc[0], mc[0]]
                else:
                    exp = [0, mc[1 + 2 * (j - 2)], mc[2 + 2 * (j - 2)]]
                exp[1] ^= Rj
                if j < mu:
                    exp[0] ^= mc[1 + 2 * (j - 1)] ^ mc[2 + 2 * (j - 1)]
                else:
                    exp[0] ^= mc[-1]
                ok2 &= c == exp
        # SM3: coins -> transmitted (c0, c2) of all rounds: linear, bijective, identical for several challenge vectors
        mats = []
        for th in ([0] * mu, [1] * mu, [rng.randrange(F.q) for _ in range(mu)]):
            cols = []
            for e in range(2 * mu):
                mc = [0] * (2 * mu)
                mc[e] = 1
                obs = []
                for j in range(1, mu + 1):
                    vals = [sum_xor(mask_eval(F, mu, mc, th[:j - 1] + [Y] + list(b))
                                    for b in itertools.product((0, 1), repeat=mu - j)) for Y in (0, 1, 2)]
                    c = interp3(F, vals)
                    obs += [c[0], c[2]]
                cols.append(obs)
            mats.append(cols)
        from g03_spec_check import rank as _rank
        ok3 &= all(mm == mats[0] for mm in mats) and _rank(F, mats[0]) == 2 * mu
    record("SM1 sum-zero mask: sum over cube = 0 (all coins); partial-sum formula SM2; coins->(c0,c2) bijective and "
           "challenge-free (mu=1..4)", ok1 and ok2 and ok3, "sum0=%s formula=%s bijective=%s" % (ok1, ok2, ok3))

    # ---- schedules (GF(2^8); level-0 pad-first; levels >= 1 message-first with aligned high pads)
    scheds = {
        "S=2 (m0=4; m1=2, a=4, kap=2)": dict(mu0=2, kappa0=2, d0=4, L0=4, later=[(1, 3, 4, 2)], t=[2, 2], t2=2),
        "S=3 (m0=4; m1=2,a=4; m2=2,a=4)": dict(mu0=2, kappa0=2, d0=4, L0=4, later=[(1, 3, 4, 2), (1, 3, 4, 2)],
                                                t=[2, 2, 2], t2=2),
        "S=2 (m0=2; m1=4, a=4, kap=2)": dict(mu0=1, kappa0=2, d0=5, L0=7, later=[(2, 3, 4, 2)], t=[2, 2], t2=2),
        "S=1 (m0=4, folds to terminal)": dict(mu0=2, kappa0=2, d0=4, L0=4, later=[], t=[2], t2=2),
    }
    builds = {}
    for name, sp in scheds.items():
        builds[name] = build(F, NB, rng, inst, sp["mu0"], sp["kappa0"], sp["d0"], sp["L0"], sp["later"], sp["t"],
                             sp["t2"])
    ok = tot = 0
    fok = True
    for name, P in builds.items():
        for pat in ["random", "zero", "repeat", "random"]:
            for w in (w1, w2):
                rho = P.rand_rho(rng, pat)
                pf = P.honest_proof(v, w, P.rand_coins(rng), rho)
                Ls = P.lens()
                assert all(len(pf[i]) == Ls[i] for i in pf), name
                d, ans = P.run(v, rho, pf)
                ok += d
                tot += 1
                length, reads, rounds = formulas(P, rho)
                fok &= length == sum(len(pf[i]) for i in pf) and reads == len(ans) and rounds == P.k
    record("SM2 completeness of B^sm[Sigma] (4 schedules x random/zero/repeated x 2 witnesses)", ok == tot,
           "%d/%d" % (ok, tot))
    record("SM3 proof length / distinct reads / rounds = SPEC v3 formulas; rounds = l+5+sum(mu)+S (same as v2)", fok)

    print("SM4: exact law of the complete view (coset method)")
    allz = True
    for name in list(builds)[:3]:
        P = builds[name]
        for pat in ["random", "zero", "repeat"]:
            rho = P.rand_rho(rng, pat)
            e12, es, rk, N, nc = compare(P, v, w1, w2, rho, rng)
            print("    %-36s %-7s reads=%d coins=%d rank=%d real(w1)=real(w2): %s real=sim: %s"
                  % (name, pat, N, nc, rk, e12, es))
            allz &= e12 and es
    record("SM4 small-mask recursive schedules: exact equality real(w1) = real(w2) = simulator", allz)

    # ---- SM5 controls
    P = builds["S=2 (m0=4; m1=2, a=4, kap=2)"]
    res = []
    rho = P.rand_rho(rng)
    sw = P.post.index(("sw", 0))
    rho[lm + 4 + sw] = ((3, 7), rho[lm + 4 + sw][1])            # Q_0 two distinct rows (= kappa0)
    t_i = len(P.post) - 1
    rho[lm + 4 + t_i] = ((1, 5), rho[lm + 4 + t_i][1])          # Q_1 two distinct rows (= kappa1)
    r1 = P.ridx(("sw", 0))
    extra_O1 = tuple((r1, 2 * P.stages[1]["m"] + c) for c in range(P.stages[1]["m"]))   # row 2 of O_1
    extra_W1 = tuple((1, 9 * P.m0 + c) for c in range(P.m0))                           # row 9 of W1
    res.append(("extra O_1 row outside Q_1 (kappa1 = |Q_1|)", compare(P, v, w1, w2, rho, rng, False, extra=extra_O1)[0] is False))
    res.append(("extra W1 row outside Q_0 (kappa0 = |Q_0|)", compare(P, v, w1, w2, rho, rng, False, extra=extra_W1)[0] is False))
    res.append(("no fold masks", compare(P, v, w1, w2, rho, rng, False, zero_masks=True)[0] is False))
    res.append(("no terminal blinder g_a", compare(P, v, w1, w2, rho, rng, False, zero_ga=True)[0] is False))
    Pk = build(F, NB, rng, inst, 2, 2, 4, 4, [(1, 3, 4, 1)], [2, 2], 2)   # kappa1 = 1 < 2 distinct reads
    rk = Pk.rand_rho(rng)
    rk[lm + 4 + len(Pk.post) - 1] = ((1, 5), rk[lm + 4 + len(Pk.post) - 1][1])
    res.append(("kappa1 = 1 < 2 distinct O_1 reads", compare(Pk, v, w1, w2, rk, rng, False)[0] is False))
    for nm, good in res:
        print("    %-52s %s" % (nm, "differ (as expected)" if good else "UNEXPECTED"))
    record("SM5 controls: per-level read budgets bind (intermediate oracles NOT freely readable); masks and the "
           "terminal blinder are load-bearing", all(g for _, g in res))

    part_fold_masked(rng)

    # ---- SM7 factored kernel
    okf = tot = 0
    for later, L0, mu0, t in [([(1, 3, 4, 2), (1, 3, 4, 2)], 4, 2, [2, 2, 2]), ([(2, 3, 4, 2)], 7, 1, [2, 2]),
                              ([(1, 3, 4, 2)], 5, 2, [2, 2])]:
        P = build(F, NB, rng, inst, mu0, 2, 5, L0, later, t, 2)
        for pat in ["random", "zero", "repeat", "random"]:
            rho = P.rand_rho(rng, pat)
            pf = P.honest_proof(v, w1, P.rand_coins(rng), rho)
            d, ans = P.run(v, rho, pf)
            okf += P.trace(v, rho, ans, factored=True)[4] and d
            tot += 1
    record("SM7 two-piece factored (prefix) kernel = dense kernel at every switch and at the terminal "
           "(zero-padded reshape, aligned high pads)", okf == tot, "%d/%d" % (okf, tot))

    part_dp(F, NB, rng, inst)

    bad = [n for n, o in RESULTS if not o]
    print("SUMMARY: " + ("ALL CHECKS PASSED (%d)" % len(RESULTS) if not bad else "FAILED: " + "; ".join(bad)))
    return 0 if not bad else 1


def part_dp(F, NB, rng, inst):
    """SM8-SM11: SPEC v3.2 layout (exact reshape + dense pads; high pads at every level incl. level 0)."""
    _, v, w1, w2 = inst
    lm = inst[0].lm
    scheds = {
        "S=2 (m0=2,B0=4,C0=3 overflow; m1=2)": dict(mu0=1, B0=4, kappa0=2, d0=4, later=[(1, 4, 2)], t=[2, 2]),
        "S=3 (m0=2,B0=8; m1=2; m2=2)": dict(mu0=1, B0=8, kappa0=2, d0=5, later=[(1, 4, 2), (1, 4, 2)], t=[2, 2, 2]),
        "S=3 (m0=4,B0=4; mu1=0; m2=2)": dict(mu0=2, B0=4, kappa0=2, d0=4, later=[(0, 4, 2), (1, 4, 2)], t=[2, 2, 2]),
        "S=1 (m0=4,B0=4, folds to terminal)": dict(mu0=2, B0=4, kappa0=2, d0=4, later=[], t=[2]),
    }
    builds = {nm: build_dp(F, NB, rng, inst, sp["mu0"], sp["B0"], sp["kappa0"], sp["d0"], sp["later"], sp["t"], 2)
              for nm, sp in scheds.items()}
    ok = tot = 0
    fok = True
    for name, P in builds.items():
        for pat in ["random", "zero", "repeat", "random"]:
            for w in (w1, w2):
                rho = P.rand_rho(rng, pat)
                pf = P.honest_proof(v, w, P.rand_coins(rng), rho)
                Ls = P.lens()
                assert all(len(pf[i]) == Ls[i] for i in pf), name
                d, ans = P.run(v, rho, pf)
                ok += d
                tot += 1
                length, reads, rounds = formulas(P, rho)
                fok &= length == sum(len(pf[i]) for i in pf) and reads == len(ans) and rounds == P.k
    record("SM8 v3.2 layout: completeness (4 schedules incl. level-0 overflow, mu_s = 0, S = 1; 4 patterns x 2 "
           "witnesses) and SPEC 12.2 formulas", ok == tot and fok, "%d/%d formulas=%s" % (ok, tot, fok))

    print("SM9: v3.2 layout, exact law of the complete view (coset method; high pads at every level, affine domains)")
    allz = True
    for name in list(builds)[:3]:
        P = builds[name]
        for pat in ["random", "zero", "repeat"]:
            rho = P.rand_rho(rng, pat)
            e12, es, rk, N, nc = compare(P, v, w1, w2, rho, rng)
            print("    %-38s %-7s reads=%d coins=%d rank=%d real(w1)=real(w2): %s real=sim: %s"
                  % (name, pat, N, nc, rk, e12, es))
            allz &= e12 and es
    record("SM9 v3.2 layout: exact equality real(w1) = real(w2) = simulator", allz)

    # ---- SM10 controls
    P = builds["S=2 (m0=2,B0=4,C0=3 overflow; m1=2)"]
    res = []
    rho = P.rand_rho(rng)
    sw = P.post.index(("sw", 0))
    rho[lm + 4 + sw] = ((3, 7), rho[lm + 4 + sw][1])
    t_i = len(P.post) - 1
    rho[lm + 4 + t_i] = ((1, 5), rho[lm + 4 + t_i][1])
    r1 = P.ridx(("sw", 0))
    m1 = P.stages[1]["m"]
    extra_O1 = tuple((r1, 2 * m1 + c) for c in range(m1))
    extra_W1 = tuple((1, 9 * P.m0 + c) for c in range(P.m0))
    res.append(("extra O_1 row outside Q_1 (kappa1 = |Q_1|)",
                compare(P, v, w1, w2, rho, rng, False, extra=extra_O1)[0] is False))
    res.append(("extra W1 row outside Q_0 (kappa0 = |Q_0|)",
                compare(P, v, w1, w2, rho, rng, False, extra=extra_W1)[0] is False))
    res.append(("no fold masks", compare(P, v, w1, w2, rho, rng, False, zero_masks=True)[0] is False))
    res.append(("no terminal blinder g_a", compare(P, v, w1, w2, rho, rng, False, zero_ga=True)[0] is False))
    Pk = build_dp(F, NB, rng, inst, 1, 4, 2, 4, [(1, 4, 1)], [2, 2], 2)          # kappa1 = 1 < 2 distinct reads
    rk = Pk.rand_rho(rng)
    rk[lm + 4 + len(Pk.post) - 1] = ((1, 5), rk[lm + 4 + len(Pk.post) - 1][1])
    res.append(("kappa1 = 1 < 2 distinct O_1 reads", compare(Pk, v, w1, w2, rk, rng, False)[0] is False))
    for lvl in (0, 1):
        Pl = build_dp(F, NB, rng, inst, 1, 4, 2, 4, [(1, 4, 2)], [2, 2], 2, linear=(lvl,))
        rl = Pl.rand_rho(rng)
        if lvl == 0:
            j = lm + 4 + Pl.post.index(("sw", 0))
            rl[j] = ((0, 5), rl[j][1])                       # row 0 = point 0 of the linear domain
        else:
            j = lm + 4 + len(Pl.post) - 1
            rl[j] = ((0, 5), rl[j][1])
        res.append(("LINEAR domain at level %d, query at point 0 (basis(B) = 0 there)" % lvl,
                    compare(Pl, v, w1, w2, rl, rng, False)[0] is False))
    Pa = build_dp(F, NB, rng, inst, 1, 4, 2, 4, [(1, 4, 2)], [2, 2], 2)
    ra = Pa.rand_rho(rng)
    j = lm + 4 + Pa.post.index(("sw", 0))
    ra[j] = ((0, 5), ra[j][1])
    j = lm + 4 + len(Pa.post) - 1
    ra[j] = ((0, 5), ra[j][1])
    pos = compare(Pa, v, w1, w2, ra, rng, True)
    for nm, good in res:
        print("    %-62s %s" % (nm, "differ (as expected)" if good else "UNEXPECTED"))
    print("    %-62s %s" % ("positive: same rows on the AFFINE domain", "equal (as expected)" if pos[0] and pos[1]
                                                                          else "UNEXPECTED"))
    record("SM10 v3.2 layout controls: per-level budgets, masks and blinder load-bearing; the affine domain offset is "
           "privacy-load-bearing for high pads (level 0 and level 1)", all(g for _, g in res) and pos[0] and pos[1])

    # ---- SM11 factored kernel
    okf = tot = 0
    for name in list(builds)[:3]:
        P = builds[name]
        for pat in ["random", "zero", "repeat", "random"]:
            rho = P.rand_rho(rng, pat)
            pf = P.honest_proof(v, w1, P.rand_coins(rng), rho)
            d, ans = P.run(v, rho, pf)
            okf += P.trace(v, rho, ans, factored=True)[4] and d
            tot += 1
    record("SM11 v3.2 kernel: per-point body scalar (product form) + dense pad/carried part = dense kernel at every "
           "switch and at the terminal", okf == tot, "%d/%d" % (okf, tot))


def part_fold_masked(rng):
    """SM6: one masked fold round (mu = 1, 2 columns) over GF(16): G(X) = <F_X,k_X> + M(X) + c' X."""
    F = GF(4, 0x13, 2)
    NB = NovelBasis(F, [1, 2, 4, 8])
    code = Code(F, NB, 3, 2, 0, 8)
    n, K, need = 8, 2, 6
    cws = [(list(m), code.enc(list(m))) for m in itertools.product(range(F.q), repeat=K)]

    def dec_inter(cols):
        found = None
        cands = [[(m, e) for m, e in cws if sum(e[i] == col[i] for i in range(n)) >= need] for col in cols]
        for combo in itertools.product(*cands):
            T = [i for i in range(n) if all(e[i] == col[i] for (m, e), col in zip(combo, cols))]
            if len(T) >= need:
                assert found is None
                found = ([m for m, e in combo], T)
        return found

    def in_code_on(col, T):
        return any(all(e[i] == col[i] for i in T) for _, e in cws)

    viol = 0
    cause = Counter()
    for trial in range(500):
        mode = trial % 3
        lo_m, hi_m = [rng.randrange(F.q) for _ in range(K)], [rng.randrange(F.q) for _ in range(K)]
        lo, hi = code.enc(lo_m), code.enc(hi_m)
        th0 = rng.randrange(1, F.q)
        if mode == 1:
            for _ in range(rng.choice([1, 2, 3, 4])):
                x = rng.randrange(n)
                lo[x] ^= rng.randrange(F.q)
                hi[x] ^= rng.randrange(F.q)
        elif mode == 2:
            err = [0] * n
            for x in rng.sample(range(n), rng.choice([3, 4, 5])):
                err[x] = rng.randrange(1, F.q)
            f = F.mul(1 ^ th0, F.inv(th0))
            lo = [a ^ e for a, e in zip(lo, err)]
            hi = [a ^ F.mul(f, e) for a, e in zip(hi, err)]
        kern = [[rng.randrange(F.q) for _ in range(K)] for _ in range(2)]
        mc = [rng.randrange(F.q), rng.randrange(F.q)]          # mu = 1: m1, tail (decoded from W2)
        cpr = rng.randrange(F.q)                               # decoded hidden constant c'
        run = rng.randrange(F.q)
        Mx = lambda X: mask_eval(F, 1, mc, [X])
        d0 = dec_inter([lo, hi])
        prev = d0 is not None and (F.dot(d0[0][0], kern[0]) ^ F.dot(d0[0][1], kern[1]) ^ Mx(0) ^ Mx(1) ^ cpr) == run
        hstar = None
        if d0 is not None:
            vl, vh = d0[0]
            pts = []
            for Y in (0, 1, 2):
                vy = [a ^ F.mul(Y, a ^ b) for a, b in zip(vl, vh)]
                ky = [a ^ F.mul(Y, a ^ b) for a, b in zip(kern[0], kern[1])]
                pts.append(F.dot(vy, ky) ^ Mx(Y) ^ F.mul(cpr, Y))
            hstar = interp3(F, pts)
        c2 = rng.randrange(F.q)
        c0 = rng.randrange(F.q)
        if mode == 2:
            fold0 = [a ^ F.mul(th0, a ^ b) for a, b in zip(lo, hi)]
            df0 = dec_inter([fold0])
            if df0 is not None:
                kf0 = [a ^ F.mul(th0, a ^ b) for a, b in zip(kern[0], kern[1])]
                val = F.dot(df0[0][0], kf0) ^ Mx(th0) ^ F.mul(cpr, th0)
                c0 = val ^ F.mul(run ^ c2, th0) ^ F.mul(c2, F.mul(th0, th0))
        elif hstar is not None and rng.random() < 0.5:
            tgt = rng.randrange(F.q)
            hs = hstar[0] ^ F.mul(hstar[1], tgt) ^ F.mul(hstar[2], F.mul(tgt, tgt))
            c0 = hs ^ F.mul(run ^ c2, tgt) ^ F.mul(c2, F.mul(tgt, tgt))
        c1 = run ^ c2
        for th in range(F.q):
            fold = [a ^ F.mul(th, a ^ b) for a, b in zip(lo, hi)]
            kf = [a ^ F.mul(th, a ^ b) for a, b in zip(kern[0], kern[1])]
            df = dec_inter([fold])
            h_th = c0 ^ F.mul(c1, th) ^ F.mul(c2, F.mul(th, th))
            nxt = df is not None and (F.dot(df[0][0], kf) ^ Mx(th) ^ F.mul(cpr, th)) == h_th
            if nxt and not prev:
                mca = False
                if df is not None:
                    T = df[1]
                    mca = not (in_code_on(lo, T) and in_code_on([a ^ b for a, b in zip(lo, hi)], T))
                root = False
                if hstar is not None:
                    hs = hstar[0] ^ F.mul(hstar[1], th) ^ F.mul(hstar[2], F.mul(th, th))
                    root = hs == h_th and [c0, c1, c2] != hstar
                cause["mca"] += mca
                cause["root"] += root and not mca
                if not (mca or root):
                    viol += 1
    record("SM6 masked fold round (sum-zero mask + hidden constant): [!D_{j-1} & D_j] subset MCA u {root}",
           viol == 0 and cause["mca"] > 0 and cause["root"] > 0,
           "violations=%d over 500 families x 16 theta; MCA=%d root=%d" % (viol, cause["mca"], cause["root"]))


if __name__ == "__main__":
    sys.exit(main())
