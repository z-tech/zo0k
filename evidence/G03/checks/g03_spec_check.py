"""G03 computational checks of the FROZEN construction in evidence/G03/SPEC.md.

Stdlib only, deterministic (fixed seeds).  Run:  python3 -I evidence/G03/checks/g03_spec_check.py
This file shares no code with the G02 worker/reviewer scripts.  It implements the SPEC formulas
literally: novel-basis Reed-Solomon codes (LCH14 subspace polynomials) on affine cosets with the
PAD-FIRST layout (pads at basis indices 0..kappa-1, message after them), the pow2Size row layout,
the suffix-selector mask, compressed cubic rounds, the hidden product gadget, the batched hidden
linear claim, full blinders, with-replacement queries and the non-adaptive read program.

Sections
  C  completeness (honest prover, verifier as an explicit read program), several challenge patterns
  I  algebraic identities, including SOUNDNESS-DIRECTION identities for arbitrary (decoded) values
  Q  read-set / query-count formula
  K  code facts used by the spec (encoder rank, pad-map surjectivity incl. 0 in domain, MDS distance)
  Z  exact law of the complete verifier view (coset method): real(w1) = real(w2) = simulator
  N  negative / positive controls for the leakage ledger (C1, C2-layout, never-reveal list)
  S  soundness event-inclusion checks for the gamma round and the query round (two codes), GF(16)
"""
import itertools
import random
import sys
from collections import Counter

RESULTS = []


def record(name, ok, detail=""):
    RESULTS.append((name, ok))
    print(("  [PASS] " if ok else "  [FAIL] ") + name + ((" -- " + detail) if detail else ""))
    sys.stdout.flush()


# =====================================================================================
# GF(2^m)
# =====================================================================================
class GF:
    def __init__(self, m, modulus, gen):
        self.m, self.q, self.mod = m, 1 << m, modulus
        exp = [0] * (2 * self.q)
        log = [0] * self.q
        x = 1
        for i in range(self.q - 1):
            exp[i] = x
            log[x] = i
            x = self._slow_mul(x, gen)
        assert x == 1 and len(set(exp[: self.q - 1])) == self.q - 1, "generator not primitive"
        for i in range(self.q - 1, 2 * self.q):
            exp[i] = exp[i - (self.q - 1)]
        self.exp, self.log = exp, log
        self.MT = [[0] * self.q for _ in range(self.q)]
        for a in range(1, self.q):
            for b in range(1, self.q):
                self.MT[a][b] = exp[log[a] + log[b]]

    def _slow_mul(self, a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a & self.q:
                a ^= self.mod
        return r

    def mul(self, a, b):
        return self.MT[a][b]

    def inv(self, a):
        assert a != 0
        return self.exp[(self.q - 1) - self.log[a]]

    def pw(self, a, e):
        r = 1
        for _ in range(e):
            r = self.MT[r][a]
        return r

    def dot(self, u, v):
        MT = self.MT
        s = 0
        for a, b in zip(u, v):
            s ^= MT[a][b]
        return s


# =====================================================================================
# Novel basis (LCH14) and codes
# =====================================================================================
class NovelBasis:
    def __init__(self, F, beta):
        self.F, self.beta = F, beta
        self.Wb = [self.W(j, beta[j]) for j in range(len(beta))]
        assert all(x != 0 for x in self.Wb), "normalizer vanishes"

    def W(self, j, x):
        F = self.F
        val = x
        for i in range(j):
            val = F.mul(val, val ^ self.W(i, self.beta[i]))
        return val

    def W_all(self, x, upto):
        F = self.F
        out, val = [], x
        for i in range(upto):
            out.append(val)
            val = F.mul(val, val ^ self.Wb[i])
        return out

    def basis_row(self, x, K):
        """[basis(i)(x) for i < K];  basis(i) = prod_{bit j of i} W_j(x)/W_j(beta_j)."""
        F = self.F
        nbits = max(1, (K - 1).bit_length())
        Ws = self.W_all(x, nbits)
        hat = [F.mul(Ws[j], F.inv(self.Wb[j])) for j in range(nbits)]
        row = []
        for i in range(K):
            r = 1
            for j in range(nbits):
                if (i >> j) & 1:
                    r = F.mul(r, hat[j])
            row.append(r)
        return row


class Code:
    """RS code in the novel basis on L = offset + span(beta_0..beta_{d-1}); position s -> point."""

    def __init__(self, F, NB, d, K, kappa, offset, layout="pad_first"):
        self.F, self.d, self.n, self.K, self.kappa = F, d, 1 << d, K, kappa
        self.pts = []
        for s in range(self.n):
            x = offset
            for j in range(d):
                if (s >> j) & 1:
                    x ^= NB.beta[j]
            self.pts.append(x)
        assert len(set(self.pts)) == self.n
        self.G = [NB.basis_row(x, K) for x in self.pts]
        self.layout = layout

    def coeffs(self, pad, msg):
        assert len(pad) == self.kappa and len(pad) + len(msg) == self.K
        if self.layout == "pad_first":
            return list(pad) + list(msg)
        return list(msg) + list(pad)  # msg_first: pads at the (unaligned) top indices

    def pad_index(self, j):
        return j if self.layout == "pad_first" else self.K - self.kappa + j

    def msg_index(self, i):
        return self.kappa + i if self.layout == "pad_first" else i

    def enc(self, c):
        return [self.F.dot(row, c) for row in self.G]

    def enc_at(self, c, s):
        return self.F.dot(self.G[s], c)


def rank(F, rows):
    rows = [list(r) for r in rows]
    if not rows:
        return 0
    ncol = len(rows[0])
    r = 0
    for c in range(ncol):
        piv = None
        for i in range(r, len(rows)):
            if rows[i][c]:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        iv = F.inv(rows[r][c])
        rows[r] = [F.mul(iv, a) for a in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [a ^ F.mul(f, b) for a, b in zip(rows[i], rows[r])]
        r += 1
        if r == len(rows):
            break
    return r


# =====================================================================================
# R1CS instance (square system over Fin p (+) Fin q), pow2Size row layout
# =====================================================================================
def clog2(n):
    k = 0
    while (1 << k) < n:
        k += 1
    return k


def bits(r, l):
    return [(r >> i) & 1 for i in range(l)]


def eqf(F, b, X):
    """eq(b, X) = prod_l (b_l X_l + (1+b_l)(1+X_l)) in characteristic two."""
    r = 1
    for bl, xl in zip(b, X):
        r = F.mul(r, F.mul(bl, xl) ^ F.mul(1 ^ bl, 1 ^ xl))
    return r


class R1CS:
    def __init__(self, F, p, q, A, B, C):
        self.F, self.p, self.q, self.A, self.B, self.C = F, p, q, A, B, C
        self.N = p + q
        self.lm = clog2(self.N)
        assert self.lm >= 1, "admissibility p+q>=2"

    def mz(self, M, v, w):
        z = list(v) + list(w)
        return [self.F.dot(M[i], z) for i in range(self.N)]

    def rowvec(self, M, v, w):
        """padded row vector y in F^{2^lm}: rows >= p+q are zero rows."""
        y = self.mz(M, v, w)
        return y + [0] * ((1 << self.lm) - self.N)

    def mle(self, y, X):
        F = self.F
        s = 0
        for r, yr in enumerate(y):
            if yr:
                s ^= F.mul(eqf(F, bits(r, self.lm), X), yr)
        return s

    def sat(self, v, w):
        F = self.F
        a, b, c = self.mz(self.A, v, w), self.mz(self.B, v, w), self.mz(self.C, v, w)
        return all(F.mul(a[i], b[i]) == c[i] for i in range(self.N))

    def rowcomb(self, M, alpha):
        """r_M(alpha)_j = sum_{rows r < p+q} eq(bits(r), alpha) M[r][j];  returns (pub, wit)."""
        F = self.F
        r = [0] * self.N
        for i in range(self.N):
            e = eqf(F, bits(i, self.lm), alpha)
            if e:
                for j in range(self.N):
                    r[j] ^= F.mul(e, M[i][j])
        return r[: self.p], r[self.p:]

    def rowcomb_pow2(self, M, alpha, v, w):
        """Same value via F03 pow2Size padded matrices (columns padded too): <r_pad, z_pad>."""
        F = self.F
        lw = clog2(max(self.p, self.q))
        nx = 1 << lw
        n = 2 * nx
        Mp = [[0] * n for _ in range(1 << self.lm)]
        for i in range(self.N):
            for j in range(self.N):
                col = j if j < self.p else nx + (j - self.p)
                Mp[i][col] = M[i][j]
        zp = list(v) + [0] * (nx - self.p) + list(w) + [0] * (nx - self.q)
        rp = [0] * n
        for i in range(1 << self.lm):
            e = eqf(F, bits(i, self.lm), alpha)
            for j in range(n):
                rp[j] ^= F.mul(e, Mp[i][j])
        return F.dot(rp, zp)


def make_instance(F, rng, p, q):
    """Dense random square R1CS (z = (1, x.., w..)) satisfied by two different witnesses."""
    N = p + q
    v = [1] + [rng.randrange(F.q) for _ in range(p - 1)]
    while True:
        w1 = [rng.randrange(F.q) for _ in range(q)]
        w2 = [rng.randrange(F.q) for _ in range(q)]
        if w1[0] != w2[0]:
            break
    z1, z2 = v + w1, v + w2
    A = [[rng.randrange(F.q) for _ in range(N)] for _ in range(N)]
    B = [[rng.randrange(F.q) for _ in range(N)] for _ in range(N)]
    C = [[0] * N for _ in range(N)]
    j1 = p  # first witness column, w1[0] != w2[0]
    det = z1[0] ^ 0  # placeholder, solved below
    for i in range(N):
        t1 = F.mul(F.dot(A[i], z1), F.dot(B[i], z1))
        t2 = F.mul(F.dot(B[i], z2), F.dot(A[i], z2))
        row = [rng.randrange(F.q) for _ in range(N)]
        row[0] = 0
        row[j1] = 0
        r1 = t1 ^ F.dot(row, z1)  # need row[0]*1 + row[j1]*w1[0] = r1
        r2 = t2 ^ F.dot(row, z2)  # need row[0]*1 + row[j1]*w2[0] = r2
        det = w1[0] ^ w2[0]
        cj = F.mul(r1 ^ r2, F.inv(det))
        row[j1] = cj
        row[0] = r1 ^ F.mul(cj, w1[0])
        C[i] = row
    inst = R1CS(F, p, q, A, B, C)
    assert inst.sat(v, w1) and inst.sat(v, w2)
    return inst, v, w1, w2


# =====================================================================================
# The frozen protocol
# =====================================================================================
class Protocol:
    def __init__(self, F, inst, code1, code2, t1, t2):
        self.F, self.inst, self.c1, self.c2, self.t1, self.t2 = F, inst, code1, code2, t1, t2
        self.lm = inst.lm
        self.q = inst.q
        self.nmsg1 = inst.q + 3 * self.lm + 1
        assert code1.K == code1.kappa + self.nmsg1 and code2.K == code2.kappa + 4
        self.k = self.lm + 6
        self.n1, self.n2, self.K1, self.K2 = code1.n, code2.n, code1.K, code2.K

    # ---------------- round / challenge layout (1-based rounds) ----------------
    def r_sc(self, j):
        return 2 + j  # j = 1..lm

    @property
    def r_W2(self):
        return self.lm + 3

    @property
    def r_TU(self):
        return self.lm + 4

    @property
    def r_G(self):
        return self.lm + 5

    @property
    def r_u(self):
        return self.lm + 6

    def lens(self):
        L = {1: self.n1, 2: 1}
        for j in range(1, self.lm + 1):
            L[self.r_sc(j)] = 3
        L[self.r_W2] = self.n2
        L[self.r_TU] = 2
        L[self.r_G] = self.n1 + self.n2 + 1
        L[self.r_u] = self.K1 + self.K2
        return L

    def unpack(self, rho):
        """rho: list of k challenges (rho[0] = rho_1)."""
        lm = self.lm
        return dict(tau=rho[0], eps=rho[1], alpha=[rho[1 + j] for j in range(1, lm + 1)],
                    lam=rho[lm + 2], eta=rho[lm + 3], gam=rho[lm + 4], S1=rho[lm + 5][0],
                    S2=rho[lm + 5][1])

    # ---------------- polynomials ----------------
    def mask_eval(self, mk, X):
        """M(X) = tail + sum_j s_j(X_j) prod_{l>j} X_l,  s_j(Y) = m_{j,1}Y + m_{j,2}Y^2 + m_{j,3}Y^3."""
        F = self.F
        m, tail = mk
        tot = tail
        for j in range(self.lm):
            x = X[j]
            s = F.mul(m[j][0], x) ^ F.mul(m[j][1], F.mul(x, x)) ^ F.mul(m[j][2], F.mul(x, F.mul(x, x)))
            for l in range(j + 1, self.lm):
                s = F.mul(s, X[l])
            tot ^= s
        return tot

    def P_eval(self, v, w, tau, X, rows=None):
        F, inst = self.F, self.inst
        if rows is None:
            rows = (inst.rowvec(inst.A, v, w), inst.rowvec(inst.B, v, w), inst.rowvec(inst.C, v, w))
        a, b, c = (inst.mle(y, X) for y in rows)
        return F.mul(eqf(F, tau, X), F.mul(a, b) ^ c)

    def Q_eval(self, v, w, mk, tau, eps, X, rows=None):
        return self.F.mul(eps, self.P_eval(v, w, tau, X, rows)) ^ self.mask_eval(mk, X)

    def round_poly(self, v, w, mk, tau, eps, alpha_prefix, rows):
        """coefficients (c0..c3) of h_j(Y) = sum_{b} Q(alpha_<j, Y, b), by evaluation + interpolation."""
        F = self.F
        j = len(alpha_prefix)  # binds coordinate j (0-based)
        free = self.lm - j - 1
        ys = [0, 1, 2, 3]
        vals = []
        for y in ys:
            s = 0
            for b in itertools.product((0, 1), repeat=free):
                X = list(alpha_prefix) + [y] + list(b)
                s ^= self.Q_eval(v, w, mk, tau, eps, X, rows)
            vals.append(s)
        return interp4(F, ys, vals)

    # ---------------- coins ----------------
    def rand_coins(self, rng):
        F = self.F
        R = lambda: rng.randrange(F.q)
        m = [[R(), R(), R()] for _ in range(self.lm)]
        return dict(mask=(m, R()), p1=[R() for _ in range(self.c1.kappa)], r1=R(), r2=R(),
                    p2=[R() for _ in range(self.c2.kappa)], g1=[R() for _ in range(self.K1)],
                    g2=[R() for _ in range(self.K2)])

    # ---------------- message vectors ----------------
    def msg1(self, w, mk):
        m, tail = mk
        out = list(w)
        for j in range(self.lm):
            out += m[j]
        return out + [tail]

    def f1(self, w, mk, p1):
        return self.c1.coeffs(p1, self.msg1(w, mk))

    def abc(self, v, w, alpha):
        inst, F = self.inst, self.F
        out = []
        for M in (inst.A, inst.B, inst.C):
            rp, rw = inst.rowcomb(M, alpha)
            out.append((F.dot(rp, v), F.dot(rw, w)))
        return out  # [(a_pub, a_w), (b_pub, b_w), (c_pub, c_w)]

    def sigmas(self, v, ch, T, U, R):
        """sigma1 (len K1), sigma2 (len K2), mu  -- SPEC section 5 formulas."""
        F, inst, lm = self.F, self.inst, self.lm
        tau, eps, alpha, lam, eta = ch["tau"], ch["eps"], ch["alpha"], ch["lam"], ch["eta"]
        E = eqf(F, tau, alpha)
        eE = F.mul(eps, E)
        lam2, eta2 = F.mul(lam, lam), F.mul(eta, eta)
        (rAp, rAw), (rBp, rBw), (rCp, rCw) = (inst.rowcomb(M, alpha) for M in (inst.A, inst.B, inst.C))
        s1 = [0] * self.K1
        for i in range(self.q):
            val = F.mul(lam, rAw[i]) ^ F.mul(F.mul(eta, lam), rBw[i]) ^ F.mul(F.mul(eta2, F.mul(lam2, eE)), rCw[i])
            s1[self.c1.msg_index(i)] = val
        for j in range(lm):
            suf = 1
            for l in range(j + 1, lm):
                suf = F.mul(suf, alpha[l])
            for e in range(1, 4):
                s1[self.c1.msg_index(self.q + 3 * j + (e - 1))] = F.mul(F.mul(eta2, lam2), F.mul(F.pw(alpha[j], e), suf))
        s1[self.c1.msg_index(self.q + 3 * lm)] = F.mul(eta2, lam2)
        s2 = [0] * self.K2
        s2[self.c2.msg_index(0)] = 1
        s2[self.c2.msg_index(1)] = eta
        s2[self.c2.msg_index(2)] = F.mul(eta2, eE)
        s2[self.c2.msg_index(3)] = F.mul(eta2, F.mul(eE, lam))
        apub, bpub, cpub = F.dot(rAp, v), F.dot(rBp, v), F.dot(rCp, v)
        mu = T ^ F.mul(lam, apub) ^ F.mul(eta, U ^ F.mul(lam, bpub)) ^ F.mul(
            eta2, F.mul(lam2, R) ^ F.mul(eE, F.mul(T, U)) ^ F.mul(F.mul(lam2, eE), cpub))
        return s1, s2, mu

    # ---------------- causal honest prover: message of round i from (rho_1..rho_{i-1}) ----------------
    def prover_round(self, v, w, coins, i, prefix):
        F, lm = self.F, self.lm
        assert len(prefix) == i - 1
        mk = coins["mask"]
        rows = (self.inst.rowvec(self.inst.A, v, w), self.inst.rowvec(self.inst.B, v, w),
                self.inst.rowvec(self.inst.C, v, w))
        if i == 1:
            return self.c1.enc(self.f1(w, mk, coins["p1"]))
        if i == 2:
            m, _ = mk
            return [m[0][0] ^ m[0][1] ^ m[0][2]]  # mu~ = s_1(1)
        tau, eps = prefix[0], prefix[1]
        if 3 <= i <= lm + 2:
            j = i - 2
            alpha_prefix = [prefix[1 + jj] for jj in range(1, j)]
            c = self.round_poly(v, w, mk, tau, eps, alpha_prefix, rows)
            return [c[0], c[2], c[3]]
        alpha = [prefix[1 + jj] for jj in range(1, lm + 1)]
        (ap, aw), (bp, bw), (cp, cw) = self.abc(v, w, alpha)
        a, b = ap ^ aw, bp ^ bw
        r1, r2 = coins["r1"], coins["r2"]
        aux = [r1, r2, F.mul(r1, r2), F.mul(r1, b) ^ F.mul(r2, a)]
        f2 = self.c2.coeffs(coins["p2"], aux)
        if i == self.r_W2:
            return self.c2.enc(f2)
        lam = prefix[lm + 2]
        T, U = r1 ^ F.mul(lam, a), r2 ^ F.mul(lam, b)
        if i == self.r_TU:
            return [T, U]
        f1 = self.f1(w, mk, coins["p1"])
        if i == self.r_G:
            eta = prefix[lm + 3]
            R = self.Q_eval(v, w, mk, tau, eps, alpha, rows)  # honest R = Q(alpha)
            ch = dict(tau=tau, eps=eps, alpha=alpha, lam=lam, eta=eta)
            s1, s2, _ = self.sigmas(v, ch, T, U, R)
            mup = F.dot(coins["g1"], s1) ^ F.dot(coins["g2"], s2)
            return self.c1.enc(coins["g1"]) + self.c2.enc(coins["g2"]) + [mup]
        if i == self.r_u:
            gam = prefix[lm + 4]
            u1 = [g ^ F.mul(gam, f) for g, f in zip(coins["g1"], f1)]
            u2 = [g ^ F.mul(gam, f) for g, f in zip(coins["g2"], f2)]
            return u1 + u2
        raise ValueError(i)

    def honest_proof(self, v, w, coins, rho):
        return {i: self.prover_round(v, w, coins, i, rho[: i - 1]) for i in range(1, self.k + 1)}

    # ---------------- verifier: fixed non-adaptive read program + decision ----------------
    def reads(self, rho, extra=()):
        ch = self.unpack(rho)
        lm = self.lm
        R = [(2, 0)]
        for j in range(1, lm + 1):
            R += [(self.r_sc(j), 0), (self.r_sc(j), 1), (self.r_sc(j), 2)]
        R += [(self.r_TU, 0), (self.r_TU, 1), (self.r_G, self.n1 + self.n2)]
        R += [(self.r_u, i) for i in range(self.K1 + self.K2)]
        for s in ch["S1"]:
            R += [(1, s), (self.r_G, s)]
        for s in ch["S2"]:
            R += [(self.r_W2, s), (self.r_G, self.n1 + s)]
        R += list(extra)
        out, seen = [], set()
        for c in R:  # QueryAnswers: one entry per distinct (string, position)
            if c not in seen:
                seen.add(c)
                out.append(c)
        return out

    def run(self, v, rho, pf, extra=()):
        ans = {c: pf[c[0]][c[1]] for c in self.reads(rho, extra)}
        return self.decide(v, rho, ans), ans

    def reconstruct(self, ch, ans):
        F = self.F
        run = ans[(2, 0)]  # run_0 = eps*0 + mu~
        for j in range(1, self.lm + 1):
            c0, c2, c3 = (ans[(self.r_sc(j), t)] for t in range(3))
            c1 = run ^ c2 ^ c3
            x = ch["alpha"][j - 1]
            run = c0 ^ F.mul(c1, x) ^ F.mul(c2, F.mul(x, x)) ^ F.mul(c3, F.mul(x, F.mul(x, x)))
        return run  # R

    def decide(self, v, rho, ans):
        F = self.F
        ch = self.unpack(rho)
        R = self.reconstruct(ch, ans)
        T, U = ans[(self.r_TU, 0)], ans[(self.r_TU, 1)]
        s1, s2, mu = self.sigmas(v, ch, T, U, R)
        mup = ans[(self.r_G, self.n1 + self.n2)]
        u1 = [ans[(self.r_u, i)] for i in range(self.K1)]
        u2 = [ans[(self.r_u, self.K1 + i)] for i in range(self.K2)]
        gam = ch["gam"]
        ok = (F.dot(u1, s1) ^ F.dot(u2, s2)) == (mup ^ F.mul(gam, mu))
        for s in ch["S1"]:
            ok &= self.c1.enc_at(u1, s) == (ans[(self.r_G, s)] ^ F.mul(gam, ans[(1, s)]))
        for s in ch["S2"]:
            ok &= self.c2.enc_at(u2, s) == (ans[(self.r_G, self.n1 + s)] ^ F.mul(gam, ans[(self.r_W2, s)]))
        return ok

    def rand_rho(self, rng, pattern="random"):
        F, lm = self.F, self.lm
        R = lambda: rng.randrange(F.q)
        tau = [R() for _ in range(lm)]
        rho = [tau, R()] + [R() for _ in range(lm)] + [R(), R(), R()]
        S1 = tuple(rng.randrange(self.n1) for _ in range(self.t1))
        S2 = tuple(rng.randrange(self.n2) for _ in range(self.t2))
        rho.append((S1, S2))
        if pattern == "zero":
            rho = [[0] * lm, 0] + [0] * lm + [0, 0, 0, ((0,) * self.t1, (0,) * self.t2)]
        elif pattern == "one":
            rho = [[1] * lm, 1] + [1] * lm + [1, 1, 1, rho[-1]]
        elif pattern == "lam0":
            rho[lm + 2] = 0
        elif pattern == "E0gam0":  # eq(tau, alpha) = 0 via tau_0 = 0, alpha_1 = 1; gamma = 0
            rho[0][0] = 0
            rho[2] = 1
            rho[lm + 4] = 0
        elif pattern == "eps0alpha0":
            rho[1] = 0
            for j in range(lm):
                rho[2 + j] = 0
        elif pattern == "eta0":
            rho[lm + 3] = 0
        elif pattern == "repeat":
            S1 = (S1[0],) * self.t1
            S2 = (S2[0],) * (self.t2 - 1) + (S2[-1],)
            rho[-1] = (S1, S2)
        return rho


def interp4(F, xs, ys):
    """coefficients of the unique degree<=3 polynomial through 4 points (Gaussian elimination)."""
    M = [[F.pw(x, e) for e in range(4)] + [y] for x, y in zip(xs, ys)]
    for c in range(4):
        piv = next(i for i in range(c, 4) if M[i][c])
        M[c], M[piv] = M[piv], M[c]
        iv = F.inv(M[c][c])
        M[c] = [F.mul(iv, a) for a in M[c]]
        for i in range(4):
            if i != c and M[i][c]:
                f = M[i][c]
                M[i] = [a ^ F.mul(f, b) for a, b in zip(M[i], M[c])]
    return [M[i][4] for i in range(4)]


# =====================================================================================
# Exact-law machinery (coset method)
# =====================================================================================
def rref_basis(F, vecs):
    rows = []
    pivots = []
    for v in vecs:
        v = list(v)
        for r, pc in zip(rows, pivots):
            if v[pc]:
                f = v[pc]
                v = [a ^ F.mul(f, b) for a, b in zip(v, r)]
        pc = next((i for i, a in enumerate(v) if a), None)
        if pc is None:
            continue
        iv = F.inv(v[pc])
        v = [F.mul(iv, a) for a in v]
        for idx, (r, rp) in enumerate(zip(rows, pivots)):
            if r[pc]:
                f = r[pc]
                rows[idx] = [a ^ F.mul(f, b) for a, b in zip(r, v)]
        rows.append(v)
        pivots.append(pc)
    order = sorted(range(len(rows)), key=lambda i: pivots[i])
    return [rows[i] for i in order], [pivots[i] for i in order]


def reduce_mod(F, rows, pivots, v):
    v = list(v)
    for r, pc in zip(rows, pivots):
        if v[pc]:
            f = v[pc]
            v = [a ^ F.mul(f, b) for a, b in zip(v, r)]
    return v


def vsub(u, v):
    return [a ^ b for a, b in zip(u, v)]


def law(F, fun, ncoins, rng, label):
    """fun(r1, r2, c) -> view vector; affine in c (linear part independent of r1,r2), bilinear in (r1,r2).
    Returns (image basis, Counter of canonical coset reps over all (r1,r2) in F^2)."""
    zero = [0] * ncoins
    base = fun(0, 0, zero)
    cols = []
    for i in range(ncoins):
        e = list(zero)
        e[i] = 1
        cols.append(vsub(fun(0, 0, e), base))
    # affine-model verification at random points (linear part independent of (r1,r2))
    for _ in range(4):
        r1, r2 = rng.randrange(F.q), rng.randrange(F.q)
        c = [rng.randrange(F.q) for _ in range(ncoins)]
        lin = [0] * len(base)
        for ci, col in zip(c, cols):
            if ci:
                lin = [a ^ F.mul(ci, b) for a, b in zip(lin, col)]
        pred = [a ^ b for a, b in zip(fun(r1, r2, zero), lin)]
        assert pred == fun(r1, r2, c), "affine model failed: " + label
    B0 = base
    B1 = vsub(fun(1, 0, zero), B0)
    B2 = vsub(fun(0, 1, zero), B0)
    B3 = vsub(vsub(vsub(fun(1, 1, zero), B0), B1), B2)
    for _ in range(4):
        r1, r2 = rng.randrange(F.q), rng.randrange(F.q)
        pred = [a ^ F.mul(r1, b) ^ F.mul(r2, c) ^ F.mul(F.mul(r1, r2), d) for a, b, c, d in zip(B0, B1, B2, B3)]
        assert pred == fun(r1, r2, zero), "bilinear model failed: " + label
    rows, piv = rref_basis(F, cols)
    red = [reduce_mod(F, rows, piv, X) for X in (B0, B1, B2, B3)]
    keep = [i for i in range(len(base)) if i not in set(piv)]
    R0, R1, R2, R3 = ([X[i] for i in keep] for X in red)
    MT = F.MT
    cnt = Counter()
    for r1 in range(F.q):
        m1 = MT[r1]
        t01 = [a ^ m1[b] for a, b in zip(R0, R1)]
        for r2 in range(F.q):
            m2 = MT[r2]
            m12 = MT[MT[r1][r2]]
            cnt[tuple(a ^ m2[c] ^ m12[d] for a, c, d in zip(t01, R2, R3))] += 1
    return (tuple(map(tuple, rows)), len(rows), len(base)), cnt


class ZKHarness:
    """Real view vector and simulator view vector, both in the same canonical read order."""

    def __init__(self, P, v, rho, extra=(), reveal=()):
        self.P, self.v, self.rho = P, v, rho
        self.extra, self.reveal = extra, reveal
        self.order = P.reads(rho, extra)

    def real_vec(self, w, r1, r2, c, seed_coins):
        P = self.P
        coins = dict(seed_coins)
        lm, K1, K2 = P.lm, P.K1, P.K2
        k1, k2 = P.c1.kappa, P.c2.kappa
        it = iter(c)
        m = [[next(it) for _ in range(3)] for _ in range(lm)]
        tail = next(it)
        coins["mask"] = (m, tail)
        coins["p1"] = [next(it) for _ in range(k1)]
        coins["p2"] = [next(it) for _ in range(k2)]
        coins["g1"] = [next(it) for _ in range(K1)]
        coins["g2"] = [next(it) for _ in range(K2)]
        coins["r1"], coins["r2"] = r1, r2
        pf = P.honest_proof(self.v, w, coins, self.rho)
        vec = [pf[a][b] for (a, b) in self.order]
        vec += self.revealed(w, coins)
        return vec

    def revealed(self, w, coins):
        P, F = self.P, self.P.F
        out = []
        ch = P.unpack(self.rho)
        for item in self.reveal:
            if item == "M(alpha)":
                out.append(P.mask_eval(coins["mask"], ch["alpha"]))
            elif item == "sigma_aux":
                (ap, aw), (bp, bw), _ = P.abc(self.v, w, ch["alpha"])
                out.append(F.mul(coins["r1"], bp ^ bw) ^ F.mul(coins["r2"], ap ^ aw))
            elif item == "s1(alpha1)":
                m, _ = coins["mask"]
                x = ch["alpha"][0]
                out.append(F.mul(m[0][0], x) ^ F.mul(m[0][1], F.mul(x, x)) ^ F.mul(m[0][2], F.pw(x, 3)))
        return out

    def ncoins_real(self):
        P = self.P
        return 3 * P.lm + 1 + P.c1.kappa + P.c2.kappa + P.K1 + P.K2

    def sim_vec(self, T, U, y):
        """Phi(x, rho, Y): Y = (T_sc, (T,U), u1, u2, f1 on L1, f2 on L2); virtual proof then same reads."""
        P, F = self.P, self.P.F
        lm = P.lm
        it = iter(y)
        Tsc = [next(it) for _ in range(3 * lm + 1)]
        u1 = [next(it) for _ in range(P.K1)]
        u2 = [next(it) for _ in range(P.K2)]
        ch = P.unpack(self.rho)
        S1d = sorted(set(ch["S1"]) | {b for (a, b) in self.extra if a == P.r_G and b < P.n1})
        S2d = sorted(set(ch["S2"]))
        f1 = {s: next(it) for s in S1d}
        f2 = {s: next(it) for s in S2d}
        pf = {1: [f1.get(s, 0) for s in range(P.n1)], 2: [Tsc[0]]}
        for j in range(1, lm + 1):
            pf[P.r_sc(j)] = Tsc[1 + 3 * (j - 1): 1 + 3 * j]
        pf[P.r_W2] = [f2.get(s, 0) for s in range(P.n2)]
        pf[P.r_TU] = [T, U]
        R = P.reconstruct(ch, {(2, 0): Tsc[0], **{(P.r_sc(j), t): Tsc[1 + 3 * (j - 1) + t]
                                                   for j in range(1, lm + 1) for t in range(3)}})
        s1, s2, mu = P.sigmas(self.v, ch, T, U, R)
        gam = ch["gam"]
        E1, E2 = P.c1.enc(u1), P.c2.enc(u2)
        G1 = [E1[s] ^ F.mul(gam, pf[1][s]) for s in range(P.n1)]
        G2 = [E2[s] ^ F.mul(gam, pf[P.r_W2][s]) for s in range(P.n2)]
        mup = F.dot(u1, s1) ^ F.dot(u2, s2) ^ F.mul(gam, mu)
        pf[P.r_G] = G1 + G2 + [mup]
        pf[P.r_u] = u1 + u2
        return [pf[a][b] for (a, b) in self.order]

    def ny_sim(self):
        P = self.P
        ch = P.unpack(self.rho)
        S1d = set(ch["S1"]) | {b for (a, b) in self.extra if a == P.r_G and b < P.n1}
        return 3 * P.lm + 1 + P.K1 + P.K2 + len(S1d) + len(set(ch["S2"]))


def compare_laws(P, v, w1, w2, rho, rng, extra=(), reveal=(), with_sim=True):
    H = ZKHarness(P, v, rho, extra, reveal)
    seed = P.rand_coins(rng)
    n = H.ncoins_real()
    img1, L1 = law(P.F, lambda r1, r2, c: H.real_vec(w1, r1, r2, c, seed), n, rng, "real w1")
    img2, L2 = law(P.F, lambda r1, r2, c: H.real_vec(w2, r1, r2, c, seed), n, rng, "real w2")
    eq12 = img1[0] == img2[0] and L1 == L2
    eqsim = None
    if with_sim:
        imgS, LS = law(P.F, lambda T, U, y: H.sim_vec(T, U, y), H.ny_sim(), rng, "sim")
        eqsim = imgS[0] == img1[0] and LS == L1
    return eq12, eqsim, img1[1], img1[2], n, len(L1)


# =====================================================================================
# Main
# =====================================================================================
def build(F, NB, rng, p, q, kappa1, kappa2, t1, t2, d1, d2, off1=None, off2=None, layout="pad_first"):
    inst, v, w1, w2 = make_instance(F, rng, p, q)
    lm = inst.lm
    K1 = kappa1 + q + 3 * lm + 1
    K2 = kappa2 + 4
    o1 = NB.beta[d1] if off1 is None else off1
    o2 = NB.beta[d2] if off2 is None else off2
    c1 = Code(F, NB, d1, K1, kappa1, o1, layout)
    c2 = Code(F, NB, d2, K2, kappa2, o2, layout)
    return Protocol(F, inst, c1, c2, t1, t2), v, w1, w2


def part_C_I_Q_K(F, NB, rng):
    print("C/I/Q/K: GF(2^8) mod 0x11b; square R1CS p=2 (z_0 = 1 pinned), q=3 -> p+q=5, l_m=3 (3 zero padding rows);"
          " kappa=t=3; code1 d=5 (n=32,K=16), code2 d=4 (n=16,K=7); affine offsets beta_d")
    P, v, w1, w2 = build(F, NB, rng, 2, 3, 3, 3, 3, 3, 5, 4)
    Pb, vb, wb1, wb2 = build(F, NB, rng, 1, 1, 2, 2, 2, 2, 4, 4)  # boundary l_m = 1
    pats = ["random", "zero", "one", "lam0", "E0gam0", "eps0alpha0", "eta0", "repeat"]
    ok, tot = 0, 0
    for (PP, vv, ws) in ((P, v, (w1, w2)), (Pb, vb, (wb1, wb2))):
        for pat in pats:
            for w in ws:
                for _ in range(3):
                    rho = PP.rand_rho(rng, pat)
                    coins = PP.rand_coins(rng)
                    pf = PP.honest_proof(vv, w, coins, rho)
                    L = PP.lens()
                    assert all(len(pf[i]) == L[i] for i in pf)
                    dec, _ = PP.run(vv, rho, pf)
                    ok += dec
                    tot += 1
    record("C1 completeness: honest prover accepted for both witnesses, l_m in {3,1}, 8 challenge patterns", ok == tot,
           "%d/%d" % (ok, tot))

    # I1 mask round formula (A1): brute-force partial sums vs local maskRound/observe, challenge-free
    good = True
    for _ in range(20):
        coins = P.rand_coins(rng)
        mk = coins["mask"]
        m, tail = mk
        alpha = [rng.randrange(F.q) for _ in range(P.lm)]
        if rng.random() < 0.3:
            alpha = [0] * P.lm
        Rr = 0
        mu_t = 0
        for b in itertools.product((0, 1), repeat=P.lm):
            mu_t ^= P.mask_eval(mk, list(b))
        good &= mu_t == (m[0][0] ^ m[0][1] ^ m[0][2])
        for j in range(P.lm):
            vals = []
            for y in (0, 1, 2, 3):
                s = 0
                for b in itertools.product((0, 1), repeat=P.lm - j - 1):
                    s ^= P.mask_eval(mk, alpha[:j] + [y] + list(b))
                vals.append(s)
            c = interp4(F, [0, 1, 2, 3], vals)
            nxt = tail if j == P.lm - 1 else (m[j + 1][0] ^ m[j + 1][1] ^ m[j + 1][2])
            good &= c == [nxt, m[j][0] ^ Rr, m[j][1], m[j][2]]
            x = alpha[j]
            sj = F.mul(m[j][0], x) ^ F.mul(m[j][1], F.mul(x, x)) ^ F.mul(m[j][2], F.pw(x, 3))
            Rr = F.mul(Rr, x) ^ sj
        good &= P.mask_eval(mk, alpha) == tail ^ Rr
    record("I1 suffix mask: sum=s_1(1); round j = (nextSum|tail, m_j1+R_{j-1}, m_j2, m_j3); M(alpha)=tail+R_k",
           good)

    # I2/I3 honest identities; I4/I5 soundness-direction identities for ARBITRARY decoded values
    g2 = g3 = g4 = g5 = g6 = True
    for _ in range(40):
        rho = P.rand_rho(rng, rng.choice(pats))
        ch = P.unpack(rho)
        coins = P.rand_coins(rng)
        w = w1
        mk = coins["mask"]
        rows = tuple(P.inst.rowvec(M, v, w) for M in (P.inst.A, P.inst.B, P.inst.C))
        pf = P.honest_proof(v, w, coins, rho)
        _, ans = P.run(v, rho, pf)
        R = P.reconstruct(ch, ans)
        (ap, aw), (bp, bw), (cp, cw) = P.abc(v, w, ch["alpha"])
        a, b, c = ap ^ aw, bp ^ bw, cp ^ cw
        E = eqf(F, ch["tau"], ch["alpha"])
        eE = F.mul(ch["eps"], E)
        g2 &= R == (F.mul(eE, F.mul(a, b) ^ c) ^ P.mask_eval(mk, ch["alpha"]))
        g2 &= a == P.inst.mle(rows[0], ch["alpha"]) and c == P.inst.mle(rows[2], ch["alpha"])
        lam = ch["lam"]
        r1, r2 = coins["r1"], coins["r2"]
        T, U = r1 ^ F.mul(lam, a), r2 ^ F.mul(lam, b)
        sig = F.mul(r1, b) ^ F.mul(r2, a)
        g3 &= F.mul(T, U) == (F.mul(r1, r2) ^ F.mul(lam, sig) ^ F.mul(F.mul(lam, lam), F.mul(a, b)))
        # I4: arbitrary decoded (w', masks', aux'), arbitrary T,U,R:  <f,sigma> - mu = e1 + eta e2 + eta^2 e3
        R_ = rng.randrange(F.q)
        T_, U_ = rng.randrange(F.q), rng.randrange(F.q)
        wq = [rng.randrange(F.q) for _ in range(P.q)]
        mq = ([[rng.randrange(F.q) for _ in range(3)] for _ in range(P.lm)], rng.randrange(F.q))
        auxq = [rng.randrange(F.q) for _ in range(4)]
        p1q = [rng.randrange(F.q) for _ in range(P.c1.kappa)]
        p2q = [rng.randrange(F.q) for _ in range(P.c2.kappa)]
        f1q = P.f1(wq, mq, p1q)
        f2q = P.c2.coeffs(p2q, auxq)
        s1, s2, mu = P.sigmas(v, ch, T_, U_, R_)
        lhs = F.dot(f1q, s1) ^ F.dot(f2q, s2) ^ mu
        (ap_, aw_), (bp_, bw_), (cp_, cw_) = P.abc(v, wq, ch["alpha"])
        a_, b_, c_ = ap_ ^ aw_, bp_ ^ bw_, cp_ ^ cw_
        e1 = auxq[0] ^ F.mul(lam, a_) ^ T_
        e2 = auxq[1] ^ F.mul(lam, b_) ^ U_
        Ma = P.mask_eval(mq, ch["alpha"])
        lam2 = F.mul(lam, lam)
        e3 = (F.mul(eE, auxq[2]) ^ F.mul(F.mul(eE, lam), auxq[3]) ^ F.mul(lam2, F.mul(eE, c_) ^ Ma ^ R_)
              ^ F.mul(eE, F.mul(T_, U_)))
        eta = ch["eta"]
        g4 &= lhs == (e1 ^ F.mul(eta, e2) ^ F.mul(F.mul(eta, eta), e3))
        # I5: at T* = rho1'+lam a', U* = rho2'+lam b':  e3 = lam^2 Delta + eE lam (sigma'-sigma*) + eE (pi'-pi*)
        Ts, Us = auxq[0] ^ F.mul(lam, a_), auxq[1] ^ F.mul(lam, b_)
        e3s = (F.mul(eE, auxq[2]) ^ F.mul(F.mul(eE, lam), auxq[3]) ^ F.mul(lam2, F.mul(eE, c_) ^ Ma ^ R_)
               ^ F.mul(eE, F.mul(Ts, Us)))
        Delta = F.mul(eE, F.mul(a_, b_) ^ c_) ^ Ma ^ R_
        sstar = F.mul(auxq[0], b_) ^ F.mul(auxq[1], a_)
        pstar = F.mul(auxq[0], auxq[1])
        g5 &= e3s == (F.mul(lam2, Delta) ^ F.mul(F.mul(eE, lam), auxq[3] ^ sstar) ^ F.mul(eE, auxq[2] ^ pstar))
        # I6: row-combination through the pow2Size padded layout agrees
        for M, (pp, ww) in zip((P.inst.A, P.inst.B, P.inst.C), ((ap, aw), (bp, bw), (cp, cw))):
            g6 &= P.inst.rowcomb_pow2(M, ch["alpha"], v, w) == (pp ^ ww)
    record("I2 honest R = eps*E*(ab+c) + M(alpha) and a = MLE(Az)(alpha)", g2)
    record("I3 TU = pi + lam*sigma + lam^2*ab (char 2)", g3)
    record("I4 arbitrary decoded values: <f1,s1>+<f2,s2>-mu = e1 + eta*e2 + eta^2*e3 (L1,L2,L3 residuals)", g4)
    record("I5 arbitrary decoded values: e3(T*,U*) = lam^2*Delta + eE*lam*(sigma'-sigma*) + eE*(pi'-pi*)", g5)
    record("I6 row combinations from the square system = pow2Size padded-matrix computation", g6)

    # I7: compressed reconstruction for ARBITRARY messages: h(0)+h(1) = running claim
    g7 = True
    for _ in range(200):
        run = rng.randrange(F.q)
        c0, c2, c3 = (rng.randrange(F.q) for _ in range(3))
        c1 = run ^ c2 ^ c3
        h = lambda x: c0 ^ F.mul(c1, x) ^ F.mul(c2, F.mul(x, x)) ^ F.mul(c3, F.pw(x, 3))
        g7 &= (h(0) ^ h(1)) == run
    record("I7 compressed rounds: reconstructed h satisfies h(0)+h(1)=run for arbitrary (c0,c2,c3)", g7)

    # Q: read counts per proof string
    gq = True
    for pat in pats:
        rho = P.rand_rho(rng, pat)
        ch = P.unpack(rho)
        cnt = Counter(a for (a, b) in P.reads(rho))
        d1, d2 = len(set(ch["S1"])), len(set(ch["S2"]))
        exp = {1: d1, 2: 1, P.r_W2: d2, P.r_TU: 2, P.r_G: 1 + d1 + d2, P.r_u: P.K1 + P.K2}
        for j in range(1, P.lm + 1):
            exp[P.r_sc(j)] = 3
        gq &= dict(cnt) == exp
    record("Q1 distinct reads per string = (|S1|_d, 1, 3 x l_m, |S2|_d, 2, 1+|S1|_d+|S2|_d, K1+K2)", gq)

    # K: code facts
    gk = True
    for C in (P.c1, P.c2):
        gk &= rank(F, [list(col) for col in zip(*C.G)]) == C.K  # encoder injective (K <= n)
        for _ in range(30):
            sz = rng.randint(1, C.kappa)
            S = rng.sample(range(C.n), sz)
            padrows = [[C.G[s][C.pad_index(j)] for j in range(C.kappa)] for s in S]
            gk &= rank(F, padrows) == sz  # pad evaluation at <= kappa distinct points: surjective
        for _ in range(30):
            S = rng.sample(range(C.n), C.K)
            gk &= rank(F, [C.G[s] for s in S]) == C.K  # any K positions determine the codeword (MDS)
    record("K1 encoders injective, pad-first pad map surjective at <= kappa distinct points, MDS (sampled)", gk)
    # pad-first with 0 in the domain: pad map still surjective (prefix basis contains basis(0)=1)
    C0 = Code(F, NB, 5, 16, 3, 0)
    gz = C0.pts[0] == 0
    for _ in range(30):
        S = [0] + rng.sample(range(1, C0.n), 2)
        gz &= rank(F, [[C0.G[s][j] for j in range(3)] for s in S]) == 3
    Cm = Code(F, NB, 5, 16, 3, 0, layout="msg_first")
    leak = all(Cm.G[0][Cm.pad_index(j)] == 0 for j in range(3)) and Cm.G[0][0] == 1
    record("K2 pad-first: 0 in L harmless (pad map surjective at sets containing 0); msg-first high pad vanishes at 0",
           gz and leak, "msg_first: Enc(c)(0) = c_0 (first message cell) revealed=%s" % leak)
    return P, v, w1, w2


def part_Z_N(F, NB, rng, P, v, w1, w2):
    print("Z: exact law of the complete verifier view for fixed rho (all |F|^2 values of (rho1,rho2) resp. (T,U))")
    allok = True
    for pat in ["random", "zero", "one", "lam0", "E0gam0", "eps0alpha0", "eta0", "repeat"]:
        rho = P.rand_rho(rng, pat)
        e12, es, rk, N, nc, ncos = compare_laws(P, v, w1, w2, rho, rng)
        print("    %-11s reads=%d real-coins(excl rho1,rho2)=%d rank=%d cosets=%d  real(w1)=real(w2): %s  real=sim: %s"
              % (pat, N, nc, rk, ncos, e12, es))
        allok &= e12 and es
    # kappa > t (rectangular pads), and 0 in L1 queried with the pad-first layout
    Pk, vk, wk1, wk2 = build(F, NB, rng, 2, 3, 5, 5, 3, 3, 5, 4)
    rho = Pk.rand_rho(rng)
    e12, es, rk, N, nc, ncos = compare_laws(Pk, vk, wk1, wk2, rho, rng)
    print("    kappa=5>t=3  reads=%d coins=%d rank=%d  real(w1)=real(w2): %s  real=sim: %s" % (N, nc, rk, e12, es))
    allok &= e12 and es
    P0, v0, w01, w02 = build(F, NB, rng, 2, 3, 3, 3, 3, 3, 5, 4, off1=0, off2=0)
    rho = P0.rand_rho(rng)
    rho[-1] = ((0, 7, 19), (0, 3, 3))  # position 0 = field point 0
    e12, es, rk, N, nc, ncos = compare_laws(P0, v0, w01, w02, rho, rng)
    print("    0 in L1,L2 queried (pad-first)  real(w1)=real(w2): %s  real=sim: %s" % (e12, es))
    allok &= e12 and es
    record("Z1 exact equality real(w1) = real(w2) = simulator Phi(rho, uniform Y), 8 patterns + kappa>t + 0 in L", allok)

    print("N: controls on the leakage ledger (expected outcome in brackets)")
    nres = []
    # N1: kappa1 = 2 < 3 distinct reads of W1
    Pn, vn, wn1, wn2 = build(F, NB, rng, 2, 3, 2, 3, 3, 3, 5, 4)
    rho = Pn.rand_rho(rng)
    rho[-1] = ((1, 2, 3), rho[-1][1])
    e12, _, _, _, _, _ = compare_laws(Pn, vn, wn1, wn2, rho, rng, with_sim=False)
    nres.append(("kappa1=2 < 3 distinct W1 reads [differ]", e12 is False))
    # N2: extra read of G1 outside S1 with kappa1 = |S1| = 3, gamma != 0  (C1)
    rho = P.rand_rho(rng)
    rho[-1] = ((1, 2, 3), rho[-1][1])
    if rho[P.lm + 4] == 0:
        rho[P.lm + 4] = 5
    e12, _, _, _, _, _ = compare_laws(P, v, w1, w2, rho, rng, extra=((P.r_G, 9),), with_sim=False)
    nres.append(("extra G1 read outside S1, kappa1=3, gamma!=0 [differ]", e12 is False))
    # N3: same but kappa1 = 4 (read union W1 u G1 = 4 <= kappa1)
    P4, v4, w41, w42 = build(F, NB, rng, 2, 3, 4, 3, 3, 3, 5, 4)
    rho = P4.rand_rho(rng)
    rho[-1] = ((1, 2, 3), rho[-1][1])
    e12, es, _, _, _, _ = compare_laws(P4, v4, w41, w42, rho, rng, extra=((P4.r_G, 9),))
    nres.append(("extra G1 read outside S1, kappa1=4 (union<=kappa1) [equal, sim equal]", e12 and es))
    # N4-N6: never-reveal list
    for item in ("M(alpha)", "sigma_aux", "s1(alpha1)"):
        rho = P.rand_rho(rng)
        e12, _, _, _, _, _ = compare_laws(P, v, w1, w2, rho, rng, reveal=(item,), with_sim=False)
        nres.append(("reveal %s [differ]" % item, e12 is False))
    # N7: msg-first layout (unaligned high pads), 0 in L1 queried: leaks w_0
    Pm, vm, wm1, wm2 = build(F, NB, rng, 2, 3, 3, 3, 3, 3, 5, 4, off1=0, off2=0, layout="msg_first")
    rho = Pm.rand_rho(rng)
    rho[-1] = ((0, 7, 19), rho[-1][1])
    e12, _, _, _, _, _ = compare_laws(Pm, vm, wm1, wm2, rho, rng, with_sim=False)
    nres.append(("msg-first high pad, 0 in L1 queried [differ]", e12 is False))
    for name, ok in nres:
        print("    %-70s %s" % (name, "as expected" if ok else "UNEXPECTED"))
    record("N1-N7 controls behave as predicted (C1 read-union rule, never-reveal list, pad-first vs msg-first)",
           all(ok for _, ok in nres))


# ---------------------------------------------------------------- S: soundness inclusions, GF(16)
def part_S(rng):
    F = GF(4, 0x13, 2)
    NB = NovelBasis(F, [1, 2, 4, 8])
    n, K = 8, 2
    # two codes (pure code facts; pads irrelevant here): RS[L = beta_3 + span(beta_0..beta_2), K=2]
    # and RS[L = 0 + span(beta_0..beta_2), K=2]
    codes = [Code(F, NB, 3, K, 0, NB.beta[3]), Code(F, NB, 3, K, 0, 0)]
    dmin = n - K + 1  # 7
    delta_num, delta_den = 1, 4  # delta = 1/4: 3*delta*n = 6 < 7 = dmin
    close_agree = n - (delta_num * n) // delta_den  # |T| >= n(1-delta) = 6
    allmsgs = list(itertools.product(range(F.q), repeat=K))
    cw = [[(m, c.enc(list(m))) for m in allmsgs] for c in codes]

    def agree(a, b):
        return [i for i in range(n) if a[i] == b[i]]

    def decode(i, word):
        best = None
        for m, e in cw[i]:
            A = agree(e, word)
            if len(A) >= close_agree:
                assert best is None, "uniqueness violated"
                best = (list(m), A)
        return best

    def in_restricted(i, word, A):
        return any(all(e[j] == word[j] for j in A) for _, e in cw[i])

    def noisy(i, msg, weight):
        e = codes[i].enc(msg)
        pos = rng.sample(range(n), weight)
        for p in pos:
            e[p] ^= rng.randrange(1, F.q)
        return e

    viol_g = viol_s = 0
    trials = 0
    maxbad = 0
    cause = Counter()
    for trial in range(600):
        W, G, D, g = [], [], [], []
        adversarial = trial >= 400  # MCA-triggering families: W far, G = c_g - gamma0*error(W)
        g0 = rng.randrange(1, F.q)
        for i in range(2):
            fw = [rng.randrange(F.q) for _ in range(K)]
            fg = [rng.randrange(F.q) for _ in range(K)]
            if adversarial:
                cw_ = codes[i].enc(fw)
                Wi = noisy(i, fw, rng.choice([3, 4, 5]))
                err = [a ^ b for a, b in zip(Wi, cw_)]
                Gi = [a ^ F.mul(g0, e) for a, e in zip(codes[i].enc(fg), err)]  # G + g0*W = Enc(fg + g0 fw)
                W.append(Wi)
                G.append(Gi)
            else:
                W.append(noisy(i, fw, rng.choice([0, 0, 1, 2, 3, 5, 8])))
                G.append(noisy(i, fg, rng.choice([0, 0, 1, 2, 3, 5, 8])))
        sig = [[rng.randrange(F.q) for _ in range(K)] for _ in range(2)]
        mu = rng.randrange(F.q)
        mup = rng.randrange(F.q)
        if adversarial:  # make the linear check hold at gamma0 for the exact combination codewords
            dc0 = [decode(i, [G[i][j] ^ F.mul(g0, W[i][j]) for j in range(n)]) for i in range(2)]
            mup = (F.dot(dc0[0][0], sig[0]) ^ F.dot(dc0[1][0], sig[1])) ^ F.mul(g0, mu)
        dW = [decode(i, W[i]) for i in range(2)]
        dG = [decode(i, G[i]) for i in range(2)]
        claim_eta = all(dW) and (F.dot(dW[0][0], sig[0]) ^ F.dot(dW[1][0], sig[1])) == mu
        if (not adversarial) and all(dW) and all(dG) and rng.random() < 0.5 and not claim_eta:
            # force a root: choose mu' so that some gamma* makes the honest-combination linear check hold
            gs = rng.randrange(F.q)
            lin = F.dot(dW[0][0], sig[0]) ^ F.dot(dW[1][0], sig[1]) ^ mu
            mup = F.dot(dG[0][0], sig[0]) ^ F.dot(dG[1][0], sig[1]) ^ F.mul(gs, lin)
        bad_count = 0
        for gam in range(F.q):
            combo = [[G[i][j] ^ F.mul(gam, W[i][j]) for j in range(n)] for i in range(2)]
            dc = [decode(i, combo[i]) for i in range(2)]
            claim_g = all(dc) and (F.dot(dc[0][0], sig[0]) ^ F.dot(dc[1][0], sig[1])) == (mup ^ F.mul(gam, mu))
            mca = [False, False]
            for i in range(2):
                if dc[i]:
                    A = dc[i][1]
                    mca[i] = not (in_restricted(i, G[i], A) and in_restricted(i, W[i], A))
            root = False
            if all(dW) and all(dG):
                lin = F.dot(dW[0][0], sig[0]) ^ F.dot(dW[1][0], sig[1]) ^ mu
                cst = F.dot(dG[0][0], sig[0]) ^ F.dot(dG[1][0], sig[1]) ^ mup
                root = (F.mul(gam, lin) ^ cst) == 0
            if claim_g and not claim_eta:
                bad_count += 1
                cause["mca"] += mca[0] or mca[1]
                cause["root_only"] += (root and not (mca[0] or mca[1]))
                if not (mca[0] or mca[1] or root):
                    viol_g += 1
            # query round: claim_gamma false, adversarial u passing check (i)
            if not claim_g:
                trials += 1
                u = []
                for i in range(2):
                    u.append(list(dc[i][0]) if dc[i] else [rng.randrange(F.q) for _ in range(K)])
                tgt = mup ^ F.mul(gam, mu)
                cur = F.dot(u[0], sig[0]) ^ F.dot(u[1], sig[1])
                fixed = False
                for i in range(2):
                    for jj in range(K):
                        if sig[i][jj] and not fixed:
                            u[i][jj] ^= F.mul(cur ^ tgt, F.inv(sig[i][jj]))
                            fixed = True
                if not fixed:
                    continue  # sigma = 0: check (i) can hold only if tgt == cur; nothing to test
                assert (F.dot(u[0], sig[0]) ^ F.dot(u[1], sig[1])) == tgt
                ag = [len(agree(codes[i].enc(u[i]), combo[i])) for i in range(2)]
                if not any(a * delta_den <= (delta_den - delta_num) * n for a in ag):
                    viol_s += 1
        maxbad = max(maxbad, bad_count)
    record("S1 gamma round: [claim_gamma & !claim_eta] subset MCA_1 u MCA_2 u {linear root} (two codes, all gamma)",
           viol_g == 0 and cause["mca"] > 0 and cause["root_only"] > 0,
           "violations=%d over 600 word-pair families x 16 gammas (200 adversarial MCA families); "
           "bad transitions explained by MCA=%d, by linear root only=%d; max #bad gamma per family=%d"
           % (viol_g, cause["mca"], cause["root_only"], maxbad))
    record("S2 query round: !claim_gamma & check(i) passes => some code has agreement <= (1-delta)n", viol_s == 0,
           "violations=%d over %d (prefix,gamma) cases" % (viol_s, trials))


def main():
    rng = random.Random(20261119)
    F = GF(8, 0x11B, 3)
    NB = NovelBasis(F, [1 << j for j in range(8)])
    P, v, w1, w2 = part_C_I_Q_K(F, NB, rng)
    part_Z_N(F, NB, rng, P, v, w1, w2)
    part_S(rng)
    bad = [n for n, ok in RESULTS if not ok]
    print("SUMMARY: " + ("ALL CHECKS PASSED (%d)" % len(RESULTS) if not bad else "FAILED: " + "; ".join(bad)))
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
