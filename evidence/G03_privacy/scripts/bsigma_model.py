"""Independent executable model of the recursive family B[Sigma] (G03 SPEC v2, sections 3-7, 10.2).

COMPUTATIONAL REGRESSION MODEL ONLY -- NOT A PROOF.
Written from the SPEC text by the G03_privacy worker; it does not import or copy
evidence/G03/checks code. Toy fields GF(2^e) with e in {2,3,4,6}.

Conventions (SPEC refs):
  * strings are 1-indexed rounds r = 1..rounds; pf[r] is a list of field elements (§5.2, §5.3);
  * W1 cell x*m0 + c = Enc_0(f1^{(c)})[x]; Pi_{l+5} = G1 || G2 || mu';  u2 appended to the first post-gamma string;
  * pad-first columns (p1^{(c)} || chunk_c(msg1)), msg1 = (w || m_{1,1..3} .. m_{l,1..3} || tail) (§3, §4, §6);
  * folds top bit first, fold_theta(cols)[i] = cols[i] + theta*(cols[i]+cols[i+m/2]) (§5.4);
  * reshape v -> m columns chunk_c(v || 0) of length K (§5.4);
  * read list exactly §7.1; QueryAnswers semantics = one entry per distinct cell.
"""
import itertools


# ---------------------------------------------------------------- GF(2^e)
class GF:
    def __init__(self, e, poly):
        self.e, self.q, self.poly = e, 1 << e, poly
        q = self.q
        exp, log = [0] * (2 * q), [0] * q
        x = 1
        for i in range(q - 1):
            exp[i] = x
            log[x] = i
            x <<= 1
            if x & q:
                x ^= poly
        assert len(set(exp[:q - 1])) == q - 1, "poly not primitive"
        for i in range(q - 1, 2 * q):
            exp[i] = exp[i - (q - 1)]
        self.exp, self.log = exp, log
        self.mt = [[0 if (a == 0 or b == 0) else exp[log[a] + log[b]] for b in range(q)] for a in range(q)]

    def mul(self, a, b):
        return self.mt[a][b]

    def inv(self, a):
        # Lean/Mathlib convention: inv 0 = 0 (used only by the O1 control)
        if a == 0:
            return 0
        return self.exp[(self.q - 1 - self.log[a]) % (self.q - 1)]

    def pw(self, a, n):
        r = 1
        for _ in range(n):
            r = self.mt[r][a]
        return r

    def dot(self, u, v):
        assert len(u) == len(v)
        mt, r = self.mt, 0
        for a, b in zip(u, v):
            r ^= mt[a][b]
        return r

    def axpy(self, a, x, y):  # a*x + y
        mt = self.mt[a]
        return [mt[xi] ^ yi for xi, yi in zip(x, y)]

    def scal(self, a, x):
        mt = self.mt[a]
        return [mt[xi] for xi in x]


def vadd(u, v):
    return [a ^ b for a, b in zip(u, v)]


def clog2(n):
    return (n - 1).bit_length()


# ---------------------------------------------------------------- linear algebra
def rref(F, rows, ncols):
    M = [list(r) for r in rows]
    piv, r = [], 0
    for c in range(ncols):
        sel = next((i for i in range(r, len(M)) if M[i][c]), None)
        if sel is None:
            continue
        M[r], M[sel] = M[sel], M[r]
        iv = F.inv(M[r][c])
        M[r] = F.scal(iv, M[r])
        for i in range(len(M)):
            if i != r and M[i][c]:
                M[i] = F.axpy(M[i][c], M[r], M[i])
        piv.append(c)
        r += 1
        if r == len(M):
            break
    return M[:r], piv


def reduce_mod(F, basis, piv, v):
    v = list(v)
    for row, p in zip(basis, piv):
        if v[p]:
            v = F.axpy(v[p], row, v)
    return tuple(v)


def solve_square(F, A, b):
    n = len(A)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for c in range(n):
        sel = next(i for i in range(c, n) if M[i][c])
        M[c], M[sel] = M[sel], M[c]
        iv = F.inv(M[c][c])
        M[c] = F.scal(iv, M[c])
        for i in range(n):
            if i != c and M[i][c]:
                M[i] = F.axpy(M[i][c], M[c], M[i])
    return [M[i][n] for i in range(n)]


# ---------------------------------------------------------------- novel-basis codes (SPEC §3)
class Code:
    """Code (d, K): domain L(s) = offset + sum_{j<d} bit_j(s) beta_j, basis(beta,d,i) = prod_{j<d, bit_j(i)} What_j."""

    def __init__(self, F, d, K, offset=None, betas=None):
        self.F, self.d, self.n, self.K = F, d, 1 << d, K
        beta = list(betas) if betas is not None else [1 << j for j in range(F.e)]
        if offset is None:
            assert d < len(beta), "need explicit offset when d >= e"
            offset = beta[d]
        self.offset = offset
        Wb = []  # W_j(beta_j)

        def W(j, x):
            v = x
            for i in range(j):
                v = F.mul(v, v ^ Wb[i])
            return v

        for j in range(d):
            Wb.append(W(j, beta[j]))
        self.normalizers_ok = all(Wb)
        Winv = [F.inv(c) for c in Wb]

        def What(j, x):
            return F.mul(W(j, x), Winv[j])

        pts = []
        for s in range(self.n):
            x = offset
            for j in range(d):
                if (s >> j) & 1:
                    x ^= beta[j]
            pts.append(x)
        self.points = pts
        self.Bas = []
        for s in range(self.n):
            wh = [What(j, pts[s]) for j in range(d)]
            row = []
            for i in range(self.n):
                v = 1
                for j in range(d):
                    if (i >> j) & 1:
                        v = F.mul(v, wh[j])
                row.append(v)
            self.Bas.append(row)

    def bas(self, x, K=None):
        return self.Bas[x][:(self.K if K is None else K)]

    def enc(self, c):
        assert len(c) == self.K
        F = self.F
        return [F.dot(c, self.Bas[x][:self.K]) for x in range(self.n)]

    def enc_at(self, c, x):
        return self.F.dot(c, self.Bas[x][:self.K])


# ---------------------------------------------------------------- R1CS instance
class Instance:
    """Square R1CS over F: rows = columns = p+q, z = (x, w). Two satisfying witnesses w1 != w2 and one non-satisfying."""

    def __init__(self, F, p, q, rng):
        self.F, self.p, self.q = F, p, q
        nr = p + q
        self.nr, self.ell = nr, clog2(nr)
        assert self.ell >= 1
        x = [1] + [rng.randrange(F.q) for _ in range(p - 1)]
        while True:
            w1 = [rng.randrange(F.q) for _ in range(q)]
            w2 = [rng.randrange(F.q) for _ in range(q)]
            if w1[0] != w2[0]:
                break
        z1, z2 = x + w1, x + w2
        A = [[rng.randrange(F.q) for _ in range(nr)] for _ in range(nr)]
        B = [[rng.randrange(F.q) for _ in range(nr)] for _ in range(nr)]
        C = []
        for s in range(nr):
            y1 = F.mul(F.dot(A[s], z1), F.dot(B[s], z1))
            y2 = F.mul(F.dot(A[s], z2), F.dot(B[s], z2))
            c = [rng.randrange(F.q) for _ in range(nr)]
            r1 = y1 ^ F.dot(c, z1) ^ F.mul(c[0], z1[0]) ^ F.mul(c[p], z1[p])
            r2 = y2 ^ F.dot(c, z2) ^ F.mul(c[0], z2[0]) ^ F.mul(c[p], z2[p])
            cp = F.mul(r1 ^ r2, F.inv(w1[0] ^ w2[0]))
            c0 = r1 ^ F.mul(cp, z1[p])
            c[0], c[p] = c0, cp
            C.append(c)
        self.x, self.A, self.B, self.C = x, A, B, C
        self.w1, self.w2 = w1, w2
        assert self.sat(w1) and self.sat(w2)
        while True:
            wb = [rng.randrange(F.q) for _ in range(q)]
            if not self.sat(wb):
                break
        self.wbad = wb

    def sat(self, w):
        F, z = self.F, self.x + w
        return all(F.mul(F.dot(self.A[s], z), F.dot(self.B[s], z)) == F.dot(self.C[s], z) for s in range(self.nr))

    def rowvec(self, M, w):
        F, z = self.F, self.x + w
        y = [F.dot(M[s], z) for s in range(self.nr)]
        return y + [0] * ((1 << self.ell) - self.nr)


def eqf(F, t, X):
    v = 1
    for ti, xi in zip(t, X):
        v = F.mul(v, F.mul(ti, xi) ^ F.mul(1 ^ ti, 1 ^ xi))
    return v


def bits(s, ell):
    return [(s >> i) & 1 for i in range(ell)]


def mle(F, y, X):
    ell = len(X)
    return reduce_xor(F.mul(eqf(F, bits(s, ell), X), y[s]) for s in range(1 << ell) if y[s])


def reduce_xor(it):
    r = 0
    for a in it:
        r ^= a
    return r


# ---------------------------------------------------------------- schedule
class Schedule:
    """mu[s], K[s], d[s], t[s] for s = 0..S-1 (stage 0 = level-0 code: K[0] = kappa0 + L0)."""

    def __init__(self, F, inst, mu, kappa0, d0, t0, stages, kappa2, d2, t2, L0=None,
                 offsets=None, betas=None, layout="pad_first"):
        self.F, self.inst = F, inst
        ell = inst.ell
        self.N1 = inst.q + 3 * ell + 1
        self.m0 = 1 << mu
        self.L0 = L0 if L0 is not None else -(-self.N1 // self.m0)
        assert self.L0 * self.m0 >= self.N1
        self.kappa0, self.kappa2 = kappa0, kappa2
        self.K0 = kappa0 + self.L0
        self.K2 = kappa2 + 4
        self.mu = [mu] + [st[0] for st in stages]
        self.K = [self.K0] + [st[1] for st in stages]
        self.d = [d0] + [st[2] for st in stages]
        self.t = [t0] + [st[3] for st in stages]
        self.S = len(self.mu)
        offsets = offsets or {}
        self.codes = [Code(F, self.d[s], self.K[s], offset=offsets.get(s), betas=betas) for s in range(self.S)]
        self.aux = Code(F, d2, self.K2, offset=offsets.get("aux"), betas=betas)
        self.t2 = t2
        self.layout = layout
        for s in range(1, self.S):
            assert (1 << self.mu[s]) * self.K[s] >= self.K[s - 1], "A-reshape"
        for c in self.codes + [self.aux]:
            assert c.K <= c.n, "A-domain K<=n"
        self.n0, self.n2 = self.codes[0].n, self.aux.n
        ell = inst.ell
        self.r_W1, self.r_mu, self.r_W2, self.r_TU, self.r_G = 1, 2, ell + 3, ell + 4, ell + 5
        # post-gamma string kinds
        kinds = []
        for s in range(self.S):
            for j in range(self.mu[s]):
                kinds.append(("fold", s, j))
            kinds.append(("switch", s) if s < self.S - 1 else ("term", s))
        self.kinds = kinds
        self.rounds = ell + 5 + len(kinds)
        self.r_post = {kd: ell + 6 + i for i, kd in enumerate(kinds)}

    def desc(self):
        st = ",".join(f"stage{s}(mu={self.mu[s]},K={self.K[s]},n={self.codes[s].n},t={self.t[s]})" for s in range(self.S))
        return (f"S={self.S} m0={self.m0} kappa0={self.kappa0} L0={self.L0} {st} "
                f"aux(kappa2={self.kappa2},K2={self.K2},n2={self.n2},t2={self.t2})")


def make_rho(sch, pattern, rng):
    F, ell = sch.F, sch.inst.ell
    q = F.q

    def fe():
        if pattern == "zero":
            return 0
        if pattern == "ones":
            return 1
        return rng.randrange(q)

    rho = {"tau": [fe() for _ in range(ell)], "eps": fe(), "alpha": [fe() for _ in range(ell)],
           "lam": fe(), "eta": fe(), "gamma": fe()}
    rho["theta"] = [[fe() for _ in range(sch.mu[s])] for s in range(sch.S)]

    def idx(n, t):
        if pattern == "zero":
            return [0] * t
        if pattern == "ones":
            return [n - 1] * t
        if pattern == "repeat":
            a = rng.randrange(n)
            return [a] * (t - 1) + [rng.randrange(n)] if t > 1 else [a]
        return [rng.randrange(n) for _ in range(t)]

    rho["Q"] = [idx(sch.codes[s].n, sch.t[s]) for s in range(sch.S)]
    rho["zeta"] = [[fe() for _ in range(sch.t[s])] for s in range(sch.S - 1)]
    rho["S2"] = idx(sch.n2, sch.t2)
    if pattern == "gamma0":
        rho["gamma"] = 0
    if pattern == "lambda0":
        rho["lam"] = 0
    if pattern == "eps0":
        rho["eps"] = 0
    if pattern == "E0":  # eq(tau, alpha) = 0 via tau_0 = 1, alpha_1 = 0
        rho["tau"][0], rho["alpha"][0] = 1, 0
    if pattern == "alpha1":
        rho["alpha"] = [1] * ell
    if pattern == "theta01":
        rho["theta"] = [[rng.randrange(2) for _ in range(sch.mu[s])] for s in range(sch.S)]
    return rho


# ---------------------------------------------------------------- front-end algebra (SPEC §4)
def mask_eval(F, masks, X):
    ell = len(X)
    tot = masks[3 * ell]
    for j in range(1, ell + 1):
        y = X[j - 1]
        sj = F.mul(masks[3 * (j - 1)], y) ^ F.mul(masks[3 * (j - 1) + 1], F.pw(y, 2)) ^ F.mul(masks[3 * (j - 1) + 2], F.pw(y, 3))
        pr = 1
        for i in range(j, ell):
            pr = F.mul(pr, X[i])
        tot ^= F.mul(sj, pr)
    return tot


def interp4(F, vals):
    pts = [0, 1, 2, 3]
    A = [[F.pw(p, k) for k in range(4)] for p in pts]
    return solve_square(F, A, vals)


def reconstruct(F, Tsc, alpha):
    run = Tsc[0]
    for j, a in enumerate(alpha):
        c0, c2, c3 = Tsc[1 + 3 * j: 4 + 3 * j]
        c1 = run ^ c2 ^ c3
        run = c0 ^ F.mul(c1, a) ^ F.mul(c2, F.pw(a, 2)) ^ F.mul(c3, F.pw(a, 3))
    return run


def rowcomb(F, inst, M, alpha):
    ell = inst.ell
    r = [0] * inst.nr
    for s in range(inst.nr):
        e = eqf(F, bits(s, ell), alpha)
        if e:
            r = F.axpy(e, M[s], r)
    return r


def public_sigma(sch, rho, T, U, R):
    """sigma1 (m0 columns of length K0), sigma2 (K2), mu: public functions of (x, rho, T, U, R) (SPEC §4)."""
    F, inst = sch.F, sch.inst
    p, q, ell = inst.p, inst.q, inst.ell
    al, lam, eta, eps = rho["alpha"], rho["lam"], rho["eta"], rho["eps"]
    E = eqf(F, rho["tau"], al)
    rA, rB, rC = (rowcomb(F, inst, M, al) for M in (inst.A, inst.B, inst.C))
    x = inst.x
    a_pub, b_pub, c_pub = F.dot(rA[:p], x), F.dot(rB[:p], x), F.dot(rC[:p], x)
    l2, e2 = F.mul(lam, lam), F.mul(eta, eta)
    e2l2 = F.mul(e2, l2)
    epsE = F.mul(eps, E)
    s1 = []
    for i in range(q):
        s1.append(F.mul(lam, rA[p + i]) ^ F.mul(F.mul(eta, lam), rB[p + i]) ^ F.mul(F.mul(e2l2, epsE), rC[p + i]))
    for j in range(1, ell + 1):
        suf = 1
        for i in range(j, ell):
            suf = F.mul(suf, al[i])
        for e in range(1, 4):
            s1.append(F.mul(e2l2, F.mul(F.pw(al[j - 1], e), suf)))
    s1.append(e2l2)
    assert len(s1) == sch.N1
    sig1 = []
    for c in range(sch.m0):
        col = [0] * sch.K0
        for i in range(sch.L0):
            g = c * sch.L0 + i
            if g < sch.N1:
                if sch.layout == "pad_first":
                    col[sch.kappa0 + i] = s1[g]
                else:  # message-first control layout
                    col[i] = s1[g]
        sig1.append(col)
    sig2 = [0] * sch.kappa2 + [1, eta, F.mul(e2, epsE), F.mul(F.mul(e2, epsE), lam)]
    mu = T ^ F.mul(lam, a_pub) ^ F.mul(eta, U ^ F.mul(lam, b_pub)) ^ \
        F.mul(e2, F.mul(l2, R) ^ F.mul(epsE, F.mul(T, U)) ^ F.mul(F.mul(l2, epsE), c_pub))
    return sig1, sig2, mu


# ---------------------------------------------------------------- post-gamma terminal (SPEC §6, shared by P and S_B)
def fold(F, cols, th):
    h = len(cols) // 2
    return [F.axpy(th, vadd(cols[i], cols[i + h]), cols[i]) for i in range(h)]


def reshape(v, m, K):
    vv = list(v) + [0] * (m * K - len(v))
    return [vv[c * K:(c + 1) * K] for c in range(m)]


def post_gamma(sch, u1, u2, sig1, rho):
    F = sch.F
    strings, internals = [], {"v": [], "khat": []}
    first = True
    u = [list(c) for c in u1]
    k = [list(c) for c in sig1]
    for s in range(sch.S):
        for j in range(sch.mu[s]):
            h = len(u) // 2
            c0 = reduce_xor(F.dot(u[i], k[i]) for i in range(h))
            c2 = reduce_xor(F.dot(vadd(u[i], u[i + h]), vadd(k[i], k[i + h])) for i in range(h))
            st = [c0, c2]
            if first:
                st, first = st + list(u2), False
            strings.append(st)
            th = rho["theta"][s][j]
            u, k = fold(F, u, th), fold(F, k, th)
        v, kp = u[0], k[0]
        internals["v"].append(list(v))
        if s < sch.S - 1:
            m1, K1 = 1 << sch.mu[s + 1], sch.K[s + 1]
            cols = reshape(v, m1, K1)
            code1 = sch.codes[s + 1]
            encs = [code1.enc(c) for c in cols]
            O = [encs[c][x] for x in range(code1.n) for c in range(m1)]
            if first:
                O, first = O + list(u2), False
            strings.append(O)
            khat = list(kp)
            for qq, z in zip(rho["Q"][s], rho["zeta"][s]):
                khat = F.axpy(z, sch.codes[s].bas(qq), khat)
            internals["khat"].append(khat)
            u, k = cols, reshape(khat, m1, K1)
        else:
            st = list(v)
            if first:
                st, first = st + list(u2), False
            strings.append(st)
    return strings, internals


# ---------------------------------------------------------------- honest prover (SPEC §6)
def honest(sch, w, coins, rho, mods=()):
    """Returns (pf: dict r -> string, internals). coins: masks, p1 (m0 x kappa0), rho1, rho2, p2, g1 (m0 x K0), g2."""
    F, inst = sch.F, sch.inst
    ell, m0, K0, L0, N1 = inst.ell, sch.m0, sch.K0, sch.L0, sch.N1
    masks = coins["masks"]
    msg1 = list(w) + list(masks)
    f1 = []
    for c in range(m0):
        chunk = [msg1[c * L0 + i] if c * L0 + i < N1 else 0 for i in range(L0)]
        f1.append(list(coins["p1"][c]) + chunk if sch.layout == "pad_first" else chunk + list(coins["p1"][c]))
    code0, aux = sch.codes[0], sch.aux
    W1cols = [code0.enc(col) for col in f1]
    pf = {sch.r_W1: [W1cols[c][x] for x in range(code0.n) for c in range(m0)]}
    # masked zero-check sumcheck
    yA, yB, yC = inst.rowvec(inst.A, w), inst.rowvec(inst.B, w), inst.rowvec(inst.C, w)
    tau, eps, al = rho["tau"], rho["eps"], rho["alpha"]

    def Qf(X):
        P = F.mul(eqf(F, tau, X), F.mul(mle(F, yA, X), mle(F, yB, X)) ^ mle(F, yC, X))
        return F.mul(eps, P) ^ mask_eval(F, masks, X)

    mu_t = reduce_xor(mask_eval(F, masks, bits(b, ell)) for b in range(1 << ell))
    pf[sch.r_mu] = [mu_t]
    for j in range(1, ell + 1):
        vals = []
        for Y in (0, 1, 2, 3):
            tot = 0
            for b in range(1 << (ell - j)):
                X = list(al[:j - 1]) + [Y] + bits(b, ell - j)
                tot ^= Qf(X)
            vals.append(tot)
        c0, c1, c2, c3 = interp4(F, vals)
        pf[sch.r_mu + j] = [c0, c2, c3]
    # gadget
    a, b, cc = mle(F, yA, al), mle(F, yB, al), mle(F, yC, al)
    r1, r2 = coins["rho1"], coins["rho2"]
    auxv = [r1, r2, F.mul(r1, r2), F.mul(r1, b) ^ F.mul(r2, a)]
    f2 = list(coins["p2"]) + auxv
    W2 = aux.enc(f2)
    pf[sch.r_W2] = W2
    lam = rho["lam"]
    T, U = r1 ^ F.mul(lam, a), r2 ^ F.mul(lam, b)
    pf[sch.r_TU] = [T, U]
    Tsc = pf[sch.r_mu] + [c for j in range(1, ell + 1) for c in pf[sch.r_mu + j]]
    R = reconstruct(F, Tsc, al)
    sig1, sig2, mu = public_sigma(sch, rho, T, U, R)
    g1, g2 = [list(c) for c in coins["g1"]], list(coins["g2"])
    if "g1_no_pads" in mods:  # control: blinder does not cover pad coordinates
        for c in range(m0):
            for i in range(sch.kappa0):
                g1[c][i] = 0
    G1cols = [code0.enc(col) for col in g1]
    G2 = aux.enc(g2)
    mup = reduce_xor(F.dot(g1[c], sig1[c]) for c in range(m0)) ^ F.dot(g2, sig2)
    pf[sch.r_G] = [G1cols[c][x] for x in range(code0.n) for c in range(m0)] + G2 + [mup]
    gam = rho["gamma"]
    u1 = [F.axpy(gam, f1[c], g1[c]) for c in range(m0)]
    u2 = F.axpy(gam, f2, g2)
    strings, pint = post_gamma(sch, u1, u2, sig1, rho)
    for i, st in enumerate(strings):
        pf[sch.rounds - len(strings) + 1 + i] = st
    E = eqf(F, tau, al)
    Malpha = mask_eval(F, masks, al)
    internals = {"u1": u1, "u2": u2, "f1": f1, "f2": f2, "sig1": sig1, "sig2": sig2, "mu": mu, "R": R,
                 "T": T, "U": U, "rho1": r1, "rho2": r2, "a": a, "b": b, "c": cc, "E": E, "Malpha": Malpha,
                 "Tsc": Tsc, "mup": mup, "v": pint["v"], "khat": pint["khat"], "masks": masks}
    return pf, internals


def rand_coins(sch, rng):
    F, ell = sch.F, sch.inst.ell
    r = lambda n: [rng.randrange(F.q) for _ in range(n)]
    return {"masks": r(3 * ell + 1), "p1": [r(sch.kappa0) for _ in range(sch.m0)], "rho1": rng.randrange(F.q),
            "rho2": rng.randrange(F.q), "p2": r(sch.kappa2), "g1": [r(sch.K0) for _ in range(sch.m0)], "g2": r(sch.K2)}


def coins_dim(sch):
    return 3 * sch.inst.ell + 1 + sch.m0 * sch.kappa0 + sch.kappa2 + sch.m0 * sch.K0 + sch.K2


def coins_from_vec(sch, vec, r1, r2):
    ell, it = sch.inst.ell, iter(vec)
    take = lambda n: [next(it) for _ in range(n)]
    c = {"masks": take(3 * ell + 1), "p1": [take(sch.kappa0) for _ in range(sch.m0)]}
    c["p2"] = take(sch.kappa2)
    c["g1"] = [take(sch.K0) for _ in range(sch.m0)]
    c["g2"] = take(sch.K2)
    c["rho1"], c["rho2"] = r1, r2
    return c


# ---------------------------------------------------------------- read program (SPEC §7.1)
def read_list(sch, rho, pf_lens, extra=()):
    ell, m0, n0, n2 = sch.inst.ell, sch.m0, sch.n0, sch.n2
    L = [(sch.r_mu, 0)] + [(sch.r_mu + j, c) for j in range(1, ell + 1) for c in range(3)]
    L += [(sch.r_TU, 0), (sch.r_TU, 1), (sch.r_G, m0 * n0 + n2)]
    rf = sch.rounds - len(sch.kinds) + 1
    lf = pf_lens[rf]
    L += [(rf, lf - sch.K2 + i) for i in range(sch.K2)]
    for kd in sch.kinds:
        r = sch.r_post[kd]
        if kd[0] == "fold":
            L += [(r, 0), (r, 1)]
        if kd[0] == "term":
            L += [(r, i) for i in range(sch.K[sch.S - 1])]
    for qq in rho["Q"][0]:
        L += [(sch.r_W1, qq * m0 + c) for c in range(m0)]
        L += [(sch.r_G, qq * m0 + c) for c in range(m0)]
    for s in range(1, sch.S):
        r = sch.r_post[("switch", s - 1)]
        ms = 1 << sch.mu[s]
        for qq in rho["Q"][s]:
            L += [(r, qq * ms + c) for c in range(ms)]
    for x in rho["S2"]:
        L += [(sch.r_W2, x), (sch.r_G, m0 * n0 + x)]
    # ---- controls only (never part of the SPEC read list)
    for ex in extra:
        kind = ex[0]
        if kind == "G1row":
            L += [(sch.r_G, ex[1] * m0 + c) for c in range(m0)]
        elif kind == "W1row":
            L += [(sch.r_W1, ex[1] * m0 + c) for c in range(m0)]
        elif kind == "allO":
            for s in range(1, sch.S):
                r = sch.r_post[("switch", s - 1)]
                L += [(r, i) for i in range((1 << sch.mu[s]) * sch.codes[s].n)]
    return L


def run_reads(pf, reads):
    ans = {}
    for (r, pos) in reads:
        val = pf[r][pos]
        assert val is not None, f"read of an undefined virtual cell {(r, pos)}"
        ans[(r, pos)] = val
    return ans


def view_vector(sch, rho, pf, extra=(), reveal=None):
    reads = read_list(sch, rho, {r: len(s) for r, s in pf.items()}, extra)
    ans = run_reads(pf, reads)
    keys = sorted(ans)
    vec = [ans[k] for k in keys]
    if reveal is not None:
        vec += reveal
    return vec, keys, ans


# ---------------------------------------------------------------- verifier decision (SPEC §7.2), answers only
def eqw(F, ths, mu):
    out = []
    for c in range(1 << mu):
        v = 1
        for j in range(1, mu + 1):
            bit = (c >> (mu - j)) & 1
            th = ths[j - 1]
            v = F.mul(v, th if bit else 1 ^ th)
        out.append(v)
    return out


def decision(sch, rho, ans):
    F, ell, m0, n0, n2 = sch.F, sch.inst.ell, sch.m0, sch.n0, sch.n2
    Tsc = [ans[(sch.r_mu, 0)]] + [ans[(sch.r_mu + j, c)] for j in range(1, ell + 1) for c in range(3)]
    R = reconstruct(F, Tsc, rho["alpha"])
    T, U = ans[(sch.r_TU, 0)], ans[(sch.r_TU, 1)]
    sig1, sig2, mu = public_sigma(sch, rho, T, U, R)
    gam = rho["gamma"]
    rf = sch.rounds - len(sch.kinds) + 1
    lf = max(p for (r, p) in ans if r == rf) + 1
    u2 = [ans[(rf, lf - sch.K2 + i)] for i in range(sch.K2)]
    run = ans[(sch.r_G, m0 * n0 + n2)] ^ F.mul(gam, mu) ^ F.dot(u2, sig2)
    k = [list(c) for c in sig1]
    ok = True
    for s in range(sch.S):
        for j in range(sch.mu[s]):
            r = sch.r_post[("fold", s, j)]
            c0, c2 = ans[(r, 0)], ans[(r, 1)]
            c1 = run ^ c2
            th = rho["theta"][s][j]
            run = c0 ^ F.mul(c1, th) ^ F.mul(c2, F.mul(th, th))
            k = fold(F, k, th)
        kp = k[0]
        ms = 1 << sch.mu[s]
        wts = eqw(F, rho["theta"][s], sch.mu[s])
        zs = []
        for qq in rho["Q"][s]:
            if s == 0:
                row = [ans[(sch.r_G, qq * m0 + c)] ^ F.mul(gam, ans[(sch.r_W1, qq * m0 + c)]) for c in range(m0)]
            else:
                r = sch.r_post[("switch", s - 1)]
                row = [ans[(r, qq * ms + c)] for c in range(ms)]
            zs.append(F.dot(wts, row))
        if s < sch.S - 1:
            khat = list(kp)
            for qq, z, zq in zip(rho["Q"][s], rho["zeta"][s], zs):
                khat = F.axpy(z, sch.codes[s].bas(qq), khat)
                run ^= F.mul(z, zq)
            k = reshape(khat, 1 << sch.mu[s + 1], sch.K[s + 1])
        else:
            r = sch.r_post[("term", s)]
            v = [ans[(r, i)] for i in range(sch.K[s])]
            ok &= F.dot(v, kp) == run
            ok &= all(F.dot(v, sch.codes[s].bas(qq)) == zq for qq, zq in zip(rho["Q"][s], zs))
    for x in rho["S2"]:
        ok &= F.dot(u2, sch.aux.bas(x)) == (ans[(sch.r_G, m0 * n0 + x)] ^ F.mul(gam, ans[(sch.r_W2, x)]))
    return ok


# ---------------------------------------------------------------- simulator S_B (SPEC §10.2) and Phi
def simulate_pf(sch, rho, sc):
    """sc: Tsc, T, U, u1 (m0 x K0), u2 (K2), f1 (n0 rows of m0), f2 (n2). Full virtual proof, no witness."""
    F, ell, m0, n0 = sch.F, sch.inst.ell, sch.m0, sch.n0
    Tsc, T, U, u1, u2, f1, f2 = sc["Tsc"], sc["T"], sc["U"], sc["u1"], sc["u2"], sc["f1"], sc["f2"]
    R = reconstruct(F, Tsc, rho["alpha"])
    sig1, sig2, mu = public_sigma(sch, rho, T, U, R)
    gam = rho["gamma"]
    pf = {sch.r_W1: [f1[x][c] for x in range(n0) for c in range(m0)], sch.r_mu: [Tsc[0]]}
    for j in range(1, ell + 1):
        pf[sch.r_mu + j] = Tsc[1 + 3 * (j - 1): 4 + 3 * (j - 1)]
    pf[sch.r_W2] = list(f2)
    pf[sch.r_TU] = [T, U]
    encs = [sch.codes[0].enc(c) for c in u1]
    G1 = [encs[c][x] ^ F.mul(gam, f1[x][c]) for x in range(n0) for c in range(m0)]
    e2 = sch.aux.enc(u2)
    G2 = [e2[x] ^ F.mul(gam, f2[x]) for x in range(sch.n2)]
    mup = reduce_xor(F.dot(u1[c], sig1[c]) for c in range(m0)) ^ F.dot(u2, sig2) ^ F.mul(gam, mu)
    pf[sch.r_G] = G1 + G2 + [mup]
    strings, pint = post_gamma(sch, u1, u2, sig1, rho)
    for i, st in enumerate(strings):
        pf[sch.rounds - len(strings) + 1 + i] = st
    return pf, pint


def phi_pf(sch, rho, Y):
    """Phi_Sigma(x, rho, Y): virtual proof defined ONLY on cells determined by Y = (Tsc, T, U, W1rows{q}, W2cells{x}, u1, u2).
    Undefined cells are None; run_reads asserts the read program never touches them."""
    F, ell, m0, n0, n2 = sch.F, sch.inst.ell, sch.m0, sch.n0, sch.n2
    Tsc, T, U, W1rows, W2cells, u1, u2 = Y
    R = reconstruct(F, Tsc, rho["alpha"])
    sig1, sig2, mu = public_sigma(sch, rho, T, U, R)
    gam = rho["gamma"]
    W1 = [None] * (m0 * n0)
    G = [None] * (m0 * n0 + n2 + 1)
    for qq, row in W1rows.items():
        for c in range(m0):
            W1[qq * m0 + c] = row[c]
            G[qq * m0 + c] = sch.codes[0].enc_at(u1[c], qq) ^ F.mul(gam, row[c])
    W2 = [None] * n2
    for x, val in W2cells.items():
        W2[x] = val
        G[m0 * n0 + x] = sch.aux.enc_at(u2, x) ^ F.mul(gam, val)
    G[m0 * n0 + n2] = reduce_xor(F.dot(u1[c], sig1[c]) for c in range(m0)) ^ F.dot(u2, sig2) ^ F.mul(gam, mu)
    pf = {sch.r_W1: W1, sch.r_mu: [Tsc[0]], sch.r_W2: W2, sch.r_TU: [T, U], sch.r_G: G}
    for j in range(1, ell + 1):
        pf[sch.r_mu + j] = Tsc[1 + 3 * (j - 1): 4 + 3 * (j - 1)]
    strings, _ = post_gamma(sch, u1, u2, sig1, rho)
    for i, st in enumerate(strings):
        pf[sch.rounds - len(strings) + 1 + i] = st
    return pf


def Y_real(sch, rho, pf, internals):
    m0 = sch.m0
    Tsc = internals["Tsc"]
    T, U = pf[sch.r_TU]
    W1rows = {qq: pf[sch.r_W1][qq * m0:(qq + 1) * m0] for qq in sorted(set(rho["Q"][0]))}
    W2cells = {x: pf[sch.r_W2][x] for x in sorted(set(rho["S2"]))}
    return (Tsc, T, U, W1rows, W2cells, internals["u1"], internals["u2"])


def Y_flat(Y):
    Tsc, T, U, W1rows, W2cells, u1, u2 = Y
    out = list(Tsc)
    for qq in sorted(W1rows):
        out += W1rows[qq]
    for x in sorted(W2cells):
        out.append(W2cells[x])
    for c in u1:
        out += c
    out += u2
    return out, (T, U)


def sim_dim(sch):
    return 3 * sch.inst.ell + 1 + sch.m0 * sch.K0 + sch.K2 + sch.n0 * sch.m0 + sch.n2


def sim_from_vec(sch, vec, T, U):
    ell, it = sch.inst.ell, iter(vec)
    take = lambda n: [next(it) for _ in range(n)]
    sc = {"Tsc": take(3 * ell + 1), "u1": [take(sch.K0) for _ in range(sch.m0)], "u2": take(sch.K2)}
    sc["f1"] = [take(sch.m0) for _ in range(sch.n0)]
    sc["f2"] = take(sch.n2)
    sc["T"], sc["U"] = T, U
    return sc
