#!/usr/bin/env python3
"""G03 soundness analyst -- brute-force small-field analogues of every B0 round-by-round bound.

Self-contained, stdlib only, deterministic (fixed seeds).  Run:
    python3 -I evidence/G03_soundness/soundness_checks.py
Every check prints PASS/FAIL lines; the final line is SUMMARY.

Notation follows evidence/G02/PLAN.md section 5 (construction B0) and the G03 soundness
report returned to the coordinator.  Characteristic 2 throughout: + is XOR, - is +.

Checks
  A  tau round      : zero-check Schwartz-Zippel, #{tau in F^k : r~(tau)=0} <= k|F|^(k-1)
  B  eps round      : eps*r~ + mu*_mask = mu~ has <= 1 root (F) / <= 1 root (F^x)
  C  sumcheck round : true round polynomial H_j has degree <= 3 for ARBITRARY decoded (w, masks);
                      compressed (c0,c2,c3) reconstruction; flips <= 3; tightness 3
  D  lambda round   : elimination of the ADAPTIVE (T,U) -- {lambda : exists T,U with L1,L2,L3}
                      equals the root set of the prefix-fixed Phi(lambda), |.| <= 2; tightness 2;
                      eps*E = 0 case; completeness
  E  eta round      : batched-claim identity <m1,s1>+<m2,s2>+mu == e1+eta e2+eta^2 e3 (PLAN formulas);
                      <= 2 roots for every nonzero (e1,e2,e3)
  F  gamma round    : two-code terminal over GF(64) Reed-Solomon codes; adaptive (u1,u2) after gamma;
                      #bad gamma <= MCAbad(C1)+MCAbad(C2)+Lambda1*Lambda2 when not Relaxed;
                      MCAbad(C) <= n (ArkLib rs_mcaError_le_of_le_relUDR) and <= max(n d,1)+1 (z-lean Z6)
  G  query round    : with/without replacement acceptance vs (1-delta)^t
  H  zero challenges: eps/lambda/eta/gamma = 0 are ordinary counted roots (domain F is sound)
  I  end-to-end RBR harness (message level, GF(32), k=2): every round of the B0 state function
                      tau..eta, adaptive/adversarial prover, flips per prefix <= ledger; prover-move law
"""
import itertools
import random
import sys
from fractions import Fraction

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok)))
    print(("PASS " if ok else "FAIL ") + name + (("  :: " + detail) if detail else ""))


# --------------------------------------------------------------------------------------------
# GF(2^m) arithmetic (own tables; primitive polynomials verified at construction)
# --------------------------------------------------------------------------------------------
class GF:
    PRIM = {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011, 8: 0b100011101}

    def __init__(self, m):
        self.m, self.q = m, 1 << m
        poly = self.PRIM[m]
        exp = [0] * (2 * self.q)
        log = [0] * self.q
        x = 1
        for i in range(self.q - 1):
            exp[i] = x
            log[x] = i
            x <<= 1
            if x & self.q:
                x ^= poly
        assert len(set(exp[: self.q - 1])) == self.q - 1, "polynomial not primitive"
        for i in range(self.q - 1, 2 * self.q):
            exp[i] = exp[i - (self.q - 1)]
        self.exp, self.log = exp, log
        self.elems = list(range(self.q))
        self.units = list(range(1, self.q))

    def mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        return self.exp[self.log[a] + self.log[b]]

    def inv(self, a):
        assert a != 0
        return self.exp[(self.q - 1 - self.log[a]) % (self.q - 1)]

    def pw(self, a, e):
        r = 1
        for _ in range(e):
            r = self.mul(r, a)
        return r

    def dot(self, u, v):
        r = 0
        for a, b in zip(u, v):
            r ^= self.mul(a, b)
        return r

    def peval(self, coeffs, x):  # coeffs low -> high
        r = 0
        for c in reversed(coeffs):
            r = self.mul(r, x) ^ c
        return r

    def rand(self, rng):
        return rng.randrange(self.q)

    def randnz(self, rng):
        return rng.randrange(1, self.q)


def eq_point(F, i_bits, X):
    """eq(i, X) = prod_l (i_l X_l + (1+i_l)(1+X_l)) in char 2."""
    r = 1
    for b, x in zip(i_bits, X):
        r = F.mul(r, x if b else (1 ^ x))
    return r


def cube(k):
    return list(itertools.product((0, 1), repeat=k))


def mle_eval(F, vec, X):
    """multilinear extension of vec (indexed by cube(k) order) at X in F^k."""
    k = len(X)
    r = 0
    for idx, bits in enumerate(cube(k)):
        if vec[idx]:
            r ^= F.mul(vec[idx], eq_point(F, bits, X))
    return r


# --------------------------------------------------------------------------------------------
# A. tau round: Schwartz-Zippel for the zero-check MLE
# --------------------------------------------------------------------------------------------
def check_A():
    rng = random.Random(1)
    for m, k, exhaustive in ((2, 2, True), (3, 2, True), (3, 3, False), (4, 2, False)):
        F = GF(m)
        q = F.q
        pts = list(itertools.product(F.elems, repeat=k))
        bound = k * q ** (k - 1)
        if exhaustive:
            vecs = (v for v in itertools.product(F.elems, repeat=2 ** k) if any(v))
        else:
            vecs = []
            for _ in range(400):
                v = [F.rand(rng) for _ in range(2 ** k)]
                if any(v):
                    vecs.append(v)
            for pos in range(2 ** k):  # weight-one vectors: the tight case
                v = [0] * (2 ** k)
                v[pos] = F.randnz(rng)
                vecs.append(v)
        worst = 0
        count = 0
        for v in vecs:
            count += 1
            z = sum(1 for t in pts if mle_eval(F, v, t) == 0)
            worst = max(worst, z)
        check(f"A tau SZ GF(2^{m}) k={k} ({'all' if exhaustive else count} nonzero residual vectors)",
              worst <= bound,
              f"max zeros {worst} / {q**k} = {Fraction(worst, q**k)} <= k/|F| = {Fraction(k, q)}")


# --------------------------------------------------------------------------------------------
# B. eps round
# --------------------------------------------------------------------------------------------
def check_B():
    F = GF(4 + 0)  # GF(16)
    worstF = worstU = 0
    for rt in F.units:
        for delta in F.elems:
            cF = sum(1 for e in F.elems if F.mul(e, rt) == delta)
            cU = sum(1 for e in F.units if F.mul(e, rt) == delta)
            worstF, worstU = max(worstF, cF), max(worstU, cU)
    check("B eps round GF(16): exhaustive over (r~(tau)!=0, mu~-mu*)",
          worstF <= 1 and worstU <= 1, f"max roots F:{worstF}  F^x:{worstU}  -> 1/|F| resp. 1/(|F|-1)")


# --------------------------------------------------------------------------------------------
# Shared random B0 instance (square R1CS, Review/R1CS.lean shape: rows = n_x + n_w)
# --------------------------------------------------------------------------------------------
class Instance:
    def __init__(self, F, k, n_x, rng, satisfiable_w=None):
        self.F, self.k = F, k
        N = 2 ** k
        self.N, self.n_x, self.n_w = N, n_x, N - n_x
        rnd = lambda: F.rand(rng)
        self.A = [[rnd() for _ in range(N)] for _ in range(N)]
        self.B = [[rnd() for _ in range(N)] for _ in range(N)]
        self.C = [[rnd() for _ in range(N)] for _ in range(N)]
        self.x = [1] + [rnd() for _ in range(n_x - 1)]  # z_0 = 1 constant
        if satisfiable_w is not None:  # make (x, w) satisfy by fixing column 0 of C
            z = self.x + satisfiable_w
            for i in range(N):
                a, b, c = F.dot(self.A[i], z), F.dot(self.B[i], z), F.dot(self.C[i], z)
                self.C[i][0] ^= F.mul(a, b) ^ c

    def z(self, w):
        return self.x + list(w)

    def residual(self, w):
        F, z = self.F, self.z(w)
        out = []
        for i in range(self.N):
            a, b, c = F.dot(self.A[i], z), F.dot(self.B[i], z), F.dot(self.C[i], z)
            out.append(F.mul(a, b) ^ c)
        return out

    def Mz(self, M, w):
        return [self.F.dot(row, self.z(w)) for row in M]

    def rowcomb(self, M, alpha):
        """r_M(alpha)_j = sum_i eq(i,alpha) M[i][j]"""
        F = self.F
        cb = cube(self.k)
        out = [0] * self.N
        for i, bits in enumerate(cb):
            e = eq_point(F, bits, alpha)
            if e:
                for j in range(self.N):
                    out[j] ^= F.mul(e, M[i][j])
        return out


def mask_eval(F, masks, tail, X):
    """M(X) = tail + sum_j s_j(X_j) prod_{l>j} X_l,  s_j(X) = sum_{e=1..3} m_{j,e} X^e."""
    k = len(X)
    r = tail
    for j in range(k):
        s = 0
        for e in range(3):
            s ^= F.mul(masks[j][e], F.pw(X[j], e + 1))
        for l in range(j + 1, k):
            s = F.mul(s, X[l])
        r ^= s
    return r


class Q:
    """Q = eps P + M for DECODED (arbitrary) w and masks."""

    def __init__(self, inst, w, masks, tail, tau, eps):
        self.inst, self.F = inst, inst.F
        self.Az, self.Bz, self.Cz = inst.Mz(inst.A, w), inst.Mz(inst.B, w), inst.Mz(inst.C, w)
        self.masks, self.tail, self.tau, self.eps = masks, tail, tau, eps

    def P(self, X):
        F = self.F
        a, b, c = mle_eval(F, self.Az, X), mle_eval(F, self.Bz, X), mle_eval(F, self.Cz, X)
        return F.mul(self.eqtau(X), F.mul(a, b) ^ c)

    def eqtau(self, X):
        r = 1
        for t, x in zip(self.tau, X):
            r = self.F.mul(r, self.F.mul(t, x) ^ self.F.mul(1 ^ t, 1 ^ x))
        return r

    def __call__(self, X):
        return self.F.mul(self.eps, self.P(X)) ^ mask_eval(self.F, self.masks, self.tail, X)

    def round_poly_values(self, prefix):
        """H_j(X) = sum_{b} Q(prefix, X, b) for every X in F."""
        k = self.inst.k
        rest = k - len(prefix) - 1
        vals = []
        for X in self.F.elems:
            s = 0
            for b in itertools.product((0, 1), repeat=rest):
                s ^= self(tuple(prefix) + (X,) + b)
            vals.append(s)
        return vals


def interp_coeffs(F, xs, ys):
    """Lagrange interpolation -> coefficient list (low -> high), char 2."""
    n = len(xs)
    coeffs = [0] * n
    for i in range(n):
        num = [1]
        den = 1
        for j in range(n):
            if j == i:
                continue
            num = [0] + num  # multiply by X
            for d in range(len(num) - 1):
                num[d] ^= F.mul(xs[j], num[d + 1])
            den = F.mul(den, xs[i] ^ xs[j])
        f = F.mul(ys[i], F.inv(den))
        for d in range(n):
            coeffs[d] ^= F.mul(f, num[d])
    return coeffs


def poly_from_compressed(F, run, c0, c2, c3):
    c1 = run ^ c2 ^ c3  # char 2: h(0)+h(1) = c1+c2+c3 = run
    return [c0, c1, c2, c3]


# --------------------------------------------------------------------------------------------
# C. sumcheck rounds
# --------------------------------------------------------------------------------------------
def check_C():
    F = GF(5)
    rng = random.Random(3)
    deg_ok = True
    flips_ok = True
    worst = 0
    tight = 0
    sum_ok = True
    trials = 0
    for _ in range(6):
        k = 3
        inst = Instance(F, k, 2, rng)
        w = [F.rand(rng) for _ in range(inst.n_w)]
        masks = [[F.rand(rng) for _ in range(3)] for _ in range(k)]
        tail = F.rand(rng)
        tau = tuple(F.rand(rng) for _ in range(k))
        eps = F.randnz(rng)
        q = Q(inst, w, masks, tail, tau, eps)
        # initial sum: sum_x Q(x) = eps r~(tau) + s_1(1)
        tot = 0
        for b in cube(k):
            tot ^= q(b)
        rt = mle_eval(F, inst.residual(w), tau)
        s11 = masks[0][0] ^ masks[0][1] ^ masks[0][2]
        sum_ok &= (tot == (F.mul(eps, rt) ^ s11))
        prefix = []
        for j in range(k):
            vals = q.round_poly_values(prefix)
            co = interp_coeffs(F, [0, 1, 2, 3, 4], [vals[x] for x in (0, 1, 2, 3, 4)])
            deg_ok &= (co[4] == 0)
            # truth vs interpolant everywhere
            co3 = co[:4]
            deg_ok &= all(F.peval(co3, X) == vals[X] for X in F.elems)
            H = co3
            trueRun = vals[0] ^ vals[1]
            for _ in range(30):
                trials += 1
                run = F.rand(rng)
                if run == trueRun:
                    continue  # state 1, not conditioned on
                h = poly_from_compressed(F, run, F.rand(rng), F.rand(rng), F.rand(rng))
                assert F.peval(h, 0) ^ F.peval(h, 1) == run
                fl = sum(1 for a in F.elems if F.peval(h, a) == F.peval(H, a))
                worst = max(worst, fl)
                flips_ok &= fl <= 3
            # adversarial: h = H + c (X+r1)(X+r2)(X+r3) with D(0)+D(1) != 0  -> exactly 3 flips
            for _ in range(200):
                r1, r2, r3 = rng.sample(F.elems, 3)
                c = F.randnz(rng)
                D = [F.mul(c, F.mul(r1, F.mul(r2, r3))), F.mul(c, F.mul(r1, r2) ^ F.mul(r1, r3) ^ F.mul(r2, r3)),
                     F.mul(c, r1 ^ r2 ^ r3), c]
                if F.peval(D, 0) ^ F.peval(D, 1) == 0:
                    continue
                h = [H[i] ^ D[i] for i in range(4)]
                fl = sum(1 for a in F.elems if F.peval(h, a) == F.peval(H, a))
                tight = max(tight, fl)
                flips_ok &= fl <= 3
                break
            prefix.append(F.rand(rng))
    check("C sum_x Q(x) = eps*r~(tau) + s_1(1) for arbitrary decoded (w, masks)", sum_ok)
    check("C true round polynomial H_j has degree <= 3 (arbitrary decoded w, masks), GF(32) k=3", deg_ok)
    check("C sumcheck flips per false prefix <= 3 (compressed messages, c1 = run+c2+c3)", flips_ok,
          f"random max {worst}, adversarial max {tight} (bound 3 attained)")


# --------------------------------------------------------------------------------------------
# D. lambda round (product gadget) -- elimination of adaptive (T, U)
# --------------------------------------------------------------------------------------------
def gadget_ok(F, lam, eE, a, b, c, Ma, R, rho1, rho2, pi, sig, T, U):
    """L1 and L2 and L3 for a GIVEN (T, U) -- no elimination assumed."""
    if (rho1 ^ F.mul(lam, a)) != T or (rho2 ^ F.mul(lam, b)) != U:
        return False
    L1 = L2 = True
    l2 = F.mul(lam, lam)
    lhs = F.mul(eE, pi) ^ F.mul(F.mul(eE, lam), sig) ^ F.mul(l2, F.mul(eE, c)) ^ F.mul(l2, Ma)
    rhs = F.mul(l2, R) ^ F.mul(eE, F.mul(T, U))
    return L1 and L2 and (lhs == rhs)


def phi_coeffs(F, eE, a, b, c, Ma, R, rho1, rho2, pi, sig):
    Qa = F.mul(eE, F.mul(a, b) ^ c) ^ Ma
    return [F.mul(eE, pi ^ F.mul(rho1, rho2)),
            F.mul(eE, sig ^ F.mul(rho1, b) ^ F.mul(rho2, a)),
            Qa ^ R]


def check_D():
    F = GF(3)
    rng = random.Random(4)
    exact = True
    le2 = True
    tight = 0
    insts = []
    for _ in range(5):
        insts.append([F.rand(rng) for _ in range(6)])
    insts.append([0, F.randnz(rng), F.randnz(rng), F.randnz(rng), F.rand(rng), F.rand(rng)])  # eE = 0
    n = 0
    for eE, a, b, c, Ma, R in insts:
        Qa = F.mul(eE, F.mul(a, b) ^ c) ^ Ma
        if Qa == R:
            R ^= 1  # condition on a FALSE claim Q(alpha) != R
        for aux in itertools.product(F.elems, repeat=4):
            n += 1
            brute = set()
            for lam in F.elems:
                if any(gadget_ok(F, lam, eE, a, b, c, Ma, R, *aux, T, U)
                       for T in F.elems for U in F.elems):
                    brute.add(lam)
            ph = phi_coeffs(F, eE, a, b, c, Ma, R, *aux)
            roots = {lam for lam in F.elems if F.peval(ph, lam) == 0}
            exact &= (brute == roots)
            le2 &= len(brute) <= 2
            tight = max(tight, len(brute))
    check("D lambda: {lam : exists adaptive (T,U) passing L1,L2,L3} == roots of prefix-fixed Phi (GF(8), all aux)",
          exact, f"{n} (instance, aux) pairs incl. eps*E = 0")
    check("D lambda: <= 2 flipping challenges; bound attained", le2 and tight == 2, f"max {tight}")
    # completeness: honest aux and true claim -> every lambda passes with honest T,U
    F = GF(5)
    ok = True
    for _ in range(200):
        eE, a, b, c, Ma = (F.rand(rng) for _ in range(5))
        R = F.mul(eE, F.mul(a, b) ^ c) ^ Ma
        rho1, rho2 = F.rand(rng), F.rand(rng)
        pi, sig = F.mul(rho1, rho2), F.mul(rho1, b) ^ F.mul(rho2, a)
        for lam in F.elems:
            T, U = rho1 ^ F.mul(lam, a), rho2 ^ F.mul(lam, b)
            ok &= gadget_ok(F, lam, eE, a, b, c, Ma, R, rho1, rho2, pi, sig, T, U)
    check("D gadget completeness (TU = pi + lam*sigma + lam^2 ab, char 2), GF(32), all lambda", ok)


# --------------------------------------------------------------------------------------------
# E. eta round: PLAN sigma1, sigma2, mu formulas give exactly e1 + eta e2 + eta^2 e3
# --------------------------------------------------------------------------------------------
def check_E():
    F = GF(8)
    rng = random.Random(5)
    ok = True
    for _ in range(300):
        k = 2
        inst = Instance(F, k, 2, rng)
        w = [F.rand(rng) for _ in range(inst.n_w)]  # arbitrary decoded (malicious) witness
        masks = [[F.rand(rng) for _ in range(3)] for _ in range(k)]
        tail = F.rand(rng)
        tau = [F.rand(rng) for _ in range(k)]
        alpha = [F.rand(rng) for _ in range(k)]
        eps, lam, eta = F.rand(rng), F.rand(rng), F.rand(rng)
        rho1, rho2, pi, sig = (F.rand(rng) for _ in range(4))  # arbitrary decoded aux
        T, U, R = F.rand(rng), F.rand(rng), F.rand(rng)  # arbitrary prover values
        E = 1
        for t, x in zip(tau, alpha):
            E = F.mul(E, F.mul(t, x) ^ F.mul(1 ^ t, 1 ^ x))
        eE = F.mul(eps, E)
        rA, rB, rC = inst.rowcomb(inst.A, alpha), inst.rowcomb(inst.B, alpha), inst.rowcomb(inst.C, alpha)
        nx = inst.n_x
        apub, bpub, cpub = F.dot(rA[:nx], inst.x), F.dot(rB[:nx], inst.x), F.dot(rC[:nx], inst.x)
        aw, bw, cw = F.dot(rA[nx:], w), F.dot(rB[nx:], w), F.dot(rC[nx:], w)
        a, b, c = apub ^ aw, bpub ^ bw, cpub ^ cw
        # sanity: row combination == MLE evaluation
        ok &= a == mle_eval(F, inst.Mz(inst.A, w), alpha)
        Ma = mask_eval(F, masks, tail, alpha)
        l2, e2_ = F.mul(lam, lam), F.mul(eta, eta)
        # sigma1 on (w, masks, tail)
        s1w = [F.mul(lam, rA[nx + j]) ^ F.mul(F.mul(eta, lam), rB[nx + j]) ^
               F.mul(F.mul(e2_, F.mul(l2, eE)), rC[nx + j]) for j in range(inst.n_w)]
        s1m = []
        for j in range(k):
            suf = 1
            for l in range(j + 1, k):
                suf = F.mul(suf, alpha[l])
            for e in range(3):
                s1m.append(F.mul(F.mul(e2_, l2), F.mul(suf, F.pw(alpha[j], e + 1))))
        s1t = F.mul(e2_, l2)
        m1 = list(w) + [masks[j][e] for j in range(k) for e in range(3)] + [tail]
        s1 = s1w + s1m + [s1t]
        m2 = [rho1, rho2, pi, sig]
        s2 = [1, eta, F.mul(e2_, eE), F.mul(F.mul(e2_, eE), lam)]
        mu = T ^ F.mul(lam, apub) ^ F.mul(eta, U ^ F.mul(lam, bpub)) ^ \
            F.mul(e2_, F.mul(l2, R) ^ F.mul(eE, F.mul(T, U)) ^ F.mul(F.mul(l2, eE), cpub))
        lhs = F.dot(m1, s1) ^ F.dot(m2, s2) ^ mu
        e1 = rho1 ^ F.mul(lam, a) ^ T
        e2 = rho2 ^ F.mul(lam, b) ^ U
        e3 = F.mul(eE, pi) ^ F.mul(F.mul(eE, lam), sig) ^ F.mul(l2, F.mul(eE, c)) ^ F.mul(l2, Ma) ^ \
            F.mul(l2, R) ^ F.mul(eE, F.mul(T, U))
        ok &= lhs == (e1 ^ F.mul(eta, e2) ^ F.mul(e2_, e3))
    check("E batched hidden claim == e1 + eta e2 + eta^2 e3 (PLAN sigma1/sigma2/mu, arbitrary decoded data)", ok,
          "300 random GF(256) instances incl. random zeros")
    F = GF(4)
    worst = 0
    for e in itertools.product(F.elems, repeat=3):
        if not any(e):
            continue
        worst = max(worst, sum(1 for t in F.elems if F.peval(list(e), t) == 0))
    check("E eta: every nonzero (e1,e2,e3) over GF(16) has <= 2 roots", worst <= 2, f"max {worst}")


# --------------------------------------------------------------------------------------------
# F. gamma round: two-code terminal with adaptive (u1,u2), MCA, list terms
# --------------------------------------------------------------------------------------------
class RS:
    """RS[pts, K] (degree < K).  close() is EXACT list decoding for n - errs >= K: every codeword
    within errs errors agrees with y on >= K positions, hence is the interpolant of some K-subset."""

    def __init__(self, F, pts, K):
        self.F, self.pts, self.K, self.n = F, pts, K, len(pts)
        self.d = self.n - K + 1
        self.subsets = list(itertools.combinations(range(self.n), K))

    def enc(self, m):
        return tuple(self.F.peval(list(m), p) for p in self.pts)

    def rand_word(self, rng):
        return self.enc([self.F.rand(rng) for _ in range(self.K)])

    def agree(self, u, v):
        return sum(1 for a, b in zip(u, v) if a == b)

    def close(self, y, errs):
        """messages of all codewords within errs errors of y."""
        assert self.n - errs >= self.K
        need = self.n - errs
        out = {}
        for S in self.subsets:
            m = tuple(interp_coeffs(self.F, [self.pts[i] for i in S], [y[i] for i in S]))
            if m in out:
                continue
            c = self.enc(m)
            if self.agree(c, y) >= need:
                out[m] = c
        return out  # dict message -> codeword

    def in_restricted(self, u, T):
        """u|T in C|T ?"""
        T = sorted(T)
        if len(T) <= self.K:
            return True
        F = self.F
        xs = [self.pts[i] for i in T[: self.K]]
        ys = [u[i] for i in T[: self.K]]
        co = interp_coeffs(F, xs, ys)
        return all(F.peval(co, self.pts[i]) == u[i] for i in T[self.K:])


def lin(F, a, b, g):
    return tuple(x ^ F.mul(g, y) for x, y in zip(a, b))


def mca_bad_seeds(code, G, W, errs):
    """{gamma : exists T, |T| >= n - errs, (G+gamma W)|T in C|T, and G|T or W|T not in C|T}.
    Exact: badness is monotone in T and T lies inside the agreement set of some close codeword."""
    F = code.F
    bad = set()
    for g in F.elems:
        y = lin(F, G, W, g)
        for m, c in code.close(y, errs).items():
            A = [i for i in range(code.n) if c[i] == y[i]]
            if not (code.in_restricted(G, A) and code.in_restricted(W, A)):
                bad.add(g)
                break
    return bad


def joint_list(code, G, W, errs):
    """2-interleaved list: message pairs (a, b) with a COMMON agreement set of size >= n - errs."""
    out = []
    for ma, ca in code.close(G, errs).items():
        for mb, cb in code.close(W, errs).items():
            S = sum(1 for s in range(code.n) if ca[s] == G[s] and cb[s] == W[s])
            if S >= code.n - errs:
                out.append((ma, mb))
    return out


def gamma_round(F, C1, C2, e1, e2, G1, W1, G2, W2, v1, v2, mu, mup):
    """returns (#gamma with exists (u1,u2) GammaState, MCAbad1, MCAbad2, Lambda1, Lambda2, relaxed)"""
    jl1, jl2 = joint_list(C1, G1, W1, e1), joint_list(C2, G2, W2, e2)
    relaxed = any(F.dot(a1, v1) ^ F.dot(a2, v2) == mup and F.dot(b1, v1) ^ F.dot(b2, v2) == mu
                  for (a1, b1) in jl1 for (a2, b2) in jl2)
    flips = set()
    for g in F.elems:
        U1 = list(C1.close(lin(F, G1, W1, g), e1))
        if not U1:
            continue
        U2 = list(C2.close(lin(F, G2, W2, g), e2))
        target = mup ^ F.mul(g, mu)
        s2 = {F.dot(u2, v2) for u2 in U2}
        if any((target ^ F.dot(u1, v1)) in s2 for u1 in U1):
            flips.add(g)
    return (len(flips), mca_bad_seeds(C1, G1, W1, e1), mca_bad_seeds(C2, G2, W2, e2),
            len(jl1), len(jl2), relaxed)


def check_F():
    F = GF(6)
    rng = random.Random(6)
    pts1 = rng.sample(F.units, 8)   # n1 = 8, K1 = 2, d1 = 7, relUDR = 3/8
    pts2 = rng.sample(F.units, 6)   # n2 = 6, K2 = 2, d2 = 5, relUDR = 2/6
    C1, C2 = RS(F, pts1, 2), RS(F, pts2, 2)
    e1, e2 = 3, 2                   # radius exactly relUDR (ArkLib rs_mcaError_le_of_le_relUDR)
    rw = lambda n: tuple(F.rand(rng) for _ in range(n))

    def noisy(code, errs):
        c = list(code.rand_word(rng))
        for s in rng.sample(range(code.n), errs):
            c[s] ^= F.randnz(rng)
        return tuple(c)

    ok = True
    ok_mca_ark = True
    worst = {"flips": 0, "mca1": 0, "mca2": 0}
    cases = 0
    families = []
    # (1) random words, (2) close words with false claim, (3) W far + G built to make gamma0 MCA-bad,
    # (4) individually close but NOT jointly close, (5) codewords with false claim (pure 1/|F| term)
    for fam in range(5):
        for _ in range(12):
            v1, v2 = rw(2), rw(2)
            if fam == 0:
                G1, W1, G2, W2 = rw(8), rw(8), rw(6), rw(6)
            elif fam == 1:
                G1, W1, G2, W2 = noisy(C1, 3), noisy(C1, 2), noisy(C2, 1), noisy(C2, 2)
            elif fam == 2:
                g0 = F.randnz(rng)
                W1 = noisy(C1, 5)                          # far (5 > 3 errors)
                base = C1.rand_word(rng)
                G1 = tuple(base[s] ^ F.mul(g0, W1[s]) for s in range(8))  # G1 + g0 W1 = codeword
                G2, W2 = noisy(C2, 1), noisy(C2, 1)
            elif fam == 3:
                c0 = C1.rand_word(rng)
                c1 = C1.rand_word(rng)
                G1 = list(c0); W1 = list(c1)
                for s in (0, 1, 2):
                    G1[s] ^= F.randnz(rng)
                for s in (3, 4, 5):
                    W1[s] ^= F.randnz(rng)
                G1, W1 = tuple(G1), tuple(W1)              # each 3-close, jointly only 2 common columns
                G2, W2 = noisy(C2, 0), noisy(C2, 0)
            else:
                G1, W1 = noisy(C1, 0), noisy(C1, 0)
                G2, W2 = noisy(C2, 0), noisy(C2, 0)
            # choose mu, mu' to make the claim FALSE (not Relaxed) but leave gamma-roots available
            mu, mup = F.rand(rng), F.rand(rng)
            fl, m1, m2, L1, L2, rel = gamma_round(F, C1, C2, e1, e2, G1, W1, G2, W2, v1, v2, mu, mup)
            if rel:
                continue
            cases += 1
            bound = len(m1) + len(m2) + L1 * L2
            ok &= fl <= bound and L1 <= 1 and L2 <= 1
            ok_mca_ark &= len(m1) <= C1.n and len(m2) <= C2.n
            worst["flips"] = max(worst["flips"], fl)
            worst["mca1"] = max(worst["mca1"], len(m1))
            worst["mca2"] = max(worst["mca2"], len(m2))
            families.append(fam)
    check("F gamma (two RS codes, GF(64), radius = relUDR): flips <= MCAbad1 + MCAbad2 + Lambda1*Lambda2 "
          "for every non-Relaxed prefix", ok and cases > 30, f"{cases} prefixes, worst {worst}")
    check("F MCA bad seeds <= n (ArkLib rs_mcaError_le_of_le_relUDR: n/|F|) on all tested prefixes",
          ok_mca_ark)
    # z-lean Z6 radius 3*delta < d/n: C1 2 errors (6/8*... 2/8*3 = 0.75 < 7/8), bound max(n delta,1)+1 = 3
    zl_ok = True
    zl_worst = 0
    for _ in range(25):
        W1 = noisy(C1, rng.choice((3, 4, 5)))
        g0 = F.randnz(rng)
        base = C1.rand_word(rng)
        G1 = tuple(base[s] ^ F.mul(g0, W1[s]) for s in range(8))
        bad = mca_bad_seeds(C1, G1, W1, 2)
        zl_worst = max(zl_worst, len(bad))
        zl_ok &= len(bad) <= 3
    check("F z-lean MCA_unique_decoding_bound shape: 3*delta < d/n (2 errors of 8), bad seeds <= max(n delta,1)+1 = 3",
          zl_ok, f"worst {zl_worst}")
    # pure linear term: codeword pairs (no MCA event) with false claim -> exactly <= 1 flip, attained
    att = 0
    for _ in range(40):
        G1, W1, G2, W2 = noisy(C1, 0), noisy(C1, 0), noisy(C2, 0), noisy(C2, 0)
        v1, v2 = rw(2), rw(2)
        jl1, jl2 = joint_list(C1, G1, W1, e1), joint_list(C2, G2, W2, e2)
        (a1, b1), (a2, b2) = jl1[0], jl2[0]
        A = F.dot(a1, v1) ^ F.dot(a2, v2)
        B = F.dot(b1, v1) ^ F.dot(b2, v2)
        mu = B ^ F.randnz(rng)               # W-claim false
        gstar = F.rand(rng)
        mup = A ^ F.mul(gstar, B ^ mu)       # makes gamma* the unique root of (A-mu') + g (B-mu)
        fl, m1, m2, L1, L2, rel = gamma_round(F, C1, C2, e1, e2, G1, W1, G2, W2, v1, v2, mu, mup)
        att = max(att, fl)
        if rel or fl > 1 or m1 or m2:
            att = 99
    check("F gamma linear term: codeword pairs, false claim -> exactly one flipping gamma (1/|F| tight)",
          att == 1, f"max {att}")


# --------------------------------------------------------------------------------------------
# G. query round
# --------------------------------------------------------------------------------------------
def check_G():
    ok = True
    for n in (16, 64, 1024):
        for delta in (Fraction(1, 4), Fraction(3, 8)):
            Amax = -(-((1 - delta) * n).numerator // ((1 - delta) * n).denominator) - 1  # ceil - 1 (< (1-d)n)
            for t in (1, 5, 12):
                with_r = Fraction(Amax, n) ** t
                without = Fraction(1)
                for i in range(t):
                    without *= Fraction(max(Amax - i, 0), n - i)
                ok &= with_r <= (1 - delta) ** t and without <= with_r
    check("G spot-check: with replacement (A/n)^t <= (1-delta)^t; without replacement <= with replacement", ok)
    # exhaustive tiny model: n=6, agreement set size A=3, t=2 ordered samples with replacement
    n, A, t = 6, 3, 2
    good = set(range(A))
    cnt = sum(1 for xs in itertools.product(range(n), repeat=t) if all(x in good for x in xs))
    check("G exhaustive n=6, A=3, t=2: Pr = (A/n)^t", Fraction(cnt, n ** t) == Fraction(A, n) ** t)


# --------------------------------------------------------------------------------------------
# H. zero challenges are ordinary counted roots
# --------------------------------------------------------------------------------------------
def check_H():
    F = GF(4)
    rng = random.Random(8)
    # eps: honest mu~ = mu* with r~ != 0 -> the only bad eps is 0
    rt = F.randnz(rng)
    bad = [e for e in F.elems if F.mul(e, rt) == 0]
    check("H eps: honest-mu~ cheater's unique bad challenge is eps = 0 (counted by 1/|F|; empty on F^x)", bad == [0])
    # lambda: pi = rho1 rho2 makes lambda = 0 a root of Phi; still <= 2 roots
    F3 = GF(3)
    eE, a, b, c, Ma = 1, 2, 3, 4, 5
    R = (F3.mul(eE, F3.mul(a, b) ^ c) ^ Ma) ^ 1
    rho1, rho2 = 6, 7
    ph = phi_coeffs(F3, eE, a, b, c, Ma, R, rho1, rho2, F3.mul(rho1, rho2), 0)
    roots = [l for l in F3.elems if F3.peval(ph, l) == 0]
    check("H lambda: pi = rho1*rho2 puts lambda = 0 among <= 2 roots", 0 in roots and len(roots) <= 2, f"roots {roots}")
    # eta: e1 = 0 -> eta = 0 is a root
    roots = [t for t in F.elems if F.peval([0, 5, 9], t) == 0]
    check("H eta: e1 = 0 puts eta = 0 among <= 2 roots", 0 in roots and len(roots) <= 2, f"roots {roots}")
    # gamma: G codeword, W far -> gamma = 0 is MCA-bad (G + 0 W = G close, W not) and is counted
    F6 = GF(6)
    pts = rng.sample(F6.units, 8)
    C = RS(F6, pts, 2)
    G = C.enc((3, 7))
    W = list(C.enc((11, 2)))
    for s in range(5):
        W[s] ^= 1 + s
    bad = mca_bad_seeds(C, G, tuple(W), 3)
    check("H gamma: gamma = 0 is an MCA-bad seed when G is a codeword and W is far (inside the MCA count)",
          0 in bad and len(bad) <= C.n, f"bad seeds {sorted(bad)}")


# --------------------------------------------------------------------------------------------
# I. end-to-end RBR harness (message level).  State function = "current claim true for the decoded
#    messages"; afterProver(round 1) = false.  Every fresh challenge is enumerated at every
#    state-0 prefix produced by mixed random/adversarial prover strategies.
# --------------------------------------------------------------------------------------------
def check_I():
    F = GF(5)
    q = F.q
    rng = random.Random(9)
    k = 2
    bounds = {"tau": k * q ** (k - 1), "eps": 1, "alpha": 3, "lambda": 2, "eta": 2}
    worst = {key: 0 for key in bounds}
    prover_moves_ok = True
    completeness_ok = True
    visits = {key: 0 for key in bounds}
    for trial in range(60):
        w_good = [F.rand(rng) for _ in range(2)]
        inst = Instance(F, k, 2, rng, satisfiable_w=w_good)
        honest = (trial % 10 == 0)
        w = w_good if honest else [F.rand(rng) for _ in range(2)]
        if not honest and not any(inst.residual(w)):
            continue
        masks = [[F.rand(rng) for _ in range(3)] for _ in range(k)]
        tail = F.rand(rng)
        resid = inst.residual(w)
        # --- round 1: tau
        st = lambda tau: mle_eval(F, resid, tau) == 0
        taus = list(itertools.product(F.elems, repeat=k))
        if not honest:
            fl = sum(1 for t in taus if st(t))
            worst["tau"] = max(worst["tau"], fl)
            visits["tau"] += 1
            good_taus = [t for t in taus if not st(t)]
            tau = rng.choice(good_taus)
        else:
            tau = rng.choice(taus)
            completeness_ok &= st(tau)
        rt = mle_eval(F, resid, tau)
        mustar = masks[0][0] ^ masks[0][1] ^ masks[0][2]
        # --- round 2: prover mu~ (honest-value or random), challenge eps in F
        mut = mustar if (honest or rng.random() < 0.5) else F.rand(rng)
        claim_eps = lambda e: (F.mul(e, rt) ^ mustar) == mut
        if not honest:
            fl = sum(1 for e in F.elems if claim_eps(e))
            worst["eps"] = max(worst["eps"], fl)
            visits["eps"] += 1
            eps = rng.choice([e for e in F.elems if not claim_eps(e)])
        else:
            eps = F.randnz(rng)
            completeness_ok &= claim_eps(eps)
        qf = Q(inst, w, masks, tail, tau, eps)
        run = mut
        alpha = []
        for j in range(k):
            vals = qf.round_poly_values(alpha)
            H = interp_coeffs(F, [0, 1, 2, 3], [vals[x] for x in (0, 1, 2, 3)])
            if honest:
                h = H
                completeness_ok &= (vals[0] ^ vals[1]) == run
            else:
                strat = rng.randrange(3)
                if strat == 0:
                    h = poly_from_compressed(F, run, F.rand(rng), F.rand(rng), F.rand(rng))
                elif strat == 1:   # copy the true c0,c2,c3 (c1 then forced wrong since claim is false)
                    h = poly_from_compressed(F, run, H[0], H[2], H[3])
                else:              # adversarial: h = H + c(X+r1)(X+r2)(X+r3), consistent with run
                    h = None
                    trueRun = vals[0] ^ vals[1]
                    for _ in range(500):
                        r1, r2, r3 = rng.sample(F.elems, 3)
                        D = [F.mul(r1, F.mul(r2, r3)), F.mul(r1, r2) ^ F.mul(r1, r3) ^ F.mul(r2, r3), r1 ^ r2 ^ r3, 1]
                        s = F.peval(D, 0) ^ F.peval(D, 1)
                        if s == 0:
                            continue
                        cc = F.mul(run ^ trueRun, F.inv(s))
                        h = [H[i] ^ F.mul(cc, D[i]) for i in range(4)]
                        assert F.peval(h, 0) ^ F.peval(h, 1) == run
                        break
                    if h is None:
                        h = poly_from_compressed(F, run, F.rand(rng), F.rand(rng), F.rand(rng))
                # prover-move law: claim before (sum H = run) false => still false after h
                prover_moves_ok &= ((vals[0] ^ vals[1]) != run)
                fl = sum(1 for a in F.elems if F.peval(h, a) == vals[a])
                worst["alpha"] = max(worst["alpha"], fl)
                visits["alpha"] += 1
                nonflip = [a for a in F.elems if F.peval(h, a) != vals[a]]
                a_j = rng.choice(nonflip)
                alpha.append(a_j)
                run = F.peval(h, a_j)
                continue
            a_j = F.rand(rng)
            alpha.append(a_j)
            run = F.peval(h, a_j)
        R = run
        A_, B_, C_ = inst.Mz(inst.A, w), inst.Mz(inst.B, w), inst.Mz(inst.C, w)
        a, b, c = mle_eval(F, A_, alpha), mle_eval(F, B_, alpha), mle_eval(F, C_, alpha)
        E = qf.eqtau(alpha)
        eE = F.mul(eps, E)
        Ma = mask_eval(F, masks, tail, alpha)
        Qa = F.mul(eE, F.mul(a, b) ^ c) ^ Ma
        if honest:
            completeness_ok &= (Qa == R)
        else:
            prover_moves_ok &= (Qa != R)
        # --- round k+3: W2 = aux (honest-shaped or random), challenge lambda
        rho1, rho2 = F.rand(rng), F.rand(rng)
        if honest or rng.random() < 0.5:
            pi, sig = F.mul(rho1, rho2), F.mul(rho1, b) ^ F.mul(rho2, a)
        else:
            pi, sig = F.rand(rng), F.rand(rng)
        ph = phi_coeffs(F, eE, a, b, c, Ma, R, rho1, rho2, pi, sig)
        if not honest:
            fl = sum(1 for l in F.elems if F.peval(ph, l) == 0)
            worst["lambda"] = max(worst["lambda"], fl)
            visits["lambda"] += 1
            lam = rng.choice([l for l in F.elems if F.peval(ph, l) != 0])
        else:
            lam = F.randnz(rng)
            completeness_ok &= F.peval(ph, lam) == 0
        # --- round k+4: adaptive (T,U), challenge eta
        if honest or rng.random() < 0.5:
            T, U = rho1 ^ F.mul(lam, a), rho2 ^ F.mul(lam, b)
        else:
            T, U = F.rand(rng), F.rand(rng)
        l2 = F.mul(lam, lam)
        e1 = rho1 ^ F.mul(lam, a) ^ T
        e2 = rho2 ^ F.mul(lam, b) ^ U
        e3 = F.mul(eE, pi) ^ F.mul(F.mul(eE, lam), sig) ^ F.mul(l2, F.mul(eE, c)) ^ F.mul(l2, Ma) ^ \
            F.mul(l2, R) ^ F.mul(eE, F.mul(T, U))
        if honest:
            completeness_ok &= (e1, e2, e3) == (0, 0, 0)
        else:
            # prover-move law at (T,U): Phi(lam) != 0  =>  not (e1 = e2 = e3 = 0) for EVERY (T,U)
            prover_moves_ok &= not any(
                gadget_ok(F, lam, eE, a, b, c, Ma, R, rho1, rho2, pi, sig, TT, UU)
                for TT in F.elems for UU in F.elems)
            fl = sum(1 for t in F.elems if (e1 ^ F.mul(t, e2) ^ F.mul(F.mul(t, t), e3)) == 0)
            worst["eta"] = max(worst["eta"], fl)
            visits["eta"] += 1
    ok = all(worst[key] <= bounds[key] for key in bounds)
    check("I end-to-end RBR harness GF(32), k=2: per-prefix flips <= ledger at tau, eps, alpha_j, lambda, eta",
          ok, f"worst {worst} vs bound {bounds}; prefixes {visits}")
    check("I prover-move law holds at every state-0 prefix (sumcheck messages, W2, adaptive T,U)", prover_moves_ok)
    check("I honest prover (satisfying arbitrary-field witness) keeps every claim true", completeness_ok)


# --------------------------------------------------------------------------------------------
# N. negative controls: the B0 message ORDER is load-bearing (each reordering lets almost every
#    fresh challenge flip a false state).  "Expect FAIL of the bound" is reported as PASS of the control.
# --------------------------------------------------------------------------------------------
def check_N():
    F = GF(5)
    rng = random.Random(10)
    q = F.q
    # N1: mu' sent AFTER gamma: prover sets mu' = <u,v> - gamma mu with u = a + gamma b  -> all gamma
    v = [F.rand(rng) for _ in range(3)]
    a_, b_ = [F.rand(rng) for _ in range(3)], [F.rand(rng) for _ in range(3)]
    mu = F.dot(b_, v) ^ 1  # false W-claim
    flips = 0
    for g in F.elems:
        u = [x ^ F.mul(g, y) for x, y in zip(a_, b_)]
        mup = F.dot(u, v) ^ F.mul(g, mu)  # adaptive mu'
        flips += (F.dot(u, v) == (mup ^ F.mul(g, mu)))
    check("N1 control: mu' after gamma -> every gamma passes the linear check", flips == q, f"{flips}/{q}")
    # N2: aux (pi, sigma) chosen AFTER lambda with eps*E != 0 -> solve Phi(lambda) = 0 for pi
    eE, a, b, c, Ma = F.randnz(rng), F.rand(rng), F.rand(rng), F.rand(rng), F.rand(rng)
    R = (F.mul(eE, F.mul(a, b) ^ c) ^ Ma) ^ 1
    rho1, rho2, sig = F.rand(rng), F.rand(rng), F.rand(rng)
    flips = 0
    for lam in F.elems:
        rest = F.mul(F.mul(lam, eE), sig ^ F.mul(rho1, b) ^ F.mul(rho2, a)) ^ F.mul(F.mul(lam, lam), 1)
        pi = F.mul(rest, F.inv(eE)) ^ F.mul(rho1, rho2)  # makes Phi(lam) = 0
        flips += F.peval(phi_coeffs(F, eE, a, b, c, Ma, R, rho1, rho2, pi, sig), lam) == 0
    check("N2 control: W2 (aux) after lambda -> every lambda flips (eps*E != 0)", flips == q, f"{flips}/{q}")
    # N3: (T,U) chosen AFTER eta -> solve the batched claim for T
    lam = F.randnz(rng)
    pi, sig = F.rand(rng), F.rand(rng)
    flips = 0
    for eta in F.elems:
        U = F.rand(rng)
        found = False
        for T in F.elems:
            l2 = F.mul(lam, lam)
            e1 = rho1 ^ F.mul(lam, a) ^ T
            e2 = rho2 ^ F.mul(lam, b) ^ U
            e3 = F.mul(eE, pi) ^ F.mul(F.mul(eE, lam), sig) ^ F.mul(l2, F.mul(eE, c)) ^ F.mul(l2, Ma) ^ \
                F.mul(l2, R) ^ F.mul(eE, F.mul(T, U))
            if (e1 ^ F.mul(eta, e2) ^ F.mul(F.mul(eta, eta), e3)) == 0:
                found = True
                break
        flips += found
    check("N3 control: (T,U) after eta -> almost every eta flips", flips >= q - 2, f"{flips}/{q}")
    # N4: masks chosen AFTER eps (instead of inside W1 before tau) -> prover sets s_1(1) = mu~ + eps r~
    rt = F.randnz(rng)
    mut = F.rand(rng)
    flips = 0
    for e in F.elems:
        m11, m12 = F.rand(rng), F.rand(rng)
        m13 = mut ^ F.mul(e, rt) ^ m11 ^ m12          # adaptive mask coins: s_1(1) = mu~ + eps r~
        flips += (F.mul(e, rt) ^ (m11 ^ m12 ^ m13)) == mut
    check("N4 control: masks after eps -> every eps flips the zero-check claim", flips == q, f"{flips}/{q}")


def main():
    for fn in (check_A, check_B, check_C, check_D, check_E, check_F, check_G, check_H, check_I, check_N):
        fn()
    bad = [n for n, ok in RESULTS if not ok]
    print(f"SUMMARY: {len(RESULTS) - len(bad)}/{len(RESULTS)} checks passed" + ("" if not bad else f"; FAILED: {bad}"))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
