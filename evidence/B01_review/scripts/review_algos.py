#!/usr/bin/env python3
"""B01 independent review -- toy-field algorithm regressions with multiplication counters (review_algos.py).

Implements, over GF(2^16) (beta_j = x^j, affine domains beta_d + span(beta_<d), the novel basis of
Upstreaming/NovelBasis.lean), the efficient algorithms B01 claims and compares them with the literal Lean
definitions they must equal, counting field multiplications:

  A  P-enc  LCH14 forward transform on a zero-extended vector  == Enc (rsFam), count (n/2) ceil log2 K
  B  P-tenc transposed transform on sparse y = sum zeta e_Q    == sum zeta Bas(Q), count (n/2) ceil log2 K
  C  P-coef inverse LCH14 on the first 2^k evaluations         == C07.triCoeffs (top-down), count (2^k/2) k
  D  P-W / P-ev / P-vec                                        == direct basis evaluation, counts 2d, K-1, K-B
  E  Lemma F  table-folding front sumcheck                     == P00.frontMsgOf literally (dense MLEs)
  F  Lemma K  factored LAY-DP kernel                           == R00 dense kernel (stageIn/switchKernel/kEnd)
  G  Lemma E  BW (Gaussian elimination, ArkLib structure) and Gao vs brute uniqueness facts, counts vs bounds
  H  E_eff end-to-end on an interleaved word (FAIL branch, agreement check) vs the extractCore semantics

Regression only (toy sizes, random instances): NOT a proof.  Deterministic (fixed seed).  Stdlib only.
Run from the lake root:  python3 -I evidence/B01_review/scripts/review_algos.py
"""
import random
import sys

RESULTS = []


def check(label, ok):
    RESULTS.append((label, bool(ok)))
    print("    [%s] %s" % ("OK" if ok else "MISMATCH", label))


# ------------------------------------------------------------------------------------------------
# GF(2^16) with counters
# ------------------------------------------------------------------------------------------------
EB = 16
Q = 1 << EB


def _clmul_mod(a, b, poly):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & Q:
            a ^= poly
    return r


def _find_primitive():
    for poly in (0x1100B, 0x1002D, 0x1053, 0x1100D):
        if poly < Q:
            continue
        x, seen = 1, 0
        for k in range(1, Q):
            x = _clmul_mod(x, 2, poly)
            if x == 1:
                seen = k
                break
        if seen == Q - 1:
            return poly
    raise SystemExit("no primitive polynomial found")


POLY = _find_primitive()
EXPT = [0] * (2 * Q)
LOGT = [0] * Q
_x = 1
for _i in range(Q - 1):
    EXPT[_i] = _x
    LOGT[_x] = _i
    _x = _clmul_mod(_x, 2, POLY)
for _i in range(Q - 1, 2 * Q):
    EXPT[_i] = EXPT[_i - (Q - 1)]

CNT = {"M": 0, "I": 0}


def mu(a, b):               # uncounted multiplication (reference computations, setup)
    if a == 0 or b == 0:
        return 0
    return EXPT[LOGT[a] + LOGT[b]]


def mc(a, b):               # counted multiplication
    CNT["M"] += 1
    return mu(a, b)


def iu(a):
    assert a != 0
    return EXPT[(Q - 1) - LOGT[a]]


def ic(a):                  # counted inversion
    CNT["I"] += 1
    return iu(a)


def reset():
    CNT["M"] = 0
    CNT["I"] = 0


def clog2(n):
    k = 0
    while (1 << k) < n:
        k += 1
    return k


RNG = random.Random(20261120)


def rnd():
    return RNG.randrange(Q)


def rnz():
    return RNG.randrange(1, Q)


# ------------------------------------------------------------------------------------------------
# Novel basis (NovelBasis.lean): W_0 = X, W_{j+1} = W_j (W_j + W_j(beta_j)); What_j = W_j / W_j(beta_j);
# basis(k, i) = prod_{j < k, bit j of i} What_j; domain domN beta d x = beta_d + sum_{j<d} bit_j(x) beta_j
# ------------------------------------------------------------------------------------------------
BETA = [1 << j for j in range(EB)]


def W_eval(j, y):
    w = y
    for i in range(j):
        w = mu(w, w ^ CW[i])
    return w


CW = []
for _j in range(EB):
    CW.append(W_eval(_j, BETA[_j]))     # c_j = W_j(beta_j) (built incrementally: W_eval(j) uses CW[<j])
assert all(c != 0 for c in CW), "O1 fails"
CWI = [iu(c) for c in CW]


def What_eval(j, y):
    return mu(CWI[j], W_eval(j, y))


def basis_eval(i, y, k=EB):
    r = 1
    for j in range(k):
        if (i >> j) & 1:
            r = mu(r, What_eval(j, y))
    return r


def domN(d, x):
    p = BETA[d]
    for j in range(d):
        if (x >> j) & 1:
            p ^= BETA[j]
    return p


def enc_naive(d, K, c):
    n = 1 << d
    out = []
    for x in range(n):
        y = domN(d, x)
        acc = 0
        for i in range(K):
            acc ^= mu(c[i], basis_eval(i, y, d))
        out.append(acc)
    return out


# ---- LCH14 (NovelBasisFFT.transform), counted butterflies; structurally zero high halves skipped ----
def transform(n, offset, c, keff):
    if n == 0:
        return [c[0]]
    half = 1 << (n - 1)
    if keff <= half:
        lo = c[:half]
        return transform(n - 1, offset, lo, keff) + transform(n - 1, offset ^ BETA[n - 1], lo, keff)
    t = What_eval(n - 1, offset)                       # twiddle: additions only given setup table
    a = [c[i] ^ mc(t, c[half + i]) for i in range(half)]
    b = [a[i] ^ c[half + i] for i in range(half)]
    return transform(n - 1, offset, a, half) + transform(n - 1, offset ^ BETA[n - 1], b, half)


def transformT(n, offset, y, keff):
    """transpose of `transform`: returns g with g_i = sum_x y_x basis(i)(offset + span(x))"""
    if n == 0:
        return [y[0]]
    half = 1 << (n - 1)
    if keff <= half:
        A = transformT(n - 1, offset, y[:half], keff)
        B = transformT(n - 1, offset ^ BETA[n - 1], y[half:], keff)
        return [A[i] ^ B[i] for i in range(half)] + [0] * half
    t = What_eval(n - 1, offset)
    A = transformT(n - 1, offset, y[:half], half)
    B = transformT(n - 1, offset ^ BETA[n - 1], y[half:], half)
    lo = [A[i] ^ B[i] for i in range(half)]
    hi = [mc(t, lo[i]) ^ B[i] for i in range(half)]
    return lo + hi


def inv_transform(n, offset, out):
    if n == 0:
        return [out[0]]
    half = 1 << (n - 1)
    ap = inv_transform(n - 1, offset, out[:half])
    bp = inv_transform(n - 1, offset ^ BETA[n - 1], out[half:])
    t = What_eval(n - 1, offset)
    b = [ap[i] ^ bp[i] for i in range(half)]
    a = [ap[i] ^ mc(t, b[i]) for i in range(half)]
    return a + b


# ---- P-W, P-ev, P-vec (counted) ----
def PW(d, y):
    """What_j(y), j < d, via W_{j+1} = W_j (W_j + c_j), What_j = c_j^{-1} W_j : <= 2d multiplications"""
    wh, w = [], y
    for j in range(d):
        wh.append(mc(CWI[j], w))
        if j + 1 < d:
            w = mc(w, w ^ CW[j])
    return wh


def PEV(u, wh):
    """sum_i u_i basis(i)(y) by the binary tree basis(2^r + i) = What_r basis(i) : <= len(u) - 1 mults"""
    def rec(lo, ln, k):
        if ln == 0:
            return 0
        if k == 0:
            return u[lo]
        half = 1 << (k - 1)
        if ln <= half:
            return rec(lo, ln, k - 1)
        return rec(lo, half, k - 1) ^ mc(wh[k - 1], rec(lo + half, ln - half, k - 1))
    return rec(0, len(u), clog2(len(u)))


def scaled_tree(a, L, wh):
    """(a basis(j)(y))_{j < L}: w[0] = a, w[j] = w[j - 2^h] What_h (h = top bit of j): L - 1 mults"""
    w = [a]
    for j in range(1, L):
        h = j.bit_length() - 1
        w.append(mc(w[j - (1 << h)], wh[h]))
    return w


# ------------------------------------------------------------------------------------------------
# polynomials (low -> high), counted arithmetic where marked
# ------------------------------------------------------------------------------------------------
def ptrim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def pdeg(p):
    return len(p) - 1          # -1 for the zero polynomial


def padd(a, b):
    r = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        r[i] ^= x
    for i, x in enumerate(b):
        r[i] ^= x
    return ptrim(r)


def pmul(a, b, mul=mu):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, z in enumerate(b):
            r[i + j] ^= mul(x, z)
    return ptrim(r)


def pdivmod(a, b, mul=mu, inv=iu):
    a = list(a)
    ptrim(a)
    b = ptrim(list(b))
    assert b
    if len(a) < len(b):
        return [], a
    lcinv = 1 if b[-1] == 1 else inv(b[-1])
    qd = len(a) - len(b)
    qt = [0] * (qd + 1)
    for k in range(qd, -1, -1):
        coef = a[k + len(b) - 1]
        if coef == 0:
            continue
        coef = coef if lcinv == 1 else mul(coef, lcinv)
        qt[k] = coef
        for j in range(len(b) - 1):          # leading term cancels by construction
            a[k + j] ^= mul(coef, b[j])
        a[k + len(b) - 1] = 0
    return ptrim(qt), ptrim(a[:len(b) - 1])


def peval(p, x, mul=mu):
    r = 0
    for c in reversed(p):
        r = mul(r, x) ^ c
    return r


def W_poly(j):
    w = [0, 1]
    for i in range(j):
        w = pmul(w, padd(w, [CW[i]]))
    return w


def basis_poly(i, d):
    p = [1]
    for j in range(d):
        if (i >> j) & 1:
            p = pmul(p, [mu(CWI[j], c) for c in W_poly(j)])
    return p


def msgpoly(V, d):
    p = []
    for i, v in enumerate(V):
        if v:
            p = padd(p, [mu(v, c) for c in basis_poly(i, d)])
    return p


def tri_coeffs(f, K, d):
    """C07.triCoeffs (basis beta d) K f : top-down coefficient recovery"""
    f = list(f)
    out = [0] * K
    for k in range(K - 1, -1, -1):
        bk = basis_poly(k, d)
        assert len(bk) == k + 1
        coef = f[k] if k < len(f) else 0
        a = mu(coef, iu(bk[-1]))
        out[k] = a
        f = padd(f, [mu(a, c) for c in bk])
    assert not ptrim(f)
    return out


# ================================================================================================
def part_A_B():
    print("=" * 108)
    print("PART A/B: LCH14 forward (P-enc) and transposed (P-tenc) transforms vs the literal encoder, mult counts")
    d = 9
    n = 1 << d
    for K in (1, 2, 3, 37, 64, 65, 200, 256, 300, 512):
        c = [rnd() for _ in range(K)]
        ref = enc_naive(d, K, c)
        reset()
        got = transform(d, BETA[d], c + [0] * (n - K), K)
        cntf = CNT["M"]
        check("A: n=%d K=%d forward transform == Enc(rsFam) ; mults %d == (n/2) ceil log2 K = %d"
              % (n, K, cntf, (n // 2) * clog2(K)), got == ref and cntf == (n // 2) * clog2(K))
        t = 9
        Qs = [RNG.randrange(n) for _ in range(t)]
        Qs[3] = Qs[1]                                   # a repeated position
        zs = [rnd() for _ in range(t)]
        zs[5] = 0                                       # a zero challenge
        y = [0] * n
        for qq, z in zip(Qs, zs):
            y[qq] ^= z
        reset()
        g = transformT(d, BETA[d], y, K)[:K]
        cntt = CNT["M"]
        want = [0] * K
        for qq, z in zip(Qs, zs):
            pt = domN(d, qq)
            for i in range(K):
                want[i] ^= mu(z, basis_eval(i, pt, d))
        check("B: n=%d K=%d transposed transform == sum_u zeta_u Bas(Q_u) (repeat + zero zeta) ; mults %d == %d"
              % (n, K, cntt, (n // 2) * clog2(K)), g == want and cntt == (n // 2) * clog2(K))


def part_C():
    print("=" * 108)
    print("PART C: P-coef -- inverse LCH14 on the first 2^k evaluations == C07.triCoeffs (degree < K0)")
    d = 8
    for K in (5, 37, 64, 100):
        k = clog2(K)
        V = [rnd() for _ in range(K)]
        p = msgpoly(V, d)
        check("C: K=%d msgPoly has degree < K (novel basis degree-triangular under O1)" % K, pdeg(p) < K)
        ev = [peval(p, domN(d, x)) for x in range(1 << k)]     # = the first 2^k BW/Horner evaluations
        reset()
        c = inv_transform(k, BETA[d], ev)
        cnt = CNT["M"]
        tri = tri_coeffs(p, K, d)
        check("C: K=%d inverse transform -> V (zeros above K) == triCoeffs ; mults %d == (2^k/2)k = %d"
              % (K, cnt, (1 << k) // 2 * k), c[:K] == V and all(z == 0 for z in c[K:]) and tri == V
              and cnt == (1 << k) // 2 * k)


def part_D():
    print("=" * 108)
    print("PART D: P-W (2d), P-ev (K-1), P-vec (K-B) against direct basis evaluation")
    for d, K, B in ((9, 300, 256), (12, 2100, 2048), (7, 100, 64)):
        x = RNG.randrange(1 << d)
        y = domN(d, x)
        reset()
        wh = PW(d, y)
        cw = CNT["M"]
        check("D: P-W d=%d: What_j(y) correct ; mults %d <= 2d = %d" % (d, cw, 2 * d),
              wh == [What_eval(j, y) for j in range(d)] and cw <= 2 * d)
        u = [rnd() for _ in range(K)]
        reset()
        v = PEV(u, wh)
        ce = CNT["M"]
        ref = 0
        for i in range(K):
            ref ^= mu(u[i], basis_eval(i, y, d))
        check("D: P-ev K=%d == sum u_i basis(i)(y) ; mults %d == K-1" % (K, ce), v == ref and ce == K - 1)
        a = rnz()
        r = B.bit_length() - 1
        reset()
        a2 = mc(a, wh[r])
        vec = scaled_tree(a2, K - B, wh)
        cv = CNT["M"]
        ref = [mu(a, basis_eval(i, y, d)) for i in range(B, K)]
        check("D: P-vec B=%d K=%d (K-B<=B) == (a basis(i)(y))_{B<=i<K} ; mults %d == K-B" % (B, K, cv),
              vec == ref and cv == K - B)


# ------------------------------------------------------------------------------------------------
# Lemma F
# ------------------------------------------------------------------------------------------------
def part_E():
    print("=" * 108)
    print("PART E: Lemma F -- table-folding front sumcheck == P00.frontMsgOf evaluated literally (dense MLEs)")
    ell = 5
    N = 1 << ell
    for trial in range(3):
        tau = [rnd() for _ in range(ell)]
        alpha = [rnd() for _ in range(ell)]
        if trial == 2:
            alpha[1] = 0
            tau[0] = 1                                    # degenerate challenges
        eps = rnd()
        az, bz, cz = ([rnd() for _ in range(N)] for _ in range(3))
        M = [rnd() for _ in range(3 * ell + 1)]

        def bits(b):
            return [(b >> i) & 1 for i in range(ell)]

        def eqpoly(t, X):
            r = 1
            for ti, xi in zip(t, X):
                r = mu(r, mu(ti, xi) ^ mu(1 ^ ti, 1 ^ xi))
            return r

        def mle(T, X):
            acc = 0
            for b in range(N):
                acc ^= mu(T[b], eqpoly(bits(b), X))
            return acc

        def frontPt(j, y, b):
            bb = bits(b)
            return [alpha[i] if i < j else (y if i == j else bb[i]) for i in range(ell)]

        def cube_sum(j, g):
            acc = 0
            for b in range(N):
                if all(((b >> i) & 1) == 0 for i in range(j + 1)):
                    acc ^= g(b)
            return acc

        def obs(j):
            first = (M[3 * (j + 1)] ^ M[3 * (j + 1) + 1] ^ M[3 * (j + 1) + 2]) if j + 1 < ell else M[3 * ell]
            return first, M[3 * j + 1], M[3 * j + 2]

        def frontMsgOf(j):
            def E(y, b):
                return eqpoly(tau, frontPt(j, y, b))

            def A(y, b):
                return mle(az, frontPt(j, y, b))

            def Bf(y, b):
                return mle(bz, frontPt(j, y, b))

            def Cf(y, b):
                return mle(cz, frontPt(j, y, b))
            o = obs(j)
            c0 = mu(eps, cube_sum(j, lambda b: mu(E(0, b), mu(A(0, b), Bf(0, b)) ^ Cf(0, b)))) ^ o[0]

            def g2(b):
                dE, dA, dB, dC = E(1, b) ^ E(0, b), A(1, b) ^ A(0, b), Bf(1, b) ^ Bf(0, b), Cf(1, b) ^ Cf(0, b)
                return (mu(mu(dE, dA), Bf(0, b)) ^ mu(mu(dE, A(0, b)), dB) ^ mu(mu(E(0, b), dA), dB) ^ mu(dE, dC))
            c2 = mu(eps, cube_sum(j, g2)) ^ o[1]
            c3 = mu(eps, cube_sum(j, lambda b: mu(mu(E(1, b) ^ E(0, b), A(1, b) ^ A(0, b)), Bf(1, b) ^ Bf(0, b)))) ^ o[2]
            return c0, c2, c3

        literal = [frontMsgOf(j) for j in range(ell)]
        # ---- efficient: eq table by halving, then fold 4 tables ----
        reset()
        Et = [1]
        for i in range(ell):
            new = [0] * (2 * len(Et))
            for b, e in enumerate(Et):
                hi = mc(e, tau[i])
                new[b + len(Et)] = hi
                new[b] = e ^ hi
            Et = new
        eq_cnt = CNT["M"]
        At, Bt, Ct = list(az), list(bz), list(cz)
        eff_b01, eff_8 = [], []
        cnt_b01 = cnt_8 = 0
        fold_cnt = eps_cnt = 0
        for j in range(ell):
            npairs = len(At) // 2
            # B01 grouping (10 M per pair)
            reset()
            s0 = s2 = s3 = 0
            for i in range(npairs):
                E0, E1, A0, A1, B0, B1, C0, C1 = Et[2 * i], Et[2 * i + 1], At[2 * i], At[2 * i + 1], Bt[2 * i], \
                    Bt[2 * i + 1], Ct[2 * i], Ct[2 * i + 1]
                dE, dA, dB, dC = E1 ^ E0, A1 ^ A0, B1 ^ B0, C1 ^ C0
                s0 ^= mc(E0, mc(A0, B0) ^ C0)
                dEdA = mc(dE, dA)
                s3 ^= mc(dEdA, dB)
                s2 ^= mc(dEdA, B0) ^ mc(dE, mc(A0, dB)) ^ mc(E0, mc(dA, dB)) ^ mc(dE, dC)
            cnt_b01 += CNT["M"]
            # reviewer grouping (8 M per pair)
            reset()
            r0 = r2 = r3 = 0
            for i in range(npairs):
                E0, E1, A0, A1, B0, B1, C0, C1 = Et[2 * i], Et[2 * i + 1], At[2 * i], At[2 * i + 1], Bt[2 * i], \
                    Bt[2 * i + 1], Ct[2 * i], Ct[2 * i + 1]
                dE, dA, dB, dC = E1 ^ E0, A1 ^ A0, B1 ^ B0, C1 ^ C0
                r0 ^= mc(E0, mc(A0, B0) ^ C0)
                dAdB = mc(dA, dB)
                r3 ^= mc(dE, dAdB)
                r2 ^= mc(E0, dAdB) ^ mc(dE, mc(dA, B0) ^ mc(A0, dB) ^ dC)
            cnt_8 += CNT["M"]
            reset()
            o = obs(j)
            eff_b01.append((mc(eps, s0) ^ o[0], mc(eps, s2) ^ o[1], mc(eps, s3) ^ o[2]))
            eff_8.append((mu(eps, r0) ^ o[0], mu(eps, r2) ^ o[1], mu(eps, r3) ^ o[2]))
            eps_cnt += CNT["M"]
            reset()
            a = alpha[j]
            At = [At[2 * i] ^ mc(a, At[2 * i] ^ At[2 * i + 1]) for i in range(npairs)]
            Bt = [Bt[2 * i] ^ mc(a, Bt[2 * i] ^ Bt[2 * i + 1]) for i in range(npairs)]
            Ct = [Ct[2 * i] ^ mc(a, Ct[2 * i] ^ Ct[2 * i + 1]) for i in range(npairs)]
            Et = [Et[2 * i] ^ mc(a, Et[2 * i] ^ Et[2 * i + 1]) for i in range(npairs)]
            fold_cnt += CNT["M"]
        pairs = N - 1
        check("E(trial %d): table-folding messages == frontMsgOf for every round (B01 grouping and 8-M grouping)" % trial,
              eff_b01 == literal and eff_8 == literal)
        check("E(trial %d): final A, B entries == mleEval az/bz at alpha (aAt, bAt)" % trial,
              At[0] == mle(az, alpha) and Bt[0] == mle(bz, alpha))
        check("E(trial %d): counts: eq table %d = 2^l-1 ; B01 grouping %d = 10(2^l-1) ; reviewer %d = 8(2^l-1) ;"
              " folds %d = 4(2^l-1) ; eps %d = 3l" % (trial, eq_cnt, cnt_b01, cnt_8, fold_cnt, eps_cnt),
              eq_cnt == N - 1 and cnt_b01 == 10 * pairs and cnt_8 == 8 * pairs and fold_cnt == 4 * pairs
              and eps_cnt == 3 * ell)


# ------------------------------------------------------------------------------------------------
# Lemma K
# ------------------------------------------------------------------------------------------------
def placeNext(prev, l, v):
    cols = []
    for c in range(l["m"]):
        col = []
        for i in range(l["K"]):
            if i < l["B"]:
                idx = c * l["B"] + i
            elif i < l["B"] + l["kap"]:
                col.append(0)
                continue
            else:
                idx = prev["B"] + c * l["C"] + (i - l["B"] - l["kap"])
            col.append(v[idx] if idx < len(v) else 0)
        cols.append(col)
    return cols


def fold_dense(cols, thetas, mu_):
    g = cols
    for j in range(1, mu_ + 1):
        half = 1 << (mu_ - j)
        g = [[g[c][i] ^ mu(thetas[j], g[c][i] ^ g[c + half][i]) for i in range(len(g[0]))] for c in range(half)]
    return g[0]


def make_shape(spec):
    lv = []
    for (mu_, B, kap, C, t) in spec:
        K = B + kap + C
        d = clog2(2 * K) + 1
        lv.append(dict(mu=mu_, m=1 << mu_, B=B, kap=kap, C=C, K=K, d=d, n=1 << d, t=t))
    for a, b in zip(lv, lv[1:]):
        assert b["m"] * b["B"] == a["B"] and a["kap"] + a["C"] <= b["m"] * b["C"], (a, b)
    for l in lv:
        assert (l["B"] & (l["B"] - 1)) == 0 and 1 <= l["kap"] <= l["B"] and l["d"] + 1 <= EB
    return lv


def lemma_K_trial(lv, label):
    S = len(lv)
    # public stage-0 kernel (sigma1 placed with ZERO pads; body and carried arbitrary)
    l0 = lv[0]
    P0 = [[0 if l0["B"] <= i < l0["B"] + l0["kap"] else rnd() for i in range(l0["K"])] for _ in range(l0["m"])]
    thetas = []
    for s, l in enumerate(lv):
        th = [None] + [rnd() for _ in range(l["mu"])]
        if s == 0 and l["mu"] >= 1:
            th[1] = 0                                     # zero challenge
        if s == 1 and l["mu"] >= 2:
            th[2] = 1
        thetas.append(th)
    chal = []
    for s, l in enumerate(lv[:-1]):
        Qs = [RNG.randrange(l["n"]) for _ in range(l["t"])]
        if l["t"] >= 2:
            Qs[-1] = Qs[0]                                # repeated position
        zs = [rnd() for _ in range(l["t"])]
        zs[0] = 0 if l["t"] >= 3 else zs[0]               # zero zeta
        chal.append((Qs, zs))
    # ---- dense R00 machine (reference, uncounted) ----
    ker = [list(c) for c in P0]
    for s, l in enumerate(lv):
        kend = fold_dense(ker, thetas[s], l["mu"])
        if s + 1 < S:
            Qs, zs = chal[s]
            v = list(kend)
            for qq, z in zip(Qs, zs):
                pt = domN(l["d"], qq)
                for i in range(l["K"]):
                    v[i] ^= mu(z, basis_eval(i, pt, l["d"]))
            ker = placeNext(l, lv[s + 1], v)
    dense_kend = kend
    # ---- factored machine (counted: V_pf part; public part P counted separately as V_in) ----
    reset()
    cnt = dict(PW=0, Pvec=0, Dfold=0, upd=0, term=0)
    Pk = [list(c) for c in P0]
    Dk = [[0] * l0["K"] for _ in range(l0["m"])]
    terms = []                                            # (y, a, wh)
    vin_fold = 0
    for s, l in enumerate(lv):
        # scalar updates for terms already present (they were reshaped onto this level's body)
        if s >= 1 and l["mu"] >= 1:
            r = l["B"].bit_length() - 1
            c0 = CNT["M"]
            new = []
            for (y, a, wh) in terms:
                for h in range(l["mu"]):
                    th = thetas[s][l["mu"] - h]            # fold j binds bit mu-j (top bit first)
                    f = 1 ^ th ^ mc(th, wh[r + h])
                    a = mc(a, f)
                new.append((y, a, wh))
            terms = new
            cnt["upd"] += CNT["M"] - c0
        # public part folds (V_in), dense tail folds (V_pf, carried region only)
        c0 = CNT["M"]
        Pend = fold_dense(Pk, thetas[s], l["mu"])
        vin_fold += l["K"] * (l["m"] - 1)
        lo, hi = l["B"] + l["kap"], l["K"]
        for c in range(l["m"]):
            assert all(Dk[c][i] == 0 for i in range(0, lo)), "D must vanish off the carried region"
        if s == 0:
            Dend = [0] * l["K"]                           # D_0 = 0: nothing to fold
        else:
            g = Dk
            for j in range(1, l["mu"] + 1):
                half = 1 << (l["mu"] - j)
                g = [[(g[c][i] ^ mc(thetas[s][j], g[c][i] ^ g[c + half][i])) if lo <= i < hi else 0
                      for i in range(l["K"])] for c in range(half)]
            Dend = g[0]
        cnt["Dfold"] += CNT["M"] - c0
        if s + 1 < S:
            Qs, zs = chal[s]
            r = l["B"].bit_length() - 1
            tail = [0] * l["K"]
            for qq, z in zip(Qs, zs):
                y = domN(l["d"], qq)
                c1 = CNT["M"]
                wh = PW(l["d"], y)
                cnt["PW"] += CNT["M"] - c1
                c1 = CNT["M"]
                if l["K"] - l["B"] <= l["B"]:
                    a2 = mc(z, wh[r])
                    vec = scaled_tree(a2, l["K"] - l["B"], wh)
                else:                                     # fallback: full scaled tree
                    vec = scaled_tree(z, l["K"], wh)[l["B"]:]
                cnt["Pvec"] += CNT["M"] - c1
                for i, x in enumerate(vec):
                    tail[l["B"] + i] ^= x
                terms.append((y, z, wh))
            nxt = lv[s + 1]
            Pk = placeNext(l, nxt, Pend)
            Dk = placeNext(l, nxt, [Dend[i] ^ tail[i] for i in range(l["K"])])
    last = lv[-1]
    # reconstruction (uncounted) and comparison with the dense kernel
    recon = [Pend[i] ^ Dend[i] for i in range(last["K"])]
    for (y, a, wh) in terms:
        for i in range(last["B"]):
            recon[i] ^= mu(a, basis_eval(i, y))
    ok_kernel = recon == dense_kend
    # terminal inner product <u_a, k'> by the factored route (counted)
    ua = [rnd() for _ in range(last["K"])]
    c0 = CNT["M"]
    acc = 0
    for i in range(last["K"]):
        acc ^= mc(ua[i], Pend[i] ^ Dend[i])
    for (y, a, wh) in terms:
        acc ^= mc(a, PEV(ua[:last["B"]], wh))
    cnt["term"] = CNT["M"] - c0
    ref = 0
    for i in range(last["K"]):
        ref ^= mu(ua[i], dense_kend[i])
    # B01 section 6.4 formula pieces for exactly these items (step 12 without the zeta z product, 10, 11, 13)
    pre = all(l["K"] - l["B"] <= l["B"] for l in lv[:-1])
    b01 = dict(
        sw=sum(l["t"] * (2 * l["d"] + (l["K"] - l["B"]) + clog2(l["K"] - l["B"]) + 1) for l in lv[:-1]),
        Dfold=sum(l["C"] * (l["m"] - 1) for l in lv[1:]),
        upd=sum(2 * l["mu"] * sum(x["t"] for x in lv[:s]) for s, l in enumerate(lv) if s >= 1),
        term=sum(l["t"] for l in lv[:-1]) * (last["B"] + clog2(last["B"])) + last["K"])
    own = dict(sw=cnt["PW"] + cnt["Pvec"], Dfold=cnt["Dfold"], upd=cnt["upd"], term=cnt["term"])
    within = all(own[k] <= b01[k] for k in b01)
    fall_cost = sum(l["t"] * (l["K"] - 1) for l in lv[:-1] if l["K"] - l["B"] > l["B"])
    fall_claim = sum(l["t"] * ((l["K"] - l["B"]) + clog2(l["K"])) for l in lv[:-1] if l["K"] - l["B"] > l["B"])
    shape_s = " ".join("(mu%d,B%d,k%d,C%d,t%d)" % (l["mu"], l["B"], l["kap"], l["C"], l["t"]) for l in lv)
    if pre:
        check("F %s %s: factored kernel == R00 dense kEnd ; <u_a,k'> equal ; counted %s <= B01 pieces %s"
              % (label, shape_s, own, b01), ok_kernel and acc == ref and within)
    else:
        check("F %s %s [K-B > B at some switch]: factored kernel == dense kEnd ; <u_a,k'> equal (fallback tail: "
              "full scaled tree, %d M vs B01's claimed <= %d)" % (label, shape_s, fall_cost, fall_claim),
              ok_kernel and acc == ref)
        return fall_cost, fall_claim
    return None


def part_F():
    print("=" * 108)
    print("PART F: Lemma K -- LAY-DP factored kernel (P + D + factored body terms) == R00 dense kernel; mult counts")
    specs = [
        [(2, 64, 3, 2, 4), (2, 16, 3, 2, 3), (2, 4, 3, 2, 3)],
        [(2, 64, 4, 1, 4), (2, 16, 4, 2, 4), (2, 4, 2, 2, 2)],
        [(3, 128, 5, 3, 5), (3, 16, 6, 1, 4), (1, 8, 3, 4, 3)],           # mixed widths 8, 8, 2
        [(1, 32, 2, 0, 3), (0, 32, 3, 2, 2), (2, 8, 3, 2, 3)],           # a mu = 0 stage
        [(2, 256, 7, 0, 6), (2, 64, 5, 2, 5), (2, 16, 6, 2, 4), (2, 4, 3, 3, 3)],
        [(4, 256, 9, 1, 7), (4, 16, 9, 1, 6)],                           # m = 16 as in the profiles
        [(2, 16, 4, 14, 3), (2, 4, 4, 5, 2)],                            # K0 - B0 = 18 > B0: P-vec fallback
    ]
    fb = []
    for k, sp in enumerate(specs):
        lv = make_shape(sp)
        for rep in range(2):
            r = lemma_K_trial(lv, "shape%d.%d" % (k, rep))
            if r:
                fb.append(r)
    if fb:
        worst = max(fb, key=lambda x: x[0] - x[1])
        print("    note: when K_s - B_s > B_s (never at the exhibited profiles) the tail costs ~t(K_s - 1) with the"
              " full scaled tree; B01's '(K_s - B_s) + ceil log2 K_s' fallback claim is not attained here: %d vs %d"
              % worst)


# ------------------------------------------------------------------------------------------------
# Lemma E: decoders
# ------------------------------------------------------------------------------------------------
def bw_decode(d, K, e, ycol):
    """ArkLib BerlekampWelch.decoder structure with Gauss-Jordan elimination as the solver, counted.
    returns polynomial p or None"""
    n = 1 << d
    om = [domN(d, x) for x in range(n)]
    if sum(1 for v in ycol if v) <= e:
        return []
    c = 2 * e + K
    rows = []
    for i in range(n):
        pw = [1]
        for j in range(1, e + K):
            pw.append(mc(pw[-1], om[i]))
        yw = [mc(ycol[i], pw[j]) for j in range(e)]
        rhs = mc(ycol[i], pw[e])
        rows.append(yw + pw[:e + K] + [rhs])
    piv_of_col = {}
    r = 0
    for col in range(c):
        pr = next((i for i in range(r, n) if rows[i][col]), None)
        if pr is None:
            continue
        rows[r], rows[pr] = rows[pr], rows[r]
        inv = ic(rows[r][col])
        rows[r] = [rows[r][j] if j < col else mc(inv, rows[r][j]) for j in range(c + 1)]
        for i in range(n):
            if i != r and rows[i][col]:
                f = rows[i][col]
                rows[i] = [rows[i][j] if j < col else rows[i][j] ^ mc(f, rows[r][j]) for j in range(c + 1)]
        piv_of_col[col] = r
        r += 1
    if any(rows[i][c] for i in range(r, n)):
        return None                                        # inconsistent: no solution
    sol = [0] * c
    for col, pr in piv_of_col.items():
        sol[col] = rows[pr][c]
    E = sol[:e] + [1]
    Qp = ptrim(sol[e:])
    qt, rem = pdivmod(Qp, E, mul=mc)
    if rem:
        return None
    dist = sum(1 for x in range(n) if peval(qt, om[x], mul=mc) != ycol[x])
    return qt if dist <= e else None


G0_CACHE = {}


def gao_decode(d, K, e, ycol):
    n = 1 << d
    om = [domN(d, x) for x in range(n)]
    if d not in G0_CACHE:
        g0 = padd(W_poly(d), [W_eval(d, BETA[d])])         # prod_{x in beta_d + U}(X - x), setup data
        G0_CACHE[d] = g0
    g0 = G0_CACHE[d]
    dg0 = g0[1]                                            # derivative of a linearized polynomial
    inv_d = ic(dg0)
    g1 = [0] * n
    for i in range(n):                                     # Lagrange via synthetic division of g0 by (X - a_i)
        a = om[i]
        qd = [0] * n
        acc = g0[n]
        for k in range(n - 1, -1, -1):
            qd[k] = acc
            acc = g0[k] ^ mc(acc, a)
        s = mc(ycol[i], inv_d)
        for k in range(n):
            g1[k] ^= mc(s, qd[k])
    r0, r1 = g0, ptrim(g1)
    v0, v1 = [], [1]
    while pdeg(r1) >= (n + K) / 2:
        qt, rem = pdivmod(r0, r1, mul=mc, inv=ic)
        r0, r1 = r1, rem
        v0, v1 = v1, padd(v0, pmul(qt, v1, mul=mc))
    if not v1:
        return None
    f, rem = pdivmod(r1, v1, mul=mc, inv=ic)
    if rem or pdeg(f) >= K:
        return None
    return f


def part_G():
    print("=" * 108)
    print("PART G: Lemma E inputs -- Berlekamp-Welch (Gaussian elimination, ArkLib structure) and Gao on toy RS codes")
    for d, K in ((6, 20), (7, 50)):
        n = 1 << d
        e = (n - K) // 2
        om = [domN(d, x) for x in range(n)]
        maxbw = maxgao = 0
        okc = oks = agree = True
        for nerr in (0, e // 2, e, e + 1, e + 3, 2 * e):
            for rep in range(2):
                V = [rnd() for _ in range(K)]
                p = msgpoly(V, d)
                cw = [peval(p, om[x]) for x in range(n)]
                y = list(cw)
                for pos in RNG.sample(range(n), nerr):
                    y[pos] ^= rnz()
                reset()
                pb = bw_decode(d, K, e, y)
                cb = CNT["M"]
                maxbw = max(maxbw, cb)
                reset()
                pg = gao_decode(d, K, e, y)
                cg = CNT["M"]
                maxgao = max(maxgao, cg)
                for out in (pb, pg):
                    if nerr <= e:
                        okc &= out is not None and ptrim(list(out)) == p           # completeness (DC)
                    if out is not None:                                           # soundness: within e
                        oks &= sum(1 for x in range(n) if peval(out, om[x]) != y[x]) <= e and pdeg(out) < K
                agree &= (pb is None) == (pg is None) and (pb is None or pb == pg)
        check("G: n=%d K=%d e=%d: BW and Gao complete within e (DC), sound (outputs within e, deg < K), agree on all"
              " words (incl. beyond-radius words)" % (n, K, e), okc and oks and agree)
        check("G: n=%d: max counted BW mults %d <= n^3+5n^2 = %d ; Gao %d <= 5(n+2)^2 = %d"
              % (n, maxbw, n ** 3 + 5 * n ** 2, maxgao, 5 * (n + 2) ** 2),
              maxbw <= n ** 3 + 5 * n ** 2 and maxgao <= 5 * (n + 2) ** 2)


def part_H():
    print("=" * 108)
    print("PART H: E_eff end-to-end (column decode, FAIL branch, deg check, P-coef, common agreement >= n - rad)")
    d, K, m = 6, 20, 4
    n = 1 << d
    e = (n - K) // 2
    om = [domN(d, x) for x in range(n)]
    k = clog2(K)

    def E_eff(word):            # word[x][c]
        V = []
        evs = []
        for c in range(m):
            col = [word[x][c] for x in range(n)]
            p = gao_decode(d, K, e, col)
            if p is None or pdeg(p) >= K:
                return None, "FAIL"
            ev = [peval(p, om[x]) for x in range(n)]
            coeffs = inv_transform(k, BETA[d], ev[:1 << k])[:K]
            V.append(coeffs)
            evs.append(ev)
        agree = sum(1 for x in range(n) if all(evs[c][x] == word[x][c] for c in range(m)))
        return (V, "OK") if agree >= n - e else (None, "agreement %d < %d" % (agree, n - e))

    msgs = [[rnd() for _ in range(K)] for _ in range(m)]
    cws = [[peval(msgpoly(Vc, d), om[x]) for x in range(n)] for Vc in msgs]
    base = [[cws[c][x] for c in range(m)] for x in range(n)]
    # (i) e corrupted ROWS (all columns): decSpec = some V -> E_B = wpart V
    w1 = [list(r) for r in base]
    for x in RNG.sample(range(n), e):
        w1[x] = [v ^ rnz() for v in w1[x]]
    out, why = E_eff(w1)
    check("H(i): e corrupted rows -> E_eff returns the committed coefficient matrix (AGR direction)", out == msgs)
    # (ii) each column within e, union of corrupted rows > e: decSpec = none -> default 0
    w2 = [list(r) for r in base]
    rows0 = RNG.sample(range(n), e)
    rest = [x for x in range(n) if x not in rows0]
    rows1 = RNG.sample(rest, e)
    for x in rows0:
        w2[x][0] ^= rnz()
    for x in rows1:
        w2[x][1] ^= rnz()
    out, why = E_eff(w2)
    check("H(ii): every column decodes but common agreement < n - rad -> default (FAR direction; %s)" % why,
          out is None and why.startswith("agreement"))
    # (iii) one column beyond radius -> FAIL branch -> default
    w3 = [list(r) for r in base]
    for x in RNG.sample(range(n), 2 * e):
        w3[x][2] ^= rnz()
    out, why = E_eff(w3)
    check("H(iii): a column beyond the radius -> FAIL branch -> default (%s)" % why, out is None)


def main():
    print("=" * 108)
    print("B01 REVIEW review_algos.py -- toy GF(2^16) regressions (poly 0x%X primitive), counted multiplications."
          % POLY)
    print("Regression evidence only; NOT a proof.  Fixed seed; deterministic.")
    part_A_B()
    part_C()
    part_D()
    part_E()
    part_F()
    part_G()
    part_H()
    print("=" * 108)
    bad = [l for l, ok in RESULTS if not ok]
    print("SUMMARY: %d checks, %d mismatches%s" % (len(RESULTS), len(bad), "" if not bad else ": " + " | ".join(bad)))
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
