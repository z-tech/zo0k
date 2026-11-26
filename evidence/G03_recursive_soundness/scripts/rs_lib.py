"""Shared toy-field primitives for the G03_recursive_soundness regression checks.

COMPUTATIONAL EVIDENCE ONLY -- NOT A PROOF.  Stdlib only, deterministic.

Written independently of evidence/G03/checks/*.py (no import from there): its own GF(2^e)
arithmetic, its own novel-basis polynomials (subspace polynomials built as explicit products over
the F2-span, not by the recursive W_{j+1} = W_j (W_j + W_j(beta_j)) formula), its own
Berlekamp-Welch decoder (Gaussian elimination) and its own brute-force analysis decoder `dec`
(SPEC section 3 definition: exists V with a common row-agreement set of size >= n(1-delta)).
"""
import itertools
from fractions import Fraction
from math import ceil, floor


# ----------------------------------------------------------------------------------- field
class GF:
    """GF(2^e) by an explicit irreducible modulus; full multiplication table."""

    def __init__(self, e, modulus):
        q = 1 << e
        self.e, self.q, self.mod = e, q, modulus

        def slow(a, b):
            r = 0
            while b:
                if b & 1:
                    r ^= a
                b >>= 1
                a <<= 1
                if a & q:
                    a ^= modulus
            return r

        self.MT = [[slow(a, b) for b in range(q)] for a in range(q)]
        for a in range(1, q):
            for b in range(1, q):
                assert self.MT[a][b] != 0, "modulus not irreducible (zero divisor)"
        self.INV = [0] * q
        for a in range(1, q):
            self.INV[a] = next(b for b in range(1, q) if self.MT[a][b] == 1)

    def mul(self, a, b):
        return self.MT[a][b]

    def inv(self, a):
        assert a != 0
        return self.INV[a]

    def dot(self, u, v):
        s = 0
        MT = self.MT
        for a, b in zip(u, v):
            s ^= MT[a][b]
        return s


GF4 = lambda: GF(2, 0b111)
GF8 = lambda: GF(3, 0b1011)
GF16 = lambda: GF(4, 0b10011)


# ----------------------------------------------------------------------------- polynomials
def ptrim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def padd(p, q):
    n = max(len(p), len(q))
    return ptrim([(p[i] if i < len(p) else 0) ^ (q[i] if i < len(q) else 0) for i in range(n)])


def pmul(F, p, q):
    if not p or not q:
        return []
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i + j] ^= F.MT[a][b]
    return ptrim(out)


def pscale(F, p, c):
    return ptrim([F.MT[c][a] for a in p])


def peval(F, p, x):
    r = 0
    for a in reversed(p):
        r = F.MT[r][x] ^ a
    return r


def pdivmod(F, a, b):
    a, b = ptrim(a), ptrim(b)
    assert b, "division by zero polynomial"
    q = [0] * max(1, len(a) - len(b) + 1)
    r = list(a)
    inv_lc = F.inv(b[-1])
    while len(r) >= len(b) and r:
        shift = len(r) - len(b)
        c = F.MT[r[-1]][inv_lc]
        q[shift] = c
        for i, bb in enumerate(b):
            r[shift + i] ^= F.MT[c][bb]
        r = ptrim(r)
    return ptrim(q), r


# ------------------------------------------------------------------------- novel basis (LCH14)
class Novel:
    """X_i := prod_{bit j of i} W_j / W_j(beta_j), W_j := prod_{u in span(beta_<j)} (X + u)."""

    def __init__(self, F, beta):
        self.F, self.beta = F, list(beta)
        span = [0]
        for b in beta:
            assert b not in span, "beta not F2-independent"
            span = span + [s ^ b for s in span]
        self.What = []
        for j, bj in enumerate(beta):
            sp = [0]
            for b in beta[:j]:
                sp = sp + [s ^ b for s in sp]
            W = [1]
            for u in sp:
                W = pmul(F, W, [u, 1])
            nj = peval(F, W, bj)
            assert nj != 0, "normalizer W_j(beta_j) vanishes"
            self.What.append(pscale(F, W, F.inv(nj)))

    def basis_poly(self, i):
        p, j = [1], 0
        while i >> j:
            if (i >> j) & 1:
                p = pmul(self.F, p, self.What[j])
            j += 1
        return p


class Code:
    """Novel-basis RS code (d, K) on L(s) = offset + sum_{j<d} bit_j(s) beta_j, n = 2^d."""

    def __init__(self, F, NB, d, K, offset, delta, book=True):
        self.F, self.NB, self.d, self.n, self.K = F, NB, d, 1 << d, K
        self.delta = Fraction(delta)
        self.pts = []
        for s in range(self.n):
            x = offset
            for j in range(d):
                if (s >> j) & 1:
                    x ^= NB.beta[j]
            self.pts.append(x)
        assert len(set(self.pts)) == self.n, "domain not injective"
        assert K <= self.n
        # A-radius (relUDR): 2 delta n <= n - K
        assert 0 < self.delta and 2 * self.delta * self.n <= self.n - K, "A-radius violated"
        self.bpolys = [NB.basis_poly(i) for i in range(K)]
        assert all(len(p) - 1 == i for i, p in enumerate(self.bpolys)), "deg X_i != i"
        self.G = [[peval(F, p, x) for p in self.bpolys] for x in self.pts]
        self.e = floor(self.delta * self.n)  # max #bad rows of a close word
        self.need = ceil(self.n * (1 - self.delta))  # min agreement of a close word
        assert self.n - self.e == self.need
        self.book = None
        if book:
            self.book = [(m, tuple(self.enc(m))) for m in itertools.product(range(F.q), repeat=K)]

    def enc(self, c):
        return [self.F.dot(row, c) for row in self.G]

    def enc_at(self, c, s):
        return self.F.dot(self.G[s], c)

    def novel_coeffs(self, p):
        """monomial polynomial of degree < K -> novel-basis coefficients (triangular solve)."""
        F = self.F
        p = ptrim(p)
        assert len(p) <= self.K
        c = [0] * self.K
        for i in range(self.K - 1, -1, -1):
            bi = self.bpolys[i]
            coef = p[i] if i < len(p) else 0
            ci = F.MT[coef][F.inv(bi[-1])]
            c[i] = ci
            p = padd(p, pscale(F, bi, ci))
        assert not p
        return tuple(c)


def make_gf16_code(K, delta=None, d=3):
    F = GF16()
    NB = Novel(F, [1, 2, 4, 8])
    n = 1 << d
    if delta is None:
        delta = Fraction((n - K) // 2, n)
    return F, NB, Code(F, NB, d, K, NB.beta[d], delta)


# ---------------------------------------------------------------------- interleaved words
def cols_of(rows, m):
    return [[r[c] for r in rows] for c in range(m)]


def rows_of(cols):
    return [tuple(c[x] for c in cols) for x in range(len(cols[0]))]


def enc_inter(code, V):
    return rows_of([code.enc(v) for v in V])


def agree_rows(a, b):
    return sum(1 for x, y in zip(a, b) if x == y)


def dec(code, rows):
    """ANALYSIS decoder (SPEC section 3): the unique V with Close^m_delta(Enc^m V, rows), else None.
    Brute force over the codebook; asserts uniqueness (interleaved unique decoding)."""
    m = len(rows[0])
    cols = cols_of(rows, m)
    n, need = code.n, code.need
    cands = []
    for col in cols:
        lst = [(msg, cw) for msg, cw in code.book if sum(1 for x in range(n) if cw[x] == col[x]) >= need]
        if not lst:
            return None
        cands.append(lst)
    found = None
    for combo in itertools.product(*cands):
        ag = sum(1 for x in range(n) if all(combo[c][1][x] == cols[c][x] for c in range(m)))
        if ag >= need:
            assert found is None, "interleaved uniqueness violated"
            found = tuple(cm[0] for cm in combo)
    return found


def fold_rows(F, rows, th):
    """top-bit-first column fold of each row: new[i] = r[i] + th (r[i] + r[i+h])."""
    h = len(rows[0]) // 2
    return [tuple(r[i] ^ F.MT[th][r[i] ^ r[i + h]] for i in range(h)) for r in rows]


def fold_vecs(F, V, th):
    """fold of a list of m column vectors (messages or kernels)."""
    h = len(V) // 2
    return [tuple(a ^ F.MT[th][a ^ b] for a, b in zip(V[i], V[i + h])) for i in range(h)]


def ip(F, V, Kc):
    s = 0
    for v, k in zip(V, Kc):
        s ^= F.dot(v, k)
    return s


# ------------------------------------------------------------------ explicit decoder (E_B core)
def gauss_solve(F, A, b):
    """any solution of A x = b over F, or None."""
    rows = [list(r) + [bb] for r, bb in zip(A, b)]
    ncol = len(A[0]) if A else 0
    piv_cols = []
    r = 0
    for c in range(ncol):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        inv = F.inv(rows[r][c])
        rows[r] = [F.MT[inv][a] for a in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [a ^ F.MT[f][bb] for a, bb in zip(rows[i], rows[r])]
        piv_cols.append(c)
        r += 1
        if r == len(rows):
            break
    for i in range(r, len(rows)):
        if rows[i][-1]:
            return None
    x = [0] * ncol
    for i, c in enumerate(piv_cols):
        x[c] = rows[i][-1]
    return x


def bw_decode(F, pts, y, e, K):
    """Berlekamp-Welch: monomial polynomial p, deg p < K, with dist(p(pts), y) <= e, or None.
    Unknowns: E = X^e + sum_{j<e} a_j X^j, Q = sum_{j<e+K} b_j X^j; Q(x_i) = y_i E(x_i)."""
    A, rhs = [], []
    for x, yi in zip(pts, y):
        xp = [1]
        for _ in range(e + K):
            xp.append(F.MT[xp[-1]][x])
        A.append([F.MT[yi][xp[j]] for j in range(e)] + [xp[j] for j in range(e + K)])
        rhs.append(F.MT[yi][xp[e]])
    sol = gauss_solve(F, A, rhs)
    if sol is None:
        return None
    E = ptrim(sol[:e] + [1])
    Q = ptrim(sol[e:])
    p, rem = pdivmod(F, Q, E)
    if rem:
        return None
    if len(p) > K:  # explicit degree check (deg p < K)
        return None
    if sum(1 for x, yi in zip(pts, y) if peval(F, p, x) != yi) > e:
        return None
    return p


def E_alg(code, rows, radius=None, common_check=True):
    """SPEC 8.1 E_B core on one interleaved word: per-column BW at radius e (default floor(delta n)),
    then (optionally) the common-agreement check >= n(1-delta), then novel-basis coefficients."""
    F, n = code.F, code.n
    e = code.e if radius is None else radius
    m = len(rows[0])
    polys = []
    for col in cols_of(rows, m):
        p = bw_decode(F, code.pts, col, e, code.K)
        if p is None:
            return None
        polys.append(p)
    if common_check:
        ag = sum(1 for x in range(n) if all(peval(F, polys[c], code.pts[x]) == rows[x][c] for c in range(m)))
        if ag < code.need:
            return None
    V = tuple(code.novel_coeffs(p) for p in polys)
    for v, p in zip(V, polys):  # the coefficient conversion is exact
        assert code.enc(v) == [peval(F, p, x) for x in code.pts]
    return V
