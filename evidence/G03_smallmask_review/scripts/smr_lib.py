"""Shared library for the independent small-mask review (evidence/G03_smallmask_review/).

Written from scratch for this review; it imports nothing from evidence/G03_smallmask/ or any other
worker's scripts.  Stdlib only, deterministic.  REGRESSION / EXACT-LINEAR-ALGEBRA EVIDENCE, NOT PROOF.

Contents
  GF       : GF(2^e) by log/exp tables (moduli chosen here, primitivity verified at construction)
  NovelCode: LCH14 novel-basis Reed-Solomon code on an affine (offset beta_d) or linear F2-subspace domain
  Forms    : affine forms over a coin registry (list of field elements, last entry = constant)
  linear algebra over GF(2^e): rank, echelon span, canonical reduction mod a span
"""
import random

# --------------------------------------------------------------------------------------------- field
MODULI = {4: 0b10011, 6: 0b1000011, 8: 0b100011101}   # x^4+x+1, x^6+x+1, x^8+x^4+x^3+x^2+1


class GF:
    def __init__(self, e):
        self.e = e
        self.q = 1 << e
        mod = MODULI[e]
        self.exp = [0] * (2 * self.q)
        self.log = [0] * self.q
        x = 1
        for i in range(self.q - 1):
            self.exp[i] = x
            self.log[x] = i
            x <<= 1
            if x & self.q:
                x ^= mod
        assert x == 1, "generator 2 has order q-1"
        assert len(set(self.exp[: self.q - 1])) == self.q - 1, "modulus is primitive"
        for i in range(self.q - 1, 2 * self.q):
            self.exp[i] = self.exp[i - (self.q - 1)]

    def mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        return self.exp[self.log[a] + self.log[b]]

    def inv(self, a):
        assert a != 0
        return self.exp[(self.q - 1) - self.log[a]]

    def pw(self, a, k):
        r = 1
        for _ in range(k):
            r = self.mul(r, a)
        return r


# --------------------------------------------------------------------------------------------- novel basis
def independent_betas(F, count, rng):
    """`count` elements of F that are linearly independent over F2 (random, seeded)."""
    betas, span = [], {0}
    while len(betas) < count:
        b = rng.randrange(1, F.q)
        if b in span:
            continue
        betas.append(b)
        span = span | {s ^ b for s in span}
    return betas


class NovelBasis:
    """W_0 = X, W_{j+1} = W_j (W_j + W_j(beta_j)); What_j = W_j / W_j(beta_j); basis_i = prod_{bit_j(i)} What_j."""

    def __init__(self, F, betas):
        self.F, self.betas = F, betas
        self.norms = []                      # W_t(beta_t), computed iteratively
        for t in range(len(betas)):
            self.norms.append(self.W(t, betas[t]))
            assert self.norms[-1] != 0, "normalizer W_t(beta_t) must be nonzero (O1)"

    def W(self, j, x):
        F = self.F
        w = x
        for t in range(j):
            w = F.mul(w, w ^ self.norms[t])
        return w

    def What(self, j, x):
        F = self.F
        return F.mul(self.W(j, x), F.inv(self.norms[j]))

    def basis(self, k, i, x):
        F = self.F
        r = 1
        for j in range(k):
            if (i >> j) & 1:
                r = F.mul(r, self.What(j, x))
        return r


class NovelCode:
    """Code (d, K): domain L(s) = off + sum_{j<d} bit_j(s) beta_j, n = 2^d, basis bits k = d.
    affine=True uses off = beta_d (SPEC sect. 3, needs d <= e-1); affine=False uses off = 0 (domain = subspace, contains 0)."""

    def __init__(self, NB, d, K, affine=True):
        F = NB.F
        self.F, self.NB, self.d, self.K, self.n = F, NB, d, K, 1 << d
        assert K <= self.n
        off = NB.betas[d] if affine else 0
        self.points = []
        for s in range(self.n):
            x = off
            for j in range(d):
                if (s >> j) & 1:
                    x ^= NB.betas[j]
            self.points.append(x)
        assert len(set(self.points)) == self.n
        # generator table Bas[s][i] = basis_i(L(s))
        Wv = {}
        self.Bas = []
        for s in range(self.n):
            x = self.points[s]
            what = [NB.What(j, x) for j in range(d)]
            row = []
            for i in range(K):
                r = 1
                for j in range(d):
                    if (i >> j) & 1:
                        r = F.mul(r, what[j])
                row.append(r)
            self.Bas.append(row)

    def enc_scalar(self, c, s):
        F = self.F
        acc = 0
        for ci, bi in zip(c, self.Bas[s]):
            if ci and bi:
                acc ^= F.mul(ci, bi)
        return acc


# --------------------------------------------------------------------------------------------- affine forms
class Reg:
    """Coin registry. A form is a list of length n+1 (coefficients per coin, then constant)."""

    def __init__(self, F):
        self.F = F
        self.names = []
        self.closed = False

    def coin(self, name):
        assert not self.closed
        self.names.append(name)
        return len(self.names) - 1

    def close(self):
        self.closed = True
        self.n = len(self.names)
        self.index = {nm: i for i, nm in enumerate(self.names)}

    def zero(self):
        return [0] * (self.n + 1)

    def const(self, c):
        f = [0] * (self.n + 1)
        f[-1] = c
        return f

    def var(self, i, coef=1):
        f = [0] * (self.n + 1)
        f[i] = coef
        return f

    # arithmetic
    def add(self, a, b):
        return [x ^ y for x, y in zip(a, b)]

    def scale(self, c, a):
        F = self.F
        if c == 0:
            return [0] * len(a)
        if c == 1:
            return a[:]
        lc = F.log[c]
        ex, lg = F.exp, F.log
        return [ex[lg[x] + lc] if x else 0 for x in a]

    def axpy(self, acc, c, a):
        """acc += c*a (in place)."""
        if c == 0:
            return acc
        F = self.F
        lc = F.log[c]
        ex, lg = F.exp, F.log
        for i, x in enumerate(a):
            if x:
                acc[i] ^= ex[lg[x] + lc]
        return acc

    def lin(self, forms, scalars):
        acc = [0] * (self.n + 1)
        for f, s in zip(forms, scalars):
            if s:
                self.axpy(acc, s, f)
        return acc

    def is_zero(self, f):
        return not any(f)


# --------------------------------------------------------------------------------------------- linear algebra
def rank(F, rows):
    rows = [r[:] for r in rows if any(r)]
    if not rows:
        return 0
    ncol = len(rows[0])
    rk = 0
    for c in range(ncol):
        piv = None
        for i in range(rk, len(rows)):
            if rows[i][c]:
                piv = i
                break
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        iv = F.inv(rows[rk][c])
        rows[rk] = [F.mul(iv, v) for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c]:
                f = rows[i][c]
                lf = F.log[f]
                pr = rows[rk]
                rows[i] = [v ^ (F.exp[F.log[w] + lf] if w else 0) for v, w in zip(rows[i], pr)]
        rk += 1
        if rk == len(rows):
            break
    return rk


class Span:
    """Fully reduced echelon basis of a subspace of F^V; canonical reduction of vectors modulo it."""

    def __init__(self, F, vectors, V):
        self.F, self.V = F, V
        self.basis = []      # list of (pivot, vec) with vec[pivot] = 1, and every other basis vec 0 at pivot
        for v in vectors:
            self.insert(v)

    def reduce(self, v):
        F = self.F
        v = v[:]
        for p, b in self.basis:
            c = v[p]
            if c:
                lc = F.log[c]
                for i, x in enumerate(b):
                    if x:
                        v[i] ^= F.exp[F.log[x] + lc]
        return v

    def insert(self, v):
        F = self.F
        r = self.reduce(v)
        p = next((i for i, x in enumerate(r) if x), None)
        if p is None:
            return False
        iv = F.inv(r[p])
        r = [F.mul(iv, x) for x in r]
        newb = []
        for q, b in self.basis:
            c = b[p]
            if c:
                lc = F.log[c]
                b = [x ^ (F.exp[F.log[y] + lc] if y else 0) for x, y in zip(b, r)]
            newb.append((q, b))
        newb.append((p, r))
        self.basis = newb
        return True

    def dim(self):
        return len(self.basis)

    def pivots(self):
        return sorted(p for p, _ in self.basis)

    def same_as(self, other):
        if self.dim() != other.dim():
            return False
        return all(not any(other.reduce(b)) for _, b in self.basis)


def clog2(n):
    k = 0
    while (1 << k) < n:
        k += 1
    return k
