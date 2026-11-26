"""Tiny exact finite-field arithmetic for the G02 algebraic checks.

GF2m(m, modulus): characteristic-two field GF(2^m), elements are ints < 2^m.
GFp(p): prime field.  Both expose add, sub, mul, inv, zero, one, elements(),
and an `name`.  No external dependencies.  Research scratch code, not a model.
"""


class GF2m:
    def __init__(self, m, modulus):
        self.m = m
        self.modulus = modulus
        self.q = 1 << m
        self.name = f"GF(2^{m})"
        self.zero, self.one = 0, 1
        self._mul_table = None
        if self.q <= 256:
            self._mul_table = [[self._slow_mul(a, b) for b in range(self.q)] for a in range(self.q)]
        self._inv = [0] * self.q
        for a in range(1, self.q):
            for b in range(1, self.q):
                if self.mul(a, b) == 1:
                    self._inv[a] = b
                    break

    def _slow_mul(self, a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a & self.q:
                a ^= self.modulus
        return r

    def add(self, a, b):
        return a ^ b

    sub = add

    def neg(self, a):
        return a

    def mul(self, a, b):
        if self._mul_table is not None:
            return self._mul_table[a][b]
        return self._slow_mul(a, b)

    def inv(self, a):
        assert a != 0
        return self._inv[a]

    def elements(self):
        return range(self.q)

    def char(self):
        return 2


class GFp:
    def __init__(self, p):
        self.p = p
        self.q = p
        self.name = f"GF({p})"
        self.zero, self.one = 0, 1

    def add(self, a, b):
        return (a + b) % self.p

    def sub(self, a, b):
        return (a - b) % self.p

    def neg(self, a):
        return (-a) % self.p

    def mul(self, a, b):
        return (a * b) % self.p

    def inv(self, a):
        assert a % self.p != 0
        return pow(a, self.p - 2, self.p)

    def elements(self):
        return range(self.p)

    def char(self):
        return self.p


# AES polynomial x^8+x^4+x^3+x+1 is irreducible over GF(2).
GF256 = lambda: GF2m(8, 0x11B)
# x^2+x+1 irreducible: GF(4).
GF4 = lambda: GF2m(2, 0b111)
# x^3+x+1 irreducible: GF(8).
GF8 = lambda: GF2m(3, 0b1011)


def poly_eval(F, coeffs, x):
    r = F.zero
    for c in reversed(coeffs):
        r = F.add(F.mul(r, x), c)
    return r


def interpolate(F, xs, ys):
    """Coefficients (low to high) of the unique poly of degree < len(xs)."""
    n = len(xs)
    coeffs = [F.zero] * n
    for i in range(n):
        # basis numerator prod_{j != i} (X - x_j), denominator prod (x_i - x_j)
        num = [F.one]
        den = F.one
        for j in range(n):
            if j == i:
                continue
            # multiply num by (X - x_j)
            new = [F.zero] * (len(num) + 1)
            for d, c in enumerate(num):
                new[d] = F.add(new[d], F.mul(c, F.neg(xs[j])))
                new[d + 1] = F.add(new[d + 1], c)
            num = new
            den = F.mul(den, F.sub(xs[i], xs[j]))
        scale = F.mul(ys[i], F.inv(den))
        for d in range(n):
            coeffs[d] = F.add(coeffs[d], F.mul(num[d], scale))
    return coeffs


def rank(F, rows):
    """Rank of a matrix (list of row lists) over F by Gaussian elimination."""
    M = [list(r) for r in rows]
    if not M:
        return 0
    ncols = len(M[0])
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(M)):
            if M[i][c] != F.zero:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = F.inv(M[r][c])
        M[r] = [F.mul(v, inv) for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != F.zero:
                f = M[i][c]
                M[i] = [F.sub(a, F.mul(f, b)) for a, b in zip(M[i], M[r])]
        r += 1
        if r == len(M):
            break
    return r


def solve(F, A, b):
    """Return one solution x of A x = b (A: list of rows), or None."""
    nrows = len(A)
    ncols = len(A[0]) if nrows else 0
    M = [list(A[i]) + [b[i]] for i in range(nrows)]
    pivcols = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if M[i][c] != F.zero:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = F.inv(M[r][c])
        M[r] = [F.mul(v, inv) for v in M[r]]
        for i in range(nrows):
            if i != r and M[i][c] != F.zero:
                f = M[i][c]
                M[i] = [F.sub(a, F.mul(f, bb)) for a, bb in zip(M[i], M[r])]
        pivcols.append(c)
        r += 1
    for i in range(r, nrows):
        if M[i][ncols] != F.zero:
            return None
    x = [F.zero] * ncols
    for i, c in enumerate(pivcols):
        x[c] = M[i][ncols]
    return x
