#!/usr/bin/env python3
"""G02 independent review checks (reviewer-authored).

Imports nothing from evidence/G02/checks: own GF(2^m) arithmetic (different modulus), own
symbolic polynomial algebra over Z, and an own implementation of construction B0 written
from evidence/G02/PLAN.md section 5.2 (message schedule, sigma1, sigma2, mu, decision).
Standard library only, deterministic (fixed seeds; timings go to stderr only).

    python3 -I evidence/G02_review/review_checks.py

Part S  Symbolic identities over Z[coins, challenges, X].  An identity over Z holds over every
        commutative ring, hence over every field of every characteristic; reducing mod 2 gives
        the characteristic-two statement.  Exact for each listed (k, D); no sampling.
  S1  suffix-selector mask  M(X) = tail + sum_j s_j(X_j) prod_{l>j} X_l,  s_j(0) = 0.
  S2  Zook sum-of-univariates mask  sum_j s_j(X_j)  (Constr. 6.3 / outer masks of Constr. 11.4).
Part B  Construction B0 over GF(2^8) = GF(2)[x]/(x^8+x^4+x^3+x^2+1).
  B1  completeness and the algebraic identities of PLAN 5.2 (incl. zero challenges).
  B2  EXACT law of the complete verifier view for fixed challenges (coset method, below):
      real(w1) = real(w2) = Phi(rho, uniform Y).  Not a sampled bijection.
  B3  negative controls (each must make real(w1) != real(w2)), plus a refined-condition check.
  B4  GF(4): exhaustive enumeration of all core prover coins with the plain code path.

Coset method (B2/B3).  Fix the challenges rho.  Every view cell read by the verifier is an
affine function of the coin vector c = (masks, pads1, pads2, g1, g2) once (rho1, rho2) are
fixed, with a coefficient matrix A that does not depend on (rho1, rho2) or on the witness, and
the offset b(rho1, rho2) is bilinear (only rho1*rho2 appears, through aux).  Both facts are
verified numerically at random points before use.  For uniform c the view is then uniform on
the coset b(rho1, rho2) + Im A, so the exact view law is the multiset of cosets
{b(rho1, rho2) + Im A : (rho1, rho2) in F^2} (each with mass 1/|F|^2).  Two laws are equal iff
Im A agrees and these multisets agree; both are computed exactly (all 65536 pairs).  The
simulator Phi(rho, Y) is treated the same way with (T, U) in place of (rho1, rho2).
"""
import itertools
import random
import sys
import time
from collections import Counter

RESULTS = []


def record(name, ok, detail=""):
    RESULTS.append((name, bool(ok)))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" -- {detail}" if detail else ""))


# =====================================================================================
# Finite fields GF(2^m)
# =====================================================================================

class GF2m:
    def __init__(self, m, modulus):
        q = 1 << m
        self.m, self.modulus, self.q = m, modulus, q
        self.name = f"GF(2^{m}) mod {modulus:#x}"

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

        self.tab = [[slow(a, b) for b in range(q)] for a in range(q)]
        # x (= 2) of multiplicative order q-1  =>  modulus primitive  =>  irreducible: a field.
        x, order = 1, None
        for i in range(1, q + 1):
            x = self.tab[x][2]
            if x == 1:
                order = i
                break
        assert order == q - 1, f"modulus {modulus:#x} is not primitive"
        self.inv_tab = [0] * q
        for a in range(1, q):
            self.inv_tab[a] = self.pow(a, q - 2)
            assert self.tab[a][self.inv_tab[a]] == 1

    def mul(self, a, b):
        return self.tab[a][b]

    def inv(self, a):
        assert a != 0
        return self.inv_tab[a]

    def pow(self, a, e):
        r = 1
        while e:
            if e & 1:
                r = self.tab[r][a]
            a = self.tab[a][a]
            e >>= 1
        return r


_GF256 = []


def gf256():
    if not _GF256:
        _GF256.append(GF2m(8, 0x11D))
    return _GF256[0]


def fdot(F, u, v):
    tab = F.tab
    s = 0
    for a, b in zip(u, v):
        s ^= tab[a][b]
    return s


def fpoly_eval(F, coeffs, x):
    tab = F.tab
    r = 0
    for c in reversed(coeffs):
        r = tab[r][x] ^ c
    return r


def finterp(F, xs, ys):
    n = len(xs)
    out = [0] * n
    for i in range(n):
        num, den = [1], 1
        for j in range(n):
            if j == i:
                continue
            new = [0] * (len(num) + 1)
            for d, c in enumerate(num):
                new[d] ^= F.mul(c, xs[j])
                new[d + 1] ^= c
            num = new
            den = F.mul(den, xs[i] ^ xs[j])
        sc = F.mul(ys[i], F.inv(den))
        for d in range(n):
            out[d] ^= F.mul(num[d], sc)
    return out


def rref(F, rows):
    M = [list(r) for r in rows if any(r)]
    if not M:
        return [], []
    ncols = len(M[0])
    piv, r = [], 0
    for c in range(ncols):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        iv = F.inv(M[r][c])
        M[r] = [F.mul(iv, v) for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [a ^ F.mul(f, b) for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    return M[:r], piv


# =====================================================================================
# Symbolic polynomials over Z
# =====================================================================================

def _mono_mul(a, b):
    if not a:
        return b
    if not b:
        return a
    d = dict(a)
    for v, e in b:
        d[v] = d.get(v, 0) + e
    return tuple(sorted(d.items()))


class Poly:
    __slots__ = ("t",)

    def __init__(self, t=None):
        self.t = {} if t is None else {m: c for m, c in t.items() if c}

    @staticmethod
    def var(name):
        return Poly({((name, 1),): 1})

    @staticmethod
    def const(c):
        return Poly({(): c})

    def __add__(self, o):
        o = lift(o)
        t = dict(self.t)
        for m, c in o.t.items():
            t[m] = t.get(m, 0) + c
        return Poly(t)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.t.items()})

    def __sub__(self, o):
        return self + (-lift(o))

    def __mul__(self, o):
        o = lift(o)
        t = {}
        for m1, c1 in self.t.items():
            for m2, c2 in o.t.items():
                m = _mono_mul(m1, m2)
                t[m] = t.get(m, 0) + c1 * c2
        return Poly(t)

    __rmul__ = __mul__

    def __pow__(self, e):
        r = Poly.const(1)
        for _ in range(e):
            r = r * self
        return r

    def __eq__(self, o):
        return self.t == lift(o).t

    __hash__ = None

    def subs(self, name, val):
        val = lift(val)
        out = {}
        cache = {}
        for m, c in self.t.items():
            e = 0
            rest = []
            for v, ee in m:
                if v == name:
                    e = ee
                else:
                    rest.append((v, ee))
            term = Poly({tuple(rest): c})
            if e:
                if e not in cache:
                    cache[e] = val ** e
                term = term * cache[e]
            for mm, cc in term.t.items():
                out[mm] = out.get(mm, 0) + cc
        return Poly(out)

    def mod(self, p):
        return Poly({m: c % p for m, c in self.t.items()})

    def names(self):
        return {v for m in self.t for v, _ in m}

    def coeff(self, name, e):
        out = {}
        for m, c in self.t.items():
            d = dict(m)
            if d.get(name, 0) == e:
                rest = tuple((v, ee) for v, ee in m if v != name)
                out[rest] = out.get(rest, 0) + c
        return Poly(out)

    def linear_coeffs(self, names):
        res = {n: 0 for n in names}
        for m, c in self.t.items():
            assert len(m) == 1 and m[0][1] == 1 and m[0][0] in res, f"not a linear form in coins: {m}"
            res[m[0][0]] += c
        return res


def lift(x):
    return x if isinstance(x, Poly) else Poly.const(x)


def cube_sum(poly, names):
    for n in names:
        poly = poly.subs(n, 0) + poly.subs(n, 1)
    return poly


def bareiss_det(M):
    A = [list(r) for r in M]
    n = len(A)
    if n == 0:
        return 1
    sign, prev = 1, 1
    for i in range(n - 1):
        if A[i][i] == 0:
            sw = next((r for r in range(i + 1, n) if A[r][i] != 0), None)
            if sw is None:
                return 0
            A[i], A[sw] = A[sw], A[i]
            sign = -sign
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                A[r][c] = (A[r][c] * A[i][i] - A[r][i] * A[i][c]) // prev
        prev = A[i][i]
    return sign * A[n - 1][n - 1]


def rank_mod_p(rows, p):
    M = [[v % p for v in r] for r in rows]
    if not M:
        return 0
    ncols, r = len(M[0]), 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(M)) if M[i][c]), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        iv = pow(M[r][c], p - 2, p)
        M[r] = [(v * iv) % p for v in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r])]
        r += 1
        if r == len(M):
            break
    return r


# =====================================================================================
# S1: suffix-selector mask, symbolic
# =====================================================================================

def check_suffix_symbolic(k, D):
    m = {(j, e): Poly.var(f"m{j}.{e}") for j in range(1, k + 1) for e in range(1, D + 1)}
    tail = Poly.var("tail")
    gam = {j: Poly.var(f"gam{j}") for j in range(1, k + 1)}
    xv = {j: Poly.var(f"x{j}") for j in range(1, k + 1)}
    X = Poly.var("X")
    coin_names = [f"m{j}.{e}" for j in range(1, k + 1) for e in range(1, D + 1)] + ["tail"]

    def s(j, at):
        r = Poly()
        for e in range(1, D + 1):
            r = r + m[j, e] * at ** e
        return r

    def s1(j):
        r = Poly()
        for e in range(1, D + 1):
            r = r + m[j, e]
        return r

    M = tail
    for j in range(1, k + 1):
        term = s(j, xv[j])
        for l in range(j + 1, k + 1):
            term = term * xv[l]
        M = M + term

    h = {}
    for j in range(1, k + 1):
        p = M
        for i in range(1, j):
            p = p.subs(f"x{i}", gam[i])
        p = p.subs(f"x{j}", X)
        h[j] = cube_sum(p, [f"x{l}" for l in range(j + 1, k + 1)])
    mu = cube_sum(M, [f"x{l}" for l in range(1, k + 1)])

    R = {0: Poly()}
    for j in range(1, k + 1):
        R[j] = gam[j] * R[j - 1] + s(j, gam[j])

    # general characteristic closed form
    gen = True
    for j in range(1, k + 1):
        f = (2 ** (k - j)) * tail + s(j, X) + X * R[j - 1]
        for i in range(j + 1, k + 1):
            f = f + (2 ** (i - j - 1)) * s1(i)
        gen &= h[j] == f
    muf = (2 ** k) * tail
    for i in range(1, k + 1):
        muf = muf + (2 ** (i - 1)) * s1(i)
    gen &= mu == muf

    # plan 2.3 characteristic-two round formula
    ch2 = True
    for j in range(1, k + 1):
        f2 = s(j, X) + X * R[j - 1] + (s1(j + 1) if j < k else tail)
        ch2 &= h[j].mod(2) == f2.mod(2)
    ch2 &= mu.mod(2) == s1(1).mod(2)

    obs = [mu] + [h[j].coeff("X", e) for j in range(1, k + 1) for e in [0] + list(range(2, D + 1))]
    chal_free = all(not any(n.startswith("gam") for n in o.names()) for o in obs)
    c1_gam = [any(n.startswith("gam") for n in h[j].coeff("X", 1).names()) for j in range(1, k + 1)]
    mat = [[o.linear_coeffs(coin_names)[n] for n in coin_names] for o in obs]
    det = bareiss_det(mat)

    local = [s1(1)]
    for j in range(1, k + 1):
        local.append(s1(j + 1) if j < k else tail)
        local += [m[j, e] for e in range(2, D + 1)]
    loc = all(a.mod(2) == b.mod(2) for a, b in zip(obs, local)) and len(obs) == len(local)

    # plan's explicit inverse (characteristic 2)
    c0 = {j: obs[1 + (j - 1) * D] for j in range(1, k + 1)}
    ce = {(j, e): obs[1 + (j - 1) * D + (e - 1)] for j in range(1, k + 1) for e in range(2, D + 1)}
    inv_ok = c0[k].mod(2) == tail
    for j in range(1, k + 1):
        r1 = obs[0] if j == 1 else c0[j - 1]
        for e in range(2, D + 1):
            r1 = r1 + ce[j, e]
            inv_ok &= ce[j, e].mod(2) == m[j, e]
        inv_ok &= r1.mod(2) == m[j, 1]

    # char-2 decompression: c1 = running + c2 + ... + cD, running = mu (j=1) or h_{j-1}(gam_{j-1})
    dec = True
    for j in range(1, k + 1):
        run = mu if j == 1 else h[j - 1].subs("X", gam[j - 1])
        rhs = run
        for e in range(2, D + 1):
            rhs = rhs + h[j].coeff("X", e)
        dec &= h[j].coeff("X", 1).mod(2) == rhs.mod(2)

    # running-sum consistency and final value (every characteristic)
    run_ok = h[1].subs("X", 0) + h[1].subs("X", 1) == mu
    for j in range(2, k + 1):
        run_ok &= h[j].subs("X", 0) + h[j].subs("X", 1) == h[j - 1].subs("X", gam[j - 1])
    Mg = M
    for i in range(1, k + 1):
        Mg = Mg.subs(f"x{i}", gam[i])
    fin = (h[k].subs("X", gam[k]) == Mg) and (Mg == tail + R[k])
    return dict(gen=gen, ch2=ch2, chal_free=chal_free, c1_gam=c1_gam, det=det, local=loc,
                inv=inv_ok, dec=dec, run=run_ok, fin=fin, n=len(coin_names))


# =====================================================================================
# S2: Zook sum-of-univariates mask, symbolic
# =====================================================================================

def check_zook_symbolic(k, lzk, rng):
    z = {(i, e): Poly.var(f"z{i}.{e}") for i in range(1, k + 1) for e in range(lzk)}
    gam = {j: Poly.var(f"gam{j}") for j in range(1, k + 1)}
    xv = {j: Poly.var(f"x{j}") for j in range(1, k + 1)}
    X = Poly.var("X")
    coin_names = [f"z{i}.{e}" for i in range(1, k + 1) for e in range(lzk)]

    def s(i, at):
        r = Poly()
        for e in range(lzk):
            r = r + z[i, e] * (lift(at) ** e)
        return r

    Zm = Poly()
    for i in range(1, k + 1):
        Zm = Zm + s(i, xv[i])
    h = {}
    for j in range(1, k + 1):
        p = Zm
        for i in range(1, j):
            p = p.subs(f"x{i}", gam[i])
        p = p.subs(f"x{j}", X)
        h[j] = cube_sum(p, [f"x{l}" for l in range(j + 1, k + 1)])
    mu = cube_sum(Zm, [f"x{l}" for l in range(1, k + 1)])

    # exact formula over Z (the 2^(k-j), 2^(k-j-1), 2^(k-1) factors of Lemma 6.4's proof)
    form = True
    for j in range(1, k + 1):
        pre = Poly()
        for i in range(1, j):
            pre = pre + s(i, gam[i])
        f = (2 ** (k - j)) * (pre + s(j, X))
        if j < k:
            post = Poly()
            for i in range(j + 1, k + 1):
                post = post + s(i, 0) + s(i, 1)
            f = f + (2 ** (k - j - 1)) * post
        form &= h[j] == f
    mf = Poly()
    for i in range(1, k + 1):
        mf = mf + s(i, 0) + s(i, 1)
    form &= mu == (2 ** (k - 1)) * mf

    # characteristic 2
    zero_rounds = [j for j in range(1, k + 1) if h[j].mod(2) == Poly()]
    km1_const_only = True
    dep = True
    if k >= 2:
        hk1 = h[k - 1].mod(2)
        km1_const_only = all(hk1.coeff("X", e) == Poly() for e in range(1, lzk + 1))
        rhs = Poly()
        for e in range(1, lzk):
            rhs = rhs + h[k].coeff("X", e)
        dep = hk1.coeff("X", 0) == rhs.mod(2)
    mu0 = (mu.mod(2) == Poly()) if k >= 2 else None
    # every char-2 transcript coordinate lies in span{coeffs of h_k}:  rank <= lzk
    span_ok = all(h[j].mod(2) == Poly() for j in range(1, k - 1)) and km1_const_only and dep \
        and (k == 1 or mu0)
    needed = 1 + k * (lzk - 1)

    # odd characteristic: rank at random challenges equals 1 + k(lzk-1) (Lemma 6.4's conclusion)
    def coord_list():
        out = [mu]
        for j in range(1, k + 1):
            out += [h[j].coeff("X", e) for e in range(lzk)]
        return out

    odd = {}
    for p in (3, 5, 257):
        gv = {j: rng.randrange(p) for j in range(1, k + 1)}
        rows = []
        for o in coord_list():
            oo = o
            for j in range(1, k + 1):
                oo = oo.subs(f"gam{j}", gv[j])
            lc = oo.linear_coeffs(coin_names)
            rows.append([lc[n] % p for n in coin_names])
        odd[p] = rank_mod_p(rows, p)
    # characteristic-2 rank at challenges in GF(2^8): evaluate mod 2 with GF(2^8) challenges
    F = gf256()
    ranks2 = []
    for trial in range(3):
        gv = {j: (0 if trial == 0 else rng.randrange(256)) for j in range(1, k + 1)}
        rows = []
        for o in coord_list():
            lc_rows = []
            for n in coin_names:
                # coefficient of coin n: a polynomial in gam with integer coeffs; reduce mod 2, evaluate in GF(2^8)
                cpoly = Poly({tuple((v, ee) for v, ee in mm if v != n): c
                              for mm, c in o.t.items() if dict(mm).get(n, 0) == 1}).mod(2)
                val = 0
                for mm, c in cpoly.t.items():
                    t = 1
                    for v, ee in mm:
                        t = F.mul(t, F.pow(gv[int(v[3:])], ee))
                    if c % 2:
                        val ^= t
                lc_rows.append(val)
            rows.append(lc_rows)
        ranks2.append(len(rref(F, rows)[0]))
    return dict(form=form, zero_rounds=zero_rounds, km1=km1_const_only, dep=dep, mu0=mu0,
                span_ok=span_ok, needed=needed, odd=odd, ranks2=ranks2)


# =====================================================================================
# B0 (PLAN 5.2), own implementation
# =====================================================================================

class B0:
    """Rounds (contract numbering): 1 W1 | tau ; 2 mu~ | eps ; 2+j (c0,c2,c3) | alpha_j ;
    k+3 W2 | lam ; k+4 (T,U) | eta ; k+5 G1||G2||mu' | gam ; k+6 u1||u2 | (S1,S2)."""

    def __init__(self, F, k, n_pub, n_w, A, B, C, L1, L2, kappa1, kappa2, mask="suffix",
                 reveal=(), extra_G1_reads=()):
        self.F, self.k, self.n_pub, self.n_w = F, k, n_pub, n_w
        self.A, self.B, self.C = A, B, C
        self.L1, self.L2 = list(L1), list(L2)
        self.kappa1, self.kappa2 = kappa1, kappa2
        self.mask = mask
        self.n_mask = 3 * k + 1 if mask == "suffix" else 4 * k
        self.nm1 = n_w + self.n_mask
        self.n1 = self.nm1 + kappa1
        self.n2 = 4 + kappa2
        self.reveal = tuple(reveal)
        self.extra_G1_reads = tuple(extra_G1_reads)
        self.rows = [tuple((i >> l) & 1 for l in range(k)) for i in range(1 << k)]
        if F.q > 8:
            self.ipts, self.chk = [0, 1, F.q - 1, F.q - 2], F.q - 3
        else:
            self.ipts, self.chk = [0, 1, 2, 3], None
        self.nrounds = k + 6

    # ---- algebra ----
    def eqF(self, a, X):
        F, r = self.F, 1
        for u, x in zip(a, X):
            r = F.mul(r, F.mul(u, x) ^ F.mul(1 ^ u, 1 ^ x))
        return r

    def mz(self, Mat, z):
        return [fdot(self.F, row, z) for row in Mat]

    def mle(self, vals, X):
        s = 0
        for bits, v in zip(self.rows, vals):
            if v:
                s ^= self.F.mul(self.eqF(bits, X), v)
        return s

    def rowcomb(self, Mat, alpha):
        F = self.F
        eqs = [self.eqF(bits, alpha) for bits in self.rows]
        return [fdot(F, eqs, [Mat[i][j] for i in range(len(Mat))]) for j in range(len(Mat[0]))]

    def mask_eval(self, mc, X):
        F, k = self.F, self.k
        if self.mask == "suffix":
            s = mc[-1]
            for j in range(k):
                sj, p = 0, 1
                for e in range(1, 4):
                    p = F.mul(p, X[j])
                    sj ^= F.mul(mc[3 * j + e - 1], p)
                for l in range(j + 1, k):
                    sj = F.mul(sj, X[l])
                s ^= sj
            return s
        s = 0
        for j in range(k):
            s ^= fpoly_eval(F, mc[4 * j:4 * j + 4], X[j])
        return s

    def mask_alpha_coeffs(self, alpha):
        F, k = self.F, self.k
        c = []
        if self.mask == "suffix":
            for j in range(k):
                pre = 1
                for l in range(j + 1, k):
                    pre = F.mul(pre, alpha[l])
                p = 1
                for e in range(1, 4):
                    p = F.mul(p, alpha[j])
                    c.append(F.mul(pre, p))
            c.append(1)
        else:
            for j in range(k):
                p = 1
                for e in range(4):
                    c.append(p)
                    p = F.mul(p, alpha[j])
        return c

    def observe_local(self, mc):
        """local MaskTargets.observe (char 2): (s_1(1); per round (s_{j+1}(1) | tail, m_{j,2}, m_{j,3}))"""
        k = self.k
        s1 = [mc[3 * j] ^ mc[3 * j + 1] ^ mc[3 * j + 2] for j in range(k)]
        out = [s1[0]]
        for j in range(k):
            out += [s1[j + 1] if j + 1 < k else mc[-1], mc[3 * j + 1], mc[3 * j + 2]]
        return out

    def public_forms(self, x, rho, mu_t, rounds, T, U):
        F, mul, npb = self.F, self.F.mul, self.n_pub
        tau, eps, alpha, lam, eta = rho["tau"], rho["eps"], rho["alpha"], rho["lam"], rho["eta"]
        run = mu_t
        for j, (c0, c2, c3) in enumerate(rounds):
            c1 = run ^ c2 ^ c3
            run = fpoly_eval(F, [c0, c1, c2, c3], alpha[j])
        R = run
        E = self.eqF(tau, alpha)
        rA, rB, rC = (self.rowcomb(Mt, alpha) for Mt in (self.A, self.B, self.C))
        a_pub, b_pub, c_pub = (fdot(F, r[:npb], x) for r in (rA, rB, rC))
        eE, l2, e2 = mul(eps, E), mul(lam, lam), mul(eta, eta)
        sig_w = [mul(lam, rA[npb + i]) ^ mul(mul(eta, lam), rB[npb + i]) ^ mul(mul(e2, mul(l2, eE)), rC[npb + i])
                 for i in range(self.n_w)]
        sig1 = sig_w + [mul(mul(e2, l2), c) for c in self.mask_alpha_coeffs(alpha)]
        sig2 = [1, eta, mul(e2, eE), mul(e2, mul(eE, lam))]
        mu = T ^ mul(lam, a_pub) ^ mul(eta, U ^ mul(lam, b_pub)) ^ \
            mul(e2, mul(l2, R) ^ mul(eE, mul(T, U)) ^ mul(l2, mul(eE, c_pub)))
        return sig1, sig2, mu, R

    # ---- honest prover (round i uses only challenges of rounds < i) ----
    def prove(self, x, w, coins, rho):
        F, k, mul = self.F, self.k, self.F.mul
        mc, r1, r2, p1, p2, g1, g2 = (coins[n] for n in ("mask", "r1", "r2", "p1", "p2", "g1", "g2"))
        z = list(x) + list(w)
        W1c = list(w) + list(mc) + list(p1)
        S = [None] * (self.nrounds + 1)
        S[1] = [fpoly_eval(F, W1c, pt) for pt in self.L1]
        mu_t = 0
        for b in itertools.product((0, 1), repeat=k):
            mu_t ^= self.mask_eval(mc, b)
        S[2] = [mu_t]
        tau, eps, alpha = rho["tau"], rho["eps"], rho["alpha"]
        Az, Bz, Cz = (self.mz(Mt, z) for Mt in (self.A, self.B, self.C))

        def Q(Xp):
            P = mul(self.eqF(tau, Xp), mul(self.mle(Az, Xp), self.mle(Bz, Xp)) ^ self.mle(Cz, Xp))
            return mul(eps, P) ^ self.mask_eval(mc, Xp)

        for j in range(1, k + 1):
            pre = tuple(alpha[:j - 1])
            tails = list(itertools.product((0, 1), repeat=k - j))

            def hj(t):
                s = 0
                for bb in tails:
                    s ^= Q(pre + (t,) + bb)
                return s

            co = finterp(F, self.ipts, [hj(t) for t in self.ipts])
            if self.chk is not None:
                assert fpoly_eval(F, co, self.chk) == hj(self.chk), "round polynomial degree > 3"
            S[2 + j] = [co[0], co[2], co[3]]
        a, b, c = self.mle(Az, alpha), self.mle(Bz, alpha), self.mle(Cz, alpha)
        aux = [r1, r2, mul(r1, r2), mul(r1, b) ^ mul(r2, a)]
        W2c = aux + list(p2)
        S[k + 3] = [fpoly_eval(F, W2c, pt) for pt in self.L2]
        lam = rho["lam"]
        T, U = r1 ^ mul(lam, a), r2 ^ mul(lam, b)
        S[k + 4] = [T, U]
        rounds = [tuple(S[2 + j]) for j in range(1, k + 1)]
        sig1, sig2, mu, R = self.public_forms(x, rho, mu_t, rounds, T, U)
        mu_p = fdot(F, g1[:self.nm1], sig1) ^ fdot(F, g2[:4], sig2)
        Malpha = fdot(F, self.mask_alpha_coeffs(alpha), mc)
        extra = []
        if "Malpha" in self.reveal:
            extra.append(Malpha)
        if "pi" in self.reveal:
            extra.append(mul(r1, r2))
        S[k + 5] = [fpoly_eval(F, g1, pt) for pt in self.L1] + [fpoly_eval(F, g2, pt) for pt in self.L2] \
            + [mu_p] + extra
        gam = rho["gam"]
        S[k + 6] = [gv ^ mul(gam, v) for gv, v in zip(g1, W1c)] + [gv ^ mul(gam, v) for gv, v in zip(g2, W2c)]
        info = dict(a=a, b=b, c=c, R=R, mu=mu, msg1=W1c[:self.nm1], aux=aux, Malpha=Malpha,
                    sig1=sig1, sig2=sig2, T=T, U=U, rounds=rounds, mu_t=mu_t)
        return S, info

    # ---- verifier: all decisions only through read(round, pos) ----
    def verify(self, x, rho, read):
        F, k, mul = self.F, self.k, self.F.mul
        nL1, nL2 = len(self.L1), len(self.L2)
        mu_t = read(2, 0)
        rounds = [(read(2 + j, 0), read(2 + j, 1), read(2 + j, 2)) for j in range(1, k + 1)]
        T, U = read(k + 4, 0), read(k + 4, 1)
        sig1, sig2, mu, R = self.public_forms(x, rho, mu_t, rounds, T, U)
        mu_p = read(k + 5, nL1 + nL2)
        for i in range(len(self.reveal)):
            read(k + 5, nL1 + nL2 + 1 + i)
        u = [read(k + 6, i) for i in range(self.n1 + self.n2)]
        u1, u2 = u[:self.n1], u[self.n1:]
        gam = rho["gam"]
        ok = (fdot(F, u1[:self.nm1], sig1) ^ fdot(F, u2[:4], sig2)) == (mu_p ^ mul(gam, mu))
        for s in rho["S1"]:
            Wv, Gv = read(1, s), read(k + 5, s)
            ok &= fpoly_eval(F, u1, self.L1[s]) == (Gv ^ mul(gam, Wv))
        for s in rho["S2"]:
            Wv, Gv = read(k + 3, s), read(k + 5, nL1 + s)
            ok &= fpoly_eval(F, u2, self.L2[s]) == (Gv ^ mul(gam, Wv))
        for s in self.extra_G1_reads:
            read(k + 5, s)
        return ok

    def real_view(self, x, w, coins, rho):
        S, info = self.prove(x, w, coins, rho)
        ans = {}

        def read(r, p):
            ans[(r, p)] = S[r][p]
            return S[r][p]

        ok = self.verify(x, rho, read)
        return ans, ok, info

    def sim_view(self, x, rho, Y):
        F, k, mul = self.F, self.k, self.F.mul
        nL1, nL2 = len(self.L1), len(self.L2)
        mu_t, rounds, T, U, u1, u2, f1, f2 = (Y[n] for n in ("mu_t", "rounds", "T", "U", "u1", "u2", "f1", "f2"))
        gam = rho["gam"]
        sig1, sig2, mu, R = self.public_forms(x, rho, mu_t, rounds, T, U)
        mu_p = fdot(F, u1[:self.nm1], sig1) ^ fdot(F, u2[:4], sig2) ^ mul(gam, mu)
        uu = list(u1) + list(u2)

        def cell(r, p):
            if r == 1:
                return f1[p]
            if r == 2:
                return mu_t
            if 3 <= r <= k + 2:
                return rounds[r - 3][p]
            if r == k + 3:
                return f2[p]
            if r == k + 4:
                return (T, U)[p]
            if r == k + 5:
                if p < nL1:
                    return fpoly_eval(F, u1, self.L1[p]) ^ mul(gam, f1[p])
                if p < nL1 + nL2:
                    return fpoly_eval(F, u2, self.L2[p - nL1]) ^ mul(gam, f2[p - nL1])
                if p == nL1 + nL2:
                    return mu_p
            if r == k + 6:
                return uu[p]
            raise KeyError((r, p))

        ans = {}

        def read(r, p):
            v = cell(r, p)
            ans[(r, p)] = v
            return v

        ok = self.verify(x, rho, read)
        return ans, ok

    # ---- vector forms for the coset method ----
    def n_c(self):
        return self.n_mask + self.kappa1 + self.kappa2 + self.n1 + self.n2

    def real_vec(self, x, w, rho, r1, r2, cvec):
        sizes = [self.n_mask, self.kappa1, self.kappa2, self.n1, self.n2]
        parts, i = [], 0
        for s in sizes:
            parts.append(list(cvec[i:i + s]))
            i += s
        coins = dict(mask=parts[0], r1=r1, r2=r2, p1=parts[1], p2=parts[2], g1=parts[3], g2=parts[4])
        ans, ok, _ = self.real_view(x, w, coins, rho)
        keys = tuple(sorted(ans))
        return keys, [ans[kk] for kk in keys], ok

    def n_y(self, rho):
        return 1 + 3 * self.k + self.n1 + self.n2 + len(set(rho["S1"])) + len(set(rho["S2"]))

    def sim_vec(self, x, rho, T, U, yvec):
        k = self.k
        d1, d2 = sorted(set(rho["S1"])), sorted(set(rho["S2"]))
        i = 0
        mu_t = yvec[i]
        i += 1
        rounds = [tuple(yvec[i + 3 * j:i + 3 * j + 3]) for j in range(k)]
        i += 3 * k
        u1 = list(yvec[i:i + self.n1])
        i += self.n1
        u2 = list(yvec[i:i + self.n2])
        i += self.n2
        f1 = dict(zip(d1, yvec[i:i + len(d1)]))
        i += len(d1)
        f2 = dict(zip(d2, yvec[i:i + len(d2)]))
        ans, ok = self.sim_view(x, rho, dict(mu_t=mu_t, rounds=rounds, T=T, U=U, u1=u1, u2=u2, f1=f1, f2=f2))
        keys = tuple(sorted(ans))
        return keys, [ans[kk] for kk in keys], ok


def exact_law(F, f, n_c, rng, n_checks=6):
    zero = [0] * n_c

    def sub(u, v):
        return [a ^ b for a, b in zip(u, v)]

    keys, b00, ok0 = f(0, 0, zero)
    k10, v10, _ = f(1, 0, zero)
    k01, v01, _ = f(0, 1, zero)
    k11, v11, _ = f(1, 1, zero)
    assert keys == k10 == k01 == k11, "read set depends on the bilinear coins"
    b10, b01 = sub(v10, b00), sub(v01, b00)
    b11 = sub(sub(sub(v11, b00), b10), b01)
    cols = []
    for i in range(n_c):
        e = zero[:]
        e[i] = 1
        ki, vi, _ = f(0, 0, e)
        assert ki == keys, "read set depends on coins"
        cols.append(sub(vi, b00))
    model_ok, all_ok = True, ok0
    for _ in range(n_checks):
        s, t = rng.randrange(F.q), rng.randrange(F.q)
        c = [rng.randrange(F.q) for _ in range(n_c)]
        kk, v, okv = f(s, t, c)
        all_ok &= okv
        st = F.mul(s, t)
        pred = [b00[i] ^ F.mul(s, b10[i]) ^ F.mul(t, b01[i]) ^ F.mul(st, b11[i]) for i in range(len(b00))]
        for j in range(n_c):
            if c[j]:
                pred = [p ^ F.mul(c[j], cv) for p, cv in zip(pred, cols[j])]
        model_ok &= (kk == keys and pred == v)
    basis, piv = rref(F, cols)
    pset = set(piv)
    nonpiv = [i for i in range(len(keys)) if i not in pset]

    def red(v):
        v = list(v)
        for row, p in zip(basis, piv):
            if v[p]:
                fct = v[p]
                v = [a ^ F.mul(fct, bb) for a, bb in zip(v, row)]
        return [v[i] for i in nonpiv]

    q00, q10, q01, q11 = red(b00), red(b10), red(b01), red(b11)
    tab, d = F.tab, len(nonpiv)
    cnt = Counter()
    for s in range(F.q):
        rs = tab[s]
        a = [q00[i] ^ rs[q10[i]] for i in range(d)]
        bb = [q01[i] ^ rs[q11[i]] for i in range(d)]
        for t in range(F.q):
            rt = tab[t]
            cnt[tuple(a[i] ^ rt[bb[i]] for i in range(d))] += 1
    return dict(keys=keys, basis=basis, piv=piv, counter=cnt, rank=len(basis), N=len(keys),
                ok=all_ok, model_ok=model_ok, cosets=len(cnt), maxmult=max(cnt.values()))


def same_law(P, Q):
    return P["keys"] == Q["keys"] and P["piv"] == Q["piv"] and P["basis"] == Q["basis"] \
        and P["counter"] == Q["counter"]


def make_r1cs(F, rng, k, n_pub, n_w, zero_rows):
    m, N = 1 << k, n_pub + n_w
    x = [1] + [rng.randrange(1, F.q) for _ in range(n_pub - 1)]
    p, q = n_pub, n_pub + 1  # two witness columns with a nonzero 2x2 minor
    while True:
        w1 = [rng.randrange(F.q) for _ in range(n_w)]
        w2 = [rng.randrange(F.q) for _ in range(n_w)]
        z1, z2 = x + w1, x + w2
        if all(a != b for a, b in zip(w1, w2)) and (F.mul(z1[p], z2[q]) ^ F.mul(z1[q], z2[p])):
            break
    A, B, C = [], [], []
    for i in range(m):
        if i >= m - zero_rows:
            A.append([0] * N), B.append([0] * N), C.append([0] * N)
            continue
        a_row = [rng.randrange(F.q) for _ in range(N)]
        b_row = [rng.randrange(F.q) for _ in range(N)]
        t1 = F.mul(fdot(F, a_row, z1), fdot(F, b_row, z1))
        t2 = F.mul(fdot(F, a_row, z2), fdot(F, b_row, z2))
        c_row = [rng.randrange(F.q) for _ in range(N)]
        c_row[p] = c_row[q] = 0
        r1, r2 = t1 ^ fdot(F, c_row, z1), t2 ^ fdot(F, c_row, z2)
        det = F.mul(z1[p], z2[q]) ^ F.mul(z1[q], z2[p])
        idet = F.inv(det)
        c_row[p] = F.mul(idet, F.mul(r1, z2[q]) ^ F.mul(r2, z1[q]))
        c_row[q] = F.mul(idet, F.mul(z1[p], r2) ^ F.mul(z2[p], r1))
        A.append(a_row), B.append(b_row), C.append(c_row)
    for z in (z1, z2):
        for i in range(m):
            assert F.mul(fdot(F, A[i], z), fdot(F, B[i], z)) == fdot(F, C[i], z)
    return x, w1, w2, A, B, C


def rand_coins(model, rng):
    F = model.F
    r = lambda n: [rng.randrange(F.q) for _ in range(n)]
    return dict(mask=r(model.n_mask), r1=rng.randrange(F.q), r2=rng.randrange(F.q), p1=r(model.kappa1),
                p2=r(model.kappa2), g1=r(model.n1), g2=r(model.n2))


# =====================================================================================
# main
# =====================================================================================

def part_S(rng):
    print("S1 suffix-selector mask: symbolic identities over Z[m, tail, gamma, X] (all characteristics)")
    allok = True
    for k in range(1, 6):
        for D in range(1, 6):
            r = check_suffix_symbolic(k, D)
            good = r["gen"] and r["ch2"] and r["chal_free"] and abs(r["det"]) == 1 and r["local"] \
                and r["inv"] and r["dec"] and r["run"] and r["fin"] and not r["c1_gam"][0] \
                and all(r["c1_gam"][1:])
            allok &= good
            print(f"    k={k} D={D}: general formula={r['gen']} char2 formula={r['ch2']} "
                  f"challenge-free(c0,c2..cD,mu~)={r['chal_free']} det(observe)={r['det']} "
                  f"(n={r['n']}) =local observe(mod2)={r['local']} plan inverse(mod2)={r['inv']} "
                  f"c1 reconstruct(mod2)={r['dec']} running sums={r['run']} final=M(gamma)=tail+R_k:{r['fin']} "
                  f"c1 has gamma per round={r['c1_gam']}")
    record("S1 suffix mask: round formula, challenge-free compressed observation, det=+-1, inverse, "
           "final value (k<=5, D<=5)", allok)

    print("S2 Zook sum-of-univariates mask: symbolic over Z, then mod 2")
    allz = True
    for k in range(1, 6):
        for l in (2, 3, 4, 5):
            r = check_zook_symbolic(k, l, rng)
            expect_zero = list(range(1, k - 1))
            good = r["form"] and r["zero_rounds"] == expect_zero and r["km1"] and r["dep"] and r["span_ok"] \
                and all(v == r["needed"] for v in r["odd"].values()) and all(v == min(l, r["needed"]) for v in r["ranks2"])
            allz &= good
            print(f"    k={k} lzk={l}: 2^(k-j) formula over Z={r['form']}; char2 zero-mask rounds={r['zero_rounds']} "
                  f"round k-1 constant-only={r['km1']} dependent-on-round-k={r['dep']} mu~=0:{r['mu0']} "
                  f"=> char2 rank<=lzk proved={r['span_ok']}; char2 ranks(gamma=0,rand,rand)={r['ranks2']} "
                  f"needed={r['needed']}; odd-char ranks {r['odd']}")
    record("S2 Zook mask: exact 2^(k-j) factors; char 2 rank = lzk < 1+k(lzk-1) for k>=2; odd char full rank", allz)


def part_B(rng):
    F = gf256()
    k, n_pub, n_w = 2, 2, 3
    x, w1, w2, A, B, C = make_r1cs(F, rng, k, n_pub, n_w, zero_rows=1)
    pts = [F.pow(2, i) for i in range(24)]  # distinct nonzero
    t = 3

    def mk(**kw):
        args = dict(F=F, k=k, n_pub=n_pub, n_w=n_w, A=A, B=B, C=C, L1=pts, L2=pts[:20], kappa1=t, kappa2=t)
        args.update(kw)
        return B0(**args)

    def rnd_rho(**over):
        nz = lambda: rng.randrange(1, F.q)
        rho = dict(tau=tuple(rng.randrange(F.q) for _ in range(k)), eps=nz(),
                   alpha=tuple(rng.randrange(F.q) for _ in range(k)), lam=nz(), eta=nz(), gam=nz(),
                   S1=tuple(rng.randrange(24) for _ in range(t)), S2=tuple(rng.randrange(20) for _ in range(t)))
        rho.update(over)
        return rho

    base = mk()
    print(f"B  field {F.name}; R1CS m={1 << k} rows (one zero padding row), z=(1,x1,w), n_w={n_w}, "
          f"arbitrary field witnesses w1={w1} w2={w2}; t={t} queries/codeword (with replacement)")

    # ---------------- B1 completeness and identities ----------------
    zero_pat = dict(tau=(0,) * k, eps=0, alpha=(0,) * k, lam=0, eta=0, gam=0, S1=(0, 0, 0), S2=(0, 0, 0))
    one_pat = dict(tau=(1,) * k, eps=1, alpha=(1,) * k, lam=1, eta=1, gam=1, S1=(0, 1, 2), S2=(0, 1, 2))
    comp = ids = a2 = 0
    trials = 40
    for i in range(trials):
        rho = rnd_rho()
        if i % 4 == 1:
            rho = dict(zero_pat)
        elif i % 4 == 2:
            rho = dict(one_pat)
        elif i % 4 == 3:
            rho = rnd_rho(alpha=(0, rng.randrange(F.q)), gam=0, lam=0)
        for w in (w1, w2):
            coins = rand_coins(base, rng)
            ans, ok, info = base.real_view(x, w, coins, rho)
            comp += ok
            mul = F.mul
            E = base.eqF(rho["tau"], rho["alpha"])
            eE = mul(rho["eps"], E)
            lam = rho["lam"]
            r1, r2 = coins["r1"], coins["r2"]
            pi, sg = mul(r1, r2), mul(r1, info["b"]) ^ mul(r2, info["a"])
            g1 = info["T"] == r1 ^ mul(lam, info["a"]) and info["U"] == r2 ^ mul(lam, info["b"])
            g2 = mul(info["T"], info["U"]) == pi ^ mul(lam, sg) ^ mul(mul(lam, lam), mul(info["a"], info["b"]))
            g3 = info["R"] == mul(eE, mul(info["a"], info["b"]) ^ info["c"]) ^ info["Malpha"]
            g4 = fdot(F, info["msg1"], info["sig1"]) ^ fdot(F, info["aux"], info["sig2"]) == info["mu"]
            ids += g1 and g2 and g3 and g4
            # A2: transcript = eps * compress(P rounds) + observe(masks) (local observe formula)
            zc = dict(coins, mask=[0] * base.n_mask)
            rho1 = dict(rho, eps=1)
            _, info0 = base.prove(x, w, zc, rho1)
            Pc = [0] + [v for rr in info0["rounds"] for v in rr]
            Tsc = [info["mu_t"]] + [v for rr in info["rounds"] for v in rr]
            pred = [mul(rho["eps"], p) ^ o for p, o in zip(Pc, base.observe_local(coins["mask"]))]
            a2 += Tsc == pred
    record("B1 completeness (both witnesses; random, all-zero, all-one, alpha_1=0/gam=0/lam=0 challenges)",
           comp == 2 * trials, f"{comp}/{2 * trials}")
    record("B1 identities: T,U translations; TU = pi + lam*sigma + lam^2*ab; R = eps*E*(ab+c) + M(alpha); "
           "<msg1,sigma1> + <aux,sigma2> = mu", ids == 2 * trials, f"{ids}/{2 * trials}")
    record("B1 A2: compressed transcript = eps*compress(P-rounds) + observe(masks) (local formula, char 2)",
           a2 == 2 * trials, f"{a2}/{2 * trials}")

    # ---------------- B2 exact laws ----------------
    print("B2 exact law of the complete view for fixed rho (coset method; all |F|^2 values of (rho1,rho2) / (T,U))")
    patterns = [
        ("generic random", base, rnd_rho()),
        ("all challenges zero, S1=S2=(0,0,0)", base, dict(zero_pat)),
        ("all challenges one", base, dict(one_pat)),
        ("lam=0 only", base, rnd_rho(lam=0)),
        ("E=eq(tau,alpha)=0 and gam=0", base, rnd_rho(tau=(0, rng.randrange(F.q)), alpha=(1, rng.randrange(F.q)), gam=0)),
        ("repeated query positions S1=(5,5,9) S2=(9,9,9)", base, rnd_rho(S1=(5, 5, 9), S2=(9, 9, 9))),
        ("eps=0, alpha=(0,0)", base, rnd_rho(eps=0, alpha=(0, 0))),
        ("kappa1=kappa2=5 > t (rectangular pads)", mk(kappa1=5, kappa2=5), rnd_rho()),
    ]
    b2ok = True
    for name, model, rho in patterns:
        t0 = time.time()
        Lr1 = exact_law(F, lambda s, u, c: model.real_vec(x, w1, rho, s, u, c), model.n_c(), rng)
        Lr2 = exact_law(F, lambda s, u, c: model.real_vec(x, w2, rho, s, u, c), model.n_c(), rng)
        Ls = exact_law(F, lambda s, u, c: model.sim_vec(x, rho, s, u, c), model.n_y(rho), rng)
        good = same_law(Lr1, Lr2) and same_law(Lr1, Ls) and Lr1["model_ok"] and Lr2["model_ok"] \
            and Ls["model_ok"] and Lr1["ok"] and Lr2["ok"] and Ls["ok"]
        b2ok &= good
        print(f"    {name}: N={Lr1['N']} read cells, real coins (excl. rho1,rho2)={model.n_c()} rank={Lr1['rank']}, "
              f"sim Y (excl. T,U)={model.n_y(rho)} rank={Ls['rank']}; cosets={Lr1['cosets']} (mult<= {Lr1['maxmult']}); "
              f"affine model verified={Lr1['model_ok'] and Lr2['model_ok'] and Ls['model_ok']}; "
              f"decisions accept={Lr1['ok'] and Lr2['ok'] and Ls['ok']}; "
              f"real(w1)=real(w2): {same_law(Lr1, Lr2)}; real=Phi(uniform Y): {same_law(Lr1, Ls)}")
        print(f"      [{time.time() - t0:.1f}s]", file=sys.stderr)
    record("B2 exact equality of complete-view laws real(w1)=real(w2)=simulator, 8 challenge patterns", b2ok)

    # ---------------- B3 negative controls ----------------
    print("B3 negative controls (expected: laws for w1 and w2 DIFFER), and refined-condition checks")
    rho_g = rnd_rho(S1=(3, 7, 11), S2=(2, 4, 6))
    controls = [
        ("0 in L1 and queried (monomial high pad)", mk(L1=[0] + pts[:23]), dict(rho_g, S1=(0, 7, 11)), False),
        ("kappa1=2 < 3 distinct queried positions of W1", mk(kappa1=2), rho_g, False),
        ("extra G1 read outside S1, kappa1=|S1|=3, gam!=0", mk(extra_G1_reads=(15,)), rho_g, False),
        ("extra G1 read outside S1, kappa1=4 (union of W1,G1 reads <= kappa1)", mk(kappa1=4, extra_G1_reads=(15,)), rho_g, True),
        ("extra G1 read outside S1, kappa1=3, gam=0", mk(extra_G1_reads=(15,)), dict(rho_g, gam=0), True),
        ("M(alpha) revealed as an extra cell", mk(reveal=("Malpha",)), rho_g, False),
        ("pi = rho1*rho2 revealed as an extra cell", mk(reveal=("pi",)), rho_g, False),
        ("Zook sum-of-univariates mask (degree 3, 4k coins) instead of suffix mask", mk(mask="zook"), rho_g, False),
    ]
    b3ok = True
    for name, model, rho, expect_equal in controls:
        t0 = time.time()
        Lr1 = exact_law(F, lambda s, u, c: model.real_vec(x, w1, rho, s, u, c), model.n_c(), rng)
        Lr2 = exact_law(F, lambda s, u, c: model.real_vec(x, w2, rho, s, u, c), model.n_c(), rng)
        eq_ = same_law(Lr1, Lr2)
        good = (eq_ == expect_equal) and Lr1["model_ok"] and Lr2["model_ok"] and Lr1["ok"] and Lr2["ok"]
        b3ok &= good
        print(f"    {name}: laws equal={eq_} (expected {expect_equal}); accept={Lr1['ok'] and Lr2['ok']}; "
              f"rank={Lr1['rank']}/{model.n_c()} N={Lr1['N']}")
        print(f"      [{time.time() - t0:.1f}s]", file=sys.stderr)
    record("B3 negative controls behave as predicted (incl. refined W1/G1 read-union condition)", b3ok)


def part_B4(rng):
    F = GF2m(2, 0b111)
    print(f"B4 {F.name}: exhaustive enumeration of all 4^8 core coins (masks(4), rho1, rho2, p1, p2), "
          f"k=1, z=(1,w), plain prover/verifier code; core view = W1[S1], mu~, (c0,c2,c3), W2[S2], (T,U)")
    k, n_pub, n_w = 1, 1, 1
    while True:
        u, v = rng.randrange(4), rng.randrange(4)
        if u != v:
            break
    A = [[rng.randrange(4) for _ in range(2)] for _ in range(2)]
    B = [[rng.randrange(4) for _ in range(2)] for _ in range(2)]
    C = []
    for i in range(2):
        t1 = F.mul(fdot(F, A[i], [1, u]), fdot(F, B[i], [1, u]))
        t2 = F.mul(fdot(F, A[i], [1, v]), fdot(F, B[i], [1, v]))
        c1 = F.mul(t1 ^ t2, F.inv(u ^ v))
        C.append([t1 ^ F.mul(u, c1), c1])
    for z in ([1, u], [1, v]):
        for i in range(2):
            assert F.mul(fdot(F, A[i], z), fdot(F, B[i], z)) == fdot(F, C[i], z)
    model = B0(F, k, n_pub, n_w, A, B, C, [1, 2, 3], [1, 2, 3], 1, 1)
    core_rounds = {1, 2, 3, 4, 5}
    pats = [dict(tau=(2,), eps=3, alpha=(3,), lam=2, eta=1, gam=3, S1=(1,), S2=(2,)),
            dict(tau=(0,), eps=0, alpha=(0,), lam=0, eta=0, gam=0, S1=(0,), S2=(0,))]
    allok = True
    for rho in pats:
        cnts = []
        for w in ([u], [v]):
            cnt = Counter()
            acc = 0
            for mask in itertools.product(range(4), repeat=4):
                for r1, r2, p1, p2 in itertools.product(range(4), repeat=4):
                    coins = dict(mask=list(mask), r1=r1, r2=r2, p1=[p1], p2=[p2], g1=[0] * model.n1, g2=[0] * model.n2)
                    ans, ok, _ = model.real_view([1], w, coins, rho)
                    acc += ok
                    cnt[tuple(val for key, val in sorted(ans.items()) if key[0] in core_rounds)] += 1
            cnts.append(cnt)
            allok &= acc == 4 ** 8
        bij = all(len(c) == 4 ** 8 and set(c.values()) == {1} for c in cnts)
        same = cnts[0] == cnts[1]
        allok &= bij and same
        print(f"    rho={rho}: core view bijective on F^8 for both witnesses={bij}; identical={same}")
    record("B4 GF(4) exhaustive: core coin -> core view map is a bijection for both witnesses", allok)


def main():
    rng = random.Random(20261119)
    t0 = time.time()
    part_S(rng)
    print(f"  [S {time.time() - t0:.1f}s]", file=sys.stderr)
    part_B(random.Random(391391))
    part_B4(random.Random(4))
    print(f"  [total {time.time() - t0:.1f}s]", file=sys.stderr)
    bad = [n for n, ok in RESULTS if not ok]
    print("SUMMARY: " + ("ALL EXPECTATIONS MET" if not bad else "FAILURES: " + "; ".join(bad)))
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
