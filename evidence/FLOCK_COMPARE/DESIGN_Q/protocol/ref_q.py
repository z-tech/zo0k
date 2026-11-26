#!/usr/bin/env python3
"""Reference prover and verifier for PROTOCOL_Q.md at SMALL parameters (exact GF(2^128) arithmetic).

This is an executable specification, not a fast or a secure implementation: the query counts are toy
values, the transcript hash is SHA-256, Merkle paths are sent in full, and everything is dense.
Packed Bizook and Design Q are UNPROVED; a passing test is evidence of completeness and of the
algebra only.  Section numbers ("step n") refer to PROTOCOL_Q.md.

Run the tests:   python3 -I -B test_ref_q.py
"""
import hashlib, random, sys
from functools import lru_cache

sys.setrecursionlimit(10000)

# ----------------------------------------------------------------------------------------------
# GF(2^128) = F2[x] / (x^128 + x^7 + x^2 + x + 1); elements are Python ints, addition is XOR.
# beta_v = 1 << v  (the packing basis; "any consistent basis" is allowed by the task).
# ----------------------------------------------------------------------------------------------
M128 = (1 << 128) - 1
_SP = [bytes((b >> i) & 1 for i in range(8)) for b in range(256)]
_MASK = int.from_bytes(b"\x01" * 256, "little")
_TR = bytes([48 + (i & 1) for i in range(256)])
_SQ = [sum(((b >> i) & 1) << (2 * i) for i in range(8)) for b in range(256)]


def _red(r):
    h = r >> 128
    r = (r & M128) ^ h ^ (h << 1) ^ (h << 2) ^ (h << 7)
    h = r >> 128
    return (r & M128) ^ h ^ (h << 1) ^ (h << 2) ^ (h << 7)


def _spread(a):
    return int.from_bytes(b"".join(map(_SP.__getitem__, a.to_bytes(16, "little"))), "little")


def gmul(a, b):
    if a == 0 or b == 0:
        return 0
    if a == 1:
        return b
    if b == 1:
        return a
    p = _spread(a) * _spread(b)
    return _red(int((p & _MASK).to_bytes(256, "big").translate(_TR), 2))


def gsq(a):
    r = 0
    for i, byte in enumerate(a.to_bytes(16, "little")):
        r |= _SQ[byte] << (16 * i)
    return _red(r)


def gpow(a, e):
    r = 1
    while e:
        if e & 1:
            r = gmul(r, a)
        a = gsq(a)
        e >>= 1
    return r


def ginv(a):
    assert a != 0
    return gpow(a, (1 << 128) - 2)


def dot(xs, ys):
    r = 0
    for x, y in zip(xs, ys):
        if x and y:
            r ^= gmul(x, y)
    return r


@lru_cache(maxsize=200000)
def orbit(x):
    """(x, x^2, x^4, ..., x^(2^127))."""
    o = [x]
    for _ in range(127):
        o.append(gsq(o[-1]))
    return tuple(o)


def finv(x, k):
    """Frob^-k(x) = x^(2^(128-k))."""
    return orbit(x)[(128 - k) % 128]


def _trace_dual():
    # Tr(x) = sum of the orbit; it is F2-linear, so a mask describes it.
    tmask = 0
    for i in range(128):
        t = 0
        for y in orbit(1 << i):
            t ^= y
        assert t in (0, 1)
        tmask |= t << i
    tr = lambda x: bin(x & tmask).count("1") & 1
    gram = [0] * 128
    for u in range(128):
        for v in range(128):
            gram[u] |= tr(_red(1 << (u + v))) << v
    # invert the Gram matrix over F2
    a = [gram[u] | (1 << (128 + u)) for u in range(128)]
    for col in range(128):
        piv = next(r for r in range(col, 128) if (a[r] >> col) & 1)
        a[col], a[piv] = a[piv], a[col]
        for r in range(128):
            if r != col and (a[r] >> col) & 1:
                a[r] ^= a[col]
    dual = [a[v] >> 128 for v in range(128)]
    for u in (0, 1, 77, 127):
        for v in (0, 5, 77, 127):
            assert tr(gmul(1 << u, dual[v])) == (1 if u == v else 0)
    return tr, dual


TRACE, DUAL = _trace_dual()
FINVB = None  # FINVB[k][b] = Frob^-k(beta_b), filled lazily


def finvb():
    global FINVB
    if FINVB is None:
        orbs = [orbit(1 << b) for b in range(128)]
        FINVB = [[orbs[b][(128 - k) % 128] for b in range(128)] for k in range(128)]
    return FINVB


def eqtab(pt):
    """eq(pt, .) on the cube; index bit j belongs to pt[j]; eq(t,b) = prod (1 + t_j + b_j)."""
    t = [1]
    for p in pt:
        t = [gmul(e, 1 ^ p) for e in t] + [gmul(e, p) for e in t]
    return t


def eqpt(a, b):
    r = 1
    for x, y in zip(a, b):
        r = gmul(r, 1 ^ x ^ y)
    return r


def lagrange(nodes, i, z):
    num, den = 1, 1
    for j, x in enumerate(nodes):
        if j != i:
            num = gmul(num, z ^ x)
            den = gmul(den, nodes[i] ^ x)
    return gmul(num, ginv(den))


@lru_cache(maxsize=4096)
def lagrange_all(nodes, z):
    return tuple(lagrange(nodes, i, z) for i in range(len(nodes)))


def clog2(n):
    return (n - 1).bit_length()


# ----------------------------------------------------------------------------------------------
# Additive-NTT ("novel") basis: beta^ntt_j = 1 << j,  W_0(x) = x,  W_{j+1}(x) = W_j(x)^2 + W_j(beta_j) W_j(x),
# What_j = W_j / W_j(beta_j),  b_i = prod over set bits j of i of What_j.   Ambient position x -> sum bit_j(x) beta_j.
# ----------------------------------------------------------------------------------------------
DMAX = 16


def _what():
    w = [[1 << l for l in range(DMAX + 1)]]
    for j in range(DMAX):
        wj = w[j]
        w.append([gsq(wj[l]) ^ gmul(wj[j], wj[l]) for l in range(DMAX + 1)])
    out = []
    for j in range(DMAX + 1):
        inv = ginv(w[j][j])  # normaliser W_j(beta_j) != 0 (O1)
        out.append([gmul(w[j][l], inv) for l in range(DMAX + 1)])
    return out


WHAT = _what()


@lru_cache(maxsize=200000)
def what_at(j, x):
    r = 0
    l = 0
    while x:
        if x & 1:
            r ^= WHAT[j][l]
        x >>= 1
        l += 1
    return r


@lru_cache(maxsize=100000)
def bas_vec(x, K):
    """(b_i(point x))_{i<K} for the ambient position x."""
    b = [1] + [0] * (K - 1)
    j = 0
    while (1 << j) < K:
        wj = what_at(j, x)
        for i in range(1 << j, min(1 << (j + 1), K)):
            b[i] = gmul(b[i - (1 << j)], wj)
        j += 1
    return tuple(b)


# ----------------------------------------------------------------------------------------------
# Hashing, Merkle trees, channels
# ----------------------------------------------------------------------------------------------
def H(*parts):
    h = hashlib.sha256()
    for p in parts:
        h.update(len(p).to_bytes(8, "little"))
        h.update(p)
    return h.digest()


def cells_bytes(cells):
    return b"".join(c.to_bytes(16, "little") for c in cells)


class Merkle:
    def __init__(self, leaves):
        n = len(leaves)
        assert n & (n - 1) == 0
        self.layers = [[H(b"leaf", l) for l in leaves]]
        while len(self.layers[-1]) > 1:
            p = self.layers[-1]
            self.layers.append([H(b"node", p[i], p[i + 1]) for i in range(0, len(p), 2)])
        self.root = self.layers[-1][0]

    def path(self, i):
        out = []
        for lay in self.layers[:-1]:
            out.append(lay[i ^ 1])
            i >>= 1
        return out


def merkle_check(root, n, i, leaf, path):
    if len(path) != clog2(n):
        return False
    h = H(b"leaf", leaf)
    for sib in path:
        h = H(b"node", h, sib) if i & 1 == 0 else H(b"node", sib, h)
        i >>= 1
    return h == root


class FS:
    """Fiat-Shamir channel.  `log`, if given, records every challenge (for replay)."""

    def __init__(self, seed=b"PROTOCOL_Q ref", log=None):
        self.s = H(b"init", seed)
        self.log = log

    def absorb(self, label, data):
        self.s = H(b"absorb", self.s, label.encode(), data)

    def cells(self, label, cells):
        self.absorb(label, cells_bytes(cells))

    def field(self):
        self.s = H(b"squeeze", self.s)
        v = int.from_bytes(self.s[:16], "little")
        if self.log is not None:
            self.log.append(v)
        return v

    def index(self, n):
        self.s = H(b"squeeze", self.s)
        v = int.from_bytes(self.s[:8], "little") % n
        if self.log is not None:
            self.log.append(v)
        return v

    def grind(self, bits):
        c = 0
        while True:
            nonce = c.to_bytes(8, "little")
            if int.from_bytes(H(b"pow", self.s, nonce), "big") >> (256 - bits) == 0:
                self.absorb("pow", nonce)
                return nonce
            c += 1

    def check_grind(self, nonce, bits):
        ok = isinstance(nonce, bytes) and len(nonce) == 8 and int.from_bytes(H(b"pow", self.s, nonce), "big") >> (256 - bits) == 0
        self.absorb("pow", nonce if isinstance(nonce, bytes) else b"")
        return ok


class Fixed:
    """Interactive-protocol channel with prescribed verifier randomness (honest-verifier experiments)."""

    def __init__(self, challenges):
        self.ch = list(challenges)
        self.i = 0

    def absorb(self, label, data):
        pass

    def cells(self, label, cells):
        pass

    def _next(self):
        v = self.ch[self.i]
        self.i += 1
        return v

    def field(self):
        return self._next()

    def index(self, n):
        return self._next() % n

    def grind(self, bits):
        return b"\0" * 8

    def check_grind(self, nonce, bits):
        return True


class Coins:
    """Prover randomness.  Records every coin with a name; `replay` re-uses a recorded list."""

    def __init__(self, rng=None, replay=None):
        self.rng = rng or random.SystemRandom()
        self.replay = replay
        self.vals = []
        self.names = []

    def take(self, name, n):
        out = []
        for j in range(n):
            if self.replay is not None:
                v = self.replay[len(self.vals)]
            else:
                v = self.rng.getrandbits(128)
            self.vals.append(v)
            self.names.append((name, j))
            out.append(v)
        return out


# ----------------------------------------------------------------------------------------------
# Parameters and shapes
# ----------------------------------------------------------------------------------------------
class Level:
    pass


class Params:
    """KS skip bits (real 6); CB cell-index bits per block (real 7); LB lane bits (real 5); NB block-index bits
    (real 16); NPIN pinned zero-check coordinates (real 7); mus = fold widths of levels 1..S-1; tq = queries
    (= pads) per level; pow_bits = proof-of-work bits before each query round."""

    def __init__(self, KS=2, CB=3, LB=2, NB=2, NPIN=7, mus=(2, 1), tq=4, t2=4, pow_bits=4):
        self.KS, self.CB, self.LB, self.NB, self.NPIN = KS, CB, LB, NB, NPIN
        self.VH = 7 - KS                      # within-cell multilinear variables
        self.L = self.VH + CB + NB + 2        # zero-check multilinear rounds
        self.L2 = CB + 2                      # lincheck rounds
        self.JB = 128 << CB                   # slots per block
        self.nblk = 1 << NB
        self.lanes = 1 << LB
        self.pow_bits = pow_bits
        assert NPIN <= self.L - 3 and LB <= CB
        self.S_nodes = tuple(range(1 << KS))                    # skip domain S
        self.L_nodes = tuple(range(1 << KS, 2 << KS))           # Lambda
        self.ncoins = (1 << KS) + 3 * self.L + 3 + 2 * self.L2
        # coin offsets in the carried region
        self.o_g = 0
        self.o_zc = self.o_g + (1 << KS)
        self.o_gad = self.o_zc + 3 * self.L
        self.o_lc = self.o_gad + 3
        # ---- levels
        lv = Level()
        lv.mu, lv.m = LB, 1 << LB
        lv.x = CB - LB + NB
        lv.B = 3 << lv.x
        lv.C = -(-self.ncoins // lv.m)
        lv.kappa = lv.t = tq
        assert lv.kappa <= (1 << lv.x), "level 0 needs kappa_0 <= 2^x (two-factor pad block)"
        lv.P, lv.Q = lv.B, lv.B + lv.kappa
        lv.K = lv.B + lv.kappa + lv.C
        d0 = 4
        while 10 * (1 << (d0 - 4)) < 2 * lv.K or lv.x + 1 > d0 - 2:
            d0 += 1
        lv.d, lv.n, lv.off = d0, 10 << (d0 - 4), 6 << (d0 - 4)   # sixteenths 6..15 of the ambient 2^d0 domain
        self.levels = [lv]
        for mu in mus:
            pv = self.levels[-1]
            assert 1 <= mu <= pv.x
            lv = Level()
            lv.mu, lv.m = mu, 1 << mu
            lv.x = pv.x - mu
            lv.B = 3 << lv.x
            lv.C = -(-(pv.K - pv.B) // lv.m)
            lv.kappa = lv.t = tq
            if lv.kappa <= (1 << lv.x):          # rule 1: pads directly above the body (two basis factors)
                lv.P, lv.Q = lv.B, lv.B + lv.kappa
                lv.K = lv.B + lv.kappa + lv.C
            else:                                # rule 2: pads in an aligned block 2^p + j (SPEC's lemma)
                lv.Q = lv.B
                p = clog2(max(lv.B + lv.C, lv.kappa))
                lv.P = 1 << p
                lv.K = lv.P + lv.kappa
            lv.d = clog2(4 * lv.K)
            lv.n, lv.off = 1 << lv.d, 1 << lv.d   # affine domain = upper half of the ambient 2^(d+1) domain
            self.levels.append(lv)
        self.S = len(self.levels)
        self.NS = self.levels[-1].K
        # ---- aux word W2 = (pads | rho_sq, s_sq, q_1..q_127 | fold masks M_0..M_{S-1})
        self.kappa2 = self.t2 = t2
        self.o_link = self.kappa2
        self.o_masks = self.kappa2 + 129
        self.mask_off = []
        o = self.o_masks
        for l in self.levels:
            self.mask_off.append(o)
            o += 2 * l.mu
        self.K2 = o
        self.d2 = clog2(4 * self.K2)
        self.n2 = self.off2 = 1 << self.d2
        self.pins = pinned_constants(NPIN)

    def describe(self):
        out = ["KS=%d CB=%d LB=%d NB=%d  L=%d L2=%d  coins=%d" % (self.KS, self.CB, self.LB, self.NB, self.L, self.L2, self.ncoins)]
        for s, l in enumerate(self.levels):
            out.append("  level %d: m=%d B=%d pads@%d x%d carried@%d x%d K=%d n=%d t=%d" % (s, l.m, l.B, l.P, l.kappa, l.Q, l.C, l.K, l.n, l.t))
        out.append("  W2: K2=%d n2=%d t2=%d   N_S=%d" % (self.K2, self.n2, self.t2, self.NS))
        return "\n".join(out)


@lru_cache(maxsize=8)
def pinned_constants(npin):
    """Protocol constants for the first `npin` zero-check coordinates.  For npin = 7 the 128 values eq(pins, w)
    must be an F2-basis of K (the argument of Flock App. A / DT24); found here by a seeded search and checked.
    The real protocol uses Flock's constants (zerocheck.rs small_challenges_ghash / medium_challenges_ghash)."""
    rng = random.Random(20261123)
    while True:
        pins = tuple(rng.getrandbits(128) for _ in range(npin))
        rows = list(eqtab(pins))
        rank = 0
        for bit in range(128):
            piv = next((i for i in range(rank, len(rows)) if (rows[i] >> bit) & 1), None)
            if piv is None:
                continue
            rows[rank], rows[piv] = rows[piv], rows[rank]
            for i in range(len(rows)):
                if i != rank and (rows[i] >> bit) & 1:
                    rows[i] ^= rows[rank]
            rank += 1
        if rank == min(128, 1 << npin):
            return pins


# ----------------------------------------------------------------------------------------------
# Toy circuit: Boolean R1CS, diagonal per block TRIPLE, C = I.  Triple slot id tid = j + JB * k'.
# ----------------------------------------------------------------------------------------------
class Circuit:
    def __init__(self, P, seed=1):
        rng = random.Random(seed)
        JB = P.JB
        self.P = P
        self.pin = 0                                   # slot (j=0, k'=0) holds the constant 1
        self.A = [[] for _ in range(3 * JB)]
        self.B = [[] for _ in range(3 * JB)]
        self.kind = [None] * (3 * JB)
        order = [(j, k) for j in range(JB) for k in range(3)]   # evaluation order; rows read earlier slots only
        self.order = [j + JB * k for (j, k) in order]
        seen = []
        for n_, tid in enumerate(self.order):
            if tid == self.pin:
                self.A[tid], self.B[tid], self.kind[tid] = [self.pin], [self.pin], "pin"
            elif n_ < len(self.order) // 4:
                self.A[tid], self.B[tid], self.kind[tid] = [tid], [self.pin], "input"
            else:
                u = rng.random()
                if u < 0.15:
                    self.kind[tid] = "zero"
                elif u < 0.35:
                    self.A[tid] = rng.sample(seen, rng.randint(1, 3))
                    self.B[tid], self.kind[tid] = [self.pin], "xor"
                else:
                    self.A[tid] = rng.sample(seen, rng.randint(1, 3))
                    self.B[tid] = rng.sample(seen, rng.randint(1, 3))
                    self.kind[tid] = "and"
            seen.append(tid)
        self.key = ("circ", seed, JB)

    def gen_witness(self, seed, zero_triples=()):
        """zbits[i][tid] for every triple i."""
        rng = random.Random(seed)
        out = []
        for i in range(self.P.nblk):
            z = [0] * (3 * self.P.JB)
            if i not in zero_triples:
                for tid in self.order:
                    k = self.kind[tid]
                    if k == "pin":
                        z[tid] = 1
                    elif k == "input":
                        z[tid] = rng.getrandbits(1)
                    elif k == "zero":
                        z[tid] = 0
                    else:
                        a = 0
                        for c in self.A[tid]:
                            a ^= z[c]
                        b = 0
                        for c in self.B[tid]:
                            b ^= z[c]
                        z[tid] = a & b
            out.append(z)
        return out

    def satisfied(self, zbits):
        for z in zbits:
            if z[self.pin] != 1:
                return False
            for tid in range(3 * self.P.JB):
                a = 0
                for c in self.A[tid]:
                    a ^= z[c]
                b = 0
                for c in self.B[tid]:
                    b ^= z[c]
                if a & b != z[tid]:
                    return False
        return True


def block_ints(P, circ, zbits):
    """zint/aint/bint[k'][i] = the JB bits of block i of sub-instance k' as one integer (bit j = slot j)."""
    JB = P.JB
    zi = [[0] * P.nblk for _ in range(4)]
    ai = [[0] * P.nblk for _ in range(4)]
    bi = [[0] * P.nblk for _ in range(4)]
    for i, z in enumerate(zbits):
        for tid in range(3 * JB):
            j, k = tid % JB, tid // JB
            if z[tid]:
                zi[k][i] |= 1 << j
            a = 0
            for c in circ.A[tid]:
                a ^= z[c]
            b = 0
            for c in circ.B[tid]:
                b ^= z[c]
            if a:
                ai[k][i] |= 1 << j
            if b:
                bi[k][i] |= 1 << j
    return zi, ai, bi


# ----------------------------------------------------------------------------------------------
# Layout helpers (step 1, step 11)
# ----------------------------------------------------------------------------------------------
def cell_pos(P, c, i, k):
    """(row, lane) of the cell (c, i, k') in the level-0 body."""
    lane = c & (P.lanes - 1)
    r = (c >> P.LB) + (i << (P.CB - P.LB))
    return (k << P.levels[0].x) + r, lane


def coin_pos(P, t):
    l0 = P.levels[0]
    return l0.Q + (t % l0.C), t // l0.C


def reshape(P, s, vec, pads=None):
    """Level s-1 folded vector (length K_{s-1}) -> level s matrix (K_s rows x m_s columns).  `pads`: kappa_s rows."""
    pv, lv = P.levels[s - 1], P.levels[s]
    mat = [[0] * lv.m for _ in range(lv.K)]
    for i in range(pv.B):
        top, rem = i >> pv.x, i & ((1 << pv.x) - 1)
        col, low = rem >> lv.x, rem & ((1 << lv.x) - 1)
        mat[(top << lv.x) + low][col] = vec[i]
    for e in range(pv.K - pv.B):
        mat[lv.Q + (e % lv.C)][e // lv.C] = vec[pv.B + e]
    if pads is not None:
        for j in range(lv.kappa):
            for c in range(lv.m):
                mat[lv.P + j][c] = pads[j][c]
    return mat


def eqw(thetas):
    """Column weights after folding top bit first: fold(cols)[a] = cols[a] + theta (cols[a] + cols[a + m/2])."""
    w = [1]
    for th in thetas:                      # theta_1 binds the top bit
        w = [gmul(e, 1 ^ th) for e in w] + [gmul(e, th) for e in w]
        # after this step index = (bits bound so far, earliest = highest)
    # w is indexed with the FIRST bound bit as the LOWEST index bit; convert to column index (first = top bit)
    mu = len(thetas)
    out = [0] * (1 << mu)
    for idx, val in enumerate(w):
        col = 0
        for j in range(mu):
            if (idx >> j) & 1:
                col |= 1 << (mu - 1 - j)
        out[col] = val
    return out


def fold_cols(mat, theta):
    half = len(mat[0]) // 2
    return [[row[a] ^ gmul(theta, row[a] ^ row[a + half]) for a in range(half)] for row in mat]


class Oracle:
    """Interleaved Reed-Solomon word of a coefficient matrix (rows = basis index, columns = interleaving)."""

    def __init__(self, mat, n, off, salt_rng, merkle=True):
        self.mat, self.n, self.off = mat, n, off
        self.K, self.m = len(mat), len(mat[0])
        self.merkle = merkle
        self.root = b"\0" * 32
        if merkle:
            self.rows = [self._row(q) for q in range(n)]
            self.salts = [salt_rng.getrandbits(128).to_bytes(16, "little") for _ in range(n)]
            size = 1 << clog2(n)
            leaves = [cells_bytes(self.rows[q]) + self.salts[q] for q in range(n)] + [b""] * (size - n)
            self.tree = Merkle(leaves)
            self.size = size
            self.root = self.tree.root

    def _row(self, q):
        b = bas_vec(self.off + q, self.K)
        return [dot([r[c] for r in self.mat], b) for c in range(self.m)]

    def open(self, q):
        if self.merkle:
            return (list(self.rows[q]), self.salts[q], self.tree.path(q))
        return (self._row(q), b"", [])


def check_open(root, n, q, opening, m):
    row, salt, path = opening
    if len(row) != m or any((not isinstance(c, int)) or c < 0 or c > M128 for c in row):
        return False
    return merkle_check(root, 1 << clog2(n), q, cells_bytes(row) + salt, path)


# ----------------------------------------------------------------------------------------------
# Public computations shared by prover and verifier
# ----------------------------------------------------------------------------------------------
def zc_point(P, r_rand):
    return list(P.pins) + list(r_rand)


def skip_eval(P, vals, z):
    """Q_skip(z): the polynomial of degree < 2|S| that vanishes on S and takes `vals` on Lambda."""
    nodes = P.S_nodes + P.L_nodes
    lag = lagrange_all(nodes, z)
    return dot(vals, lag[len(P.S_nodes):])


def vanish_S(P, z):
    r = 1
    for s in P.S_nodes:
        r = gmul(r, z ^ s)
    return r


@lru_cache(maxsize=64)
def comb_vectors(circ_key, z, rho, circ_id):
    """combA, combB in K^(3 JB): the transposes of A_T, B_T applied to
    eqq(j', k'') = L_{j' mod 2^KS}(z) * eq(rho[0..VH+CB), j' div 2^KS) * eq(rho[L-2..L), k'')."""
    circ = _CIRCS[circ_id]
    P = circ.P
    lag = lagrange_all(P.S_nodes, z)
    e_in = eqtab(rho[:P.VH + P.CB])
    e_k = eqtab(rho[P.L - 2:P.L])
    ca = [0] * (3 * P.JB)
    cb = [0] * (3 * P.JB)
    for tid in range(3 * P.JB):
        j, k = tid % P.JB, tid // P.JB
        w = gmul(gmul(lag[j & ((1 << P.KS) - 1)], e_in[j >> P.KS]), e_k[k])
        for c in circ.A[tid]:
            ca[c] ^= w
        for c in circ.B[tid]:
            cb[c] ^= w
    return tuple(ca), tuple(cb)


_CIRCS = {}


def comb_table(P, circ, z, rho, alpha, beta):
    """comb[x][v], x = c + 2^CB k' (k' < 4), = alpha combA + combB (+ beta at the pinned slot)."""
    _CIRCS[id(circ)] = circ
    ca, cb = comb_vectors(circ.key, z, tuple(rho), id(circ))
    tab = [[0] * 128 for _ in range(4 << P.CB)]
    for tid in range(3 * P.JB):
        j, k = tid % P.JB, tid // P.JB
        val = gmul(alpha, ca[tid]) ^ cb[tid]
        if tid == circ.pin:
            val ^= beta
        tab[(j >> 7) + (k << P.CB)][j & 127] = val
    return tab


def fold_low(tab, r):
    """bind the lowest index bit of a table of 128-vectors"""
    return [[a ^ gmul(r, a ^ b) for a, b in zip(tab[2 * t], tab[2 * t + 1])] for t in range(len(tab) // 2)]


@lru_cache(maxsize=256)
def link_omega(w):
    """omega_k = sum_v beta*_v Frob^-k(w_v), k < 128."""
    orbs = [orbit(x) for x in w]
    return tuple(dot(DUAL, [orbs[v][(128 - k) % 128] for v in range(128)]) for k in range(128))


@lru_cache(maxsize=256)
def link_tsum(shat):
    """t_k = sum_v beta_v Frob^-k(shat_v), k < 128  (= sum_cell Frob^-k(E_cell) Z_cell)."""
    orbs = [orbit(x) for x in shat]
    return tuple(dot([1 << v for v in range(128)], [orbs[v][(128 - k) % 128] for v in range(128)]) for k in range(128))


@lru_cache(maxsize=64)
def lambda_tables(lam):
    """16 byte tables of the F2-linear map Lambda(X) = sum_k lam_k Frob^-k(X)."""
    fb = finvb()
    img = [dot(lam, [fb[k][b] for k in range(128)]) for b in range(128)]
    tabs = []
    for byte in range(16):
        t = [0] * 256
        for val in range(1, 256):
            low = val & -val
            t[val] = t[val ^ low] ^ img[8 * byte + low.bit_length() - 1]
        tabs.append(t)
    return tuple(tuple(t) for t in tabs)


def lambda_apply(tabs, x):
    r = 0
    for byte in range(16):
        r ^= tabs[byte][(x >> (8 * byte)) & 255]
    return r


def chi(k, mu_, etap):
    return 1 if k == 0 else gmul(etap, gpow(mu_, k))


def hlc(P, circ, pub):
    """The hidden linear claim (step 9): returns (k0, sigma2, mu) with k0 the K_0 x m_0 kernel on the level-0
    message (zero on pads), sigma2 on the K2 coefficients of W2 (zero on pads and fold masks).
    `pub` holds every public value of the front end."""
    r, z, rho, lam_, T, U = pub["r"], pub["z"], pub["rho"], pub["lam"], pub["T"], pub["U"]
    alpha, beta, rL, eta = pub["alpha"], pub["beta"], pub["rL"], pub["eta"]
    mu_, zsq, etap = pub["mu"], pub["zsq"], pub["etap"]
    run_zc, run_lc = pub["run_zc"], pub["run_lc"]
    L, L2, VH, CB, NB, KS = P.L, P.L2, P.VH, P.CB, P.NB, P.KS
    lam2 = gsq(lam_)
    E = eqpt(r, rho)
    Prho = 1
    for x in rho:
        Prho = gmul(Prho, x)
    PL = 1
    for x in rL:
        PL = gmul(PL, x)
    # ---- bit weights and points of the two link claims
    lagz = lagrange_all(P.S_nodes, z)
    evh = eqtab(r[:VH])
    wC = tuple(gmul(lagz[v & ((1 << KS) - 1)], evh[v >> KS]) for v in range(128))
    xC = list(r[VH:VH + CB]) + list(r[VH + CB:VH + CB + NB]) + list(r[L - 2:L])
    comb = comb_table(P, circ, z, rho, alpha, beta)
    for x in rL:
        comb = fold_low(comb, x)
    wAB = tuple(comb[0])
    xAB = list(rL[:CB]) + list(rho[VH + CB:VH + CB + NB]) + list(rL[CB:CB + 2])
    cC = gmul(lam2, Prho)
    cAB = gmul(eta, lam_)
    chis = [chi(k, mu_, etap) for k in range(128)]
    lamC = tuple(gmul(gmul(chis[k], finv(cC, k)), link_omega(wC)[k]) for k in range(128))
    lamAB = tuple(gmul(gmul(chis[k], finv(cAB, k)), link_omega(wAB)[k]) for k in range(128))
    tC, tAB = lambda_tables(lamC), lambda_tables(lamAB)
    eC, eAB = eqtab(xC), eqtab(xAB)
    l0 = P.levels[0]
    k0 = [[0] * l0.m for _ in range(l0.K)]
    for k in range(3):
        for i in range(P.nblk):
            for c in range(1 << CB):
                idx = c + (i << CB) + (k << (CB + NB))
                row, lane = cell_pos(P, c, i, k)
                k0[row][lane] = lambda_apply(tC, eC[idx]) ^ lambda_apply(tAB, eAB[idx])
    # ---- coefficients of the carried coins
    coef = [0] * P.ncoins
    vs = gmul(gmul(lam2, Prho), vanish_S(P, z))
    zp = 1
    for t in range(1 << KS):
        coef[P.o_g + t] = gmul(vs, zp)
        zp = gmul(zp, z)
    suf = [1] * (L + 2)
    for j in range(L, 0, -1):
        suf[j - 1] = gmul(suf[j], rho[j - 1])          # suf[j] = prod_{l>j} rho_l   (1-based j)
    o = P.o_zc
    r1 = rho[0]
    coef[o] = gmul(lam2, gmul(gsq(r1) ^ r1, suf[1]))
    coef[o + 1] = gmul(lam2, gmul(gmul(gsq(r1), r1) ^ r1, suf[1]))
    o += 2
    for j in range(2, L + 1):
        rj = rho[j - 1]
        p = rj
        for e in range(3):
            coef[o + e] = gmul(lam2, gmul(p, suf[j]))
            p = gmul(p, rj)
        o += 3
    coef[o] = lam2
    g0 = P.o_gad
    coef[g0] = gmul(E, U) ^ gmul(eta, gmul(PL, alpha))
    coef[g0 + 1] = gmul(E, T) ^ gmul(eta, PL)
    coef[g0 + 2] = E
    sufL = [1] * (L2 + 2)
    for j in range(L2, 0, -1):
        sufL[j - 1] = gmul(sufL[j], rL[j - 1])
    el = gmul(eta, lam_)
    o = P.o_lc
    coef[o] = gmul(el, gmul(gsq(rL[0]) ^ rL[0], sufL[1]))
    o += 1
    for j in range(2, L2 + 1):
        rj = rL[j - 1]
        coef[o] = gmul(el, gmul(rj, sufL[j]))
        coef[o + 1] = gmul(el, gmul(gsq(rj), sufL[j]))
        o += 2
    coef[o] = el
    for t in range(P.ncoins):
        row, lane = coin_pos(P, t)
        k0[row][lane] = coef[t]
    # ---- sigma2 and mu
    sigma2 = [0] * P.K2
    etap2 = gsq(etap)
    sigma2[P.o_link] = etap
    sigma2[P.o_link + 1] = etap2
    mup = [1]
    for _ in range(260):
        mup.append(gmul(mup[-1], mu_))
    for k in range(1, 128):
        v = gmul(etap2, mup[2 * k])
        if k == 1:
            v ^= 1
        else:
            v ^= gmul(etap, mup[k - 1])
        sigma2[P.o_link + 1 + k] = v
    muR = gmul(lam2, run_zc) ^ gmul(E, gmul(T, U)) ^ gmul(eta, gmul(lam_, run_lc) ^ gmul(PL, gmul(alpha, T) ^ U))
    mu = muR ^ gmul(etap, zsq) ^ gmul(etap2, gsq(zsq))
    aux = dict(wC=wC, wAB=wAB, xC=xC, xAB=xAB, cC=cC, cAB=cAB, lamC=lamC, lamAB=lamAB)
    return k0, sigma2, mu, aux


def sigma2_update(P, s, sigma2, thetas):
    lv = P.levels[s]
    if lv.mu == 0:
        return sigma2
    pr = 1
    for th in thetas:
        pr = gmul(pr, th)
    out = [gmul(pr, x) for x in sigma2]
    suf = [1] * (lv.mu + 2)
    for j in range(lv.mu, 0, -1):
        suf[j - 1] = gmul(suf[j], thetas[j - 1])
    o = P.mask_off[s]
    out[o] ^= gmul(gsq(thetas[0]) ^ thetas[0], suf[1])          # m_1
    for j in range(2, lv.mu + 1):
        out[o + 2 * j - 3] ^= gmul(thetas[j - 1], suf[j])       # m_{j,1}
        out[o + 2 * j - 2] ^= gmul(gsq(thetas[j - 1]), suf[j])  # m_{j,2}
    out[o + 2 * lv.mu - 1] ^= 1                                 # tail
    return out


# ----------------------------------------------------------------------------------------------
# Prover
# ----------------------------------------------------------------------------------------------
def prove(P, circ, zbits, chan, coins=None, salt_rng=None, merkle=True, dead=(), check=True):
    """Honest prover.  `dead` (negative controls only): names of masks that are committed but not used."""
    coins = coins or Coins()
    salt_rng = salt_rng or random.SystemRandom()
    KS, VH, CB, NB, L, L2, JB = P.KS, P.VH, P.CB, P.NB, P.L, P.L2, P.JB
    nS = 1 << KS
    l0 = P.levels[0]
    proof = {}
    zi, ai, bi = block_ints(P, circ, zbits)
    wkey = (circ.key, tuple(tuple(x) for x in zi))

    # ---- step 1: coins, level-0 message, commitment
    g = coins.take("g", nS)
    zcm = coins.take("zc_mask", 3 * L)
    rho1, rho2 = coins.take("rho12", 2)
    lcm = coins.take("lc_mask", 2 * L2)
    pads0 = [coins.take("pad0", l0.m) for _ in range(l0.kappa)]
    cvals = g + zcm + [rho1, rho2, gmul(rho1, rho2)] + lcm
    M0 = [[0] * l0.m for _ in range(l0.K)]
    for k in range(3):
        for i in range(P.nblk):
            for c in range(1 << CB):
                row, lane = cell_pos(P, c, i, k)
                M0[row][lane] = (zi[k][i] >> (128 * c)) & M128
    for j in range(l0.kappa):
        M0[l0.P + j] = list(pads0[j])
    for t, v in enumerate(cvals):
        row, lane = coin_pos(P, t)
        M0[row][lane] = v
    O = [Oracle(M0, l0.n, l0.off, salt_rng, merkle)]
    proof["root0"] = O[0].root
    chan.absorb("root0", O[0].root)

    # ---- step 2: zero-check point
    r = zc_point(P, [chan.field() for _ in range(L - P.NPIN)])

    # ---- step 3: skip round
    nyp = 1 << L
    per_blk = JB >> KS
    smask = (1 << nS) - 1

    def chunk(ints, yp):
        k = yp >> (L - 2)
        i = (yp >> (VH + CB)) & (P.nblk - 1)
        return (ints[k][i] >> (nS * (yp & (per_blk - 1)))) & smask

    am = _memo(("am", wkey), lambda: [chunk(ai, yp) for yp in range(nyp)])
    bm = _memo(("bm", wkey), lambda: [chunk(bi, yp) for yp in range(nyp)])
    zm = _memo(("zm", wkey), lambda: [chunk(zi, yp) for yp in range(nyp)])

    def ext_tab(lam_):
        lag = lagrange_all(P.S_nodes, lam_)
        t = [0] * (1 << nS)
        for msk in range(1, 1 << nS):
            low = msk & -msk
            t[msk] = t[msk ^ low] ^ lag[low.bit_length() - 1]
        return t

    def comb_on_lambda():
        eqr = eqtab(r)
        out = []
        for lam_ in P.L_nodes:
            t = ext_tab(lam_)
            acc = 0
            for yp in range(nyp):
                e = eqr[yp]
                if e:
                    acc ^= gmul(e, gmul(t[am[yp]], t[bm[yp]]) ^ t[zm[yp]])
            out.append(acc)
        return out

    comb_l = _memo(("skip", wkey, tuple(r)), comb_on_lambda)
    skip = []
    for idx, lam_ in enumerate(P.L_nodes):
        gv, p = 0, 1
        for t in range(nS):
            if "skip" not in dead:
                gv ^= gmul(g[t], p)
            p = gmul(p, lam_)
        skip.append(comb_l[idx] ^ gmul(vanish_S(P, lam_), gv))
    proof["skip"] = skip
    chan.cells("skip", skip)
    z = chan.field()
    run_zc = skip_eval(P, skip, z)

    # ---- step 4: L masked cubic rounds
    def start_tables():
        t = ext_tab(z)
        return (eqtab(r), [t[x] for x in am], [t[x] for x in bm])

    key = ("zc", wkey, tuple(r), z)
    tabs = _memo(key + ("t",), start_tables)
    VC = _memo(key + ("vc",), lambda: dot(eqtab(r), [ext_tab(z)[x] for x in zm]))

    def zs(j, e):       # coefficient m_{j,e} of the zero-check mask, 1-based j, e in 1..3
        if "zc" in dead:
            return 0
        if j == 1:
            return {1: zcm[0] ^ zcm[1], 2: zcm[0], 3: zcm[1]}[e]
        return zcm[2 + 3 * (j - 2) + (e - 1)]

    zc_tail = 0 if "zc" in dead else zcm[3 * L - 1]
    rho, zc_msgs = [], []
    for j in range(1, L + 1):
        def coeffs(tabs=tabs):
            et, at, bt = tabs
            c0 = c1 = c2 = c3 = 0
            for t in range(len(et) // 2):
                e0, a0, b0 = et[2 * t], at[2 * t], bt[2 * t]
                de, da, db = e0 ^ et[2 * t + 1], a0 ^ at[2 * t + 1], b0 ^ bt[2 * t + 1]
                ab0 = gmul(a0, b0)
                cross = gmul(da, b0) ^ gmul(a0, db)
                dd = gmul(da, db)
                c0 ^= gmul(e0, ab0)
                c1 ^= gmul(de, ab0) ^ gmul(e0, cross)
                c2 ^= gmul(e0, dd) ^ gmul(de, cross)
                c3 ^= gmul(de, dd)
            return (c0, c1, c2, c3)
        p0, p1, p2, p3 = _memo(key + ("c", tuple(rho)), coeffs)
        nxt = (zs(j + 1, 1) ^ zs(j + 1, 2) ^ zs(j + 1, 3)) if j < L else zc_tail
        msg = (p0 ^ nxt, p2 ^ zs(j, 2), p3 ^ zs(j, 3))
        zc_msgs.append(msg)
        chan.cells("zc", msg)
        rj = chan.field()
        c1 = run_zc ^ msg[1] ^ msg[2]
        run_zc = msg[0] ^ gmul(rj, c1 ^ gmul(rj, msg[1] ^ gmul(rj, msg[2])))
        rho.append(rj)

        def fold(tabs=tabs, rj=rj):
            return tuple([tb[2 * t] ^ gmul(rj, tb[2 * t] ^ tb[2 * t + 1]) for t in range(len(tb) // 2)] for tb in tabs)
        tabs = _memo(key + ("f", tuple(rho)), fold)
    proof["zc"] = zc_msgs
    a_val, b_val = tabs[1][0], tabs[2][0]

    # ---- step 5: product gadget
    lam_ = chan.field()
    T = rho1 ^ gmul(lam_, a_val)
    U = rho2 ^ gmul(lam_, b_val)
    proof["TU"] = (T, U)
    chan.cells("TU", (T, U))

    # ---- step 6: lincheck
    alpha = chan.field()
    beta = chan.field()
    comb = comb_table(P, circ, z, rho, alpha, beta)
    rho_blk = rho[VH + CB:VH + CB + NB]

    def zfold():
        eb = eqtab(rho_blk)
        tab = [[0] * 128 for _ in range(4 << CB)]
        for k in range(3):
            for i in range(P.nblk):
                for c in range(1 << CB):
                    cell = (zi[k][i] >> (128 * c)) & M128
                    row = tab[c + (k << CB)]
                    v = 0
                    while cell:
                        if cell & 1:
                            row[v] ^= eb[i]
                        cell >>= 1
                        v += 1
        return tab

    zv = _memo(("zfold", wkey, tuple(rho_blk)), zfold)

    def ls(j, e):       # lincheck mask coefficient: s_1 = m_1 (Y^2 + Y); s_j = m_{j,1} Y + m_{j,2} Y^2
        if "lc" in dead:
            return 0
        if j == 1:
            return lcm[0]
        return lcm[1 + 2 * (j - 2) + (e - 1)]

    lc_tail = 0 if "lc" in dead else lcm[2 * L2 - 1]
    run_lc = beta
    rL, lc_msgs = [], []
    for j in range(1, L2 + 1):
        c0 = c2 = 0
        for t in range(len(comb) // 2):
            c0 ^= dot(comb[2 * t], zv[2 * t])
            c2 ^= dot([x ^ y for x, y in zip(comb[2 * t], comb[2 * t + 1])], [x ^ y for x, y in zip(zv[2 * t], zv[2 * t + 1])])
        nxt = (ls(j + 1, 1) ^ ls(j + 1, 2)) if j < L2 else lc_tail
        msg = (c0 ^ nxt, c2 ^ (ls(1, 1) if j == 1 else ls(j, 2)))
        lc_msgs.append(msg)
        chan.cells("lc", msg)
        rj = chan.field()
        c1 = run_lc ^ msg[1]
        run_lc = msg[0] ^ gmul(rj, c1 ^ gmul(rj, msg[1]))
        rL.append(rj)
        comb, zv = fold_low(comb, rj), fold_low(zv, rj)
    proof["lc"] = lc_msgs
    sAB = tuple(zv[0])

    # ---- step 7: batching, link chain, W2
    eta = chan.field()
    lam2 = gsq(lam_)
    Prho = 1
    for x in rho:
        Prho = gmul(Prho, x)
    cC, cAB = gmul(lam2, Prho), gmul(eta, lam_)
    lagz = lagrange_all(P.S_nodes, z)
    evh = eqtab(r[:VH])
    wC = tuple(gmul(lagz[v & (nS - 1)], evh[v >> KS]) for v in range(128))
    wAB = tuple(comb[0])
    xC = list(r[VH:VH + CB]) + list(r[VH + CB:VH + CB + NB]) + list(r[L - 2:L])

    def shat_c():
        e = eqtab(xC)
        out = [0] * 128
        for k in range(3):
            for i in range(P.nblk):
                for c in range(1 << CB):
                    cell = (zi[k][i] >> (128 * c)) & M128
                    w = e[c + (i << CB) + (k << (CB + NB))]
                    v = 0
                    while cell:
                        if cell & 1:
                            out[v] ^= w
                        cell >>= 1
                        v += 1
        return tuple(out)

    sC = _memo(("shatC", wkey, tuple(xC)), shat_c)
    omC, omAB, tsC, tsAB = link_omega(wC), link_omega(wAB), link_tsum(sC), link_tsum(sAB)
    D = [gmul(gmul(finv(cC, k), omC[k]), tsC[k]) ^ gmul(gmul(finv(cAB, k), omAB[k]), tsAB[k]) for k in range(128)]
    h = [0] * 129
    q = [0] * 129
    for k in range(127, 0, -1):
        h[k] = q[k + 1] ^ D[k]
        q[k] = gsq(h[k])
    if check:
        assert dot(wC, sC) == VC, "V^C statistic mismatch"
        assert q[1] ^ D[0] == gmul(cC, VC) ^ gmul(cAB, dot(wAB, sAB)), "link chain identity"
    rho_sq = coins.take("rho_sq", 1)[0]
    fmask = [coins.take("fold_mask%d" % s, 2 * lv.mu) for s, lv in enumerate(P.levels)]
    p2 = coins.take("pad2", P.kappa2)
    f2 = p2 + [rho_sq, gsq(rho_sq)] + q[1:128] + [x for ms in fmask for x in ms]
    assert len(f2) == P.K2
    W2 = Oracle([[x] for x in f2], P.n2, P.off2, salt_rng, merkle)
    proof["rootW2"] = W2.root
    chan.absorb("rootW2", W2.root)

    # ---- step 8: squaring bridge
    mu_ = chan.field()
    zsq, p = rho_sq, 1
    for k in range(1, 128):
        p = gmul(p, mu_)
        zsq ^= gmul(p, h[k])
    proof["zsq"] = zsq
    chan.cells("zsq", [zsq])
    etap = chan.field()

    # ---- step 9: the hidden linear claim
    pub = dict(r=r, z=z, rho=rho, lam=lam_, T=T, U=U, alpha=alpha, beta=beta, rL=rL, eta=eta, mu=mu_, zsq=zsq,
               etap=etap, run_zc=run_zc, run_lc=run_lc)
    k0, sigma2, mu, _ = hlc(P, circ, pub)
    if check and not dead:
        lhs = 0
        for rowF, rowk in zip(M0, k0):
            lhs ^= dot(rowF, rowk)
        assert lhs ^ dot(f2, sigma2) == mu, "hidden linear claim does not hold"

    # ---- steps 10-12: levels
    F, kern = M0, k0
    proof["folds"], proof["roots"], proof["pow"] = [], [], []
    queries = []
    for s, lv in enumerate(P.levels):
        ms = fmask[s] if "fold" not in dead else [0] * (2 * lv.mu)
        thetas, msgs = [], []
        for j in range(1, lv.mu + 1):
            half = len(F[0]) // 2
            c0 = c2 = 0
            for rowF, rowk in zip(F, kern):
                for a in range(half):
                    c0 ^= gmul(rowF[a], rowk[a])
                    c2 ^= gmul(rowF[a] ^ rowF[a + half], rowk[a] ^ rowk[a + half])
            if j < lv.mu:
                nxt = ms[2 * (j + 1) - 3] ^ ms[2 * (j + 1) - 2]      # s_{j+1}(1)
            else:
                nxt = ms[2 * lv.mu - 1]                              # tail
            msg = (c0 ^ nxt, c2 ^ (ms[0] if j == 1 else ms[2 * j - 2]))
            msgs.append(msg)
            chan.cells("fold", msg)
            th = chan.field()
            thetas.append(th)
            F, kern = fold_cols(F, th), fold_cols(kern, th)
        proof["folds"].append(msgs)
        sigma2 = sigma2_update(P, s, sigma2, thetas)
        v = [row[0] for row in F]
        kp = [row[0] for row in kern]
        if s < P.S - 1:
            nl = P.levels[s + 1]
            pads = [coins.take("pad%d" % (s + 1), nl.m) for _ in range(nl.kappa)]
            F = reshape(P, s + 1, v, pads)
            O.append(Oracle(F, nl.n, nl.off, salt_rng, merkle))
            proof["roots"].append(O[-1].root)
            chan.absorb("root", O[-1].root)
            proof["pow"].append(chan.grind(P.pow_bits))
            Q = [chan.index(lv.n) for _ in range(lv.t)]
            zeta = [chan.field() for _ in range(lv.t)]
            queries.append(Q)
            kv = list(kp)
            for qq, ze in zip(Q, zeta):
                b = bas_vec(lv.off + qq, lv.K)
                for i in range(lv.K):
                    kv[i] ^= gmul(ze, b[i])
            kern = reshape(P, s + 1, kv, None)
    # ---- step 13: blinded terminal
    last = P.levels[-1]
    ga = coins.take("g_a", P.NS)
    g2 = coins.take("g2", P.K2)
    Ga = Oracle([[x] for x in ga], last.n, last.off, salt_rng, merkle)
    G2 = Oracle([[x] for x in g2], P.n2, P.off2, salt_rng, merkle)
    mup = dot(ga, kp) ^ dot(g2, sigma2)
    proof["rootGa"], proof["rootG2"], proof["mup"] = Ga.root, G2.root, mup
    chan.absorb("rootGa", Ga.root)
    chan.absorb("rootG2", G2.root)
    chan.cells("mup", [mup])
    gamma = chan.field()
    ua = [x ^ gmul(gamma, y) for x, y in zip(ga, v)]
    u2 = [x ^ gmul(gamma, y) for x, y in zip(g2, f2)]
    proof["ua"], proof["u2"] = ua, u2
    chan.cells("ua", ua)
    chan.cells("u2", u2)
    proof["pow"].append(chan.grind(P.pow_bits))
    Q = [chan.index(last.n) for _ in range(last.t)]
    S2 = [chan.index(P.n2) for _ in range(P.t2)]
    queries.append(Q)
    proof["open"] = dict(
        O=[{qq: O[s].open(qq) for qq in sorted(set(queries[s]))} for s in range(P.S)],
        Ga={qq: Ga.open(qq) for qq in sorted(set(Q))},
        W2={x: W2.open(x) for x in sorted(set(S2))},
        G2={x: G2.open(x) for x in sorted(set(S2))})
    return proof


_MEMO = {}
MEMO_ON = False


def _memo(key, fn):
    """Cache of witness- and challenge-determined ("kernel") quantities.  Keys contain every input, so a hit
    returns exactly what `fn` would compute.  Used only to make repeated runs with fixed challenges fast."""
    if not MEMO_ON:
        return fn()
    if key not in _MEMO:
        _MEMO[key] = fn()
    return _MEMO[key]


# ----------------------------------------------------------------------------------------------
# Verifier
# ----------------------------------------------------------------------------------------------
class Reject(Exception):
    pass


def _cell(x):
    if not isinstance(x, int) or x < 0 or x > M128:
        raise Reject("malformed field element")
    return x


def verify(P, circ, proof, chan, merkle=True, collect=None):
    """Returns (True, "") or (False, reason).  `collect` (a dict, used by the simulator and by the tests)
    receives the values the decision compares against."""
    try:
        _verify(P, circ, proof, chan, merkle, collect)
        return True, ""
    except Reject as e:
        return False, str(e)
    except (KeyError, IndexError, TypeError, ValueError, AttributeError) as e:
        return False, "malformed proof: %r" % (e,)


def _verify(P, circ, proof, chan, merkle, collect):
    KS, VH, CB, NB, L, L2 = P.KS, P.VH, P.CB, P.NB, P.L, P.L2
    nS = 1 << KS
    # ---- shape checks
    if len(proof["skip"]) != nS or len(proof["zc"]) != L or len(proof["lc"]) != L2:
        raise Reject("shape")
    if len(proof["folds"]) != P.S or len(proof["roots"]) != P.S - 1 or len(proof["pow"]) != P.S:
        raise Reject("shape")
    if len(proof["ua"]) != P.NS or len(proof["u2"]) != P.K2:
        raise Reject("shape")
    for s, lv in enumerate(P.levels):
        if len(proof["folds"][s]) != lv.mu or any(len(m) != 2 for m in proof["folds"][s]):
            raise Reject("shape")
    if any(len(m) != 3 for m in proof["zc"]) or any(len(m) != 2 for m in proof["lc"]) or len(proof["TU"]) != 2:
        raise Reject("shape")
    # ---- steps 1-4
    chan.absorb("root0", proof["root0"])
    r = zc_point(P, [chan.field() for _ in range(L - P.NPIN)])
    skip = [_cell(x) for x in proof["skip"]]
    chan.cells("skip", skip)
    z = chan.field()
    run_zc = skip_eval(P, skip, z)
    rho = []
    for msg in proof["zc"]:
        c0, c2, c3 = (_cell(x) for x in msg)
        chan.cells("zc", (c0, c2, c3))
        rj = chan.field()
        c1 = run_zc ^ c2 ^ c3
        run_zc = c0 ^ gmul(rj, c1 ^ gmul(rj, c2 ^ gmul(rj, c3)))
        rho.append(rj)
    # ---- steps 5-6
    lam_ = chan.field()
    T, U = (_cell(x) for x in proof["TU"])
    chan.cells("TU", (T, U))
    alpha = chan.field()
    beta = chan.field()
    run_lc = beta
    rL = []
    for msg in proof["lc"]:
        c0, c2 = (_cell(x) for x in msg)
        chan.cells("lc", (c0, c2))
        rj = chan.field()
        c1 = run_lc ^ c2
        run_lc = c0 ^ gmul(rj, c1 ^ gmul(rj, c2))
        rL.append(rj)
    # ---- steps 7-9
    eta = chan.field()
    chan.absorb("rootW2", proof["rootW2"])
    mu_ = chan.field()
    zsq = _cell(proof["zsq"])
    chan.cells("zsq", [zsq])
    etap = chan.field()
    pub = dict(r=r, z=z, rho=rho, lam=lam_, T=T, U=U, alpha=alpha, beta=beta, rL=rL, eta=eta, mu=mu_, zsq=zsq,
               etap=etap, run_zc=run_zc, run_lc=run_lc)
    kern, sigma2, run, _ = hlc(P, circ, pub)
    # ---- steps 10-12
    roots = [proof["root0"]] + list(proof["roots"])
    opened = proof["open"]
    zq_last = None
    for s, lv in enumerate(P.levels):
        thetas = []
        for msg in proof["folds"][s]:
            c0, c2 = (_cell(x) for x in msg)
            chan.cells("fold", (c0, c2))
            th = chan.field()
            c1 = run ^ c2
            run = c0 ^ gmul(th, c1 ^ gmul(th, c2))
            thetas.append(th)
            kern = fold_cols(kern, th)
        sigma2 = sigma2_update(P, s, sigma2, thetas)
        kp = [row[0] for row in kern]
        w = eqw(thetas)
        if s < P.S - 1:
            chan.absorb("root", proof["roots"][s])
            if not chan.check_grind(proof["pow"][s], P.pow_bits):
                raise Reject("proof of work, level %d" % s)
            Q = [chan.index(lv.n) for _ in range(lv.t)]
            zeta = [chan.field() for _ in range(lv.t)]
        else:
            Ga_root, G2_root = proof["rootGa"], proof["rootG2"]
            mup = _cell(proof["mup"])
            chan.absorb("rootGa", Ga_root)
            chan.absorb("rootG2", G2_root)
            chan.cells("mup", [mup])
            gamma = chan.field()
            ua = [_cell(x) for x in proof["ua"]]
            u2 = [_cell(x) for x in proof["u2"]]
            chan.cells("ua", ua)
            chan.cells("u2", u2)
            if not chan.check_grind(proof["pow"][s], P.pow_bits):
                raise Reject("proof of work, terminal")
            Q = [chan.index(lv.n) for _ in range(lv.t)]
            S2 = [chan.index(P.n2) for _ in range(P.t2)]
        # openings of O_s at Q_s
        if set(opened["O"][s].keys()) != set(Q):
            raise Reject("opened positions of O_%d" % s)
        zq = {}
        for qq in set(Q):
            op = opened["O"][s][qq]
            if merkle and not check_open(roots[s], lv.n, qq, op, lv.m):
                raise Reject("Merkle opening of O_%d" % s)
            zq[qq] = dot([_cell(x) for x in op[0]], w)
        if s < P.S - 1:
            kv = list(kp)
            for qq, ze in zip(Q, zeta):
                run ^= gmul(ze, zq[qq])
                b = bas_vec(lv.off + qq, lv.K)
                for i in range(lv.K):
                    kv[i] ^= gmul(ze, b[i])
            kern = reshape(P, s + 1, kv, None)
        else:
            zq_last = zq
    # ---- step 13: decision
    last = P.levels[-1]
    exp = dict(mup=dot(ua, kp) ^ dot(u2, sigma2) ^ gmul(gamma, run), Ga={}, G2={})
    if set(opened["Ga"].keys()) != set(Q) or set(opened["W2"].keys()) != set(S2) or set(opened["G2"].keys()) != set(S2):
        raise Reject("opened positions (terminal)")
    for qq in set(Q):
        exp["Ga"][qq] = dot(ua, bas_vec(last.off + qq, P.NS)) ^ gmul(gamma, zq_last[qq])
    for x in set(S2):
        w2 = _cell(opened["W2"][x][0][0])
        exp["G2"][x] = dot(u2, bas_vec(P.off2 + x, P.K2)) ^ gmul(gamma, w2)
    if collect is not None:
        collect.update(exp)
        collect["Q"] = sorted(set(Q))
        collect["S2"] = sorted(set(S2))
    if merkle:
        for qq in set(Q):
            if not check_open(Ga_root, last.n, qq, opened["Ga"][qq], 1):
                raise Reject("Merkle opening of G_a")
        for x in set(S2):
            if not check_open(proof["rootW2"], P.n2, x, opened["W2"][x], 1):
                raise Reject("Merkle opening of W2")
            if not check_open(G2_root, P.n2, x, opened["G2"][x], 1):
                raise Reject("Merkle opening of G2")
    if exp["mup"] != mup:
        raise Reject("final linear check")
    for qq in set(Q):
        if _cell(opened["Ga"][qq][0][0]) != exp["Ga"][qq]:
            raise Reject("terminal consistency of u_a")
    for x in set(S2):
        if _cell(opened["G2"][x][0][0]) != exp["G2"][x]:
            raise Reject("terminal consistency of u2")


# ----------------------------------------------------------------------------------------------
# Views and the simulator (honest verifier, fixed challenges)
# ----------------------------------------------------------------------------------------------
def core_vector(P, proof):
    """Y of PROTOCOL_Q section 6: the read cells that are claimed to be jointly uniform.  Returns (names, values)."""
    names, vals = [], []

    def add(name, xs):
        for j, x in enumerate(xs):
            names.append((name, j))
            vals.append(x)
    add("skip", proof["skip"])
    add("zc", [x for m in proof["zc"] for x in m])
    add("TU", proof["TU"])
    add("lc", [x for m in proof["lc"] for x in m])
    add("zsq", [proof["zsq"]])
    for s in range(P.S):
        for qq in sorted(proof["open"]["O"][s]):
            add("O%d[%d]" % (s, qq), proof["open"]["O"][s][qq][0])
        add("fold%d" % s, [x for m in proof["folds"][s] for x in m])
    for x in sorted(proof["open"]["W2"]):
        add("W2[%d]" % x, proof["open"]["W2"][x][0])
    add("ua", proof["ua"])
    add("u2", proof["u2"])
    return names, vals


def simulate(P, circ, challenges, rng):
    """Witness-free simulator for fixed verifier randomness: samples Y uniformly and derives the other read
    cells (G_a at Q, G2 at S2, mu') with the verifier's own computation.  Needs the query sets, so it first
    replays the challenge list to find them."""
    u = lambda: rng.getrandbits(128)
    proof = dict(root0=b"", rootW2=b"", rootGa=b"", rootG2=b"", roots=[b""] * (P.S - 1), pow=[b"\0" * 8] * P.S,
                 skip=[u() for _ in range(1 << P.KS)], zc=[(u(), u(), u()) for _ in range(P.L)], TU=(u(), u()),
                 lc=[(u(), u()) for _ in range(P.L2)], zsq=u(),
                 folds=[[(u(), u()) for _ in range(lv.mu)] for lv in P.levels], mup=0,
                 ua=[u() for _ in range(P.NS)], u2=[u() for _ in range(P.K2)])
    # query sets (public functions of the verifier randomness)
    ch = Fixed(challenges)
    for _ in range(P.L - P.NPIN + 1 + P.L + 1 + 2 + P.L2 + 1 + 1 + 1):
        ch.field()
    Qs = []
    for s, lv in enumerate(P.levels):
        for _ in range(lv.mu):
            ch.field()
        if s < P.S - 1:
            Qs.append([ch.index(lv.n) for _ in range(lv.t)])
            for _ in range(lv.t):
                ch.field()
        else:
            ch.field()
            Qs.append([ch.index(lv.n) for _ in range(lv.t)])
            S2 = [ch.index(P.n2) for _ in range(P.t2)]
    proof["open"] = dict(
        O=[{qq: ([u() for _ in range(P.levels[s].m)], b"", []) for qq in set(Qs[s])} for s in range(P.S)],
        W2={x: ([u()], b"", []) for x in set(S2)},
        Ga={qq: ([0], b"", []) for qq in set(Qs[-1])},
        G2={x: ([0], b"", []) for x in set(S2)})
    col = {}
    verify(P, circ, proof, Fixed(challenges), merkle=False, collect=col)
    proof["mup"] = col["mup"]
    for qq in col["Ga"]:
        proof["open"]["Ga"][qq] = ([col["Ga"][qq]], b"", [])
    for x in col["G2"]:
        proof["open"]["G2"][x] = ([col["G2"][x]], b"", [])
    return proof
