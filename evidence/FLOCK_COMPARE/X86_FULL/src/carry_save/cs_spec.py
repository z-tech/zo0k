#!/usr/bin/env python3
"""Round 5 T1 (carry-save BLAKE3 circuit), Gate A: scalar specification and adversarial equivalence checks.

UNPROVED PROTOTYPE. Pure Python, no dependencies. Run:  python3 -I -B cs_spec.py [--quick]

Specification (word width n; BLAKE3 has n = 32). Bits are LSB first.

Merged three-operand addition u = x + y + m (mod 2^n), x, y, m words of GF(2)-linear forms in the committed vector z:
  S_i = x_i + y_i + m_i                                   (linear, i < n)
  W_i = (x_i + m_i)(y_i + m_i) + m_i  = maj(x_i, y_i, m_i) (VIRTUAL, never committed; i < n-1, W_{n-1} is shifted out)
  committed: u_1 .. u_{n-1};  derived: u_0 = S_0
  true carries of S + (W << 1):  c_0 = c_1 = 0,  c_{i+1} = maj(S_i, W_{i-1}, c_i),  u_i = S_i + W_{i-1} + c_i  (i >= 1)
  hence c_i = u_i + S_i + W_{i-1} (i >= 1), linear in (z, W).
  rows (n-1 of them, each "owned" by one committed bit, C = identity on the owner + linear extra):
    boundary (owner u_1):           A = 0,               B = 0,          C = u_1 + S_1 + W_0             (forces c_1 = 0)
    carry i = 1..n-2 (owner u_{i+1}): A = u_i + W_{i-1},  B = u_i + S_i,   C = u_{i+1} + u_i + S_{i+1} + S_i + W_i + W_{i-1}
      ((S_i + c_i)(W_{i-1} + c_i) = c_{i+1} + c_i, i.e. maj, with c substituted)
  W rows (W layer, one per virtual bit): Aw = x_i + m_i, Bw = y_i + m_i, Mw = m_i;  W := (Aw z) o (Bw z) + Mw z.
  PURE-PRODUCT form (Gate B choice): virtual W'_i := W_i + m_i = (x_i + m_i)(y_i + m_i), Mw = 0; substitute W = W' + m
  (exact linear substitution, no Boolean identity used): A gets + m_{i-1}, C gets + m_i + m_{i-1}, boundary C gets + m_0.
Two-operand addition (c + d) is unchanged from the incumbent: committed q_0..q_{n-2}, cin_i = q_0 + .. + q_{i-1},
  row of q_i: A = x_i + cin_i, B = y_i + cin_i, C = q_i;  sum_i = x_i + y_i + cin_i.
Identity rows (inputs): A = {r}, B = {C0}, C = {r};  const: A = B = C = {C0};  padding: A = B = 0, C = {r}.

G function order (BLAKE3):  a = a + b + mx (merged);  d = (d ^ a) >>> R0;  c = c + d;  b = (b ^ c) >>> R1;
                            a = a + b + my (merged);  d = (d ^ a) >>> R2;  c = c + d;  b = (b ^ c) >>> R3.
Per G: 4 x (n-1) committed bits (124 for n = 32), 2 x (n-1) virtual W bits (62), main rows 124, W rows 62.

Local column map of one compression (z): 0 = C0, inputs 1 .. 28n (cv 8n, m 16n, t_lo, t_hi, block_len, flags n each),
  committed base CB = 1 + 28n, col(g, k, idx) = CB + 4(n-1) g + (n-1) k + idx, idx = i-1 for u_i (k = 0, 2), idx = i for q_i (k = 1, 3).
W column map: wcol(g, kk, i) = 2(n-1) g + (n-1) kk + i, kk = 0 for k = 0 and kk = 1 for k = 2.

Checks (each prints PASS/FAIL; the script exits non-zero on any FAIL):
  A1 exhaustive word-level adder, widths 1..6: with W bound, a committed u satisfies the rows  <=>  u = x+y+m mod 2^n;
     with W free (no W layer) wrong sums ARE accepted (the W layer is load-bearing); mutated systems (no boundary row,
     wrong shift, missing W term in C, W without +m, u_0 not derived) each reject an honest witness or accept a wrong sum.
  A2 32-bit adder: all triples of carry-chain edge values plus random triples; unique triangular solution = true sum;
     every single committed-bit flip and every single W flip is caught; the "fake adder" (u' = S + 2W', W' != maj)
     satisfies every MAIN row and is caught only by the W layer.
  A3b the pure-product form: same checks, W' = (x+m)(y+m) equals the reference, Mw = 0.
  A3 full compression circuit (n = 32): known answer BLAKE3(""), random compressions: all main rows hold with W from
     the W layer, outputs equal the independent reference, witness written from the documented slot formula equals
     the circuit-driven witness, single-bit flips caught; counts (7,840 committed, 3,472 virtual, rows, nnz).
  A4 two-layer protocol over GF(2^128) (plain sumchecks; no masks, no AG/univariate skip, no PCS: the committed z is
     evaluated directly) on a reduced-width (n = 8) multi-block instance and once at n = 32: honest run passes; bad
     sums, fake W, wrong shift, boundary violation, unused-W junk, input flip, W-claim/split/layer-claim lies, c-claim lie
     are each rejected by a named check.
"""
import hashlib, random, struct, sys, time

# ---------------------------------------------------------------------------------------------------------------------
# GF(2^128), GHASH modulus x^128 + x^7 + x^2 + x + 1, bit i = coefficient of x^i
# ---------------------------------------------------------------------------------------------------------------------
M128 = (1 << 128) - 1


def gmul(a, b):
    if a.bit_length() < b.bit_length(): a, b = b, a
    if b <= 1: return a if b else 0
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
    for _ in range(2):
        hi = r >> 128
        if not hi: break
        r = (r & M128) ^ hi ^ (hi << 1) ^ (hi << 2) ^ (hi << 7)
    return r


def mulx(v):
    v <<= 1
    if v >> 128: v = (v & M128) ^ 0x87
    return v


def ginv(a):
    assert a
    r, e = 1, (1 << 128) - 2
    while e:
        if e & 1: r = gmul(r, a)
        a = gmul(a, a); e >>= 1
    return r


NODES = [0, 1, 2, 3]  # 0, 1, x, x+1


def lag_at(c, deg):
    nodes = NODES[:deg + 1]
    out = []
    for i, ni in enumerate(nodes):
        num, den = 1, 1
        for j, nj in enumerate(nodes):
            if j != i: num = gmul(num, c ^ nj); den = gmul(den, ni ^ nj)
        out.append(gmul(num, ginv(den)))
    return out


def eqtab(pt):
    t = [1]
    for p in pt:
        t = [gmul(e, 1 ^ p) for e in t] + [gmul(e, p) for e in t]
    return t


def mle(tab, pt):
    v = list(tab)
    for p in pt:
        h = len(v) // 2
        v = [v[2 * i] ^ gmul(p, v[2 * i] ^ v[2 * i + 1]) for i in range(h)]
    assert len(v) == 1
    return v[0]


class Tr:
    """Fiat-Shamir transcript (SHA-256 chain); prover and verifier replay it identically"""
    def __init__(self, label):
        self.h = hashlib.sha256(label.encode()).digest()

    def obs(self, *vals):
        for v in vals: self.h = hashlib.sha256(self.h + v.to_bytes(16, "little")).digest()

    def ch(self):
        self.h = hashlib.sha256(self.h + b"c").digest()
        return int.from_bytes(self.h[:16], "little")

    def chs(self, n): return [self.ch() for _ in range(n)]


def sc_round_vals(tabs, f, deg):
    """values at NODES[0..deg] of sum over pairs of f(table values at t)"""
    n = len(tabs[0]) // 2
    acc = [0] * (deg + 1)
    for i in range(n):
        lo = [t[2 * i] for t in tabs]; d = [t[2 * i] ^ t[2 * i + 1] for t in tabs]
        hi = [l ^ e for l, e in zip(lo, d)]
        dx = [mulx(e) for e in d]
        pts = [lo, hi, [l ^ e for l, e in zip(lo, dx)], [l ^ e ^ e2 for l, e, e2 in zip(lo, d, dx)]]
        for t in range(deg + 1): acc[t] ^= f(pts[t])
    return acc


def sc_fold(tabs, c):
    return [[t[2 * i] ^ gmul(c, t[2 * i] ^ t[2 * i + 1]) for i in range(len(t) // 2)] for t in tabs]


def sumcheck(tabs, f, deg, claim, tr, lie=None):
    """prover + verifier of sum_x f(tabs(x)) = claim. Returns (ok, point, final_claim, final table values)."""
    nv = len(tabs[0]).bit_length() - 1
    pt = []
    run = claim
    ok = True
    for j in range(nv):
        g = sc_round_vals(tabs, f, deg)
        if lie is not None and j == 0: g[0] ^= lie
        tr.obs(*g)
        if g[0] ^ g[1] != run: ok = False
        c = tr.ch()
        run = 0
        for gv, lw in zip(g, lag_at(c, deg)): run ^= gmul(gv, lw)
        pt.append(c)
        tabs = sc_fold(tabs, c)
    return ok, pt, run, [t[0] for t in tabs]


# ---------------------------------------------------------------------------------------------------------------------
# word-level helpers
# ---------------------------------------------------------------------------------------------------------------------
def maj(a, b, c): return (a & b) | (a & c) | (b & c)


def bit(v, i): return (v >> i) & 1


def par(x): return x.bit_count() & 1


# ---------------------------------------------------------------------------------------------------------------------
# A1: exhaustive word-level adder at small widths, and mutated systems
# ---------------------------------------------------------------------------------------------------------------------
def merged_rows_ok(n, x, y, m, u, W, variant=None):
    """the merged-addition rows on concrete bits; u has bits 1..n-1 committed (bit 0 is IGNORED and derived),
    W bits 0..n-2 given. Returns True iff every row holds."""
    S = [bit(x, i) ^ bit(y, i) ^ bit(m, i) for i in range(n)]
    ub = [S[0]] + [bit(u, i) for i in range(1, n)]
    if variant == "u0_x": ub[0] = bit(x, 0)
    Wb = [bit(W, i) for i in range(n - 1)] + [0]
    Wm1 = lambda i: Wb[i - 1] if i >= 1 else 0
    if n >= 2 and variant != "no_boundary":
        if ub[1] ^ S[1] ^ Wb[0]: return False
    for i in range(1, n - 1):
        wa = Wb[i] if variant == "wrong_shift" else Wm1(i)
        A = ub[i] ^ wa
        B = ub[i] ^ S[i]
        C = ub[i + 1] ^ ub[i] ^ S[i + 1] ^ S[i] ^ Wb[i] ^ (0 if variant == "c_no_wprev" else Wm1(i))
        if (A & B) != C: return False
    return True


def w_layer(n, x, y, m, variant=None):
    W = 0
    for i in range(n - 1):
        xm, ym, mm = bit(x, i) ^ bit(m, i), bit(y, i) ^ bit(m, i), bit(m, i)
        w = (xm & ym) if variant == "w_no_m" else (xm & ym) ^ mm
        W |= w << i
    return W


def word_value(n, x, y, m, u, variant=None):
    """the sum word the circuit hands on: committed bits 1..n-1 and the DERIVED bit 0 (S_0; the u0_x mutation uses x_0)"""
    S0 = bit(x, 0) ^ bit(y, 0) ^ bit(m, 0)
    if variant == "u0_x": S0 = bit(x, 0)
    return (u & ~1 & ((1 << n) - 1)) | S0


def check_A1():
    ok = True
    t0 = time.time()
    for n in range(1, 7):
        M = (1 << n) - 1
        bad = 0; uniq_bad = 0; total = 0
        for x in range(1 << n):
            for y in range(1 << n):
                for m in range(1 << n):
                    W = w_layer(n, x, y, m)
                    assert W == maj(x, y, m) & ((1 << (n - 1)) - 1 if n > 1 else 0)
                    true = (x + y + m) & M
                    acc = 0
                    if n == 6:
                        # full u enumeration is too slow in Python at n = 6: the triangular solve gives the only candidate
                        # (each row introduces its owner u_(i+1) linearly), checked against the rows and the true sum
                        u = solve_u(n, x, y, m, W)
                        acc = 1 if merged_rows_ok(n, x, y, m, u, W) else 0
                        if word_value(n, x, y, m, u) != true: bad += 1
                        if acc != 1: uniq_bad += 1
                        total += 1
                        continue
                    for uh in range(1 << (n - 1)):
                        u = uh << 1
                        if merged_rows_ok(n, x, y, m, u, W):
                            acc += 1
                            if word_value(n, x, y, m, u) != true: bad += 1
                    if acc != 1: uniq_bad += 1
                    total += 1
        res = bad == 0 and uniq_bad == 0
        ok &= res
        print("  A1 n=%d bound W: %d (x,y,m) triples, %s: every triple has exactly one accepted u, equal to x+y+m: %s" % (n, total, "all u enumerated" if n < 6 else "triangular solve", "PASS" if res else "FAIL (bad %d, non-unique %d)" % (bad, uniq_bad)))
    # W free (no W layer): wrong sums accepted
    for n in range(2, 5):
        M = (1 << n) - 1
        wrong = 0
        ex = None
        for x in range(1 << n):
            for y in range(1 << n):
                for m in range(1 << n):
                    true = (x + y + m) & M
                    for Wf in range(1 << (n - 1)):
                        for uh in range(1 << (n - 1)):
                            u = uh << 1
                            if merged_rows_ok(n, x, y, m, u, Wf) and word_value(n, x, y, m, u) != true:
                                wrong += 1
                                if ex is None: ex = (x, y, m, u, Wf)
        res = wrong > 0
        ok &= res
        print("  A1 n=%d W FREE (main rows only): %d accepted (u, W) pairs with a WRONG sum, e.g. x,y,m,u,W=%s -> W layer is load-bearing: %s" % (n, wrong, ex, "PASS" if res else "FAIL"))
    # mutated systems
    for variant in ("no_boundary", "wrong_shift", "c_no_wprev", "w_no_m", "u0_x"):
        caught = False; how = ""
        for n in range(2, 6):
            M = (1 << n) - 1
            for x in range(1 << n):
                for y in range(1 << n):
                    for m in range(1 << n):
                        W = w_layer(n, x, y, m, variant if variant == "w_no_m" else None)
                        true = (x + y + m) & M
                        hon = true & ~1  # committed bits 1..n-1 of the true sum
                        if not merged_rows_ok(n, x, y, m, hon, W, variant):
                            caught = True; how = "honest witness rejected (n=%d x=%d y=%d m=%d)" % (n, x, y, m); break
                        for uh in range(1 << (n - 1)):
                            u = uh << 1
                            if merged_rows_ok(n, x, y, m, u, W, variant) and word_value(n, x, y, m, u, variant) != true:
                                caught = True; how = "wrong sum accepted (n=%d x=%d y=%d m=%d u=%d)" % (n, x, y, m, u); break
                        if caught: break
                    if caught: break
                if caught: break
            if caught: break
        ok &= caught
        print("  A1 mutation %-12s: %s -> %s" % (variant, how or "no difference", "PASS (mutation is wrong, spec is tight there)" if caught else "FAIL"))
    print("  A1 time %.1f s" % (time.time() - t0))
    return ok


# ---------------------------------------------------------------------------------------------------------------------
# A2: 32-bit adder edge cases
# ---------------------------------------------------------------------------------------------------------------------
def solve_u(n, x, y, m, W):
    """triangular solve of the rows for u (bits 1..n-1), given W"""
    S = [bit(x, i) ^ bit(y, i) ^ bit(m, i) for i in range(n)]
    Wb = [bit(W, i) for i in range(n - 1)] + [0]
    ub = [S[0]] + [0] * (n - 1)
    if n >= 2: ub[1] = S[1] ^ Wb[0]
    for i in range(1, n - 1):
        Wm1 = Wb[i - 1]
        A = ub[i] ^ Wm1; B = ub[i] ^ S[i]
        ub[i + 1] = (A & B) ^ ub[i] ^ S[i + 1] ^ S[i] ^ Wb[i] ^ Wm1
    return sum(b << i for i, b in enumerate(ub))


def check_A2(trials):
    n = 32; M = (1 << n) - 1
    edge = [0, 1, 2, 3, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFE, 0xFFFFFFFF, 0x55555555, 0xAAAAAAAA, 0x0000FFFF,
            0xFFFF0000, 0x00FF00FF, 0x12345678, 0xC0000000]
    rnd = random.Random(5)
    cases = [(x, y, m) for x in edge for y in edge for m in edge]
    cases += [(rnd.getrandbits(32), rnd.getrandbits(32), rnd.getrandbits(32)) for _ in range(trials)]
    # long carry chains: x + y + m with m chosen to make the S + 2W addition ripple across all bits
    cases += [(M, 0, 1), (M, M, M), (M, 1, 0), (0x7FFFFFFF, 0x7FFFFFFF, 2), (0xAAAAAAAA, 0x55555555, 1)]
    bad = 0; flips_missed = 0; wflips_main_only = 0; wflips = 0; fake_main_ok = 0; fake_n = 0; fake_wlayer_caught = 0
    for (x, y, m) in cases:
        W = w_layer(n, x, y, m)
        true = (x + y + m) & M
        S = x ^ y ^ m
        assert (S + ((W << 1) & M)) & M == true
        if solve_u(n, x, y, m, W) != true: bad += 1
        if not merged_rows_ok(n, x, y, m, true, W): bad += 1
        # every single committed flip caught
        for i in range(1, n):
            if merged_rows_ok(n, x, y, m, true ^ (1 << i), W): flips_missed += 1
        # every single W flip: caught by the main rows (with u fixed) or by the W layer (always, W != maj)
        for i in range(n - 1):
            wflips += 1
            if merged_rows_ok(n, x, y, m, true, W ^ (1 << i)): wflips_main_only += 1
        # fake adder: W' = W ^ e (nonzero e), u' = S + 2W' -> all MAIN rows hold, only the W layer differs
        for _ in range(2):
            e = rnd.getrandbits(31) or 1
            Wf = W ^ e
            uf = (S + ((Wf << 1) & M)) & M
            fake_n += 1
            if merged_rows_ok(n, x, y, m, uf, Wf): fake_main_ok += 1
            if Wf != w_layer(n, x, y, m): fake_wlayer_caught += 1
    ok = bad == 0 and flips_missed == 0 and wflips_main_only == 0 and fake_main_ok == fake_n and fake_wlayer_caught == fake_n
    print("  A2 n=32: %d triples (16^3 edge-value triples, %d random, 5 long-chain); wrong/non-solving %d; single committed flips missed %d of %d" % (
        len(cases), trials, bad, flips_missed, len(cases) * (n - 1)))
    print("  A2 single W flips with u fixed that the main rows MISS: %d of %d (each is still caught by the W layer)" % (wflips_main_only, wflips))
    print("  A2 fake adder (W' != maj, u' = S + 2W'): main rows all hold in %d of %d, W layer rejects %d of %d -> binding of W is by the W layer: %s" % (
        fake_main_ok, fake_n, fake_wlayer_caught, fake_n, "PASS" if ok else "FAIL"))
    return ok


# ---------------------------------------------------------------------------------------------------------------------
# compression circuit (width n) and independent reference
# ---------------------------------------------------------------------------------------------------------------------
IV32 = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
G_LANES = [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15), (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]


def rots(n): return (16, 12, 8, 7) if n == 32 else tuple(max(1, r * n // 32) for r in (16, 12, 8, 7))


class Layout:
    def __init__(self, n):
        self.n = n
        self.NIN = 28 * n
        self.CB = 1 + self.NIN
        self.PG = 4 * (n - 1)
        self.NL = self.CB + 56 * self.PG
        self.NW = 56 * 2 * (n - 1)

    def cv(self, w, b): return 1 + self.n * w + b
    def m(self, i, b): return 1 + 8 * self.n + self.n * i + b
    def misc(self, j, b): return 1 + 24 * self.n + self.n * j + b
    def col(self, g, k, idx): return self.CB + self.PG * g + (self.n - 1) * k + idx
    def wcol(self, g, kk, i): return 2 * (self.n - 1) * g + (self.n - 1) * kk + i


class Circuit:
    """symbolic compression: forms are (zmask, wmask) over local z columns / local W columns"""
    def __init__(self, n, wrong_shift=False, pure=False):
        L = self.L = Layout(n)
        self.pure = pure
        self.n = n
        self.rows = {}   # z col (row owner) -> (A, B, C), each (zmask, wmask)
        self.wrows = {}  # W col -> (Aw, Bw, Mw) zmasks
        R0, R1, R2, R3 = rots(n)
        one = 1
        cword = lambda v: [one if (v >> i) & 1 else 0 for i in range(n)]
        cvw = [[1 << L.cv(w, b) for b in range(n)] for w in range(8)]
        msg = [[1 << L.m(i, b) for b in range(n)] for i in range(16)]
        misc = [[1 << L.misc(j, b) for b in range(n)] for j in range(4)]
        Mn = (1 << n) - 1
        s = cvw[:] + [cword(IV32[i] & Mn) for i in range(4)] + misc
        rot = lambda w, r: [w[(i + r) % n] for i in range(n)]
        xw = lambda a, b: [a[i] ^ b[i] for i in range(n)]
        self.wrong_shift = wrong_shift
        for rnd in range(7):
            for g in range(8):
                ia, ib, ic, idd = G_LANES[g]; gi = 8 * rnd + g
                mx, my = msg[2 * g], msg[2 * g + 1]
                a, b, c, d = s[ia], s[ib], s[ic], s[idd]
                a1 = self.add3(a, b, mx, gi, 0)
                d1 = rot(xw(d, a1), R0)
                c1 = self.add2(c, d1, gi, 1); b1 = rot(xw(b, c1), R1)
                a2 = self.add3(a1, b1, my, gi, 2)
                d2 = rot(xw(d1, a2), R2)
                c2 = self.add2(c1, d2, gi, 3); b2 = rot(xw(b1, c2), R3)
                s[ia], s[ib], s[ic], s[idd] = a2, b2, c2, d2
            if rnd < 6: msg = [msg[PERM[i]] for i in range(16)]
        self.out_lo = [xw(s[i], s[i + 8]) for i in range(8)]
        self.out_hi = [xw(s[i + 8], cvw[i]) for i in range(8)]
        # identity, const, and (for the padded instance) padding rows
        self.rows[0] = ((1, 0), (1, 0), (1, 0))
        for r in range(1, L.CB): self.rows[r] = ((1 << r, 0), (1, 0), (1 << r, 0))
        assert len(self.rows) == L.NL and len(self.wrows) == L.NW

    def add2(self, x, y, g, k):
        n = self.n; cin = 0; out = []
        for i in range(n):
            out.append(x[i] ^ y[i] ^ cin)
            if i < n - 1:
                col = self.L.col(g, k, i)
                self.rows[col] = ((x[i] ^ cin, 0), (y[i] ^ cin, 0), (1 << col, 0))
                cin ^= 1 << col
        return out

    def add3(self, x, y, m, g, k):
        n = self.n; L = self.L; kk = k // 2
        S = [x[i] ^ y[i] ^ m[i] for i in range(n)]
        w = [1 << L.wcol(g, kk, i) for i in range(n - 1)] + [0]
        # pure: the virtual bit is W'_i = W_i + m_i = (x_i + m_i)(y_i + m_i); every row then carries the m terms in z
        mm = [m[i] if self.pure else 0 for i in range(n - 1)] + [0]
        for i in range(n - 1): self.wrows[L.wcol(g, kk, i)] = (x[i] ^ m[i], y[i] ^ m[i], 0 if self.pure else m[i])
        u = [S[0]] + [1 << L.col(g, k, i - 1) for i in range(1, n)]
        if n >= 2:
            self.rows[L.col(g, k, 0)] = ((0, 0), (0, 0), (u[1] ^ S[1] ^ mm[0], w[0]))
        for i in range(1, n - 1):
            wa = w[i] if self.wrong_shift else w[i - 1]
            ma = mm[i] if self.wrong_shift else mm[i - 1]
            self.rows[L.col(g, k, i)] = ((u[i] ^ ma, wa), (u[i] ^ S[i], 0), (u[i + 1] ^ u[i] ^ S[i + 1] ^ S[i] ^ mm[i] ^ mm[i - 1], w[i] | w[i - 1]))
        return u

    def eval_rows(self, zint, wint):
        """a, b, c bits per owner col (dicts)"""
        a = {}; b = {}; c = {}
        for col, (A, B, C) in self.rows.items():
            a[col] = par(A[0] & zint) ^ par(A[1] & wint)
            b[col] = par(B[0] & zint) ^ par(B[1] & wint)
            c[col] = par(C[0] & zint) ^ par(C[1] & wint)
        return a, b, c

    def w_from_z(self, zint):
        w = 0
        for col, (Aw, Bw, Mw) in self.wrows.items():
            w |= ((par(Aw & zint) & par(Bw & zint)) ^ par(Mw & zint)) << col
        return w

    def outputs(self, zint):
        word = lambda forms: sum(par(f & zint) << i for i, f in enumerate(forms))
        return [word(f) for f in self.out_lo], [word(f) for f in self.out_hi]

    def circuit_witness(self, comp):
        """witness driven by the circuit forms: evaluate forms forward, filling committed columns as they are reached"""
        n = self.n; L = self.L
        cv, mw, ctr, bl, fl = comp
        z = 1
        for w in range(8):
            for b_ in range(n): z |= bit(cv[w], b_) << L.cv(w, b_)
        for i in range(16):
            for b_ in range(n): z |= bit(mw[i], b_) << L.m(i, b_)
        for j, v in enumerate((ctr & ((1 << n) - 1), ctr >> n, bl, fl)):
            for b_ in range(n): z |= bit(v, b_) << L.misc(j, b_)
        # rows are a triangular system: owners in increasing column order; each owner's C has the owner plus earlier
        # columns and W bits whose W rows only use earlier columns
        wint = 0
        for col in range(L.CB, L.NL):
            A, B, C = self.rows[col]
            # fill the W bits this row uses (their W rows depend on columns < col)
            for wm in (A[1], C[1]):
                t = wm
                while t:
                    low = t & -t; wc = low.bit_length() - 1; t ^= low
                    if not (wint >> wc) & 1:
                        Aw, Bw, Mw = self.wrows[wc]
                        assert max(Aw, Bw, Mw).bit_length() <= col, "W row uses a later column"
                        if (par(Aw & z) & par(Bw & z)) ^ par(Mw & z): wint |= low
            assert (A[0] | B[0]).bit_length() <= col and (C[0] ^ (1 << col)).bit_length() <= col
            val = (par(A[0] & z) ^ par(A[1] & wint)) & (par(B[0] & z) ^ par(B[1] & wint))
            val ^= par((C[0] ^ (1 << col)) & z) ^ par(C[1] & wint)
            z |= val << col
        return z


def ref_compress(n, comp, fake=None):
    """independent reference (integer arithmetic). Returns (per-add data, out_lo, out_hi).
    data[(g,k)] = ('u', sum, W) for merged adds, ('q', carry-diff word) for 2-op adds.
    fake: optional dict (g,k) -> function(x, y, m, S, W) -> (u, W') replacing the honest merged adder (adversary)."""
    cv, mw, ctr, bl, fl = comp
    Mn = (1 << n) - 1
    R0, R1, R2, R3 = rots(n)
    s = list(cv) + [IV32[i] & Mn for i in range(4)] + [ctr & Mn, ctr >> n, bl, fl]
    msg = list(mw)
    rotr = lambda v, r: ((v >> r) | (v << (n - r))) & Mn
    data = {}

    def add2(x, y, key):
        c = 0; sm = 0; q = 0
        for i in range(n):
            xi, yi = bit(x, i), bit(y, i)
            sm |= (xi ^ yi ^ c) << i
            cn = maj(xi, yi, c)
            if i < n - 1: q |= (cn ^ c) << i
            c = cn
        assert sm == (x + y) & Mn
        data[key] = ("q", q)
        return sm

    def add3(x, y, m, key):
        S = x ^ y ^ m
        W = maj(x, y, m) & ((1 << (n - 1)) - 1)
        u = (S + (W << 1)) & Mn
        assert u == (x + y + m) & Mn
        if fake and key in fake: u, W = fake[key](x, y, m, S, W)
        data[key] = ("u", u, W, m)
        return u

    for rnd in range(7):
        for g in range(8):
            ia, ib, ic, idd = G_LANES[g]; gi = 8 * rnd + g
            a, b, c, d = s[ia], s[ib], s[ic], s[idd]; mx, my = msg[2 * g], msg[2 * g + 1]
            a = add3(a, b, mx, (gi, 0)); d = rotr(d ^ a, R0)
            c = add2(c, d, (gi, 1)); b = rotr(b ^ c, R1)
            a = add3(a, b, my, (gi, 2)); d = rotr(d ^ a, R2)
            c = add2(c, d, (gi, 3)); b = rotr(b ^ c, R3)
            s[ia], s[ib], s[ic], s[idd] = a, b, c, d
        if rnd < 6: msg = [msg[PERM[i]] for i in range(16)]
    return data, [s[i] ^ s[i + 8] for i in range(8)], [s[i + 8] ^ cv[i] for i in range(8)]


def pure_w(L, data, comp):
    """W' = W + m bits for the pure-product variant, from the reference data (m = the message word of each merged add)"""
    n = L.n
    w = 0
    for (g, k), d in data.items():
        if d[0] == "u":
            mword = d[3]
            for i in range(n - 1): w |= (bit(d[2], i) ^ bit(mword, i)) << L.wcol(g, k // 2, i)
    return w


def slot_witness(L, comp, data):
    """witness written from the documented column formula (independent of the Circuit object)"""
    n = L.n
    cv, mw, ctr, bl, fl = comp
    z = 1; w = 0
    for wd in range(8):
        for b_ in range(n): z |= bit(cv[wd], b_) << L.cv(wd, b_)
    for i in range(16):
        for b_ in range(n): z |= bit(mw[i], b_) << L.m(i, b_)
    for j, v in enumerate((ctr & ((1 << n) - 1), ctr >> n, bl, fl)):
        for b_ in range(n): z |= bit(v, b_) << L.misc(j, b_)
    for (g, k), d in data.items():
        if d[0] == "u":
            _, u, W, _m = d
            for i in range(1, n): z |= bit(u, i) << L.col(g, k, i - 1)
            for i in range(n - 1): w |= bit(W, i) << L.wcol(g, k // 2, i)
        else:
            for i in range(n - 1): z |= bit(d[1], i) << L.col(g, k, i)
    return z, w


def rand_comp(rnd, n, general):
    Mn = (1 << n) - 1
    cv = [rnd.getrandbits(n) for _ in range(8)]; mw = [rnd.getrandbits(n) for _ in range(16)]
    if general: return (cv, mw, rnd.getrandbits(2 * n), rnd.getrandbits(n), rnd.getrandbits(n))
    return (cv, mw, rnd.getrandbits(n), 64 & Mn, 11 & Mn)


def check_A3b(trials):
    """pure-product virtual layer W' = (x+m)(y+m): same constraint system after the linear substitution W = W' + m"""
    n = 32
    rnd = random.Random(31)
    C = Circuit(n, pure=True); L = C.L
    viol = 0; wbad = 0; outbad = 0; mzero = all(x[2] == 0 for x in C.wrows.values())
    for t in range(trials):
        comp = rand_comp(rnd, n, general=(t % 2 == 0))
        data, lo, hi = ref_compress(n, comp)
        z, _ = slot_witness(L, comp, data)
        wp = pure_w(L, data, comp)
        if C.w_from_z(z) != wp: wbad += 1
        a, b, c = C.eval_rows(z, wp)
        viol += sum((a[r] & b[r]) != c[r] for r in a)
        if C.outputs(z) != (lo, hi): outbad += 1
    ok = viol == 0 and wbad == 0 and outbad == 0 and mzero
    print("  A3b pure-product layer (W' = (x+m)(y+m), Mw = 0: %s): %d compressions, row violations %d, W' != reference %d, outputs %d: %s" % (
        mzero, trials, viol, wbad, outbad, "PASS" if ok else "FAIL"))
    return ok


def check_A3(trials):
    n = 32
    rnd = random.Random(20261130)
    t0 = time.time()
    C = Circuit(n); L = C.L
    print("  A3 circuit built in %.1f s: %d z columns (1 const + %d inputs + %d committed), %d virtual W, %d main rows, %d W rows" % (
        time.time() - t0, L.NL, L.NIN, L.NL - L.CB, L.NW, len(C.rows), len(C.wrows)))
    ok = L.NL == 7841 and L.NW == 3472 and L.NL - 1 == 7840
    # known answer: BLAKE3("") = compression of the zero block with cv = IV, counter 0, block_len 0, flags 11
    comp = (IV32[:], [0] * 16, 0, 0, 11)
    data, lo, hi = ref_compress(n, comp)
    kat = b"".join(struct.pack("<I", x) for x in lo).hex() == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
    z, w = slot_witness(L, comp, data)
    co = C.outputs(z)
    kat &= co == (lo, hi)
    print("  A3 known answer BLAKE3(\"\") from the reference AND from the circuit's output forms on the slot witness: %s" % ("PASS" if kat else "FAIL"))
    ok &= kat
    viol = 0; outbad = 0; wbad = 0; cwbad = 0; flipmiss = 0; flips = 0
    for t in range(trials):
        comp = rand_comp(rnd, n, general=(t % 2 == 0))
        data, lo, hi = ref_compress(n, comp)
        z, w = slot_witness(L, comp, data)
        if C.w_from_z(z) != w: wbad += 1
        if C.circuit_witness(comp) != z: cwbad += 1
        a, b, c = C.eval_rows(z, w)
        viol += sum((a[r] & b[r]) != c[r] for r in a)
        if C.outputs(z) != (lo, hi): outbad += 1
        if t < 3:
            for _ in range(20):
                col = rnd.randrange(1, L.NL)
                z2 = z ^ (1 << col)
                w2 = C.w_from_z(z2)
                a2, b2, c2 = C.eval_rows(z2, w2)
                flips += 1
                flipmiss += all((a2[r] & b2[r]) == c2[r] for r in a2)
    res = viol == 0 and outbad == 0 and wbad == 0 and cwbad == 0 and flipmiss == 0
    ok &= res
    print("  A3 %d random compressions: row violations %d, output mismatches %d, W-layer != reference W %d, circuit-driven witness != slot witness %d; single z flips (W recomputed) missed %d of %d: %s" % (
        trials, viol, outbad, wbad, cwbad, flipmiss, flips, "PASS" if res else "FAIL"))
    # fake adder in one G function at full size: every main row holds, outputs are wrong, only the W layer rejects
    comp = rand_comp(rnd, n, general=False)
    fk = {(17, 2): lambda x, y, m, S, W: ((S + (((W ^ 0x10) << 1) & 0xFFFFFFFF)) & 0xFFFFFFFF, W ^ 0x10)}
    data, lo, hi = ref_compress(n, comp, fake=fk)
    z, w = slot_witness(L, comp, data)
    a, b, c = C.eval_rows(z, w)
    main_ok = all((a[r] & b[r]) == c[r] for r in a)
    _, lo_t, _ = ref_compress(n, comp)
    res = main_ok and C.w_from_z(z) != w and C.outputs(z)[0] == lo and lo != lo_t
    ok &= res
    print("  A3 fake adder (G 17, second merged add, W' = W ^ 0x10, u' = S + 2W'): all %d main rows hold: %s; W layer disagrees: %s; outputs wrong: %s -> %s" % (
        len(a), main_ok, C.w_from_z(z) != w, lo != lo_t, "PASS" if res else "FAIL"))
    # counts
    nzA = sum(A[0].bit_count() for (A, B, Cc) in C.rows.values()); nzAw = sum(A[1].bit_count() for (A, B, Cc) in C.rows.values())
    nzB = sum(B[0].bit_count() for (A, B, Cc) in C.rows.values())
    nzC = sum(Cc[0].bit_count() for (A, B, Cc) in C.rows.values()); nzCw = sum(Cc[1].bit_count() for (A, B, Cc) in C.rows.values())
    nzWa = sum(x[0].bit_count() for x in C.wrows.values()); nzWb = sum(x[1].bit_count() for x in C.wrows.values()); nzWm = sum(x[2].bit_count() for x in C.wrows.values())
    nonid_c = sum(1 for col, (A, B, Cc) in C.rows.items() if Cc != (1 << col, 0))
    print("  A3 counts per compression: nnz A_z %d, A_W %d, B_z %d, C_z %d (identity on %d rows, non-identity on %d), C_W %d; W layer nnz Aw %d Bw %d Mw %d" % (
        nzA, nzAw, nzB, nzC, len(C.rows) - nonid_c, nonid_c, nzCw, nzWa, nzWb, nzWm))
    return ok, C


# ---------------------------------------------------------------------------------------------------------------------
# A4: two-layer protocol (scalar, toy shape) and tamper tests
# ---------------------------------------------------------------------------------------------------------------------
def transpose(masks_by_row, e, ncols):
    """out[y] = XOR_{r: bit y of masks_by_row[r]} e[r]  (bit-plane method)"""
    out = [0] * ncols
    for k in range(128):
        P = 0
        for r, mk in masks_by_row:
            if (e[r] >> k) & 1: P ^= mk
        while P:
            low = P & -P; y = low.bit_length() - 1; P ^= low
            out[y] |= 1 << k
    return out


class Inst:
    """nblk compressions, block-diagonal: main rows / z index = blk * NZ + local col (NZ = 2^lz >= NL, padding rows
    A = B = 0, C = {r}); W index = blk * NWp + local W col (NWp = 2^lw)."""
    def __init__(self, C, nblk):
        self.C = C; L = C.L
        self.lz = (L.NL - 1).bit_length(); self.NZ = 1 << self.lz
        self.lw = (L.NW - 1).bit_length(); self.NWp = 1 << self.lw
        self.nblk = nblk; self.lb = (nblk - 1).bit_length(); assert nblk == 1 << self.lb
        rows = dict(C.rows)
        for r in range(L.NL, self.NZ): rows[r] = ((0, 0), (0, 0), (1 << r, 0))
        self.rows = rows
        self.Az = [(r, v[0][0]) for r, v in rows.items()]; self.Aw = [(r, v[0][1]) for r, v in rows.items()]
        self.Bz = [(r, v[1][0]) for r, v in rows.items()]
        self.Cz = [(r, v[2][0]) for r, v in rows.items()]; self.Cw = [(r, v[2][1]) for r, v in rows.items()]
        self.WA = [(r, v[0]) for r, v in C.wrows.items()]; self.WB = [(r, v[1]) for r, v in C.wrows.items()]
        self.WM = [(r, v[2]) for r, v in C.wrows.items()]

    def tables(self, zs, ws, rows=None, wrows=None):
        """prover tables from per-block (z, W) ints: a, b, c over main rows; aw, bw, mw over W rows; z, W flat"""
        rows = rows or self.rows; wrows = wrows or self.C.wrows
        a = []; b = []; c = []; aw = []; bw = []; mw = []; zt = []; wt = []
        for z, w in zip(zs, ws):
            for r in range(self.NZ):
                A, B, Cc = rows[r]
                a.append(par(A[0] & z) ^ par(A[1] & w)); b.append(par(B[0] & z) ^ par(B[1] & w)); c.append(par(Cc[0] & z) ^ par(Cc[1] & w))
                zt.append((z >> r) & 1)
            for r in range(self.NWp):
                if r in wrows:
                    x, y, m = wrows[r]
                    aw.append(par(x & z)); bw.append(par(y & z)); mw.append(par(m & z))
                else:
                    aw.append(0); bw.append(0); mw.append(0)
                wt.append((w >> r) & 1)
        return dict(a=a, b=b, c=c, aw=aw, bw=bw, mw=mw, z=zt, w=wt)


def protocol(I, T, label, tamper=None, rnd=None):
    """returns list of failed check names ([] = accept). T = prover tables (possibly dishonest); the committed z is T['z']."""
    fails = []
    tr = Tr("cs-gateA-" + label)
    nm = I.lz + I.lb; nwv = I.lw + I.lb
    # ---- main zero-check: sum_x eq(r,x) a(x) b(x) = c~(r)   (C1: the c claim sits at the zero-check point r)
    r = tr.chs(nm)
    er = eqtab(r)
    vc = mle(T["c"], r)
    if tamper == "c_lie": vc ^= 0x1234
    tr.obs(vc)
    ok, rho, fin, (_, ar, br) = sumcheck([er, T["a"], T["b"]], lambda v: gmul(gmul(v[0], v[1]), v[2]), 3, vc, tr)
    if not ok: fails.append("ZC rounds")
    if fin != gmul(gmul(mle(er, rho), ar), br): fails.append("ZC final")
    tr.obs(ar, br)
    # ---- lincheck over v = (z, W): alpha a(rho) + b(rho) + gamma c(r) + beta (pin)
    alpha, gamma, beta = tr.chs(3)
    L = gmul(alpha, ar) ^ br ^ gmul(gamma, vc) ^ beta
    rl, rb = rho[:I.lz], rho[I.lz:]; sl, sb = r[:I.lz], r[I.lz:]
    erl, erb, esl, esb = eqtab(rl), eqtab(rb), eqtab(sl), eqtab(sb)
    tAz, tBz, tCz = transpose(I.Az, erl, I.NZ), transpose(I.Bz, erl, I.NZ), transpose(I.Cz, esl, I.NZ)
    tAw, tCw = transpose(I.Aw, erl, I.NWp), transpose(I.Cw, esl, I.NWp)
    combz = []; combw = []
    for blk in range(I.nblk):
        for y in range(I.NZ):
            v = gmul(erb[blk], gmul(alpha, tAz[y]) ^ tBz[y]) ^ gmul(esb[blk], gmul(gamma, tCz[y]))
            if y == 0: v ^= gmul(beta, erb[blk])  # pin: z(blk, C0) = 1 in every block (sum_blk erb = 1)
            combz.append(v)
        for y in range(I.NWp):
            combw.append(gmul(erb[blk], gmul(alpha, tAw[y])) ^ gmul(esb[blk], gmul(gamma, tCw[y])))
    Lz = 0; LW = 0
    for x, y in zip(combz, T["z"]):
        if y: Lz ^= x
    for x, y in zip(combw, T["w"]):
        if y: LW ^= x
    if tamper == "split_lie": Lz ^= 0x77; LW ^= 0x77
    tr.obs(Lz, LW)
    if Lz ^ LW != L: fails.append("lincheck split")
    # z part
    ok, yz, fin, (cz, zv) = sumcheck([combz, T["z"]], lambda v: gmul(v[0], v[1]), 2, Lz, tr)
    if not ok: fails.append("lincheck-z rounds")
    tr.obs(zv)
    if fin != gmul(mle(combz, yz), zv): fails.append("lincheck-z final")
    if zv != mle(T["z"], yz): fails.append("opening z(y1)")
    # W part: reduce sum_y combW(y) W(y) to one W point
    ok, yw, fin, (cw, wv) = sumcheck([combw, T["w"]], lambda v: gmul(v[0], v[1]), 2, LW, tr)
    if not ok: fails.append("lincheck-W rounds")
    if tamper == "w_claim_lie": wv ^= 0x99
    tr.obs(wv)
    if fin != gmul(mle(combw, yw), wv): fails.append("lincheck-W final")
    # ---- W layer: W~(yw) = sum_x eq(yw, x) (aw(x) bw(x) + mw(x))
    ew = eqtab(yw)
    ok, r2, fin, (_, a2, b2, m2) = sumcheck([ew, T["aw"], T["bw"], T["mw"]], lambda v: gmul(v[0], gmul(v[1], v[2]) ^ v[3]), 3, wv, tr)
    if not ok: fails.append("W-layer rounds")
    if tamper == "layer_claim_lie" and a2 not in (0, 1) and b2:
        d = 0x5A5A
        a2n = a2 ^ d
        b2 = gmul(gmul(a2, b2), ginv(a2n)); a2 = a2n
    tr.obs(a2, b2, m2)
    if fin != gmul(mle(ew, r2), gmul(a2, b2) ^ m2): fails.append("W-layer final")
    # ---- lincheck 2 (W layer rows -> z): alpha2 aw + beta2 bw + mw at r2
    alpha2, beta2 = tr.chs(2)
    L2 = gmul(alpha2, a2) ^ gmul(beta2, b2) ^ m2
    r2l, r2b = r2[:I.lw], r2[I.lw:]
    e2l, e2b = eqtab(r2l), eqtab(r2b)
    tWA, tWB, tWM = transpose(I.WA, e2l, I.NZ), transpose(I.WB, e2l, I.NZ), transpose(I.WM, e2l, I.NZ)
    comb2 = []
    for blk in range(I.nblk):
        for y in range(I.NZ): comb2.append(gmul(e2b[blk], gmul(alpha2, tWA[y]) ^ gmul(beta2, tWB[y]) ^ tWM[y]))
    ok, y2, fin, (_, z2) = sumcheck([comb2, T["z"]], lambda v: gmul(v[0], v[1]), 2, L2, tr)
    if not ok: fails.append("lincheck-2 rounds")
    tr.obs(z2)
    if fin != gmul(mle(comb2, y2), z2): fails.append("lincheck-2 final")
    if z2 != mle(T["z"], y2): fails.append("opening z(y2)")
    return fails


def check_A4(n, nblk, tampers, seed, pure=False):
    rnd = random.Random(seed)
    t0 = time.time()
    C = Circuit(n, pure=pure)
    I = Inst(C, nblk)
    comps = [rand_comp(rnd, n, general=(i % 2 == 1)) for i in range(nblk)]
    honest = []
    for comp in comps:
        data, lo, hi = ref_compress(n, comp)
        z, w = slot_witness(C.L, comp, data)
        honest.append((z, pure_w(C.L, data, comp) if pure else w))
    zs = [z for z, w in honest]; ws = [w for z, w in honest]
    T = I.tables(zs, ws)
    assert all((x & y) == c for x, y, c in zip(T["a"], T["b"], T["c"]))
    print("  A4 n=%d, %d blocks%s: main/z index 2^%d, W index 2^%d (build %.1f s)" % (n, nblk, ", PURE-PRODUCT layer W'" if pure else "", I.lz + I.lb, I.lw + I.lb, time.time() - t0))
    ok = True
    results = []
    for tm in tampers:
        t1 = time.time()
        Tt = T; label = tm
        if tm == "honest":
            pass
        elif tm == "bad_sum":
            # flip a committed sum bit of a merged add; W recomputed honestly from the tampered z; tables consistent
            g = 9; col = C.L.col(g, 0, 5)
            z2 = zs[1] ^ (1 << col); w2 = C.w_from_z(z2)  # (W' for the pure variant: w_from_z evaluates the W-layer rows)
            Tt = I.tables([zs[0], z2] + zs[2:], [ws[0], w2] + ws[2:])
        elif tm == "fake_W":
            comp = comps[1]
            fk = {(20, 0): lambda x, y, m, S, W: ((S + (((W ^ 0x6) << 1) & ((1 << n) - 1))) & ((1 << n) - 1), W ^ 0x6)}
            data, lo, hi = ref_compress(n, comp, fake=fk)
            z2, w2 = slot_witness(C.L, comp, data)
            if pure: w2 = pure_w(C.L, data, comp)
            Tt = I.tables([zs[0], z2] + zs[2:], [ws[0], w2] + ws[2:])
            assert all((x & y) == c for x, y, c in zip(Tt["a"], Tt["b"], Tt["c"])), "fake W must satisfy every main row"
        elif tm == "wrong_shift":
            Cw = Circuit(n, wrong_shift=True, pure=pure)
            Iw = Inst(Cw, nblk)
            Tt = I.tables(zs, ws, rows=Iw.rows)
        elif tm == "boundary":
            comp = comps[0]
            fk = {(3, 2): lambda x, y, m, S, W: ((S + ((W << 1) & ((1 << n) - 1)) + 2) & ((1 << n) - 1), W)}
            data, lo, hi = ref_compress(n, comp, fake=fk)
            z2, w2 = slot_witness(C.L, comp, data)
            if pure: w2 = pure_w(C.L, data, comp)
            Tt = I.tables([z2] + zs[1:], [w2] + ws[1:])
            nbad = sum((x & y) != c for x, y, c in zip(Tt["a"], Tt["b"], Tt["c"]))
            label += " (violated rows %d)" % nbad
        elif tm == "unused_W":
            junk = 1 << (C.L.NW) if C.L.NW < I.NWp else 0
            assert junk, "no unused W slot at this width"
            Tt = I.tables(zs, [ws[0] | junk] + ws[1:])
            Tt["w"] = list(Tt["w"])
        elif tm == "input_flip":
            z2 = zs[0] ^ (1 << C.L.m(3, 1))
            Tt = I.tables([z2] + zs[1:], ws)
        elif tm in ("c_lie", "split_lie", "w_claim_lie", "layer_claim_lie"):
            pass
        fails = protocol(I, Tt, "%d-%d" % (n, nblk), tamper=tm, rnd=rnd)
        want_accept = tm == "honest"
        res = (fails == []) == want_accept
        ok &= res
        results.append((label, fails))
        print("  A4   %-28s -> %-58s %s (%.1f s)" % (label, "ACCEPT" if not fails else "REJECT: " + ", ".join(fails), "PASS" if res else "FAIL", time.time() - t1))
    return ok


def main():
    quick = "--quick" in sys.argv
    t0 = time.time()
    allok = True
    print("A1: exhaustive word-level adder (widths 1..6) and mutations")
    allok &= check_A1()
    print("A2: 32-bit merged adder, edge cases and binding of W")
    allok &= check_A2(200 if quick else 2000)
    print("A3: full BLAKE3 compression circuit (n = 32)")
    ok3, _ = check_A3(4 if quick else 24)
    allok &= ok3
    allok &= check_A3b(4 if quick else 12)
    print("A4: two-layer protocol over GF(2^128) (toy, no masks/AG/PCS)")
    allt = ["honest", "bad_sum", "fake_W", "wrong_shift", "boundary", "unused_W", "input_flip", "c_lie", "split_lie", "w_claim_lie", "layer_claim_lie"]
    allok &= check_A4(8, 4, allt, 7)
    allok &= check_A4(8, 4, allt, 9, pure=True)
    if not quick:
        allok &= check_A4(32, 2, ["honest", "fake_W", "bad_sum"], 8)
    print("Gate A total time %.0f s" % (time.time() - t0))
    print("RESULT:", "PASS" if allok else "FAIL")
    sys.exit(0 if allok else 1)


if __name__ == "__main__":
    main()
