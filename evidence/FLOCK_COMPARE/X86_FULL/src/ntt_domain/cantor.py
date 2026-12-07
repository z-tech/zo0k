#!/usr/bin/env python3
"""Theory check for a subfield-twiddle (Cantor-basis) additive-NTT domain in Flock's F128.

Field: GF(2^128) = GF(2)[x]/(x^128 + x^7 + x^2 + x + 1), element = int with bit i = coeff of x^i
(F128 { lo: bits 0..63, hi: bits 64..127 }), exactly as flock-core field/gf2_128.rs.

Checks (all by computation in that representation):
 1. Cantor basis beta_0 = 1, beta_i^2 + beta_i = beta_{i-1} (i < 128) exists; beta_i in GF(2^(2^k)) iff i < 2^k.
 2. Flock's generate_evals_from_subspace on beta_0..beta_20 gives What_i(beta_j) = beta_{j-i}.
 3. Flock's twiddle(l, b) table for dim 21 (precompute_twiddles) lies in span{beta_1..beta_l}:
    layers 1..7 in GF(2^8), 8..15 in GF(2^16), 16..20 in GF(2^32).
 4. Tower coordinates: E[8k + i] = beta_i * beta_8^k0 * beta_16^k1 * beta_32^k2 * beta_64^k3 (k = k0 + 2k1 + 4k2 + 8k3)
    is a GF(2)-basis; multiplication by t in GF(2^8) / GF(2^16) / GF(2^32) is block-diagonal with 8 / 16 / 32-bit blocks
    (one / two-by-two / four-by-four 8x8 blocks, the same in every block) in these coordinates.
 5. Standard domain (beta_i = x^i, `AdditiveNttF128::standard`) for contrast: subfield membership of its twiddles.
Writes cantor_consts.rs (beta, E, the rows of L = E^-1) for the Rust benchmark.
"""
import json, random, sys

R = (1 << 7) | (1 << 2) | (1 << 1) | 1
M128 = (1 << 128) - 1


def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> 128:
            a = (a & M128) ^ R
    return r


def sq(a):
    return mul(a, a)


def frob(a, k):
    for _ in range(k):
        a = sq(a)
    return a


def pw(a, e):
    r = 1
    while e:
        if e & 1:
            r = mul(r, a)
        a = sq(a)
        e >>= 1
    return r


def inv(a):
    return pw(a, (1 << 128) - 2)


def in_sub(a, d):  # a in GF(2^d)  <=>  a^(2^d) == a
    return frob(a, d) == a


def subfield_of(a):
    for d in (1, 2, 4, 8, 16, 32, 64, 128):
        if in_sub(a, d):
            return d


# ---- GF(2) linear algebra on 128-bit ints -------------------------------------------------------------------------------
def solve(cols, rhs):
    """x with sum_j x_j cols[j] = rhs (cols: list of ints), or None."""
    n = len(cols)
    rows = []  # (pivot vector, combination mask)
    piv = {}
    for j, c in enumerate(cols):
        comb = 1 << j
        v = c
        for p in sorted(piv, reverse=True):
            if (v >> p) & 1:
                v ^= piv[p][0]
                comb ^= piv[p][1]
        if v:
            p = v.bit_length() - 1
            piv[p] = (v, comb)
    v, comb = rhs, 0
    for p in sorted(piv, reverse=True):
        if (v >> p) & 1:
            v ^= piv[p][0]
            comb ^= piv[p][1]
    return None if v else comb


def rank(vs):
    piv = {}
    r = 0
    for v in vs:
        for p in sorted(piv, reverse=True):
            if (v >> p) & 1:
                v ^= piv[p]
        if v:
            piv[v.bit_length() - 1] = v
            r += 1
    return r


# ---- 1. Cantor basis ------------------------------------------------------------------------------------------------
# x -> x^2 + x is GF(2)-linear; its matrix columns are images of x^i.
AS_COLS = [sq(1 << i) ^ (1 << i) for i in range(128)]


def solve_as(c):
    s = solve(AS_COLS, c)
    return s  # an int whose bits are the coefficients of a root (in the x^i basis) since cols are images of x^i


def cantor(n):
    b = [1]
    for i in range(1, n):
        r = solve_as(b[-1])
        assert r is not None, f"no root at {i}"
        # canonical choice: the root with bit 0 clear (the other root is r ^ 1)
        if r & 1:
            r ^= 1
        assert sq(r) ^ r == b[-1]
        b.append(r)
    return b


def main():
    out = {}
    random.seed(1)
    beta = cantor(128)
    assert rank(beta) == 128, "Cantor sequence is a basis of GF(2^128)"
    sub = [subfield_of(x) for x in beta]
    for i, d in enumerate(sub):
        expect = 1 if i == 0 else 1 << (i.bit_length())
        assert d == expect, (i, d, expect)
    print("1. Cantor basis: beta_i in GF(2^(2^k)) exactly for i < 2^k (checked i = 0..127); rank 128")
    out["beta_0_20"] = [hex(x) for x in beta[:21]]

    # ---- 2. Flock's evals on beta_0..beta_20 ----------------------------------------------------------------------------
    def gen_evals(basis):
        l = len(basis)
        ev = [list(basis)]
        for i in range(1, l):
            prev = ev[-1]
            ev.append([mul(prev[k], prev[k] ^ prev[0]) for k in range(1, len(prev))])
        res = []
        for row in ev:
            iv = inv(row[0])
            res.append([mul(v, iv) for v in row])
        return res

    D = 21
    ev = gen_evals(beta[:D])
    for i in range(D):
        for k, v in enumerate(ev[i]):
            assert v == beta[k], (i, k)  # What_i(beta_{i+k}) = beta_k
    # unnormalized W_i(beta_i) = 1 too (Cantor property): recompute without normalization
    raw = [list(beta[:D])]
    for i in range(1, D):
        p = raw[-1]
        raw.append([mul(p[k], p[k] ^ p[0]) for k in range(1, len(p))])
    assert all(raw[i][0] == 1 for i in range(D))
    print("2. W_i(beta_i) = 1 (no normalization needed) and What_i(beta_{i+k}) = beta_k for all i < 21")

    # ---- 3. twiddle table ---------------------------------------------------------------------------------------------------
    def twiddles(ev):
        log_d = len(ev)
        tw = []
        for layer in range(log_d):
            start = len(tw)
            row = ev[log_d - layer - 1]
            tw.append(0)
            for bit, bv in enumerate(row[1:]):
                for blk in range(1 << bit):
                    tw.append(tw[start + blk] ^ bv)
        return tw

    tw = twiddles(ev)
    layer_field = {}
    for layer in range(D):
        s = (1 << layer) - 1
        vals = tw[s:s + (1 << layer)]
        # closed form: twiddle(l, b) = sum_j bit_j(b) beta_{j+1}
        for b in random.sample(range(1 << layer), min(64, 1 << layer)):
            acc = 0
            for j in range(layer):
                if (b >> j) & 1:
                    acc ^= beta[j + 1]
            assert vals[b] == acc
        # field: span{beta_1..beta_l} subset GF(2^d) iff l < d; check every generator and a sample
        d = 1
        for j in range(1, layer + 1):
            d = max(d, sub[j])
        for b in random.sample(range(1 << layer), min(256, 1 << layer)):
            assert in_sub(vals[b], d)
        layer_field[layer] = d
    print("3. twiddle(l, b) = sum_j bit_j(b) beta_{j+1}; subfield per layer:", layer_field)
    out["layer_field"] = layer_field

    # ---- 4. tower coordinates ----------------------------------------------------------------------------------------------
    E = []
    for k in range(16):
        g = 1
        for bit, idx in enumerate((8, 16, 32, 64)):
            if (k >> bit) & 1:
                g = mul(g, beta[idx])
        for i in range(8):
            E.append(mul(beta[i], g))
    assert rank(E) == 128
    # L = coordinate map: v -> c with v = sum_a c_a E[a]. Row a of L: L_rows[a] with c_a = parity(v & L_rows[a]).
    # Compute L^-1 = matrix with columns E[a]; invert by solving for unit vectors x^i.
    Lcols = [solve(E, 1 << i) for i in range(128)]  # coordinates of x^i
    L_rows = [0] * 128
    for i in range(128):
        c = Lcols[i]
        for a in range(128):
            if (c >> a) & 1:
                L_rows[a] |= 1 << i

    def to_tower(v):
        c = 0
        for a in range(128):
            if bin(v & L_rows[a]).count("1") & 1:
                c |= 1 << a
        return c

    def from_tower(c):
        v = 0
        for a in range(128):
            if (c >> a) & 1:
                v ^= E[a]
        return v

    for _ in range(50):
        v = random.getrandbits(128)
        assert from_tower(to_tower(v)) == v

    def mat_of(t):  # tower-coordinate matrix of v -> t v : list of 128 column ints
        return [to_tower(mul(t, E[a])) for a in range(128)]

    def block(mcols, ro, ri):  # 8x8 block: output byte ro from input byte ri, as list of 8 column bytes
        return tuple((mcols[8 * ri + i] >> (8 * ro)) & 0xFF for i in range(8))

    def check_block_diag(t, w):  # w = block width in bytes (1, 2, 4)
        m = mat_of(t)
        ref = None
        for ro in range(16):
            for ri in range(16):
                b = block(m, ro, ri)
                if ro // w != ri // w:
                    if any(b):
                        return False
        # identical w x w block on every diagonal group
        g0 = [[block(m, ro, ri) for ri in range(w)] for ro in range(w)]
        for g in range(1, 16 // w):
            gg = [[block(m, g * w + ro, g * w + ri) for ri in range(w)] for ro in range(w)]
            if gg != g0:
                return False
        return True

    for (lo, hi, w) in ((0, 8, 1), (8, 16, 2), (16, 32, 4)):
        for j in range(lo, hi):
            assert check_block_diag(beta[j], w), j
        for _ in range(20):  # random elements of the subfield = random span of beta_0..beta_{hi-1}
            t = 0
            for j in range(hi):
                if random.getrandbits(1):
                    t ^= beta[j]
            assert check_block_diag(t, w)
    # a GF(2^64) element is NOT 4-byte block diagonal
    assert not check_block_diag(beta[40], 4)
    nz = sum(1 for ro in range(16) for ri in range(16) if any(block(mat_of(beta[40]), ro, ri)))
    print("4. tower basis E: rank 128; mult by GF(2^8)/GF(2^16)/GF(2^32) elements is 1/2/4-byte block diagonal "
          "with identical blocks (checked basis + 20 random elements each); a GF(2^64) element (beta_40) is not: "
          f"{nz}/256 nonzero 8x8 blocks")
    # density of conversion L (number of nonzero 8x8 blocks of the GHASH -> tower map)
    Lnz = 0
    for ro in range(16):
        for ri in range(16):
            if any(((L_rows[8 * ro + r] >> (8 * ri)) & 0xFF) for r in range(8)):
                Lnz += 1
    Enz = 0
    for ro in range(16):
        for ri in range(16):
            if any(((E[8 * ri + i] >> (8 * ro)) & 0xFF) for i in range(8)):
                Enz += 1
    print(f"   conversion GHASH->tower L: {Lnz}/256 nonzero 8x8 blocks; tower->GHASH L^-1: {Enz}/256")
    out["L_blocks_nonzero"] = Lnz
    out["Linv_blocks_nonzero"] = Enz

    # GHASH-coordinate density of the twiddle multiplication (what today's kernel sees)
    def ghash_hi_zero(t):
        return t >> 64 == 0
    print("   GHASH coordinates of the Cantor twiddle generators beta_1..beta_20: bit lengths",
          [beta[j].bit_length() for j in range(1, 21)])

    # ---- 5. standard domain -----------------------------------------------------------------------------------------------
    std = [1 << i for i in range(D)]
    evs = gen_evals(std)
    tws = twiddles(evs)
    std_field = {}
    std_low = {}
    for layer in range(D):
        s = (1 << layer) - 1
        vals = tws[s:s + (1 << layer)]
        gens = evs[D - layer - 1][1:]
        std_field[layer] = max([subfield_of(g) for g in gens] or [1])
        std_low[layer] = all(g >> 64 == 0 for g in gens)
    print("5. standard domain {x^i}: twiddle-generator subfield per layer:", std_field)
    print("   standard domain: all twiddle generators with hi == 0 per layer:", std_low)
    out["std_field"] = std_field
    out["std_low"] = std_low

    # ---- emit Rust constants --------------------------------------------------------------------------------------------
    def f(x):
        return f"F128::new(0x{x & ((1 << 64) - 1):016x}, 0x{x >> 64:016x})"
    with open(sys.argv[1] if len(sys.argv) > 1 else "cantor_consts.rs", "w") as fh:
        fh.write("// Generated by cantor.py. Cantor basis in Flock's GHASH F128, tower basis E and rows of L = E^-1.\n")
        fh.write("pub const BETA: [F128; 128] = [\n" + "".join(f"    {f(x)},\n" for x in beta) + "];\n")
        fh.write("pub const TOWER_E: [F128; 128] = [\n" + "".join(f"    {f(x)},\n" for x in E) + "];\n")
        fh.write("pub const TOWER_L_ROWS: [F128; 128] = [\n" + "".join(f"    {f(x)},\n" for x in L_rows) + "];\n")
    print(json.dumps(out))


if __name__ == "__main__":
    main()
