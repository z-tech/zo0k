#!/usr/bin/env python3
"""T9a: AG constant-row (B = 1, A = z) and dead-word specialization. SCALAR ORACLE + OPERATION COUNT (counted, not measured).

Oracle (exact, from the zx6-comb sources): R = the 222 x 64 AG matrix of src/zx6-comb/ag_kernel.rs; the kernel's suffix
product (ag_kernel.rs `half`): u0 = a, u1/u2/u3 = rows 64..127 / 128..191 / 192..221 of R applied to a (same for b);
p1 = u0 v1 + u1 v0, p2 = u0 v2 + u1 v1 + u2 v0, p3 = u0 v3 + u1 v2 + u2 v1 + u3 v0 (30 bits); suffix = (p1, p2, p3), 158 bits.
Group message S_t = sum_g w_g V_g[t], V_g[t] = sum_j suffixbit_t(a_gj, b_gj) X^j (128 words per group, AG_DESIGN 2.2).
Checks:
  1. every suffix row of R has even weight, so ext(all-ones) = 0 and suffix(a, 1) = ext(a) (linear in a);
  2. weight-preserving aggregation of the constant rows: with U[k][j] = XOR of w_g over groups whose constant word j has
     bit k set (no multiplications), sum_g w_g V_g[t] restricted to constant words = sum_k M[t,k] sum_{j in S} X^j U[k][j],
     M[t,k] = bit k of R[64 + t]. Verified against the direct sum on random blocks with random F(2^128) weights.
Field: GF(2^128) with x^128 + x^7 + x^2 + x + 1 (the identity is basis- and modulus-independent; it is checked as algebra).
Run: python3 -I -B t9a_ag_const_rows.py"""
import pathlib, random, re
HERE = pathlib.Path(__file__).resolve().parent
src = (HERE.parent / "zx6-comb" / "ag_kernel.rs").read_text()
body = src[src.index("pub const R: [u64; 222] = ["):]
body = body[:body.index("];")]
R = [int(x, 16) for x in re.findall(r"0x([0-9a-fA-F]{16})", body)]
assert len(R) == 222
pc = lambda x: bin(x).count("1")
M64 = (1 << 64) - 1

def ext(a):
    """u1, u2, u3 (64, 64, 30 bits) of a 64-bit word: bit i of u_t = parity(R[64 t + i] & a)."""
    out = []
    for t, n in ((1, 64), (2, 64), (3, 30)):
        v = 0
        for i in range(n):
            v |= (pc(R[64 * t + i] & a) & 1) << i
        out.append(v)
    return out

def suffix(a, b):
    a1, a2, a3 = ext(a); b1, b2, b3 = ext(b)
    p1 = (a & b1) ^ (a1 & b)
    p2 = (a & b2) ^ (a1 & b1) ^ (a2 & b)
    p3 = ((a & b3) ^ (a1 & b2) ^ (a2 & b1) ^ (a3 & b)) & ((1 << 30) - 1)
    return p1 | (p2 << 64) | (p3 << 128)          # 158-bit suffix

POLY = (1 << 128) | 0x87
def fmul(x, y):
    r = 0
    while y:
        if y & 1: r ^= x
        y >>= 1; x <<= 1
        if x >> 128: x ^= POLY
    return r

# ---- check 1
even = all(pc(R[i]) % 2 == 0 for i in range(64, 222))
assert even, "a suffix row of R has odd weight"
rng = random.Random(20261130)
for _ in range(200):
    a = rng.getrandbits(64)
    e1, e2, e3 = ext(a)
    assert suffix(a, M64) == e1 | (e2 << 64) | (e3 << 128)
    assert ext(M64) == [0, 0, 0]
print("check 1 PASS: all 158 suffix rows of R have even weight; ext(all-ones) = 0; suffix(a, 1) = ext(a) on 200 random a")

# ---- check 2: one Zook block = 256 words = 2 groups of 128; constant words S0 = 0..17 (group 0), S1 = 236..239 (group 1
# positions 108..111); dead words 241..255 (A = B = 0); word 240 partially live (generic).
CONST = list(range(0, 18)) + list(range(236, 240))
DEAD = list(range(241, 256))
def rand_block():
    a = [rng.getrandbits(64) for _ in range(256)]
    b = [rng.getrandbits(64) for _ in range(256)]
    for j in CONST: b[j] = M64
    for j in DEAD: a[j] = b[j] = 0
    return a, b
NB = 6
blocks = [rand_block() for _ in range(NB)]
w = [rng.getrandbits(128) for _ in range(2 * NB)]          # one weight per 128-word group
def direct(words):
    acc = [0] * 158
    for bi, (a, b) in enumerate(blocks):
        for g in range(2):
            V = [0] * 158
            for j in range(128):
                pos = 128 * g + j
                if pos not in words: continue
                s = suffix(a[pos], b[pos])
                for t in range(158):
                    if (s >> t) & 1: V[t] |= 1 << j
            for t in range(158): acc[t] ^= fmul(w[2 * bi + g], V[t])
    return acc
full = direct(set(range(256)))
live = direct(set(range(256)) - set(CONST) - set(DEAD))
dead = direct(set(DEAD))
assert all(x == 0 for x in dead), "dead words contribute"
# aggregation: U[(j, k)] = XOR of group weights (no multiplication), then 22 x 64 fixed multiplications by X^(j mod 128)
U = {}
for bi, (a, b) in enumerate(blocks):
    for pos in CONST:
        g = pos // 128
        for k in range(64):
            if (a[pos] >> k) & 1: U[(pos, k)] = U.get((pos, k), 0) ^ w[2 * bi + g]
Uk = [0] * 64
for (pos, k), v in U.items():
    Uk[k] ^= fmul(1 << (pos % 128), v)
const = [0] * 158
for t in range(158):
    row = R[64 + t]
    for k in range(64):
        if (row >> k) & 1: const[t] ^= Uk[k]
assert [x ^ y for x, y in zip(live, const)] == full
print(f"check 2 PASS: on {NB} random blocks ({2*NB} groups, random weights) full AG message = live-word kernel part XOR "
      "constant-row aggregation (subset XORs of weights, 22 x 64 fixed multiplications, 158 x 64 F2 map); dead words contribute 0")

# ---- operation count (port-5 ops: GFNI affine, vpermb, vpermt2q/unpack, vpclmulqdq; measured 1/cycle each, AG_KERNEL.md 1)
half = {"ext affines (a1,b1,a2,b2 x 8 bytes x 8; a3,b3 x 4 x 8)": 320, "output bit transposes (20 x (affine + vpermb))": 40,
        "input byte planes (2 arrays x (8 vpermb + 24 vpermt2q))": 64}
H = sum(half.values())
GRP_MUL = 40 * 4 + 40          # 40 zmm F128x4 x 4 clmul + 40 unpack (incumbent `group`)
SEG_MUL = 40 * 2 + 20 + 20     # one 64-bit-slice segment x weight: 2 clmul per 4 slots... (160 slots -> 80) + mask + arrange
live_w = 110 + 108 + 1         # group 0: 18..127; group 1: 128..235 and 240
inc = 4 * H + 2 * GRP_MUL
print(f"\nper 64-word half: {H} port-5 ops {half}")
print(f"incumbent per 256-word block: 4 halves x {H} + 2 groups x {GRP_MUL} = {inc}")
def packed(words, const_agg, pack_lo, pack_hi):
    halves = words / 64
    segs = 2 * (1 + (words / 2) / 64)          # each group's run spans live/64 + 1 halves on average
    agg = 100 if const_agg else 0             # 22-word plane transpose (~32) + 2 x 32 clmul (64 slots x 64-bit x weight)
    lo = halves * H + segs * SEG_MUL + agg + halves * pack_lo
    hi = halves * H + segs * SEG_MUL + agg + halves * pack_hi
    return halves, segs, lo, hi
rows = [("mask only (lanes stay in SIMD batches)", None),
        ("pack live + constant words across groups (dead skipped)", (241, False)),
        ("pack live words; constant rows by the aggregation above", (219, True))]
for name, v in rows:
    if v is None:
        print(f"  {name:62s} {inc:7.0f}  ({0:+.1%})  -- SIMD masking alone saves no instruction"); continue
    h, s, lo, hi = packed(v[0], v[1], 16, 32)
    print(f"  {name:62s} {lo:7.0f}..{hi:.0f}  ({lo/inc-1:+.1%}..{hi/inc-1:+.1%})  halves {h:.2f}, weight segments {s:.2f}")
ideal = (live_w / 64) * H + 2 * GRP_MUL + 100
print(f"  {'ideal (free packing, one multiply per group kept)':62s} {ideal:7.0f}  ({ideal/inc-1:+.1%})  -- not realisable: "
      "a packed batch mixes groups, so each group's words need their own weight segment")
# best variant: each group's F128 slots are reassembled from its 2-3 packed pieces by funnel shifts/masks (ports 0/1, not 5),
# so the per-group multiply stays 4 clmul per 4 slots; group 1's live words form two runs (128..235 and 240).
pieces = 2 * (1 + (live_w / 2) / 64) + 1                 # pieces per block (group 1 has one extra run)
p0_ops = pieces * 20 * 3                                   # 20 zmm of 8 x 64-bit slots per piece x (shift, mask, merge)
for pk in (16, 32):
    best = (live_w / 64) * H + 2 * GRP_MUL + 100 + (live_w / 64) * pk
    print(f"  {'pack live; const aggregated; per-group F128 reassembled (pack %d/half)' % pk:62s} {best:7.0f}  ({best/inc-1:+.1%})"
          f"  plus ~{p0_ops:.0f} port-0/1 shift/mask/merge ops per block (incumbent: none)")
print(f"  best case port-5 saving {(inc - ((live_w/64)*H + 2*GRP_MUL + 100 + (live_w/64)*16))/inc:.1%} of the AG kernel "
      f"= {19.3*(inc - ((live_w/64)*H + 2*GRP_MUL + 100 + (live_w/64)*16))/inc:.2f} ms of its 19.3 ms (16 threads, AG_KERNEL.md) "
      "[estimate, before the port-0/1 additions; the kernel is ~58% GFNI-bound, so those additions are not free]")
print("Packing overhead per packed half: 16..32 port-5 ops (masked expand/blend of 2-3 runs per array, 8 zmm each) [estimate].")
print("Verdict: with per-segment weights every layout is above the incumbent; with per-group reassembly the best case is a")
print("2-4% port-5 saving (<= 0.8 ms) offset by a comparable amount of new port-0/1 and load work. Not built.")
