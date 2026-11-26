"""OPENSIDE_DESIGN: proof size of T44 at level-0 rate 1/2 and rate 2/3 (three cosets), from the SPEC generator shape + the byte model of profile25.py.
[C] generator, [E] byte model.  Packed Bizook UNPROVED.  Run: python3 -B evidence/FLOCK_COMPARE/openside_proofsize.py"""
import sys, math, random, copy
sys.dont_write_bytecode = True
sys.path.insert(0, '.')
import shapes_probe as sp
P = sp.P
Pf, Pc, lam = sp.both(64, 2**25 - 64, 6, 4, 512, 2)          # T44's 64-column full-width profile, level 0 at rate 1/2
st = Pf["stages"]
print("T44 profile [C]: lambda_q %d, t0 %d, later t %s, reads %d" % (lam, st[0]["t"], [s["t"] for s in st[1:]], Pf["reads"]))
def size(Pf, live_cells=44, hash_b=32, salt_b=16, cell_b=16, t0=None, n0_depth=None):
    Q = copy.deepcopy(Pf); s0 = Q["stages"][0]
    if t0: s0["t"] = t0
    if n0_depth: s0["n"] = 2 ** n0_depth
    bm = P.byte_model(Q, hash_bytes=hash_b, salt_bytes=salt_b, cell_bytes=cell_b)
    return bm["bytes"] - (s0["m"] - live_cells) * s0["t"] * cell_b        # only 44 live cells are opened/serialized at level 0
base = size(Pf)
print("rate 1/2, 32-byte hashes, 16-byte salts: %d B" % base)
def t_for(delta, lam=103):
    k = 1
    while (1 - delta) ** k > 2.0 ** -lam: k += 1
    return k
t23 = t_for(1 / 6.0)
print("rate 2/3 (delta = 1/6): t0 = %d (rate 1/2: %d)" % (t23, t_for(0.25)))
r23 = size(Pf, t0=t23, n0_depth=20)
print("rate 2/3, same hash/salt sizes: %d B (+%d)" % (r23, r23 - base))
for hb, sb in ((24, 16), (24, 8), (16, 8)):
    print("  hashes %d B, salts %d B: rate 1/2 %d B, rate 2/3 %d B" % (hb, sb, size(Pf, hash_b=hb, salt_b=sb), size(Pf, hash_b=hb, salt_b=sb, t0=t23, n0_depth=20)))
print("track limit 500,000 B: rate 1/2 base is %s the limit by %d B" % ("OVER" if base > 500000 else "under", abs(base - 500000)))
