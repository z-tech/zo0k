# Estimate: packed Bizook with a TIGHT BLOCK LAYOUT (commit only the irreducible slots of each BLAKE3 block).
# Uses the units and profile generator of evidence/FLOCK_COMPARE/model.py (read-only import). Author: session bizook-3b.
# NOT reviewed. Packed Bizook is unproved; the tight layout and the denser circuit are additional unproved changes.
import importlib.util, sys, math
sys.dont_write_bytecode = True
D = "/Users/zitek/Documents/GitHub/bizook/evidence/FLOCK_COMPARE/"
sys.path.insert(0, D)
spec = importlib.util.spec_from_file_location("model", D + "model.py"); M = importlib.util.module_from_spec(spec); spec.loader.exec_module(M)
E1 = M.E1; c = E1.cool
fs, ff = E1.flock_tot["Secure"]["cool"], E1.flock_tot["Fast"]["cool"]
ms, mf = E1.flock_tot["Secure"]["median"], E1.flock_tot["Fast"]["median"]
BLK = M.BLOCK_NS * 1e-9; MA = M.MULADD_NS * 1e-9; FP = M.F_PROD
# Flock's BLAKE3 block (blake3.rs module docs): 16,384 slots; 15,409 used = 1 const + 896 inputs + 56 G x (186 carry + 64 lin-id) + 512 outputs
FLOCK_USED = 1 + 896 + 56 * 250 + 512
CARRY = 56 * 6 * 31
tight_bits = 1 + 832 + CARRY                 # const + cv(256) + m(512) + counter(64) + carries; block_len and flags folded into constants
rows_flock = -(-FLOCK_USED // 64)            # post-skip 64-bit rows per block that Flock's zero-check does not skip (241)
rows_tight = -(-tight_bits // 64)
cells_tight = -(-tight_bits // 128)
print("Flock block: %d used slots of 16384 -> %d live 64-bit rows of 256, 128 packed cells committed" % (FLOCK_USED, rows_flock))
print("Tight block: %d irreducible slots (%d carries + 833 inputs/const) -> %d live rows, %d packed cells" % (tight_bits, CARRY, rows_tight, cells_tight))
Pf, Pc, lam = M.prof(6, 4, 2)                # the model's 64-column, rate-1/2 profile: used for t0, later levels, budget
st = Pf["stages"]; t0 = st[0]["t"]
rows_ref, tot_ref = M.bizook_time(Pf)
ref = {r["name"]: r["sec"] for r in rows_ref}
later = sum(v for k, v in ref.items() if k.startswith("levels >= 1"))
bytes_ref = M.bytes_of(Pf)
print("reference (model, 64 full columns, rate 1/2): %.3f s, %d B, t0=%d, lambda_q=%d" % (tot_ref, bytes_ref, t0, lam))
def layout(lanes, logn0, wit_scale, zk=True, label=""):
    n0 = 2 ** logn0; Kbody = n0 // 2; K0 = Kbody + (st[0]["kappa"] if zk else 0)
    cells = lanes * Kbody
    L = M.clog2(K0)
    ntt = M.NTT_NS[(logn0, 64)] if (logn0, 64) in M.NTT_NS else 1.31
    rows = {}
    rows["witness generation + packing"] = c["witness"] * wit_scale
    rows["column arrangement"] = 2 * cells * M.MISC["copy_ns_cell"] * 1e-9
    rows["level-0 encode"] = lanes * (n0 // 2) * L * ntt * FP * 1e-9
    leafblocks = (lanes * 16 + 63) // 64
    rows["level-0 Merkle"] = (n0 * (leafblocks + (1 if zk else 0)) + n0 - 1) * BLK
    rows["salts"] = (n0 * 16 / (M.MISC["xof_GBps"] * 1e9)) if zk else 0.0
    rows["levels >= 1 (from the reference profile)"] = later
    rows["level-0 folds"] = 4 * K0 * (lanes - 1) * MA
    rows["kernel updates, blinders, coins"] = ref["kernel updates P-tenc, all levels"] + (ref["blinders + W2/G2/G_a encodes + queries/openings + pads/mask coins"] if zk else 0)
    rows["zero-check"] = c["zerocheck"] * rows_tight / rows_flock
    rows["lincheck"] = c["lincheck"] * cells / M.N1
    rows["sigma1 kernel + link operand"] = 5 * cells * MA
    tot = sum(rows.values())
    # proof bytes: reference profile with its level-0 rows (64 cells) replaced by `lanes` cells, path length adjusted
    b = bytes_ref + t0 * (lanes - 64) * 16 + t0 * 32 * (logn0 - 20)
    print("\n%s: %d lanes x 2^%d (rate 1/2), witness scale %.2f, ZK %s" % (label, lanes, logn0 - 1, wit_scale, "on" if zk else "OFF"))
    for k, v in rows.items(): print("    %-45s %.3f" % (k, v))
    print("    TOTAL %.3f s   vs Flock Fast %.3f -> %.3f (%.1f%% faster)   vs Flock Secure %.3f -> %.3f (%.1f%% faster)   proof ~%d KB" % (
        tot, ff, tot / ff, 100 * (1 - tot / ff), fs, tot / fs, 100 * (1 - tot / fs), b // 1000))
    return tot
frac = rows_tight / rows_flock
for lanes, logn0, lab in ((cells_tight, 19, "T88"), (cells_tight // 2, 20, "T44"), (cells_tight // 4, 21, "T22")):
    a = layout(lanes, logn0, frac, True, lab + " witness scales with slots")
    b = layout(lanes, logn0, 1.0, True, lab + " witness unchanged (pessimistic)")
    z = layout(lanes, logn0, frac, False, lab + " ZK off")
    print("  %s: ZK off saves %.3f s = %.1f%%" % (lab, a - z, 100 * (a - z) / a))
# What a re-arithmetized Flock could do without changing its commitment layout (zero-check and witness scale; commit does not)
fl = ff - c["zerocheck"] * (1 - frac) - c["witness"] * (1 - frac)
print("\nHypothetical Flock Fast with the tight circuit but its own 2^25-cell commitment: %.3f s (zero-check and witness scaled by %.3f)" % (fl, frac))
