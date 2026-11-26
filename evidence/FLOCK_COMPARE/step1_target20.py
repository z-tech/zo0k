"""TARGET20 step 1 (e): the tight-layout estimate re-run with the units MEASURED in step 1 (new script; target20_tight.py is untouched).
Imports model.py (units, generator wrapper) read-only.  [M] measured, [N] counted, [E] estimate; packed Bizook, the tight layout and the
zero-column commitment are UNPROVED.   Run: python3 -B evidence/FLOCK_COMPARE/step1_target20.py
"""
import collections, contextlib, importlib.util, io, math, os, sys
sys.dont_write_bytecode = True
D = os.path.dirname(os.path.abspath(__file__)) + "/"
sys.path.insert(0, D)
with contextlib.redirect_stdout(io.StringIO()):
    spec = importlib.util.spec_from_file_location("model", D + "model.py"); M = importlib.util.module_from_spec(spec); spec.loader.exec_module(M)
E1 = M.E1; c = E1.cool; med = E1.med; drift = E1.drift
ff, fs = E1.flock_tot["Fast"]["cool"], E1.flock_tot["Secure"]["cool"]
mf, ms = E1.flock_tot["Fast"]["median"], E1.flock_tot["Secure"]["median"]
BLK = M.BLOCK_NS * 1e-9; MA = M.MULADD_NS * 1e-9; FP = M.F_PROD; COPY = M.MISC["copy_ns_cell"] * 1e-9; XOF = M.MISC["xof_GBps"] * 1e9
M.NTT_NS = collections.defaultdict(lambda: 1.40, M.NTT_NS)    # later-level shapes not measured: 1.40 ns/butterfly (range measured 1.27-1.98)

# ---------------- step-1 measurements (raw/s1*.txt)
# (a) zero-check, synthetic satisfying instance at m = 32, basic prove_packed_padded path, medians of 2 sessions x 7 runs after warm-up:
ZC_15409 = {"r1": 1205.8, "r2": 725.4, "r34": 697.4, "tail": 66.1}        # ms, raw/s1a_*_15409.txt
ZC_11264 = {"r1": 871.6, "r2": 544.2, "r34": 546.4, "tail": 66.5}         # ms, raw/s1a_*_11264.txt
ZC_RATIO_ROUNDS = {k: ZC_11264[k] / ZC_15409[k] for k in ZC_15409}
ZC_RATIO_BASIC = sum(ZC_11264.values()) / sum(ZC_15409.values())            # 0.757 measured
# production path (prove_fast) with useful_bits overridden to 11264 in the r1cs (kernels specialised for 15,409 lose their special cases): fastest-run? medians of 10 runs
ZC_PROD_BASE = 965 + 903 + 786 + 95; ZC_PROD_U = 888 + 730 + 634 + 96       # ms, raw/s1a2_fast_*.txt
ZC_RATIO_PROD = ZC_PROD_U / ZC_PROD_BASE                                    # 0.854 measured (not a valid tight-layout proof; see doc)
# projection: all within-block rounds skip dead rows ideally (live ratio 176/241 per round; the tail (66 ms) does not scale)
ZC_RATIO_ALL_PROJ = (0.7303 * (ZC_15409["r1"] + ZC_15409["r2"] + ZC_15409["r34"]) + ZC_15409["tail"]) / sum(ZC_15409.values())
# (b) level-0 encode, generic interleaved NTT, groups of power-of-two lanes (raw/s1b_untuned.txt, micro2.txt), seconds
ENC_GENERIC = {"T88": 0.424118 + 0.109399 + 0.058508,      # k=19 lanes 64+16+8
               "T44": 0.438095 + 0.118940 + 0.065457,      # k=20 lanes 32+8+4
               "T22": 1.013668}                            # k=21 32 lanes with 10 zero columns (16+4+2 groups cost 1.028 s: slow small groups)
# (b) Merkle, tuned batched kernel measured (raw/s1b_tuned.txt), seconds, salted leaf (salt inside the padding where it fits)
MER_SALT = {"T88": 0.2925 + 0.1354,        # two-chunk leaf: tree(2^19 x 1024 B) + tree(2^19 x 448 B), composed (parent + internal = the 2 internal passes)
            "T44": 0.444881,               # 2^20 leaves x 768 B (704 + 16-byte salt padded to 768)
            "T22": 0.472604}               # 2^21 leaves x 384 B (352 + salt fits the 384-byte padding)
MER_NOSALT = {"T88": 24 * 2 ** 19 * BLK + 0.0, "T44": 0.407441, "T22": 0.472604}
MER_UNTUNED = {"T44": 0.969727, "T88": 0.946375, "T22": 1.028323}        # Flock's unbatched kernel, salted (raw/s1b_untuned.txt)
# (c) witness: Flock standalone generator vs a scalar tight generator (raw/s1c.txt)
GEN_FLOCK, GEN_TIGHT, BYTES_RATIO = 0.1949, 0.2610, 0.688
WIT_FLOCK_PHASE = c["witness"]                                                # 0.986 s in prove_fast (includes generator, round-1 AB inner, prefault)

FLOCK_USED = 15409; TIGHT = 1 + 832 + 56 * 6 * 31
LAYOUTS = {"T88": (88, 19, 7), "T44": (44, 20, 6), "T22": (22, 21, 5)}      # lanes live, log2 n0, mu0 of the full-width profile (128/64/32 columns)

def levels_ge1(Pf):
    rows, _ = M.bizook_time(Pf)
    d = {r["name"]: r["sec"] for r in rows}
    return (M.LAST["enc"] + M.LAST["mer"] + M.LAST["fold_ge1"] + M.LAST["ker_ge1"]), d

def layout(tag, zc_ratio, wit, zk=True, lc_scale=None, merkle="tuned"):
    lanes, logn0, mu0 = LAYOUTS[tag]
    Pf, Pc, lam = M.SP.both(64, 2 ** 25 - 64, mu0, 4, 512, 2)
    st = Pf["stages"]; kappa = st[0]["kappa"]; n0 = 2 ** logn0; Kbody = n0 // 2; K0 = Kbody + (kappa if zk else 0)
    cells = lanes * Kbody
    later, d = levels_ge1(Pf)
    L = M.clog2(K0); k = logn0
    rows = {}
    rows["witness + packing (+ round-1 AB inner, prefault)"] = wit
    rows["column arrangement"] = 2 * cells * COPY
    rows["level-0 encode (measured NTT groups x production factor)"] = ENC_GENERIC[tag] * (L / k) * FP
    rows["leaf interleave copy (non-power-of-two lane groups)"] = cells * COPY
    if merkle == "tuned": rows["level-0 Merkle (measured batched kernel)"] = MER_SALT[tag] if zk else MER_NOSALT[tag]
    else: rows["level-0 Merkle (Flock unbatched kernel, measured)"] = MER_UNTUNED[tag] if zk else MER_NOSALT[tag]
    rows["salts (XOF)"] = (n0 * 16 / XOF) if zk else 0.0
    rows["levels >= 1 (per-shape profile)"] = later
    rows["level-0 folds"] = 4 * K0 * (lanes - 1) * MA
    # level-0 kernel update and blinders/coins: per-shape from the model's rows
    k0 = int(math.log2(st[0]["n"]))
    ker0 = min(st[0]["t"] * (st[0]["K"] + L + 2 * k0), (st[0]["n"] // 2) * L) * 1.4e-9
    rows["kernel update (level 0), blinders, coins"] = ker0 + (d["blinders + W2/G2/G_a encodes + queries/openings + pads/mask coins"] if zk else 0)
    rows["zero-check (Flock phase x measured scale)"] = c["zerocheck"] * zc_ratio
    rows["lincheck"] = c["lincheck"] * (cells / M.N1 if lc_scale is None else lc_scale)
    rows["sigma1 kernel + link operand"] = 5 * cells * MA
    tot = sum(rows.values())
    flock_derived = (rows["witness + packing (+ round-1 AB inner, prefault)"], rows["zero-check (Flock phase x measured scale)"], rows["lincheck"])
    # median basis: Flock-derived rows at median, the rest x drift
    med_tot = (med["witness"] / c["witness"]) * rows["witness + packing (+ round-1 AB inner, prefault)"] + (med["zerocheck"] / c["zerocheck"]) * rows["zero-check (Flock phase x measured scale)"] \
              + (med["lincheck"] / c["lincheck"]) * rows["lincheck"] + (tot - sum(flock_derived)) * drift
    # proof bytes: generator profile, live cells only at level 0, path lengths of the real n0
    pb = M.bytes_of(Pf) - st[0]["t"] * (st[0]["m"] - lanes) * 16
    return dict(rows=rows, tot=tot, med=med_tot, lam=lam, t0=st[0]["t"], margin=(-math.log2(Pf["total"]) - 100, -math.log2(Pc["total"]) - 100), proof=pb, levels=[(s["m"], s["n"], s["K"], s["t"]) for s in st])

def show(tag, label, r):
    print("  %-34s %.3f s (fastest-run)  | vs Fast %.3f (%.1f%% faster), vs Secure %.3f (%.1f%% faster) | median basis %.3f s: vs Fast %.3f, vs Secure %.3f" % (
        label, r["tot"], r["tot"] / ff, 100 * (1 - r["tot"] / ff), r["tot"] / fs, 100 * (1 - r["tot"] / fs), r["med"], r["med"] / mf, r["med"] / ms))

def main():
    print("# step1_target20.py output (units measured in step 1; packed Bizook, tight layout, zero-column commitment UNPROVED)\n")
    print("Zero-check scaling, useful 11,264 / 15,409 [M]: basic path rounds 1 / 2 / 3+4 / tail = %.3f / %.3f / %.3f / %.3f, total %.3f; production path with useful_bits overridden: %.3f; assumption used by target20_tight.py: 0.730; projection (all within-block rounds skip ideally, tail fixed): %.3f [N]" % (
        ZC_RATIO_ROUNDS["r1"], ZC_RATIO_ROUNDS["r2"], ZC_RATIO_ROUNDS["r34"], ZC_RATIO_ROUNDS["tail"], ZC_RATIO_BASIC, ZC_RATIO_PROD, ZC_RATIO_ALL_PROJ))
    results = {}
    for tag in ("T88", "T44", "T22"):
        print("\n## %s: %d live lanes, n0 = 2^%d, full-width profile %d columns" % (tag, LAYOUTS[tag][0], LAYOUTS[tag][1], 2 ** LAYOUTS[tag][2]))
        cen = layout(tag, ZC_RATIO_BASIC, WIT_FLOCK_PHASE)
        results[tag] = cen
        print("  profile [C]: lambda_q %d, t0 %d, margins factor-1 %.2f / column-union %.2f bit, levels %s, proof (live cells) ~%d B [E]" % (cen["lam"], cen["t0"], cen["margin"][0], cen["margin"][1], cen["levels"], cen["proof"]))
        for k, v in cen["rows"].items(): print("      %-62s %.3f" % (k, v))
        print("  scenarios (ZK on):")
        show(tag, "CENTRAL: zc 0.757 [M], witness unchanged", cen)
        show(tag, "zc 0.757, witness x0.688 (bytes)", layout(tag, ZC_RATIO_BASIC, WIT_FLOCK_PHASE * BYTES_RATIO))
        show(tag, "zc 0.757, witness + scalar gen delta", layout(tag, ZC_RATIO_BASIC, WIT_FLOCK_PHASE + (GEN_TIGHT - GEN_FLOCK)))
        show(tag, "zc 0.854 (production kernels), witness unchanged", layout(tag, ZC_RATIO_PROD, WIT_FLOCK_PHASE))
        show(tag, "zc 0.730 as assumed, witness unchanged", layout(tag, 0.730, WIT_FLOCK_PHASE))
        show(tag, "central, lincheck unchanged (0.176)", layout(tag, ZC_RATIO_BASIC, WIT_FLOCK_PHASE, lc_scale=1.0))
        show(tag, "central, Flock's unbatched Merkle kernel", layout(tag, ZC_RATIO_BASIC, WIT_FLOCK_PHASE, merkle="untuned"))
        z = layout(tag, ZC_RATIO_BASIC, WIT_FLOCK_PHASE, zk=False)
        show(tag, "central, ZK OFF", z)
        print("  ZK off saves %.3f s = %.1f%%" % (cen["tot"] - z["tot"], 100 * (cen["tot"] - z["tot"]) / cen["tot"]))
        worst = layout(tag, ZC_RATIO_PROD, WIT_FLOCK_PHASE + (GEN_TIGHT - GEN_FLOCK), lc_scale=1.0)
        show(tag, "PESSIMISTIC (zc 0.854, scalar gen, lc 1.0)", worst)
    print("\n## Flock re-arithmetized with the same tight circuit but its own 2^25-cell commitment layout [E]")
    for lab, zr, w in (("zc 0.757 [M], witness unchanged", ZC_RATIO_BASIC, 1.0), ("zc 0.757, witness x0.688", ZC_RATIO_BASIC, BYTES_RATIO), ("zc 0.854, witness unchanged", ZC_RATIO_PROD, 1.0)):
        fl = ff - c["zerocheck"] * (1 - zr) - c["witness"] * (1 - w)
        fl_s = fs - c["zerocheck"] * (1 - zr) - c["witness"] * (1 - w)
        print("  %-34s Flock Fast with tight circuit %.3f s (%.1f%% below Flock Fast), Flock Secure %.3f s" % (lab, fl, 100 * (1 - fl / ff), fl_s))
    print("\n## Best layout versus 0.80x (fastest-run basis thresholds: Fast %.2f s, Secure %.2f s; median-basis: Fast %.2f s, Secure %.2f s)" % (0.8 * ff, 0.8 * fs, 0.8 * mf, 0.8 * ms))
    for tag, r in results.items():
        print("  %s central %.3f s: Fast ratio %.3f, Secure ratio %.3f -> %s; median basis Fast %.3f Secure %.3f" % (tag, r["tot"], r["tot"] / ff, r["tot"] / fs,
              "within 0.80 on both" if max(r["tot"] / ff, r["tot"] / fs) <= 0.8 else "NOT within 0.80 on both", r["med"] / mf, r["med"] / ms))

if __name__ == "__main__":
    main()
