"""FLOCK_COMPARE stage 1: arithmetic of the packed-Bizook time ESTIMATE from measured Flock components and micro-benchmarks.
All inputs are MEASUREMENTS copied from the raw logs in evidence/FLOCK_COMPARE/raw/ (names in comments); every output is an
ESTIMATE.  The packed protocol is UNPROVED.  Run: python3 -I -B evidence/FLOCK_COMPARE/estimate.py
"""
import os, re, statistics as st, sys

RAW = os.path.join(os.path.dirname(os.path.abspath(__file__)), "raw")


def runs(f):
    cur, out = None, []
    for l in open(os.path.join(RAW, f), errors="ignore"):
        if l.startswith("##RUN"):
            cur = []; out.append(cur); continue
        if l.startswith("##END"):
            cur = None
        m = re.match(r"\[gap\] \+\s*([\d.]+) ms\s+@\s*([\d.]+) ms\s+(.*)", l)
        if m and cur is not None:
            cur.append((m.group(3).strip(), float(m.group(1)) / 1e3))
    return [r for r in out if r]


PH = {"witness": ["witness: work done"], "commit": ["ntt: deep pass done"],
      "zerocheck": ["zc: round1", "zc: round2", "zc: rounds 3+4", "zc: tail rounds done"],
      "lincheck": ["lincheck: done"], "combine": ["open: combine kernel"], "recursive": ["open: ligerito recursive"]}


def phases(r):
    d = {k: sum(x for n, x in r if any(n.startswith(p) for p in v)) for k, v in PH.items()}
    d["total"] = sum(x for n, x in r)
    return d


rows = {}
for prof, files in (("Secure", ["f18_secure_1.txt", "f18_secure_3.txt"]), ("Fast", ["f18_fast_2.txt", "f18_fast_4.txt"])):
    ds = [phases(r) for f in files for r in runs(f)]
    rows[prof] = ds
pooled = rows["Secure"] + rows["Fast"]
med = {k: st.median(d[k] for d in pooled) for k in PH}
cool_run = min(pooled, key=lambda d: d["total"])
cool = {k: cool_run[k] for k in PH}
print("Flock components, pooled Secure+Fast over %d runs (seconds)" % len(pooled))
for k in PH:
    print("  %-10s median %.3f   fastest-run %.3f" % (k, med[k], cool[k]))
flock_tot = {}
for prof, ds in rows.items():
    flock_tot[prof] = dict(median=st.median(d["total"] for d in ds), cool=min(d["total"] for d in ds))
    print("Flock %s prove_fast (gap marks): median %.3f  fastest %.3f  (n=%d)" % (prof, flock_tot[prof]["median"], flock_tot[prof]["cool"], len(ds)))

# micro-benchmarks (raw/micro_*.txt): cool conditions, quiet machine
NTT_FLOCK_GENERIC = 0.8926          # k=20, 64 lanes, forward_transform_interleaved
NTT_K23_L16 = 2.5424                # k=23, 16 lanes
NTT_K22_L16 = 1.2020                # k=22, 16 lanes
MERKLE_FLOCK = 0.5812               # 2^20 leaves x 1024 B
MERKLE_2_23_256 = 1.3724            # 2^23 leaves x 256 B
MERKLE_2_22_256 = 0.6842            # 2^22 leaves x 256 B
MERKLE_2_23_272 = 3.3861            # measured with salt but unbatched kernel (pessimistic)
MERKLE_2_22_272 = 1.6893
MULADD_NS = 1.887                   # F128 a=a*s+b streaming, 2^25 cells
N = 2 ** 25


def est(basis):
    c = cool if basis == "cool" else med
    drift = 1.0 if basis == "cool" else None
    # production NTT factor from the fastest Flock run: commit - Merkle(micro) = production NTT; generic NTT skips 1 of 20 layers at rate 1/2
    ntt_prod = cool["commit"] - MERKLE_FLOCK
    f_prod = ntt_prod / (NTT_FLOCK_GENERIC * 19 / 20)
    out = {}
    for var, (ntt_raw, k_layers, mer, mer_pess, ker) in {
        "A (level 0 rate 1/4)": (NTT_K23_L16, 22 / 23, MERKLE_2_23_256 * 1.25, MERKLE_2_23_272, 2 ** 22 * 22),
        "B (level 0 rate 1/2)": (NTT_K22_L16, 21 / 22, MERKLE_2_22_256 * 1.25, MERKLE_2_22_272, 2 ** 21 * 22),
    }.items():
        comp = {}
        comp["witness gen + packing (Flock measured)"] = c["witness"]
        comp["LAY-DP column arrangement (2 streaming passes, micro)"] = 2 * (N * MULADD_NS * 1e-9) / 2
        comp["L0 encode (Flock NTT micro x layers x production factor)"] = ntt_raw * k_layers * f_prod
        comp["L0 Merkle, salted leaves (micro, 256B kernel x 5/4)"] = mer
        comp["levels >= 1 encode+Merkle+folds+kernel (counted, micro)"] = 0.50
        comp["zero-check (Flock measured)"] = c["zerocheck"]
        comp["zero-check masks (zlock ratio 97.1/71.2 on Flock zc)"] = c["zerocheck"] * (97.1 / 71.2 - 1)
        comp["lincheck (Flock measured)"] = c["lincheck"]
        comp["lincheck mask (zlock ratio 13.0/5.8 on Flock lc)"] = c["lincheck"] * (13.0 / 5.8 - 1)
        comp["sigma1 dense kernel + link operand (Flock combine + 1 pass)"] = c["combine"] + N * MULADD_NS * 1e-9
        comp["L0 masked folds, 4*K0*15 mul-adds (micro)"] = 4 * 2097152 * 15 * MULADD_NS * 1e-9
        comp["L0 kernel update P-tenc (butterflies x 1.65 ns, micro)"] = ker * 1.65e-9
        comp["fresh pads/masks/salts, link chain, queries, serialization"] = 0.10
        total = sum(comp.values())
        scale = 1.0
        if basis == "median":
            # micro-benchmark-derived rows ran on a quiet cool machine; Flock's median runs drifted. Scale those rows by Flock's median/fastest total.
            scale = None
        out[var] = (comp, total, mer_pess - mer)
    return out


def report(basis):
    print("\n=== basis: %s ===" % basis)
    res = est(basis)
    for var, (comp, total, pess) in res.items():
        micro_rows = [k for k in comp if "micro" in k or "counted" in k or "pads" in k or "zlock" in k and False]
        print("-- Bizook packed %s [ESTIMATE, UNPROVED protocol]" % var)
        for k, v in comp.items():
            print("     %-66s %7.3f s" % (k, v))
        print("     %-66s %7.3f s   (+%.2f s if the unbatched 272-byte-leaf Merkle kernel were used)" % ("TOTAL", total, pess))
        for prof in ("Secure", "Fast"):
            fl = flock_tot[prof]["cool"] if basis == "cool" else flock_tot[prof]["median"]
            r = total / fl
            verdict = "FASTER" if r <= 0.90 else ("SIMILAR" if r < 1.10 else "SLOWER")
            print("     vs Flock %-6s %-6s: Bizook/Flock = %.2f -> %s" % (prof, "(%.2fs)" % fl, r, verdict))


report("cool")
# median basis: Flock rows at their medians; Bizook rows that come from micro-benchmarks scaled by the same drift (Flock median/fastest total, pooled)
drift = st.median(d["total"] for d in pooled) / min(d["total"] for d in pooled)
print("\ndrift factor (pooled median / fastest total) = %.3f" % drift)
r_cool = est("cool")
print("\n=== basis: median (Flock-derived rows at median; micro/counted rows x drift) ===")
rm = est("median")
rc = est("cool")
for var in rm:
    comp_m = rm[var][0]
    total = 0
    for k, v in comp_m.items():
        flock_derived = "Flock measured" in k or "zlock ratio" in k or "Flock combine" in k
        total += v if flock_derived else v * drift
    print("-- Bizook %s median-basis total %.3f s [ESTIMATE]" % (var, total))
    for prof in ("Secure", "Fast"):
        fl = flock_tot[prof]["median"]
        r = total / fl
        print("     vs Flock %-6s (%.2fs): ratio %.2f -> %s" % (prof, fl, r, "FASTER" if r <= .9 else ("SIMILAR" if r < 1.1 else "SLOWER")))
