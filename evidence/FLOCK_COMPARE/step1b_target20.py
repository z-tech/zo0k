"""STEP 1b (3): the TARGET20 estimate re-run for T44 and T88 with the witness-phase decomposition and the 163-row lever.
New script; imports step1_target20.py (units, layout()) unchanged.  [M] measured, [N] counted, [E] estimate, [P] projection.
Packed Bizook, the tight layout and the zero-column commitment are UNPROVED.   Run: python3 -B evidence/FLOCK_COMPARE/step1b_target20.py
"""
import contextlib, importlib.util, io, os, re, statistics as st, sys, glob
sys.dont_write_bytecode = True
D = os.path.dirname(os.path.abspath(__file__)) + "/"
sys.path.insert(0, D)
with contextlib.redirect_stdout(io.StringIO()):
    spec = importlib.util.spec_from_file_location("s1t", D + "step1_target20.py"); S1 = importlib.util.module_from_spec(spec); spec.loader.exec_module(S1)
M = S1.M; c = S1.c; ff, fs, mf, ms = S1.ff, S1.fs, S1.mf, S1.ms; drift = S1.drift

# ---- (1) witness phase decomposition, raw/s1b_wd_fast*.txt ([wd] lines from the instrumented scratch copy; per-block Instant overhead included)
rows = []
for f in sorted(glob.glob(D + "raw/s1b_wd_fast*.txt")):
    for l in open(f):
        m = re.match(r"\[wd\] total ([\d.]+) ms \| setup\(takes\+ab_inner take\) ([\d.]+) \| build ([\d.]+) \| round1-AB-projection ([\d.]+) \| NT copy z,a,b,ab ([\d.]+)", l)
        if m: rows.append(tuple(map(float, m.groups())))
tot_m = st.median(r[0] for r in rows)
b_m, p_m, c_m = (st.median(r[i] for r in rows) for i in (2, 3, 4))
fB, fP, fC = (st.median(r[i] / r[0] for r in rows) for i in (2, 3, 4))
fO = 1 - fB - fP - fC
print("# step1b_target20.py (packed Bizook, tight layout, zero-column commitment UNPROVED)\n")
print("## 1. Witness phase of prove_fast (aarch64, single thread, 2^18 blocks): %d prove calls, median total %.0f ms [M]" % (len(rows), tot_m))
print("   scalar block builder %.0f ms (%.1f%%) | challenge-independent round-1 AB projection %.0f ms (%.1f%%) | NT copy of z,a,b,ab %.0f ms (%.1f%%; 32-370 ms, memory-bound, noisy) | other %.1f%%" % (b_m, 100 * fB, p_m, 100 * fP, c_m, 100 * fC, 100 * fO))
print("   codeword prefault: none in this phase (single thread: prefault_codeword_during_with_resident returns generate(None), commit.rs:1560); takes/ab_inner allocation 0.1 ms")
WIT = c["witness"]
def wit(sP, sC, sB=1.0): return WIT * (fB * sB + fP * sP + fC * sC + fO)
rows176, lines176, lines163 = 176 / 256, 22 / 32, 21 / 32
W = {"shipped projection (no dead-row skip), copy x0.6875": wit(1.0, rows176),
     "projection skips dead 64-B lines (22/32), copy x0.6875": wit(lines176, rows176),
     "projection skips dead lines, lever 163 rows (21/32), copy x0.6875": wit(lines163, rows176),
     "ideal row-proportional (0.6875 everywhere incl. builder)": wit(rows176, rows176, rows176)}
print("   scaling [N]: builder ~ block count (compress compute); projection ~ 64-byte lines scanned (shipped code scans all 32 lines of a 2,048-byte block: no padding skip, precompute_round1_ab_inner_windows takes no PaddingSpec); copy ~ bytes written (176/256 rows = 0.6875)")
for k, v in W.items(): print("   witness phase, %-70s %.3f s (Flock phase 0.986 s)" % (k, v))

# ---- (2) lever measurements
ZC15409 = 2690.9; ZC11264 = 2073.5 if False else (859.9 + 538.9 + 541.0 + 65.8); ZC10432 = 819.8 + 506.1 + 513.5 + 65.5     # ms, raw/s1b_zc_*, medians of 2 sessions x 7
R11264 = ZC11264 / ZC15409; R10432 = ZC10432 / ZC15409
print("\n## 2. Zero-check, basic path, same session: useful 15,409 %.0f ms | 11,264 %.0f ms (ratio %.3f) | 10,432 %.0f ms (ratio %.3f; ideal 163/241 = 0.676; 10,432/11,264 = %.3f) [M]" % (ZC15409, ZC11264, R11264, ZC10432, R10432, ZC10432 / ZC11264))
print("   rounds 1 / 2 / 3+4 / tail ratio vs 15,409: %.3f / %.3f / %.3f / %.3f" % (819.8 / 1205.4, 506.1 / 724.6, 513.5 / 695.1, 1.0))
R_PROD_LEVER = S1.ZC_RATIO_PROD * R10432 / S1.ZC_RATIO_BASIC
CCLAIM = lambda cells: 1 * cells * S1.MA          # extra masked-C claim: one more N-cell mul-add pass in the opening kernel [N]

def row(tag, label, zc, w, lever):
    r = S1.layout(tag, zc, w)
    extra = CCLAIM(S1.LAYOUTS[tag][0] * 2 ** (S1.LAYOUTS[tag][1] - 1)) if lever else 0.0
    return dict(tot=r["tot"] + extra, med=r["med"] + extra * drift, extra=extra, r=r)
def show(label, r):
    print("  %-62s %.3f s | vs Fast %.3f (%.1f%% faster), vs Secure %.3f | median basis %.3f s: vs Fast %.3f, vs Secure %.3f%s" % (
        label, r["tot"], r["tot"] / ff, 100 * (1 - r["tot"] / ff), r["tot"] / fs, r["med"], r["med"] / mf, r["med"] / ms,
        "  [extra masked-C claim %.3f s]" % r["extra"] if r["extra"] else ""))

print("\n## 3. Estimates, ZK on. Thresholds 0.80x: fastest-run basis Fast %.2f s / Secure %.2f s; median basis Fast %.2f s / Secure %.2f s" % (0.8 * ff, 0.8 * fs, 0.8 * mf, 0.8 * ms))
for tag in ("T44", "T88"):
    print("\n### %s (committed 176 rows = 88 cells per block)" % tag)
    show("step-1 central (zc 0.753, witness 0.986 unchanged)", row(tag, "", S1.ZC_RATIO_BASIC, WIT, False))
    show("NO lever, witness decomposed (proj skips lines, 0.6875), zc 0.753", row(tag, "", S1.ZC_RATIO_BASIC, W["projection skips dead 64-B lines (22/32), copy x0.6875"], False))
    show("NO lever, shipped projection (no skip), zc 0.753", row(tag, "", S1.ZC_RATIO_BASIC, W["shipped projection (no dead-row skip), copy x0.6875"], False))
    print("  -- with the 163-row lever (zero-check ratio %.3f [M]; masked-C claim added [N]) --" % R10432)
    show("LEVER central: proj skips lines (21/32), zc %.3f" % R10432, row(tag, "", R10432, W["projection skips dead lines, lever 163 rows (21/32), copy x0.6875"], True))
    show("LEVER, shipped projection (no skip), zc %.3f" % R10432, row(tag, "", R10432, W["shipped projection (no dead-row skip), copy x0.6875"], True))
    show("LEVER, witness 0.986 unchanged, zc %.3f" % R10432, row(tag, "", R10432, WIT, True))
    show("LEVER, zc production-fallback [P] %.3f, proj skips lines" % R_PROD_LEVER, row(tag, "", R_PROD_LEVER, W["projection skips dead lines, lever 163 rows (21/32), copy x0.6875"], True))
    show("LEVER, ideal row-proportional witness (0.6875 incl builder)", row(tag, "", R10432, W["ideal row-proportional (0.6875 everywhere incl. builder)"], True))
    # pessimistic corner: shipped projection, production-fallback zero-check, lincheck unchanged, untuned Merkle
    r = S1.layout(tag, R_PROD_LEVER, W["shipped projection (no dead-row skip), copy x0.6875"], lc_scale=1.0, merkle="untuned")
    ex = CCLAIM(S1.LAYOUTS[tag][0] * 2 ** (S1.LAYOUTS[tag][1] - 1))
    show("LEVER PESSIMISTIC corner (shipped proj, zc fallback, lc 1.0, Flock's Merkle kernel)", dict(tot=r["tot"] + ex, med=r["med"] + ex * drift, extra=ex))
    z = S1.layout(tag, R10432, W["projection skips dead lines, lever 163 rows (21/32), copy x0.6875"], zk=False)
    show("LEVER central, ZK OFF", dict(tot=z["tot"] + ex, med=z["med"] + ex * drift, extra=ex))

print("\n## 4. Hypothetical Flock Fast re-arithmetized with the same tight circuit, own 2^25-cell commitment layout [E]")
for lab, zr in (("no lever, zc 0.753", S1.ZC_RATIO_BASIC), ("163-row lever, zc %.3f" % R10432, R10432)):
    for wl, w in (("witness 0.986 unchanged", WIT), ("witness decomposed (proj lines 22/32, copy .6875)", W["projection skips dead 64-B lines (22/32), copy x0.6875"])):
        fl = ff - c["zerocheck"] * (1 - zr) - (WIT - w)
        print("  %-26s %-52s %.3f s (%.1f%% below Flock Fast)" % (lab, wl, fl, 100 * (1 - fl / ff)))
