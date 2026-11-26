"""lever2 summary: open-side rows measured by rust/bizook-pk (src/open_*.rs); [M] measured this session (machine ~14% slower than the
recorded 1.82 ns mul-add: calibration 2.075 ns), [E] estimate/counted.  Packed Bizook, tight layout, C claim UNPROVED.  Run: python3 -B lever2_sum.py"""
cal = 1.82 / 2.075     # scale measured seconds to the recorded quiet-machine unit
m = dict(S4_gram_messages=0.0005, S5_fold_witness=0.0177, S6_folded_kernel_1claim=0.0023, S6_folded_kernel_2claims=0.0056, later_level_folds=0.0051)
s7 = 1.05e7 * 1.4e-9          # [E] transposed encode, counted butterflies x 1.4 ns (not built)
s8 = 0.08                     # [E] levels>=1 encode+Merkle+salts, STEP1B counted row (NTT/Merkle, not this lever)
free = m["S4_gram_messages"] + m["S5_fold_witness"] + m["S6_folded_kernel_2claims"] + m["later_level_folds"] + s7
print("open-side kernels, statistics form, statistic supplied by the front end (C as 3rd lincheck matrix, or pinned zero-check challenge):")
print("  S4 %.4f + S5 %.4f + S6(2 claims) %.4f + later folds %.4f + S7 [E] %.4f = %.3f s measured-scale, %.3f s at recorded unit  (target 0.10 s without S8; current charge 0.53 s)" % (m["S4_gram_messages"], m["S5_fold_witness"], m["S6_folded_kernel_2claims"], m["later_level_folds"], s7, free, free * cal))
print("  + S8 levels>=1 encode/Merkle [E 0.08] -> %.3f s  (design figure 0.17 s)" % (free + s8))
for lab, a in (("own four-Russians (measured 0.447)", 0.447), ("Flock fold_1b kernel (measured 0.327)", 0.327)):
    print("non-pinned C statistic, %s: open side %.3f s excl. S8, %.3f s incl. S8" % (lab, free + a, free + a + s8))
dense_sigma = 0.0887
print("dense fallback (no statistics): dense sigma1 table kernel 0.089 s/claim (x2 claims ~0.18) + dense folds (90M mul-adds generic ~0.19 s) -> about 0.4 s, i.e. no gain over the 0.53 s charge")
print("lincheck on the tight XOR DAG (58,922 gates): z-fold 0.146 [M own NEON tile-8 kernel] + DAG adjoint 0.00015 [M] (+ stripe packing 0.174 [M] if the witness generator does not emit the stripe layout); step-1c estimate 0.082 (needs the crate-private Apple tiled kernel)")
