"""Kernel sum against the 1.2 s gate and the full ZK-on estimate, Apple flock-core units.  [M] measured in ck_apple_1.txt, [E] estimate.
Packed Bizook, tight layout, zero-column commitment, masked-C opening: UNPROVED.  Run: python3 -B apple_kernel_sum.py"""
M = dict(witness=0.232, zc_with_ab=0.991, commit_off=0.867, commit_on=0.882, ntt_on=0.329, ntt_off=0.386)   # [M] single thread, medians of 7
E = dict(lincheck=0.119 * 0.688)                                      # [E] Apple Flock lincheck x tight cell ratio (not built)
FLOCK = dict(secure=2.076, fast=2.120)                                # fastest single-thread runs (STEP1C)
GATE = 1.2
off = M["witness"] + M["zc_with_ab"] + M["commit_off"] + E["lincheck"]
print("ZK-off kernel sum, as built: witness %.3f + zero-check incl. round-1 AB projection %.3f + commit %.3f + lincheck [E] %.3f = %.3f s  (gate %.1f s: over by %.2f s)" % (M["witness"], M["zc_with_ab"], M["commit_off"], E["lincheck"], off, GATE, off - GATE))
# levers, each [E]: NEON generator 0.09; fused AB arm + zero-check with dead-line skipping (Apple production path scaled 0.656 / 0.708); ZK-style full transform for off-mode commit
lev = dict(neon_generator=M["witness"] - 0.09, fused_ab_zc=M["zc_with_ab"] - (0.358 * 21 / 32 + 0.553 * 0.708), commit_transform=M["commit_off"] - (M["commit_on"] - 0.015 - 0.0))
best_off = off - sum(lev.values())
print("levers [E] (seconds saved): " + ", ".join("%s %.2f" % kv for kv in lev.items()) + " -> best ZK-off kernel sum %.2f s (over the gate by %.2f s)" % (best_off, best_off - GATE))
# ZK-on Bizook-specific rows, counted, Apple-tree units: generic F128 mul-add 1.82 ns (the NEON const-multiplier kernel is slower in a plain loop: 3.05 ns)
MA = 1.82e-9; cells = 88 * 2 ** 18
rows = dict(masks=29724 * MA, sigma1_link=5 * cells * MA, masked_c=1 * cells * MA, l0_folds=4 * (2 ** 19 + 250) * 43 * MA, later_levels=0.080, kernel_blinders=0.017, salts_pads_extra=0.015)
zk_rows = sum(rows.values())
print("ZK-on Bizook-specific rows [counted x measured unit]: " + ", ".join("%s %.3f" % kv for kv in rows.items()) + " = %.3f s" % zk_rows)
for lab, base in (("as built (kernels measured, lincheck [E])", off), ("with the three kernel levers", best_off)):
    t = base + zk_rows
    print("full ZK-on estimate, %-44s %.2f s = %.2f of Flock-Apple Secure, %.2f of Fast  (0.80x thresholds %.2f / %.2f s)" % (lab, t, t / FLOCK["secure"], t / FLOCK["fast"], .8 * FLOCK["secure"], .8 * FLOCK["fast"]))
t = best_off + zk_rows - 0.22
print("... plus rate-2/3 coset lever (-0.22 s [E, reserve lever, unproved extension]): %.2f s = %.2f / %.2f" % (t, t / FLOCK["secure"], t / FLOCK["fast"]))
t2 = best_off + zk_rows - 0.22 - (zk_rows - 0.10)
print("... and open-side rows at the Apple tree's structured-kernel level (0.10 s instead of %.2f, needs non-generic algebra, not built): %.2f s = %.2f / %.2f" % (zk_rows, t2, t2 / FLOCK["secure"], t2 / FLOCK["fast"]))
