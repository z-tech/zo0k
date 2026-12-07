#!/usr/bin/env python3
"""Round 5 T1 carry-save, Gate B: executable counts (layout, coins, proof bytes, security terms, stage budget) and the
counterexample that rules out the "pinned W point" shortcut.  python3 -I -B cs_budget.py

Labels: [M] measured (source given), [C] counted (exact arithmetic from the design), [E] estimate (assumption stated).
Nothing here is a timing of the carry-save design; the stage budget combines incumbent measurements with scaling rules.
"""
import math, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cs_spec import gmul, ginv, mulx

# ------------------------------------------------------------------------------------------------ layout [C]
N = 32
committed_per_comp = 896 + 56 * 4 * (N - 1)          # inputs + 4 x 31 per G
virtual_per_comp = 56 * 2 * (N - 1)                   # W' bits
main_rows_per_quad = 4 * committed_per_comp + 1       # + C0
w_rows_per_quad = 4 * virtual_per_comp
old_committed_per_comp = 896 + 56 * 6 * (N - 1)
print("LAYOUT [C]")
print("  per compression: committed %d (incumbent %d), virtual W' %d; per quadruple: main rows %d of 2^15 = %d, W' rows %d of 2^14 = %d" % (
    committed_per_comp, old_committed_per_comp, virtual_per_comp, main_rows_per_quad, 1 << 15, w_rows_per_quad, 1 << 14))
assert committed_per_comp == 7840 and main_rows_per_quad == 31361 <= 1 << 15 and w_rows_per_quad == 13888 <= 1 << 14
blocks = 1 << 16
z_bits_new, z_bits_old = 2 * blocks * (1 << 14), 3 * blocks * (1 << 14)
print("  committed z: %d bits = 2^31 (incumbent 3 x 2^30 = %d, dummy quarter not committed); L0 body rows B0: 2^19 (incumbent 3 x 2^18)" % (z_bits_new, z_bits_old))
print("  stacked main instance m = 31 (2 live halves, no dummy); W' instance m = 30 (one block of 2^14 W' slots per quadruple)")
# AND-type rows (products) per compression: incumbent 6 x 31 x 56 carry rows; new 4 x 31 x 56 main + 2 x 31 x 56 W'
and_old = 56 * 6 * 31; and_new_main = 56 * 4 * 31; and_new_w = 56 * 2 * 31
print("  product rows per compression: incumbent %d; new %d main + %d W' = %d (unchanged: the zero-check work is redistributed, not removed)" % (
    and_old, and_new_main, and_new_w, and_new_main + and_new_w))

# ------------------------------------------------------------------------------------------------ coins and proof bytes [C]
# incumbent (AG): NCOIN 257 = 158 (AG message) + 3 * 26 (zero-check rounds) + 3 (gadget) + 2 * 9 (lincheck rounds)
inc = 158 + 3 * 26 + 3 + 2 * 9
assert inc == 257
l_main = 25          # m = 31: vh 1 + cb 7 + nb 16 + 1 sub-instance bit
l2_main = 7 + 1      # lincheck: 7 cell bits + 1 sub bit
l_w = 24             # W' instance m = 30: vh 1 + cb 7 + nb 16
new = {
    "main AG message (suffix)": 158,
    "main zero-check rounds 3 x l": 3 * l_main,
    "main gadget (t, u, pi)": 3,
    "main lincheck z part 2 x l2": 2 * l2_main,
    "W' split cell (lincheck W part)": 1,
    "W' block sumcheck (2 claims -> beta*), 16 rounds x 3": 3 * 16,
    "W' in-block sumcheck, 14 rounds x 2": 2 * 14,
    "W' layer AG message (prefix 64 + suffix 158)": 222,
    "W' layer rounds 3 x l_w": 3 * l_w,
    "W' layer gadget (aw, bw)": 3,
    "lincheck 2 (W' rows -> z), 2 x 8": 2 * 8,
}
ncoin = sum(new.values())
print("COINS / FRONT CELLS [C] (every front cell is masked by one coin, incumbent rule)")
for k, v in new.items(): print("  %-55s %4d" % (k, v))
c0rows = math.ceil((ncoin + 1) / 32)
print("  total front cells %d (incumbent %d, +%d = +%d B); carried rows C0ROWS %d (incumbent 9); opened bytes per query unchanged (32 cells per row)" % (
    ncoin, inc, ncoin - inc, 16 * (ncoin - inc), c0rows))
inc_max_measured = 473576
print("  proof: incumbent largest measured %d B [M, logs/final2]; + front cells %d B -> about %d B [E] (< 500,000); L0 Merkle paths shrink slightly with the smaller committed set (not counted)" % (
    inc_max_measured, 16 * (ncoin - inc), inc_max_measured + 16 * (ncoin - inc)))

# ------------------------------------------------------------------------------------------------ security terms [C]
print("SECURITY TERMS ADDED [C] (model ledger of the incumbent: 100.789 bits, dominated by the opening; not a proof)")
terms = {
    "second AG round (W' layer), certificate bound": 2.0 ** -116,
    "W' layer rounds: 24 x 3 / 2^128": 24 * 3 / 2.0 ** 128,
    "W' block + in-block sumchecks: (16 x 2 + 14 x 2) / 2^128": (16 * 2 + 14 * 2) / 2.0 ** 128,
    "lincheck 2: 8 x 2 / 2^128": 8 * 2 / 2.0 ** 128,
    "batching coefficients (alpha, gamma, alpha2, beta2): 4 / 2^128": 4 / 2.0 ** 128,
}
tot = sum(terms.values())
for k, v in terms.items(): print("  %-60s 2^%.1f" % (k, math.log2(v)))
base = 2.0 ** -100.789
print("  total added 2^%.2f; ledger 100.789 -> %.4f bits (model). Open obligations: W' layer ZK masks, C1 embedding with non-identity C, the W'-layer AG round with a NONZERO prefix, and the 2-claims->1 block reduction are argued, not proved." % (
    math.log2(tot), -math.log2(base + tot)))

# ------------------------------------------------------------------------------------------------ pinned-point shortcut: counterexample [C]
# Shortcut: run the lincheck over every W' index bit except the 7 AG-pinned ones (G bits 6..12), let the prover SEND the 128
# partial values V(b), and evaluate them at the fixed pins to get a pinned W' claim for an AG zero-check.  The pins are public
# constants, so the prover can add D with <eq(pins,.), D> = 0 and <cw, D> = delta: the lincheck accepts a shifted value while the
# pinned claim (which the W' layer then verifies honestly) is unchanged.
X = 2
pins = []
xp = X
for _ in range(7):
    pins.append(gmul(xp, ginv(1 ^ xp))); xp = gmul(xp, xp)
eqp = [1]
for p in pins: eqp = [gmul(e, 1 ^ p) for e in eqp] + [gmul(e, p) for e in eqp]
rnd = random.Random(1)
cw = [rnd.getrandbits(128) for _ in range(128)]   # lincheck coefficients on the 128 unbound combinations
V = [rnd.getrandbits(128) for _ in range(128)]    # the true partial values
delta = 0x1234567
# D on coordinates 0, 1: D1 = D0 eq0 / eq1 ; D0 (cw0 + cw1 eq0 / eq1) = delta
r = gmul(eqp[0], ginv(eqp[1]))
D0 = gmul(delta, ginv(cw[0] ^ gmul(cw[1], r))); D1 = gmul(D0, r)
Vp = list(V); Vp[0] ^= D0; Vp[1] ^= D1
dot = lambda a, b: __import__("functools").reduce(lambda acc, xy: acc ^ gmul(xy[0], xy[1]), zip(a, b), 0)
same_pinned = dot(eqp, V) == dot(eqp, Vp)
shifted = dot(cw, Vp) ^ dot(cw, V) == delta
print("PINNED-POINT SHORTCUT [C]: forged partial values keep the pinned W' evaluation (%s) and shift the lincheck sum by delta (%s) -> UNSOUND; the W' claim must stay at a verifier-random point" % (same_pinned, shifted))
assert same_pinned and shifted

# ------------------------------------------------------------------------------------------------ stage budget
print("STAGE BUDGET (ms; incumbent zx6-comb final2 medians [M], new design = scaling rules [E] unless marked)")
inc_stage = dict(generator=32.2 - 14.0, pass1=14.0, transform=29.6, leaves=2.7, zc=58.9, zfold=8.0, tail=2.8, opening=24.4, other=0.6 + 0.4 + 0.2)
print("  incumbent: witness 32.2 (generator ~18.2 + fused pass 1 ~14.0 by difference [E]), commitment transform 29.6, leaves 2.7, zero-check 58.9, z-fold 8.0, tail 2.8, opening 24.4, other 1.2 -> 160.2 [M]")
ag_kernel_3q = 19.3            # [M] AG_KERNEL.md, 16 threads, 3 x 2^30 rows
r1 = ag_kernel_3q              # round one is the AG kernel (C fold runs beside it)
rounds2p = 58.9 - r1           # [E] by difference: rounds 2+ for 3 x 2^30 rows, r-agnostic
pin_ops, rand_extra_ops = 680, 900   # [C] GFNI affine ops per 128-word group: pinned kernel vs added random-weight map (224 slices)
rand_factor = (pin_ops + rand_extra_ops) / pin_ops
rows = [
    # (item, favourable, central, unfavourable, label)
    ("generator (z,a,b + aw,bw,W' = same bytes as z,a,b today)", 0.0, 0.0, 3.0, "E"),
    ("fused pass 1, x 6/9 committed sixteenths", -14.0 / 3, -14.0 / 3, -14.0 / 3, "E"),
    ("commitment transform, x 6/9", -29.6 / 3, -29.6 / 3, -29.6 / 3, "E"),
    ("leaves + trees, x 6/9", -0.9, -0.9, -0.9, "E"),
    ("main zero-check, 2^31 instead of 3 x 2^30 rows", -58.9 / 3, -58.9 / 3, -58.9 / 3 + 2.0, "E"),
    ("W' layer round one at a RANDOM point (AG + prefix + per-group F2-linear map)", r1 / 3 * 1.5, r1 / 3 * rand_factor, r1 / 3 * 3.0, "E/C"),
    ("W' layer rounds 2+ (Flock machinery, r-agnostic), 2^30 rows", rounds2p / 3, rounds2p / 3, rounds2p / 3 + 2.0, "E"),
    ("W' layer fixed cost (sampler, transcript, small rounds)", 0.5, 1.0, 2.0, "E"),
    ("W' passes after the main ZC: F_A/F_C inner products + fold at beta*", 2 * 8.0 / 3, 2 * 8.0 / 3, 2 * 8.0 / 3 * 1.5, "E"),
    ("z folds: 2 accumulators (rho, rho2) over 2^31 bits instead of 1 over 3 x 2^30", 8.0 * 2 / 3 - 8.0, 8.0 * 2 / 3 * 1.25 - 8.0, 8.0 * 2 / 3 * 2 - 8.0, "E"),
    ("round-one C arm: per-slot folds of z and W' at r (same bytes as today's z fold)", 0.0, 0.0, 2.0, "E"),
    ("tail: 3 z claims, 6 transposes, W' sumchecks", 0.5, 1.0, 2.0, "E"),
    ("opening: L0 fold x 2/3, L1 x 2/3 (favourable) or L0 only", -(6.8 + 2.9 + 3.2 + 1.9) / 3, -(6.8 + 1.5) / 3, -6.8 / 3, "E"),
]
tot = [0.0, 0.0, 0.0]
for name, f, c, u, lab in rows:
    print("  %-82s %+6.1f %+6.1f %+6.1f  [%s]" % (name, f, c, u, lab))
    tot = [tot[0] + f, tot[1] + c, tot[2] + u]
print("  %-82s %+6.1f %+6.1f %+6.1f" % ("NET (favourable / central / unfavourable)", *tot))
print("  -> total about %.0f / %.0f / %.0f ms vs incumbent 160.2 [M] and Flock 143.6 [M]; claimed -12 to -16 ms is %s" % (
    160.2 + tot[0], 160.2 + tot[1], 160.2 + tot[2], "outside the central estimate" if tot[1] > -12 else "within it"))
w_layer_c = r1 / 3 * rand_factor + rounds2p / 3 + 1.0
breakeven = w_layer_c - tot[1]
print("  decisive unknown: the W' layer (central %.1f ms). Break-even W' layer cost with the other central items: %.1f ms; central round-one factor %.2fx pinned [C ops]" % (
    w_layer_c, breakeven, rand_factor))

# ------------------------------------------------------------------------------------------------ Gate C: measured anchors
# logs/carry_save/screen4.log and screen5.log (zx7-cs, 16 threads, 11 reps, medians) and ~/zx7-cf/logs/c_fusion/probe-0-*.log (incumbent-identical
# build, FLOCK_ZC_TIMING=1): round one 27.0 ms wall, round 2 16.05 ms, rounds 3+ 15.3 ms for 3 x 2^30 rows.
print("GATE C: MEASURED-ANCHORED BUDGET (ms)")
k_pin, k_rand_full, k_rand_suffix = 6.37, 17.18, 14.13             # [M] screen4: pinned / random prefix+suffix / random suffix-only
fold_unit = 9.83 / 4                                                # [M] one 2^30-bit fold call (2 x 2 calls in 9.83 ms)
z_inc, z_new2 = 7.64, 9.83                                          # [M] incumbent z-fold stub (3 calls) / new two-point z folds (4 calls)
wp_two, wp_one = 4.68, 2.42                                         # [M] W' two-vector pass stand-in / one fold
r2p = (16.05 + 15.3) / 3                                            # [M-scaled] rounds 2+ per 2^30 rows
main_zc = -(27.0 + 16.05 + 15.3) / 3                                # [E from M] main ZC: 2^31 rows, same per-row cost
commit = -14.0 / 3 - 29.6 / 3 - 0.9                                 # [E] 6/9 committed sixteenths
variants = [
    ("as built: suffix-only kernel, W' F-pass (2 vectors) + fold at beta*", k_rand_suffix, wp_two + wp_one),
    ("repair (a): reuse the round-one W' fold at r; W' fold at rho + one line-trick pass", k_rand_suffix, wp_one + wp_two / 2),
    ("repair (a) + MEASURED trimmed kernel (half last chunk, 12.50 ms, screen5.log) [M]", 12.50, wp_one + wp_two / 2),
]
for name, r1w, wpass in variants:
    items = [commit, main_zc, r1w + 0.1 + r2p + 1.0, wpass, z_new2 - z_inc, 1.0, -2.8, 0.0]
    print("  %-90s net %+5.1f ms  (commit %+.1f, main ZC %+.1f, W' layer %+.1f, W' passes %+.1f, z folds %+.1f, tail +1.0, opening -2.8 [E])" % (
        name, sum(items), commit, main_zc, items[2], wpass, z_new2 - z_inc))
print("  rule fixed before measuring: integrate only if the measured-anchored central net is better than -5 ms")

# ------------------------------------------------------------------------------------------------ Gate C completion (worker A2): measured
# Sources (all ms, 16 threads, medians of 11 measured runs):
#   logs/carry_save/gateC_A2/{1..7}-*.log  same-session pipeline screens (Q_WARM=5 FLOCK_ZC_TIMING=1 time 11), order comb, cs2, cs1r,
#       csdef, cs1r, cs2, comb. comb = /work/zx6-comb (incumbent, valid proofs); csdef = zx7-cs with no knob (incumbent-identical);
#       cs2 = CS_LIVE=2 CS_WFOLD=1, cs1r = CS_LIVE=1 CS_RAND=1 (TIMING ONLY, INVALID PROOFS).
#   logs/carry_save/gateC_A2/stage1.log  cs-stage 11: commitments from memory and openings on random data, alternating order.
#   logs/carry_save/gateC_A2/line1.log   cs-line 11: the W' line-trick in-block pass, five table splits, + fold-kernel calibration.
print("GATE C COMPLETION (A2): MEASURED BUDGET (ms) against the same-session incumbent")
inc_zc = (58.8 + 58.9) / 2            # [M] 1-comb, 7-comb: zero-check lockstep + adapter
inc_zf = (7.9 + 8.0) / 2              # [M] z-fold x3
cs2_zc = (45.2 + 45.3) / 2            # [M] 2-cs2, 6-cs2: main ZC on two live halves, round one also folds W' at r (repair (a))
cs2_zf = (20.3 + 20.2) / 2            # [M] 5 folds (z halves at rho and rho2, W' at rho) 12.58 + W' line-trick pass 7.41
cs1_zc = (31.7 + 32.0) / 2            # [M] 3-cs1r, 5-cs1r: W' layer = one 2^30-row instance, r fully random, trimmed random-point kernel
commit_inc, commit_cs = 53.11, 36.93  # [M] stage1.log, from memory (pass 1 not fused into the generator)
open_inc, open_cs = 0.81 + 22.38, 1.17 + 21.89   # [M] stage1.log: kernel build + prove (2 claims nsub 3 / 3 claims nsub 2)
meas = [
    ("level-0 commitment, 6/16 sixteenths, K0 = 2^19 + 341 (from memory)", commit_cs - commit_inc, "M"),
    ("main zero-check, two live halves, incl. round-one W' fold at r", cs2_zc - inc_zc, "M"),
    ("W' layer (2^30 rows, random r, trimmed kernel, rounds 2+)", cs1_zc, "M"),
    ("post-ZC passes: z at rho and rho2, W' at rho, W' line-trick pass (vs incumbent z-fold x3)", cs2_zf - inc_zf, "M"),
    ("opening, nsub 2, three claims (random data)", open_cs - open_inc, "M"),
    ("tail: three z claims, W' in-block sumchecks, lincheck 2", 1.0, "E"),
    ("generator (same bytes as today)", 0.0, "E"),
]
net = 0.0
for name, v, lab in meas:
    print("  %-92s %+6.1f  [%s]" % (name, v, lab)); net += v
print("  %-92s %+6.1f" % ("NET as measured (screens at m = 32 with dummy quarters = upper bounds for those stages)", net))
# favourable corner: every identified screen overstatement removed by a model anchored on the incumbent's measured round split
n23_inc = 2.20                       # [M] incumbent n23 tail round (3 live quarters)
fav = [
    ("main ZC: n23 round at m = 31 = 2/3 of the incumbent's (screen 4.43 includes two dummy quarters)", -(4.43 - n23_inc * 2 / 3)),
    ("W' layer: n23 round at m = 30 = 1/3 of the incumbent's (screen 5.34)", -(5.34 - n23_inc / 3)),
    ("W' layer: no identity-C arm in round one (round one 15.86 -> trimmed kernel alone 12.50)", -(15.86 - 12.50)),
    ("line-trick pass at the incumbent fold kernel's speed (7.41 -> 2.27, line1.log)", -(7.41 - 2.27)),
    ("tail +0.5 instead of +1.0", -0.5),
]
fnet = net
for name, v in fav:
    print("  favourable correction [E from M]: %-95s %+5.1f" % (name, v)); fnet += v
print("  NET favourable corner %+.1f ms; pre-registered bar: better than -5 ms -> %s" % (fnet, "PASS" if fnet < -5 else "FAIL (Gate D not entered)"))
