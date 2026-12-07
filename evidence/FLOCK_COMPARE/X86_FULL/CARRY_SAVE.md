# T1 carry-save BLAKE3 circuit (Round 5, worker A)

Status (2026-11-30, 17:15 UTC, worker A2): Gate A PASSED; Gate B COMPLETE; Gate C COMPLETED and FAILED: the measured stage screens
on the real dimensions give a net of +15.2 ms against the same-session incumbent (favourable corner with every identified screen
overstatement removed: -1.3 ms) against the pre-registered bar of -5 ms. Gate D was NOT entered (gate rule). The carry-save
candidate is REJECTED within this mechanism; see "Gate C completion (A2)" for the failing stages and the reproduction commands.
The earlier decisive-stage screen (-5.7 ms, below) is SUPERSEDED: it rested on scaled estimates that the measurements contradict.
Labels: [M] measured, [C] counted (exact arithmetic or executed check), [E] estimate. Nothing here is proved; the protocol is a
prototype design. Sources: `src/carry_save/`; logs: `logs/carry_save/`.

## Gate A: scalar specification and adversarial equivalence (PASSED, [C])

Artifact: `src/carry_save/cs_spec.py` (sha256 acd0319c...), log `logs/carry_save/gateA.log` (`RESULT: PASS`, 134 s).

### Specification (word width n; BLAKE3 n = 32; bits LSB first)

Merged addition u = x + y + m (mod 2^n), x, y, m words of GF(2)-linear forms in the committed z:
- S_i = x_i + y_i + m_i (linear).
- Virtual layer (never committed), pure-product form chosen in Gate B: W'_i = (x_i + m_i)(y_i + m_i), i < n-1.
  The majority is W_i = W'_i + m_i (exact linear substitution, no Boolean identity at challenge points).
- Committed: u_1 .. u_{n-1} (31 bits). Derived: u_0 = S_0.
- Carries of S + (W << 1): c_0 = c_1 = 0, c_{i+1} = maj(S_i, W_{i-1}, c_i); c_i = u_i + S_i + W_{i-1} is linear in (z, W').
- Rows (n-1 = 31, each owned by one committed bit; C = identity on the owner + a linear extra D):
  - boundary, owner u_1: A = 0, B = 0, C = u_1 + S_1 + m_0 + W'_0 (forces c_1 = 0);
  - carry i = 1..n-2, owner u_{i+1}: A = u_i + m_{i-1} + W'_{i-1}, B = u_i + S_i,
    C = u_{i+1} + u_i + S_{i+1} + S_i + m_i + m_{i-1} + W'_i + W'_{i-1}.
- W' layer rows: Aw = x_i + m_i, Bw = y_i + m_i, Mw = 0.
- Two-operand additions (c + d) unchanged from the incumbent (q encoding, C = identity). Identity/const/padding rows unchanged.
- Per G: 124 committed, 62 virtual, 124 main rows, 62 W' rows. Per compression: 7,840 committed (896 inputs + 6,944),
  3,472 virtual; nnz per compression: A_z 1.39 M, A_W' 3,360, B_z 4.51 M, C_z 4.33 M (non-identity on 3,472 rows), C_W' 6,832.

### Checks (all PASS)
- A1 exhaustive widths 1..6 (n <= 5: every u enumerated; n = 6: triangular solve): with W bound, exactly one accepted u per
  (x, y, m), equal to x+y+m mod 2^n. With W free (main rows only) wrong sums ARE accepted (64 / 1,536 / 28,672 at n = 2/3/4):
  the virtual layer is load-bearing. Mutations no-boundary, wrong-shift, C-without-W_{i-1}, W-without-+m, u_0 = x_0 each
  reject an honest witness or accept a wrong sum.
- A2 32-bit: 6,101 triples (16^3 carry-chain edge values, 2,000 random, 5 long chains): unique solution = true sum; all
  189,131 single committed-bit flips caught; all single W flips caught by the main rows; the fake adder (W' != maj,
  u' = S + 2W') satisfies EVERY main row in 12,202/12,202 cases and is rejected only by the W layer.
- A3 full compression n = 32: BLAKE3("") known answer from the reference and from the circuit's output forms; 24 random
  compressions: 0 row violations, outputs = independent reference, W layer = reference W, circuit-driven witness = witness
  written from the documented slot formula; 60 random single-bit flips caught; a fake adder inside G 17 keeps all 7,841 main
  rows satisfied, gives wrong outputs, and is caught only by the W layer. A3b: the pure-product form passes the same checks.
- A4 two-layer protocol over GF(2^128) (plain sumchecks, Fiat-Shamir, no masks/AG/PCS; the committed z is evaluated
  directly): main zero-check (c claim at the zero-check point r, a/b at rho, as C1), lincheck over v = (z, W) split into
  z and W parts, W reduced to one point, W-layer sumcheck, lincheck 2 to z. n = 8 x 4 blocks (both forms) and n = 32 x 2
  blocks: honest ACCEPT; bad sum, fake W, wrong shift, boundary violation, junk in an unused W slot, input flip, c-claim lie,
  split lie, W-claim lie, layer-claim lie each REJECTED by a named check (fake W and unused-W junk only by the W layer).

What Gate A does not show: soundness of the full protocol with AG, masks, statistics and the opening; it validates the
circuit and the layer algebra and that the virtual layer must be bound by its own sumcheck.

## Gate B: complete design and executable counts (COMPLETE; [C] counts, [E] budget)

Artifact: `src/carry_save/cs_budget.py`, log `logs/carry_save/gateB_budget.log`.

### Layout [C]
- Quadruple block i (2^16 blocks). Main instance: 2^15 slots = 2 sub-blocks k of 2^14. Sub-block k holds compressions 2k, 2k+1:
  local column l (1..7,840) of compression 2k+c' at slot 1 + 7,840 c' + (l - 1); slot 0 of sub-block 0 = C0 (the one pinned
  constant per quadruple), slot 0 of sub-block 1 and slots 15,681..16,383 = zero rows (A = 0, B = {C0}, C = z). 31,361/32,768 used.
  Stacked main instance m = 31 (G bits: 0..5 skip, 6..12 AG pins, 13 cell bit 6, 14..29 block, 30 sub-block). No dummy quarter.
- W' instance: one block of 2^14 W' slots per quadruple, compression c at 3,472 c + w; 13,888/16,384 used, rest W' = 0
  (Aw = Bw = 0). m = 30. Generator outputs: z, a, b (2^31 bits each) and aw, bw, W' (2^30 bits each) = 1,152 MiB, the
  same bytes as today's z, a, b over three quarters.
- Committed: z = 2^31 bits, L0 body B0 = 2^19 rows x 32 lanes (geometry nsub 2, 16 block bits, hrows 4). K0 = 2^19 + 320 +
  C0ROWS. Retune: commit sixteenths 10..15 of the 2^21 domain (6/16 instead of 9/16) keeps the rate (~0.67) and the query
  counts; transform and leaves scale by 6/9 [E].

### Protocol (transcript order)
1. Main zero-check over 2^31 rows, AG round one (pins unchanged, C1 prefix embedding), tables a (contains W'), b (z only).
   The C arm, beside the AG kernel, folds z AND W' per slot at the block part of r (P-independent); after the curve point
   P: vc = <C_z^T e_c, z_r> + <C_W'^T e_c, W'_r>, e_c = psi_0..63(P) x eq(r_in) (non-identity C: see contract below).
2. Lincheck 1 over v = (z, W'): alpha a(rho^) + b(rho^) + gamma c(c^) + beta pin. z part: z folded at rho_blk (deferred to
   step 5) and at r_blk (from step 1); W' part sent as one split cell.
3. W' reduction: one pass computes F_A(blk) = <cA_W', W'(blk,.)>, F_C(blk) = <cC_W', W'(blk,.)>; a 16-round block sumcheck of
   eq(rho_blk) F_A + gamma eq(r_blk) F_C gives beta*; one pass folds W' at beta*; a 14-round in-block sumcheck gives p_in.
   Claim: W'~(p_in, beta*) at a VERIFIER-RANDOM point.
4. W' layer: sum_x eq(p, x) aw(x) bw(x) = W'~(p), AG round one with a nonzero prefix (64 prefix + 158 suffix cells, masked),
   group weights w_g = eq(p_rest) and in-group weights eq(p_6..12, j) (random, NOT the pins), rounds 2+ by Flock's machinery
   (r-agnostic). Claims aw, bw at rho2^.
5. One z pass with two accumulators (rho_blk, rho2_blk); lincheck 2 (alpha2 Aw + beta2 Bw -> z); three z statistics
   (rho_blk, r_blk, rho2_blk) and the link chain with three claims; opening with three L0 claims.

The W' point cannot be pinned: `cs_budget.py` builds a forgery against the shortcut "leave the 7 AG bits unbound, send the
128 partial values, evaluate them at the pins": the forged values keep the pinned evaluation and shift the lincheck sum (PASS of
the counterexample). Pins are sound only for zero-checks of Boolean residuals. Hence step 4 cannot use the pinned AG kernel.

### Counts [C]
- Product rows per compression unchanged: 10,416 (6,944 main + 3,472 W'). The zero-check work is redistributed, not removed.
- Front cells / coins 642 (incumbent 257): +385 cells = +6,160 B; C0ROWS 21 (incumbent 9). Proof about 479.7 KB [E] (< 500,000).
- Security (model, added terms): second AG round 2^-116, sumcheck rounds about 2^-121.8 .. 2^-126; total added 2^-115.95;
  ledger 100.789 -> 100.789 bits (model). OPEN, not proved: ZK masks of the W' layer, C1 embedding with non-identity C, the
  AG round with a nonzero prefix, the 2-claims-to-1 block reduction, and everything already open for the incumbent.

### Stage budget (ms; incumbent final2 medians [M], scaling [E]); favourable / central / unfavourable
(Pre-measurement estimate; SUPERSEDED by the measured-anchored Gate C budget below. Gate C also changes step 3 by repair (a):
the round-one C arm already folds W' at r, so after the main zero-check only a W' fold at rho and one line-trick pass are needed.)
Commitment and opening shrink with 2/3 of the committed bits: pass 1 -4.7, transform -9.9, leaves -0.9, opening -4.9/-2.8/-2.3.
Main zero-check -19.6 (1/3 fewer rows). Added: W' layer round one at a random point +9.7/+14.9/+19.3 (counted GFNI ops:
2.32x the pinned kernel per row), W' rounds 2+ +13.2, fixed +1, W' passes +5.3, z folds -2.7/-1.3/+2.7, tail +1.
**NET -13.5 / -3.7 / +18.8 ms -> about 147 / 157 / 179 ms.** The claimed -12 to -16 ms is reached only in the favourable
corner. Decisive unknown: the W' layer (central 29.1 ms; break-even 32.8 ms).

## C-map contract (for worker B / T3; fixed by Gate B)

Applies ONLY to the carry-save circuit; the incumbent's C = I is unchanged.
- v = (z, W'): z committed (2^31 bits), W' virtual (2^30 bits, W' = (x+m)(y+m) per W' row). Per main row (owner slot o):
  - identity input row: A = {o}, B = {C0}, C = {o}; const: A = B = C = {C0}; zero row: A = 0, B = {C0}, C = {o};
  - two-operand carry row (owner q_i): A = x_i + cin_i, B = y_i + cin_i, C = {o} (identity);
  - merged boundary (owner u_1): A = 0, B = 0, C = {o} + S_1 + m_0 + W'_0;
  - merged carry i (owner u_{i+1}): A = u_i + m_{i-1} + W'_{i-1}, B = u_i + S_i,
    C = {o} + u_i + S_{i+1} + S_i + m_i + m_{i-1} + W'_i + W'_{i-1}.
  So C = I + D, D nonzero on 3,472 of 7,841 rows per compression; A has a W' term (one per merged carry row); B is z-only.
- Honest tables: c = a AND b bitwise (no separate c table is needed by the prover).
- The C arm needs, at the zero-check point r (C1: psi_0..63(P) on the skip bits, eq on the rest): PER-SLOT block folds of z
  and of W' at r_blk (not the incumbent's 64-bank capture), then vc = <C_z^T e_c, z_r> + <C_W'^T e_c, W'_r>. The C claim
  therefore touches TWO witness objects (z at (r_blk, .) and W' at (r_blk, .)), and a z point and a W' point at r_blk.
- Witness evaluation points of z: rho_blk (A, B), r_blk (C), rho2_blk (W' layer A_w, B_w); of W': rho_blk (A), r_blk (C),
  reduced to one random point beta*.
- Identity-C fusion assumptions of the incumbent (C claim = z statistic from fold8) do not transfer.

## Gate C: representative screen (decisive-stage screen by worker A; SUPERSEDED by "Gate C completion (A2)")

Decision rule fixed before measuring: measure the decisive terms and recompute the central net; integrate only if the
measured-anchored central net is better than -5 ms (about 3%; an expensive redesign needs a justifying budget).

Server copy `~/zx7-cs` (from `/work/zx6-comb`, paths rewritten). Changes: `src/ag_kernel.rs` (random-point kernels),
`src/qe2e_x86.rs` (mode `cs-screen`), `src/run.sh` (one case line). Local copies: `src/carry_save/zx7-cs/`; fingerprints in
`logs/carry_save/sources-sha256.txt` (final: ag_kernel 0f41798c..., qe2e_x86 17c11fb4..., binary ee9a3b5e...). Every server
command ran under `~/bench-run`. Command: `cd /work/zx7-cs && src/run.sh build && src/run.sh cs-screen 11` (16 threads, 2
warm-ups + 11 reps, medians). Timing-only: no proof is produced by `cs-screen`.

### Measured [M] (logs/carry_save/screen1..5.log; screen5 is the final build)
| stage (2^30 rows = 2^17 groups of 128 words; W' instance size) | median ms | vs pinned |
|---|---:|---:|
| incumbent pinned AG suffix kernel (same data) | 6.37-6.56 | 1.00 |
| random point, prefix + suffix, byte-table F2-linear map | 44.8-45.9 | 6.8-7.2 |
| random point, prefix + suffix, GFNI byte-planar map | 16.96-17.18 | 2.6-2.7 |
| random point, suffix only (repair: prefix from the folded W' vector) | 14.05-14.13 | 2.1-2.2 |
| random point, suffix only, trimmed last chunk (per-lane matrices) | 12.50 | 1.91 |

Checks (all true): random-point kernel = scalar bit-by-bit reference (48 groups); with om_j = x^j its suffix equals the incumbent
pinned kernel; GFNI = table variant at full size; suffix-only and trimmed variants = the suffix of the full result.

Fold stubs with the incumbent fold kernel (compute-bound: linear in calls, about 2.45 ms per 2^30-bit call): incumbent z-fold
(3 calls) 7.64-7.71 (pipeline 8.0); new z at two block points (4 calls) 9.83-9.85; W' one fold 2.42-2.45; W' two-vector pass
stand-in 4.65-4.68. Zero-check split of the incumbent (read-only from `~/zx7-cf/logs/c_fusion/probe-0-*.log`, an
incumbent-identical build, FLOCK_ZC_TIMING=1): round one 27.0 ms wall, round 2 16.05 ms, rounds 3+ 15.3 ms (3 x 2^30 rows).

Why the W' layer is costlier than the main zero-check per row: its claim point is verifier-random in all coordinates (the
pinned shortcut is unsound, Gate B), so the 128 in-group weights are arbitrary and each group's 158 suffix slices must pass
through a 128x128 F2-linear map (GFNI byte-planar: 2 x 256 + 128 affines per group) before the group weight.

### Measured-anchored budget (ms; `cs_budget.py`, section GATE C)
| variant | commit [E] | main ZC [E from M] | W' layer | W' passes | z folds | tail, opening [E] | NET |
|---|---:|---:|---:|---:|---:|---:|---:|
| as built (suffix-only kernel; F_A/F_C pass + fold at beta*) | -15.4 | -19.4 | +25.7 | +7.1 | +2.2 | -1.8 | -1.7 |
| repair (a): reuse the round-one W' fold at r; fold at rho + one line-trick pass | -15.4 | -19.4 | +25.7 | +4.8 | +2.2 | -1.8 | -4.1 |
| repair (a) + measured trimmed kernel | -15.4 | -19.4 | +24.1 | +4.8 | +2.2 | -1.8 | **-5.7** |

W' layer = round-one kernel [M] + prefix from the fold (0.1 [E]) + rounds 2+ 10.45 [M scaled from the incumbent split] + 1.0 [E].
Remaining unmeasured terms and their plausible error: commitment at the 6/16 geometry (-15.4, +-3), main zero-check on two live
halves with the new layout's fast paths (-19.4, +2 if canonical/static paths are lost), opening at nsub 2 with three claims
(-2.8, +-2), generator (0, +3), W' rounds 2+ on a 2^30 instance with random r (+10.45, +-2). Range about -10 to +5 ms.
**Outcome: survives the pre-registered bar narrowly (-5.7 < -5).** The repair (a) passes are stub-measured, not implemented.

### Checkpoint: integrated pipeline screen (next executable actions; EXECUTED by worker A2, see "Gate C completion (A2)")
1. Main zero-check at two live halves: in `~/zx7-cs`, add an env override of `ZOOK_LIVE_QUARTERS` (front_stacked sets 3/4)
   and feed quarters 2-3 as dummy (A = z = 0, canonical B), run `FLOCK_ZC_TIMING=1 Q_WARM=5 src/run.sh time 7`; check the
   DqTail logic tolerates two dummy quarters. Compare round one / round 2 / rounds 3+ with the 3-quarter split above.
2. W' layer: same knob at one live quarter with the trimmed random-point kernel in the AG hook (random in-group weights from
   random r[0..7) instead of the pins) to time rounds 2+ with a random r; prefix computed from a folded W' stand-in.
3. Commitment at the new geometry: `commit_l0` with K0 = 2^19 + 320 + 21 and committed sixteenths 10..15 (two trees: 2^18 and
   2^19 leaves); time pass 1 + pass 2 + leaves on the stacked buffer; re-validate `qopen_params` / `qverify_params`
   (rate, queries, ledger) for nsub = 2 and C0ROWS = 21.
4. Opening with three L0 claims at nsub = 2 (adapter and `link_spec_from_front` generalized to N claims); time on random data.
5. Sum the measured stages; if the integrated screen still beats -5 ms, proceed to Gate D (carry-save generator, W' instance,
   lincheck 1/2 with W', masks/coins 642, verifier, tamper tests, paired A/B/B/A vs /work/zx6-comb).

## Gate C completion (A2): measured stage screens and REJECTION

Executed the checkpoint's next actions as measured screens in `~/zx7-cs` (every server command under `~/bench-run`; one build, then
three short lock holds). Sources: `src/carry_save/zx7-cs/` (changed: `qe2e_x86.rs` modes `cs-stage`, `cs-line`; `zfront.rs` knobs
`CS_LIVE`, `CS_RAND`, `CS_WFOLD`; `zc.rs` makes `bfly`/`dfs4` public; `run.sh`; `cs_session.sh`). Logs: `logs/carry_save/gateC_A2/`,
fingerprints in `sources-sha256.txt` there (binary d5898b64...; incumbent binary 44a55778...). `stage1.log` ran on the first
build of the same sources (commitment and opening code identical; only `cs_inblock_dot` was tuned afterwards, hence line1.log). Budget: `cs_budget.py` section
"GATE C COMPLETION (A2)", output `gateC_A2/budget.log`. **Every carry-save number below comes from a timing-only screen: the
`CS_*` pipeline runs produce INVALID proofs (verifier `Err("TerminalKernel")`, as expected) and `cs-stage`/`cs-line` produce no
proof. None of them can support an adoption claim.**

### What was measured, and how
1. Main zero-check, two live halves, rounds 2+ included: the incumbent pipeline with `ZOOK_LIVE_QUARTERS` = 2 (`CS_LIVE=2`), so
   round one's AG kernel and C arm, round two and the rounds 3+4+5 pass process 2 x 2^30 rows; quarters 2-3 are skipped by the
   dummy-quarter paths (a 2^31-row instance hosted at m = 32). With `CS_WFOLD=1`, round one's AB arm also folds a 2^30-bit W'
   stand-in (quarter 2 of z) at r's block bits beside the kernel (repair (a), the round-one W' fold reused later).
2. W' layer rounds 2+ at a fully random r: `CS_LIVE=1 CS_RAND=1`: no pins (all of r from the transcript), round one = the trimmed
   random-point kernel with in-group weights eq(r[6..13]) on one 2^30-row quarter, then Flock's rounds 2+ with that random r.
3. Level-0 commitment at K0 = 2^19 + 341 with committed sixteenths 10..15: new `commit_cs` (pass 1 per group: layers 1, 2 of the
   upper half, layers 3..8 only on the three committed upper quarters, non-temporal publish; pass 2 depth-first with the leaves
   hashed in cache; two trees of 2^18 and 2^19 leaves). Checked: codeword rows of sixteenths 10..15 = the reference transform
   (`ntt_fused` on the upper half) bit for bit; 64 leaves = recomputed. Timed against the incumbent `commit_l0` from memory.
4. Opening with three z claims: `QOpenProver::prove` at an nsub = 2 shape (L0 b = 2^19, C0 = 21, domain sixteenths 10..15;
   L1 b = 2^15, C = 22; L2 b = 2^11, C = 12; L3 b = 2^7, C = 8, K3 = 367; L1/L2 domains and all query counts kept at the
   incumbent's, i.e. lower rate, conservative for time and NOT a re-validated security profile) with a 3-claim `L0Kernel` on
   random data, vs `design_q` with 2 claims, same process, alternating order. No self-check (random statistics).
5. Repair (a) implemented as stages: the round-one W' fold at r (item 1), the post-ZC W' fold at rho, and the line-trick pass
   that the 2-points-to-1 block reduction needs: W'(blk, p_in) for all 2^16 blocks = an in-block multilinear evaluation of every
   2^14-bit block (new kernel `cs_inblock_dot`, byte tables over the low in-block bits x eq_hi products; = scalar reference).
   Post-ZC folds measured as five incumbent fold calls (z halves at rho and at a rho2 stand-in, W' at rho), unfused.

### Measured [M] (medians of 11 runs after 5 warm-ups; incumbent re-measured in the same session, runs 1 and 7)
| stage | incumbent | carry-save screen | delta |
|---|---:|---:|---:|
| zero-check lockstep (main ZC) | 58.85 (r1 27.2, r2 16.0, r3+ 15.3) | 45.25 (r1 20.7 incl. W' fold, r2 10.75, r3+ 13.5) | **-13.6** |
| W' layer (2^30 rows, random r) | - | 31.85 (r1 15.9, r2 5.45, r3+ 10.3) | **+31.9** |
| post-ZC passes | z-fold x3 7.95 | 5 folds 12.58 + line-trick pass 7.41 = 20.25 | **+12.3** |
| level-0 commitment (from memory) | 53.11 (p1 21.17, p2+leaves 29.44, parents 2.43) | 36.93 (15.27, 19.91, 1.94) | **-16.2** |
| opening (kernel build + prove) | 0.81 + 22.38 | 1.17 + 21.89 | **-0.1** |
| tail (3 z claims, W' small sumchecks, lincheck 2) | | not built | +1.0 [E] |
| generator | | not built | 0 [E] (+3 unfavourable) |
| **NET** | | | **+15.2 ms** |

Controls: zx7-cs without knobs = incumbent (58.6 / 7.8 / total 159.8 vs comb 159.9-160.4, valid proofs); fold-kernel calibration
2.27 ms per 2^30-bit call (line1.log). The W' line-trick pass: first kernel 18.1 ms (stage1.log, superseded), tuned table split
7.9 / **6.8** / 8.2 / 9.3 / 9.3 ms for 7..11 low bits (line1.log; default 8 used in the pipeline: 7.4 ms there).

### Favourable corner (every identified screen overstatement removed; [E] anchored on measurements): **-1.3 ms**
- main ZC at a real m = 31: the n23 tail round of the m = 32 screen (4.43) carries the two dummy quarters; at 2/3 of the
  incumbent's 2.20 it would be 1.47: -3.0;
- W' layer at a real m = 30: n23 5.34 -> 0.73 (-4.6); no identity-C arm in its round one (15.86 -> kernel alone 12.50): -3.4;
- line-trick pass at fold-kernel speed (an unbuilt GFNI kernel): 7.41 -> 2.27: -5.1; tail +0.5 instead of +1.0: -0.5.
Even this corner misses the -5 ms bar by 3.7 ms. Unfavourable directions not included: generator (+0 to +3), pass 1 fused into the
generator (incumbent's fused pass 1 is cheaper than from memory, so the measured -16.2 commitment delta may shrink), W' masks.

### Verdict: Gate C FAILED; carry-save REJECTED (reproducible)
Failing measured stages against the Gate C estimates: (1) main zero-check saves -13.6, not -19.4 (round one keeps the W' fold at
r, +2.5 over 2/3 of the incumbent's round one; the rounds-3+ tail does not shrink by 1/3); (2) the W' layer costs +31.9, not +24.1
(round one 15.9 vs the kernel's 12.5, rounds 2+ 15.75 vs 10.45; the random-point W' claim cannot use the pinned shortcut, Gate B);
(3) the W' 2-points-to-1 reduction needs a full in-block pass over W' (no fold-shaped formulation exists: both block points come from
the C1 embedding at r and the lincheck at rho), measured 6.8-7.4 ms instead of 2.3; post-ZC passes +12.3 instead of +7.0;
(4) the opening does not shrink (-0.1, not -2.8): the third claim offsets the smaller body. Only the commitment meets its estimate
(-16.2 vs -15.4). Targeted repairs considered: merging the two W' claims into the W' layer's weight (eq(p_in) x (eq(rho_blk) +
delta eq(r_blk))) removes the line pass but doubles the eq weighting of the W' layer's block rounds (not cheaper than a 2.3-7 ms
pass); moving C to rho removes the second point but puts c back into every zero-check round. Neither recovers the 6+ ms gap.

Reproduce: `cd /work/zx7-cs && src/run.sh build && src/run.sh cs-stage 11 && src/run.sh cs-line 11 && src/cs_session.sh`
(inside the container, each under `~/bench-run`); then `python3 -I -B src/carry_save/cs_budget.py`.

### Open obligations (unchanged; nothing here is proved)
The protocol obligations listed below remain open; the rejection is a performance result and makes no security claim. Queue status:
T1 has an artifact-backed outcome (rejected with reproducible measurements); no performance target or security requirement is
affected by it.

## Open obligations (not proved; do not claim)
- Soundness and HVZK of the two-layer front end: the W'-layer AG round with a NONZERO prefix and random in-group weights (the
  AG certificate's distance bound is weight-independent, but the round with a nonzero prefix is not in the certificate's
  statement), masks of the W' layer (222 + 72 + 3 coins), C1 embedding with non-identity C (C = I + D), the 2-claims-to-1
  block reduction (line trick), three z claims in the link chain/opening, and everything already open for the incumbent
  (AG masking, C embedding, 28-byte nodes; Lean does not cover the packed front end).
- Gate A validates the circuit and the layer algebra with plain sumchecks only.
