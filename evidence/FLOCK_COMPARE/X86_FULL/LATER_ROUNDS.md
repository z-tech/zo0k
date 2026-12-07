# Later zero-check rounds: round two and the rounds 3-5 pass (2026-11-30)

Research and design note. **Nothing was run or measured for it.** Measured inputs are the ones given in the work
order (16 threads, c7i.4xlarge, today's slow host state): zero-check about 45.5 ms, round one about 13, round two
12-17, rounds 3-5 pass 11-13, tail about 3; read bandwidth 96.2-96.8 GB/s, regular write 70.8, non-temporal write
157 (T0-host.md). Everything labeled *estimate* comes from instruction counts and a port model, not timing.
It is not a measurement.

Code references point to the session mirror of `~/zx6`
(`scratchpad/mirror/tree/crates/flock-core/src/`, abbreviated `fc/`). They are line numbers in that copy.

## Verdict

1. **No transformation across the R2 -> R3-5 boundary passes the count.** Two packed passes are unavoidable. The
   message for round 2 needs all rows before rho1 is drawn. The tables folded at (z, rho1..rho3) that rounds 6+
   consume are per-row data, so the rows must be read after rho3 (T4: any kept form costs at least 8 B/word). The
   lookahead accumulators can replace *messages*, but they cannot replace that reread.
2. **Round two is compute-bound, and its work is already at two lower bounds:** 26 F128 products per 8 rows, which
   is the minimum 3^3 - 1 for the {0,1,inf} grid, and 2 GFNI affines per row per table for the fold. *Estimate:*
   13.6-16.8 ms of vector-port time against an 8.35 ms bandwidth floor.
3. **The rounds 3-5 pass is co-limited.** *Estimate:* about 10.4-11.2 ms of DRAM traffic, which includes a 62 MB
   dummy-quarter replication copy, against about 8.7-10.7 ms of compute.
4. Best remaining candidate (section 3) is **not** a boundary transformation. It stops materializing the dummy
   quarter after the rounds 3-5 pass. *Estimate:* 0.5-1.5 ms. The extension of the lookahead by one round (k = 3)
   is break-even to negative by estimate (about -2.5 to +0.5 ms). It is parked behind a one-kernel screen and is
   not dead.

For reference, Zook's phases are already faster than Flock's (r2 22.9 ms, r3+4 17.5 ms; different layout).

---

## 1. Current dataflow and roofline

### Sizes (ranked shape m = 32, k_skip = 6)
- One packed row = one 64-bit word per table. That is n = 2^26 rows (512 MiB) per table
  (`three_var.rs:401-405`). Live rows: 3/4 = 50,331,648 per table (`lib.rs:1985-1988`, `ZOOK_LIVE_QUARTERS=3`).
- Live A+B packed data: 768 MiB = 805.3 MB, which takes **8.35 ms** at 96.4 GB/s.
- The machine has 8 physical cores with 2 hyperthreads each (Xeon 8488C, 16 vCPU). 512-bit vector uops issue on
  p0 and p5 only, so per core the vector budget is 2 uops/cycle. Live rows per core: 6.29 M. Clock under load
  2.6-3.25 GHz (T0).
- Port assumptions come from public instruction tables and were not measured here. VPCLMULQDQ zmm runs on p5,
  GF2P8AFFINEQB zmm on p0, VPERMB/VPERMT2Q/VSHUFI64X2 on p5, and XOR/ternlog on p0 or p5.

### Challenge order (zerocheck.rs)
| Step | Line | Reads packed? |
|---|---|---|
| z drawn after round one | 882 | |
| Round-two pass: message, round-3 quadratic (6), round-4 biquadratic (18) | 968-981 | yes, 768 MiB |
| rho1 drawn | 1020 | |
| Round 3 = `eval_round3_lookahead(la, rho1)` | 1240 | no |
| rho2 drawn | 1244 | |
| Round 4 = `eval_round4_lookahead(la4, rho1, rho2)` | 1247 | no |
| rho3 drawn | 1251 | |
| Rounds 3-5 pass: fold (rho1, rho2, rho3), round-5 message, round-6 quadratic, round-7 biquadratic (`c3_r345`) | 1321 | yes, 768 MiB |

Gating and fallbacks: the lookahead needs `r[k_skip+1] != 0` (925-929). The no-materialize route needs
`r[k_skip+3] != 0` (939). The three-variable route needs `r[k_skip+4] != 0` and `n_mlv >= 9` (960-965). The cascade
levels need nonzero parity slots (1124-1165). At the ranked shape these slots are protocol constants (phi_8(0x53),
the beta values), not sampled challenges.

### Round two (`multilinear.rs:2122-2636`; hot kernel `kernels/x86_64.rs:7105-7420`)
Per 8 rows of each table, i.e. 64 B of A + 64 B of B:
- **Reads:** 128 B of packed bytes. Matrices and eq-bake sets are per batch and stay in L1.
- **Fold:** `gfni_fold64_regs_sigma_bcast_gen` (5798) applies 16 affines per 8 rows per table. A 64-to-128-bit
  dense map needs 128 8x8 blocks per row and one zmm affine covers 64 blocks, so 2 per row is the lower bound.
  There are also 4 XOR/ternlog per plane and about 5 permutes per 8 rows per table. The eq_lo weight is baked into
  the matrices (`build_r2_eq_bake`, 1581), so it costs no multiplications.
- **Products:** `accum1/accum2` (7207-) do 8 F128 products per 4-row group. These cover the round-2 points
  t in {1, inf}, plus the round-3 grid rho1 in {0,1,inf} x t in {1,inf} (layout `lookahead_from_odd_weighted`, 1948).
  `r4_round4_batch_stream` (6484) adds 10 products per 8 rows. That is **26 products per 8 rows**. Each product is
  one zmm-lane CLMUL quadruple, i.e. 4 VPCLMULQDQ per 4 lanes, accumulated unreduced (`WideGhashX4::mul_acc2`,
  `field/gf2_128/x86_64.rs:~444`), plus 2 ternlog per zmm product.
- **Lookahead values:** 2 (round-2 message) + 6 (round 3) + 18 (round 4), reduced once per chunk and scaled by
  eq_hi (2569-2602).
- **Writes: none.** The kernel is called with empty output slices (`WRITE=false`, T4).

Vector-uop count per 8 rows (both tables), read from source shape:

| Item | Uops |
|---|---|
| CLMUL | 26 |
| GFNI | 32 |
| XOR/ternlog | about 39 (13 accumulate, about 10 operand grid, 16 fold tree) |
| Permutes/shuffles | about 14 |
| **Total** | **about 111** |

At 2 vector uops/cycle per core that is at least 55.5 cycles per 8 rows, or 43.6 M cycles per core.
**Estimate: 13.6 ms at 3.2 GHz, 16.8 ms at 2.6 GHz.** The bandwidth floor is 8.35 ms, so the pass is
**compute-bound**, and the model reproduces the measured 12-17 ms spread.

Supporting evidence, which is an inference: the zero-check went from 37.5 to 45.5 ms between November 29 and today
while measured bandwidth did not drop. T0 attributes the slowdown to the core clock.

### Rounds 3-5 pass (`three_var.rs:390-746`; kernel `kernels/x86_64.rs:8006-`)
Per 8 input rows of each table, producing one output row per table:
- **Reads:** 128 B of packed bytes (`fold8`, scalar reference `three_var.rs:285-291`).
- **Fold:** rho1 and rho2 are composed into the c4 GFNI matrices (`build_cfold_mats`, `three_var.rs:453`).
  That is again 2 affines per input row per table, which is the bound for a dense 256-to-128-bit map. rho3 is
  applied in registers (`fold_r3`, 8099): about 1/4 of a reduced zmm product per output.
- **Message:** the weight multiply on A (`emit_tile`, 8147) plus 8 accumulator products per 16-output tile, plus
  `acc7` (8189) for round 7. That is about 6-8 uops per output row, i.e. about 1 per input row.
- **Writes:** one F128 per 8 rows, with A31 storing 31/32 of A and B7 storing 7/8 of B. Live total: 185.6 MB of
  non-temporal stores.
- **Dummy quarter:** the pass computes `hi_live + 1` chunks and then **copies** the extra chunk over the remaining
  1/4 of both tables (`three_var.rs:711-734`). That is about 62 MB of regular stores.

Uops: about 71 per 8 rows. **Compute estimate: 8.7-10.7 ms.**
Traffic: 805 MB read, plus 186 MB non-temporal, plus 62 MB copy. **Traffic estimate: about 10.4-11.2 ms.**
Measured 11-13 ms. The pass is **co-limited**, slightly bandwidth-leaning. The copy alone is about 0.9 ms at
70.8 GB/s.

### Floors for this formulation
- Traffic floor for both passes together: about 18.7 ms.
- Compute floor: about 22-27 ms (estimate). Neither pass can hide the other, because rho1..rho3 separate them.
- Measured: 23-30 ms. The remaining gap is within the model error and run-to-run spread. It is not an
  identified inefficiency.

---

## 2. Candidate transformations

The notation in this section is as follows. A group of 2^(k+1) rows feeds rounds 2 to 2+k from one pass. Round
2+j needs its product on {0,1,inf}^j x {1,inf} for the current variable, summed over the Boolean tail coordinates
with eq weights. Counts below were enumerated by a script (`scratchpad/grid.py`).

### (a) Lookahead / small-value accumulators over more rounds

| k extra rounds | Rounds from one pass | Aggregate F128 accumulators (incl. round 2) | Distinct grid products per group = 3^(k+1)-1 | Products per row |
|---|---|---|---|---|
| 1 | 2-3 | 8 | 8 / 4 rows | 2.00 |
| **2 (today)** | 2-4 | 26 | 26 / 8 rows | **3.25** (equals the implemented 16+10) |
| 3 | 2-5 | 80 (= 2+6+18+54) | 80 / 16 rows | 5.00 |
| 4 | 2-6 | 242 (+162) | 242 / 32 rows | 7.56 |

Per output bucket the grid has 3^k points for each of t = 1 and t = inf. Footprint per thread: k=3 is 80 x 48 B
unreduced = 3.8 KB, and k=4 is 11.6 KB. Both fit in L1 (they already spill from registers today), so cache is
not the problem. **Cost is the problem.**

Each extra product is **F128 x F128**. After z is bound, A(z,x) is a full F128 element, so the Bagad-Domb-Thaler
small-value savings, which turn large x large products into small x small ones, do not apply after round one.
What the code implements is the Dao-Thaler / Bagad-Dao-Domb-Thaler grid evaluation of a product of multilinears
with large values. Its per-row cost grows by about (3/2) per extra round.

- **Does round five's lookahead already exist?** Yes, as a deferred quadratic. It is computed by the round-*two*
  pass on the two-variable route (`fold2_from_packed...`). On the three-variable route the rounds 3-5 pass computes
  the round-*five* message directly, plus the round-6 quadratic and the round-7 biquadratic. Those are lookaheads
  for rounds 6-7 that the pass emits so the next cascade level can fold 3 variables.
- **Can round two emit enough that rounds 3-5 need no pass?** For the *messages*, yes: k = 3 means 80
  accumulators, and round five becomes `eval(rho1, rho2, rho3)`. The *pass* is still needed, because rounds 6+
  need the 2^23-row folded tables at (rho1..rho3). That information is at least 8 B per word (T4), so the
  768 MiB reread stays. With k = 3 the pass becomes a 4-variable fold (R3-6) and writes N/16 instead of N/8.
- **Count for k = 3.**
  - Added cost: round two gains 28 products per 16 rows, about 3.1 vector uops/row in a pass that is already
    compute-bound. *Estimate: +3.0 to +3.7 ms.*
  - Gains: R3-6 writes about 93 MB less (-0.6 to -1.0 ms), and cascade level 1 reads about 124 MB less (-1.3 ms).
    One more register fold level is added (+0.3 ms).
  - **Net estimate: about -2.5 to +0.5 ms.** This does not beat today's design, and k = 4 is worse.
- **Challenge order:** respected. Only symbolic coefficients cross the boundary.
- **Variant: move round two into round one** (small values exist there: the projected GF(2^8) evaluations, and the
  round 2-4 variables are exactly round one's three inner "shift-reduce" dimensions, see
  `univariate_skip_optimized.rs:1-30`). Round two's message would then be a degree-126 polynomial in z, accumulated
  per lambda point. But rounds 3-4 still need their lookaheads before the next pass. That raises per-lambda work
  per 8-row group from 8 products (one geometric byte) to 27 small grid products and 26 big-field buckets instead
  of 1. *Estimate: the round-one AB arm (12.3 ms) grows by at least 3.4x, i.e. +29 ms or more, to save 12-17 ms.*
  **Rejected by count.**

### (b) Gruen eq-factoring
Already applied throughout:
- Convention A (`mlv_arg[0] = 1`, zerocheck.rs:899-900) and split eq lo/hi, with eq_hi applied once per chunk
  (`multilinear.rs:2569-2602`).
- eq_lo baked into round two's GFNI matrices (`R2EqBake`).
- Odd-lane weights with kappa and r^-1 fix-ups (1948).
- The protocol-constant weights of the inner coordinates are exploited (`R4LaneWeights`, canonical corners).

What remains is the rounds 3-5 per-output weight multiply. That is about 0.25 uops per input row, about 3% of a
co-limited pass. *Estimate: 0-0.3 ms.* Not worth a route of its own. It could be folded into the candidate of
section 3 if a later profile shows that pass compute-bound.

### (c) Cache-blocked multi-round schedules
Blocks cannot be carried in L2 across a sampled challenge. Every message is a global sum, and the next challenge
depends on it. The only challenge-independent quantities that can cross are (a)'s symbolic accumulators and T4's
retained data. Within a pass, blocking already exists: register tiles of 64 rows, L1 fold caches
(`FoldCache`, `R4Side`), and lane-major handoffs.

The space-efficient-sumcheck "Blendy" / BCFFMMZ25 view (design.md section 4; ePrint 2024/524 and 2025/1473)
describes exactly today's structure: a streaming window of 3 rounds from one pass, then a 3-variable fold. Its
degree-2 cost term (3/2)^w per row is the table in (a). **No new schedule.**

### (d) Reduced-precision folding
This only helps if z or rho lies in a subfield. With z in GF(2^64), A(z,x) would lie in GF(2^64), and products
would cost 1 CLMUL instead of 4. That would remove about 30-40% of round two (estimate).

But this is a **protocol change with a soundness loss**. Round one's Schwartz-Zippel term becomes about
126/2^64 = 2^-57, far below the 100-bit target, and every multilinear round loses about 64 bits.
**Rejected.** Doubling the sampled points to recover soundness doubles the work.

### (e) Other in-pass arithmetic checked
- **Karatsuba (3 CLMUL instead of 4).** It needs the lo^hi operand plane for both factors. Getting that plane from
  the GFNI fold costs +16 affines per 8 rows. Getting it by shuffle and XOR costs about +26 uops on p5/p0. Either
  way it saves only 6.5 CLMUL. **Net worse on this core.**
- **Fold by tables or VPSHUFB.** That is 8 or more uops per row, against 2 affines plus a share of the tree.
  **Worse.**
- **Drop the round-4 lookahead (k = 1).** That is the earlier two-variable route, which was superseded by
  ZC-3VAR. Not reopened.

### (f) Retained representations (T4)
Rejected by count: 32 B traffic per word per table against 8 B today.

---

## 3. Selected candidate: periodic dummy quarter after the rounds 3-5 pass ("DQ-tail")

This is the best positive-count item found for the later rounds. It is **not** a boundary transformation and does
not move any challenge.

### Mechanism
For the honest ranked witness (gate `live3`, zfront.rs:81), the fourth quarter has A = 0 and B the same in every
256-row block. Every chunk of that quarter therefore folds to the same values at every level, and A stays 0. All
message terms from that quarter are eq·A·B = 0.

Today the rounds 3-5 pass computes one chunk and copies it over the quarter (`three_var.rs:725-734`). After that,
no cascade level uses `zook_live`: only the round-one, round-two and rounds 3-5 drivers read it. So level 1 and
later levels read, fold and multiply the dummy quarter in full.

### Design
1. Add `DummyTail { live_rows, rep: Vec<F128> /* B only */, period }` to the zero-check tail state, set only when
   `ZOOK_LIVE_QUARTERS == 3 && m == 32`. The false-witness path keeps full tables.
2. In the rounds 3-5 pass, delete the replication copy. Output buffers become `[live | one rep chunk]`, so no
   62 MB of stores and 1/4 smaller allocations. Keep A's rep implicit: it is zero.
3. Each cascade level (`fold3_oct_plain_and_round_pair_lookahead_{into,inplace}`, `fold2_plain_*`, and the TL
   piece readers, `multilinear.rs:3838-4808`):
   - run the existing kernels on rows `[0, live_rows)`;
   - contribute nothing to message or lookahead sums from the quarter;
   - fold `rep` with the same challenges in scalar or small-vector code (one chunk);
   - keep the A31/B7 layouts unchanged for the live part.
4. When the remaining table is small enough that the top two (quarter-selecting) variables are reached (n at most
   the serial-tail threshold, `zc_serial_tail_max_out`), materialize the quarter by tiling `rep` and hand off to
   the unchanged tail. The period halves at every fold. Once it reaches 1, `rep` is a single F128.
5. Transcript and proof are unchanged. Every message is the same field element, because the dropped terms are
   exactly zero and the folded B values are identical by periodicity.

### Test plan
1. **Scalar oracle.** Small shapes with m = 20-24, and a witness with a uniform fourth quarter (A = 0, block-periodic
   B) and random live quarters. Compare every round message, every challenge and the final (a_eval, b_eval)
   between (i) the full-table incumbent (`FLOCK_NO_TAIL_FUSION=1` route, and the route with DQ-tail off) and
   (ii) DQ-tail. Run 200 or more random seeds. Add forced edge cases:
   - rho in {0, 1} at each level;
   - zero parity slots `r[k_skip+3+2L+off]`, so that the cascade stops at every possible level (fallback routes);
   - `c3_at` 1 and 2;
   - TL, TL2, TL3 on and off;
   - B7 and A31 on and off;
   - lane-major handoff on and off.
2. **Negative tests.** A non-uniform fourth quarter must disable the route, and so must the false-witness path.
   A debug assert checks the quarter's periodicity once per proof in test builds.
3. **Full size.** The fixed-input proof must stay byte-identical (SHA-256 `be7d5df7...`, 475,712 B).
   `test`, `false` and `sparse-test` must pass.
4. **Timing.** Same-session A/B/B/A, 5 warmups, 21 proofs per arm, all verified. Report zero-check sub-stages
   (r3-5, levels) and end to end. Adopt if the stage gain is at least 0.4 ms and end to end is not worse.

**Expected (estimate):** 0.5-1.5 ms off the zero-check. That is 0.9 ms for the removed copy, up to about 0.6 ms
for level 1's quarter read, and up to 1/4 of the remaining tail compute. The low end assumes the copy partly
overlaps other work. This does not change the conclusion that the target is out of reach through these phases.

### Cheap screen for the parked k = 3 extension
Add the 28 extra products per 16 rows to round two's kernel, with results discarded but kept live. Time round two
alone in the same session. If it grows by more than 2.5 ms, stop: that is above the upper bound of the gains. Only
if it grows by less than 1.5 ms is the R3-6 4-variable pass worth building. Its oracle is the same as in step 1
above, plus the round-5 lookahead check (extend `round4_lookahead_ref` to 27 points per t).

---

## 4. What is dead and what is not

**Dead (by count; reopen only if a stated mechanism changes):**
- Keeping any representation across the boundary: raw bits, F128 rows, or forms linear in rho (T4).
- "No pass after rho3": the folded tables for rounds 6+ need the reread. Accumulators replace messages only.
- Merging round two into round one with small-value accumulators: at least 3.4x round-one product work.
- Sampling challenges from subfields: soundness loss.
- Karatsuba CLMUL and table/VPSHUFB folds on this core.
- Generic cross-boundary cache blocking.

**Not dead:**
- **DQ-tail** (section 3): selected; estimate 0.5-1.5 ms.
- **k = 3 lookahead (R3-6 pass):** estimate -2.5 to +0.5 ms. It is parked behind the one-kernel screen in section
  3, and could become positive if the port model overstates round two's compute cost.
- **Rounds 3-5 eq-weight bake:** about 0.3 ms or less. It only matters if a profile shows the pass compute-bound.
- **A per-pass measurement:** perf counters for p0/p5 uops, cycles and DRAM bytes in round two and the rounds 3-5
  pass. This would replace the estimates above with measured data. Round two's 5 ms measured spread is larger
  than any candidate here, and its cause (clock, SMT, stragglers) is unassigned.
- **Reassessment after task 1:** if the AG skip changes how round two receives its rows (the z fold table and the
  packed layout), the counts in sections 1-2 must be redone. PRIORITIES task 4 already says the savings need not
  add up.

## Sources
- Code: `fc/zerocheck.rs` 880-1420; `fc/zerocheck/multilinear.rs` 744-812, 1077-1100, 1940-1966, 2122-2636,
  3072-3150; `fc/zerocheck/multilinear/three_var.rs` 1-140, 285-291, 390-746;
  `fc/zerocheck/multilinear/kernels/x86_64.rs` 5798-5905, 6451-6540, 7052-7420, 8006-8270;
  `fc/field/gf2_128/x86_64.rs` 390-460; `fc/lib.rs` 1985-1988.
- Local: `../X86_TASKS/T4-reread.md`, `../X86_TASKS/T0-host.md`, `../X86_REDESIGN/PRIORITIES.txt` task 4,
  `../X86_PIPELINE/README.md` step 3, `/Users/zitek/Documents/GitHub/space-efficient-sumcheck/docs/design.md`
  sections 4 and 13.
- Papers (only the abstract pages were read; details marked as recalled are from memory of the papers, not
  re-verified): Bagad-Domb-Thaler ePrint 2024/1046; Bagad-Dao-Domb-Thaler 2025/1117 and the extended version
  2026/587 (small-value prover; eq-polynomial tensor optimization); Baweja-Chiesa-Fedele-Fenzi-Mishra-Mopuri-
  Zitek-Estrada 2025/1473 (time-space trade-offs); 2024/524 (Blendy); Gruen 2024/108 and Dao-Thaler 2024/1210
  were not fetched and are cited from memory.
