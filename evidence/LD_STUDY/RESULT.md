**Scientific verdict: SUPPORTED** — proved proximity and list-size bounds give list-decoding configurations of Bizook in characteristic two with total round-by-round error ≤ 2^-100. The composed zero-knowledge protocol is **not** proved: the arguments in §8 are still needed, each marked adaptable or open.

**Performance verdict: PROOF-SIZE WIN ONLY** — the only configuration whose class holds at 2^16, 2^20 and 2^24 is L2 (base field GF(2^32), challenges GF(2^192)). Against its matched unique-decoding baseline U2 it has estimated proof ×0.70–0.75 and estimated total prover cost ×0.91–0.93. All figures are estimates, not measurements.

The closest candidate for the primary criterion is L3 `Us9L 2,4,8` over GF(2^128) (same statement as U). It is YES at 2^20 and 2^24 (cost ×0.734 and ×0.714, proof ×0.96 and ×0.997), but BREAK-EVEN at 2^16 (cost ×0.763). Over the 192-point unit-cost grid it is a stable YES in 86 scenarios. Its 2^20 cost ratio spans 0.62–0.90 (§5).

**Where the savings come from** (added after reading `recompute/`; the verdicts and their rule are unchanged). The brief's matched baselines follow the SPEC rule, which runs level 0 at rate 1/4. Against unique decoding in the same field layout at the *same* rates (`ld_compare.out` PART E), list decoding buys proof size, not prover time:
- **L3 `Us9L 2,4,8`:** proof ×0.79 / ×0.84 / ×0.87 at cost ×0.99–1.00 (2^16 / 2^20 / 2^24). That is BREAK-EVEN in all 192 scenarios. Its ×0.73 cost against U comes from level 0 at rate 1/2, which unique decoding also gets (cost ×0.73, proof ×1.15).
- **The L2 winner:** proof ×0.655 / ×0.638 / ×0.635 at cost ×0.998 / ×1.013 / ×1.013. At 2^20 and 2^24 that is a TRADE-OFF by a 1.3 % cost increase (×1.007–1.048 over the grid). Its ×0.92 cost against U2 also comes from the rate.
- **L1 `2,2,8`:** has no rate-matched control. The SPEC profile rule yields no unique-decoding profile with rate 1/2 at levels ≥ 1 at 2^20 or 2^24, in any layout, nor at 2^16 when level 0 is also at rate 1/2. Against the nearest control (U1 at `2,4,8`), L1 is BREAK-EVEN: proof ×0.84–0.86, cost ×0.975–0.986. Most of its ×0.725 cost against U1 therefore also comes from level 0 at rate 1/2; that control alone gives ×0.738.

No configuration reaches YES at any size against its rate-matched control.

# LD_STUDY result (v2): can Bizook support list decoding, and is it worth building?

Session LD_STUDY worker, 2026-11-21.
- **Brief:** `BRIEF.md` as amended twice; the verdict wording above follows its §2.
- **Write scope:** only `evidence/LD_STUDY/`. No target, SPEC, Lean module, `tasks.json` or other task's file changed.
- **Independent re-computation (BRIEF §7.4):** done by a separate worker in `recompute/`. §12 compares: no discrepancy in any
  quantity both studies compute; the modelling differences, and what they change, are listed there.

## 1. Timing of the work relative to the amendments (local time, from file timestamps)

**Before amendment 1** (brief records 22:39; received around 22:40):
- sources fetched to the session scratchpad (22:33–22:34);
- read BCIKS20 §1, §4–5 and App. B–C; BCHKS25 §1–4; BCGM25 §1, §9–10; Zook §9;
- located ArkLib's Johnson-range theorems.

No study file existed and no study number had been computed. My working notes held only rough, unrecorded estimates.

**Between amendment 1 and amendment 2** (brief records 23:20; `BRIEF.md` changed at 23:17:55):
- axiom audit (22:49);
- v1 `SOURCES.md`, `INPUTS.md` and `ld_study.py`;
- the v1 sweep (`ld_study.out`: scratchpad 23:10:54, byte-identical canonical rerun in `evidence/` at 23:17:15);
- v1 tables (23:13);
- a `RESULT.md` written at 23:18:33 under the amendment-1 rule. Its first line was "YES". It used the encoding-only prover proxy; L3's proof was ×0.88–0.94 and its encoding proxy ×0.63–0.64, and L2 also passed.

That draft was written before I had read amendment 2. It is preserved verbatim as `RESULT_superseded_amendment1.md`. Its "full-B01" prover sensitivity for L3 (×0.68–0.78) was the first sign that the 25 % threshold is marginal.

**After amendment 2:** v2 of the script and `INPUTS.md`, and this file. v1 files are kept verbatim: `ld_study_v1.py/.out`, `INPUTS_v1.md`, `ld_tables_v1.py/.md`, `RESULT_superseded_amendment1.md`.

**After my v2 numbers were final:**
- 23:37:50: canonical `ld_study.out`.
- 23:38:21: last edit of `ld_study.py`, a docstring correction only. A rerun of the edited script reproduces `ld_study.out`
  and the points file byte for byte (§13).
- 23:38:23: this file, with §10 and §12 left as placeholders.

Only then did I open the helper workers' files, in this order: `gaps/`, `sourcecheck/`, `recompute/`. Their files are
dated 23:30–23:37; I had read none of them before.

From about 23:45 I wrote and ran `ld_compare.py`. Its output `ld_compare.out` is dated 23:59:37. The script's last
edit, at 00:00:47 on 2026-11-22, stopped it writing a bytecode cache; a rerun of the edited script gives the same output
byte for byte. It changes no v2 number. It adds:
- cross-checks against `recompute/` and `sourcecheck/`;
- a re-evaluation of the re-computation's profiles in my model;
- the rate-matched unique-decoding controls. The re-computation's controls U(2,4) and U(2,8) prompted these.

Everything in this file that cites `ld_compare.out`, `recompute/`, `sourcecheck/` or `gaps/` was written after reading
those files. That covers:
- the paragraph under the verdicts;
- the rate-matched table in §3;
- the cross-model check in §5;
- the additions to §6 and §7;
- §8;
- in §9, the two sub-bullets under the ledger-policy caveat and the last three caveats;
- §§10, 12 and 13;
- `INPUTS.md` section G;
- the paragraph marked "Independent check" in `SOURCES.md` (S7/S8).

The verdict lines themselves are unchanged.

**What v2 changes relative to v1:**
- matched baselines U1/U2;
- packing of extension-field cells into a base-field `W1` (L2/U2 profiles shift slightly);
- the whole-prover cost model with sensitivity, and the two verdicts.

Proximity, list-size and error terms, and all single-field profiles, are unchanged. PART 1 still reproduces SPEC v3.4 exactly.

## 2. Configurations, fields and "same computation"

**Field of every oracle** (derived; `ld_study.out` PART 0, `INPUTS.md` D.5). B = symbol field of `W1`; E = challenge field.
Every fold challenge is in E, so every vector after the first fold of stage 0 is E-valued.
- `W1` rows are B-symbols. The witness is in B. The front masks and tail hide E-valued sumcheck messages, so they are
  uniform E-elements, each stored as `[E:B]` B-cells; `W1`'s OOD private cells likewise.
- Level-0 pads are in B.
- Everything else is in E:
  - `O_s` for `s ≥ 1` and their pads;
  - `W2` (`ρ1, ρ2` hide `Ã z(α)`, `B̃ z(α)` ∈ E; fold-mask coins; OOD cells), `G2`, `G_a`;
  - `u_a`, `u2`;
  - all non-oracle messages and every OOD answer (evaluations at `x ∈ E`).

| family | statement proved | fields (B, E) | matched baseline |
|---|---|---|---|
| U | R1CS over GF(2^128) | (2^128, 2^128) | — |
| L3: UD level 0; LD at all, or only short (message ≤ 2^13 or ≤ 2^9) later levels | R1CS over GF(2^128) | (2^128, 2^128) | **U** |
| L1: LD everywhere | R1CS over GF(2^160) or GF(2^192) | (2^e, 2^e) | **U1(e)**: UD, SPEC rule, same field |
| L2: LD everywhere | R1CS over B = GF(2^32) or GF(2^64) | (B, 2^128 or 2^192) | **U2(B, E)**: UD, SPEC rule, same B and E |

**Same computation.** Each matched pair proves literally the same R1CS (same field, same `N = 2^k`, `p = 64`).

Comparisons of L1 or L2 with U are labelled *field layout and decoding regime together, not separated*. The computation
is then fixed as an R1CS over the common subfield, which embeds in both with no packing: GF(2^32) for 160-vs-128,
GF(2^64) for 192-vs-128, and B for L2/U2-vs-U.

GF(2^128) is not a subfield of GF(2^160) or GF(2^192), because 128 divides neither. A GF(2^128)-valued R1CS can
therefore not be run in L1 or L2 without limb emulation, at several constraints per product. No such comparison is
claimed.

**Is U2 supported?**
- Its error terms are the unique-decoding terms of U with `q = |E|` (ArkLib `rs_mcaError_le_of_le_relUDR` over E, with
  the domain inside B), so they are supported.
- Its masking over (B, E) needs the same re-derivation as L2, without the list-decoding parts (§8).
- Hence U2 is supported at the error-ledger level, not as a specified protocol.

## 3. Key table: matched comparisons at the three sizes

Column union ledger (SPEC v3.4's both-ledgers rule), primary unit costs (§5). "Cost" is the whole-prover estimate.

**Matched baselines.** Ratios are against U.

| baseline | N | λ_q | error | reads | est. bytes | cost (bit-ops) | bytes ×U | cost ×U |
|---|---|---|---|---|---|---|---|---|
| U | 2^16 | 101 | 2^-100.428 | 5,637 | 336,016 | 1.554e11 | 1 | 1 |
| U | 2^20 | 102 | 2^-100.618 | 7,678 | 451,616 | 2.789e12 | 1 | 1 |
| U | 2^24 | 103 | 2^-100.521 | 9,757 | 582,160 | 4.996e13 | 1 | 1 |
| U1(160) | 2^20 | 102 | 2^-100.655 | 7,678 | 482,328 | 4.242e12 | 1.068 | 1.521 |
| U1(192) | 2^20 | 102 | 2^-100.655 | 7,678 | 513,040 | 6.008e12 | 1.136 | 2.154 |
| U2(2^64, 2^128) | 2^20 | 102 | 2^-100.617 | 7,678 | 432,288 | 1.438e12 | 0.957 | 0.516 |
| U2(2^32, 2^128) | 2^20 | 102 | 2^-100.612 | 7,678 | 422,624 | 1.034e12 | 0.936 | 0.371 |
| U2(2^64, 2^192) | 2^20 | 102 | 2^-100.653 | 7,678 | 474,384 | 2.396e12 | 1.050 | 0.859 |
| U2(2^32, 2^192) | 2^20 | 102 | 2^-100.648 | 7,678 | 464,720 | 1.944e12 | 1.029 | 0.697 |

The base-field layouts are much cheaper than U even with unique decoding (U2(2^32, 2^128): cost ×0.37). That saving
belongs to the field layout, not to list decoding. Rows for all sizes are in `ld_study.out`.

**List-decoding configurations against their matched baseline** (bytes ratio / cost ratio, and class):

| configuration | 2^16 | 2^20 | 2^24 | stable class |
|---|---|---|---|---|
| **L2 `F192 s32 LLL 2,4,8 o1`** vs U2(2^32, 2^192) | 0.748 / 0.929 PSW | **0.702 / 0.919 PSW** | 0.698 / 0.910 PSW | **PROOF-SIZE WIN ONLY** (the only stable class above BREAK-EVEN) |
| same, vs U (layout and regime together) | 0.740 / 0.688 | 0.723 / 0.641 | 0.726 / 0.608 | — |
| **L3 `Us9L 2,4,8 o1`** vs U | 0.947 / 0.763 BE | **0.961 / 0.734 YES** | 0.997 / 0.714 YES | flips at 2^16 (BREAK-EVEN there) |
| L3 `Us13L 2,4,8 o1` vs U (factor-1 ledger) | 0.938 / 0.763 BE | 0.877 / 0.735 YES | 0.931 / 0.715 YES | flips at 2^16 |
| L3 `Us9L 2,8,8 o1` vs U (v1's balanced point) | 0.882 / 0.812 BE | 0.894 / 0.790 BE | 0.939 / 0.776 BE | BREAK-EVEN |
| L1 `F160 LLL 2,2,8 o1` vs U1(160) | 1.042 / 0.762 BE | 0.972 / 0.725 YES | 0.957 / 0.700 YES | flips at 2^16 |
| L1 `F160 LLL 2,2,8 o1` vs U (layout and regime together) | 1.112 / 1.152 | 1.038 / 1.103 | 1.011 / 1.068 | — |

PSW = PROOF-SIZE WIN ONLY, BE = BREAK-EVEN. The rows for L3 `2,8,8` and for L1 against U were computed from the v2
points file with the script's own `best_class` / `cost_of` functions. The other rows are printed in `ld_study.out`
PART 4b and 4d.

**Rate-matched unique-decoding controls** (added after reading `recompute/`; `ld_compare.out` PART E). Column union;
cells are proof ratio / cost ratio.

| configuration | rate-matched UD control | 2^16 | 2^20 | 2^24 | control vs the brief's baseline, 2^20 |
|---|---|---|---|---|---|
| L2 `F192 s32 LLL 2,4,8` | U2(2^32, 2^192) at `2,4,8` | 0.655 / 0.998 PSW | 0.638 / 1.013 TO | 0.635 / 1.013 TO | proof ×1.101, cost ×0.907 |
| L3 `Us9L 2,4,8` | Urate `2,4,8` | 0.788 / 0.992 BE | 0.838 / 1.000 BE | 0.875 / 1.000 BE | proof ×1.146, cost ×0.734 |
| L3 `Us9U 2,4,8` (W2 unique, as `gaps/` assumes) | Urate `2,4,8` | 0.889 / 1.000 BE | 0.912 / 1.000 BE | 0.931 / 1.000 BE | proof ×1.146, cost ×0.734 |
| L3 `Us9L 2,8,8` | Urate `2,8,8` | 0.759 / 0.992 BE | 0.806 / 1.000 BE | 0.864 / 1.000 BE | proof ×1.109, cost ×0.790 |
| L1 `F160 LLL 2,2,8` | none at these rates; nearest is U1(160) at `2,4,8` | 0.862 / 0.986 BE | 0.846 / 0.983 BE | 0.841 / 0.975 BE | nearest: proof ×1.149, cost ×0.738 |

- TO = TRADE-OFF.
- The L2 cells are its least-bytes points, which are also its least-cost points. The script's best-class order reports
  BREAK-EVEN at 2^20 and 2^24, because a dominated point at ×1.008 / ×1.014 also exists.
- Over all configurations, none reaches YES at any size against its rate-matched control. The best stable class is
  BREAK-EVEN (PART E tallies).

**Stable classes per family** (column union; factor 1 differs by a few counts, see PART 4b):

| family | PROOF-SIZE WIN ONLY | BREAK-EVEN | TRADE-OFF | none | flips |
|---|---|---|---|---|---|
| L1 | 0 | 16 | 49 | 0 | 43 |
| L2 | 1 | 63 | 27 | 108 | 125 |
| L3 | 0 | 48 | 84 | 27 | 165 |

No configuration is YES at all three sizes. The flips at 2^16 come from fixed costs: the matrix-vector work and the
front-end sumcheck are identical in L3 and U and weigh more at small `N`.

## 4. Best point for prover cost and for proof size (always reported)

Column union, primary unit costs. Ratios against the matched baseline and against U.

| family | N | best for prover cost: point, cost, bytes | best for proof size: point, bytes, cost |
|---|---|---|---|
| L3 | 2^20 | `Us9L 2,2,8`: cost ×0.706, bytes ×1.231 (TRADE-OFF) | `Us9L 8,8,8 o2`: bytes ×0.682, cost ×1.590 |
| L3 | 2^16 / 2^24 | `ULL 2,2,2`: ×0.739 / ×1.430; `Us9L 2,2,8`: ×0.683 / ×1.250 | `ULL 8,8,8`: ×0.618 / ×1.527; `Us9L 8,8,8 o2`: ×0.753 / ×1.633 |
| L1 (vs U1) | 2^20 | `F160 2,2,4`: cost ×0.725, bytes ×1.002 (vs U: ×1.103 / ×1.070) | `F160 8,8,8`: bytes ×0.448, cost ×1.591 (vs U: ×0.478 / ×2.420) |
| L2 (vs U2) | 2^20 | `F192 s64 2,2,4`: cost ×0.818, bytes ×0.978 (vs U: ×0.703 / ×1.028) | `F192 s32 8,8,8`: bytes ×0.448, cost ×1.357 (vs U: ×0.461 / ×0.946) |
| control Urate (UD, other rates, vs U) | 2^20 | `2,4,4`: cost ×0.734, bytes ×1.159 | `8,8,8`: bytes ×0.907, cost ×1.589 |

Every row at every size is in `ld_study.out` PART 4c.

## 5. Whole-prover cost model and sensitivity (estimates)

**Units and categories.** Bit operations. Each category's counts are by field: witness and matrix-vector, front-end
sumcheck, encoding of every oracle, salted Merkle hashing and Fiat–Shamir absorption, mask/pad/salt sampling, fold
sumchecks with kernel updates, OOD evaluations, and opening generation (copies only).

**Primary unit costs.**
- schoolbook `M(e)`, with `M(128) = 33,045` as in B01;
- E×B products coordinate-wise (`[E:B]·M(B)`);
- butterfly twiddles in the symbol field;
- hash compression `H = 4·M(128)` (an assumption);
- `nnz = 6N`.

Full definitions are in `INPUTS.md` C2.

**U at 2^20, primary** (bit-ops):

| category | cost | share |
|---|---|---|
| witness and matrix-vector | 5.54e11 | 19.9 % |
| front-end sumcheck | 4.51e11 | 16.2 % |
| encoding | 1.31e12 | 46.8 % |
| hashing | 2.37e11 | 8.5 % |
| sampling | 2.0e10 | 0.7 % |
| fold sumchecks | 2.21e11 | 7.9 % |
| total | 2.79e12 | |

**L3 `Us9L 2,4,8` at 2^20:**
- unchanged: matrix-vector 5.54e11 and front end 4.51e11;
- encoding 7.13e11, because the level-0 code is half as long;
- hashing 1.33e11, because level 0 has half as many leaves;
- fold 1.84e11; OOD 2.1e8;
- total 2.05e12 (×0.734).

**L2 winner at 2^20 vs U2(2^32, 2^192):**
- unchanged: matrix-vector 4.05e11 and front end 6.35e11;
- encoding 3.06e11 vs 3.45e11;
- hashing 9.0e10 vs 1.42e11;
- fold 3.15e11 vs 3.98e11; OOD 2.4e10;
- total 1.786e12 vs 1.944e12 (×0.919).

**Sensitivity grid: 192 scenarios** (`ld_study.out` PART 4b, 4d):
- multiplication model: schoolbook, Karatsuba, CLMUL-limb or linear, all equal at `e = 128`;
- mixed product: coordinate-wise or a full multiplication;
- `H/M(128)`: 1, 4, 16 or 64;
- `nnz`: 3N, 6N or 12N;
- twiddles: in the symbol field or in GF(2^32).

**Results over the grid.**
- *L2 winner:* the class is PROOF-SIZE WIN ONLY at all three sizes in 180 scenarios, TRADE-OFF in 3, and flips in 9.
- *L3 `Us9L 2,4,8`:*
  - 2^20 cost ratio 0.622 (CLMUL, `H = 64·M`, `nnz = 3N`) to 0.902 (schoolbook, full mixed products, `H = M`,
    `nnz = 12N`, GF(2^32) twiddles);
  - 2^16 cost ratio 0.651 to 0.922;
  - stable YES in 86 scenarios, stable BREAK-EVEN in 40, flips in 66.
  - The 25 % threshold therefore lies inside the sensitivity range. Whether L3 clears it depends mostly on how expensive
    hashing is relative to field multiplication, and on `nnz/N`.
- *L1 `2,2,8` vs U1:* 2^20 cost ratio 0.586–0.931. It is never a stable YES, because its proof is ×1.04 at 2^16.
- *Cross-model check (after reading `recompute/`):* the re-computation's own cost model counts multiplication
  equivalents, with `H = 16 M`, `nnz = 3N` and a 9-scenario grid. It puts its L3(2,8) point at 2^20 at ×0.752 (range
  ×0.712–0.817). My model on the identical profile gives ×0.788 (range 0.717–0.926; `ld_compare.out` PART G). Both
  ranges straddle the 0.75 bar.

## 6. Bounds used: exact statement, source, hypothesis check

Unchanged from v1 (`RESULT_superseded_amendment1.md` §4; `INPUTS.md` B). Kernel audit: `axiom_audit.out`.

| ledger term | bound | named theorem (source) | hypotheses vs our codes | status |
|---|---|---|---|---|
| LD fold rows, γ (MCA, Johnson range) | `min(1, E0(n, K−1, n−e, η)/q)`, `E0` linear in `n` | ArkLib `CodingTheory.rs_mcaError_le_johnsonExceptionCount` (`CapacityBounds.lean:192`) | any finite field (char 2); any `domain : ι ↪ F` (affine OK); `1 < k < n`; `η > 0` ⇔ strictly below Johnson; for L2 applied over E with the domain inside B | kernel-checked |
| interleaving | factor 1, any radius | ArkLib `ProximityGap.mcaError_interleaved_eq` | `0 < t` | kernel-checked |
| UD fold rows, γ | `n/q` | ArkLib `ProximityGap.rs_mcaError_le_of_le_relUDR` | `0 < δ ≤ relUDR` | kernel-checked |
| list sizes | `⌊n(A−D)/(A²−nD)⌋` | ArkLib `Code.finset_card_le_pairwiseJohnson` | any code, any alphabet (covers interleaved RS) | kernel-checked |
| OOD collision | `(L·L_zk)²/2·((K−1)/q)^{t_ood}` | Zook Lemma 9.1 (+ root count) | no characteristic hypothesis | paper |
| private OOD answers | `r ≥ t` cells | Zook Lemma 9.3 | no characteristic hypothesis (`G02/PLAN.md` §2.2 confirmed) | paper |
| queries | `(1−δ)^t` | I01 `card_queries_le`; Zook Lemma 9.9 item 2 | uniform with replacement | Lean + paper |
| batching with lists | `L·L2/q`; `3·L0·L2/q` at η | Zook Lemma 9.9 item 3 | characteristic-free | paper |
| fold root terms | `(2+[LD])·L_s·L2/q` | Zook Thm 9.10 error vector | soundness term, no characteristic hypothesis | paper |

**Checked and not used** (PART 2):
- BCIKS20 Thm 5.1: correlated agreement only, `n²`.
- BCHKS25 Thm 1.5: correlated agreement only, linear in `n`.
- BCHKS25 Thm 4.6: MCA, linear in `n`. The paper's proof is a separable-case sketch that relies on the unpublished
  [Hab25]. Its printed constant is nonetheless kernel-checked in ArkLib as `CodingTheory.rs_mcaError_le_in_johnson_range`,
  derived from `E0` through `johnsonExceptionCount_le_comparisonEstimate` (both audits print only standard axioms).
  It is 2^4–2^20 weaker than `E0` (PART 2). With it, the re-computation finds L3 infeasible at 2^20 and 2^24 (its
  PART 6).
- BCGM25 Thm 9.2: MCA, `n²`.

**Independent confirmation (§10):** the `sourcecheck/` worker elaborated the Johnson-range MCA theorem and the
interleaving equality at `F = GaloisField 2 128` with an arbitrary injective domain and width 16. It built ArkLib from a
fresh clone at the pinned revision.

**Proven range for binary additive domains:** strictly below the Johnson radius (ECCC TR26-237).

**better.codes binary track:** certifies error ≤ 2^-128 at about the rate-1/2 Johnson radius for a 2^192-challenge,
`n = 2^21` interleaved instance. This is consistent with the linear-in-`n` counts used here.

## 7. The brief's §6 estimate, and the highest rate

**§6 items, unchanged from v1:**
1. *The remembered formula:* confirmed as BCIKS20 Thm 5.1. It is a correlated-agreement bound, and is superseded by
   kernel-checked linear-in-`n` MCA bounds.
2. *"L1 over GF(2^128) and L3 fail":*
   - true only under that bound;
   - L3 meets 2^-100 when list decoding is confined to short codes;
   - list decoding of long codes over GF(2^128) does fail, so L2 with 2^128 challenges is infeasible at 2^24.
   - The re-computation agrees. Its L3 with list decoding at every later level meets 2^-100 at 2^16 and 2^20, under
     the factor-1 ledger only. It fails at 2^24, where the level-1 code has length 2^20. With list decoding only from
     level 2 on, it meets 2^-100 at 2^24.
3. *"L1 over a 192-bit field breaks even on queried bytes":* true for symbol bytes. The proof is mostly Merkle paths,
   so L1's best proof is ×0.448 of U1. L1's cost is still at least BREAK-EVEN against U1, and ×1.5–2.4 against U.
4. *"L2 is the only configuration with a clear upside":* L2 is the only stable class above BREAK-EVEN. Its upside is
   proof size against U2; against U, most of its prover saving is the base-field layout, which U2 has without list
   decoding.

**Highest rate with `t_LD ≤ t_U`** (PART 5; unchanged): level 0 and the last level 1/4; aux 1/2. At rate 1/2, level 0
needs 205–219 queries against U's 151–152.

## 8. Proof work the composed protocol would still need (scientific verdict, §2.1)

Status per item:
- **exists** — in Zook, ArkLib or Bizook already;
- **adaptable** — a template exists, but it is not proved for Bizook;
- **open**.

The L3 column merges the `gaps/` worker's list (`gaps/L3_COMPOSED_GAPS.md`, items A1–G3). That worker wrote from SPEC
v3.4, the Zook Feb 25 text and the Lean targets, without reading my files. Items it marks as its own unchecked
derivation carry *[gaps, unchecked]*. Item letters refer to its file.

| argument | L3 (UD level 0, LD later levels, `W2` unique) | L1 / L2 (LD from level 0) |
|---|---|---|
| claim forms | **exists**: the back-end claims are existential over close messages and never call a decoder; only leaf bounds change (A1) | same |
| OOD claim and collision bound | **exists** in Zook (Lemma 9.1); **adaptable**: measure the collision on the level vector (body and carried cells), not on fresh pads (A2) | same, plus OOD for `W1` |
| switch with OOD (SW-OOD) | **adaptable** from Zook Lemma 9.9 items 2–3 and SPEC's SW; no uniqueness at level `s` is needed (A3; bound *[gaps, unchecked]*) | same |
| fold rounds at list levels | **adaptable** from Zook Thm 9.10's fold term; the Lean interface has plain CA, so a new MCA code hypothesis is needed (A4) | same, at level 0 too |
| stage start (SM1), structural and terminal laws | **exists**, unchanged (A5, A6) | same |
| composition across levels | **exists**: Bizook's single claim chain (generic I07) carries over; the new work is the per-level leaf bounds in the rows above (A7). *v2 of this file said "adaptable"; corrected.* | same |
| list sizes of interleaved padded codes | the theorem **exists** (ArkLib, any alphabet); its bridge to the interface's closeness predicate is not written, so **adaptable** (A8). *v2 said "exists"; refined.* | same |
| round bookkeeping | **adaptable**: Zook's OOD step has three errors in two rounds; merge them into one per-round bound, or split the round (A9) | same |
| extractor | **exists**: `E_B` reads only `W1`, which stays UD (B1); Zook's challenge-using extractors are not needed (B2) | **open**: `W1` must be list-decoded and a challenge-free selection rule found (`G02/PLAN.md` L395); conflicts with E00 FC-9(iii); lists of up to ~10^6 elements near Johnson |
| ZK of the OOD answers in characteristic 2 | Zook §9's lemmas have no characteristic hypothesis: **exists** (C1). SPEC §9 lists OOD values as a leak today; they need a new block of `Y` with its own coins: **adaptable** (C2). Private zero-evader cells in `W2` **adaptable**, the recommended option (C3a); a fresh mask oracle per switch **adaptable** (C3b); reusing level pads **open** (C3c). Triangular order and simulator **adaptable** (C4, C5). | same, plus `W1`'s OOD |
| ZK of every mask in characteristic 2 | unchanged masks **exist** (SM1–SM3, D1); INV-4 and the A-radius condition **adaptable** (D3, D4); `W2` should stay unique-decoded (D2, *[gaps, unchecked]*; see below) | L1 as L3. L2/U2 **open**: masks over E packed as `[E:B]` B-cells, the gadget, the hidden linear claim with E-valued `σ1` against B-valued `f1` |
| terminal blinder `γ` at list radius | **exists** in Zook (Thm 7.1, Lemma 7.4); **adaptable** as a list version of N6′ (E1); TERM unchanged (E2) | same |
| Johnson-range MCA producer in Lean | **adaptable**: the ArkLib theorem exists; RS.C03 changes from CA at relUDR to MCA in the Johnson range (F) | same |
| Lean statements | top-level capstone unchanged; about nine integrated leaf statements change premises or bounds, which reopens integrated cards and their frozen checks; schedule, coin, ledger, observation and profile layers are restated (F) | more, since level 0 changes too |
| verifier kernel factorization (FC-7) with an OOD row | **open**, efficiency only (G1) | same |
| profile rule and numerics | **new**: level-0 rate 1/2 (SM-R at 1/4 was a user decision), a per-level regime rule, V04-style numerics | same |

**The `gaps/` worker's bottom line** (its own assessment): with the private cells in `W2` (C3a), every soundness and
zero-knowledge argument L3 needs is existing or adaptable. Only C3(c) and the efficiency item G1 are open.

**My check of it.** I would change no status, with one nuance on D2. Listing `W2` as well is a design choice, not an
impossibility. My ledger already charges `W2`'s list size in every term (Zook's `|Λ(C_zk)|` factor). What it adds to
the proof work is `W2`'s own OOD step and private cells, which Zook avoided because of the padding complication (Zook
L1043–1046).

**Its error terms against my ledger.** For a unique-decoded `W2` and one OOD sample, each of its error terms (A2–A4, E1,
G2) is no larger than the term my ledger charges:
- `C(L,2)·(K−1)/q ≤ L²/2·(K−1)/q`;
- `(1−δ)^t (1−1/q) + L/q ≤ (1−δ)^t + L/q`;
- the fold root term `2·L(w)/q ≤ 3·L/q`, because the pairwise list bound I use is alphabet-free and so covers every
  width `w`.

**Two differences between its L3 and my best L3 points.**
- My best L3 points (`Us9L`, `Us13L`) list-decode `W2` too. With `W2` unique (`Us9U 2,4,8`), L3 against U is
  BREAK-EVEN at 2^16 and TRADE-OFF at 2^20 and 2^24 (proof ×1.05–1.07, cost ×0.71–0.77). Against its rate-matched
  control it is BREAK-EVEN (proof ×0.89–0.93, cost ×1.00) (`ld_compare.out` PART E).
- OOD private cells: `gaps/` needs one combined answer per switch, `(S−1)·t_ood` cells in all. My model charges per-column
  answers, `m_s·t_ood` = 16 cells per list level and sample. The difference in cost is negligible.

## 9. Caveats

- Every number is an estimate from a stated model. Nothing was measured. A YES would have meant "worth prototyping",
  not a speedup.
- The performance verdict depends on the classification rule's requirement of no flip across sizes.
  - Under the primary unit costs L3 flips at 2^16 by 1.3 points (×0.763 against the 0.75 bar).
  - In 86 of 192 unit-cost scenarios it would be YES at all three sizes.
- The proof-size estimate excludes salts. With a 16-byte salt per opened leaf, the headline ratios move by at most
  0.004, all slightly downward, so no class changes.
- The cost estimates are floating point; every feasibility, query and list decision is exact.
- Ledger policy: the classes above use column union. Factor-1 results are in PART 4b/4d; they lift some L3 points
  (e.g. `Us13L 2,4,8`) but do not change either verdict.
  - Factor 1 is itself proved at any radius (`mcaError_interleaved_eq`); column union is SPEC's both-ledgers rule.
  - The re-computation checks its list-decoded profiles under factor 1 only. Under both ledgers, each one it reports
    misses 2^-100 by 0.7–1.8 bits (`ld_compare.out` PART B).
- The list-decoding ledger is a model. Each term is a theorem instance; the composition is new mathematics (§8).
- **Baseline rate** (found after reading `recompute/`): the brief's matched baselines run the SPEC rule (level 0 at rate
  1/4).
  - For L2 and L3, the prover-cost gains above come from level 0 at rate 1/2, which unique decoding can also use.
  - For L1 `2,2,8` at 2^20, level 0 at rate 1/2 accounts for ×0.738 of its ×0.725. The remaining factor ×0.983 comes
    from list decoding with rate 1/2 at the later levels, which unique decoding cannot use.
  - With rates held fixed, list decoding changes proof size, not prover cost (paragraph under the verdicts; §3).
- **Radius grid** (found by the comparison, §12): my sweep gives every list-decoded level the same per-round MCA budget
  (`beta`).
  - The re-computation instead places every list-decoded level at the same fraction of the way to Johnson. That grid
    finds points mine misses when both a long and a short later level are list-decoded: L3 at 2^20, factor 1.
  - In my model those points are BREAK-EVEN against U (proof ×0.94, cost ×0.79) and against UD at the same rates. No
    class changes, but the sweep does not cover every radius allocation.
- **Byte conventions:** my byte counts omit the S+3 Merkle roots, which the re-computation counts; ratios change by at
  most 0.00015 (PART F). When the last level is list-decoded, the re-computation also counts one OOD answer for `G_a`
  (16 bytes, one read). `gaps/` E1 says that answer is not needed.

## 10. Helper workers (merged after my numbers were final)

Their files were read as data. I changed none of them.

**`sourcecheck/`** (`AxiomAudit.lean/.out`, `BUILD_PROVENANCE.txt`, `johnson_count.py/.out`):
- **Build.** It built ArkLib from a fresh clone at the pinned `51a35e41` (Lean v4.35.0, 290 modules, exit 0). It did
  not use the repository's `.lake`. `diff -rq` against the repository's copy shows no differences, so its audit and
  mine concern the same source.
- **The one `sorry`.** The build log reports one `sorry`, at `CapacityBounds.lean:315`. I checked the pinned copy:
  that declaration is `exists_rs_epsCa_large_near_capacity`, a lower-bound family over prime fields marked "external
  admit [KKH26]". Nothing in this study uses it.
- **Axioms.** It audited 17 theorems, a superset of what this study relies on: the Johnson-range MCA count and its
  printed-constant corollary, the interleaving equality and inequalities, the relUDR baseline, the list-size theorems,
  and ArkLib's OOD lemmas. Every one prints only `[propext, Classical.choice, Quot.sound]`. The re-computation's own
  audit (`recompute/axioms_check.txt`, 6 theorems) agrees.
- **Hypotheses.** `rs_mcaError_le_johnsonExceptionCount` and `mcaError_interleaved_eq` elaborate at
  `F = GaloisField 2 128` (`CharP 2`), with an arbitrary injective domain `ι ↪ F` and width 16. This settles in Lean
  the characteristic and domain-type hypotheses (additive subspace domains included), and the interleaving factor 1 at
  any radius.
- **Column union.** It made no separate statement on column union. Since factor 1 is proved at any radius, column union
  is a policy choice (§9).
- **`E0` table** (48 points, rates 1/2–1/8, `n = 2^12`–`2^24`): 47 rows equal my `arklib_E0` (same `m`, log2 within
  0.006). The 48th uses `η` from the real radius rather than the integer one, so its `m` is 83 against my 79. My value
  is the lower, and is the one the theorem gives at that integer radius (`ld_compare.out` PART C).

**`gaps/`** (`L3_COMPOSED_GAPS.md`): merged into §8, with my check of its bottom line and of its error terms against my
ledger.

## 11. Not obtained

- Zook's Nov 16 2026 revision.
- [Hab25].
- The papers [DKT26] and Jo 2026/1432; the study relies on kernel-checked ArkLib statements instead.
- The BCIKS20 journal version.

Every source used is pinned in `SOURCES.md`.

## 12. Comparison with the independent re-computation (`recompute/`)

I opened `recompute/` only after my v2 numbers were final (§1). Its script's docstring says it read no other LD_STUDY
file. It wrote its own exact-rational script from SPEC v3.4, B01, the brief and the ArkLib statements.

**What it computed:**
- the baseline U;
- L3(2,8): level 0 UD at rate 1/2, every later level list-decoded at 1/8, `W2` UD at 1/4, one OOD sample. Its radius is
  a fraction `φ ∈ {1/10, …, 9/10}` of the way from UDR to Johnson;
- UD controls U(2,4) and U(2,8);
- L3 with list decoding only from level 2;
- the printed BCHKS25 constant;
- a 9-point prover sensitivity grid.

All checks are in `ld_compare.out`.

**Agreement on every quantity both studies compute:**
- **Unique-decoding profiles** (PART A): U, U(2,4) and U(2,8) at all three sizes are identical. That covers `λ_q`,
  reads, every level `(n, K, t)`, `W2`, the error to three decimals, and the bytes once its Merkle roots are added. U
  also equals SPEC v3.4 §13.1 in both studies.
- **List-decoded levels** (PART B): at all 9 list-decoded levels it printed, the query count `t`, `E0` and the DKT
  parameter `m` are identical.
- **Ledger** (PART B): my ledger, evaluated on its 5 exact list-decoded profiles under factor 1, gives totals within
  0.001–0.010 bits of its own. The term groups agree to the printed digit, except where the next paragraph says.
- **Bytes and reads** (PART G): on its profiles, my byte count equals its count minus the roots and its `G_a` OOD
  answer. My reads equal its reads minus that one answer.

**Modelling differences** (none is an error on either side):

| item | re-computation | this study | effect |
|---|---|---|---|
| list-size theorem | q-ary Johnson (`lambda_interleaved_le_of_le_johnson`, alphabet-free form), e.g. L = 60 | pairwise Johnson (`finset_card_le_pairwiseJohnson`), e.g. L = 14 | both kernel-checked; enters only terms below 2^-107 (OOD) and 2^-115; totals within 0.01 bit |
| ledger for LD profiles | factor 1 only (U under both ledgers) | classes under both ledgers (column union), factor 1 reported | its 4 budget-meeting LD profiles miss 2^-100 by 0.7–1.8 bits under both ledgers (PART B); its L3 results correspond to my factor-1 results |
| radius grid | same fraction `φ` of the way to Johnson at every LD level | same per-round budget `beta` at every LD level | its grid finds all-later-levels L3 points at 2^20 (factor 1, reads 7,116) that mine misses (my only point there: reads 8,843); in my model they are BREAK-EVEN vs U (proof ×0.939, cost ×0.788; PART G), so no class changes |
| OOD privacy | one extra pad per column of each LD level (`κ ≥ t+1`); this is `gaps/` option C3(c), which `gaps/` marks open | per-column private cells in `W2` (C3(a)-like, adaptable) | about 16 cells per LD level either way; no class changes |
| small constants | root factor 2; `C(L,2)` OOD; switch `+1/q`; one OOD answer for `G_a` | root factor 3; `L²/2`; switch `+L·L2/q`; none for `G_a` | ≤ 0.01 bit; 16 bytes |
| bytes | counts the S+3 roots | omits them | ratios ±0.00015 (PART F) |
| prover model | multiplication equivalents, `H = 16 M`, `nnz = 3N`, 9 scenarios | bit operations, `H = 4·M(128)`, `nnz = 6N`, 192 scenarios | its L3(2,8) at 2^20: ×0.752 (0.712–0.817) there, ×0.788 (0.717–0.926) here; both straddle 0.75 |

**Decision-relevant conclusions, all shared:**
- L3 with list decoding at every later level is feasible at 2^16 and 2^20 under factor 1, and infeasible at 2^24.
- Confining list decoding to short codes makes 2^24 feasible.
- The printed BCHKS25 constant does not suffice at 2^20 or 2^24; the DKT26 count `E0` is needed.
- L3's prover saving sits at the 25 % boundary.
- No point in either study is YES at all three sizes. In my model its best points are:
  - L3(2,8): BREAK-EVEN at 2^16 and 2^20, infeasible at 2^24;
  - L3 from level 2: TRADE-OFF at 2^20 (proof ×1.008, cost ×0.736) and YES at 2^24 (proof ×0.969, cost ×0.718).

**What the comparison added.** The re-computation's UD controls showed that U(2,8) already has L3(2,8)'s prover saving
(it reports −24.7 % and −24.8 % at 2^20). I had those controls in my sweep (the Urate family) but had not set them
against the list-decoding points. `ld_compare.out` PART E now does, for every configuration: see the paragraph under
the verdicts, §3, and §9.

**Discrepancies:** none in shared quantities. The modelling differences above change no class and neither verdict.

## 13. Files and reproduction (repository root)

```
python3 -I evidence/LD_STUDY/ld_study.py --jobs 7 <scratch>/points.json > evidence/LD_STUDY/ld_study.out
python3 -I evidence/LD_STUDY/ld_compare.py <scratch>/points.json > evidence/LD_STUDY/ld_compare.out
lake env lean evidence/LD_STUDY/axiom_audit.lean > evidence/LD_STUDY/axiom_audit.out 2>&1
```

The points file (about 192 MB) is not kept in the repository.
- Its sha256 is `d059eaa733f456cd32f83586f1e8e8305a303c14b8637898834e33c6eb8f7cad`; `ld_compare.out` prints it.
- A rerun of the current `ld_study.py` (after its docstring edit) reproduced it and `ld_study.out` byte for byte.
- Runtime: `ld_study.py` about 2 min with `--jobs 7` on 8 cores; `ld_compare.py` about 10 s.

| file | content |
|---|---|
| `ld_study.py` / `.out` (v2) | PART 0 fields; PART 1 SPEC reproduction; PART 2 bounds and §6; PART 3 sweep (945 configurations × 3 sizes × 2 ledgers) with matched baselines; PART 4a–4d verdicts, sensitivity and best points; PART 5 highest rate. Deterministic; output identical for any `--jobs`. |
| `ld_compare.py` / `.out` | Written after reading the helper workers' files. Imports `ld_study.py` unchanged; reads, as data, the points file, `recompute/recompute.out` and `sourcecheck/johnson_count.out`. PART A–C cross-checks; D the re-computation's configuration in my sweep; E rate-matched controls; F Merkle roots; G the re-computation's points in my model. |
| `INPUTS.md` (v2) | All inputs, formulas, unit costs and the verdict procedure. |
| `SOURCES.md` | Sources with hashes; not obtained. |
| `axiom_audit.lean` / `.out` | The 13 library theorems used, all on standard axioms. |
| `*_v1.*`, `RESULT_superseded_amendment1.md` | v1 (before amendment 2), verbatim. |
| `recompute/`, `sourcecheck/`, `gaps/` | The helper workers' files, unchanged by me (§10, §12). |
| `BRIEF.md` | The brief, unchanged by me. |
| `SHA256SUMS` | sha256 of every file in this directory and its subdirectories, except itself. |
