**YES** — by the amended decision rule of BRIEF §2. This verdict is **pending the independent re-computation of BRIEF §7.4**, which a second worker will do; this worker was told not to.

# LD_STUDY result: is a list-decoding variant of Bizook worth building?

Session LD_STUDY worker, 2026-11-21.
- **Inputs:** `BRIEF.md` (amended §2/§3), SPEC v3.4 (`evidence/G03/SPEC.md`), B01 v1.2.
- **Write scope:** only `evidence/LD_STUDY/`. No target, SPEC, Lean module, `tasks.json` or other task's file was changed.
- **Decision rule:** BRIEF §2 as amended on 2026-11-21. The coordinator's amendment arrived during the study, before any
  result had been read. No number below is interpreted against the old 25 % / 1.25× rule.

## 1. Answer

**Which configuration passes, and why it is a real list-decoding gain: L3 over GF(2^128).** It proves the same statement
as U (field-valued R1CS over GF(2^128)) and keeps the unique-decoding extractor. It meets every condition at all three
sizes, under both the factor-1 and the column-union ledger. The best balanced instance is `L3 | Us9L | rates 2,8,8 | 1 OOD`:
- level 0 stays unique-decoding but at rate 1/2;
- the long middle levels stay unique-decoding at rate 1/8;
- list decoding is used only on the short last level (`n = 2^12`) and on the aux word `W2` (`n = 2^10`), with one
  out-of-domain sample each.

| N | total error (column union) | reads | est. bytes | bytes ×U | prover proxy ×U | full-B01 prover ×U (sensitivity) |
|---|---|---|---|---|---|---|
| 2^16 | 2^-100.166 | 5,980 | 296,320 | **0.882** | **0.627** | 0.778 |
| 2^20 | 2^-100.042 | 7,498 | 403,968 | **0.895** | **0.636** | 0.762 |
| 2^24 | 2^-100.349 | 9,450 | 546,496 | **0.939** | **0.644** | 0.749 |

**What the gain is.** It is a prover gain of about 36 %: the level-0 code is half as long. The proof does not grow; it is
6–12 % smaller.

**Why list decoding is needed for it.** Raising level 0 to rate 1/2 costs +72 KB of openings at 2^20 (247 instead of 151
rows). List decoding on the last level, `G_a`, `W2` and `G2` saves about 113 KB.
- The same rates with unique decoding everywhere (control `Urate|2,8,8`) give proof ×1.11 / ×1.16 / ×1.09.
- No unique-decoding rate change meets condition 2, except U itself.
- So the gain is attributable to list decoding.

**What it depends on.**
- Every error term instantiates a named, hypothesis-checked theorem (§4). The key one is ArkLib's kernel-checked
  Johnson-range MCA bound `CodingTheory.rs_mcaError_le_johnsonExceptionCount`. It has no characteristic or domain
  hypothesis and its exception count is linear in `n`. That is what makes small list-decoding levels affordable over
  GF(2^128).
- The *composition* — a list-decoding claim chain with out-of-domain steps for Bizook — is new mathematics (§7).

**L2 also meets the rule (95 configurations), but not because of list decoding.**
- *Field:* it needs a 2^192 challenge field. With 2^128 challenges no configuration is feasible at 2^24.
- *Statement:* it proves R1CS over the base field.
- *Cause of the gain:* base-field symbols. The unique-decoding control `U2` (base-field level-0 symbols, GF(2^128)
  challenges, no list decoding) meets the rule in 30 configurations, e.g. proof ×0.94 and proxy ×0.15 at 2^20.
- *Prover cost:* under the fuller B01 cost model L2's prover gain mostly disappears (×0.81–1.34), because its sumcheck
  work runs in the 192-bit field.

**L1 does not meet the rule**, so the answer is no for L1 with bounds verified (not "not established").
- A 160- or 192-bit field costs ×1.56 or ×2.24 per multiplication.
- Its only configuration meeting conditions 1–3 at 2^20 (`2,8,8`: proof ×0.737, proxy ×0.991) fails condition 2 at 2^24
  (proxy ×1.003).

## 2. Decision rule, applied (BRIEF §2 as amended)

| condition | L3 (GF(2^128)) | L2 (2^192 challenges) | L2 (2^128 challenges) | L1 (2^160 / 2^192) |
|---|---|---|---|---|
| 1. error ≤ 2^-100, each term a checked theorem | yes (§4) | yes | infeasible at 2^24 (factor 1); infeasible at 2^20 (column union) | yes |
| 2+3 at 2^20 | 39 configurations (factor 1) / 20 (column union) | 98 / 98 | 12 / 0 | 1 / 1 (160-bit) |
| condition 2 also at 2^16 and 2^24 | **22 / 12 → YES** | **95 / 95 → YES** (attributable to base-field symbols) | 0 | 0 (fails at 2^24) |
| control without list decoding | `Urate`: 0 configurations meet 2+3 at any size | `U2`: 30 configurations meet the rule | — | — |

"Configuration" = family, fields, regime rule, rates (level 0, levels ≥ 1, aux) and OOD sample count. The radius
allocation `β` and `λ_q` are re-chosen per size, as SPEC v3.4 re-chooses `λ_q`.

## 3. Key table (estimates; prover proxy = committed symbols × encoding cost; both are stated models, not measurements)

### 3.1 Baseline U (SPEC v3.4; reproduced exactly by `ld_study.py` PART 1)

| N | λ_q | total error (column union / factor 1) | reads | est. bytes (symbols + Merkle + non-oracle) | prover proxy (bit-ops) |
|---|---|---|---|---|---|
| 2^16 | 101 | 2^-100.428 / 2^-100.430 | 5,637 | 336,016 (80,240 + 245,824 + 9,952) | 6.223e10 |
| 2^20 | 102 | 2^-100.618 / 2^-100.645 | 7,678 | 451,616 (112,192 + 328,768 + 10,656) | 1.306e12 |
| 2^24 | 103 | 2^-100.521 / 2^-100.994 | 9,757 | 582,160 (145,216 + 426,048 + 10,896) | 2.596e13 |

Merkle authentication paths are 73 % of U's bytes. Any query reduction therefore shows up mostly through the paths.

### 3.2 Headline configurations, all three sizes

Ratios are against U at the same size. "Full" is the B01-style whole-prover sensitivity (§8).

| configuration | statement | 2^16 bytes / proxy | 2^20 bytes / proxy | 2^24 bytes / proxy | full ×U (2^20) | rule |
|---|---|---|---|---|---|---|
| **L3 `Us9L 2,8,8 o1`** (column union) | as U | 0.882 / 0.627 | 0.895 / 0.636 | 0.939 / 0.644 | 0.762 | **YES** |
| L3 `Us9L 2,4,8 o1` (column union; max prover gain) | as U | 0.947 / 0.544 | 0.961 / 0.546 | 0.997 / 0.548 | 0.703 | YES (thin margin at 2^24) |
| control `Urate 2,8,8` (no list decoding, same rates) | as U | 1.162 / 0.632 | 1.109 / 0.637 | 1.086 / 0.644 | 0.762 | no (proof worse) |
| L2 `F192 s32 8,8,8` (best proof, factor 1) | R1CS over GF(2^32) | 0.460 / 0.504 | 0.461 / 0.528 | 0.474 / 0.549 | **1.264** | YES (rule) |
| L2 `F192 s32 2,2,4` (best proxy, factor 1) | R1CS over GF(2^32) | 1.013 / 0.134 | 0.999 / 0.132 | 0.993 / 0.137 | 0.901 | no (fails at 2^16) |
| control `U2 F128 s32 4,4,4` (no list decoding) | R1CS over GF(2^32) | 0.913 / 0.148 | 0.936 / 0.151 | 0.940 / 0.156 | 0.477 | meets the rule (control) |
| L1 `F160 8,8,8` (best proof) | R1CS over GF(2^160) | 0.493 / 3.107 | 0.478 / 3.115 | 0.481 / 3.115 | 2.574 | no (prover) |
| L1 `F160 2,2,4` (best proxy) | R1CS over GF(2^160) | 1.137 / 0.782 | 1.068 / 0.779 | 1.035 / 0.779 | 1.050 | no (proof) |
| L1 `F160 2,8,8` (only L1 meeting 2+3 at 2^20) | R1CS over GF(2^160) | 0.815 / 0.977 | 0.737 / 0.991 | 0.705 / 1.003 | 1.184 | no (2^24) |

### 3.3 Where L3 `Us9L 2,8,8` saves bytes at 2^20 (column union, `λ_q = 102`)

| oracle | U: queries, bytes | L3: regime, queries, bytes | Δ bytes |
|---|---|---|---|
| `O_0` (16 cols) | 151 at `n = 2^18`: 125,632 | UD rate 1/2, 247 at `2^17`: 197,600 | +71,968 |
| `O_1` (16 cols) | 124 at `2^15`: 91,264 | UD rate 1/8, 113 at `2^16`: 86,784 | −4,480 |
| `O_2` (16 cols, last) | 138 at `2^11`: 83,904 | **LD** `δ = 0.683`, list ≤ 11, 62 at `2^12`: 39,680 | −44,224 |
| `G_a` | 138: 50,784 | 62: 24,800 | −25,984 |
| `W2`, `G2` | 133 each: 2 × 44,688 | **LD** `δ = 0.629`, list ≤ 14, 69 each: 2 × 23,184 | −43,008 |
| non-oracle | 666 cells: 10,656 | 546 cells incl. 17 OOD answers: 8,736 | −1,920 |
| **total** | **451,616** | **403,968** (×0.8945) | **−47,648** |

Largest error terms at this point: the switch and terminal query terms, about 2^-102 each. The list-decoding fold rows
of the last level are ≤ 2^-103.4 even with the column-union factor.

The zero-knowledge overhead is **17 cells**: 16 uniform cells for the last level's OOD answers and 1 for `W2`'s, all in
`W2` (private zero-evader, Zook Lemma 9.3). L2 and L1 need 33–65 such cells.

## 4. Bounds used: exact statement, source, hypothesis check

Full statements are in `INPUTS.md` §B. Kernel audit: `axiom_audit.lean` / `.out` checks 13 theorems at ArkLib
`51a35e41` and z-lean `d6202f1f`; every one depends only on `propext, Classical.choice, Quot.sound`.

| term in the ledger | bound | named theorem (source) | hypotheses vs our codes | status |
|---|---|---|---|---|
| list-decoding fold rows, γ (MCA, Johnson range) | `min(1, E0(n, K−1, n−e, η)/q)`, `E0` linear in `n` | ArkLib `CodingTheory.rs_mcaError_le_johnsonExceptionCount` (`CapacityBounds.lean:192`; docstring credits [DKT26]) | any finite field (char 2 included; "No characteristic hypothesis is needed"); `domain : ι ↪ F` arbitrary, so affine subspaces qualify; `1 < k < n`; `η > 0` ⇔ strictly below Johnson; `k` = padded `K`; C01 identifies Bizook's novel-basis code | kernel-checked |
| interleaving (fold rows on `m′` columns) | factor 1, any radius | ArkLib `ProximityGap.mcaError_interleaved_eq` | `0 < t` | kernel-checked |
| unique-decoding fold rows, γ | `n/q` | ArkLib `ProximityGap.rs_mcaError_le_of_le_relUDR` | `0 < δ ≤ relUDR` (as U) | kernel-checked |
| list sizes (root, batching, OOD terms) | `⌊n(A−D)/(A²−nD)⌋`, `D = K−1`, `A = n−e` | ArkLib `Code.finset_card_le_pairwiseJohnson` | any code over any alphabet, pairwise agreement `≤ D`, `nD < A²`; distinct interleaved RS codewords agree on `≤ K−1` rows | kernel-checked |
| OOD collision | `(L·L_zk)²/2 · ((K−1)/q)^{t_ood}` | Zook Lemma 9.1 (and Lemma 9.9's OOD item); root count of a degree `≤ K−1` polynomial | no characteristic hypothesis (read in full, proof is a union bound) | paper (Feb 25 text) |
| private OOD answers (zero knowledge) | `r ≥ t` extra cells, error `max{ε, 1/(q^t−1)}` | Zook Lemma 9.3 | no characteristic hypothesis (linear algebra over any field) — `G02/PLAN.md` §2.2 **confirmed** | paper |
| switch / terminal queries | `(1−δ)^t` | I01 `card_queries_le`; Zook Lemma 9.9 item 2 (unique OOD-consistent element) | uniform with replacement (INV-6) | Lean (I01) + paper |
| batching with lists | `L_{s+1}·L2/q` at switches; `3·L0·L2/q` at η | Zook Lemma 9.9 item 3 (union over the list × `ε_zero = 1/q`); Schwartz–Zippel | characteristic-free | paper |
| fold-row root terms | `(2 + [LD])·L_s·L2/q` | Zook Thm 9.10 error vector (`ℓ_zk·|Λ|·|Λ_zk|/|F|`) | the ZK clause of Thm 9.10 assumes `char ≠ 2` (from Thm 6.2's masks), but this soundness term does not | paper |
| front end | `ℓ/q, 1/q, 3/q, 2/q, 2/q` | SPEC §8.3 (as U) | unchanged | [REV] |

**Checked, not used for the verdict** (PART 2 of `ld_study.out` evaluates them side by side):
- *BCIKS20 Thm 5.1* (ePrint 2020/654, July 3 2021 text). Correlated agreement, not MCA. Threshold
  `(m+½)^7 n²/(3ρ^{3/2})` at `δ ≤ 1 − √ρ − √ρ/(2m)`, `m ≥ 3`. Covers any `D ⊆ F_q` and any characteristic (App. B.1
  Hasse derivatives; App. C inseparable factors).
- *BCHKS25 Thm 1.5* (ePrint 2025/2055). Correlated agreement, linear in `n`.
- *BCHKS25 Thm 4.6*. List / mutual correlated agreement with twice the multiplicity. Its proof is a separable-case sketch
  credited to an unpublished note [Hab25]. ArkLib `rs_mcaError_le_in_johnson_range` proves its printed constant.
- *BCGM25 Thm 9.2* (ePrint 2025/2051). MCA for every polynomial generator, `(m+½)^7 d n²/(3ρ^{3/2}|F|)`, with a full
  proof in any characteristic. Its Lemma 10.1 costs factor `k` for interleaving.
- *z-lean* `rs_MCA_list_decoding_bound` (`n²` factor) and `IsListDecodable_squared_johnson_MDS` (list `≤ n²`,
  single-column only).

Ranking at the parameters used: the ArkLib count is the smallest. For example at `n = 2^18` just above unique decoding,
the MCA counts are 2^25.65 (ArkLib), 2^32.71 (BCHKS25 4.6) and 2^50.06 (BCGM25 9.2).

**Where the proven range ends for binary fields** (ECCC TR26-237, Dao–Kominers–Thaler–Zheng, Oct 2026).
Beyond-Johnson proximity gaps fail on binary additive domains:
- superpolynomial exceptions approaching the 50 % rate-1/4 Johnson agreement;
- `2N − 2` exceptions at exactly 1/2 at rate 1/4 on every proper affine binary domain;
- quadratic counts at the rate-1/16 Johnson threshold.

The only every-characteristic result past Johnson (Jo, ePrint 2026/1432, as described there) gains a constant number of
positions at `O(N^6)` exceptions. Every sweep here therefore stays strictly below the Johnson radius.

**better.codes binary track (sanity check).** A binary interleaved RS instance is kernel-certified with
`certifiedGammaError ≤ 2^-128` at radius `78622925/2^28 ≈ 0.2928932`, essentially the rate-1/2 Johnson radius. The
instance has `BF64.Ext3` (2^192) challenges, an additive domain of `2^21`, interleaving 64 and rate 1/2, with ArkLib
`34a834c6`. This agrees with linear-in-`n` exception counts and is inconsistent with an `n²` bound being needed.

## 5. Highest rate at which list decoding needs no more queries than U at its own rate (1/4)

Least query count over feasible list-decoding points (factor 1); U's count in brackets.

| level class | 2^16 | 2^20 | 2^24 | highest rate with `t_LD ≤ t_U` |
|---|---|---|---|---|
| level 0 [U 152 / 151 / 152] | 1/2: 219, 1/4: 103, 1/8: 68 | 1/2: 205, 1/4: 102, 1/8: 68 | 1/2: 205, 1/4: 103, 1/8: 69 | **1/4** |
| last level and `G_a` [U 137 / 138 / 140] | 1/2: 156, 1/4: 78, 1/8: 55 | 1/2: 158, 1/4: 75, 1/8: 55 | 1/2: 160, 1/4: 76, 1/8: 55 | **1/4** |
| aux `W2`/`G2` [U 127 / 133 / 132] | 1/2: 110, 1/4: 68, 1/8: 59 | 1/2: 103, 1/4: 72, 1/8: 51 | 1/2: 110, 1/4: 77, 1/8: 53 | **1/2** |

Spending the radius on rate alone (rate 1/2 at level 0 with list decoding) would cost more queries than U. Over
GF(2^128), list decoding at level 0 is also infeasible at 2^20 and 2^24. The winning trade therefore spends the radius
twice:
- **on rate**, by raising level 0 to 1/2 while keeping it unique-decoding;
- **on queries**, by list-decoding the short codes at rate 1/8.

## 6. The brief's §6 estimate, item by item

1. **The formula "as remembered" — confirmed.** It is exactly BCIKS20 Thm 5.1's threshold. PART 2 reproduces the
   brief's table at λ = 102: 80/123 queries; 2^-90.4, -82.4, -74.4, -66.4 over 2^128; 2^-154.4, …, -130.4 over 2^192.
   But it is a correlated-agreement bound, not the MCA the list-decoding fold needs. It is also superseded by proved,
   kernel-checked bounds linear in `n`: for example at `n = 2^11`, 2^18.8 instead of 2^36.6.
2. **"L1 over GF(2^128) and L3 fail the error budget" — true for that bound only.**
   - Refuted for L3 under the proved bounds: L3 meets 2^-100 under both ledgers when list decoding is limited to codes
     with `n ≤ 2^12`.
   - Confirmed for list decoding of long codes over GF(2^128): at 2^20 level 0 alone exceeds the budget (≥ 2^-102.4 per
     fold row × 4). At 2^24 even `n = 2^19` fails. Hence L3 with list decoding at *all* later levels, and L2 with 2^128
     challenges, have no feasible point at 2^24.
3. **"L1 over a 192-bit field roughly breaks even on queried bytes" — confirmed for symbol bytes, refuted for the
   proof.** The proof is mostly Merkle paths, which scale with the query count: best L1 proof ×0.48. L1 nevertheless
   fails the prover condition (×1.56 per multiplication at 160 bits, ×2.24 at 192), and no L1 configuration meets the
   rule.
4. **"L2 is the only configuration with a clear upside" — refuted.**
   - L2 does meet the rule, but only with 2^192 challenges and with a gain from base-field symbols (`U2` control).
   - Its prover gain does not survive the fuller cost model.
   - L3 meets the rule with the statement and field unchanged.

## 7. New mathematics the winning configuration (L3) needs

| item | what is needed | status |
|---|---|---|
| Soundness of the list-decoding last stage and of a list-decoded `W2`, with OOD steps | Claims over lists with OOD-pinned elements. OOD constraints are batched into the running claim at the last switch (`O_{S−1}`) and at η (`W2`). Bad events: OOD collision (Zook L9.1); queries (L9.9.2); batching (L9.9.3); fold rows by MCA plus list root terms (Thm 9.10 shape); γ with list-decoded codes (MCA at width 1 plus list union); TERM unchanged. Bizook's F^sm, SW-with-pads and N6′ blocks (`SOUNDNESS_SMALLMASK.md`) must be re-proved for these codes, and the state function extended. | **adaptable** from Zook §9.6 (Lemma 9.9 proof) and Thm 9.10. Not proved for Bizook anywhere. |
| Extractor | Level 0 stays unique-decoding, so `E_B`, AGR and I04/C07 apply unchanged. No list search, so E00 FC-9 is kept. | **exists** |
| Zero knowledge of the OOD answers in characteristic 2 | Private zero-evader with 17 uniform cells in `W2` (`σ2` zero on them except through the batched OOD claim, an INV-1 analogue). Extend the triangular L-TRI argument (SPEC §9) by the OOD-answer blocks. | **adaptable**: Zook Lemma 9.3 and 9.8 are characteristic-free. Thm 9.10's ZK clause needs `char ≠ 2` only through masks Bizook does not use. |
| Johnson-range MCA in Lean, bridged to Bizook | The ArkLib theorem exists. Needed: rational-radius casts, the C01 code identity and the interleaved form, as for the unique-decoding path (S06/I00). | **adaptable** |
| Interleaved list size | — | **exists** (ArkLib `Code.finset_card_le_pairwiseJohnson`) |
| Profile rule and numerics | Level-0 rate 1/2 under SM-R (SM-R at 1/4 was a user decision, v3.3); a per-level regime/rate rule; OOD cells in `K2`; V04-style kernel numerics. | **new** (policy decision + finite computation) |
| Verifier cost | OOD rows add dense kernel entries (`O(K_{S−1}) + O(K2)`). `basis_block_factor` holds at any point, so FC-7 stays `N`-independent. | **adaptable** |

**If L2 were pursued**, add:
- a list-decoding extractor that searches the decoded list of `W1` — this conflicts with E00 FC-9(iii); status open;
- re-derivation for base-field R1CS: front masks and fold coins over the extension (`[E:B]` base cells each); the
  product gadget over `E`; the hidden linear claim with `E`-valued `σ1` against base-field `f1`; pads stay base-field.

## 8. Caveats and sensitivities

- **Pending second-worker re-computation** (BRIEF §7.4). `INPUTS.md` is self-contained for that purpose.
- **Prover proxy.** The brief's proxy counts committed symbols × additive-FFT cost. It is a proxy, not a measurement.
  - L3's gain survives every variant: no `log K` factor ×0.68, Karatsuba ×0.64, CLMUL count ×0.64, full-B01 whole
    prover ×0.75–0.78 at the balanced point.
  - L2's does not: full-B01 ×0.81–1.34.
- **Proof size** is an estimate: one path per opened leaf, 32 B per node, no cap, no deduplication. Adding a 16-byte
  salt per opened leaf (SPEC §17) gives the L3 balanced point ×0.878 / 0.891 / 0.935.
- **Ledger policy.**
  - L3's YES holds under the SPEC v3.4 "both ledgers" convention (12 configurations under column union).
  - Against U re-selected under factor 1 only (`U-f1`, 2^24 at `λ_q = 102`, an archived shape), the L3 balanced point is
    ×0.95 at 2^24.
- **Margins.** L3 balanced: proof ×0.94 and proxy ×0.64 at 2^24, the tightest size. L3 max-prover is ×0.997 there.
- **The list-decoding ledger is a model.** Each term is a theorem instance; their composition into Bizook's
  round-by-round proof is not (§7). It mirrors Zook Lemma 9.9 / Thm 9.10.

## 9. Not obtained

- Zook's Nov 16 2026 revision. No Archive capture after Feb 26; `eprint.iacr.org` returns 403. The Feb 25 text was used,
  as instructed.
- [Hab25] (unpublished, "personal communication" in BCHKS25).
- The papers [DKT26] and Jo 2026/1432. The study relies on the kernel-checked ArkLib statements, not on these papers.
- The BCIKS20 journal version.

Every source used is pinned by hash in `SOURCES.md`.

## 10. Files and reproduction (repository root)

```
python3 -I evidence/LD_STUDY/ld_study.py --jobs 7 <scratch>/ld_points.json > evidence/LD_STUDY/ld_study.out
python3 -I evidence/LD_STUDY/ld_tables.py <scratch>/ld_points.json > evidence/LD_STUDY/ld_tables.md
lake env lean evidence/LD_STUDY/axiom_audit.lean > evidence/LD_STUDY/axiom_audit.out 2>&1
```

| file | content |
|---|---|
| `ld_study.py` / `.out` | The model, in exact rationals. PART 1 reproduces SPEC v3.4 exactly. PART 2 compares bounds and checks the brief's §6. PART 3 is the sweep (891 configurations × 3 sizes × 2 ledgers). PART 4 is the decision. PART 5 is the highest-rate analysis. Stdout is identical for any `--jobs`. |
| `ld_tables.py` / `ld_tables.md` | Best points per family, policy and size, and the configurations meeting the rule, from the points file. The points file (~190 MB) is not kept. |
| `INPUTS.md` | All inputs, formulas and assumptions, for the independent re-computation. |
| `SOURCES.md` | Sources fetched, with sha256 / Archive digests, what was read and what was not obtained. |
| `axiom_audit.lean` / `.out` | Statements and axioms of the 13 library theorems used. |
| `SHA256SUMS` | Hashes of the above. |
