# G03_decisions — recommended defaults for the remaining open design choices

Technical-lead memo, 2026-11-19. **Status: RECOMMENDATIONS ONLY** (proposed defaults, not integrated facts). The
coordinator records them; the SPEC owner integrates. This memo selects no protocol, is not a specification, and
changes no target and no contract.

## 0. Basis

Read: `evidence/HANDOFF_TECH_LEAD.md` (§1–§17), `evidence/G03/SPEC.md` (sha256 `d3c0301d885c…`, verified at read
time; §2, §3, §5, §13, §19), `evidence/E00/E00.md` §11, `evidence/E00_review/REVIEW.md` (§2.4, §4, §5, §9),
`evidence/G03_soundness/ANALYSIS.md` (§2–§5, §9), `evidence/G03_review_v2/REVIEW.md` (§6–§8),
`evidence/G03_recursive_soundness/SOUNDNESS.md` (§2, §6, §10), `evidence/G03_privacy/PRIVACY.md` (§5, §7, §8),
`evidence/G03_proximity/PROXIMITY.md` (§1, §2.3–§4). The other sections of those files were not read in full.

Taken as given (user decisions, relayed per handoff §17; the coordinator has not heard them first-hand):
- **D-2 = small masks**, ZK overhead target `1+o(1)`. Full-mask `B[Σ]` (SPEC `d3c0301d`) is the reviewed reference.
- **D-3 accepted**: terminal ≤ 512 cells, `Σκ ≤ 2^-100`, ≥ 32× fewer reads than B0 from `N = 2^20`, sizes to `2^24`;
  numbers to be recomputed under small masks.

`evidence/G03_smallmask/` did not exist when this memo was written. Every "depends on small-mask" entry below is
therefore a flagged dependency, not a resolved one. Nothing here duplicates that derivation.

Column "level": **T** = technical default the lead can set; **U** = user-level (changes the agreed goal or a
cost/security trade-off); **P** = scope-policy reading for the coordinator/user to confirm.

## 1. Decision table

| id | choice | recommended default | level | depends on small-mask? |
|---|---|---|---|---|
| Q1 = G-2 | ε, λ, η domain | **Full field `F`**, zero allowed; same rule for every challenge | T | Only for challenges the small-mask design adds |
| G-1 | γ domain | **`F`** (the affine-line seed space) | T | No |
| Q2 = G-5 | radius family / MCA route | **relUDR, ArkLib route U**; `δ_s = ⌊(n_s−K_s)/2⌋/n_s` frozen as rationals, one δ per code for decoder, state, MCA and spot checks | T (FC-11 must name it) | No (formula unchanged; `K_s` changes) |
| Q3 | pad layout | **Pad-first aligned block (`L = 0`)** for `W1` columns and `W2`; message-first rejected | T | Yes, for levels `s ≥ 1` (new pads) |
| Q4 | schedule | **Keep the E′ rule shape**: `μ_0 = μ_s = 4` (16 columns), rate ≤ 1/4, stop at ≤ 512, exact E-pow2; E′zp recorded as an optional optimization. All numbers void until recomputed | T (thresholds already U, accepted) | **Yes** (every number; pow2 rule needs restating) |
| Q5 | mask layout | Reference design: **separate `G1` at round ℓ+5** (as reviewed). Final design: **not decided here**; fixed by the small-mask derivation under the constraints in §2 | T | **Yes** (superseded in its current form) |
| D-1 | B0 classification | **Ratify**: B0 = `Σ_0` base case + reference baseline, not final. "Equivalent family" := any family meeting FC-2/FC-3/FC-7 under the ratified D-3. Name three objects separately | T | Wording only |
| D-4 | decoder | **Must**: explicit polynomial-time unique decoder with FAIL branch, explicit `deg f_c < K0` check and common-agreement check. Lean instance: Berlekamp–Welch; B01 paper algorithm: Gao (quadratic). **Adapter: yes, non-blocking** | T + **P** (adapter) | No |
| D-5 | sparse index | **Model data** (`idx` with `idx.denote = cs`, setup 0) | T | No |
| G-3 | two-code aggregate | **Keep two codes, one aggregate, new lemma N6′**; no single-domain redesign | T | No (if `W2` survives unchanged) |
| G-4 | error-budget bar | **Explicit per-profile `Σκ ≤ 2^-100`**, exact rationals, ideal-IOP only; contract-facing ledger = SPEC §8.5 forms; factor-1 MCA carried as a named load-bearing obligation. No `2^-128` expectation | bar = U (accepted); form = T; **fallback = U** | Yes (numbers) |

## 2. Rationale, risks, and what would change each recommendation

**Q1 / G-2 — ε, λ, η ∈ `F`.**
- *Why.* Every zero value is an ordinary counted root in the ledger (ANALYSIS §2: "eps/lambda/eta may be drawn from F
  or F^x"; the G02 claim that `F^×` is needed is called an overstatement). The privacy proof is pointwise in ρ and
  was checked at `γ = 0, λ = 0, ε = 0, α = 1, θ ∈ {0,1}` (PRIVACY §5.6). Both libraries' seed spaces include 0, so
  `F` needs no renormalization lemma; `F^×` would add `n/(q−1)` one-liners (PROXIMITY §4). `F` also gives the cleaner
  denominators (`1/|F|`, `2/|F|`).
- *Risk.* None found. PRIVACY F1 shows the honest view "reveals" listed items at special challenge values
  (`α_j = 1`, `ε = 0`, `λ = 0`) harmlessly; the SPEC's "never reveal" list needs the rewording proposed there.
- *Would change it.* A small-mask component whose bijection needs an excluded value. G02 A9 records one such shape
  (`c ↦ c·α(α+1)` bijective iff `α ∉ {0,1}`, variant A0). If the small-mask derivation uses anything like it, the
  restriction applies to **that challenge only**, with its own `D_x` in the ledger.

**G-1 — γ ∈ `F`.** ANALYSIS §2 ("gamma must be drawn from F (MCA seed space)"); ArkLib `AffineLineGenerator F` and
z-lean `seedProb` both sample all of `F` (PROXIMITY §4). No alternative is supported by a library theorem. Would
change only if the γ line were replaced by another generator, which is a protocol change.

**Q2 / G-5 — relUDR, route U.**
- *Why.* It is the only route with an interleaved MCA theorem: `mcaError_interleaved_eq` +
  `rs_mcaError_le_of_le_relUDR` give `n/|F|` with factor 1 (PROXIMITY §1.1, §3). z-lean route Z has no interleaving
  theorem and its radius `3δn < d` is violated by the relUDR profiles (PROXIMITY §1.6; E00_review §4.1). Route Z
  would also cost ×1.6 reads (ratio 61.5 at `2^20`; E00_review §4.4). The ArkLib BW decoder's hypothesis
  `2e < n−k+1` is met at this radius (SOUNDNESS §2.2).
- *Risks.* (a) T2 bridges (i)–(iv) are unproved in a repo module (the far-case composition exists in scratch Lean
  only; code identification C01 open). (b) ENNReal→ℚ and `SampleableType` plumbing (I00). (c) The z-lean/ArkLib
  `Prover` name clash (handoff §4; O10) constrains module imports.
- *Would change it.* Failure of bridge (i) (event/closeness-convention mismatch). The fallback is a ledger change
  with a column factor, which breaks `2^-100` at `2^24` — see G-4. A formalized interleaved theorem at a larger
  radius would not change the family, only tighten numbers.
- *Note.* FC-11 should name relUDR explicitly (E00_review §5 D-3). Unique decoding only (peer F2) stays.

**Q3 — pad-first aligned block.**
- *Why.* It is the `L = 0` instance of `highPadHom`; surjectivity at ≤ κ distinct points is the Lean-checked
  `prefix_evaluation_surjective`, with no `0 ∉ L` premise (SPEC §3). B0's message-first layout leaks a witness cell
  when the domain contains 0 (N7). The reviewed privacy proof (PRIVACY §3.4, L-PAD) is written for pad-first.
- *Risks.* O1 (normalizers `W_j(β_j) ≠ 0`) is privacy-load-bearing; Lean's `inv 0 = 0` would silently zero basis
  polynomials (PRIVACY F5). The budget is the union of distinct `W1`/`G1` rows read at **all** levels (PRIVACY §5.3).
- *Depends on small-mask (levels ≥ 1).* Pads `κ_s ≥ t_s` at every level are new. The derivation should fix their
  placement subject to: surjectivity without a `0 ∉ L` premise; a per-level read-union budget stated for distinct
  rows; and compatibility with the verifier's factored kernel (`basis_block_factor` needs aligned blocks). The last
  point is my inference from SPEC §2.2 and E00_review §2.4, not an evidenced finding; it needs checking there.
- *Would change it.* A small-mask layout that requires high-index pads; that would have to add and discharge a
  `0 ∉ L` premise (true for the SPEC's affine domain `β_d + span`, but then load-bearing).

**Q4 — schedule.**
- *Why keep the E′ rule shape.* Under the reviewed ledger it meets every accepted D-3 number on an FC-7 layout
  (reads 8,119 / 10,656 / 13,092; ratio 98.5 at `2^20`; terminal 512; SPEC §13, E00_review §4.4). Exact reshape gives
  one kernel formula, exercised by regression R7. E′zp reads ~8% fewer cells at `2^20` using a two-piece kernel that
  is Lean-proved as an identity but tested only on GF(2^8) and not specified (E00_review §2.4). The 8% is far inside
  the 32× requirement, so I prefer the smaller proof surface. The lead may revisit once numbers are recomputed.
- *Depends on small-mask.* All counts are for the full mask. Small masks remove `G1` (level-0 reads `2·m0·t0` were
  4,832 of 10,641 in E′) but add per-level pads, masked fold sumchecks and a masked terminal. Two points to settle in
  the recomputation: (i) the pow2 condition should be restated on the per-column **message** region if pads occupy
  part of `K_s`; (ii) whether "terminal ≤ 512 cells" counts mask/pad cells. `T = 512` already sits exactly at the
  threshold (E00_review §5 D-3), so (ii) can flip a verdict; if it does, that returns to the user.
- *Risks.* Margins are thin (`2^-100.03` at `2^16`). The corollary is exhibited only at three sizes; "every
  `N ≤ 2^24`" is an open V04 obligation (SPEC §13). The reads ratio baseline must be stated (reviewed B0 at the same
  error convention).
- *Would change it.* A column factor in the MCA term (G-4); a small-mask terminal that cannot fit 512; evidence that
  wider `m0` or another rate is needed after recomputation.

**Q5 — mask layout.**
- *Why.* For the full-mask reference, separate `G1` at round ℓ+5 is the only layout with a complete privacy
  derivation; the in-`Π_1` (`ω`) layout "was not re-derived" (PRIVACY §7 scope (ii)). Under D-2 the full-size `G1`
  disappears from the final design, so Q5 as posed no longer selects anything for it.
- *Constraints the small-mask layout should respect* (from reviewed evidence, not a design): B0 message order is
  load-bearing (ANALYSIS §0, G-10: four reorderings each break soundness); `u2` before the first post-γ challenge
  (E00_review K9); mask-carrying strings are oracles, with `µ'` split off as a direct message (PRIVACY §5.5); any
  extra read must be a function of the core vector or consume a fresh coin dimension (PRIVACY F1 criterion).
- *Would change it.* Nothing for the reference. For the final design, the derivation decides.

**D-1 — B0 classification.**
- *Why.* B0 reads Θ(N) cells (ANALYSIS §0; E00 §5.1) and the scope forbids freezing it silently; `B[Σ_0] = B0`
  on toy instances (E00_review §5). Adopt the reviewer's wording for "equivalent family".
- *Addition.* After D-2 there are three objects, and target names and tables should keep them apart: B0 (base
  case/reference baseline), full-mask `B[Σ]` (reviewed reference), small-mask `B[Σ]` (intended final, unreviewed).
- *Risk.* FC-7's "sufficient, not necessary" pow2 rule (E00_review §2.4) makes the definition depend on which
  kernel rule is adopted; state it with Q4's choice.
- *Would change it.* Only a user amendment accepting read-linear verification (E00 §5.1), which is not on the table.

**D-4 — decoder.**
- *Why.* Soundness needs only one direction (AGR): `dec(Π_1) = some V ⇒ E_B = wpart(V)`, and that follows from
  decoder completeness (DC) at any radius `e` with `⌊δ0 n0⌋ ≤ e`, `2e < n0−K0+1` (SOUNDNESS §2.1–2.2). ArkLib
  `BerlekampWelch.decoder_eq_some` supplies (DC) as is. So: state `E_B` and the G04/G05 interface over a per-column
  decoder satisfying (DC); instantiate in Lean with BW; let B01 describe Gao with an exact count (E00_review §5:
  ~`2^50` quadratic vs ~`2^73` cubic at `M_0 = 2^23`). The contract has no runtime bound, so the exponent is a paper
  claim, not a theorem input. The explicit degree check is required for the SPEC's exact-equality form because
  ArkLib exports no degree lemma (SOUNDNESS §2.3).
- *Adapter (P).* ArkLib's decoder is `noncomputable` only through `linsolve` (`Classical.choose`); the proofs use
  it via two lemmas, so a solver-parametrized restatement is "new, mechanical" (SOUNDNESS §2.5). I recommend
  **requiring it before the capstone closes, but not blocking G04–G06 on it**. Reason: the SPEC lists
  `Classical.choose` as not acceptable in the efficient extractor, and a `Classical.choose` in the Lean definition
  weakens the "named, explicit decoder" claim. This is a reading of scope; since formal operation counts (E01–E04)
  are optional, the coordinator/user may downgrade the adapter to optional and accept "paper algorithm = BW/Gao".
- *Risks.* Decoder radius below `⌊δ0 n0⌋` breaks AGR (SOUNDNESS X1d). Gao-vs-`dec` agreement (MC-1) is paper only.
- *Would change it.* A requirement for a quasi-linear decoder (E00 U-E5) — a paper-claim upgrade, user-level.

**D-5 — sparse index as model data.** Standard choice, no security impact, affects only FC-6 and G05
(E00_review §5). Needs the denotation lemma, an `nnz` definition and a bridge to the F02/F03 `Matrix` statements.
Would change only if holography (E00 U-E1) were brought into scope, which is a new gate and a user decision.

**G-3 — keep the two-code aggregate.**
- *Why.* The single-domain redesign is a protocol change (ANALYSIS §9), which this memo may not make. The needed
  lemma N6′ has a short case-split proof: far pairs fall into that pair's MCA set, close/close gives a degree-1
  polynomial with one root (PROXIMITY §2.3; SOUNDNESS §6, Theorem G). No list-size term arises.
- *Risks.* N6′ is paper + brute force (GF(64) and smaller) only; ToyProblem's round game must not be used
  (`chooseRelaxedWitness`); `certifiedGammaError` must not be used.
- *Would change it.* A failed Lean proof of N6′, or a small-mask design that changes what `W2`/`G2` carry.

**G-4 — error-budget bar and ledger form.**
- *Bar.* `Σκ ≤ 2^-100` per profile, exact rationals, ideal-IOP error only (compiled security is out of scope;
  ANALYSIS §7 caps it near `106 − log2 Q` bits). `2^-128` is unreachable over GF(2^128) at these lengths
  (ANALYSIS §0). The range is part of the corollary statement (peer F6).
- *Form.* Use SPEC §8.5's forms as the contract-facing `κ_r` (sum at fold and γ, max at terminal). The tighter
  per-prefix maxima are valid and may be proved, but gain ≤ 0.09 bits (PROXIMITY §1.5), so they should not be
  load-bearing. Apply the wording fix "front end `4ℓ+5`" (SOUNDNESS §10.6). Keep queries with replacement (I01).
- *Load-bearing condition.* The `2^-100` totals at `2^24` survive only with factor 1 (E00_review §4.4;
  PROXIMITY §1.2: `2^-99.18` under a column union bound). Every profile verdict must be labelled conditional on
  O2/C03 until the bridges are proved.
- *Fallback is user-level.* If factor 1 cannot be bridged, the options are a narrower size range, about `λ_q ≈ 120`
  with +16–18% reads and zero margin, or rate ≤ 1/2 with ~20.9k reads (E00_review §4.4). Each changes an accepted
  D-3 number, so that choice goes back to the user.

## 3. Summary of what is not a pure technical default

| item | why it is not the lead's alone |
|---|---|
| D-4 adapter requirement | Scope-policy reading (is `Classical.choose` inside the Lean decoder acceptable?). Recommended: required, non-blocking. |
| G-4 fallback if the factor-1 bridge fails | Changes an accepted D-3 threshold (size range, reads, or margin). |
| Q4 terminal accounting under small masks | If mask/pad cells push the terminal over 512, the accepted threshold or its wording must be revisited. |
| Quasi-linear decoder (U-E5), holography (U-E1) | Goal changes; not recommended, listed only as triggers. |

Depend on the small-mask derivation: **Q5** (superseded for the final design), **Q4** (all numbers, pow2 rule,
terminal accounting), **Q3** at levels ≥ 1, **Q1** only for newly added challenges, **G-4** numbers.
Independent of it: G-1, Q2/G-5, D-1 (up to naming), D-4, D-5, G-3.

## 4. Limits of this memo

- All supporting results are paper-level or computational unless the cited file marks them Lean-checked; I re-ran
  nothing and proved nothing.
- I did not read G02 PLAN/REVIEW beyond the A9/A10 rows, the E00 body outside §11, or the Rust sources.
- The user decisions in §0 are relayed second-hand (handoff §17).
- The alignment remark under Q3 and the pow2 restatement under Q4 are my inferences and need checking in the
  small-mask derivation.
