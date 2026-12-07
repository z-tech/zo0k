# Probability carriers for z-lean clients

Date: 2026-12-04. Scope: bizook (`Zook/`, `Review/`, `Upstreaming/`) on branch
`experiments-nov-2026`, and its pinned dependencies (from `lake-manifest.json`):

| package | rev |
|---|---|
| z-lean (`sumcheck`) | `e37bbcb8` (`.lake/packages/sumcheck`). This commit is **not** in the local `/Users/zitek/Documents/GitHub/z-lean` checkout (HEAD `7e64c7da`). The pinned tree also has `IOPKnowledge/{EncodedFold,Stages,TriangularObservation}.lean`, which the local checkout does not. All z-lean citations below are to the pinned tree. |
| VCVio | `fc54dd3d` |
| ArkLib | `51a35e41` |
| Mathlib | `v4.35.0` (`56a00585`) |

Paths are relative to `/Users/zitek/Documents/GitHub/bizook` unless stated. `ZL/` means
`.lake/packages/sumcheck/`, `VC/` means `.lake/packages/VCVio/`, `AL/` means
`.lake/packages/Arklib/`, and `ML/` means `.lake/packages/mathlib/`.

Two facts change how this question should be framed:

1. **The pinned VCVio is measure-based, not PMF-based.** `evalDist` is a `MeasureTheory.Measure`
   (`VC/VCVio/EvalDist/Defs/Measure/Core.lean:33-44`, class `EvalDistSemantics`, notation `𝒟[mx]`).
   `prEvent mx : ℝ≥0∞ := 𝒟[mx] {True}` (`VC/VCVio/EvalDist/ProbabilityNotation.lean:39`), and
   `Pr{…}[…]` is syntax for `prEvent` (`:63`). The older `probOutput` / `probEvent` names are gone
   (0 hits for `probOutput` and for `evalDist_map_bijective|probOutput_map_bijective`).
2. **Mathlib v4.35.0 deprecated `PMF.uniformOfFintype`** (2026-10-04). It is now an alias of the
   measure-valued `MeasureTheory.Measure.uniformOfFinset`
   (`ML/Mathlib/Probability/Distributions/Uniform.lean:205` def, `:272` deprecated alias). `PMF`
   itself still exists (`ML/Mathlib/Probability/ProbabilityMassFunction/Basic.lean:45`). So a
   PMF-based carrier would now be out of step with both Mathlib's uniform API and VCVio.

---

## 1. Carrier inventory (bizook and pinned z-lean)

### 1a. Definitions

| carrier | defined at | type / events | computable? | kernel `decide`? |
|---|---|---|---|---|
| `IOPContract.prob` | `ZL/IOPKnowledge/Contract.lean:42` (re-exported via `Review/IOPContract.lean:1`) | `{Ω} [Fintype Ω] (Ω → Bool) → ℚ`, `#filter / card Ω` | yes | **yes**: `decide +kernel` and `rfl` both close `prob (fun x : Fin 4 => decide (x.val < 1)) = 1/4`, and a `Fin 4 × Fin 4` instance; checked in the scratch file `Dec.lean`. Plain `decide` fails (it gets stuck on `Rat` normalisation). |
| `IOPContract.condProb` | `ZL/IOPKnowledge/Contract.lean:46` | `(Ω → Bool) → (Ω → Bool) → ℚ`, a ratio of counts; `x/0 = 0` | yes | yes (`decide +kernel` checked on `Fin 8`) |
| `LinearCodes.seedProb` | `ZL/LinearCodes/MCA/Definitions.lean:49` | `{S : Type*} [Fintype S] (S → Prop) → ℚ`, via `Classical.decPred` | **noncomputable** | **no**: `decide +kernel` fails on `seedProb (fun x : Fin 4 => x.val < 1) = 1/4` (scratch `Dec2.lean`) |
| `probEvent` / `probOverChallenges` | `ZL/InteractiveProtocol/Properties/Probability.lean:12`, alias at `ZL/SumcheckProtocol/Properties/Probability/Challenges.lean:6` | `((Fin n → C) → Prop) → ℚ` over challenge vectors only | noncomputable | no |
| `probAccept`, `probSoundness`, `acceptanceProb` | `ZL/InteractiveProtocol/Properties/Probability.lean:19`, `ZL/SumcheckProtocol/Properties/Probability/Soundness.lean:6`, `ZL/PCP/Src/Trait.lean:96` | ℚ wrappers over `probEvent` and counts | noncomputable | no |
| z-lean local `PMF` / `ENNReal` | `ZL/VectorCommitment/Properties/Probability/RandomOracle.lean:42,135,172` (`RODistribution`, `uniformAnswer`, `simulateQ : OracleComp spec α → PMF α`), with a **local** `OracleSpec` (`:85`) and `OracleComp` (`:150`); `AdaptiveComp` at `AdaptiveCollision.lean:15` | Mathlib `PMF`, `ENNReal` | noncomputable | no |
| VCVio `Pr{…}[…]` = `prEvent` | `VC/VCVio/EvalDist/ProbabilityNotation.lean:39,63` | `m Prop → ℝ≥0∞` over a measure semantics | noncomputable | no |
| VCVio `$ᵗ β` | `VC/VCVio/OracleComp/Constructions/SampleableType/Basic.lean:51-65` (class `SampleableType` with field `evalDist_selectElem_eq_uniform : 𝒟[selectElem] = uniformOn Set.univ`) | `ProbComp β` | executable program, noncomputable law | – |
| Mathlib `PMF`, `Measure.uniformOfFinset`, `uniformOn`, `ProbabilityTheory.cond` | `ML/.../ProbabilityMassFunction/Basic.lean:45`; `ML/.../Distributions/Uniform.lean:205`; `ML/Mathlib/Probability/UniformOn.lean`; `ML/Mathlib/Probability/ConditionalProbability.lean:75` | `ℝ≥0∞` measures | noncomputable | no |

### 1b. Use counts

Counts are `grep -Eo` occurrences, with files in parentheses.

| token | Zook/ | Review/ | Upstreaming/ | pinned z-lean |
|---|---|---|---|---|
| `\bprob\b` | 122 (19 files) | 0 | 0 | IOPKnowledge 89, LinearCodes 3, InteractiveProtocol 2, PCP 1 |
| `condProb` | 6 (3) | 0 | 3 (1: `Lift.lean`) | IOPKnowledge 32 |
| `seedProb` | 13 (4: M00, I00, C03, S02) | 0 | 0 | LinearCodes 120, IOPKnowledge 17 |
| `probEvent` / `probOverChallenges` | 1 / 1 (both in I00 doc comments only) | 0 | 0 | SumcheckProtocol 12 / 21, InteractiveProtocol 2 |
| `PMF` | 0 | 0 | 0 | Kilian 32, VectorCommitment 55, PCP 1 |
| `ENNReal\|ℝ≥0∞` | 15 (2: I00, C03) | 0 | 0 | VectorCommitment 63, Kilian 23, PCP 4 |
| `Pr{` (VCVio) | 10 (2: I00, C03) | 0 | 0 | 0 (the `Pr[` hits in z-lean are doc comments) |
| `$ᵗ` | 11 (2: I00, C03) | 0 | 0 | 0 |
| `evalDist`, `OracleComp` | 1, 2 (comments in I00, V00) | 0 | 0 | 0 VCVio; 14 + 31 local-`OracleComp` hits in Kilian / VectorCommitment |

Largest `prob` users in Zook: `TargetsRev2.lean` (33), `C04` (17), `C06` (10), `I06` (8), `I00` (8),
`M05` (6), `S02` (5), `R02` (5).

**Reading.** Zook's security statements are stated in one carrier, `IOPContract.prob` / `condProb`.
`ZeroKnowledge` is `|prob real − prob sim| ≤ ζ x` (`ZL/IOPKnowledge/Contract.lean:203-208`), and
`Complete` is `prob … = 1` (`:145-147`). `seedProb` appears where a lemma originally came from
z-lean's code-sampling library. VCVio `Pr{}` appears in exactly one proof (`C03.lean:257-266`,
a line-proximity bound via `prEvent_mono`) and in the bridge module I00.

### 1c. Bridges between carriers

| bridge | statement | site |
|---|---|---|
| Bool ↔ Prop | `prob_decide` (`prob (decide ∘ p)` = count of `p`) | `ZL/IOPKnowledge/ProbBridge.lean:24` |
| `seedProb` ↔ `prob` | `seedProb_eq_prob`, `prob_eq_seedProb` | `ZL/IOPKnowledge/ProbBridge.lean:78,87` |
| `prob` = 0 / 1 | `prob_eq_zero_iff`, `prob_eq_one_iff` | `ZL/IOPKnowledge/ProbBridge.lean:34,48` |
| `condProb` ↔ `prob` | `condProb_eq_prob_div`, `condProb_eq_zero_of_prob_eq_zero` | `ZL/IOPKnowledge/ProbBridge.lean:56,66` |
| `prob` → VCVio | `prEvent_uniformSample_eq_ofReal_prob : Pr{let ω ← $ᵗ Ω}[e ω = true] = ENNReal.ofReal ((prob e : ℚ) : ℝ)` | `Zook/Char2/Capstone/Work/I00.lean:58` |
| decided Prop → VCVio | `prEvent_uniformSample_eq_ofReal_prob_decide` | `I00.lean:66` |
| `seedProb` → VCVio | `prEvent_uniformSample_eq_ofReal_seedProb` (no decidability needed) | `I00.lean:74` |
| inequality transfer | `prEvent_le_coe_iff_seedProb_le : Pr{…}[p ω] ≤ (ε : ℝ≥0∞) ↔ ((seedProb p : ℚ) : ℝ) ≤ ε` | `I00.lean:80` |
| VCVio core counting law | `SampleableType.prEvent_uniformSample_eq_ofReal`, `prEvent_uniformSample` (`= #filter / card` in `ENNReal`) | `VC/VCVio/OracleComp/Constructions/SampleableType/Measure.lean:254,89` |
| product coins ↔ sequential `$ᵗ` | **empty**: `section Product` declares variables and nothing else | `I00.lean:88-92` |
| `probEvent` ↔ `seedProb` | in a staged z-lean module `Probability/I00UniformCarriers.lean`, **not imported**: z-lean's `InteractiveProtocol` cannot coexist with ArkLib's `OracleReduction` in one environment (I00 doc comment, `I00.lean:13-16`) | not pinned |
| z-lean local `PMF` / `OracleComp` ↔ VCVio | **none** (separate types with the same names) | – |

### 1d. Exact-law ("uniform mask") library already on `prob` / `seedProb`

| lemma | site |
|---|---|
| `seedProb_comp_bijective` | `ZL/LinearCodes/Uniform.lean:25` |
| `seedProb_comp_surjective_addHom` (fibre counting through `AddMonoidHom.card_fiber_eq_of_mem_range`) | `ZL/LinearCodes/Uniform.lean:39` |
| `seedProb_comp_masked_surjective` (`P (f a + source)`) | `ZL/LinearCodes/Uniform.lean:65` |
| `triangularMask` (dependent one-time pad as an `Equiv`), `seedProb_joint_mask`, `seedProb_adaptive_joint_mask` | `ZL/LinearCodes/Uniform.lean:77,92,126` |
| `seedProb_product` (law of `A × B` = average of fibre laws) | `ZL/LinearCodes/Uniform.lean:112` |
| `prob_bijective`, `prob_masked_surjective` (Bool forms) | `ZL/IOPKnowledge/ProbBridge.lean:96,102` |
| `prob_comp_equiv`, `condProb_comp_equiv`, `prob_mono`, `prob_fiber_eq` | `ZL/IOPKnowledge/Conditioning.lean:48,210,39,217` |
| `seedProb_joint_of_fiber`, `prob_joint_of_fiber` (fibrewise equal laws ⇒ joint law), `prob_map_eq` (post-processing) | `ZL/IOPKnowledge/JointLaw.lean:25,46,62` |
| `TriangularObservation.joint`, `sameRange` (two additive maps with equal range have equal laws), `simulate` (generic block-triangular simulator) | `ZL/IOPKnowledge/TriangularObservation.lean:15,42,75` |
| Schwartz–Zippel style counts: `card_fiber_le_natDegree`, `condProb_triple_fresh_field_polynomial_le`, `rbr_round_condProb_le_of_fiber`, `knowledgeSound_of_fiber` | `ZL/IOPKnowledge/Conditioning.lean:157,298,346,390` |
| union bound (binary, `seedProb`): `seedProb_or_le` | `ZL/LinearCodes/MCA/SeedProbLemmas.lean:36` |
| union bound over `Fin n` (`probEvent`): `prob_over_challenges_exists_le_sum` | `ZL/SumcheckProtocol/Properties/Probability/Challenges.lean` (0 uses in Zook) |

`unif_at` (`Zook/Char2/Capstone/Work/M05.lean:37-81`) now has a body of about 45 lines. It is a
direct application of `TriangularObservation.simulate` plus per-block causality cases. The
hand-built bijection version described in the task brief (129 lines) has already been replaced.

Use counts in Zook/Upstreaming:

| lemma | uses |
|---|---|
| `prob_joint_of_fiber` | 6 |
| `prob_comp_equiv` | 5 |
| `prob_mono` | 11 |
| `condProb_triple*` | 11 |
| `prob_masked_surjective` | 3 |
| `TriangularObservation.simulate` | 1 |
| `prEvent_uniformSample*` | 7 |

---

## 2. What VCVio (`fc54dd3d`), ArkLib (`51a35e41`) and Mathlib provide

### 2a. Uniform sampling and laws (VCVio)

- `class SampleableType (β) where selectElem : ProbComp β; evalDist_selectElem_eq_uniform : ∀ [MeasurableSpace β] [MeasurableSingletonClass β], 𝒟[selectElem] = uniformOn Set.univ`
  — `VC/VCVio/OracleComp/Constructions/SampleableType/Basic.lean:51-56`. Notation
  `$ᵗ` is at `:65`.
- `prEvent_uniformSample (p) [DecidablePred p] : Pr{let x ← $ᵗ α}[p x] = (Finset.univ.filter p).card / (Fintype.card α : ENNReal)`
  — `…/SampleableType/Measure.lean:89`.
- `prEvent_uniformSample_eq_ofReal` (a real-valued fraction) — `:254`.
- `map_uniformSample_evalDistEq_of_bijective (hf : Bijective f) : f <$> ($ᵗ α) =ᵈ ($ᵗ β)` — `:297`.
- `prEvent_uniformSample_comp_of_bijective (hf) (p) : Pr{let x ← $ᵗ α}[p (f x)] = Pr{let y ← $ᵗ β}[p y]` — `:307`.
  `prEvent_uniformSample_equiv` is at `:314`.
- `prEvent_uniformSample_pair_of_bijective (hg : Bijective (uncurry g)) (p) : Pr{let x ← $ᵗ α; let y ← $ᵗ β}[p (g x y)] = Pr{let z ← $ᵗ γ}[p z]` — `:319`.
- `prEvent_uniformSample_prod (p) : Pr{let z ← $ᵗ (α × β)}[p z] = Pr{let x ← $ᵗ α; let y ← $ᵗ β}[p (x, y)]` — `:337`.
- `prEvent_uniformSample_prod_le_of_forall_fst/_snd` (fibre bound ⇒ product bound) — `:342,352`.
- `prEvent_uniformSample_fst (p) : Pr{let z ← $ᵗ (α × β)}[p z.1] = Pr{let x ← $ᵗ α}[p x]` (marginal) — `:363`.
- `prEvent_uniformSample_finSnoc`, `…_finSnoc_le_add`, `evalDistEq_uniformSample_vector_succ` — `:404,418,372`.
- `natCast_mul_prEvent_le_sum_prEvent_of_le_card_filter` (double counting) — `:266`.
- ToMathlib: `uniformOn_univ_prod` and `map_uniformOn_univ_of_bijective (hf : Measurable f) (hbij : Bijective f) : Measure.map f (uniformOn univ) = uniformOn univ`
  — `VC/ToMathlib/Probability/UniformOn.lean:59,84`.
- Uniform preimage sampling: `sampleUniformPreimage`, `map_uniform_apply_fiber`, `bind_uniform_fiber_observe`
  — `VC/VCVio/OracleComp/Constructions/UniformPreimage.lean:58,152,222`.
- **Missing in VCVio:** a named "surjective additive hom pushes uniform to uniform" or "shift by a
  constant" lemma. A grep for uniform together with hom, surj, add, shift, coset or translate
  finds none. The one-time-pad example (`VC/Examples/OneTimePad/Basic.lean:43`) proves its case
  directly.

### 2b. Equality in distribution, couplings, relational logic (VCVio)

- `def EvalDistEq (mx : m α) (my : m' α) : Prop := ∀ p : α → Prop, Pr{let x ← mx}[p x] = Pr{let y ← my}[p y]`, infix `=ᵈ`
  — `VC/VCVio/EvalDist/EvalDistEq.lean:37-40`. This is the same "all tests" shape as Zook's
  `ZeroKnowledge` with ζ = 0.
- `CouplingPost` — `VC/VCVio/ProgramLogic/Relational/Basic.lean:70`.
  `abbrev RelTriple (oa ob) (R) := MAlgRelOrdered.Triple True oa ob R` — `:149`.
- `relTriple_bind` — `:264`. `relTriple_eqRel_of_evalDistEq` and `evalDistEq_of_relTriple_eqRel` — `:277,300`.
- `relTriple_uniformSample_bij {f : α → α} (hf : Bijective f) (R) (hR : ∀ x, R x (f x)) : RelTriple ($ᵗ α) ($ᵗ α) R`
  — `:678`. `relTriple_bind_uniformSample_bij` is the next lemma.
- Quantitative eRHL: `eRelWP_uniformSample_bij_ge`, `eRelWP_uniformSample_bij` (`ℝ≥0∞` postconditions)
  — `VC/VCVio/ProgramLogic/Relational/Quantitative.lean:434,448`. Definitions are in
  `…/QuantitativeDefs.lean` (Quang Dao, 2026).
- Tactics (`VC/VCVio/ProgramLogic/Tactics/Relational.lean`):
  - `rvcstep` variants (`using f`, `swap`, `upto`, `trans`): `:88-106`
  - `rvcgen`: `:201-207`
  - `by_equiv` (`=ᵈ` ⇒ `RelTriple … EqRel`): `:311`
  - `rel_dist`
  - `game_trans g₂` (`refine EvalDistEq.trans`): `:336`
  - `by_dist`: `:345`
  - `by_upto`: `:358`
- Exact HVZK precedent: `def PerfectHVZK σ sim := ∀ x w, rel x w → σ.realTranscript x w =ᵈ sim x`,
  and `HVZK` via `measureETVDist ≤ ζ`, with `perfectHVZK_iff_hvzk_zero`
  — `VC/VCVio/CryptoFoundations/SigmaProtocol.lean:177,185,190`.

### 2c. Union bounds, sequencing and conditioning (VCVio)

All in `VC/VCVio/EvalDist/ProbabilityBounds.lean`:

| lemma | line |
|---|---|
| `prEvent_or_le` | `:67` |
| `prEvent_exists_finset_le (s : Finset ι)` | `:74` |
| `prEvent_exists_le [Fintype ι] : Pr{…}[∃ i, p i x] ≤ ∑ i, Pr{…}[p i x]` | `:102` |
| `prEvent_exists_le_card_mul` | `:107` |
| `prEvent_bind_le_of_forall_le (h : ∀ a, Pr{let y ← f a}[q y] ≤ ε) : Pr{let y ← mx >>= f}[q y] ≤ ε` (needs no losslessness) | `:206` |
| `prEvent_mono` | `VC/VCVio/EvalDist/ProbabilityNotation.lean:389` |

**Conditional probability:** VCVio has no `Pr[·|·]` operator. A grep for definitions or notation
named `cond`/`Cond` in `EvalDist` and `ProgramLogic` finds only `evalDist_ite`. Conditioning is
done by binding (`prEvent_bind_le_of_forall_le`) or by Mathlib `ProbabilityTheory.cond`
(`ML/Mathlib/Probability/ConditionalProbability.lean:75`).

### 2d. ArkLib (`51a35e41`)

- 806 occurrences of `Pr{` or `$ᵗ` across 174 files. Soundness and knowledge-soundness games use
  `Pr{… ← OptionT.mk do …}[…]` (`AL/ArkLib/OracleReduction/Security/Basic.lean:96,168,276,315`).
- **Zero knowledge is not formalized:** `/- Honest-verifier zero-knowledge is not yet formalized. -/`
  (`AL/ArkLib/OracleReduction/Security/Basic.lean:429`). There is no ArkLib ZK definition to be
  compatible with. The nearest precedent is VCVio's `PerfectHVZK` for Σ-protocols.
- Exact-law lemma example: `prob_uniform_shift_invariant` (shift of a uniform element of a finset
  by `z • dir`, proved with a hand-built `Equiv`)
  — `AL/ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/AffineSpaces/Basic.lean:124`.

### 2e. Mathlib (v4.35.0)

- There is **no** `PMF.map_uniformOfFintype_equiv` or similar. `PMF.uniformOfFintype` is a
  deprecated alias of `Measure.uniformOfFinset`
  (`ML/Mathlib/Probability/Distributions/Uniform.lean:272`). There is no map-of-bijection lemma for
  `uniformOfFinset` or `uniformOn` in Mathlib. VCVio's ToMathlib supplies
  `map_uniformOn_univ_of_bijective`.
- Count-based ingredients that do exist:
  - `AddMonoidHom.card_fiber_eq_of_mem_range` (the `to_additive` of `card_fiber_eq_of_mem_range`,
    `ML/Mathlib/GroupTheory/Index.lean:974`): all fibres of a hom from a finite group have equal size.
  - `Finset.map_univ_equiv`, `Finset.filter_map`, `Finset.card_map`, `Fintype.card_congr`,
    `Finset.card_product`, `Finset.card_biUnion_le`.
- `uniformOn` API (`ML/Mathlib/Probability/UniformOn.lean`): `uniformOn_univ` (`:81`),
  `uniformOn_union` (`:176`), `uniformOn_pi` (`:221`).

---

## 3. Loom, error credits, pRHL and coupling in Lean (all fetched 2026-12-04)

| development | what it is | probability? | source |
|---|---|---|---|
| **Loom** (verse-lab) | Lean 4 framework for foundational multi-modal verifiers. Monadic shallow embedding; Monad Transformer Algebras derive WP / VC generators; effects: state, divergence, exceptions, non-determinism. Paper: Gladshtein, Pîrlea, Zhao, Kurin, Sergey, "Foundational Multi-Modal Program Verifiers", POPL 2026 (PACMPL 10). | **No probability** in the repository README or the POPL abstract. In the Zulip "Loom discussion" thread (Oct 2025), Pîrlea wrote "we're planning to look at probability in the near future", and Gladshtein noted that pre-expectations form a complete lattice. | https://github.com/verse-lab/loom ; https://popl26.sigplan.org/details/POPL-2026-popl-research-papers/79/Foundational-Multi-Modal-Program-Verifiers ; https://leanprover-community.github.io/archive/stream/537981-Loom/topic/Loom.20discussion.html |
| **VCVio paper** | "VCVio: Verified Cryptography in Lean via Oracle Effects and Handlers", Tuma, Dao, Waters, Hicks, Hopper (ePrint 2026/899, May 2026). Free monad over a polynomial functor; handlers for caching, logging, reprogramming and seeding; **extends Loom to the relational setting**: one tactic framework for unary and relational probabilistic proofs. | Yes. This is the only Lean pRHL / coupling development found. The pinned code has `RelTriple`, couplings and eRHL (§2b). | https://eprint.iacr.org/2026/899 (abstract page; PDF not fetched) |
| **Eris** (error credits) | Higher-order separation logic with error credits. Aguirre, Haselwarter, de Medeiros, Li, Gregersen, Tassarotti, Birkedal. arXiv 2404.14223 (DOI 10.1145/3674635, ICFP 2024). | Mechanized in **Coq / Iris** (+ Coquelicot). **No Lean port found.** | https://arxiv.org/abs/2404.14223 |
| **Approxis** | Approximate relational separation logic built on error credits and couplings (PRP/PRF switching, IND$-CPA). POPL 2025, PACMPL 9 art. 41. arXiv 2407.14107. | **Coq / Iris.** No Lean port found. | https://arxiv.org/abs/2407.14107 |
| **aHL** | "A program logic for union bounds", Barthe, Gaboardi, Grégoire, Hsu, Strub. ICALP 2016; arXiv 1602.05681. The paper-level ancestor of "union bound as a logic". | Not Lean. | https://arxiv.org/abs/1602.05681 |
| **SampCert** | Verified foundations for differential privacy in Lean + Mathlib (de Medeiros et al., arXiv 2412.01671). Uses "a simple probability monad". | Lean; differential privacy, not coupling or error credits. | https://arxiv.org/abs/2412.01671 |

Searches for a Lean 4 error-credit, approximate-coupling or union-bound-logic development returned
none. The Lean candidate for relational reasoning is VCVio's program logic (Loom-derived).

---

## 4. Recommendation

### One carrier: `IOPContract.prob` / `condProb` (exact ℚ counting over a `Fintype`, Bool events)

Reasons:

1. **It is already the contract.** `Complete`, `KnowledgeSound` and `ZeroKnowledge` in
   `ZL/IOPKnowledge/Contract.lean:145-208` are stated in it, and Zook uses it 122 times. Any other
   choice needs a bridge at the top level of every client.
2. **Kernel-checkable.** It is computable `ℚ`, so `decide +kernel` and `rfl` evaluate concrete
   instances (verified). This allows regression checks such as M05's "failure without padding"
   counterexample and small-model tests without `native_decide`. `seedProb`, `probEvent`, `PMF`
   and VCVio `Pr{}` cannot do this (classical or measure-valued).
3. **ℚ arithmetic ergonomics.** `ℚ` is a linearly ordered field. `|p − q| ≤ ζ`, `1 − p`, ratios
   and `field_simp` / `linarith` / `norm_num` all work. In `ℝ≥0∞`, subtraction is truncated, `|·|`
   needs `ENNReal.toReal` or a TV distance, and division lemmas need `≠ ⊤` / `≠ 0` side
   conditions. Statistical-distance ZK (`|prob real − prob sim| ≤ ζ`) is natural only in an
   ordered field.
4. **ArkLib/VCVio compatibility costs one injective, order-preserving cast.**
   `Pr{let ω ← $ᵗ Ω}[e ω] = ENNReal.ofReal (prob e)` (I00:58) and the `≤` transfer (I00:80) carry
   every bound or equality outwards. ArkLib has no ZK definition (`Security/Basic.lean:429`), so
   nothing has to be imported back. VCVio's `=ᵈ` has the same "for all tests" shape as the ζ = 0
   contract, so `PerfectHVZK`-style statements follow from the bridge for Bool tests.
5. **Union bound and conditioning ergonomics.** Conditioning is first-class: `condProb`, with the
   fibre machinery in `Conditioning.lean` (`condProb_triple_*`, `rbr_round_condProb_le_of_fiber`).
   VCVio has no conditional operator. The one ergonomic gap is a named finite-index union bound
   for `prob` (VCVio has `prEvent_exists_le`, and z-lean has only `seedProb_or_le` and the `Fin n`
   `probEvent` version). It is about 15 lines (see the table below).

Costs to accept:

- Events are `Bool`, so `decide` appears at the `Prop` boundary (`prob_decide`).
- Programs must be flattened to "deterministic function of a coin tuple". Adaptive or oracle
  computations (Fiat–Shamir, random oracles, rewinding) belong in VCVio, reached through the bridge.
- `condProb` uses the `x/0 = 0` convention; `condProb_bound_needs_nonneg`
  (`Conditioning.lean:238`) documents the ε ≥ 0 side condition.

`seedProb` should stay an internal implementation detail of `LinearCodes` (120 uses) and should not
appear in client-facing statements. `probEvent` / `probOverChallenges` should be retired in favour
of `prob` on `Fin n → C`.

### Minimal bridge set

| # | bridge | status |
|---|---|---|
| B1 | `prob_decide`, `seedProb_eq_prob`, `prob_eq_seedProb` | exists, `ZL/IOPKnowledge/ProbBridge.lean:24,78,87` |
| B2 | `prob` → VCVio `Pr{$ᵗ}` (equality via `ENNReal.ofReal`) plus the `≤ (ε : ℝ≥0)` transfer | exists in **Zook** (`I00.lean:58,66,74,80`). Move it into an optional z-lean module (e.g. `IOPKnowledge/VCVioBridge.lean`, importing only `VCVio…SampleableType.Measure`) so z-lean core stays VCVio-free. About 40 lines, moved as is. |
| B3 | product coins `prob (fun (a, b) => e a b)` ↔ `Pr{let a ← $ᵗ A; let b ← $ᵗ B}[e a b]` | **missing**: I00 `section Product` (`:88-92`) is empty. Estimate 15–25 lines: B2 + `prEvent_uniformSample_prod` (`Measure.lean:337`). |
| B4 | `condProb` → VCVio | not needed: VCVio has no conditional operator. Bridge per-round bounds via `prEvent_uniformSample_prod_le_of_forall_fst` if ever required. |
| B5 | `probEvent` → `prob` | trivial (about 5 lines). It cannot share an environment with ArkLib because of the `InteractiveProtocol` clash, so retiring `probEvent` is better than bridging it. |

### Exact simulator-bridging lemma set (for `prob`)

| lemma | exists? where | if missing: size |
|---|---|---|
| L1 uniform bijection: `prob (e ∘ f) = prob e` for bijective `f` | **exists**: `ZL/IOPKnowledge/ProbBridge.lean:96` `prob_bijective`; `Conditioning.lean:48` `prob_comp_equiv`; `Uniform.lean:25`. VCVio: `Measure.lean:307`. Mathlib: none (only VCVio ToMathlib `UniformOn.lean:84`). | – |
| L2 shift by a constant: `prob (fun ρ => e (c + ρ)) = prob e` | **implicit** (inline `Equiv.addRight` at `Uniform.lean:65-72`), no named lemma. | 3 lines (prototype `prob_add_left`) |
| L3 product of independent uniforms: `prob (e₁ x.1 && e₂ x.2) = prob e₁ * prob e₂` | **missing** for `prob`. Averaging form exists: `seedProb_product` (`Uniform.lean:112`). VCVio: `prEvent_uniformSample_prod` / `pair_of_bijective` (`Measure.lean:337,319`). | 10 lines (prototype `prob_prod_mul`) |
| L4 marginal of a uniform product: `prob (fun x : A × B => e x.1) = prob e` (needs `[Nonempty B]`) | **missing** for `prob`. VCVio: `prEvent_uniformSample_fst` (`Measure.lean:363`). | 10 lines (prototype `prob_fst`) |
| L5 affine image uniform on a coset: `prob (fun ρ => e (c + B ρ)) = prob (fun r : B.range => e (c + r))`; surjective case `= prob e` | **surjective case exists**: `prob_masked_surjective` (`ProbBridge.lean:102`, as `B ρ + c`), `seedProb_comp_surjective_addHom` (`Uniform.lean:39`). **Coset form missing as a statement**; `sameRange` (`TriangularObservation.lean:42`) is the equal-range corollary. | coset form 7 lines; left-shift surjective form 7 lines (prototype) |
| L6 affine certificate: `(∀ w, B (S w) = A w) → prob (fun ρ => e (A w + B ρ)) = prob (fun ρ => e (B ρ))` | **missing as a named lemma.** It is the 1-step special case behind `TriangularObservation.simulate` (`:75`). | 9 lines (+13 matrix form `B * S = A`, +11 joint/public-coin form) |
| L7 fibrewise ⇒ joint (public coins revealed) | **exists**: `prob_joint_of_fiber` (`JointLaw.lean:46`) | – |
| L8 post-processing preserves equal law | **exists**: `prob_map_eq` (`JointLaw.lean:62`) | – |
| L9 block-triangular multi-round simulator | **exists**: `TriangularObservation.simulate` (`:75`), used by M05 `unif_at` | – |
| L10 finite union bound `prob (∃ i, E i) ≤ ∑ prob (E i)` | **missing** for `prob` (only `seedProb_or_le`, `Fin n` `probEvent`) | about 15 lines |

Total new code for a complete exact-bridging kit on `prob` is about 70 lines (L2–L6, L10) plus
about 20 for B3. Moving B2 from Zook into an optional z-lean module is about 40 lines moved, not
written.

---

## 5. Prototype (checked)

File: `/private/tmp/claude-502/s/145348163798/scratchpad/prob/AffineCertificate.lean` (96 lines).
Imports `IOPKnowledge.ProbBridge`, `IOPKnowledge.JointLaw`, `Mathlib.Data.Matrix.Mul`. Elaborated
with `cd /Users/zitek/Documents/GitHub/bizook && lake env lean <file>`: **no errors, no warnings,
no `sorry`.** `#print axioms` (checked in a temporary copy) reports only
`[propext, Classical.choice, Quot.sound]` for every theorem.

Theorems:

- `prob_add_left` (L2)
- `prob_affine_certificate` (L6)
- `prob_affine_certificate_matrix` (L6, `B * S = A` over a `CommRing`, via `Matrix.mulVec_mulVec`)
- `prob_affine_coset` (L5 coset form, through `AddMonoidHom.rangeRestrict`)
- `prob_affine_surjective` (L5, `c + B ρ` form)
- `prob_fst` (L4)
- `prob_prod_mul` (L3)
- `prob_affine_certificate_joint`: the public-coin HVZK shape `(ρ₁, A ρ₁ w + B ρ₁ ρ₂)` vs
  `(ρ₁, B ρ₁ ρ₂)`, proved through `prob_joint_of_fiber`

Core lemma:

```lean
theorem prob_affine_certificate {W R V : Type} [AddGroup R] [AddGroup V] [Fintype R]
    (A : W → V) (B : R →+ V) (S : W → R) (cert : ∀ w, B (S w) = A w) (w : W)
    (ev : V → Bool) :
    prob (fun ρ : R => ev (A w + B ρ)) = prob (fun ρ : R => ev (B ρ)) := by
  have h : (fun ρ : R => ev (A w + B ρ)) = fun ρ => (fun r => ev (B r)) (S w + ρ) := by
    funext ρ; simp [map_add, cert]
  rw [h]
  exact prob_add_left (S w) (fun r => ev (B r))
```

Notes from the check:

- `Matrix.mulVecLin` is not available from `Mathlib.Data.Matrix.Mul`. Building the `AddMonoidHom`
  inline from `mulVec_zero` / `mulVec_add` works. Using `change` through `mulVecLin` timed out at
  `whnf`.
- Decidability probes (scratch `Dec.lean`, `Dec2.lean`):
  - `decide +kernel` and `rfl` prove concrete `prob` and `condProb` values.
  - Plain `decide` gets stuck on `Rat` normalisation.
  - `seedProb` fails under `decide +kernel` (`Classical.decPred`).
