import Review.IOPContract
import LinearCodes.MCA.Definitions
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! # I00: bridges between the uniform finite probability carriers

Three carriers express "probability over uniform finite coins":

* the contract, `IOPContract.prob` / `IOPContract.condProb` (exact `ℚ` counts over a
  `Fintype`; events are `Bool`-valued);
* z-lean `LinearCodes.seedProb` (exact `ℚ` count, `Prop` events, classical decidability),
  pinned z-lean `d6202f1f`. (`probEvent` / `probOverChallenges` from z-lean's
  `InteractiveProtocol` are bridged to `seedProb` in the staged z-lean module
  `Probability/I00UniformCarriers.lean`; that module is NOT imported here because
  `InteractiveProtocol` cannot coexist with ArkLib's `OracleReduction` in one environment);
* VCVio's `Pr{let ω ← $ᵗ Ω}[…]` (`ℝ≥0∞`), which is what ArkLib `51a35e41` states its
  round-by-round errors with (VCVio `fc54dd3d`).

Hypotheses are explicit. Every statement about `prob` holds for any `Fintype` instance.
Statements that need a nonempty coin space say so (`[Nonempty Ω]`); `prob_of_isEmpty`
records the degenerate empty case that the contract excludes. Conditioning on a
zero-mass event is handled explicitly (`condProb_eq_zero_of_prob_eq_zero`). The VCVio
bridges hold for EVERY `SampleableType` instance, because uniformity
(`evalDist_selectElem_eq_uniform`) is a field of that class, not an assumption here; a
`SampleableType` instance already implies `Nonempty` and `Finite`. The sampler never fails
(`prFail_uniformSample`), so no failure mass is dropped. Casts go only from `ℚ` to `ℝ`/`ℝ≥0∞`
(through `ENNReal.ofReal` of a nonnegative rational); no real-to-rational coercion is used.

This module imports neither z-lean's `InteractiveProtocol` nor ArkLib's `OracleReduction`, so it
can be imported next to either side.
-/

namespace Zook.Char2.Capstone.I00

open IOPContract
open scoped ENNReal NNReal

/-! ## 1. The contract carrier `prob` -/

section Contract

variable {Ω : Type} [Fintype Ω]

/-- The contract probability is the accepted count over `Fintype.card Ω` (definitional). -/
theorem prob_eq_card_div (e : Ω → Bool) :
    prob e = ((Finset.univ.filter fun ω => e ω = true).card : ℚ) / Fintype.card Ω :=
  rfl

/-- `prob` of a decided proposition is its count, for ANY decidability instance. -/
theorem prob_decide (p : Ω → Prop) [DecidablePred p] :
    prob (fun ω => decide (p ω)) = ((Finset.univ.filter p).card : ℚ) / Fintype.card Ω := by
  unfold prob
  congr 3

/-- Denominator positivity on a nonempty coin space. -/
theorem card_pos_rat [Nonempty Ω] : (0 : ℚ) < Fintype.card Ω := by
  exact_mod_cast Fintype.card_pos

/-- Zero probability iff no coin satisfies the event (no nonemptiness needed). -/
theorem prob_eq_zero_iff (e : Ω → Bool) : prob e = 0 ↔ ∀ ω, e ω = false := by
  unfold prob
  rw [div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Fintype.card_eq_zero_iff]
  constructor
  · rintro (h | h) ω
    · simpa using h (Finset.mem_univ ω)
    · exact isEmptyElim ω
  · intro h
    left
    intro ω _
    simp [h ω]

/-- Probability one iff every coin satisfies the event; needs a nonempty coin space. -/
theorem prob_eq_one_iff [Nonempty Ω] (e : Ω → Bool) : prob e = 1 ↔ ∀ ω, e ω = true := by
  unfold prob
  rw [div_eq_one_iff_eq (ne_of_gt card_pos_rat), Nat.cast_inj, ← Finset.card_univ,
    Finset.card_filter_eq_iff]
  simp

end Contract

/-! ## 2. The contract carrier `condProb` -/

section Conditional

variable {Ω : Type} [Fintype Ω]

/-- `condProb` is the ratio of contract probabilities. This holds without any nonemptiness
hypothesis; with a zero-mass condition both sides are `0` (Lean's `x / 0 = 0`). -/
theorem condProb_eq_prob_div (e c : Ω → Bool) :
    condProb e c = prob (fun ω => e ω && c ω) / prob c := by
  unfold condProb prob
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · have hE : IsEmpty Ω := Fintype.card_eq_zero_iff.mp h
    simp [Finset.univ_eq_empty]
  · have hN : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast h.ne'
    rw [div_div_div_cancel_right₀ hN]

/-- Zero-mass conditioning event: the contract's conditional probability is `0`. -/
theorem condProb_eq_zero_of_prob_eq_zero (e c : Ω → Bool) (h : prob c = 0) :
    condProb e c = 0 := by
  rw [condProb_eq_prob_div, h, div_zero]

end Conditional

/-! ## 3. z-lean `seedProb` ↔ contract `prob` -/

section SeedProb

variable {Ω : Type} [Fintype Ω]

/-- z-lean `seedProb` is the contract `prob` of the decided event, for any decidability
instance (z-lean uses `Classical.decPred` internally). -/
theorem seedProb_eq_prob (p : Ω → Prop) [DecidablePred p] :
    LinearCodes.seedProb p = prob (fun ω => decide (p ω)) := by
  rw [prob_decide]
  unfold LinearCodes.seedProb
  congr 3
  ext ω
  simp only [Finset.mem_filter]

/-- The contract `prob` of a `Bool` event is z-lean `seedProb` of `e ω = true`. -/
theorem prob_eq_seedProb (e : Ω → Bool) :
    prob e = LinearCodes.seedProb (fun ω => e ω = true) := by
  rw [seedProb_eq_prob]
  simp

end SeedProb

/-! ## 4. VCVio / ArkLib `Pr{let ω ← $ᵗ Ω}[…]` ↔ contract `prob` -/

section VCVio

variable {Ω : Type} [Fintype Ω] [SampleableType Ω]

/-- VCVio uniform event probability of a `Bool` event equals the contract `prob`, cast through
`ℚ → ℝ → ℝ≥0∞`. Holds for every `SampleableType` and `Fintype` instance on `Ω`. -/
theorem prEvent_uniformSample_eq_ofReal_prob (e : Ω → Bool) :
    Pr{let ω ← $ᵗ Ω}[e ω = true] = ENNReal.ofReal ((prob e : ℚ) : ℝ) := by
  rw [SampleableType.prEvent_uniformSample_eq_ofReal, prob_eq_card_div]
  push_cast
  rfl

/-- VCVio uniform event probability of a `Prop` event equals the contract `prob` of the decided
event, for any decidability instance. -/
theorem prEvent_uniformSample_eq_ofReal_prob_decide (p : Ω → Prop) [DecidablePred p] :
    Pr{let ω ← $ᵗ Ω}[p ω] = ENNReal.ofReal ((prob (fun ω => decide (p ω)) : ℚ) : ℝ) := by
  rw [SampleableType.prEvent_uniformSample_eq_ofReal, prob_decide]
  push_cast
  rfl

/-- VCVio uniform event probability of an arbitrary `Prop` event (no decidability needed)
equals z-lean `seedProb`. This is the form ArkLib's round-by-round errors are stated in. -/
theorem prEvent_uniformSample_eq_ofReal_seedProb (p : Ω → Prop) :
    Pr{let ω ← $ᵗ Ω}[p ω] = ENNReal.ofReal ((LinearCodes.seedProb p : ℚ) : ℝ) := by
  rw [@prEvent_uniformSample_eq_ofReal_prob_decide _ _ _ p (Classical.decPred p),
    @seedProb_eq_prob _ _ p (Classical.decPred p)]

/-- `ℝ≥0` inequality transfer for an arbitrary `Prop` event, through z-lean `seedProb`. -/
theorem prEvent_le_coe_iff_seedProb_le (p : Ω → Prop) (ε : ℝ≥0) :
    Pr{let ω ← $ᵗ Ω}[p ω] ≤ (ε : ℝ≥0∞) ↔ ((LinearCodes.seedProb p : ℚ) : ℝ) ≤ ε := by
  rw [prEvent_uniformSample_eq_ofReal_seedProb, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff ε.coe_nonneg]

end VCVio

/-! ## 5. Independent coins: VCVio sequential sampling ↔ contract product coins -/

section Product

variable {A B : Type} [Fintype A] [Fintype B] [SampleableType A] [SampleableType B]

end Product

/-! ## 6. Sampler instances -/

end Zook.Char2.Capstone.I00
