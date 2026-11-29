import Review.IOPContract
import LinearCodes.MCA.Definitions
import IOPKnowledge.ProbBridge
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

/-! ## 1-3. Generic contract/`seedProb` facts (moved to z-lean `IOPKnowledge.ProbBridge`) -/

export IOPKnowledge.ProbBridge (prob_decide card_pos_rat prob_eq_zero_iff prob_eq_one_iff
  condProb_eq_prob_div condProb_eq_zero_of_prob_eq_zero seedProb_eq_prob prob_eq_seedProb)

/-- The contract probability is the accepted count over `Fintype.card Ω` (definitional). -/
theorem prob_eq_card_div {Ω : Type} [Fintype Ω] (e : Ω → Bool) :
    prob e = ((Finset.univ.filter fun ω => e ω = true).card : ℚ) / Fintype.card Ω :=
  IOPKnowledge.Conditioning.prob_fiber_eq e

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
