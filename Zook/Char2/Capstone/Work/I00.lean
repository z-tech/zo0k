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

/-- Finite-sum form: each accepted coin carries uniform mass `|Ω|⁻¹`. -/
theorem prob_eq_sum (e : Ω → Bool) :
    prob e = ∑ _ω ∈ Finset.univ.filter (fun ω => e ω = true), (Fintype.card Ω : ℚ)⁻¹ := by
  rw [Finset.sum_const, nsmul_eq_mul, prob_eq_card_div, div_eq_mul_inv]

/-- Finite-sum form over all coins with a `0/1` indicator. -/
theorem prob_eq_sum_indicator (e : Ω → Bool) :
    prob e = ∑ ω, (if e ω = true then (Fintype.card Ω : ℚ)⁻¹ else 0) := by
  rw [prob_eq_sum, Finset.sum_filter]

/-- Denominator positivity on a nonempty coin space. -/
theorem card_pos_rat [Nonempty Ω] : (0 : ℚ) < Fintype.card Ω := by
  exact_mod_cast Fintype.card_pos

theorem prob_nonneg (e : Ω → Bool) : 0 ≤ prob e :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem prob_le_one (e : Ω → Bool) : prob e ≤ 1 := by
  unfold prob
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Degenerate empty coin space: every event has probability `0`. The contract excludes this
case by requiring `Nonempty` coin spaces. -/
theorem prob_of_isEmpty [IsEmpty Ω] (e : Ω → Bool) : prob e = 0 := by
  simp [prob, Fintype.card_eq_zero]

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

/-- Counting form of an upper bound on a nonempty coin space. -/
theorem prob_le_iff_card_le [Nonempty Ω] (e : Ω → Bool) (q : ℚ) :
    prob e ≤ q ↔
      ((Finset.univ.filter fun ω => e ω = true).card : ℚ) ≤ q * Fintype.card Ω := by
  rw [prob_eq_card_div, div_le_iff₀ card_pos_rat]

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

/-- Zero-mass conditioning event, pointwise form. -/
theorem condProb_eq_zero_of_forall_false (e c : Ω → Bool) (h : ∀ ω, c ω = false) :
    condProb e c = 0 :=
  condProb_eq_zero_of_prob_eq_zero e c ((prob_eq_zero_iff c).2 h)

theorem condProb_nonneg (e c : Ω → Bool) : 0 ≤ condProb e c :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem condProb_le_one (e c : Ω → Bool) : condProb e c ≤ 1 := by
  unfold condProb
  rcases Nat.eq_zero_or_pos (Finset.univ.filter fun ω => c ω = true).card with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _
      (fun ω _ hω => by simp only [Bool.and_eq_true] at hω; exact hω.2))

/-- Conditioning on the sure event gives the unconditional probability. -/
theorem condProb_true (e : Ω → Bool) : condProb e (fun _ => true) = prob e := by
  simp [condProb, prob]

/-- Upper-bound transfer for a condition of positive mass. -/
theorem condProb_le_iff_of_prob_pos (e c : Ω → Bool) (hc : 0 < prob c) (q : ℚ) :
    condProb e c ≤ q ↔ prob (fun ω => e ω && c ω) ≤ q * prob c := by
  rw [condProb_eq_prob_div, div_le_iff₀ hc]

/-- Upper-bound transfer with the zero-mass case kept explicit: a nonnegative bound on
`Pr[e ∧ c] ≤ q · Pr[c]` bounds the conditional probability in every case. -/
theorem condProb_le_of_prob_and_le (e c : Ω → Bool) {q : ℚ} (hq : 0 ≤ q)
    (h : prob (fun ω => e ω && c ω) ≤ q * prob c) : condProb e c ≤ q := by
  rcases (prob_nonneg c).eq_or_lt with h0 | hpos
  · rw [condProb_eq_zero_of_prob_eq_zero e c h0.symm]
    exact hq
  · exact (condProb_le_iff_of_prob_pos e c hpos q).2 h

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

/-- Inequality transfer from a z-lean `seedProb` bound to the contract. -/
theorem prob_le_of_seedProb_le (e : Ω → Bool) {q : ℚ}
    (h : LinearCodes.seedProb (fun ω => e ω = true) ≤ q) : prob e ≤ q := by
  rwa [prob_eq_seedProb]

end SeedProb

/-! ## 4. VCVio / ArkLib `Pr{let ω ← $ᵗ Ω}[…]` ↔ contract `prob` -/

section VCVio

variable {Ω : Type} [Fintype Ω] [SampleableType Ω]

omit [Fintype Ω] in
/-- The canonical sampler never fails, so no failure mass is lost in the bridges below. -/
theorem prFail_uniformSample : prFail ($ᵗ Ω) = 0 :=
  OracleComp.prFail_eq_zero _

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

/-- The contract probability is the real part of the VCVio probability. -/
theorem prob_cast_eq_toReal (e : Ω → Bool) :
    ((prob e : ℚ) : ℝ) = (Pr{let ω ← $ᵗ Ω}[e ω = true]).toReal := by
  rw [prEvent_uniformSample_eq_ofReal_prob, ENNReal.toReal_ofReal]
  exact_mod_cast prob_nonneg e

/-- Exact inequality transfer for a nonnegative rational bound. -/
theorem prEvent_le_ofReal_iff_prob_le (e : Ω → Bool) {q : ℚ} (hq : 0 ≤ q) :
    Pr{let ω ← $ᵗ Ω}[e ω = true] ≤ ENNReal.ofReal (q : ℝ) ↔ prob e ≤ q := by
  rw [prEvent_uniformSample_eq_ofReal_prob, ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast hq)]
  exact Rat.cast_le

/-- Exact inequality transfer for an `ℝ≥0` error (ArkLib's error type). The conclusion keeps the
contract probability rational and compares its real cast with the real error. -/
theorem prEvent_le_coe_iff_prob_le (e : Ω → Bool) (ε : ℝ≥0) :
    Pr{let ω ← $ᵗ Ω}[e ω = true] ≤ (ε : ℝ≥0∞) ↔ ((prob e : ℚ) : ℝ) ≤ ε := by
  rw [prEvent_uniformSample_eq_ofReal_prob, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff ε.coe_nonneg]

/-- `ℝ≥0` inequality transfer for an arbitrary `Prop` event, through z-lean `seedProb`. -/
theorem prEvent_le_coe_iff_seedProb_le (p : Ω → Prop) (ε : ℝ≥0) :
    Pr{let ω ← $ᵗ Ω}[p ω] ≤ (ε : ℝ≥0∞) ↔ ((LinearCodes.seedProb p : ℚ) : ℝ) ≤ ε := by
  rw [prEvent_uniformSample_eq_ofReal_seedProb, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff ε.coe_nonneg]

end VCVio

/-! ## 5. Independent coins: VCVio sequential sampling ↔ contract product coins -/

section Product

variable {A B : Type} [Fintype A] [Fintype B] [SampleableType A] [SampleableType B]

/-- Two independent uniform draws give the contract probability over the product coin space
(the contract's `Coins × Seq Rand k` and `T × Rand (n+1) × C` shapes). -/
theorem prEvent_uniformSample_pair_eq_ofReal_prob (e : A × B → Bool) :
    Pr{let a ← $ᵗ A; let b ← $ᵗ B}[e (a, b) = true] = ENNReal.ofReal ((prob e : ℚ) : ℝ) := by
  rw [← prEvent_uniformSample_eq_ofReal_prob (Ω := A × B),
    SampleableType.uniformSample_prod_eq_bind]
  simp [map_bind]

end Product

/-! ## 6. Sampler instances -/

/-- Every finite nonempty type has a uniform sampler (VCVio `SampleableType.ofFintype`), so the
VCVio bridges apply to every contract coin space. -/
theorem prEvent_ofFintype_eq_ofReal_prob {Ω : Type} [Fintype Ω] [Nonempty Ω] (e : Ω → Bool) :
    (letI : SampleableType Ω := SampleableType.ofFintype Ω
     Pr{let ω ← $ᵗ Ω}[e ω = true]) = ENNReal.ofReal ((prob e : ℚ) : ℝ) :=
  letI : SampleableType Ω := SampleableType.ofFintype Ω
  prEvent_uniformSample_eq_ofReal_prob e

end Zook.Char2.Capstone.I00
