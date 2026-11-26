import Bizook.Capstone.Work.I00

/-! I00 frozen-type check: each delivered theorem against its exact stated type. -/

open IOPContract Bizook.Capstone.I00
open scoped ENNReal NNReal

/-! ### contract `prob` -/

example {Ω : Type} [Fintype Ω] (e : Ω → Bool) :
    prob e = ((Finset.univ.filter fun ω => e ω = true).card : ℚ) / Fintype.card Ω :=
  prob_eq_card_div e

example {Ω : Type} [Fintype Ω] (p : Ω → Prop) [DecidablePred p] :
    prob (fun ω => decide (p ω)) = ((Finset.univ.filter p).card : ℚ) / Fintype.card Ω :=
  prob_decide p

example {Ω : Type} [Fintype Ω] (e : Ω → Bool) :
    prob e = ∑ _ω ∈ Finset.univ.filter (fun ω => e ω = true), (Fintype.card Ω : ℚ)⁻¹ :=
  prob_eq_sum e

example {Ω : Type} [Fintype Ω] (e : Ω → Bool) :
    prob e = ∑ ω, (if e ω = true then (Fintype.card Ω : ℚ)⁻¹ else 0) :=
  prob_eq_sum_indicator e

example {Ω : Type} [Fintype Ω] [Nonempty Ω] : (0 : ℚ) < Fintype.card Ω :=
  card_pos_rat

example {Ω : Type} [Fintype Ω] (e : Ω → Bool) : 0 ≤ prob e := prob_nonneg e

example {Ω : Type} [Fintype Ω] (e : Ω → Bool) : prob e ≤ 1 := prob_le_one e

example {Ω : Type} [Fintype Ω] [IsEmpty Ω] (e : Ω → Bool) : prob e = 0 := prob_of_isEmpty e

example {Ω : Type} [Fintype Ω] (e : Ω → Bool) : prob e = 0 ↔ ∀ ω, e ω = false :=
  prob_eq_zero_iff e

example {Ω : Type} [Fintype Ω] [Nonempty Ω] (e : Ω → Bool) :
    prob e = 1 ↔ ∀ ω, e ω = true :=
  prob_eq_one_iff e

example {Ω : Type} [Fintype Ω] [Nonempty Ω] (e : Ω → Bool) (q : ℚ) :
    prob e ≤ q ↔
      ((Finset.univ.filter fun ω => e ω = true).card : ℚ) ≤ q * Fintype.card Ω :=
  prob_le_iff_card_le e q

/-! ### contract `condProb` -/

example {Ω : Type} [Fintype Ω] (e c : Ω → Bool) :
    condProb e c = prob (fun ω => e ω && c ω) / prob c :=
  condProb_eq_prob_div e c

example {Ω : Type} [Fintype Ω] (e c : Ω → Bool) (h : prob c = 0) : condProb e c = 0 :=
  condProb_eq_zero_of_prob_eq_zero e c h

example {Ω : Type} [Fintype Ω] (e c : Ω → Bool) (h : ∀ ω, c ω = false) : condProb e c = 0 :=
  condProb_eq_zero_of_forall_false e c h

example {Ω : Type} [Fintype Ω] (e c : Ω → Bool) : 0 ≤ condProb e c := condProb_nonneg e c

example {Ω : Type} [Fintype Ω] (e c : Ω → Bool) : condProb e c ≤ 1 := condProb_le_one e c

example {Ω : Type} [Fintype Ω] (e : Ω → Bool) : condProb e (fun _ => true) = prob e :=
  condProb_true e

example {Ω : Type} [Fintype Ω] (e c : Ω → Bool) (hc : 0 < prob c) (q : ℚ) :
    condProb e c ≤ q ↔ prob (fun ω => e ω && c ω) ≤ q * prob c :=
  condProb_le_iff_of_prob_pos e c hc q

example {Ω : Type} [Fintype Ω] (e c : Ω → Bool) {q : ℚ} (hq : 0 ≤ q)
    (h : prob (fun ω => e ω && c ω) ≤ q * prob c) : condProb e c ≤ q :=
  condProb_le_of_prob_and_le e c hq h

/-! ### z-lean `seedProb` -/

example {Ω : Type} [Fintype Ω] (p : Ω → Prop) [DecidablePred p] :
    LinearCodes.seedProb p = prob (fun ω => decide (p ω)) :=
  seedProb_eq_prob p

example {Ω : Type} [Fintype Ω] (e : Ω → Bool) :
    prob e = LinearCodes.seedProb (fun ω => e ω = true) :=
  prob_eq_seedProb e

example {Ω : Type} [Fintype Ω] (e : Ω → Bool) {q : ℚ}
    (h : LinearCodes.seedProb (fun ω => e ω = true) ≤ q) : prob e ≤ q :=
  prob_le_of_seedProb_le e h

/-! ### VCVio / ArkLib `Pr{…}[…]` -/

example {Ω : Type} [SampleableType Ω] : prFail ($ᵗ Ω) = 0 := prFail_uniformSample

example {Ω : Type} [Fintype Ω] [SampleableType Ω] (e : Ω → Bool) :
    Pr{let ω ← $ᵗ Ω}[e ω = true] = ENNReal.ofReal ((prob e : ℚ) : ℝ) :=
  prEvent_uniformSample_eq_ofReal_prob e

example {Ω : Type} [Fintype Ω] [SampleableType Ω] (p : Ω → Prop) [DecidablePred p] :
    Pr{let ω ← $ᵗ Ω}[p ω] = ENNReal.ofReal ((prob (fun ω => decide (p ω)) : ℚ) : ℝ) :=
  prEvent_uniformSample_eq_ofReal_prob_decide p

example {Ω : Type} [Fintype Ω] [SampleableType Ω] (p : Ω → Prop) :
    Pr{let ω ← $ᵗ Ω}[p ω] = ENNReal.ofReal ((LinearCodes.seedProb p : ℚ) : ℝ) :=
  prEvent_uniformSample_eq_ofReal_seedProb p

example {Ω : Type} [Fintype Ω] [SampleableType Ω] (e : Ω → Bool) :
    ((prob e : ℚ) : ℝ) = (Pr{let ω ← $ᵗ Ω}[e ω = true]).toReal :=
  prob_cast_eq_toReal e

example {Ω : Type} [Fintype Ω] [SampleableType Ω] (e : Ω → Bool) {q : ℚ} (hq : 0 ≤ q) :
    Pr{let ω ← $ᵗ Ω}[e ω = true] ≤ ENNReal.ofReal (q : ℝ) ↔ prob e ≤ q :=
  prEvent_le_ofReal_iff_prob_le e hq

example {Ω : Type} [Fintype Ω] [SampleableType Ω] (e : Ω → Bool) (ε : ℝ≥0) :
    Pr{let ω ← $ᵗ Ω}[e ω = true] ≤ (ε : ℝ≥0∞) ↔ ((prob e : ℚ) : ℝ) ≤ ε :=
  prEvent_le_coe_iff_prob_le e ε

example {Ω : Type} [Fintype Ω] [SampleableType Ω] (p : Ω → Prop) (ε : ℝ≥0) :
    Pr{let ω ← $ᵗ Ω}[p ω] ≤ (ε : ℝ≥0∞) ↔ ((LinearCodes.seedProb p : ℚ) : ℝ) ≤ ε :=
  prEvent_le_coe_iff_seedProb_le p ε

example {A B : Type} [Fintype A] [Fintype B] [SampleableType A] [SampleableType B]
    (e : A × B → Bool) :
    Pr{let a ← $ᵗ A; let b ← $ᵗ B}[e (a, b) = true] = ENNReal.ofReal ((prob e : ℚ) : ℝ) :=
  prEvent_uniformSample_pair_eq_ofReal_prob e

example {Ω : Type} [Fintype Ω] [Nonempty Ω] (e : Ω → Bool) :
    (letI : SampleableType Ω := SampleableType.ofFintype Ω
     Pr{let ω ← $ᵗ Ω}[e ω = true]) = ENNReal.ofReal ((prob e : ℚ) : ℝ) :=
  prEvent_ofFintype_eq_ofReal_prob e
