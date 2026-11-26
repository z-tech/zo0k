import Zook.Char2.Proofs.Packing
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-! The two harder packing targets: K08 `coordinate_complete` (finite cardinality
gives surjectivity of `pack`) and K04 `ring_identity` (a Frobenius-weighted
double sum equals the coordinate sum). -/
namespace Zook.Char2.Packing.Proofs2
open scoped BigOperators
open Zook.Char2.Packing
variable {F : Type} [Field F] [CharP F 2]

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### K08 -/

/-- K08: `pack` is injective (from K02) and domain/codomain have equal finite
cardinality, so it is bijective; `unpack` is then a genuine inverse. -/
theorem coordinate_complete [Fintype F] [DecidableEq F] :
    Targets.coordinate_complete (F := F) := by
  classical
  intro hcard data hdual x
  have rt := Zook.Char2.Packing.Proofs.coordinate_roundtrip (F := F) data hdual
  have hbit : Function.Injective (fun b : Bool => (bit b : F)) := by
    intro a b hab; cases a <;> cases b <;> simp_all [bit]
  have hinj : Function.Injective (pack data) := by
    intro b1 b2 h; funext i
    have e1 := rt b1 i; rw [h] at e1
    have e2 := rt b2 i
    exact hbit (show (bit (b1 i) : F) = bit (b2 i) from by rw [← e1, e2])
  have hcardfun : Fintype.card (Fin 128 → Bool) = 2 ^ 128 := by
    simp
  have hbij : Function.Bijective (pack data) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by rw [hcardfun, hcard]⟩
  obtain ⟨b, hb⟩ := hbij.surjective x
  have hunpack : unpack data (pack data b) = b := by
    funext i
    have hc := rt b i
    unfold unpack
    rw [hc]
    by_cases hbi : b i = true
    · rw [hbi]; simp [bit]
    · simp only [Bool.not_eq_true] at hbi; rw [hbi]; simp [bit]
  rw [← hb, hunpack]

/-! ### K04 -/

/-- Frobenius is multiplicative. -/
private theorem frob_mul (r : Nat) (a b : F) :
    frobenius r (a * b) = frobenius r a * frobenius r b := by
  simp only [frobenius, mul_pow]

/-- Frobenius is additive (char two). -/
private theorem frob_add' (r : Nat) (a b : F) :
    frobenius r (a + b) = frobenius r a + frobenius r b := by
  simp only [frobenius]; exact add_pow_char_pow (p := 2) (n := r) a b

/-- Frobenius powers compose additively in the exponent. -/
private theorem frob_comp (a b : Nat) (x : F) :
    frobenius a (frobenius b x) = frobenius (a + b) x := by
  simp only [frobenius, ← pow_mul, ← pow_add]
  rw [Nat.add_comm b a]

/-- Frobenius distributes over a finite sum. -/
private theorem frob_sum {ι : Type} (r : Nat) (s : Finset ι) (f : ι → F) :
    frobenius r (∑ i ∈ s, f i) = ∑ i ∈ s, frobenius r (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, frobenius]
    exact zero_pow (by positivity : (0:ℕ) < 2 ^ r).ne'
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, frob_add', ih]

/-- The `(128 - r) % 128` back-rotation is inverted by `frobenius r` under the
field period `x ↦ x ^ (2 ^ 128) = x`. -/
private theorem frob_round (hperiod : FrobeniusPeriod (F := F)) (r : Fin 128) (A : F) :
    frobenius r.val (frobenius ((128 - r.val) % 128) A) = A := by
  rw [frob_comp]
  rcases Nat.eq_zero_or_pos r.val with h0 | hpos
  · rw [h0]; simp [frobenius]
  · have hlt := r.isLt
    have hmod : (128 - r.val) % 128 = 128 - r.val := Nat.mod_eq_of_lt (by omega)
    have hsum : r.val + (128 - r.val) % 128 = 128 := by rw [hmod]; omega
    rw [hsum]; exact hperiod A

/-- K04 -/
theorem ring_identity : Targets.ring_identity (F := F) := by
  intro hperiod groups data weights packed
  classical
  have hR : ringValue data weights packed
      = ∑ g : Fin groups, ∑ i : Fin 128, ∑ r : Fin 128,
          weights g i * frobenius r.val (packed g) * frobenius r.val (data.dual i) := by
    have step : ringValue data weights packed
        = ∑ r : Fin 128, ∑ g : Fin groups, ∑ i : Fin 128,
            weights g i * frobenius r.val (packed g) * frobenius r.val (data.dual i) := by
      simp only [ringValue]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [frob_sum]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [frob_mul]
      have hform : frobenius r.val (form data weights r g)
          = ∑ i : Fin 128, frobenius r.val (data.dual i) * weights g i := by
        simp only [form]; exact frob_round hperiod r _
      rw [hform, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [step, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [Finset.sum_comm]
  have hC : coordinateValue data weights packed
      = ∑ g : Fin groups, ∑ i : Fin 128, ∑ r : Fin 128,
          weights g i * frobenius r.val (packed g) * frobenius r.val (data.dual i) := by
    simp only [coordinateValue, coordinate, trace128, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [show (packed g * data.dual i) ^ (2 ^ s.val)
          = frobenius s.val (packed g * data.dual i) from rfl, frob_mul]
    ring
  rw [hR, hC]
