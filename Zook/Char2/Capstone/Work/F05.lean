import Zook.Char2.Capstone.Work.F03

/-!
# F05: relation expressiveness and public-binding regression examples

Semantic regression lemmas about the TARGET relation `ConstraintSystem p q` (`Zook.R1CS.Sat`
over `Field128`), reached through the F02/F03 bridges. NOT protocol security and no capstone
progress. One small system over `p+1 = 2` public coordinates (slot 0 = constant, pinned to 1 by
`withOne`; slot 1 = bound public value `x`) and `q = 2` private coordinates:

* row `inr 0` (optional bit constraint):  `b * b = b`      (only private coordinate 0),
* row `inr 1` (public binding):           `x * 1 = y`      (constant slot times `x` equals `y`),
* the two public rows are zero (`0 * 0 = 0`).

Private coordinate `y` carries no bit constraint, so it may be any field element.
-/

namespace Zook.Char2.Capstone.R1CSExamples

open Zook.Char2.Capstone Zook.Char2.Capstone.R1CSIndex Zook.Char2.Capstone.R1CSBridge

section Generic
variable {F : Type} [Field F]

/-- Columns: `inl 0` constant, `inl 1` public `x`, `inr 0` bit `b`, `inr 1` free `y`. -/
def exSys (F : Type) [Field F] : Zook.R1CS F (Fin 2) (Fin 2) where
  A := Matrix.of fun r c => if (r = Sum.inr 0 ∧ c = Sum.inr 0) ∨ (r = Sum.inr 1 ∧ c = Sum.inl 1)
    then 1 else 0
  B := Matrix.of fun r c => if (r = Sum.inr 0 ∧ c = Sum.inr 0) ∨ (r = Sum.inr 1 ∧ c = Sum.inl 0)
    then 1 else 0
  C := Matrix.of fun r c => if (r = Sum.inr 0 ∧ c = Sum.inr 0) ∨ (r = Sum.inr 1 ∧ c = Sum.inr 1)
    then 1 else 0

/-- Exact meaning of the example system for an arbitrary public vector and private witness. -/
theorem exSys_sat_iff (v w : Fin 2 → F) :
    (exSys F).Sat v w ↔ w 0 * w 0 = w 0 ∧ v 1 * v 0 = w 1 := by
  unfold Zook.R1CS.Sat
  rw [Sum.forall]
  simp [exSys, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
    Fin.forall_fin_two]

/-- Field lemma behind the bit constraint. -/
theorem bit_iff (b : F) : b * b = b ↔ b = 0 ∨ b = 1 := by
  constructor
  · intro h
    have : b * (b - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
    rcases mul_eq_zero.1 this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h1)
  · rintro (rfl | rfl) <;> simp

theorem withOne_one_coords (x : F) :
    withOne (fun _ : Fin 1 => x) = ![1, x] := by
  funext i; fin_cases i <;> rfl

/-- Satisfaction with the constant slot pinned to one: bit constraint on `w 0`, binding `y = x`. -/
theorem exSys_sat_withOne_iff (x : F) (w : Fin 2 → F) :
    (exSys F).Sat (withOne (fun _ : Fin 1 => x)) w ↔ (w 0 = 0 ∨ w 0 = 1) ∧ w 1 = x := by
  rw [exSys_sat_iff, withOne_one_coords, bit_iff]
  simp [eq_comm]

/-- Any satisfying witness has Boolean private coordinate `0`. -/
theorem bit_coordinate_boolean (v w : Fin 2 → F) (h : (exSys F).Sat v w) :
    w 0 = 0 ∨ w 0 = 1 :=
  (bit_iff _).1 ((exSys_sat_iff v w).1 h).1

/-- Non-Boolean value `g` (`g ≠ 0, 1`) in the bit slot is rejected. -/
theorem nonbit_in_bit_slot_rejected (g x : F) (hg0 : g ≠ 0) (hg1 : g ≠ 1) (y : F) :
    ¬ (exSys F).Sat (withOne (fun _ : Fin 1 => x)) ![g, y] := by
  intro h
  have := bit_coordinate_boolean _ _ h
  simp at this
  tauto

/-- The free coordinate `y` is unrestricted: EVERY field element (Boolean or not) is accepted,
paired with the bound public value `x = y` and a bit `b ∈ {0,1}`. -/
theorem free_coordinate_arbitrary (y : F) (b : F) (hb : b = 0 ∨ b = 1) :
    (exSys F).Sat (withOne (fun _ : Fin 1 => y)) ![b, y] := by
  rw [exSys_sat_withOne_iff]; simpa using hb

/-- Public binding: for the pinned system, changing the bound public value (keeping the witness)
violates the binding constraint, hence the relation. -/
theorem public_binding (x x' b y : F) (hne : x' ≠ x)
    (h : (exSys F).Sat (withOne (fun _ : Fin 1 => x)) ![b, y]) :
    ¬ (exSys F).Sat (withOne (fun _ : Fin 1 => x')) ![b, y] := by
  intro h'
  rw [exSys_sat_withOne_iff] at h h'
  simp at h h'
  exact hne (h'.2.symm.trans h.2)

/-- Without the pin the binding disappears: with constant slot `0`, any `x` is accepted at
`y = 0`, so the constraint no longer ties `y` to `x`. -/
theorem unpinned_loses_binding (x : F) :
    (exSys F).Sat ![0, x] ![0, 0] := by
  rw [exSys_sat_iff]; simp

/-- The affine reading of the example (F03): `b*b = b` and `x = y` as affine constraints. -/
theorem exSys_affine_sat_iff (x : F) (w : Fin 2 → F) :
    (AffineR1CS.ofR1CS (exSys F)).Sat (fun _ : Fin 1 => x) w ↔ (w 0 = 0 ∨ w 0 = 1) ∧ w 1 = x := by
  rw [← sat_withOne_iff, exSys_sat_withOne_iff]

end Generic

/-- A field with at least three elements has an element outside `{0, 1}`. -/
theorem exists_non_bit (F : Type) [Field F] [Fintype F] (h : 2 < Fintype.card F) :
    ∃ g : F, g ≠ 0 ∧ g ≠ 1 := by
  classical
  have hc : ({0, 1} : Finset F).card < (Finset.univ : Finset F).card := by
    calc ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
      _ < _ := by rwa [Finset.card_univ]
  obtain ⟨g, -, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
  exact ⟨g, hg.1, hg.2⟩

section Capstone

/-- The example as a target-relation constraint system. -/
noncomputable abbrev exTarget : ConstraintSystem 2 2 := exSys Field128

theorem field128_exists_non_bit : ∃ g : Field128, g ≠ 0 ∧ g ≠ 1 :=
  exists_non_bit Field128 (by rw [field128_fintype_card]; norm_num)

/-- ACCEPTANCE (non-Boolean witness): some private witness has a non-0/1 coordinate yet is
accepted by the target relation, with the pinned public value `g`. -/
theorem target_accepts_nonboolean_witness :
    ∃ g : Field128, g ≠ 0 ∧ g ≠ 1 ∧
      exTarget.Sat (withOne (fun _ : Fin 1 => g)) ![0, g] := by
  obtain ⟨g, h0, h1⟩ := field128_exists_non_bit
  exact ⟨g, h0, h1, free_coordinate_arbitrary g 0 (Or.inl rfl)⟩

/-- Same, through the ArkLib relation bridge (F02) for the square representation. -/
theorem ark_relation_accepts_nonboolean_witness :
    ∃ g : Field128, g ≠ 0 ∧ g ≠ 1 ∧
      R1CS.relation Field128 (squareSize 2 2)
        (toArkStatement (withOne (fun _ : Fin 1 => g))) (toArkMatrices exTarget)
        (toArkWitness ![0, g]) := by
  obtain ⟨g, h0, h1, h⟩ := target_accepts_nonboolean_witness
  exact ⟨g, h0, h1, capstone_relation_of_sat exTarget _ _ h⟩

/-- Same, through the padded power-of-two relation (F03): any padded witness whose unpadded
part is `![0, g]` is accepted, in particular the honest padding. -/
theorem pow2_relation_accepts_nonboolean_witness :
    ∃ g : Field128, g ≠ 0 ∧ g ≠ 1 ∧ ∀ wit : R1CS.Witness Field128 (pow2Size 2 2),
      pow2Unpad wit = ![0, g] →
      R1CS.relation Field128 (pow2Size 2 2) (pow2Statement (withOne (fun _ : Fin 1 => g)))
        (pow2Matrices exTarget) wit := by
  obtain ⟨g, h0, h1, h⟩ := target_accepts_nonboolean_witness
  refine ⟨g, h0, h1, fun wit hw => ?_⟩
  rw [capstone_pow2_relation_iff, hw]
  exact h

/-- The bit constraint restricts only private coordinate `0`: with the same public value,
witnesses are accepted iff coordinate 0 is a bit and coordinate 1 equals the bound value. -/
theorem target_sat_iff (x : Field128) (w : Fin 2 → Field128) :
    exTarget.Sat (withOne (fun _ : Fin 1 => x)) w ↔ (w 0 = 0 ∨ w 0 = 1) ∧ w 1 = x :=
  exSys_sat_withOne_iff x w

/-- Public binding at the target relation, via the padded relation as well: changing the bound
public value invalidates the chosen (binding) constraint for the SAME private witness. -/
theorem target_public_binding (x x' : Field128) (hne : x' ≠ x) :
    exTarget.Sat (withOne (fun _ : Fin 1 => x)) ![0, x] ∧
    ¬ exTarget.Sat (withOne (fun _ : Fin 1 => x')) ![0, x] :=
  ⟨free_coordinate_arbitrary x 0 (Or.inl rfl), public_binding x x' 0 x hne
    (free_coordinate_arbitrary x 0 (Or.inl rfl))⟩

/-- Public binding through the ArkLib relation: the changed statement is rejected. -/
theorem ark_public_binding (x x' : Field128) (hne : x' ≠ x) :
    ¬ R1CS.relation Field128 (squareSize 2 2)
        (toArkStatement (withOne (fun _ : Fin 1 => x'))) (toArkMatrices exTarget)
        (toArkWitness ![0, x]) := by
  intro h
  exact (target_public_binding x x' hne).2 (capstone_sat_of_relation exTarget _ _ h)

/-- Pin necessity at the example's own system: dropping the pin (constant slot `0`) accepts a
statement/witness pair that violates the affine meaning `y = x` (x ≠ 0). -/
theorem target_unpinned_accepts_wrong (x : Field128) (hx : x ≠ 0) :
    exTarget.Sat ![0, x] ![0, 0] ∧
      ¬ exTarget.Sat (withOne (fun _ : Fin 1 => x)) ![0, 0] := by
  refine ⟨unpinned_loses_binding x, fun h => hx ?_⟩
  rw [target_sat_iff] at h
  simpa using h.2.symm

end Capstone
end Zook.Char2.Capstone.R1CSExamples
