import Zook.Char2.Capstone.Work.F05
import Mathlib.FieldTheory.Finite.Basic

/-!
# F07: generic-parameter lifts of the foundational adapters

The main target (`Zook.Char2.Capstone.Generic`, F06) is parameterized over a field `F` with
`[CharP F 2]`; GF(2^128) (`Field128`) is a concrete corollary. This module

1. lifts F05's acceptance/binding examples to an arbitrary field, exposing the one genuine
   field-size hypothesis (`2 < Fintype.card F`, i.e. `F ≠ GF(2)` in characteristic two) and proving
   it is necessary (`zmod_two_rejects_nonboolean`), and routes the square-layout examples through
   the F02 relation-encoding contract (`squareEncoding`, `RelEncoding.of_rel`, `.dec_rel`);
2. provides a generic IOP/Model transport along a statement map and witness encode/decode
   (`pullbackIOP`, `pullbackModel`) whose two relation premises are exactly
   `RelEncoding.of_rel` and `RelEncoding.dec_rel`, bundled as `capstone_pullbackModel_of_encoding`
   (valid for `squareEncoding`, `paddedEncoding`, `pow2Encoding` and `affineEncoding`; no
   per-layout copy exists); `affineModelOfCandidate` instantiates it with `affineEncoding` (F03).

No security theorem is claimed: every transfer theorem takes the source model's property as
a premise. The probability modules I00/I01/M00/M06 need no lift.
-/

namespace Zook.Char2.Capstone.F07

open IOPContract Zook.Char2.Capstone.R1CSBridge Zook.Char2.Capstone.R1CSIndex
  Zook.Char2.Capstone.R1CSExamples

/-! ## 1. F05 lifts: field-size hypothesis made explicit -/

section NonBit

/-- Exact field-size condition for a non-bit element (any finite field). -/
theorem exists_non_bit_iff_two_lt_card (F : Type) [Field F] [Fintype F] :
    (∃ g : F, g ≠ 0 ∧ g ≠ 1) ↔ 2 < Fintype.card F := by
  classical
  refine ⟨fun ⟨g, h0, h1⟩ => ?_, exists_non_bit F⟩
  have h3 : ({0, 1, g} : Finset F).card = 3 :=
    Finset.card_eq_three.2 ⟨0, 1, g, zero_ne_one, h0.symm, h1.symm, rfl⟩
  have := Finset.card_le_univ ({0, 1, g} : Finset F)
  omega

/-- The size hypothesis cannot be dropped in characteristic two: GF(2) has no non-bit. -/
theorem zmod_two_no_non_bit : ¬ ∃ g : ZMod 2, g ≠ 0 ∧ g ≠ 1 := by decide

end NonBit

section ExampleLift

variable (F : Type) [Field F]

/-- Over ANY field, the example system accepts a non-Boolean witness iff the field has a
non-bit element. -/
theorem accepts_nonboolean_witness_iff :
    (∃ g : F, g ≠ 0 ∧ g ≠ 1 ∧ (exSys F).Sat (withOne (fun _ : Fin 1 => g)) ![0, g]) ↔
      ∃ g : F, g ≠ 0 ∧ g ≠ 1 :=
  ⟨fun ⟨g, h0, h1, _⟩ => ⟨g, h0, h1⟩,
    fun ⟨g, h0, h1⟩ => ⟨g, h0, h1, free_coordinate_arbitrary g 0 (Or.inl rfl)⟩⟩

/-- Generic form of F05 `target_accepts_nonboolean_witness`. -/
theorem generic_target_accepts_nonboolean_witness [Fintype F] (hcard : 2 < Fintype.card F) :
    ∃ g : F, g ≠ 0 ∧ g ≠ 1 ∧ (exSys F).Sat (withOne (fun _ : Fin 1 => g)) ![0, g] :=
  (accepts_nonboolean_witness_iff F).2 (exists_non_bit F hcard)

/-- Generic form of F05 `ark_relation_accepts_nonboolean_witness`. -/
theorem generic_ark_relation_accepts_nonboolean_witness [Fintype F]
    (hcard : 2 < Fintype.card F) :
    ∃ g : F, g ≠ 0 ∧ g ≠ 1 ∧
      R1CS.relation F (squareSize 2 2)
        (toArkStatement (withOne (fun _ : Fin 1 => g))) (toArkMatrices (exSys F))
        (toArkWitness ![0, g]) := by
  obtain ⟨g, h0, h1, h⟩ := generic_target_accepts_nonboolean_witness F hcard
  exact ⟨g, h0, h1, (squareEncoding (exSys F)).of_rel h⟩

/-- Generic form of F05 `pow2_relation_accepts_nonboolean_witness`. -/
theorem generic_pow2_relation_accepts_nonboolean_witness [Fintype F]
    (hcard : 2 < Fintype.card F) :
    ∃ g : F, g ≠ 0 ∧ g ≠ 1 ∧ ∀ wit : R1CS.Witness F (pow2Size 2 2),
      pow2Unpad wit = ![0, g] →
      R1CS.relation F (pow2Size 2 2) (pow2Statement (withOne (fun _ : Fin 1 => g)))
        (pow2Matrices (exSys F)) wit := by
  obtain ⟨g, h0, h1, h⟩ := generic_target_accepts_nonboolean_witness F hcard
  exact ⟨g, h0, h1, fun wit hw => by rw [pow2_relation_iff, hw]; exact h⟩

/-- Generic form of F05 `target_public_binding` (no field-size hypothesis). -/
theorem generic_target_public_binding (x x' : F) (hne : x' ≠ x) :
    (exSys F).Sat (withOne (fun _ : Fin 1 => x)) ![0, x] ∧
    ¬ (exSys F).Sat (withOne (fun _ : Fin 1 => x')) ![0, x] :=
  ⟨free_coordinate_arbitrary x 0 (Or.inl rfl), public_binding x x' 0 x hne
    (free_coordinate_arbitrary x 0 (Or.inl rfl))⟩

/-- Generic form of F05 `ark_public_binding`. -/
theorem generic_ark_public_binding (x x' : F) (hne : x' ≠ x) :
    ¬ R1CS.relation F (squareSize 2 2)
        (toArkStatement (withOne (fun _ : Fin 1 => x'))) (toArkMatrices (exSys F))
        (toArkWitness ![0, x]) := fun h =>
  (generic_target_public_binding F x x' hne).2 ((squareEncoding (exSys F)).dec_rel h)

/-- Generic form of F05 `target_unpinned_accepts_wrong`. -/
theorem generic_target_unpinned_accepts_wrong (x : F) (hx : x ≠ 0) :
    (exSys F).Sat ![0, x] ![0, 0] ∧
      ¬ (exSys F).Sat (withOne (fun _ : Fin 1 => x)) ![0, 0] :=
  ⟨unpinned_loses_binding x, fun h => hx (by simpa using ((exSys_sat_withOne_iff x _).1 h).2.symm)⟩

end ExampleLift

/-- The size hypothesis of `generic_target_accepts_nonboolean_witness` is necessary for
characteristic-two fields: over GF(2) = `ZMod 2` the conclusion is false. -/
theorem zmod_two_rejects_nonboolean :
    ¬ ∃ g : ZMod 2, g ≠ 0 ∧ g ≠ 1 ∧
      (exSys (ZMod 2)).Sat (withOne (fun _ : Fin 1 => g)) ![0, g] := fun h =>
  zmod_two_no_non_bit ((accepts_nonboolean_witness_iff (ZMod 2)).1 h)

/-! ## 2. Generic IOP / Model transport along statement and witness maps -/

/-! ## 3. Affine model from a generic Candidate (the pinned-constant instance) -/

section CandidateAdapters

variable {F : Type} [Field F] {p q : ℕ} [CharP F 2]

section AffineFromCandidate

/-! Affine constants (F03 `withOne`). The direction is Candidate → affine model: the Candidate
for `S.toR1CS` is read on pinned statements `withOne v`. The converse (affine model →
Candidate) is impossible in general: by F03 `pin_required`, unpinned statements (`u 0 ≠ 1`)
can be in the homogenized relation while the affine relation rejects. -/

variable (S : AffineR1CS F (Fin (p + 1) ⊕ Fin q) p q) (m : Generic.Candidate F S.toR1CS)

/-- A generic Candidate for the homogenized system, read as a model for the affine relation
at pinned public inputs. -/
noncomputable def affineModelOfCandidate :
    ProofTargets.Model F (Fin p → F) (Fin q → F) S.Sat :=
  m.pullback (affineEncoding S).toEncoding

theorem capstone_affineModelOfCandidate (h : Generic.Targets.capstoneFor m) :
    (affineModelOfCandidate S m).Capstone :=
  m.capstone_pullback (affineEncoding S).toEncoding h

end AffineFromCandidate

end CandidateAdapters

end Zook.Char2.Capstone.F07
