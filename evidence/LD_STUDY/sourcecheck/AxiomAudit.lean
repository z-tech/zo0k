/-
Source-check axiom audit for the LD_STUDY (independent of LD_STUDY/axiom_audit.lean).

Run from a FRESH clone of https://github.com/Verified-zkEVM/ArkLib at
51a35e417c2ebbace76e4fff746d3f521bf1f812 (not the bizook repo's .lake), after
`lake build` of the imported modules in that clone, with
`lake env lean AxiomAudit.lean`.
-/
import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds
import ArkLib.Data.CodingTheory.ProximityGap.Errors
import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.EpsCa
import ArkLib.Data.CodingTheory.ProximityGenerator.Interleaving
import ArkLib.Data.CodingTheory.ReedSolomon.Interleaved
import ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.PairwiseJohnson
import ArkLib.Data.CodingTheory.JohnsonBound.Pairwise
import ArkLib.ProofSystem.Stir.OutOfDomSmpl
import ArkLib.Commitments.Functional.BitZ.OutOfDomain
import Mathlib.FieldTheory.Finite.GaloisField

-- Johnson-range MCA (DKT26) and its printed-constant corollary (BCHKS25 Thm 4.6 form)
#print axioms CodingTheory.rs_mcaError_le_johnsonExceptionCount
#print axioms CodingTheory.rs_mcaError_le_in_johnson_range
#print axioms ReedSolomon.mcaError_affineLine_johnson_le
#print axioms ReedSolomon.HiddenDerivative.johnsonExceptionCount_lt_closed
#print axioms ReedSolomon.HiddenDerivative.johnsonExceptionCount_le_comparisonEstimate

-- Interleaving transfer (radius-free)
#print axioms ProximityGap.mcaError_interleaved_eq
#print axioms ProximityGap.mcaError_interleaved_le
#print axioms CoreDefinitions.mcaError_moduleInterleavedCode_eq_of_card_le
#print axioms CoreDefinitions.mcaError_moduleInterleavedCode_le_fieldWeighted

-- Unique-decoding baseline used by the existing Bizook proof
#print axioms ProximityGap.rs_mcaError_le_of_le_relUDR

-- List size (base RS, interleaved RS, generic pairwise Johnson)
#print axioms ReedSolomon.code_isListDecodable_pairwiseJohnson
#print axioms ReedSolomon.closePolynomialSet_finite_and_ncard_le_pairwiseJohnson
#print axioms ReedSolomon.Interleaved.interleavedCodeSet_isListDecodable
#print axioms Code.Lambda_le_pairwiseJohnson

-- Out-of-domain collision terms
#print axioms OutOfDomSmpl.out_of_dom_smpl_1
#print axioms OutOfDomSmpl.out_of_dom_smpl_2
#print axioms BitZ.prob_not_injOn_eval_le

/-! Instantiation check: the Johnson MCA theorem and the interleaving equality elaborate at
`F := GaloisField 2 128` (characteristic 2) with an ARBITRARY injective domain `ι ↪ F`
(so in particular an affine/additive subspace domain), width 16. -/
section CharTwo
open CoreDefinitions ProximityGap

abbrev F128 := GaloisField 2 128

noncomputable instance : Fintype F128 := Fintype.ofFinite _
noncomputable instance : DecidableEq F128 := Classical.decEq _
noncomputable instance : SampleableType F128 := SampleableType.ofFintype F128

example : CharP F128 2 := inferInstance

example {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (domain : ι ↪ F128)
    (k : ℕ) (η : ℝ) (hk : 1 < k) (hkn : k < Fintype.card ι) (hη : 0 < η) :=
  CodingTheory.rs_mcaError_le_johnsonExceptionCount domain k η hk hkn hη

example {ι : Type} [Fintype ι] (domain : ι ↪ F128) (k : ℕ) (δ : NNReal) :
    mcaError (AffineLineGenerator F128)
        ((ReedSolomon.code domain k : ModuleCode ι F128 F128) ^⋈ (Fin 16)) (δ : ℝ) =
      mcaError (AffineLineGenerator F128) (ReedSolomon.code domain k : ModuleCode ι F128 F128)
        (δ : ℝ) :=
  mcaError_interleaved_eq _ 16 δ (by norm_num)

end CharTwo
