/-
G03_proximity audit: exact types and transitive axioms of every library declaration cited in
evidence/G03_proximity/PROXIMITY.md. Classic (non-module) file so `#print axioms` sees proof bodies.
Run from the repo root:  lake env lean evidence/G03_proximity/lean/ProximityAudit.lean
Pins: ArkLib 51a35e41 (package Arklib), z-lean d6202f1f (package sumcheck), Lean 4.35.0.
-/
import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.EpsCa
import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.GeneratorBounds
import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.ErrorBound
import ArkLib.Data.CodingTheory.ProximityGenerator.Interleaving
import ArkLib.Data.CodingTheory.ProximityGenerator.AffineGenerator
import ArkLib.Data.CodingTheory.ProximityGenerator.TensorGenerator
import ArkLib.Data.CodingTheory.ProximityGap.DG25.MainResults
import ArkLib.Data.CodingTheory.ProximityGap.DG25.ReedSolomon
import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds.UniqueDecoding
import LinearCodes.MCA.Case2Capstone
import LinearCodes.MCA.RS.MCABound

set_option linter.unusedVariables false

/-! ## 1. Definitions the bounds are stated about (semantics check) -/
#print CoreDefinitions.IsMCA
#print CoreDefinitions.mcaError
#print CoreDefinitions.AffineLineGenerator
#print CoreDefinitions.AffineSpaceGenerator
#print CoreDefinitions.univariatePowersGenerator
#print Code.ModuleCode.moduleInterleavedCode
#check @Code.projectedCodeSubmod_moduleInterleavedCode_iff
#print Code.relativeUniqueDecodingRadius
#check @ReedSolomon.dist_eq
#check @ReedSolomon.uniqueDecodingRadius_RS_eq

/-! ## 2. Pointwise use of an `mcaError` bound and the far => MCA bridge -/
#check @CoreDefinitions.not_isMCA_iff_forall_exists_codewords
#check @CoreDefinitions.IsMCAGenerator.prob_le
#check @CoreDefinitions.mcaError_le_one

/-! ## 3. Interleaving (U-E4) -/
#check @CoreDefinitions.mcaError_moduleInterleavedCode_le_of_card_le
#check @CoreDefinitions.mcaError_le_mcaError_moduleInterleavedCode
#check @CoreDefinitions.mcaError_moduleInterleavedCode_eq_of_card_le
#check @CoreDefinitions.mcaError_moduleInterleavedCode_le_fieldWeighted
#check @ProximityGap.mcaError_interleaved_le
#check @ProximityGap.mcaError_interleaved_eq

/-! ## 4. Reed–Solomon line MCA in the unique-decoding range (route U) -/
#check @ProximityGap.rs_mcaError_le_of_le_relUDR
#check @ProximityGap.two_mul_lt_dist_of_le_relUDR
#check @ProximityGap.mcaError_le_epsCa_of_two_mul_lt_dist
#check @ProximityGap.mcaError_eq_epsCa_of_two_mul_lt_dist
#check @ProximityGap.rs_epsCa_le_of_le_relUDR

/-! ## 5. Other generators (l-ary powers, affine space) — alternatives, not used by SPEC v2 -/
#check @ProximityGap.caError_powers_le
#check @ProximityGap.caError_affineSpace_le
#check @ProximityGap.errorBound_eq_n_div_q_of_le_relUDR
#check @AffineMCAMain.isMCAGenerator_affineSpaceGenerator_of_affineLineGenerator
#check @AffineMCAMain.mcaError_affineSpaceGenerator_le_of_forall_card_le
#check @LinearTransformations.isMCAGenerator_tensorGenerator_tight

/-! ## 5b. BCHKS25 Thm 1.3 (CA with proximity loss, delta_min/3 .. UDR); not an equal-radius MCA bound -/
#check @CodingTheory.rs_epsCa_le_in_unique_decoding_range

/-! ## 6. DG25 alternative interleaved route (CA form, integer radius) -/
#check @affine_gaps_lifted_to_interleaved_codes
#check @ReedSolomon_ProximityGapAffineLines_UniqueDecoding

/-! ## 7. z-lean (route Z; rational) -/
#check @LinearCodes.MCA_unique_decoding_bound
#check @LinearCodes.rs_MCA_list_decoding_bound
#print LinearCodes.Generator.affineLine
#check @LinearCodes.Generator.affineLine_IsMDS
#print LinearCodes.seedProb

/-! ## 8. Axioms -/
#print axioms CoreDefinitions.not_isMCA_iff_forall_exists_codewords
#print axioms CoreDefinitions.IsMCAGenerator.prob_le
#print axioms CoreDefinitions.mcaError_moduleInterleavedCode_le_of_card_le
#print axioms CoreDefinitions.mcaError_le_mcaError_moduleInterleavedCode
#print axioms CoreDefinitions.mcaError_moduleInterleavedCode_eq_of_card_le
#print axioms CoreDefinitions.mcaError_moduleInterleavedCode_le_fieldWeighted
#print axioms ProximityGap.mcaError_interleaved_le
#print axioms ProximityGap.mcaError_interleaved_eq
#print axioms ProximityGap.rs_mcaError_le_of_le_relUDR
#print axioms ProximityGap.two_mul_lt_dist_of_le_relUDR
#print axioms ProximityGap.mcaError_le_epsCa_of_two_mul_lt_dist
#print axioms ProximityGap.mcaError_eq_epsCa_of_two_mul_lt_dist
#print axioms ProximityGap.rs_epsCa_le_of_le_relUDR
#print axioms ProximityGap.caError_powers_le
#print axioms ProximityGap.caError_affineSpace_le
#print axioms ProximityGap.errorBound_eq_n_div_q_of_le_relUDR
#print axioms AffineMCAMain.isMCAGenerator_affineSpaceGenerator_of_affineLineGenerator
#print axioms AffineMCAMain.mcaError_affineSpaceGenerator_le_of_forall_card_le
#print axioms CodingTheory.rs_epsCa_le_in_unique_decoding_range
#print axioms LinearTransformations.isMCAGenerator_tensorGenerator_tight
#print axioms affine_gaps_lifted_to_interleaved_codes
#print axioms ReedSolomon_ProximityGapAffineLines_UniqueDecoding
#print axioms ReedSolomon.dist_eq
#print axioms ReedSolomon.uniqueDecodingRadius_RS_eq
#print axioms LinearCodes.MCA_unique_decoding_bound
#print axioms LinearCodes.rs_MCA_list_decoding_bound
