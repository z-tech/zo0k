/-
LD_STUDY axiom audit (read-only). Prints the statements and the axioms of every
library theorem the list-decoding study relies on, at the pinned revisions
(ArkLib 51a35e41, z-lean d6202f1f, Lean v4.35.0). Proves nothing new.
Run from the repository root:  lake env lean evidence/LD_STUDY/axiom_audit.lean > evidence/LD_STUDY/axiom_audit.out 2>&1
-/
import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds
import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds.JohnsonMca
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Probability
import ArkLib.Data.CodingTheory.ProximityGap.Errors
import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.EpsCa
import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.AffineLines.Main
import ArkLib.Data.CodingTheory.JohnsonBound.Pairwise
import ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.PairwiseJohnson
import LinearCodes.MCA.RS.MCABound
import LinearCodes.MCA.Case2Capstone
import LinearCodes.MCA.JohnsonBound

-- (1) Johnson-range affine-line MCA for RS, raw exception count (kernel-checked bound used by the study)
#check @CodingTheory.rs_mcaError_le_johnsonExceptionCount
#print axioms CodingTheory.rs_mcaError_le_johnsonExceptionCount
-- (2) same, with the printed [BCHKS25, Thm 4.6] constant
#check @CodingTheory.rs_mcaError_le_in_johnson_range
#print axioms CodingTheory.rs_mcaError_le_in_johnson_range
-- (3) the underlying Fin-n form
#check @ReedSolomon.mcaError_affineLine_johnson_le
#print axioms ReedSolomon.mcaError_affineLine_johnson_le
-- (4) interleaving: affine-line MCA of C^{⋈t} equals that of C (any radius)
#check @ProximityGap.mcaError_interleaved_eq
#print axioms ProximityGap.mcaError_interleaved_eq
-- (5) unique-decoding RS MCA (baseline U uses it)
#check @ProximityGap.rs_mcaError_le_of_le_relUDR
#print axioms ProximityGap.rs_mcaError_le_of_le_relUDR
-- (6) BCIKS20 Thm 1.4 (correlated agreement over lines, up to Johnson; n^2 bound)
#check @ProximityGap.RS_correlatedAgreement_affineLines
#print axioms ProximityGap.RS_correlatedAgreement_affineLines
-- (7) list size: arbitrary-alphabet pairwise Johnson bound (covers interleaved codes)
#check @Code.finset_card_le_pairwiseJohnson
#print axioms Code.finset_card_le_pairwiseJohnson
#check @Code.isListDecodable_pairwiseJohnson
#print axioms Code.isListDecodable_pairwiseJohnson
#check @ReedSolomon.code_isListDecodable_pairwiseJohnson
#print axioms ReedSolomon.code_isListDecodable_pairwiseJohnson
-- (8) 1.5-Johnson MCA for arbitrary linear codes (GKL24 Thm 3), for comparison
#check @CodingTheory.linear_mcaError_le_one_point_five_johnson
#print axioms CodingTheory.linear_mcaError_le_one_point_five_johnson
-- (9) z-lean list-decoding MCA (n^2 factor) and unique-decoding MCA (3δn < d), squared Johnson list bound
#check @LinearCodes.rs_MCA_list_decoding_bound
#print axioms LinearCodes.rs_MCA_list_decoding_bound
#check @LinearCodes.MCA_unique_decoding_bound
#print axioms LinearCodes.MCA_unique_decoding_bound
#check @LinearCodes.IsListDecodable_squared_johnson_MDS
#print axioms LinearCodes.IsListDecodable_squared_johnson_MDS
