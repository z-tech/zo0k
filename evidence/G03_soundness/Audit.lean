import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.EpsCa
import ArkLib.Data.CodingTheory.ListDecodability.Bounds.Interleaved
import ArkLib.Data.CodingTheory.JohnsonBound.Family
import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds
import ArkLib.Data.CodingTheory.ProximityGap.Errors
import ArkLib.ProofSystem.ToyProblem.SoundnessBounds
import ArkLib.ProofSystem.ToyProblem.Spec.General
import LinearCodes.MCA.Case2Capstone
import LinearCodes.MCA.RS.MCABound
import LinearCodes.MCA.ConcreteMDS
import LinearCodes.MCA.RS.Submodule

/-! G03 soundness analyst: read-only `#check` / `#print` / `#print axioms` audit of the code-side
declarations the B0 soundness ledger proposes to reuse. No declarations, no sorry.
Run from the repo root:  lake env lean evidence/G03_soundness/Audit.lean -/

set_option pp.proofs true

-- ===== ArkLib 51a35e41: NOT in the G01 audit list (new candidates) =====
#check @ProximityGap.rs_mcaError_le_of_le_relUDR
#print axioms ProximityGap.rs_mcaError_le_of_le_relUDR
#check @ProximityGap.mcaError_le_epsCa_of_two_mul_lt_dist
#print axioms ProximityGap.mcaError_le_epsCa_of_two_mul_lt_dist
#print Code.relativeUniqueDecodingRadius
#check @InterleavedCode.lambda_interleaved_le_one_of_le_relUDR
#print axioms InterleavedCode.lambda_interleaved_le_one_of_le_relUDR
#check @CodingTheory.rs_lambda_le_johnson_mds
#print axioms CodingTheory.rs_lambda_le_johnson_mds
#check @CodingTheory.mds_johnson_lambda_le_of_rate_distance
#print axioms CodingTheory.mds_johnson_lambda_le_of_rate_distance
#check @ToyProblem.gamma_transition_prob_le
#print axioms ToyProblem.gamma_transition_prob_le
#print ToyProblem.certifiedGammaError
#print ToyProblem.Spec.GammaState
#print ToyProblem.Spec.Accepts
#print ToyProblem.Spec.outputRelationFor

-- ===== ArkLib 51a35e41: G01 A26-A29 (re-checked here for the exact radius hypotheses) =====
#check @CodingTheory.rs_mcaError_le_in_johnson_range
#print axioms CodingTheory.rs_mcaError_le_in_johnson_range
#check @ProximityGap.mcaError_interleaved_eq
#check @ToyProblem.Spec.gamma_round_game_bound
#print axioms ToyProblem.Spec.gamma_round_game_bound
#check @ToyProblem.Spec.spotcheck_round_game_bound
#print axioms ToyProblem.Spec.spotcheck_round_game_bound

-- ===== z-lean d6202f1f: G01 Z6/Z7 plus their side lemmas =====
#check @LinearCodes.MCA_unique_decoding_bound
#print axioms LinearCodes.MCA_unique_decoding_bound
#check @LinearCodes.MCA_unique_decoding_small_gamma_bound
#print axioms LinearCodes.MCA_unique_decoding_small_gamma_bound
#check @LinearCodes.Generator.affineLine_IsMDS
#print axioms LinearCodes.Generator.affineLine_IsMDS
#check @LinearCodes.reedSolomonSubmodule_minDist
#print axioms LinearCodes.reedSolomonSubmodule_minDist
#check @LinearCodes.rs_MCA_list_decoding_bound
