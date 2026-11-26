/- G01 audit: ArkLib rev 51a35e417c2ebbace76e4fff746d3f521bf1f812 (last Lean v4.35.0 commit;
   parent of 608f550b, the Lean v4.36.0 bump). Classic (non-module) file so
   #print axioms sees proof bodies of the module-system ArkLib library. -/
import ArkLib.ProofSystem.ConstraintSystem.R1CS
import ArkLib.ProofSystem.Spartan.Security
import ArkLib.ProofSystem.Spartan.Protocol
import ArkLib.ProofSystem.Sumcheck.Spec.General
import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound
import ArkLib.OracleReduction.Composition.Sequential.GuardedRoundByRound
import ArkLib.OracleReduction.Composition.Sequential.Append.GuardedRoundByRound
import ArkLib.OracleReduction.Composition.Sequential.GuardedNary
import ArkLib.OracleReduction.Composition.Sequential.OracleCompleteness
import ArkLib.OracleReduction.Composition.Sequential.General
import ArkLib.OracleReduction.Security.Basic
import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds
import ArkLib.Data.CodingTheory.ProximityGap.Errors
import ArkLib.ProofSystem.ToyProblem.Spec.General
import ArkLib.ProofSystem.ToyProblem.Impl.IRS
import ArkLib.ProofSystem.ToyProblem.Spec.Completeness

set_option pp.proofs false

-- ARK-R1CS
#check @R1CS.relation_embed_iff
#print axioms R1CS.relation_embed_iff
#check @R1CS.pullbackWitness_embedWitness
#print axioms R1CS.pullbackWitness_embedWitness
#check @R1CS.embed_preserves_relation
#print axioms R1CS.embed_preserves_relation
#print R1CS.relation

-- Spartan
#check @Spartan.rbrKnowledgeSoundnessWith
#print axioms Spartan.rbrKnowledgeSoundnessWith
#check @Spartan.sum_challengeError
#print axioms Spartan.sum_challengeError
#check @Spartan.knowledgeSoundnessWith
#print axioms Spartan.knowledgeSoundnessWith
#check @Spartan.knowledgeSoundnessWith_straightlineExtractor
#print axioms Spartan.knowledgeSoundnessWith_straightlineExtractor
#check @Spartan.knowledgeSoundness
#print axioms Spartan.knowledgeSoundness
#check @Spartan.knowledgeSoundness_clipped
#print axioms Spartan.knowledgeSoundness_clipped
#check @Spartan.perfectCompleteness
#print axioms Spartan.perfectCompleteness

-- ARK-SUMCHECK
#check @Sumcheck.Spec.oracleReduction_perfectCompleteness
#print axioms Sumcheck.Spec.oracleReduction_perfectCompleteness
#check @Sumcheck.Spec.oracleVerifier_rbrKnowledgeSoundness
#print axioms Sumcheck.Spec.oracleVerifier_rbrKnowledgeSoundness
#check @Sumcheck.Spec.oracleVerifier_knowledgeSoundness
#print axioms Sumcheck.Spec.oracleVerifier_knowledgeSoundness
#check @Sumcheck.Spec.sumcheck_verifier_no_inputPolynomial_queries
#print axioms Sumcheck.Spec.sumcheck_verifier_no_inputPolynomial_queries
#check @Sumcheck.Spec.SingleRound.oracleReduction_perfectCompleteness
#print axioms Sumcheck.Spec.SingleRound.oracleReduction_perfectCompleteness
#check @Sumcheck.Spec.SingleRound.oracleVerifier_rbrKnowledgeSoundness
#print axioms Sumcheck.Spec.SingleRound.oracleVerifier_rbrKnowledgeSoundness

-- ARK-COMPOSE
#check @Verifier.seqCompose_rbrKnowledgeSoundnessWith_of_guarded
#print axioms Verifier.seqCompose_rbrKnowledgeSoundnessWith_of_guarded
#check @Verifier.seqCompose_rbrKnowledgeSoundness_of_guarded
#print axioms Verifier.seqCompose_rbrKnowledgeSoundness_of_guarded
#check @OracleVerifier.seqCompose_rbrKnowledgeSoundnessWith_of_guarded
#print axioms OracleVerifier.seqCompose_rbrKnowledgeSoundnessWith_of_guarded
#check @OracleVerifier.seqCompose_rbrKnowledgeSoundness_of_guarded
#print axioms OracleVerifier.seqCompose_rbrKnowledgeSoundness_of_guarded
#check @Verifier.append_rbrKnowledgeSoundnessWith_of_guarded_first
#print axioms Verifier.append_rbrKnowledgeSoundnessWith_of_guarded_first
#check @Reduction.seqCompose_perfectCompleteness_of_guarded_verifiers
#print axioms Reduction.seqCompose_perfectCompleteness_of_guarded_verifiers
#check @OracleReduction.seqCompose_perfectCompleteness_of_guarded_verifiers
#print axioms OracleReduction.seqCompose_perfectCompleteness_of_guarded_verifiers
#check @Verifier.seqCompose_knowledgeSoundnessWith
#print axioms Verifier.seqCompose_knowledgeSoundnessWith
#check @OracleVerifier.seqCompose_knowledgeSoundnessWith
#print axioms OracleVerifier.seqCompose_knowledgeSoundnessWith

-- ARK-CODES
#check @CodingTheory.rs_mcaError_le_in_johnson_range
#print axioms CodingTheory.rs_mcaError_le_in_johnson_range
#check @ProximityGap.mcaError_interleaved_eq
#print axioms ProximityGap.mcaError_interleaved_eq
#check @ToyProblem.Spec.gamma_round_game_bound
#print axioms ToyProblem.Spec.gamma_round_game_bound
#check @ToyProblem.Spec.spotcheck_round_game_bound
#print axioms ToyProblem.Spec.spotcheck_round_game_bound
#check @ToyProblem.Spec.oracleVerifier_rbrKnowledgeSoundness
#print axioms ToyProblem.Spec.oracleVerifier_rbrKnowledgeSoundness
#check @ToyProblem.Spec.oracleReduction_perfectCompleteness
#print axioms ToyProblem.Spec.oracleReduction_perfectCompleteness
#check @ToyProblem.Impl.IRS.oracleVerifier_rbrKnowledgeSoundness
#print axioms ToyProblem.Impl.IRS.oracleVerifier_rbrKnowledgeSoundness
#check @ToyProblem.Impl.IRS.oracleVerifier_knowledgeSoundness
#print axioms ToyProblem.Impl.IRS.oracleVerifier_knowledgeSoundness
