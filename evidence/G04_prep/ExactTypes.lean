import Review.IOPContract
import Review.ProofTargets
import ArkLib.OracleReduction.Security.RoundByRound
import ArkLib.OracleReduction.Security.BadEvents
import ArkLib.OracleReduction.Security.GuardedBridges
import ArkLib.OracleReduction.Security.GuardedRoundByRound
import ArkLib.OracleReduction.Composition.Sequential.GuardedRoundByRound
import ArkLib.ProofSystem.Spartan.Security
import ArkLib.ProofSystem.Component.SendWitness
import ArkLib.ProofSystem.Component.RandomEvaluation
import ArkLib.ProofSystem.ToyProblem.Spec.General
import ArkLib.ProofSystem.ToyProblem.ConstrainedCode
import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Upstreaming.Lift

/-! G04 pre-research: exact types of the two security notions being compared.
Read-only `#check`/`#print` file. No declarations, no sorry. -/

set_option pp.proofs true

-- Review side (contract; frozen, coordinator-only)
#print IOPContract.IOP.StateFunction
#check @IOPContract.IOP.KnowledgeSound
#print IOPContract.IOP.KnowledgeSound
#check @IOPContract.Seq.glue
#check @IOPContract.Seq.snoc
#check @IOPContract.Seq.take
#check @ProofTargets.Model.KnowledgeSoundness
#check @ProofTargets.Model.BoundsValid

-- ArkLib side (51a35e41)
#print Extractor.RoundByRound
#print Extractor.Straightline
#print Verifier.KnowledgeStateFunction
#check @Verifier.rbrKnowledgeSoundnessWith
#print Verifier.rbrKnowledgeSoundnessWith
#check @Verifier.rbrKnowledgeSoundness
#check @rbrExtractionFailureEvent
#check @Verifier.knowledgeSoundnessWith
#check @Extractor.RoundByRound.foldPrefix
#check @Extractor.RoundByRound.foldExtractor
#check @Verifier.KnowledgeStateFunction.foldPrefix_mem_of_no_badEvent
#check @Verifier.KnowledgeStateFunction.extractionBadEvent
#check @Verifier.GuardedForm.knowledgeSoundnessWith_of_rbrKnowledgeSoundnessWith
#check @Verifier.badEventState
#check @Verifier.rbrSoundness_of_badEvents
#check @Verifier.stateFunctionOfBadEvents
#check @Verifier.seqCompose_rbrKnowledgeSoundnessWith_of_guarded
#check @Verifier.append_rbrKnowledgeSoundnessWith_of_guarded_first
#check @Extractor.RoundByRound.append_extractMid_seam
#check @Extractor.RoundByRound.ofRelation
#check @Verifier.rbrKnowledgeSoundnessWith_of_two_message

-- Spartan (first-message factorization lead)
#check @Spartan.rbrKnowledgeSoundnessWith
#check @Spartan.knowledgeSoundnessWith
#check @Spartan.knowledgeSoundnessWith_straightlineExtractor
#check @Spartan.straightlineExtractor
#print Spartan.straightlineExtractor
#check @Spartan.foldExtractor_eq_straightlineExtractor
#check @Spartan.firstMessage_type
#check @Spartan.challengeError
#check @Spartan.WitnessAttachment.rbrExtractor
#check @SendSingleWitness.transcriptExtractor
#print SendSingleWitness.transcriptExtractor
#check @SendSingleWitness.Adapter.knowledgeStateFunction

-- Component mathematics usable natively (fixed-prefix probability statements)
#check @RandomEvaluation.prob_answer_eq_zero_le
#check @ToyProblem.Spec.gamma_round_game_bound
#check @ToyProblem.Spec.spotcheck_round_game_bound
#check @ToyProblem.Spec.chooseRelaxedWitness
#check @ProtocolSpec.prEvent_optionT_simulateQ_addLift_getChallenge_bind_some_le

-- Added: fixed-prefix component lemmas cited by the dossier (route R2 reuse candidates)
#check @ToyProblem.gamma_transition_prob_le
#check @ToyProblem.gamma_transition_prob_le_constrained
#check @MvPolynomial.schwartz_zippel_totalDegree
#check @ProximityGap.mcaError_interleaved_eq
#check @CodingTheory.rs_mcaError_le_in_johnson_range
#check @Verifier.GuardedForm.check_and_of_prEvent_pos
#check @Verifier.KnowledgeStateFunction.toStateFunction
#check @Verifier.StateFunction.toKnowledgeStateFunctionOfRel
#check @IOPContract.IOP.KnowledgeSound.pullback
