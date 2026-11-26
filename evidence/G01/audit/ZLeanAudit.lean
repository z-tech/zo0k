/- G01 audit: z-lean (package `sumcheck`, rev d6202f1fd5d51d001158313e20a66bc26a0be414).
   Classic (non-module) file so #print axioms sees full proof bodies. -/
import SumcheckProtocol.Properties.Theorems.Completeness
import SumcheckProtocol.Properties.Theorems.Soundness
import LinearCodes.MCA.Case2Capstone
import LinearCodes.MCA.RS.MCABound

set_option pp.proofs false

#check @perfect_completeness
#print axioms perfect_completeness
#check @soundness_per_round
#print axioms soundness_per_round
#check @soundness_k
#print axioms soundness_k
#check @soundness
#print axioms soundness
#check @soundness_dishonest
#print axioms soundness_dishonest
#check @LinearCodes.MCA_unique_decoding_bound
#print axioms LinearCodes.MCA_unique_decoding_bound
#check @LinearCodes.rs_MCA_list_decoding_bound
#print axioms LinearCodes.rs_MCA_list_decoding_bound
#check @LinearCodes.rs_MCA_caseA
#print axioms LinearCodes.rs_MCA_caseA
-- definitions the statements depend on
#print probOverChallenges
#print soundnessError
#print LinearCodes.seedProb
