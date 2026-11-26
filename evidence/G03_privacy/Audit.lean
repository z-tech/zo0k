import Bizook.Capstone.Work.M00
import Bizook.Capstone.Work.M06
import Upstreaming.NovelBasisRank
import Upstreaming.NovelBasisFFT
import Bizook.Proofs.Mask
import Bizook.Model.NovelPadQueries

/-! G03_privacy audit: exact types and axioms of every Lean declaration that PRIVACY.md cites.
Read-only use of existing oleans: `lake env lean evidence/G03_privacy/Audit.lean`.
No new theorem is stated here. -/

-- M00 (integrated): generic uniform-mask laws, contract form
#check @Bizook.Capstone.M00.prob_bijective
#check @Bizook.Capstone.M00.prob_surjective_addHom
#check @Bizook.Capstone.M00.prob_masked_surjective
#check @Bizook.Capstone.M00.prob_joint_mask
#check @Bizook.Capstone.M00.prob_adaptive_joint_mask
#check @Bizook.Capstone.M00.prob_product
#print axioms Bizook.Capstone.M00.prob_bijective
#print axioms Bizook.Capstone.M00.prob_surjective_addHom
#print axioms Bizook.Capstone.M00.prob_masked_surjective
#print axioms Bizook.Capstone.M00.prob_joint_mask
#print axioms Bizook.Capstone.M00.prob_adaptive_joint_mask
#print axioms Bizook.Capstone.M00.prob_product

-- M06 (integrated): finite sequential simulation composition
#check @Bizook.Capstone.M06.prob_view_run_eq
#check @Bizook.Capstone.M06.exists_simulator_of_stagewise
#print axioms Bizook.Capstone.M06.prob_view_run_eq
#print axioms Bizook.Capstone.M06.exists_simulator_of_stagewise

-- Novel-basis pad surjectivity (pad-first = prefix block) and distinct domain points
#check @LinearCodes.NovelBasis.prefix_span_degreeLT
#check @LinearCodes.NovelBasis.prefix_evaluation_surjective
#check @LinearCodes.NovelBasis.encode
#check @LinearCodes.NovelBasis.encode_add
#check @LinearCodes.NovelBasis.basis_zero_bits
#check @LinearCodes.NovelBasis.FFT.affine_domain_injective
#print axioms LinearCodes.NovelBasis.prefix_evaluation_surjective
#print axioms LinearCodes.NovelBasis.encode_add
#print axioms LinearCodes.NovelBasis.FFT.affine_domain_injective

-- Raw (repeated) query tuples, and the high-pad form at L = 0
#check @Bizook.Model.NovelPadQueries.raw_queries_source_independent
#check @Bizook.Model.NovelPadPrivacy.highPad_surjective
#print axioms Bizook.Model.NovelPadQueries.raw_queries_source_independent
#print axioms Bizook.Model.NovelPadPrivacy.highPad_surjective

-- Suffix-selector mask: challenge-free compressed observation
#check @Bizook.Mask.Proofs.compressed_round
#check @Bizook.Mask.Proofs.observation_bijective
#check @Bizook.Mask.Proofs.translated_bijective
#print Bizook.Mask.Targets.compressed_round
#print Bizook.Mask.Targets.observation_bijective
#print axioms Bizook.Mask.Proofs.compressed_round
#print axioms Bizook.Mask.Proofs.observation_bijective
#print axioms Bizook.Mask.Proofs.translated_bijective
