import Bizook.Capstone.Work.C07

/-! C07 audit: exact types and transitive axioms of every declaration in Bizook/Capstone/Work/C07.lean
(plus the frozen targets and the ArkLib decoder/solver used). -/

#check @G06R2.C07.DC
#check @G06R2.C07.Target
#check @G06R2.RS.C07
#check @BerlekampWelch.decoder
#check @BerlekampWelch.decoder_eq_some
#print linsolve

#check @Bizook.Capstone.C07.triCoeffs
#check @Bizook.Capstone.C07.triCoeffs_succ
#check @Bizook.Capstone.C07.sum_mem_degreeLT
#check @Bizook.Capstone.C07.triCoeffs_sum
#check @Bizook.Capstone.C07.sum_triCoeffs
#check @Bizook.Capstone.C07.novelCoeffs
#check @Bizook.Capstone.C07.basis_triangular
#check @Bizook.Capstone.C07.novelCoeffs_msgPoly
#check @Bizook.Capstone.C07.msgPoly_novelCoeffs
#check @Bizook.Capstone.C07.colDist_eq_hammingDist
#check @Bizook.Capstone.C07.dc_unique
#check @Bizook.Capstone.C07.colDist_le_of_close
#check @Bizook.Capstone.C07.decAll_of_close
#check @Bizook.Capstone.C07.close_of_decSpec_some
#check @Bizook.Capstone.C07.decAll_of_decSpec_some
#check @Bizook.Capstone.C07.close_one_iff
#check @Bizook.Capstone.C07.eq_decSpec_of_dc
#check @Bizook.Capstone.C07.colDom
#check @Bizook.Capstone.C07.bwDecCol
#check @Bizook.Capstone.C07.bwDecCol_eq_some_iff_decoder
#check @Bizook.Capstone.C07.enc_eq_eval_comp
#check @Bizook.Capstone.C07.colDom_injective
#check @Bizook.Capstone.C07.bwDecCol_dc
#check @Bizook.Capstone.C07.bwDecCol_sound
#check @Bizook.Capstone.C07.bwDecCol_eq_some_iff
#check @Bizook.Capstone.C07.bwDecCol_eq_none_iff
#check @Bizook.Capstone.C07.bwDecCol_eq_decSpec
#check @Bizook.Capstone.C07.decColRS
#check @Bizook.Capstone.C07.decColRS_def
#check @Bizook.Capstone.C07.level0_rsLevel
#check @Bizook.Capstone.C07.level0_O1
#check @Bizook.Capstone.C07.rs_c07
#check @Bizook.Capstone.C07.c07_target
#check @Bizook.Capstone.C07.decColRS_eq_some_iff
#check @Bizook.Capstone.C07.decColRS_eq_none_iff
#check @Bizook.Capstone.C07.decColRS_eq_decSpec
#check @Bizook.Capstone.C07.decAll_decColRS_of_decSpec
#check @Bizook.Capstone.C07.SolverSpec
#check @Bizook.Capstone.C07.decoderWith
#check @Bizook.Capstone.C07.decoderWith_linsolve
#check @Bizook.Capstone.C07.linsolve_spec
#check @Bizook.Capstone.C07.hammingDist_le_of_decoderWith_eq_some
#check @Bizook.Capstone.C07.decoderWith_eq_some
#check @Bizook.Capstone.C07.bwDecColWith
#check @Bizook.Capstone.C07.bwDecColWith_linsolve
#check @Bizook.Capstone.C07.bwDecColWith_eq_some_iff_decoder
#check @Bizook.Capstone.C07.bwDecColWith_dc
#check @Bizook.Capstone.C07.bwDecColWith_sound

#print axioms Bizook.Capstone.C07.triCoeffs
#print axioms Bizook.Capstone.C07.triCoeffs_succ
#print axioms Bizook.Capstone.C07.sum_mem_degreeLT
#print axioms Bizook.Capstone.C07.triCoeffs_sum
#print axioms Bizook.Capstone.C07.sum_triCoeffs
#print axioms Bizook.Capstone.C07.novelCoeffs
#print axioms Bizook.Capstone.C07.basis_triangular
#print axioms Bizook.Capstone.C07.novelCoeffs_msgPoly
#print axioms Bizook.Capstone.C07.msgPoly_novelCoeffs
#print axioms Bizook.Capstone.C07.colDist_eq_hammingDist
#print axioms Bizook.Capstone.C07.dc_unique
#print axioms Bizook.Capstone.C07.colDist_le_of_close
#print axioms Bizook.Capstone.C07.decAll_of_close
#print axioms Bizook.Capstone.C07.close_of_decSpec_some
#print axioms Bizook.Capstone.C07.decAll_of_decSpec_some
#print axioms Bizook.Capstone.C07.close_one_iff
#print axioms Bizook.Capstone.C07.eq_decSpec_of_dc
#print axioms Bizook.Capstone.C07.colDom
#print axioms Bizook.Capstone.C07.bwDecCol
#print axioms Bizook.Capstone.C07.bwDecCol_eq_some_iff_decoder
#print axioms Bizook.Capstone.C07.enc_eq_eval_comp
#print axioms Bizook.Capstone.C07.colDom_injective
#print axioms Bizook.Capstone.C07.bwDecCol_dc
#print axioms Bizook.Capstone.C07.bwDecCol_sound
#print axioms Bizook.Capstone.C07.bwDecCol_eq_some_iff
#print axioms Bizook.Capstone.C07.bwDecCol_eq_none_iff
#print axioms Bizook.Capstone.C07.bwDecCol_eq_decSpec
#print axioms Bizook.Capstone.C07.decColRS
#print axioms Bizook.Capstone.C07.decColRS_def
#print axioms Bizook.Capstone.C07.level0_rsLevel
#print axioms Bizook.Capstone.C07.level0_O1
#print axioms Bizook.Capstone.C07.rs_c07
#print axioms Bizook.Capstone.C07.c07_target
#print axioms Bizook.Capstone.C07.decColRS_eq_some_iff
#print axioms Bizook.Capstone.C07.decColRS_eq_none_iff
#print axioms Bizook.Capstone.C07.decColRS_eq_decSpec
#print axioms Bizook.Capstone.C07.decAll_decColRS_of_decSpec
#print axioms Bizook.Capstone.C07.SolverSpec
#print axioms Bizook.Capstone.C07.decoderWith
#print axioms Bizook.Capstone.C07.decoderWith_linsolve
#print axioms Bizook.Capstone.C07.linsolve_spec
#print axioms Bizook.Capstone.C07.hammingDist_le_of_decoderWith_eq_some
#print axioms Bizook.Capstone.C07.decoderWith_eq_some
#print axioms Bizook.Capstone.C07.bwDecColWith
#print axioms Bizook.Capstone.C07.bwDecColWith_linsolve
#print axioms Bizook.Capstone.C07.bwDecColWith_eq_some_iff_decoder
#print axioms Bizook.Capstone.C07.bwDecColWith_dc
#print axioms Bizook.Capstone.C07.bwDecColWith_sound
#print axioms BerlekampWelch.decoder
#print axioms BerlekampWelch.decoder_eq_some
