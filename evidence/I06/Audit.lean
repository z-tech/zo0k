import Bizook.Capstone.Work.I06

/-! I06 audit: frozen signatures (TargetsRev2 rev 7; the I06 namespace is byte-identical to rev 6),
every delivered declaration's type, transitive axioms. -/

#check @G06R2.I06.Target
#check @G06R2.I06.Round1
#check @G06R2.I06.RoundStep
#print G06R2.I06.Target
#print G06R2.I06.Round1
#print G06R2.I06.RoundStep

#check @Bizook.Capstone.I06.Agree
#check @Bizook.Capstone.I06.Agree.mono
#check @Bizook.Capstone.I06.Agree.symm
#check @Bizook.Capstone.I06.stageBase_ge
#check @Bizook.Capstone.I06.foldIdx_pos
#check @Bizook.Capstone.I06.foldIdx_mono
#check @Bizook.Capstone.I06.switchIdx_eq
#check @Bizook.Capstone.I06.switchIdx_pos
#check @Bizook.Capstone.I06.stageBase_mono
#check @Bizook.Capstone.I06.switchIdx_le_stageBase
#check @Bizook.Capstone.I06.blindIdx_eq_last
#check @Bizook.Capstone.I06.W1w_eq
#check @Bizook.Capstone.I06.D1_eq
#check @Bizook.Capstone.I06.W2w_eq
#check @Bizook.Capstone.I06.D2_eq
#check @Bizook.Capstone.I06.eps_eq
#check @Bizook.Capstone.I06.muT_eq
#check @Bizook.Capstone.I06.alpha_eq
#check @Bizook.Capstone.I06.fmsg_eq
#check @Bizook.Capstone.I06.frontR_eq
#check @Bizook.Capstone.I06.Qp_eq
#check @Bizook.Capstone.I06.pub_eq
#check @Bizook.Capstone.I06.PhiLam_congr
#check @Bizook.Capstone.I06.PhiLam_eq
#check @Bizook.Capstone.I06.theta_eq
#check @Bizook.Capstone.I06.foldMsg_eq
#check @Bizook.Capstone.I06.foldsN_congr'
#check @Bizook.Capstone.I06.kerAt_eq
#check @Bizook.Capstone.I06.wordAt_eq
#check @Bizook.Capstone.I06.runAt_eq
#check @Bizook.Capstone.I06.thetaList_eq
#check @Bizook.Capstone.I06.foldClaim_iff
#check @Bizook.Capstone.I06.thetaVec_eq
#check @Bizook.Capstone.I06.σ2End_eq
#check @Bizook.Capstone.I06.kEnd_eq
#check @Bizook.Capstone.I06.FEnd_eq
#check @Bizook.Capstone.I06.runEnd_eq
#check @Bizook.Capstone.I06.swChal_eq
#check @Bizook.Capstone.I06.switchStep_eq
#check @Bizook.Capstone.I06.start0_eq
#check @Bizook.Capstone.I06.stageIn_eq
#check @Bizook.Capstone.I06.stageIn_eq_of
#check @Bizook.Capstone.I06.switchClaim_iff
#check @Bizook.Capstone.I06.frontClaim_iff
#check @Bizook.Capstone.I06.lamClaim_iff
#check @Bizook.Capstone.I06.gammaClaim_iff
#check @Bizook.Capstone.I06.Dcl
#check @Bizook.Capstone.I06.Dcl_iff
#check @Bizook.Capstone.I06.claim_of_Dcl
#check @Bizook.Capstone.I06.claim_of_Dcl'
#check @Bizook.Capstone.I06.not_stageEnd
#check @Bizook.Capstone.I06.DClaim_width
#check @Bizook.Capstone.I06.fixView
#check @Bizook.Capstone.I06.trunc_sw
#check @Bizook.Capstone.I06.agree_full
#check @Bizook.Capstone.I06.cell_full
#check @Bizook.Capstone.I06.agree_prev
#check @Bizook.Capstone.I06.fch_full
#check @Bizook.Capstone.I06.sw_full
#check @Bizook.Capstone.I06.prev_not
#check @Bizook.Capstone.I06.next_claim
#check @Bizook.Capstone.I06.field_equiv
#check @Bizook.Capstone.I06.switch_equiv
#check @Bizook.Capstone.I06.term_equiv
#check @Bizook.Capstone.I06.reidx
#check @Bizook.Capstone.I06.cast_seq
#check @Bizook.Capstone.I06.viewOf_reidx
#check @Bizook.Capstone.I06.chalAt_reidx_last
#check @Bizook.Capstone.I06.chain_term
#check @Bizook.Capstone.I06.prob_le_via
#check @Bizook.Capstone.I06.blind_lt_rounds
#check @Bizook.Capstone.I06.front_lt_rounds
#check @Bizook.Capstone.I06.fold_lt_blind
#check @Bizook.Capstone.I06.step_lam
#check @Bizook.Capstone.I06.step_eta
#check @Bizook.Capstone.I06.step_fold
#check @Bizook.Capstone.I06.step_switch
#check @Bizook.Capstone.I06.step_gamma
#check @Bizook.Capstone.I06.step_term
#check @Bizook.Capstone.I06.roundSteps_back
#check @Bizook.Capstone.I06.target_of_dom
#check @Bizook.Capstone.I06.dom_declared
#check @Bizook.Capstone.I06.target
#check @Bizook.Capstone.I06.target_v02a
#check @Bizook.Capstone.I06.target_of_decl
#check @Bizook.Capstone.I06.target_caseSplit
#check @Bizook.Capstone.I06.admParams
#check @Bizook.Capstone.I06.target_adm
#check @Bizook.Capstone.I06.target_adm_of_dom
#check @Bizook.Capstone.I06.target_model
#check @Bizook.Capstone.I06.caseSplit_nonneg
#check @Bizook.Capstone.I06.condProb_step
#check @Bizook.Capstone.I06.declared_nonneg
#check @Bizook.Capstone.I06.i07_premises
#check @Bizook.Capstone.I06.ceChal
#check @Bizook.Capstone.I06.ce_maskSum
#check @Bizook.Capstone.I06.ce_front
#check @Bizook.Capstone.I06.cePf
#check @Bizook.Capstone.I06.ceRho
#check @Bizook.Capstone.I06.cell_ce
#check @Bizook.Capstone.I06.cell_ce_two
#check @Bizook.Capstone.I06.frontRun_ones
#check @Bizook.Capstone.I06.decSpec_zero
#check @Bizook.Capstone.I06.msgCell_zero
#check @Bizook.Capstone.I06.frontMask_zero
#check @Bizook.Capstone.I06.PhiLam_zero
#check @Bizook.Capstone.I06.prob_pos_of
#check @Bizook.Capstone.I06.not_roundStep_lam_zero
#check @Bizook.Capstone.I06.not_target_zero
#check @Bizook.Capstone.I06.codeK0
#check @Bizook.Capstone.I06.CA_card
#check @Bizook.Capstone.I06.bId
#check @Bizook.Capstone.I06.codeId
#check @Bizook.Capstone.I06.shBad
#check @Bizook.Capstone.I06.ell_zero
#check @Bizook.Capstone.I06.not_levelAdm_shBad
#check @Bizook.Capstone.I06.not_adm_shBad
#check @Bizook.Capstone.I06.caAll
#check @Bizook.Capstone.I06.codeHyps_shBad
#check @Bizook.Capstone.I06.decColBad
#check @Bizook.Capstone.I06.dc_shBad
#check @Bizook.Capstone.I06.declared_switch_neg
#check @Bizook.Capstone.I06.not_target_declared_nonadm

#print axioms Bizook.Capstone.I06.Agree
#print axioms Bizook.Capstone.I06.Agree.mono
#print axioms Bizook.Capstone.I06.Agree.symm
#print axioms Bizook.Capstone.I06.stageBase_ge
#print axioms Bizook.Capstone.I06.foldIdx_pos
#print axioms Bizook.Capstone.I06.foldIdx_mono
#print axioms Bizook.Capstone.I06.switchIdx_eq
#print axioms Bizook.Capstone.I06.switchIdx_pos
#print axioms Bizook.Capstone.I06.stageBase_mono
#print axioms Bizook.Capstone.I06.switchIdx_le_stageBase
#print axioms Bizook.Capstone.I06.blindIdx_eq_last
#print axioms Bizook.Capstone.I06.W1w_eq
#print axioms Bizook.Capstone.I06.D1_eq
#print axioms Bizook.Capstone.I06.W2w_eq
#print axioms Bizook.Capstone.I06.D2_eq
#print axioms Bizook.Capstone.I06.eps_eq
#print axioms Bizook.Capstone.I06.muT_eq
#print axioms Bizook.Capstone.I06.alpha_eq
#print axioms Bizook.Capstone.I06.fmsg_eq
#print axioms Bizook.Capstone.I06.frontR_eq
#print axioms Bizook.Capstone.I06.Qp_eq
#print axioms Bizook.Capstone.I06.pub_eq
#print axioms Bizook.Capstone.I06.PhiLam_congr
#print axioms Bizook.Capstone.I06.PhiLam_eq
#print axioms Bizook.Capstone.I06.theta_eq
#print axioms Bizook.Capstone.I06.foldMsg_eq
#print axioms Bizook.Capstone.I06.foldsN_congr'
#print axioms Bizook.Capstone.I06.kerAt_eq
#print axioms Bizook.Capstone.I06.wordAt_eq
#print axioms Bizook.Capstone.I06.runAt_eq
#print axioms Bizook.Capstone.I06.thetaList_eq
#print axioms Bizook.Capstone.I06.foldClaim_iff
#print axioms Bizook.Capstone.I06.thetaVec_eq
#print axioms Bizook.Capstone.I06.σ2End_eq
#print axioms Bizook.Capstone.I06.kEnd_eq
#print axioms Bizook.Capstone.I06.FEnd_eq
#print axioms Bizook.Capstone.I06.runEnd_eq
#print axioms Bizook.Capstone.I06.swChal_eq
#print axioms Bizook.Capstone.I06.switchStep_eq
#print axioms Bizook.Capstone.I06.start0_eq
#print axioms Bizook.Capstone.I06.stageIn_eq
#print axioms Bizook.Capstone.I06.stageIn_eq_of
#print axioms Bizook.Capstone.I06.switchClaim_iff
#print axioms Bizook.Capstone.I06.frontClaim_iff
#print axioms Bizook.Capstone.I06.lamClaim_iff
#print axioms Bizook.Capstone.I06.gammaClaim_iff
#print axioms Bizook.Capstone.I06.Dcl
#print axioms Bizook.Capstone.I06.Dcl_iff
#print axioms Bizook.Capstone.I06.claim_of_Dcl
#print axioms Bizook.Capstone.I06.claim_of_Dcl'
#print axioms Bizook.Capstone.I06.not_stageEnd
#print axioms Bizook.Capstone.I06.DClaim_width
#print axioms Bizook.Capstone.I06.fixView
#print axioms Bizook.Capstone.I06.trunc_sw
#print axioms Bizook.Capstone.I06.agree_full
#print axioms Bizook.Capstone.I06.cell_full
#print axioms Bizook.Capstone.I06.agree_prev
#print axioms Bizook.Capstone.I06.fch_full
#print axioms Bizook.Capstone.I06.sw_full
#print axioms Bizook.Capstone.I06.prev_not
#print axioms Bizook.Capstone.I06.next_claim
#print axioms Bizook.Capstone.I06.field_equiv
#print axioms Bizook.Capstone.I06.switch_equiv
#print axioms Bizook.Capstone.I06.term_equiv
#print axioms Bizook.Capstone.I06.reidx
#print axioms Bizook.Capstone.I06.cast_seq
#print axioms Bizook.Capstone.I06.viewOf_reidx
#print axioms Bizook.Capstone.I06.chalAt_reidx_last
#print axioms Bizook.Capstone.I06.chain_term
#print axioms Bizook.Capstone.I06.prob_le_via
#print axioms Bizook.Capstone.I06.blind_lt_rounds
#print axioms Bizook.Capstone.I06.front_lt_rounds
#print axioms Bizook.Capstone.I06.fold_lt_blind
#print axioms Bizook.Capstone.I06.step_lam
#print axioms Bizook.Capstone.I06.step_eta
#print axioms Bizook.Capstone.I06.step_fold
#print axioms Bizook.Capstone.I06.step_switch
#print axioms Bizook.Capstone.I06.step_gamma
#print axioms Bizook.Capstone.I06.step_term
#print axioms Bizook.Capstone.I06.roundSteps_back
#print axioms Bizook.Capstone.I06.target_of_dom
#print axioms Bizook.Capstone.I06.dom_declared
#print axioms Bizook.Capstone.I06.target
#print axioms Bizook.Capstone.I06.target_v02a
#print axioms Bizook.Capstone.I06.target_of_decl
#print axioms Bizook.Capstone.I06.target_caseSplit
#print axioms Bizook.Capstone.I06.admParams
#print axioms Bizook.Capstone.I06.target_adm
#print axioms Bizook.Capstone.I06.target_adm_of_dom
#print axioms Bizook.Capstone.I06.target_model
#print axioms Bizook.Capstone.I06.caseSplit_nonneg
#print axioms Bizook.Capstone.I06.condProb_step
#print axioms Bizook.Capstone.I06.declared_nonneg
#print axioms Bizook.Capstone.I06.i07_premises
#print axioms Bizook.Capstone.I06.ceChal
#print axioms Bizook.Capstone.I06.ce_maskSum
#print axioms Bizook.Capstone.I06.ce_front
#print axioms Bizook.Capstone.I06.cePf
#print axioms Bizook.Capstone.I06.ceRho
#print axioms Bizook.Capstone.I06.cell_ce
#print axioms Bizook.Capstone.I06.cell_ce_two
#print axioms Bizook.Capstone.I06.frontRun_ones
#print axioms Bizook.Capstone.I06.decSpec_zero
#print axioms Bizook.Capstone.I06.msgCell_zero
#print axioms Bizook.Capstone.I06.frontMask_zero
#print axioms Bizook.Capstone.I06.PhiLam_zero
#print axioms Bizook.Capstone.I06.prob_pos_of
#print axioms Bizook.Capstone.I06.not_roundStep_lam_zero
#print axioms Bizook.Capstone.I06.not_target_zero
#print axioms Bizook.Capstone.I06.codeK0
#print axioms Bizook.Capstone.I06.CA_card
#print axioms Bizook.Capstone.I06.bId
#print axioms Bizook.Capstone.I06.codeId
#print axioms Bizook.Capstone.I06.shBad
#print axioms Bizook.Capstone.I06.ell_zero
#print axioms Bizook.Capstone.I06.not_levelAdm_shBad
#print axioms Bizook.Capstone.I06.not_adm_shBad
#print axioms Bizook.Capstone.I06.caAll
#print axioms Bizook.Capstone.I06.codeHyps_shBad
#print axioms Bizook.Capstone.I06.decColBad
#print axioms Bizook.Capstone.I06.dc_shBad
#print axioms Bizook.Capstone.I06.declared_switch_neg
#print axioms Bizook.Capstone.I06.not_target_declared_nonadm
