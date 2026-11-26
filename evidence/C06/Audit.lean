import Bizook.Capstone.Work.C06

/-! C06 audit: exact types and transitive axioms of every C06 declaration, plus the reused
integrated theorems. -/

#check @Bizook.Capstone.C06.prob_mono
#check @Bizook.Capstone.C06.prob_of_never
#check @Bizook.Capstone.C06.foldCols_eq_line
#check @Bizook.Capstone.C06.fold_holds
#check @Bizook.Capstone.C06.prob_fold_le
#check @Bizook.Capstone.C06.switchAfter_iff_affine
#check @Bizook.Capstone.C06.card_zero_eq_agree
#check @Bizook.Capstone.C06.switchBound_nonneg
#check @Bizook.Capstone.C06.switch_holds
#check @Bizook.Capstone.C06.gamma_holds
#check @Bizook.Capstone.C06.prob_gamma_le
#check @Bizook.Capstone.C06.termBound_nonneg
#check @Bizook.Capstone.C06.term_holds
#check @Bizook.Capstone.C06.target
#check @Bizook.Capstone.C06.target_field128
#check @Bizook.Capstone.C06.codeAt_U_iff
#check @Bizook.Capstone.C06.codeAt_CA_iff
#check @Bizook.Capstone.C06.last_mem
#check @Bizook.Capstone.C06.premises_of_codeHyps
#check @Bizook.Capstone.C06.condProb_fold_le
#check @Bizook.Capstone.C06.condProb_switch_le
#check @Bizook.Capstone.C06.condProb_gamma_le
#check @Bizook.Capstone.C06.condProb_term_le

#print axioms Bizook.Capstone.C06.prob_mono
#print axioms Bizook.Capstone.C06.prob_of_never
#print axioms Bizook.Capstone.C06.foldCols_eq_line
#print axioms Bizook.Capstone.C06.fold_holds
#print axioms Bizook.Capstone.C06.prob_fold_le
#print axioms Bizook.Capstone.C06.switchAfter_iff_affine
#print axioms Bizook.Capstone.C06.card_zero_eq_agree
#print axioms Bizook.Capstone.C06.switchBound_nonneg
#print axioms Bizook.Capstone.C06.switch_holds
#print axioms Bizook.Capstone.C06.gamma_holds
#print axioms Bizook.Capstone.C06.prob_gamma_le
#print axioms Bizook.Capstone.C06.termBound_nonneg
#print axioms Bizook.Capstone.C06.term_holds
#print axioms Bizook.Capstone.C06.target
#print axioms Bizook.Capstone.C06.target_field128
#print axioms Bizook.Capstone.C06.codeAt_U_iff
#print axioms Bizook.Capstone.C06.codeAt_CA_iff
#print axioms Bizook.Capstone.C06.last_mem
#print axioms Bizook.Capstone.C06.premises_of_codeHyps
#print axioms Bizook.Capstone.C06.condProb_fold_le
#print axioms Bizook.Capstone.C06.condProb_switch_le
#print axioms Bizook.Capstone.C06.condProb_gamma_le
#print axioms Bizook.Capstone.C06.condProb_term_le

-- reused integrated theorems
#check @Bizook.Capstone.C05.foldFar_holds
#check @Bizook.Capstone.C05.foldClose_holds
#check @Bizook.Capstone.C05.switchNone_holds
#check @Bizook.Capstone.C05.switchAfter_iff_pair
#check @Bizook.Capstone.C05.pair_kernel_split
#check @Bizook.Capstone.C05.gammaRoot_holds
#check @Bizook.Capstone.C05.termIncl_holds
#check @Bizook.Capstone.C02.unique
#check @Bizook.Capstone.R06.foldRoot_holds
#check @Bizook.Capstone.R06.prob_le_of_card
#check @Bizook.Capstone.C04.prob_zeta_eq
#check @Bizook.Capstone.C04.prob_zeta_le
#check @Bizook.Capstone.C04.termCoord
#check @Bizook.Capstone.I01.condProb_triple_le_of_fiber
#check @Bizook.Capstone.I00.prob_eq_zero_iff
#check @Bizook.Capstone.F04.stepAdm
#check @Bizook.Bsm2.close_iff_agree
#print axioms Bizook.Capstone.C05.foldFar_holds
#print axioms Bizook.Capstone.C05.foldClose_holds
#print axioms Bizook.Capstone.C05.switchNone_holds
#print axioms Bizook.Capstone.C05.switchAfter_iff_pair
#print axioms Bizook.Capstone.C05.pair_kernel_split
#print axioms Bizook.Capstone.C05.gammaRoot_holds
#print axioms Bizook.Capstone.C05.termIncl_holds
#print axioms Bizook.Capstone.C02.unique
#print axioms Bizook.Capstone.R06.foldRoot_holds
#print axioms Bizook.Capstone.R06.prob_le_of_card
#print axioms Bizook.Capstone.C04.prob_zeta_eq
#print axioms Bizook.Capstone.C04.prob_zeta_le
#print axioms Bizook.Capstone.C04.termCoord
#print axioms Bizook.Capstone.I01.condProb_triple_le_of_fiber
#print axioms Bizook.Capstone.I00.prob_eq_zero_iff
#print axioms Bizook.Capstone.F04.stepAdm
#print axioms Bizook.Bsm2.close_iff_agree
