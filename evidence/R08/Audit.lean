import Bizook.Capstone.Work.R08

/-! R08 axiom audit (transitive). Expected: [propext, Classical.choice, Quot.sound] only. -/

#check @G06R2.R08.Target
#check @G06R2.R08.lam
#check @G06R2.R08.eta
#check @Bizook.Capstone.R08.BatchRoots.batchPoly
#check @Bizook.Capstone.R08.BatchRoots.batchPoly_eval
#check @Bizook.Capstone.R08.BatchRoots.batchPoly_coeff
#check @Bizook.Capstone.R08.BatchRoots.batchPoly_ne_zero
#check @Bizook.Capstone.R08.BatchRoots.batchPoly_natDegree_le
#check @Bizook.Capstone.R08.BatchRoots.card_batch_le
#check @Bizook.Capstone.R08.BatchRoots.quadPoly
#check @Bizook.Capstone.R08.BatchRoots.quadPoly_eval
#check @Bizook.Capstone.R08.BatchRoots.quadPoly_natDegree_le
#check @Bizook.Capstone.R08.BatchRoots.quadPoly_ne_zero
#check @Bizook.Capstone.R08.BatchRoots.card_quad_le
#check @Bizook.Capstone.R08.BatchRoots.ratio_batch_le
#check @Bizook.Capstone.R08.BatchRoots.condRatio_batch_le
#check @Bizook.Capstone.R08.prob_le_of_card
#check @Bizook.Capstone.R08.lamC0
#check @Bizook.Capstone.R08.lamC1
#check @Bizook.Capstone.R08.lamC2
#check @Bizook.Capstone.R08.lamPoly
#check @Bizook.Capstone.R08.lamPoly_eval
#check @Bizook.Capstone.R08.lamPoly_natDegree_le
#check @Bizook.Capstone.R08.lamC2_eq
#check @Bizook.Capstone.R08.lamC2_ne_zero
#check @Bizook.Capstone.R08.lamPoly_ne_zero
#check @Bizook.Capstone.R08.card_lam_le
#check @Bizook.Capstone.R08.lam_holds
#check @Bizook.Capstone.R08.etaPoly
#check @Bizook.Capstone.R08.etaPoly_natDegree_le
#check @Bizook.Capstone.R08.etaPoly_eta
#check @Bizook.Capstone.R08.eL_ne_zero
#check @Bizook.Capstone.R08.etaPoly_ne_zero
#check @Bizook.Capstone.R08.batched_iff
#check @Bizook.Capstone.R08.card_eta_le
#check @Bizook.Capstone.R08.eta_holds
#check @Bizook.Capstone.R08.target
#check @Bizook.Capstone.R08.target_field128
#check @Bizook.Capstone.R08.condProb_lam_le
#check @Bizook.Capstone.R08.condProb_eta_le

#print axioms Bizook.Capstone.R08.BatchRoots.batchPoly
#print axioms Bizook.Capstone.R08.BatchRoots.batchPoly_eval
#print axioms Bizook.Capstone.R08.BatchRoots.batchPoly_coeff
#print axioms Bizook.Capstone.R08.BatchRoots.batchPoly_ne_zero
#print axioms Bizook.Capstone.R08.BatchRoots.batchPoly_natDegree_le
#print axioms Bizook.Capstone.R08.BatchRoots.card_batch_le
#print axioms Bizook.Capstone.R08.BatchRoots.quadPoly
#print axioms Bizook.Capstone.R08.BatchRoots.quadPoly_eval
#print axioms Bizook.Capstone.R08.BatchRoots.quadPoly_natDegree_le
#print axioms Bizook.Capstone.R08.BatchRoots.quadPoly_ne_zero
#print axioms Bizook.Capstone.R08.BatchRoots.card_quad_le
#print axioms Bizook.Capstone.R08.BatchRoots.ratio_batch_le
#print axioms Bizook.Capstone.R08.BatchRoots.condRatio_batch_le
#print axioms Bizook.Capstone.R08.prob_le_of_card
#print axioms Bizook.Capstone.R08.lamC0
#print axioms Bizook.Capstone.R08.lamC1
#print axioms Bizook.Capstone.R08.lamC2
#print axioms Bizook.Capstone.R08.lamPoly
#print axioms Bizook.Capstone.R08.lamPoly_eval
#print axioms Bizook.Capstone.R08.lamPoly_natDegree_le
#print axioms Bizook.Capstone.R08.lamC2_eq
#print axioms Bizook.Capstone.R08.lamC2_ne_zero
#print axioms Bizook.Capstone.R08.lamPoly_ne_zero
#print axioms Bizook.Capstone.R08.card_lam_le
#print axioms Bizook.Capstone.R08.lam_holds
#print axioms Bizook.Capstone.R08.etaPoly
#print axioms Bizook.Capstone.R08.etaPoly_natDegree_le
#print axioms Bizook.Capstone.R08.etaPoly_eta
#print axioms Bizook.Capstone.R08.eL_ne_zero
#print axioms Bizook.Capstone.R08.etaPoly_ne_zero
#print axioms Bizook.Capstone.R08.batched_iff
#print axioms Bizook.Capstone.R08.card_eta_le
#print axioms Bizook.Capstone.R08.eta_holds
#print axioms Bizook.Capstone.R08.target
#print axioms Bizook.Capstone.R08.target_field128
#print axioms Bizook.Capstone.R08.condProb_lam_le
#print axioms Bizook.Capstone.R08.condProb_eta_le
