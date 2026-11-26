import Bizook.Capstone.Work.S03

/-! S03 audit: exact elaborated types of the frozen S03 objects and of every S03 declaration, and
their transitive axioms (expected: only propext, Classical.choice, Quot.sound). -/

#check @G06R2.S03.Target
#check @G06R2.LeafCert
#check @G06R2.V02.decl
#check @G06R2.declaredLedger
#check @G06R2.kappaCaseSplit

#check @Bizook.Capstone.S03.IsFrontKind
#check @Bizook.Capstone.S03.levelAt_eq_get
#check @Bizook.Capstone.S03.levelAt_rad_lt
#check @Bizook.Capstone.S03.agree_ratio_le
#check @Bizook.Capstone.S03.agree_pow_le
#check @Bizook.Capstone.S03.switchRow_le
#check @Bizook.Capstone.S03.caseSplit_le_profile
#check @Bizook.Capstone.S03.leaf_lam
#check @Bizook.Capstone.S03.leaf_eta
#check @Bizook.Capstone.S03.leaf_fold
#check @Bizook.Capstone.S03.leaf_switch
#check @Bizook.Capstone.S03.leaf_gamma
#check @Bizook.Capstone.S03.leaf_term
#check @Bizook.Capstone.S03.leafCert_of_caseSplit
#check @Bizook.Capstone.S03.roundKind_not_front
#check @Bizook.Capstone.S03.target_of_dom
#check @Bizook.Capstone.S03.target
#check @Bizook.Capstone.S03.target_of_decl
#check @Bizook.Capstone.S03.target_v02a
#check @Bizook.Capstone.S03.target_caseSplit
#check @Bizook.Capstone.S03.target_field128
#check @Bizook.Capstone.S03.cert_lam
#check @Bizook.Capstone.S03.cert_eta
#check @Bizook.Capstone.S03.cert_fold
#check @Bizook.Capstone.S03.cert_switch
#check @Bizook.Capstone.S03.cert_gamma
#check @Bizook.Capstone.S03.cert_term
#check @Bizook.Capstone.S03.cert_lam_declared
#check @Bizook.Capstone.S03.cert_eta_declared
#check @Bizook.Capstone.S03.cert_fold_declared
#check @Bizook.Capstone.S03.cert_switch_declared
#check @Bizook.Capstone.S03.cert_gamma_declared
#check @Bizook.Capstone.S03.cert_term_declared
#check @Bizook.Capstone.S03.lam_row_zero_false

#print axioms Bizook.Capstone.S03.IsFrontKind
#print axioms Bizook.Capstone.S03.levelAt_eq_get
#print axioms Bizook.Capstone.S03.levelAt_rad_lt
#print axioms Bizook.Capstone.S03.agree_ratio_le
#print axioms Bizook.Capstone.S03.agree_pow_le
#print axioms Bizook.Capstone.S03.switchRow_le
#print axioms Bizook.Capstone.S03.caseSplit_le_profile
#print axioms Bizook.Capstone.S03.leaf_lam
#print axioms Bizook.Capstone.S03.leaf_eta
#print axioms Bizook.Capstone.S03.leaf_fold
#print axioms Bizook.Capstone.S03.leaf_switch
#print axioms Bizook.Capstone.S03.leaf_gamma
#print axioms Bizook.Capstone.S03.leaf_term
#print axioms Bizook.Capstone.S03.leafCert_of_caseSplit
#print axioms Bizook.Capstone.S03.roundKind_not_front
#print axioms Bizook.Capstone.S03.target_of_dom
#print axioms Bizook.Capstone.S03.target
#print axioms Bizook.Capstone.S03.target_of_decl
#print axioms Bizook.Capstone.S03.target_v02a
#print axioms Bizook.Capstone.S03.target_caseSplit
#print axioms Bizook.Capstone.S03.target_field128
#print axioms Bizook.Capstone.S03.cert_lam
#print axioms Bizook.Capstone.S03.cert_eta
#print axioms Bizook.Capstone.S03.cert_fold
#print axioms Bizook.Capstone.S03.cert_switch
#print axioms Bizook.Capstone.S03.cert_gamma
#print axioms Bizook.Capstone.S03.cert_term
#print axioms Bizook.Capstone.S03.cert_lam_declared
#print axioms Bizook.Capstone.S03.cert_eta_declared
#print axioms Bizook.Capstone.S03.cert_fold_declared
#print axioms Bizook.Capstone.S03.cert_switch_declared
#print axioms Bizook.Capstone.S03.cert_gamma_declared
#print axioms Bizook.Capstone.S03.cert_term_declared
#print axioms Bizook.Capstone.S03.lam_row_zero_false
