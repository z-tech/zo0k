import Bizook.Capstone.Work.V02

/-! V02 audit: exact types of the frozen V02 targets and of every V02 declaration, and their
transitive axioms. -/

set_option pp.proofs false

#check @G06R2.V02.decl
#check @G06R2.V02.dom
#check @G06R2.V02.just
#check @G06R2.V02.nonneg
#check @G06R2.V02.Target
#check @G06R2.V03.sumEq
#check @G06R2.declaredLedger
#print G06R2.V02.Target
#print G06R2.V03.sumEq

#check @Bizook.Capstone.V02.decl
#check @Bizook.Capstone.V02.decl_v02a
#check @Bizook.Capstone.V02.dom
#check @Bizook.Capstone.V02.profile_nonneg
#check @Bizook.Capstone.V02.nonneg
#check @Bizook.Capstone.V02.just
#check @Bizook.Capstone.V02.stmt_indep
#check @Bizook.Capstone.V02.just_declared
#check @Bizook.Capstone.V02.target
#check @Bizook.Capstone.V02.target_v02a
#check @Bizook.Capstone.V02.target_of_decl
#check @Bizook.Capstone.V02.target_iff_decl
#check @Bizook.Capstone.V02.not_target_zero
#check @Bizook.Capstone.V02.target_mode
#check @Bizook.Capstone.V02.target_factor1
#check @Bizook.Capstone.V02.target_columnUnion
#check @Bizook.Capstone.V02.target_named
#check @Bizook.Capstone.V02.sum_range_getD
#check @Bizook.Capstone.V02.map_range_sum
#check @Bizook.Capstone.V02.sumEq
#check @Bizook.Capstone.V02.sumEq_params
#check @Bizook.Capstone.V02.s06_of_target
#check @Bizook.Capstone.V02.m08_of_target
#check @Bizook.Capstone.V02.named_package
#check @Bizook.Capstone.V02.named_package_mode
#check @Bizook.Capstone.V02.badShape
#check @Bizook.Capstone.V02.dom_free_false

#print axioms Bizook.Capstone.V02.decl
#print axioms Bizook.Capstone.V02.decl_v02a
#print axioms Bizook.Capstone.V02.dom
#print axioms Bizook.Capstone.V02.profile_nonneg
#print axioms Bizook.Capstone.V02.nonneg
#print axioms Bizook.Capstone.V02.just
#print axioms Bizook.Capstone.V02.stmt_indep
#print axioms Bizook.Capstone.V02.just_declared
#print axioms Bizook.Capstone.V02.target
#print axioms Bizook.Capstone.V02.target_v02a
#print axioms Bizook.Capstone.V02.target_of_decl
#print axioms Bizook.Capstone.V02.target_iff_decl
#print axioms Bizook.Capstone.V02.not_target_zero
#print axioms Bizook.Capstone.V02.target_mode
#print axioms Bizook.Capstone.V02.target_factor1
#print axioms Bizook.Capstone.V02.target_columnUnion
#print axioms Bizook.Capstone.V02.target_named
#print axioms Bizook.Capstone.V02.sum_range_getD
#print axioms Bizook.Capstone.V02.map_range_sum
#print axioms Bizook.Capstone.V02.sumEq
#print axioms Bizook.Capstone.V02.sumEq_params
#print axioms Bizook.Capstone.V02.s06_of_target
#print axioms Bizook.Capstone.V02.m08_of_target
#print axioms Bizook.Capstone.V02.named_package
#print axioms Bizook.Capstone.V02.named_package_mode
#print axioms Bizook.Capstone.V02.badShape
#print axioms Bizook.Capstone.V02.dom_free_false
