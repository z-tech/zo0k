import Bizook.Capstone.Work.V03

/-! V03 audit: exact types of the frozen V03 targets and of every V03 declaration, and their
transitive axioms. -/

set_option pp.proofs false

#check @G06R2.V03.closedForm
#check @G06R2.V03.sumEq
#check @G06R2.V03.budgetHyp
#check @G06R2.V03.Target
#print G06R2.V03.Target
#print G06R2.V03.budgetHyp
#print ProofTargets.Model.BoundsValid

#check @Bizook.Capstone.V03.sum_declared_eq
#check @Bizook.Capstone.V03.closedForm_nonneg_params
#check @Bizook.Capstone.V03.budgets
#check @Bizook.Capstone.V03.target
#check @Bizook.Capstone.V03.budgetHyp_iff_budgetsFor
#check @Bizook.Capstone.V03.target_named
#check @Bizook.Capstone.V03.budgets_namedCA
#check @Bizook.Capstone.V03.budgets_named
#check @Bizook.Capstone.V03.fieldNum
#check @Bizook.Capstone.V03.queryPart
#check @Bizook.Capstone.V03.closedForm_eq
#check @Bizook.Capstone.V03.sum_pow_two_sub
#check @Bizook.Capstone.V03.fieldNum_factor1
#check @Bizook.Capstone.V03.fieldNum_columnUnion
#check @Bizook.Capstone.V03.last_eq_levelAt
#check @Bizook.Capstone.V03.one_sub_div_eq
#check @Bizook.Capstone.V03.pow_le_of_nat
#check @Bizook.Capstone.V03.level_pow_le_of_nat
#check @Bizook.Capstone.V03.aux_pow_le_of_nat
#check @Bizook.Capstone.V03.one_sub_div_mem
#check @Bizook.Capstone.V03.pow_anti_t
#check @Bizook.Capstone.V03.pow_anti_rad
#check @Bizook.Capstone.V03.queryPart_le
#check @Bizook.Capstone.V03.closedForm_le
#check @Bizook.Capstone.V03.closedForm_le_uniform
#check @Bizook.Capstone.V03.closedForm_anti_card
#check @Bizook.Capstone.V03.fieldNum_factor1_le
#check @Bizook.Capstone.V03.fieldNum_columnUnion_le
#check @Bizook.Capstone.V03.closedForm_factor1_le
#check @Bizook.Capstone.V03.closedForm_columnUnion_le
#check @Bizook.Capstone.V03.budgetHyp_iff_card
#check @Bizook.Capstone.V03.budgetHyp_of_bounds
#check @Bizook.Capstone.V03.budgetHyp_of_card_ge
#check @Bizook.Capstone.V03.budgetHyp_queryPart_le
#check @Bizook.Capstone.V03.budgetHyp_factor1_of_bounds
#check @Bizook.Capstone.V03.budgetHyp_columnUnion_of_bounds
#check @Bizook.Capstone.V03.ell_two_pow
#check @Bizook.Capstone.V03.budgetHyp_of_V04shape
#check @Bizook.Capstone.V03.budgetHyp_of_V04profile
#check @Bizook.Capstone.V03.budgets128
#check @Bizook.Capstone.V03.queryPart_shapeN12
#check @Bizook.Capstone.V03.not_budgetHyp_shapeN12
#check @Bizook.Capstone.V03.not_budgetsFor_paramsGeneric
#check @Bizook.Capstone.V03.budgetHyp_rsParams20
#check @Bizook.Capstone.V03.budgets_rsParams20

#print axioms Bizook.Capstone.V03.sum_declared_eq
#print axioms Bizook.Capstone.V03.closedForm_nonneg_params
#print axioms Bizook.Capstone.V03.budgets
#print axioms Bizook.Capstone.V03.target
#print axioms Bizook.Capstone.V03.budgetHyp_iff_budgetsFor
#print axioms Bizook.Capstone.V03.target_named
#print axioms Bizook.Capstone.V03.budgets_namedCA
#print axioms Bizook.Capstone.V03.budgets_named
#print axioms Bizook.Capstone.V03.fieldNum
#print axioms Bizook.Capstone.V03.queryPart
#print axioms Bizook.Capstone.V03.closedForm_eq
#print axioms Bizook.Capstone.V03.sum_pow_two_sub
#print axioms Bizook.Capstone.V03.fieldNum_factor1
#print axioms Bizook.Capstone.V03.fieldNum_columnUnion
#print axioms Bizook.Capstone.V03.last_eq_levelAt
#print axioms Bizook.Capstone.V03.one_sub_div_eq
#print axioms Bizook.Capstone.V03.pow_le_of_nat
#print axioms Bizook.Capstone.V03.level_pow_le_of_nat
#print axioms Bizook.Capstone.V03.aux_pow_le_of_nat
#print axioms Bizook.Capstone.V03.one_sub_div_mem
#print axioms Bizook.Capstone.V03.pow_anti_t
#print axioms Bizook.Capstone.V03.pow_anti_rad
#print axioms Bizook.Capstone.V03.queryPart_le
#print axioms Bizook.Capstone.V03.closedForm_le
#print axioms Bizook.Capstone.V03.closedForm_le_uniform
#print axioms Bizook.Capstone.V03.closedForm_anti_card
#print axioms Bizook.Capstone.V03.fieldNum_factor1_le
#print axioms Bizook.Capstone.V03.fieldNum_columnUnion_le
#print axioms Bizook.Capstone.V03.closedForm_factor1_le
#print axioms Bizook.Capstone.V03.closedForm_columnUnion_le
#print axioms Bizook.Capstone.V03.budgetHyp_iff_card
#print axioms Bizook.Capstone.V03.budgetHyp_of_bounds
#print axioms Bizook.Capstone.V03.budgetHyp_of_card_ge
#print axioms Bizook.Capstone.V03.budgetHyp_queryPart_le
#print axioms Bizook.Capstone.V03.budgetHyp_factor1_of_bounds
#print axioms Bizook.Capstone.V03.budgetHyp_columnUnion_of_bounds
#print axioms Bizook.Capstone.V03.ell_two_pow
#print axioms Bizook.Capstone.V03.budgetHyp_of_V04shape
#print axioms Bizook.Capstone.V03.budgetHyp_of_V04profile
#print axioms Bizook.Capstone.V03.budgets128
#print axioms Bizook.Capstone.V03.queryPart_shapeN12
#print axioms Bizook.Capstone.V03.not_budgetHyp_shapeN12
#print axioms Bizook.Capstone.V03.not_budgetsFor_paramsGeneric
#print axioms Bizook.Capstone.V03.budgetHyp_rsParams20
#print axioms Bizook.Capstone.V03.budgets_rsParams20
