import Bizook.Capstone.Work.M01

/-! M01 audit: exact types of the delivered theorems and transitive axioms of EVERY declaration
in `Bizook.Capstone.Work.M01` (generic layer `Bizook.Capstone.M01.Generic` and instantiation
`Bizook.Capstone.M01`). Permitted: propext, Classical.choice, Quot.sound. -/

#check @Bizook.Capstone.M01.target
#print G06R2.M01.Target
#check @Bizook.Capstone.M01.sm1_holds
#check @Bizook.Capstone.M01.stageStart_holds
#check @Bizook.Capstone.M01.maskCoeffEq_holds
#check @Bizook.Capstone.M01.sm23_holds
#check @Bizook.Capstone.M01.sm3Bij_holds
#check @Bizook.Capstone.M01.frontA1_holds
#check @Bizook.Capstone.M01.frontBij_holds
#check @Bizook.Capstone.M01.stage_partial
#check @Bizook.Capstone.M01.stageObsEquiv
#check @Bizook.Capstone.M01.frontObsEquiv
#check @Bizook.Capstone.M01.stageObserve_stageObsInv
#check @Bizook.Capstone.M01.stageObsInv_stageObserve
#check @Bizook.Capstone.M01.frontObs_frontObsInv
#check @Bizook.Capstone.M01.frontObsInv_frontObs
#check @Bizook.Capstone.M01.Generic.cube_sufMask
#check @Bizook.Capstone.M01.Generic.sum_pow2_bits
#print Bizook.Capstone.M01.stageInvN
#print Bizook.Capstone.M01.frontInvN
#print Bizook.Capstone.M01.Generic.sufMask
#print Bizook.Capstone.M01.Generic.prefixTerm

-- transitive axioms of every declaration in the module
#print axioms Bizook.Capstone.M01.Generic.sufProd
#print axioms Bizook.Capstone.M01.Generic.sufMask
#print axioms Bizook.Capstone.M01.Generic.cubePt
#print axioms Bizook.Capstone.M01.Generic.prefixTerm
#print axioms Bizook.Capstone.M01.Generic.prod_selector
#print axioms Bizook.Capstone.M01.Generic.ind_eq_prod
#print axioms Bizook.Capstone.M01.Generic.prefixTerm_congr
#print axioms Bizook.Capstone.M01.Generic.prefixTerm_last
#print axioms Bizook.Capstone.M01.Generic.prefixTerm_lin
#print axioms Bizook.Capstone.M01.Generic.sum_prefix_split
#print axioms Bizook.Capstone.M01.Generic.sum_ite_val_eq
#print axioms Bizook.Capstone.M01.Generic.cube_ind
#print axioms Bizook.Capstone.M01.Generic.cube_term
#print axioms Bizook.Capstone.M01.Generic.cube_sufMask
#print axioms Bizook.Capstone.M01.Generic.sum_pow2_bits
#print axioms Bizook.Capstone.M01.Mstage_eq_sufMask
#print axioms Bizook.Capstone.M01.frontMask_eq_sufMask
#print axioms Bizook.Capstone.M01.bitB
#print axioms Bizook.Capstone.M01.bitPt
#print axioms Bizook.Capstone.M01.stageX_eq
#print axioms Bizook.Capstone.M01.sum_bitB
#print axioms Bizook.Capstone.M01.sum_bitFin2
#print axioms Bizook.Capstone.M01.stageUni_zero
#print axioms Bizook.Capstone.M01.coin_of_lt
#print axioms Bizook.Capstone.M01.stage_partial
#print axioms Bizook.Capstone.M01.stageUni_one_one
#print axioms Bizook.Capstone.M01.sm1_holds
#print axioms Bizook.Capstone.M01.sum_last_indicator
#print axioms Bizook.Capstone.M01.stageStart_holds
#print axioms Bizook.Capstone.M01.maskCoeffN
#print axioms Bizook.Capstone.M01.maskCoeff_eq_N
#print axioms Bizook.Capstone.M01.sum_range_pairs
#print axioms Bizook.Capstone.M01.maskCoeffEq_holds
#print axioms Bizook.Capstone.M01.sum_prefix_split_nat
#print axioms Bizook.Capstone.M01.getD_append_single
#print axioms Bizook.Capstone.M01.sm23_algebra
#print axioms Bizook.Capstone.M01.sm23_holds
#print axioms Bizook.Capstone.M01.frontS
#print axioms Bizook.Capstone.M01.frontS_zero
#print axioms Bizook.Capstone.M01.frontA1_holds
#print axioms Bizook.Capstone.M01.obsAt
#print axioms Bizook.Capstone.M01.stageInvN
#print axioms Bizook.Capstone.M01.stageObsInv
#print axioms Bizook.Capstone.M01.coin_stageObsInv
#print axioms Bizook.Capstone.M01.obsAt_of_lt
#print axioms Bizook.Capstone.M01.stageInvN_even
#print axioms Bizook.Capstone.M01.stageInvN_odd
#print axioms Bizook.Capstone.M01.stageObserve_stageObsInv
#print axioms Bizook.Capstone.M01.stageObserve_injective
#print axioms Bizook.Capstone.M01.stageObsInv_stageObserve
#print axioms Bizook.Capstone.M01.sm3Bij_holds
#print axioms Bizook.Capstone.M01.stageObsEquiv
#print axioms Bizook.Capstone.M01.frontInvN
#print axioms Bizook.Capstone.M01.frontObsInv
#print axioms Bizook.Capstone.M01.coin_frontObsInv
#print axioms Bizook.Capstone.M01.frontInvN_zero
#print axioms Bizook.Capstone.M01.frontInvN_one
#print axioms Bizook.Capstone.M01.frontInvN_two
#print axioms Bizook.Capstone.M01.frontInvN_succ
#print axioms Bizook.Capstone.M01.frontObs
#print axioms Bizook.Capstone.M01.frontObs_frontObsInv
#print axioms Bizook.Capstone.M01.frontObs_injective
#print axioms Bizook.Capstone.M01.frontBij_holds
#print axioms Bizook.Capstone.M01.frontObsInv_frontObs
#print axioms Bizook.Capstone.M01.frontObsEquiv
#print axioms Bizook.Capstone.M01.target
