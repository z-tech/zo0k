import Bizook.Capstone.Work.V04All

/-! V04All audit: the frozen statements used (read-only), every delivered declaration's exact type, and
its transitive axioms. Permitted: propext, Classical.choice, Quot.sound (no sorryAx, no
Lean.ofReduceBool, no custom axiom). -/

-- frozen (TargetsRev2 rev 7; read-only)
#print G06R2.RS.V04shape
#print G06R2.RS.RSAdmissible
#print G06R2.RS.admissibleN
#print G06R2.RS.V04profile
#print G06R2.RS.smrExps
#print G06R2.V03.budgetHyp

-- delivered (namespace Bizook.Capstone.V04All)
#check @Bizook.Capstone.V04All.smr17
#check @Bizook.Capstone.V04All.smr18
#check @Bizook.Capstone.V04All.smr21
#check @Bizook.Capstone.V04All.smr22
#check @Bizook.Capstone.V04All.allTable
#check @Bizook.Capstone.V04All.allProfile
#check @Bizook.Capstone.V04All.allProfile_eq
#check @Bizook.Capstone.V04All.allExps
#check @Bizook.Capstone.V04All.mem_allExps
#check @Bizook.Capstone.V04All.smrExps_subset
#check @Bizook.Capstone.V04All.allTable_eq_smrProfileFb
#check @Bizook.Capstone.V04All.allTable_eq_v04table
#check @Bizook.Capstone.V04All.allTable_eq_smrProfile
#check @Bizook.Capstone.V04All.allTable_24_ne_smr24
#check @Bizook.Capstone.V04All.Out
#check @Bizook.Capstone.V04All.Out.bind
#check @Bizook.Capstone.V04All.Out.getD
#check @Bizook.Capstone.V04All.Out.bind_ok
#check @Bizook.Capstone.V04All.fixLevel
#check @Bizook.Capstone.V04All.mkLevelOut
#check @Bizook.Capstone.V04All.pick
#check @Bizook.Capstone.V04All.switchLevel
#check @Bizook.Capstone.V04All.stagesAll
#check @Bizook.Capstone.V04All.level0All
#check @Bizook.Capstone.V04All.fixAux
#check @Bizook.Capstone.V04All.genAt
#check @Bizook.Capstone.V04All.lamOKAll
#check @Bizook.Capstone.V04All.lamAll
#check @Bizook.Capstone.V04All.noShape
#check @Bizook.Capstone.V04All.allRule
#check @Bizook.Capstone.V04All.not_rsAdmissible_noShape
#check @Bizook.Capstone.V04All.StopFacts
#check @Bizook.Capstone.V04All.AuxStopFacts
#check @Bizook.Capstone.V04All.fixLevel_ok
#check @Bizook.Capstone.V04All.mkLevelOut_ok
#check @Bizook.Capstone.V04All.pick_ok
#check @Bizook.Capstone.V04All.switchLevel_ok
#check @Bizook.Capstone.V04All.stagesAll_ok
#check @Bizook.Capstone.V04All.level0All_ok
#check @Bizook.Capstone.V04All.fixAux_ok
#check @Bizook.Capstone.V04All.genAt_ok
#check @Bizook.Capstone.V04All.genAt_t_spec
#check @Bizook.Capstone.V04All.lamAll_mem
#check @Bizook.Capstone.V04All.allRule_of_noShape
#check @Bizook.Capstone.V04All.verdict
#check @Bizook.Capstone.V04All.expectedAll
#check @Bizook.Capstone.V04All.gridAll
#check @Bizook.Capstone.V04All.verdict_false
#check @Bizook.Capstone.V04All.verdict_true
#check @Bizook.Capstone.V04All.verdict_ne_abort
#check @Bizook.Capstone.V04All.noAbort
#check @Bizook.Capstone.V04All.rsAdmissible_genAt
#check @Bizook.Capstone.V04All.noShapeBelow
#check @Bizook.Capstone.V04All.shape_of_ge16
#check @Bizook.Capstone.V04All.allRule_below
#check @Bizook.Capstone.V04All.rule_eq_allTable
#check @Bizook.Capstone.V04All.rule_eq_allProfile
#check @Bizook.Capstone.V04All.lamAll_table
#check @Bizook.Capstone.V04All.rsAdmissible_allTable
#check @Bizook.Capstone.V04All.admissibleNAll
#check @Bizook.Capstone.V04All.admissibleNAll_iff
#check @Bizook.Capstone.V04All.admissibleNAll_allRule
#check @Bizook.Capstone.V04All.admissibleN_allRule
#check @Bizook.Capstone.V04All.allRule_eq_smrRule
#check @Bizook.Capstone.V04All.V04profileAll
#check @Bizook.Capstone.V04All.v04shape_allTable
#check @Bizook.Capstone.V04All.v04shape_allProfile
#check @Bizook.Capstone.V04All.v04profileAll
#check @Bizook.Capstone.V04All.v04profileAll_factor1
#check @Bizook.Capstone.V04All.v04profileAll_columnUnion
#check @Bizook.Capstone.V04All.v04profileAll_both
#check @Bizook.Capstone.V04All.v04profileAll_rule
#check @Bizook.Capstone.V04All.v04profile_of_all
#check @Bizook.Capstone.V04All.v04profile_allProfile
#check @Bizook.Capstone.V04All.v04profileAll_iff_terminal
#check @Bizook.Capstone.V04All.terminal_allTable
#check @Bizook.Capstone.V04All.v04profileAll_readingA
#check @Bizook.Capstone.V04All.v04profileAll_readingB
#check @Bizook.Capstone.V04All.not_v04profileAll_readingC
#check @Bizook.Capstone.V04All.readingC_allTable
#check @Bizook.Capstone.V04All.adm_allProfile
#check @Bizook.Capstone.V04All.budgetHyp_of_allProfile
#check @Bizook.Capstone.V04All.budgetHyp128All
#check @Bizook.Capstone.V04All.rsParamsAll
#check @Bizook.Capstone.V04All.rsParamsAll_shape
#check @Bizook.Capstone.V04All.rsParamsAll_mode_indep
#check @Bizook.Capstone.V04All.le_two_pow_24
#check @Bizook.Capstone.V04All.h04_premisesAll
#check @Bizook.Capstone.V04All.budgets_rsParamsAll
#check @Bizook.Capstone.V04All.cost_tableAll
#check @Bizook.Capstone.V04All.mus_allTable
#check @Bizook.Capstone.V04All.padGrowth
#check @Bizook.Capstone.V04All.padGrowth_allTable
#check @Bizook.Capstone.V04All.InBracket6
#check @Bizook.Capstone.V04All.bracketTable
#check @Bizook.Capstone.V04All.ledger_bracketsAll
#check @Bizook.Capstone.V04All.named_readsAll

#print axioms Bizook.Capstone.V04All.smr17
#print axioms Bizook.Capstone.V04All.smr18
#print axioms Bizook.Capstone.V04All.smr21
#print axioms Bizook.Capstone.V04All.smr22
#print axioms Bizook.Capstone.V04All.allTable
#print axioms Bizook.Capstone.V04All.allProfile
#print axioms Bizook.Capstone.V04All.allProfile_eq
#print axioms Bizook.Capstone.V04All.allExps
#print axioms Bizook.Capstone.V04All.mem_allExps
#print axioms Bizook.Capstone.V04All.smrExps_subset
#print axioms Bizook.Capstone.V04All.allTable_eq_smrProfileFb
#print axioms Bizook.Capstone.V04All.allTable_eq_v04table
#print axioms Bizook.Capstone.V04All.allTable_eq_smrProfile
#print axioms Bizook.Capstone.V04All.allTable_24_ne_smr24
#print axioms Bizook.Capstone.V04All.Out
#print axioms Bizook.Capstone.V04All.Out.bind
#print axioms Bizook.Capstone.V04All.Out.getD
#print axioms Bizook.Capstone.V04All.Out.bind_ok
#print axioms Bizook.Capstone.V04All.fixLevel
#print axioms Bizook.Capstone.V04All.mkLevelOut
#print axioms Bizook.Capstone.V04All.pick
#print axioms Bizook.Capstone.V04All.switchLevel
#print axioms Bizook.Capstone.V04All.stagesAll
#print axioms Bizook.Capstone.V04All.level0All
#print axioms Bizook.Capstone.V04All.fixAux
#print axioms Bizook.Capstone.V04All.genAt
#print axioms Bizook.Capstone.V04All.lamOKAll
#print axioms Bizook.Capstone.V04All.lamAll
#print axioms Bizook.Capstone.V04All.noShape
#print axioms Bizook.Capstone.V04All.allRule
#print axioms Bizook.Capstone.V04All.not_rsAdmissible_noShape
#print axioms Bizook.Capstone.V04All.StopFacts
#print axioms Bizook.Capstone.V04All.AuxStopFacts
#print axioms Bizook.Capstone.V04All.fixLevel_ok
#print axioms Bizook.Capstone.V04All.mkLevelOut_ok
#print axioms Bizook.Capstone.V04All.pick_ok
#print axioms Bizook.Capstone.V04All.switchLevel_ok
#print axioms Bizook.Capstone.V04All.stagesAll_ok
#print axioms Bizook.Capstone.V04All.level0All_ok
#print axioms Bizook.Capstone.V04All.fixAux_ok
#print axioms Bizook.Capstone.V04All.genAt_ok
#print axioms Bizook.Capstone.V04All.genAt_t_spec
#print axioms Bizook.Capstone.V04All.lamAll_mem
#print axioms Bizook.Capstone.V04All.allRule_of_noShape
#print axioms Bizook.Capstone.V04All.verdict
#print axioms Bizook.Capstone.V04All.expectedAll
#print axioms Bizook.Capstone.V04All.gridAll
#print axioms Bizook.Capstone.V04All.verdict_false
#print axioms Bizook.Capstone.V04All.verdict_true
#print axioms Bizook.Capstone.V04All.verdict_ne_abort
#print axioms Bizook.Capstone.V04All.noAbort
#print axioms Bizook.Capstone.V04All.rsAdmissible_genAt
#print axioms Bizook.Capstone.V04All.noShapeBelow
#print axioms Bizook.Capstone.V04All.shape_of_ge16
#print axioms Bizook.Capstone.V04All.allRule_below
#print axioms Bizook.Capstone.V04All.rule_eq_allTable
#print axioms Bizook.Capstone.V04All.rule_eq_allProfile
#print axioms Bizook.Capstone.V04All.lamAll_table
#print axioms Bizook.Capstone.V04All.rsAdmissible_allTable
#print axioms Bizook.Capstone.V04All.admissibleNAll
#print axioms Bizook.Capstone.V04All.admissibleNAll_iff
#print axioms Bizook.Capstone.V04All.admissibleNAll_allRule
#print axioms Bizook.Capstone.V04All.admissibleN_allRule
#print axioms Bizook.Capstone.V04All.allRule_eq_smrRule
#print axioms Bizook.Capstone.V04All.V04profileAll
#print axioms Bizook.Capstone.V04All.v04shape_allTable
#print axioms Bizook.Capstone.V04All.v04shape_allProfile
#print axioms Bizook.Capstone.V04All.v04profileAll
#print axioms Bizook.Capstone.V04All.v04profileAll_factor1
#print axioms Bizook.Capstone.V04All.v04profileAll_columnUnion
#print axioms Bizook.Capstone.V04All.v04profileAll_both
#print axioms Bizook.Capstone.V04All.v04profileAll_rule
#print axioms Bizook.Capstone.V04All.v04profile_of_all
#print axioms Bizook.Capstone.V04All.v04profile_allProfile
#print axioms Bizook.Capstone.V04All.v04profileAll_iff_terminal
#print axioms Bizook.Capstone.V04All.terminal_allTable
#print axioms Bizook.Capstone.V04All.v04profileAll_readingA
#print axioms Bizook.Capstone.V04All.v04profileAll_readingB
#print axioms Bizook.Capstone.V04All.not_v04profileAll_readingC
#print axioms Bizook.Capstone.V04All.readingC_allTable
#print axioms Bizook.Capstone.V04All.adm_allProfile
#print axioms Bizook.Capstone.V04All.budgetHyp_of_allProfile
#print axioms Bizook.Capstone.V04All.budgetHyp128All
#print axioms Bizook.Capstone.V04All.rsParamsAll
#print axioms Bizook.Capstone.V04All.rsParamsAll_shape
#print axioms Bizook.Capstone.V04All.rsParamsAll_mode_indep
#print axioms Bizook.Capstone.V04All.le_two_pow_24
#print axioms Bizook.Capstone.V04All.h04_premisesAll
#print axioms Bizook.Capstone.V04All.budgets_rsParamsAll
#print axioms Bizook.Capstone.V04All.cost_tableAll
#print axioms Bizook.Capstone.V04All.mus_allTable
#print axioms Bizook.Capstone.V04All.padGrowth
#print axioms Bizook.Capstone.V04All.padGrowth_allTable
#print axioms Bizook.Capstone.V04All.InBracket6
#print axioms Bizook.Capstone.V04All.bracketTable
#print axioms Bizook.Capstone.V04All.ledger_bracketsAll
#print axioms Bizook.Capstone.V04All.named_readsAll
