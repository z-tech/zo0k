import Bizook.Capstone.Work.V04

/-! V04 audit: transitive axioms of every V04 declaration (theorems and data). -/

#print axioms Bizook.Capstone.V04.TOK
#print axioms Bizook.Capstone.V04.binSearch
#print axioms Bizook.Capstone.V04.expSearch
#print axioms Bizook.Capstone.V04.minT
#print axioms Bizook.Capstone.V04.TOK_succ
#print axioms Bizook.Capstone.V04.TOK_mono
#print axioms Bizook.Capstone.V04.TOK_iff
#print axioms Bizook.Capstone.V04.binSearch_spec
#print axioms Bizook.Capstone.V04.expSearch_spec
#print axioms Bizook.Capstone.V04.minT_spec
#print axioms Bizook.Capstone.V04.dom4
#print axioms Bizook.Capstone.V04.levelFix
#print axioms Bizook.Capstone.V04.mkLevel
#print axioms Bizook.Capstone.V04.stagesFrom
#print axioms Bizook.Capstone.V04.auxFix
#print axioms Bizook.Capstone.V04.smrB0
#print axioms Bizook.Capstone.V04.smrC0
#print axioms Bizook.Capstone.V04.smrLevel0
#print axioms Bizook.Capstone.V04.smrAt
#print axioms Bizook.Capstone.V04.lamGrid
#print axioms Bizook.Capstone.V04.lamOK
#print axioms Bizook.Capstone.V04.lamOf
#print axioms Bizook.Capstone.V04.smrRule
#print axioms Bizook.Capstone.V04.MarkerFree
#print axioms Bizook.Capstone.V04.lamOf_of_noShape
#print axioms Bizook.Capstone.V04.lamOf_mem
#print axioms Bizook.Capstone.V04.levelFix_t
#print axioms Bizook.Capstone.V04.auxFix_t
#print axioms Bizook.Capstone.V04.mkLevel_t
#print axioms Bizook.Capstone.V04.stagesFrom_t
#print axioms Bizook.Capstone.V04.smrAt_t_spec
#print axioms Bizook.Capstone.V04.table
#print axioms Bizook.Capstone.V04.table_factor1
#print axioms Bizook.Capstone.V04.table_columnUnion
#print axioms Bizook.Capstone.V04.mem_smrExps
#print axioms Bizook.Capstone.V04.rule_eq_table
#print axioms Bizook.Capstone.V04.rule_eq_smrProfile
#print axioms Bizook.Capstone.V04.rule_eq_smrProfileFb
#print axioms Bizook.Capstone.V04.lamOf_factor1
#print axioms Bizook.Capstone.V04.lamOf_columnUnion
#print axioms Bizook.Capstone.V04.expectedAdm
#print axioms Bizook.Capstone.V04.grid
#print axioms Bizook.Capstone.V04.noShape
#print axioms Bizook.Capstone.V04.lamOf_of_not_mem
#print axioms Bizook.Capstone.V04.markerFree_rule
#print axioms Bizook.Capstone.V04.rsAdmissible_table
#print axioms Bizook.Capstone.V04.admissibleN_rule
#print axioms Bizook.Capstone.V04.admissibleN_factor1
#print axioms Bizook.Capstone.V04.admissibleN_columnUnion
#print axioms Bizook.Capstone.V04.admissibleN_smrAt
#print axioms Bizook.Capstone.V04.admissibleN_smrAt101
#print axioms Bizook.Capstone.V04.admissibleN_smrAt_high
#print axioms Bizook.Capstone.V04.not_admissibleN_smrAt_high
#print axioms Bizook.Capstone.V04.not_v04general
#print axioms Bizook.Capstone.V04.v04shape_table
#print axioms Bizook.Capstone.V04.v04profile
#print axioms Bizook.Capstone.V04.v04profile_factor1
#print axioms Bizook.Capstone.V04.v04profile_columnUnion
#print axioms Bizook.Capstone.V04.v04profile_rule
#print axioms Bizook.Capstone.V04.v04profile_iff_terminal
#print axioms Bizook.Capstone.V04.terminal_factor1
#print axioms Bizook.Capstone.V04.terminal_columnUnion
#print axioms Bizook.Capstone.V04.v04profile_readingA
#print axioms Bizook.Capstone.V04.v04profile_readingB
#print axioms Bizook.Capstone.V04.not_v04profile_readingC
#print axioms Bizook.Capstone.V04.v04shape_readingC_19_23
#print axioms Bizook.Capstone.V04.not_v04shape_readingC
#print axioms Bizook.Capstone.V04.v04profile_factor1_fb
#print axioms Bizook.Capstone.V04.not_v04profile_columnUnion_smrProfile
#print axioms Bizook.Capstone.V04.adm_table
#print axioms Bizook.Capstone.V04.budgetHyp_of_table
#print axioms Bizook.Capstone.V04.budgetHyp128
#print axioms Bizook.Capstone.V04.rsParams
#print axioms Bizook.Capstone.V04.h04_premises
#print axioms Bizook.Capstone.V04.budgets_rsParams
#print axioms Bizook.Capstone.V04.sum_len_eq
#print axioms Bizook.Capstone.V04.ledger
#print axioms Bizook.Capstone.V04.costRow
#print axioms Bizook.Capstone.V04.cost_table
#print axioms Bizook.Capstone.V04.ledger_brackets
#print axioms Bizook.Capstone.V04.named_reads
#print axioms Bizook.Capstone.V04.readBound_table

-- exact types of the card-level theorems
#check @Bizook.Capstone.V04.v04profile_factor1
#check @Bizook.Capstone.V04.v04profile_columnUnion
#check @Bizook.Capstone.V04.admissibleN_factor1
#check @Bizook.Capstone.V04.admissibleN_columnUnion
#check @Bizook.Capstone.V04.admissibleN_smrAt101
#check @Bizook.Capstone.V04.v04profile_iff_terminal
#check @Bizook.Capstone.V04.v04profile_readingB
#check @Bizook.Capstone.V04.not_v04profile_readingC
#check @Bizook.Capstone.V04.budgetHyp_of_table
#check @Bizook.Capstone.V04.budgetHyp128
#check @Bizook.Capstone.V04.h04_premises
#check @Bizook.Capstone.V04.rule_eq_table
#check @Bizook.Capstone.V04.grid
#check @Bizook.Capstone.V04.noShape
#check @Bizook.Capstone.V04.not_v04general
#check @Bizook.Capstone.V04.smrAt_t_spec
#check @Bizook.Capstone.V04.minT_spec
#check @Bizook.Capstone.V04.TOK_iff
#check @Bizook.Capstone.V04.cost_table
#check @Bizook.Capstone.V04.ledger_brackets
#check @Bizook.Capstone.V04.named_reads
