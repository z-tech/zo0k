import Bizook.Capstone.Work.V01

/-! V01 audit: exact types of the frozen targets and delivered theorems; transitive axioms of EVERY
declaration in `Bizook.Capstone.V01` -/

open Bizook.Capstone.V01

#check @G06R2.V01.perRound
#check @G06R2.V01.Target
#check @Bizook.Capstone.V01.perRound
#check @Bizook.Capstone.V01.target
#check @Bizook.Capstone.V01.target_named
#check @Bizook.Capstone.V01.target_namedCA
#check @Bizook.Capstone.V01.queryComplexity_named
#check @Bizook.Capstone.V01.bounds_queries_named
#check @Bizook.Capstone.V01.contractCount_eq
#check @Bizook.Capstone.V01.readSet_card_le
#check @Bizook.Capstone.V01.readSet_card_le_queries
#check @Bizook.Capstone.V01.readSet_card_le_of_kind
#check @Bizook.Capstone.V01.readSet_card_le_of_decision
#check @Bizook.Capstone.V01.rejecting_path_bounded
#check @Bizook.Capstone.V01.accepting_path_bounded
#check @Bizook.Capstone.V01.queries_commitW1
#check @Bizook.Capstone.V01.queries_maskSum
#check @Bizook.Capstone.V01.queries_front
#check @Bizook.Capstone.V01.queries_commitW2
#check @Bizook.Capstone.V01.queries_gadget
#check @Bizook.Capstone.V01.queries_fold
#check @Bizook.Capstone.V01.queries_switch
#check @Bizook.Capstone.V01.queries_blind
#check @Bizook.Capstone.V01.queries_term
#check @Bizook.Capstone.V01.queries_zero
#check @Bizook.Capstone.V01.queries_gt
#check @Bizook.Capstone.V01.reads_commitW1
#check @Bizook.Capstone.V01.reads_maskSum
#check @Bizook.Capstone.V01.reads_front
#check @Bizook.Capstone.V01.reads_commitW2
#check @Bizook.Capstone.V01.reads_gadget
#check @Bizook.Capstone.V01.reads_fold
#check @Bizook.Capstone.V01.reads_switch
#check @Bizook.Capstone.V01.reads_blind
#check @Bizook.Capstone.V01.reads_term
#check @Bizook.Capstone.V01.sum_getD_eq
#check @Bizook.Capstone.V01.sum_map_foldsOf
#check @Bizook.Capstone.V01.sum_map_backRounds
#check @Bizook.Capstone.V01.sum_map_frontRounds
#check @Bizook.Capstone.V01.level0_add_drop
#check @Bizook.Capstone.V01.sum_schedule_queriesOf
#check @Bizook.Capstone.V01.sum_queries
#check @Bizook.Capstone.V01.total_reads_le
#check @Bizook.Capstone.V01.total_reads_named
#check @Bizook.Capstone.V01.smr16_perRound
#check @Bizook.Capstone.V01.smr20_perRound
#check @Bizook.Capstone.V01.smr24_perRound
#check @Bizook.Capstone.V01.smr16_sum
#check @Bizook.Capstone.V01.smr20_sum
#check @Bizook.Capstone.V01.smr24_sum
#check @Bizook.Capstone.V01.smr24fb_sum
#check @Bizook.Capstone.V01.smr16_sum'
#check @Bizook.Capstone.V01.smr20_sum'
#check @Bizook.Capstone.V01.smr24_sum'
#check @Bizook.Capstone.V01.smr24fb_sum'
#check @Bizook.Capstone.V01.named_reads_smr16
#check @Bizook.Capstone.V01.named_reads_smr20
#check @Bizook.Capstone.V01.named_reads_smr24
#check @Bizook.Capstone.V01.named_reads_smr24fb

#print axioms Bizook.Capstone.V01.perRound
#print axioms Bizook.Capstone.V01.target
#print axioms Bizook.Capstone.V01.target_named
#print axioms Bizook.Capstone.V01.target_namedCA
#print axioms Bizook.Capstone.V01.queryComplexity_named
#print axioms Bizook.Capstone.V01.bounds_queries_named
#print axioms Bizook.Capstone.V01.contractCount_eq
#print axioms Bizook.Capstone.V01.readSet_card_le
#print axioms Bizook.Capstone.V01.readSet_card_le_queries
#print axioms Bizook.Capstone.V01.readSet_card_le_of_kind
#print axioms Bizook.Capstone.V01.readSet_card_le_of_decision
#print axioms Bizook.Capstone.V01.rejecting_path_bounded
#print axioms Bizook.Capstone.V01.accepting_path_bounded
#print axioms Bizook.Capstone.V01.queries_commitW1
#print axioms Bizook.Capstone.V01.queries_maskSum
#print axioms Bizook.Capstone.V01.queries_front
#print axioms Bizook.Capstone.V01.queries_commitW2
#print axioms Bizook.Capstone.V01.queries_gadget
#print axioms Bizook.Capstone.V01.queries_fold
#print axioms Bizook.Capstone.V01.queries_switch
#print axioms Bizook.Capstone.V01.queries_blind
#print axioms Bizook.Capstone.V01.queries_term
#print axioms Bizook.Capstone.V01.queries_zero
#print axioms Bizook.Capstone.V01.queries_gt
#print axioms Bizook.Capstone.V01.reads_commitW1
#print axioms Bizook.Capstone.V01.reads_maskSum
#print axioms Bizook.Capstone.V01.reads_front
#print axioms Bizook.Capstone.V01.reads_commitW2
#print axioms Bizook.Capstone.V01.reads_gadget
#print axioms Bizook.Capstone.V01.reads_fold
#print axioms Bizook.Capstone.V01.reads_switch
#print axioms Bizook.Capstone.V01.reads_blind
#print axioms Bizook.Capstone.V01.reads_term
#print axioms Bizook.Capstone.V01.sum_getD_eq
#print axioms Bizook.Capstone.V01.sum_map_foldsOf
#print axioms Bizook.Capstone.V01.sum_map_backRounds
#print axioms Bizook.Capstone.V01.sum_map_frontRounds
#print axioms Bizook.Capstone.V01.level0_add_drop
#print axioms Bizook.Capstone.V01.sum_schedule_queriesOf
#print axioms Bizook.Capstone.V01.sum_queries
#print axioms Bizook.Capstone.V01.total_reads_le
#print axioms Bizook.Capstone.V01.total_reads_named
#print axioms Bizook.Capstone.V01.smr16_perRound
#print axioms Bizook.Capstone.V01.smr20_perRound
#print axioms Bizook.Capstone.V01.smr24_perRound
#print axioms Bizook.Capstone.V01.smr16_sum
#print axioms Bizook.Capstone.V01.smr20_sum
#print axioms Bizook.Capstone.V01.smr24_sum
#print axioms Bizook.Capstone.V01.smr24fb_sum
#print axioms Bizook.Capstone.V01.smr16_sum'
#print axioms Bizook.Capstone.V01.smr20_sum'
#print axioms Bizook.Capstone.V01.smr24_sum'
#print axioms Bizook.Capstone.V01.smr24fb_sum'
#print axioms Bizook.Capstone.V01.named_reads_smr16
#print axioms Bizook.Capstone.V01.named_reads_smr20
#print axioms Bizook.Capstone.V01.named_reads_smr24
#print axioms Bizook.Capstone.V01.named_reads_smr24fb
