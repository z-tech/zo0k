import Bizook.Capstone.Work.S06

/-! S06 audit: the frozen target (rev 7), every delivered declaration's exact type, and its
transitive axioms. Permitted: propext, Classical.choice, Quot.sound. -/

-- frozen target (read-only, TargetsRev2.lean rev 7)
#print G06R2.S06.Target
#print G06R2.H00.Target
#print G06R2.RS.discharge

-- delivered (namespace Bizook.Capstone.S06)
#check @Bizook.Capstone.S06.terminal
#check @Bizook.Capstone.S06.target
#check @Bizook.Capstone.S06.target_named
#check @Bizook.Capstone.S06.s06_named_model
#check @Bizook.Capstone.S06.knowledgeSound
#check @Bizook.Capstone.S06.knowledgeFor
#check @Bizook.Capstone.S06.knowledgeSound_model
#check @Bizook.Capstone.S06.knowledgeFor_model
#check @Bizook.Capstone.S06.knowledgeFor_model_mode
#check @Bizook.Capstone.S06.rs_discharge
#check @Bizook.Capstone.S06.codeHyps_rs
#check @Bizook.Capstone.S06.target_rs
#check @Bizook.Capstone.S06.knowledgeFor_rs
#check @Bizook.Capstone.S06.knowledgeSound_128
#check @Bizook.Capstone.S06.knowledgeFor_128
#check @Bizook.Capstone.S06.knowledgeFor_128_rsParams20

#print axioms Bizook.Capstone.S06.terminal
#print axioms Bizook.Capstone.S06.target
#print axioms Bizook.Capstone.S06.target_named
#print axioms Bizook.Capstone.S06.s06_named_model
#print axioms Bizook.Capstone.S06.knowledgeSound
#print axioms Bizook.Capstone.S06.knowledgeFor
#print axioms Bizook.Capstone.S06.knowledgeSound_model
#print axioms Bizook.Capstone.S06.knowledgeFor_model
#print axioms Bizook.Capstone.S06.knowledgeFor_model_mode
#print axioms Bizook.Capstone.S06.rs_discharge
#print axioms Bizook.Capstone.S06.codeHyps_rs
#print axioms Bizook.Capstone.S06.target_rs
#print axioms Bizook.Capstone.S06.knowledgeFor_rs
#print axioms Bizook.Capstone.S06.knowledgeSound_128
#print axioms Bizook.Capstone.S06.knowledgeFor_128
#print axioms Bizook.Capstone.S06.knowledgeFor_128_rsParams20
