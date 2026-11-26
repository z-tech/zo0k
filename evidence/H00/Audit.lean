import Bizook.Capstone.Work.H00

/-! H00 audit: the frozen targets (rev 7), every delivered declaration's exact type, and its
transitive axioms. Permitted: propext, Classical.choice, Quot.sound. -/

-- frozen (read-only): TargetsRev2.lean rev 7, ProofTargets, GenericTargets
#print G06R2.H00.Target
#print Bizook.Capstone.Generic.Targets.capstoneFor
#print ProofTargets.Model.Capstone
#check @ProofTargets.Model.capstone_of_parts
#print G06R2.CodeHyps
#print G06R2.C07.DC
#print G06R2.V03.budgetHyp

-- delivered (namespace Bizook.Capstone.H00)
#check @Bizook.Capstone.H00.completeness_part
#check @Bizook.Capstone.H00.knowledge_part
#check @Bizook.Capstone.H00.zk_part
#check @Bizook.Capstone.H00.query_part
#check @Bizook.Capstone.H00.bounds_part
#check @Bizook.Capstone.H00.parts
#check @Bizook.Capstone.H00.capstone
#check @Bizook.Capstone.H00.named_extractor
#check @Bizook.Capstone.H00.named_simulator
#check @Bizook.Capstone.H00.target
#check @Bizook.Capstone.H00.target_named
#check @Bizook.Capstone.H00.named
#check @Bizook.Capstone.H00.capstone_bizookModelCA
#check @Bizook.Capstone.H00.capstone_bizookModel
#check @Bizook.Capstone.H00.named_mode
#check @Bizook.Capstone.H00.target_rs
#check @Bizook.Capstone.H00.rs
#check @Bizook.Capstone.H00.capstone_rs
#check @Bizook.Capstone.H00.capstone_bizookModel128
#check @Bizook.Capstone.H00.capstone_bizookModel128'
#check @Bizook.Capstone.H00.capstone_profile

#print axioms Bizook.Capstone.H00.completeness_part
#print axioms Bizook.Capstone.H00.knowledge_part
#print axioms Bizook.Capstone.H00.zk_part
#print axioms Bizook.Capstone.H00.query_part
#print axioms Bizook.Capstone.H00.bounds_part
#print axioms Bizook.Capstone.H00.parts
#print axioms Bizook.Capstone.H00.capstone
#print axioms Bizook.Capstone.H00.named_extractor
#print axioms Bizook.Capstone.H00.named_simulator
#print axioms Bizook.Capstone.H00.target
#print axioms Bizook.Capstone.H00.target_named
#print axioms Bizook.Capstone.H00.named
#print axioms Bizook.Capstone.H00.capstone_bizookModelCA
#print axioms Bizook.Capstone.H00.capstone_bizookModel
#print axioms Bizook.Capstone.H00.named_mode
#print axioms Bizook.Capstone.H00.target_rs
#print axioms Bizook.Capstone.H00.rs
#print axioms Bizook.Capstone.H00.capstone_rs
#print axioms Bizook.Capstone.H00.capstone_bizookModel128
#print axioms Bizook.Capstone.H00.capstone_bizookModel128'
#print axioms Bizook.Capstone.H00.capstone_profile
