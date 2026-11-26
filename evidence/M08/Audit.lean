import Bizook.Capstone.Work.M08

/-! M08 audit: exact types (#check) and transitive axioms (#print axioms) of every M08 declaration
(16 declarations). Accept only propext, Classical.choice, Quot.sound. -/

#check @G06R2.M08.Target
#check @G06R2.privacyWithFor
#check @G06R2.ZeroKnowledgeWith

#check @Bizook.Capstone.M08.zeroKnowledgeWith_zero_iff
#print axioms Bizook.Capstone.M08.zeroKnowledgeWith_zero_iff
#check @Bizook.Capstone.M08.zeroKnowledge_of_with
#print axioms Bizook.Capstone.M08.zeroKnowledge_of_with
#check @Bizook.Capstone.M08.privacyFor_of_with
#print axioms Bizook.Capstone.M08.privacyFor_of_with
#check @Bizook.Capstone.M08.mkModel_privacyError
#print axioms Bizook.Capstone.M08.mkModel_privacyError
#check @Bizook.Capstone.M08.privacyWithFor_iff
#print axioms Bizook.Capstone.M08.privacyWithFor_iff
#check @Bizook.Capstone.M08.of_m07
#print axioms Bizook.Capstone.M08.of_m07
#check @Bizook.Capstone.M08.target
#print axioms Bizook.Capstone.M08.target
#check @Bizook.Capstone.M08.target_named
#print axioms Bizook.Capstone.M08.target_named
#check @Bizook.Capstone.M08.target_namedCA
#print axioms Bizook.Capstone.M08.target_namedCA
#check @Bizook.Capstone.M08.named
#print axioms Bizook.Capstone.M08.named
#check @Bizook.Capstone.M08.namedCA
#print axioms Bizook.Capstone.M08.namedCA
#check @Bizook.Capstone.M08.padHyps_of_codeHyps
#print axioms Bizook.Capstone.M08.padHyps_of_codeHyps
#check @Bizook.Capstone.M08.namedCA_of_codeHyps
#print axioms Bizook.Capstone.M08.namedCA_of_codeHyps
#check @Bizook.Capstone.M08.rs_named
#print axioms Bizook.Capstone.M08.rs_named
#check @Bizook.Capstone.M08.rs_namedCA
#print axioms Bizook.Capstone.M08.rs_namedCA
#check @Bizook.Capstone.M08.target_rs
#print axioms Bizook.Capstone.M08.target_rs
