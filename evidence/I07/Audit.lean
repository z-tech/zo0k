import Bizook.Capstone.Work.I07

/-! I07 audit: the frozen target (rev 7), every delivered declaration's exact type, and its
transitive axioms. Permitted: propext, Classical.choice, Quot.sound. -/

-- frozen target (read-only, TargetsRev2.lean rev 7)
#print G06R2.I07.Target
#check @G06R2.KnowledgeSoundWith
#check @G06R2.knowledgeWithFor
#check @G06R2.nativeState
#check @G06R2.firstMessageExtractor
#check @G06R2.chainBad
#check @G06R2.TerminalLaw

-- delivered (namespace Bizook.Capstone.I07)
#check @Bizook.Capstone.I07.prob_prod_unit
#check @Bizook.Capstone.I07.firstMessageExtractor_glue
#check @Bizook.Capstone.I07.fiber_bound
#check @Bizook.Capstone.I07.knowledgeSoundWith_of_claimChain_of_terminal
#check @Bizook.Capstone.I07.knowledgeSoundWith_of_claimChain
#check @Bizook.Capstone.I07.target
#check @Bizook.Capstone.I07.knowledgeSound_of_claimChain
#check @Bizook.Capstone.I07.knowledgeFor_of_knowledgeWithFor
#check @Bizook.Capstone.I07.instance_mk
#check @Bizook.Capstone.I07.«instance»
#check @Bizook.Capstone.I07.s06_named
#check @Bizook.Capstone.I07.knowledgeFor_model
#check @Bizook.Capstone.I07.knowledgeFor_model_mode

#print axioms Bizook.Capstone.I07.prob_prod_unit
#print axioms Bizook.Capstone.I07.firstMessageExtractor_glue
#print axioms Bizook.Capstone.I07.fiber_bound
#print axioms Bizook.Capstone.I07.knowledgeSoundWith_of_claimChain_of_terminal
#print axioms Bizook.Capstone.I07.knowledgeSoundWith_of_claimChain
#print axioms Bizook.Capstone.I07.target
#print axioms Bizook.Capstone.I07.knowledgeSound_of_claimChain
#print axioms Bizook.Capstone.I07.knowledgeFor_of_knowledgeWithFor
#print axioms Bizook.Capstone.I07.instance_mk
#print axioms Bizook.Capstone.I07.«instance»
#print axioms Bizook.Capstone.I07.s06_named
#print axioms Bizook.Capstone.I07.knowledgeFor_model
#print axioms Bizook.Capstone.I07.knowledgeFor_model_mode
