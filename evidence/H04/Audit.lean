import Bizook.Capstone.Work.H04

/-! H04 audit: the frozen target (rev 7), every delivered declaration's exact type, and its
transitive axioms. Permitted: propext, Classical.choice, Quot.sound. -/

-- frozen (read-only)
#print G06R2.H04.Target
#print Bizook.Capstone.Targets.capstoneFor
#print G06R2.V03.budgetHyp
#print G06R2.RS.smrExps

-- delivered (namespace Bizook.Capstone.H04)
#check @Bizook.Capstone.H04.slotProver
#check @Bizook.Capstone.H04.slotVerifier
#check @Bizook.Capstone.H04.slotDecCol
#check @Bizook.Capstone.H04.slotC
#check @Bizook.Capstone.H04.slotPsi
#check @Bizook.Capstone.H04.slotCanon
#check @Bizook.Capstone.H04.body
#check @Bizook.Capstone.H04.target
#check @Bizook.Capstone.H04.profile
#check @Bizook.Capstone.H04.corollary_bizookModel128
#check @Bizook.Capstone.H04.corollary_profile
#check @Bizook.Capstone.H04.capstone_profile128

#print axioms Bizook.Capstone.H04.slotProver
#print axioms Bizook.Capstone.H04.slotVerifier
#print axioms Bizook.Capstone.H04.slotDecCol
#print axioms Bizook.Capstone.H04.slotC
#print axioms Bizook.Capstone.H04.slotPsi
#print axioms Bizook.Capstone.H04.slotCanon
#print axioms Bizook.Capstone.H04.body
#print axioms Bizook.Capstone.H04.target
#print axioms Bizook.Capstone.H04.profile
#print axioms Bizook.Capstone.H04.corollary_bizookModel128
#print axioms Bizook.Capstone.H04.corollary_profile
#print axioms Bizook.Capstone.H04.capstone_profile128
