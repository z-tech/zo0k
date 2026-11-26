import Bizook.Capstone.Work.S04

/-! S04 audit: exact types of the frozen target and of every S04 declaration, and their
transitive axioms. -/

set_option pp.proofs false

#check @G06R2.S04.Target
#print G06R2.S04.Target
#check @G06R2.LeafCert
#check @G06R2.declaredLedger
#check @G06R2.V02.decl
#check @G06R2.V02.just

#check @Bizook.Capstone.S04.round_cases
#check @Bizook.Capstone.S04.s02_le_roundsOf
#check @Bizook.Capstone.S04.lam_le_roundsOf
#check @Bizook.Capstone.S04.leafCert_declared
#check @Bizook.Capstone.S04.target
#check @Bizook.Capstone.S04.target_of_halves
#check @Bizook.Capstone.S04.target_iff_halves
#check @Bizook.Capstone.S04.target_of_dom
#check @Bizook.Capstone.S04.target_of_decl
#check @Bizook.Capstone.S04.target_v02a
#check @Bizook.Capstone.S04.target_caseSplit
#check @Bizook.Capstone.S04.just
#check @Bizook.Capstone.S04.not_target_zero
#check @Bizook.Capstone.S04.target_field128

#print axioms Bizook.Capstone.S04.round_cases
#print axioms Bizook.Capstone.S04.s02_le_roundsOf
#print axioms Bizook.Capstone.S04.lam_le_roundsOf
#print axioms Bizook.Capstone.S04.leafCert_declared
#print axioms Bizook.Capstone.S04.target
#print axioms Bizook.Capstone.S04.target_of_halves
#print axioms Bizook.Capstone.S04.target_iff_halves
#print axioms Bizook.Capstone.S04.target_of_dom
#print axioms Bizook.Capstone.S04.target_of_decl
#print axioms Bizook.Capstone.S04.target_v02a
#print axioms Bizook.Capstone.S04.target_caseSplit
#print axioms Bizook.Capstone.S04.just
#print axioms Bizook.Capstone.S04.not_target_zero
#print axioms Bizook.Capstone.S04.target_field128
