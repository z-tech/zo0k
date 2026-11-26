import Bizook.Capstone.Work.S02

/-! S02 audit: exact elaborated types of the frozen targets and of every S02 declaration, and
transitive axioms. Expected axioms: subsets of [propext, Classical.choice, Quot.sound]. -/

set_option pp.funBinderTypes true

-- frozen targets consumed / proved
#check @G06R2.S02.Target
#print G06R2.S02.Target
#check @G06R2.LeafCert
#check @G06R2.I06.Round1
#check @G06R2.I06.RoundStep
#check @G06R2.V02.decl
#check @G06R2.declaredLedger

#check @Bizook.Capstone.S02.leafCert_commitW1
#check @Bizook.Capstone.S02.leafCert_maskSum
#check @Bizook.Capstone.S02.leafCert_front
#check @Bizook.Capstone.S02.s02_rounds
#check @Bizook.Capstone.S02.target_of_rows
#check @Bizook.Capstone.S02.declared_row_tau
#check @Bizook.Capstone.S02.declared_row_eps
#check @Bizook.Capstone.S02.declared_row_alpha
#check @Bizook.Capstone.S02.target
#check @Bizook.Capstone.S02.target_of_decl
#check @Bizook.Capstone.S02.target_caseSplit
#check @Bizook.Capstone.S02.prob_mono
#check @Bizook.Capstone.S02.prob_comp_equiv
#check @Bizook.Capstone.S02.prob_false
#check @Bizook.Capstone.S02.prob_le_of_false
#check @Bizook.Capstone.S02.asField_equiv
#check @Bizook.Capstone.S02.asTau_equiv
#check @Bizook.Capstone.S02.snoc_last
#check @Bizook.Capstone.S02.pfCell
#check @Bizook.Capstone.S02.viewOf_cell
#check @Bizook.Capstone.S02.viewOf_fch_gt
#check @Bizook.Capstone.S02.fch_fresh
#check @Bizook.Capstone.S02.trunc_cell
#check @Bizook.Capstone.S02.trunc_fch
#check @Bizook.Capstone.S02.trunc_fch_gt
#check @Bizook.Capstone.S02.trunc_tau
#check @Bizook.Capstone.S02.D1_trunc
#check @Bizook.Capstone.S02.eps_trunc
#check @Bizook.Capstone.S02.muT_trunc
#check @Bizook.Capstone.S02.Qp_trunc
#check @Bizook.Capstone.S02.frontRun_congr
#check @Bizook.Capstone.S02.alpha_update
#check @Bizook.Capstone.S02.frontClaim
#check @Bizook.Capstone.S02.claimAt_front
#check @Bizook.Capstone.S02.alpha_incl
#check @Bizook.Capstone.S02.lt_roundsOf
#check @Bizook.Capstone.S02.round1
#check @Bizook.Capstone.S02.roundStep_eps
#check @Bizook.Capstone.S02.roundStep_alpha
#check @Bizook.Capstone.S02.roundSteps
#check @Bizook.Capstone.S02.round1_declared
#check @Bizook.Capstone.S02.roundSteps_declared
#check @Bizook.Capstone.S02.chain_s02
#check @Bizook.Capstone.S02.condProb_chainBad_le
#check @Bizook.Capstone.S02.cert_tau
#check @Bizook.Capstone.S02.cert_eps
#check @Bizook.Capstone.S02.cert_alpha
#check @Bizook.Capstone.S02.not_target_zero

#print axioms Bizook.Capstone.S02.leafCert_commitW1
#print axioms Bizook.Capstone.S02.leafCert_maskSum
#print axioms Bizook.Capstone.S02.leafCert_front
#print axioms Bizook.Capstone.S02.s02_rounds
#print axioms Bizook.Capstone.S02.target_of_rows
#print axioms Bizook.Capstone.S02.declared_row_tau
#print axioms Bizook.Capstone.S02.declared_row_eps
#print axioms Bizook.Capstone.S02.declared_row_alpha
#print axioms Bizook.Capstone.S02.target
#print axioms Bizook.Capstone.S02.target_of_decl
#print axioms Bizook.Capstone.S02.target_caseSplit
#print axioms Bizook.Capstone.S02.prob_mono
#print axioms Bizook.Capstone.S02.prob_comp_equiv
#print axioms Bizook.Capstone.S02.prob_false
#print axioms Bizook.Capstone.S02.prob_le_of_false
#print axioms Bizook.Capstone.S02.asField_equiv
#print axioms Bizook.Capstone.S02.asTau_equiv
#print axioms Bizook.Capstone.S02.snoc_last
#print axioms Bizook.Capstone.S02.pfCell
#print axioms Bizook.Capstone.S02.viewOf_cell
#print axioms Bizook.Capstone.S02.viewOf_fch_gt
#print axioms Bizook.Capstone.S02.fch_fresh
#print axioms Bizook.Capstone.S02.trunc_cell
#print axioms Bizook.Capstone.S02.trunc_fch
#print axioms Bizook.Capstone.S02.trunc_fch_gt
#print axioms Bizook.Capstone.S02.trunc_tau
#print axioms Bizook.Capstone.S02.D1_trunc
#print axioms Bizook.Capstone.S02.eps_trunc
#print axioms Bizook.Capstone.S02.muT_trunc
#print axioms Bizook.Capstone.S02.Qp_trunc
#print axioms Bizook.Capstone.S02.frontRun_congr
#print axioms Bizook.Capstone.S02.alpha_update
#print axioms Bizook.Capstone.S02.frontClaim
#print axioms Bizook.Capstone.S02.claimAt_front
#print axioms Bizook.Capstone.S02.alpha_incl
#print axioms Bizook.Capstone.S02.lt_roundsOf
#print axioms Bizook.Capstone.S02.round1
#print axioms Bizook.Capstone.S02.roundStep_eps
#print axioms Bizook.Capstone.S02.roundStep_alpha
#print axioms Bizook.Capstone.S02.roundSteps
#print axioms Bizook.Capstone.S02.round1_declared
#print axioms Bizook.Capstone.S02.roundSteps_declared
#print axioms Bizook.Capstone.S02.chain_s02
#print axioms Bizook.Capstone.S02.condProb_chainBad_le
#print axioms Bizook.Capstone.S02.cert_tau
#print axioms Bizook.Capstone.S02.cert_eps
#print axioms Bizook.Capstone.S02.cert_alpha
#print axioms Bizook.Capstone.S02.not_target_zero
