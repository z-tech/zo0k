import Bizook.Capstone.Work.M06

/-! M06 audit: exact types and transitive axioms of every delivered declaration. -/

set_option pp.proofs true

open Bizook.Capstone.M06 in
#check @prob_view_run_close
#check @Bizook.Capstone.M06.prob_view_run_close_map
#check @Bizook.Capstone.M06.prob_view_run_eq
#check @Bizook.Capstone.M06.exists_simulator_of_stagewise
#check @Bizook.Capstone.M06.condProb_run_stage
#check @Bizook.Capstone.M06.Generic.seedProb_view_run_close
#check @Bizook.Capstone.M06.Generic.mass_close_of_cond
#check @Bizook.Capstone.M06.Generic.mass_seqLaw_close
#check @Bizook.Capstone.M06.Generic.mass_seqLaw_eq
#check @Bizook.Capstone.M06.Generic.l1_seqLaw_le
#check @Bizook.Capstone.M06.Generic.seqLaw_condK
#check @Bizook.Capstone.M06.Generic.seqLaw_condK_eq_marg
#check @Bizook.Capstone.M06.Generic.condK_seqLaw
#check @Bizook.Capstone.M06.Generic.marg_seqLaw
#check @Bizook.Capstone.M06.Generic.push_run_unif
#check @Bizook.Capstone.M06.Generic.seedProb_run
#check @Bizook.Capstone.M06.Generic.seedProb_run_cond
#print Bizook.Capstone.M06.Generic.condK
#print Bizook.Capstone.M06.Generic.seqLaw
#print Bizook.Capstone.M06.Generic.run
#print Bizook.Capstone.M06.Generic.coinK
#print Bizook.Capstone.M06.Generic.marg
#print Bizook.Capstone.M06.Generic.mass
#print Bizook.Capstone.M06.Generic.l1
#print Bizook.Capstone.M06.Generic.IsDist

-- transitive axioms of every declaration in the module
#print axioms Bizook.Capstone.M06.Generic.mass
#print axioms Bizook.Capstone.M06.Generic.l1
#print axioms Bizook.Capstone.M06.Generic.IsDist
#print axioms Bizook.Capstone.M06.Generic.unif
#print axioms Bizook.Capstone.M06.Generic.push
#print axioms Bizook.Capstone.M06.Generic.l1_nonneg
#print axioms Bizook.Capstone.M06.Generic.mass_sub_add_compl
#print axioms Bizook.Capstone.M06.Generic.abs_mass_sub_le_half_l1
#print axioms Bizook.Capstone.M06.Generic.l1_le_of_forall_mass
#print axioms Bizook.Capstone.M06.Generic.mass_push
#print axioms Bizook.Capstone.M06.Generic.Hist
#print axioms Bizook.Capstone.M06.Generic.Hist.snoc
#print axioms Bizook.Capstone.M06.Generic.Hist.init
#print axioms Bizook.Capstone.M06.Generic.Hist.last
#print axioms Bizook.Capstone.M06.Generic.Hist.init_snoc
#print axioms Bizook.Capstone.M06.Generic.Hist.last_snoc
#print axioms Bizook.Capstone.M06.Generic.Hist.snoc_init_last
#print axioms Bizook.Capstone.M06.Generic.Hist.snoc_inj
#print axioms Bizook.Capstone.M06.Generic.Hist.snocEquiv
#print axioms Bizook.Capstone.M06.Generic.Hist.restrict
#print axioms Bizook.Capstone.M06.Generic.Hist.restrict_self
#print axioms Bizook.Capstone.M06.Generic.Hist.restrict_succ
#print axioms Bizook.Capstone.M06.Generic.Hist.subsingleton_zero
#print axioms Bizook.Capstone.M06.Generic.Hist.sum_succ
#print axioms Bizook.Capstone.M06.Generic.Hist.card_succ
#print axioms Bizook.Capstone.M06.Generic.Hist.card_zero
#print axioms Bizook.Capstone.M06.Generic.Kernels
#print axioms Bizook.Capstone.M06.Generic.seqLaw
#print axioms Bizook.Capstone.M06.Generic.seqLaw_zero
#print axioms Bizook.Capstone.M06.Generic.seqLaw_snoc
#print axioms Bizook.Capstone.M06.Generic.seqLaw_isDist
#print axioms Bizook.Capstone.M06.Generic.l1_seqLaw_le
#print axioms Bizook.Capstone.M06.Generic.mass_seqLaw_close
#print axioms Bizook.Capstone.M06.Generic.mass_seqLaw_eq
#print axioms Bizook.Capstone.M06.Generic.marg
#print axioms Bizook.Capstone.M06.Generic.condK
#print axioms Bizook.Capstone.M06.Generic.marg_nonneg
#print axioms Bizook.Capstone.M06.Generic.marg_self
#print axioms Bizook.Capstone.M06.Generic.marg_zero
#print axioms Bizook.Capstone.M06.Generic.sum_marg_succ
#print axioms Bizook.Capstone.M06.Generic.marg_succ_eq_zero
#print axioms Bizook.Capstone.M06.Generic.seqLaw_condK_eq_marg
#print axioms Bizook.Capstone.M06.Generic.seqLaw_condK
#print axioms Bizook.Capstone.M06.Generic.condK_isDist
#print axioms Bizook.Capstone.M06.Generic.mass_condK
#print axioms Bizook.Capstone.M06.Generic.mass_close_of_cond
#print axioms Bizook.Capstone.M06.Generic.restrict_snoc
#print axioms Bizook.Capstone.M06.Generic.marg_seqLaw
#print axioms Bizook.Capstone.M06.Generic.condK_seqLaw
#print axioms Bizook.Capstone.M06.Generic.seedProb_eq_card_div'
#print axioms Bizook.Capstone.M06.Generic.mass_unif
#print axioms Bizook.Capstone.M06.Generic.unif_isDist
#print axioms Bizook.Capstone.M06.Generic.push_isDist
#print axioms Bizook.Capstone.M06.Generic.run
#print axioms Bizook.Capstone.M06.Generic.run_snoc
#print axioms Bizook.Capstone.M06.Generic.coinK
#print axioms Bizook.Capstone.M06.Generic.coinK_isDist
#print axioms Bizook.Capstone.M06.Generic.push_run_unif
#print axioms Bizook.Capstone.M06.Generic.seedProb_run
#print axioms Bizook.Capstone.M06.Generic.seedProb_view_run_close
#print axioms Bizook.Capstone.M06.Generic.seedProb_run_cond
#print axioms Bizook.Capstone.M06.prob_view_run_close
#print axioms Bizook.Capstone.M06.prob_view_run_close_map
#print axioms Bizook.Capstone.M06.prob_view_run_eq
#print axioms Bizook.Capstone.M06.exists_simulator_of_stagewise
#print axioms Bizook.Capstone.M06.condProb_run_stage
