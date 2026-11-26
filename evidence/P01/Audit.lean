import Bizook.Capstone.Work.P01

/-! P01 audit: exact types of the frozen target / slots and transitive axioms of EVERY declaration -/

open Bizook.Capstone.P01

#check @G06R2.P01.Target
#check @target
#check @verifier
#check @decisionCore
#check @readList
#check @reads_holds
#check @hypRP_holds
#check @readSet_verifier
#check @perRound_holds
#check @queriesFor_verifier
#check @chain_last_eq_decisionCore
#check @decisionCore_iff_termChecks
#check @decisionCore_congr
#check @decisionCore_nonconst
#check @verifier_nonconst

#print axioms Bizook.Capstone.P01.Pos
#print axioms Bizook.Capstone.P01.setCell
#print axioms Bizook.Capstone.P01.readAll
#print axioms Bizook.Capstone.P01.overlay
#print axioms Bizook.Capstone.P01.run_readAll_fst
#print axioms Bizook.Capstone.P01.InL
#print axioms Bizook.Capstone.P01.seq_apply_congr
#print axioms Bizook.Capstone.P01.overlay_of_InL
#print axioms Bizook.Capstone.P01.overlay_of_not_InL
#print axioms Bizook.Capstone.P01.readsWithin_readAll
#print axioms Bizook.Capstone.P01.mem_readSet_readAll
#print axioms Bizook.Capstone.P01.posList
#print axioms Bizook.Capstone.P01.mem_posList
#print axioms Bizook.Capstone.P01.InL_posList
#print axioms Bizook.Capstone.P01.agreeOn_overlay
#print axioms Bizook.Capstone.P01.readThenDecide
#print axioms Bizook.Capstone.P01.readsWithin_readThenDecide
#print axioms Bizook.Capstone.P01.readSet_readThenDecide
#print axioms Bizook.Capstone.P01.run_readThenDecide_snd
#print axioms Bizook.Capstone.P01.overlay_posList
#print axioms Bizook.Capstone.P01.run_readThenDecide_fst
#print axioms Bizook.Capstone.P01.termQ
#print axioms Bizook.Capstone.P01.termOK
#print axioms Bizook.Capstone.P01.termOK.decidable
#print axioms Bizook.Capstone.P01.decisionCore
#print axioms Bizook.Capstone.P01.verifier
#print axioms Bizook.Capstone.P01.readList
#print axioms Bizook.Capstone.P01.verifier_eq
#print axioms Bizook.Capstone.P01.decisionCore_iff
#print axioms Bizook.Capstone.P01.mem_s2Set
#print axioms Bizook.Capstone.P01.rev_W1
#print axioms Bizook.Capstone.P01.rev_mask
#print axioms Bizook.Capstone.P01.rev_front
#print axioms Bizook.Capstone.P01.rev_commitW2
#print axioms Bizook.Capstone.P01.rev_gadget
#print axioms Bizook.Capstone.P01.rev_fold
#print axioms Bizook.Capstone.P01.rev_switch
#print axioms Bizook.Capstone.P01.rev_blindQ
#print axioms Bizook.Capstone.P01.rev_blindS2
#print axioms Bizook.Capstone.P01.rev_blindMu
#print axioms Bizook.Capstone.P01.rev_term
#print axioms Bizook.Capstone.P01.fitSwitch_fst_val
#print axioms Bizook.Capstone.P01.qOfChal_val_congr
#print axioms Bizook.Capstone.P01.switchIdx_pos
#print axioms Bizook.Capstone.P01.swQ_mem
#print axioms Bizook.Capstone.P01.last_t_of_nil
#print axioms Bizook.Capstone.P01.termQ_val
#print axioms Bizook.Capstone.P01.termQ_mem
#print axioms Bizook.Capstone.P01.Agree
#print axioms Bizook.Capstone.P01.Agree.fch
#print axioms Bizook.Capstone.P01.Agree.tau
#print axioms Bizook.Capstone.P01.Agree.sw
#print axioms Bizook.Capstone.P01.Agree.cell
#print axioms Bizook.Capstone.P01.lt_blind_of_le
#print axioms Bizook.Capstone.P01.foldIdx_lt_blind
#print axioms Bizook.Capstone.P01.viewOf_cell_congr
#print axioms Bizook.Capstone.P01.viewOf_agree
#print axioms Bizook.Capstone.P01.theta_congr
#print axioms Bizook.Capstone.P01.pub_congr
#print axioms Bizook.Capstone.P01.foldsN_congr
#print axioms Bizook.Capstone.P01.lt_S_of_mu_pos
#print axioms Bizook.Capstone.P01.StageAgree
#print axioms Bizook.Capstone.P01.runAt_congr
#print axioms Bizook.Capstone.P01.kerAt_congr
#print axioms Bizook.Capstone.P01.kEnd_congr
#print axioms Bizook.Capstone.P01.σ2End_congr
#print axioms Bizook.Capstone.P01.runEnd_congr
#print axioms Bizook.Capstone.P01.FEnd_congr
#print axioms Bizook.Capstone.P01.start0_agree
#print axioms Bizook.Capstone.P01.switchStep_agree
#print axioms Bizook.Capstone.P01.stageIn_agree
#print axioms Bizook.Capstone.P01.termChecks_congr
#print axioms Bizook.Capstone.P01.termOK_congr
#print axioms Bizook.Capstone.P01.decisionCore_congr
#print axioms Bizook.Capstone.P01.reads_holds
#print axioms Bizook.Capstone.P01.hypRP_holds
#print axioms Bizook.Capstone.P01.target
#print axioms Bizook.Capstone.P01.readSet_verifier
#print axioms Bizook.Capstone.P01.run_verifier_snd
#print axioms Bizook.Capstone.P01.decisionCore_iff_termChecks
#print axioms Bizook.Capstone.P01.gammaClaim_iff
#print axioms Bizook.Capstone.P01.chain_last_eq_decisionCore
#print axioms Bizook.Capstone.P01.decision_eq_decisionCore
#print axioms Bizook.Capstone.P01.card_readList_le
#print axioms Bizook.Capstone.P01.perRound_holds
#print axioms Bizook.Capstone.P01.queryComplexity_verifier
#print axioms Bizook.Capstone.P01.queriesFor_verifier
#print axioms Bizook.Capstone.P01.blindIdx_pos
#print axioms Bizook.Capstone.P01.blindIdx_lt_rounds
#print axioms Bizook.Capstone.P01.termIdx_eq_blind
#print axioms Bizook.Capstone.P01.jB
#print axioms Bizook.Capstone.P01.posMu
#print axioms Bizook.Capstone.P01.muOnly
#print axioms Bizook.Capstone.P01.cell_muOnly_ne
#print axioms Bizook.Capstone.P01.cell_muOnly_mu
#print axioms Bizook.Capstone.P01.muOnly_agree
#print axioms Bizook.Capstone.P01.foldsN_zero
#print axioms Bizook.Capstone.P01.word_muOnly
#print axioms Bizook.Capstone.P01.gamma0
#print axioms Bizook.Capstone.P01.run0
#print axioms Bizook.Capstone.P01.decisionCore_muOnly
#print axioms Bizook.Capstone.P01.decisionCore_nonconst
#print axioms Bizook.Capstone.P01.verifier_nonconst
