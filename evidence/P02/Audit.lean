import Bizook.Capstone.Work.P02

open Bizook.Capstone.P02

-- the frozen target and its instantiations
#print axioms target
#print axioms target_params
#print axioms claims_params
-- honest claims on the full honest view
#print axioms claimW2_H
#print axioms claimEta_H
#print axioms eta_eq_H
#print axioms claimFold_H
#print axioms frontClaim_H
#print axioms R_H
#print axioms D1_H
#print axioms D2_H
#print axioms W1w_H
#print axioms W2w_H
#print axioms phi_zero
-- stage invariant
#print axioms stage_all
#print axioms runInv_of_start
#print axioms startAt_zero
#print axioms startAt_succ
#print axioms end_eq
#print axioms FEnd_H
#print axioms word_H
#print axioms foldMsg_H
#print axioms fold_cell
#print axioms foldObs_eq
-- layout / index / linearity
#print axioms msgCell_placeNext
#print axioms pair_placeNext
#print axioms stepAdm_of_shape
#print axioms foldsN_lin
#print axioms foldIdx_lt
#print axioms switchIdx_lt
-- congruence (prefix agreement) and transfer
#print axioms stageIn_congr
#print axioms stageIn_kerσ_congr
#print axioms runAt_congr
#print axioms pub_congr
#print axioms foldMsgAt_congr
#print axioms oracleCols_congr
#print axioms honest_cell
#print axioms frontClaim_transfer
#print axioms commitW1_transfer
#print axioms PhiLam_pub_congr
#print axioms foldClaim_congr
