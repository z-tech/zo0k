import Bizook.Capstone.Work.R00

open Bizook.Capstone.R00

-- definitions (data)
#print axioms viewOf
#print axioms TView.trunc
#print axioms D1
#print axioms D2
#print axioms pub
#print axioms stageIn
#print axioms foldClaim
#print axioms switchClaim
#print axioms gammaClaim
#print axioms claimOfKind
#print axioms claimAt
#print axioms chain
#print axioms retained
#print axioms oracleRound
#print axioms stageRound
#print axioms stageOfKind
-- the frozen target
#print axioms chain_last
-- structural / non-degeneracy
#print axioms chain_of_ne
#print axioms chain_zero
#print axioms chain_one_of_D1_none
#print axioms claimAt_of_kind
-- adapters and view agreement
#print axioms fitTau_self
#print axioms fitSwitch_self
#print axioms natOf2_restrict
#print axioms foldN_eq_foldCols
#print axioms viewOf_take
#print axioms viewOf_take_snoc
#print axioms W1w_viewOf
#print axioms D1_viewOf_full
#print axioms fch_viewOf
#print axioms tau_viewOf
#print axioms sw_viewOf
-- adjacent-interface bridges
#print axioms C1leaf_iff_mle
#print axioms frontSumAfter_congr
#print axioms frontSumAfter_full
#print axioms frontRun_succ
#print axioms eta_of_start0
#print axioms foldClaim_succ
#print axioms foldClaim_end_iff
#print axioms switchClaim_iff_start
#print axioms stageEnd_of_gammaPre
#print axioms sum_block_reindex
#print axioms sigma2Next_inner
#print axioms DClaim_r0
#print axioms foldClaim_start_end
#print axioms levelAt_eq_get
#print axioms levelAt_zero
#print axioms levelAt_last
-- inventory invariants
#print axioms stageBase_succ
#print axioms switchIdx_lt_blindIdx
#print axioms retained_fold_before
#print axioms retained_switch_before
#print axioms retained_gamma_before
