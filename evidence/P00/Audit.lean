import Bizook.Capstone.Work.P00

open Bizook.Capstone.P00

-- the frozen target and its children
#print axioms target
#print axioms w1_holds
#print axioms w2_holds
-- coins
#print axioms coinDim
#print axioms coinsFinite
#print axioms coinsNonempty
#print axioms card_coins
-- the prover slot and its state (data)
#print axioms prover
#print axioms proverKind
#print axioms chv
#print axioms zeroPf
#print axioms padsL0
#print axioms padsN
#print axioms w1Cols
#print axioms colsAt
#print axioms vEnd
#print axioms oracleCols
#print axioms foldObs
#print axioms aAt
#print axioms bAt
#print axioms f2H
#print axioms frontMsgAt
#print axioms foldMsgAt
#print axioms kLast
#print axioms σ2Last
#print axioms vLast
#print axioms muPrimeH
#print axioms blindCell
#print axioms termCell
-- message algebra (data) and structural lemmas
#print axioms wordCell
#print axioms wordCell_flat
#print axioms unflatten_wordCell
#print axioms frontPt
#print axioms frontCubeSum
#print axioms frontObsAt
#print axioms frontMsgOf
#print axioms frontMsgsFn
#print axioms frontPt_congr
#print axioms frontMsgOf_congr
#print axioms frontMsgsFn_causal
#print axioms loIdx
#print axioms hiIdx
#print axioms stageObsAt
#print axioms foldMsgOf
#print axioms foldMsgFn
#print axioms muPre
#print axioms maskOffset_eq
#print axioms muPre_succ
#print axioms muPre_le_succ
#print axioms muPre_mono
#print axioms muPre_length
#print axioms maskCell
#print axioms maskCell_at
#print axioms f2Of
#print axioms f2Of_pad
#print axioms auxOf_f2Of
#print axioms stageMaskOf_f2Of
#print axioms prover_of_kind
#print axioms honest_apply
#print axioms chv_take
#print axioms chv_fch
#print axioms chv_tau
#print axioms chv_sw
#print axioms alpha_chv
