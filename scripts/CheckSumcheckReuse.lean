import Zook.Char2
import SumcheckProtocol.Properties.Lemmas.SoundnessLemmas
import Lean
/-! Both the Zook capstone round certificates and z-lean's own per-round soundness must reach the
shared round-agreement core. The encoded-fold theorem must also occur in the capstone proof. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let agreement := ``IOPKnowledge.RoundReduction.card_agree_le_poly
  let fold := ``IOPKnowledge.EncodedFold.count
  let capstone := ``Zook.Char2.Capstone.H04All.corollary_profileAll
  for (root, target) in #[(``Zook.Char2.Capstone.R06.alpha_holds, agreement),
      (capstone, agreement), (``prob_single_round_accepts_and_disagree_le_k, agreement),
      (``Zook.Char2.Capstone.C06.fold_holds, fold), (capstone, fold)] do
    let mut todo := [root]
    let mut seen : NameSet := {}
    let mut found := false
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      if n == target then
        found := true
        break
      if let some ci := env.find? n then
        todo := ci.getUsedConstantsAsSet.toList ++ todo
    unless found do throwError "{root} does not depend on {target}"
    logInfo m!"Verified dependency: {root} → {target}"
