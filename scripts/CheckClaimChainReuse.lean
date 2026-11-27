import Zook.Char2
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let target := ``IOPKnowledge.ClaimChain.knowledgeSoundWith_of_claimChain_of_terminal
  for root in #[``Zook.Char2.Capstone.H04All.corollary_profileAll,
      ``Zook.Char2.Capstone.H04All.capstone_profileAll128] do
    let mut todo := [root]
    let mut seen : NameSet := {}
    let mut found := false
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      if n == target then found := true; break
      if let some ci := env.find? n then
        todo := ci.getUsedConstantsAsSet.toList ++ todo
    unless found do throwError "FAIL: {root} does NOT reach {target}"
    logInfo m!"OK: {root} transitively uses {target}"
