import Zook.Char2
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for root in #[``Zook.Char2.Capstone.R06.alpha_holds,
      ``Zook.Char2.Capstone.H04All.corollary_profileAll] do
    let mut todo := [root]
    let mut seen : NameSet := {}
    let mut found := false
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      if n == ``agreement_set_card_le then
        found := true
        break
      if let some ci := env.find? n then
        todo := ci.getUsedConstantsAsSet.toList ++ todo
    unless found do throwError "{root} does not depend on z-lean agreement"
    logInfo m!"Verified dependency: {root} → agreement_set_card_le"
