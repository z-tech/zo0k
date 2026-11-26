import Lean
import Bizook
open Lean Meta Elab

def isLeaf (n : Name) : Bool :=
  (`CharTwo).isPrefixOf n || (`ringChar).isPrefixOf n

def interesting (m : Name) : Bool :=
  (`Bizook).isPrefixOf m || (`Upstreaming).isPrefixOf m

run_cmd Lean.Elab.Command.liftTermElabM do
  let env ← getEnv
  let mut direct : Std.HashMap Name (Array Name) := {}   -- decl -> leaf consts used
  let mut edges : Std.HashMap Name (Array Name) := {}
  let mut modOf : Std.HashMap Name Name := {}
  for (n, ci) in env.constants.map₁.toList do
    match env.getModuleIdxFor? n with
    | none => pure ()
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      if interesting m then
        modOf := modOf.insert n m
        let v ← (match ci with | .thmInfo t => pure t.value | .defnInfo d => pure d.value | .opaqueInfo o => pure o.value | _ => pure (Expr.const `x []))
        let used := (v.getUsedConstants)
        let ty := ci.type.getUsedConstants
        let all := used ++ ty
        let lf := all.filter isLeaf
        if !lf.isEmpty then direct := direct.insert n lf
        edges := edges.insert n (all.filter fun c => (env.getModuleIdxFor? c).map (fun j => interesting env.header.moduleNames[j.toNat]!) |>.getD false)
  -- transitive closure: reach[n] = set of direct-leaf decls reachable
  let mut memo : Std.HashMap Name (Std.HashSet Name) := {}
  -- iterative DFS with memo via fixpoint on module graph is expensive; do per-decl DFS with visited global cache of "tainted" bool
  let mut tainted : Std.HashMap Name Bool := {}
  let names := modOf.toList.map (·.1)
  -- fixpoint
  for n in names do
    if direct.contains n then tainted := tainted.insert n true
  let mut changed := true
  let mut iter := 0
  while changed && iter < 200 do
    changed := false
    iter := iter + 1
    for n in names do
      if tainted.getD n false then continue
      let es := edges.getD n #[]
      if es.any (fun c => tainted.getD c false) then
        tainted := tainted.insert n true
        changed := true
  -- leaf module sets
  let mut reach : Std.HashMap Name (Std.HashSet Name) := {}
  for n in names do
    if direct.contains n then reach := reach.insert n (({} : Std.HashSet Name).insert (modOf.getD n .anonymous))
  changed := true
  iter := 0
  while changed && iter < 300 do
    changed := false
    iter := iter + 1
    for n in names do
      let es := edges.getD n #[]
      let mut cur := reach.getD n {}
      let before := cur.size
      for c in es do
        if let some s := reach.get? c then
          for x in s do cur := cur.insert x
      if cur.size > before then
        reach := reach.insert n cur
        changed := true
  let mut modsReach : Std.HashMap Name (Std.HashSet Name) := {}
  for n in names do
    let m := modOf.getD n .anonymous
    let cur := modsReach.getD m {}
    let mut c2 := cur
    for x in (reach.getD n {}) do c2 := c2.insert x
    modsReach := modsReach.insert m c2
  for (m, s) in modsReach.toList do
    if !s.isEmpty then IO.println s!"MR {m} <- {s.toList}"
  for n in names do
    let nm := n.toString
    if (nm.endsWith ".target" || nm.endsWith ".Target" || nm.endsWith "target_params" || nm.endsWith "target_field128") && (`Bizook.Capstone.Work).isPrefixOf (modOf.getD n .anonymous) then
      IO.println s!"TGT {n} tainted={tainted.getD n false} leafmods={(reach.getD n {}).toList}"
