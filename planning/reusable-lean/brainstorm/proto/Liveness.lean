import Zook.Char2
import Lean
/-! Liveness of project declarations: reachability from the public theorems through every
used constant (types AND proof terms), plus use counts. Output TSV:
module name kind live uses simp. Caveat: rfl-lemmas used only by dsimp/simp may not appear in
proof terms, so `simp=1` rows with live=0 need care. -/
open Lean Elab Command Meta

def owned : List String := ["Zook", "Review", "Upstreaming"]

def modOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | none => "?"
  | some idx => (env.header.moduleNames[idx.toNat]!).toString

def isOwnedMod (m : String) : Bool := owned.any (fun p => m == p || m.startsWith (p ++ "."))

def usedOf (ci : ConstantInfo) : Array Name :=
  let v : Array Name := match ci with
    | .defnInfo d => d.value.getUsedConstants
    | .thmInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants
    | .inductInfo d => d.ctors.toArray
    | _ => #[]
  ci.type.getUsedConstants ++ v

run_cmd do
  let env ← getEnv
  let simpThms ← liftTermElabM <| getSimpTheorems
  let roots : Array Name := #[
    ``Zook.Char2.Capstone.H04All.corollary_profileAll,
    ``Zook.Char2.Capstone.H04All.corollary_profileAll_both,
    ``Zook.Char2.Capstone.H04All.capstone_profileAll128,
    ``Zook.Char2.Capstone.CommittedVerifier.checked_of_verify,
    ``Zook.Char2.Capstone.CommittedVerifier.binding_break_of_verify,
    ``Zook.Char2.Capstone.CommittedVerifier.verify_honest,
    ``Zook.Char2.Capstone.CommittedVerifier.accepts_honest,
    ``Zook.Char2.Capstone.CommittedVerifier.forestComplete]
  -- owned constants and use counts
  let mut uses : Std.HashMap Name Nat := {}
  let mut ownedNames : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let m := modOf env n
    unless isOwnedMod m do continue
    ownedNames := ownedNames.push n
    for u in usedOf ci do
      if u != n then uses := uses.insert u (uses.getD u 0 + 1)
  -- reachability (through owned and non-owned alike, but only expand owned + z-lean)
  let mut seen : NameSet := {}
  let mut todo : List Name := roots.toList
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let m := modOf env n
    unless isOwnedMod m do continue
    let some ci := env.find? n | continue
    todo := (usedOf ci).toList ++ todo
  for n in ownedNames do
    let some ci := env.find? n | continue
    let kind := match ci with
      | .defnInfo _ => "def" | .thmInfo _ => "thm" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor"
      | .recInfo _ => "rec" | .opaqueInfo _ => "opaque" | .axiomInfo _ => "axiom" | _ => "other"
    let live := if seen.contains n then 1 else 0
    let simp := if simpThms.isLemma (.decl n) then 1 else 0
    IO.println s!"{modOf env n}\t{n}\t{kind}\t{live}\t{uses.getD n 0}\t{simp}"
