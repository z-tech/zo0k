import Zook.Char2
import Lean
/-!
Statement fingerprint of the public capstone theorems.

Walks every constant reachable from the capstone *types* through definition bodies
(defs, abbrevs, instances, structures/inductives and their constructors), never through
theorem proofs, restricted to project-owned modules (Zook, Review, Upstreaming and the
z-lean libraries). Prints one line `name hash(type) hash(value)` per constant, sorted.
Unchanged output = unchanged statement semantics (up to Mathlib/ArkLib, which are pinned).
A rename or relocation changes the output and then needs an explicit equivalence check.
-/
open Lean Elab Command Meta

def ownedPrefixes : List String :=
  ["Zook", "Review", "Upstreaming", "IOPKnowledge", "SumcheckProtocol", "LinearCodes",
   "InteractiveProtocol", "Upstream"]

def isOwned (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true -- declared in the current file (none expected)
  | some idx =>
    let m := (env.header.moduleNames[idx.toNat]!).toString
    ownedPrefixes.any (fun p => m == p || m.startsWith (p ++ "."))

run_cmd do
  let env ← getEnv
  let roots := #[``Zook.Char2.Capstone.H04All.corollary_profileAll,
                 ``Zook.Char2.Capstone.H04All.corollary_profileAll_both,
                 ``Zook.Char2.Capstone.H04All.capstone_profileAll128]
  let mut todo : List Name := []
  for r in roots do
    let some ci := env.find? r | throwError "missing {r}"
    todo := ci.type.getUsedConstants.toList ++ todo
  let mut seen : NameSet := {}
  let mut out : Array String := #[]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    unless isOwned env n do continue
    let some ci := env.find? n | continue
    let tyH := ci.type.hash
    let (valH, next) : UInt64 × Array Name := match ci with
      | .defnInfo d => (d.value.hash, d.value.getUsedConstants)
      | .opaqueInfo d => (d.value.hash, d.value.getUsedConstants)
      | .inductInfo d => (0, d.ctors.toArray)
      | .ctorInfo _ => (0, #[])
      | .recInfo _ => (0, #[])
      | _ => (0, #[]) -- theorems: statement only, proofs excluded
    out := out.push s!"{n} {tyH} {valH}"
    todo := (ci.type.getUsedConstants ++ next).toList ++ todo
  let sorted := out.qsort (· < ·)
  for l in sorted do IO.println l
  IO.println s!"TOTAL {sorted.size} constants"
