import Zook.Char2
import Lean
/-!
Whole-closure statement-preservation check (F10 policy). Walk the capstone statement closure exactly
as tools/SpecFingerprint.lean does, map every constant name back through `renames` (relocations to
the library), rename the constants inside its type and value the same way, re-hash, and compare the
resulting `name typeHash valueHash` lines with the BASELINE fingerprint. Success means the capstone
statement closure is the baseline one up to the listed relocations — term for term.
-/
open Lean Elab Command

/-- (new prefix, old prefix): library relocations accepted so far. -/
def renames : List (Name × Name) := [
  (`IOPKnowledge.Query.Pos, `Zook.Char2.Capstone.P01.Pos),
  (`IOPKnowledge.Query.posList, `Zook.Char2.Capstone.P01.posList),
  (`IOPKnowledge.Query.readAll, `Zook.Char2.Capstone.P01.readAll),
  (`IOPKnowledge.Query.readThenDecide, `Zook.Char2.Capstone.P01.readThenDecide),
  (`IOPKnowledge.Query.setCell, `Zook.Char2.Capstone.P01.setCell),
  (`IOPKnowledge.Folding, `Upstreaming.Folding)]

def renameName (n : Name) : Name := Id.run do
  for (a, b) in renames do
    if a.isPrefixOf n then return n.replacePrefix a b
  return n

def renameExpr (e : Expr) : Expr :=
  e.replace fun
    | .const n us => some (.const (renameName n) us)
    | _ => none

def ownedPrefixes : List String :=
  ["Zook", "Review", "Upstreaming", "IOPKnowledge", "SumcheckProtocol", "LinearCodes",
   "InteractiveProtocol", "Upstream"]

def isOwned (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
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
    let (valH, next) : UInt64 × Array Name := match ci with
      | .defnInfo d => ((renameExpr d.value).hash, d.value.getUsedConstants)
      | .opaqueInfo d => ((renameExpr d.value).hash, d.value.getUsedConstants)
      | .inductInfo d => (0, d.ctors.toArray)
      | _ => (0, #[])
    out := out.push s!"{renameName n} {(renameExpr ci.type).hash} {valH}"
    todo := (ci.type.getUsedConstants ++ next).toList ++ todo
  let sorted := out.qsort (· < ·)
  let base := (← IO.FS.lines "planning/reusable-lean/baseline-spec-fingerprint.txt").filter
    (fun l => !l.startsWith "TOTAL")
  let baseSorted := base.qsort (· < ·)
  if sorted == baseSorted then
    logInfo m!"PRESERVED: {sorted.size} statement-closure constants equal the baseline up to {renames.length} relocations"
  else
    let missing := baseSorted.filter (fun l => !sorted.contains l)
    let extra := sorted.filter (fun l => !baseSorted.contains l)
    throwError "NOT PRESERVED: {missing.size} baseline lines unmatched, {extra.size} new lines; first missing {missing.toList.map (fun l => (l.splitOn " ").head!)}; first new {extra.toList.map (fun l => (l.splitOn " ").head!)}"
