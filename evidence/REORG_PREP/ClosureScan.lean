import Bizook.Capstone.Work.H04All
import Lean
open Lean Elab Command Meta

def top : Name := `Bizook.Capstone.H04All.corollary_profileAll

def consts (ci : ConstantInfo) (withVal : Bool) : NameSet :=
  let s := ci.type.getUsedConstantsAsSet
  let s := if withVal then
    match ci with
    | .thmInfo t => t.value.getUsedConstants.foldl (fun a n => a.insert n) s
    | .defnInfo t => t.value.getUsedConstants.foldl (fun a n => a.insert n) s
    | .opaqueInfo t => t.value.getUsedConstants.foldl (fun a n => a.insert n) s
    | _ => s else s
  let s := match ci with
    | .inductInfo i => i.ctors.foldl (fun a n => a.insert n) s
    | .ctorInfo c => s.insert c.induct
    | .recInfo r => r.all.foldl (fun a n => a.insert n) s
    | _ => s
  s

partial def depClosure (env : Environment) (roots : List Name) (withValProofs : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut st := roots
  while !st.isEmpty do
    match st with
    | [] => break
    | n :: rest =>
      st := rest
      if seen.contains n then continue
      seen := seen.insert n
      match env.find? n with
      | none => pure ()
      | some ci =>
        let isThm := match ci with | .thmInfo _ => true | _ => false
        let cs := consts ci (withValProofs || !isThm)
        for c in cs do
          if !seen.contains c then st := c :: st
  return seen

def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def isLocalMod (m : Name) : Bool :=
  let r := m.getRoot
  r == `Bizook || r == `Zook || r == `Review || r == `Upstreaming

run_cmd do
  let env ← getEnv
  let all := depClosure env [top] true
  let stmt := depClosure env [top] false  -- types only for theorems (defs bodies included)
  let stdAx : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let axs ← liftCoreM (Lean.collectAxioms top)
  logInfo m!"AXIOMS(corollary_profileAll) = {axs}"
  let mut locs : Array (Name × Name) := #[]
  let mut byMod : Std.HashMap Name Nat := {}
  let mut statLocal : Array (Name × Name) := #[]
  for n in all.toList do
    let m := modOf env n
    if isLocalMod m then
      locs := locs.push (n, m)
      byMod := byMod.insert m (byMod.getD m 0 + 1)
  for n in stmt.toList do
    let m := modOf env n
    if isLocalMod m then statLocal := statLocal.push (n, m)
  let mods := byMod.toList.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let mut out := ""
  for (m,c) in mods do out := out ++ s!"MOD {m} {c}\n"
  for (n,m) in locs.qsort (fun a b => a.2.toString < b.2.toString || (a.2 == b.2 && a.1.toString < b.1.toString)) do
    out := out ++ s!"DECL {m} {n}\n"
  for (n,m) in statLocal.qsort (fun a b => a.2.toString < b.2.toString || (a.2 == b.2 && a.1.toString < b.1.toString)) do
    out := out ++ s!"STMT {m} {n}\n"
  -- decls whose name root namespace is Zook, with module
  for (n,m) in locs do
    if n.getRoot == `Zook then out := out ++ s!"ZOOKNS {m} {n}\n"
  IO.FS.writeFile "/private/tmp/rp/closure_out.txt" out
  logInfo m!"total depClosure {all.size}, locs {locs.size}, stmt-locs {statLocal.size}"

run_cmd do
  let env ← getEnv
  -- every constant declared in V04All and H04All modules + every Bizook/Review/Upstreaming constant in closure
  let auditMods : List Name := [`Bizook.Capstone.Work.V04All, `Bizook.Capstone.Work.H04All]
  let mut out := ""
  let mut bad := 0
  let mut tot := 0
  for (n, _) in env.constants.map₁.toList do
    let m := modOf env n
    if auditMods.contains m then
      tot := tot + 1
      let axs ← liftCoreM (Lean.collectAxioms n)
      let nonstd := axs.filter (fun a => !(a == ``propext || a == ``Classical.choice || a == ``Quot.sound))
      if !nonstd.isEmpty then
        bad := bad + 1
        out := out ++ s!"NONSTD {n} {nonstd}\n"
  out := out ++ s!"AUDITED {tot} constants in V04All+H04All, nonstd {bad}\n"
  -- whole local closure
  let all := depClosure env [top] true
  let mut tot2 := 0
  let mut bad2 := 0
  let mut axUnion : NameSet := {}
  for n in all.toList do
    if isLocalMod (modOf env n) then
      tot2 := tot2 + 1
      let axs ← liftCoreM (Lean.collectAxioms n)
      for a in axs do axUnion := axUnion.insert a
      let nonstd := axs.filter (fun a => !(a == ``propext || a == ``Classical.choice || a == ``Quot.sound))
      if !nonstd.isEmpty then
        bad2 := bad2 + 1
        out := out ++ s!"NONSTD2 {n} {nonstd}\n"
  out := out ++ s!"CLOSURE-LOCAL audited {tot2}, nonstd {bad2}, union axioms {axUnion.toList}\n"
  -- any axiom declared in env from local modules
  for (n, ci) in env.constants.map₁.toList do
    match ci with
    | .axiomInfo _ => if isLocalMod (modOf env n) then out := out ++ s!"LOCALAXIOM {n}\n"
    | _ => pure ()
  -- unsafe/opaque/implemented_by in closure
  let mut opq := 0
  for n in all.toList do
    match env.find? n with
    | some (.opaqueInfo _) => out := out ++ s!"OPAQUE {n} {modOf env n}\n"; opq := opq+1
    | some ci => if ci.isUnsafe || ci.isPartial then out := out ++ s!"UNSAFE/PARTIAL {n}\n"
    | none => pure ()
  IO.FS.writeFile "/private/tmp/rp/audit_out.txt" out
  logInfo m!"{out.length} chars"

set_option pp.proofs true in
#check @Bizook.Capstone.H04All.corollary_profileAll
#print axioms Bizook.Capstone.H04All.corollary_profileAll
#print axioms Bizook.Capstone.H04All.profileAll
#print axioms Bizook.Capstone.H04All.capstone_profileAll128
#print axioms Bizook.Capstone.H04All.corollary_profileAll_both
#print axioms Bizook.Capstone.V04All.h04_premisesAll
#print axioms Bizook.Capstone.H04.target
#print axioms Bizook.Capstone.H04.corollary_bizookModel128
#print Bizook.Capstone.Targets.capstoneFor
#print ProofTargets.Model.Capstone
