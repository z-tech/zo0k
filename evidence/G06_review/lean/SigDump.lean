import Bizook.Capstone.TargetsProfiles
/-!
# G06 review — elaborated signatures of every declaration in the three installed modules

Equivalent of `#check @<decl>` for ALL user-facing declarations of `Bizook.Capstone.InterfacesRev2`,
`Bizook.Capstone.TargetsRev2` and `Bizook.Capstone.TargetsProfiles` (auxiliary/internal names,
`match_`/`proof_`/equation lemmas and auto-generated structure/instance names are skipped).
For each declaration we also print which of the instance hypotheses
`[Fintype F]`, `[DecidableEq F]`, `[CharP F 2]` survived elaboration (`inst:` line).
Run: `lake env lean evidence/G06_review/lean/SigDump.lean > evidence/G06_review/lean/SigDump.out 2>&1`
-/
open Lean Elab Command Meta

/-- names of the instance-implicit binders' classes in a type (outer ∀ telescope) -/
partial def instClasses (e : Expr) : MetaM (List String) := do
  forallTelescopeReducing e fun xs _ => do
    let mut out := []
    for x in xs do
      let d ← x.fvarId!.getDecl
      if d.binderInfo.isInstImplicit then
        let t ← instantiateMVars d.type
        out := out ++ [toString (← ppExpr t)]
    return out

elab "#dumpSigs " mod:ident : command => do
  let env ← getEnv
  let some idx := env.getModuleIdx? mod.getId | throwError "module not found"
  let mut names0 : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx then names0 := names0.push n
  let names := names0.qsort (fun a b => a.toString < b.toString)
  for n in names do
    if n.isInternal then continue
    let s := n.toString
    if (s.splitOn "match_").length > 1 || (s.splitOn "proof_").length > 1 || (s.splitOn ".eq_").length > 1
       || (s.splitOn "._").length > 1 || (s.splitOn ".rec").length > 1 || (s.splitOn ".casesOn").length > 1
       || (s.splitOn ".noConfusion").length > 1 || (s.splitOn ".recOn").length > 1 || (s.splitOn ".brecOn").length > 1
       || (s.splitOn ".below").length > 1 || (s.splitOn ".ctorIdx").length > 1 || (s.splitOn ".mk.inj").length > 1
       || (s.splitOn ".ext_iff").length > 1 || (s.splitOn ".sizeOf").length > 1 || (s.splitOn "instDecidable").length > 1
       || (s.splitOn "instRepr").length > 1 || (s.splitOn "instInhabited").length > 1 || (s.splitOn "instDecidableEq").length > 1
       || (s.splitOn ".ofNat").length > 1 || (s.splitOn ".toCtorIdx").length > 1 || (s.splitOn "_cstage").length > 1
       || (s.splitOn ".inj").length > 1 || (s.splitOn ".injEq").length > 1 || (s.splitOn "_sunfold").length > 1
       || (s.splitOn "._unsafe").length > 1 || (s.splitOn ".ctorElim").length > 1 then continue
    let some ci := env.find? n | continue
    let kind := match ci with
      | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .inductInfo _ => "inductive"
      | .ctorInfo _ => "ctor" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque" | _ => "other"
    let (ty, insts) ← liftTermElabM do
      let ty ← ppExpr ci.type
      let insts ← instClasses ci.type
      return (ty, insts)
    logInfo m!"[{kind}] {n} : {ty}\n  inst: {insts}"

#dumpSigs Bizook.Capstone.InterfacesRev2
#dumpSigs Bizook.Capstone.TargetsRev2
#dumpSigs Bizook.Capstone.TargetsProfiles
