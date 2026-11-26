import Bizook
import Lean

/-!
# H02 delta — kernel/dependency audit of `Work/V04All` and `Work/H04All` (meta-level, read-only)

Run from the Lake root of the isolated clean clone:
`lake env lean <repo>/evidence/H02/delta/AxiomAudit.lean`

1. For EVERY constant declared in the two new modules (theorems, defs, instances, auxiliary and
   internal declarations: `match_`, `_proof_`, equation lemmas, `_unfold`, …) compute
   `Lean.collectAxioms` and report any axiom outside `{propext, Classical.choice, Quot.sound}`.
   Also report every `unsafe` / `partial` / `opaque` / `implemented_by` / `@[extern]` constant
   declared in them, and any constant whose name contains `native_decide`.
2. List every `axiom` declaration in the whole imported environment (now including V04All/H04All).
3. Transitive closure (types + values + proofs) of the delta headline theorems: axioms reached,
   unsafe / partial / opaque / extern constants, constants per package, and the set of PROJECT
   constants reached that were NOT in the H02-audited headline closure (i.e. new trusted surface).
4. Statement closure (types + definition bodies, no proofs) of the delta headlines: project-level
   `noncomputable` definitions and definitions that use a `Classical` choice constant directly.
5. `#print axioms` of each delta headline, one by one.
-/

open Lean Elab Command Meta

namespace H02Delta

def auditedModules : List Name :=
  [`Bizook.Capstone.Work.V04All, `Bizook.Capstone.Work.H04All]

def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- the delta headlines (task brief) plus the V04All theorems the H03 text would cite -/
def headline : List Name :=
  [`Bizook.Capstone.H04All.profileAll, `Bizook.Capstone.H04All.corollary_profileAll,
   `Bizook.Capstone.H04All.capstone_profileAll128, `Bizook.Capstone.H04All.corollary_profileAll_both,
   `Bizook.Capstone.V04All.v04profileAll, `Bizook.Capstone.V04All.v04profileAll_both,
   `Bizook.Capstone.V04All.h04_premisesAll, `Bizook.Capstone.V04All.rsParamsAll,
   `Bizook.Capstone.V04All.admissibleN_allRule, `Bizook.Capstone.V04All.admissibleNAll_allRule,
   `Bizook.Capstone.V04All.rule_eq_allTable, `Bizook.Capstone.V04All.gridAll,
   `Bizook.Capstone.V04All.noShapeBelow, `Bizook.Capstone.V04All.lamAll_table,
   `Bizook.Capstone.V04All.genAt_ok, `Bizook.Capstone.V04All.genAt_t_spec,
   `Bizook.Capstone.V04All.ledger_bracketsAll, `Bizook.Capstone.V04All.cost_tableAll,
   `Bizook.Capstone.V04All.v04profileAll_readingB, `Bizook.Capstone.V04All.not_v04profileAll_readingC]

/-- the H02 (r2) audited headline roots, to isolate the NEW trusted surface -/
def oldHeadline : List Name :=
  [`Bizook.Capstone.H00.target, `Bizook.Capstone.H00.named, `Bizook.Capstone.H00.rs,
   `Bizook.Capstone.H00.capstone_profile, `Bizook.Capstone.H00.capstone_bizookModel128,
   `Bizook.Capstone.H04.target, `Bizook.Capstone.H04.body, `Bizook.Capstone.H04.profile,
   `Bizook.Capstone.H04.corollary_bizookModel128, `Bizook.Capstone.H04.corollary_profile,
   `Bizook.Capstone.H04.capstone_profile128]

def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `_current

def pkgOf (m : Name) : String :=
  let r := m.getRoot.toString
  if r == "Mathlib" then "Mathlib"
  else if r == "ArkLib" then "ArkLib"
  else if r == "CompPoly" then "CompPoly"
  else if r == "VCVio" || r == "ToMathlib" then "VCVio"
  else if r == "LinearCodes" || r == "SumcheckProtocol" || r == "InteractiveProtocol" ||
      r == "Upstream" || r == "Hasher" || r == "VectorCommitment" || r == "PCP" || r == "Kilian" then
    "z-lean(sumcheck)"
  else if r == "Bizook" || r == "Review" || r == "Upstreaming" || r == "Zook" then "bizook-repo:" ++ r
  else if r == "Init" || r == "Std" || r == "Lean" then "core"
  else if r == "Batteries" then "Batteries"
  else if r == "Aesop" then "Aesop"
  else r

def projectRoot (m : Name) : Bool :=
  let r := m.getRoot.toString
  r == "Bizook" || r == "Review" || r == "Upstreaming" || r == "Zook"

/-- transitive closure over constants; `withProofs = false` skips theorem values -/
partial def closure (env : Environment) (roots : List Name) (withProofs : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := roots.toArray
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => pure ()
    | some ci =>
      let mut es : Array Expr := #[ci.type]
      match ci with
      | .thmInfo v => if withProofs then es := es.push v.value
      | .defnInfo v => es := es.push v.value
      | .opaqueInfo v => es := es.push v.value
      | .inductInfo v =>
          for c in v.ctors do todo := todo.push c
      | .ctorInfo v => todo := todo.push v.induct
      | .recInfo v =>
          for r in v.rules do es := es.push r.rhs
      | _ => pure ()
      for e in es do
        for c in e.getUsedConstants do
          if !seen.contains c then todo := todo.push c
  return seen

def choiceConsts : List Name :=
  [``Classical.choice, ``Classical.choose, ``Classical.epsilon, ``Classical.propDecidable,
   ``Classical.decEq, ``Classical.dec, ``Classical.decPred, ``Classical.decRel,
   ``Classical.ofNonempty, ``Classical.arbitrary, ``Classical.indefiniteDescription,
   ``Classical.strongIndefiniteDescription, ``Exists.choose, ``Nonempty.some]

elab "#delta_module_axioms" : command => do
  let env ← getEnv
  let mut total : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut odd : Array String := #[]
  let mut hist : Std.HashMap String Nat := {}
  for m in auditedModules do
    let some idx := env.getModuleIdx? m | logError m!"module {m} not found"; continue
    let md := env.header.moduleData[idx.toNat]!
    let mut nThm : Nat := 0
    let mut nAll : Nat := 0
    let mut nPublic : Nat := 0
    for n in md.constNames do
      nAll := nAll + 1
      if !n.isInternal then nPublic := nPublic + 1
      let axs ← Lean.collectAxioms n
      let key := toString (axs.qsort Name.lt)
      hist := hist.insert key ((hist.getD key 0) + 1)
      let extra := axs.filter (fun a => !stdAxioms.contains a)
      if !extra.isEmpty then bad := bad.push (n, extra)
      if (toString n).contains "native_decide" || (toString n).contains "_native" then
        odd := odd.push s!"native-named constant {n}"
      match env.find? n with
      | some ci =>
          if ci.isUnsafe then odd := odd.push s!"unsafe {n}"
          match ci with
          | .thmInfo _ => nThm := nThm + 1
          | .opaqueInfo _ => odd := odd.push s!"opaque {n}"
          | .axiomInfo _ => odd := odd.push s!"AXIOM {n}"
          | .defnInfo v => if v.safety == .partial then odd := odd.push s!"partial {n}"
          | _ => pure ()
          if (Lean.Compiler.getImplementedBy? env n).isSome || Lean.isExtern env n then
            odd := odd.push s!"implemented_by/extern {n}"
      | none => odd := odd.push s!"not found {n}"
    total := total + nAll
    logInfo m!"{m}: {nAll} constants ({nPublic} non-internal; {nThm} theorems incl. auxiliary)"
  let hs := hist.toList.map (fun (a, b) => s!"{b} x {a}")
  logInfo m!"axiom-set histogram over all {total} constants: {hs}"
  if bad.isEmpty then
    logInfo m!"DELTA MODULE AXIOM AUDIT: {total} constants in {auditedModules.length} modules; NONE uses an axiom outside propext/Classical.choice/Quot.sound"
  else
    for (n, a) in bad do
      logWarning m!"NONSTANDARD AXIOM: {n} uses {a}"
  if odd.isEmpty then
    logInfo m!"no unsafe / partial / opaque / axiom / implemented_by / extern / native-named constant declared in the delta modules"
  else
    logWarning m!"flagged constants: {odd}"

elab "#delta_env_axioms" : command => do
  let env ← getEnv
  let mut out : Array String := #[]
  let mut nat : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if (toString n).contains "native_decide" then nat := nat.push n
    match ci with
    | .axiomInfo _ => out := out.push s!"{n}  [{modOf env n}]  isUnsafe={ci.isUnsafe}"
    | _ => pure ()
  let sorted := out.qsort (· < ·)
  logInfo m!"ALL axiom declarations in the imported environment ({sorted.size}):\n{String.intercalate "\n" sorted.toList}"
  logInfo m!"constants whose name contains `native_decide` anywhere in the environment: {nat.size} {nat}"

elab "#delta_headline_closure" : command => do
  let env ← getEnv
  for h in headline do
    if (env.find? h).isNone then logError m!"headline {h} not found"
  let cl := closure env headline true
  let old := closure env oldHeadline true
  let mut axs : Array Name := #[]
  let mut opq : Array String := #[]
  let mut ext : Array String := #[]
  let mut uns : Array Name := #[]
  let mut partialDefs : Array Name := #[]
  let mut pkgCount : Std.HashMap String Nat := {}
  let mut newProj : Std.HashMap String Nat := {}
  let mut newProjOutsideDelta : Array String := #[]
  for n in cl.toList do
    let some ci := env.find? n | continue
    let m := modOf env n
    let pk := pkgOf m
    pkgCount := pkgCount.insert pk ((pkgCount.getD pk 0) + 1)
    match ci with
    | .axiomInfo _ => axs := axs.push n
    | .opaqueInfo _ => opq := opq.push s!"{n} [{m}]"
    | .defnInfo v => if v.safety == .partial then partialDefs := partialDefs.push n
    | _ => pure ()
    if ci.isUnsafe then uns := uns.push n
    if (Lean.Compiler.getImplementedBy? env n).isSome || Lean.isExtern env n then
      ext := ext.push s!"{n} [{m}]"
    if !old.contains n then
      let k := toString m
      newProj := newProj.insert k ((newProj.getD k 0) + 1)
      if projectRoot m && !auditedModules.contains m then
        newProjOutsideDelta := newProjOutsideDelta.push s!"{n} [{m}]"
  let pk := pkgCount.toList.map (fun (a, b) => s!"{a}: {b}")
  logInfo m!"DELTA HEADLINE CLOSURE (types + values + proofs) of {headline.length} roots: {cl.size} constants\nper package: {pk}"
  logInfo m!"axioms reached: {axs}"
  logInfo m!"unsafe constants reached: {uns}"
  logInfo m!"partial defs reached: {partialDefs}"
  logInfo m!"opaque constants reached ({opq.size}):\n{String.intercalate "\n" (opq.qsort (· < ·)).toList}"
  logInfo m!"implemented_by / extern constants reached: {ext.size}"
  logInfo m!"H02 (r2) headline closure, recomputed in this environment: {old.size} constants"
  logInfo m!"constants in the delta closure NOT in the H02 headline closure, per module: {newProj.toList}"
  logInfo m!"of these, PROJECT constants outside V04All/H04All ({newProjOutsideDelta.size}):\n{String.intercalate "\n" (newProjOutsideDelta.qsort (· < ·)).toList}"

elab "#delta_statement_closure" : command => do
  let env ← getEnv
  let roots := [`Bizook.Capstone.H04All.profileAll, `Bizook.Capstone.H04All.corollary_profileAll,
    `Bizook.Capstone.H04All.capstone_profileAll128, `Bizook.Capstone.H04All.corollary_profileAll_both,
    `Bizook.Capstone.V04All.v04profileAll]
  let cl := closure env roots false
  let mut nc : Array String := #[]
  let mut ch : Array String := #[]
  let mut cnt : Nat := 0
  for n in cl.toList do
    let some ci := env.find? n | continue
    let m := modOf env n
    if !projectRoot m then continue
    match ci with
    | .defnInfo v =>
        cnt := cnt + 1
        if Lean.isNoncomputable env n then nc := nc.push s!"{n} [{m}]"
        let used := v.value.getUsedConstants
        let cs := used.filter (fun c => choiceConsts.contains c)
        if !cs.isEmpty then ch := ch.push s!"{n} [{m}] uses {cs}"
    | _ => pure ()
  logInfo m!"STATEMENT CLOSURE (types + def bodies, NO proofs) of the 5 task headlines: {cl.size} constants; project-level defs: {cnt}"
  logInfo m!"project-level NONCOMPUTABLE defs in the statements ({nc.size}):\n{String.intercalate "\n" (nc.qsort (· < ·)).toList}"
  logInfo m!"project-level defs whose body directly uses a Classical choice constant ({ch.size}):\n{String.intercalate "\n" (ch.qsort (· < ·)).toList}"

end H02Delta

#delta_module_axioms
#delta_env_axioms
#delta_headline_closure
#delta_statement_closure

-- the task headlines, one by one (standard `#print axioms`)
#print axioms Bizook.Capstone.H04All.profileAll
#print axioms Bizook.Capstone.H04All.corollary_profileAll
#print axioms Bizook.Capstone.H04All.capstone_profileAll128
#print axioms Bizook.Capstone.H04All.corollary_profileAll_both
#print axioms Bizook.Capstone.V04All.v04profileAll
#print axioms Bizook.Capstone.V04All.v04profileAll_both
#print axioms Bizook.Capstone.V04All.h04_premisesAll
#print axioms Bizook.Capstone.V04All.rsParamsAll
#print axioms Bizook.Capstone.V04All.admissibleN_allRule
#print axioms Bizook.Capstone.V04All.rule_eq_allTable
#print axioms Bizook.Capstone.V04All.gridAll
#print axioms Bizook.Capstone.V04All.ledger_bracketsAll
