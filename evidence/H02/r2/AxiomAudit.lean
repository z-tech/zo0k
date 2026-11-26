import Bizook
import Lean

/-!
# H02 — independent kernel/dependency audit (meta-level, read-only)

Run: `lake env lean evidence/H02/r2/AxiomAudit.lean` (from the Lake root).

1. For EVERY constant declared in the audited Work modules (theorems, defs, instances, auxiliary
   and internal declarations alike) compute `Lean.collectAxioms` and report any axiom outside
   `{propext, Classical.choice, Quot.sound}`.
2. List every `axiom` declaration in the whole imported environment that is not one of the three
   standard ones / Lean's own built-ins, together with its module.
3. For the headline theorems compute the FULL transitive closure (types and values, proofs
   included) and report: axioms reached; `opaque` constants (incl. `partial def`s) reached;
   constants with `implemented_by` / `@[extern]`; unsafe constants; the number of constants per
   package; and the ArkLib / z-lean / CompPoly / VCVio constants reached.
4. For the headline STATEMENTS only (types + definition bodies, no theorem proofs) list the
   project-level (`Bizook`, `G06R2`, `Review`-namespaces, `Upstreaming`) definitions reached that
   are `noncomputable`, and those whose body mentions a `Classical.*` choice constant directly.
-/

open Lean Elab Command Meta

namespace H02Audit

def auditedModules : List Name :=
  [`Bizook.Capstone.Work.H00, `Bizook.Capstone.Work.H04, `Bizook.Capstone.Work.S01,
   `Bizook.Capstone.Work.S06, `Bizook.Capstone.Work.M07, `Bizook.Capstone.Work.M08,
   `Bizook.Capstone.Work.V01, `Bizook.Capstone.Work.V02, `Bizook.Capstone.Work.V03,
   `Bizook.Capstone.Work.V04, `Bizook.Capstone.Work.P05]

def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def headline : List Name :=
  [`Bizook.Capstone.H00.target, `Bizook.Capstone.H00.named, `Bizook.Capstone.H00.rs,
   `Bizook.Capstone.H00.capstone_profile, `Bizook.Capstone.H00.capstone_bizookModel128,
   `Bizook.Capstone.H04.target, `Bizook.Capstone.H04.body, `Bizook.Capstone.H04.profile,
   `Bizook.Capstone.H04.corollary_bizookModel128, `Bizook.Capstone.H04.corollary_profile,
   `Bizook.Capstone.H04.capstone_profile128]

/-- module of a constant -/
def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `_current

/-- coarse package of a module name -/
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

def projectRoot (m : Name) : Bool :=
  let r := m.getRoot.toString
  r == "Bizook" || r == "Review" || r == "Upstreaming" || r == "Zook"

elab "#h02_module_axioms" : command => do
  let env ← getEnv
  let mut total : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for m in auditedModules do
    let some idx := env.getModuleIdx? m | logError m!"module {m} not found"; continue
    let md := env.header.moduleData[idx.toNat]!
    let mut nThm : Nat := 0
    let mut nAll : Nat := 0
    let mut nPublicThm : Nat := 0
    for n in md.constNames do
      nAll := nAll + 1
      let axs ← Lean.collectAxioms n
      let extra := axs.filter (fun a => !stdAxioms.contains a)
      if !extra.isEmpty then bad := bad.push (n, extra)
      match env.find? n with
      | some (.thmInfo _) =>
          nThm := nThm + 1
          if !n.isInternal then nPublicThm := nPublicThm + 1
      | _ => pure ()
    total := total + nAll
    logInfo m!"{m}: {nAll} constants ({nThm} theorems, {nPublicThm} non-internal theorems): axioms checked"
  if bad.isEmpty then
    logInfo m!"MODULE AXIOM AUDIT: {total} constants in {auditedModules.length} modules; NONE uses an axiom outside propext/Classical.choice/Quot.sound"
  else
    for (n, a) in bad do
      logWarning m!"NONSTANDARD AXIOM: {n} uses {a}"

elab "#h02_env_axioms" : command => do
  let env ← getEnv
  let mut out : Array String := #[]
  for (n, ci) in env.constants.toList do
    match ci with
    | .axiomInfo _ =>
        out := out.push s!"{n}  [{modOf env n}]  isUnsafe={ci.isUnsafe}"
    | _ => pure ()
  let sorted := out.qsort (· < ·)
  logInfo m!"ALL axiom declarations in the imported environment ({sorted.size}):\n{String.intercalate "\n" sorted.toList}"

elab "#h02_headline_closure" : command => do
  let env ← getEnv
  for h in headline do
    if (env.find? h).isNone then logError m!"headline {h} not found"
  let cl := closure env headline true
  let mut axs : Array Name := #[]
  let mut opq : Array String := #[]
  let mut ext : Array String := #[]
  let mut uns : Array Name := #[]
  let mut partialDefs : Array Name := #[]
  let mut pkgCount : Std.HashMap String Nat := {}
  let mut extThms : Array String := #[]
  for n in cl.toList do
    let some ci := env.find? n | continue
    let m := modOf env n
    let pk := pkgOf m
    pkgCount := pkgCount.insert pk ((pkgCount.getD pk 0) + 1)
    match ci with
    | .axiomInfo _ => axs := axs.push n
    | .opaqueInfo _ => opq := opq.push s!"{n} [{m}]"
    | .defnInfo v =>
        if v.safety == .partial then partialDefs := partialDefs.push n
    | _ => pure ()
    if ci.isUnsafe then uns := uns.push n
    if (Lean.Compiler.getImplementedBy? env n).isSome || Lean.isExtern env n then
      ext := ext.push s!"{n} [{m}]"
    if pk == "ArkLib" || pk == "CompPoly" || pk == "z-lean(sumcheck)" || pk == "VCVio" then
      match ci with
      | .thmInfo _ =>
          let a ← Lean.collectAxioms n
          extThms := extThms.push s!"{n} [{m}] axioms={a}"
      | .defnInfo _ => extThms := extThms.push s!"{n} [{m}] (def)"
      | _ => pure ()
  let pk := pkgCount.toList.map (fun (a, b) => s!"{a}: {b}")
  logInfo m!"HEADLINE CLOSURE (types + values + proofs) of {headline.length} theorems: {cl.size} constants\nper package: {pk}"
  logInfo m!"axioms reached: {axs}"
  logInfo m!"unsafe constants reached: {uns}"
  logInfo m!"partial (DefinitionSafety.partial) defs reached: {partialDefs}"
  logInfo m!"opaque constants reached ({opq.size}):\n{String.intercalate "\n" (opq.qsort (· < ·)).toList}"
  logInfo m!"implemented_by / extern constants reached ({ext.size}):\n{String.intercalate "\n" (ext.qsort (· < ·)).toList}"
  logInfo m!"ArkLib / CompPoly / z-lean / VCVio constants reached ({extThms.size}):\n{String.intercalate "\n" (extThms.qsort (· < ·)).toList}"

elab "#h02_statement_closure" : command => do
  let env ← getEnv
  let cl := closure env headline false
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
  logInfo m!"STATEMENT CLOSURE (types + def bodies, NO proofs): {cl.size} constants; project-level defs: {cnt}"
  logInfo m!"project-level NONCOMPUTABLE defs in the statements ({nc.size}):\n{String.intercalate "\n" (nc.qsort (· < ·)).toList}"
  logInfo m!"project-level defs whose body directly uses a Classical choice constant ({ch.size}):\n{String.intercalate "\n" (ch.qsort (· < ·)).toList}"

end H02Audit

#h02_module_axioms
#h02_env_axioms
#h02_headline_closure
#h02_statement_closure

-- the headline theorems, one by one (standard `#print axioms`)
#print axioms Bizook.Capstone.H00.target
#print axioms Bizook.Capstone.H00.named
#print axioms Bizook.Capstone.H00.rs
#print axioms Bizook.Capstone.H00.capstone_profile
#print axioms Bizook.Capstone.H04.target
#print axioms Bizook.Capstone.H04.profile
#print axioms Bizook.Capstone.H04.corollary_bizookModel128
#print axioms Bizook.Capstone.H04.corollary_profile
#print axioms Bizook.Capstone.H04.capstone_profile128
