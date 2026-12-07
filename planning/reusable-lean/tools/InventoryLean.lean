import Zook.Char2
import Zook.Char2.ScheduleTests
import Review
import Upstreaming
import Lean
/-!
F02a: Lean declaration spans and semantic dependencies for every project-owned constant.

Run from the Zook root:  `lake env lean planning/reusable-lean/tools/InventoryLean.lean`
Writes `planning/reusable-lean/declaration-metadata.json` (see `F02a-README.md` for the schema).

Everything is read from the elaborated environment (no source text is parsed, except that the
`scripts/*.lean` files are scanned for double-backtick name literals to find public-API roots).
Never run `lake build` for this; the script only reads existing `.olean` files.
-/
open Lean Elab Command Meta

/-- Module-name prefixes (root components or dotted prefixes) that count as project-owned. -/
def ownedPrefixes : List Name :=
  [`Zook, `Review, `Upstreaming, `IOPKnowledge, `SumcheckProtocol, `LinearCodes,
   `InteractiveProtocol, `Upstream]

def isOwnedModule (m : Name) : Bool := ownedPrefixes.any (fun p => p.isPrefixOf m)

def repoOfModule (m : Name) : String :=
  if [`Zook, `Review, `Upstreaming].contains m.getRoot then "zook" else "z-lean"

def fileOfModule (m : Name) : String :=
  (m.toString (escape := false)).replace "." "/" ++ ".lean"

def nm (n : Name) : String := n.toString (escape := false)

def isDigitsStr (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

/-- Suffixes of auxiliary constants. They only count as generated when the constant has no
declaration range (a user-written `theorem Foo.inj` has a range and stays a user declaration). -/
def isAuxSuffix (s : String) : Bool :=
  ["rec", "recOn", "casesOn", "brecOn", "binductionOn", "below", "ibelow", "noConfusion",
   "noConfusionType", "sizeOf_spec", "injEq", "inj", "eq_def", "eq_unfold", "ctorIdx",
   "ctorElim", "ctorElimType", "induct", "fun_cases", "fun_induct", "congr_simp",
   "functional", "mutual_induct", "splitter", "eq", "go"].contains s
  || ["eq_", "proof_", "match_", "rec_", "below_", "brecOn_", "binductionOn_", "induct_",
      "fun_cases_", "fun_induct_"].any (fun p => s.startsWith p && isDigitsStr (s.drop p.length).toString)

def rangeJson (r : DeclarationRange) : Json :=
  Json.mkObj [("start_line", Json.num r.pos.line), ("start_col", Json.num r.pos.column),
              ("end_line", Json.num r.endPos.line), ("end_col", Json.num r.endPos.column)]

structure Rec where
  name : Name
  module : Name
  kind : String
  range : Option DeclarationRange
  sel : Option DeclarationRange
  generated : Bool
  parent : Option Name := none
  isPriv : Bool
  attrs : Array String
  typeC : Array Name
  valueC : Array Name
  extT : Nat
  extV : Nat
  isRoot : Bool := false
  reachable : Bool := false
  reachableStrict : Bool := false
  usedBy : Nat := 0

/-- Extract the names written as double-backtick literals in a script. -/
def scanNameLiterals (s : String) : Array String := Id.run do
  let mut out := #[]
  let cs := s.toList.toArray
  let isNameChar (c : Char) : Bool :=
    c.isAlphanum || c == '_' || c == '.' || c == '\'' || c == '!' || c == '?'
  let mut i := 0
  while i + 2 < cs.size do
    if cs[i]! == '`' && cs[i+1]! == '`' then
      let mut j := i + 2
      let mut acc := ""
      while j < cs.size && isNameChar cs[j]! do
        acc := acc.push cs[j]!
        j := j + 1
      if !acc.isEmpty then out := out.push acc
      i := j
    else
      i := i + 1
  return out

def kindOf (env : Environment) (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo _ => "theorem"
  | .defnInfo _ =>
    if Meta.isInstanceCore env ci.name then "instance"
    else if getReducibilityStatusCore env ci.name == .reducible then "abbrev"
    else "def"
  | .inductInfo _ => if isStructure env ci.name then "structure" else "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "other"

def incr (m : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat :=
  m.insert k (m.getD k 0 + 1)

def mapJson (m : Std.HashMap String Nat) : Json :=
  Json.mkObj (m.toList.toArray.qsort (fun a b => a.1 < b.1) |>.toList.map
    fun (k, v) => (k, Json.num v))

/-- Candidate names for the ancestors of `n`: each proper prefix of its user-facing name,
both as written and re-privatised with `n`'s own `_private.<module>.0` header (matchers of a
public declaration are private). Nearest ancestor first. -/
def ancestorCandidates (n : Name) : Array Name := Id.run do
  let u := (privateToUserName? n).getD n
  let comps := n.components
  let hdr : Name :=
    if isPrivateName n then
      let pre := comps.takeWhile (fun c => !c.isNum)
      let withNum := pre ++ (comps.drop pre.length).take 1
      withNum.foldl (fun acc c => acc ++ c) Name.anonymous
    else Name.anonymous
  let mut out := #[]
  let mut p := u.getPrefix
  while !p.isAnonymous do
    out := out.push p
    if isPrivateName n then out := out.push (hdr ++ p)
    p := p.getPrefix
  return out

run_cmd do
  let env ← getEnv
  let owned : Name → Bool := fun n =>
    match env.getModuleIdxFor? n with
    | none => false
    | some idx => isOwnedModule env.header.moduleNames[idx.toNat]!
  let modOf (n : Name) : Name :=
    match env.getModuleIdxFor? n with
    | none => .anonymous
    | some idx => env.header.moduleNames[idx.toNat]!
  let simpS := simpExtension.getState env
  -- aliases / exports whose target is owned
  let aliasPairs : Array (Name × Name) :=
    (getAliasState env).toList.toArray.foldl (init := #[]) fun acc (a, ts) =>
      ts.foldl (init := acc) fun acc t => if owned t then acc.push (a, t) else acc
  let aliasTargets : NameSet := aliasPairs.foldl (fun s (_, t) => s.insert t) {}
  -- phase 1: owned constants
  let ownedCis : Array ConstantInfo :=
    env.constants.map₁.toList.toArray.filterMap fun (n, ci) => if owned n then some ci else none
  let ownedSet : NameSet := ownedCis.foldl (fun s ci => s.insert ci.name) {}
  let mut recs : Array Rec := #[]
  let mut genSet : NameSet := {}
  let mut ranges : Std.HashMap Name (Option DeclarationRange × Option DeclarationRange) := {}
  for ci in ownedCis do
    let n := ci.name
    let r? ← findDeclarationRanges? n
    let rng := r?.map (·.range)
    let sel := r?.map (·.selectionRange)
    ranges := ranges.insert n (rng, sel)
    let userName := (privateToUserName? n).getD n
    let lastS := match userName with | .str _ s => s | _ => ""
    let isGen :=
      userName.isInternal
      || isAuxRecursor env n || isNoConfusion env n || Meta.isMatcherCore env n
      || env.isProjectionFn n
      || (match ci with
          | .recInfo _ => true
          | .ctorInfo c => isStructure env c.induct
          | _ => false)
      || (rng.isNone && isAuxSuffix lastS)
    if isGen then genSet := genSet.insert n
  -- fallback: a constant with no declaration range that lives under another owned constant's
  -- name is auxiliary (deriving handlers, `ofNat`, `*.default`, `brecOn.go`, ...).
  for ci in ownedCis do
    let n := ci.name
    if !genSet.contains n && (ranges.getD n (none, none)).1.isNone then
      if (ancestorCandidates n).any ownedSet.contains then genSet := genSet.insert n
  -- phase 2: build records
  let prefixParent := fun (n : Name) =>
    (ancestorCandidates n).find? fun p => ownedSet.contains p && !genSet.contains p
  for ci in ownedCis do
    let n := ci.name
    let (rng, sel) := ranges.getD n (none, none)
    let isGen := genSet.contains n
    let parent : Option Name :=
      if !isGen then none
      else match ci with
        | .ctorInfo c => if ownedSet.contains c.induct && !genSet.contains c.induct
                          then some c.induct else prefixParent n
        | _ =>
          if env.isProjectionFn n then
            match env.getProjectionFnInfo? n with
            | some info => (prefixParent info.ctorName)
            | none => prefixParent n
          else prefixParent n
    let mut attrs : Array String := #[]
    if Meta.isInstanceCore env n then attrs := attrs.push "instance"
    if simpS.isLemma (.decl n) || simpS.isDeclToUnfold n then attrs := attrs.push "simp"
    match getReducibilityStatusCore env n with
    | .reducible => attrs := attrs.push "reducible"
    | .irreducible => attrs := attrs.push "irreducible"
    | _ => pure ()
    if Compiler.hasInlineAttribute env n then attrs := attrs.push "inline"
    if Compiler.hasMacroInlineAttribute env n then attrs := attrs.push "macro_inline"
    if isProtected env n then attrs := attrs.push "protected"
    if isClass env n then attrs := attrs.push "class"
    if aliasTargets.contains n then attrs := attrs.push "alias_target"
    if ci.isUnsafe then attrs := attrs.push "unsafe"
    if ci.isPartial then attrs := attrs.push "partial"
    let tc := ci.type.getUsedConstants
    let vc := match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstants
      | none => #[]
    let dedup := fun (a : Array Name) =>
      (a.foldl (fun (s : NameSet) x => s.insert x) {}).toList.toArray
    let tcs := dedup tc
    let vcs := dedup vc
    recs := recs.push
      { name := n, module := modOf n, kind := kindOf env ci, range := rng, sel := sel,
        generated := isGen, parent := parent, isPriv := isPrivateName n, attrs := attrs,
        typeC := (tcs.filter ownedSet.contains).qsort Name.lt,
        valueC := (vcs.filter ownedSet.contains).qsort Name.lt,
        extT := (tcs.filter (!ownedSet.contains ·)).size,
        extV := (vcs.filter (!ownedSet.contains ·)).size }
  -- roots
  let mut rootSet : NameSet := {}
  let mut rootNotes : Array Json := #[]
  let capstones := #[``Zook.Char2.Capstone.H04All.corollary_profileAll,
                     ``Zook.Char2.Capstone.H04All.corollary_profileAll_both,
                     ``Zook.Char2.Capstone.H04All.capstone_profileAll128]
  for c in capstones do
    if ownedSet.contains c then
      rootSet := rootSet.insert c
      rootNotes := rootNotes.push (Json.mkObj [("name", nm c), ("reason", "capstone")])
  let mut strictRoots : NameSet := rootSet
  let scriptDir : System.FilePath := "scripts"
  let mut scriptNames : Array String := #[]
  for e in (← scriptDir.readDir) do
    if e.path.extension == some "lean" then
      let txt ← IO.FS.readFile e.path
      for s in scanNameLiterals txt do
        let n := s.toName
        let fname := e.fileName
        if ownedSet.contains n then
          strictRoots := strictRoots.insert n
          unless rootSet.contains n do
            rootSet := rootSet.insert n
            rootNotes := rootNotes.push
              (Json.mkObj [("name", nm n), ("reason", s!"scripts/{fname}")])
        else if let some ts := (getAliasState env).find? n then
          for t in ts do
            if ownedSet.contains t then
              strictRoots := strictRoots.insert t
              unless rootSet.contains t do
                rootSet := rootSet.insert t
                rootNotes := rootNotes.push
                  (Json.mkObj [("name", nm t), ("reason", s!"scripts/{fname} via alias {s}")])
        else if env.contains n then
          scriptNames := scriptNames.push s!"{s} (external, scripts/{fname})"
        else
          scriptNames := scriptNames.push s!"{s} (unresolved, scripts/{fname})"
  for (a, t) in aliasPairs do
    unless rootSet.contains t do
      rootSet := rootSet.insert t
      rootNotes := rootNotes.push (Json.mkObj [("name", nm t), ("reason", s!"export/alias {nm a}")])
  -- graph and reachability
  let mut adj : Std.HashMap Name (Array Name) := {}
  let mut usedBy : Std.HashMap Name Nat := {}
  for r in recs do
    let mut es : Array Name := r.typeC ++ r.valueC
    if let some p := r.parent then es := es.push p
    if r.kind == "structure" || r.kind == "inductive" then
      if let some (.inductInfo iv) := env.find? r.name then
        es := es ++ iv.ctors.toArray.filter ownedSet.contains
    adj := adj.insert r.name es
    for d in (r.typeC ++ r.valueC).foldl (fun (s : NameSet) x => s.insert x) {} |>.toList do
      if d != r.name then usedBy := usedBy.insert d (usedBy.getD d 0 + 1)
  let reach := fun (roots : NameSet) => Id.run do
    let mut seen : NameSet := {}
    let mut todo : Array Name := roots.toList.toArray
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      for d in adj.getD n #[] do
        unless seen.contains d do todo := todo.push d
    return seen
  let seen := reach rootSet
  let seenStrict := reach strictRoots
  recs := recs.map fun r =>
    { r with isRoot := rootSet.contains r.name, reachable := seen.contains r.name,
             reachableStrict := seenStrict.contains r.name,
             usedBy := usedBy.getD r.name 0 }
  recs := recs.qsort fun a b =>
    let ma := nm a.module; let mb := nm b.module
    if ma != mb then ma < mb else
    let la := a.range.map (·.pos.line) |>.getD 0
    let lb := b.range.map (·.pos.line) |>.getD 0
    if la != lb then la < lb else nm a.name < nm b.name
  -- JSON
  let toJ := fun (r : Rec) => Json.mkObj [
    ("name", nm r.name), ("module", nm r.module), ("file", fileOfModule r.module),
    ("repo", repoOfModule r.module), ("kind", r.kind),
    ("range", match r.range with | some x => rangeJson x | none => Json.null),
    ("selection_range", match r.sel with | some x => rangeJson x | none => Json.null),
    ("generated", r.generated),
    ("parent", match r.parent with | some p => Json.str (nm p) | none => Json.null),
    ("private", r.isPriv), ("attributes", Json.arr (r.attrs.map Json.str)),
    ("type_consts", Json.arr (r.typeC.map (Json.str ∘ nm))),
    ("value_consts", Json.arr (r.valueC.map (Json.str ∘ nm))),
    ("external_type_consts_count", r.extT), ("external_value_consts_count", r.extV),
    ("is_root", r.isRoot), ("reachable_from_roots", r.reachable),
    ("reachable_from_capstones_and_scripts", r.reachableStrict), ("used_by_count", r.usedBy)]
  -- summary
  let mut perModule : Std.HashMap String (Nat × Nat × Nat) := {}
  let mut perKindAll : Std.HashMap String Nat := {}
  let mut perKindUser : Std.HashMap String Nat := {}
  let mut cnt : Std.HashMap String Nat := {}
  let mut unreach : Array (Rec × Nat) := #[]
  let mut userNoRange : Array String := #[]
  for r in recs do
    let (t, u, g) := perModule.getD (nm r.module) (0, 0, 0)
    perModule := perModule.insert (nm r.module)
      (t + 1, if r.generated then u else u + 1, if r.generated then g + 1 else g)
    perKindAll := incr perKindAll r.kind
    let repo := repoOfModule r.module
    cnt := incr cnt s!"total_{repo}"
    if r.generated then cnt := incr cnt s!"generated_{repo}"
    else
      perKindUser := incr perKindUser r.kind
      cnt := incr cnt s!"user_{repo}"
      if r.range.isNone then userNoRange := userNoRange.push (nm r.name)
      if r.reachableStrict then cnt := incr cnt s!"user_reachable_capstones_scripts_{repo}"
      else cnt := incr cnt s!"user_unreachable_capstones_scripts_{repo}"
      if r.reachable then cnt := incr cnt s!"user_reachable_{repo}"
      else
        cnt := incr cnt s!"user_unreachable_{repo}"
        let span := match r.range with
          | some x => x.endPos.line - x.pos.line + 1 | none => 0
        unreach := unreach.push (r, span)
  let top10 := (unreach.qsort fun a b => a.2 > b.2 || (a.2 == b.2 && nm a.1.name < nm b.1.name)).extract 0 10
  let sorted := unreach.qsort fun a b => a.2 > b.2 || (a.2 == b.2 && nm a.1.name < nm b.1.name)
  let topJ := fun (xs : Array (Rec × Nat)) => xs.map fun (r, s) => Json.mkObj
    [("name", nm r.name), ("repo", repoOfModule r.module), ("file", fileOfModule r.module),
     ("line_span", s), ("kind", r.kind)]
  let top10J := topJ top10
  let top10Zook := topJ ((sorted.filter fun x => repoOfModule x.1.module == "zook").extract 0 10)
  let top10ZLean := topJ ((sorted.filter fun x => repoOfModule x.1.module == "z-lean").extract 0 10)
  -- files without declarations (tracked .lean under Zook/, Review/, Upstreaming/ and barrels)
  let out ← IO.Process.output { cmd := "git", args := #["ls-files", "*.lean"] }
  let tracked := (out.stdout.splitOn "\n").filter fun f =>
    !f.isEmpty && !f.startsWith "scripts/" && !f.startsWith "planning/"
  let userMods : Std.HashSet String := recs.foldl (init := {}) fun s r =>
    if r.generated then s else s.insert (fileOfModule r.module)
  let anyMods : Std.HashSet String := recs.foldl (init := {}) fun s r =>
    s.insert (fileOfModule r.module)
  let noDecl := tracked.filter fun f => !userMods.contains f && !anyMods.contains f
  let onlyGen := tracked.filter fun f => !userMods.contains f && anyMods.contains f
  let summary := Json.mkObj [
    ("owned_prefixes", Json.arr (ownedPrefixes.toArray.map (Json.str ∘ nm))),
    ("total_owned_constants", recs.size),
    ("user_declarations", recs.filter (!·.generated) |>.size),
    ("generated_constants", recs.filter (·.generated) |>.size),
    ("counts", mapJson cnt),
    ("per_kind_all", mapJson perKindAll), ("per_kind_user", mapJson perKindUser),
    ("per_module", Json.mkObj (perModule.toList.toArray.qsort (fun a b => a.1 < b.1) |>.toList.map
       fun (k, (t, u, g)) =>
         (k, Json.mkObj [("total", t), ("user", u), ("generated", g)]))),
    ("public_api_roots", Json.arr rootNotes),
    ("script_names_not_owned", Json.arr (scriptNames.map Json.str)),
    ("export_aliases", Json.arr (aliasPairs.map fun (a, t) =>
       Json.mkObj [("alias", nm a), ("target", nm t)])),
    ("files_without_declarations", Json.arr (noDecl.toArray.map Json.str)),
    ("files_with_only_generated_declarations", Json.arr (onlyGen.toArray.map Json.str)),
    ("user_declarations_without_range", Json.arr (userNoRange.map Json.str)),
    ("largest_unreachable_user_declarations", Json.arr top10J),
    ("largest_unreachable_user_declarations_zook", Json.arr top10Zook),
    ("largest_unreachable_user_declarations_z_lean", Json.arr top10ZLean)]
  let body := ",\n".intercalate (recs.toList.map fun r => (toJ r).compress)
  let outPath : System.FilePath := "planning/reusable-lean/declaration-metadata.json"
  IO.FS.writeFile outPath
    s!"\{\n\"summary\": {summary.pretty},\n\"declarations\": [\n{body}\n]\n}\n"
  logInfo m!"owned={recs.size} user={recs.filter (!·.generated) |>.size} generated={recs.filter (·.generated) |>.size}"
  logInfo m!"counts={(mapJson cnt).compress}"
  logInfo m!"files_without_declarations={noDecl} only_generated={onlyGen}"
  logInfo m!"user_without_range={userNoRange.size}"
  logInfo m!"top10_unreachable={(Json.arr top10J).compress}"
  logInfo m!"top10_unreachable_zook={(Json.arr top10Zook).compress}"
  logInfo m!"top10_unreachable_zlean={(Json.arr top10ZLean).compress}"
