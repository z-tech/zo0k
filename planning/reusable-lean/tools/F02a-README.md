# F02a: Lean declaration spans and semantic dependencies

Extractor: `planning/reusable-lean/tools/InventoryLean.lean`
Output: `planning/reusable-lean/declaration-metadata.json` (about 7 MB; one JSON object per line inside the
`declarations` array, so it diffs and greps well).

## Rerun

From the Zook root, with everything already built (never `lake build` from this script):

    lake env lean planning/reusable-lean/tools/InventoryLean.lean

It reads existing `.olean` files only (about 1.5 to 2.5 minutes wall time, almost all of it loading Mathlib/ArkLib),
prints a short log (`owned=... user=... generated=...`, counts, `files_without_declarations`, top-10 unreachable)
and rewrites the JSON. It runs `git ls-files '*.lean'` (read only) and scans `scripts/*.lean`.

The script imports `Zook.Char2`, `Zook.Char2.ScheduleTests`, `Review`, `Upstreaming`. The barrel `Zook.lean` is
deliberately NOT imported: its checked-in `.olean` is stale (built before the credential/EID slim-down, it still
refers to module `CredentialPolicy`), so `import Zook` fails until `Zook` is rebuilt. The barrel only re-imports
`Zook.Char2` so nothing is lost. If a new Zook file is added that is not reachable from those imports, add it to the
import list, otherwise its declarations are silently missing (it would show up as a tracked file under
`files_without_declarations`).

## Scope

Owned = declared in a loaded module whose name has one of the prefixes `Zook`, `Review`, `Upstreaming`,
`IOPKnowledge`, `SumcheckProtocol`, `LinearCodes`, `InteractiveProtocol`, `Upstream`.
`repo` is `"zook"` for roots `Zook`/`Review`/`Upstreaming`, otherwise `"z-lean"`.
Only z-lean modules transitively imported by the Zook imports above are covered (not, e.g., `LinearCodes.Research`,
`PCP`, `Kilian`). `file` is repo-relative (z-lean files are relative to the z-lean checkout).

## Output layout

    { "summary": {...}, "declarations": [ {...}, ... ] }

Declarations are sorted by (module, start line, name). Positions are Lean's: lines 1-based, columns 0-based
(codepoints). `range` covers the whole command including docstring/attributes/modifiers; `selection_range` covers
the declaration name.

### Per-declaration fields

| field | meaning |
|---|---|
| `name` | full constant name; private names keep their raw `_private.<Module>.0.<user name>` form |
| `module`, `file`, `repo` | defining module, repo-relative file, `zook` or `z-lean` |
| `kind` | `theorem`, `def`, `abbrev` (a `@[reducible]` def that is not an instance; `abbrev` and `@[reducible] def` are indistinguishable), `instance` (def with the instance attribute), `structure` (includes classes), `inductive`, `ctor`, `recursor`, `opaque`, `axiom`, `other` |
| `range`, `selection_range` | `{start_line,start_col,end_line,end_col}` or `null` (no recorded range) |
| `generated` | `true` for auxiliary constants: names with `_` components (`_private` header excluded), recursors/`casesOn`/`brecOn`/`below`/`noConfusion`, matchers, structure projections, structure `mk`, and constants with NO declaration range that are named `eq_N`, `proof_N`, `match_N`, `injEq`, `inj`, `splitter`, `go`, ... or that live under another owned constant's name (deriving handlers: `ofNat`, `*.default`, ...). A user-written theorem named `Foo.inj` has a range and stays `generated=false` |
| `parent` | for generated constants: nearest non-generated owned declaration (for ctor/projection: the inductive/structure); `null` if none or the parent is outside the owned set (12 `eq_1`/`congr_simp` lemmas on Mathlib/Spartan definitions) |
| `private` | `isPrivateName` |
| `attributes` | subset of `instance`, `simp` (simp lemma or declaration to unfold), `reducible`, `irreducible`, `inline`, `macro_inline`, `protected`, `class`, `alias_target` (target of an `export`/alias), `unsafe`, `partial`. Local attributes (`attribute [local simp]`, `@[local ...]`) are not stored in the environment and are NOT detected |
| `type_consts`, `value_consts` | sorted distinct owned constants occurring in the type, resp. value/proof (`value` of an inductive is empty; see edges below) |
| `external_type_consts_count`, `external_value_consts_count` | distinct non-owned constants (Lean core, Mathlib, ArkLib, ...) in type, resp. value |
| `is_root` | in the public-API root set |
| `reachable_from_roots` | reachable from the root set via the edges below |
| `reachable_from_capstones_and_scripts` | same, but roots exclude the export-alias targets (capstones plus names written in `scripts/*.lean`). Prefer this one when deciding what is dead, since alias roots keep every re-exported name alive by construction |
| `used_by_count` | number of distinct other owned constants (generated included) whose `type_consts` or `value_consts` contain this one |

Graph edges used for reachability: `type_consts` and `value_consts`; inductive/structure to its constructors (the
field types live in the constructor types); every generated constant to its `parent` (so using `foo.eq_1` or
`S.x` keeps `foo`/`S` alive).

### Summary fields

`owned_prefixes`, `total_owned_constants`, `user_declarations`, `generated_constants`,
`counts` (`total_/user_/generated_/user_reachable_/user_unreachable_` per repo, plus
`..._capstones_scripts_...` variants for the stricter root set), `per_kind_all`, `per_kind_user`, `per_module`
(`total`/`user`/`generated`), `public_api_roots` (name plus reason), `script_names_not_owned`,
`export_aliases` (`alias`, `target`), `files_without_declarations` (tracked `.lean` files, excluding `scripts/` and
`planning/`, with no constant at all in the loaded environment), `files_with_only_generated_declarations`,
`user_declarations_without_range` (should be empty), `largest_unreachable_user_declarations` (+ `_zook`,
`_z_lean`; by `end_line - start_line + 1`, w.r.t. `reachable_from_roots`).

Public API roots: the three capstone theorems; every owned name written as a double-backtick literal in
`scripts/*.lean` (an alias name such as ``Upstreaming.SumcheckAgreement.card_agree_le`` is resolved through the alias
table to its target); every owned target of an `export`/alias. Alias (`export`) entries are only visible as
alias to target pairs (no module, no range): files made only of `export` lines are reported as
`files_without_declarations`.

## Caveats

- Dependencies are over elaborated terms: a lemma used only by `simp`/`omega`/`decide` appears in the proof term
  and is counted, one only used by a tactic that is not inlined into the term would not be (rare).
- `@[simp]`/`instance` declarations that are unreachable can still affect elaboration of other proofs only through
  the terms those proofs produced, which are already captured; deleting one can still break a proof that is
  re-elaborated. Use `attributes` to flag these before deleting.
- `kind` distinguishes `structure` from `inductive` via `isStructure`; classes are structures with the `class`
  attribute.
