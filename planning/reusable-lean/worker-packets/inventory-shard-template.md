# Worker packet {ID} — inventory shard: {THEME}

Task ID and intended result: {ID}. Classify every user declaration in the assigned files so the
lead (F09) can rank missing contracts, repeated constructions and composition glue. Read the
statements AND proof bodies; do not classify by name. No Lean edits, no builds.

Revisions: Zook /Users/zitek/Documents/GitHub/bizook @ 7f03234 (main checkout, read-only);
z-lean /Users/zitek/Documents/GitHub/z-lean @ 3fe5c10 (read-only; library already owns
IOPKnowledge.{{Contract,Security,Conditioning,ClaimChain,RoundReduction}}, SumcheckProtocol,
LinearCodes, InteractiveProtocol — check there before calling something "missing from library").

Assigned files (exact; cover all of them and nothing else):
{FILES}

Inputs you must use:
- planning/reusable-lean/declaration-metadata.json (F02a): names, kinds, ranges, generated flag,
  parent, type/value constant dependencies, used_by_count, reachable_from_roots.
- `python3 planning/reusable-lean/tools/loc.py spans` (F02b) for per-declaration physical/code
  lines (innermost-declaration allocation; leftover lines are per-file nondeclaration overhead).
  Use its output; do not hand-count.
- planning/reusable-lean/inventory-schema.json: the exact record formats and rules.
- planning/reusable-lean/backlog.json: existing ticket ids (S*, O*, C*, P*, L*, T*, K*, U*) and
  their scopes; map each proposal to an existing ticket when one fits, otherwise NEW:<proposal>.

Deliverable (owned file only): planning/reusable-lean/inventory/{ID}.json in the schema's
shard_object format.

Classification guidance:
- specification: definitions/statements that state what is proved (targets, interfaces, models).
- mathematics: a genuine argument (algebra, probability, coding theory) — say whether it is
  already in a library (Mathlib/z-lean/ArkLib), known but missing from libraries, protocol
  specific, or unknown.
- instantiation: applying a general result at Zook's concrete types/parameters.
- glue: transport between representations, re-statements at specialized types, index
  bookkeeping, composition plumbing. Give the glue_subtype. Glue may contain essential
  mathematics; then say so in the note and do not call it removable.
- Families: group declarations that repeat the same construction or proof pattern (e.g. the same
  agreement/congruence argument proved for several readers; several near-identical
  specialization wrappers; a bridge between two representations of one concept). For each family
  estimate code lines that would DISAPPEAR if unified (removable) separately from lines that would
  MOVE to a library (relocation). Mark confidence.
- Note live consumers: a declaration with used_by_count 0 and reachable_from_roots false is a
  deletion candidate only if it is not an instance/simp/export/API root and not named in
  scripts/*.lean; say so explicitly (proposed=delete_candidate) — final deletion is U01/U02.

Acceptance checks (run and report):
1. Every assigned file appears; sum over records + overhead == loc.py physical total for each file.
2. Every user (non-generated) declaration from the metadata in these files has exactly one record.
3. Report: totals by role (physical, code); top 10 families by removable_estimate_code; list of
   proposed NEW tickets; anything you could not classify (role mixed_or_uncertain) with reason.
Forbidden: Lean edits, builds, commits, writing any other planning file.
Return the WORKER_PROMPT handoff fields (LOC deltas: none).
