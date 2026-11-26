# Dependency closure of `Bizook.Capstone.H04All.corollary_profileAll`

Prepared 2026-11-26, read-only. Labels: **[checked]** = run/read directly this session; **[derived]** = computed from checked data by reasoning; **[unverified]** = not established.
Machine-readable: `closure.txt` (modules), `closure_decls.tsv` (2969 decls). Scripts: `import_graph.py` (static imports), `ClosureScan.lean` (kernel-term traversal, run in /private/tmp against the repo's existing oleans via `LEAN_PATH`, toolchain v4.35.0; nothing written into the repo or `.lake`), `CollisionScan.lean`.

## 0. Exact declaration name [checked]
`Bizook/Capstone/Work/H04All.lean:85` is `theorem corollary_profileAll` inside `namespace Bizook.Capstone.H04All` (file line 38). Full name: **`Bizook.Capstone.H04All.corollary_profileAll`**. Signature: `(mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24) (idx : SparseIndex Field128 64 (2^k - 64))`. Full printed statement is in AUDIT_DELTA.md.

## 1. (a) Module-level import closure, restricted to this repo [checked, static from `import` lines]
77 repo modules (+43 external: 34 Mathlib, 7 ArkLib, 1 LinearCodes, 1 VCVio). Full list in `closure.txt` (`MODULE_IMPORT`).
- `Bizook.*`: 69 modules = `Capstone.{Field,GenericTargets,InterfacesRev2,Targets,TargetsProfiles,TargetsRev2}` + `Capstone.Work.{C00-C09,F02,F03,F04,F05,F07,H00,H04,H04All,I00-I07,M00-M05,M07,M08,P00-P05,R00-R09,S01-S06,V00-V04,V02a,V04All}`.
- `Review.*`: 3 = `IOPContract`, `ProofTargets`, `R1CS`.
- `Upstreaming.*`: 5 = `NovelBasis`, `NovelBasisDegree`, `NovelBasisFFT`, `NovelBasisPad`, `NovelBasisRank`.
- **`Zook.*` (top-level `Zook/` directory): 0 modules.**
- Credential-policy package: **not in the closure** (see AUDIT_DELTA.md section 4).

## 2. (b) Declaration-level closure [checked]
Feasible and done. Traversal over kernel terms (types, definition bodies, theorem proofs, ctors/recursors), 43,066 constants total, **2,969 in this repo**, in 74 modules (`MODULE_DECL` rows). Per-root: Bizook.Capstone.\* modules and `Review.{IOPContract,ProofTargets,R1CS}`, `Upstreaming.NovelBasis{,Degree,FFT,Pad,Rank}`.
Imported but no constant reached (3): `Work.F05`, `Work.F07`, `Work.V04` (V04's results enter only via V04All).
Statement-only closure (types and def bodies, no theorem proofs) reaches 695 repo constants.
Opaque/unsafe: only Mathlib/Init `wrapped`/`String.Internal.append` opaques; no repo opaque, partial or unsafe constant reached; no `axiom` declared in any repo module.

## 3. (c) The top-level `Zook/` directory — runbook premise corrected
**Finding [checked + derived]: nothing in `Zook/` is reached, at module level or declaration level.** The runbook (3a) says `Capstone/{Targets,TargetsRev2,GenericTargets}` and `F02/F03/F05` "import the `Zook` namespace" and that "part of `Zook/` is in the active artifact". What they actually use is the single structure **`Zook.R1CS` (with `A,B,C,Sat,mk`) declared in `Review/R1CS.lean`** (`namespace Zook`, lines 11-26). The six `Zook.*` constants in the closure all have module `Review.R1CS` (plus an auto-generated equation lemma `Zook.R1CS.Sat.eq_1` created in `Work/F03`). No module under `Bizook/` has an `import Zook...` line (grep: zero), and `Bizook.lean` does not import any `Zook.*` module. Source mentions: `Capstone/TargetsRev2.lean:262`, `GenericTargets.lean:15`, `Targets.lean:16`, `Work/F02,F03,F05` (all `Zook.R1CS`), plus comments (`Interfaces.lean:20`, `M00.lean:13`).

Consequence [derived]: the whole `Zook/` directory (14 modules incl. aggregator) is archivable *with respect to the headline theorem*; the thing that must be kept is `Review/R1CS.lean` (namespace `Zook`). Keep that namespace name stable (or rename in lockstep) when renaming.

File by file (importers = in-repo importers; "reached" = kernel closure of the headline):

| File | Role | Content | Reached? | Evidence |
|---|---|---|---|---|
| `Zook.lean` | aggregator | imports all below + Review.IOPContract | no | not imported by any Bizook/Review/Upstreaming module |
| `Zook/Basic.lean` | generic paper model §3 | 4 theorems, defs | no | imported only by Zook.Encoding/Security |
| `Zook/Encoding.lean` | §3.2, Lemma 3.26 | 2 theorems (proved) | no | via Relation -> Sumcheck -> Base |
| `Zook/Relation.lean` | §5 | defs; imports Review.R1CS | no | |
| `Zook/Sumcheck.lean` | §6 | reference verifier/honest prover | no | |
| `Zook/Base.lean` | §7-8 | 1 theorem (completeness) | no | |
| `Zook/Security.lean` | §3.1 | IOR completeness/RBR defs | no | |
| `Zook/Instances/Base.lean` | instance | 1 theorem | no | |
| `Zook/Statement/EID.lean` | EID compiler obligation | 1 theorem; imports Review.EID | no | only module of Zook/ that touches credential_policy (through Review.EID) |
| `Zook/Tests/SumcheckVectors.lean` | executable checks | tests | no | |
| `Zook/ComponentTargets.lean` | unproved scaffold | **10** `def *Target` Props | no | |
| `Zook/ReferenceTargets.lean` | unproved scaffold | **6** `*Target` | no | |
| `Zook/ContractTargets.lean` | unproved scaffold | **6** `*Target`; imports Review.ProofTargets/R1CS | no | 10+6+6 = 22, matches the runbook count |
| `Zook/Proofs.lean`, `Zook/Proofs/README.txt` | empty proof scaffold | 3-line comment only; 0 theorems | no | file text |
| `Zook/HANDOFF.txt` | notes | | n/a | |

Zero `sorry` in `Zook/` [checked: grep]. Rough split [derived]: **archivable-as-unproved-scaffold** = `ComponentTargets`, `ReferenceTargets`, `ContractTargets`, `Proofs.lean`, `Proofs/README.txt`; **not scaffold but also not reached** (proved partial paper model: `Basic, Encoding, Relation, Sumcheck, Base, Security, Instances/Base, Statement/EID, Tests/SumcheckVectors`) - a keep/archive decision, not mine. 822 `Zook.*` decls exist in the combined env: 260 in Review, 561 in Zook/ modules, 1 in Bizook (F03 equation lemma).

## 4. (d) Repo modules not reached at all (75; keep/move/archive undecided)
Reachability = not in the import closure of the headline module [checked]. Of the Bizook ones, all but `Bizook.ScheduleTests` are in the closure of the aggregator `Bizook.lean`, i.e. in the default `Bizook` lib build.
- **Bizook (51):** `Bizook` (aggregator); `Capstone.Interfaces`, `Capstone.Work.M06`, `Capstone.Work.S00`; unproved-Target scaffolds `ComponentTargets, ContractTargets, JointTargets, MaskTargets, PackingTargets, SumcheckTargets`; algebra/proof layer `Proofs`, `Proofs.{Components,Joint,Joint2,Mask,Mask2,Packing,Packing2,Relation,Sumcheck}`; `Relation, Schedule, ScheduleTests, MaskAlgebra, ContractAudit`; the whole `Model` family (`Model` + 25: Batch, Bounds, ChallengeSoundness, CommitmentBoundary, Completeness, Fold, FoldRound, IOPShape, InnerProduct, Membership, ModelBounds, NovelPadPrivacy, NovelPadQueries, OneRoot, PadPrivacy, Product, Relation, RelationLemmas, Scheme, SchwartzZippel, ShapeTests, SumSquare, SumcheckProtocol, Transcript, ZKMask). (Note: the 41 proved component/algebra targets live here; they are *not* inputs to the headline theorem per the import graph.) `Bizook.ScheduleTests` is a separate `defaultTargets` entry.
- **Review (7):** `Review` (aggregator), `Conformance, EID, EIDPolicyTests, EIDStructured, EIDStructuredTests, Encoding`. All EID* require `credential_policy`.
- **Upstreaming (3):** `Upstreaming`, `InterleavedDistance`, `Lift`.
- **Zook (14):** all (section 3).
Non-Lean: `evidence/` (257 .lean scripts; not in any lib), `rust/`, `paper/`, `Upstreaming`-adjacent stale `.lake/build/lib/lean/{Upstream,Contract}.olean` (modules no longer in source) [checked: ls].

## 5. (e) Bizook <-> Zook name-collision analysis
Computed from the full environment of `import Bizook Zook Review Upstreaming` (10,019 constants in repo+G06R2 roots; `allconsts.tsv` in scratch) and the file tree.

**Module/file collisions under blind `s/bizook/zook/` [checked]:**
1. `Bizook.lean` -> `Zook.lean` (exists: Zook aggregator). Overwrite.
2. `Bizook/ComponentTargets.lean`, `ContractTargets.lean`, `Proofs.lean`, `Relation.lean` -> `Zook/{same}.lean` (all four exist). `Bizook/Proofs/` (10 .lean) would merge into `Zook/Proofs/` (has only README.txt) while `Zook/Proofs.lean` and `Bizook/Proofs.lean` collide as files.
3. lakefile: two `[[lean_lib]]` named `Zook`; `defaultTargets` duplicates `"Zook"`; package `name = "zook"` vs lib `Zook` is fine.
4. Other Bizook modules (`Capstone`, `Model`, `MaskTargets`, ...) have no Zook counterpart.

**Declaration collisions [checked]:** exact name clashes after `Bizook.X -> Zook.X`: **0** (computed over 8,185 Bizook-containing names vs 822 Zook.\* names). But namespace *overlap* [checked]: both sides define children `Sumcheck` (`Bizook.Sumcheck.*` 30+ decls; `Zook.Sumcheck.*` 88) and `Targets` (`Bizook.Targets.*`, `Bizook.*.Targets.*`; `Zook.Targets.*` ~180). Disjoint leaf names today, so no clash, but any future same-named decl collides.

**Name-resolution hazards inside a merged namespace [derived, not built]:** once Bizook code lives under `namespace Zook...`, bare identifiers `R1CS.*` (8 Bizook files; e.g. `TargetsRev2.lean:457` `R1CS.MatrixIdx`, which is ArkLib's `R1CS`, not `Zook.R1CS`) and `Targets.*` (12 files) can resolve to `Zook.R1CS`/`Zook.Targets` children first. Lean tries all enclosing namespaces and keeps what exists, so some will still resolve, but ambiguous-overload errors or silently different resolution are possible. Needs a scratch full build to settle: **[unverified]**. Using a distinct sub-namespace (e.g. `Zook.Char2.*`) reduces but does not remove this, since `Zook.Char2.Capstone...` still sees `Zook.R1CS` through the parent.

**Self-imports [checked]:** none today. There is no `import Zook...` in any Bizook file, so blind sed cannot create a literal self-import from existing import lines; the runbook's "Bizook's former imports of Zook become internal references" does not match the code. Real self-import risk: the aggregator rename (`Bizook.lean` -> `Zook.lean`) turning `import Bizook.X` lines into `import Zook.X` while the existing `Zook.lean` is overwritten.

**Other blind-sed breakages [derived]:** (i) `rust/bizook` -> `rust/zook` already exists (package `whir`); (ii) crate/ABI `bizook3`, `bz3_*`, Fiat-Shamir tag `bizook3/masked-opening/v1` must not change (RENAME_MAP.md); (iii) `PROOF_TARGETS.json` and `Bizook/Scaffold/check_scaffold.py` key off decl strings; (iv) evidence SHA256SUMS pin source hashes; (v) `bizookModel128`-style leaf names collide with nothing but break `evidence/**` citations.
