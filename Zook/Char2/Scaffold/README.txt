BIZOOK GENERAL-R1CS CAPSTONE — SWARM ENTRY POINT
2026-11-19

LATEST SCOPE: read SCOPE_UPDATE.txt before assignment. The main theorem is
parameterized over finite characteristic-two fields, codes and admissible
dimensions/security parameters. GF128 is the concrete corollary. Explicit
algorithms, paper complexity proofs (B01) and benchmark correspondence (B00/B02)
are required. Machine-checked operation counts (E01-E04) are optional and do not
block the eprint or main closure. Formal query/error bounds remain required. Preserve completed tasks; F07 audits/lifts their applicability.
E00 must close before active G03 is finalized; do not launch a competing G03.
Paper drafting now waits for construction/interface resolution; follow
RESOLVE_CONSTRUCTION_PROMPT.txt before resuming a paper-writing assignment.

READ THIS BEFORE PICKING A TASK
==============================
The target is ONE specified parameterized paper-level Zook.Char2 IOP for general
R1CS over finite characteristic-two fields, with a GF128 corollary:
perfect completeness, round-by-round knowledge soundness,
honest-verifier ZK, actual field-cell query bounds and nonvacuous error budgets.
Public inputs are part of the statement. Private witnesses are arbitrary field
elements, not necessarily bits. Batching is optional. Existing Rust schedules,
bytes, SHA roots and the historical packed Boolean frontend do not fix this
construction. Zlock is tabled. Do not work on it.

Reuse priority (user decision)
-----------------------------
1. Use existing Mathlib facts without duplication. For proof-system work, try
   pinned z-lean first when its result is applicable with low adaptation cost.
2. Otherwise use existing ArkLib results. Compare theorem TYPES, hypotheses,
   versions and required bridge work, not just theorem/file names.
3. If neither supports a reusable result, implement the missing generic theory
   in z-lean. Protocol-specific construction and applications remain in Zook.Char2.
Existing ArkLib results stay owned there; do not copy a whole library merely
to put it under z-lean. Record the choice and why in each task's closure note.
An unsuccessful short search is not evidence a result is absent: consult
../RESEARCH_SCAFFOLD.txt and ../ARKLIB_REUSE.txt, then exact source declarations.

What has actually been created
------------------------------
../Capstone/GenericTargets.lean supplies the main parameterized target predicates.
../Capstone/Field.lean reuses Mathlib's GaloisField 2 128 and proves its size
and dimension. ../Capstone/Targets.lean defines the correct fixed-relation
Candidate and five target predicates. They are in the default Zook.Char2 import.
These do NOT construct a secure protocol. No Zook.Char2.model exists here yet.
Historical ../ContractTargets.lean still describes the old Boolean frontend;
do not use that predicate as the new final result.

The task cards below are a comprehensive WORK BREAKDOWN, not a claim that the
complete characteristic-two construction has already been selected. Each card
is a small task package; its exact number of helper lemmas is not known yet.
Goal sketches are mathematical specifications, not compilable Lean claims.
Before releasing a gated proof task, the coordinator must replace its sketches
with exact typed definitions/Prop targets in a shared interfaces module WITHOUT
sorry/axioms. Proofs live in separate files. This is explicitly task G06.

Two early design gates are essential
------------------------------------
G03: choose and justify the complete characteristic-two masked R1CS protocol.
The inspected older Zook HVZK proof excludes characteristic two. ArkLib's
Spartan reduction is non-ZK. Neither is a ready-made masked Zook.Char2 theorem.
The existing local mask algebra is useful but not a complete simulator.

G04: reconcile extractor access/security semantics. ArkLib's RBR extractor may
use verifier challenges and intermediate/output witnesses; our contract's E
gets full PROVER proof strings plus independent coins. A blanket transfer is
not justified. A factorization argument or a direct proof for this construction
is required. Do not change the contract to avoid proving the bridge.

Until these gates close, release only cards whose dependencies are satisfied.
There is useful independent work: field/relations, probability bridges, code
representations, source auditing and generic masking results. Weak models must
not independently invent competing protocols, coin laws, decoders or simulators.
Gate tasks need a coordinator/research reviewer; proof tasks need frozen APIs.

Files and navigation
--------------------
tasks.json              Machine-readable task DAG and task-specific instructions.
TASKS.txt               Generated human-readable cards, including downstream users.
check_scaffold.py       Check IDs, dependencies, cycles and render TASKS.txt.
SOURCES.txt             Exact source/reuse pointers and evidence qualifications.
WORKER_PROMPT.txt       Copyable assignment + completion template.
../OWNERSHIP_PLAN.txt   Generic/upstream versus concrete/downstream ownership.

Run from repo root:
  python3 Zook.Char2/Scaffold/check_scaffold.py
  python3 Zook.Char2/Scaffold/check_scaffold.py --render
The checker validates the ledger; it does not verify mathematical truth or Lean.
Statuses: open, working, proved, integrated, needs-resolution. Only integrated
satisfies a dependency. A proof can be proved while still awaiting integration
or discharge of a hypothesis. All conditional hypotheses need named producer
tasks; passing a build does not close an assumed lemma.

Coordinator workflow
--------------------
1. Read G00-G06. Freeze accepted target, sources, admissible parameters, chosen
   protocol interfaces and the proof route. Record source versions durably.
2. Assign one ready card and disjoint files per worker. Keep at most one active
   writer per file. Expose only that card, this guide and its source snippets
   to a weaker model; do not ask it to absorb the entire repository.
3. Allow workers to split a card into explicit child lemmas under its frozen
   interface. Register those children and dependencies before parallelizing.
4. Integrate an upstream batch, pin a revision, then integrate downstream
   applications. Do not change package configuration while other builds run.
5. Review the theorem type, quantified malicious cases, all remaining
   hypotheses and transitive axioms. Mark integrated only with closure evidence.

Shared files: coordinator-only edits
-----------------------------------
lakefile.toml, lake-manifest.json, lean-toolchain, root import aggregators,
Review/IOPContract.lean, accepted Capstone targets, frozen interface definitions,
tasks.json and parameter profiles. Workers propose changes to these; they do
not make independent semantic/package changes. Default local worker location:
Zook.Char2/Capstone/Work/<TASK_ID>.lean, unless assigned a stable module explicitly.
Generic upstream tasks use a coordinator-allocated writable z-lean checkout
and module path. Staging locally does not count as merged upstream ownership.

Environment and upstream hygiene
--------------------------------
Zook.Char2: /Users/zitek/Documents/GitHub/bizook, Lean4.35.0.
Pinned z-lean: d6202f1fd5d51d001158313e20a66bc26a0be414 (package sumcheck).
Real z-lean: /Users/zitek/Documents/GitHub/z-lean; read its AGENTS.md and relevant
stability docs. At audit it had untracked LinearCodes/NovelBasis.lean: preserve
and reconcile it. Do not edit cached .lake/packages as an upstream checkout.
Current sandbox permits this repo and temporary roots, not arbitrary sibling
writes. Use an authorized writable isolated checkout for upstream changes.
Local ArkLib is old and dirty (Lean4.26); current audited online revisions are
different. Do not reset it or mistake its old placeholders for latest status.
z-lean policies include no unresolved subtree P0 before new features and no
proof-term sorry/custom axioms. Task permits no native_decide proof substitute.
Its policy permitting a named placeholder hypothesis is NOT permission to count
that hypothesis as proved in this capstone. Keep it tracked as an open task.

Validation and closure evidence
-------------------------------
For each proof: lake build <Module.Name>, inspect #check/#print of its EXACT
type, and run lake env lean <audit-file> containing #print axioms <theorem>.
Permitted usual axioms: propext, Classical.choice, Quot.sound. Reject sorryAx,
unproved custom assumptions disguised as axioms and native_decide substitutes.
Text searches are preliminary; an imported theorem can hide an axiom transitively.
Coordinator runs lake build after integration and audits the final capstone.
Record commands/results, revision or source hashes, names/types, dependencies,
remaining hypotheses and actual-vs-promised scope in evidence/<task-id>/.
For data definitions, check the types and relevant semantic/inverse lemmas;
do not label a Prop definition a theorem proof.

Non-negotiable proof traps
--------------------------
* No brute-force satisfiability verifier, constant-true protocol, witness reveal,
  security conclusion in a constructor field, empty coin space or budget=1.
* No whole array relabelled as one field symbol. Every scalar message visible
  to the verifier must be read/accounted for, including full response vectors.
* Fresh root bounds require coefficients fixed BEFORE the challenge. A response
  may adapt; elimination must expose a genuinely prefix-fixed polynomial.
* Keep |F| vs |F|-1, zero challenges, zero-probability conditioning, independent
  queries vs sampling without replacement and repeated-position correlations.
* Security covers arbitrary malformed mathematical proof strings/auxiliaries,
  not only honest encodings. Rejection paths matter for read counts too.
* Never use pairwise/univariate privacy to conclude full joint-view privacy.
* A deterministic encoding theorem cannot implement probabilistic batching.
* A fixed finite field needs admissible dimension/degree/domain/error bounds;
  exhibit useful inhabited parameter cases. Do not claim every huge circuit
  gets negligible error over GF128 without the required conditions.
* The contract ALONE does not prove efficient extraction/simulation, wall-clock speed,
  malicious-verifier ZK, Merkle/Fiat-Shamir/QROM, Rust conformance or ML-DSA
  circuit correctness. B01 gives paper-level algorithm complexity proofs;
  E01-E04 optionally machine-check operation counts. B00/B02 cover benchmark
  correspondence without claiming full Rust verification.
  Do not include other external properties in the capstone claim.

When a target does not fit a source theorem
------------------------------------------
List the exact differing hypotheses and try an existing adapter. If the claim
is false, produce a small counterexample or explicit obstruction, mark
needs-resolution, and notify the coordinator. Do not silently weaken the
theorem or substitute a different relation. Continue other independent cards.
No new approval flow is implied for routine proof choices within the frozen
specification; semantic changes must be reconciled by the coordinator.
