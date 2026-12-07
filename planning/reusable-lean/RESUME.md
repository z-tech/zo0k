# Resume notes (controller) — reusable Lean program, milestone R02

## A 3,000-line Zook proof · 2026-12-04

The target is about **3,000 nonblank, noncomment lines of local Lean** for the
whole Zook proof. Count the verifier, proofs, concrete instances, public
statements, adapters and checks. Run `python3 planning/reusable-lean/tools/loc.py footprint` from the repo root. It also prints a second count including every
Git-visible Lean file in the repository, including experiments, frozen fixtures
and measurement tools. Keep reporting both. A Zook-specific proof put in a
dependency still belongs in the Zook client budget.

Before applying the December trial, the maintained tree had **17,378** code
lines. The local import union of the IOP capstone and committed verifier alone
had **16,688**. At the starting point the local VC adapter accounted for 156.
Even removing that whole file would leave almost the entire gap to 3,000.
The costly duplication is describing the same rounds and their observations
separately to prove completeness, knowledge soundness, privacy and query bounds.

The maintained tree now has **17,015 lines**, down **363**. This includes the
new encoded-fold theorem and all local checks. The production capstone builds
and the five public theorem fingerprints match. Reaching 3,000 requires a
further **14,015** net reduction. Counting every local Lean file, including
the parallel implementation, frozen clients and experiments, the repository
grew from **18,401 to 19,413** lines. None of the proposed deletions below
has been counted as a saving.

| Where the current 17,015 lines live | Code lines | What the replacement must do |
|---|---:|---|
| Prover/verifier construction, execution conformance, completeness, soundness composition and privacy | 7,162 | Interpret one round schedule and one set of oracle reads, with a composition theorem for each security property. |
| R1CS, codes and decoding, sumcheck/masking, encoded fold and switch algebra | 5,169 | Instantiate reusable mathematical reductions with short Zook identities. A second code already exercises the encoded-fold theorem. |
| Protocol interfaces, frozen intermediate targets, profiles, budgets and capstone assembly | 3,916 | Derive intermediate statements and error ledgers from the schedule. Instantiate parameterized theorems with the nine concrete profiles. |
| Remaining query and probability infrastructure, authenticated verifier, imports and checks | 768 | Use the IOP and VC contracts directly and keep the public regression checks. |

Even if all 7,162 lines in the first row disappeared, the proof would still
have 9,853 lines. The 3,000-line design depends just as much on replacing the
local mathematical library and the hand-written hierarchy of intermediate
targets. The counts above are disjoint source groups, not projected savings.

### Change the authoring model

Use the current Zook proof as a reference implementation. Write its replacement
against a library of **proved IOP reductions**. Each reduction states its input
claim, output claim and witness, defines the honest message and verifier update,
and supplies its local error and privacy laws. Sequencing matches those claims.
A loop composes the same reduction even when the width and claim type change at
each iteration. Round numbers, transcript prefixes and a separate lemma for each
place the prover and verifier read a message should disappear from client code.

For example, the Zook description would commit the first encoded word, reduce
the sparse R1CS residual by masked sumcheck, commit the auxiliary word and link
the front claim to the first encoded level. At each level it would fold once per
bit, switch to the next layout when one exists, then blind the final pair and
check the opened rows. Supply the actual row addresses and the body/pad/carried
layout identity at the switch. The generic side should supply the proof that
the sequence preserves the claim, keeps the per-round error ledger and reveals
exactly the allowed data. The committed version authenticates the same row
requests through the VC interface.

The privacy boundary must carry every hidden value a later step can reuse.
Two individually uniform bits can jointly reveal the witness: expose a random
bit and later its XOR with the witness. The checked composition law therefore
matches the joint law of the emitted values and retained state. The final
projection discards private state. [Composition and counterexample](pilot/BoundaryLaw.lean)

**First acceptance test for the architecture.** Compile an entire encoded level,
its switch and the first round of the next level. Derive the honest invariant,
adversarial per-round bounds, and joint law of its disclosed and retained data.
Prove equality with Zook's actual execution at both ends, including malformed
oracles. Delete the superseded local block and its bridges, build the capstone,
and measure the new client. Keeping both implementations is a migration cost.
A second code or layout must be able to instantiate the same reduction without
importing Zook. This test exposes whether the proposed 3,000-line client is
plausible before rebuilding the rest of the protocol.

The latest production cut removes another **66 lines**. In privacy, the simulator’s
canonical transcript is the surjective additive image of uniform coins. z-lean
therefore gives its exact law, and one kernel-recovery argument now serves
ordinary and auxiliary pads. In soundness, the front, linking, fold and switch
rounds use a shared fact: an accepting challenge supplies the fixed prefix
decoder witnesses, and an empty acceptance event has probability zero.
[Privacy](../../Zook/Char2/Capstone/Work/M05.lean) ·
[Front soundness](../../Zook/Char2/Capstone/Work/S02.lean) ·
[Later rounds](../../Zook/Char2/Capstone/Work/I06.lean)

### Working implementation

The production Zook fold now instantiates one theorem about any degree-bounded
claim folded through a code. It supplies preservation of closeness, uniqueness
of the decoded child, the far-word correlated-agreement bound, and the degree
and endpoint identities. The library handles the close/far split and counts
exceptional challenges once. For Zook this gives its existing
`max(e, 2) / |F|` bound over the entire field. A two-row repetition code uses the
same theorem and exhibits a malformed word whose false claim survives exactly
at zero. The reusable implementation is staged here in `Upstreaming`.
[Family theorem](../../Upstreaming/EncodedFold.lean) ·
[Production Zook instance](../../Zook/Char2/Capstone/Work/C06.lean) ·
[Second code](pilot/RepeatFold.lean)

The pilot also contains a verifier expression built from individual reads,
maps, pairs and finite collections. Its interpretation gives the verifier
decision, exact answer table and distinct read set for arbitrary proof strings.
The terminal formula uses those operations to evaluate Zook's original
`TermChecks`, including both sets of row queries. Its input includes the
intermediate folded-row and kernel expressions. Producing those inputs from
the full schedule is still open. [Read interpreter](pilot/ObservedVerifier.lean) ·
[Terminal expression and correctness](pilot/ZookTerminal.lean)

The author-facing front program sequences one ε round with a loop of ℓ
compressed α rounds. Its conditional soundness proof is `Block.certified _`.
The program uses Zook’s existing polynomial lemmas. Its execution agrees with
`R00.chain` after every prefix, including zero-dimensional instances, failed
decoding and malicious messages. [Zook program](pilot/StageZook.lean) ·
[Front correspondence](pilot/StageZookRefinement.lean)

The compiler builds a z-lean IOP from a typed stage program, the physical
message and challenge layout, a causal prover and a terminal read expression.
Given first-message extraction and agreement of the final claim with that
expression, it derives the named-extractor knowledge theorem. The same
expression supplies the verifier decision and per-round read sets for its
query bound. [IOP construction](pilot/StageIOP.lean) ·
[Schedule compiler](pilot/StageContract.lean)

To generate the honest prover, each local step prepares a proof word before
the fresh challenge and describes how to update its private state afterward.
The interpreter replays those steps. An initial invariant, preservation by
each decoded step and its implication at the terminal state give z-lean’s
perfect completeness for that generated IOP. Zook still needs its concrete
local honest steps and invariants. [Honest prover and completeness](pilot/HonestStageIOP.lean)

The VC interpreter takes the same read expression and a layout mapping its
cells to inline values or committed rows. It builds a sorted batch per oracle,
including a row only once when several columns read it. It checks every oracle
as the deployed Zook verifier does, including empty batches. Honest openings
give the expression's exact answer. If two checked answers differ under the
same roots and inline data, Lean locates a conflicting opened row and proves
the VC contract’s binding-break event. Connecting the physical Zook layout
and the full read expression is still required. [Authenticated reads](pilot/ObservedCommitments.lean)

An entire encoded level is a loop of μ folds followed by the padded switch.
The program derives the conditional soundness bound at every round, using the
shrinking code width for each fold. For every prefix the generated program
reproduces the existing oracle, kernel, challenge history, auxiliary value and
running claim. Running the same program through the switch reaches the original
next-level claim, for arbitrary transcript views and auxiliary words. The
joint privacy law across the persistent oracles and the end-to-end migration
of the capstone are still open.
[Encoded level and boundary proofs](pilot/ZookSwitch.lean) ·
[Full execution comparison](pilot/FoldReplay.lean) ·
[Ordinary and auxiliary row observations](pilot/ZookRows.lean)

The independent frozen masked-sum client has a 140-line proof of completeness,
first-message extraction at `1 / |F|`, full-view perfect privacy and the
negative control. This client tests the pinned public library directly.
[Frozen client](heldout/H02Proof.lean)

To check the experiments, run `bash planning/reusable-lean/pilot/check.sh`
after `lake build`. To check the independent client, run
`bash planning/reusable-lean/heldout/build.sh H02`. That harness checks the
frozen specification's SHA before elaborating the proof.

### What Zook would contain

These numbers allocate the target. They are design budgets, with no measured
claim that the remaining math fits.

| Zook-owned source | Code-line budget |
|---|---:|
| Sparse R1CS relation, encodings and witness maps | 350 |
| Typed round schedule, message layouts, oracle addresses and disclosed rows | 350 |
| Front, fold, switch and terminal identities, honest invariants and error bounds specific to Zook | 820 |
| Zook mask maps, their rank and dependence on earlier coins, full simulator reconstruction | 370 |
| Reed–Solomon instance, parameter selection, nine concrete sizes and both error ledgers | 435 |
| Authenticated verifier and separated Merkle forest specialization | 175 |
| Public theorems, checks, counterexamples and client-side conformance tests | 500 |
| **Total** | **3,000** |

### Which proofs have to disappear

1. **Define each round once.** Give each round a typed message, fresh challenge,
   state update and oracle reads. z-lean should compile a sequence of those
   rounds to the IOP, prove that the honest invariant composes, and lift a local
   false-to-true transition bound to its existing named-extractor claim-chain
   theorem. Keep extraction from the first proof string explicit. The five
   current files P02, P03, P04, I06 and S02 alone contained 3,055 lines before
   this work. A single implementation should replace much of their prefix,
   truncation, state-agreement and schedule-index reasoning. Their algebraic
   lemmas and genuine counterexamples still need proofs.
2. **Use one disclosed-row operation.** The ideal verifier, committed verifier
   and simulator should consume the same address map. Its distinct positions
   form a VC batch. Each original query draw indexes back into that batch.
   Two draws of the same row have the same answer. Their multiplicity and order
   still affect the challenge, decision and full view. Prove once what an
   honest opened row reads and what a conflicting accepted opening implies.
3. **Compose the full observation law.** In z-lean, condition on every earlier
   private coin and append the next uniform observation block. In Zook, prove
   that the front and fold masks have the required image, that ordinary and W2
   pads cover the distinct rows within budget, and that the sampled blocks
   reconstruct the existing named simulator. This can retire M05's bespoke
   pair of injections and prefix induction once the full joint law is recovered.
4. **Package the mathematical operations.** Reuse z-lean's round codec,
   polynomial agreement, linear code and conditioning results. Provide reusable
   theorems for encoded folds, switching and pad restriction with an actual
   independent application. Zook should supply its layouts, masks, characteristic-two
   identities and concrete profile table. A library record asking the client
   to prove the old soundness or privacy theorem in one field saves nothing.
5. **Replace a whole block and measure the net result.** Start with the repeated
   front and fold rounds. Connect the new state to the actual verifier on
   arbitrary transcripts, including failed decodes. Connect honest execution,
   extraction and full-view reads, then replace the callers and remove the old
   proofs. Repeat through the inter-level switch and terminal check. Count
   library additions and all local proofs and adapters at each deletion.

Preserve the public capstones, named extractor and simulator, ideal IOP security
bounds for both ledgers at all nine sizes, query budgets, and the current
fixed-transcript VC correctness and binding statements with their existing
premises. Keep the cases that detect unsound shortcuts, including malformed
words, a failed decoder, zero challenges, repeated queries and excess reads.
Validate each cut with a full build, the axiom and reuse checks, and a comparison
of all five public theorem statements and their definition dependencies.
When replacing an interpreter changes a definition inside a public statement,
prove that the generated and reference executions agree on arbitrary inputs
and use that equality to transport the theorem. An equality of decision bits
alone is insufficient for privacy or query complexity: compare the answers
and disclosed positions as well. Keep reference-only migration proofs out
of the new production import path and visible in the repository-wide count.

## Zook proof size after z-lean reuse · 2026-12-04

The goal is to write Zook as a small client of z-lean’s IOP and vector-commitment
contracts. Measure success by the **net Zook Lean code lines removed** while
preserving the public claims, assumptions, bounds, extractor and simulator.
Account for any new library code separately.

In an isolated checkout, the IOP capstone and committed verifier together
went from **16,688 to 16,441 lines**, a reduction of **247** with zero
new z-lean lines. This counts nonblank, noncomment source lines across the union
of their local imports, counting shared modules once. The baseline was Zook
`f7d7d82` with the local VC integration and z-lean pinned at `160549a`.
The tested patch is now applied in the working tree. [Tested patch](preserved/zook-loc-reduction.patch)
· [Counting method](tools/loc.py)

| Change in the tested patch | Net Zook lines removed |
|---|---:|
| Use z-lean’s named-extractor definitions, query predicates and claim-chain theorems directly. Delete the local copies and conversions. | 165 |
| Derive verifier agreement from `R00.stageIn_congr` and remove the duplicate recursion in `P01`. | 62 |
| Use one relation-encoding proof for the four layouts. | 20 |

The patch incorporates the changes from `339532a` and `d3636eb`. The full Lake
build, axiom audit and claim-chain reuse check passed. The statement fingerprints
of the three public capstone theorems and the two committed-verifier theorems
matched after accounting for names now exported from z-lean.

### Next reductions, in priority order

The counts below give the size of the relevant proof code **before the trial**.
Measure each replacement with its old proof bodies removed to determine net savings.

| Action | Existing code affected |
|---|---:|
| Give the ideal verifier, committed verifier and simulator one reader for disclosed rows. Use `VCContract.Batch` for distinct positions and map each original draw to its batch entry so repeated draws retain their meaning. Prove agreement through round `m` once and replace the separate prefix, lookup and stage arguments. [Stage agreement](../../Zook/Char2/Capstone/Work/R00.lean) · [Committed verifier](../../Zook/Char2/CommittedVerifier.lean) | 1,046 lines |
| Factor the common steps in nine round-soundness proofs. Fix the prefix, expose the fresh challenge and handle decoder failure once. Each round supplies its own polynomial or code-testing bound to the claim-chain argument. [Front rounds](../../Zook/Char2/Capstone/Work/S02.lean) · [Later rounds](../../Zook/Char2/Capstone/Work/I06.lean) | 507 lines |
| Derive indices and read locations from the same round schedule for the prover, verifier and simulator. [Schedule lemmas](../../Zook/Char2/Capstone/Work/I02.lean) | 603 lines |
| Express ordinary-row and W2 padding as additive maps. Prove surjectivity on distinct queried positions and apply z-lean’s uniform-mask theorem to both. [Masking proof](../../Zook/Char2/Capstone/Work/M05.lean) | 301 lines |

The first two actions cover **1,553 lines** of current proof code. Their net
reduction is still unmeasured.

## November integration history

Ledger: planning/reusable-lean/execution-state.json (tools/ledger.py show|ready|set). Only the
controller edits it. Packets: worker-packets/<ID>.md. Contracts: contracts/*.json, model-policy.json,
components.json, client-contracts.json, glue-report.json, inventory/index.json.

Integration branches (main checkouts): Zook /Users/zitek/Documents/GitHub/bizook branch main;
z-lean /Users/zitek/Documents/GitHub/z-lean branch z-tech/iop-knowledge (local only, NOT pushed;
base 3920a94 = tree of origin/main d6202f1; rebase before any publication). Zook resolves z-lean by
the PATH override ../z-lean (not a Git pin).

Worker slots: /Users/zitek/Documents/GitHub/wt/slot{1,2,3}/{bizook,z-lean} (git worktrees, branch
rl/<TASK>); tools/slot.sh SLOT TASK re-bases a clean slot on the integration heads. Integrate by
cherry-picking slot commits into the main checkouts, then one integration build + checks:
  lake build; lake env lean planning/reusable-lean/tools/SpecFingerprint.lean (diff vs
  baseline-spec-fingerprint.txt); scripts/CheckAxioms.lean, CheckClaimChainReuse.lean,
  CheckSumcheckReuse.lean; python3 planning/reusable-lean/tools/loc.py diff --base-zook 7f03234
  --base-zlean 3fe5c10.

Deletion tool: tools/delete_decls.py (Lean ranges from declaration-metadata.json, which describes
7f03234 — regenerate with tools/InventoryLean.lean before any further deletion batch). Lesson: exclude
@[simp]/@[reducible] declarations (simp rfl-lemmas are used without appearing in proof terms) and
close the keep-set under dependencies.

Machine: 16 GB RAM, 8 cores — at most 3 concurrent workers; full Zook builds take ~15 min when
z-lean changes.
- Before running scripts/CheckSumcheckReuse.lean run: lake build SumcheckProtocol.Properties.Lemmas.SoundnessLemmas (Zook no longer imports it; stale oleans otherwise).
- Statement preservation: since T03, the capstone closure contains the relocated
  IOPKnowledge.Query read-program definitions. Compare new fingerprints against
  accepted-spec-fingerprint.txt; when constants are renamed, extend checks/RenameEquivalence.lean
  (renames list) and run it — it re-hashes the new terms with names mapped back and compares with
  the BASELINE hashes (11 constants verified identical up to renaming at integration 3).

## State at integration 5 (O03)
- Accepted: F00-F11, S00-S05, S04/S06a/S06b, S07, S08, U01, U02a, U03, C02, C03, P00, P06, T03,
  O00-O02, H01 (+H01b measurement). In flight: O03 (integrated, build 5), S06 (slot3, z-lean only).
- Preservation checks to run at every integration: checks/RenameEquivalence.lean (whole closure vs
  baseline up to relocations; extend `renames` when a statement-closure constant moves) and, for
  simulator changes, checks/O03SimEq.lean (M02.psi = baseline psi). O03 changes M02 simulator
  internals, so RenameEquivalence is expected to report exactly M02 muPrime/blindCell/psiKind/
  coreKind/coreView/deleted-recurrence differences, all covered by O03SimEq.psi_eq.
- Next ready after O03: O04 (P01/P02/P03/I06 agreement duplicates -> R00.stageIn_congr; F06 says ~90
  in P01 alone), O05, O06, K01; C01 (needs the code-capability contract, see C01 note in RESUME
  below), T01, P04, L00 (after C01).
- C01 design note: one z-lean generator-matrix code view (gen : Fin n → Fin K → F, enc as a linear
  map, toSubmodule bridging LinearCodes.Algebraic codes / reedSolomonSubmodule) with optional
  capabilities Inj, restriction/pad surjectivity (Zook LevelCode.PAD), interleaved unique decoding
  (LevelCode.U), CA as Props; Zook LevelCode predicates become instances; no third code model, no
  omnibus class, numeric LinearCode.mcaProximityGapError is NOT a proof of anything.

## PAUSED (user request: Flock benchmark running) — resume only after the user says "resume"
No Lean builds were running at pause time; all workers had finished. Nothing was killed mid-build.
Pending integration (source changes preserved as commits on slot branches, not yet in main):
- O04 step 1: Zook commit 339532a on branch rl/O04 (worktree wt/slot1/bizook). P02/P03/I06 remain:
  they need a stage/round-bounded ObsAgree variant in R00 (proposed child ticket O04b).
- T01: Zook commit d3636eb on branch rl/T01 (worktree wt/slot2/bizook).
Resume commands (controller, from /Users/zitek/Documents/GitHub/bizook):
  git cherry-pick 339532a d3636eb
  lake build                                  # ~5-15 min, the heavy step
  lake env lean planning/reusable-lean/checks/RenameEquivalence.lean   # expect only the known M02 diffs
  lake env lean checks/O03SimEq.lean
  lake build SumcheckProtocol.Properties.Lemmas.SoundnessLemmas
  for s in CheckAxioms CheckClaimChainReuse CheckSumcheckReuse; do lake env lean scripts/$s.lean; done
  python3 planning/reusable-lean/tools/ledger.py set O04 ... / T01 ... ; python3 planning/reusable-lean/tools/results.py
Then continue with ready tasks: C01, P04, O06, O04b (see ledger).

## December 4 five-hour rewrite

The working objective and deadline are in [REWRITE_PROMPT.md](REWRITE_PROMPT.md).
The designated EC2 host built the 17,015-line baseline. It then built the
capstone using the parameterized certificate in H00 and the joint simulation
theorem in M05. All five public type fingerprints and the transitive closure
of their statement definitions matched the EC2 baseline byte for byte.
CheckAxioms, CheckClaimChainReuse and CheckSumcheckReuse passed.

The working-tree footprint after this checkpoint is 16,729 maintained code
lines, including the 95-line Zook mask layout, 92-line triangular observation
theorem and 11 additional reusable sampling lines. All of these lines are
charged locally. The measured reduction in maintained source is 286 lines.
The independent whole-tree scan found 19,259 code lines including 2,530 in
planning. The earlier 19,413 whole-tree baseline includes 2,398 planning lines.

The z-lean feature branch `z-tech/zook-proof-composition` now supplies the
library modules used in production. Zook's pin is e37bbcb87f776924f9b3996bc1d29a5e55cec827.
The S02 front steps and I06 encoded folds and padded switches use
`StageProgram.Application.refine`. The decoder and prover message are fixed
before the challenge. If decoding fails, the wire event has probability zero.
The original claim chain still handles malformed transcripts.

EC2 rebuilt all default targets and passed both reuse scripts, the axiom audit
and the five type and definition-closure comparisons. The examples for stage
composition and transcript replay also built against the new production imports.
At integration the scan found 16,426 maintained lines and 18,830 total lines
including 2,404 planning lines. Z-lean added 647 code lines relative to the
original pin, counted separately. The concrete front and fold adapters are in
the maintained count. The planning directory is receiving additional work in
this workspace, so its count is a point-in-time measurement.

The 15,554-line checkpoint passed the EC2 capstone, five closure comparisons,
axiom checks and pilot checks at z-lean ff99c8c. The production proof uses
the mask coordinate equivalence and relation encoding contract. The following
checkpoint also replaced both terminal sampling arguments, both quadratic
random aggregation tests, multivariate random evaluation and the two proofs
of the named extractor's coefficient recovery. Its explicit decoder remains
byte-for-byte identical in the five statements' definition closure.

At z-lean 4865174 the EC2 default build finished all 4,114 jobs. The five
statements, their definition closure, three Lean audit scripts and composition
checks passed. The client measured 15,208 maintained code lines, down 1,807
from 17,015. The whole repository measured 17,796 including 2,588 planning
lines. The z-lean branch grew by 1,169 code lines from 160549ab, making the
combined maintained-source reduction 638 lines. No main branch was merged.

At z-lean c5f0499 the verified client measured 15,115 maintained lines and
17,710 total including 2,595 planning lines. Library growth since 160549ab
was 1,317 lines, so the combined maintained reduction was 583. The EC2 build
and audit preserved all five reference statement and definition closures.
The affine-opening certificate feeds the malformed-word and near-word bounds.
Ordered observable histories feed the production view and simulator proofs.

At z-lean 8251432 the EC2 production build completed 4,123 jobs. Every
reference statement and definition closure matched, and the axiom, dependency
and pilot checks passed. The Zook tree measured 14,817 maintained Lean lines
(2,198 fewer than 17,015), or 17,666 with 2,849 planning lines. The library
grew by 1,522 lines from 160549ab. Combined maintained source fell by 676.
The production client now shares a causal prefix scan for stage inputs, a
single honest wire-cell law for completeness and privacy, and one certified
query-budget search across both profile generators. The front prover's actual
coefficient triple instantiates a reusable affine-table cubic theorem.

At aa6e6fd the full EC2 build, all five statement/closure comparisons, axiom
checks and protocol dependency checks passed. Zook measured 14,700 maintained
lines (−2,315) and 17,649 across the repo including 2,949 planning lines.
Reusable library growth was 1,593, for a combined maintained saving of 722.
The interleaved Reed–Solomon proof now calls ArkLib's proved implication from
joint proximity to the MCA event. The concrete decoder realizes the same
z-lean unique-message specification for both success and failure. Fold
soundness obtains its degree bound from the honest reconstruction theorem.

At c093531 the capstone, five reference comparisons and axiom and dependency
checks passed on EC2. Zook measured 14,539 maintained lines (2,476 removed)
and 17,686 across the repository, including 3,147 planning lines. Library
growth totaled 1,616 lines, giving a combined maintained reduction of 860.
The verifier and simulator now share the transcript-cell agreement proof, and
the schedule supplies a typed position for every round.

At 2bdd596 the EC2 audit passed at 14,381 maintained lines and 1,774 added
library lines. Both real wire layouts reuse the ragged-block lookup theorem.
At 8db0ea5 the full build, reference fingerprints, closure hashes, axioms and
dependency checks passed again. The front and encoded fold share the honest
replay invariant, the completeness and soundness proofs share the boundary
scalar, and the level and auxiliary RS codes share the encoder image and
aligned-padding interpolation laws. Zook measured 14,254 maintained lines
(2,761 removed), library growth was 1,859 and the combined maintained saving
was 902. All repository Lean totaled 18,248, including 3,994 planning lines.

At c10fa0e both production commitment verification and the independent
observed-expression verifier use shared honest-opening and row membership laws.
The full build, closure/axiom comparisons and pilot passed on EC2. Zook used
14,242 maintained lines (2,773 removed). Library growth was 1,910 lines, for a
combined saving of 863. Whole-repository Lean totaled 18,224, including 3,982
planning lines.

At b481e7f the EC2 audit passed all 4,131 build jobs, the five public
statement/definition-closure comparisons, axiom and dependency checks and the
pilot. The actual privacy and knowledge proofs consume the z-lean contracts
directly. The level and auxiliary code use one RS evaluation record for
injectivity, distance and both correlated-agreement ledgers. Maintained Zook
was 14,107 lines (2,908 removed), reusable library growth 1,937 lines and
combined reduction 971. The whole client repository had 18,237 Lean lines,
including 4,130 planning lines.

At 30f5c71 Zook measured 14,003 maintained lines, 3,012 below baseline.
The reusable library grew by 2,000, giving 1,012 fewer maintained lines across
the two repositories. Whole-client Lean totaled 18,393, including 4,390
planning lines. The 4,132-job EC2 build, five statement/closure comparisons,
axiom and dependency checks and the pilot passed. Both the level and auxiliary
privacy proofs use one linear cancellation law on their actual encoded rows.
The nine-profile generator uses checked fallback and path construction.

At the five-hour cutoff, the last fully audited production tree pinned
z-lean 86d6eb2 and contained 13,668 maintained Zook code lines, down 3,347
from 17,015. Shared library growth was 2,022, so the combined maintained
reduction was 1,325. The client repository measured 18,772 Lean lines
including 5,104 planning lines. The EC2 rowsingle audit passed all 4,132
build jobs, the five statement and definition-closure comparisons, axiom and
dependency checks, and the pilot. I06 now dispatches soundness over one
concrete schedule. Its native zero-ledger control and the direct epsilon and
lambda witnesses replace the historical duplicate certificate table.
The binding-encoding contract compiles square, padded, power-of-two and affine
R1CS encodings to the shared IOP pullback. A subsequent experiment simplifying
the empty-shape counterexamples was left in scratch and is excluded.
