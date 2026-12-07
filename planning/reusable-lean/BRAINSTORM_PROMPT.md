# Brainstorm: shrinking the Zook Lean proof through a modular ZK-proof library

## Mission

Over a continuous six-hour session, list as many techniques as you can for
shrinking the Lean proof of Zook. Rank them and back each one with evidence. The
real target is not a shorter Zook file. It is a **modular system for writing proofs
about ZK proof systems like Zook**, with z-lean as the reusable library and Zook as
its first client. Judge each technique by how much it saves **the next client
protocol** and **the human auditor**. Lines removed from Zook are not the measure.

You are brainstorming and gathering evidence, not refactoring. The output is a
findings list plus Graphiti entries. Small prototypes to test a technique are
allowed only under the isolation rules below.

## Clock

- At the start, run `date` and write the start time to
  `planning/reusable-lean/brainstorm/clock.txt`. Re-run `date` at every checkpoint.
- Do not finish before six elapsed hours. When a phase runs dry, go to the next
  phase, or loop back to the phase with the thinnest evidence. Running out of
  ideas means reading more literature or more code, not stopping.
- Every ~45 minutes, append a checkpoint to
  `planning/reusable-lean/brainstorm/LOG.md`: elapsed time, what was read, new
  findings, and the next step. If the context is summarized, resume from LOG.md
  and FINDINGS.md.

## Hard rules (from standing user decisions)

- Name: the protocol, the Lean development and the Rust crate are all **Zook**.
  Never write bizook, bizook3, zlock or zook3.
- **No checkout, stash, reset or branch switching** in `bizook` or `../z-lean`.
  Read other branches with `git -C ../z-lean log/show/diff <branch>` or
  `git worktree add` into the scratchpad. Do not push, merge or publish anything.
  z-lean commits (if any) carry no Claude attribution.
- Do not edit frozen spec files (`TargetsRev2`, `InterfacesRev2`) or the working
  trees of either repo. Prototypes go in a scratch worktree only.
- Moving lines upstream is not compression. Every savings estimate must separate:
  (a) code moved, (b) duplicate bodies eliminated, (c) adapter/shim overhead added,
  (d) net obligations a new client no longer writes.
- Never hide an unproved obligation behind a new structure, class or `sorry`.
  `native_decide` and new axioms count against a technique; check with
  `scripts/CheckAxioms.lean`.
- Library modules must not import Zook or its Review tree. Library examples must
  be non-trivial (a relation with invalid witnesses, error bounds below one).
- Show that something "is used" through the compiled dependency graph, not an
  `rfl` wrapper.
- Do not re-propose something already done or rejected. Check
  `planning/reusable-lean/{results.json,backlog.json,deletion-batches/,RESUME.md}`
  and the z-lean branches first. If a technique is already done somewhere, record
  it as "done in <branch/commit>", with what is left.

## Phase 0: Baseline (≈30 min)

1. Read `planning/reusable-lean/RESUME.md`, `component-map.json`,
   `components.json`, `client-contracts.json`, `glue-report.json`, `backlog.json`,
   `results.json`, `loc-baseline.json`, and `~/.claude/plans/wiggly-toasting-babbage.md`.
2. Measure the current Zook tree: lines per file in `Zook/`, `Review/` and
   `Upstreaming/` (~24.9k in `Zook/` at the time of writing). Break them down into
   spec, orchestration/glue, adapters and real mathematics, using the existing
   component map where it applies.
3. Record the dependency pins in `lakefile.toml` (z-lean `160549ab`, CompPoly
   `a1ac8925`, ArkLib `51a35e41`, Mathlib v4.35.0).

## Phase 1: What z-lean already has, branches included (≈60 min)

For `../z-lean`, check `main` and every branch. At the time of writing these are
`z-tech/iop-knowledge`, `z-tech/merkle-forest-vc`, `z-tech/kilian`,
`z-tech/vc-and-sumcheck-refactor`, `bump/lean-v4.35.0`, `review-pr-31`, the two
`ai-prover-*` branches, and the `rl/*` worker branches (T01, T03, S01, S02,
S06–S08, O01, O03, O04, P00, P06, C02). For each branch:
- `git log --oneline main..<branch>`, then skim the diff stat and the key new
  declarations.
- Classify each abstraction: IOP contracts (`IOPKnowledge`: Contract, Security,
  Conditioning, ClaimChain, RoundReduction), sumcheck, vector commitments / Merkle,
  Kilian/BCS compilation, linear codes, PCP, hashing, folding / suffix mask, round
  degree, simulation.
- Note which of these Zook consumes, which it duplicates locally, and which are
  only half-extracted (shim present, body still in Zook).

Also inventory the sibling libraries the user has locally: `../ArkLib`,
`../CompPoly`, `../kilian-lean`, `../makeproof`, `../ldt`, `../greenfield_zook`,
`../mathlib4`. Look for overlap with z-lean, and for patterns worth adopting or
deliberately not adopting.

## Phase 2: Mining for techniques in the Zook proof (≈90 min)

Go through the Zook development component by component (the capstone
`corollary_profileAll`, Char2, CommittedVerifier, R00–R03, M02/M07/M08 simulators,
P04 bridges, O-series stage recurrences, S-series upstreaming). For each piece,
ask every question below and record each hit as a candidate finding with
`file:line` evidence:

**Abstraction and structure**
- Which proof shapes repeat (per-round induction, claim chaining, union bound over
  rounds, Schwartz–Zippel application, hybrid/simulation step, congruence of stage
  outputs)? Could one generic lemma or combinator cover each family?
- Could a protocol be described as **data** (a round schedule / list of
  reductions) with soundness and completeness proved once over that data, so a
  client only supplies per-round facts?
- Composition theorems: sequential composition of reductions, parallel
  repetition, commit-then-open, the BCS/Kilian compiler, and the zero-knowledge
  simulator composing round by round. Which ones are missing from z-lean?
- Typeclasses or bundled structures vs explicit arguments: where would an
  `Oracle`/`Codeword`/`Field` interface remove parameter plumbing?
- Adopting the round-by-round soundness / state-restoration framing (as in ArkLib)
  vs the current one: what would be gained or lost?
- Specification size: can the spec be stated against a smaller trusted core
  (e.g. one generic "IOP with knowledge soundness ε" statement)?

**Proof engineering**
- Custom tactics/macros for recurring obligations (degree bounds, probability
  bounds, finset sums over the boolean hypercube, `Fin` index arithmetic,
  GF(2^128) characteristic-2 facts).
- Simp sets / `@[simp]` normal forms, `grind` annotations, `fun_prop`, `omega`,
  `decide`/`bv_decide`, `linear_combination`, `aesop` rule sets, `positivity`,
  `gcongr`. Where would one tactic call replace a manual chain?
- Proof by reflection / computational verification for finite facts (without
  `native_decide`).
- Definitional-equality design: making the stage/simulator definitions compute
  so equalities become `rfl` or `simp`, and removing `stageIn_congr`-style bridges.
- Deleting dead lemmas, inlining single-use lemmas, merging near-duplicate
  statements. Use the compiled dependency graph to find unused declarations.

**Library extraction**
- For each candidate helper: proposed z-lean module path, signature sketch, the
  clients besides Zook that would use it (Spartan, Binius-style, WHIR, Ligero,
  Brakedown/Blaze, GKR, FRI-based IOPs, Kilian), and a non-trivial library example.

## Phase 3: Literature (≈2 h; go back to it whenever a phase runs dry)

Read widely and take notes on concrete techniques, not summaries. For each source
record the citation, the URL, the technique, and whether it applies to Zook/z-lean.
ePrint PDFs return 403 from this machine: use abstract pages, open-access mirrors
or arXiv, extract text with `pdftotext`, or list the paper as "needs PDF from
user". Verify every source exists before citing it. Do not cite from memory.

Starting areas (go further; follow citations):
- **Lean/ITP frameworks for interactive proofs and crypto**: ArkLib (its
  OracleReduction, round-by-round soundness, composition), VCV-io / OracleComp,
  CompPoly, the "formally verified SNARKs" efforts around zkEVM verification, Lean
  formalizations of sumcheck, FRI, Ligero/Brakedown, WHIR/STIR, Binius, Merkle
  commitments, Fiat–Shamir / BCS.
- **Other proof assistants**: SSProve (state-separating proofs in Coq), EasyCrypt
  (pRHL, code-based games), CryptHOL (Isabelle), FCF, CertiCrypt, Iris-based
  probabilistic logics (Clutch etc.), CryptoVerif, Squirrel, Jasmin/libjade
  proofs. What do they use to keep game-hopping and simulation proofs short?
- **Modular security theory that maps to proof structure**: state-separating
  proofs, UC/composability, round-by-round and state-restoration soundness, the
  generic soundness of the IOP→argument compilers (BCS, Kilian, Micali),
  reductions of knowledge (Kothapalli–Parno), and interactive oracle reductions as
  a composable unit.
- **Proof engineering research**: proof-repair and proof-reuse surveys (e.g.
  "QED at Large"), Mathlib design conventions (bundling, hierarchies, `simp`
  normal forms), Lean 4 metaprogramming for domain tactics, proof by reflection,
  `grind`/SMT-style automation in Lean, hammers (LeanHammer, lean-auto, Duper),
  Aesop, and LLM/AI provers. Here, record what lowers proof *maintenance and
  authoring* cost for agents.
- **Related verified-crypto efforts**: Jolt/zkVM verification work, Plonk/Groth16
  formalizations, verified circuit compilers, and the reports from those projects
  on what made their proofs large.

## Phase 4: Synthesis and prototypes (≈60 min, interleaved)

- Pick the 3–5 highest-value candidates and, where cheap, prototype each in a
  **scratch worktree** to measure its real effect (lines, obligations, axioms,
  build time). Keep a prototype that does not build as a negative result.
- Rank everything.

## Deliverables

1. `planning/reusable-lean/brainstorm/FINDINGS.md`. One entry per technique:
   - **ID / name**
   - **Category**: abstraction | composition theorem | tactic/automation |
     definitional design | spec reduction | dead-code | literature-import
   - **Where it applies**: `file:line` in Zook and/or z-lean
   - **Status**: new | done in <branch@commit> | partially done | rejected before (where)
   - **Estimated effect**: moved / duplicates eliminated / adapter overhead /
     net client obligations saved, with the counting method. Mark estimates as
     estimates and prototype measurements as measured.
   - **Reuse**: which other protocols benefit
   - **Evidence**: paper/repo links, prototype path
   - **Risk / cost**: hidden obligations, axioms, build time, Mathlib churn
   - Ranked top-to-bottom by (next-client savings × confidence) / cost.
2. `planning/reusable-lean/brainstorm/LITERATURE.md`: an annotated bibliography
   of every source read, with the technique taken from it, or "nothing applicable".
3. `planning/reusable-lean/brainstorm/LIBRARY_SKETCH.md`: the proposed z-lean
   module layout for a modular "proofs about ZK proof systems" system. Show which
   modules exist (with branch), which are new, and the minimal interface a new
   client protocol implements.
4. **Graphiti** (group `zurkon`; Zook is Zurkon's first integration). If Graphiti
   MCP tools are connected (`ToolSearch` "graphiti"), use them. Otherwise call
   `python3 -I /Users/zitek/Documents/GitHub/zurkon/scripts/graphiti.py <tool> '<json>'`
   (start with `get_status`; it reads the credential itself, so never put keys
   in prompts, memories or files).
   - Before adding, `search_memory_facts` with `group_ids=["zurkon"]` to avoid
     duplicates and to find facts a finding supersedes.
   - `add_memory` with `group_id="zurkon"`, a descriptive `name`, and a
     self-contained `episode_body`. Add one episode per accepted finding and per key
     source, naming the technique, component, z-lean module, paper and branch, and
     whether it was measured or estimated, with the date. If a finding supersedes
     an older fact, say so explicitly in the body.
   - If Graphiti is unreachable, write
     `planning/reusable-lean/brainstorm/graphiti_episodes.jsonl` (name,
     episode_body, source_description, reference date) and say plainly in the final
     report that the episodes were not loaded.
   - Only *findings and decisions* go into Graphiti, not raw tool or web output.
5. Final message: the top 10 findings, what was measured vs estimated, what is
   already done in which branch, and what needs a decision from the user.
