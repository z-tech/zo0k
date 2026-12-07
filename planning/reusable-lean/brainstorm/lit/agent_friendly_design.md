# Agent-friendly and audit-friendly formal libraries: literature survey (2023–2026)

Written 2026-12-04 for the z-lean design brainstorm. Question: what makes a Lean library, and a
protocol proof built on it, **easy for an AI agent to write** and **quick for a human to audit**?

Calibration point (from `../FINDINGS_WORKING.md`): the first client, Zook, has about 17k maintained
lines, 1,450 theorems (771 of them ≤5 lines), 273 trivial theorems, about 4,300 lines unreachable
from the public theorems, zero `grind` uses, and a frozen-spec layer (TargetsRev2 + InterfacesRev2)
of 1,847 lines, of which the measured audit surface is about 1,550 lines.

## Method and reading levels

Every source below was fetched during this session (2026-12-04) with WebFetch, `gh api` or
`curl`+`pdftotext`. Nothing is cited from memory. "How read" gives the level of access:

- **abstract only**: the arXiv abstract page (or equivalent landing page) and nothing else.
- **full text (HTML)**: the arXiv HTML rendering was read. WebFetch reads at most 100k characters
  per call, so for long papers the section actually read is named.
- **README / doc page**: the primary repository or documentation page.
- **secondary**: press or blog coverage, used only for facts not available in a primary source.

WebFetch returns a model-written extraction of the page, so short quotations below may be lightly
paraphrased; numbers were checked against the extraction, not the PDF. Model names (GPT-5.x,
Gemini 3, Opus 4.x, and so on) are reproduced as the sources give them.

One claim seen in a search snippet was **not** verified and is excluded: a "38 hidden defects"
count for the Vero benchmark (the arXiv abstract and the Berkeley blog give no count).

---

## Part 1. Benchmarks and studies of LLM proving in real repositories

### 1. VeriSoftBench (Xin, Chen, Durrett, Dillig; arXiv 2602.18307, COLM 2026)
- URL: https://arxiv.org/abs/2602.18307, https://arxiv.org/html/2602.18307
- How read: full text (HTML), including Table 3, Table 4, Appendix B.
- Findings:
  - 500 Lean 4 proof obligations from open-source verification repositories, **including ArkLib**.
    On average a task has 11.6 direct and 37.9 transitive project dependencies.
  - **Curated context (ground-truth dependency closure with proof bodies elided) beats the whole
    repository for every model**: Gemini-3-Pro 41.0% vs 34.8%; Claude Opus 4.5 31.2% vs 23.2%;
    GPT-5.2 12.6% vs 10.8%; Goedel-Prover-V2 5.6% vs 5.2%.
  - **Dependency depth predicts failure.** Spearman correlation with success: nesting depth −0.34
    to −0.36, total transitive dependencies −0.34, proof length −0.24 to −0.25, while direct
    dependency counts have |r| < 0.19. Nesting depth stays significant after controlling for the
    repository (partial r = −0.208). Success by depth (Gemini-3-Pro, curated): depth 1–3: 38.0%,
    4–6: 25.5%, 7+: 21.1%. The gap between curated and full context widens with depth.
  - **ArkLib and lean-mlir are the hardest repositories**: 17.6% curated and 10.9% full, against
    47.6% and 43.7% on the 21 other repositories.
  - **The most common failure is "unknown identifier"**: 49.3% (curated) and 48.9% (full) of
    failures, meaning the model invents project-specific names.
  - Mathlib-tuned provers transfer poorly to project-specific abstractions (Goedel-Prover-V2 at about 5%).
- Applicability: this is the most direct evidence for z-lean. Keep helper chains shallow, give
  the agent the dependency closure with bodies elided rather than the whole repository, and
  provide name lookup, since half of all failures are invented names. ArkLib-style protocol code
  is the worst case measured.

### 2. Vero (Ye, Lou, Sun, Song, Yan, Kasriel, Zhang, Yang, Kong, He, Song; arXiv 2608.13522)
- URL: https://arxiv.org/abs/2608.13522, https://rdi.berkeley.edu/blog/vero
- How read: abstract plus the Berkeley RDI blog post (primary, by the authors).
- Findings:
  - 43 multi-module Lean 4 repositories with 743 scored APIs and 2,705 specifications. The best
    agent fully solves 27/43. It passes 87.3% of individual specifications, but full-repository
    solves are much rarer.
  - **Pass rate falls with helper-chain depth: 83.9% with no helper, 50.6% at depth ≥4**
    (code-and-proof mode).
  - **In full solves, helper theorems are a median of about 72–74% of proof lines, and most helpers
    serve several specifications.** Reusable local lemma libraries are what solves repositories.
  - Agents "commit to an implementation early" and keep growing proofs instead of revisiting a
    definition when a proof plan stalls.
  - Audit step: agents can submit machine-checked evidence that a specification is unsatisfiable,
    that a set of specifications is jointly inconsistent, or that the reference code is wrong.
    Confirmed defects were repaired before evaluation (no count given). The grader rebuilds from
    clean source, checks an axiom allowlist, and screens for trivializing declarations.
- Applicability: deep helper chains are where agents fail. Shared helpers are what make
  repository-scale proofs succeed, so z-lean should supply the shared helpers instead of each
  client rediscovering them. Specifications themselves need machine checks (non-vacuity), not only
  human review.

### 3. VeriBase (Zhang, Li, Chen, Zhou, Xie, Yao; arXiv 2611.01743)
- URL: https://arxiv.org/abs/2611.01743, https://arxiv.org/html/2611.01743
- How read: abstract plus full text (HTML).
- Findings:
  - A theorem library built automatically from 4,191 programs raises agent success by up to 17.0%
    and cuts completion time by up to 21.4%, across four benchmarks and three LLMs.
  - **Curated beats big**: the curated library (5,940 declarations) reaches 85.0%, while a
    mechanically aggregated library (17,145 declarations) reaches only 65.0%, which the authors
    attribute to retrieval noise. Raw retrieval of past solutions reaches 72.0%.
  - **Generalization matters**: removing the generalization step drops success from 85.0% to
    71.0%. Keeping code and its theorems together beats either alone (74.0% without code, 75.0%
    without theorems).
  - Harvest rule: keep a candidate only if it recurs across at least 3 tasks (similarity threshold
    0.8), and apply Add/Skip/Merge against the existing library, recompiling after each batch.
  - Reuse is real but partial: of 661 successful runs, 173 referenced harvested theorems and 117
    referenced harvested code (lower bounds).
- Applicability: grow z-lean from patterns that recur in at least 3 places, and generalize them
  before admitting them. Do not bulk-import agent helpers: a larger, noisier library performed
  worse.

### 4. "Library Learning Doesn't" (Berlot-Attwell, Rudzicz, Si; arXiv 2410.20274, MATH-AI@NeurIPS'24)
- URL: https://arxiv.org/abs/2410.20274
- How read: abstract only.
- Findings: in LEGO-Prover and TroVE, reuse of learned library functions is "extremely
  infrequent". Ablations attribute the accuracy gains to self-correction and self-consistency,
  not to reuse.
- Applicability: lemmas that agents create as a side effect are mostly single-use, which matches
  Zook's 771 small lemmas. A library must be curated and designed, not accumulated.

### 5. LEGO-Prover (Wang et al.; arXiv 2310.00656)
- URL: https://arxiv.org/abs/2310.00656
- How read: abstract only.
- Findings: a library of more than 20,000 generated "skills" (lemmas). miniF2F-valid rises from
  48.0% to 57.0%; adding the new skills raises success from 47.1% to 50.4%.
- Applicability: a 20k-lemma library bought a few points, and entry 4 shows the reuse was rare.
  Library size is the wrong target.

### 6. miniCTX (Hu, Zhu, Welleck; arXiv 2408.03350)
- URL: https://arxiv.org/abs/2408.03350, https://arxiv.org/html/2408.03350
- How read: abstract plus full text (HTML), Table 3 and the ablations.
- Findings:
  - Theorems drawn from real repositories, with contexts of tens of thousands of tokens.
  - Preceding in-file context roughly doubles GPT-4o (11.72% to 27.08%). A file-tuned model
    reaches 35.94%, against 19.53% for state-only tuning.
  - **Retrieved premises can hurt**: for the file-tuned model, adding premises lowers the average
    from 35.94% to 30.21%, and on PFRcross from 44.19% to 16.28%. Longer retrieved premises
    relative to the context correlate with lower success.
- Applicability: nearby definitions and example proofs in the same style help more than a pile of
  retrieved lemmas. A short worked example of a library pattern (one fully proved round, say) is
  valuable context.

### 7. SorryDB (Letson, Sarra, Poiroux, … Taelman; arXiv 2603.02668)
- URL: https://arxiv.org/abs/2603.02668, https://arxiv.org/html/2603.02668v1
- How read: abstract plus full text (HTML), Table 1 and Appendix I.
- Findings:
  - 1,000 open `sorry`s from 78 active GitHub Lean projects.
  - A trivial tactic closes 2.1% and a curated tactic list 8.4%. Single-shot LLM pass@32 ranges
    from 13.2% to 20.5%. Self-correcting loops reach 27.1–27.9%, an agentic loop 30.3%, and the
    union of all methods 35.7%.
  - Iterative compiler feedback is the main driver. `grind` and `aesop` are the best tactics.
    `exact?` uniquely solves many tasks whose content already exists in Mathlib.
  - Without library search, provers fail to find existing theorems. One agentic run failed by
    calling search repeatedly instead of writing the proof.
- Applicability: run deterministic automation (`grind`, `aesop`, `exact?`) on every obligation
  before an LLM sees it, and use compiler-in-the-loop agents. Search tools help but need a budget.

### 8. LeanAgent (Kumarappan et al.; arXiv 2410.06209)
- URL: https://arxiv.org/abs/2410.06209
- How read: abstract only.
- Findings: lifelong learning across 23 Lean repositories, proving 155 previously `sorry`ed
  theorems. Uses a dynamic premise database and curriculum ordering. No retrieval metrics in the abstract.
- Applicability: repository-specific premise databases are a known lever. z-lean can make one
  cheap by keeping a small, well-named public API.

### 9. LeanDojo / ReProver (Yang et al.; arXiv 2306.15626, NeurIPS 2023 D&B)
- URL: https://arxiv.org/abs/2306.15626
- How read: abstract only.
- Findings: 98,734 Mathlib theorems. Retrieval over the *accessible* premises (found by program
  analysis), with hard negatives, outperforms non-retrieval baselines and GPT-4. Its
  "novel premises" split tests generalization to lemmas not seen in training.
- Applicability: premise accessibility is something a library controls (imports, namespaces,
  visibility). A narrow import surface shrinks the retrieval space.

### 10. Lean Copilot (Song, Yang, Anandkumar; arXiv 2404.12534)
- URL: https://arxiv.org/abs/2404.12534
- How read: abstract only.
- Findings: on *Mathematics in Lean*, 74.2% of proof steps were automated against 40.1% for
  `aesop`, and human-entered steps fell from 3.86 to 2.08 per proof.
- Applicability: in-editor suggestion plus strong automation removes most small steps. The
  library should be tuned so that such tools succeed (good simp and `grind` sets).

### 11. Lean Refactor Arena entry report (Cheng; arXiv 2611.13011, NeurIPS 2026 AI-for-Verifiable-Coding workshop)
- URL: https://arxiv.org/abs/2611.13011, https://arxiv.org/html/2611.13011
- How read: abstract plus full text (HTML), first 100k characters.
- Findings:
  - The Arena scores proof-body token reduction (L), heartbeat reduction (H) and toolchain
    compatibility (Z). A changed statement, a forbidden construct or a `sorry` scores zero.
    Reference proofs score 33.33. This entry scored 86.31 (top score 92.57) at about $2.77 per problem.
  - **Compile-gated programmatic rewrite rules beat prompt text.** Rules fixed before release
    added +0.93 points. Post-step passes changed 33 problems and made none worse.
  - Rewrites included step deletion and merging, projection paths in place of destructuring,
    functional induction, minimized `grind` hint lists, and replacing closers with the explicit
    `simp only` or `grind only` call that Lean suggests. A gate requires the exact statement and a
    paired measurement win for each change.
- Applicability: a mechanical compression pass is cheap and safe when it runs under a statement
  freeze and a compile gate. **Caveat:** the Arena rewards brevity and speed, not readability.
  ArkLib's guide explicitly warns against expanding a stable `simp` into a brittle `simp only`
  list (entry 37).

### 12. FORALL-LEAN-AGENT (Lwin; arXiv 2610.00885, NeurIPS 2026 VeriCodeGen workshop)
- URL: https://arxiv.org/abs/2610.00885
- How read: abstract only.
- Findings: "successful compilation alone does not establish that a candidate proves the intended
  statement." The harness combines isolated workspaces, a fresh review with statement comparison,
  an axiom audit and independent proof checking, and ties all evidence to the candidate artifact.
  On a 100-task VeriSoftBench subset, success rose from 93 to 100 and cost fell from $69 to $62.
- Applicability: run the reviewer in a fresh context, separate from the author agent, and record
  the evidence with each accepted artifact.

### 13. AIProver (Jana et al.; arXiv 2610.05367)
- URL: https://arxiv.org/abs/2610.05367
- How read: abstract only.
- Findings: verifiers for type correctness, completeness and *semantic* correctness drive the
  harness. Semantic correctness goes from 41.9% to 79.8% as a Claude Code skill and from 34.1% to
  62.4% as a Codex skill. The authors note that research proofs often need concepts missing from Mathlib.
- Applicability: an explicit semantic-faithfulness check, separate from compilation, roughly
  doubles faithful output.

### 14. LeanMarathon (Zhang, Sun, Suzuki, Lee, Liu; arXiv 2606.05400)
- URL: https://arxiv.org/abs/2606.05400
- How read: abstract only.
- Findings: at scale, failures come from **statement drift, tangled dependencies, decaying context
  and local repairs that break distant work**. Its fix is an "evolving blueprint" Lean file that
  serves as the proof skeleton, a natural-language proof graph and a shared record. Four agents
  with scoped contracts construct, audit, prove and repair. Target fidelity is stabilized by
  adversarial review *before* proving, then proof work runs from the leaves up in CI-gated rounds.
  Result: 7 target theorems and 258 lemmas, with no `sorry`.
- Applicability: freeze and adversarially review targets first, then prove. Keep shared state in a
  file, not in agent memory. Zook's cards are an instance of this pattern.

### 15. APOLLO (Ospanov, Farnia, Yousefzadeh; arXiv 2505.05758)
- URL: https://arxiv.org/abs/2505.05758
- How read: abstract only.
- Findings: compiler-guided repair isolates the failing sub-lemmas, applies automated solvers,
  calls the LLM only on the remaining goals, then recombines. Goedel-Prover-SFT's sample budget
  falls from 25,600 to a few hundred (65.6% on miniF2F). o3-mini and o4-mini rise from 3–7% to over 40%.
- Applicability: when an obligation is one small lemma, a failure localizes and repair is cheap.

### 16. DeepSeek-Prover-V2 (Ren et al.; arXiv 2504.21801)
- URL: https://arxiv.org/abs/2504.21801, https://arxiv.org/html/2504.21801
- How read: abstract plus full text (HTML), first 100k characters.
- Findings: the sketch is "a sequence of `have` statements, each concluded with a `sorry`". Each
  `have` is extracted as a standalone lemma, with and without the earlier subgoals as hypotheses,
  and a 7B prover proves them. Reports 88.9% on miniF2F-test and 49/658 on PutnamBench.
- Applicability: `have … := by sorry` skeletons are the native decomposition format for current
  provers, so a z-lean obligation generator should emit them.

### 17. Hilbert (Varambally et al.; arXiv 2509.22819, ICLR 2026)
- URL: https://arxiv.org/abs/2509.22819
- How read: abstract only.
- Findings: recursive subgoal decomposition plus a semantic theorem retriever and verifier
  feedback. 99.2% on miniF2F and 462/660 (70.0%) on PutnamBench.
- Applicability: decomposition and retrieval are both needed. Decompose only when the direct attempt fails.

### 18. Goedel-Prover-V2 (Lin et al.; arXiv 2508.03613)
- URL: https://arxiv.org/abs/2508.03613
- How read: abstract only.
- Findings: the 8B model reaches 84.6% pass@32 on MiniF2F. The 32B model reaches 88.1%, rising
  to 90.4% with compiler-feedback self-correction. 86 PutnamBench problems at pass@184.
- Applicability: self-correction from compiler feedback adds a few points even for strong
  provers. Its poor transfer to repository code is shown in entries 1 and 7.

### 19. Kimina-Prover Preview (Wang et al.; arXiv 2504.11354)
- URL: https://arxiv.org/abs/2504.11354
- How read: abstract only.
- Findings: reinforcement learning on Qwen2.5-72B reaches 80.7% on miniF2F at pass@8192.
- Applicability: limited. Its competition focus does not transfer (Kimina 8B scores 1.0% pass@1
  on SorryDB, entry 7).

### 20. Seed-Prover (Chen et al.; arXiv 2507.23726)
- URL: https://arxiv.org/abs/2507.23726
- How read: abstract only.
- Findings: "lemma-style whole-proof reasoning" refines proofs using Lean feedback, already-proved
  lemmas and self-summarization. 78.1% of past IMO problems, over 50% of PutnamBench, and 5 of 6
  problems at IMO 2025.
- Applicability: even the strongest provers work lemma by lemma and feed proved lemmas back in.
  Lemmas with well-named, stable statements are the unit of progress.

### 21. Aristotle (Achim et al., Harmonic; arXiv 2510.01346)
- URL: https://arxiv.org/abs/2510.01346
- How read: abstract only.
- Findings: Lean search plus an informal reasoner that "generates and formalizes lemmas", plus a
  geometry solver, gives gold-medal-equivalent IMO 2025 performance. On a 100-task VeriSoftBench
  subset (entry 1), Aristotle solved 69%.
- Applicability: same lemma-centric pattern. It has already been tried on ArkLib-type code
  (VeriSoftBench subset).

### 22. AlphaProof (Hubert et al., Nature 2025)
- URL: https://research.google/pubs/olympiad-level-formal-mathematical-reasoning-with-reinforcement-learning/
- How read: abstract only (Google Research publication page).
- Findings: AlphaZero-style RL in Lean on "millions of auto-formalized problems", with test-time
  RL on problem variants. Silver-medal level at IMO 2024, together with AlphaGeometry 2.
- Applicability: indirect. In entry 25, AlphaProof is used to flag misformalized statements.

### 23. AxiomProver at Putnam 2025 (Axiom Math)
- URL: https://reservoir.lean-lang.org/@AxiomMath/Putnam2025
- How read: Reservoir package page (primary).
- Findings: all 12 problems solved (8 during the competition). Proof sizes are 340–2,054 lines per
  competition problem (for example A1: 652 lines, 110 min, 7M tokens; A5: 2,054 lines). Solutions
  are checked with SafeVerify (`lake run verify`).
- Applicability: autonomous proofs of short statements run to hundreds or thousands of lines, so
  bloat is the default output. Compare the compression tools in entries 11 and 24.

### 24. LeanPolish dataset (anonymous; Hugging Face)
- URL: https://huggingface.co/datasets/leanpolish-anon/lean-proof-compression/blob/main/README.md
- How read: dataset card.
- Findings: 33,402 accepted kernel-verified proof-shortening rewrite pairs (33,360 of them
  strictly shorter) and 65,596 rejected candidates. The data includes shards over the 12 AxiomProver
  Putnam 2025 solutions and compares against AXLE `simplify_theorems`. The card gives no aggregate
  compression ratio.
- Applicability: kernel-checked proof shortening is now tooling, not research. It can be a CI step
  for clients.

---

## Part 2. Large AI-assisted and blueprint-driven formalization projects

### 25. Formal Conjectures (Firsching, Lezeau, Mercuri, Horváth, Dillies, Sönne, Wieser, Zhang, Hubert, Agüera y Arcas, Kohli; arXiv 2605.13171)
- URL: https://arxiv.org/abs/2605.13171, https://arxiv.org/html/2605.13171v1,
  https://github.com/google-deepmind/formal-conjectures
- How read: abstract plus full text (HTML), first 100k characters; README via search listing.
- Findings: this is the best quantitative study of statement errors found.
  - **291 misformalizations fixed**: misrepresentation 140 (48.1%: wrong quantifiers or
    connectives, omitted hypotheses), semantic 103 (35.4%: ℕ conventions, Mathlib operator
    definitions), implicit conventions 23, reporting 15, syntactic 9, and only 1 genuine
    mathematical error.
  - **Detection**: automated provers (AlphaProof) attempt proofs and disproofs, and "manually
    inspecting these results primarily reveals misformalizations". A *trivial* proof, or a proof
    that ignores a hypothesis, signals a wrong statement (Erdős 918, Erdős 124).
  - **Practices**: mandatory review by people with both Lean and domain expertise. Each new
    definition comes with **test lemmas and API statements (467 tests and 155 API statements,
    23.8% of all statements)**. State the simplest variant and include solved special cases. Use
    `answer(sorry)` so the statement does not presuppose its answer. Linters enforce metadata.
- Applicability: for z-lean, every security definition (soundness, ZK, RBR) should ship with test
  lemmas, including a known-insecure protocol that fails the definition. Run a prover on each
  headline statement: a short proof is a red flag.

### 26. Anthropic: formalizing Fermat's Last Theorem (with Prove2Me), 2026
- URLs: https://www.anthropic.com/research/formalizing-fermats-last-theorem;
  secondary: https://thenextweb.com/news/anthropic-claude-fermat-last-theorem-lean-buzzard
- How read: primary research post plus secondary press coverage.
- Findings:
  - Dozens of Claude agents worked about 11 days and produced about 13M lines of Lean (more than
    5× Mathlib). Of 30,300 theorems, 29,500 are used in the final proof. About 6B output tokens.
    The proof uses the three standard axioms, and a comparator matched its statement against
    Mathlib's FLT statement.
  - **The first attempts failed**: agents "quickly lost track of the project's state and stopped
    collaborating effectively."
  - **The fix** was Prove2Me: a DAG of theorem statements that agents use to pick work,
    **statements and proofs in separate files**, and a **natural-language description per statement
    for search and reuse**.
  - Anthropic says the proof is "likely much longer than it needs to be." Compilation takes nearly
    20× longer than Mathlib (TNW). Buzzard's cheating check was to have an agent list every line
    that was not a definition or proof. About 100 lines came back, all a convenience tactic (TNW).
- Applicability: this is the strongest evidence that explicit shared state (a DAG of frozen
  statements) is what lets agent swarms finish. It also shows that unconstrained swarms produce
  enormous, un-golfed output. Statement matching was done with a comparator, not by reading the proof.

### 27. Prove2Me (Chen, Lu, Marwaha, Peng, Yuen; NeurIPS 2026; preprint 2608.28433)
- URLs: https://www.alphaxiv.org/abs/2608.28433,
  https://daplab.cs.columbia.edu/general/2026/09/09/fermats-last-theorem-agents.html
- How read: alphaXiv abstract and figures page, plus the authors' lab blog.
- Findings:
  - **A theorem statement is "an immutable object"**: accepted statements and sketches cannot be
    silently edited, so proved children compose with parents.
  - A proof sketch is a `sorry`-free parent proof that imports possibly-open children.
  - **Human audit is concentrated on each mission's goal, definitions and milestones.** An auditor
    agent translates Lean back into mathematics for a human to compare, but the paper says this
    read-back "does not guarantee faithfulness automatically".
  - Earlier attempts without the platform "lost state and duplicated work" (blog).
    Natural-language search is the deduplication mechanism. Example mission: a bandit-algorithms
    textbook, 151K lines, 6 agents, 13 days.
- Applicability: this matches z-lean's needs closely. Immutable target statements, a small
  human-audited core (goal plus definitions), sketches that import open children, and
  natural-language search for reuse.

### 28. Math Inc. Gauss: strong Prime Number Theorem (2025)
- URLs: https://math-inc.github.io/strongpnt;
  https://leanprover-community.github.io/archive/stream/219941-Machine-Learning-for-Theorem-Proving/topic/Math.2C.20Inc.2C.20and.20Gauss.20discussion.html
- How read: project page (primary) and the Lean Zulip discussion thread.
- Findings:
  - About 25k lines and about 1.1k theorems and definitions. Gauss wrote most of it, with
    "targeted human scaffolding and review of key lemmas and strategies." Only critical statements
    were checked by hand: "We manually checked critical Lean statements" (Poiroux).
  - Community audit:
    - Zero `structure` or `class` declarations, and about 30 definitions, "all really basic"
      (Nuccio, Rute). The abstraction and API design was called "bad to the point of being nearly
      useless" (Robson).
    - `tryAtEachStep exact?` found a lemma that follows trivially from Mathlib and a duplicate
      lemma, so "lots of room to be compressed" (Renshaw). "Monster proof bodies" (Ballard).
    - The agent sometimes skipped misformalized lemmas and sometimes used them (Poiroux).
    - Rute gives an example of a correct theorem that is still a misformalization.
- Applicability: this is the canonical case of agent bloat. It shows no abstractions, trivial
  duplicates of library facts, misformalized intermediate lemmas, and statements spot-checked
  rather than audited. `tryAtEachStep exact?` is a cheap dedup detector.

### 29. Math Inc. Gauss: sphere packing in dimensions 8 and 24 (2026)
- URLs: https://www.math.inc/sphere-packing;
  https://leanprover-community.github.io/blog/posts/SpherePacking-1;
  https://arxiv.org/abs/2604.23468 (Hariharan et al., "Progress in Formalizing Sphere Packing in
  Dimension 8"); https://www.cmu.edu/mcs/news-events/2026/0908-hariharan-fields-formalizing-proofs;
  https://www.scientificamerican.com/article/what-happens-when-ai-starts-checking-mathematicians-work
- How read: Math Inc. page (primary), the project's own Lean-community blog post, arXiv abstract
  only, the CMU news piece, and Scientific American (secondary).
- Findings:
  - Gauss finished dimension 8 in 5 days (the team had estimated 6 more months). Dimension 24
    took about 2 weeks.
  - **Peak about 500,000 lines; released about 200,000 lines after Gauss refactored its own code.**
  - Project-team checks on Gauss output: no definitions modified, standard axioms only, cursory
    checks for metaprogramming hacks, and `lean4checker` (SpherePacking blog).
  - The project team says Gauss code is not at its editorial standard, so it must be golfed,
    refactored, generalized and modularized before merging. "Math, Inc. code was difficult to
    read" (CMU). "AI is capable of formalizing mathematics but not canonizing it" and "can they
    build reusable formal infrastructure? Not yet" (CMU). Maintainers are continuing with their own code.
- Applicability: even after a 2.5× self-refactor, the output was not readable enough for the
  maintainers to adopt. Readability and reusability have to be designed into the library and the
  workflow; a cleanup pass afterwards was not enough.

### 30. Lean Zulip FLT thread: "accelerating FLT (with tactics or AI)"
- URL: https://leanprover-community.github.io/archive/stream/416277-FLT/topic/accelerating.20FLT.20(with.20tactics.20or.20AI).html
- How read: Zulip archive thread.
- Findings:
  - Buzzard: "'Filling in proofs of small lemmas' is not the bottleneck." He separates "just get
    the proof done" from "prove the right lemmas and make the right API". He wants humans to
    formalize definitions ("I would not trust machines to do this yet"), and sees unidiomatic AI
    proofs as a maintenance burden.
  - Kontorovich: Claude is "remarkably good at following conventions" for names and docstrings.
  - Rute: trust comes from kernel acceptance, no extra axioms, and a statement matched against a
    reference fixed in advance.
- Applicability: humans (or z-lean) own definitions and API, and agents fill proofs. Trust rests
  on statement matching against a pre-fixed reference.

### 31. PFR project reflections (Tao et al., Lean Zulip, Dec 2023)
- URL: https://leanprover-community.github.io/archive/stream/412902-Polynomial-Freiman-Ruzsa-conjecture/topic/Project.20completed!.20.20Thoughts.20and.20reflections.3F.html
- How read: Zulip archive thread. Tao's blog tour URL returned 404, so it was not used.
- Findings:
  - `sorry`-free about three weeks after the blueprint started, with 19 people thanked by name.
    Tao: "Blueprint works really well to break up the project into lots of chunks." He calls the
    blueprint "Lean pseudocode".
  - **The slow parts were "obvious" technical steps, not the interesting mathematics.**
  - Buzzard proposed a GitHub issue per blueprint node ("Issues are cheap"). Duplicated work
    happened once. Tao suggested claim and release tokens.
  - After completion, Dillies spent 2 days moving prerequisites into Mathlib-style files,
    iterating "move files with no PFR imports to Mathlib".
  - CI matters: an admin push that skipped CI broke the build.
- Applicability: one node per task, explicit claims, and a dependency graph. Glue and "obvious"
  steps dominate effort, which is exactly the part a library should absorb. Upstream general facts
  after the project.

### 32. Equational Theories Project (Bolan, Breitner, Carlini, Tao, et al.; arXiv 2512.07087)
- URL: https://arxiv.org/html/2512.07087v2
- How read: full text (HTML), characters 0–100k and 150k onward. The conclusions section (§13)
  was not reached.
- Findings:
  - More than 50 contributors and 22,028,942 implications. Transitivity and duality reduced the
    positive implications needing direct proof to 10,657 (0.13%). Many negative results were
    grouped into "Facts" theorems, each refuting several implications with one finite magma.
  - **CI ensured at most one contributor could claim a task at a time.**
  - The trust anchor is the kernel, plus lean4checker and lean4lean. `native_decide` was
    disallowed and axioms restricted. Lean "cannot offer any guarantees against false statements
    written by its users or artificial intelligence tools."
  - Automated-prover output was reconstructed from certificates, not trusted. Quantifier-scope
    errors in input files caused false proofs of one implication.
  - An oversized file of equations was a problem, and better file organization would have helped.
- Applicability: use structural lemmas (transitivity, duality) so that a minimal set of direct
  proofs is needed, and bundle many similar facts into one theorem. Enforce claims in CI.
  Statements still need review.

### 33. Carleson project (Becker, van Doorn, et al.)
- URLs: https://arxiv.org/abs/2609.31334 (abstract only);
  https://leanprover-community.github.io/archive/stream/442935-Carleson/topic/Project.20Finish.html
- How read: arXiv abstract plus Zulip "Project Finish" thread.
- Findings: `sorry`-free in under 13 months, with 12 major and 14 additional contributors. **Most
  gaps "were introduced when writing the argument in a much more detailed fashion when writing the
  blueprint"**; the 30-page original had no major gaps. Only a handful of lemma statements changed.
- Applicability: detailed intermediate statements (blueprint nodes, Zook's cards) are themselves a
  source of errors. Keep frozen intermediates few and derive them from the library where possible.

### 34. leanblueprint (Massot)
- URL: https://github.com/PatrickMassot/leanblueprint
- How read: README.
- Findings: `\lean{…}` links blueprint nodes to Lean names, `\leanok` marks a statement or proof
  as formalized, and `\uses{…}` separates statement dependencies from proof dependencies.
  `checkdecls` verifies that every linked Lean name exists. The dependency graph colours nodes by
  status (stated, can_state, not_ready, proved, …), and `\mathlibok` marks nodes already upstream.
- Applicability: separating statement dependencies from proof dependencies is the right
  granularity for audit, since only statement dependencies enter the audit surface. `checkdecls`
  is a cheap consistency gate between a plan and the code.

---

## Part 3. Human auditability: trusted base, statement review, documentation

### 35. comparator (Lean FRO), now `lake comparator` / `lake check` in Lean v4.35.0
- URL: https://github.com/leanprover/comparator
- How read: README.
- Findings: a trusted `Challenge.lean` holds the statements with `sorry`, and an untrusted
  `Solution.lean` holds the proofs. Comparator checks that the theorem types are identical, that
  only `permitted_axioms` are used, and that the kernel replays the environment, optionally with
  external kernels. The build runs sandboxed (`landrun`). For holes in *definitions*, an extra
  (possibly human) check is needed because a definition can be filled to game the statement.
  **The repository is deprecated because the functionality is in Lean core v4.35.0.**
- Applicability: z-lean is on v4.35, so the Challenge/Solution split is available natively. The
  audit surface of a client is exactly its Challenge file. FINDINGS notes `lake comparator` needs
  bwrap on Linux.

### 36. lean4checker (now `leanchecker` in the toolchain) and SafeVerify
- URLs: https://github.com/leanprover/lean4checker, https://github.com/GasStationManager/SafeVerify
- How read: README of each.
- Findings: lean4checker replays compiled `.olean` declarations into the kernel to detect
  "environment hacking" by metaprograms. It ships as `leanchecker` from v4.28.0. SafeVerify
  replays the target and submission, matches each target declaration's name, kind and type
  (definition bodies must also match unless the target body is `sorry`), allows only
  `propext`/`Quot.sound`/`Classical.choice`, and rejects `partial` or `unsafe`.
- Applicability: these are the standard gates for agent output. Where the Challenge contains
  real definitions, SafeVerify's definition-body matching is the property needed.

### 37. ArkLib agent and contributor guides (Verified-zkEVM/ArkLib, main as of 2026-12-04)
- URLs: https://github.com/Verified-zkEVM/ArkLib/blob/main/AGENTS.md,
  https://github.com/Verified-zkEVM/ArkLib/blob/main/CONTRIBUTING.md,
  https://github.com/Verified-zkEVM/ArkLib/blob/main/docs/skills/discharge-lemmas.md,
  https://github.com/Verified-zkEVM/ArkLib/tree/main/docs/kb/audits
- How read: full files via `gh api`.
- Findings:
  - **Discharge-lemmas, four stages.** (1) Audit the statement against the paper: quantifier
    order, challenge distribution, escape cases. Label every deviation as a strengthening,
    weakening, repair, generalization or representation choice, and check non-vacuity. (2)
    **Freeze the semantics**: all data-bearing definitions implemented, `sorry` only in proof
    bodies, and `#check`/`#print` of every target saved outside the repository. (3) Discharge
    without changing frozen signatures. Never strengthen an input relation, weaken an output,
    shrink a challenge space, or move a verifier check into a hypothesis. (4) Verify
    independently by diffing `#check`/`#print` against the frozen copy, checking `#print axioms`,
    and having a non-author re-read the statement.
  - **Gap triage**: rate each gap 1–10, prove everything below 6, and place each lemma "next to
    the definitions it is about, not next to the theorem that happens to need it". Extract an
    inline gap as a named lemma only "when the fact is reusable, independently meaningful, or
    large enough to clutter the host proof".
  - **Statement-correctness checklist** (CONTRIBUTING):
    - Compare with the source and record the differences.
    - Give an acceptance test showing the hypotheses are jointly satisfiable.
    - Include a rejected case.
    - Rule out degenerate definitions (an `else True` branch, an empty relation).
    - Justify each hypothesis.
    - Run `trivial`/`simp`/`decide`/`aesop`/`exact?` on each headline theorem. "If a proof does
      not use the main hypotheses or lemmas, the statement is probably too weak."
  - **Readable components**: name the tuple parts in relations (`⟨⟨⟨query, claimedValue⟩,
    oStmtIn⟩, witIn⟩` instead of `sw.1.1.2`).
  - **Guardrails**:
    - Module system everywhere (`module`, `public import`, `@[expose] public section`).
    - Source files of at most 1,500 lines; no raised heartbeats; no linter suppressions.
    - Zero `sorryAx` on main, with no allowlist.
    - No deprecated aliases: renames update every caller in the same PR.
    - Keep plans and handoff notes out of contributions.
    - "Promote recurring agent learnings into docs/wiki/".
  - **Audit pages** (`docs/kb/audits/`) hold per-paper statement matrices that state what each
    page was checked against.
- Applicability: this is the closest existing practice to z-lean's needs, already written for
  agents in the same domain (IOPs). It can be adopted almost verbatim as z-lean's client workflow.

### 38. Lean module system: visibility and `@[expose]` (Lean reference manual)
- URLs: https://lean-lang.org/doc/reference/4.25.0/The-Module-System/Visibility/ (the `latest`
  URL returned 404); https://leanprover-community.github.io/archive/stream/557175-Lean-Together-2026/topic/Sebastian.20Ullrich.20-.20The.20Lean.20module.20system.html
- How read: reference page (v4.25.0) plus the Lean Together 2026 Zulip thread.
- Findings:
  - Each module has a public scope (what importers see) and a private scope, and "no information
    from the private scope can be used in the public scope". A `def` body is private unless
    `@[expose]`. "`theorem` and `opaque` never expose their body", while `abbrev` and `instance`
    always do.
  - A public, non-exposed `def` cannot be unfolded downstream (for example by `rfl`), per Breitner
    on Zulip. Ullrich "heavily encourage[s]" adoption.
- Applicability: the module system can encode the audit surface directly. Expose only the spec
  definitions a reviewer must read; keep implementation definitions and all helper lemmas private.
  Downstream clients then cannot depend on internals, which also stops defeq abuse and keeps the
  client's retrieval space small.

### 39. seL4 (Klein et al., SOSP 2009) and project statistics
- URLs: https://www.cs.jhu.edu/~huang/cs624/spring22/readings/seL4.pdf (paper);
  https://trustworthy.systems/projects/OLD/l4.verified/numbers; https://sel4.systems/Verification/assumptions.html
- How read: full paper text (pdftotext), Table 1 and §4–5, plus the two project pages.
- Findings:
  - **Abstract specification: 4,900 lines of Isabelle, against 200,000 lines of proof** (about
    2.5%). The spec took about 4 person-months, out of about 25 person-years overall. It "is one
    third the size of the C code and works with concepts that are simpler and faster to reason
    about", using sets, lists, trees, functions, records and nondeterminism.
  - "The proof does not guarantee that the specification describes the behaviour the user expects."
  - **44 spec changes were made to ease the proof** and 34 to expose implementation restrictions.
  - Unverified assumptions (about 340 lines of assembly, boot code, hardware) are listed explicitly
    and manually reviewed.
- Applicability: this is the reference ratio for the trusted part of a large verification. Zook's
  1,550-line audit surface over 17k lines is about 9%. A lean IOP spec (protocol as data plus
  security definitions) should aim for a few percent, written with simple mathematical objects. A
  written assumptions list belongs in the audit package.

### 40. Lean FRO Year 4 Part 1 roadmap (Sep 2026 – Feb 2027)
- URL: https://lean-lang.org/fro/roadmap/y4-1
- How read: roadmap page.
- Findings:
  - Comparator ships in the Lean distribution, and `lake check --paranoid` rechecks with every
    kernel shipped with Lean. Building is separated from checking.
  - lean-beam "is how AI agents interact with Lean". `grind =>` and `sym =>` interactive modes and
    their documentation "must work as well for agents as they do for humans". Automation should
    fail fast and explain why.
  - Tau Ceti: mathematicians pick targets, agents write proofs, and AI reviewers gate PRs against
    open rubrics. Hex: the FRO writes specs and agents implement code and proofs. Palomar: a
    registry of verified statements, dependencies and review comments.
- Applicability: the platform direction is spec-owned-by-humans, proofs-by-agents, with
  comparator/check gates. z-lean should build on `grind` and the shipped checkers rather than
  bespoke tooling.

### 41. "Growing Mathlib: maintenance of a large scale mathematical library" (Baanen, Ballard, Commelin, Chen, Rothgang, Testa; arXiv 2508.21593)
- URL: https://arxiv.org/abs/2508.21593
- How read: abstract only.
- Findings: Mathlib manages growth through a deprecation system, linters for common pitfalls,
  redesign to reduce compile time, technical-debt management, and custom review and triage tooling.
- Applicability: linters (not reviewer attention) are Mathlib's scaling mechanism. z-lean should
  encode its conventions as linters and CI gates.

### 42. "The Network Structure of Mathlib" (Li, Peng, Severini, Shafto; arXiv 2604.24797)
- URL: https://arxiv.org/abs/2604.24797
- How read: abstract only.
- Findings: 308,129 declarations, 8.4M edges and 7,563 modules. 50.9% of dependencies cross
  namespaces, and **developers use a median of 1.6% of the imported scope.**
- Applicability: imports massively overshoot what is used, and an agent's naive context is
  similarly bloated. Narrow, purpose-built import surfaces for client tasks are justified.

---

## Part 4. Anti-patterns and mitigation tooling

### 43. Unused-declaration detection (Lean Zulip "how to get unused declarations?")
- URL: https://leanprover-community.github.io/archive/stream/113488-general/topic/how.20to.20get.20unused.20declarations.3F.html
- How read: Zulip archive thread.
- Findings: Mathlib has `#show_unused` (Testa), core has `Lean.Name.transitivelyUsedConstants`
  (Morrison), and flt-regular has an `unseen.lean` script ("not super fast" but it works,
  Brasca). There is no standard project-level linter.
- Applicability: a reachability gate from the public theorems is easy to build on
  `transitivelyUsedConstants`. FINDINGS W15 already measured 4,363 dead lines this way, and a CI
  check would prevent the regrowth.

### 44. tryAtEachStep (Renshaw)
- URL: https://github.com/dwrensha/tryAtEachStep
- How read: README.
- Findings: runs a tactic (for example `exact?`) at every proof step of a file or directory, in
  parallel, and reports where it closes the goal. It produced Mathlib PRs, and on Gauss's PNT it
  found a duplicate lemma and one that follows trivially from Mathlib (entry 28).
- Applicability: run it with `exact?` and `grind` across a client before review. Hits are either
  removable glue or library duplicates.

### 45. lean-lsp-mcp (Project Numina)
- URL: https://github.com/project-numina/lean-lsp-mcp
- How read: README.
- Findings: an MCP server exposing goals, diagnostics, hover, completions, `lean_multi_attempt`,
  `lean_local_search` (ripgrep over the project), LeanSearch, Loogle, Lean Finder, state search and
  Hammer premises (external tools limited to 3 requests per 30 s). Its advice: "use local search to
  confirm declarations exist", which helps prevent hallucinated APIs.
- Applicability: this is the direct mitigation for VeriSoftBench's 49% unknown-identifier
  failures. z-lean's docs should require local search before stating any new lemma.

### 46. LeanSearch (Gao, Ju, Jiang, Qin, Dong; arXiv 2403.13310, EMNLP 2024 Findings) and Loogle (Breitner)
- URLs: https://arxiv.org/abs/2403.13310, https://github.com/nomeata/loogle
- How read: abstract only for LeanSearch; README for Loogle.
- Findings: LeanSearch is natural-language semantic search over Mathlib4, motivated by the fact
  that searching otherwise requires knowing naming conventions or docstrings. Loogle does
  type-pattern search (`(List.replicate (_ + _) _ = _)`) and **can index any local Lake project
  with the same toolchain** (`lake env …/loogle --module MyModule`), with the index cached next to
  the `.olean`.
- Applicability: run Loogle locally on z-lean so agents can find library lemmas by shape. Good
  docstrings make the library searchable in natural language.

### 47. lean4-skills (Freer), Claude Code plugin
- URL: https://cdn.jsdelivr.net/gh/cameronfreer/lean4-skills@main/README.md (README of github.com/cameronfreer/lean4-skills)
- How read: README.
- Findings: a Plan, Work, Checkpoint, Review, Replan loop. Every `sorry` starts with a Mathlib
  search. `checkpoint` runs builds plus an axiom check. **`prove`/`autoprove` keep declaration
  headers immutable**, and only `formalize` may change statements. Separate `review`, `refactor`
  and `golf` workflows exist. The sphere-packing project merged 16 of 36 PRs made with it (entry 29).
- Applicability: the separation between statement-writing mode and proving mode should be enforced
  by tooling, not by agent discipline.

---

## Cross-cutting quantitative summary

| Finding | Number | Source |
|---|---|---|
| Curated dependency closure beats the whole repository | +1.8 to +8.0 points for every model | 1 |
| Success vs nesting depth (curated) | 38.0% (1–3) → 21.1% (7+) | 1 |
| Helper-chain depth vs pass rate | 83.9% (0) → 50.6% (≥4) | 2 |
| Failures due to invented names | 49% | 1 |
| Curated vs aggregated library | 85.0% (5,940 decls) vs 65.0% (17,145 decls) | 3 |
| Generalization step | 85.0% vs 71.0% without | 3 |
| Helpers' share of proof lines in full solves | median about 72–74% | 2 |
| Retrieved premises can hurt | 44.19% → 16.28% (PFRcross, file-tuned) | 6 |
| Compiler-feedback loop vs single shot | 15.4% → 27.1%; agentic 30.3% | 7 |
| Localized repair cuts samples | 25,600 → a few hundred | 15 |
| Misformalizations fixed in a reviewed corpus | 291, of which 1 was a real math error | 25 |
| Tests and API statements share of a statement corpus | 23.8% | 25 |
| Spec to proof size (seL4) | 4,900 / 200,000 lines (about 2.5%) | 39 |
| Agent output before and after refactor | 500k → 200k lines | 29 |
| Agent swarm FLT | 13M lines; 30,300 theorems, 29,500 used | 26 |
| Imported scope actually used (Mathlib) | median 1.6% | 42 |
| Compile-gated rewrite rules vs reference | 33.33 → 86.31 points | 11 |

---

## Ranked design rules for z-lean and its client workflow

Ranked by expected effect on "easy for an agent to write, quick for a human to audit", weighted
by strength of evidence.

1. **Make the audit surface a single, small, frozen Challenge file, and keep proofs physically
   separate.** A client's public theorems plus the definitions they mention live in one statement
   module, checked against the proof modules by `lake comparator`. Only that file is reviewed. Aim
   for a few percent of client size (seL4 about 2.5%; Zook today about 9%). Evidence: 26, 27
   (immutable statements, separate files, failure without them), 35, 39, 37 stage 2.

2. **Humans and the library own definitions and API; agents own proof bodies, enforced by
   tooling.** Agent sessions may not edit headers or data-bearing definitions. Statement changes go
   through a separate, reviewed "formalize" mode. Evidence: 30 (Buzzard), 28 (Gauss: about 30
   trivial definitions, no structures), 29 ("not canonizing"), 47 (immutable headers), 37
   (frozen semantics), 40 (Hex and Tau Ceti).

3. **Gate every merge mechanically: comparator statement match, an axiom allowlist, `leanchecker`
   or `lake check`, zero `sorryAx`, and no raised heartbeats.** Compilation alone is never
   acceptance. Evidence: 35, 36, 40, 32, 29 (checks on Gauss output), 12, 13, 37 guardrails.

4. **Ship statement-correctness tests with every security definition and headline theorem.**
   Include non-vacuity witnesses, a known-bad protocol that must fail the definition, a rejected
   case, and a prover probe (`exact?`/`grind`/`aesop`): a short proof means a weak statement. Keep
   a per-paper audit page that records each deviation. Evidence: 25 (291 misformalizations, 23.8%
   tests), 37 checklist and audit pages, 2 (spec defects found by machine), 28 (provable but wrong
   statements).

5. **Keep client proofs shallow: the library supplies characterizing lemmas, so a client
   obligation sits at most 2–3 helper hops from library facts.** Depth, not count, predicts agent
   failure. Evidence: 1 (depth correlation r ≈ −0.34, 38% → 21%), 2 (83.9% → 50.6%), 33 (detailed
   intermediate statements introduce errors).

6. **Grow z-lean by curation, not accumulation.** Admit a lemma only after it recurs in at least 3
   places (or 2 clients), generalize it, and place it next to the definitions it is about. Do not
   import agent helpers wholesale. Evidence: 3 (curated 85% vs aggregated 65%; generalization +14
   points; minimum frequency 3), 4 and 5 (agent libraries are single-use), 37 (placement rule), 31
   (upstream after completion).

7. **Library-first retrieval as a hard workflow step.** Every public declaration has a docstring
   that states the mathematics. Provide local Loogle and local search over z-lean and the client,
   and require a search before any new lemma is stated. Give agents the dependency closure with
   bodies elided, not the whole repository. Evidence: 1 (49% invented names; curated > full), 45,
   46, 26 (natural-language descriptions for reuse), 7 (search helps but needs a budget), 6 and 42
   (excess context hurts).

8. **Generate the obligation skeleton from the library instead of hand-writing cards.** The
   library emits a `have … := by sorry` or sorried-lemma DAG with stable names, status and one
   owner per node, and agents work from the frontier recorded in a file, not from memory.
   Evidence: 26 and 27 (DAG fixed lost state and duplication), 14 (statement drift, CI-gated
   rounds), 16 (`have`/`sorry` sketches), 31 and 32 (claims and one owner per task), 34 (status
   graph, `checkdecls`).

9. **Make automation the default closer so glue lemmas never get names.** Build `simp` and `grind`
   attribute sets into z-lean's API. Inline any step that `grind`/`simp`/`omega` closes. Extract a
   lemma only if it is reusable, independently meaningful, or large. Evidence: 7 (`grind`/`aesop`
   best tactics, 8.4% closed by tactics alone), 10 (74% of steps automated), 40 (FRO investing in
   `grind` for agents), 37 (extraction rule), 31 ("obvious" steps dominate effort). Zook: 771
   theorems of ≤5 lines, zero `grind`.

10. **Run a dead-code and duplicate gate in CI.** Fail on declarations unreachable from the
    Challenge theorems (via `transitivelyUsedConstants`). Run `tryAtEachStep` with `exact?` and
    `grind` to flag lemmas that duplicate library facts. Evidence: 43, 44, 28 (duplicates in
    Gauss), 26 (30,300 theorems vs 29,500 used even at swarm scale), W15 (4,363 dead lines in Zook).

11. **Use localized, compiler-in-the-loop repair, and keep each obligation small enough to repair
    alone.** One library-generated obligation per round kind and property, so failures localize.
    Before human review, run a compile-gated compression and refactor pass under the statement
    freeze. Evidence: 15 (25,600 → hundreds of samples), 7 (15.4% → 27–30%), 18, 11 (rules +0.93,
    33.33 → 86.31), 24, 29 (500k → 200k, still not readable). The last point means compression is
    no substitute for rules 5, 6 and 9.

12. **Write for the auditor.** Name tuple components in relations, and give module docstrings with
    references. Use the module system so that only spec definitions are `@[expose]`d and helper
    lemmas stay private. Keep files under 1,500 lines and keep plans or cards out of the
    maintained tree. Evidence: 37 (readable components, file cap, no planning notes), 38 (theorem
    bodies never exposed; non-exposed definitions opaque downstream), 25 (metadata linters), 41
    (linters as the scaling mechanism), 27 (auditor read-back helps but is not proof of faithfulness).
