# Literature survey: proof transport, refinement and migration techniques for Zook (Lean 4.35)

Written 2026-12-04 for the Zook / z-lean brainstorm. Zook's toolchain is `leanprover/lean4:v4.35.0`, and Mathlib is pinned at
`56a00585` (2026-10-13), read locally under `.lake/packages/mathlib`.

## How this was read

Every source was fetched on 2026-12-04. The "How read" field says what was fetched:

- **abstract only**: the arXiv, ePrint or publisher abstract page.
- **full text**: the PDF was converted with `pdftotext` and the cited passages were read.
- **docs**: an official Lean reference or API page, or a Mathlib doc page.
- **local source**: the file in the pinned Mathlib checkout.
- **README**: a GitHub project page.
- **thread**: the Zulip archive.

No ePrint PDFs were fetched. Two items, the Huffman–Kunčar PDF and the ACM page of Tabareau et al., returned 403. For those the Springer or arXiv
abstract page was used instead, as noted in each entry. Lean reference pages were read on the `/doc/reference/4.35.0/` copies where they exist.

Some sources are also covered in sibling files: PUMPKIN Pi, Fiat Cryptography, the Translate framework, the module system and Interaction Trees in
`proof_engineering.md`, and the Rust-to-Lean pipeline in `lean_frameworks.md`. This file reads them for *transport and refinement*, not for
proof automation.

Zook facts used to judge applicability:

- `planning/reusable-lean/tools/SpecFingerprint.lean` hashes the type and value of every project-owned constant reachable from the three capstone
  statements.
- W01 in `brainstorm/FINDINGS_WORKING.md` estimates about 940 lines of congruence and prefix-agreement lemmas, and a one-time refinement
  theorem (TView chain = causal chain) costing about 150–250 lines.
- `Zook/Char2/CommittedVerifier.lean` already proves `checked_of_verify` and `binding_break_of_verify`.

Applicability scale:

- **high**: directly usable for one of the three goals: (a) the migration to generated executions, (b) the ideal→committed refinement, (c) the
  Rust↔Lean link.
- **medium**: useful with adaptation.
- **low**: background only.

---

## A. Transport along equivalences

### 1. Mathlib `Mathlib.Algebra.Group.TransferInstance` (`Equiv.mul`, `Equiv.monoid`, …)
- **URL:** https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Group/TransferInstance.html
- **How read:** docs.
- **Techniques:**
  - For `e : α ≃ β`, the operations are transported as `abbrev`s: `Equiv.mul : Mul α := ⟨fun x y => e.invFun (e.toFun x * e.toFun y)⟩`. The
    docstring says `invFun` is used directly "so unification has to unfold less".
  - Each operation has an equation lemma of the form `Equiv.mul_def (x y) : x * y = e.symm (e x * e y)`.
  - Structures are built with `Function.Injective.monoid ⇑e one mul pow`, which needs only the per-operation equations, not the axioms.
  - `Equiv.mulEquiv : α ≃* β` comes with `@[simp]` apply and symm-apply lemmas.
  - The module docstring says new transfer definitions should be `abbrev`.
- **Applicability: medium (a).** This is the template for a generated representation (a typed stage state) that carries structure transported
  from a reference representation. The pattern is to define each generated accessor as `e.symm ∘ refAccessor ∘ e`, prove one `_def` lemma per
  accessor, and get every derived law from injectivity. It does not help when the two executions are not related by a bijection, for example
  when the generated state carries extra typing information.

### 2. Mathlib `Mathlib.Logic.Equiv.Defs`: quantifier congruence along an `Equiv`
- **URL:** https://leanprover-community.github.io/mathlib4_docs/Mathlib/Logic/Equiv/Defs.html (docs). Exact statements were read in local
  source, `Mathlib/Logic/Equiv/Defs.lean:744–775`.
- **How read:** docs and local source.
- **Techniques:**
  - `Equiv.forall_congr (h : ∀ a, p a ↔ q (e a)) : (∀ a, p a) ↔ ∀ b, q b`
  - `Equiv.forall_congr'`, `Equiv.exists_congr`, `exists_congr'`, `existsUnique_congr_right/left`, `exists_subtype_congr`
  - `symm_apply_apply`, `apply_symm_apply`, `Equiv.ext`, `Equiv.cast (h : α = β) : α ≃ β`, `refl`, `trans`
- **Applicability: high (a).** Suppose a frozen statement quantifies over reference transcripts or views and the generated execution
  quantifies over typed stage inputs. Then a single `Equiv` between the input spaces, plus a pointwise `↔`, transports the statement with
  `Equiv.forall_congr`. This is the cheapest proof shape for "the theorem holds for all inputs of the new model".

### 3. Mathlib Translate framework (`to_additive`, `to_dual`) and unfold boundaries
- **URLs:** https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Translate/Core.html (docs). Local source:
  `Mathlib/Tactic/Translate/{UnfoldBoundary,TagUnfoldBoundary}.lean`.
- **How read:** docs and local source.
- **Techniques:**
  - One attribute generates a translated declaration from a name dictionary, with the options `reorder`, `relevant_arg`, `dont_translate` and
    `existing`/`self`.
  - **Unfold boundaries.** These are new and relevant here. The docstring of `UnfoldBoundary.lean` says it inserts casts into proof terms "to
    make them well typed in a setting where certain constants aren't allowed to be unfolded". There are equality casts for propositions and
    terms, and explicit casting functions for types such as `DecidableLE`.
  - `updateAndAddDecl` first translates without boundaries and inserts them only if that fails.
- **Applicability: medium (a).** `to_additive` shows that a *family* of lemmas can be generated mechanically from a source family by a
  syntactic translation, with a linter to catch drift. It suits a Zook "reference lemma → generated lemma" family only if the two sides differ by a
  renaming. The unfold-boundary machinery is the Mathlib precedent for translating a proof while forbidding the unfolding of selected
  constants, such as the frozen definitions.

### 4. Zulip: "transport tactic" (Lean 4 status of a transfer/transport tactic)
- **URL:** https://leanprover-community.github.io/archive/stream/239415-metaprogramming-/-tactics/topic/transport.20tactic.html
- **How read:** thread.
- **Facts:**
  - Mathlib 3's `transport` and `equiv_rw` were never ported. Johan Commelin said they were "rarely used" (30 Sep 2025).
  - On 1 Oct 2025 Vincent Kuhlmann said he is writing a Lean implementation as an MSc thesis proof of concept, inspired by Trocq. The thread links
    the published Trocq paper, DOI 10.1145/3737283.
  - Jovan Gerbscheid noted that the hard part is generating the needed `@[gcongr]`-style congruence lemmas on the fly.
  - No merged code is mentioned.
- **Applicability: medium (a), as a negative result.** No Lean 4 transfer tactic exists to rely on. Zook must hand-write its correspondence
  lemmas, or tag them for `simp`, `grind` or `gcongr`.

### 5. Cohen, Crance, Mahboubi: "Trocq: Proof Transfer for Free, With or Without Univalence"
- **Citation:** arXiv 2310.14022 (v2, Feb 2024). The Zulip thread (source 4) links a published version at DOI 10.1145/3737283.
- **URL:** https://arxiv.org/abs/2310.14022
- **How read:** abstract only.
- **Techniques:**
  - A parametricity translation generalizing univalent parametricity, built on "a novel formulation of type equivalence".
  - It uses univalence only where needed and supports relations weaker than equivalences.
  - Implemented as a Coq-Elpi plugin.
- **Applicability: medium (a).** Its key idea suits Zook: ask only for the part of an equivalence that a given transfer needs. The reference
  and generated executions are related by a functional relation, not a bijection, because generated states are richer. So the transfer should
  require only "R is functional and total on the image", not a full `Equiv`. No Lean port exists (see source 4).

### 6. Tabareau, Tanter, Sozeau: "The Marriage of Univalence and Parametricity"
- **Citation:** JACM (camera-ready, v3, Oct 2020); arXiv 1909.05027. The ACM page returned 403.
- **URL:** https://arxiv.org/abs/1909.05027
- **How read:** abstract only.
- **Techniques:**
  - "Univalent parametricity" is heterogeneous parametricity strengthened with univalence. A lightweight Coq framework transfers definitions
    and theorems to an equivalent type.
  - **"Transport à la carte"**: basic transport is supplemented with user-proved equivalences between *functions*, so the transported terms use
    the efficient implementation, not `e ∘ f ∘ e⁻¹`.
- **Applicability: medium (a, c).** "Transport à la carte" is the right mental model for Zook: register `refStep ≈ genStep` once, then let
  transport use the registered function equivalence. Lean has no univalence, so in practice this becomes a simp set of `_corres` lemmas.

### 7. Cohen, Dénès, Mörtberg: "Refinements for Free!" (CoqEAL)
- **Citation:** CPP 2013, LNCS 8307, DOI 10.1007/978-3-319-03545-1_10.
- **URL:** https://www.springerprofessional.de/en/refinements-for-free/2065340
- **How read:** abstract only.
- **Techniques:**
  - Correctness is proved on proof-oriented types and transported automatically to computation-oriented representations, such as rationals,
    polynomials and matrices over refinable structures.
  - It is built inside Coq, with no external tool.
- **Applicability: high (c).** This is the architecture for connecting Rust-shaped data (arrays, packed limbs) to Mathlib-shaped data
  (polynomials, `Fin n → F`). There is one refinement relation per data type, generic algorithms are parametric in the operations, and
  refinements compose (for example dense → sparse).

### 7b. Dénès, Mörtberg, Siles: "A refinement-based approach to computational algebra in Coq" (CoqEAL predecessor)
- **Citation:** ITP 2012.
- **URL:** https://staff.math.su.se/anders.mortberg/papers/coqeal.pdf
- **How read:** full text. This is the PDF served at the CoqEAL URL; it is the ITP 2012 paper, not the CPP 2013 one.
- **Techniques:**
  - Specifications go on rich SSReflect types, and implementations on efficient types. A translation function `trans` maps SSReflect
    structures to "computable" structures, for example a computable Z-module parametrized by a Z-module, and the only obligation is that `trans`
    is a morphism.
  - Applications: rank, Winograd and Karatsuba multiplication, and multivariate gcd.
- **Applicability: medium (c).** This is the pre-parametricity version: each operation's refinement is proved by hand against a morphism. That
  is closer to what Zook can do in Lean today than the automated version is.

### 8. Huffman, Kunčar: "Lifting and Transfer: A Modular Design for Quotients in Isabelle/HOL" and Isabelle's `HOL.Transfer`
- **Citation:** CPP 2013, LNCS 8307, DOI 10.1007/978-3-319-03545-1_9.
- **URLs:** https://www.springerprofessional.de/lifting-and-transfer-a-modular-design-for-quotients-in-isabelle-/2065430 (abstract) and
  https://isabelle.in.tum.de/library/HOL/HOL/Transfer.html (theory). The author's PDF returned 403.
- **How read:** abstract only, plus the theory page.
- **Techniques:**
  - Two packages: **Transfer** proves theorems and **Lifting** defines constants. Lifting replaces the older Quotient package because it is
    simpler and works in more situations.
  - A transfer relation `R` comes with **transfer rules**: `(R ===> R ===> (=)) opA opB`, where `===>` is `rel_fun`.
  - Side conditions on `R`:
    - `bi_unique R`: (∀x y z. R x y → R x z → y = z) ∧ (∀x y z. R x z → R y z → x = y)
    - `right_total R`: ∀y. ∃x. R x y
    - `bi_total R`
  - These license transporting `=`, `∀` and `∃`. `eq_transfer` assumes `bi_unique A`, and `All_transfer`/`Ex_transfer` assume `bi_total A`.
  - `[[transfer_rule]]` registers rules, and the `transfer` method rewrites a goal by composing rules structurally. `transfer_prover`
    discharges new rules.
- **Applicability: high (a, b).** This is the most directly portable design. In Lean:
  - Define `R : RefState → GenState → Prop`.
  - State per-operation rules `∀ s t, R s t → R (refStep s m) (genStep t m)` and `R s t → refObs s = genObs t`.
  - Tag them (`@[simp]`, `@[grind]`, or a custom attribute), and derive the agreement of any public observation by structural composition.
  - The `bi_unique`/`bi_total` conditions say exactly when a frozen `∀`-statement transports. For example, `bi_total` holds if every
    reference input has a generated input.

### 9. Lammich: Automatic Data Refinement (Autoref) and the Monadic Refinement Framework (Isabelle AFP)
- **Citation:** P. Lammich, "Automatic Data Refinement", ITP 2013, LNCS 7998, DOI 10.1007/978-3-642-39634-2_9. AFP entries
  `Automatic_Refinement` and `Refine_Monadic`.
- **URLs:** https://www.isa-afp.org/entries/Automatic_Refinement.html and https://www.isa-afp.org/entries/Refine_Monadic.html
- **How read:** AFP abstract pages.
- **Techniques:**
  - Autoref refines algorithms over abstract maps and sets to concrete data structures (red-black trees) and **produces a refinement
    theorem**. It is "based on ideas borrowed from relational parametricity due to Reynolds and Wadler".
  - Refine_Monadic is "a nondeterminism-monad with assertions" (a set of results, or an assertion failure), with fixed-point recursion,
    while/foreach combinators and VCG automation.
- **Applicability: high (b).** The nondeterminism-with-failure monad is the right shape for ideal → committed:
  - The committed verifier refines the ideal verifier *unless* an assertion fails, and here the failure is a binding break.
  - Refinement composes through `bind`, so per-oracle opening refinements compose into a whole-verifier refinement.
  - Zook's `binding_break_of_verify` is a hand-rolled instance of this.

### 10. Ringer, Yazdani, Leo, Grossman: PUMPKIN PATCH ("Adapting Proof Automation to Adapt Proofs", CPP 2018)
- **URL:** https://github.com/uwplse/PUMPKIN-PATCH
- **How read:** README. The paper's metadata (DOI 10.1145/3167094) comes from search results; the paper itself was not read.
- **Techniques:**
  - Example-based repair: `Patch Proof old new as patch` diffs two proofs and produces a lemma mapping the new statement back to the old one,
    which is then applied in other broken proofs.
  - `Optimize Proof Term`, and `Preprocess`, which turns fixpoints into eliminators.
- **Applicability: low (a).** It is Coq-only and a research prototype. The transferable idea: when one definition in a frozen statement
  changes, derive a single *patch lemma* `new_stmt → old_stmt`, or `↔`, and rewrite all clients with it. Do not edit each proof.

### 11. Ringer, Porter, Yazdani, Leo, Grossman: "Proof Repair across Type Equivalences" (PUMPKIN Pi)
- **Citation:** PLDI 2021, DOI 10.1145/3453483.3454033; arXiv 2010.00774.
- **URL:** https://arxiv.org/abs/2010.00774
- **How read:** abstract only.
- **Techniques:**
  - A *configurable* proof-term transformation transports proofs across an equivalence, removes references to the old type and adds no
    axioms. A decompiler turns the repaired terms back into tactic scripts.
  - Eight case studies, including unary-to-binary numbers.
- **Applicability: medium (a).** In Lean the configuration step corresponds to proving the `Equiv` and a `_corres` lemma per constructor and
  eliminator. Its success criterion (the repaired proof no longer mentions the old type) suits Zook: after migration, delete the reference
  model except where frozen statements need it.

### 12. Viola, Fan, Ringer: "Proof Repair across Quotient Type Equivalences"
- **Citation:** arXiv 2310.06959. The code release is tagged "oopsla2025".
- **URL:** https://arxiv.org/abs/2310.06959
- **How read:** abstract only.
- **Techniques:**
  - Extends PUMPKIN Pi to equivalences between *quotient* types, using Rocq setoids as a substitute for quotients.
  - Automates some of the resulting obligations.
  - Includes manual repair in Cubical Agda.
- **Applicability: medium (a).** The reference and generated views are probably equivalent only *modulo* a relation: two views that agree on
  all read positions. This paper is the precedent for transport up to an equivalence relation. In Lean, take `Quotient` by the agreement
  setoid, or use transfer rules with a non-`bi_unique` R, keeping only the observations that respect it.

---

## B. Refinement calculi and simulation proofs

### 13. Klein, Andronick, Elphinstone, Murray, Sewell, Kolanski, Heiser: "Comprehensive Formal Verification of an OS Microkernel" (seL4)
- **Citation:** ACM TOCS 32(1), Article 2, Feb 2014, DOI 10.1145/2560537.
- **URL:** https://sel4.systems/Research/pdfs/comprehensive-formal-verification-os-microkernel.pdf
- **How read:** full text, §4.2–4.4 and §7.2.
- **Techniques:**
  - **Data refinement.** All three levels (abstract, executable, C) are instantiated into one state-machine framework, and "the well-known
    reduction of refinement to forward simulation" is proved once. For each concrete transition there is a corresponding abstract one, with "the
    same overall relation R".
  - **Correspondence (`corres`).** A specialisation of forward simulation to program fragments: "simulation and nonfailure of two snippets
    of program syntax, assuming some preconditions". It is built incrementally because function bodies have the same structure at both levels.
  - **Invariants proved separately on one level.** "We have aimed to move effort from the correspondence proofs to the invariant proofs, which,
    with code from only one specification level present, are technically more straightforward."
  - **The fastpath pattern.** For the optimized IPC path there is no abstract spec. Instead the authors prove the C fastpath implements an
    executable spec, then prove that spec *equivalent to the existing normal path*: "the natural correctness criterion for an optimisation".
  - **Costs.**
    - Total proof effort was about 20 person-years: 9 for frameworks and tools, and 11 for the seL4-specific proof (about 8 for the first
      refinement including invariants, and 3 for the second).
    - "The overall proof effort was clearly dominated by invariant proofs, with the actual refinement statements … accounting for at most 20%."
    - Integrity, proved over the abstract spec, took 7.4 person-months: "Any additional property that is preserved by refinement can be
      established more rapidly … over the abstract specification."
    - Confidentiality over the abstract spec took 40.7 person-months, of which about 18.5 went to making the abstract spec deterministic and
      repairing the refinement proofs. The authors estimate that proving it directly on C would have needed "at least the 20 py of the original
      functional correctness proof"
- **Applicability: high (a, b).**
  - (a) The fastpath pattern is the migration plan. Keep the reference execution as the frozen spec, prove the generated execution
    equivalent to it, and transport.
  - (b) Put every invariant (well-formed openings, row bounds) on the ideal side. Keep the committed↔ideal correspondence thin, plus
    one nonfailure obligation.

### 14. Leroy: "A formally verified compiler back-end" (CompCert)
- **Citation:** Journal of Automated Reasoning 43(4), 2009.
- **URL:** https://xavierleroy.org/publi/compcert-backend.pdf
- **How read:** full text, §2 and §3.7.
- **Techniques:**
  - **Forward simulation suffices for deterministic targets.** "Forward simulations are easier to prove than backward simulations (by
    structural induction on an execution of S) … However, this cannot happen if C is deterministic". Forward implies backward when the target
    is deterministic.
  - **Simulation diagrams** (Definitions 10–12, Theorems 3–4):
    - Lock-step: `S1 ∼ S2 ∧ S1 →t S1' ⇒ ∃S2', S2 →t S2' ∧ S1' ∼ S2'`.
    - The proof obligations are initial states related, final states preserved, and the step diagram. The theorem follows by "a trivial
      induction" (terminating runs) and "a trivial coinduction" (divergence).
    - "Star" simulation (`→+`, or `→*` with a well-founded measure `|S1'| < |S1|`) handles stuttering steps that one side skips.
- **Applicability: high (a).**
  - Both the reference and the generated executions are deterministic total functions over finitely many rounds. Lock-step forward
    simulation is therefore the whole proof: `R init init`, one step lemma per stage kind, and `R s t → obs s = obs t`. List induction over
    the message sequence then gives agreement on all inputs.
  - If the generated program merges or splits rounds (for example, one stage that emits several cells), use the star diagram with a measure
    such as the remaining cells.
  - Coinduction is not needed, because Zook runs are finite.

### 15. Frumin, Krebbers, Birkedal: "ReLoC Reloaded" (Iris refinement logic)
- **Citation:** LMCS 17(3), 2021; arXiv 2006.13635. It extends ReLoC (LICS 2018).
- **URL:** https://arxiv.org/abs/2006.13635
- **How read:** abstract only.
- **Techniques:**
  - A refinement judgment `e ≾ e' : τ` handled with *type-directed structural rules* and *symbolic-execution rules*, instead of unfolding the
    model.
  - Coq tactics for interactive proofs, and logically atomic relational specifications.
- **Applicability: low.** It targets concurrent, higher-order state. The transferable idea is to work with relational proof rules for the
  judgment instead of unfolding its definition. That is the same advice as "use `_corres` lemmas, not `unfold`".

### 16. Xia, Zakowski, He, Hur, Malecha, Pierce, Zdancewic: "Interaction Trees"
- **Citation:** POPL 2020, DOI 10.1145/3371119; arXiv 1906.00046.
- **URL:** https://arxiv.org/abs/1906.00046
- **How read:** abstract only.
- **Techniques:**
  - A coinductive free monad of uninterpreted events and continuations. Interpreters are built from event handlers.
  - "a rich equational theory of equivalence up to weak bisimulation"
  - A compiler correctness proof via ITree denotational semantics.
- **Applicability: medium (a).** The *structure* matches Zook's plan: a single program over events (`send`, `challenge`, `query`), interpreted
  into prover, verifier and simulator by different handlers. Interpreting the same program twice makes "prover and verifier agree on the
  transcript" a theorem about handlers, not about two programs. Zook's rounds are finite, so an inductive free monad suffices. Lean has no ITree
  library; PolyFun and VCVio are the closest analogues (see `lean_frameworks.md` §26).

### 17. Zakowski, He, Hur, Zdancewic: "An Equational Theory for Weak Bisimulation via Generalized Parameterized Coinduction"
- **Citation:** CPP 2020; arXiv 2001.02659.
- **URL:** https://arxiv.org/abs/2001.02659
- **How read:** abstract only.
- **Techniques:**
  - An equational theory up to weak bisimulation that is *compositional* (general-purpose lemmas) and *incremental* (bisimulations built
    interactively).
  - Its soundness is proved with generalized parameterized coinduction, released as a Coq library.
- **Applicability: low.** It is relevant only if Zook ever models unbounded interaction. Its lesson for finite runs: state the equivalence as
  an equational theory (bind, iteration and handler laws) so clients rewrite instead of re-proving simulations.

### 18. Hur, Neis, Dreyer, Vafeiadis: Paco ("The Power of Parameterization in Coinductive Proof", POPL 2013)
- **URL:** https://plv.mpi-sws.org/paco/
- **How read:** project page.
- **Techniques:**
  - A parameterized greatest fixed point that accumulates knowledge during a proof.
  - The tactic `pcofix` replaces Coq's `cofix` and avoids syntactic guardedness checks.
- **Applicability: low.** It applies only to coinductive equivalences. The Lean 4.35 counterpart is the `coinductive` command with its
  `coinduct`/`strong_coinduct` principles (source 39).

### 19. Pous: "Coinduction All the Way Up"
- **Citation:** LICS 2016.
- **URL:** https://perso.ens-lyon.fr/damien.pous/cawu/
- **How read:** web appendix with abstract. The HAL page was bot-blocked.
- **Techniques:**
  - The *companion* of a monotone function gives a single account of up-to techniques. It subsumes Hur et al.'s parameterized coinduction and
    supports "second-order reasoning about enhancements".
  - The Coq library is small: 721 lines of specifications and 622 lines of proofs.
- **Applicability: low.** This is background for "bisimulation up to", where you prove the step lemma relative to R closed under already-known
  equalities. For finite Zook runs, the inductive analogue is to state the step lemma as `R s t → R' (step s) (step t)`, where R' is R closed under
  the existing `_eq` simp set. Do not strengthen R by hand.

### 20. Protzenko et al.: "Verified Low-Level Programming Embedded in F*" (Low*)
- **Citation:** ICFP 2017, DOI 10.1145/3110261; arXiv 1703.00053.
- **URL:** https://arxiv.org/abs/1703.00053
- **How read:** abstract only.
- **Techniques:**
  - A shallow embedding of a C subset in F*, with a CompCert-like memory model.
  - Specs and proofs are *erased at extraction*, and the C translation is proved semantics- and side-channel-preserving.
  - About 28k lines of crypto code, spec and proof.
- **Applicability: medium (c).** The model is to write the implementation in a restricted subset of the proof language, so implementation
  and spec share one semantics. For Zook the Lean analogue is a restricted executable fragment that mirrors the Rust prover. That is the
  role Aeneas's extracted Lean now plays (sources 28–31).

### 21. Fiat Cryptography (Erbsen, Philipoom, Gross, Sloan, Chlipala; S&P 2019) and its repository
- **URL:** https://github.com/mit-plv/fiat-crypto
- **How read:** README.
- **Techniques:**
  - High-level arithmetic is written in Coq, then put through a *reflective* pipeline. Expressions are reified into a PHOAS AST, then
    partially evaluated (`RewriteNBE`), bounds-analysed and stringified to C, Rust, Go and others.
  - Each verified rewriter has `Wf` and `Interp` proofs, and `PushButtonSynthesis` proves the result meets `COperationSpecifications.v`.
  - Only the Bedrock2 backend has a proof that the emitted AST matches its semantics.
- **Applicability: low–medium (c).** This is "generate the code from the spec", the opposite direction to Aeneas. It is useful if Zook ever wants
  verified kernels, such as binary-field multiplication, *generated* into Rust instead of verified after the fact.

### 22. Gross, Erbsen, Philipoom, Agrawal, Chlipala: "Accelerating Verified-Compiler Development with a Verified Rewriting Engine"
- **Citation:** ITP 2022; arXiv 2205.00862.
- **URL:** https://arxiv.org/abs/2205.00862
- **How read:** abstract only.
- **Techniques:**
  - A compiler is treated as a set of separately proved algebraic rewrite rules applied by a generic verified engine.
  - A Coq command assembles the proved rules into a fast compiler with a proof.
  - The extracted Fiat Crypto compiler became about 1000× faster.
- **Applicability: low (a).** The lesson: if Zook's stage-program *interpreter* grows, make it a rule set plus one generic soundness theorem,
  not bespoke per-stage proofs.

---

## C. Data refinement for cryptographic code (spec ↔ implementation)

### 23. Almeida, Barbosa, Barthe, Grégoire, Koutsos, Laporte, Oliveira, Strub: "The Last Mile" (Jasmin → EasyCrypt)
- **Citation:** arXiv 1904.04606 (S&P 2020).
- **URL:** https://arxiv.org/abs/1904.04606
- **How read:** abstract only.
- **Techniques:**
  - Start from a reference implementation proved correct against the spec. Introduce optimizations *gradually*, proving each one by
    equivalence checking: a "game-hopping"-style chain.
  - A new embedding of Jasmin in EasyCrypt, and a verified Jasmin compiler.
  - Applied to vectorized ChaCha20-Poly1305.
- **Applicability: medium (a, c).** A chain of small equivalences (reference → step 1 → … → optimized) is the safe way to migrate Zook. Each
  hop is one representation change (TView → causal prefix → typed stage program), and each is proved separately. The same chain shape later
  connects the Lean spec to the Rust structure.

### 24. Haselwarter, Hvass, Hansen, Winterhalter, Hriţcu, Spitters: "The Last Yard" (Hacspec + Jasmin + SSProve)
- **Citation:** CPP 2024, DOI 10.1145/3636501.3636961; ePrint 2023/185.
- **URL:** https://eprint.iacr.org/2023/185
- **How read:** abstract only.
- **Techniques:**
  - Hacspec is translated to SSProve and cross-checked against a second translation to functional Coq.
  - Jasmin is translated to SSProve and proved correct against Jasmin's operational semantics.
  - An AES implementation is proved to conform to a Hacspec spec, and SSProve proves the security of the scheme.
- **Applicability: medium (b, c).** This is the precedent for *one* framework holding an executable spec, an implementation and a game-based
  security proof. For (b), the ideal verifier's security and the committed verifier's refinement should live in one framework (z-lean). For
  (c), the cross-check of two translations is a cheap trust-reduction trick.

### 25. hacspec
- **URL:** https://github.com/hacspec/hacspec
- **How read:** README.
- **Facts:**
  - A Rust-subset spec language with backends for F*, EasyCrypt and Coq (including SSProve directories).
  - Archived on 7 Mar 2024: "Development in this repository has mostly stopped, see hax instead".
- **Applicability: low.** It is superseded by hax.

### 26. Bhargavan, Buyse, Franceschino, Hansen, Kiefer, Schneider-Bensch, Spitters: "hax: Verifying Security-Critical Rust Software using Multiple Provers"
- **Citation:** VSTTE 2024; ePrint 2025/142.
- **URLs:** https://eprint.iacr.org/2025/142 (abstract) and https://github.com/cryspen/hax (README)
- **How read:** abstract only, plus the README.
- **Techniques:**
  - Rust is translated to several provers because "different verification tools are better at handling different kinds of verification
    goals".
  - Translated models and Rust system-library models are tested systematically.
  - **Backend status in the README:** F* is stable; Rocq, SSProve and EasyCrypt are experimental; ProVerif is also supported. The **Lean**
    backend is "Recommended for Lean: via Aeneas". It runs the Charon/Aeneas pipeline, and `legacy-lean` should be avoided.
- **Applicability: medium (c).** For a Lean target, hax now delegates to Aeneas, so Aeneas is the single Rust→Lean path to evaluate.

### 27. libcrux (Cryspen)
- **URL:** https://github.com/cryspen/libcrux
- **How read:** README.
- **Facts:**
  - A Rust crypto library mixing HACL*-extracted code (verified in F* for memory safety, functional correctness against a high-level spec, and
    secret independence) with Rust "verified … using the hax toolchain".
  - Badges mark which crates are verified and which are pre-verification. Side-channel resistance of executables is not verified.
- **Applicability: low (c).** It is an industrial precedent for per-crate verification badges, which suits a Zook prover where only some
  kernels are linked to Lean.

### 28. Ho, Protzenko: "Aeneas: Rust Verification by Functional Translation"
- **Citation:** PACMPL 6 (ICFP 2022), Article 116; arXiv 2206.07185.
- **URL:** https://arxiv.org/abs/2206.07185
- **How read:** abstract only.
- **Techniques:**
  - For Rust without interior mutability or unsafe code, an ownership-centric, value-based semantics (LLBC) is translated to a pure lambda
    calculus.
  - **Backward functions** model the end of a mutable borrow, so an in-place update becomes a function returning the new value.
  - No memory model is needed in proofs.
- **Applicability: high (c).** Zook's Rust prover is mostly array-of-field-elements code, which is exactly the class Aeneas handles without a
  heap model.

### 29. Aeneas repository: Lean backend, `step` (formerly `progress`) tactic and spec theorems
- **URL:** https://github.com/AeneasVerif/aeneas (README). Source: `backends/lean/Aeneas/Tactic/Step/{Step,Deprecated}.lean`, read via the
  GitHub API.
- **How read:** README and source.
- **Techniques:**
  - Backends are F*, Coq, HOL4 and Lean. "Our most mature backends are Lean and HOL4".
  - The Lean backend is pinned to `leanprover/lean4:v4.36.0`, one minor version ahead of Zook.
  - `progress` has been renamed **`step`**; `Deprecated.lean` provides aliases.
  - `@[step]` theorems have the shape
    `theorem thm (args) (h_pre : …) : f args = ⦃ res => post₁ ∧ … ∧ postₖ ⦄` for `f : … → Result _`. They may use **ghost variables**, which
    `step` instantiates from local hypotheses (for example, `HashMap.inv hmap map`).
  - `step` walks the monadic `bind` chain and applies the registered spec at each call. `step?` prints the theorem it used, and `step*` is also
    available. Specs can also be stated as `Std.WP.dspec prog post`.
- **Applicability: high (c).** This is the concrete theorem shape for a future link: each extracted Rust function gets
  `rustFn args = ⦃ out => toSpec out = Zook.specFn (toSpec args) ⦄` under well-formedness preconditions. Ghost variables are how an abstract
  spec state, such as a Mathlib polynomial, is threaded through. Note the toolchain skew: Aeneas is on v4.36.0 and Zook on v4.35.0.

### 30. Ho, Boisseau, Franceschino, Prak, Fromherz, Protzenko: "Charon: An Analysis Framework for Rust"
- **Citation:** arXiv 2410.18042 (v3, May 2025).
- **URL:** https://arxiv.org/abs/2410.18042
- **How read:** abstract only.
- **Techniques:**
  - Charon handles the cargo and rustc plumbing and emits "a clean, stable AST".
  - Its consumers are Aeneas, Eurydice (Rust → C), a crypto taint checker and a Rudra reimplementation.
- **Applicability: medium (c).** It is the front end of the Aeneas path. It is also usable on its own for cheap structural checks on the Zook Rust
  prover, such as confirming that round order matches the Lean stage program.

### 31. Ho, Fournet, Protzenko, Naehrig, Clune, Longa, Boisseau, Leal Sánchez, Fromherz, Delignat-Lavaud: "Scaling Verification of Cryptographic Software with Aeneas, Rust, and Lean", and the Microsoft Research blog
- **Citation:** arXiv 2609.15648 (14 Sep 2026); MSR blog "Verifying Rust cryptography in SymCrypt, from standards to code" (13 Jul 2026).
- **URLs:** https://arxiv.org/abs/2609.15648 and https://www.microsoft.com/en-us/research/blog/verifying-rust-cryptography-in-symcrypt-from-standards-to-code/
- **How read:** abstract only, plus the blog.
- **Techniques:**
  - Production SymCrypt Rust (SHA-3 and ML-KEM; experimental FrodoKEM, ML-DSA, HPKE) is extracted by Aeneas to pure Lean.
  - A 237 KLOC Lean development proves safety, panic-freedom and functional correctness for 16.7 KLOC of Rust.
  - **Spec style:** Lean specs follow the standard's structure "wherever possible", so they can be compared side by side. They are executable
    and tested against official vectors.
  - **Theorem shape** (blog, NTT example): the Rust model `ntt : Array U16 256 → Result _` returns the well-formed representation of `Spec.ntt`
    of the input, under bounds and well-formedness preconditions, modulo the array↔polynomial conversion.
  - AI agents write and repair proofs but never touch the Rust; the Lean kernel checks everything.
  - The trusted base is the specs, small Lean models of intrinsics, and the kernel.
- **Applicability: high (c).** This is the closest existing template for a Zook Rust↔Lean link. It suggests three design moves:
  - Make the z-lean protocol definitions executable on concrete types, so they double as test oracles.
  - State each kernel's refinement as `implFn = specFn ∘ repr` under a precondition.
  - Budget for a large proof-to-code ratio, about 14:1 here.

### 32. Lattuada et al.: "Verus: Verifying Rust Programs using Linear Ghost Types"
- **Citation:** arXiv 2303.05491 (OOPSLA 2023).
- **URL:** https://arxiv.org/abs/2303.05491
- **How read:** abstract only.
- **Techniques:**
  - An SMT-based verifier with specs and proofs written in Rust.
  - Modes separate spec code (not linearity-checked) from exec and proof code.
  - Linear ghost permissions handle memory and concurrency.
- **Applicability: low (c).** It does not target Lean, so it cannot connect to Zook's Lean protocol definitions. It is relevant only as an
  alternative if the Rust prover needs heap or concurrency reasoning that Aeneas cannot model.

### 33. Creusot
- **URL:** https://github.com/creusot-rs/creusot
- **How read:** README.
- **Facts:** A deductive Rust verifier that translates to Coma, the intermediate language of Why3. The README names no Lean backend.
- **Applicability: low (c).** It has no Lean path.

---

## D. Keeping public statements stable while internals change (Lean 4)

### 34. Lean module system: `module`, `public`, `@[expose]`, `import all` (Lean reference, v4.35.0)
- **URL:** https://lean-lang.org/doc/reference/4.35.0/Source-Files-and-Modules/
- **How read:** docs. Release history comes from the v4.22.0 notes (experimental introduction, per `proof_engineering.md` §18) and the v4.25.0
  notes.
- **Techniques:**
  - Names are private unless declared in a `public section`.
  - "Even public names usually place the bodies of definitions in the private scope." A non-exposed public definition cannot be unfolded by
    clients, and `simp` on it fails with "Expected a definition with an exposed body".
  - `@[expose]` publishes a body. Proofs are always private. `import all` reaches private scope.
  - Porting aids: `@[expose] public section`, `backward.privateInPublic` (v4.25.0, #10807) and `backward.proofsInPublic`.
  - v4.25.0 #10158 adds "blocked from unfolding via the module system" to defeq errors. v4.35.0 has several kernel fixes for reduction across
    module boundaries (#14270, #14996, #15079).
- **Applicability: high (a, c).**
  - Mark the frozen statement-level definitions `@[expose]`, because their bodies *are* the contract that SpecFingerprint hashes.
  - Leave generated-execution internals unexposed, so clients can only use the characterizing lemmas.
  - Then re-generating the stage program cannot break downstream proofs, only the lemmas' own proofs.

### 35. `lake comparator` and `lake check` (Lean v4.35.0), formerly `leanprover/comparator`
- **URLs:** https://lean-lang.org/doc/reference/latest/releases/v4.35.0/ (release notes) and https://github.com/leanprover/comparator
  (README)
- **How read:** release notes and README.
- **Techniques:**
  - `lake comparator` "checks that each named theorem in the solution proves the same statement as in the challenge" (#14885, #15146).
  - It confirms that every declaration used in the listed theorems' statements matches between the Challenge and Solution environments, and
    that proofs use only `permitted_axioms`. It then replays the Solution through the kernel.
  - The config file is `comparator.json` (#15147). `--paranoid` runs extra kernels (#15145), `--from-export` reuses exports (#15157), and builds run
    in a bubblewrap sandbox (#15005).
  - `lake check` builds, exports and kernel-replays the project (#14990). The notes warn that removing `Lean.trustCompiler` (#14953) "made
    whole-environment axiom checks such as `lake check` less meaningful".
  - The old README says the tool was merged into core in v4.35.0.
- **Applicability: high (a).** This is an official, kernel-level replacement or cross-check for `SpecFingerprint.lean`:
  - The Challenge is a module holding the frozen capstone statements (with `sorry` proofs) built from the frozen commit. The Solution is the
    migrated tree.
  - Unlike a hash diff, comparator checks *structural equality of the statement's dependency cone* across two builds. It is the right guard while
    internals move.
  - Caveat: an intentional change to a statement-level definition still fails. That case needs the bridge-and-transport step (sources 13 and 14).

### 36. `@[csimp]` and `@[implemented_by]` (Lean API docs)
- **URLs:** https://lean-lang.org/doc/api/Lean/Compiler/CSimpAttr.html and https://lean-lang.org/doc/api/Lean/Compiler/ImplementedByAttr.html
- **How read:** docs.
- **Techniques:**
  - `implemented_by` swaps the compiled implementation without proof. "The provided implementation is not checked to be equivalent to the
    original definition", so a wrong one can prove `False` via `native_decide`.
  - `@[csimp]` is "the safer variant": it requires a proved equality between the two functions and does not work for unsafe code. It affects
    only code compiled after the theorem.
  - The `csimpNoncomputable` linter (off by default) warns when the replaced definition is not `noncomputable`.
  - v4.35.0 #15429 adds mutual recursion between `macro_inline` and `csimp`.
- **Applicability: medium (a, c).** `csimp` is the language-level instance of "keep the spec definition, prove `spec = fast`, run `fast`". That
  is the right shape for executable z-lean specs used as test oracles against Rust vectors. Never use `implemented_by` on anything a frozen
  statement mentions.

### 37. `irreducible_def` (Mathlib) and reducibility statuses (Lean API)
- **URLs:** local source `Mathlib/Tactic/IrreducibleDef.lean`, and https://lean-lang.org/doc/api/Lean/ReducibilityAttrs.html
- **How read:** local source and docs.
- **Techniques:**
  - `irreducible_def f … := body` works "almost like the `def` command except that the introduced definition does not reduce to the value".
    Instead it adds a `f_def` lemma for rewriting.
  - Statuses: `reducible` is unfolded at reducible transparency and indexed eagerly by `simp`, instances and `grind`. `semireducible` is the
    default. `irreducible` is unfolded only at `TransparencyMode.all`, and its body is "effectively hidden from `isDefEq` in normal usage".
- **Applicability: medium (a).** This is API-first design on the elaborator side. For the generated interpreter, define `run` with
  `irreducible_def` and give clients `run_nil`, `run_cons` and `run_eq_ref`, so no client proof depends on its body. The module system (source
  34) is the stronger, cross-file version.

### 38. Structure eta (Lean reference, "The Type System", v4.35.0)
- **URL:** https://lean-lang.org/doc/reference/4.35.0/The-Type-System/
- **How read:** docs.
- **Techniques:**
  - "Definitional equality includes η-equivalence of functions and single-constructor inductive types": `S.mk x.f1 x.f2` is defeq to `x`.
  - Search results (not a primary page) indicate that the kernel applies this only to non-recursive structures without indices.
- **Applicability: medium (a).** W01 recorded that `sigma1_congr` fails under `grind` because it "needs structure eta on FrontPub". Use the
  generated state as a non-indexed `structure`, so agreement lemmas close by `rfl` or by congruence on fields. If a stage state is an indexed
  family, eta is lost and you need an explicit `ext` lemma, so put `@[ext]` on every generated state structure.

---

## E. Coinduction and fixpoints in Lean 4

### 39. `coinductive`, `coinductive_fixpoint`, `inductive_fixpoint`, `partial_fixpoint` (Lean v4.25.0–v4.35.0)
- **URLs:**
  - https://lean-lang.org/doc/reference/latest/releases/v4.25.0/ (release notes)
  - https://lean-lang.org/doc/reference/latest/releases/v4.35.0/ (release notes)
  - https://lean-lang.org/doc/reference/4.35.0/Definitions/Recursive-Definitions/ (reference: table of contents and intro read; the body of
    §5 was not reached in fetch)
- **How read:** release notes and docs.
- **Techniques:**
  - v4.25.0 #10333 adds the `coinductive` keyword "via a syntax identical to the one for `inductive`". It extracts an endomap on predicates,
    passes it to `PartialFixpoint`, and generates `.coinduct` (example `infSeq.coinduct`). It supports `mutual` blocks that mix inductive and
    coinductive predicates.
  - v4.35.0 adds `monotonicity_by` for explicit monotonicity proofs (#14861) and `strong_coinduct` / `strong_mutual_induct` (#14855).
  - The reference describes Prop-valued greatest and least fixpoints of monotone operators on complete lattices. `partial_fixpoint` gives
    monadic functions "partial correctness theorems", with unfolding equations that are propositional, not definitional.
- **Applicability: low (a, b).** Zook executions are finite, so lock-step simulation plus list induction suffices (source 14). These are
  useful only for an unbounded-round protocol or a nonterminating interpreter.

### 40. `mvcgen` / `vcgen` (Lean reference, v4.35.0)
- **URL:** https://lean-lang.org/doc/reference/4.35.0/The--mvcgen--tactic/
- **How read:** docs (partial).
- **Facts:**
  - `mvcgen` splits a goal about a `do` program into verification conditions. It requires `Std.Tactic.Do` and `open Std.Do`.
  - The 4.35.0 page states that it and its libraries "have been superseded by `vcgen`, which supports a wider variety of proofs and
    performs better". New code should use `vcgen`.
  - Aeneas `@[step]` theorems can be stated as `Std.WP.dspec` (source 29).
- **Applicability: medium (c).** If z-lean's executable specs are monadic (`StateM`, `Except`), stating them over core `Std.Do` weakest
  preconditions keeps them compatible with Aeneas specs. Use `vcgen`, not `mvcgen`.

---

## Ranked list: 10 most actionable techniques

Tags: (a) migrate Zook to generated executions without breaking frozen statements; (b) ideal→committed verifier refinement; (c) a
future Rust↔Lean link.

1. **Lock-step forward simulation with one step lemma per stage kind (a, b).**
   - Sources: CompCert Def. 10 and Thm 3 (14); seL4's reduction of refinement to forward simulation (13).
   - Define `R : RefState → GenState → Prop` and prove `R init init`, `∀ m, R s t → R (refStep s m) (genStep t m)` and
     `R s t → refObs s = genObs t`. List induction then gives agreement on every input.
   - Both models are deterministic, so forward simulation is enough. Use the star diagram with a measure if stages split or merge rounds.
2. **seL4 fastpath pattern: keep the frozen reference and prove the new execution equal to it, then rewrite (a).**
   - Source: seL4 (13).
   - Never edit a definition inside a frozen statement. Add `gen_eq_ref : genExec = refExec` (funext over inputs) and transport with
     `rw`/`Equiv.forall_congr`.
   - Delete reference *internals* only once no public statement mentions them.
3. **`lake comparator` (Lean v4.35.0) as the statement guard, alongside SpecFingerprint (a).**
   - Source: 35.
   - The Challenge is the frozen capstone statements built from the frozen commit, and the Solution is the migrated tree.
   - It checks the statement dependency cone at kernel level and enforces an axiom allowlist.
4. **Module system plus characterizing lemmas (a, c).**
   - Sources: 34, 37.
   - Mark frozen statement definitions `@[expose]`. Keep generated interpreter bodies private, or use `irreducible_def`, and export only
     `run_nil`/`run_cons`/`run_eq_ref`.
   - Re-generating the stage program then breaks no client proof.
5. **Transfer rules over a state relation (a, b).**
   - Source: Huffman–Kunčar (8).
   - Tag per-operation `_corres` lemmas `R s t → R (op s) (op' t)` and `R s t → obs s = obs' t` for `simp`/`grind`.
   - Check `bi_total`/`bi_unique` (every reference input has a generated counterpart) before transporting `∀`/`∃`/`=` statements. This
     replaces the hand-written agreement bridges in W01.
6. **Invariants on the abstract side; keep the refinement thin (b).**
   - Source: seL4 (13): the refinement statements were at most 20% of that stage's effort. Confidentiality took 40.7 person-months on the
     abstract spec, against an estimated 20 person-years or more directly on C.
   - Prove every well-formedness and bound fact on the ideal verifier. The committed↔ideal correspondence carries only the opening relation
     and one nonfailure (binding) obligation.
7. **Refinement with failure that composes through `bind` (b).**
   - Source: Lammich Refine_Monadic (9).
   - Define `Refines R committed ideal := accepts committed → accepts ideal ∨ BindingBreak`, with a `bind` rule so per-oracle refinements
     compose.
   - This generalizes the existing `binding_break_of_verify` into a reusable z-lean combinator.
8. **Equivalence chain in small hops (a, c).**
   - Sources: Jasmin "Last Mile" (23); PUMPKIN Pi (11).
   - Go TView → causal prefix → typed stage program, one representation change and one equivalence per hop. Use a quotient or setoid relation
     where views agree only on read positions (12).
9. **Aeneas `@[step]` spec theorems against executable Lean specs (c).**
   - Sources: 28, 29, 31.
   - Shape: `rustFn args = ⦃ out => repr out = Spec.f (repr args) ⦄` under preconditions, with ghost variables for the abstract state.
   - Make z-lean specs executable and test them on vectors, as SymCrypt does. Mind the toolchain skew: Aeneas is on v4.36.0, Zook on v4.35.0.
10. **Two-level data refinement with `csimp` (c).**
    - Sources: CoqEAL (7, 7b); `@[csimp]` (36).
    - Proof-oriented Mathlib types are linked to computation-oriented arrays by one refinement relation per type, with operations parametric
      so refinements compose.
    - Use `@[csimp] spec = fast` to run specs efficiently, never `implemented_by`.
