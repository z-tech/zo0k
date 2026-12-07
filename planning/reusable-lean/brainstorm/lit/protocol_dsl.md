# Literature survey: one global protocol description, many derived views

Surveyed 2026-12-04 for the z-lean reusable-library brainstorm. The question: is there prior art
and concrete technique for writing ONE typed round schedule (messages, fresh challenges, state
updates, oracle reads, masks) and DERIVING from it the honest prover, the verifier's claim chain,
the HVZK simulator, the read sets / query bound and the committed (Merkle) verifier, together
with the "these agree" theorems? Today Zook (~17k lines) states each of these separately and then
proves they agree. See W01 in `../FINDINGS_WORKING.md`, which estimates the congruence/agreement
families at about 940 lines.

**How sources were read.** The labels are:
- "full" means I read the whole paper or the named sections (via arXiv HTML, ar5iv, or a PDF
  fetched and converted with `pdftotext`).
- "partial" means only the first ~100k characters of the HTML, or grep-selected sections of the
  PDF.
- "code" means I read the Lean source in `.lake/packages` at the stated commit.
- "abstract only" means just the abstract/landing page.
- "secondary" means the technical content comes from a different source by the same authors,
  for example slides.

Every URL below was fetched on 2026-12-04. I did not fetch ePrint PDFs (they return 403); I used
ePrint abstract pages only. HAL and TCHES pages returned an Anubis bot-block, so I marked those
items with whatever other page I could read. Overlap with `lean_frameworks.md` (ArkLib, VCVio,
CryptHOL, CertiCrypt, ITrees) and `crypto_assistants.md` (IPDL, CryptHOL) is deliberate. Here the
same sources are read only for the "one description → many interpretations" question.

**Two structural facts about Zook drive most applicability ratings below:**
1. Zook is a **fixed-schedule, public-coin** protocol. The only "branching" is on public
   challenges, and there is no concurrency or asynchrony. Almost all of the difficulty in
   choreography/EPP mechanizations comes from data-dependent branching (merging, knowledge of
   choice), asynchrony (swap rules, confluence) and recursion. None of that is present in Zook.
   So the expensive part of that literature does not transfer, and the cheap part (projection is
   a structural fold) transfers almost verbatim.
2. Zook's HVZK is **masking over GF(2^128)**: every view is an affine image of uniform coins. The
   masking-verification literature (Belaïd et al. matrix model, Bordes–Karpman) gives an exact
   linear-algebra criterion for "this observation set is simulable". Its completeness theorem
   needs #K > d+1, which GF(2^128) satisfies trivially.

---

## A. Verified or certifying compilers for zero-knowledge protocols

### A1. Almeida, Barbosa, Bangerter, Barthe, Krenn, Zanella-Béguelin: "Full Proof Cryptography: Verifiable Compilation of Efficient Zero-Knowledge Protocols" (ZKCrypt), ACM CCS 2012
- URL: https://eprint.iacr.org/2012/258 (abstract page). The core.ac.uk PDF returned 403 and the
  uminho archive page returned 401.
- How read: abstract only.
- Techniques (as stated in the abstract):
  - The pipeline goes from a high-level proof goal to an implementation. It mixes
    **purpose-built verified compilers** (correct once, for all inputs) with **verifying
    compilers that emit a CertiCrypt proof per compiled protocol**.
  - The demonstrator is an anonymous-credential protocol.
- Applicability: **medium**. It is the closest direct precedent for "one goal description →
  protocol + proofs". The design choice it embodies is the important part: verified for the
  generic layers, certifying (proof-per-instance) for the instance-specific parts. In z-lean
  terms, the verified side is "theorems quantified over all schedules" and the certifying side is
  "per-instance `decide`/`rfl`/tactic certificates". I could not read which properties (SHVZK,
  special soundness) were generated, so do not cite it for specifics.

### A2. Almeida, Bangerter, Barbosa, Krenn, Sadeghi, Schneider: "A Certifying Compiler for Zero-Knowledge Proofs of Knowledge Based on Σ-Protocols", ESORICS 2010
- URL: https://eprint.iacr.org/2010/339
- How read: abstract only.
- Techniques:
  - There is a specification language for proof goals, which are compositions of Σ-protocols
    for homomorphism preimages.
  - The compiler emits an executable implementation **and an Isabelle/HOL soundness proof** for
    the compiled instance. The abstract says the proof generation covers only "certain special
    homomorphisms".
- Applicability: **low–medium**. This is the pure certifying pattern: generate a proof per
  instance. The lesson is negative: proof generation covered soundness only, and only for a
  sub-class. A generic theorem over the schedule type is more robust than per-instance proof
  emission.

### A3. Barthe, Hedin, Zanella-Béguelin, Grégoire, Heraud: "A Machine-Checked Formalization of Sigma-Protocols", CSF 2010 (CertiCrypt/Coq)
- URL: https://www.microsoft.com/en-us/research/?p=164389
- How read: abstract only.
- Techniques: a generic Σ-protocol theory (definitions, relations between properties, general
  composability theorems), instantiated for concrete protocols.
- Applicability: **medium**. It is the archetype of "prove composition once over an abstract
  protocol interface, instantiate many times". It is the backend ZKCrypt (A1) targets.

### A4. Butler, Lochbihler: "Sigma Protocols and Commitment Schemes" (AFP `Sigma_Commit_Crypto`, CryptHOL, 2019; JAR 2020)
- URL: https://www.isa-afp.org/entries/Sigma_Commit_Crypto.html
- How read: entry page (abstract and theory list).
- Techniques:
  - Σ-protocol security is defined both game-based and simulation-based.
  - `Sigma_AND` and `Sigma_OR` are generic compound constructions.
  - **Commitments from any Σ-protocol are proved abstractly**, assuming only that a Σ-protocol
    exists (a locale), so concrete instances inherit the result "automatically".
- Applicability: **medium**. The locale pattern "assume an abstract protocol satisfying
  interface laws → derive the property" is the right shape for z-lean's generic HVZK, soundness
  and query-bound theorems over a schedule. The compound constructions (AND/OR) are the
  Σ-protocol analogue of schedule `append`.

### A5. Almeida, Barbosa, Eldefrawy, Graham-Lengrand, Pacheco, Pereira: "Machine-checked ZKP for NP-relations: Formally Verified Security Proofs and Implementations of MPC-in-the-Head", arXiv 2104.05516 (CCS 2021)
- URL: https://ar5iv.labs.arxiv.org/html/2104.05516
- How read: partial (first ~100k characters).
- Techniques:
  1. The ZK protocol, MPC protocol, secret sharing and commitment are separate **abstract
     EasyCrypt theories**. The MitH theory **clones** them with concrete parameters (n = 5,
     t = 2) and types.
  2. The **ZK simulator is assembled from component simulators**. It guesses the challenge
     uniformly, runs the MPC t-privacy simulator for the opened views, fills the unopened views
     arbitrarily and commits to all of them. One game hop uses hiding, MPC t-privacy and
     secret-sharing t-privacy.
  3. A separate meta-theorem handles rejection sampling / repetition.
  4. Soundness is 2·Pr[Binding] + (1 − 1/C(n,2)), obtained from a local-vs-global view
     consistency axiom.
  5. OCaml code is extracted from the same functional operators used in the proofs.
- Applicability: **high**, for the simulator part. It shows a generic ZK theorem whose
  simulator is *derived* from the simulators of its components (sharing, MPC, commitment). That
  is exactly the shape z-lean wants: simulator(schedule) = compose(simulator(round)), with hiding
  and masking as component lemmas. The extraction-from-same-operators point matches Zook's goal
  of making the Lean prover and verifier the executable reference.

### A6. Firsov, Unruh: "Zero-Knowledge in EasyCrypt", ePrint 2022/926 (CSF 2023)
- URL: https://eprint.iacr.org/2022/926
- How read: abstract only. It is also covered in `lean_frameworks.md` §24.
- Techniques:
  - Generic Σ-protocol definitions in both computational and information-theoretic flavours.
  - Soundness, malicious-verifier ZK and proof of knowledge are derived from simpler
    assumptions, including **rewinding**.
  - Sequential composition.
- Applicability: **low** for this question. Zook needs honest-verifier ZK with an exact
  (non-rewinding) simulator. The useful takeaway is that a generic layer plus a thin instance
  layer is the norm.

### A7. Coglio, McCarthy, Smith: "Formal Verification of Zero-Knowledge Circuits", ACL2-2023 (EPTCS 393), arXiv 2311.08858
- URL: https://arxiv.org/abs/2311.08858
- How read: abstract only.
- Techniques: PFCS (prime-field constraint systems) for **hierarchically structured circuits
  verified compositionally**. The R1CS model and prime-field library live in ACL2.
- Applicability: **low**. This is a circuit-level, not protocol-level, technique. It is
  relevant only to Zook's R1CS front end. I could not confirm the proof-generating-compiler
  claims about Leo from a primary source, so do not cite them.

### A8. Singh, Gancher, Parno: "OwlC: Compiling Security Protocols to Verified, Secure, High-Performance Libraries", USENIX Security 2025
- URLs: https://www.usenix.org/conference/usenixsecurity25/presentation/singh (abstract),
  https://www.andrew.cmu.edu/user/bparno/papers/owlc.pdf (PDF)
- How read: partial (grep-selected sections of the PDF).
- Techniques:
  1. An Owl protocol declares `locality Alice, Bob`. **For each party's routine, OwlC
     generates an ITree specification** (`Input`, `Output`, `Sample`, `Declassify`, `Ret`) via
     a 119-line `owl_spec!` macro.
  2. The Rust implementation holds a **linear ghost `ITreeToken`**. Each I/O call consumes the
     token's head event and yields the continuation token. Because tokens cannot be copied, the
     implementation performs effects exactly as the spec tree says (refinement by construction).
     Splitting and joining tokens at `bind` supports modular subroutine verification.
  3. ITrees are made **inductive**, not coinductive, so only terminating computations are
     covered.
- Applicability: **medium**. Two pieces transfer:
  - The per-party spec is mechanically derived from the global protocol, and the
    implementation is tied to it event-by-event. This is the model for linking Zook's Rust
    crate to a derived Lean prover/verifier.
  - Inductive (terminating) ITrees are enough for fixed schedules, so z-lean need not pay for
    coinduction.

### A9. Haines, Goré, Tiwari: "Verified Verifiers for Verifying Elections", CCS 2019
- URL: https://ntnuopen.ntnu.no/ntnu-xmlui/handle/11250/2640442. It redirects to a JS-only
  repository page that WebFetch could not render.
- How read: **existence confirmed via search index only. Not counted toward the 20.**
- It is reported to be a Coq Σ-protocol library with extracted verifiers. I could not read the
  composition technique.

---

## B. Choreographic programming and endpoint projection (EPP)

### B1. Shen, Kashiwa, Kuper: "HasChor: Functional Choreographic Programming for All (Functional Pearl)", ICFP 2023 (PACMPL 7, DOI 10.1145/3607849)
- URLs: https://arxiv.org/abs/2303.00924, https://ar5iv.labs.arxiv.org/html/2303.00924
- How read: partial (first 100k of 115k characters, covering all technical sections).
- Techniques:
  1. **The choreography is a freer monad over a signature.**
     `type Choreo m = Freer (ChoreoSig m)` with constructors
     `Local :: Proxy l -> (Unwrap l -> m a) -> ChoreoSig m (a @ l)`,
     `Comm :: Proxy l -> a @ l -> Proxy l' -> ChoreoSig m (a @ l')`,
     `Cond :: Proxy l -> a @ l -> (a -> Choreo m b) -> ChoreoSig m b`.
  2. **Located values** `data a @ l = Wrap a | Empty`. The owner sees `Wrap`, everyone else sees
     `Empty`. Unwrapping is only possible through the `Unwrap l` capability handed to `locally`.
     This is a typing-level information-flow discipline.
  3. **EPP is an interpreter** `epp :: Choreo m a -> LocTm -> Network m a`:
     - `Comm` becomes `send` if the target is the sender, `recv` if it is the receiver, and a
       no-op otherwise.
     - `Cond` becomes `broadcast` plus projection of the chosen branch.
     - The output `Network = Freer NetworkSig` is a second free monad, with
       `Run`/`Send`/`Recv`/`BCast`.
  4. Backends are a third interpretation (`runNetwork`). There is also a direct centralized
     semantics (`runChoreo`).
  5. **No EPP correctness proof.** The paper lists it as future work. Randomness is not
     discussed.
- Applicability: **high**, as a design pattern. "Global program = free monad; each party's
  program = an interpreter of it; located values hide other parties' data" is exactly the
  z-lean idea. The concrete mapping:
  - A Zook round schedule is a `FreeM` over {prover-message, verifier-challenge, oracle-read,
    mask-sample, state-update}.
  - prover = interpretation at role P.
  - verifier = interpretation at role V.
  - simulator = an interpretation at role P in which `Wrap` values of secret type are replaced
    by mask-derived ones.
  - reads = a logging interpretation.

  HasChor proves nothing. The proofs must come from §B4–B8 and §C.

### B2. Shen, Kuper: "Toward Verified Library-Level Choreographic Programming with Algebraic Effects", arXiv 2407.06509 (CP 2024 talk proposal)
- URL: https://arxiv.org/abs/2407.06509
- How read: abstract only.
- Techniques: choreographies use user-defined algebraic effects, and **EPP is a set of
  location-specific effect handlers**. There is an Agda prototype. EPP soundness and
  completeness proofs are "ongoing".
- Applicability: **medium**. It confirms that "projection = handler" is the route the HasChor
  authors chose for verification. VCVio's `simulateQ` (§C3) is already this in Lean.

### B3. Cruz-Filipe, Graversen, Lugović, Montesi, Peressotti: "Functional Choreographic Programming" (Chor-λ), arXiv 2111.03701 (ICTAC 2022)
- URL: https://arxiv.org/abs/2111.03701
- How read: abstract only.
- Techniques: a typed λ-calculus in which communication is a function, with its own evaluation
  strategy and typing discipline for distributed computation. It reconstructs Choral examples.
- Applicability: **low**. Higher-order choreographies are more than Zook needs.

### B4. Hirsch, Garg: "Pirouette: Higher-Order Typed Functional Choreographies", POPL 2022 (Distinguished Paper)
- URLs: https://ar5iv.labs.arxiv.org/html/2111.03484,
  https://popl22.sigplan.org/details/POPL-2022-popl-research-papers/23/Pirouette-Higher-Order-Typed-Functional-Choreographies
- How read: partial (first 100k of 226k characters, so the formal EPP theorems and Coq section
  were not reached).
- Techniques:
  1. **The local language is a parameter with an explicit interface**: substitution with the
     standard equations, a free-variable function, a `Value` predicate, closed values, two
     Boolean values, a step relation, and optionally typing with
     preservation/progress/Boolean-invertibility. Five example local languages are given.
  2. EPP "reflects and preserves" the operational semantics, and deadlock freedom follows from
     type soundness plus EPP soundness/completeness.
  3. Design principle: **equivalent choreographies project to exactly the same program**.
  4. Everything is mechanized in Coq.
- Applicability: **medium**. The local language as a typeclass parameter is the right
  factoring for z-lean: the schedule should be generic over the per-round algebra (field ops,
  polynomial evaluation, Merkle hashing), with laws stated once. I did not see probabilistic
  local languages.

### B5. Åman Pohjola, Gómez-Londoño, Shaker, Norrish: "Kalas: A Verified, End-To-End Compiler for a Choreographic Language", ITP 2022 (LIPIcs 237, 27:1–27:18)
- URLs: https://drops.dagstuhl.de/opus/volltexte/2022/16736, PDF
  https://drops.dagstuhl.de/storage/00lipics/lipics-vol237-itp2022/LIPIcs.ITP.2022.27/LIPIcs.ITP.2022.27.pdf,
  code https://github.com/CakeML/choreo/
- How read: full (PDF via pdftotext, §§3–8).
- Techniques:
  1. **Theorem 12 (weak operational correspondence up to strong bisimilarity)**: for
     projectable `c` with `fv(c) ⊆ dom(s)`:
     - operational completeness: choreography steps are matched by network steps after a
       catch-up;
     - operational soundness: network steps can be completed to a choreography step.
     Theorem 13 (network deadlock freedom) is a corollary.
  2. **The proof is composed per compilation phase.** Phase II (choice refinement) is
     *homomorphic on all operators except choice*. Choice is encoded as sending a Boolean.
  3. **Confluence and "inert reductions"** (from van Glabbeek) reduce the interleavings to be
     considered. "Roughly half the effort" went into proving confluence.
  4. The **static compiler is verified once**. The **dynamic compiler is proof-producing per
     program** and composes Theorems 12 and 15 into end-to-end per-endpoint theorems.
- Applicability: **medium**. Two points:
  - Point 4 is the same verified/certifying split as ZKCrypt, here worked out end-to-end. It
    is a template for "generic z-lean theorems + per-instance glue generated by a tactic or
    elaborator".
  - Points 2–3 explain where the cost is: concurrency and choice. Zook has neither, so a z-lean
    projection theorem should be a direct structural induction with no catch-up steps.

### B6. Cruz-Filipe, Montesi, Peressotti: "Certifying Choreography Compilation", ICTAC 2021 (LNCS, DOI 10.1007/978-3-030-85315-0_8), arXiv 2102.10698
- URLs: https://arxiv.org/abs/2102.10698, PDF https://arxiv.org/pdf/2102.10698
- How read: full (PDF via pdftotext, §§4–8).
- Techniques:
  1. Projection is a Coq `Fixpoint bproj Defs C r : XBehaviour`:
     - for `p.e -> q.x; C'` it gives `XSend` if `r = p`, `XRecv` if `r = q`, and recurses
       otherwise;
     - for `If p.b Then C1 Else C2` with `r ≠ p` it gives `Xmerge (bproj C1 r) (bproj C2 r)`.
  2. **Merging is made total** by adding an `XUndefined` constructor. Projectability means "no
     `XUndefined` in the output". **Merging alone cost 6 definitions, 43 lemmas, 2550 lines**,
     averaging more than 50 lines per proof.
  3. **Pruning** `≫` is a preorder induced by merge (`more_branches B B' ↔ merge B B' = inject
     B`). It is needed because choreography steps prune branches of the projection.
  4. `EPP_Complete` and `EPP_Sound` are stated over `epp Xs ps P HP`. EPP plus the EPP theorem
     total **13 definitions, 110 lemmas, 4960 lines**. Soundness cases take "around 300 lines of
     Coq each" and cannot be adapted mechanically.
- Applicability: **high as a cost warning, low as a technique to copy.** In this
  development, 2550 + ~3700 lines go to merging, pruning and soundness. All of that exists only
  because of branching on private data. A Zook schedule with public-only control flow avoids
  all of it. z-lean should **make public-only control flow a typing invariant** of the schedule
  (challenge-indexed continuations only). The projection theorem then reduces to the
  sequencing law of §B9.

### B7. Cruz-Filipe, Montesi, Peressotti: "A Formal Theory of Choreographic Programming", arXiv 2209.01886 (JAR 2023)
- URL: https://arxiv.org/abs/2209.01886
- How read: abstract only.
- Techniques: a Coq formalisation of a choreographic language with an operational
  characterisation of the correctness of compilation to a process language.
- Applicability: **low**. It is the foundation for B6.

### B8. Castro-Perez, Ferreira, Gheri, Yoshida: "Zooid: a DSL for Certified Multiparty Computation", PLDI 2021
- URLs: https://mrg.cs.ox.ac.uk/publications/zooid-paper/fullversion.pdf,
  https://pldi21.sigplan.org/details/pldi-2021-papers/16/Zooid-A-DSL-for-Certified-Multiparty-Computation-From-Mechanised-Metatheory-to-Cert
- How read: partial (PDF via pdftotext, §§2–4 by grep).
- Techniques:
  1. Global type → local type **projection**, both inductive and coinductive, on trees.
     Theorem 3.6: unravelling preserves projection.
  2. **Theorem 3.21 (trace equivalence)**: if `Gc ↾↾ (E, Q)` then `trg t Gc ↔ trl t (E, Q)`.
     Global and local (environment + queue) semantics have the same traces.
  3. **Processes are well-typed by construction.** A Zooid term is a dependent pair of a
     process and a proof that it has local type `L`. **Smart constructors** have local types
     fully determined by their inputs, so Coq *infers* the local type of every process. Typing
     rules `[p-ty-send]`, `[p-ty-recv]`, `[p-ty-interact]` embed shallow Gallina actions.
  4. Coinduction is done with paco. OCaml is extracted.
- Applicability: **medium–high**. Point 3 is the precise mechanism for "derive the prover
  type from the schedule": the prover's strategy is a term whose type is computed from the
  schedule's projection onto role P. ArkLib's `Prover l s` (§C2) is this in Lean. Point 2
  (global trace = local traces) is the "descriptions agree" theorem proved once.

### B9. Böhler, Daniel, Richter, Weisenburger, Mezini: "Mechanizing Choreographic Programs and Hoare Logic with State Transformers", arXiv 2608.16346 (TyDe 2026), **Lean**
- URLs: https://arxiv.org/abs/2608.16346, https://arxiv.org/html/2608.16346
- How read: partial (first 100k of 115k characters, including all technical sections).
- Techniques:
  1. **The signature is a class** `Sig` with `Role`, a `DecidableEq Role`, **per-role local
     state `LState : Role → Type`**, per-role methods, and an interpretation
     `I : (p : Role) → Method p → LState p → LState p`. There are no variable contexts: **local
     computation is a state transformer**, which "reduces the mechanization effort for binding
     and substitution".
  2. The `Chor` constructors are:
     - `run p eff c`;
     - `com p q (h : p ≠ q) (v : LState p → m) (u : LState q → m → LState q) c`, where the
       sender computes the message from its state and the receiver folds it into its state;
     - `bcast p v (c : m → Chor)`, where **the continuation depends on the broadcast value**;
     - `call`, `done`.
  3. **Projection** `⟦·⟧ : Chor → (p : Role) → Proc p` is by cases. **Lemma 3.2: projection
     distributes over sequencing,** `⟦c ⨟ c′⟧p = ⟦c⟧p ⨟ ⟦c′⟧p`.
  4. The results are completeness (Thm 3.1), soundness (Thm 3.3: the network's step target *is*
     `⟦c′⟧`, with no pruning), progress, and deadlock freedom.
  5. **A Hoare logic over global states**, `⊢{P} c {Q}`, defined semantically and proved as Lean
     theorems:
     - **Hoare-Com**: from `⊢{M} c {Q}` conclude
       `⊢{λg. M(g[q ↦ u(g_q, v(g_p))])} com p q v u; c {Q}`;
     - Hoare-Bcast requires `M(m)` for every message `m`.
- Applicability: **high**. This is the closest existing artifact to the z-lean target, and it
  is in Lean.
  - `bcast` with a value-dependent continuation is exactly a public-coin challenge or a public
    prover message.
  - Per-role `LState` with state-transformer updates is Zook's prover/verifier state.
  - Lemma 3.2 is the only projection lemma a fixed schedule needs.
  - Hoare-Com/Hoare-Bcast are the shape of a **claim-chain logic derived from the schedule**. A
    round-by-round soundness proof would add an error annotation on `bcast` nodes owned by the
    verifier.

  What is missing: randomness (`bcast` quantifies over all `m`, not a distribution), simulators
  and oracle reads.

### B10. Qin, Peressotti, Montesi: "Mech: Mechanised Choreographic Programming", arXiv 2607.15174, **Lean 4**
- URLs: https://arxiv.org/abs/2607.15174, https://arxiv.org/html/2607.15174
- How read: abstract plus partial HTML (§§1–4). The EPP sections were truncated.
- Techniques:
  - General branching on knowledge of choice, general recursion and nondeterministic choice.
  - New semantics, because the literature's semantics mishandle nondeterminism plus
    concurrency.
  - New algebraic laws: monoid structure of choreographies and networks under sequencing, and
    disjoint networks form a partial commutative monoid.
  - EPP soundness/completeness and deadlock freedom. **"Over 40,000 lines of code in Lean 4."**
- Applicability: **low as a dependency, high as a cost datum.** Full choreographic
  generality in Lean costs about 40k lines, more than twice Zook. A z-lean schedule must stay in
  the fixed-schedule fragment, where B9's sequencing lemma suffices. The monoid laws for `⨟`
  are worth copying as `@[simp]` lemmas.

### B11. Acay, Gancher, Recto, Myers: "Secure Synthesis of Distributed Cryptographic Applications", arXiv 2401.04131 (technical report of a CSF 2024 paper; Viaduct line)
- URL: https://arxiv.org/html/2401.04131v1
- How read: partial (first 100k of 155k characters; proof appendices not reached).
- Techniques:
  1. The pipeline is: source program → **choreography** with idealized hosts (e.g. `MPC(Alice,
     Bob)`) → **endpoint projection** → cryptographic instantiation.
  2. Each step is proved as a **simulation** in a Simplified-UC variant enriched with
     information flow. Security is perfect at the choreography level.
  3. **Information-flow labels ⟨confidentiality, integrity⟩ on every value determine what the
     simulator receives.** The simulator "keeps a public view of the choreography" and
     translates messages. Proof idea for the source→choreography step: "statements removed by
     src(·) only produce internal actions, which the simulator can recreate."
  4. A corruption lemma relates the choreography to its corrupted version.
- Applicability: **high**. This is the only source found where **simulator construction is
  driven by the choreography plus labels**: the simulator is the projection of the global
  program onto its public view. That is exactly "derive the HVZK simulator from the schedule".
  In Zook, label each schedule node public / secret / mask. The simulator is then the public
  projection with mask-protected messages resampled, and the obligation is the masking lemma
  (§D). The proofs are not mechanized (Figure 1 marks components as proof sketches).

### B12. Carbone, Veschetti: "A Probabilistic Choreography Language for PRISM", LMCS 22(4) 2026, arXiv 2503.08530
- URLs: https://arxiv.org/abs/2503.08530, PDF https://arxiv.org/pdf/2503.08530
- How read: full for §§3 and 5 (PDF via pdftotext).
- Techniques:
  1. **The probabilistic choice is owned by the initiator.**
     `p → {p1..pn} : Σ_j λ_j : u_j ; C_j` means that module `p` draws branch `j` with
     probability `λ_j`, synchronises on the label with `p1..pn`, and performs assignments `u_j`
     only on variables at the participants (Assumption 3.1).
  2. **The semantics is fully probabilistic** (a DTMC/CTMC), with no nondeterminism.
  3. Projection: "module p takes a (probabilistic) internal decision on the jth branch and then
     synchronises on label a_j".
  4. **Theorem 5.8**: a choreography step with probability `λ` holds iff the projected PRISM
     network makes the same step with the same `λ`, for strongly connected `C`.
- Applicability: **medium**. It is the one mechanizable-looking precedent for **randomness in
  a choreography**. A fresh challenge is a probabilistic interaction owned by the verifier (or
  the sampler role) and broadcast to the prover, and projection preserves step probabilities.
  The paper says itself that probabilistic choreographies are under-studied. Not mechanized.

### B13. Bertoni, Giallorenzo, Peressotti: "Type-Based Enforcement of Non-Interference for Choreographic Programming", arXiv 2602.21630
- URL: https://arxiv.org/abs/2602.21630
- How read: abstract only.
- Techniques: a policy-parametric type system with a program-counter discipline (explicit and
  implicit flows), giving termination-insensitive non-interference.
- Applicability: **low–medium**. It supports the "label the global program, check flows by
  typing" approach of B11. It is only possibilistic, not probabilistic.

### B14. Rastogi, Hammer, Hicks: "Wysteria: A Programming Language for Generic, Mixed-Mode Multiparty Computations", IEEE S&P 2014
- URL: https://www.cs.umd.edu/~mwh/papers/rastogi14wysteria.html
- How read: abstract only.
- Techniques:
  - **The multi-threaded (distributed) semantics corresponds to a single-threaded
    interpretation** of the same program.
  - Type soundness implies that one party's data reaches another only through agreed secure
    computations.
- Applicability: **medium**. The "single-threaded = distributed" correspondence is the MPC
  analogue of "global run = composition of projected runs", proved once for the language.

### B15. Rastogi, Swamy, Hicks: "Wys*: A DSL for Verified Secure Multi-party Computations", arXiv 1711.06467 (POST 2019)
- URL: https://arxiv.org/abs/1711.06467
- How read: abstract only.
- Techniques:
  - The DSL is embedded in F* as programs in a custom MPC effect.
  - **Mechanized metatheory shows that properties verified on source programs carry over to the
    distributed semantics.**
  - The extracted interpreter is proved to match the distributed semantics.
- Applicability: **medium**. It is a proof-assistant-embedded version of B14. Verify on the
  global program, transfer to the per-party execution once, which is the z-lean pattern.

---

## C. Monadic, free-monad and interaction-tree protocol descriptions with several interpretations

### C1. Xia, Zakowski, He, Hur, Malecha, Pierce, Zdancewic: "Interaction Trees", POPL 2020
- URLs: https://arxiv.org/abs/1906.00046, PDF https://arxiv.org/pdf/1906.00046
- How read: partial (PDF via pdftotext, §§2–4 by grep).
- Techniques:
  1. `CoInductive itree E R := Ret r | Tau t | Vis (e : E A) (k : A → itree E R)`.
  2. **Handlers and interp**: `interp h : itree E R → M R`, with laws
     `interp h (trigger e) ≈ h _ e`, `interp h (Ret r) ≈ ret r`, and
     `interp h (x ← t;; k x) ≈ x ← interp h t;; interp h (k x)` (Fig. 11). So interp is a
     monad morphism, and properties of `interp h t` follow from per-event facts about `h`.
  3. **Heterogeneous equivalence** `eutt (r : A → B → Prop)` relates trees with *different
     return types* through a relation `r`. It is a nested coinductive-inductive relation via
     paco.
  4. The case study proves a compiler correct as `eutt (state_invariant RAB) (interp_imp …)
     (interp_asm …)`.
- Applicability: **high** for the pattern, **low** for coinduction, which fixed schedules do
  not need (OwlC A8 already dropped it). The key items are:
  - the monad-morphism law of interp;
  - heterogeneous relational equivalence, needed to state "prover-run and simulator-run agree on
    the public view" when their internal return types differ.

### C2. ArkLib interaction layer (`ArkLib/Interaction/`), Quang Dao et al.; built on PolyFun `Interaction.TwoParty.Lens`
- URL: https://github.com/Verified-zkEVM/ArkLib
- How read: code. This is the local package `.lake/packages/Arklib` at `51a35e4` (2026-11-17),
  `ArkLib/Interaction/` (20.4k lines), with `Core/Protocol.lean`, `Core/Signature.lean`,
  `Core/Reduction.lean` and `Core/Composition.lean` read directly. `lean_frameworks.md` §2 covers
  the upstream `main` version.
- Techniques:
  1. **The protocol is a free monad over a polynomial functor**: `abbrev Protocol := FreeM
     PlainPoly PUnit` with positions `PlainPos.message X | .challenge C`. Only public messages
     select subtrees, and challenges have a single branch. `OracleProtocol := FreeM OraclePoly
     PUnit` adds oracle payload positions carrying an `OracleInterface`.
  2. **Roles are assigned by a lens into PolyFun's role polynomial**:
     `plainSig : PFunctor.Lens PlainPoly rolePoly`. Messages belong to the prover and
     challenges to the sampler. This is literally a global choreography with an ownership map.
  3. **Party types are derived from the protocol and the lens**: `Prover l s`, `Counterpart l m
     s`, `sampler`, `publicCoinSampler`. `ChallengeNode l s` names receiver nodes, and
     `challengeSpec l s : OracleSpec (ChallengeNode l s)` derives the challenge oracle from the
     tree.
  4. **Views are fibres of projections**:
     `View s p := {v : PathAlong viewSig s // projectPathAlong viewSig s v = p}`, and
     `toView` erases oracle payloads. The verifier's view is a different lens (`viewSig`)
     applied to the same tree.
  5. **Composition at the tree level**: `Node.appendSplit`/`appendJoin`/`appendEquiv`,
     `ChallengeNode.appendEquiv`, `project_split`, `appendSampler`, `run_appendSampler`.
- Applicability: **high**. This is already "one schedule, several roles, derived party types
  and views" in Lean, in a dependency Zook already has (Zook imports only ArkLib data modules
  today). What it lacks for Zook:
  - a *mask* position kind and a *simulator* role (an HVZK lens);
  - a *read-set* interpretation;
  - the claim-chain logic of B9.

  z-lean should either adopt `FreeM P` + `Lens P rolePoly` directly or mirror its shape, so
  that later upstreaming is mechanical.

### C3. VCVio `OracleComp`, `simulateQ` and `IsQueryBound` (Dao, Tuma et al.)
- URL: https://github.com/Verified-zkEVM/VCV-io
- How read: code. This is the local package `.lake/packages/VCVio` at `fc54dd3d769`
  (2026-11-09), files `OracleComp/SimSemantics/SimulateQ.lean` and
  `OracleComp/QueryTracking/QueryBound/Basic.lean`.
- Techniques:
  1. `simulateQ impl mx := PFunctor.FreeM.liftM impl mx`, where a `QueryImpl` is a handler. The
     lemmas `simulateQ_pure` (rfl) and `simulateQ_bind` are tagged `@[simp, grind =,
     game_rule]`, and `simulateQ'` bundles it as a monad hom `OracleComp spec →ᵐ r`.
  2. `IsQueryBound oa budget canQuery cost := PFunctor.FreeM.IsRollBound …` is a
     **budget-type-generic** query bound. Its key equation is
     `isQueryBound_query_bind_iff : IsQueryBound (query t >>= mx) b ↔ canQuery t b ∧ ∀ u,
     IsQueryBound (mx u) (cost t b)`, and there are compositional `isQueryBound_bind` and
     `isQueryBound_seq` lemmas. Also `IsQueryBoundP` (per-predicate count) and
     `IsTotalQueryBound`.
- Applicability: **high**.
  - "Each consumer is a handler" is `simulateQ`. The committed (Merkle) verifier is the oracle
    verifier run under a handler that answers each read by opening and checking a path.
  - "Verifier reads ≤ q cells" is `IsQueryBound` with `B := ℕ` (or a per-oracle vector),
    derived compositionally over the schedule's `bind`s.

  Both are already in Zook's dependency closure.

### C4. Gancher, Sojakova, Fan, Shi, Morrisett: "A Core Calculus for Equational Proofs of Cryptographic Protocols" (IPDL), POPL 2023
- URL: https://par.nsf.gov/servlets/purl/10464007 (open-access PDF). Code:
  https://github.com/ipdl/ipdl
- How read: full for §§2–4 (PDF via pdftotext).
- Techniques:
  1. A protocol is a set of **channel assignments `o := R`**, where reactions are `ret e |
     samp D | read c | bind | if`, combined by parallel composition `||` and `new c in P`.
     Typing requires that each channel carries a unique reaction.
  2. **A simulator is typed by its interface**, `Δ ⊢ Sim : I → O`. "Restricting the behavior of
     Sim to only use inputs along I is necessary to rule out trivial results." The simulator's
     inputs are exactly the leakage channels.
  3. **Reactions form a commutative monad**, with rules:
     - `samp-pure`: `(_ ← samp D; S) = S`;
     - `read-det`: two reads of the same channel collapse into one;
     - `flip-unif`;
     - `if-ext`.
     Protocol rules include `comp-new`, `absorb-left`, `fold-bind`, `fold-if`, `subsume`,
     `subst` (inlining is sound only for *duplicable* reactions) and `input-unused`.
  4. **Proofs are chains of exact equivalences with a few approximate steps.** "The bulk of
     security proofs establish exact equivalences." There are no hand-written bisimulations.
     One-time-pad style hiding is an exact-equivalence axiom.
  5. The case studies (coin toss, OT, GMW) are mechanized by embedding in Coq.
- Applicability: **high**. Zook's HVZK is entirely exact, so IPDL's equational fragment is the
  right logic. The concrete transfers:
  - the typed simulator interface (point 2), so the simulator's inputs are the public view by
    construction;
  - the `samp`-absorbs-affine-shift rule, i.e. uniform plus independent offset is uniform;
  - `samp-pure` and `read-det` as `@[simp]` lemmas on the schedule monad.

### C5. Carette, Kiselyov, Shan: "Finally Tagless, Partially Evaluated: Tagless Staged Interpreters for Simpler Typed Languages", JFP 19(5) 2009
- URL: https://www.cas.mcmaster.ca/~carette/publications/jfp.pdf (author copy)
- How read: partial (PDF via pdftotext, §§1–4).
- Techniques:
  1. The object language is a **type class whose interface is the syntax and whose instances
     are the semantics** (`class Symantics repr` with `int`, `bool`, `lam`, `app`, `fix`,
     `add`, `mul`, `leq`, `if_`).
  2. One term `∀ repr. Symantics repr ⇒ repr a` is interpreted by an evaluator, a compiler,
     a partial evaluator and CPS transformers, with **static type preservation** and no tags.
- Applicability: **medium**. It is the alternative to the free-monad (initial) encoding. A
  `class RoundAlg (m : Type → Type)` with `send`, `challenge`, `read`, `mask`, `update` and one
  schedule polymorphic in `m` would give the prover, verifier and simulator as instances without
  an intermediate tree. **For proofs, though, the initial (FreeM) encoding is better**: one can
  induct on it, compute projections and state `View s p` as types (C2). Use tagless only for
  executable extraction, if ever.

---

## D. Deriving or checking ZK simulators for masking-style privacy

### D1. Barthe, Belaïd, Dupressoir, Fouque, Grégoire, Strub: "Verified Proofs of Higher-Order Masking", EUROCRYPT 2015
- URL: https://eprint.iacr.org/2015/060
- How read: abstract only.
- Techniques: t-order masking security means every set of t intermediates is independent of
  the secrets. The paper gives a **language-based characterization** as probabilistic
  non-interference, plus algorithms that greatly **reduce the number of observation sets that
  must be checked**. Output is a proof or a set of attack observations.
- Applicability: **medium**. "Observation-set independence" is the same obligation as Zook's
  HVZK view uniformity. The set-reduction algorithms are not described on the abstract page.

### D2. Barthe, Belaïd, Dupressoir, Fouque, Grégoire, Strub, Zucchini: "Strong Non-Interference and Type-Directed Higher-Order Masking", ACM CCS 2016 (ePrint 2015/506)
- URLs: https://eprint.iacr.org/2015/506,
  https://research-information.bris.ac.uk/en/publications/strong-non-interference-and-type-directed-higher-order-masking/
- How read: abstract only, with the definitions taken from Karpman's slides (D3), which are
  secondary.
- Techniques:
  1. **t-NI**: every set of at most t probes is simulable from at most t shares of each input.
     **t-SNI**: every set of d1 internal plus d2 output probes, with d1 + d2 ≤ t, is
     simulable from at most d1 input shares, so output probes cost nothing.
  2. **Composition rule**: SNI ∘ NI = SNI (from the D3 slides). NI composes only when refresh
     gadgets are inserted. A type system enforces the probing policies and inserts refreshing
     automatically.
- Applicability: **medium–high**. A round-level "SNI-like" interface would make HVZK
  composition over the schedule a type-directed fact. Each round would be shown to leak
  nothing beyond its declared public outputs, given masks fresh to that round, and the global
  simulator would then follow by a composition lemma rather than a global re-proof. Zook's
  masks are per-round blocks (cf. `MaskLayout.lean`), so the round is the natural "gadget".

### D3. Bordes, Karpman: "Fast Verification of Masking Schemes in Characteristic Two", EUROCRYPT 2021 (ePrint 2019/1165), building on Belaïd et al. CRYPTO 2017's matrix model
- URLs: https://eprint.iacr.org/2019/1165 (abstract),
  https://membres-ljk.imag.fr/Pierre.Karpman/lix2020.pdf (author slides, read in full via
  pdftotext). HAL hal-02399439 was bot-blocked.
- How read: abstract plus author slides (full).
- Techniques:
  1. **Matrix model.** For gadgets with only bilinear probes (affine in `a_i`, `b_j`,
     `a_i b_j`, `r_k`), it suffices to consider **linear combinations of probes**.
  2. **Condition 3.2 (Belaïd et al. 2017).** There exist λ with `Σ λ_i p_i = aᵀ M b + aᵀ μ +
     bᵀ ν + τ` (no randomness term) such that every row of `(M μ)` or every column of
     `(M ; νᵀ)` is nonzero. Theorem: Cond 3.2 implies the set is not d-simulable, and the
     converse holds when **#K > d + 1** (via Schwartz–Zippel). Proof sketch: **Gaussian
     elimination eliminates the randomness**, giving an equivalent probe set with no `r`
     dependence.
  3. Over F2 the converse fails. **Cond 3.2′** requires a *full-weight* λ and at least ℓ+1
     nonzero rows. Its completeness proof uses a lemma on concatenated linear codes. Over F2
     the check is "the sum of the probes in P", so the algorithm costs Σ_i C(#P, i) vector
     additions.
  4. The paper also lifts security from F2 to F_{2^n} and adapts to SNI and robust (glitch)
     probing.
- Applicability: **high**. Zook's views are affine maps `view = A·w + B·ρ + c` with ρ uniform
  over GF(2^128). The transferable criterion is: **the view distribution is independent of w
  iff every linear combination λ with λᵀB = 0 also has λᵀA = 0**, i.e. row-space(A) ⊆
  row-space(B) restricted to observed coordinates. Equivalently, there is a matrix S with
  `B S = A`, which serves as a simulator certificate: the simulator samples ρ′ and outputs
  `B ρ′ + c`. Since #K = 2^128 ≫ d + 1, the simple Belaïd condition is complete and the F2
  machinery of Cond 3.2′ is unnecessary. For a z-lean component:
  - prove the criterion once over any field, for affine maps on `Fin n → K`;
  - per instance, supply the certificate S. It is checkable by `decide` or by matrix
    multiplication on small symbolic layouts, or proved structurally (mask block `j` covers
    message coordinate `j`).

### D4. Belaïd, Mercadier, Rivain, Taleb: "IronMask: Versatile Verification of Masking Security", IEEE S&P 2022 (ePrint 2021/1671)
- URLs: https://eprint.iacr.org/2021/1671, https://github.com/CryptoExperts/IronMask (README)
- How read: abstract and README.
- Techniques:
  1. Covers gadgets with linear randomness and quadratic gadgets, using a new algebraic
     characterization for quadratic gadgets.
  2. Computes **the input-share sets that are necessary and sufficient for perfect simulation
     of a probe set**.
  3. Random probing: the coefficient c_i counts failing tuples of size i. It also checks
     NI/SNI/PINI/free-SNI/IOS and fault variants, and reports failing tuples.
- Applicability: **medium**. Point 2 is the dual question to Zook's: which secret coordinates a
  view actually needs. It is useful as a diagnostic, e.g. a z-lean `#check_hvzk` command that
  reports the minimal unmasked coordinate set when the certificate search fails.

### D5. Knichel, Sasdrich, Moradi: "SILVER – Statistical Independence and Leakage Verification", ASIACRYPT 2020 (ePrint 2020/634)
- URL: https://eprint.iacr.org/2020/634
- How read: abstract only.
- Techniques: works on gate-level netlists, uses **ROBDDs** to represent probe functions
  exactly, and checks **statistical independence** of distributions.
- Applicability: **low**. Exhaustive BDD methods do not scale to GF(2^128)-valued wires. It is
  a useful contrast: exact distributional checking versus D3's linear-algebra shortcut, which is
  what makes large fields tractable.

### D6. Barthe, Belaïd, Cassiers, Fouque, Grégoire, Standaert: "maskVerif: Automated Verification of Higher-Order Masking in Presence of Physical Defaults", ESORICS 2019
- URLs: https://cryptoexperts.com/maskverif/ (tool page), DOI 10.1007/978-3-030-29959-0_15.
  HAL hal-02404662 was bot-blocked.
- How read: tool page only.
- Techniques: checks t-probing, t-NI and t-SNI, with or without glitches and transitions, on SSA
  pseudo-code or Verilog. It returns a proof or a list of potential attacks. The tool lineage
  runs through D1 and D2.
- Applicability: **medium**. The "proof or attack list" interface is the right UX for a z-lean
  HVZK checker: when the certificate check fails, report the observation set.

### D7. Bloem, Gross, Iusupov, Könighofer, Mangard, Winter: "Formal Verification of Masked Hardware Implementations in the Presence of Glitches", EUROCRYPT 2018 (ePrint 2017/897; the tool known as Rebecca)
- URL: https://eprint.iacr.org/2017/897
- How read: abstract only.
- Techniques: **conservative estimates of Fourier coefficients per gate**, which capture
  statistical dependence on inputs. The implementation is SMT-based, works on netlists and
  localizes flaws.
- Applicability: **low**. It is a Boolean-function (F2) technique and does not transfer to
  large-field affine masking.

### D8. Barthe, Gourjon, Grégoire, Orlt, Paglialonga, Porth: "Masking in Fine-Grained Leakage Models: Construction, Implementation and Verification", TCHES 2021(2) (ePrint 2020/603; the scVerif line)
- URL: https://eprint.iacr.org/2020/603. The TCHES page was bot-blocked.
- How read: abstract only. The abstract page does not name scVerif.
- Techniques: a DSL for assembly implementations **together with user-written fine-grained
  leakage models**. Verification is relative to the declared model.
- Applicability: **low–medium**. The idea that the leakage (observation) model is a parameter of
  the program description maps onto making the *view* a declared lens of the schedule (C2),
  rather than something hard-coded per proof.

### D9. Haagh, Karbyshev, Oechsner, Spitters, Strub: "Computer-aided proofs for multiparty computation with active security", CSF 2018 (ePrint 2018/502, arXiv 1806.07197)
- URLs: https://arxiv.org/abs/1806.07197, https://eprint.iacr.org/2018/502
- How read: abstract only.
- Techniques:
  - Additive and replicated secret sharing are formalized in EasyCrypt and applied to Maurer's
    MPC.
  - **Security reduces to program equivalence.**
  - In the passive case, a **non-interference definition is shown equivalent to the standard
    game-based definition**. For the active case, a new NI notion called "input independence".
- Applicability: **medium**. It confirms that for perfect, masking-based privacy an NI-style
  definition (view independent of honest inputs) is equivalent to simulation-based security.
  So z-lean can state HVZK as "the public view's distribution does not depend on the witness",
  and get a simulator for free by evaluating at a dummy witness. This is often simpler than
  building the simulator explicitly. It works only if the independence holds for every `w` in
  the domain, including non-satisfying ones such as `w = 0`. If the honest prover's
  computations are defined only for valid witnesses (for example, a quotient that exists only
  when the constraints hold), the dummy-witness simulator cannot run and an explicit simulator
  is needed. A second caveat is that Zook's simulator must also output the honest verifier's accept
  bit consistently, which the NI form gives automatically when acceptance is a function of the
  public view.

---

## E. Deriving query/read sets and cost bounds from programs

### E1. Niu, Sterling, Grodin, Harper: "A Cost-Aware Logical Framework" (calf), POPL 2022
- URLs: https://arxiv.org/abs/2107.04663, PDF https://cpv.au.dk/pdfs/2022-popl-costaware-final.pdf
  (author copy)
- How read: partial (PDF via pdftotext, §§1–2).
- Techniques:
  1. Cost is an **effect** `step^c(e)` with `step^0(e) = e`, `step^c(step^d(e)) =
     step^{c+d}(e)`, `bindstep : bind(step^c e; f) = step^c(bind(e; f))` and `lamstep`.
  2. **Cost bounds are internal equations**:
     `hasCost(A, e, c) := Σ a : A. e = step^c(ret a)`.
  3. Under the extensional phase ¶E, `step` is silent. This **noninterference** means
     input/output behaviour cannot depend on cost. The development is in Agda.
- Applicability: **medium**. It is a clean model for the read-set interpretation. Count each
  oracle read as `step`, and the noninterference property says instrumenting the verifier for
  reads does not change its decision. In Lean the cheaper realization is a `WriterT (List
  Cell)` or VCVio `IsQueryBound` (C3). The transferable lemmas are `bindstep` (costs add over
  `bind`) and the erasure theorem.

### E2. Barbosa, Barthe, Grégoire, Koutsos, Strub: "Mechanized Proofs of Adversarial Complexity and Application to Universal Composability", CCS 2021; ACM TOPS 26(3) 2023
- URL: https://api.crossref.org/works/10.1145/3589962 (journal metadata and abstract). The HAL
  copy had an expired certificate and the CORE copy returned 403.
- How read: abstract only.
- Techniques: a **Hoare logic for execution time and oracle calls** on EasyCrypt's module
  system, proved sound against a newly given full semantics of modules. It supports
  existential quantification over adversaries in a complexity class and composition statements
  in simulation-based frameworks.
- Applicability: **medium**. Zook's query bound is a property of an honest, fixed verifier,
  not of an abstract adversary, so the full machinery is unnecessary. The **per-oracle call
  counts composed by a program logic** are what z-lean needs. C3 already provides this in Lean.

### E3. Canetti, Stoughton, Varia: "EasyUC: Using EasyCrypt to Mechanize Proofs of Universally Composable Security", CSF 2019
- URL: https://par.nsf.gov/servlets/purl/10095463 (the PDF served at that URL is EasyUC)
- How read: abstract and first page (PDF via pdftotext).
- Techniques: mechanizes in EasyCrypt the sequence protocol/ideal functionality → simulator +
  validity → UC composition. The example is a one-time pad with a DH key.
- Applicability: **low**. IPDL (C4) reports that EasyUC relies on hand-written bisimulations,
  which a fixed-schedule library should avoid.

---

## Cross-cutting observations

1. **Nobody has done exactly this, but every piece exists separately.**
   - Choreography/EPP work derives per-party programs and proves global ⇔ local (B5, B6, B8–B10),
     but it ignores randomness and security.
   - The one choreography paper that derives simulators (B11) is not mechanized.
   - Probabilistic choreographies (B12) are not about security.
   - Masking checkers (D1–D8) decide simulability but are external tools, not proof-assistant
     libraries.
   - ZK compilers (A1, A2, A5) generate protocols plus proofs, but for Σ-protocols / MitH and
     not with derived read sets.

   The novelty for z-lean is in combining them, not in any one technique.
2. **Fixed public schedules make EPP cheap.** The measured cost of EPP in the literature
   (2550 lines for merging plus 4960 for EPP in B6, half the Kalas effort on confluence in B5,
   40k Lean lines in B10) comes from private branching, asynchrony and recursion. B9 shows that
   without them projection is a structural fold with one sequencing lemma.
3. **Interpretation-as-handler is the unifying mechanism.** HasChor's `epp`, Shen–Kuper's
   handlers, ITrees' `interp`, VCVio's `simulateQ` and tagless instances are all the same idea.
   The proof-relevant part is the monad-morphism law (`simulateQ_bind`, `interp_bind`): a
   property of the interpreted schedule reduces to per-constructor obligations.
4. **Zook's HVZK obligation is a linear-algebra fact.** Over large fields, the Belaïd/Bordes–
   Karpman criterion (D3) is complete and has a checkable certificate (`B S = A`). IPDL (C4)
   supplies the equational rules for using it inside a protocol proof, and D2 supplies the
   composition discipline across rounds.
5. **The simulator can often be eliminated rather than derived** (D9). If HVZK is stated as
   "the public-view distribution is witness-independent", the simulator is the honest run at a
   dummy witness, and no separate simulator description exists to keep in sync.

---

## Ranked: the 10 most transferable techniques, as z-lean components

1. **`ZSchedule`: a protocol as `FreeM` over a role-tagged polynomial functor**, with positions
   `message | challenge | oracleRead | maskSample | stateUpdate` and a `Lens P rolePoly`
   assigning owners (P, V, sampler). Control flow may depend only on public values, so the
   continuation of a challenge or public message is the only branching (B9 `bcast`). Sources:
   ArkLib interaction layer (C2), HasChor (B1), Böhler et al. (B9). Mirror ArkLib's shape so it
   can be upstreamed.
2. **`ZSchedule.project` with a definitional sequencing law**: `project (s₁ ++ s₂) r = project
   s₁ r ++ project s₂ r` as `@[simp]`/rfl. Party strategy *types* (`Prover l s`) and verifier
   *views* (fibres `View s p`) are computed from the schedule, so the "descriptions agree"
   theorems become definitional. Sources: B9 Lemma 3.2, Zooid smart constructors (B8), ArkLib
   `View`/`toView` (C2). Cost warning from B6/B10: never admit private branching.
3. **`ZSchedule.interp` as handler, with monad-morphism laws** (`interp_bind`, `interp_pure`
   as `@[simp, grind =]`). Prover, verifier, simulator, read logger and committed verifier
   are five handlers over one schedule, and properties are proved by per-constructor
   obligations. Add a heterogeneous relational equivalence (ITrees `eutt r`) for prover-vs-
   simulator view agreement. Sources: ITrees (C1), VCVio `simulateQ` (C3), Shen–Kuper (B2).
4. **`AffineView.uniform_of_cert`**: for `view = A·w + B·ρ + c` with ρ uniform over a finite
   field, `(∃ S, B S = A) → view distribution independent of w`, plus the converse when
   #K > d + 1. The per-instance certificate S is checked by `decide` or structurally from the
   mask layout. Sources: Belaïd et al. Cond. 3.2 via Bordes–Karpman (D3), IPDL's one-time-pad
   rule (C4).
5. **Simulator = public projection under information-flow labels**: tag each schedule node
   `public | secret | mask`. The derived simulator is the projection onto public nodes with
   masked messages resampled, and its type admits only public inputs (IPDL `Δ ⊢ Sim : I → O`).
   Sources: Acay et al. (B11), IPDL (C4), HasChor located values (B1). Alternative per D9:
   state HVZK as witness-independence of the public view and take the honest run at a dummy
   witness as simulator. This holds only if the prover is total on non-satisfying witnesses.
6. **Claim-chain Hoare logic over the global schedule**: semantic triples `⊢{P} s {Q}` on
   global state, with per-constructor rules (Hoare-Com transports the precondition through the
   receiver update, and Hoare-Bcast quantifies over the broadcast value). Extend the challenge
   rule with an RBR error term, which yields W02's `roundStep_of_local` as a derived rule.
   Sources: Böhler et al. (B9), ArkLib RBR state functions (`lean_frameworks.md` §1).
7. **Read-set and query-bound interpretation**: `reads s chal : List Cell` computed from the
   schedule, together with `IsQueryBound (interp verifierHandler s) q`, proved compositionally
   by `isQueryBound_bind`. An erasure lemma says logging reads does not change the decision.
   Sources: VCVio `IsQueryBound` (C3), calf `hasCost`/`bindstep` and noninterference (E1),
   Barbosa et al. (E2).
8. **Round-level composable privacy (an SNI analogue)**: each round gadget is proved to leak
   only its declared public outputs given masks fresh to that round. A composition lemma then
   lifts round privacy to schedule HVZK, with no global re-check. Sources: Barthe et al. CCS
   2016 NI/SNI (D2), with SNI ∘ NI = SNI (D3 slides).
9. **Committed verifier by handler substitution plus a one-time refinement theorem**: replace
   the oracle-read handler by "open + check Merkle path". Prove once that, on honest openings,
   the substituted handler is equivalent to the oracle handler (`simulateQ` congruence), and
   reduce binding to collisions. The same per-party ITree-spec plus linear-token idea links the
   Rust crate. Sources: VCVio (C3), OwlC (A8), Kalas' static-versus-dynamic split (B5).
10. **Prove-once, instantiate-by-certificate**: generic HVZK, completeness, soundness and query
    theorems quantified over all `ZSchedule`s satisfying interface laws (CryptHOL locales,
    EasyCrypt theory cloning). Each instance discharges only small certificates (mask cover S,
    degree bounds, index arithmetic) by `decide`/`rfl`/`omega`. Sources: CryptHOL Σ-protocols
    (A4), MitH in EasyCrypt (A5, simulator assembled from component simulators), ZKCrypt
    verified-plus-certifying (A1), Kalas (B5).

Honourable mentions:
- Pirouette's local-language-as-parameter interface (B4), for making the schedule generic over
  the round algebra.
- Carbone–Veschetti's owner-located probabilistic choice with the probability-preserving
  projection theorem (B12), as the semantic model for challenge nodes.
- IronMask's minimal-simulation-set diagnostic (D4), and maskVerif's proof-or-attack output
  (D6), as the UX for a failed HVZK certificate.
