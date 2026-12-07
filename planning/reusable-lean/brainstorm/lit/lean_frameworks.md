# Literature and code survey: Lean / dependent-type frameworks for IOPs, SNARKs and cryptography

Surveyed 2026-12-04 for the z-lean reusable-library brainstorm. The question was which concrete
techniques make a proof about a ZK IOP short and modular, so that the next client after Zook
(sumcheck/zero-check, RS codes with folding and code switching, small-mask HVZK at error 0, RBR
knowledge soundness with a named extractor, claim chain, exact simulator, unique decoding) costs
little to write and to audit.

**How sources were read.** "code" means I read the Lean/Isabelle source. "full doc" means I read
the whole design document. "abstract only" means only the abstract page. ePrint PDFs were not
fetched (they return 403). Every URL below was fetched or cloned on 2026-12-04.

**Important version note on ArkLib.** The local clone `/Users/zitek/Documents/GitHub/ArkLib` is at
`263def1fb` (2026-02-11), which is stale. At that commit the sumcheck single-round RBR-KS, the
binary `append_rbrSoundness` and `append_rbrKnowledgeSoundness`, and `StateFunction.append` are
all `sorry`. That is 139 sorries in `OracleReduction/` and 25 in `ProofSystem/Sumcheck/`.
Upstream `main` at `c2a741be` (2026-12-04, Lean v4.36.0), shallow-cloned read-only into the
scratchpad, is about 480k Lean lines. Its README and `docs/design/00-current-status.md` state
that it has no `sorryAx` dependency, enforced by `lake exe axiomsweep --check`. My grep found 9
textual `sorry` tokens in comments and docs. Line counts below come from `main` unless marked
"Feb clone". **Any z-lean decision that cites ArkLib should cite `main`, not the local clone.**

**What Zook already uses.** Zook's `lakefile.toml` already requires ArkLib at `51a35e41`
(2026-11-17), CompPoly at `a1ac8925`, and z-lean. Its manifest also pulls in VCVio and PolyFun.
Zook imports only ArkLib *data* modules: `CodingTheory.ReedSolomon`, `BerlekampWelch`,
`ProximityGap.BCIKS20.EpsCa`, `ProximityGenerator.Interleaving`, `MvPolynomial.Multilinear`,
`ConstraintSystem.R1CS` and `Spartan.Algebra.Layout`. It also imports one VCVio module,
`SampleableType.Measure`. It imports **no** ArkLib `OracleReduction`/`Interactive` framework
module. Adopting the ArkLib framework techniques below would therefore add no new dependency,
only a toolchain question (ArkLib `main` is on v4.36.0).

---

## 1. ArkLib, legacy layer (`ArkLib/OracleReduction/`)

- Citation: Verified-zkEVM/ArkLib, "Formally Verified Arguments of Knowledge in Lean". Main
  author of the framework is Quang Dao, with many contributors (Chung Thai Nguyen, Alexander
  Hicks, Tobias Rothmann, and others).
- URL: https://github.com/Verified-zkEVM/ArkLib (blueprint: https://verified-zkevm.github.io/ArkLib/)
- How read: code at both commits, plus `docs/wiki/sequential-composition.md`,
  `docs/design/legacy-layer-limitations.md` and `ROADMAP.md` (full doc). No standalone ArkLib
  paper was found; the blueprint is the paper-like artifact.
- Concrete techniques:
  1. **Protocol as data.** `ProtocolSpec n` holds a direction (`P_to_V`/`V_to_P`) and a type for
     each round index. `Transcript m pSpec` is a partial transcript and `ChallengeIdx` indexes the
     challenge rounds. Errors are functions `pSpec.ChallengeIdx → ℝ≥0`.
  2. **State function as a structure with three laws.** `Verifier.StateFunction` carries `toFun`
     plus `toFun_empty` (true at the empty transcript iff the statement is in the language),
     `toFun_next` (a prover message cannot flip false to true) and `toFun_full` (false at the full
     transcript implies the verifier never outputs into `langOut`). `KnowledgeStateFunction` adds
     an intermediate-witness family `WitMid : Fin (n+1) → Type` and an `Extractor.RoundByRound`
     with `eqIn`, `extractMid` (backwards one round) and `extractOut`.
  3. **Prover-free RBR definition (on `main`).** `Verifier.rbrSoundness` on `main` quantifies
     over every fixed prefix `transcript : Transcript i.castSucc pSpec` and a fresh `$ᵗ` challenge:
     `Pr[¬S i tr ∧ S (i+1) (tr.concat c)] ≤ ε i`. The prover and the execution semantics are gone
     from the definition (the Feb clone still ran `prover.runToRound`). Execution is handled once,
     in the bridge theorems.
  4. **Persistent bad events (`Security/BadEvents.lean`, 174 lines).** `badEventState langIn bad
     m stmt tr := stmt ∈ langIn ∨ ∃ challenge i < m, bad i stmt (tr.restrict …)`.
     `rbrSoundness_of_badEvents` needs only three things: (a) `hterminal`, meaning no bad event
     and a false statement imply rejection; (b) a per-challenge bound `Pr_c[bad i stmt (tr.concat
     c)] ≤ ε i`, assuming no earlier bad event; (c) the bad predicates themselves. The state-function
     laws come for free.
  5. **Guarded verifier normal form (`Security/Guarded.lean`).** `IsGuardedWith V check out :=
     ∀ stmt tr, V.verify stmt tr = if check stmt tr then pure (out stmt tr) else failure`.
     `GuardedForm` stores `check` and `out` as data. `GuardedForm.append` gives closure under
     composition, with check `check₁ ∧ check₂ (out₁ …)`. `isGuarded_iff_isTotalQueryBound_zero`
     says guarded means no ambient queries. The bridge
     `knowledgeSoundness_of_rbrKnowledgeSoundnessWith_of_guarded` (`GuardedBridges.lean`) turns
     RBR-KS into ordinary KS for every guarded verifier.
  6. **Named-extractor variants.** `rbrKnowledgeSoundnessWith` and `knowledgeSoundnessWith` keep
     the exact `WitMid`, extractor and knowledge state function in the proposition. The
     existential versions are corollaries (`knowledgeSoundness_of_with`).
  7. **Sequential composition.** `Reduction.append` / `seqCompose` over `Fin m`-indexed families
     of statements, witnesses and specs. Errors compose through `Sum.elim ε₁ ε₂ ∘
     ChallengeIdx.sumEquiv.symm` (binary) or `seqComposeChallengeIdxToSigma` (n-ary). On `main`
     the provable versions carry a premise: `append_rbrSoundness_of_pure_first`,
     `append_rbrKnowledgeSoundness_of_guarded_first` and
     `seqCompose_rbrKnowledgeSoundness_of_guarded`. Completeness theorems are chosen from a table
     keyed by verifier form (pure or guarded) and prover factorization (`OutputIsPure`, or a suffix
     that starts with a prover message).
  8. **Context lifting by lenses (`LiftContext/`, about 2.2k lines).** `Statement.Lens` is a
     `PFunctor.Lens` with `proj : Outer → Inner` and `lift : Outer → InnerOut → OuterOut`. There
     are also `Witness.Lens`, `Extractor.Lens` and `OracleContext.Lens`. Lens correctness is a
     class of plain relation implications: `IsComplete` (`proj_complete`, `lift_complete`),
     `IsSound` (`proj_sound`, `lift_sound`) and `IsKnowledgeSound`. `liftContext_*` theorems carry
     completeness, soundness, KS and RBR-KS through a lens.
  9. **Simple round, then lift.** Sumcheck `Spec/SingleRound.lean` defines a `Simple` round whose
     statement is just a target and a polynomial, and proves it once. It then gets round `i` of
     the n-variable protocol through `oCtxLens i`, plus instances `oCtxLens_complete` and
     `extractorLens_rbr_knowledge_soundness`. `Spec/General.lean` then proves full RBR-KS in one
     term: `OracleVerifier.seqCompose_rbrKnowledgeSoundness (V := SingleRound.oracleVerifier …)
     (h := fun i => SingleRound.oracleVerifier_rbrKnowledgeSoundness i)`.
  10. **`LogicStep` (`LogicStep.lean`).** One structure packs a step's `verifierCheck`,
      `verifierOut`, output-oracle embedding or simulation, `honestProverTranscript` and
      `proverOut`, so completeness and RBR lemmas can be stated once per step.
  11. **Output oracles as embedding or simulation** (`OracleOutputEmbedding ⊕
      OracleOutputSimulation`). A "virtual" output oracle is computed from input oracles and
      messages. This is the shape of a code-switching or folded oracle.
- Applicability: **high**. The legacy layer is sorry-free on `main` and already carries five
  complete protocols, and its RBR, guarded and lens vocabulary maps one-to-one onto Zook's claim
  chain and named extractor.

## 2. ArkLib interaction layer (`ArkLib/Interactive/`, 39.3k lines on `main`)

- URL: https://github.com/Verified-zkEVM/ArkLib/tree/main/ArkLib/Interactive ;
  `docs/design/00-current-status.md`, `docs/design/legacy-layer-limitations.md`
- How read: code (headers and main structures of `Security/RoundByRound/*`,
  `Security/Composition/*`, `StageChain.lean`, `Security/ZeroKnowledge.lean`) and design docs
  (full doc).
- Concrete techniques:
  1. **Protocol as a PolyFun free-monad tree.** The rest of the protocol may depend on earlier
     public messages. Provers are focal strategies whose continuations keep private memory, which
     removes the legacy `PrvState : Fin (n+1) → Type` and its `Fin.append`/`dcast` casts. The
     design doc names those casts as the main source of legacy friction.
  2. **Knowledge state function indexed by cursors.** `KnowledgeStateFunction` has
     `Witness stmt pathPrefix history`, `toFun`, `extractRoot`, `extractStep` (backwards one move,
     prover moves included), `extractLeaf`, and three laws: `emptyTranscript`, `proverMove`,
     `fullTranscript`. It follows [BCFW25, Def. 4.1–4.2]. The docstring lists every deviation from
     the paper: one-directional endpoints, no δ, statement-free error, total maps with a dummy
     witness, no time bound.
  3. **Errors that depend on history** (`PrefixError`, `PrefixDraw`), with `OfNodes`
     specializations for node-only errors.
  4. **Composition across a deterministic middle claim.**
     `rbrKnowledgeSoundness_append_of_mid_prefix` covers the case where the suffix statement is
     `mid stmt tr₁`. `KnowledgeStateFunction.append` glues two state functions.
     `LocallyBounded.append` keeps each challenge's error.
  5. **Plan/evidence split for chains** (`StageChain`, 1.1k lines). The plan holds protocols,
     verifiers and draws. `StageChain.Compatibility` holds the boundary certificates. `compose`
     computes the evidence from the plan. `StageChain.Composed` builds chains by
     `cons`/`lift`/`iterate`/`ofFinThen`. Invariant lemmas such as
     `decideWith_accepts_of_deterministic` derive a property of the composite from one hypothesis
     per boundary.
  6. **Composition soundness averaged over the boundary distribution.** The legacy layer needs a
     suffix bound from every oracle state. Here `append_soundness_weighted_ae` integrates the
     suffix error over the actual seam distribution, with an `ε₁ + δ + ε₂` uniform form.
  7. **HVZK API (`Security/ZeroKnowledge.lean`, 146 lines).** `honestVerifierView` is the
     (path, public view) pair taken before the decision. `hvzkWith` is the statement
     `TV(view, sim stmt) ≤ error stmt`. **`hvzk_of_witness_independent`** gives a simulator with
     error 0 from the fact that the view's distribution does not depend on the witness.
     `hvzk_of_uniqueWitness` handles the unique-witness case. `honestVerifierErrorEnvelope`
     handles size-indexed errors.
  8. **Measured extraction.** Operation-count budgets for the backward witness maps
     (`RoundByRound/MeasuredExtraction.lean`). FRI uses this in
     `Fri.Spec.knowledgeSoundnessWithResources_extract`.
  9. **Port with a proved equivalence.** `Sumcheck.run_eq_legacy` and `verifier_agrees` carry
     completeness, soundness, KS and RBR across a program equality between the legacy and new
     verifiers.
- Status caveat (from the doc, Nov 2026): no `ProofSystem/` protocol instantiates the new
  knowledge or state-restoration results yet. The only interaction-layer protocol is Sumcheck,
  whose KS is transferred from the legacy layer.
- Applicability: **medium**. The definitions (history-indexed witness types, ZK-from-witness-
  independence, plan/evidence chains) are the right targets, but no client protocol yet tests the
  layer, and depending on it means taking all of PolyFun and VCVio.

## 3. ArkLib protocol formalizations: size data (`ArkLib/ProofSystem/`, `main`)

- How read: code (file listing and `wc -l`; headline theorems from `ROADMAP.md`).
- Measured sizes (Lean lines, including specs, honest provers and computable bridges):

| Protocol | Lines | Headline result (from ROADMAP) |
|---|---|---|
| Sumcheck, all | 11,755 | legacy: perfect completeness, RBR-KS `deg/|R|`; interaction: soundness `n·deg/|R|`, RBR soundness |
| . legacy `Spec/` | 1,950 | full-protocol RBR-KS is a one-term `seqCompose` application |
| . interaction core | 2,860 | Protocol, Execution, Completeness, Indexed, Soundness, RoundByRound, ... |
| . computable (CompPoly) | 1,916 | computable verifier and honest prover |
| . legacy-equivalence | 1,154 | port faithfulness |
| Sumcheck, Feb clone | 1,286 (25 sorry) | for comparison |
| FRI | 9,194 (2,883 is extractor-cost accounting) | completeness, soundness, RBR soundness, KS with named straightline extractor |
| Batched FRI | 952 | soundness = batching error + FRI error |
| Binary Basefold (Binius) | 19,465 | perfect completeness + RBR-KS + KS |
| FRI-Binius composition | 810 | composition with ring switching |
| Ring switching | 6,663 | completeness + KS, error `bat.error + 2m/|C|` (includes Flock Appendix B packing layouts) |
| Spartan (R1CS, 7 stages) | 3,425 | KS error `(4s+2t+1)/|R|`, executable straightline extractor |
| Plonk | 3,606 | completeness `3n/|F|`, KS `(7n−3)/|F|` |
| STIR components | 1,598 | proximity gap only, no protocol yet |
| Component library | 2,812 | reusable micro-reductions |
| Coding theory (`Data/CodingTheory`) | 152,813 | BCIKS20, AHIV22, Berlekamp–Welch, Guruswami–Sudan, Johnson, list decoding, MCA |

- Concrete techniques:
  1. **Stage-indexed assembly** (`Spartan/Security.lean`). `intermediateWitness : (i : Fin 7) →
     Fin (length i + 1) → Type` and `extractor : (i : Fin 7) → …` are defined by cases over the
     stages, with `Unit` for witness-free stages. The final KS theorem is about 10 lines:
     `knowledgeSoundnessWith_of_rbrKnowledgeSoundnessWith_of_guarded guardedForm kSF rbrKS`, then
     `rw [foldExtractor_eq_straightlineExtractor]`.
  2. **Component library** (`ProofSystem/Component/`). `SendWitness`, `SendClaim`, `SendChallenge`,
     `CheckClaim`, `ReduceClaim`, `RandomQuery`, `RandomEvaluation`, `QuotientZeroTest`,
     `GeneratorBatch`, `NoInteraction`, `DoNothing`. Each has its completeness and (RBR) soundness
     proved, so a protocol is spliced together from them.
  3. **Executable extractor equal to the certified fold.** Prove KS for the extractor folded from
     the stage extractors, then prove it equal to a simple straightline extractor.
- Applicability: **high** as a calibration benchmark. Spartan is R1CS, like the Zook capstone,
  and takes 3.4k lines on top of the framework. Binary Basefold, a char-2 FRI-like protocol, takes
  19.5k lines. Zook's ~25k lines sit in Binius territory, so a Spartan-like 3–6k is a plausible
  target for "the next client".

## 4. ArkLib process documents (`docs/skills/discharge-lemmas.md`, `docs/kb/`, `docs/wiki/`)

- URL: https://github.com/Verified-zkEVM/ArkLib/tree/main/docs
- How read: full doc (`discharge-lemmas.md`, sequential-composition wiki); directory listing for
  `docs/kb`.
- Concrete techniques:
  1. **Freeze the semantics before proving.** Audit the statement against the paper (quantifier
     order, challenge space, escape cases; check non-vacuity), implement every data-bearing
     definition, then record `#check @T` and `#print` of every data definition outside the repo.
     After that only proof bodies may change. A statement may never be strengthened or weakened
     to make a proof go through.
  2. **Rate each gap 1–10 and choose where its lemma lives** before proving.
  3. **Paper knowledge base** (`docs/kb/papers/*.md`, `sources/*/metadata.yml`). Paper-to-Lean
     concordance pages, kept in machine-readable form.
- Applicability: **medium**. These are process techniques rather than proof techniques, but
  they cut auditor cost directly. Zook already follows a similar frozen-spec discipline
  (`TargetsRev2`).

## 5. VCVio (OracleComp)

- Citations:
  - D. Tuma, N. Hopper, "VCVio: A Formally Verified Forking Lemma and Fiat-Shamir Transform, via
    a Flexible and Expressive Oracle Representation", ePrint 2024/1819 (abstract only).
  - D. Tuma, Q. Dao, J. Waters, A. Hicks, N. Hopper, "VCVio: Verified Cryptography in Lean via
    Oracle Effects and Handlers", ePrint 2026/899 (abstract only).
- URL: https://github.com/Verified-zkEVM/VCVio (dtumad/VCV-io redirects here),
  https://eprint.iacr.org/2024/1819 , https://eprint.iacr.org/2026/899
- How read: code (`VCVio/ProgramLogic/Tactics.lean` header, `CryptoFoundations/RoundByRound.lean`
  header, directory listings; about 552k lines including LatticeCrypto and HashSig) and abstracts.
- Concrete techniques:
  1. **`OracleComp spec` is a free monad over the polynomial functor of the oracle spec.**
     `ProbComp` is the special case of uniform-sampling oracles. `simulateQ` runs a computation
     against a `QueryImpl` handler. Caching, logging, reprogramming and seed pre-sampling are
     handler combinators. Rewinding is deterministic transcript replay.
  2. **Measure semantics** (`evalDist`/`𝒟[·]`, `Pr{let x ← c}[p x]`, `=ᵈ`, `discreteTVDist`).
  3. **Program-logic tactics.** Unary: `pvcgen`, `vcstep`, `by_hoare`, `exp_norm`. Relational:
     `rvcstep`, `rvcgen`, `by_equiv` (turns `g₁ =ᵈ g₂` into a coupling goal), `game_trans`,
     `by_dist`, `by_upto bad` (identical-until-bad). `@[vcspec]` registers lemmas and the `?`
     variants suggest replay scripts.
  4. **Round-indexed event games** (`KnowledgeTransitionFamily`, `KnowledgeExtractionFamily`)
     following BGTZ Definition 3.12. Non-alternating schedules are encoded by padding with
     `Unit`.
  5. **Merkle extraction kit** (`CryptoFoundations/MerkleTree/`: `Extractability`,
     `BatchExtractability`, `Salted`, `HashForest`). ArkLib reuses the shared-ROM Merkle
     extraction theorem instead of restating it.
- Applicability: **medium**. Zook's IOP layer is information-theoretic with exact error 0
  HVZK, so most of VCVio's power (ROM, forking) matters only for a BCS/Fiat–Shamir capstone. But
  `by_equiv`/`rvcstep` couplings are the right tool for exact-simulator proofs.

## 6. PolyFun

- URL: https://github.com/Verified-zkEVM/PolyFun
- How read: README (full) via the GitHub API; ArkLib's status doc for how it is used.
- Concrete techniques:
  1. **Interface = polynomial functor `(A, B : A → Type)`.** Programs are `FreeM`; handlers
     interpret them. `TypeTree` protocol trees use decorations, cursors and `Cursor.AppendView`
     (split/join a cursor through an append). `TypeTree.Chain.then` builds finite dependent
     chains.
  2. **One semantic boundary.** A pure suffix factors under any lawful monad, but an effectful
     suffix needs `LawfulCommMonad` (`StateT` does not qualify), so stateful composition threads
     state explicitly.
- Applicability: **low** for z-lean directly. It is foundational plumbing, and Zook's
  fixed-shape protocol does not need dependent protocol trees.

## 7. CompPoly

- URL: https://github.com/Verified-zkEVM/CompPoly (local clone `5cae809`, 2026-05-31; about 52k
  lines; 5 textual `sorry`, all in `Fields/`)
- How read: code (README, `Fields/Binary/*` listing, `Common.lean` header).
- Concrete techniques:
  1. **Computable representation plus `RingEquiv` to Mathlib.** `CPolynomial` ≃+* `Polynomial`;
     `CMvPolynomial n R` ≃+* `MvPolynomial (Fin n) R`; `CMlPolynomial`/`CMlPolynomialEval`
     (coefficient and evaluation forms over `{0,1}^n`). Specs stay in Mathlib types; executable
     code is proved equal to them.
  2. **GF(2^128) (GHASH polynomial), `BF128Ghash/`, about 3.6k lines.** Irreducibility is proved
     by kernel-checkable certificates (`XPowTwoPowModCertificate`,
     `XPowTwoPowGcdCertificate`). `clMul`/`toPoly` connect bit vectors to polynomials over
     `ZMod 2` (`toPoly_clMul`, `toPoly_xor`). There are also binary towers (abstract and
     concrete) and an additive NTT (`AdditiveNTT/`, about 4.8k lines, with a novel-polynomial-basis
     correctness proof).
- Applicability: **high** for Zook specifically. A ready GF(2^128) field with certificate-based
  irreducibility, plus an additive NTT for RS encoding over binary domains, would remove local
  field and encoding plumbing. Zook's lakefile already requires CompPoly (`a1ac8925`), but a grep
  of `Zook/`, `Upstreaming/` and `Review/` found no direct `import CompPoly…`, so these modules
  are available but unused.

## 8. Bosshard, Bootle, Sprenger: "Formal Verification of the Sumcheck Protocol" (Isabelle/HOL, CSF 2024)

- URL: https://arxiv.org/abs/2402.06093 ; AFP https://www.isa-afp.org/entries/Sumcheck_Protocol.html
- How read: arXiv abstract plus AFP entry page plus **full AFP document** (40-page PDF; locale
  definitions read).
- Concrete techniques:
  1. **Locale over an abstract polynomial structure.** `locale multi-variate-polynomial` fixes
     `vars`, `deg`, `eval` and `inst` (partial substitution), with 12 axioms: vars finite/zero/
     add/inst, deg zero/add/inst, eval zero/add/inst, and one **roots** axiom bounding the
     agreement points of two distinct univariate degree-≤d polynomials by d. Sumcheck completeness
     and soundness are proved once over the locale. Concrete multivariate polynomials discharge
     the axioms in a final `unfold_locales`. The paper says tensor-code variants need only a new
     instantiation.
  2. **Generic public-coin proof locale.** `public-coin-proof` fixes `ver0`/`ver1` (a per-round
     verifier step that returns `(ok, next instance, next verifier state)`), and `prove` is
     defined by recursion over the list of rounds. `public-coin-proof-security` assumes
     completeness and soundness with errors and assumptions.
     `public-coin-proof-strong-props` (perfect completeness) is shown to be a sublocale of the
     security locale.
  3. **Sumcheck as an instance of the generic interface** (`sublocale sc: public-coin-proof
     sc-ver0 sc-ver1`). The instance-reduction view, where each round outputs a new instance, is
     the same idea as Zook's claim chain.
- Applicability: **high**. This is the cleanest published example of "prove the round-reduction
  once over an axiomatized algebra, instantiate later". The `roots` axiom is the only
  field-dependent fact, which matches Zook's zero-check over GF(2^128).

## 9. Block, Garreta, Tiwari, Zając: "On Soundness Notions for Interactive Oracle Proofs" (ePrint 2023/1256)

- URL: https://eprint.iacr.org/2023/1256
- How read: abstract only.
- Concrete techniques: generalized RBR soundness and RBR knowledge soundness. Generalized special
  soundness implies generalized RBR soundness. RBR-KS implies special soundness, but not the
  converse. RBR soundness and special unsoundness bound standard soundness from above and below.
  VCVio's `KnowledgeExtractionFamily` formalizes its Definition 3.12.
- Applicability: **medium**. It gives the definitional menu, and the implication lattice says
  which bridges a library should prove once.

## 10. Bünz, Chiesa, Fenzi, Wang: "Linear-Time Accumulation Schemes" (WARP, ePrint 2025/753)

- URL: https://eprint.iacr.org/2025/753
- How read: abstract only, plus ArkLib's paraphrase of Def. 4.1–4.2 in
  `Interactive/Security/RoundByRound/KnowledgeSoundness.lean`.
- Concrete techniques: a straightline extractor based on **erasure correction** rather than
  error-tolerant decoding; a straightline RBR-KS variant; a knowledge state function `KState_δ`
  with a backward extractor `E` per verifier move (as transcribed by ArkLib).
- Applicability: **medium**. The erasure-based extractor fits unique-decoding settings like
  Zook's. The definition is the one ArkLib's new layer adopts.

## 11. Garreta, Mohnblatt, Wagner: "A Simplified Round-by-round Soundness Proof of FRI" (ePrint 2025/1993) and its Lean formalization

- URLs: https://eprint.iacr.org/2025/1993 (abstract only);
  https://github.com/zksecurity/simple-rbr-fri (code); https://blog.zksecurity.xyz/posts/simple-rbr-fri/
  (full post)
- How read: abstract, blog post, code (cloned).
- Size: **4,068 lines** in 8 files, 0 sorry (`Core` 1,127; `State` 738; `QuerySoundness` 703;
  `Completeness` 635; `FoldingSoundness` 476; `Soundness` 268). Standalone Mathlib, no framework.
  Built over about 6 weeks with Aristotle and Claude Code.
- Concrete techniques:
  1. **The state is "no bad event so far".** `FRI_State P f₀ bound T : ℕ → Prop` with
     `FRI_State_monotone`, and separate transition lemmas for the fold and query phases
     (`FRI_State_fold_transition`, `FRI_State_query_transition`, plus `_prob` versions). This is
     the same pattern as ArkLib's `BadEvents`.
  2. **A cited theorem enters as a hypothesis.** `FRI_MCA_Hypothesis` (mutual correlated agreement
     from WHIR) is a `def … : Prop` passed to the main theorem, so the protocol proof does not
     depend on coding-theory progress.
  3. **Honest transcript as a function**, and completeness as "the honest transcript has no bad
     events and passes local checks" (`honest_transcript_no_bad_events`).
- Applicability: **high**. A complete RBR proof of a folding protocol in 4k lines, written as
  bad events plus hypothesis-parametrized coding facts, is close to the target shape for Zook's
  RS/fold component.

## 12. Math Inc.: ZKLinalg, "Certifying the FRI protocol"

- URL: https://github.com/math-inc/ZKLinalg (code)
- How read: code (`ZkLinalg/Main.lean`, 2,095 lines, 0 sorry) and README.
- Concrete techniques:
  1. **Linear-algebra abstraction of codes** following Evans–Angeris (ePrint 2023/1478, cited in
     the README; not fetched). RS codes become subspaces `V_seq i`, folding is a diagonal map
     `D_seq`, and distance is `subspaceDistance`.
  2. **Bundled hypothesis structures** (`FRIDimensionSchedule`, `FRISubspaceStructure`,
     `FRISamplingParams`, `FRIProverData`) keep the main theorem's signature readable.
  3. **Randomness as an abstract probability space.** Uses `(Ω, μ)` with random variables `r_seq`
     and `S_seq` plus uniformity hypotheses (`UniformFin`), instead of a monadic execution. Result:
     error `((3/2)q + k)(1 − d/m) + k·exp(−ηq/n)`.
  4. Produced by an autoformalization agent from a LaTeX blueprint.
- Applicability: **medium**. The bundled-hypothesis and abstract-Ω style are cheap to audit. The
  subspace abstraction is char-agnostic, but the result is not stated as RBR and has no extractor.

## 13. Marmsoler: "Isabelle/STARK: A Formalization of zk-STARK in Isabelle/HOL" (arXiv 2608.01965)

- URL: https://arxiv.org/abs/2608.01965
- How read: abstract only.
- Content: query-bounded soundness for a STARK-style protocol. It combines FRI correlated
  agreement, Merkle authentication, exact modulo-sampler accounting and weighted-path
  amplification. Adaptive randomized Fiat–Shamir transcript producers are linked to a staged
  adversary experiment without changing the verifier. The concrete bound is 2^-137 at 2^20
  oracle calls. No ZK and no knowledge extraction.
- Concrete techniques: keep the original probabilistic verifier unchanged and connect adversary
  models to it by a staged experiment; ship a "checked theorem manifest" (from the abstract).
- Applicability: **low/medium**. It shows end-to-end concrete bounds are feasible. Structuring
  details are not visible from the abstract.

## 14. Clean (zkSecurity; Verified-zkEVM/clean)

- URL: https://github.com/Verified-zkEVM/clean ; https://blog.zksecurity.xyz/posts/clean/
- How read: code (`Circuit/Formal.lean`, `Circuit/Subcircuit.lean`, `doc/proving-guide.md`;
  about 122k lines, 10 textual `sorry`).
- Concrete techniques:
  1. **Specification bundled with the object.** `FormalCircuit F In Out extends FormalCircuitBase
     := { Assumptions, Spec, soundness, completeness }`. `DeterministicFormalCircuit` adds
     `uniqueness`.
  2. **Subcircuit abstraction.** `FormalCircuit.toSubcircuit` exposes only `Assumptions`/`Spec`
     to the parent, so a parent proof never sees child internals (`toSubcircuit_soundness`). The
     proving guide warns: "Do not unfold a child's `Spec` when you plan to apply a generic lemma".
  3. **Auto-param proof fields.** Structure fields default to tactics, for example `elaborated :=
     by first | infer_instance | elaborate_circuit`, and lawfulness fields default to `simp only
     [circuit_norm]; …`, so simple instances need no explicit proof.
  4. **A dedicated simp set and opening tactic** (`circuit_norm`, `circuit_proof_start
     [defs]`), with documented "what (not) to unfold" rules and loop combinators normalized to
     `∀ i < m, …`.
- Applicability: **high** for the interface pattern. "Bundle spec plus proof and expose only the
  spec to the composer" is exactly what a z-lean round or reduction component needs. The
  circuit-level content itself does not transfer.

## 15. zkLean (Galois)

- URL: https://www.galois.com/articles/zklean-a-dsl-for-zk-statement-verification (full article,
  J. Parker, 2026-03-16); repo https://github.com/Ptival/zk-lean (metadata)
- How read: full article; repo metadata only.
- Concrete techniques: a builder monad `ZKBuilder f` over `ZKExpr f`. Specs are Hoare triples in
  `Std.Do`, and compositional proofs use **`mspec`** to apply subcomponent lemmas (Keccak round
  is built from theta, rho_pi, chi and iota lemmas). Circuits are field-polymorphic. The `solveMLE`
  tactic handles MLE lookup tables. LLZK serves as a shared IR.
- Applicability: **low/medium**. `Std.Do`/`mspec` compositional triples could structure
  honest-prover completeness, but zkLean targets circuits, not IOPs.

## 16. LeanZKCircuit (Nethermind)

- URL: https://github.com/NethermindEth/LeanZKCircuit (code; 1,115 lines)
- How read: code listing.
- Concrete techniques: commands (`define_air`, `assign_columns`, `valid_circuit`) generate
  structures, instances and validity lemmas from an AIR description, with
  `subcircuit_isValid` lemmas.
- Applicability: **low**. It shows that command-level code generation can remove instance
  boilerplate.

## 17. Biswas, Dao, Ross, Thaler: "Jolt-QED: Formally Verifying Bytecode Expansions In Lean" (ePrint 2026/2157)

- URL: https://eprint.iacr.org/2026/2157
- How read: abstract only.
- Content: a generator renders Jolt's Rust bytecode expander output as Lean programs; 51 of 58
  are proved equivalent to Sail-derived RISC-V semantics.
- Concrete techniques: generate Lean from the production implementation and prove equivalence
  to a reference spec, per instruction.
- Applicability: **low** for IOP proofs; relevant only to a Rust-to-Lean link for Zook.

## 18. Klaus, Conejero, Tolmach: "A Rust-to-Lean Verification Pipeline with AI Provers" (arXiv 2605.30106)

- URL: https://arxiv.org/abs/2605.30106
- How read: abstract only.
- Content: Charon/Aeneas or Hax extraction, with ArkLib and CompPoly as spec targets and
  Aristotle/Aleph as provers. Applied to Plonky3 FRI folding, field arithmetic, Horner
  evaluation, and RISC Zero Merkle inclusion.
- Concrete technique: the specification library serves as the target of a refinement proof from
  extracted code.
- Applicability: **low/medium**. It shows why z-lean specs should be stated over CompPoly-style
  computable types with a Mathlib equivalence.

## 19. Dziembowski, Fabiański, Micciancio, Stefański: "Game Hopping in Lean" (HOPSCOTCH, arXiv 2608.06261)

- URL: https://arxiv.org/abs/2608.06261 ; https://github.com/ravst/Hopscotch (code, 12.8k lines,
  depends on VCVio)
- How read: abstract and README; code directory listing.
- Concrete techniques: a game-hopping proof is an **explicit formal object** whose constructors
  are the standard hop types. A general soundness theorem interprets the object into a concrete
  advantage bound. State abstraction (adding or forgetting state, eager to lazy sampling) handles
  observational equivalence.
- Applicability: **low/medium**. "Proof as data with one interpreting theorem" is a good pattern
  for a claim chain (a list of reductions with errors and one sum theorem), but HOPSCOTCH targets
  computational indistinguishability.

## 20. SSProve (Coq/Rocq)

- Citation: Haselwarter, Rivas, Van Muylder, Winterhalter, Abate, Sidorenco, Hritcu, Maillard,
  Spitters, "SSProve: A Foundational Framework for Modular Cryptographic Proofs in Coq", CSF 2021
  / TOPLAS 2023, ePrint 2021/397.
- URL: https://eprint.iacr.org/2021/397
- How read: abstract only.
- Concrete techniques: state-separating proofs. Packages are linked and their algebraic laws
  (associativity, interchange) are used for high-level steps, while a probabilistic relational
  logic handles low-level steps. Includes a case study of a Σ-protocol ZK construction with
  concrete bounds for Schnorr.
- Applicability: **low/medium**. Package algebra suits composed simulators, but Zook's simulator
  is exact and per-round, so relational coupling is enough.

## 21. CryptHOL Σ-protocols and commitments (Isabelle/AFP)

- Citation: D. Butler, A. Lochbihler, D. Aspinall, A. Gascón, "Formalising Σ-Protocols and
  Commitment Schemes using CryptHOL", JAR 2020/2021, ePrint 2019/1185; AFP entry
  `Sigma_Commit_Crypto` (Butler, Lochbihler, 2019).
- URL: https://isa-afp.org/entries/Sigma_Commit_Crypto.html
- How read: AFP entry page (abstract and theory list).
- Concrete techniques: game-based security for commitments, and game-based plus simulation-based
  security for Σ-protocols. **A generic construction "commitment from any Σ-protocol" is proved
  once, so instances (Schnorr, Chaum–Pedersen, Okamoto) get it for free.** Compound AND/OR
  Σ-protocols are included.
- Applicability: **medium**. It is the Isabelle precedent for "generic transform proved once over
  an abstract protocol interface", the same move z-lean needs for HVZK of masked rounds.

## 22. Constructive Cryptography in HOL (Isabelle/AFP)

- Citation: Lochbihler, Sefidgar, Basin, Maurer, "Formalizing Constructive Cryptography using
  CryptHOL", CSF 2019; AFP `Constructive_Cryptography` and `Constructive_Cryptography_CM`.
- URL: https://www.isa-afp.org/browser_info/current/AFP/Constructive_Cryptography/outline.pdf
- How read: search-result metadata and AFP outline title only (outline PDF not read).
- Concrete techniques: resources and converters as an abstract random-systems model; composable
  security statements.
- Applicability: **low**. Composability is beyond what an IOP soundness/HVZK library needs.

## 23. Rothmann: polynomial commitments and KZG in Isabelle/CryptHOL (ePrint 2026/1490)

- URL: https://eprint.iacr.org/2026/1490 ; AFP "Polynomial Commitment Schemes" (seen in search
  results only)
- How read: abstract only.
- Concrete techniques: **a reusable abstract PCS definition with games** (correctness, binding,
  hiding, knowledge soundness), instantiated for DL-KZG and batched KZG. Proofs are Shoup-style
  sequences of games. The AGM is formalized.
- Applicability: **low/medium**. The abstract-PCS-plus-games interface is what z-lean's
  `VectorCommitment` already aims at. KZG itself is irrelevant to Zook.

## 24. Firsov, Unruh: "Zero-Knowledge in EasyCrypt" (CSF 2023, ePrint 2022/926)

- URL: https://eprint.iacr.org/2022/926 ; code https://github.com/dfirsov/easycrypt-zk-code (seen
  in search results)
- How read: abstract only.
- Concrete techniques: generic Σ-protocol definitions in computational and information-theoretic
  versions. Soundness, malicious-verifier ZK and PoK are derived from simpler assumptions
  (special soundness, HVZK) with rewinding. Sequential composition is included. The repo
  separates a `generic/` layer from case studies.
- Applicability: **low**. Malicious-verifier ZK and rewinding are outside Zook's HVZK target.

## 25. Barthe, Hedin, Zanella-Béguelin, Grégoire, Heraud: "A Machine-Checked Formalization of Sigma-Protocols" (CertiCrypt/Coq, CSF 2010)

- URL: https://www.microsoft.com/en-us/research/?p=164389
- How read: abstract only.
- Concrete techniques: a comprehensive Σ-protocol theory with relations among security
  properties and general composability theorems, instantiated for concrete protocols.
- Applicability: **low**. It is the historical precedent for "theory first, instances second".

## 26. Interaction Trees (Coq) and Loom (Lean): program-structure foundations

- Citations:
  - Xia, Zakowski, He, Hur, Malecha, Pierce, Zdancewic, "Interaction Trees", POPL 2020,
    arXiv 1906.00046 (abstract only).
  - Gladshtein, Pîrlea, Zhao, Kurin, Sergey, "Foundational Multi-Modal Program Verifiers"
    (Loom), POPL 2026; https://reservoir.lean-lang.org/@verse-lab/Loom (package page read).
- Concrete techniques: ITrees are coinductive free monads whose events are interpreted by
  handlers, with weak-bisimulation equational theory; PolyFun and VCVio are the Lean analogue.
  Loom provides monad-transformer algebras (`MAlgOrdered`, `MAlgLift`) that derive sound WP
  generators automatically. VCVio's `pvcgen` builds on Loom and core `Std.WP`.
- Applicability: **low**. Background for VCVio's tactics; nothing a z-lean client writes directly.

## 27. Polygero (Frigo, shelat), ePrint 2026/2481

- URL: https://eprint.iacr.org/2026/2481
- How read: abstract only (no repository link on the page).
- Content: a Ligero-inspired IOP with polynomial challenges and a new RS proximity gap. **The
  soundness analysis, including the extractor and the recursive composition, and every parameter
  schedule, is machine-checked in Lean.**
- Concrete technique: checking parameter schedules mechanically alongside the proof.
- Applicability: **medium**. It is the closest published Lean analogue of a Ligero/RS IOP with
  an extractor and recursion. Its structure is worth reading once a repo is public.

## 28. Dao, Kominers, Thaler (and Zheng): RS list decoding / MCA beyond Johnson (ePrint 2026/2056) and binary-field counterexamples (ePrint 2026/2424)

- URLs: https://eprint.iacr.org/2026/2056 ; https://eprint.iacr.org/2026/2424
- How read: abstracts only.
- Content: 2026/2056 has list-decoding and MCA bounds with concrete parameters formally verified
  in ArkLib. 2026/2424 shows **beyond-Johnson proximity gaps fail over binary fields with
  additive domains, including the sparse domains used by Flock**. All of it is formally verified
  in Lean, updated to Lean v4.35.0 and current ArkLib.
- Concrete technique: concrete-parameter certificates as Lean theorems.
- Applicability: **medium**. It supports Zook's choice of unique decoding over GF(2^128). The
  results already live in ArkLib's `Data/CodingTheory`, which could supply Zook's
  distance/decoding lemmas.

## 29. Chai, Fan: "FRI Soundness Above the Johnson Bound via Threshold Halving" (ePrint 2026/858)

- URL: https://eprint.iacr.org/2026/858
- How read: abstract only.
- Content: claims unconditional soundness above Johnson for FRI/STIR/WHIR. Only the half-threshold
  correlated-agreement bound is formally verified in Lean.
- Applicability: **low**. It is an example of partial formalization. Treat its claims cautiously.

## 30. Verified zkEVM project (Ethereum Foundation)

- URL: https://verified-zkevm.org/
- How read: landing page only (3 tracks, 42 grants, 90 resources; no project names on that page).
- Context: Verified-zkEVM is the umbrella org for ArkLib, VCVio, CompPoly, PolyFun and Clean. The
  Rust-to-Lean pipeline (entry 18) and zkLean's Jolt work are EF-funded.
- Applicability: **none** as a technique. It matters as the ecosystem z-lean would align with or
  depend on (toolchain: ArkLib `main` is on Lean v4.36.0, Clean releases v4.34.1, Zook v4.35.0).

## 31. Lean Refactor Arena entry (Cheng, arXiv 2611.13011)

- URL: https://arxiv.org/abs/2611.13011
- How read: abstract only.
- Content: compile-gated, agent-driven Lean proof refactoring, using compiler-checked
  programmatic rewrite rules instead of prompt rules. Search results say ArkLib Binius lemmas
  appear as benchmarks, but the abstract does not say so.
- Applicability: **low**. It is evidence that mechanical proof-shrinking passes are a distinct
  lever from library design.

---

## Ranked list: the 10 most transferable techniques for z-lean

Ranked by what they save the *next client* and the *auditor*, not by Zook lines.

1. **RBR soundness from persistent bad events.** Sources: ArkLib
   `Security/BadEvents.rbrSoundness_of_badEvents`, simple-rbr-fri `FRI_State`. The client
   supplies only per-challenge `bad` predicates, a terminal lemma ("no bad event and a false claim
   imply reject"), and a per-challenge probability bound. The state function and its three laws
   come free. Most rounds of a sumcheck/fold IOP fit this shape.
2. **Prover-free RBR definition plus one execution bridge.** Source: ArkLib `main` (`∀ prefix,
   Pr_c[…] ≤ ε i`). Protocol proofs never mention provers or monadic execution. A single library
   theorem connects RBR to soundness and KS.
3. **Guarded-verifier normal form** (`check`, `out` as data; closed under `append`), with the
   bridge `knowledgeSoundness_of_rbrKnowledgeSoundnessWith_of_guarded`. Zook-style verifiers are
   deterministic check-then-output, so this bridge and composition can be proved once in z-lean.
4. **Sequential composition with per-stage error families.** Sources: `seqCompose_rbrKS_of_guarded`,
   `StageChain` with plan/evidence split. The full-protocol theorem becomes one term:
   ArkLib's sumcheck `General.lean` is one `seqCompose` application, and Spartan's 7-stage final
   KS is about 10 lines.
5. **Prove a minimal "simple round" once, then lift it by lenses.** Source: ArkLib
   `LiftContext`: `Statement/Witness/Extractor.Lens` with `IsSound`/`IsComplete`/
   `IsKnowledgeSound` classes. The lens obligations are plain relation implications. The same
   round theorem serves every round and every protocol that embeds it.
6. **Axiomatized algebra interface for the round reduction.** Sources: the Bosshard–Bootle–
   Sprenger locale with 12 axioms (one of them a roots bound); ArkLib `protocolOn`/`verifierOn`,
   generic in the message carrier and its evaluation. Sumcheck/zero-check soundness is proved over
   the interface and instantiated per field or packing (GF(2^128), tensor codes).
7. **Spec bundled with proof; the composer sees only the spec.** Sources: Clean `FormalCircuit` /
   `toSubcircuit`, ArkLib `Component/` and `LogicStep`. Auto-param tactic defaults fill trivial
   fields, and a component simp set plus an opening tactic standardize the proof surface.
8. **Cited results and side conditions as bundled hypotheses.** Sources: simple-rbr-fri
   `FRI_MCA_Hypothesis`, ZKLinalg `FRISubspaceStructure`/`FRISamplingParams`. Protocol proofs stay
   independent of coding-theory work, and auditors see every assumption in one structure.
9. **Exact HVZK from witness-independence of the view.** Source: ArkLib
   `hvzk_of_witness_independent` / `hvzk_of_uniqueWitness`, discharged with VCVio relational steps
   (`by_equiv`, `rvcstep`, `game_trans`). An error-0 simulator then reduces to per-round
   equalities in distribution.
10. **Named extractor carried in the type, existential as a corollary.** Sources: ArkLib
    `rbrKnowledgeSoundnessWith`/`knowledgeSoundnessWith`, Spartan's stage-indexed
    `intermediateWitness : Fin 7 → …` with `Unit` for witness-free stages, and
    `foldExtractor_eq_straightlineExtractor`. This matches Zook's named-extractor requirement
    without restating KS per protocol.

Runners-up: freeze-semantics/statement-audit workflow (ArkLib `discharge-lemmas`); output
oracles as embedding ⊕ simulation for virtual (code-switched or folded) oracles; port-with-
equivalence (`run_eq_legacy`); GF(2^128) with certificate-checked irreducibility and an additive
NTT from CompPoly; history-dependent `PrefixError`; proof-as-data with one interpreting theorem
(HOPSCOTCH).
