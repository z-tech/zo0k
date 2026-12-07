# Literature: cryptographic proof assistants and modular security theory

Scope: (a) frameworks and proof assistants for cryptographic proofs, and (b) modular
security theory whose structure can be mirrored in a proof library. Goal: concrete
mechanisms that make the *next* IOP proof cheap in z-lean. Zook is the first client.

Compiled 2026-12-04. Every source below was fetched. "How read" says exactly what was
read. "Abstract only" means no claim beyond the abstract is made. eprint PDFs were not
fetched (HTTP 403 policy). Where an open copy was available (NSF, CMU, arXiv HTML,
GitHub source), it is named.

Applicability scale: **high** means a z-lean component should copy the mechanism,
**medium** means the idea transfers but needs adaptation or is partly covered,
**low** means it mostly helps other proof styles, and **none** means it does not apply.

---

## Part A: proof assistants and frameworks

### A1. SSProve (Coq/Rocq)
- **Citation:** Haselwarter, Rivas, Van Muylder, Winterhalter, Abate, Sidorenco, Hritcu,
  Maillard, Spitters. "SSProve: A Foundational Framework for Modular Cryptographic Proofs
  in Coq." ACM TOPLAS (DOI 10.1145/3594735); ePrint 2021/397.
- **URLs:** https://eprint.iacr.org/2021/397 , https://github.com/SSProve/ssprove
- **How read:** ePrint abstract. GitHub README and DOC listing of lemma names. Declaration
  list of `theories/Crypt/examples/SigmaProtocol.v` (874 lines), fetched with the GitHub API.
- **Techniques:**
  - *Package algebra.* `package I E` has import interface I and export interface E.
    `link` is sequential composition and `par` is parallel composition. Laws: `link_assoc`
    (holds even for ill-formed packages), `link_id`/`id_link`, `par_commut` (needs disjoint
    signatures), `par_assoc`, and the **interchange law**
    `(p1 ∘ p3) || (p2 ∘ p4) = (p1 || p2) ∘ (p3 || p4)`.
  - *Advantage calculus.* `Advantage_triangle` and `Advantage_link`. The second moves the
    "rest of the game" into the adversary, which is the SSP reduction step.
  - *Perfect hops.* `eq_upto_inv_perf_ind` proves perfect indistinguishability of two
    packages up to a state invariant. A relational program logic (`pkg_rhl.v`) supplies
    `rbind_rule`, `rswap_rule`, `r_uniform_bij` (couple two uniform samples through a
    bijection), `r_dead_sample`, `r_const_sample`, state rules (`r_put_get`, …) and
    `for_loop_rule`.
  - *Sigma protocols as a module functor.* `Module Type SigmaProtocolParams/Algorithms`
    takes types plus `Commit/Response/Verify/Simulate/Extractor`. Generic `SHVZK_real` and
    `SHVZK_ideal` packages are defined, with `ɛ_SHVZK A := AdvantageE SHVZK_real SHVZK_ideal A`.
    The commitment-from-Σ construction is proved once, and Schnorr gets
    `schnorr_com_hiding/binding` (advantage 0).
- **Applicability: high for the relational rules, medium for the package algebra.** Zook's
  HVZK is "error 0, exact simulator". This is exactly `eq_upto_inv_perf_ind` plus
  `r_uniform_bij`, `r_dead_sample` and `rswap`. The package algebra matters less, because
  an IOP is not an oracle-calling stack of stateful packages. `Advantage_link` has no IOP
  analogue beyond plain function composition.
- **Proof size:** none published in the sources read.

### A2. Nominal SSProve
- **Citation:** Larsen, Schürmann. "Nominal State-Separating Proofs." CSF 2025; ePrint 2025/598.
- **URLs:** https://eprint.iacr.org/2025/598 , https://iacr.org/news/item/25434
- **How read:** abstract only.
- **Techniques:** nominal sets (name permutation) for state separation, so disjointness
  side conditions on package locations are discharged by freshness rather than by hand.
  The abstract claims proofs become "more concise", with no figures.
- **Applicability: low.** Zook has no shared mutable state between rounds. The lesson is
  general: side conditions about disjoint state or locations are a main cost in SSProve,
  and representing state as a pure transcript avoids them.
- **Proof size:** qualitative claim only.

### A3. State-separating proofs (paper methodology)
- **Citation:** Brzuska, Delignat-Lavaud, Fournet, Kohbrok, Kohlweiss. "State Separation for
  Code-Based Game-Playing Proofs." ASIACRYPT 2018; ePrint 2018/306 (rev. 2023).
- **URL:** https://eprint.iacr.org/2018/306
- **How read:** abstract only.
- **Techniques:** split games into packages. Replace real packages with ideal ones one at
  a time, and let the remaining packages form the reduction. "Perfect reduction steps"
  are emulations that a proof assistant can discharge mechanically. The paper treats a
  hybrid argument for self-composition and keying/keyed composition.
- **Applicability: medium.** "Replace one component by its ideal version, with everything
  else as context" is the right shape for a round-by-round simulator hybrid. Round i real
  becomes round i simulated, and the other rounds are a fixed context.
- **Proof size:** none.

### A4. CryptHOL (Isabelle/HOL)
- **Citation:** Basin, Lochbihler, Sefidgar. "CryptHOL: Game-based Proofs in Higher-order
  Logic." J. Cryptology 2020; ePrint 2017/753. AFP entry: Lochbihler, "CryptHOL", 2017.
- **URLs:** https://eprint.iacr.org/2017/753 , https://www.isa-afp.org/entries/CryptHOL.html ,
  https://www.isa-afp.org/browser_info/current/AFP/CryptHOL/Computational_Model.html ,
  https://www.isa-afp.org/browser_info/current/AFP/CryptHOL/GPV_Bisim.html
- **How read:** ePrint abstract. AFP entry page with the theory list. First ~100k
  characters of the `Computational_Model` and `GPV_Bisim` theory pages.
- **Techniques:**
  - *Shallow embedding* over sub-probability mass functions (`spmf`) and a codatatype of
    generative probabilistic values (GPVs) for oracle-interacting programs. Relational
    parametricity drives proof automation.
  - *Oracle combinators with closure lemmas.* `⊕O` (`plus_oracle`), `parallel_oracle`,
    `extend_state_oracle` (`†`) and `lift_state_oracle` come with lemma families:
    `lossless_plus_oracleI`, `WT_plus_oracle_iff`, `callee_invariant_plus_oracle` (an
    invariant holds for `left ⊕O right` iff it holds for each side),
    `parallel_oracle_conv_plus_oracle`, and an `interaction_bound` attribute for
    composing query bounds.
  - *Oracle bisimulation.* `exec_gpv_oracle_bisim`: if the oracles' outputs are related by
    `rel_spmf` under a state relation X, then the executions are related.
  - *Identical-until-bad.* `exec_gpv_oracle_bisim_bad_plossless`,
    `exec_gpv_oracle_bisim_bad'` and `exec_gpv_oracle_bisim_bad_invariant` take a joint
    invariant `if bad2 s2 then X_bad else X`, `bad1 = bad2`, sticky bad (as a
    `callee_invariant`) and losslessness after bad. They are proved by a joint
    `exec_until_bad` partial function, with fixpoint induction.
- **Applicability: medium-high.** The closure-lemma families are the pattern z-lean needs
  for "lossless / well-typed / query-bounded / invariant-preserving" side conditions:
  prove each combinator once and register it as a simp or attribute rule.
  Identical-until-bad is the generic tool for coupling an honest run with a run in which
  a bad challenge was hit.
- **Proof size:** none in pages read.

### A5. Σ-protocols and commitments in CryptHOL (AFP `Sigma_Commit_Crypto`)
- **Citation:** Butler, Lochbihler, Aspinall, Gascón. "Formalising Σ-Protocols and Commitment
  Schemes using CryptHOL." J. Automated Reasoning 2020; ePrint 2019/1185. AFP entry by
  Butler and Lochbihler, 2019.
- **URLs:** https://eprint.iacr.org/2019/1185 , https://www.isa-afp.org/entries/Sigma_Commit_Crypto.html ,
  https://www.isa-afp.org/browser_info/current/AFP/Sigma_Commit_Crypto/Sigma_Protocols.html
- **How read:** ePrint abstract, the AFP entry page, and the full `Sigma_Protocols` theory page.
- **Techniques:**
  - *Locale `Σ_protocols_base`* with parameters `init`, `response`, `check`, `Rel`,
    `S_raw` (the simulator), `𝒜ss` (the special-soundness extractor), `challenge_space`
    and `valid_pub`. Its only assumption is `Domain Rel ⊆ valid_pub`.
  - *HVZK is an equation of distributions:*
    `HVZK ≡ (∀e∈challenge_space. ∀(h,w)∈Rel. R h w e = S h e) ∧ (∀h∈valid_pub. ∀(a,z)∈set_spmf (S_raw h e). check h a e z)`.
    The real view `R` is a `do`-block. The simulator `S` is `map_spmf` of `S_raw`.
    `Σ_protocol ≡ completeness ∧ special_soundness ∧ HVZK`.
  - *Generic constructions as locales that extend the base.* `Σ_protocols_to_commitments`
    adds a generator G. It proves `perfect_hiding` (advantage 0) and
    `bind_advantage ≤ rel_advantage (adversary 𝒜)` once, and registers
    `sublocale abstract_com: abstract_commitment …`. In the authors' words, every
    instance (Schnorr, Chaum–Pedersen, Okamoto) gets these proofs "for free".
  - Compound AND/OR theories (`Sigma_AND`, `Sigma_OR`) are separate theories over the
    same locale.
- **Applicability: high.** This is the cleanest pattern for "HVZK error 0, exact
  simulator": state HVZK as distribution equality per challenge and per accepting
  simulator output. Generic constructions are locales over the abstract interface, so
  instances inherit them by `interpretation`/`sublocale`. In Lean the equivalent is a
  structure plus theorems taking the structure as an argument.
- **Proof size:** not given on pages read.

### A6. Simulation-based MPC proofs in CryptHOL ("How to Simulate It in Isabelle")
- **Citation:** Butler, Aspinall, Gascón. "How to Simulate It in Isabelle: Towards Formal
  Proof for Secure Multi-Party Computation." ITP 2017; arXiv:1805.12482.
- **URLs:** https://arxiv.org/abs/1805.12482 , https://ar5iv.labs.arxiv.org/html/1805.12482
- **How read:** abstract and full ar5iv HTML.
- **Techniques:**
  - Perfect security is stated as `S1 x y = R1 x y`, an equality of spmfs between
    simulator and real view.
  - *One-time-pad lemma (Lemma 1):* if f is a bijection on `{..<q}`, then
    `map_spmf f (sample_uniform q) = sample_uniform q`. There is a weaker sufficient
    condition `f ` {..<q} ⊆ {..<q}` via `endo_inj_surj`. Instances (Lemma 2) cover shifts
    `(y ± b) mod q` and the group version `map (λx. g^x ⊗ c) = map (λx. g^x)`.
  - *Monad normalisation:* bind commutativity, `bind_spmf_const` (drop an unused lossless
    sample) and `map = bind ∘ return`. The real view is rewritten step by step until only
    the relations that the simulator also satisfies remain.
- **Applicability: high.** The HVZK of masked sumcheck/zero-check rounds over GF(2^128) is
  an instance of the same template: masks are uniform, the masked message is
  `mask + f(secret)`, and translation by a constant is a bijection of the additive group.
  The whole simulator proof reduces to "the uniform law is invariant under bijection",
  plus dropping and swapping samples.
- **Proof size:** none reported.

### A7. Constructive Cryptography in HOL (AFP)
- **Citation:** Lochbihler, Sefidgar. "Constructive Cryptography in HOL." AFP, Dec 2018.
  Paper: Lochbihler, Sefidgar, Basin, Maurer, "Formalizing Constructive Cryptography using
  CryptHOL", CSF 2019. Not fetched.
- **URL:** https://devel.isa-afp.org/entries/Constructive_Cryptography.html
- **How read:** AFP entry page (abstract and theory list) only.
- **Techniques:** an abstract model of random systems with "proof rules about their
  composition and equality". The theories are `Resource`, `Converter`, `Converter_Rewrite`,
  `Random_System`, `Distinguisher`, `Wiring` and `System_Construction`. The theory names
  suggest a converter rewriting algebra, but the rules themselves were not read.
- **Applicability: low.** This is composable simulation for resources. Zook needs only
  standalone HVZK.
- **Proof size:** none.

### A8. FCF: Foundational Cryptography Framework (Coq)
- **Citation:** Petcher, Morrisett. "The Foundational Cryptography Framework." POST 2015;
  arXiv:1410.3735.
- **URL:** https://arxiv.org/abs/1410.3735
- **How read:** abstract only.
- **Techniques:** a probabilistic programming language with a library of tactics and
  definitions in Coq. It gives concrete and asymptotic bounds.
- **Applicability: low.** This is a historical precursor, and its ideas are subsumed by
  VCVio in Lean.
- **Proof size:** none.

### A9. CertiCrypt (Coq)
- **Citation:** Barthe, Grégoire, Zanella-Béguelin. "Formal Certification of Code-Based
  Cryptographic Proofs." POPL 2009.
- **URL:** https://www.microsoft.com/en-us/research/?p=164391
- **How read:** abstract only.
- **Techniques:** relational Hoare logic (pRHL), observational equivalence, *verified
  program transformations* and reasoning about failure events. Case studies: OAEP and FDH.
- **Applicability: medium (as a lineage).** It is the origin of pRHL. Its lesson is that
  certified transformations (inline, swap, dead code) are reusable "free hops".
- **Proof size:** none in the abstract.

### A10. EasyCrypt standard library (hybrids, lazy/eager RO, plug-and-pray, averaging)
- **Citation:** EasyCrypt, https://github.com/EasyCrypt/easycrypt (theories as of 2026-12).
  Tactic list at https://www.easycrypt.info/ec-tactics/.
- **How read:** the source files `theories/crypto/GlobalHybrid.ec`,
  `theories/encryption/Hybrid.ec`, `theories/crypto/PROM.ec`,
  `theories/modules/PlugAndPray.eca` and `theories/encryption/Means.ec`, fetched with the
  GitHub API. The tactic page lists syntax only. Rule shapes were not available there.
- **Techniques (verbatim lemma shapes):**
  - `hybrid_gen`:
    `1 <= n => (∀i, 1 <= i < n => |Pr[M.main(x,i)] - Pr[M.main(x,i+1)]| <= p i) => |Pr[M.main(x,1)] - Pr[M.main(x,n)]| <= Σ_{i=1}^{n-1} p i`.
    `hybrid_simp` is the constant-p case, `(n-1)·p`. The module type `HYBRID` has
    `main(x, i)`, so the game is indexed by the hybrid number.
  - `Hybrid` (oracle version): `Pr[Ln] - Pr[Rn] = q · (Pr[Ln(HybGame)] - Pr[Rn(HybGame)])`
    with query counting. This is the "random hybrid index" form.
  - `PROM.ec`: `RO_FRO_D` (lazy RO ≈ "full" RO for any distinguisher) and
    `eager_get/set/rem/sample`. These are eager-resampling commutation lemmas of the form
    `eager [RRO.resample();, FRO.get ~ RRO.get, RRO.resample(); : …]`.
  - `PlugAndPray.PBound`: `(1/card) · Pr[G : φ] = Pr[Guess(G) : φ ∧ guess = ψ]`.
  - `Means.Mean`:
    `Pr[Rand(A) : ev] = Σ_{v∈supp d} mu1 d v · Pr[A.work(v) : ev v]`. This is conditioning
    on a sampled value.
  - The tactic list includes `byequiv`, `byupto`, `fel` (failure event lemma), `eager`,
    `swap`, `rnd`, `sim`, `transitivity` and `rewrite equiv`.
- **Applicability: high for `hybrid_gen` and `Mean`, medium for PROM.** `hybrid_gen` is
  a dozen-line generic lemma that every client otherwise re-proves. `Mean` is the
  "condition on the challenge, then bound per value" step used in every RBR flip bound.
  Zook's "conditioning" component appears to be this. Eager/lazy RO matters only once
  Fiat–Shamir is in scope.
- **Proof size:** `GlobalHybrid.ec` is 200 lines, `Hybrid.ec` 653, `PROM.ec` 1046,
  `PlugAndPray.eca` 63 and `Means.ec` 98. These are one-time library costs.

### A11. Zero-Knowledge in EasyCrypt (generic Σ-protocol theory)
- **Citation:** Firsov, Unruh. "Zero-Knowledge in EasyCrypt." CSF 2023; ePrint 2022/926.
  Code: https://github.com/dfirsov/easycrypt-zk-code
- **URLs:** https://eprint.iacr.org/2022/926 ,
  https://raw.githubusercontent.com/dfirsov/easycrypt-zk-code/master/MANUAL.md
- **How read:** ePrint abstract, repo README and the full MANUAL.md.
- **Techniques:**
  - *Generic theory plus cloning with an explicit obligation list.* The user clones
    `GenericSigmaProtocol` with types (`statement, commitment, witness, response, challenge`)
    and operators (`challenge_set, verify_transcript, soundness_relation,
    completeness_relation, zk_relation`). They then write `HP` (the honest prover) and
    `Sim1` (a one-shot simulator) and discharge local properties.
  - *Derived theorems shipped by the library:* `completeness_seq` and `soundness_seq`
    (iteration and amplification), `statistical_extractability` and
    `computational_extractability` (special soundness ⇒ extractability),
    `statistical_soundness_generic` (extractability ⇒ soundness), `statistical_zk` and
    `computational_zk` (one-shot simulator ⇒ ZK, through the rewinding library), and
    `zk_seq` (sequential composition of statistical ZK).
  - A separate `rewinding/` library provides rewinding and probabilistic reflection.
- **Applicability: high as a library-shape template.** The MANUAL is effectively a
  "client checklist": a five-step list of what a new protocol must provide. z-lean should
  publish the same thing for IOPs. The specific rewinding and malicious-verifier ZK
  content is low relevance, because Zook needs honest-verifier ZK with a straight-line
  exact simulator.
- **Proof size:** not on pages read.

### A12. Reflection, Rewinding, and Coin-Toss in EasyCrypt
- **Citation:** Firsov, Unruh. CPP 2022; ePrint 2021/1078.
- **URL:** https://kodu.ut.ee/~unruh/publications/ec-rewinding.html
- **How read:** abstract only (author page).
- **Techniques:** "probabilistic reflection" lemmas turn a program into its denotational
  distribution inside the logic, so distribution-level math can be applied to programs.
  Rewinding lemmas are built on top of them.
- **Applicability: medium.** The reflection principle (program ⇄ explicit distribution)
  is what Lean gets for free with a shallow `PMF`-valued semantics. The lesson is to keep
  one canonical "program = distribution" bridge and use it everywhere.
- **Proof size:** none.

### A13. Forking Lemma in EasyCrypt
- **Citation:** Firsov, Janků. "Forking Lemma in EasyCrypt." ePrint 2025/573 (rev. 2026).
- **URL:** https://eprint.iacr.org/2025/573
- **How read:** abstract only.
- **Techniques:** the general (Bellare–Neven) forking lemma as a reusable component,
  applied to Schnorr EUF-CMA.
- **Applicability: low** for Zook (no rewinding). It would matter for a future client
  with special-soundness extraction or Fiat–Shamir in the ROM.
- **Proof size:** none.

### A14. Formally verifying Kyber, Episode V (EasyCrypt + Jasmin)
- **Citation:** Almeida, Arranz Olmos, Barbosa, Barthe, Dupressoir, Grégoire, Laporte,
  Léchenet, Low, Oliveira, Pacheco, Quaresma, Schwabe, Strub. CRYPTO 2024; ePrint 2024/843.
- **URL:** https://eprint.iacr.org/2024/843
- **How read:** abstract only.
- **Techniques:** spec-level security proof (FO transform in the ROM) plus Jasmin
  implementations proved functionally equivalent to the same spec. The proofs are "built
  modularly by leveraging various EasyCrypt features".
- **Applicability: low** for the proof library. It is an architectural precedent for a
  future Zook spec ⇄ Rust link: one spec serves both the security proof and the
  implementation equivalence.
- **Proof size:** none in the abstract.

### A15. EasyUC (UC in EasyCrypt)
- **Citation:** Canetti, Stoughton, Varia. "EasyUC: Using EasyCrypt to Mechanize Proofs of
  Universally Composable Security." CSF 2019; ePrint 2019/582.
- **URLs:** https://eprint.iacr.org/2019/582 , https://github.com/easyuc/EasyUC
- **How read:** ePrint abstract and GitHub README.
- **Techniques:** UC composition and dummy-adversary theorems proved once in EasyCrypt. A
  DSL for functionalities and simulators translates to EasyCrypt. Its type checker rejects
  simulators that break the coroutine discipline, and it removes "message-routing
  boilerplate".
- **Applicability: low** (UC is overkill for Zook). The DSL-plus-typechecker idea
  transfers: a protocol-description layer that rules out malformed simulators by
  construction, here by typing, removes whole classes of bridging lemmas.
- **Proof size:** none.

### A16. Clutch (Iris, asynchronous couplings)
- **Citation:** Gregersen, Aguirre, Haselwarter, Tassarotti, Birkedal. "Asynchronous
  Probabilistic Couplings in Higher-Order Separation Logic." POPL 2024; arXiv:2301.10061.
- **URL:** https://arxiv.org/abs/2301.10061
- **How read:** abstract only.
- **Techniques:** couplings that do not require the two programs' samples to be aligned
  ("asynchronous"), and a step-indexed logical relation for contextual refinement.
- **Applicability: medium.** The problem Clutch solves is real for simulators: the
  simulator samples masks in a different order or place than the honest prover. In a
  first-order Lean setting the cheap fix is a *swap/commutation* lemma plus presampling
  (see A10 PROM and B-ArkLib presampling). Clutch's full machinery is not needed.
- **Proof size:** none.

### A17. Eris: error credits (Iris)
- **Citation:** Aguirre, Haselwarter, de Medeiros, Li, Gregersen, Tassarotti, Birkedal.
  "Error Credits: Resourceful Reasoning about Error Bounds for Higher-Order Probabilistic
  Programs." ICFP 2024; arXiv:2404.14223.
- **URLs:** https://arxiv.org/abs/2404.14223 , https://arxiv.org/html/2404.14223v2
- **How read:** abstract and the first ~100k characters of the HTML (the rules section).
- **Techniques (rule shapes):**
  - Credit algebra: `↯(ε₁) ∗ ↯(ε₂) ⊣⊢ ↯(ε₁+ε₂)`, `↯(ε₁) ∗ (ε₂<ε₁) ⊢ ↯(ε₂)`, `↯(1) ⊢ False`.
  - `ht-rand-err-list`: `{↯(|xs|/(N+1))} rand N {n. n ∉ xs}`. Paying |bad set|/|domain|
    buys avoidance of the bad set. This is Schwartz–Zippel / root counting as a rule.
  - `ht-rand-exp`: `{↯(ε₁)} rand N {n. ↯(E₂ n)}` when `avg E₂ = ε₁`. Credits are paid in
    expectation, so different outcomes can carry different remaining budgets.
  - `ht-bind-simpl`: errors add across sequencing (aHL-style union bound). `ht-bind-exp` is
    value-dependent and spends less than the worst-case union bound.
  - Amortised collision bounds: charge a constant per query instead of a growing cost.
- **Applicability: high.** RBR soundness over k rounds is a union bound in which each
  round's challenge must avoid a bad set of size ≤ d. A z-lean "error-indexed triple"
  `ErrTriple P c Q ε` with `bind` (ε adds) and `sample_avoid` (ε = |B|/|F|) gives the
  union bound by construction. The client then never writes the outer sum or the
  measure-theory plumbing. Separation logic is not needed, because a plain graded Hoare
  logic suffices.
- **Proof size:** none.

### A18. Approxis (Iris, approximate relational logic)
- **Citation:** Haselwarter, Li, Aguirre, Gregersen, Tassarotti, Birkedal. "Approximate
  Relational Reasoning for Higher-Order Probabilistic Programs." POPL 2025; arXiv:2407.14107.
- **URL:** https://arxiv.org/abs/2407.14107
- **How read:** abstract only.
- **Techniques:** error credits in the *relational* setting (approximate couplings as
  resources), and "error amplification" to derive exact equivalences by approximation.
  Case studies: the PRP/PRF switching lemma and IND$-CPA.
- **Applicability: medium.** This is the relational version of A17. It is relevant if a
  later client has HVZK with nonzero statistical error. Zook's HVZK error is 0, so the
  plain exact coupling suffices.
- **Proof size:** none.

### A19. IPDL (Coq): equational proofs of protocols
- **Citation:** Gancher, Sojakova, Fan, Shi, Morrisett. "A Core Calculus for Equational
  Proofs of Cryptographic Protocols." POPL 2023 (PACMPL 7, Art. 30).
- **URLs:** https://par.nsf.gov/servlets/purl/10464007 (open PDF, read via pdftotext),
  code at github.com/ipdl/ipdl
- **How read:** full text extracted from the NSF PDF. Read: the list of exact rules,
  Section 5.1 and Table 1.
- **Techniques:**
  - Exact equational rules on message-passing protocols *without explicit bisimulations*:
    `samp-pure` (drop an unused sample), `absorb-left` (drop an outputless parallel
    component), `fold-bind`, `fold-if-left`, `subst` (inline a channel definition into its
    reads), `unused` (drop unused reads) and `subsume`.
  - Approximate equivalence is used "mostly to apply" hardness assumptions. In the
    authors' words, "the bulk of security proofs establish exact equivalences".
  - A shallow embedding in Coq, with indexed parallel composition written as ssreflect
    bigops (`\||_(i < q) P i`).
- **Applicability: medium.** The rule set is a ready-made list of the *exact* rewriting
  steps that simulator bridging uses (inline, drop unused, drop dead sample, fold). Zook's
  simulator bridging is exact, so a small `simp` set over the protocol monad mirroring
  these rules is the transferable part.
- **Proof size (Table 1, definitions / proof LoC):** CPA 97/128, DHKE 183/532, Trapdoor OT
  131/517, 1-of-4 OT 128/835, preprocessing OT 79/401, two-party GMW 285/1859,
  multi-party coin flip 114/1905. The authors claim proof effort "scales well".

### A20. CryptoVerif
- **Citation:** Blanchet, CryptoVerif (v2.13), https://bblanche.gitlabpages.inria.fr/CryptoVerif/
- **How read:** project home page.
- **Techniques:** automatic sequences of games in the computational model. Assumptions are
  specified generically as equivalences on primitives. Probability bounds are computed
  automatically. There is a composition-theorems paper (TLS 1.3), not read.
- **Applicability: low.** It is aimed at protocol-level secrecy and authentication. The
  "assumptions as left ≈ right equivalence specifications" idea is the same as stating
  each round's HVZK as a real = ideal equation.
- **Proof size:** none.

### A21. Squirrel prover
- **Citation:** Squirrel Prover, https://squirrel-prover.github.io/
- **How read:** project home page.
- **Techniques:** a higher-order logic over the computationally complete symbolic
  attacker (Bana–Comon-Lundh), with user-defined assumptions.
- **Applicability: none** for IOP proofs.
- **Proof size:** none.

### A22. Code-based game playing (Bellare–Rogaway)
- **Citation:** Bellare, Rogaway. "Code-Based Game-Playing Proofs and the Security of
  Triple Encryption." ePrint 2004/331 (rev. 2008).
- **URL:** https://eprint.iacr.org/2004/331
- **How read:** abstract only.
- **Techniques:** the general framework for game-playing proofs, with applications to the
  PRP/PRF switching lemma, CBC-MAC and OAEP. This is the origin of the "fundamental lemma"
  (identical-until-bad), which the abstract does not state.
- **Applicability: medium.** It is the lineage behind A4's bisim-bad lemmas and
  EasyCrypt's `byupto`/`fel`.
- **Proof size:** none.

### A23. Formal verification of the sumcheck protocol (Isabelle)
- **Citation:** Garvía Bosshard, Bootle, Sprenger. "Formal Verification of the Sumcheck
  Protocol." CSF 2024; arXiv:2402.06093.
- **URLs:** https://arxiv.org/abs/2402.06093 , https://arxiv.org/html/2402.06093
- **How read:** abstract and full HTML (both halves).
- **Techniques:**
  - *Generic public-coin IP layer:* a recursive `prove` takes randomness as an explicit
    argument. A locale `public_coin_proof_security` carries `sound_err` and `compl_err`.
  - *Axiomatised sumcheck structure:* locale `multi_variate_polynomial` with `vars, deg,
    eval, inst` and axioms `vars_zero/add`, `deg_zero/add`, `vars_inst`, `deg_inst`,
    `eval_zero/add/inst`, and a roots axiom (distinct univariates of degree ≤ d agree on
    ≤ d points). Only a commutative-monoid structure and a finite domain are needed.
  - *Soundness `d·|vs|/|A|`* by **list induction over an explicit variable list**. The bad
    event splits into "the prover's polynomial differs but agrees at the sampled point"
    (≤ d/|A| by the roots axiom) and "the reduced claim is false" (by the induction
    hypothesis, after a union bound over α).
  - *Lessons:* induction over arity failed. Equalities were weakened to set inclusions
    (`vars_add`, `vars_inst`). Arity-0 base case. "Modelling randomness as externally
    supplied values keeps the proofs deterministic, with probability handled only at the
    end". The instantiation axioms and the roots transfer were the effort hot spots.
- **Applicability: high.** This is the closest prior art to Zook's sumcheck. It is a
  locale-axiomatised round structure with one soundness proof, and instances (multilinear
  over GF(2^128), packed or skip variants) would only discharge axioms. The "explicit
  randomness, probability at the end" lesson matches presampling.
- **Proof size:** not reported in the text read.

### A24. VCVio (Lean 4)
- **Citation:** Verified-zkEVM, VCV-io, https://github.com/Verified-zkEVM/VCV-io
- **How read:** GitHub README.
- **Techniques:** `OracleComp spec α`, a free monad over a polynomial functor, with
  `simulateQ` handlers (`withLogging`, `withCaching`, `withPregen`). `evalDist` maps to a
  Mathlib measure, with notation `Pr{…}[…]`, `=ᵈ` and TV distance. There is a relational
  program logic (`RelTriple`, `by_equiv`, tactics `vcstep`, `rvcstep`, `game_trans`), a
  unary `by_hoare`, query bounds (`IsQueryBound`), and Σ-protocols with the Fiat–Shamir
  and Fischlin transforms.
- **Applicability: high (dependency candidate).** It is the Lean incarnation of
  pRHL/coupling infrastructure. z-lean should either depend on it or copy its rule shapes
  so that Zook simulator bridging becomes `rvcstep` scripts.
- **Proof size:** none.

### A25. ArkLib (Lean 4): IORs, RBR, state restoration
- **Citation:** Verified-zkEVM, ArkLib, https://github.com/Verified-zkEVM/ArkLib (main,
  2026-12).
- **How read:** README. Module docstrings and declaration lists of
  `Interactive/Security/{Implications/RoundByRound, RoundByRound/KnowledgeSoundness,
  Composition/KnowledgeStateFunction, Composition/RoundByRoundKnowledge,
  StateRestoration/OfRoundByRound}.lean`, `Interactive/NonInteractive/ZeroKnowledge.lean`
  and `Interactive/Security/LegacyZeroKnowledge.lean`, fetched with the GitHub API.
- **Techniques:**
  - *RBR ⇒ soundness as a generic union bound.* `Verifier.soundness_of_rbrSoundness`
    gives error `⨆ path, Σ_{c ∈ challengeNodesOn path} ε c`. The proof defines an
    "escape" (`EscapeAlong`), meaning a challenge where the state goes false → true, and
    `StateFunction.escapeAlong` (every accepting run on a false input has one). It then
    proves `flip_random_*` (a flip has probability ≤ the node error) and
    `prEvent_runPrefixChallenges_le` (sum along the run). It has `_tsum` and `_uniform`
    (`k • e`) corollaries.
  - *RBR knowledge soundness* (after BCFW25 Defs 4.1–4.2) as a `KnowledgeStateFunction`
    structure. Its fields are `toFun`, backward maps `extractStep`, `extractLeaf` and
    `extractRoot`, and obligations `emptyTranscript`, `proverMove` and `fullTranscript`.
  - *Sequential composition:* `KnowledgeStateFunction.append` glues prefix and suffix
    state functions. A *seam condition* requires that a true suffix root state yields a
    valid prefix output at the extracted witness. The theorems are
    `rbrKnowledgeSoundness_append(_prefix|_of_mid|_view)` and `LocallyBounded.append`
    ("each challenge keeps its stage's error"). There are also `guard` and `comap`
    adapters with `BoundedAt.guard/comap`.
  - *RBR ⇒ state-restoration soundness:* bound `Q·sup ε + sup path-sum`, `(Q+k)·e`
    uniform. This follows Chiesa–Yogev Thms 31.2.1/31.3.1.
  - *Challenge presampling:* `LegacyZeroKnowledge` proves "legacy view samples the whole
    challenge tuple first; the tree draws each challenge at its node; same distribution".
    This is an eager/lazy equivalence for public coins.
  - ZK for NARGs is TV distance between `zkRealExp` and `zkSimExp` with a programmable
    oracle.
- **Applicability: high.** This is direct prior art for Zook's rbr-security and
  claim-chain components. Before writing z-lean versions, check whether ArkLib's
  `escapeAlong` + `flip` + `append` decomposition can be adopted (or depended on). The
  seam-condition formulation is the precise interface that a claim-chain composition
  theorem needs.
- **Proof size:** files of 291–1361 lines, for example `Implications/RoundByRound.lean`
  at 1361 and `Composition/KnowledgeStateFunction.lean` at 953.

---

## Part B: modular security theory

### B1. Interactive Oracle Proofs and state-restoration soundness (BCS)
- **Citation:** Ben-Sasson, Chiesa, Spooner. "Interactive Oracle Proofs." TCC 2016-B;
  ePrint 2016/116.
- **URL:** https://eprint.iacr.org/2016/116
- **How read:** abstract only.
- **Techniques:** the IOP model, and a compiler from public-coin IOPs to non-interactive
  proofs in the ROM whose soundness is tightly characterised by *state-restoration*
  soundness. The compiler preserves ZK and proof of knowledge.
- **Applicability: medium.** It sets the target notions. A library should state SR
  soundness once and derive it from RBR (see A25 and B3).
- **Proof size:** n/a.

### B2. Fiat–Shamir: from practice to theory (origin of RBR soundness)
- **Citation:** Canetti, Chen, Holmgren, Lombardi, Rothblum (G.), Rothblum (R.), Wichs.
  STOC 2019 (DOI 10.1145/3313276.3316380). Related ePrint 2018/1004 ("Fiat-Shamir From
  Simpler Assumptions").
- **URLs:** https://collaborate.princeton.edu/en/publications/fiat-shamir-from-practice-to-theory/ ,
  https://eprint.iacr.org/2018/1004
- **How read:** publication record and abstracts only. Neither abstract states the RBR
  definition. The attribution of RBR to this paper is confirmed by Holmgren (B3), and
  ArkLib cites it as [CCHLRRW19].
- **Techniques:** RBR soundness, meaning a state function on partial transcripts with a
  per-round bound on doom → non-doom flips. Fiat–Shamir with correlation-intractable hashes.
- **Applicability: high (definitional).** The state-function + per-round-flip structure
  is what makes the composition modular. Every round contributes one local lemma.
- **Proof size:** n/a.

### B3. On Round-By-Round Soundness and State Restoration Attacks
- **Citation:** Holmgren. ePrint 2019/1261.
- **URL:** https://eprint.iacr.org/2019/1261
- **How read:** abstract only.
- **Techniques:** RBR soundness is *equivalent* to state-restoration soundness. Neither is
  implied by ROM security of Fiat–Shamir.
- **Applicability: medium.** It justifies building only RBR in the library and deriving
  SR, as ArkLib does.
- **Proof size:** n/a.

### B4. On Soundness Notions for Interactive Oracle Proofs
- **Citation:** Block, Garreta, Tiwari, Zając. ePrint 2023/1256 (DOI 10.1007/978-981-99-8724-5_1).
- **URL:** https://eprint.iacr.org/2023/1256
- **How read:** abstract only.
- **Techniques / results:** generalized special soundness ⇒ generalized RBR soundness, and
  RBR *knowledge* soundness ⇒ special soundness. Special soundness does **not** imply RBR
  knowledge soundness. RBR error upper-bounds soundness error, and "special unsoundness"
  lower-bounds it.
- **Applicability: high (negative guidance).** A generic "special soundness ⇒ RBR
  knowledge soundness" component is impossible in general. z-lean should take RBR
  knowledge soundness (a named extractor and knowledge state function) as the primitive
  notion, as Zook already does, and offer special soundness only as a corollary.
- **Proof size:** n/a.

### B5. Fiat–Shamir Transformation of Multi-Round Interactive Proofs
- **Citation:** Attema, Fehr, Klooß. TCC 2022; ePrint 2021/1377.
- **URL:** https://eprint.iacr.org/2021/1377
- **How read:** abstract only.
- **Techniques:** for (k₁,…,k_μ)-special-sound protocols the FS knowledge error degrades
  linearly in Q, not Q^μ. Parallel repetition is attacked.
- **Applicability: low** for Zook's current scope (no special-soundness extractor). It
  matters for a later FS module.
- **Proof size:** n/a.

### B6. Algebraic Reductions of Knowledge (Kothapalli–Parno)
- **Citation:** Kothapalli, Parno. "Algebraic Reductions of Knowledge." CRYPTO 2023;
  ePrint 2022/009.
- **URLs:** https://eprint.iacr.org/2022/009 ,
  https://www.andrew.cmu.edu/user/bparno/papers/roks.pdf (open copy)
- **How read:** ePrint abstract, plus Sections 4.1–4.3 of the CMU PDF (via pdftotext):
  Definition 8, Theorems 5–6 and Lemma 6.
- **Techniques:**
  - *Reduction of knowledge Π : R₁ → R₂.* `P(pp,u₁,w₁) → (u₂,w₂)`, `V(pp,u₁) → u₂`.
    Completeness: the output is in R₂. Knowledge soundness: an extractor for R₁ succeeds
    about as often as P* produces a valid R₂ pair.
  - **Public reducibility:** a deterministic φ with `φ(pp, u₁, tr) = u₂`. This exists
    precisely so that sequential composition works. The composed extractor must recompute
    the intermediate statement u₂, which the environment never sees.
  - *Theorem 5 (sequential):* `Π₂ ∘ Π₁ : R₁ → R₃`. The extractor is built by running E₂
    on the second half of P*, then feeding the result to E₁. There is a polynomial
    extractor blow-up per composition, so only a constant number of compositions is
    allowed without further assumptions.
  - *Theorem 6 (parallel):* `Π₁ × Π₂ : R₁×R₃ → R₂×R₄`, with relation pairs.
  - *Lemma 6 (tree extraction):* a public-coin protocol is a RoK if a PPT extractor
    succeeds from any (n₁,…,n_m)-tree of accepting transcripts.
- **Applicability: high for the interface, low for the extractor composition.** "Each
  round is a reduction R_i → R_{i+1}, and the next statement is a deterministic function
  of (input, transcript)" is exactly a claim chain, and public reducibility is the
  condition that keeps the seam proof trivial. Composing *rewinding* extractors is what
  RBR avoids. In RBR the backward extraction maps compose functionally (A25 `append`),
  with no blow-up, so z-lean should use the RoK interface with RBR-style straight-line
  extraction.
- **Proof size:** n/a (paper).

### B7. Building Cryptographic Proofs from Hash Functions (Chiesa–Yogev)
- **Citation:** Chiesa, Yogev. *Building Cryptographic Proofs from Hash Functions*, 2024,
  CC BY-SA 4.0, https://snargsbook.org
- **How read:** book landing page (structure) only. The theorem numbers 31.2.1/31.3.1 and
  Defs 13.2.1–13.2.3 are taken from ArkLib's citation of v1.2 (A25).
- **Techniques:** uniform notation across Σ → IP → PCP → IOP compilers. FS for
  multi-round IPs requires state-restoration soundness. Merkle commitments are a separate
  part reused by Kilian, Micali and BCS. Part VII covers special and RBR soundness.
- **Applicability: medium.** It is the reference structure for layering. Commitments and
  the compiler are independent of the IOP proof. Zook's IOP-level library should not
  depend on the compiler layer.
- **Proof size:** n/a.

### B8. Universally Composable Security (Canetti)
- **Citation:** Canetti. "Universally Composable Security: A New Paradigm for
  Cryptographic Protocols." FOCS 2001; ePrint 2000/067.
- **URL:** https://eprint.iacr.org/2000/067
- **How read:** abstract only.
- **Techniques:** the real/ideal paradigm with a composition operation that preserves
  security in any context.
- **Applicability: low.** Standalone HVZK suffices for an IOP inside BCS (B1 says the
  compiler preserves ZK).
- **Proof size:** n/a.

### B9. A Zero Knowledge Sumcheck and its Applications
- **Citation:** Chiesa, Forbes, Spooner. ePrint 2017/305.
- **URL:** https://eprint.iacr.org/2017/305
- **How read:** abstract only.
- **Techniques:** perfect-ZK sumcheck via algebraic masking. Hiding comes from algebraic
  query lower bounds.
- **Applicability: medium.** It is the theory ancestor of masked-sumcheck HVZK. Zook uses
  *small masks* with error 0 instead of a random low-degree mask oracle, so the simulator
  argument is the simpler uniform-bijection one (A6).
- **Proof size:** n/a.

### B10. CryptoZoo: a viewer for reduction proofs (SSP)
- **Citation:** Brzuska, Egger, Puniamurthy. ACNS 2024; ePrint 2023/1581.
- **URL:** https://eprint.iacr.org/2023/1581
- **How read:** abstract only.
- **Techniques:** proofs as sequences of package graphs, showing packages reused across
  games and reductions side by side rather than restating them.
- **Applicability: low** (tooling). It does support the auditor goal: an audit view that
  shows the per-round component graph and which generic theorem discharges each edge.
- **Proof size:** n/a.

---

## Cross-cutting observations

1. **Exact (error-0) hops dominate.** IPDL says it explicitly. SSProve
   (`eq_upto_inv_perf_ind`), CryptHOL (`R = S` spmf equality) and Butler et al. all
   reduce simulator proofs to a handful of exact rewriting rules: uniform-bijection, drop
   a dead sample, swap independent samples, inline. Zook's HVZK is exactly this case.
2. **Randomness as an explicit argument** (sumcheck in Isabelle, ArkLib presampling)
   makes protocol reasoning deterministic and defers probability to one final lemma.
3. **Union bounds should be built into composition**, not re-summed by each client:
   error-credit triples (Eris) and ArkLib's escape-along-path sum.
4. **Composition needs a deterministic seam:** public reducibility (KP) and the seam
   condition of ArkLib's `KnowledgeStateFunction.append`.
5. **Generic theory plus a published client checklist** (Firsov–Unruh MANUAL, Butler
   locale with "instances for free") is the documented way libraries cut per-client cost.
6. **Do not build special soundness ⇒ RBR knowledge soundness** (B4: false in general).
7. **Check ArkLib before building.** ArkLib (Lean 4, Mathlib, CompPoly) already proves
   RBR ⇒ soundness, RBR ⇒ SR soundness and RBR-KS sequential composition. The z-lean
   question is adopt, depend or adapt, not reinvent.

## Top 10 transferable techniques (ranked)

1. **A uniform-bijection coupling lemma and rule.** `map f (uniform S) = uniform S` for
   bijective f, with corollaries for translation in an additive group
   (`x ↦ x + c` over GF(2^128)) and a relational `rnd f` rule. Discharges each masked
   round's HVZK step. Sources: A6 Lemma 1, A1 `r_uniform_bij`, A10 `rnd`.
2. **An exact simulator-bridging simp set over the protocol monad:** `bind_const`
   (drop a lossless unused sample), `bind_comm` (swap independent samples), inline/subst,
   and `map = bind ∘ pure`. Real-view = simulator proofs become `simp`/`rvcstep` scripts
   instead of bespoke equalities. Sources: A19 rules, A6, A1, A24.
3. **A graded "error triple" `ErrTriple P c Q ε`** with `bind` (errors add), `sample_avoid`
   (avoiding a bad set B costs |B|/|F|, which is Schwartz–Zippel as a rule) and an
   expectation version. Union bounds over rounds then hold by construction. Source: A17
   (Eris).
4. **A generic RBR ⇒ soundness theorem via "escape along path".** The client supplies a
   state function and a per-challenge flip bound. The library proves
   error ≤ sup_path Σ ε_c, plus the uniform `k·e` corollary. Source: A25
   `soundness_of_rbrSoundness`, B2.
5. **A knowledge-state-function append with a seam condition.** It composes RBR knowledge
   soundness of round reductions R_i → R_{i+1}, with errors kept per stage and backward
   extractors composed functionally. This is Zook's claim-chain theorem made generic.
   Sources: A25 `KnowledgeStateFunction.append`, B6 Thm 5.
6. **A reduction interface with public reducibility.** Each round is
   `Π : R_i → R_{i+1}` with `nextStmt = φ(stmt, transcript)` deterministic, plus parallel
   composition `R₁×R₃ → R₂×R₄` for batched claims. Seam proofs become `rfl`. Source: B6.
7. **An axiomatised round structure for sumcheck/zero-check.** Abstract `vars/deg/eval/inst`
   with a roots axiom carries one soundness proof (`d·n/|F|`, induction over an explicit
   variable list). Instances (multilinear, packed GF(2^128), univariate skip) only
   discharge axioms. Source: A23.
8. **A challenge-presampling (eager/lazy) equivalence.** Drawing all public coins up front
   gives the same distribution as drawing each at its node. Simulators and RBR proofs can
   then be deterministic functions of a challenge vector. Sources: A25 presampling, A10
   PROM `eager_*`, A23 "explicit randomness".
9. **A generic hybrid lemma pair.** `hybrid_gen` (|H₁ − H_n| ≤ Σ p_i from per-step bounds)
   and its exact form (∀i, H_i = H_{i+1} ⇒ H₀ = H_n), instantiated for "round i real ↦
   round i simulated". This gives round-by-round simulator composition without a
   bespoke induction per client. Sources: A10 `GlobalHybrid.hybrid_gen`, A3.
10. **Identical-until-bad and conditioning lemmas.** These are oracle/run bisimulation up
    to a sticky bad flag (`|Pr[A] − Pr[B]| ≤ Pr[bad]`) and `Mean`
    (`Pr[ev] = Σ_v Pr[d=v]·Pr[ev | v]`). They are used to couple honest and
    extractor-driven runs and to bound per-challenge flips pointwise. Sources: A4
    `exec_gpv_oracle_bisim_bad*`, A22, A10 `Means.Mean`.

Honourable mentions: CryptHOL-style closure lemma families registered as attributes for
lossless, well-typed and query-bound side conditions (A4); a published client checklist
in the style of Firsov–Unruh's MANUAL (A11); and generic constructions as
structure-parameterised theorems ("instances for free", A5).
