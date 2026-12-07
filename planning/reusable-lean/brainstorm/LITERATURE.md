# Literature read for the Zook / z-lean brainstorm (2026-12-04)

This file indexes the annotated notes in `lit/` and gives a cross-cutting synthesis. Per-source
annotations (citation, URL, how it was read, technique, applicability) are in the lit files; every
source there was fetched, cloned or read during this session, and each file records how far it was
read (abstract only / full text / code). ePrint PDFs return 403 here; those entries are marked as
abstract-only or were read via open-access copies. Sources not read in full are not used as
evidence for a measured claim in FINDINGS.md.

## Index

| File | Topic | Entries |
|---|---|---:|
| [lit/lean_frameworks.md](lit/lean_frameworks.md) | Lean/ITP frameworks for IOPs, SNARKs and crypto (ArkLib, VCVio, CompPoly, PolyFun, FRI/STARK/sumcheck formalizations, Clean, zkLean) | 31 |
| [lit/arklib_client_study.md](lit/arklib_client_study.md) | ArkLib as Zook's framework: what a Zook port would cost; Spartan/Plonk/FRI sizes | 15 |
| [lit/crypto_assistants.md](lit/crypto_assistants.md) | Other proof assistants and modular security theory (SSProve, CryptHOL, EasyCrypt, Iris logics, CryptoVerif, Squirrel, RBR/state restoration, reductions of knowledge) | 35 |
| [lit/protocol_dsl.md](lit/protocol_dsl.md) | Protocols as data: certifying ZK compilers, choreographic projection, free-monad/ITree descriptions, masking verifiers, cost/read-set derivation | 41 |
| [lit/transport_refinement.md](lit/transport_refinement.md) | Statement transport, refinement and data refinement (CompCert, seL4, Lifting/Transfer, Refine_Monadic, Aeneas/Rust links, comparator) | 40 |
| [lit/proof_engineering.md](lit/proof_engineering.md) | Proof engineering and Lean 4 automation (QED at Large, Mathlib conventions, grind/simp/omega/gcongr, modules, hammers, AI provers) | 64 |
| [lit/probability_carriers.md](lit/probability_carriers.md) | Probability carriers, couplings and exact-law lemmas in Lean (z-lean prob, VCVio, ArkLib, Mathlib, Loom, Eris/Approxis) | 0 |
| [lit/code_layer.md](lit/code_layer.md) | Code layer: ArkLib vs z-lean LinearCodes vs Zook C00–C09 (measured adapter sizes, duplicates) | 16 |
| [lit/agent_friendly_design.md](lit/agent_friendly_design.md) | Agent-friendly library design (benchmarks on helper depth, curation, statement files, CI gates, ArkLib agent docs) | 47 |
| [lit/audit_and_snark_formalizations.md](lit/audit_and_snark_formalizations.md) | Audit tooling (lean4checker, SafeVerify, comparator) and the Bailey–Miller linear-PCP SNARK formalization | 4 |
| [lit/gap_sweep.md](lit/gap_sweep.md) | Gap sweep (sub-agent, 18:38): Veil, PolyFun, Lampe, CSLib, cslib-frontier, Isabelle AFP sumcheck, GordieHowe, leanerVM (Flock), leanVM, SP1 audit, LeanArchitect, LeanSSR, infotheo | 15 |
| | **Total numbered entries** | **308** |

probability_carriers.md and code_layer.md are measurement studies organized by question, not by source;
their sources are cited inline. The numbered-entry count above therefore undercounts them.

## Synthesis: what the literature says about short, modular proofs of ZK IOPs

Each theme names the sources (file and entry), the technique, and the finding it supports
(W-numbers in FINDINGS_WORKING.md / FINDINGS.md). "Measured" means measured on Zook in this session.

### 1. One protocol description, many interpreters
- Sources: ArkLib interaction layer and `View`/`toView` (lean_frameworks §2; protocol_dsl C2);
  Interaction Trees (protocol_dsl C1); HasChor, Böhler et al. TyDe 2026 (Lean), Mech (Lean 4),
  Zooid, Kalas (protocol_dsl B1–B10); CryptHOL locales and EasyCrypt theory cloning
  (crypto_assistants A4, A10); Bailey–Miller's `AGMProofSystemInstantiation` record
  (audit_and_snark_formalizations #1).
- Technique: describe the protocol once as data (a schedule or free monad over role-tagged
  positions). Prover, verifier, read set, simulator and committed verifier are handlers over it,
  with sequencing laws stated as simp/rfl lemmas. Generic theorems are proved once; instances
  discharge small certificates.
- Evidence of scale: Bailey–Miller cover six SNARKs in ≈3,000 LOC (≈500 per protocol) with a
  150-LOC record and an 80-LOC tactic, but no ZK and up to 13,742 s of checking (Groth16, Lean 3).
- Supports W18 (round-kind × property matrix, ≈3,600 lines carry a round-kind name) and the
  Schedule layer of LIBRARY_SKETCH. Now partly done: z-lean `IOPKnowledge/Stages.lean` (pin e37bbcb).
- Caution (Bailey–Miller; W02 measured negative): a rigid record plus heavy automation costs build
  time and portability. Keep named intermediate lemmas.

### 2. Round-by-round soundness as bad events with a state function
- Sources: ArkLib `rbrSoundness_of_badEvents`, `KnowledgeStateFunction.append`, seqCompose
  summation (lean_frameworks §1; arklib_client_study); Garreta–Mohnblatt–Wagner FRI RBR and its
  4,068-line Lean proof (lean_frameworks §11); Canetti et al. RBR origin, Chiesa–Yogev
  (crypto_assistants B2, B3, B7); Eris error credits (A17); Kothapalli–Parno reductions of
  knowledge (B6).
- Technique: the client gives, per round, a bad-challenge set at a fixed prefix and its size bound.
  The library proves soundness and sums the error ledger. Cited theorems (e.g. correlated agreement)
  enter as Prop hypotheses.
- Supports W14 (co-import with z-lean IOPKnowledge measured to work; the root `OracleSpec` clash is
  measured as a hazard) and the client interface. W02 (a thin combinator over the current
  representation) measured negative. The concurrent `StageProgram.Application.refine` is the
  representation-level version.

### 3. Exact zero knowledge by bijection, affine certificate and composable privacy
- Sources: Firsov–Unruh ZK in EasyCrypt; SSProve `r_uniform_bij`; IPDL one-time-pad rule
  (crypto_assistants A1, A6, A11, A19); Belaïd et al. / Bordes–Karpman matrix model in
  characteristic two, IronMask, maskVerif, SNI composition (protocol_dsl D1–D6).
- Technique: `map f uniform = uniform` for a bijective f. For views `A·w + B·ρ + c`, a certificate S
  with `B·S = A` proves witness independence; per-round privacy composes (SNI ∘ NI = SNI).
- Supports W22 (prototype measured: 96 lines, elaborates; partly done in pin 4865174 SpotCheck) and
  W07 (done in the working tree: TriangularObservation + MaskLayout, M05 −463 lines).

### 4. Composition and hybrids
- Sources: EasyCrypt `GlobalHybrid.hybrid_gen`, `Mean`; CryptHOL bisimulation up to bad
  (crypto_assistants A4, A10, A22); ArkLib append theorems.
- Technique: an exact/additive hybrid lemma pair and identical-until-bad, so simulator composition and
  run coupling are library facts.
- Supports LIBRARY_SKETCH Hybrid [new]. Zook evidence of use is weak: its HVZK goes through the joint
  law directly, and the M02 projection layer is dead (W12 correction).

### 5. Refinement and statement transport
- Sources: CompCert forward simulation; seL4 fastpath and refinement-effort data; Isabelle
  Lifting/Transfer; Refine_Monadic with failure; comparator (transport_refinement 8, 9, 13, 14, 35).
- Technique: keep the frozen reference and prove the generated execution equal to it, with one step
  lemma per stage kind. Express committed ⇒ ideal as refinement-with-failure (failure = binding break),
  composing through bind.
- Supports W01 (adapter estimate), W19 (committed verifier as a generic wrapper; pilot
  ObservedCommitments), and the Simulate module.

### 6. Automation in Lean 4.35 (measured on Zook)
- Sources: proof_engineering 14–24, 25–38 (grind, omega, gcongr, `@[simps]`, simp sets, modules,
  congr!, suggestion-to-script workflow).
- Measured here:
  - `idx` macro (W04): step_gamma 50 → 41 lines.
  - grind on the transport chain (W03): no further line gain, but no `change`/rewrite chain.
  - grind on char-2 identities (W17): 11 → 3 and 6 → 4 lines.
  - grind on 6 of 7 congruence lemmas (W01), but those were already one-liners.
  - Equiv reindexing (W08): R07 pairing 197 → 51 lines.
- Not adopted: SMT/hammer oracle results and native_decide/bv_decide in committed proofs (trusted
  base). Hammers only for discovery.

### 7. Probability carrier
- Sources: probability_carriers §§1–4 (z-lean prob, VCVio measure-valued `Pr`, ArkLib, Mathlib, Loom,
  Eris, Approxis).
- Supports W21: ℚ counting `prob` is kernel-evaluable (measured by the agent; `seedProb` is not),
  needs no truncated subtraction, and needs one bridge to VCVio/ArkLib.

### 8. Code layer
- Sources: code_layer (ArkLib CodingTheory, z-lean LinearCodes, Zook C00–C09; measured sizes).
- Supports W23/W24. The cost is unit conversion (absolute ℕ radius and ℚ count vs relative ℝ≥0 and
  ENNReal), not word layout; ≈539 adapter lines. z-lean MCA is duplicated by ArkLib.

### 9. Audit surface, statement files and CI gates
- Sources: Lean "Validating Proofs" (lean4checker, comparator); SafeVerify; seL4's spec-to-proof
  ratio; Formal Conjectures statement tests; ArkLib AGENTS/CONTRIBUTING/discharge-lemmas docs
  (audit_and_snark_formalizations; agent_friendly_design 25–40; transport_refinement 35).
- Supports W13 (audit surface measured: 662 constants, 1,550 lines), W20 (challenge-file pipeline)
  and W25 (governance).

### 10. Agent-oriented library geometry
- Sources: VeriSoftBench, Vero, curated-vs-merged library results, FLT/Gauss project reports
  (agent_friendly_design 1–16, 26–34).
- Supports W25. Shallow helper chains, curation (≥3 uses before admission), docstrings and local
  search, generated task skeletons. Tension with W05: do not inline everything; delete dead lemmas and
  keep named mid-level lemmas.

### 11. From the gap sweep (added 18:39; lit/gap_sweep.md, sub-agent, repo existence re-checked by me)
- **A Lean proof of Flock already exists** (gap_sweep #8). Verified-zkEVM/leanerVM (public, pushed
  2026-11-26; I listed `LeanerVM/Protocol/ToArkLib/Flock/`, 15 files) has an ArkLib RBR
  knowledge-soundness proof for Flock: block R1CS, zerocheck with univariate skip, lincheck, ring
  switching, 5,684 lines [A]. Each verifier check also gets a "refutation" theorem showing it is
  needed. That it is the same Flock as the snark.fast benchmark is inferred from the name and the
  component list, not confirmed. → new FINDINGS F21 (calibration, plus the ArkLib boundary in F08).
- **Compose by structural recursion so concrete transcripts reduce without casts** (cslib-frontier,
  #5). This is the measured W33 lesson: ≈60 of the variable-n client's 163 lines are cursor cast
  transport. Size point: a full LFKN sumcheck is 322 lines on a 752-line generic layer. → F01.
- **HVZK "off exceptions"** (GordieHowe #7): laws equal except on a challenge set of probability ≤ δ.
  `scripts/ProofClosure.lean` (150 lines) is a ready dead-code gate, plus StatementClosure /
  StatementSize lints. → F03 gate, F07 closure, and the missing HVZK path for Block (F01).
- **Prove the protocol once against a small algebra interface** (Isabelle AFP sumcheck #6, 1,784
  lines; the only probabilistic axiom is a roots bound; reused unchanged by a later GKR). → F01/F06:
  a round-polynomial class for Zook's sumcheck variants.
- **Obligation enumeration** (Veil #1, 16 protocols in 1,704 lines): one VC per invariant × action,
  routine ones closed automatically, skeletons printed for the rest. → F09/F13, as a `#check_rounds`
  command.
- **Vacuity guard** (EF audit of the SP1 Lean claim #11: 51 of 62 opcodes proved, one theorem
  vacuous). → F13: every headline theorem gets a satisfiable concrete instance. Zook's profile
  corollaries already do this for the capstone.
- No mechanization of Nova/HyperNova/ProtoStar exists (#10).

### Size calibration from the literature (for estimates in FINDINGS.md)
| Development | Size | Scope | Source |
|---|---:|---|---|
| Bailey–Miller, six linear-PCP SNARKs (Lean) | ≈3,000 LOC (+150 record, 80 tactic, 419 support) | algebraic soundness only, no ZK | audit_and_snark_formalizations #1 |
| ArkLib Spartan / Plonk / FRI | 3,418 / 3,606 / 9,194 | no ZK | arklib_client_study |
| FRI RBR soundness (Lean, standalone) | 4,068 | RBR soundness | lean_frameworks §11 |
| Held-out masked-sum client on today's z-lean | 140–166 | toy, frozen | LIBRARY_SKETCH |
| leanerVM Flock RBR knowledge soundness (Lean, ArkLib) | 5,684 [A] | RBR KS, no ZK | gap_sweep #8 |
| cslib-frontier LFKN sumcheck on its generic layer | 322 (+752 composition, 432 RBR) [A] | completeness + RBR soundness | gap_sweep #5 |
| Isabelle AFP Sumcheck_Protocol | 1,784 (≈1,050 generic) [A] | soundness + completeness | gap_sweep #6 |
| Veil, 16 distributed protocols | 1,704 [A] | invariants, SMT | gap_sweep #1 |
| Toy fold IOP on z-lean Stages + pilot compiler (this session) | 62 math + 163 client + 37 generic [M] | completeness, RBR KS with extractor, queries; variable n | proto/E2EFoldVar.lean |
| Sumcheck IOP on z-lean Stages + HeadRepeat (this session) | 176 client + 86 generic (+ pilots) [M]; polynomial abstracted | completeness, RBR KS with extractor, queries | proto/SumcheckIOP.lean |
| Same, after generic `HeadRepeat.complete` + MvPolynomial instance (this session, 19:09) | 146 + 148 client + 128 generic (+ RepCursor 37, pilots 384) [M] | completeness w.r.t. the Boolean hypercube sum, RBR KS with extractor at d/\|F\| per round, queries | proto/SumcheckIOP2.lean, SumcheckMv.lean |
| Variable-n fold IOP, final (this session) | 88 client + 128 generic [M] | completeness, RBR KS, queries (+ HVZK/Fulfils via E2EContract) | proto/E2EFoldVar3.lean |
| ArkLib sequential composition (local arklib-head c2a741b) | ≈7,100 [M, wc] (Composition/Sequential/** + ProtocolSpec/SeqCompose 782) | completeness/RBR composition over global `Fin (n+m)` indices; 57 + 46 casts in General/SeqCompose | FINDINGS F01 design point |
| z-lean SumcheckProtocol (pin c5f0499) | ≈6,460 [M, wc] | completeness + soundness, computable CMvPolynomial | W37 |
| Zook maintained tree (RESUME, 2026-12-04 17:00) | 17,015 | full: completeness, RBR KS with extractor, HVZK error 0, queries, committed verifier | RESUME / FINDINGS_WORKING baseline |
| Zook on the proposed layer (RESUME design budget) | 3,000 | same | RESUME, unmeasured |

### Read but nothing applicable to proof size
- CryptoVerif and Squirrel (computational/symbolic protocol provers; different setting): crypto_assistants A20–A21.
- UC frameworks (EasyUC, Canetti UC): too heavy for IOP-level statements; crypto_assistants A15, B8.
- Rust↔Lean links (Aeneas, hax, Charon): relevant to a future implementation link, not to proof
  length; transport_refinement (c)-tagged entries.
- CompPoly GF(2^128) with certificate-based irreducibility: Zook's proof is over arbitrary
  characteristic-2 fields; GF(2^128) enters only through profile sizes (concrete instance GF8 :=
  GaloisField 2 8). Useful only for an executable link.

## Source list (titles as recorded in the lit files)

### lean_frameworks.md

- 1. ArkLib, legacy layer (`ArkLib/OracleReduction/`)
- 2. ArkLib interaction layer (`ArkLib/Interactive/`, 39.3k lines on `main`)
- 3. ArkLib protocol formalizations: size data (`ArkLib/ProofSystem/`, `main`)
- 4. ArkLib process documents (`docs/skills/discharge-lemmas.md`, `docs/kb/`, `docs/wiki/`)
- 5. VCVio (OracleComp)
- 6. PolyFun
- 7. CompPoly
- 8. Bosshard, Bootle, Sprenger: "Formal Verification of the Sumcheck Protocol" (Isabelle/HOL, CSF 2024)
- 9. Block, Garreta, Tiwari, Zając: "On Soundness Notions for Interactive Oracle Proofs" (ePrint 2023/1256)
- 10. Bünz, Chiesa, Fenzi, Wang: "Linear-Time Accumulation Schemes" (WARP, ePrint 2025/753)
- 11. Garreta, Mohnblatt, Wagner: "A Simplified Round-by-round Soundness Proof of FRI" (ePrint 2025/1993) and its Lean formalization
- 12. Math Inc.: ZKLinalg, "Certifying the FRI protocol"
- 13. Marmsoler: "Isabelle/STARK: A Formalization of zk-STARK in Isabelle/HOL" (arXiv 2608.01965)
- 14. Clean (zkSecurity; Verified-zkEVM/clean)
- 15. zkLean (Galois)
- 16. LeanZKCircuit (Nethermind)
- 17. Biswas, Dao, Ross, Thaler: "Jolt-QED: Formally Verifying Bytecode Expansions In Lean" (ePrint 2026/2157)
- 18. Klaus, Conejero, Tolmach: "A Rust-to-Lean Verification Pipeline with AI Provers" (arXiv 2605.30106)
- 19. Dziembowski, Fabiański, Micciancio, Stefański: "Game Hopping in Lean" (HOPSCOTCH, arXiv 2608.06261)
- 20. SSProve (Coq/Rocq)
- 21. CryptHOL Σ-protocols and commitments (Isabelle/AFP)
- 22. Constructive Cryptography in HOL (Isabelle/AFP)
- 23. Rothmann: polynomial commitments and KZG in Isabelle/CryptHOL (ePrint 2026/1490)
- 24. Firsov, Unruh: "Zero-Knowledge in EasyCrypt" (CSF 2023, ePrint 2022/926)
- 25. Barthe, Hedin, Zanella-Béguelin, Grégoire, Heraud: "A Machine-Checked Formalization of Sigma-Protocols" (CertiCrypt/Coq, CSF 2010)
- 26. Interaction Trees (Coq) and Loom (Lean): program-structure foundations
- 27. Polygero (Frigo, shelat), ePrint 2026/2481
- 28. Dao, Kominers, Thaler (and Zheng): RS list decoding / MCA beyond Johnson (ePrint 2026/2056) and binary-field counterexamples (ePrint 2026/2424)
- 29. Chai, Fan: "FRI Soundness Above the Johnson Bound via Threshold Halving" (ePrint 2026/858)
- 30. Verified zkEVM project (Ethereum Foundation)
- 31. Lean Refactor Arena entry (Cheng, arXiv 2611.13011)

### arklib_client_study.md

- 1. Spartan (ArkLib/ProofSystem/Spartan, 3,418 lines, 20 files)
- 1.1 File-by-file
- 1.2 Final theorems (quoted)
- 1.3 What Spartan proves and what it does not
- 2. The client interface
- 2.1 Objects a client defines
- 2.2 Proof obligations per stage
- 2.3 Library theorems that do the composition (signatures quoted from the pinned commit)
- 3. How ArkLib handles specific concerns
- 4. Mapping Zook's components to ArkLib
- 5. Line estimate for a Zook client on ArkLib, and what ArkLib lacks
- 5.1 Calibration from Spartan (measured)
- 5.2 Zook baseline (measured from `component-map.json`, code lines)
- 5.3 Estimate of a Zook client written against the pinned ArkLib (this is an estimate)
- 5.4 What ArkLib lacks for Zook (ranked)

### crypto_assistants.md

- A1. SSProve (Coq/Rocq)
- A2. Nominal SSProve
- A3. State-separating proofs (paper methodology)
- A4. CryptHOL (Isabelle/HOL)
- A5. Σ-protocols and commitments in CryptHOL (AFP `Sigma_Commit_Crypto`)
- A6. Simulation-based MPC proofs in CryptHOL ("How to Simulate It in Isabelle")
- A7. Constructive Cryptography in HOL (AFP)
- A8. FCF: Foundational Cryptography Framework (Coq)
- A9. CertiCrypt (Coq)
- A10. EasyCrypt standard library (hybrids, lazy/eager RO, plug-and-pray, averaging)
- A11. Zero-Knowledge in EasyCrypt (generic Σ-protocol theory)
- A12. Reflection, Rewinding, and Coin-Toss in EasyCrypt
- A13. Forking Lemma in EasyCrypt
- A14. Formally verifying Kyber, Episode V (EasyCrypt + Jasmin)
- A15. EasyUC (UC in EasyCrypt)
- A16. Clutch (Iris, asynchronous couplings)
- A17. Eris: error credits (Iris)
- A18. Approxis (Iris, approximate relational logic)
- A19. IPDL (Coq): equational proofs of protocols
- A20. CryptoVerif
- A21. Squirrel prover
- A22. Code-based game playing (Bellare–Rogaway)
- A23. Formal verification of the sumcheck protocol (Isabelle)
- A24. VCVio (Lean 4)
- A25. ArkLib (Lean 4): IORs, RBR, state restoration
- B1. Interactive Oracle Proofs and state-restoration soundness (BCS)
- B2. Fiat–Shamir: from practice to theory (origin of RBR soundness)
- B3. On Round-By-Round Soundness and State Restoration Attacks
- B4. On Soundness Notions for Interactive Oracle Proofs
- B5. Fiat–Shamir Transformation of Multi-Round Interactive Proofs
- B6. Algebraic Reductions of Knowledge (Kothapalli–Parno)
- B7. Building Cryptographic Proofs from Hash Functions (Chiesa–Yogev)
- B8. Universally Composable Security (Canetti)
- B9. A Zero Knowledge Sumcheck and its Applications
- B10. CryptoZoo: a viewer for reduction proofs (SSP)

### protocol_dsl.md

- A1. Almeida, Barbosa, Bangerter, Barthe, Krenn, Zanella-Béguelin: "Full Proof Cryptography: Verifiable Compilation of Efficient Zero-Knowledge Protocols" (ZKCrypt), ACM CCS 2012
- A2. Almeida, Bangerter, Barbosa, Krenn, Sadeghi, Schneider: "A Certifying Compiler for Zero-Knowledge Proofs of Knowledge Based on Σ-Protocols", ESORICS 2010
- A3. Barthe, Hedin, Zanella-Béguelin, Grégoire, Heraud: "A Machine-Checked Formalization of Sigma-Protocols", CSF 2010 (CertiCrypt/Coq)
- A4. Butler, Lochbihler: "Sigma Protocols and Commitment Schemes" (AFP `Sigma_Commit_Crypto`, CryptHOL, 2019; JAR 2020)
- A5. Almeida, Barbosa, Eldefrawy, Graham-Lengrand, Pacheco, Pereira: "Machine-checked ZKP for NP-relations: Formally Verified Security Proofs and Implementations of MPC-in-the-Head", arXiv 2104.05516 (CCS 2021)
- A6. Firsov, Unruh: "Zero-Knowledge in EasyCrypt", ePrint 2022/926 (CSF 2023)
- A7. Coglio, McCarthy, Smith: "Formal Verification of Zero-Knowledge Circuits", ACL2-2023 (EPTCS 393), arXiv 2311.08858
- A8. Singh, Gancher, Parno: "OwlC: Compiling Security Protocols to Verified, Secure, High-Performance Libraries", USENIX Security 2025
- A9. Haines, Goré, Tiwari: "Verified Verifiers for Verifying Elections", CCS 2019
- B1. Shen, Kashiwa, Kuper: "HasChor: Functional Choreographic Programming for All (Functional Pearl)", ICFP 2023 (PACMPL 7, DOI 10.1145/3607849)
- B2. Shen, Kuper: "Toward Verified Library-Level Choreographic Programming with Algebraic Effects", arXiv 2407.06509 (CP 2024 talk proposal)
- B3. Cruz-Filipe, Graversen, Lugović, Montesi, Peressotti: "Functional Choreographic Programming" (Chor-λ), arXiv 2111.03701 (ICTAC 2022)
- B4. Hirsch, Garg: "Pirouette: Higher-Order Typed Functional Choreographies", POPL 2022 (Distinguished Paper)
- B5. Åman Pohjola, Gómez-Londoño, Shaker, Norrish: "Kalas: A Verified, End-To-End Compiler for a Choreographic Language", ITP 2022 (LIPIcs 237, 27:1–27:18)
- B6. Cruz-Filipe, Montesi, Peressotti: "Certifying Choreography Compilation", ICTAC 2021 (LNCS, DOI 10.1007/978-3-030-85315-0_8), arXiv 2102.10698
- B7. Cruz-Filipe, Montesi, Peressotti: "A Formal Theory of Choreographic Programming", arXiv 2209.01886 (JAR 2023)
- B8. Castro-Perez, Ferreira, Gheri, Yoshida: "Zooid: a DSL for Certified Multiparty Computation", PLDI 2021
- B9. Böhler, Daniel, Richter, Weisenburger, Mezini: "Mechanizing Choreographic Programs and Hoare Logic with State Transformers", arXiv 2608.16346 (TyDe 2026), Lean
- B10. Qin, Peressotti, Montesi: "Mech: Mechanised Choreographic Programming", arXiv 2607.15174, Lean 4
- B11. Acay, Gancher, Recto, Myers: "Secure Synthesis of Distributed Cryptographic Applications", arXiv 2401.04131 (technical report of a CSF 2024 paper; Viaduct line)
- B12. Carbone, Veschetti: "A Probabilistic Choreography Language for PRISM", LMCS 22(4) 2026, arXiv 2503.08530
- B13. Bertoni, Giallorenzo, Peressotti: "Type-Based Enforcement of Non-Interference for Choreographic Programming", arXiv 2602.21630
- B14. Rastogi, Hammer, Hicks: "Wysteria: A Programming Language for Generic, Mixed-Mode Multiparty Computations", IEEE S&P 2014
- B15. Rastogi, Swamy, Hicks: "Wys*: A DSL for Verified Secure Multi-party Computations", arXiv 1711.06467 (POST 2019)
- C1. Xia, Zakowski, He, Hur, Malecha, Pierce, Zdancewic: "Interaction Trees", POPL 2020
- C2. ArkLib interaction layer (`ArkLib/Interaction/`), Quang Dao et al.; built on PolyFun `Interaction.TwoParty.Lens`
- C3. VCVio `OracleComp`, `simulateQ` and `IsQueryBound` (Dao, Tuma et al.)
- C4. Gancher, Sojakova, Fan, Shi, Morrisett: "A Core Calculus for Equational Proofs of Cryptographic Protocols" (IPDL), POPL 2023
- C5. Carette, Kiselyov, Shan: "Finally Tagless, Partially Evaluated: Tagless Staged Interpreters for Simpler Typed Languages", JFP 19(5) 2009
- D1. Barthe, Belaïd, Dupressoir, Fouque, Grégoire, Strub: "Verified Proofs of Higher-Order Masking", EUROCRYPT 2015
- D2. Barthe, Belaïd, Dupressoir, Fouque, Grégoire, Strub, Zucchini: "Strong Non-Interference and Type-Directed Higher-Order Masking", ACM CCS 2016 (ePrint 2015/506)
- D3. Bordes, Karpman: "Fast Verification of Masking Schemes in Characteristic Two", EUROCRYPT 2021 (ePrint 2019/1165), building on Belaïd et al. CRYPTO 2017's matrix model
- D4. Belaïd, Mercadier, Rivain, Taleb: "IronMask: Versatile Verification of Masking Security", IEEE S&P 2022 (ePrint 2021/1671)
- D5. Knichel, Sasdrich, Moradi: "SILVER – Statistical Independence and Leakage Verification", ASIACRYPT 2020 (ePrint 2020/634)
- D6. Barthe, Belaïd, Cassiers, Fouque, Grégoire, Standaert: "maskVerif: Automated Verification of Higher-Order Masking in Presence of Physical Defaults", ESORICS 2019
- D7. Bloem, Gross, Iusupov, Könighofer, Mangard, Winter: "Formal Verification of Masked Hardware Implementations in the Presence of Glitches", EUROCRYPT 2018 (ePrint 2017/897; the tool known as Rebecca)
- D8. Barthe, Gourjon, Grégoire, Orlt, Paglialonga, Porth: "Masking in Fine-Grained Leakage Models: Construction, Implementation and Verification", TCHES 2021(2) (ePrint 2020/603; the scVerif line)
- D9. Haagh, Karbyshev, Oechsner, Spitters, Strub: "Computer-aided proofs for multiparty computation with active security", CSF 2018 (ePrint 2018/502, arXiv 1806.07197)
- E1. Niu, Sterling, Grodin, Harper: "A Cost-Aware Logical Framework" (calf), POPL 2022
- E2. Barbosa, Barthe, Grégoire, Koutsos, Strub: "Mechanized Proofs of Adversarial Complexity and Application to Universal Composability", CCS 2021; ACM TOPS 26(3) 2023
- E3. Canetti, Stoughton, Varia: "EasyUC: Using EasyCrypt to Mechanize Proofs of Universally Composable Security", CSF 2019

### transport_refinement.md

- 1. Mathlib `Mathlib.Algebra.Group.TransferInstance` (`Equiv.mul`, `Equiv.monoid`, …)
- 2. Mathlib `Mathlib.Logic.Equiv.Defs`: quantifier congruence along an `Equiv`
- 3. Mathlib Translate framework (`to_additive`, `to_dual`) and unfold boundaries
- 4. Zulip: "transport tactic" (Lean 4 status of a transfer/transport tactic)
- 5. Cohen, Crance, Mahboubi: "Trocq: Proof Transfer for Free, With or Without Univalence"
- 6. Tabareau, Tanter, Sozeau: "The Marriage of Univalence and Parametricity"
- 7. Cohen, Dénès, Mörtberg: "Refinements for Free!" (CoqEAL)
- 8. Huffman, Kunčar: "Lifting and Transfer: A Modular Design for Quotients in Isabelle/HOL" and Isabelle's `HOL.Transfer`
- 9. Lammich: Automatic Data Refinement (Autoref) and the Monadic Refinement Framework (Isabelle AFP)
- 10. Ringer, Yazdani, Leo, Grossman: PUMPKIN PATCH ("Adapting Proof Automation to Adapt Proofs", CPP 2018)
- 11. Ringer, Porter, Yazdani, Leo, Grossman: "Proof Repair across Type Equivalences" (PUMPKIN Pi)
- 12. Viola, Fan, Ringer: "Proof Repair across Quotient Type Equivalences"
- 13. Klein, Andronick, Elphinstone, Murray, Sewell, Kolanski, Heiser: "Comprehensive Formal Verification of an OS Microkernel" (seL4)
- 14. Leroy: "A formally verified compiler back-end" (CompCert)
- 15. Frumin, Krebbers, Birkedal: "ReLoC Reloaded" (Iris refinement logic)
- 16. Xia, Zakowski, He, Hur, Malecha, Pierce, Zdancewic: "Interaction Trees"
- 17. Zakowski, He, Hur, Zdancewic: "An Equational Theory for Weak Bisimulation via Generalized Parameterized Coinduction"
- 18. Hur, Neis, Dreyer, Vafeiadis: Paco ("The Power of Parameterization in Coinductive Proof", POPL 2013)
- 19. Pous: "Coinduction All the Way Up"
- 20. Protzenko et al.: "Verified Low-Level Programming Embedded in F*" (Low*)
- 21. Fiat Cryptography (Erbsen, Philipoom, Gross, Sloan, Chlipala; S&P 2019) and its repository
- 22. Gross, Erbsen, Philipoom, Agrawal, Chlipala: "Accelerating Verified-Compiler Development with a Verified Rewriting Engine"
- 23. Almeida, Barbosa, Barthe, Grégoire, Koutsos, Laporte, Oliveira, Strub: "The Last Mile" (Jasmin → EasyCrypt)
- 24. Haselwarter, Hvass, Hansen, Winterhalter, Hriţcu, Spitters: "The Last Yard" (Hacspec + Jasmin + SSProve)
- 25. hacspec
- 26. Bhargavan, Buyse, Franceschino, Hansen, Kiefer, Schneider-Bensch, Spitters: "hax: Verifying Security-Critical Rust Software using Multiple Provers"
- 27. libcrux (Cryspen)
- 28. Ho, Protzenko: "Aeneas: Rust Verification by Functional Translation"
- 29. Aeneas repository: Lean backend, `step` (formerly `progress`) tactic and spec theorems
- 30. Ho, Boisseau, Franceschino, Prak, Fromherz, Protzenko: "Charon: An Analysis Framework for Rust"
- 31. Ho, Fournet, Protzenko, Naehrig, Clune, Longa, Boisseau, Leal Sánchez, Fromherz, Delignat-Lavaud: "Scaling Verification of Cryptographic Software with Aeneas, Rust, and Lean", and the Microsoft Research blog
- 32. Lattuada et al.: "Verus: Verifying Rust Programs using Linear Ghost Types"
- 33. Creusot
- 34. Lean module system: `module`, `public`, `@[expose]`, `import all` (Lean reference, v4.35.0)
- 35. `lake comparator` and `lake check` (Lean v4.35.0), formerly `leanprover/comparator`
- 36. `@[csimp]` and `@[implemented_by]` (Lean API docs)
- 37. `irreducible_def` (Mathlib) and reducibility statuses (Lean API)
- 38. Structure eta (Lean reference, "The Type System", v4.35.0)
- 39. `coinductive`, `coinductive_fixpoint`, `inductive_fixpoint`, `partial_fixpoint` (Lean v4.25.0–v4.35.0)
- 40. `mvcgen` / `vcgen` (Lean reference, v4.35.0)

### proof_engineering.md

- 1. Ringer, Palmskog, Sergey, Gligoric, Tatlock: "QED at Large: A Survey of Engineering of Formally Verified Software"
- 2. Matichuk, Murray, Andronick, Jeffery, Klein, Staples: "Empirical Study Towards a Leading Indicator for Cost of Formal Software Verification"
- 3. Klein, Andronick, Keller, Matichuk, Murray, O'Connor: "Provably Trustworthy Systems"
- 4. Erbsen, Philipoom, Gross, Sloan, Chlipala: "Simple High-Level Code For Cryptographic Arithmetic — With Proofs, Without Compromises" (Fiat Cryptography)
- 5. Wiedijk: "The de Bruijn Factor"
- 6. Ringer, Sanchez-Stern, Grossman, Lerner: "REPLICA: REPL Instrumentation for Coq Analysis"
- 7. Ringer, Porter, Yazdani, Leo, Grossman: "Proof Repair across Type Equivalences"
- 8. The mathlib Community: "The Lean Mathematical Library"
- 9. Mathematics in Lean, Chapter "Hierarchies"
- 10. Mathlib naming conventions
- 11. Simp guidelines ("simp" community page)
- 12. `@[simps]` (Mathlib.Tactic.Simps.Basic)
- 13. Translate framework behind `to_additive` / `to_dual` (Mathlib.Tactic.Translate.Core)
- 14. `grind` overview (Lean reference manual)
- 15. `grind` library annotation (v4.35.0 reference copy)
- 16. `grind` E-matching (v4.35.0 reference copy)
- 17. `grind` ring and field solver
- 18. Lean v4.22.0 release notes
- 19. Lean v4.12.0, v4.14.0 and v4.15.0 release notes (`bv_decide`, `decide +kernel`, configuration syntax)
- 20. Lean v4.20.0, v4.28.0, v4.33.0 and v4.35.0 release notes (`try?`, user `grind` attributes, `lake shake`, linters)
- 21. Lean tactic reference (`simp?`, `simp_all`, `simpa`, `grind?`, `exact?`, `apply?`, `rw?`, `lia`, `bv_decide`)
- 22. Module system (Lean reference, "Source Files and Modules")
- 23. `omega` (Lean.Elab.Tactic.Omega.Frontend)
- 24. Interactive Bitvector Reasoning using Verified Bit-Blasting (`bv_decide`)
- 25. `gcongr` (Mathlib.Tactic.GCongr.Core)
- 26. `bound` (Mathlib.Tactic.Bound)
- 27. `positivity` extensions (Mathlib.Tactic.Positivity.Core)
- 28. `linear_combination` (Mathlib.Tactic.LinearCombination)
- 29. `polyrith` (deprecated) → `grobner`
- 30. `compute_degree` / `monicity` (Mathlib.Tactic.ComputeDegree)
- 31. CharTwo lemmas (Mathlib.Algebra.CharP.Two)
- 32. BigOperators over `Fin` (Mathlib.Algebra.BigOperators.Fin)
- 33. Chlipala, *Certified Programming with Dependent Types*: "Proof by Reflection"
- 34. `norm_num` extensions (Mathlib.Tactic.NormNum.Core)
- 35. *Metaprogramming in Lean 4* (book)
- 36. `fun_prop` (Mathlib.Tactic.FunProp)
- 37. `congr!` (Mathlib.Tactic.CongrExclamation)
- 38. Aesop
- 39. LeanHammer: Zhu, Clune, Avigad, Jiang, Welleck, "Premise Selection for a Lean Hammer"
- 40. Lean-auto: Qian, Clune, Barrett, Avigad, "Lean-auto: An Interface between Lean 4 and Automated Theorem Provers"
- 41. Duper
- 42. lean-smt
- 43. Canonical: Norman and Avigad, "Canonical for Automated Theorem Proving in Lean"
- 44. Lean Copilot: Song, Yang, Anandkumar
- 45. LeanDojo / ReProver: Yang et al.
- 46. DeepSeek-Prover-V2: Ren et al.
- 47. Kimina-Prover Preview: Wang et al.
- 48. Goedel-Prover-V2: Lin et al.
- 49. Seed-Prover: Chen et al.
- 50. AlphaProof: Hubert et al., "Olympiad-Level Formal Mathematical Reasoning with Reinforcement Learning"
- 51. Aristotle: Achim et al., "Aristotle: IMO-level Automated Theorem Proving"
- 52. LeanAgent: Kumarappan et al.
- 53. LEGO-Prover: Wang et al., "Neural Theorem Proving with Growing Libraries"
- 54. VeriSoftBench: Xin, Chen, Durrett, Dillig, "Repository-Scale Formal Verification Benchmarks for Lean"
- 55. VeriBase: Zhang, Li, Chen, Zhou, Xie, Yao, "Automated Construction of Theorem Libraries for Software Verification"
- 56. Vero (Berkeley RDI): "Can AI agents build formally verified software repositories?"
- 57. APE-Bench: Xin, Li, Jin, Fleuriot, Li, "Evaluating Automated Proof Engineering for Formal Math Libraries"
- 58. ArkLib (Verified-zkEVM)
- 59. Clean (zkSecurity), "Clean" series
- 60. CertiPlonk (Nethermind)
- 61. Klaus, Conejero, Tolmach: "A Rust-to-Lean Verification Pipeline with AI Provers: An Experience Report"
- 62. `lake shake` (imports)
- 63. `#show_unused` (Batteries.Tactic.ShowUnused) and unused-declaration scripts
- 64. Linters: `linter.unusedTactic` (Mathlib), `unusedVariables` (core), and `lake lint --code-quality` (v4.35)

### agent_friendly_design.md

- 1. VeriSoftBench (Xin, Chen, Durrett, Dillig; arXiv 2602.18307, COLM 2026)
- 2. Vero (Ye, Lou, Sun, Song, Yan, Kasriel, Zhang, Yang, Kong, He, Song; arXiv 2608.13522)
- 3. VeriBase (Zhang, Li, Chen, Zhou, Xie, Yao; arXiv 2611.01743)
- 4. "Library Learning Doesn't" (Berlot-Attwell, Rudzicz, Si; arXiv 2410.20274, MATH-AI@NeurIPS'24)
- 5. LEGO-Prover (Wang et al.; arXiv 2310.00656)
- 6. miniCTX (Hu, Zhu, Welleck; arXiv 2408.03350)
- 7. SorryDB (Letson, Sarra, Poiroux, … Taelman; arXiv 2603.02668)
- 8. LeanAgent (Kumarappan et al.; arXiv 2410.06209)
- 9. LeanDojo / ReProver (Yang et al.; arXiv 2306.15626, NeurIPS 2023 D&B)
- 10. Lean Copilot (Song, Yang, Anandkumar; arXiv 2404.12534)
- 11. Lean Refactor Arena entry report (Cheng; arXiv 2611.13011, NeurIPS 2026 AI-for-Verifiable-Coding workshop)
- 12. FORALL-LEAN-AGENT (Lwin; arXiv 2610.00885, NeurIPS 2026 VeriCodeGen workshop)
- 13. AIProver (Jana et al.; arXiv 2610.05367)
- 14. LeanMarathon (Zhang, Sun, Suzuki, Lee, Liu; arXiv 2606.05400)
- 15. APOLLO (Ospanov, Farnia, Yousefzadeh; arXiv 2505.05758)
- 16. DeepSeek-Prover-V2 (Ren et al.; arXiv 2504.21801)
- 17. Hilbert (Varambally et al.; arXiv 2509.22819, ICLR 2026)
- 18. Goedel-Prover-V2 (Lin et al.; arXiv 2508.03613)
- 19. Kimina-Prover Preview (Wang et al.; arXiv 2504.11354)
- 20. Seed-Prover (Chen et al.; arXiv 2507.23726)
- 21. Aristotle (Achim et al., Harmonic; arXiv 2510.01346)
- 22. AlphaProof (Hubert et al., Nature 2025)
- 23. AxiomProver at Putnam 2025 (Axiom Math)
- 24. LeanPolish dataset (anonymous; Hugging Face)
- 25. Formal Conjectures (Firsching, Lezeau, Mercuri, Horváth, Dillies, Sönne, Wieser, Zhang, Hubert, Agüera y Arcas, Kohli; arXiv 2605.13171)
- 26. Anthropic: formalizing Fermat's Last Theorem (with Prove2Me), 2026
- 27. Prove2Me (Chen, Lu, Marwaha, Peng, Yuen; NeurIPS 2026; preprint 2608.28433)
- 28. Math Inc. Gauss: strong Prime Number Theorem (2025)
- 29. Math Inc. Gauss: sphere packing in dimensions 8 and 24 (2026)
- 30. Lean Zulip FLT thread: "accelerating FLT (with tactics or AI)"
- 31. PFR project reflections (Tao et al., Lean Zulip, Dec 2023)
- 32. Equational Theories Project (Bolan, Breitner, Carlini, Tao, et al.; arXiv 2512.07087)
- 33. Carleson project (Becker, van Doorn, et al.)
- 34. leanblueprint (Massot)
- 35. comparator (Lean FRO), now `lake comparator` / `lake check` in Lean v4.35.0
- 36. lean4checker (now `leanchecker` in the toolchain) and SafeVerify
- 37. ArkLib agent and contributor guides (Verified-zkEVM/ArkLib, main as of 2026-12-04)
- 38. Lean module system: visibility and `@[expose]` (Lean reference manual)
- 39. seL4 (Klein et al., SOSP 2009) and project statistics
- 40. Lean FRO Year 4 Part 1 roadmap (Sep 2026 – Feb 2027)
- 41. "Growing Mathlib: maintenance of a large scale mathematical library" (Baanen, Ballard, Commelin, Chen, Rothgang, Testa; arXiv 2508.21593)
- 42. "The Network Structure of Mathlib" (Li, Peng, Severini, Shafto; arXiv 2604.24797)
- 43. Unused-declaration detection (Lean Zulip "how to get unused declarations?")
- 44. tryAtEachStep (Renshaw)
- 45. lean-lsp-mcp (Project Numina)
- 46. LeanSearch (Gao, Ju, Jiang, Qin, Dong; arXiv 2403.13310, EMNLP 2024 Findings) and Loogle (Breitner)
- 47. lean4-skills (Freer), Claude Code plugin

### audit_and_snark_formalizations.md

- 1. Bailey & Miller, "Formalizing Soundness Proofs of Linear PCP SNARKs", USENIX Security 2024
- 2. Lean reference, "Validating Proofs" (v4.35.0)
- 3. SafeVerify (GasStationManager; fork by mistralai)
- 4. leanprover/comparator

### gap_sweep.md
Veil (verse-lab, CAV 2025); PolyFun (Verified-zkEVM); Lampe (Reilabs) + Clap-lean; CSLib;
cslib-frontier (née complexitylib); Isabelle AFP Sumcheck_Protocol (CSF 2024) + StateSync-GKR;
GordieHowe (Sharp, Grubbs); leanerVM (Verified-zkEVM, Flock); leanVM formal/ (leanEthereum);
folding schemes (none mechanized); SP1 Hypercube in Lean + EF audit; other Verified-zkEVM
infrastructure, RISC Zero; LeanArchitect + import-graph; LeanSSR; infotheo.
