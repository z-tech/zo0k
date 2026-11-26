# H02 — independent kernel/dependency and semantic-closure audit of the Bizook capstone

Auditor: independent H02 reviewer, 2026-11-21. Lake root `/Users/zitek/Documents/GitHub/bizook`.
Read-only on the repository except `evidence/H02/` (files listed in §7). All builds and Lean runs
were done in a private APFS clone `/private/tmp/h02-audit/` (dependency packages cloned, NOT
modified; the repo's own `.lake/packages` was never written). Nothing a worker wrote was taken on
trust: every claim below marked VERIFIED was re-derived by a command or a Lean file whose output is
in this directory. (A parallel run by another session writes to `evidence/H02/r2/`; I did not read
its results for this report and did not modify it.)

**Status: FINAL — verdict PASS (ACCEPT WITH CORRECTIONS), §6.** Completed 2026-11-22 after two
session interruptions; every result below was produced in this run's clean clone.

## 0. Inputs (frozen during the audit)

* Source snapshot: `source_sha256_original.txt` — sha256 of all 153 Lean sources of the four
  project libraries plus `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` (manifest sha
  `74e184ef…`). Re-hashed at 14:34 (unchanged) and at the end of the audit (15:25): every one of
  the 153 files unchanged; two NEW files had appeared, `Bizook/Capstone/Work/H04All.lean` and
  `Work/V04All.lean` (written 15:16/15:23 by another worker for SPEC v3.4, which also replaced
  `evidence/G03/SPEC.md` v3.3.1 by v3.4 at 14:58). They are NOT imported by `Bizook.lean` (hash
  unchanged), hence not in the default build nor in the audited closure, and are NOT audited
  here (see §6, item 1). The clean copy was hash-identical to the snapshot before building.
* Post-audit check (2026-11-22 00:31): 152 of the 153 snapshot files are still byte-identical; since
  the audit `Bizook.lean` was changed to import `Work/H04All` and `Work/V04All` (the nine-size
  extension). That extension is outside this audit; it has its own delta audit
  (`evidence/H02/delta/AUDIT.md`, by another session — not re-derived here).
* Key hashes (current = recorded in `evidence/H00/sha256.txt`, `evidence/H04/SHA256SUMS`):
  `Review/IOPContract.lean` `1d8c608a…` (contract UNCHANGED), `Review/ProofTargets.lean`
  `207dedc4…`, `Capstone/TargetsRev2.lean` `f892871d…` (rev 7), `InterfacesRev2.lean` `507838dd…`,
  `GenericTargets.lean` `d296361…`, `Targets.lean` `c7be603f…`, `Field.lean` `2999f609…`,
  `Work/H00.lean` `c510f011…`, `Work/H04.lean` `f1d6a086…`. `TargetsProfiles.lean` is `42cdc1a4…`
  (recorded in `evidence/{S06,V01,V04}`; at audit time NOT in `evidence/G06/SHA256SUMS`, which
  stopped at rev 3 `a1fe95bb…` — nit N1; FIXED since: the coordinator added it, re-checked
  2026-11-22).
* Dependency pins (VERIFIED, `git rev-parse HEAD` + `git status --porcelain` in every package):
  z-lean (`sumcheck`) `d6202f1f…`, ArkLib `51a35e41…`, CompPoly `a1ac8925…`, mathlib `56a00585…`,
  VCVio `fc54dd3d…`, PolyFun `d3ec3a41…`, QuantumFoundations `901aaab7…`, cslib `5b56df99…`,
  batteries `66e46918…`, aesop `4a174c49…`, Qq `dce0ad79…`, plausible `dfa4f381…`,
  importGraph `a41f0e9a…`, proofwidgets `df72b022…`, LeanSearchClient `d6b4c7be…`, Cli `c24fe607…`:
  every HEAD equals `lake-manifest.json`, no tracked modification, no untracked source file.
  `credential_policy` is a PATH dependency (not git-pinned; nit N2) — it is outside the capstone's
  dependency closure (the A.3 per-package table has no `CredentialPolicy` constant).

## A. Kernel / dependency

### A.1 Clean rebuild — VERIFIED (`Build_clean.out`)
APFS clone, `.lake/build` of the project and of `credential-policy` deleted, `lake build` (default
targets) in ONE uninterrupted run: **`Build completed successfully (4106 jobs)`**, `EXIT=0`.
152 modules compiled from source (118 `Bizook.*` incl. all 63 `Capstone.Work.*`, 10 `Review.*`,
8 `Upstreaming.*`, 14 `Zook.*`, 2 `CredentialPolicy*`); dependency oleans replayed from the pinned
checkouts. 0 errors, 0 `declaration uses 'sorry'`; warnings are deprecations / style linters and
the `overlappingInstances` linter on leaf targets of `TargetsRev2` (two `[CharP F 2]` binders, a
`Prop` class — harmless). A second `lake build` immediately after is a no-op (0 modules built).
(An earlier attempt was interrupted by a session restart and overlapped with its own resumption;
that log was discarded and the copy rebuilt from scratch — the log here is the clean single run.)

### A.2 Axioms — VERIFIED (`AxiomAudit.lean` / `AxiomAudit.out`, run against the clean build)
* **Every constant** (theorems, defs, instances, auxiliary/internal declarations: **596**) declared
  in `Work/{H00,H04,S01,S06,M07,M08,V01,V02,V03,V04,P05}` was passed to `Lean.collectAxioms`:
  none uses anything outside `{propext, Classical.choice, Quot.sound}` (per module: H00 22, H04 14,
  S01 14, S06 17, M07 16, M08 16, V01 63, V02 36, V03 76, V04 263, P05 59).
* `#print axioms` of `H00.target`, `H00.named`, `H00.rs`, `H00.capstone_profile`, `H04.target`,
  `H04.profile`, `H04.corollary_bizookModel128`, `H04.corollary_profile`,
  `H04.capstone_profile128`: `[propext, Classical.choice, Quot.sound]` each.
  (The brief's `H04.corollary_bizook128` is named `H04.corollary_bizookModel128` in the code.)
* **Environment-wide axiom census** (every `axiomInfo` in the whole imported environment of
  `import Bizook`, i.e. Mathlib/ArkLib/z-lean/CompPoly/VCVio/… included): exactly 12 —
  `propext`, `Classical.choice`, `Quot.sound`, `sorryAx` (declared, never reached), and Lean's
  `unsafe` compiler-internal ones (`lcAny`, `lcCast`, `lcErased`, `lcProof`, `lcUnreachable`,
  `lcVoid`, `Quot.lcInv`, `isScalarObj`; unusable by safe declarations). **No custom axiom
  anywhere in the dependency graph.**
* **`native_decide` / `ofReduceBool`**: in Lean 4.35 `Lean.ofReduceBool`, `Lean.ofReduceNat` and
  `Lean.trustCompiler` no longer exist; each `native_decide` use instead adds a per-use axiom
  `<decl>._native.native_decide.ax_…` (probe `NativeProbe.lean`/`.out`: `probeNative` depends on
  `[probeNative._native.native_decide.ax_1_1]`; the three old names are absent). The census above
  contains **no such axiom**, so `native_decide` is used NOWHERE in the imported environment —
  stronger than a text scan.
* **`decide +kernel`** (fixed-string scan, `TextScan.out`): **29 textual occurrences on 27 lines in
  3 files = 28 tactic uses + 1 docstring mention** — `Work/V03.lean` 1 (`budgetHyp_rsParams20`),
  `Work/V04.lean` 17 tactic uses (several under `<;>`, i.e. more kernel-decided goals) + 1 docstring
  mention (rule/table equalities, `grid`, `admissibleN`, `V04profile`, cost/ledger tables), and
  `Review/EIDStructuredTests.lean` 10 (on 8 lines; EID tests, outside the capstone closure).
  `decide +kernel` makes the kernel itself evaluate the `Decidable` instance and builds
  `of_decide_eq_true (Eq.refl true)`; it adds NO axiom (probe: `decide +kernel` proof "does not
  depend on any axioms"), in contrast to `native_decide`. All V03/V04 uses evaluate exact `ℕ`/`ℚ`
  arithmetic on profile data (GMP-accelerated kernel `Nat` operations, the same trusted base as
  every Lean proof). (The peer-reported rev-1 scan reading "decide +kernel: 0 hits" was a regex
  artefact — `+` read as a quantifier; rev 2 of `TextScan.out` uses `grep -F` throughout and also
  fixes `debug.`, `ofReduce…` and `@[extern`.)
  Current tree (2026-11-22, `grep -F`, incl. the post-audit files): 43 occurrences on 41 lines —
  V03 1, V04 18, **V04All 14** (new, delta-audited), `Review/EIDStructuredTests` 10 (8 lines);
  `native_decide` still prose-only.

### A.3 Forbidden constructs — VERIFIED (`TextScan.out` fixed-string scan + `AxiomAudit.out` closure)
* Project sources (`Bizook/ Review/ Zook/ Upstreaming/` + root files, 153 files): `unsafe`,
  `implemented_by`, `@[extern`, `partial def`, `skipKernelTC`, `debug.*`, `addDecl`,
  `WithoutChecking`, `unsafeCast`, `run_cmd`, `elab`, `macro`: **0 hits**. `opaque`: 1 hit, a
  docstring word. `axiom`/`sorry`/`admit`/`native_decide`: 44/42/9/40 lines, ALL prose (docstrings
  saying "no sorry, no axiom…", "#print axioms", "admit a …") — listed line by line in
  `TextScan.out`.
* `set_option`: `synthInstance.maxHeartbeats 400000` once (a sanity `example` in `TargetsRev2`),
  `maxHeartbeats 1000000` / `maxRecDepth 10000` in `Review/EIDStructuredTests.lean` (not in the
  capstone). No `maxHeartbeats 0`; heartbeats never affect soundness.
* **Headline dependency closure** (types + values + proofs of the 11 headline theorems): **43,075
  constants** (Mathlib 32,268; core 6,876; Bizook 2,790; ArkLib 619; Batteries 146; Upstreaming 111;
  VCVio 106; Review 77; CompPoly 43; Cslib 37; z-lean 1 (`LinearCodes.seedProb`, a def); Aesop 1).
  Axioms reached: the standard three. Unsafe constants: none. `partial` defs: none. `opaque`
  constants: 22, all Mathlib `irreducible_def` wrappers (`Real`, `Polynomial`, `MeasureTheory`, …,
  each with a proved defining equation) or core (`Lean.opaqueId`, `String.Internal.append`) —
  **none project-level**. `implemented_by`/`extern`: 64 core primitives (`Nat.add`, `Int.mul`,
  `Array.push`, …) — none project-level (they only matter for compiled code, never for the kernel).
* **External theorems actually used**: the closure reaches 732 ArkLib/CompPoly/VCVio/z-lean
  theorems and definitions — 578 theorems (ArkLib 488, CompPoly 34, VCVio 56) and 154 definitions
  (incl. the single z-lean constant, the def `LinearCodes.seedProb`). Every one of the 578
  theorems has its own `collectAxioms` inside the standard three (453 use all three, 78 only
  `propext`, 36 `propext+Quot.sound`, 5 only `Quot.sound`, 6 none); full list in `AxiomAudit.out`. ArkLib's module
  `BerlekampWelch/Sorries.lean` is reached (`linsolve`, `linsolve_some`, `linsolve_none`): despite
  its name it contains no `sorry`; `linsolve` is a classical solver
  (`if h : ∃ x, A.mulVec x = b then some (Classical.choose h) else none`) — this is the D-4
  noncomputability, see B.6.

### A.4 Classical choice inside DEFINITIONS (`AxiomAudit.out` "STATEMENT CLOSURE")
Statement closure (types + definition bodies, proofs excluded): 4,581 constants, 568 project-level
defs, 31 of them `noncomputable`: `RSParams.toParams`, `rsFam`, `decSpec`, `C07.{bwDecCol,
decColRS, novelCoeffs, triCoeffs}`, `R00.{chain, D1, D2}`, `F03.residualMLE`, `V04.rsParams`,
`P05.{bizookModel128, bizookChain}`, the H04 `slot*` abbrevs, `Profiles.{gf128Basis,
gf128Field}`, `field128Fintype`, `NovelBasis.{What, Wpoly, basis}` and five
`instDecidableEqField128`. Reasons: Mathlib `Polynomial` arithmetic and `GaloisField` are
noncomputable; `field128Fintype = Fintype.ofFinite`; `DecidableEq Field128 = Classical.decEq`;
`gf128Basis = Module.finBasisOfFinrankEq … field128_finrank`; ArkLib `linsolve`.
Defs whose body mentions a choice constant directly: 8 — the five `Classical.decEq` instances,
`LevelCode.CA` (`Classical.propDecidable` for a counting filter), `decSpec` (`if h : ∃! v, … then
some h.exists.choose`), `R00.chain` (`propDecidable`; a proof device). **None hides an unproved
existence**: every `choose` is guarded by a proof (`dite` on `∃`, or a proved `finrank`), and
every `Fintype`/`DecidableEq`/`Decidable`/`Nonempty` instance is subsingleton data or a `Prop`.
The project declares NO data instance that could change a statement's meaning (no `Field`,
`CharP`, `Module` instance on GF(2^128); `#synth` gives Mathlib's `instFieldGaloisField 2 128`,
`instCharPGaloisField 2 128` — `Semantics.out` §1).

### A.5 Kernel replay — VERIFIED (`KernelReplay.out`)
`leanchecker` (the toolchain's lean4checker, `src/lean/LeanChecker.lean`: for each module rebuild
the environment from its imports and re-add EVERY declaration of the module through the kernel;
detects declarations that entered the environment unchecked / environment hacking) was run once
per module over the **75 project modules in the import closure of `Bizook.Capstone.Work.H04`**
(67 `Bizook.*` incl. all 63 `Capstone.Work.*` it reaches, `Review.{IOPContract,ProofTargets,R1CS}`,
5 `Upstreaming.*`), against the clean build: **75/75 rc = 0, all logs empty**
(`# DONE … modules=75 nonzero_rc=0 nonempty_logs=0`). A first all-`Bizook.*` single-process run was
stopped under memory pressure and superseded by this per-module run.

**Independent re-check of the whole headline closure — VERIFIED (`IndependentKernel.out`).**
`lake env leanexport Bizook.Capstone.Work.H04 -- H00.target H00.capstone_profile H04.target
H04.profile H04.corollary_bizookModel128 H04.corollary_profile` exported the six headline theorems
with ALL transitive dependencies (lean4export 3.1.0; 285,936,824 bytes, 5,334,828 lines). Then:
(1) `leanchecker --from-export` — Lean's kernel replays the export into an EMPTY environment
(Mathlib/ArkLib/project alike, independent of the `.olean`s): "Lean default kernel accepts the
solution", rc 0; (2) `nanoda_bin` 0.4.19 — an independent type checker written in Rust, permitted
axioms ONLY `propext`, `Classical.choice`, `Quot.sound` with `unpermitted_axiom_hard_error: true`:
**"Checked 43758 declarations with no typechecker errors"**, rc 0 (its one "pretty printer error:
Unable to print axioms" is a display message, not a check; a first attempt failed only at config
parsing and is kept in the file).

## B. Semantic closure

### B.1 Exact headline types (`Semantics.out` §0, `#check @…` / `#print`)
* `H00.target : ∀ {F} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q} (P : Params F p q)
  (idx : SparseIndex F p q) (decCol : ColDecoder F n0 K0) (ca : CACounts) (ca2 : ℕ),
  G06R2.H00.Target P idx decCol (P00.prover P.code idx.denote) (P01.verifier P.code idx.denote)
  (R00.chain idx.denote P.code (P01.verifier …)) (M02.psi P.code idx.denote) M02.canon ca ca2`,
  and `H00.Target … := CodeHyps P.code P.shape ca ca2 → C07.DC P.code n0 K0 rad0 decCol →
  V03.budgetHyp ca ca2 P → capstoneFor (mkModel P idx prover verifier (declaredLedger ca ca2 q
  P.shape)) ∧ S06.Target … ∧ privacyWithFor (mkModel …) (Chals × SimCoins) (M03.simOf verifier Psi
  canon)`. `[CharP F 2]` IS in the binder list (D5 class: fine).
* `H04.target mode : G06R2.H04.Target mode slotProver slotVerifier slotDecCol slotC slotPsi
  slotCanon`, i.e. `∀ p q (P : RSParams Field128 p q) idx, p+q ≤ 2^24 → P.knowledgeBudget = 1/2^100 →
  V03.budgetHyp (caOf mode) n2 P.toParams → capstoneFor (mkModel P.toParams idx (P00.prover …)
  (P01.verifier …) κ) ∧ (∃ hterm, knowledgeWithFor … Unit (EB (rsFam β) (C07.decColRS P) …)
  (nativeState …)) ∧ privacyWithFor … (M03.simOf …)`, with the slot abbrevs printing as exactly the
  P00/P01/C07/R00/M02 producer definitions.
* `H04.profile mode k (hk : k ∈ [16,19,20,23,24]) (idx : SparseIndex Field128 64 (2^k−64))` and
  `H04.corollary_profile`: the same three conclusions at `V04.rsParams mode k hk`, NO premise.
  `H04.corollary_bizookModel128`: the same at every `RSParams Field128 p q` under the three frozen
  premises, stated for the named model `P05.bizookModel128 P idx mode`.

### B.2 What the conclusion means — auditor's restatement, KERNEL-CHECKED
`Semantics.lean` §2 `profile_semantics` states, in the contract's own vocabulary and with no
project-level wrapper, what I expect the GF(2^128) headline to say, and proves it from
`H04.profile` by unfolding only (`[propext, Classical.choice, Quot.sound]`): for
`π := mkIOP (P00.prover (rsFam β) idx.denote) (P01.verifier (rsFam β) idx.denote)`,
`R := idx.denote.Sat`, `κ := declaredLedger (caOf mode) n2 (2^k−64) shape`:
1. `π.Complete R` — perfect completeness (Def. 23.1.1, probability exactly 1);
2. `π.KnowledgeSound R κ` — the UNCHANGED contract RBR knowledge soundness (Def. 31.1.6);
3. `π.ZeroKnowledge R (fun _ => 0)` — perfect HVZK;
4. `π.QueryComplexity (queries 64 (2^k−64) shape)`;
5. `∀ x, (∀ j, 0 ≤ κ_{j+1}) ∧ Σ_j κ_{j+1} ≤ 1/2^100`;
6. `∃ S, KnowledgeSoundWith π R κ Unit (fun x pf _ => D_B x (pf ⟨0,_⟩)) S` — (2) with the NAMED
   straight-line extractor: coins `Unit`, reads only the FIRST proof string, mentions no challenge,
   no relation, not even `x` (`D_B` ignores it);
7. `∀ x w, R x w → ∀ test, Pr[test(view x w)] = Pr[test(simOf … x c)]` — the NAMED simulator, a
   function of `x` and its own coins `Chals × SimCoins` only, has EXACTLY the honest view law,
   jointly over the whole `View` (x, all challenges, all answers).
`generic_semantics` does the same for `H00.target` over every finite char-2 field (`Σκ ≤
P.knowledgeBudget < 1`). `capstoneFor m` unfolds to `Model.Capstone m = Contract m ∧ BoundsValid
m`, `Contract m = m.protocol.Fulfils R m.bounds.knowledgeError m.bounds.privacyError
m.bounds.queries` (`#print` in `Semantics.out`); the five parts are assembled by the contract's
`capstone_of_parts` at ONE `m` (H00.lean §1–2), so they concern the same coins, challenges,
`len`, prover, verifier/query program and ledger.

### B.3 Each conjunct is non-trivial
* **Coin spaces**: `Coins = F^{3ℓ+1} × F² × pads × masks × F^{κ2} × F^{NS} × F^{K2}` (P05
  `card_coins = |F|^coinDim`); challenges are `F`, `F^ℓ`, `QueryTuple t n × F^t` (with
  replacement), `QueryTuple × QueryTuple`; all finite, nonempty, never `Unit`/`Empty` inside the
  schedule (`barrier` only out of range). `1 ≤ t ≤ κ` per level (`LevelAdm`), so no query round is
  degenerate.
* **Budget**: `budgets.knowledge = P.knowledgeBudget` (`2^-100` at the profiles), `< 1` demanded by
  both `budgetHyp` and `BoundsValid`; `privacyError = privacyBudget = 0`.
* **Verifier**: `P01.verifier = readThenDecide (M02.readList ρ) (decide ∘ termOK …)` — reads a
  ρ-determined list of cells, then decides SPEC §7.2's terminal checks (final linear equation plus
  `enc(u_a)[Q_i]`, `enc₂(u₂)[S2_i]` spot checks) on R00's stage machine. It is not constant
  (`P05.verifier_nonconst`), not a satisfiability search (no `∃`, `Sat` or witness in its
  definition), and every explicit message (mask sum, front/gadget/fold messages, `µ'`, the whole
  terminal vector) is in the read list (`P01.rev_*`).
* **Extractor**: `E_B = firstMessageExtractor π D_B`, `D_B = extractCore decCol (enc b n0 K0)
  (n0 − rad0) (wpart l0 q) 0 ∘ firstWordOf` — column-wise decoding, common-agreement check,
  projection to the first `q` message cells, default `0`. No search over witnesses.
* **Simulator**: `simOf verifier Ψ canon x (ρ, y) = (x, ρ, answers of the verifier's own read
  program on Ψ x ρ (canon ρ y))`; `Ψ = M02.psi b cs` has no witness argument by type and
  `Work/M02.lean` contains no `Classical`, `choose`, `.Sat` or `∃ w` (grep) — no witness search.
  (G06_review M03 CONCERN closed.)
* **Ledger κ**: rows `ℓ/|F|, 1/|F|, 3/|F|, 2/|F|, 2/|F|, (ca+2)/|F|, (1−δ)^t+1/|F|,
  (ca_last+ca2+1)/|F|, max((1−δ)^t,(1−δ₂)^{t2})`, statement-independent, `= model.bounds` by `rfl`
  (P05), `Σ = V03.closedForm` (V03 `sum_declared_eq`). Not vacuous — see B.7.
* **Query bound**: per-string DISTINCT reads `≤ queriesOf kind` (e.g. at 2^24 level 0 `16·151 =
  2416` of `4,194,304·16` cells; totals 5,637/7,312/7,678/9,288/9,654 and 9,757 for the fallback
  2^24 shape — V04 `cost_table`). Symbols are single field elements (`Sym = fun _ => F`): no
  oracle-symbol inflation.
* **Relation**: `idx.denote.Sat x w = Zook.R1CS.Sat (Review Def. 11.2)` on square matrices over
  `Fin p ⊕ Fin q`, `z = Sum.elim x w` — the ORIGINAL R1CS, public input `x` bound (no Boolean
  restriction; witnesses arbitrary field elements). `Semantics.lean` §4 `denote_surjective`
  (proved): every `Zook.R1CS F (Fin p) (Fin q)` is `idx.denote` of some sparse index, so `∀ idx`
  ranges over ALL R1CS instances of that size. The verifier consumes `x` itself: R00's stage
  machine starts from `start0` = kernel `σ1` built from `cs` and `muBatch` with the public parts
  `zA/zB/zC(w = 0)` of `(x, ·)` — public inputs are bound in the decision, not only in `R`.

### B.4 Earlier review defects D1–D5 against the FINAL targets
* **D1** (H04 free model, sat-oracle vacuity) — RESOLVED. `H04.Target` takes slot FAMILIES over
  `(P, idx)` (rev 7; `P05.h04_protocol_indep_idx` explains why `idx` is needed) and the theorems
  `H04.{target,body,profile,corollary_*}` pin them to the producer definitions; the conclusion is
  about `mkModel … (P00.prover …) (P01.verifier …) κ`, the named model.
* **D2** (I04 without DC/U) — not in the headline; `I04.agree` now carries `C07.DC` and U.
* **D3** (S06/I06 without DC) — RESOLVED: `S06.Target` = `CodeHyps → C07.DC → ∃ hterm, …`, code
  fixed to `P.code` (no free `b`); `C07.DC` is an explicit H00 premise, discharged for RS.
* **D4** (V04general false) — not claimed; `V04.not_v04general` PROVES its negation for the SM-R
  rule; `admissibleN` gives the exact admissible set `{16,19,20,23,24}` for `6 ≤ k ≤ 24`, `p = 64`.
* **D5** (dropped `[CharP F 2]`) — all headline objects carry it (`Generic.Candidate`, `Params`,
  `RSParams`, `H00.target` binders). Leaf targets now have it explicitly (twice — linter warning).
* **Missing `Adm`** (same class, found after the review) — `P02/P03/P04/M05.unif` carry `Adm p q sh`
  since rev 5, `M07` since rev 6; `H00/S01/M08/S06/V01/V03` take `P : Params`, whose field `P.adm`
  supplies it, so no headline statement is about an inadmissible shape.
* **Free κ / C / decoder / CA counts** — in `H00.Target` κ is NOT free (it is `declaredLedger ca
  ca2 q P.shape`); `C` is a slot instantiated to `R00.chain`; `decCol` is constrained by `C07.DC`;
  `ca, ca2` are universally quantified but constrained by `CodeHyps` (CA) and `budgetHyp`.
  The frozen S02/S03/S04/I06 (free κ) and S05/I05 (free C/D) are false or trivial at arbitrary
  slots, as H01 notes; H00 uses them ONLY through `S06.target` / `I07.instance_mk`, which are stated
  at `P01.verifier`, `declaredLedger` and `R00.chain` — VERIFIED by reading `H00.lean`/`S06.lean`
  and by the kernel (the `*_part` theorems' types spell out the single model).
* `TerminalLaw` is a telescoping tautology for any chain whose last link is the decision; the
  content of KS is the round-1 and round-step bounds (I06) — so the choice of `R00.chain` cannot
  make KS vacuous (and B.7 shows it is not).

### B.5 Ledger and budget claims
`κ = declaredLedger` (P05 `knowledgeError_eq`, `rfl`); `Σκ = closedForm`; `closedForm ≤ 2^-100`
is PROVED only (i) at the five exhibited SM-R profiles, both G-4 modes (V04, `decide +kernel` on
exact rationals; e.g. factor-1 `Σκ·2^100 ∈ [0.742,0.743], [0.588,0.589], [0.639,0.640],
[0.862,0.863], [0.932,0.933]`), and (ii) by this audit at a tiny hand-made shape (B.7). Elsewhere
`budgetHyp` is an explicit premise. The factor-1 table FAILS the column-union ledger at 2^24
(V04 `not_v04profile_columnUnion_smrProfile`); the fallback table passes both.

### B.6 Hidden dependencies checked
* **Q4 / terminal accounting**: `q4_irrelevant` (`rfl`): the named model is literally the same
  object for every `TerminalAcct`; Q4 only decides whether a `Params` with that accounting exists
  (`terminalOK` field). The profiles use the default reading (A) `{reading := .ua, bound := 512}`;
  reading (C) `u_a+u2` FAILS 512 at 2^16/2^20/2^24 (V04). So the "terminal ≤ 512 cells" D-3 claim
  depends on Q4; the security statements do not.
* **CA counts / G-4 mode**: change the ledger only, never the protocol (`protocol_indep_ca`, `rfl`).
* **D-4 decoder**: the generic H00 holds for ANY `decCol` with `C07.DC` (a classical unique decoder
  would do); the RS/GF(2^128) forms pin `C07.decColRS` = ArkLib BW (`linsolve` = `Classical.choose`
  of a solution of the BW linear system) + degree check + triangular novel-basis coefficients.
  It is `noncomputable`; its VALUE is choice-independent (C07 `bwDecCol_eq_some_iff/none_iff`:
  extensionally the unique decoder at radius `rad0`). "Named explicit extractor" is therefore
  correct as an algorithm description, but the Lean object is not executable and no runtime bound
  is proved (B01 is paper-level; E01–E04 not done).
* **Exhibited-size restriction**: stated explicitly in H00/H04/V04 docstrings and tasks.json; the
  premise-free GF(2^128) form is proved at `p = 64`, `N = 2^k`, `k ∈ {16,19,20,23,24}`; the SM-R
  rule has NO admissible shape at the other `2^k`, `6 ≤ k ≤ 24` (V04 `noShape`). It is a property of
  the parameter RULE, not of the theorem: B.7 discharges every premise at `p = q = 1`.
* **Field**: `Field128 := GaloisField 2 128` (`abbrev`; `rfl` in `Semantics.lean`), Mathlib's
  splitting-field construction; card `2^128` for every `Fintype` instance (subsingleton), finrank
  128 over `ZMod 2`. The RS domain basis `β` is `Module.finBasisOfFinrankEq` — SOME basis chosen by
  choice, proved 𝔽₂-independent; the theorems hold for every `RSParams`, i.e. every independent
  `β`, so the choice is immaterial to truth but means the concrete GF(2^128) model is not
  "explicit bytes" (as Field.lean says).

### B.7 Adversarial checks on tiny instances — KERNEL-CHECKED (`Semantics.lean` §5–§7)
I tried to break the headline semantics rather than its proofs (the proofs are kernel-checked; a
"counterexample" could only be a meaning gap):
* **Generic contract lemma** `H02Sound.accept_le_sum` (my own, from `Review/IOPContract.lean`
  only): `π.KnowledgeSound R κ → (∀ w, ¬ R x w) → ∀ pf, Pr_ρ[π.decision x pf ρ] ≤ Σ_n κ_{n+1}(x)`
  (state-function laws + a swap bijection + union bound; standard axioms). This is the D3
  "RBR ⇒ soundness" step the G06 review left on paper.
* **Exhibited profiles** (`profile_soundness`): for every index, every statement WITHOUT a witness
  and every fixed proof sequence, the named verifier accepts with probability `≤ 2^-100`.
* **Tiny instance** `p = q = 1` (`N = 2`) over GF(2^128), hand-made one-level shape
  (`μ = 0`, body 256, κ = t = 140, n = 2048, rad 826; `W2`: κ₂ = t₂ = 130, n₂ = 1024, rad₂ 445):
  `Adm`, `RSLevel 128`, `RSAux 128`, `TerminalOK {}` by `decide`; `closedForm ≤ 2^-100` by
  `decide +kernel` (both modes); hence `tiny_capstone` / `tiny_h04`: the GF(2^128) capstone AND the
  H04 body hold there with NO hypothesis (7 rounds). With the concrete index `x₀·x₀ = 0`:
  `idxU_unsat` (`x = 1` has no witness), `idxU_sat` (`x = 0`, every `w`), `tiny_soundness` (every
  fixed proof of `x = 1` accepted with probability `≤ 2^-100`) and `tiny_completeness` (honest
  proof of `x = 0` accepted with probability exactly `1`). So the verifier provably separates true
  from false statements at a tiny size, the ledger is not vacuous, and nothing collapses at small
  `N` — no counterexample found.

## C. Remaining assumptions, slot dependence, and what is NOT proved

### C.1 Premises of the final theorems (each with its producer)
| theorem | premise | kind | producer / discharge |
|---|---|---|---|
| `H00.target` (generic) | `CodeHyps P.code P.shape ca ca2` (INJ, U, PAD at every level and `W2`; CA at widths `2^{μ−j}`, CA(1) last level and `W2`) | code algebra / rank / proximity | code supplier; RS: `S06.codeHyps_rs` ← C01 (INJ), C02 (U), C03 (CA, ArkLib `rs_mcaError_le_of_le_relUDR`, `mcaError_interleaved_eq` + bridges), C08 (PAD), F04 (normalizers) |
| | `C07.DC … decCol` (decoder completeness at `rad0`) | decoder | C07; RS: `C07.c07_target (decColRS P)` |
| | `V03.budgetHyp ca ca2 P` (`closedForm ≤ budget < 1`) | numeric | V04 at the exhibited profiles; `V03.budgetHyp_of_card_ge` helper; H02 tiny shape |
| | `P.adm`, `P.terminalOK` (fields, not hypotheses) | decidable layout data | `decide` per shape |
| `H00.rs`, `H00.capstone_rs`, `H00.capstone_bizookModel128` | `V03.budgetHyp` only | numeric | as above |
| `H04.target`, `H04.corollary_bizookModel128` | `p+q ≤ 2^24`, `budget = 2^-100` (both UNUSED by the proof), `V03.budgetHyp` | numeric | `V04.h04_premises` at profiles |
| `H00.capstone_profile`, `H04.profile`, `H04.corollary_profile`, `H04.capstone_profile128` | none | — | — |
`RSParams` fields `rsLevels`, `rsAux`, `basisIndep` are decidable/algebraic data proved per bundle.

### C.2 Statements true only at the slot producers (instantiation VERIFIED)
`S02/S03/S04/I06` (free κ), `S05/I05` (free chain/decoder), `S06.Target` (free verifier/κ/C:
false e.g. at `κ ≡ 0`), `M07` (free `cs/b/sh` — now with `Adm`), `P02/P03/P04` (free shape — now
with `Adm`): the final `H00.target` instantiates S06 at (`P01.verifier`, `declaredLedger ca ca2 q
P.shape`, `R00.chain`), M08 at (`P00.prover`, `P01.verifier`, `M02.psi`, `M02.canon`), S01 at
(`P00`, `P01`), V01 at `P01`, V03 at `declaredLedger` — the integrated slot producers — and
`capstone_of_parts` forces one common model. Nothing in the headline relies on a frozen target at
an arbitrary slot.

### C.3 What is NOT proved (explicit)
1. Compiled security: Merkle commitments (incl. hiding of every level's leaves), Fiat–Shamir,
   QROM, any compiler theorem and its loss; compiled bytes.
2. Rust refinement/conformance (`Review/Conformance.lean` is definitions only); measured times.
   B02 is integrated with route WITHHOLD (the Rust crate proves a different relation/protocol): no
   Rust timing, byte, read, round or security figure may be attached to the theorem.
3. Efficiency: running time of prover, verifier, extractor, simulator (the contract cannot express
   it); B01 is a PAPER proof; optional E01–E04 machine-checked operation counts are NOT done;
   sublinear verification is not claimed (verifier Θ(N + nnz)).
4. A Lean-computable/executable decoder or extractor (D-4: `decColRS` is noncomputable; Gao
   decoder only on paper).
5. Sizes (audited revision): the premise-free GF(2^128) result covers `p = 64`, `N = 2^k`,
   `k ∈ {16,19,20,23,24}` (+ the H02 tiny `p = q = 1` shape); `RS.V04general` (all `N ≤ 2^24`) is
   FALSE for the SM-R rule; other `(p, N)` need a hand-supplied admissible shape and `budgetHyp`.
   (The later nine-size extension `2^16…2^24` is outside this audit; see `evidence/H02/delta/`.)
6. Code-generic LAYOUT: only the code family is abstract; the LAY-DP layout, schedule and
   RS-style pad structure are fixed; CA(w) is assumed at every width (no generic CA(1) ⇒ CA(w)).
7. Malicious-verifier or multi-session ZK; ZK of compiled arguments; batching; ML-DSA/EID circuit
   correctness; the paper's comparison and "1+o(1) overhead" statements (SPEC/E00, paper-level).
8. Upstreaming: generic files duplicated locally until merged into z-lean (H01 `open_duplicates`) —
   not a soundness issue. (The headline closure uses exactly one z-lean constant, the def
   `LinearCodes.seedProb`; the coding-theory results come from ArkLib and the local `Upstreaming/`.)
9. Which SPEC arguments are now Lean-backed vs paper-only: Lean-backed (by the audited theorems) —
   perfect completeness, round-by-round knowledge soundness with the declared per-round ledger and
   the named extractor (incl. fold/switch/γ/terminal round bounds, RS correlated agreement via
   ArkLib), perfect joint HVZK with the named simulator, per-string query bounds, the ledger sums
   at the profiles, the SM-R profile tables and their admissible set. Paper-only — B01 complexity and
   all running-time statements, E00 efficiency criteria/thresholds as criteria, the "1+o(1)"
   overhead comparison with Zook, the reasons for the profile rule, compiled/benchmark statements.

## 6. Verdict

**PASS — ACCEPT WITH CORRECTIONS.** The kernel/dependency closure is clean and the headline statements
say what the project claims, for the named model, at the stated scope. No Lean statement or proof
needs to change; the corrections are scope wording and ledger hygiene for H03/the paper:

1. **Size scope.** In the audited (integrated) revision the premise-free GF(2^128) capstone is
   proved at `p = 64`, `N = 2^k`, `k ∈ {16,19,20,23,24}` (both G-4 modes), plus any hand-supplied
   admissible shape meeting `budgetHyp` (H02's `p = q = 1` instance shows such shapes exist outside
   the SM-R rule). Do not write "every `N ≤ 2^24`" (`RS.V04general` is false for the SM-R rule)
   and do not present H04's frozen premise `p+q ≤ 2^24` as an admissible range — the proof does not
   use it. The SPEC v3.4 extension (`Work/V04All.lean`, `Work/H04All.lean`: all nine sizes
   `2^16…2^24` with per-level fold widths), written during this audit and since imported by
   `Bizook.lean`, is NOT covered here; it needs (and has, by another session) a delta H02,
   `evidence/H02/delta/` — its security part reuses `H04.target`/`corollary_bizookModel128`
   (already shape-generic), so the new obligations are its shapes' `Adm`/`RSLevel`/`TerminalOK`
   and `budgetHyp` facts plus the usual axiom/kernel checks.
2. **"Explicit" extractor/simulator.** State that `E_B`, its BW column decoder (ArkLib `linsolve`
   = `Classical.choose`), the simulator, prover and verifier are noncomputable Lean definitions
   over `GaloisField 2 128` with a choice-selected 𝔽₂-basis `β` and classical `DecidableEq`:
   explicit as algorithms, not executable; their efficiency is B01 paper only; D-4 stays open.
3. **Q4.** Any "terminal ≤ 512 cells" (D-3) sentence must name the reading: (A) (default) and
   (B) pass, (C) fails at 2^16/2^20/2^24. The security theorems are Q4-independent (`rfl`).
4. **Generic theorem.** Say "code-generic in the code family only" (LAY-DP/RS-style layout and
   schedule fixed), and list its three premises as such: `CodeHyps` (incl. CA(w) ASSUMED at every
   fold width — no generic CA(1) ⇒ CA(w) lemma), `C07.DC`, `budgetHyp`; the RS instance discharges
   the first two, V04 the third only at the profiles.
5. **Ledger hygiene.** Add the current `TargetsProfiles.lean` hash `42cdc1a4…` to
   `evidence/G06/SHA256SUMS` (DONE since, re-checked); pin or vendor the `credential_policy` path
   dependency (outside the capstone closure; still open); the brief's `H04.corollary_bizook128` is
   `H04.corollary_bizookModel128`.
6. **Scan hygiene.** Text scans must use fixed strings (`grep -F`); the authoritative evidence for
   "no sorry / native_decide / custom axiom" is the environment-wide axiom census (A.2), not a scan.

### Verified by this audit (with evidence file)
| claim | result | evidence |
|---|---|---|
| default `lake build` from a clean copy (4106 jobs) | PASS; 152 project modules rebuilt; no `sorry` | `Build_clean.out` |
| sources/pins frozen, packages clean at manifest revisions | PASS | §0, `source_sha256_original.txt` |
| every constant of the 11 Work modules: standard axioms only | PASS (596 constants) | `AxiomAudit.out` |
| headline theorems' axioms | `propext, Classical.choice, Quot.sound` | `AxiomAudit.out`, `Semantics.out` |
| no custom axiom / `native_decide` anywhere in the imported environment | PASS (12 axioms, all Lean's own) | `AxiomAudit.out`, `NativeProbe.out` |
| `decide +kernel`: 29 occurrences, kernel-evaluated, no axiom | as stated | `TextScan.out`, `NativeProbe.out` |
| no unsafe / partial / extern / opaque / unchecked-declaration constructs in the project | PASS | `TextScan.out`, `AxiomAudit.out` |
| ArkLib/CompPoly/VCVio/z-lean results used: standard axioms only | PASS (578 theorems) | `AxiomAudit.out` |
| kernel replay (leanchecker) of the 75 project modules H04 imports | PASS (75/75 rc 0, empty logs) | `KernelReplay.out` |
| headline closure re-checked from an empty environment by Lean's kernel AND by the independent Rust kernel nanoda (std axioms only) | PASS (43,758 declarations) | `IndependentKernel.out` |
| exact types of H00/H04 headlines | as in B.1 | `Semantics.out` |
| contract restatement (complete, RBR-KS κ, HVZK ζ=0, queries, Σκ ≤ 2^-100, named E_B, named simulator) | PROVED from `H04.profile` / `H00.target` | `Semantics.lean` §2 |
| Q4/terminal and CA counts do not enter the protocol | PROVED (`rfl`) | `Semantics.lean` §3 |
| every square R1CS is some `idx.denote`; relation = Review R1CS with public `x` | PROVED | `Semantics.lean` §4 |
| GF(2^128) = Mathlib `GaloisField 2 128`, card `2^128`, Mathlib `Field`/`CharP` | PROVED / `#synth` | `Semantics.lean` §1 |
| RBR-KS ⇒ soundness for fixed proofs; false statements accepted w.p. ≤ 2^-100 at every profile | PROVED | `Semantics.lean` §6–7 |
| tiny instance `p = q = 1`: capstone + H04 body with no hypothesis; true statement accepted w.p. 1, false one w.p. ≤ 2^-100 | PROVED | `Semantics.lean` §5, §7 |
| D1–D5 resolved in the final targets; slot instantiation of S0x/I0x/M0x/P0x | VERIFIED by reading + kernel | B.4, C.2 |

### Unresolved / not verified by this audit (labelled)
* **Trusted base.** Resolved as far as tooling allows: the headline closure passes Lean's C++
  kernel three ways (build, per-module replay, from-export replay) and the independent nanoda
  kernel. `lean4lean` was not run. The remaining trust is in these kernels and in the Review
  definitions (contract) being the intended security notions — which B.2 restates explicitly.
* **Nine-size extension** (`Work/V04All`, `Work/H04All`, now imported by `Bizook.lean`): not covered;
  see `evidence/H02/delta/`.
* **Corrections 1–6** above are owed by H03/the paper and the ledger; none is a Lean change.
* **D-4** (computable decoder) and **E01–E04** (machine-checked costs) remain open by decision.
* Paper-level material: B01 complexity, SPEC/E00 efficiency and overhead claims, G03 design
  arguments beyond what the Lean statements cover; B02's benchmark verdict (WITHHOLD) is cited, not
  re-derived.
* Compiled (Merkle/FS/QROM) security, Rust behaviour, wall-clock numbers — not proved anywhere.

## 7. Files in `evidence/H02/` (this audit)
`AUDIT.md`; `source_sha256_original.txt`; `Build_clean.out`; `AxiomAudit.lean`/`.out`;
`TextScan.out` (rev 2, fixed-string); `NativeProbe.lean`/`.out`; `Semantics.lean`/`.out`;
`KernelReplay.out`; `IndependentKernel.out`; `SHA256SUMS.auditor1` (checksums of these files,
written after the last edit of everything except AUDIT.md itself). Commands: from the Lake root (or the clean clone)
`lake build`; `lake env lean evidence/H02/<file>.lean`; `lake env leanchecker <Module>`.
`evidence/H02/r2/`, `evidence/H02/delta/` and `evidence/H02/CLOSURE.md` belong to other sessions
(not mine, not modified, not relied on).
