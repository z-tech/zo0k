# H02 — independent kernel/dependency and semantic closure audit of the Bizook capstone

Auditor: independent H02 reviewer (opus/max), 2026-11-21. Lake root `/Users/zitek/Documents/GitHub/bizook`,
Lean `v4.35.0`. Read-only on the repository except `evidence/H02/`. Scratch builds ran in private APFS
clones under `/private/tmp`. Files named `r2/…` are in `evidence/H02/r2/`.

> **Concurrency notice (process issue for the coordinator).** After the interruption a second H02
> auditor instance (same session, duplicate dispatch) ran at the same time. It overwrote my first
> `evidence/H02/Semantics.lean` and ran a second `lake build` in the scratch directory of my first
> rebuild, which contaminated that rebuild's log (project modules "Replayed" from the other build).
> I redid everything in an isolated workspace (`r2/WORKDIR.txt`) and keep ALL of my evidence in
> `evidence/H02/r2/`. The top-level files `evidence/H02/{AUDIT.md, AxiomAudit.out, Build_clean.out,
> Semantics.lean, Semantics.out, KernelReplay.out, NativeProbe.*}` were written by the other
> instance. Its `evidence/H02/AUDIT.md` is marked FINAL with the same verdict, ACCEPT WITH
> CORRECTIONS. I read only its first ~30 lines and its verdict line. Those lines alerted me to the
> post-snapshot files `H04All`/`V04All`, which I then re-hashed myself (§A.1). This report is otherwise
> independent of it, and I did not overwrite it. Mine at top level: `AxiomAudit.lean` (copied to `r2/`), `TextScan.out`,
> `source_sha256_original.txt`. Please reconcile the two reports.

## 0. Verdict

**ACCEPT WITH CORRECTIONS.** The corrections concern claims, wording and traceability. No Lean
statement needs to change (exact list in §D).

* **Kernel.** The headline theorems are kernel-clean.
  * I rebuilt the default target from a clean, isolated copy: 4106 jobs, all 150 project modules
    compiled from source, no `sorry`.
  * Every one of the 596 declarations in the 11 audited Work modules uses only `propext`,
    `Classical.choice` and `Quot.sound`.
  * The whole imported environment contains no custom axiom and no `native_decide` axiom.
  * The full transitive closure of the headline theorems contains no unsafe or partial
    definition. Its only opaque constants are Mathlib `irreducible_def` wrappers and core
    primitives. The headline closure (43,758 declarations) also re-typechecks under the independent
    Rust kernel `nanoda` with only the three standard axioms permitted (§A.6).
* **Semantics.** I wrote my own reading of the claim in the contract's vocabulary, and Lean proves it
  from the headline by unfolding alone (`r2/Semantics.lean`, `profile_contract`). The claim is about
  ONE named model: the P05 bundle of the P00 prover, the P01 query verifier and the V02a declared
  ledger, over Mathlib's `GaloisField 2 128`. It holds at the five exhibited SM-R profiles
  (`p = 64`, `N = 2^k`, `k ∈ {16,19,20,23,24}`), in both G-4 modes, under Q4 reading (A). It gives:
  * perfect completeness;
  * round-by-round knowledge soundness, stated with the UNCHANGED contract predicate and
    `κ = declaredLedger`;
  * the same knowledge-soundness body for the named straight-line extractor `E_B`, which reads only
    `Π₁` and uses coins `Unit`;
  * perfect HVZK (`ζ = 0`) with the named simulator `M03.simOf`, which takes `x` and its own coins
    only, and whose view law equals the honest one exactly for every test;
  * field-cell query bounds per proof string;
  * `0 ≤ κ_r` and `Σκ ≤ 2^-100 < 1`.
* **Non-vacuity.** No conjunct is vacuous (§B.3). I proved generically that the contract's
  round-by-round knowledge soundness implies ordinary soundness against fixed proofs. So for every
  R1CS and every false statement, the headline gives acceptance probability `≤ 2^-100`
  (`r2/Soundness.lean`).
* **Premises.** The generic H00 has exactly three premises: `CodeHyps`, `C07.DC` and `budgetHyp`.
  Each is a concrete code, decoder or numeric condition with a named producer. The GF(2^128)
  profile forms have no premise left.
* **Adversarial search.** I tried tiny instances, including a premise-free GF(2^128) capstone at
  `N = 2` with a concrete false statement. I found no counterexample and no mis-instantiated,
  vacuous or weakened headline statement.


## A. Kernel / dependency audit

### A.1 Inputs and pins
* **Source snapshot.** `evidence/H02/source_sha256_original.txt` lists 153 files: every `.lean`
  under `Bizook/`, `Review/`, `Zook/` and `Upstreaming/`, the root modules, `lakefile.toml`,
  `lake-manifest.json` and `lean-toolchain`. I re-hashed them at 14:34 and before each clone; they
  were unchanged.
* **Audited inputs** (`r2/INPUTS_sha256.txt`):

  | file | sha256 prefix |
  |---|---|
  | TargetsRev2 rev 7 | `f892871d…` |
  | InterfacesRev2 | `507838dd…` |
  | TargetsProfiles | `42cdc1a4…` |
  | IOPContract | `1d8c608a…` |
  | ProofTargets | `207dedc4…` |
  | H00 | `c510f011…` |
  | H04 | `f1d6a086…` |
  | P05 | `34d1c92d…` |
  | V04 | `a16cabda…` |
  | C07 | `5fc1ead8…` |
  | SPEC v3.3.1 | `7537f378…` |
  | tasks.json | `8f045b7e…` |
* **Dependencies.** I checked the 16 checkouts in `.lake/packages` read-only with `git rev-parse` and
  `git status`. All are at their manifest revisions, with no modified tracked file and no untracked
  file outside `.lake`:
  * z-lean (package `sumcheck`) `d6202f1f`, ArkLib `51a35e41`, CompPoly `a1ac8925`,
    mathlib `56a00585`, VCVio `fc54dd3d`;
  * batteries, aesop, Qq, cslib, PolyFun, QuantumFoundations, plausible, proofwidgets, importGraph,
    LeanSearchClient, Cli.

  The path dependency `credential_policy` was rebuilt from source.
* **End-of-audit re-hash (15:25).** All 153 snapshot files are unchanged, `Bizook.lean` included,
  so the audited default build and headline closure are unchanged. Other workers changed the tree
  DURING the audit:
  * NEW `Bizook/Capstone/Work/H04All.lean` (`ab3b0d5d…`) and `Work/V04All.lean` (`f0884f65…`), an
    extension to all `N = 2^k`, `16 ≤ k ≤ 24`, for SPEC v3.4. Neither is imported by `Bizook.lean`,
    so neither is in the default build or this audit (see D.8).
  * `evidence/G03/SPEC.md` moved from v3.3.1 (`7537f378…`, read at 14:51) to v3.4 (`35819ee0…`).
  * `tasks.json` moved to `df4136cb…`: B02 is now integrated with route WITHHOLD (no Rust benchmark
    number is reported with the theorem).
* **Task DAG.** `check_scaffold.py` validates. All 71/72/75 ancestors of H00/H04/H02 are
  `integrated`. The only open main-track tasks are H02 (this audit) and H03. E01–E04 are open and
  optional, and none is an ancestor of H03.

### A.2 Clean rebuild (isolated)
Log: `r2/Build_clean.out`.
* **Setup.** An APFS clone of the repo and of credential-policy. The project `.lake/build` and the
  credential-policy `.lake/build` were DELETED first. No other process used this directory. Then
  `lake build` on the default targets.
* **Result.** `Build completed successfully (4106 jobs)`, EXIT=0.
* **What was compiled.** 152 modules were built from source: all 150 project modules (`Bizook.*`,
  `Review.*`, `Zook.*`, `Upstreaming.*` and the roots, compared against the file list) plus 2
  CredentialPolicy modules. Only 4 dependency modules were replayed: three z-lean `LinearCodes.*`
  modules and ArkLib `Polynomial.Bivariate`, all with cached linter output.
* **Messages.** 0 errors and **0 "declaration uses sorry"**. The warnings are:
  * deprecations and unused variables;
  * the `overlappingInstances` linter, which fires because the D5 fix left two `[CharP F 2]`
    binders on some leaf targets. This is harmless: both are proofs of the same `Prop`.
* **Discarded run.** An earlier rebuild at a shared path was contaminated by the other instance's
  concurrent build. I do not use it as evidence.

### A.3 Axioms of every declaration of the audited Work modules
`r2/AxiomAudit.lean` writes `r2/AxiomAudit.out`. It is a meta-program over
`env.header.moduleData` that runs `Lean.collectAxioms` on every constant of each module,
auxiliary and internal ones included.
| module | constants | theorems |
|---|---|---|
| H00 | 22 | 21 |
| H04 | 14 | 7 |
| S01 | 14 | 13 |
| S06 | 17 | 16 |
| M07 | 16 | 16 |
| M08 | 16 | 16 |
| V01 | 63 | 59 |
| V02 | 36 | 33 |
| V03 | 76 | 72 |
| V04 | 263 | 204 |
| P05 | 59 | 48 |

**Result: 596 constants, and NONE uses an axiom outside `{propext, Classical.choice, Quot.sound}`.**
That covers every public theorem, every definition and every auxiliary declaration, including the
`_proof_`/`match_`/equation lemmas. No `sorryAx` appears. The headline `#print axioms` for H00
(`target`, `named`, `rs`, `capstone_profile`) and H04 (`target`, `profile`,
`corollary_bizookModel128`, `corollary_profile`, `capstone_profile128`) gives exactly
`[propext, Classical.choice, Quot.sound]`.

### A.4 Environment-wide axiom inventory and `native_decide`
`env.constants` contains exactly 12 `axiom` declarations, all in `Init`:
* the three standard axioms: `propext`, `Classical.choice`, `Quot.sound`;
* `sorryAx`, which nothing in A.3 or A.5 reaches;
* eight `unsafe` compiler-internal axioms: `lcAny`, `lcCast`, `lcErased`, `lcProof`,
  `lcUnreachable`, `lcVoid`, `isScalarObj`, `Quot.lcInv`. The kernel forbids their use in safe
  declarations.

This means:
* **No custom axiom in any imported module.** That covers Mathlib, ArkLib, CompPoly, z-lean,
  VCVio, cslib and the repo.
* **No `native_decide` anywhere in the imported environment.** In Lean 4.35, `native_decide`
  creates an auxiliary axiom `<decl>._native.native_decide.ax_*`; I confirmed this with a probe file.
  `Lean.ofReduceBool`, `ofReduceNat` and `trustCompiler` no longer exist in v4.35.

### A.5 Transitive closure of the headline theorems
The roots are 11 theorems:
* H00: `target`, `named`, `rs`, `capstone_profile`, `capstone_bizookModel128`;
* H04: `target`, `body`, `profile`, `corollary_bizookModel128`, `corollary_profile`,
  `capstone_profile128`.

The closure covers types, values and proofs.
* **Size.** 43,075 constants:

  | package | constants |
  |---|---|
  | Mathlib | 32,268 |
  | core | 6,876 |
  | repo `Bizook` | 2,790 |
  | ArkLib | 619 |
  | Batteries | 146 |
  | repo `Upstreaming` | 111 |
  | VCVio | 106 |
  | repo `Review` | 77 |
  | CompPoly | 43 |
  | cslib | 37 |
  | z-lean | 1 |
  | Aesop | 1 |

* **Axioms reached:** `{propext, Classical.choice, Quot.sound}`.
* **Unsafe and partial:** no `unsafe` constant and no `partial` definition.
* **Opaque constants:** 22. Twenty are Mathlib `irreducible_def` wrappers (`wrapped._@…` for Real,
  Polynomial, MeasureTheory, finrank, linear combinations, filters). The other two are core
  `Lean.opaqueId` and `String.Internal.append`. All have bodies or proven defining equations, and
  none belongs to the repo.
* **`implemented_by` / `@[extern]`:** 64 constants, all core primitives (`Nat.add`, `Int.mul`,
  `Array.push`, …). These carry GMP or runtime implementations, and their kernel semantics is the
  Lean definition. None belongs to the repo.
* **External library constants:** 732 from ArkLib (596), VCVio (92), CompPoly (43) and z-lean (1:
  `LinearCodes.seedProb`). Each theorem's axiom set is a subset of the standard three:
  * 453 use `{propext, Classical.choice, Quot.sound}`;
  * 36 use `{propext, Quot.sound}`;
  * 78 use `{propext}`;
  * 5 use `{Quot.sound}`;
  * 6 use none;
  * 154 are definitions.

  The ArkLib theorems the capstone uses include `ProximityGap.mcaError_interleaved_eq`,
  `rs_mcaError_le_of_le_relUDR` / `errorBound_eq_n_div_q_of_le_relUDR` (C03's factor-1 CA) and
  BerlekampWelch `decoder_eq_some`/`linsolve_some`/`linsolve_none` (C07). The module
  `ArkLib/Data/CodingTheory/BerlekampWelch/Sorries.lean` is reached, but despite its name it has no
  `sorry`: `linsolve` is a classical `Classical.choose` solver.

### A.6 Independent kernel re-check
**Independent kernel (nanoda), full headline closure. PASSED.** Script `r2/run_nanoda.sh`, config
`r2/nanoda_config.json`, output `r2/nanoda.out`.
* **Export.** The toolchain's `leanexport` (lean4export 3.1.0) exported the headline theorems
  `H00.{target, rs, capstone_profile}` and `H04.{target, profile, corollary_bizookModel128,
  corollary_profile}` from the clean r2 build, with ALL transitive dependencies (286 MB). The export
  holds 31,417 theorems, 9,653 definitions, 850 inductive blocks, 22 opaques, 4 quot declarations,
  and exactly 3 axioms, which I decoded as `propext`, `Quot.sound` and `Classical.choice`.
* **Check.** `nanoda_bin` 0.4.19 is an external Lean 4 type checker written independently in Rust.
  It ran with `permitted_axioms = [propext, Classical.choice, Quot.sound]`,
  `unpermitted_axiom_hard_error = true`, and the Nat/String kernel extensions on (needed for the
  `decide +kernel` table proofs). Result: **"Checked 43758 declarations with no typechecker errors"**,
  rc = 0, in 21 s. The tool also prints one benign pretty-printer message ("Unable to print
  axioms"); my control run on `Init`'s `Nat.add_zero` prints the same.
* **Meaning.** Every declaration the headline depends on, from Mathlib/ArkLib/CompPoly/VCVio
  through the repo, re-typechecks under a second, independent kernel implementation.
* **Not run.** A per-module `leanchecker` (lean4checker) replay of ALL 150 project modules was not
  completed. Two duplicate auditors and other jobs on this 8-core/16 GB machine caused memory
  thrashing, and I stopped a probe after several minutes. Every project declaration was still
  kernel-checked by Lean during the clean build, and the headline closure was re-checked by nanoda.
  Declarations outside the headline closure (historical `Bizook/Model`, `Zook`, EID) are therefore
  checked only by the ordinary Lean kernel during the build.

### A.7 Text scan
Output: `evidence/H02/TextScan.out`, triaged by hand.
* **Raw hits are prose.** `axiom`, `sorry`, `admit` and `native_decide` have 44, 42, 9 and 40 raw
  hits. ALL of them are in docstrings, comments ("No `sorry` …") or `#print axioms` lines. The
  `admit` hits are the English verb (R06).
* **The authoritative checks are A.3–A.6.** In Lean 4.35 every `native_decide` creates an auxiliary
  axiom named `<decl>._native.native_decide.ax_*`. I confirmed this with a probe file. No such axiom
  exists anywhere in the environment (§A.4).
* **Zero hits.** `unsafe`, `implemented_by`, `@[extern]`, `partial def`, `skipKernelTC`,
  `addDecl`/`…WithoutChecking`, `unsafeCast`, `run_cmd`, custom `elab` and custom `macro` all have 0
  hits. `opaque` has 1 hit, in a docstring (`Bizook/Model/Scheme.lean`, "opaque commitment").
* **Heartbeat and recursion options.** `set_option maxHeartbeats` and `maxRecDepth` occur only in
  `Review/EIDStructuredTests.lean`, an unrelated test, plus one `synthInstance.maxHeartbeats 400000`
  on a SANITY `example` in TargetsRev2. None is on a headline dependency, and heartbeats do not
  affect kernel checking.
* **`decide +kernel`.** 27 uses: V04 ×18, V03 ×1, EIDStructuredTests ×8. They evaluate exact ℕ/ℚ
  facts in the kernel (profile tables, ledger brackets, admissibility), add no axiom, and are
  re-checked by the kernel.
* **`instance` declarations in Capstone.** Only `Fintype`, `DecidableEq`, `Nonempty` and `Decidable`
  instances appear:
  * `Fintype Field128 := Fintype.ofFinite`;
  * `DecidableEq Field128 := Classical.decEq`;
  * `Fintype`/`Nonempty` on challenge types;
  * `satDecidable`;
  * the admissibility deciders.

  All of these classes are subsingletons (any two instances are equal), so no instance can change
  what a statement means. No data-carrying instance exists, such as a second `Field` or `CharP` on a
  project type, or a `Fintype` with a custom element list.

### A.8 Noncomputable and choice-using definitions in the STATEMENTS
This is the closure over types and definition bodies, without proofs, restricted to definitions of
this repository.
**31 noncomputable definitions** appear in the headline statements. Each falls in one of three
groups:
1. Mathlib-`Polynomial`-based but explicit:
   * `rsFam`, `RSParams.toParams`;
   * Upstreaming `NovelBasis.{basis, Wpoly, What}`;
   * C07 `triCoeffs`/`novelCoeffs`/`bwDecCol`/`decColRS`;
   * F03 `residualMLE`;
   * R00 `D1`/`D2`/`chain`.
2. Classical instances: five copies of `instDecidableEqField128 := Classical.decEq` and
   `field128Fintype := Fintype.ofFinite`.
3. Data built on those:
   * H04 `slot*`, P05 `bizookModel128`/`bizookChain`, V04 `rsParams`;
   * `Profiles.gf128Field`/`gf128Basis` (`Module.finBasisOfFinrankEq`, an unspecified basis);
   * `decSpec`, the analysis decoder used only inside the R00 claim chain and I04.

**8 definitions use choice directly in their body:**
* `Classical.decEq` in the 6 `DecidableEq Field128` instances;
* `Classical.propDecidable` in `LevelCode.CA` (counting `θ`) and `R00.chain` (deciding claims);
* `Classical.propDecidable` + `Exists.choose` in `decSpec` (under `if h : ∃! v …`).

**None of these hides an unproved existence.** `Classical.choose` needs a proof term of the
existence, and every one is supplied (finrank 128, `Finite`, `∃!` in a branch, the linear-system
solvability test). Only decidability, instance and basis choices remain. The KS state function
(`nativeState` on `R00.chain`) is a proof device that the contract allows to be noncomputable.
The two choice points that matter for the claims are `decColRS` (D-4) and the basis `β`
(§B.5, D.2, D.4).

## B. Semantic closure

### B.1 Exact statements
Taken from `r2/Semantics.out` (`#check @…`). All binders are shown.
* **`H00.target`**
  ```
  ∀ {F} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q} (P : Params F p q)
    (idx : SparseIndex F p q) (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K)
    (ca : CACounts) (ca2 : ℕ),
    H00.Target P idx decCol (P00.prover P.code idx.denote) (P01.verifier P.code idx.denote)
      (R00.chain idx.denote P.code (P01.verifier P.code idx.denote))
      (M02.psi P.code idx.denote) M02.canon ca ca2
  ```
  `G06R2.H00.Target … :=`
  ```
  CodeHyps P.code P.shape ca ca2 → C07.DC P.code n0 K0 rad0 decCol → V03.budgetHyp ca ca2 P →
    capstoneFor (mkModel P idx prover verifier (declaredLedger ca ca2 q P.shape)) ∧
    S06.Target … ∧ privacyWithFor (mkModel …) (Chals × SimCoins) (M03.simOf verifier Psi canon)
  ```
  The slots are pinned to the producer definitions. `Adm` is the field `P.adm`.
* **`H04.target mode`** is `H04.Target mode` at the slot families `P00`/`P01`/`C07.decColRS`/
  `R00.chain`/`M02.psi`/`M02.canon`, all indexed by `(P, idx)`. Its premises are
  `p + q ≤ 2^24`, `P.knowledgeBudget = 1/2^100` and `V03.budgetHyp (caOf mode) n2 P.toParams`. The
  first two are UNUSED (`body` takes them as `_hN`, `_hBud`).
* **`H04.profile mode k (hk : k ∈ RS.smrExps) idx`** has no premise. It states the three
  conjuncts for `mkModel (V04.rsParams mode k hk).toParams idx …` with
  `declaredLedger (caOf mode) n2 (2^k − 64) shape`.
* **`H04.corollary_bizookModel128 mode P idx hN hBud hB`** gives:
  * `Targets.capstoneFor (P05.bizookModel128 P idx mode)`;
  * `∃ hterm, knowledgeWithFor (P05.bizookModel128 P idx mode) Unit (EB (rsFam P.field.β)
    (C07.decColRS P) …) (nativeState … hterm)`;
  * `privacyWithFor (P05.bizookModel128 P idx mode) (Chals × SimCoins) (P05.bizookSim P.toParams idx)`.

  `H04.corollary_profile` is the same at `V04.rsParams mode k hk`, with no premise.
  `H00.capstone_profile` is its capstone conjunct.
* **The model** is the frozen `mkModel` (TargetsRev2 l.266):
  * `len := len p q sh`, `Rand := Rand F p q sh`, `Coins := Coins F p q sh`;
  * `protocol := mkIOP prover verifier` with `rounds := roundsOf p q sh`;
  * `relationDecidable := satDecidable idx.denote`;
  * `bounds := {κ, privacyError := 0, queries := queries p q sh}`;
  * `budgets := {P.knowledgeBudget, 0}`.

### B.2 Unfolding to the contract
Source: `r2/Semantics.lean`, theorems `profile_contract` and `generic_contract`.

The definitions unfold in this chain:
* `capstoneFor m = Model.Capstone m = Model.Contract m ∧ Model.BoundsValid m`;
* `Model.Contract m = m.protocol.Fulfils cs.Sat κ ζ q`, under the model's own instances;
* `Fulfils = {complete, knowledgeSound, zeroKnowledge, queryComplexity}`.

I stated the claim myself, with the contract's own definitions and my own term for the protocol
`π := mkIOP (P00.prover (rsFam β) idx.denote) (P01.verifier (rsFam β) idx.denote)`. Lean proves it
from `H04.profile` using only projections and `rfl`-unfolding:
* (0) `π.rounds = roundsOf 64 (2^k−64) shape`;
* (1) `π.Complete idx.denote.Sat`;
* (2) `π.KnowledgeSound idx.denote.Sat κ`, with `κ = declaredLedger (caOf mode) n2 (2^k−64) shape`;
* (3) `π.ZeroKnowledge idx.denote.Sat (fun _ => 0)`;
* (4) `π.QueryComplexity (queries 64 (2^k−64) shape)`;
* (5) `∀ x, (∀ j, 0 ≤ κ (j+1) x) ∧ Σ_{j<k} κ (j+1) x ≤ 1/2^100`;
* (6) `∃ S, KnowledgeSoundWith π Sat κ Unit (fun x pf _ => DB (rsFam β) (decColRS P) x (pf ⟨0,_⟩)) S`;
* (7) `∀ x w, Sat x w → ∀ test, Pr_{(c,ρ)}[test (π.view x w c ρ)] = Pr_{(ρ,y)}[test (simOf … x (ρ,y))]`,
  an EXACT equality.

`generic_contract` does the same for `H00.target`. It concludes `Σκ ≤ P.knowledgeBudget < 1` and
the named extractor `DB P.code decCol`. Both compile with standard axioms
(`r2/Semantics.out`, EXIT=0).

### B.3 Each conjunct is non-trivial
| item checked | finding |
|---|---|
| empty coin spaces | `Coins`, `Rand j`, `Chals × SimCoins` and `Unit` are all finite and nonempty by instance; the contract requires it. |
| budget ≥ 1 | `BoundsValid` requires `budget < 1`, and the profiles use `1/2^100`. My exact recomputation of `Σκ·2^100` (`r2/ledger_recompute.out`) gives 0.7424 / 0.5882 / 0.6396 / 0.8621 / 0.9329 (factor 1, `k` = 16/19/20/23/24) and 0.7432 / 0.5943 / 0.6517 / 0.9595 / 0.6968 (fallback, `smr24fb` at 2^24). This matches V04 `ledger_brackets` digit for digit. The tightest margins are 0.06 bit (2^23 fallback) and 0.10 bit (2^24 factor 1). |
| constant verifier | `P01.verifier` reads `M02.readList ρ`, a function of `ρ` only, then decides `termOK`, a conjunction of field equations recomputed by R00's stage machine. It is not brute force and not constant (`P01.verifier_nonconst`). By locality it depends only on the read cells. |
| searching extractor | `E_B x Π () = D_B(Π₁)`: per-column Berlekamp–Welch with a degree check and novel-basis coefficients, then a common-agreement check `≥ n0 − rad0`, then `wpart`, with default 0. It reads only `Π₁` (`I04.access`, `extractVia_reads_only_first`), takes coins `Unit`, and uses no challenge and no relation. Caveat D-4: see §B.5. |
| simulator sees the witness | `simOf verifier Ψ canon x (ρ, y)` has no witness argument by type. `M02.psi`/`canon` contain no `Classical`, `choose`, `Sat` or `∃ w` (grep), so there is no witness search. |
| κ vacuous | No. §B.6: KS ⇒ `Pr[accept a fixed proof of a false statement] ≤ Σκ ≤ 2^-100`. |
| query bound vacuous | No. The reads per string are `queriesOf`: level-0 `m0·t0` = 16·151 = 2416 cells of a 262144·16-cell string at 2^20, and similarly at the other levels. All explicit message cells are read in full (front 3, maskSum 1, gadget 2, fold 2, μ′, terminal `NS+K2`), so no verifier-visible scalar escapes the view or the count. `Sym = F`: one field element per position, with no array relabelled as a symbol. |
| relation | `Sat` is `Zook.R1CS.Sat idx.denote x w`, i.e. `(A z)∘(B z) = C z` with `z = Sum.elim x w`. The public input `x` is bound and the witness is in `F^q`, not Boolean. `denote_surjective` (r2) shows that EVERY square Review R1CS over `Fin p ⊕ Fin q` is some `idx.denote`, so the `∀ idx` loses nothing. |
| extractor, relation, decidability | `relationDecidable = satDecidable` is computable, and it is the instance both conjuncts use. |
| named state function | `nativeState` (G04) is "first message decodes to a witness, or some chain bad event occurred". Its `TerminalLaw` (S05) is automatic once the last claim is the decision (`R00.Last`, a telescoping argument). So ALL the knowledge-soundness content sits in the per-round bounds (I06 `Round1`/`RoundStep`) together with `Σκ < 1`. §B.6 shows that this combination has teeth. |

### B.4 Earlier review defects D1–D5 against the FINAL targets
* **D1 (free model in H04).** Fixed. H04.Target takes slot families indexed by `(P, idx)` (rev 7).
  Without `idx` the protocol would be index-independent; P05's Lean lemma `h04_protocol_indep_idx`
  shows that, and the resulting contradiction is a paper argument (it uses exactly the
  KS ⇒ soundness step that `r2/Soundness.lean` formalizes). The delivered `H04.target` pins every
  slot to a producer definition, and my `profile_contract` restates the claim with `P00`/`P01`
  written inline.
* **D2 (I04 false without premises).** Fixed. `I04.agree` now assumes `C07.DC` and the level-0 `U`.
  It is not in the headline.
* **D3 (missing DC).** Fixed. `S06.Target` and `I06.Target` carry `C07.DC`. H00 takes DC as a
  premise and the RS form discharges it (`C07.c07_target`).
* **D4 (`V04general` false).** Not claimed. `V04.not_v04general` proves its negation. The coverage
  is the exhibited set, with `admissibleN` exact at `p = 64` for `6 ≤ k ≤ 24`.
* **D5 (`CharP F 2`).**
  * The headline binders contain `[CharP F 2]` (H00.target) or the concrete GF(2^128) instance.
  * The `Params`/`RSParams` types carry it as well.
  * The leaf targets carry it explicitly; the result is the duplicated binder noted in A.2.
* **Free slots, κ and C.** The frozen `S02`/`S03`/`S04`/`I06`/`S06` and the `H00`/`H04.Target`
  predicates are false or empty at arbitrary κ, C or verifier. The FINAL theorems instantiate them
  only at producers:
  * `S06.target` uses verifier `P01`, `κ = declaredLedger`, `C = R00.chain`, and EVERY prover
    (knowledge soundness does not depend on the honest prover);
  * `I06.target` uses `R00.chain` with `declaredLedger` (via `V02.dom`, case-split ≤ profile);
  * `I07.instance_mk` assembles these at `V02a.declaredLedger`, which equals the frozen ledger by
    `rfl`.
* **Missing `Adm`.** Fixed. P02, P03, P04, M05 and M07 assume `Adm` (rev 5/6), and H00 supplies
  `P.adm`.

### B.5 Hidden dependencies
Hidden dependencies on Q4, the terminal default, D-4, the exhibited sizes and the field.
* **Q4 / terminal default.** `q4_irrelevant` (r2) proves `P05.bizookModel {P with terminal := acct,
  terminalOK := h} idx mode = P05.bizookModel P idx mode` by `rfl`. So every security conclusion is
  independent of the Q4 reading. The reading only decides whether a `Params` value with a given shape
  EXISTS, through the admissibility field `terminalOK`, which is the D-3 terminal ≤ 512 threshold.
  * The profiles use the default `{}`, i.e. reading (A) with bound 512.
  * Reading (B) also passes.
  * Reading (C) fails at 2^16, 2^20 and 2^24 (V04). Even there the model, and so the security
    statement, is the same object. Only the D-3 "terminal ≤ 512 cells" claim depends on Q4. H04's
    docstring says "Q4 reading (A)", correctly.
* **Knowledge budget and CA counts.** These change only `budgets` and the ledger, never the protocol
  (`budget_only_in_budgets`, `protocol_indep_ca`).
* **D-4 (decoder).**
  * The model has no decoder argument (`decoder_not_in_model`).
  * The decoder enters only the named-extractor conjunct.
  * The generic H00 holds for EVERY decoder satisfying `C07.DC`. So the truth of the KS statement
    does not depend on which DC decoder is used.
  * At GF(2^128) the slot is `C07.decColRS`, a noncomputable definition. ArkLib's `linsolve` picks a
    solution of the Berlekamp–Welch linear system by `Classical.choose`
    (`ArkLib/…/BerlekampWelch/Sorries.lean`). Despite the file name it contains NO `sorry`, and its
    axioms are standard. Mathlib `Polynomial` arithmetic is noncomputable as well.
  * C07 proves the decoder's value is choice-independent: `bwDecCol_eq_some_iff` and `_eq_none_iff`.
  * So "explicit extractor" is accurate as an ALGORITHM description (BW + degree check + triangular
    coefficient recovery + agreement check + `wpart`). It is not a Lean-executable function. **This
    must be stated in H03 (correction D.2).**
* **Exhibited sizes.**
  * The premise-free forms (`H04.profile`, `corollary_profile`, `H00.capstone_profile`) quantify
    `k ∈ RS.smrExps` explicitly. They say so.
  * Elsewhere `budgetHyp` is an explicit premise.
  * My tiny instance (§B.6) shows this restriction belongs to the SM-R parameter RULE, not to the
    theorem. With a hand-made one-level shape the GF(2^128) capstone holds with NO premise at
    `N = p + q = 2`.
  * So H03 should phrase coverage as: theorem for every admissible `RSParams` with `budgetHyp`;
    premise-free at the five SM-R sizes; other shapes can be instantiated (correction D.3).
* **Field.** `field128_is_galoisField : Field128 = GaloisField 2 128` holds by `rfl`.
  * `CharP` and `Field` are Mathlib's GaloisField instances (`#synth`).
  * `|F| = 2^128` for EVERY `Fintype` instance (subsingleton); `finrank 𝔽₂ = 128`.
  * The profile basis `β` is `Profiles.gf128Field.β := Module.finBasisOfFinrankEq …`. This is an
    unspecified 𝔽₂-basis, existence proved by finrank, chosen classically.
  * The GF(2^128) model is therefore concrete only up to the choice of a basis of the
    splitting-field construction: there is no explicit modulus polynomial. `H04.target` is `∀
    RSParams`, so any explicit basis can be plugged in, but none is exhibited (correction D.4,
    relevant to B02).

### B.6 Adversarial checks
* **(a) RBR KS ⇒ soundness, formalized generically.** `r2/Soundness.lean` proves `rbr_soundness`
  for ANY IOP of the contract:
  ```
  π.KnowledgeSound R κ → (∀ w, ¬R x w) → ∀ pf, Pr_ρ[π.decision x pf ρ] ≤ Σ_{j<k} κ(j+1) x
  ```
  The proof is my own:
  * the contract state starts false (`empty`), is true on acceptance (`full`), and cannot flip on
    prover moves (`proverMoves`);
  * each per-round flip is bounded by the KS clause, instantiated with a prover whose private
    randomness is the challenge vector, through the measure-preserving involution
    `(t, r) ↦ (t[n:=r], t_n)`;
  * a union bound over rounds finishes.

  Axioms: standard only. This closes the paper-only step of the G06 review's D3 argument, for
  non-adaptive provers.
* **(b) Headline soundness.** `profile_soundness`: at every exhibited profile, for every R1CS index
  and every public input with NO witness, every fixed proof sequence for the named GF(2^128) verifier
  is accepted with probability `≤ 2^-100`. So the headline's KS conjunct is NOT vacuous.
* **(c) Tiny instance, `p = q = 1` (N = 2).**
  * **Shape.** `tinyShape` has one level with `μ = 0`, `n = 2048`, `K = 396`, `rad = 826`,
    `t = κ = 140`, and `W2` with `n2 = 1024`, `K2 = 134`, `rad2 = 445`, `t2 = 130`.
    `RS.V04shape mode {} 1 1 tinyShape` holds by `decide +kernel` (both modes). `Σκ ≈ 2^-104.30`,
    and I recomputed it in Python.
  * **Premise-free capstone.** `tinyRS : RSParams Field128 1 1` gives `tiny_capstone` (GF(2^128)
    `capstoneFor`) and `tiny_h04` (the full H04 body: capstone, named extractor, named simulator)
    with NO hypothesis.
  * **Concrete false statement.** For `unsatIdx` (`x₀·x₀ = 0`), `unsat_one` shows `x = (1)` has no
    witness and `sat_zero` shows `x = (0)` is satisfiable. `tiny_soundness` gives: every fixed proof
    of `x = (1)` is accepted with probability `≤ 2^-100`.
  * **Outcome.** No counterexample, as expected for kernel-checked theorems. The probes confirm that
    the statements are meaningful at the smallest R1CS and do not degenerate.
* **(d) Earlier adversarial results, re-checked in the current tree.**
  * The sat-oracle model (G06_review `H04Vacuous`) is now excluded: the headline names its model.
  * The always-accept one-round regression (`Bizook/ContractAudit.lean`) still forces `κ ≥ 1`.
  * `P01.verifier_nonconst` holds for every statement and challenge.

## C. Remaining premises, slot-only statements, NOT proved

### C.1 Premises of the final theorems and their producers
| theorem | premises | producer of the discharge |
|---|---|---|
| `H00.target` (generic) | `P : Params` (fields `adm : Adm p q shape`, `terminalOK`, data `code`, `knowledgeBudget`); `[Field F] [Fintype F] [DecidableEq F] [CharP F 2]`; **`CodeHyps P.code P.shape ca ca2`** (INJ/U/PAD at every level and `W2`, CA at fold widths and width 1) | RS: `S06.rs_discharge` / `codeHyps_rs` from C01 (INJ), C02 (U), C03 (CA, ArkLib `mcaError_interleaved_eq` + `rs_mcaError_le_of_le_relUDR`), C08 (PAD), F04 (normalizers from `BetaIndependent`) |
| | **`C07.DC P.code n0 K0 rad0 decCol`** | RS: `C07.c07_target` (BW decoder) |
| | **`V03.budgetHyp ca ca2 P`** (`closedForm ≤ budget < 1`) | V04 per profile: `h04_premises`, `budgetHyp_of_table`/`budgetHyp_of_V04shape`; my tiny shape |
| `H00.rs`, `H00.capstone_rs`, `H00.target_rs` | `P : RSParams F p q` (`rsLevels`, `rsAux`, `basisIndep`, `adm`, `terminalOK`); `budgetHyp` | V04 / tiny instance |
| `H04.target` / `body` / `corollary_bizookModel128` | `p+q ≤ 2^24` (unused), `knowledgeBudget = 2^-100` (unused), `budgetHyp` | V04 |
| `H04.profile`, `corollary_profile`, `capstone_profile128`, `H00.capstone_profile` | **none** | V04 `h04_premises` |

No premise states completeness, soundness, ZK, a state, a simulator or an extractor property.
`TerminalLaw` is discharged by S05/I05, the KS body by I07/I06, the simulator law by M07, and
completeness by P03/P01/S01.

### C.2 Statements that are true only at the slot producers
These frozen predicates are false or empty for arbitrary slots or κ:
* `S02`, `S03`, `S04` at κ ≡ 0;
* `I06`/`S06` at arbitrary κ/C or verifier;
* `H00.Target`/`H04.Target` at a constant-true verifier;
* `M07`/`P02`–`P04` without `Adm`.

The final H00/H04 statements instantiate every one of them at the producer definitions (B.1, B.4).
H00 never consumes S02–S04 directly. It uses `S06.target` (P01, `declaredLedger`, `R00.chain`),
which goes through `I07.instance_mk` and `I06.target` (`declaredLedger`, via `V02.dom`).

### C.3 What is NOT proved (in Lean)
* **Compiled security.** Merkle commitments, Fiat–Shamir, QROM and leaf hiding of the actual
  commitment are not covered. The capstone is an ideal-IOP statement.
* **Zero-knowledge scope.** It is honest-verifier and single-session. There is no malicious-verifier,
  repeated-session or Fiat–Shamir ZK.
* **Rust.** There is no Rust refinement or conformance. B00/B02 give a correspondence report only.
* **Efficiency.** No Lean bound on prover, verifier, extractor or simulator running time or operation
  count exists. E01–E04 are open and optional. The contract has no efficiency clause, so it accepts
  inefficient extractors and simulators. The named `E_B` and `simOf` are polynomial-time only on
  paper (B01). The Lean `E_B` is noncomputable (D-4).
* **Sizes beyond the profiles.**
  * There is no premise-free GF(2^128) result outside the five SM-R sizes at `p = 64`, except my
    hand-made tiny instance.
  * `V04general` is false for the SM-R rule.
  * Nothing is claimed for `N > 2^24` or for a non-power-of-two `N` at `p = 64`.
* **Generality of the construction.** Only the code record is generic. The layout is LAY-DP and the
  schedule is fixed by `Shape`. Only RS (novel basis on affine domains) is instantiated.
* **Explicit basis.** There is no explicit 𝔽₂-basis or modulus for GF(2^128) (B.5).
* **Paper-only claims.**
  * B01: complexity derivations, extractor and simulator algorithms, and decoder cost (BW cubic,
    Gao quadratic cited).
  * E00: efficiency criteria and threshold ratios such as "≥ 32× fewer reads".
  * SPEC: §12 efficiency formulas, the §17 implementation deltas, and the §19.1 O8/O9/O10/O14 items
    (O9: the Zook Nov-16 revision is unread).
* **SPEC security arguments now backed by Lean.**
  * §8 soundness: C05/C06/R0x/I06/S06.
  * §9 HVZK: M01–M08.
  * §11 completeness: P02/P03/S01.
  * Query and error bounds: V01–V04.
  * CA at factor 1: C03 through ArkLib.

## D. Corrections (exact list)
1. **Duplicate H02 dispatch** (coordinator). Reconcile `evidence/H02/AUDIT.md` (the other instance)
   with this report, `evidence/H02/r2/AUDIT.md`. Keep one canonical H02 evidence set. Do not
   integrate H02 from either report without noting the duplication.
2. **D-4 wording** (H03/paper/tasks.json). Say "named straight-line extractor `E_B`: an explicit
   algorithm; the Lean definition is noncomputable (ArkLib `linsolve` via `Classical.choose`, Mathlib
   `Polynomial`); the decoder's value is choice-independent (C07); the generic theorem holds for
   every decoder satisfying `C07.DC`". Do not say "executable" or "computable extractor".
3. **Coverage wording** (H03/SPEC §13/B01). "No premise only at the exhibited profiles" is a
   property of the SM-R RULE. The theorem covers every admissible `RSParams` satisfying `budgetHyp`.
   The tiny `p = q = 1` instance here (r2/Semantics `tiny_capstone`, `tiny_h04`) is premise-free
   too. Do not present `p + q ≤ 2^24` or `budget = 2^-100` as necessary conditions: they are unused
   premises of `H04.Target`.
4. **GF(2^128) representation** (B02/H03). State that the Lean field is Mathlib's `GaloisField 2 128`
   (a splitting field) and that the profile basis `β` is an unspecified basis from
   `Module.finBasisOfFinrankEq`. Any Rust correspondence needs an explicit isomorphism or basis, and
   the Lean side does not exhibit one.
5. **Traceability.** `evidence/G06/SHA256SUMS` records TargetsProfiles only up to `a1fe95bb…`
   (rev 3). Add the current `42cdc1a4…`, which S06, V01 and V04 evidence already record.
6. **H01 wording.** H01 says "#print axioms of 24 headline theorems". That is correct but partial:
   this audit covers ALL 596 declarations of the 11 modules plus the environment-wide inventory.
   H01's "text scan hits only docstrings" is confirmed.
7. **Optional cleanup** (non-blocking). Drop the duplicated `[CharP F 2]` binders that trigger the
   `overlappingInstances` linter in TargetsRev2. This is statement-preserving, but it needs a new
   frozen revision and FrozenCheck re-runs, so it is optional.
8. **Post-snapshot work** (coordinator). `Work/H04All.lean` and `Work/V04All.lean` (SPEC v3.4,
   nine sizes) appeared during this audit. They are outside `Bizook.lean` and outside this audit,
   so they need their own kernel and semantic check (same scripts: `r2/AxiomAudit.lean` with the
   module list extended, `r2/run_nanoda.sh` with the new headline names) before any H03 text cites
   them. The v3.4 SPEC sections that changed the rule must be checked against the frozen
   TargetsRev2 rev 7 statements, which this audit verified for SPEC v3.3.1.

## E. Verified / not verified by this audit
**Verified (Lean, standard axioms, from the isolated clean build):**
* the build itself;
* the axioms of all 596 Work-module constants, and the environment axiom inventory;
* the headline closure analysis;
* the exact types;
* the contract restatement of H04.profile and H00.target;
* Q4, budget and decoder independence of the model;
* `Field128 = GaloisField 2 128`;
* `SparseIndex.denote` onto R1CS;
* the generic RBR ⇒ soundness theorem and its instances at the profiles and at the tiny instance;
* the premise-free tiny-instance capstone and H04 body. This tiny instance is my own scratch
  construction, not a project claim;
* an independent re-typecheck of the whole headline closure (43,758 declarations) by `nanoda`,
  with only the three standard axioms permitted.

Python cross-checks (not proofs): the exact profile ledgers in `r2/ledger_recompute.out` (they match
V04) and the tiny-shape ledger.

**Not verified here:**
* the mathematical adequacy of the Review contract itself (Chiesa–Yogev definitions), beyond
  reading it;
* ArkLib/Mathlib definitions used only inside proofs, for example ArkLib's MCA error definitions.
  Their final statements are restated in the project's own `LevelCode.CA`, so they carry no meaning
  of their own;
* paper claims (B01, E00, SPEC §12) and benchmark correspondence (B02);
* the per-module `leanchecker` replay of project declarations outside the headline closure
  (§A.6). The ordinary kernel check during the clean build covers them.
* the other instance's evidence.

## F. Reproduction
```
# isolated clean copy (APFS clone); delete project builds; build
D=/private/tmp/h02r2-XXXX; mkdir -p $D/anonymous_credentials/shared
cp -cR /Users/zitek/Documents/GitHub/bizook $D/bizook
cp -cR /Users/zitek/Documents/GitHub/anonymous_credentials/shared/credential-policy \
  $D/anonymous_credentials/shared/
rm -rf $D/bizook/.lake/build $D/anonymous_credentials/shared/credential-policy/.lake/build
cd $D/bizook && lake build                                    # r2/Build_clean.out
lake env lean <repo>/evidence/H02/r2/AxiomAudit.lean          # r2/AxiomAudit.out
lake env lean <repo>/evidence/H02/r2/Semantics.lean           # r2/Semantics.out
lake env lean <repo>/evidence/H02/r2/Soundness.lean           # r2/Soundness.out
python3 -I <repo>/evidence/H02/r2/ledger_recompute.py         # r2/ledger_recompute.out
zsh <repo>/evidence/H02/r2/run_nanoda.sh $D/bizook <repo>/evidence/H02/r2   # §A.6
```
