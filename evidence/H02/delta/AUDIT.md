# H02 delta — independent audit of the nine-size GF(2^128) capstone (`Work/V04All`, `Work/H04All`)

Auditor: independent H02-delta reviewer, 2026-11-21, 15:31–17:22 CET. Lake root
`/Users/zitek/Documents/GitHub/bizook`, Lean `v4.35.0`. Read-only on the repository except this
directory. All builds and Lean runs used a private clean clone, `/private/tmp/h02-delta` (`WORKDIR.txt`).
Nothing the worker wrote (`evidence/V04All/*`, `evidence/H04All/*`) was used as evidence. Every check
below was re-done from the sources. Files named without a path are in `evidence/H02/delta/`.

## 0. Verdict

**ACCEPT WITH CORRECTIONS.** No Lean statement or proof has to change. The corrections (§5) concern
wording, scope statements and traceability in the worker's CLOSURE files, the SPEC and the future
H03/paper text.

* **Kernel.** The default target rebuilds cleanly from source (4108 jobs).
  * All 314 constants of `V04All` and `H04All` use only `propext`, `Classical.choice` and `Quot.sound`.
    That count includes auxiliary and internal constants.
  * The environment contains no custom axiom and no `native_decide` axiom.
  * The two new modules replay cleanly under `leanchecker`.
  * The full closure of the delta headlines re-typechecks under the independent kernel `nanoda`:
    43,997 declarations, with only the three standard axioms permitted.
* **Semantics.** `H04All.profileAll` and `H04All.corollary_profileAll` state exactly the body of the
  frozen `G06R2.H04.Target` (rev 7) at the bundle `V04All.rsParamsAll mode k`. The kernel checks this
  through `type_of%`, with the producer definitions written inline. The statements have **no premise**,
  hold for **every** `k` with `16 ≤ k ≤ 24` and both G-4 modes, and cover every sparse index. In the
  vocabulary of the UNCHANGED contract (my own restatement, `profileAll_contract`) they give:
  * perfect completeness;
  * round-by-round knowledge soundness with `κ = declaredLedger`;
  * the KS body for the named straight-line extractor `E_B`, which reads only `Π₁` and uses coins
    `Unit`;
  * HVZK with `ζ = 0` for the named simulator `M03.simOf`, whose view law equals the honest one
    exactly;
  * the per-string query bounds;
  * `0 ≤ κ_r` and `Σκ ≤ 2^-100 < 1`.
* **Shapes.** The nine bundle shapes are, entry for entry, the SPEC v3.4 §13.1 rows. I parsed the SPEC
  markdown mechanically and checked it with kernel `decide`. The rows are also non-degenerate:
  * non-empty;
  * RS-admissible;
  * `TerminalOK` under reading (A) with bound 512;
  * `2^-101 ≤ Σκ ≤ 2^-100` under both ledgers.

  My exact recomputation of all 18 ledger brackets from SPEC §8.3 reproduces the SPEC values.
* **Rule.** `V04All.genAt`/`lamAll`/`allRule` agree with the SPEC generator
  `g03_params.sm_profile(…, rule="dpmu")`/`sm_budgeted_both` on all 570 output lines: 551 grid points
  (`k = 6…24` × `λ_q = 101…129`) plus the 19 selected rules. The outputs are byte-identical. Nothing
  is vacuous:
  * the empty `noShape` appears only below 2^16, as the rule's "no shape" sentinel;
  * no headline mentions `k` outside `[16, 24]`;
  * the knowledge-soundness conjunct implies ordinary soundness `≤ 2^-100` against every fixed proof
    of every false statement, and a concrete false statement exists at every size (§3.6).

## 1. Inputs and frozen targets

Hashes were taken at 15:31 and re-checked unchanged at 17:22: all 155 files of `INPUTS_sha256.txt`
(152 project modules, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`).

| file | sha256 (prefix) | reference | status |
|---|---|---|---|
| `Bizook/Capstone/TargetsRev2.lean` | `f892871d…` | `evidence/G06/SHA256SUMS` rev 7; `evidence/H00/sha256.txt` | **unchanged** |
| `Bizook/Capstone/TargetsProfiles.lean` | `42cdc1a4…` | `evidence/G06/SHA256SUMS` rev 7 line (H02 correction 5 applied) | **unchanged** |
| `Review/IOPContract.lean` | `1d8c608a…` | `evidence/H00/sha256.txt` | **unchanged** |
| `Bizook/Capstone/InterfacesRev2.lean` | `507838dd…` | G06, H00 | unchanged |
| `Review/ProofTargets.lean`, `Review/R1CS.lean`, `GenericTargets.lean`, `Targets.lean`, `Field.lean` | `207dedc4…`, `3599be44…`, `d2963614…`, `c7be603f…`, `2999f609…` | H00 / H02 r2 | unchanged |
| `Work/V04All.lean` | `f0884f65…` | `evidence/V04All/SHA256SUMS`; H02 r2 §A.1 | as delivered |
| `Work/H04All.lean` | `ab3b0d5d…` | `evidence/H04All/SHA256SUMS`; H02 r2 §A.1 | as delivered |
| `Bizook.lean` | `ff9e9f90…` | H02-audited `26b74c9d…` | identical to the audited file **plus exactly** `import …Work.H04All` and `import …Work.V04All`: removing those two lines re-hashes to `26b74c9d…` |
| `evidence/G03/SPEC.md` (v3.4) | `35819ee0…` | `evidence/G03/SHA256SUMS` | used as the spec |
| `evidence/G03/checks/g03_params.py` | `377b7d82…` | `evidence/G03/SHA256SUMS` | used read-only, from a hash-checked private copy |

Every other one of the 153 files in the H02 snapshot (`evidence/H02/source_sha256_original.txt`) is
unchanged. So the H02-audited closure is untouched, and the delta consists of exactly the two new
modules plus their two import lines.

The 16 dependency checkouts are at their manifest revisions with no modified tracked file (`git
rev-parse`/`status`, read-only on the clone). They include z-lean `d6202f1f`, ArkLib `51a35e41`,
CompPoly `a1ac8925` and mathlib `56a00585`.

## 2. Kernel and dependency audit

### 2.1 Clean build
Log: `Build_clean.out`.
* **Setup.** APFS clone of the repo and of the `credential_policy` path dependency. Both `.lake/build`
  directories were deleted, then `lake build` ran on the default targets.
* **Result.** `Build completed successfully (4108 jobs)`, EXIT=0, 3 min 26 s. This is the H02 r2 count
  (4106) plus the two new modules.
* **What was compiled.**
  * All 152 project modules and both CredentialPolicy modules were compiled. Every olean is dated
    15:32:43–15:36:06, after the deletion; none pre-existed.
  * Only 4 dependency modules were replayed: z-lean `LinearCodes.Algebraic.{Agreement, Code}`,
    `LinearCodes.MCA.Definitions` and ArkLib `Polynomial.Bivariate`. This is the same set as in H02 r2.
  * No artifact cache was configured.
* **Messages.** 0 errors and 0 `declaration uses sorry`. `V04All` (24 s) and `H04All` (4.0 s) emit **no
  diagnostic at all**.

### 2.2 Axioms
Source `AxiomAudit.lean`, output `AxiomAudit.out`. The script is a meta-program over the module data,
with `Lean.collectAxioms` run on every constant.

**Every constant of both modules.** There are 314: 309 in `V04All` (161 non-internal) and 5 in
`H04All`. Their axiom sets:

| axiom set | constants |
|---|---|
| `{propext, Classical.choice, Quot.sound}` | 76 |
| `{propext, Quot.sound}` | 33 |
| `{propext}` | 127 |
| none | 78 |

None uses an axiom outside the standard three, and no `sorryAx` appears.

**Constants the scan flagged.** Only four: `fixLevel`, `fixAux`, `switchLevel` and `stagesAll`
`._unsafe_rec`, all `partial`. They are Lean 4.35 compiler artifacts that every structurally recursive
`def` gets:
* `UnsafeRecProbe.out` shows that a plain probe definition gets one, and so do the H02-audited
  `V04.levelFix` and `V04.expSearch`.
* The kernel definition of `fixLevel` does not mention its `_unsafe_rec`.
* The headline closure reaches **no** partial or unsafe constant.

No `opaque`, `axiom`, `implemented_by` or `extern` constant is declared in either module.

**Environment.** There are exactly 12 axiom declarations, all in `Init`: the three standard axioms,
`sorryAx` (unreached) and 8 unsafe compiler axioms. No constant name anywhere contains
`native_decide`. In v4.35 `native_decide` leaves an axiom `<decl>._native.native_decide.ax_*`, and
`Lean.ofReduceBool` no longer exists (`NativeProbe.out`). So the environment inventory is the
authoritative "no `native_decide`" evidence.

**Delta headline closure.** The closure (types, values and proofs) of 20 roots has 43,330 constants:
* the 4 H04All theorems;
* in V04All: `v04profileAll`, `v04profileAll_both`, `h04_premisesAll`, `rsParamsAll`,
  `admissibleN_allRule`, `admissibleNAll_allRule`, `rule_eq_allTable`, `gridAll`, `noShapeBelow`,
  `lamAll_table`, `genAt_ok`, `genAt_t_spec`, `ledger_bracketsAll`, `cost_tableAll`,
  `v04profileAll_readingB` and `not_v04profileAll_readingC`.

What the closure reaches:
* axioms: exactly the three standard ones;
* no unsafe and no partial constant;
* the same 22 opaque constants as H02 r2: Mathlib `irreducible_def` wrappers, `Lean.opaqueId` and
  `String.Internal.append`;
* 64 core `extern`/`implemented_by` primitives.

**New trusted project surface** compared with the H02 headline closure:
* V04All (199) and H04All (5);
* V04 (36): `TOK`, `minT`, `expSearch`, `binSearch`, `dom4`, `smrB0`, `smrC0`, `lamGrid`, `ledger`,
  `costRow` and their specs;
* InterfacesRev2 (42): `noConfusion`/`DecidableEq`/`Inhabited` of the shape structures, `readBound`,
  `oracleCells`;
* TargetsRev2 (3): the frozen `RS.RSAdmissible`, `RS.admissibleN` and `RS.pow2`.

**`#print axioms`.** `H04All.{profileAll, corollary_profileAll, capstone_profileAll128,
corollary_profileAll_both}`, `V04All.{v04profileAll, v04profileAll_both, h04_premisesAll, rsParamsAll,
admissibleN_allRule, rule_eq_allTable, ledger_bracketsAll}` all give `[propext, Classical.choice,
Quot.sound]`. `gridAll` gives `[propext]`.

**Statement closure** (no proofs) of the five task headlines: 30 project-level `noncomputable` defs.
The six with direct `Classical` use are:
* `decSpec`;
* `R00.chain`;
* four `DecidableEq Field128 := Classical.decEq` instances. Two of these are new, in V04All and H04All;
  a subsingleton class cannot change meaning.

`V04All.rsParamsAll` is noncomputable only through `gf128Field`. It has the same status as H02's
`V04.rsParams`.

### 2.3 Independent kernel replays
* **`leanchecker`** (lean4checker, toolchain v4.35.0) replay of `Bizook.Capstone.Work.V04All` (36 s)
  and `…H04All` (11 s): rc 0, no output (`leanchecker.out`).
* **`nanoda_bin`.** `run_nanoda.sh` and `nanoda_config.json`, output `nanoda.out`.
  * **Export.** `leanexport` exported 13 delta roots with all dependencies: 288 MB, 851 inductive
    blocks, 9,760 defs, 31,544 theorems, 22 opaques, 4 quot, and **3 axioms (propext, Quot.sound,
    Classical.choice)**, with 0 unsafe declarations and all roots present (`export_census.py`).
  * **Check.** `nanoda` ran with `permitted_axioms = [propext, Classical.choice, Quot.sound]` and
    `unpermitted_axiom_hard_error = true`. Result: **"Checked 43997 declarations with no typechecker
    errors"**, rc 0, 32 s. The pretty-printer note "Unable to print axioms" is benign; H02 r2 shows the
    same note in a control run.

## 3. Semantic audit

All files in this section compile with standard axioms only and EXIT=0.

### 3.1 Exact statement (`Semantics.out`, `#check @…`)
```
H04All.profileAll : ∀ (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24)
  (idx : SparseIndex Field128 64 (2 ^ k - 64)),
  Targets.capstoneFor (mkModel P.toParams idx (slotProver P idx) (slotVerifier P idx) κ) ∧
  (∃ hterm, knowledgeWithFor (mkModel …) Unit (EB (rsFam P.field.β) (slotDecCol P) …)
              (nativeState … (DB …) (chainBad (slotC P idx)) … hterm)) ∧
  privacyWithFor (mkModel …) (Chals × SimCoins) (M03.simOf (slotVerifier P idx) (slotPsi P idx) (slotCanon P idx))
  -- with P := V04All.rsParamsAll mode k h16 h24, κ := declaredLedger (caOf mode) P.shape.aux.n2 (2^k−64) P.shape
```
* **Binders.** The only binders are `mode`, `k`, the two range proofs and `idx`. There is no premise.
  The range proofs force `k ∈ {16,…,24}` exactly, so no instance exists outside the range and nothing
  is claimed there.
* **`corollary_profileAll`.** The same three conjuncts at `P05.bizookModel128 P idx mode`, with
  `C07.decColRS`, `P05.bizookIOP`, `P05.bizookChain` and `P05.bizookSim`.
* **`capstone_profileAll128`.** Its first conjunct.
* **`corollary_profileAll_both k`.** **Only the capstone conjunct**, under both ledgers at the one
  bundle `rsParamsAll .columnUnion k`.

### 3.2 It is the frozen target, not a weakening (`Semantics.lean` §4)
* `frozen_target_inline mode` is the frozen `G06R2.H04.Target`, with the producers written **inline**:
  `P00.prover`, `P01.verifier`, `C07.decColRS`, `R00.chain … (P01.verifier …)`, `M02.psi` and
  `M02.canon`.
* `profileAll_from_frozen` and `corollaryAll_from_frozen` prove `type_of% (H04All.profileAll mode k h16
  h24 idx)` and `type_of% (H04All.corollary_profileAll …)` from that frozen target. They instantiate it
  at `rsParamsAll mode k` and its three premises, which come from `V04All.h04_premisesAll`.
* So the delivered statements ARE the frozen body at the nine bundles.
* `named_model_eq` and `named_sim_eq` (`rfl`) show that the paper-form model and simulator are the
  slot-form ones.
* `capstoneFor_generic` (`Iff.rfl`) shows the GF(2^128) `Targets.capstoneFor` is SPEC §13.4's
  `Generic.Targets.capstoneFor`.

### 3.3 Contract restatement (`profileAll_contract`)
My own statement fixes `π := mkIOP (P00.prover (rsFam β) idx.denote) (P01.verifier (rsFam β)
idx.denote)` with `κ := declaredLedger …`. For every `mode`, every `16 ≤ k ≤ 24` and every `idx`, it
proves the following from `H04All.profileAll` by projections and `rfl` only:

| | conclusion |
|---|---|
| (0) | `π.rounds = roundsOf 64 (2^k−64) shape` |
| (1) | `π.Complete Sat` |
| (2) | `π.KnowledgeSound Sat κ` (UNCHANGED `IOPContract`, hash `1d8c608a…`) |
| (3) | `π.ZeroKnowledge Sat (fun _ => 0)` |
| (4) | `π.QueryComplexity (queries 64 (2^k−64) shape)` |
| (5) | `∀ x, (∀ j, 0 ≤ κ_{j+1} x) ∧ Σ_{j<rounds} κ_{j+1} x ≤ 1/2^100` |
| (6) | `∃ S, KnowledgeSoundWith π Sat κ Unit (fun x pf _ => DB (rsFam β) (C07.decColRS P) x (pf ⟨0,_⟩)) S` |
| (7) | `∀ x w, Sat x w → ∀ test, Pr_{(c,ρ)}[test(π.view x w c ρ)] = Pr_{(ρ,y)}[test(simOf (P01.verifier …) (M02.psi …) M02.canon x (ρ,y))]` |

In (6) the extractor is the named straight-line `E_B`: it reads only `Π₁`, takes coins `Unit`, and
uses no challenge and no relation. In (7) the simulator's equality is **exact**.

`profileAll_budgets` adds the remaining fields: privacy error = privacy budget = 0, and knowledge
budget = `1/2^100 < 1`.

### 3.4 Bundle data and relation to the H02-audited H04
`bundle_data`, `bundle_mode_indep`, `allTable_entries` and `relation_to_H04` establish:
* **Field.** `field = Profiles.gf128Field` with `e = 128`, and `Field128 = GaloisField 2 128` by
  `rfl`, with `|F| = 2^128`. The code is `rsFam gf128Field.β`.
* **Other data.** Terminal accounting `{reading := .ua, bound := 512}`, i.e. Q4 reading (A). Budget
  `1/2^100`.
* **Shape.** The shape is `allTable k`, which per size is:

  | k | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 |
  |---|---|---|---|---|---|---|---|---|---|
  | shape | `smr16` | `smr17` | `smr18` | `smr19` | `smr20` | `smr21` | `smr22` | `smr23` | `smr24fb` |
* **Modes.** One bundle serves both modes (`rfl`).
* **Relation to the old bundles.** At 16/19/20/23 the shapes equal both of V04's tables. At 2^24 the
  nine-size bundle equals V04's **column-union** bundle `smr24fb` (`λ_q = 103`) in **both** modes, so
  `H04All.profileAll .factor1 24` is **not** `H04.profile .factor1 24`, which is about the archived
  v3.3.1 shape `smr24` (`λ_q = 102`).

### 3.5 Shapes are the SPEC v3.4 §13.1 shapes and are not degenerate
* **Python parse** (`spec_extract.py` → `spec_extract.out`). The script parses SPEC v3.4 §13.1 (the
  shape table and the exact-ledger table) and the §0 headline table straight from the markdown. For
  all nine rows it checks the §2.2 rule and the derived quantities:
  * level 0: `μ_0 = 4`; `B_0` the largest power of two `≤ ⌈N1/16⌉`; `C_0`; `n_0 = 2^⌈log₂4B_0⌉`;
  * switches: `m_sB_s = B_{s−1}`; `C_s = ⌈(K_{s−1}−B_{s−1})/m_s⌉`; a switch only while
    `K_{s−1} > 512`;
  * domains: rate-1/4 domains for `s ≥ 1` and for `W2`;
  * codes: `rad = ⌊(n−K)/2⌋`; `t = min_t(rad/n, λ_q)`; `1 ≤ t ≤ κ ≤ B`;
  * aux word: `K2 = κ2 + 4 + 2Σμ`;
  * terminal: `N_S ≤ 512`;
  * counters: rounds, reads, oracle cells, explicit cells and proof cells are recomputed from the
    interface formulas.

  It then recomputes `Σκ·2^100` **exactly** from the SPEC §8.3 profile column, under both ledgers.
  **All checks pass, and all 18 brackets equal the SPEC's.**
* **Kernel `decide`** (`SpecCheck.lean`, generated from the parse, NOT from the worker's Lean) proves:
  * `allTable_eq_spec`: every level `(μ, m, B, κ, C, K, d, rad, t)` and `W2 (κ2, K2, d2, rad2, t2)` of
    the nine Lean shapes equals the SPEC literals;
  * `allTable_pow2`: `n = 2^d` everywhere;
  * `costs_eq_spec`: `[S, rounds, reads, oracle, proof cells, N_S, K2]`;
  * `lams_eq_spec`: `λ_q`, from the kernel theorem `lamAll_table`;
  * `brackets_eq_spec`: the worker's `bracketTable`, whose brackets `ledger_bracketsAll` kernel-proves,
    equals the SPEC column;
  * `terminal_eq_spec`.
* **Non-degeneracy** (`Semantics.lean` §6):
  * `card_both`: `RS.V04shape` in **both** modes at all nine sizes. That clause is `ShapeAdm`
    (non-empty levels, `LevelAdm`, `AuxAdm`, level-0 capacity, `StepAdm`) ∧ `RSLevel 128` at every
    level ∧ `RSAux 128` ∧ `TerminalOK {}` ∧ `closedForm ≤ 2^-100`.
  * `levels_nonempty`.
  * `ledger_lower`: `Σκ ≥ 2^-101` (strictly positive, both ledgers), so no "zero ledger" makes the
    budget vacuous.
  * `ell_all`: `ℓ = k`.

  The predicates are the frozen ones (hash-pinned), with the SPEC v3.4 meaning: `A-domain`,
  `A-radius`, `A-query`, `A-layout`, Q4 reading (A) and the §8.3 profile ledger.
* **Margins.** Margins over 2^-100 are thin. The smallest is **0.060 bit** at 2^23 under column union;
  at 2^23 under factor 1 it is 0.214 bit, and at 2^21 under column union 0.322 bit. They are exact
  and proved (`ledger_bracketsAll`), but nothing beyond the per-size values may be claimed.

### 3.6 The knowledge-soundness conjunct has teeth (`SoundnessAll.lean`)
* **Generic step.** The generic `rbr_soundness` is copied verbatim from H02 r2 and re-checked here. It
  says: any contract IOP with `π.KnowledgeSound R κ` accepts every fixed proof sequence of a
  witness-free statement with probability `≤ Σκ`.
* **`profileAll_soundness`.** At every `16 ≤ k ≤ 24` and both modes, for every index and every public
  input with no witness, the named GF(2^128) verifier accepts any fixed proof with probability
  `≤ 2^-100`.
* **Concrete instance `cIdx q`.** This is `0·0 = x₀` at `p = 64` and any `q`:
  * `unsat_one`: `x = 1` has no witness;
  * `sat_zero`: `x = 0` is satisfiable with every witness;
  * `concrete_soundness`: the bound for `x = 1` at all nine sizes.

  So the soundness hypothesis is satisfiable, and the completeness conjunct has content, at every
  size.

### 3.7 `genAt`/`allRule` encode the SPEC generator
The headline does not depend on the rule: `rsParamsAll` uses the literal `allTable`. The rule matters
only for the claims "the nine profiles are the v3.4 rule's output" (`rule_eq_allTable`) and "no shape
below 2^16" (`noShapeBelow`, `admissibleN_allRule`).

**Line-by-line reading** against `g03_params.sm_profile(rule="dpmu")`, `_sm_finish`,
`sm_budgeted_both` and SPEC §2.2 items 1–6:

| SPEC / Python | Lean |
|---|---|
| `level()` fixed point from κ = 1; `n ≤ K` → None; `rad = 0` → None; return at `t ≤ κ` | `fixLevel` (`.no`, same order) |
| `n = 2^clog2(4·(nsize or K))` | `dom4 = RS.pow2 (Nat.clog 2 (4x))` |
| `min_t` = least `t ≥ 1` with `(1−δ)^t ≤ 2^-λ` | `minT`, proved least by `V04.minT_spec` and `TOK_iff` |
| `B0 = 2^(bitlen(⌈N1/16⌉)−1)`, `C0 = ⌈max(0, N1−16B0)/16⌉`, `n0` sized by `B0`, reject `κ0 > B0` | `smrB0`, `smrC0` (truncated subtraction = `max 0`), `level0All` |
| loop while `K > 512`; `μ_s = 4,3,2,1`; skip unless `2^μ ∣ B`; `B/2^μ`, `⌈(K−B)/2^μ⌉`; skip if None or `κ > B`; none → no shape | `stagesAll`, `switchLevel`, `pick` |
| W2: `K2 = κ2 + 4 + 2Σμ`, same fixed point; generator raises at radius 0 | `fixAux`: `.abort`, unreachable since `n2 ≥ 4K2`, `K2 ≥ 5` |
| least `λ ∈ [101,129]` with a shape and column-union ledger `≤ 2^-100`, asserting factor-1 `≤` column union | `lamAll = lamGrid.find? lamOKAll`, testing both ledgers (equivalent) |
| profile ledger | `V03.closedForm`: front `4ℓ+5`, fold `ca(n, 2^{μ−j})+2`, switches, γ `ca(last,1)+n2+1`, terminal max; `caCount` factor 1 = `n`, column union = `w·n` |

**Executed comparison** (`RuleGrid.lean` → `RuleGrid.out`, `rule_grid.py` → `rule_grid.out`, summary
`rule_crosscheck.out`). The Lean `#eval` side and the UNMODIFIED generator side were compared on the
grid `p = 64`, `q = 2^k−64`, `k = 6…24`, `λ_q = 101…129` (551 points), plus `lamAll`/`allRule` against
`sm_budgeted_both` per `k` (19 lines). The generator ran from a private copy, hash-checked
`377b7d82…`, without bytecode.

Its quadratic `min_t` loop does not terminate in practice at the small radii below 2^16, so it was
monkey-patched with an exact equivalent: exponential plus binary search on the monotone integer
predicate, self-tested equal to the original on 140 inputs.

**Results:**
* **570/570 lines are byte-identical** (sha256 `36ad7931…` on both sides).
* There is 0 Lean `.abort` and 0 generator error.
* 313 grid points return None: all 290 for `k ≤ 15`, `k = 17` at `λ_q ≥ 118` (12 points) and `k = 21`
  at `λ_q ≥ 119` (11 points). The other 238 points give shapes.
* The selected `λ_q` and shapes for `16 ≤ k ≤ 24` are the SPEC rows.

This agrees with the kernel theorems `gridAll`, `noShapeBelow`, `rule_eq_allTable` and `lamAll_table`.
The faithfulness of the Lean rule to the Python generator is established by this reading and
execution, as it must be; it is not a Lean theorem. `genAt_ok` and `genAt_t_spec` prove only the
structural and least-`t` properties of the output, for all inputs.

**Vacuity.**
* The empty `noShape` is only `allRule`'s "no λ works" sentinel, and it is proved non-admissible.
* The real content of "no shape below 2^16" is `noShapeBelow`: the generator returns None at **every**
  `λ_q ∈ [101,129]`, for `6 ≤ k ≤ 15`. `admissibleNAll`'s `k ≤ 15` direction holds only because of
  the sentinel.
* `allTable`'s `| _ => smr16` filler serves `k = 16` (the correct SPEC row). Every statement over
  `allTable` is guarded by `16 ≤ k ≤ 24`.

## 4. Accuracy of the worker's scope claims

Checked against the code and the evidence above.

### 4.1 `evidence/V04All/CLOSURE.txt`

The main claims are accurate:
* the nine-size card in both modes on one table;
* the rule as a Lean function, with output equal to the table;
* the admissible-N statement on `6 ≤ k ≤ 24`;
* "no shape at any `λ_q` for `k = 6…15`";
* H04's premises at all nine sizes;
* the cost table and the `10^-6` brackets;
* "Remaining assumptions: NONE";
* the "NOT claimed" list.

Inaccuracies, all wording (corrections C4–C7):
* The axiom summary covers "All 97 V04All declarations". The module has 309 constants (161
  non-internal); 97 is the number of names the worker printed. The complete census is §2.2: all
  standard.
* "no `Lean.ofReduceBool` (no `native_decide`)" is a vacuous check in v4.35, because the constant does
  not exist. The evidence is the axiom inventory. The same sentence appears in H04All's CLOSURE.
* "every value checked in the kernel" against the SPEC: the kernel checks literals the worker
  transcribed. Agreement with the SPEC text was not independently established until §3.5 here. It is
  now confirmed.
* The "independent cross-check" lives in an ephemeral session scratchpad and is not committed. It is
  superseded by `RuleGrid.lean`/`rule_grid.py`/`rule_crosscheck.out` here.

### 4.2 `evidence/H04All/CLOSURE.txt`

The main claims are accurate:
* the frozen `H04.Target` body with no hypothesis at every `N = 2^k`, `16 ≤ k ≤ 24`, `p = 64`;
* both modes on the same bundle;
* reading (A) and budget `2^-100`;
* every sparse index;
* one named model, extractor and simulator;
* "other N conditional"; the premises `p+q ≤ 2^24` and the budget value are logically redundant.

Corrections C8–C11 apply:
* "explicit Berlekamp–Welch column decoder" lacks the D-4 caveat.
* `corollary_profileAll_both` is described as "the named-model corollary" in both modes, but it states
  only the capstone conjunct.
* The "DOES NOT COVER" list omits several H02 canonical items:
  * the HVZK scope (honest verifier, single session);
  * the unspecified basis `β`;
  * the noncomputability of `E_B`, the prover, the verifier and the simulator;
  * the change of 2^24 factor-1 shape relative to H04.

## 5. Corrections (exact list)

Binding on H03, the paper, the SPEC owner and the coordinator.

**C1 — Size scope (replaces H02 `CLOSURE.md` correction 1).** The premise-free GF(2^128) capstone is
now audited at `p = 64`, `N = 2^k` for **every** `k ∈ {16, 17, …, 24}`, in both G-4 modes, at Q4
reading (A) with budget `2^-100`.
* Cite `H04All.corollary_profileAll` (named-model form) or `H04All.profileAll`, plus
  `V04All.v04profileAll` for the card.
* Never write "every `N ≤ 2^24`" or "every circuit of size `≤ 2^24`".
* Non-powers of two, `p ≠ 64`, `N < 2^16` and `N > 2^24` remain **conditional**: they are covered only
  via `H04.target`/`H00.rs` with a `budgetHyp` premise, and nothing numeric is claimed for them.

**C2 — 2^24 shape.** Under SPEC v3.4 the 2^24 profile is `smr24fb` (`λ_q = 103`) in **both** modes, so
`H04All … 24` is about `smr24fb`.
* `H04.profile .factor1 24` (H02-audited) is a valid theorem about the archived v3.3.1 shape `smr24`
  (`λ_q = 102`). That shape fails the column-union ledger and is not a v3.4 profile.
* H03 must cite H04All for all nine v3.4 sizes, and must not combine H04 factor-1 2^24 numbers (9,654
  reads, `N_S = 403`, `K2 = 167`) with v3.4 tables (9,757 reads, `N_S = 405`, `K2 = 168`).

**C3 — `corollary_profileAll_both`.** It states the **capstone conjunct only**, under both ledgers on
one bundle.
* The full three-conjunct statement (capstone, `E_B`, simulator) in both modes is
  `corollary_profileAll .factor1` together with `corollary_profileAll .columnUnion`, which share one
  bundle by `rsParamsAll_mode_indep` (`rfl`).
* Fix the H04All docstring wording "the named-model corollary holds under the factor-1 AND the
  column-union ledger" in its CLOSURE and in H03.

**C4 — Axiom census wording** (V04All CLOSURE). Replace "All 97 V04All declarations" with "the 97
printed declarations". The complete census is H02-delta §2.2: 314 constants of V04All and H04All,
including auxiliary ones, use axioms ⊆ `{propext, Classical.choice, Quot.sound}`.

**C5 — `native_decide` evidence** (both CLOSUREs). Replace "no `Lean.ofReduceBool`" with: "no
`*._native.native_decide.ax_*` axiom exists in the imported environment (12 `Init` axioms only)".
`Lean.ofReduceBool` does not exist in v4.35 (`NativeProbe.out`).

**C6 — SPEC agreement wording** (V04All CLOSURE and H03). Say "kernel-checked against literals
transcribed from SPEC v3.4; the agreement with the SPEC text (shapes, `λ_q`, cost rows, brackets,
terminal cells) is independently confirmed (H02-delta `SpecCheck.lean`, `spec_extract.out`)". Do not
say "every value checked in the kernel" against the SPEC.

**C7 — Rule claim wording** (H03, paper, SPEC §2.2/§13).
* The kernel proves that the Lean transcription `allRule` outputs the nine table shapes, and that its
  generator `genAt` returns "no shape" at every `λ_q ∈ [101, 129]` for `N = 2^k`, `6 ≤ k ≤ 15`.
* That `allRule` IS the SPEC generator is established by code reading and by byte-identical agreement
  on the whole evaluated grid (H02-delta §3.7). It is not a Lean theorem.
* Outside `p = 64`, `N = 2^k`, `6 ≤ k ≤ 24`, `λ_q ∈ [101, 129]` nothing is claimed about the rule.
* For "no shape below 2^16" cite `noShapeBelow`. `admissibleNAll`'s `k ≤ 15` direction holds only by
  the `noShape` sentinel.
* Zero-filling smaller circuits to the 2^16 profile (SPEC §19.2 (c)) remains possible and is
  conditional.

**C8 — D-4 / computability** (H04All CLOSURE "explicit Berlekamp–Welch column decoder", H03, paper).
H02 `CLOSURE.md` correction 2 applies verbatim to the nine sizes.
* `E_B` (via `C07.decColRS`: ArkLib `linsolve` with `Classical.choose`, and Mathlib `Polynomial`), the
  simulator, the prover and the verifier are explicit algorithms but **noncomputable** Lean
  definitions.
* The decoder's value is choice-independent (C07).
* Efficiency is paper-only (B01).

**C9 — Field basis** (H02 r2 D.4, applies unchanged). `rsParamsAll` uses `Profiles.gf128Field`. Its `β`
is an unspecified 𝔽₂-basis (`Module.finBasisOfFinrankEq`) of Mathlib's `GaloisField 2 128`; no
explicit modulus or basis is exhibited. This matters for any Rust correspondence (B02).

**C10 — Q4.** The security conclusions are Q4-independent; `q4_irrelevant` (H02 r2) applies to any
`Params`. The bundles are built at reading (A), bound 512. V04All proves:
* reading (B) passes at all nine sizes;
* reading (C) (`u_a + u2 ≤ 512`) **fails** at 2^16, 2^17, 2^20, 2^21 and 2^24 (`readingC_allTable`).

So any "terminal ≤ 512" sentence must name reading (A).

**C11 — "Not covered" list for H03/paper** (complete the H04All CLOSURE). In addition to C1/C7, the
following are not proved:
* compiled security (Merkle, Fiat–Shamir, QROM, leaf hiding);
* malicious-verifier, multi-session or Fiat–Shamir ZK (HVZK is honest-verifier and single-session);
* Rust behaviour and conformance;
* wall-clock time and bytes;
* operation counts, and prover/verifier/extractor/simulator running time.

Only the RS code family (novel basis, affine domains) is instantiated; other codes only via the
generic H00 with `CodeHyps`, `C07.DC` and `budgetHyp`.

**C12 — Margins.** Quote margins only per size, as proved (`ledger_bracketsAll`; SPEC §13.1):
* thinnest 0.060 bit (2^23, column union);
* 0.214 bit (2^23, factor 1);
* 0.322 bit (2^21, column union).

**C13 — SPEC text updates** (SPEC owner).
* Several places still say that 2^17/2^18/2^21/2^22 "await the coordinator's V04 extension" or are
  "[COMP]/pending":
  * §0: the headline bullet "New sizes" and "Statement scope";
  * §0.1: the §13 row;
  * §2.2: "Admissible N" and "Nonvacuous";
  * §13.4: "Proof status".

  These sizes are now kernel-checked: V04All `v04profileAll`, `rule_eq_allTable`,
  `admissibleN_allRule`, `noShapeBelow`, `cost_tableAll`, `ledger_bracketsAll`; H04All
  `corollary_profileAll`. This delta audit covers them.
* §0 / §2.2 state "no shape at `N = 2^k`, `5 ≤ k ≤ 15`" (and "`k ∈ {5, …, 15}`"). At `p = 64`, `k = 5`
  is not a valid size (`2^5 < p`). The Lean statement is `6 ≤ k ≤ 15`, with `k = 6` meaning `q = 0`.
  Write "`6 ≤ k ≤ 15`".

**C14 — Optional, non-blocking.**
* The module docstring at the end of `Bizook.lean` ("No full IOPContract.IOP or Fulfils instance has
  been constructed yet") is stale. It is not frozen and changes no statement.
* The H02 hygiene items stay open: the `credential_policy` path dependency, and the duplicated
  `[CharP F 2]` binders.

H02 `CLOSURE.md` corrections 2–6 remain in force and apply to the nine-size theorems unchanged: they
use the same model, extractor, simulator and generic-theorem premises.

## 6. Verified and not verified

**Verified.** Each item comes from the isolated clean build, uses standard axioms only, and is
reproducible from this directory:
* the build;
* the per-constant axioms of both new modules, and the environment axiom inventory;
* `leanchecker` replay of both modules;
* the `nanoda` re-typecheck of the 43,997-declaration delta closure;
* the exact statements;
* the contract restatement and the frozen-form identity at all nine sizes and both modes;
* bundle data, and the relation to the H02-audited H04;
* the shapes, costs, `λ_q`, brackets and terminal cells against the SPEC text (kernel), plus the
  SPEC's internal consistency and my exact ledger recomputation (Python);
* non-degeneracy;
* RBR ⇒ soundness at all nine sizes, with a concrete false statement;
* agreement of the Lean rule with the SPEC generator on the full grid (execution).

**Not verified here:**
* the H02-audited parts. I re-hashed them but did not re-audit them: the generic H00/S06/I06/M08 proofs
  and the frozen definitions' adequacy (H02 r2 §B);
* the mathematical adequacy of the Review contract itself;
* paper-only claims (B01, E00, SPEC §12, the efficiency figures in §0);
* the Rust correspondence (B02);
* `leanchecker` of modules outside the delta. The ordinary kernel checked them during the clean
  build, and the delta closure is covered by `nanoda`.

## 7. Evidence files (`evidence/H02/delta/`)
| file | content |
|---|---|
| `AUDIT.md` | this report |
| `INPUTS_sha256.txt`, `WORKDIR.txt` | input hashes (start = end), workspace |
| `Build_clean.out` | clean `lake build` log (4108 jobs, EXIT=0) |
| `AxiomAudit.lean` / `.out` | per-constant axioms of V04All/H04All, environment axioms, delta closure, statement closure, `#print axioms` |
| `UnsafeRecProbe.lean` / `.out` | `_unsafe_rec` are standard compiler artifacts, unreached by kernel values |
| `NativeProbe.lean` / `.out` | `native_decide` ⇒ `_native…ax` axiom; no `Lean.ofReduceBool` in v4.35 |
| `leanchecker.out` | lean4checker replay of V04All and H04All |
| `run_nanoda.sh`, `nanoda_config.json`, `nanoda.out`, `nanoda_export.err`, `export_census.py` | independent `nanoda` re-check of the delta closure and export census |
| `Semantics.lean` / `.out` | exact types; `profileAll_contract`; frozen-form identity; bundle data; relation to H04; non-degeneracy |
| `SpecCheck.lean` / `.out`, `spec_extract.py` / `.out` | SPEC v3.4 text vs Lean data (kernel); SPEC consistency and exact ledgers (Python) |
| `SoundnessAll.lean` / `.out` | RBR KS ⇒ soundness `≤ 2^-100` at all nine sizes; concrete false statement |
| `RuleGrid.lean` / `.out`, `rule_grid.py` / `.out`, `rule_crosscheck.out` | Lean rule vs SPEC generator on the full grid (570/570 identical) |
| `SHA256SUMS` | hashes of the files above |

## 8. Reproduction
```
D=/private/tmp/h02-delta; mkdir -p $D/anonymous_credentials/shared
cp -c -R /Users/zitek/Documents/GitHub/bizook $D/bizook
cp -c -R /Users/zitek/Documents/GitHub/anonymous_credentials/shared/credential-policy $D/anonymous_credentials/shared/
rm -rf $D/bizook/.lake/build $D/anonymous_credentials/shared/credential-policy/.lake/build
cd $D/bizook && lake build                                         # Build_clean.out
E=<repo>/evidence/H02/delta
for f in AxiomAudit UnsafeRecProbe NativeProbe Semantics SpecCheck SoundnessAll RuleGrid; do lake env lean $E/$f.lean; done
lake env leanchecker Bizook.Capstone.Work.V04All; lake env leanchecker Bizook.Capstone.Work.H04All
zsh $E/run_nanoda.sh $D/bizook $E; python3 -I $E/export_census.py $D/delta.export
python3 -I $E/spec_extract.py <repo> $E/SpecCheck.lean            # regenerates SpecCheck.lean
cp <repo>/evidence/G03/checks/g03_params.py $D/scripts/ && python3 -I -B $E/rule_grid.py $D/scripts
```
