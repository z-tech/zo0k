# H03: capstone boundary report for bizook

Task H03 ("Publish precise capstone boundary and remaining layers"), coordinator documentation, 2026-11-21.
Lake root `/Users/zitek/Documents/GitHub/bizook`, Lean `v4.35.0`. Every file this task wrote is under `evidence/H03/`;
no other file was edited. "bizook" names the protocol `B^sm[Σ]` of SPEC v3.4 (`evidence/G03/SPEC.md`, sha `35819ee0…`);
`bizook3` is only the name of the old Rust crate in `rust/bizook`.

**Binding inputs.** This report applies the corrections of these documents, which take precedence over any wording
in the worker CLOSURE files:
* `evidence/H02/CLOSURE.md` (`bc00ba56…`): canonical reconciliation of two H02 audits;
* `evidence/H02/AUDIT.md` (`35e51315…`) and `evidence/H02/r2/AUDIT.md` (`ec8776ab…`): both ACCEPT WITH CORRECTIONS
  for the five-size revision;
* `evidence/H02/delta/AUDIT.md` (`7eeed362…`): ACCEPT WITH CORRECTIONS for the nine-size extension. Its C1 replaces
  H02 correction 1; its C1–C13 are applied below.

Other inputs: B01 v1.2 (`a5314a35…`), B02 v1.0 (`d1ae8718…`), RUST_ADAPT v1.1 (`2339563d…`),
`evidence/H04All/CLOSURE.txt` (`60f86ad4…`), `evidence/V04All/CLOSURE.txt` (`8ff042a6…`), `evidence/H01/`,
`evidence/HANDOFF_TECH_LEAD.md` (`449527bc…`) and `Bizook/Scaffold/tasks.json` (`ab740b60…`).

---

## 1. The named theorems and their exact scope

All names are in Lean namespace `Bizook.Capstone`. The types below are paraphrases of the `#check` output in
`evidence/H03/Audit.out`, which this task produced (§5).

### 1.1 Generic theorem: every finite characteristic-two field, code-generic

**`H00.target`**, in `Bizook/Capstone/Work/H00.lean` (`c510f011…`).

*Binders.*
* any type `F` with `[Field F] [Fintype F] [DecidableEq F] [CharP F 2]`;
* any `p q : ℕ`;
* any `P : Bizook.Bsm2.Params F p q`. Its fields hold an abstract per-level code family `P.code`, an admissible shape
  `P.adm`, a terminal accounting with its proof `P.terminalOK`, and a knowledge budget;
* any sparse R1CS index `idx : SparseIndex F p q`;
* any level-0 column decoder `decCol`;
* any CA-count parameters `ca, ca2`.

*Statement.* It states the frozen `G06R2.H00.Target` (`TargetsRev2.lean` rev 7, `f892871d…`) at the integrated
producers:
* prover `P00.prover`;
* verifier `P01.verifier`;
* claim chain `R00.chain`;
* simulator data `M02.psi` and `M02.canon`.

*Premises.* `CodeHyps P.code P.shape ca ca2`, then `C07.DC P.code n0 K0 rad0 decCol`, then `V03.budgetHyp ca ca2 P`.

*Conclusions.*
* `capstoneFor (mkModel P idx prover verifier (declaredLedger ca ca2 q P.shape))`;
* `S06.Target …`: knowledge soundness with the named extractor;
* `privacyWithFor (mkModel …) (Chals × SimCoins) (M03.simOf verifier Psi canon)`.

*Related forms.*
* `H00.named` is the same statement for the named model `P05.bizookModelCA`.
* `H00.rs` and `H00.capstone_rs` specialize to Reed–Solomon bundles `P : RSParams F p q` over any finite char-2
  field. There `CodeHyps` and `DC` are discharged by `S06.codeHyps_rs` and `C07.c07_target`, and only `budgetHyp`
  remains.

**Scope wording** (H02 correction 4; delta C11). The theorem is *code-generic in the code family only*. The layout
(LAY-DP), the round schedule and the RS-style pad structure are fixed. `CA(w)` is **assumed** at every fold width; no
generic `CA(1) ⇒ CA(w)` lemma exists. Only the RS family (novel basis, affine domains) is instantiated.

### 1.2 GF(2^128) corollary, premise-free at nine sizes

These are the theorems to cite. All are in `Bizook/Capstone/Work/H04All.lean` (`ab3b0d5d…`). The profile data is in
`Bizook/Capstone/Work/V04All.lean` (`f0884f65…`).

| Lean name | form | content |
|---|---|---|
| `H04All.corollary_profileAll mode k h16 h24 idx` | paper form, **no hypothesis** | Three conclusions for the named model `P05.bizookModel128 (V04All.rsParamsAll mode k h16 h24) idx mode`: `capstoneFor`; `∃ hterm, knowledgeWithFor … Unit (EB (rsFam β) (C07.decColRS P) …) (nativeState …)`; `privacyWithFor … (P05.bizookSim …)`. |
| `H04All.profileAll mode k h16 h24 idx` | slot form, no hypothesis | The same three conclusions at `mkModel … (H04.slotProver …) (H04.slotVerifier …) (declaredLedger (caOf mode) n2 (2^k−64) shape)`. This is the frozen `G06R2.H04.Target` body; delta §3.2 proves that with the producers written inline. |
| `H04All.capstone_profileAll128` | no hypothesis | The capstone conjunct alone. |
| `H04All.corollary_profileAll_both k h16 h24 idx` | no hypothesis | **The capstone conjunct only** (delta C3), under both ledgers at the one bundle `rsParamsAll .columnUnion k`. |
| `V04All.v04profileAll mode` / `v04profileAll_both` | profile card | `V04profileAll mode {} (allProfile mode)`, with one table `allTable` for both modes. |
| `V04All.h04_premisesAll mode k h16 h24` | premises | Discharges H04's three frozen premises at every bundle. |

**Scope, exactly** (delta C1, C2, C10):
* field `Field128 = GaloisField 2 128` (Mathlib, `|F| = 2^128`);
* `p = 64` public inputs, `q = 2^k − 64` witnesses, so `N = p + q = 2^k`;
* every `k ∈ {16, 17, …, 24}`. The binders `h16 : 16 ≤ k` and `h24 : k ≤ 24` make this exact: no instance exists
  outside the range.

Each size has the following.
* **Shape.** `allTable k`, which is `smr16 … smr23`, and `smr24fb` (`λ_q = 103`) at 2^24.
* **Modes.** Both G-4 modes, factor 1 and column union, on one bundle; mode independence is
  `V04All.rsParamsAll_mode_indep`, by `rfl`.
* **Q4.** Reading (A): the 512-cell bound counts only the blinded terminal vector `u_a`.
* **Budget.** `2^-100`.
* **Indices.** Every sparse index. Every square R1CS over `Fin p ⊕ Fin q` is some `idx.denote` (H02 `AUDIT.md`
  B.3, `denote_surjective`). The relation is `Zook.R1CS.Sat`, with public input `x` bound and witnesses arbitrary
  field elements.

**Forbidden wording.** Never write "every `N ≤ 2^24`" or "every circuit of size `≤ 2^24`".

**Coverage outside the nine sizes.** Non-powers of two, `p ≠ 64`, `N < 2^16` and `N > 2^24` are covered only by the
conditional forms of §1.3, with `budgetHyp` as a premise, and nothing numeric is claimed for them. "No shape below
2^16" means `V04All.noShapeBelow`: the v3.4 rule's generator returns "no shape" at every `λ_q ∈ [101,129]` for
`N = 2^k`, `6 ≤ k ≤ 15`. Write "`6 ≤ k ≤ 15`", not "`5 ≤ k ≤ 15`".

**What the field and basis are** (delta C9; r2 D.4). `rsParamsAll` uses `Profiles.gf128Field`. Its basis `β` comes
from `Module.finBasisOfFinrankEq`: an unspecified 𝔽₂-basis of Mathlib's splitting-field construction. No explicit
modulus and no explicit basis is exhibited. The word "normalised" in the `rsParamsAll` docstring and in the H04All
CLOSURE does not mean an explicit basis.

### 1.3 GF(2^128) corollary, conditional form (any size)

In `Bizook/Capstone/Work/H04.lean` (`f1d6a086…`):
* **`H04.target mode`**: the frozen `H04.Target` at the slot families `P00`/`P01`/`C07.decColRS`/`R00.chain`/`M02`.
* **`H04.corollary_bizookModel128 mode P idx`**: for any `P : RSParams Field128 p q`, under three premises:
  * `p + q ≤ 2^24`;
  * `P.knowledgeBudget = 1/2^100`;
  * `V03.budgetHyp`.

  The first two are **unused by the proof** (r2 D.3). Do not present them as admissible ranges.

**Archived five-size forms.** `H04.profile` and `H04.corollary_profile` take `k ∈ RS.smrExps = {16,19,20,23,24}`.
They are valid, but `H04.profile .factor1 24` is about the archived v3.3.1 shape `smr24` (`λ_q = 102`), which fails
the column-union ledger. Do not combine its numbers (9,654 reads, `N_S = 403`, `K2 = 167`) with v3.4 tables (delta
C2). Cite H04All for all nine sizes.

---

## 2. What the theorems guarantee, and under which premises

### 2.1 Conclusions

These are stated in the **unchanged** contract `Review/IOPContract.lean` (`1d8c608a…`), whose definitions follow
Chiesa–Yogev. The delta auditor proved the restatement `H02DeltaSem.profileAll_contract` from `H04All.profileAll`
by projections and `rfl` only, for every mode, every `16 ≤ k ≤ 24` and every `idx` (`evidence/H02/delta/Semantics.lean`;
I re-ran it, §5).

Notation: `π := mkIOP (P00.prover (rsFam β) idx.denote) (P01.verifier (rsFam β) idx.denote)` and
`κ := declaredLedger (caOf mode) n2 (2^k−64) shape`.

| # | guarantee | Lean form | notes |
|---|---|---|---|
| 0 | rounds | `π.rounds = roundsOf 64 (2^k−64) shape` | 31 … 49 rounds (§2.3) |
| 1 | **perfect completeness** | `π.Complete Sat` (Def. 23.1.1) | acceptance probability exactly 1 |
| 2 | **round-by-round knowledge soundness** | `π.KnowledgeSound Sat κ` (Def. 31.1.6) | contract unchanged; `κ` is the declared per-round ledger, the same in the model's `bounds` by `rfl` |
| 3 | **perfect HVZK** | `π.ZeroKnowledge Sat (fun _ => 0)` | `ζ = 0` |
| 4 | **query bounds** | `π.QueryComplexity (queries 64 (2^k−64) shape)` | per-proof-string distinct reads; every symbol is one field element |
| 5 | **error budget** | `∀ x, (∀ j, 0 ≤ κ_{j+1} x) ∧ Σ_j κ_{j+1} x ≤ 1/2^100` | `Σκ = V03.closedForm`; per-size brackets are proved in `V04All.ledger_bracketsAll` |
| 6 | **named extractor** | `∃ S, KnowledgeSoundWith π Sat κ Unit (fun x pf _ => DB (rsFam β) (C07.decColRS P) x (pf ⟨0,_⟩)) S` | see below |
| 7 | **named simulator** | `∀ x w, Sat x w → ∀ test, Pr[test(π.view x w c ρ)] = Pr[test(simOf … x (ρ,y)))]` | see below |

**The extractor `E_B`** (row 6).
* It is straight-line: `E_B = firstMessageExtractor π D_B`.
* It reads only `Π₁`, uses coins `Unit`, and uses no challenge, no relation and not `x`.
* `D_B` performs, in order:
  * column-wise Berlekamp–Welch decoding by `C07.decColRS`: ArkLib `linsolve`, a degree check, and triangular
    novel-basis coefficients;
  * a common-agreement check;
  * projection to the first `q` message cells;
  * default `0` on failure.

**The simulator** (row 7).
* `M03.simOf verifier Ψ canon` is the same function as `P05.bizookSim` (`rfl`).
* It is a function of `x` and its own coins `Chals × SimCoins`; `Ψ = M02.psi` has no witness argument.
* Its law equals the honest view law **exactly**, jointly over the whole view.

**Budgets** (`profileAll_budgets`): privacy error = privacy budget = 0, and knowledge budget = `2^-100 < 1`.

**Ledger rows** (H02 `AUDIT.md` B.3):
* `ℓ/|F|, 1/|F|, 3/|F|, 2/|F|, 2/|F|`;
* fold `(ca+2)/|F|`;
* switch `(1−δ)^t + 1/|F|`;
* blinder `(ca_last+ca2+1)/|F|`;
* terminal `max((1−δ)^t, (1−δ₂)^{t₂})`.

The rows are statement-independent. In the column-union mode `ca` is `w·n`; in factor-1 mode it is `n`.

**Non-vacuity, proved in audit files and not project modules.** `evidence/H02/delta/SoundnessAll.lean`, re-run
in §5:
* `rbr_soundness`: contract RBR knowledge soundness implies that any fixed proof sequence of a witness-free statement
  is accepted with probability `≤ Σκ`.
* `profileAll_soundness`: at all nine sizes and both modes, the named verifier accepts any fixed proof of a false
  statement with probability `≤ 2^-100`.
* `concrete_soundness`, `unsat_one`, `sat_zero`: a concrete false statement exists at every size.

### 2.2 Premises and where each is discharged

| theorem | premise | discharged by |
|---|---|---|
| `H00.target` (generic) | `CodeHyps P.code P.shape ca ca2`: INJ, U (`2·rad < dist`), PAD at every level and `W2`; CA at fold widths `2^{μ−j}` and at width 1 | code supplier. RS: `S06.codeHyps_rs`, from C01 (INJ), C02 (U), C03 (CA via ArkLib `rs_mcaError_le_of_le_relUDR` and `mcaError_interleaved_eq`), C08 (PAD), F04 (normalizers) |
| | `C07.DC … decCol`: decoder completeness at `rad0` | RS: `C07.c07_target` |
| | `V03.budgetHyp ca ca2 P`: `closedForm ≤ budget < 1` | numeric. V04All at the nine sizes; V04 at the five archived sizes |
| | `P.adm`, `P.terminalOK` | fields of `P`, decided per shape. Not hypotheses |
| `H00.rs`, `H00.capstone_rs` | `budgetHyp` only | as above |
| `H04.target`, `H04.corollary_bizookModel128` | `p+q ≤ 2^24` (unused), budget `= 2^-100` (unused), `budgetHyp` | `V04All.h04_premisesAll` at the nine sizes |
| `H04All.*` | **none** | — |

No premise states completeness, soundness, ZK, a state function, a simulator or an extractor property (r2 C.1). The
generic theorem holds for **every** decoder satisfying `C07.DC`, so the truth of the KS statement does not depend on
the decoder chosen.

**Q4 independence.** The security conclusions do not depend on Q4: `q4_irrelevant` (r2, `rfl`) shows the model is the
same object for every `TerminalAcct`. Q4 decides only whether a `Params` value with a given shape exists. So any
sentence "terminal ≤ 512 cells" must name reading (A):
* reading (B) passes at all nine sizes;
* reading (C) (`u_a + u2 ≤ 512`) **fails** at 2^16, 2^17, 2^20, 2^21 and 2^24 (`V04All.readingC_allTable`,
  `not_v04profileAll_readingC`).

### 2.3 Per-size values

All values below are **Lean** facts:
* `V04All.cost_tableAll` (`S`, rounds, reads, oracle cells, proof cells = oracle + explicit, `N_S`, `K2`);
* `mus_allTable` (`μ_s`);
* `lamAll_table` (`λ_q`);
* `ledger_bracketsAll` (`10^-6` brackets of `Σκ·2^100`, exact ℚ).

The delta auditor independently confirmed them against the SPEC v3.4 §13.1 text (`SpecCheck.lean`,
`spec_extract.out`). The values below are copied from `evidence/H02/delta/spec_extract.out`. "Reads" is the total
field-cell read bound.

| `N` | shape | `λ_q` | `μ_s` | rounds | reads ≤ | oracle cells | explicit cells | `N_S` (`u_a`) | `Σκ·2^100` factor 1 | `Σκ·2^100` column union | thinnest margin (bits) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 2^16 | smr16 | 101 | 4,4 | 31 | 5,637 | 299,008 | 622 | 403 | 0.742442 | 0.743197 | 0.428 |
| 2^17 | smr17 | 102 | 4,4,1 | 34 | 5,911 | 598,016 | 703 | 472 | 0.617424 | 0.618934 | 0.692 |
| 2^18 | smr18 | 102 | 4,4,3 | 37 | 6,375 | 1,200,128 | 522 | 273 | 0.508931 | 0.511983 | 0.966 |
| 2^19 | smr19 | 102 | 4,4,4 | 39 | 7,312 | 2,396,160 | 522 | 262 | 0.588206 | 0.594333 | 0.751 |
| 2^20 | smr20 | 102 | 4,4,4 | 40 | 7,678 | 4,755,456 | 666 | 403 | 0.639556 | 0.651724 | 0.618 |
| 2^21 | smr21 | 102 | 4,4,4,1 | 43 | 7,932 | 9,510,912 | 746 | 472 | 0.775476 | 0.799814 | 0.322 |
| 2^22 | smr22 | 102 | 4,4,4,3 | 46 | 8,353 | 19,025,920 | 536 | 272 | 0.736239 | 0.784945 | 0.349 |
| 2^23 | smr23 | 102 | 4,4,4,4 | 48 | 9,288 | 38,047,744 | 534 | 262 | 0.862100 | 0.959535 | **0.060** |
| 2^24 | smr24fb | 103 | 4,4,4,4 | 49 | 9,757 | 76,058,624 | 681 | 405 | 0.502036 | 0.696822 | 0.521 |

**Margins** (delta C12). Quote margins only per size as proved. The thinnest is 0.060 bit (2^23, column union); 2^23
under factor 1 has 0.214 bit. Nothing beyond the per-size values may be claimed.

**The profile rule.** The kernel proves:
* `V04All.rule_eq_allTable`: the Lean rule `allRule` outputs these nine shapes;
* `noShapeBelow`: it outputs nothing below 2^16.

That `allRule` **is** the SPEC generator `g03_params.sm_profile(rule="dpmu")` is established by code reading and by
byte-identical execution on 570 output lines (`rule_crosscheck.out`), **not** by a Lean theorem (delta C7).

---

## 3. Evidence levels

Each claim carries exactly one of these labels. Keep them in separate columns or tables; never merge two levels into
one figure.

| level | what | evidence | status |
|---|---|---|---|
| **L1: Lean, generic security** | `H00.target`/`H00.named`: completeness, RBR KS with the named `E_B`, perfect HVZK with the named simulator, query bounds and `BoundsValid`, for every finite char-2 field and every code family satisfying `CodeHyps` + `DC` + `budgetHyp`. `H00.rs`: RS over any finite char-2 field, `budgetHyp` only. | `evidence/H00/CLOSURE.txt`; H02 `AUDIT.md` (clean build 4106 jobs; 596 constants standard axioms; leanchecker); H02 `r2/AUDIT.md` (nanoda re-typecheck of 43,758 declarations) | **PROVED**, audited twice |
| **L2: Lean, concrete GF(2^128) instance** | `H04All.*` at `p = 64`, `N = 2^16 … 2^24`, both modes, Q4 (A), `2^-100`, no premise; `V04All` card, rule-to-table, `noShapeBelow`, per-size costs and ledger brackets (§2.3); `H04.target` conditional at other sizes | `evidence/H04All`, `evidence/V04All`; H02 `delta/AUDIT.md` (clean build 4108 jobs; 314 constants standard axioms; leanchecker; nanoda 43,997 declarations; semantic restatement; SPEC agreement) | **PROVED**, audited (delta). Scope per §1.2 |
| L2a: rule ↔ SPEC generator | `allRule` = `g03_params` rule | byte-identical run, 570/570 lines, plus code reading (delta §3.7) | **COMPUTATIONAL + reading**, not a Lean theorem |
| **L3: paper-proved complexity** | B01 v1.2: prover `P(N)` 3.37M … 1.18G field multiplications (51.4N … 70.4N, plus `2·nnz`); verifier `V_in = Θ(N + nnz)` (no sublinear verification) plus `V_pf ≤ 340,000`; extractor `E_B` BW cubic `≈ N³/4` (2^46 … 2^70, concretely infeasible at large `N`), Gao `≈ 5N²` (2^34.2 … 2^50.2, paper algorithm, **not** the Lean instance); simulator `Θ(N + nnz)` | `evidence/B01/B01.md` v1.2 (`a5314a35…`), `costs_check.py`/`.out` (SHA256SUMS verified, §5). v1.1 was independently reviewed (`evidence/B01_review`); the v1.2 nine-size extension changes data only and has no separate review | **PAPER PROOF**. Not machine-checked; no runtime |
| **L4: optional Lean cost proofs** | E01–E04: machine-checked operation counts and agreement of efficient algorithms with the Lean functions | `tasks.json`: E01, E02, E03, E04 all `open` (track `optional-formal-cost`, delivery root E04) | **NOT DONE**. Does not block H03 or the eprint |
| **L5: benchmark correspondence** | `rust/bizook` (crate `bizook3`) against the theorem | `evidence/B02/B02.md` v1.0: verdict **WITHHOLD**. No existing Rust number may be reported with the theorem. The crate proves a different relation (not R1CS) with a different protocol and security convention: 3 MATCH, 23 MISMATCH-IMPL, 6 MISMATCH-OTHER, 4 N/A | **WITHHELD**. Cited, not re-derived |
| L5a: adapted implementation and comparisons | new crate per RUST_ADAPT (IC-1 … IC-14); benchmarks against upstream Flock (non-ZK) and our own Zook implementation (ZK, odd characteristic) | `evidence/RUST_ADAPT/PLAN.md` v1.1: plan only, about 120 engineer-days, no code; HANDOFF §29–§31 user decisions (relayed) | **PENDING**. Nothing measured |
| L6: paper design claims | "1+o(1)" ZK overhead versus Zook, E00 ratios and thresholds as criteria, SPEC §12 efficiency formulas | SPEC v3.4, E00 v2 | **PAPER only** |

---

## 4. Explicitly NOT proved

Nothing below follows from any theorem in §1. The sources are H02 `AUDIT.md` C.3, r2 C.3, delta C8/C11, B01 §14 and
B02 §11.

1. **No efficient or executable extractor or simulator.**
   * `E_B`, its BW column decoder `C07.decColRS` (ArkLib `linsolve` = `Classical.choose`, Mathlib `Polynomial`),
     `M03.simOf`/`P05.bizookSim`, `P00.prover` and `P01.verifier` are **noncomputable** Lean definitions over
     `GaloisField 2 128`, with a choice-selected basis and classical `DecidableEq`.
   * They are explicit as *algorithms*, but not executable.
   * The decoder's *value* is choice-independent (C07 `bwDecCol_eq_some_iff`/`_none_iff`).
   * The contract cannot express running time: it says the extractor and simulator are "arbitrary functions"
     (`Review/IOPContract.lean` header). No Lean bound on any running time exists.
   * D-4 (a computable decoder adapter) is open, "later, non-blocking" (HANDOFF §29.3).
   * Use the wording "named straight-line extractor `E_B`: an explicit algorithm; the Lean definition is
     noncomputable". Never write "executable" or "computable extractor".
2. **Zero-knowledge beyond honest-verifier, single-session.** None of the following is proved:
   * malicious-verifier ZK;
   * repeated-session or multi-session ZK;
   * Fiat–Shamir ZK;
   * ZK of any compiled argument.
3. **No compiled security.** The capstone is an ideal-IOP statement. None of the following is proved:
   * Merkle commitments, Fiat–Shamir, or the QROM, and no compiler theorem or its loss;
   * compiled proof bytes;
   * leaf hiding: salted leaves at **every** level's oracle are required and not proved (B02 §7.3; RUST_ADAPT
     §4.11).
4. **No Rust refinement or conformance.**
   * `Review/Conformance.lean` contains definitions only.
   * B02 is a correspondence audit with verdict WITHHOLD.
   * The 23/23 `cargo test` results are self-consistency tests of a different protocol.
   * No explicit GF(2^128) basis or modulus is exhibited, which any Rust correspondence would need (B02 D33).
   * Rust's per-level offset `x^64` is not an `rsFam β` instance (B02 D32).
5. **No sizes outside the exhibited ones.** The premise-free result covers `p = 64`, `N = 2^k`, `16 ≤ k ≤ 24` only.
   * Other `(p, N)` are conditional on `budgetHyp` with a hand-supplied admissible shape (H02 B.7 and r2 B.6 exhibit
     a premise-free `p = q = 1` scratch instance; it is an audit construction, not a project claim).
   * `RS.V04general` (all `N ≤ 2^24`) is **false** for the SM-R rule (`V04.not_v04general`).
   * At non-published `N` the level-0 overflow `C_0` can be `Θ(N)` (B01 R2).
   * E00's interval form "for every `N ≤ N_max`" is **not** met.
6. **The generic theorem is not layout-generic.** It is code-generic only in the code family: LAY-DP, the schedule
   and the RS-style pads are fixed, `CA(w)` is assumed, and only RS is instantiated.
7. **No wall-clock numbers.** No time, byte count, or measured prover or verifier figure is claimed. This includes
   every number in `rust/bizook`, `rust/README.md` and the credential integration (B02 §11 "may not say" list).
8. **No operation counts in Lean.** E01–E04 are not done, and sublinear verification is not claimed (the verifier is
   `Θ(N + nnz)`).
9. **Other items not proved.**
   * batching speedups;
   * ML-DSA or EID circuit correctness;
   * the paper's comparisons with Flock and Zook;
   * the "1+o(1)" overhead statement (paper-level).
10. **Upstreaming is not done.** Generic files are duplicated locally until merged into z-lean (H01
    `open_duplicates`). This is not a soundness issue: the headline closure uses exactly one z-lean constant,
    `LinearCodes.seedProb`.

**Historical milestones.** None of the following is the capstone, and none may be presented as evidence for it:
* the old Boolean `ContractTargets.lean`;
* `rust/bizook`/`bizook3`;
* the credential benchmark (a GKR frontend plus two backends);
* Zlock.

---

## 5. Reproduction (run by this task, 2026-11-21, in the working tree)

Every command below was run from the Lake root. The outputs are in `evidence/H03/`.

| # | command | result | file |
|---|---|---|---|
| 1 | `grep -v '^#' evidence/H02/delta/INPUTS_sha256.txt \| grep -E '^[0-9a-f]{64}  ' > <scratch>/inputs.txt; shasum -a 256 -c <scratch>/inputs.txt` | 168 entries. All 155 Lean/build inputs (152 modules, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`), SPEC v3.4, `g03_params.py` and the V04All/H04All CLOSUREs are **OK**, i.e. unchanged since the delta audit. One mismatch: `evidence/H02/CLOSURE.md`, which the coordinator appended the delta section to after the auditor hashed it (17:26 vs 17:22) | (stdout) |
| 2 | `lake build --no-build` | `All targets up-to-date (4108 jobs).` 0 `error:`, 0 `declaration uses 'sorry'` | `BuildNoBuild.out` |
| 3 | `lake build Bizook.Capstone.Work.H00 Bizook.Capstone.Work.H04 Bizook.Capstone.Work.V04All Bizook.Capstone.Work.H04All` | `Build completed successfully (4026 jobs).` EXIT=0 | `Build.out` |
| 4 | `lake env lean evidence/H03/Audit.lean` | EXIT=0. `#check` of all §1 names; `#print G06R2.H00.Target`. **27 `#print axioms`**: 24 give `[propext, Classical.choice, Quot.sound]`, `V04All.noShapeBelow` gives `[propext, Quot.sound]`, and `cost_tableAll`/`readingC_allTable` give `[propext]`. No other axiom, no `sorryAx` | `Audit.lean`, `Audit.out` |
| 5 | `lake env lean evidence/H02/delta/Semantics.lean`; `lake env lean evidence/H02/delta/SoundnessAll.lean` | EXIT=0 each. Output byte-identical to the delta auditor's `.out` files, except the auditor's appended `EXIT=0 secs=5` line (`profileAll_contract`, `profileAll_soundness`, `concrete_soundness`: standard axioms) | `rerun_delta_Semantics.out`, `rerun_delta_SoundnessAll.out` |
| 6 | `shasum -a 256 -c` on `evidence/{H02/delta,H04All,V04All}/SHA256SUMS` (from the root) and `evidence/{H02/r2,B01,B02,RUST_ADAPT}/SHA256SUMS` (from each directory) | all OK | (stdout) |

**Key hashes** (sha256 prefixes, current, equal to the delta audit):

| file | sha256 |
|---|---|
| `Review/IOPContract.lean` | `1d8c608a…` |
| `Bizook/Capstone/TargetsRev2.lean` (rev 7) | `f892871d…` |
| `Bizook/Capstone/TargetsProfiles.lean` | `42cdc1a4…` |
| `Bizook/Capstone/InterfacesRev2.lean` | `507838dd…` |
| `Work/H00.lean` | `c510f011…` |
| `Work/H04.lean` | `f1d6a086…` |
| `Work/V04.lean` | `a16cabda…` |
| `Work/V04All.lean` | `f0884f65…` |
| `Work/H04All.lean` | `ab3b0d5d…` |
| `Work/P05.lean` | `34d1c92d…` |
| `Work/C07.lean` | `5fc1ead8…` |
| `Bizook.lean` | `ff9e9f90…` |
| `lake-manifest.json` | `d362b238…` |
| `lakefile.toml` | `6e44087b…` |
| `lean-toolchain` (`v4.35.0`) | `ca5f1f60…` |

Dependency pins (H02 §0): z-lean `d6202f1f`, ArkLib `51a35e41`, CompPoly `a1ac8925`, mathlib `56a00585`.

**Not re-run by this task.** These are cited from H02 delta and are the authoritative kernel evidence:
* the clean-clone build from source (`Build_clean.out`);
* the per-constant census of all 314 delta constants and the environment axiom inventory (12 `Init` axioms, no
  `*._native.native_decide.ax_*`);
* `leanchecker`;
* `nanoda` (43,997 declarations).

My runs used the existing `.lake` build of the working tree, not a clean clone. Commands for a clean re-run are in
`evidence/H02/delta/AUDIT.md` §8.

---

## 6. Stale status maps (listed, not edited)

This task did not edit any of these files. Each needs an owner's update to agree with §1–§4.

| file | stale content | correct state |
|---|---|---|
| `Bizook/Scaffold/tasks.json` | H03 `status: open`. H02 `result.verified` says "nine-size extension needs delta H02 before H03 cites it". B01 `result.evidence` names v1.1 (`335d4a93…`), `integrated_scope` says "EXHIBITED sizes 2^16/19/20/23/24 only", and `open` lists "ledger proof (V02–V04, S06, H04)". B02 `paper_may_say` names the H04 theorem at five sizes | delta H02 accepted (already recorded under V04/H04 `nine_size_extension`); B01 is v1.2 `a5314a35…` at nine sizes; ledger proved (V04All); cite H04All |
| `Bizook/Scaffold/TASKS.txt` | generated 14:45, older than `tasks.json` (17:26) | regenerate with `python3 Bizook/Scaffold/check_scaffold.py` after the ledger update |
| `Bizook/Scaffold/README.txt` l.44 | "These do NOT construct a secure protocol. No Bizook.model exists here yet." | the named model `P05.bizookModel128` and the capstone `H04All.corollary_profileAll` exist |
| `Bizook.lean` module docstring (l.85–87) | "No full IOPContract.IOP or Fulfils instance has been constructed yet." | stale (delta C14). Not frozen; changes no statement |
| `README.md`, `README.txt`, `STATUS.txt`, `HANDOFF.txt` (root) | "Neither complete protocol has yet been constructed as an IOPContract.IOP or proved to satisfy … Fulfils"; STATUS: "named full IOP/capstone still requires its explicit Query program, state function, extractor and simulator" | bizook: done at the §1 scope (Zook's status is not assessed here) |
| `Bizook/Model/OBLIGATIONS.md` l.5 | "The full named `Bizook.model` capstone is still open." | closed at the §1 scope |
| `evidence/G03/SPEC.md` v3.4 | §0 "New sizes … pending V04's extension" (l.188, 192); §0.1 §13 row "four sizes await V04's extension" (l.243); §2.2 and §13.4 (l.1151) the same; "`5 ≤ k ≤ 15`" / "`k ∈ {5,…,15}`" (l.195, 352); §19.1 O2 wording (B02 spec follow-up) | sizes kernel-checked (V04All, H04All; delta C13); write "`6 ≤ k ≤ 15`" |
| `evidence/V04All/CLOSURE.txt` | "All 97 V04All declarations"; "no `Lean.ofReduceBool`"; "every value checked in the kernel" against the SPEC | delta C4, C5, C6 |
| `evidence/H04All/CLOSURE.txt` | "explicit Berlekamp–Welch column decoder" without the D-4 caveat; `corollary_profileAll_both` called "the named-model corollary" in both modes; "DOES NOT COVER" list incomplete; "no `Lean.ofReduceBool`"; "normalised GF(2^128) basis" | delta C3, C5, C8, C9, C11 |
| `evidence/B01/B01.md` v1.2 §0 item 7, §14 | "the delta H02 audit is still pending" | delta H02 ACCEPT WITH CORRECTIONS |
| `evidence/B02/B02.md` v1.0 §0, §11 | built on the five sizes; recommends citing `H04.corollary_profile`; IC path "at the five `(p, q)` shapes" | nine sizes via H04All. The WITHHOLD verdict itself is unaffected |
| `evidence/RUST_ADAPT/PLAN.md` v1.1 §0 item 2 (and §2.2/§5) | "The other four sizes … are [COMP] only until V04 is extended. The frozen list `RS.smrExps` also has to grow" | covered by H04All without changing `RS.smrExps` |
| `evidence/HANDOFF_TECH_LEAD.md` §29 | duplicated §29 header; §29.4 cost flag "same method does not extend" | resolved by the amended rule (a) in SPEC v3.4 and V04All/H04All; H02 now passed (precondition of item 7, the z-lean push, which still needs the user's confirmation) |
| `evidence/H02/CLOSURE.md` item 1 | "Nine-size extension NOT covered" | superseded by its own delta section and delta C1 |
| `evidence/G06/SHA256SUMS` | `TargetsProfiles.lean` carries three historical lines (`cb1bd2cf…`, `a1fe95bb…`, `42cdc1a4…`) | current is `42cdc1a4…` (H02 correction 5 applied); optionally mark the older lines historical |
| user auto-memory `bizook-lean-proof-status.md` (outside the repo) | "6 capstones blocked on Bizook.model" | capstone proved at the §1 scope |

Open hygiene items, not status maps (H02 correction 5, delta C14): pin or vendor the `credential_policy` path
dependency (outside the capstone closure), and optionally drop the duplicated `[CharP F 2]` binders in
`TargetsRev2`, which would need a new frozen revision.

---

## 7. Files in `evidence/H03/`

| file | content |
|---|---|
| `BOUNDARY.md` | this report |
| `Audit.lean`, `Audit.out` | `#check`/`#print`/`#print axioms` of every theorem cited (§5 item 4) |
| `BuildNoBuild.out` | `lake build --no-build` (up-to-date check, 4108 jobs) |
| `Build.out` | `lake build` of H00, H04, V04All, H04All (4026 jobs) |
| `rerun_delta_Semantics.out`, `rerun_delta_SoundnessAll.out` | re-runs of the delta auditor's semantic and soundness files |
| `SHA256SUMS` | hashes of the above |
