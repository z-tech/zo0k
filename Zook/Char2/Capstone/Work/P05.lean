import Zook.Char2.Capstone.Work.P04
import Zook.Char2.Capstone.Work.M03
import Zook.Char2.Capstone.Work.V02a

/-!
# P05 — the named data-only Zook.Char2 model `B^sm[Σ]`

Task P05 ("Construct named data-only Zook.Char2 model"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` (rev 6; namespace `G06R2`):

* frozen assembly `G06R2.mkIOP prover verifier` (`rounds := roundsOf p q sh`) and
  `G06R2.mkModel P idx prover verifier κ` (data only: `len`, `Rand`, `Coins` of the interface,
  `bounds := {κ, privacyBudget = 0, Interfaces.queries}`, `budgets := {P.knowledgeBudget, 0}`);
* frozen target `G06R2.P05.Target P idx prover verifier κ model := model = mkModel P idx prover verifier κ`.

**The named object.** `bizookModel P idx mode` is the frozen `mkModel` at the integrated slots
* prover   `P00.prover P.code idx.denote`        (P00, honest prover `P^sm`),
* verifier `P01.verifier P.code idx.denote`      (P01, total Query verifier `V^sm`),
* ledger   `V02a.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape` (V02a, the declared
  SPEC v3.3 §8.3 profile column; G-4 = `mode`, `ca2 = n2`, exactly H04's `κ`).
`bizookModelCA P idx ca ca2` is the same object for an arbitrary CA-count parameter (the form
H00/V03 quantify over); `bizookModel P idx mode = bizookModelCA P idx (caOf mode) n2` by `rfl`.

**Data only.** `bizookModel` is a `def` whose body is literally `mkModel …`; it has no `Prop`
field beyond those of the frozen record, and no security conclusion is assumed or stated here.
Facts proved below are STRUCTURAL (all `rfl`, except the two re-exported proved results that are
not security conclusions: P00's coin count and P01's query bound V01, and the P04 conformance
re-export):
* `target` / `bizookModel_eq` : the frozen `P05.Target` (model equation) by `rfl`;
* the protocol IS `mkIOP prover verifier`, `rounds = roundsOf p q P.shape`, coins/challenges are
  the interface types, `coinsFinite` IS P00's instance, coins nonempty, `|Coins| = |F|^coinDim`;
* bounds: `knowledgeError = declaredLedger`, `privacyError = 0`, `queries = Interfaces.queries`
  (= V02a's `declaredBounds`); budgets `P.knowledgeBudget` and `0`;
* dependence: the protocol depends on `(P, idx)` only (not on `mode`); the ledger and budgets do
  not depend on `idx`; the ledger rows do not depend on the statement;
* slot ties: `S01/V01/V03/S06/M08/H00.Target` at the named slots unfold (`Iff.rfl`) to statements
  about the ONE object `bizookModel(CA)`, with the named simulator `M03.sim` (= `simOf verifier
  (M02.psi) M02.canon`) and the named claim chain `R00.chain`.

No `sorry`, no `axiom`, no `native_decide`. No hypothesis is introduced.
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2

namespace Zook.Char2.Capstone.P05

section Model
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-! ## 1. The named slots and the named model -/

/-- **named prover slot** (P00): the honest prover `P^sm` at the model's code and index -/
abbrev bizookProver (P : Params F p q) (idx : SparseIndex F p q) : ProverFn F p q P.shape :=
  Zook.Char2.Capstone.P00.prover P.code idx.denote

/-- **named verifier slot** (P01): the total Query verifier `V^sm` at the model's code and index -/
abbrev bizookVerifier (P : Params F p q) (idx : SparseIndex F p q) : QueryFn F p q P.shape :=
  Zook.Char2.Capstone.P01.verifier P.code idx.denote

/-- **named ledger** (V02a) for CA counts `ca, ca2` -/
abbrev bizookLedgerCA (P : Params F p q) (ca : CACounts) (ca2 : ℕ) : Ledger F p :=
  Bsm2.V02a.declaredLedger ca ca2 q P.shape

/-- **named ledger** (V02a) at G-4 mode `mode` and `ca2 = n2` (H04's `κ`) -/
abbrev bizookLedger (P : Params F p q) (mode : G4Mode) : Ledger F p :=
  bizookLedgerCA P (caOf mode) P.shape.aux.n2

/-- the assembled IOP `B^sm[Σ]` (frozen `mkIOP` at the named slots) -/
abbrev bizookIOP (P : Params F p q) (idx : SparseIndex F p q) : IOPType F p q P.shape :=
  mkIOP (bizookProver P idx) (bizookVerifier P idx)

/-- **THE named model** for an arbitrary CA-count parameter (H00/V03 form). Data only: literally
the frozen `mkModel` at the P00 prover, P01 verifier and V02a declared ledger. -/
def bizookModelCA (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    Zook.Char2.Capstone.Generic.Candidate F idx.denote :=
  mkModel P idx (bizookProver P idx) (bizookVerifier P idx) (bizookLedgerCA P ca ca2)

/-- **THE named model** `B^sm[Σ]` at parameters `P`, sparse index `idx` and G-4 mode `mode`
(ledger `declaredLedger (caOf mode) n2 q P.shape`, exactly H04's). Data only. -/
def bizookModel (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    Zook.Char2.Capstone.Generic.Candidate F idx.denote :=
  bizookModelCA P idx (caOf mode) P.shape.aux.n2

/-! ## 2. Model equations (the frozen P05 target, by `rfl`) -/

/-- **P05 (frozen `G06R2.P05.Target`)** for the named model at the integrated slots -/
theorem target (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    G06R2.P05.Target P idx (Zook.Char2.Capstone.P00.prover P.code idx.denote)
      (Zook.Char2.Capstone.P01.verifier P.code idx.denote)
      (Bsm2.V02a.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape) (bizookModel P idx mode) :=
  rfl

/-- **P05** for an arbitrary CA-count parameter -/
theorem targetCA (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    G06R2.P05.Target P idx (Zook.Char2.Capstone.P00.prover P.code idx.denote)
      (Zook.Char2.Capstone.P01.verifier P.code idx.denote)
      (Bsm2.V02a.declaredLedger ca ca2 q P.shape) (bizookModelCA P idx ca ca2) :=
  rfl

/-- the model equation, against the FROZEN `G06R2.declaredLedger` (= V02a's, `rfl`) -/
theorem bizookModel_eq (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    bizookModel P idx mode =
      mkModel P idx (Zook.Char2.Capstone.P00.prover P.code idx.denote)
        (Zook.Char2.Capstone.P01.verifier P.code idx.denote)
        (G06R2.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape) :=
  rfl

theorem bizookModelCA_eq (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    bizookModelCA P idx ca ca2 =
      mkModel P idx (Zook.Char2.Capstone.P00.prover P.code idx.denote)
        (Zook.Char2.Capstone.P01.verifier P.code idx.denote) (G06R2.declaredLedger ca ca2 q P.shape) :=
  rfl

/-- the mode form is the CA form at `(caOf mode, n2)` -/
theorem bizookModel_eq_CA (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    bizookModel P idx mode = bizookModelCA P idx (caOf mode) P.shape.aux.n2 := rfl

/-! ## 3. Protocol, coins and challenges -/

section Fields
variable (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ)

/-- the model's protocol IS `mkIOP prover verifier` at the named slots -/
theorem protocol_eq :
    (bizookModelCA P idx ca ca2).protocol =
      mkIOP (Zook.Char2.Capstone.P00.prover P.code idx.denote)
        (Zook.Char2.Capstone.P01.verifier P.code idx.denote) := rfl

theorem rounds_eq : (bizookModelCA P idx ca ca2).protocol.rounds = roundsOf p q P.shape := rfl

theorem rounds_pos : 0 < (bizookModelCA P idx ca ca2).protocol.rounds := roundsOf_pos p q P.shape

theorem prover_eq :
    (bizookModelCA P idx ca ca2).protocol.prover = Zook.Char2.Capstone.P00.prover P.code idx.denote := rfl

theorem verifier_eq :
    (bizookModelCA P idx ca ca2).protocol.verifier = Zook.Char2.Capstone.P01.verifier P.code idx.denote :=
  rfl

theorem len_eq : (bizookModelCA P idx ca ca2).len = len p q P.shape := rfl

theorem Rand_eq : (bizookModelCA P idx ca ca2).Rand = Rand F p q P.shape := rfl

theorem Coins_eq : (bizookModelCA P idx ca ca2).Coins = Coins F p q P.shape := rfl

/-- `coinsFinite` IS P00's coin instance (the frozen interface `Coins`, unchanged) -/
theorem coinsFinite_eq :
    (bizookModelCA P idx ca ca2).coinsFinite = Zook.Char2.Capstone.P00.coinsFinite F p q P.shape := rfl

/-- the coin space is nonempty (P00) -/
theorem coinsNonempty : Nonempty (bizookModelCA P idx ca ca2).Coins :=
  Zook.Char2.Capstone.P00.coinsNonempty F p q P.shape

/-- exactly `coinDim` independent uniform field coins (P00 `card_coins`), so the coin space has
positive cardinality `|F|^coinDim` -/
theorem card_coins :
    @Fintype.card (bizookModelCA P idx ca ca2).Coins (bizookModelCA P idx ca ca2).coinsFinite =
      Fintype.card F ^ Zook.Char2.Capstone.P00.coinDim p q P.shape :=
  Zook.Char2.Capstone.P00.card_coins F p q P.shape

theorem card_coins_pos :
    0 < @Fintype.card (bizookModelCA P idx ca ca2).Coins (bizookModelCA P idx ca ca2).coinsFinite := by
  rw [card_coins]
  exact pow_pos Fintype.card_pos _

theorem randomFinite_eq (j : ℕ) :
    (bizookModelCA P idx ca ca2).randomFinite j = (inferInstance : Fintype (Rand F p q P.shape j)) :=
  rfl

theorem randomNonempty (j : ℕ) : Nonempty ((bizookModelCA P idx ca ca2).Rand j) :=
  (bizookModelCA P idx ca ca2).randomNonempty j

/-- the relation decided is the R1CS relation of `idx.denote` (frozen `satDecidable`) -/
theorem relationDecidable_eq :
    (bizookModelCA P idx ca ca2).relationDecidable = fun x w => satDecidable idx.denote x w := rfl

/-! ## 4. Bounds and budgets (declared, data only) -/

/-- the knowledge-error ledger IS the V02a declared ledger -/
theorem knowledgeError_eq :
    (bizookModelCA P idx ca ca2).bounds.knowledgeError = Bsm2.V02a.declaredLedger ca ca2 q P.shape :=
  rfl

/-- V02.decl holds for the model's ledger -/
theorem decl : V02.decl P ca ca2 (bizookModelCA P idx ca ca2).bounds.knowledgeError := rfl

/-- privacy error `0` (exact HVZK is the claim; `privacyBudget = 0`) -/
theorem privacyError_eq : (bizookModelCA P idx ca ca2).bounds.privacyError = fun _ => 0 := rfl

/-- query bounds ARE the frozen interface `queries` -/
theorem queries_eq :
    (bizookModelCA P idx ca ca2).bounds.queries = queries (F := F) p q P.shape := rfl

/-- the whole bounds record IS V02a's `declaredBounds` -/
theorem bounds_eq :
    (bizookModelCA P idx ca ca2).bounds = Bsm2.V02a.declaredBounds ca ca2 q P.shape := rfl

theorem knowledgeBudget_eq :
    (bizookModelCA P idx ca ca2).budgets.knowledge = fun _ => P.knowledgeBudget := rfl

theorem privacyBudget_eq : (bizookModelCA P idx ca ca2).budgets.privacy = fun _ => 0 := rfl

end Fields

/-! ## 5. What the model depends on -/

/-- the protocol (prover, verifier, rounds, coins) depends on `(P, idx)` only, not on the ledger -/
theorem protocol_indep_ledger (P : Params F p q) (idx : SparseIndex F p q) (ca ca' : CACounts)
    (ca2 ca2' : ℕ) :
    (bizookModelCA P idx ca ca2).protocol = (bizookModelCA P idx ca' ca2').protocol := rfl

theorem protocol_indep_mode (P : Params F p q) (idx : SparseIndex F p q) (m m' : G4Mode) :
    (bizookModel P idx m).protocol = (bizookModel P idx m').protocol := rfl

/-- the budgets record (data) -/
theorem budgets_eq (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    (bizookModelCA P idx ca ca2).budgets =
      { knowledge := fun _ => P.knowledgeBudget, privacy := fun _ => privacyBudget } := rfl

/-- the ledger and budgets do not depend on the index (via the per-index equations; a direct
cross-index `rfl` makes the kernel time out) -/
theorem bounds_indep_idx (P : Params F p q) (idx idx' : SparseIndex F p q) (mode : G4Mode) :
    (bizookModel P idx mode).bounds = (bizookModel P idx' mode).bounds :=
  (bounds_eq P idx _ _).trans (bounds_eq P idx' _ _).symm

theorem budgets_indep_idx (P : Params F p q) (idx idx' : SparseIndex F p q) (mode : G4Mode) :
    (bizookModel P idx mode).budgets = (bizookModel P idx' mode).budgets :=
  (budgets_eq P idx _ _).trans (budgets_eq P idx' _ _).symm

/-- ledger rows are statement-independent -/
theorem knowledgeError_stmt_indep (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode)
    (r : ℕ) (x x' : Fin p → F) :
    (bizookModel P idx mode).bounds.knowledgeError r x =
      (bizookModel P idx mode).bounds.knowledgeError r x' := rfl

/-! ## 6. Proved structural facts re-exported at the named model (no security conclusion) -/

/-- **query bound** (V01, proved by P01 via V00 `queryComplexity_of_readsWithin`) for the named
model, every CA parameter -/
theorem queriesFor (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    Zook.Char2.Capstone.Generic.Targets.queriesFor (bizookModelCA P idx ca ca2) :=
  Zook.Char2.Capstone.P01.queriesFor_verifier P idx _ _

/-- the frozen `V01.Target` at the named slots and declared ledger -/
theorem v01 (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    G06R2.V01.Target P idx (bizookProver P idx) (bizookVerifier P idx) (bizookLedger P mode) :=
  queriesFor P idx _ _

/-- **execution/observation conformance** (P04) of the named model's protocol: admissibility is
discharged by `P.adm` -/
theorem p04 (P : Params F p q) (idx : SparseIndex F p q) :
    G06R2.P04.Target (sh := P.shape) idx.denote (bizookProver P idx) (bizookVerifier P idx)
      (Zook.Char2.Capstone.P01.decisionCore P.code idx.denote)
      (Zook.Char2.Capstone.M02.obsOf (bizookProver P idx)) (Zook.Char2.Capstone.M02.psi P.code idx.denote) :=
  Zook.Char2.Capstone.P04.target_params P idx

/-- the named model's verifier is NOT constant (P01 non-vacuity): for every statement and
challenge sequence some proof sequence is accepted and some rejected -/
theorem verifier_nonconst (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ)
    (x : Fin p → F) (ρ : Chals F p q P.shape) :
    ∃ pf pf' : Proofs F p q P.shape,
      (((bizookModelCA P idx ca ca2).protocol.verifier x ρ).run pf).1 = true ∧
      (((bizookModelCA P idx ca ca2).protocol.verifier x ρ).run pf').1 = false :=
  Zook.Char2.Capstone.P01.verifier_nonconst P.code idx.denote x ρ

/-! ## 7. Slot ties: the downstream targets at the named slots are statements about ONE object -/

/-- named simulator (M03) of the named model -/
abbrev bizookSim (P : Params F p q) (idx : SparseIndex F p q) :=
  Zook.Char2.Capstone.M03.sim P.code idx.denote (bizookVerifier P idx)

/-- named claim chain (R00) of the named model -/
noncomputable abbrev bizookChain (P : Params F p q) (idx : SparseIndex F p q) :
    ClaimFamily F p q P.shape :=
  Zook.Char2.Capstone.R00.chain idx.denote P.code (bizookVerifier P idx)

theorem bizookSim_eq (P : Params F p q) (idx : SparseIndex F p q) :
    bizookSim P idx = G06R2.M03.simOf (bizookVerifier P idx)
      (Zook.Char2.Capstone.M02.psi P.code idx.denote) Zook.Char2.Capstone.M02.canon := rfl

/-- S01 at the named slots = completeness of the named model -/
theorem s01_iff (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    G06R2.S01.Target P idx (bizookProver P idx) (bizookVerifier P idx) (bizookLedger P mode) ↔
      Zook.Char2.Capstone.Generic.Targets.completenessFor (bizookModel P idx mode) := Iff.rfl

/-- V03 at the named slots: the budget conjunct is about the named model -/
theorem v03_iff (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    G06R2.V03.Target P idx (bizookProver P idx) (bizookVerifier P idx) ca ca2 ↔
      (V03.sumEq ca ca2 P.shape (ell p q) (Fintype.card F) ∧
        (V03.budgetHyp ca ca2 P →
          Zook.Char2.Capstone.Generic.Targets.budgetsFor (bizookModelCA P idx ca ca2))) := Iff.rfl

/-- S06 (named-extractor KS) at the named slots is about the named model -/
theorem s06_iff (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.S06.Target P idx decCol (bizookProver P idx) (bizookVerifier P idx)
        (bizookLedgerCA P ca ca2) (bizookChain P idx) ca ca2 ↔
      (CodeHyps P.code P.shape ca ca2 →
        C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol →
        ∃ hterm : TerminalLaw (bizookIOP P idx) idx.denote.Sat (DB P.code decCol)
            (chainBad (bizookChain P idx)) (roundsOf_pos p q P.shape),
          knowledgeWithFor (bizookModelCA P idx ca ca2) Unit
            (EB P.code decCol (bizookProver P idx) (bizookVerifier P idx))
            (nativeState (bizookIOP P idx) idx.denote.Sat (DB P.code decCol)
              (chainBad (bizookChain P idx)) (roundsOf_pos p q P.shape) hterm)) := Iff.rfl

/-- M08 (HVZK with the named simulator) at the named slots is about the named model -/
theorem m08_iff (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    G06R2.M08.Target P idx (bizookProver P idx) (bizookVerifier P idx) (bizookLedger P mode)
        (Zook.Char2.Capstone.M02.psi P.code idx.denote) Zook.Char2.Capstone.M02.canon ↔
      (PADHyps P.code P.shape →
        privacyWithFor (bizookModel P idx mode)
            (Chals F p q P.shape × SimCoins F (ell p q) P.shape) (bizookSim P idx) ∧
          Zook.Char2.Capstone.Generic.Targets.privacyFor (bizookModel P idx mode)) := Iff.rfl

/-- **H00 at the named slots** (P00 prover, P01 verifier, R00 chain, M02 `Ψ`/`canon`; decoder
`decCol` remains the C07 slot): all three conclusions are about the ONE object
`bizookModelCA P idx ca ca2` -/
theorem h00_iff (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.H00.Target P idx decCol (bizookProver P idx) (bizookVerifier P idx) (bizookChain P idx)
        (Zook.Char2.Capstone.M02.psi P.code idx.denote) Zook.Char2.Capstone.M02.canon ca ca2 ↔
      (CodeHyps P.code P.shape ca ca2 →
        C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol →
        V03.budgetHyp ca ca2 P →
          Zook.Char2.Capstone.Generic.Targets.capstoneFor (bizookModelCA P idx ca ca2) ∧
          G06R2.S06.Target P idx decCol (bizookProver P idx) (bizookVerifier P idx)
            (bizookLedgerCA P ca ca2) (bizookChain P idx) ca ca2 ∧
          privacyWithFor (bizookModelCA P idx ca ca2)
            (Chals F p q P.shape × SimCoins F (ell p q) P.shape) (bizookSim P idx)) := Iff.rfl

/-- H00 at the H04 CA choice `(caOf mode, n2)` concludes the capstone of `bizookModel P idx mode` -/
theorem h00_capstone_mode (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (mode : G4Mode)
    (h : G06R2.H00.Target P idx decCol (bizookProver P idx) (bizookVerifier P idx) (bizookChain P idx)
        (Zook.Char2.Capstone.M02.psi P.code idx.denote) Zook.Char2.Capstone.M02.canon (caOf mode)
        P.shape.aux.n2)
    (hc : CodeHyps P.code P.shape (caOf mode) P.shape.aux.n2)
    (hd : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol)
    (hb : V03.budgetHyp (caOf mode) P.shape.aux.n2 P) :
    Zook.Char2.Capstone.Generic.Targets.capstoneFor (bizookModel P idx mode) :=
  (h hc hd hb).1

end Model

/-! ## 8. The GF(2^128) instance (retained as an instance of the generic named model) -/

section GF128
open Zook.Char2.Capstone

noncomputable local instance : DecidableEq Field128 := Classical.decEq _

/-- the GF(2^128) named model at RS parameters `P` (H04's model, at the P00/P01 slots) -/
noncomputable def bizookModel128 {p q : ℕ} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q)
    (mode : G4Mode) : Zook.Char2.Capstone.Generic.Candidate Field128 idx.denote :=
  bizookModel P.toParams idx mode

/-- it is H04's frozen model form `mkModel P.toParams idx (prover P) (verifier P) κ` with H04's
`κ = declaredLedger (caOf mode) P.shape.aux.n2 q P.shape`, at prover/verifier built from `P`
AND `idx` -/
theorem bizookModel128_eq {p q : ℕ} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q)
    (mode : G4Mode) :
    bizookModel128 P idx mode =
      mkModel P.toParams idx (Zook.Char2.Capstone.P00.prover (rsFam P.field.β) idx.denote)
        (Zook.Char2.Capstone.P01.verifier (rsFam P.field.β) idx.denote)
        (G06R2.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape) := rfl

/-- P05 target for the GF(2^128) instance -/
theorem target128 {p q : ℕ} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q)
    (mode : G4Mode) :
    G06R2.P05.Target P.toParams idx (Zook.Char2.Capstone.P00.prover P.toParams.code idx.denote)
      (Zook.Char2.Capstone.P01.verifier P.toParams.code idx.denote)
      (G06R2.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape) (bizookModel128 P idx mode) :=
  rfl

/-- DISCREPANCY WITNESS (reported to the coordinator, not used): the frozen H04 slot families
`prover P`, `verifier P` are NOT indexed by `idx`, so at any such slots the H04 model's PROTOCOL is
the same for every sparse index (only the relation changes). The honest Zook.Char2 prover/verifier
(P00/P01) depend on `idx.denote`; see `evidence/P05/CLOSURE.txt`. -/
theorem h04_protocol_indep_idx {p q : ℕ}
    (prover : ∀ {p q} (P : RSParams Field128 p q), ProverFn Field128 p q P.shape)
    (verifier : ∀ {p q} (P : RSParams Field128 p q), QueryFn Field128 p q P.shape)
    (P : RSParams Field128 p q) (idx idx' : SparseIndex Field128 p q) (κ : Ledger Field128 p) :
    (mkModel P.toParams idx (prover P) (verifier P) κ).protocol =
      (mkModel P.toParams idx' (prover P) (verifier P) κ).protocol := rfl

end GF128

end Zook.Char2.Capstone.P05
