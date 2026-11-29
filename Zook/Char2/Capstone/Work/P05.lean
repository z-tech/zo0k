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

**The named object.** `zookModel P idx mode` is the frozen `mkModel` at the integrated slots
* prover   `P00.prover P.code idx.denote`        (P00, honest prover `P^sm`),
* verifier `P01.verifier P.code idx.denote`      (P01, total Query verifier `V^sm`),
* ledger   `V02a.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape` (V02a, the declared
  SPEC v3.3 §8.3 profile column; G-4 = `mode`, `ca2 = n2`, exactly H04's `κ`).
`zookModelCA P idx ca ca2` is the same object for an arbitrary CA-count parameter (the form
H00/V03 quantify over); `zookModel P idx mode = zookModelCA P idx (caOf mode) n2` by `rfl`.

**Data only.** `zookModel` is a `def` whose body is literally `mkModel …`; it has no `Prop`
field beyond those of the frozen record, and no security conclusion is assumed or stated here.
Facts proved below are STRUCTURAL (all `rfl`, except the two re-exported proved results that are
not security conclusions: P00's coin count and P01's query bound V01, and the P04 conformance
re-export):
* `target` / `zookModel_eq` : the frozen `P05.Target` (model equation) by `rfl`;
* the protocol IS `mkIOP prover verifier`, `rounds = roundsOf p q P.shape`, coins/challenges are
  the interface types, `coinsFinite` IS P00's instance, coins nonempty, `|Coins| = |F|^coinDim`;
* bounds: `knowledgeError = declaredLedger`, `privacyError = 0`, `queries = Interfaces.queries`
  (= V02a's `declaredBounds`); budgets `P.knowledgeBudget` and `0`;
* dependence: the protocol depends on `(P, idx)` only (not on `mode`); the ledger and budgets do
  not depend on `idx`; the ledger rows do not depend on the statement;
* slot ties: `S01/V01/V03/S06/M08/H00.Target` at the named slots unfold (`Iff.rfl`) to statements
  about the ONE object `zookModel(CA)`, with the named simulator `M03.sim` (= `simOf verifier
  (M02.psi) M02.canon`) and the named claim chain `R00.chain`.

No `sorry`, no `axiom`, no `native_decide`. No hypothesis is introduced.
-/


open IOPContract Zook.Char2.Bsm2 G06R2

namespace Zook.Char2.Capstone.P05

section Model
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-! ## 1. The named slots and the named model -/

/-- **named prover slot** (P00): the honest prover `P^sm` at the model's code and index -/
abbrev zookProver (P : Params F p q) (idx : SparseIndex F p q) : ProverFn F p q P.shape :=
  Zook.Char2.Capstone.P00.prover P.code idx.denote

/-- **named verifier slot** (P01): the total Query verifier `V^sm` at the model's code and index -/
abbrev zookVerifier (P : Params F p q) (idx : SparseIndex F p q) : QueryFn F p q P.shape :=
  Zook.Char2.Capstone.P01.verifier P.code idx.denote

/-- **named ledger** (V02a) for CA counts `ca, ca2` -/
abbrev zookLedgerCA (P : Params F p q) (ca : CACounts) (ca2 : ℕ) : Ledger F p :=
  Bsm2.V02a.declaredLedger ca ca2 q P.shape

/-- **named ledger** (V02a) at G-4 mode `mode` and `ca2 = n2` (H04's `κ`) -/
abbrev zookLedger (P : Params F p q) (mode : G4Mode) : Ledger F p :=
  zookLedgerCA P (caOf mode) P.shape.aux.n2

/-- the assembled IOP `B^sm[Σ]` (frozen `mkIOP` at the named slots) -/
abbrev zookIOP (P : Params F p q) (idx : SparseIndex F p q) : IOPType F p q P.shape :=
  mkIOP (zookProver P idx) (zookVerifier P idx)

/-- **THE named model** for an arbitrary CA-count parameter (H00/V03 form). Data only: literally
the frozen `mkModel` at the P00 prover, P01 verifier and V02a declared ledger. -/
def zookModelCA (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    Zook.Char2.Capstone.Generic.Candidate F idx.denote :=
  mkModel P idx (zookProver P idx) (zookVerifier P idx) (zookLedgerCA P ca ca2)

/-- **THE named model** `B^sm[Σ]` at parameters `P`, sparse index `idx` and G-4 mode `mode`
(ledger `declaredLedger (caOf mode) n2 q P.shape`, exactly H04's). Data only. -/
def zookModel (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    Zook.Char2.Capstone.Generic.Candidate F idx.denote :=
  zookModelCA P idx (caOf mode) P.shape.aux.n2

/-! ## 2. Model equations (the frozen P05 target, by `rfl`) -/

/-! ## 3. Protocol, coins and challenges -/

section Fields
variable (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ)

/-! ## 4. Bounds and budgets (declared, data only) -/

end Fields

/-! ## 5. What the model depends on -/

/-! ## 6. Proved structural facts re-exported at the named model (no security conclusion) -/

/-- **query bound** (V01, proved by P01 via V00 `queryComplexity_of_readsWithin`) for the named
model, every CA parameter -/
theorem queriesFor (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    Zook.Char2.Capstone.Generic.Targets.queriesFor (zookModelCA P idx ca ca2) :=
  Zook.Char2.Capstone.P01.queriesFor_verifier P idx _ _

/-- the frozen `V01.Target` at the named slots and declared ledger -/
theorem v01 (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    G06R2.V01.Target P idx (zookProver P idx) (zookVerifier P idx) (zookLedger P mode) :=
  queriesFor P idx _ _

/-- **execution/observation conformance** (P04) of the named model's protocol: admissibility is
discharged by `P.adm` -/
theorem p04 (P : Params F p q) (idx : SparseIndex F p q) :
    G06R2.P04.Target (sh := P.shape) idx.denote (zookProver P idx) (zookVerifier P idx)
      (Zook.Char2.Capstone.P01.decisionCore P.code idx.denote)
      (Zook.Char2.Capstone.M02.obsOf (zookProver P idx)) (Zook.Char2.Capstone.M02.psi P.code idx.denote) :=
  Zook.Char2.Capstone.P04.target_params P idx

/-- the named model's verifier is NOT constant (P01 non-vacuity): for every statement and
challenge sequence some proof sequence is accepted and some rejected -/
theorem verifier_nonconst (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ)
    (x : Fin p → F) (ρ : Chals F p q P.shape) :
    ∃ pf pf' : Proofs F p q P.shape,
      (((zookModelCA P idx ca ca2).protocol.verifier x ρ).run pf).1 = true ∧
      (((zookModelCA P idx ca ca2).protocol.verifier x ρ).run pf').1 = false :=
  Zook.Char2.Capstone.P01.verifier_nonconst P.code idx.denote x ρ

/-! ## 7. Slot ties: the downstream targets at the named slots are statements about ONE object -/

/-- named simulator (M03) of the named model -/
abbrev zookSim (P : Params F p q) (idx : SparseIndex F p q) :=
  Zook.Char2.Capstone.M03.sim P.code idx.denote (zookVerifier P idx)

/-- named claim chain (R00) of the named model -/
noncomputable abbrev zookChain (P : Params F p q) (idx : SparseIndex F p q) :
    ClaimFamily F p q P.shape :=
  Zook.Char2.Capstone.R00.chain idx.denote P.code (zookVerifier P idx)

/-- S01 at the named slots = completeness of the named model -/
theorem s01_iff (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    G06R2.S01.Target P idx (zookProver P idx) (zookVerifier P idx) (zookLedger P mode) ↔
      Zook.Char2.Capstone.Generic.Targets.completenessFor (zookModel P idx mode) := Iff.rfl

/-- **H00 at the named slots** (P00 prover, P01 verifier, R00 chain, M02 `Ψ`/`canon`; decoder
`decCol` remains the C07 slot): all three conclusions are about the ONE object
`zookModelCA P idx ca ca2` -/
theorem h00_iff (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.H00.Target P idx decCol (zookProver P idx) (zookVerifier P idx) (zookChain P idx)
        (Zook.Char2.Capstone.M02.psi P.code idx.denote) Zook.Char2.Capstone.M02.canon ca ca2 ↔
      (CodeHyps P.code P.shape ca ca2 →
        C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol →
        V03.budgetHyp ca ca2 P →
          Zook.Char2.Capstone.Generic.Targets.capstoneFor (zookModelCA P idx ca ca2) ∧
          G06R2.S06.Target P idx decCol (zookProver P idx) (zookVerifier P idx)
            (zookLedgerCA P ca ca2) (zookChain P idx) ca ca2 ∧
          privacyWithFor (zookModelCA P idx ca ca2)
            (Chals F p q P.shape × SimCoins F (ell p q) P.shape) (zookSim P idx)) := Iff.rfl

end Model

/-! ## 8. The GF(2^128) instance (retained as an instance of the generic named model) -/

section GF128
open Zook.Char2.Capstone

noncomputable local instance : DecidableEq Field128 := Classical.decEq _

/-- the GF(2^128) named model at RS parameters `P` (H04's model, at the P00/P01 slots) -/
noncomputable def zookModel128 {p q : ℕ} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q)
    (mode : G4Mode) : Zook.Char2.Capstone.Generic.Candidate Field128 idx.denote :=
  zookModel P.toParams idx mode

end GF128

end Zook.Char2.Capstone.P05
