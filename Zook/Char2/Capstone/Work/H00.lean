import Zook.Char2.Capstone.Work.S01
import Zook.Char2.Capstone.Work.S06
import Zook.Char2.Capstone.Work.M08
import Zook.Char2.Capstone.Work.V01
import Zook.Char2.Capstone.Work.V02
import Zook.Char2.Capstone.Work.V03
import Zook.Char2.Capstone.Work.V04
import Zook.Char2.Capstone.Work.C07

/-!
# H00 — the parameterized same-model capstone of `B^sm[Σ]`

Frozen target `G06R2.H00.Target P idx decCol prover verifier C Psi canon ca ca2`
(`Zook.Char2/Capstone/TargetsRev2.lean`, rev 7, sha256 `f892871d…`):

  `CodeHyps P.code P.shape ca ca2 → C07.DC P.code n0 K0 rad0 decCol → V03.budgetHyp ca ca2 P →
     capstoneFor (mkModel P idx prover verifier (declaredLedger ca ca2 q P.shape)) ∧
     S06.Target P idx decCol prover verifier (declaredLedger ca ca2 q P.shape) C ca ca2 ∧
     privacyWithFor (mkModel …) (Chals × SimCoins) (M03.simOf verifier Psi canon)`.

Delivered at the integrated slots `prover := P00.prover P.code idx.denote`,
`verifier := P01.verifier P.code idx.denote`, `C := R00.chain idx.denote P.code verifier`,
`Psi := M02.psi P.code idx.denote`, `canon := M02.canon`, for EVERY finite characteristic-two
field, EVERY `P : Params` (any code family `P.code`, admissible shape `P.adm`), every sparse index,
every decoder slot `decCol` and every CA-count parameter `ca, ca2`.

**Same model.** The capstone conjunct is `ProofTargets.Model.capstone_of_parts m …` for ONE
`m := mkModel P idx (P00.prover …) (P01.verifier …) (declaredLedger ca ca2 q P.shape)`
(= `P05.bizookModelCA P idx ca ca2`, `rfl`). `capstone_of_parts` takes the five premises about
that one `m`, so the kernel checks that completeness (S01), knowledge soundness (S06), HVZK (M08),
the query bound (V01) and `BoundsValid` (V03) are statements about the same parameters, coins,
challenges, oracle layout (`len`), prover, verifier/query program and ledger. Each part is also
stated separately below with its type written out at that `m` (`*_part`).

**Hypotheses (exactly the frozen three; none is a security conclusion):**
* `CodeHyps P.code P.shape ca ca2` (U/INJ/CA/PAD of the code family; producer: the code supplier;
  RS: `S06.rs_discharge` / `S06.codeHyps_rs` from C01/C02/C03/C08 + F04). KS uses it directly;
  HVZK uses only its `PADHyps` projection (`M08.padHyps_of_codeHyps`).
* `C07.DC P.code n0 K0 rad0 decCol` (explicit-decoder completeness at radius `rad0`; producer C07;
  RS: `C07.c07_target` for the BW decoder `C07.decColRS`). Used by KS only.
* `V03.budgetHyp ca ca2 P` (numeric: closed form `≤ P.knowledgeBudget < 1`; producer V04 per
  exhibited profile, `V04.budgetHyp_of_table` / `V04.h04_premises`). Used by `BoundsValid` only.
* `Adm` is NOT a hypothesis: it is the field `P.adm` of `P : Params`.
Completeness (S01) and the query bound (V01) need no hypothesis at all.

**Deliverables.**
* `target` : the frozen `H00.Target` at the integrated slots.
* `named` / `capstone_bizookModelCA` / `capstone_bizookModel` : the P05 named-model forms.
* `target_rs` / `capstone_rs` : RS bundles (`P : RSParams F p q`), `CodeHyps` and `DC` discharged,
  only `budgetHyp` left (V04 supplies it at the exhibited profiles).
* `capstone_bizookModel128` (+ the GF(2^128) `Capstone.Targets.capstoneFor` name) and the
  non-vacuity corollary `capstone_profile`: the GF(2^128) named model at the V04 exhibited SM-R
  profiles, with NO hypothesis left.

Reuse: pure assembly over integrated S01, S06, M08, V01, V03, V04, P05, C07 and the contract's
`ProofTargets.Model.capstone_of_parts`. No Mathlib/z-lean/ArkLib theorem is needed beyond them.

No `sorry`, no `admit`, no `axiom`, no `native_decide`. No hypothesis is introduced.
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2

namespace Zook.Char2.Capstone.H00

section Generic
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-! ## 1. The five premises of `capstone_of_parts`, each for THE SAME model

`m = mkModel P idx (P00.prover P.code idx.denote) (P01.verifier P.code idx.denote)
       (declaredLedger ca ca2 q P.shape)` -/

/-- **completeness** of `m` (S01; no hypothesis — `Adm` is `P.adm`) -/
theorem completeness_part (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    (mkModel P idx (Zook.Char2.Capstone.P00.prover P.code idx.denote)
      (Zook.Char2.Capstone.P01.verifier P.code idx.denote)
      (G06R2.declaredLedger ca ca2 q P.shape)).Completeness :=
  Zook.Char2.Capstone.S01.target P idx _

/-- **knowledge soundness** of `m` with its own ledger `declaredLedger ca ca2 q P.shape` (S06; needs
`CodeHyps` and `C07.DC`) -/
theorem knowledge_part (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    (mkModel P idx (Zook.Char2.Capstone.P00.prover P.code idx.denote)
      (Zook.Char2.Capstone.P01.verifier P.code idx.denote)
      (G06R2.declaredLedger ca ca2 q P.shape)).KnowledgeSoundness :=
  Zook.Char2.Capstone.S06.knowledgeFor P idx decCol (Zook.Char2.Capstone.P00.prover P.code idx.denote) ca ca2
    hC hDC

/-- **honest-verifier ZK** of `m` with its own privacy error (`0`) (M08; needs only the `PADHyps`
projection of `CodeHyps`) -/
theorem zk_part (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2) :
    (mkModel P idx (Zook.Char2.Capstone.P00.prover P.code idx.denote)
      (Zook.Char2.Capstone.P01.verifier P.code idx.denote)
      (G06R2.declaredLedger ca ca2 q P.shape)).HonestVerifierZK :=
  (Zook.Char2.Capstone.M08.target P idx _ (Zook.Char2.Capstone.M08.padHyps_of_codeHyps hC)).2

/-- **query bound** of `m` with its own `bounds.queries` (V01; no hypothesis) -/
theorem query_part (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    (mkModel P idx (Zook.Char2.Capstone.P00.prover P.code idx.denote)
      (Zook.Char2.Capstone.P01.verifier P.code idx.denote)
      (G06R2.declaredLedger ca ca2 q P.shape)).QueryBound :=
  Zook.Char2.Capstone.V01.target P idx _ _

/-- **`BoundsValid`** of `m` (V03; needs the numeric `budgetHyp`) -/
theorem bounds_part (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ)
    (hB : V03.budgetHyp ca ca2 P) :
    (mkModel P idx (Zook.Char2.Capstone.P00.prover P.code idx.denote)
      (Zook.Char2.Capstone.P01.verifier P.code idx.denote)
      (G06R2.declaredLedger ca ca2 q P.shape)).BoundsValid :=
  Zook.Char2.Capstone.V03.budgets P idx _ _ ca ca2 hB

/-- all five premises as ONE conjunction about ONE model (audit form) -/
theorem parts (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol)
    (hB : V03.budgetHyp ca ca2 P) :
    let m := mkModel P idx (Zook.Char2.Capstone.P00.prover P.code idx.denote)
      (Zook.Char2.Capstone.P01.verifier P.code idx.denote) (G06R2.declaredLedger ca ca2 q P.shape)
    m.Completeness ∧ m.KnowledgeSoundness ∧ m.HonestVerifierZK ∧ m.QueryBound ∧ m.BoundsValid :=
  ⟨completeness_part P idx ca ca2, knowledge_part P idx decCol ca ca2 hC hDC, zk_part P idx ca ca2 hC,
    query_part P idx ca ca2, bounds_part P idx ca ca2 hB⟩

/-! ## 2. The contract capstone and the frozen H00 target -/

/-- **the contract capstone** `Generic.Targets.capstoneFor m` (= `Model.Capstone m` =
`Contract m ∧ BoundsValid m`), by the contract's mechanical `capstone_of_parts` at ONE `m` -/
theorem capstone (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol)
    (hB : V03.budgetHyp ca ca2 P) :
    Zook.Char2.Capstone.Generic.Targets.capstoneFor
      (mkModel P idx (Zook.Char2.Capstone.P00.prover P.code idx.denote)
        (Zook.Char2.Capstone.P01.verifier P.code idx.denote) (G06R2.declaredLedger ca ca2 q P.shape)) :=
  ProofTargets.Model.capstone_of_parts _ (completeness_part P idx ca ca2)
    (knowledge_part P idx decCol ca ca2 hC hDC) (zk_part P idx ca ca2 hC) (query_part P idx ca ca2)
    (bounds_part P idx ca ca2 hB)

/-- **the named extractor `E_B`** (S06 target form, premises applied): the terminal law at R00's
chain and `knowledgeWithFor m Unit E_B (nativeState …)` -/
theorem named_extractor (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    ∃ hterm : TerminalLaw (mkIOP (Zook.Char2.Capstone.P00.prover P.code idx.denote)
        (Zook.Char2.Capstone.P01.verifier P.code idx.denote)) idx.denote.Sat (DB P.code decCol)
        (chainBad (Zook.Char2.Capstone.R00.chain idx.denote P.code
          (Zook.Char2.Capstone.P01.verifier P.code idx.denote))) (roundsOf_pos p q P.shape),
      knowledgeWithFor
        (mkModel P idx (Zook.Char2.Capstone.P00.prover P.code idx.denote)
          (Zook.Char2.Capstone.P01.verifier P.code idx.denote) (G06R2.declaredLedger ca ca2 q P.shape))
        Unit
        (EB P.code decCol (Zook.Char2.Capstone.P00.prover P.code idx.denote)
          (Zook.Char2.Capstone.P01.verifier P.code idx.denote))
        (nativeState (mkIOP (Zook.Char2.Capstone.P00.prover P.code idx.denote)
            (Zook.Char2.Capstone.P01.verifier P.code idx.denote)) idx.denote.Sat (DB P.code decCol)
          (chainBad (Zook.Char2.Capstone.R00.chain idx.denote P.code
            (Zook.Char2.Capstone.P01.verifier P.code idx.denote))) (roundsOf_pos p q P.shape) hterm) :=
  Zook.Char2.Capstone.S06.target_named P idx decCol ca ca2 hC hDC

/-- **the named simulator `M03.simOf`** (M08; `ζ = 0`) for the same model -/
theorem named_simulator (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2) :
    privacyWithFor
      (mkModel P idx (Zook.Char2.Capstone.P00.prover P.code idx.denote)
        (Zook.Char2.Capstone.P01.verifier P.code idx.denote) (G06R2.declaredLedger ca ca2 q P.shape))
      (Chals F p q P.shape × SimCoins F (ell p q) P.shape)
      (M03.simOf (Zook.Char2.Capstone.P01.verifier P.code idx.denote)
        (Zook.Char2.Capstone.M02.psi P.code idx.denote) Zook.Char2.Capstone.M02.canon) :=
  (Zook.Char2.Capstone.M08.target P idx _ (Zook.Char2.Capstone.M08.padHyps_of_codeHyps hC)).1

/-- **H00 (frozen `G06R2.H00.Target`, rev 7)** at the integrated slots: prover P00, verifier P01,
claim chain R00, `Psi`/`canon` M02, the declared ledger; every `Params`, index, decoder slot and
CA-count parameter. Hypotheses: exactly the frozen `CodeHyps`, `C07.DC`, `V03.budgetHyp`. -/
theorem target (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.H00.Target P idx decCol (Zook.Char2.Capstone.P00.prover P.code idx.denote)
      (Zook.Char2.Capstone.P01.verifier P.code idx.denote)
      (Zook.Char2.Capstone.R00.chain idx.denote P.code (Zook.Char2.Capstone.P01.verifier P.code idx.denote))
      (Zook.Char2.Capstone.M02.psi P.code idx.denote) Zook.Char2.Capstone.M02.canon ca ca2 :=
  fun hC hDC hB =>
    ⟨capstone P idx decCol ca ca2 hC hDC hB, Zook.Char2.Capstone.S06.target_named P idx decCol ca ca2,
      named_simulator P idx ca ca2 hC⟩

/-! ## 3. The P05 named model -/

/-- the frozen H00 target at P05's slot names (`bizookProver`, `bizookVerifier`, `bizookChain`) -/
theorem target_named (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.H00.Target P idx decCol (P05.bizookProver P idx) (P05.bizookVerifier P idx)
      (P05.bizookChain P idx) (Zook.Char2.Capstone.M02.psi P.code idx.denote) Zook.Char2.Capstone.M02.canon
      ca ca2 :=
  target P idx decCol ca ca2

/-- **H00 for THE named model** `P05.bizookModelCA P idx ca ca2`, with the named extractor target
(S06 form at the named slots) and the named simulator `P05.bizookSim P idx` (= `M03.simOf …`),
through P05's slot tie `h00_iff` -/
theorem named (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol)
    (hB : V03.budgetHyp ca ca2 P) :
    Zook.Char2.Capstone.Generic.Targets.capstoneFor (P05.bizookModelCA P idx ca ca2) ∧
      G06R2.S06.Target P idx decCol (P05.bizookProver P idx) (P05.bizookVerifier P idx)
        (P05.bizookLedgerCA P ca ca2) (P05.bizookChain P idx) ca ca2 ∧
      privacyWithFor (P05.bizookModelCA P idx ca ca2)
        (Chals F p q P.shape × SimCoins F (ell p q) P.shape) (P05.bizookSim P idx) :=
  (P05.h00_iff P idx decCol ca ca2).1 (target_named P idx decCol ca ca2) hC hDC hB

/-- **the capstone of the named model** `P05.bizookModelCA P idx ca ca2` -/
theorem capstone_bizookModelCA (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol)
    (hB : V03.budgetHyp ca ca2 P) :
    Zook.Char2.Capstone.Generic.Targets.capstoneFor (P05.bizookModelCA P idx ca ca2) :=
  (named P idx decCol ca ca2 hC hDC hB).1

/-- the capstone of `P05.bizookModel P idx mode` (`ca = caOf mode`, `ca2 = n2`) -/
theorem capstone_bizookModel (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (mode : G4Mode)
    (hC : CodeHyps P.code P.shape (caOf mode) P.shape.aux.n2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol)
    (hB : V03.budgetHyp (caOf mode) P.shape.aux.n2 P) :
    Zook.Char2.Capstone.Generic.Targets.capstoneFor (P05.bizookModel P idx mode) :=
  capstone_bizookModelCA P idx decCol (caOf mode) P.shape.aux.n2 hC hDC hB

/-- the named-model three-conjunct form at a G-4 mode -/
theorem named_mode (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (mode : G4Mode)
    (hC : CodeHyps P.code P.shape (caOf mode) P.shape.aux.n2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol)
    (hB : V03.budgetHyp (caOf mode) P.shape.aux.n2 P) :
    Zook.Char2.Capstone.Generic.Targets.capstoneFor (P05.bizookModel P idx mode) ∧
      G06R2.S06.Target P idx decCol (P05.bizookProver P idx) (P05.bizookVerifier P idx)
        (P05.bizookLedger P mode) (P05.bizookChain P idx) (caOf mode) P.shape.aux.n2 ∧
      privacyWithFor (P05.bizookModel P idx mode)
        (Chals F p q P.shape × SimCoins F (ell p q) P.shape) (P05.bizookSim P idx) :=
  named P idx decCol (caOf mode) P.shape.aux.n2 hC hDC hB

end Generic

/-! ## 4. RS bundles: `CodeHyps` (S06 `rs_discharge`) and `DC` (C07) discharged; only the numeric
`budgetHyp` remains (V04 supplies it at the exhibited profiles) -/

section RS
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **H00 on every RS bundle** (any finite characteristic-two field), decoder slot := the explicit
BW decoder `C07.decColRS P`, CA counts `(caOf mode, n2)`. Only hypothesis: `V03.budgetHyp`. -/
theorem target_rs (mode : G4Mode) (P : RSParams F p q) (idx : SparseIndex F p q)
    (hB : V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams) :
    Zook.Char2.Capstone.Generic.Targets.capstoneFor
        (mkModel P.toParams idx (Zook.Char2.Capstone.P00.prover P.toParams.code idx.denote)
          (Zook.Char2.Capstone.P01.verifier P.toParams.code idx.denote)
          (G06R2.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape)) ∧
      G06R2.S06.Target P.toParams idx (C07.decColRS P)
        (Zook.Char2.Capstone.P00.prover P.toParams.code idx.denote)
        (Zook.Char2.Capstone.P01.verifier P.toParams.code idx.denote)
        (G06R2.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape)
        (Zook.Char2.Capstone.R00.chain idx.denote P.toParams.code
          (Zook.Char2.Capstone.P01.verifier P.toParams.code idx.denote)) (caOf mode) P.shape.aux.n2 ∧
      privacyWithFor
        (mkModel P.toParams idx (Zook.Char2.Capstone.P00.prover P.toParams.code idx.denote)
          (Zook.Char2.Capstone.P01.verifier P.toParams.code idx.denote)
          (G06R2.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape))
        (Chals F p q P.shape × SimCoins F (ell p q) P.shape)
        (M03.simOf (Zook.Char2.Capstone.P01.verifier P.toParams.code idx.denote)
          (Zook.Char2.Capstone.M02.psi P.toParams.code idx.denote) Zook.Char2.Capstone.M02.canon) :=
  target P.toParams idx (C07.decColRS P) (caOf mode) P.shape.aux.n2
    (Zook.Char2.Capstone.S06.codeHyps_rs mode P) (Zook.Char2.Capstone.C07.c07_target P) hB

/-- the RS form with the named extractor conjunct APPLIED (premises discharged): the shape of the
body of the frozen `RS.H04.Target` at the integrated slot families, over any finite char-2 field -/
theorem rs (mode : G4Mode) (P : RSParams F p q) (idx : SparseIndex F p q)
    (hB : V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams) :
    Zook.Char2.Capstone.Generic.Targets.capstoneFor
        (mkModel P.toParams idx (Zook.Char2.Capstone.P00.prover P.toParams.code idx.denote)
          (Zook.Char2.Capstone.P01.verifier P.toParams.code idx.denote)
          (G06R2.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape)) ∧
      (∃ hterm, knowledgeWithFor
        (mkModel P.toParams idx (Zook.Char2.Capstone.P00.prover P.toParams.code idx.denote)
          (Zook.Char2.Capstone.P01.verifier P.toParams.code idx.denote)
          (G06R2.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape)) Unit
        (EB (rsFam P.field.β) (C07.decColRS P) (Zook.Char2.Capstone.P00.prover P.toParams.code idx.denote)
          (Zook.Char2.Capstone.P01.verifier P.toParams.code idx.denote))
        (nativeState (mkIOP (Zook.Char2.Capstone.P00.prover P.toParams.code idx.denote)
            (Zook.Char2.Capstone.P01.verifier P.toParams.code idx.denote)) idx.denote.Sat
          (DB (rsFam P.field.β) (C07.decColRS P))
          (chainBad (Zook.Char2.Capstone.R00.chain idx.denote P.toParams.code
            (Zook.Char2.Capstone.P01.verifier P.toParams.code idx.denote)))
          (roundsOf_pos p q P.shape) hterm)) ∧
      privacyWithFor
        (mkModel P.toParams idx (Zook.Char2.Capstone.P00.prover P.toParams.code idx.denote)
          (Zook.Char2.Capstone.P01.verifier P.toParams.code idx.denote)
          (G06R2.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape))
        (Chals F p q P.shape × SimCoins F (ell p q) P.shape)
        (M03.simOf (Zook.Char2.Capstone.P01.verifier P.toParams.code idx.denote)
          (Zook.Char2.Capstone.M02.psi P.toParams.code idx.denote) Zook.Char2.Capstone.M02.canon) :=
  have h := target_rs mode P idx hB
  ⟨h.1, h.2.1 (Zook.Char2.Capstone.S06.codeHyps_rs mode P) (Zook.Char2.Capstone.C07.c07_target P), h.2.2⟩

/-- the capstone of the named model `P05.bizookModel P.toParams idx mode` on every RS bundle,
under the numeric premise only -/
theorem capstone_rs (mode : G4Mode) (P : RSParams F p q) (idx : SparseIndex F p q)
    (hB : V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams) :
    Zook.Char2.Capstone.Generic.Targets.capstoneFor (P05.bizookModel P.toParams idx mode) :=
  capstone_bizookModel P.toParams idx (C07.decColRS P) mode (Zook.Char2.Capstone.S06.codeHyps_rs mode P)
    (Zook.Char2.Capstone.C07.c07_target P) hB

end RS

/-! ## 5. GF(2^128) -/

section GF128
open Zook.Char2.Capstone

/-- the same `DecidableEq` instance P05 uses for `bizookModel128` -/
noncomputable local instance : DecidableEq Field128 := Classical.decEq _

/-- the capstone of the GF(2^128) named model `P05.bizookModel128 P idx mode` for every RS bundle,
under the numeric premise only (generic `capstoneFor`) -/
theorem capstone_bizookModel128 {p q : ℕ} (P : RSParams Field128 p q)
    (idx : SparseIndex Field128 p q) (mode : G4Mode)
    (hB : V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams) :
    Zook.Char2.Capstone.Generic.Targets.capstoneFor (P05.bizookModel128 P idx mode) :=
  capstone_rs mode P idx hB

/-- the same under the retained GF(2^128) target name `Zook.Char2.Capstone.Targets.capstoneFor` -/
theorem capstone_bizookModel128' {p q : ℕ} (P : RSParams Field128 p q)
    (idx : SparseIndex Field128 p q) (mode : G4Mode)
    (hB : V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams) :
    Zook.Char2.Capstone.Targets.capstoneFor (cs := idx.denote) (P05.bizookModel128 P idx mode) :=
  capstone_bizookModel128 P idx mode hB

/-- **non-vacuity**: at every V04 exhibited SM-R profile (`p = 64`, `q = 2^k − 64`,
`k ∈ {16, 19, 20, 23, 24}`, both G-4 modes, budget `2^-100`) the GF(2^128) named model satisfies
the contract capstone with NO hypothesis left (`budgetHyp` from V04 `h04_premises`) -/
theorem capstone_profile (mode : G4Mode) (k : ℕ) (hk : k ∈ RS.smrExps)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    Zook.Char2.Capstone.Generic.Targets.capstoneFor
      (P05.bizookModel128 (Zook.Char2.Capstone.V04.rsParams mode k hk) idx mode) :=
  capstone_bizookModel128 _ idx mode (Zook.Char2.Capstone.V04.h04_premises mode k hk).2.2

end GF128

end Zook.Char2.Capstone.H00
