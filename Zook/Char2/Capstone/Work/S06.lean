import Zook.Char2.Capstone.Work.I07
import Zook.Char2.Capstone.Work.S05
import Zook.Char2.Capstone.Work.C01
import Zook.Char2.Capstone.Work.C02
import Zook.Char2.Capstone.Work.C03
import Zook.Char2.Capstone.Work.C07
import Zook.Char2.Capstone.Work.C08
import Zook.Char2.Capstone.TargetsProfiles

/-!
# S06 — exact Review knowledge soundness (named extractor) at the slot producers

Task S06 ("Close exact Review knowledge soundness"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 7:

```
def S06.Target (P : Params F p q) (idx) (decCol) (prover) (verifier) (κ : Ledger F p)
    (C : ClaimFamily F p q P.shape) (ca : CACounts) (ca2 : ℕ) : Prop :=
  CodeHyps P.code P.shape ca ca2 →
  C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol →
  ∃ hterm : TerminalLaw (mkIOP prover verifier) idx.denote.Sat (DB P.code decCol) (chainBad C) _,
    knowledgeWithFor (mkModel P idx prover verifier κ) Unit (EB P.code decCol prover verifier)
      (nativeState (mkIOP prover verifier) idx.denote.Sat (DB P.code decCol) (chainBad C) _ hterm)
```

The free `verifier`/`κ`/`C` slots make the bare statement false at arbitrary slots (e.g. `κ ≡ 0`,
`C ≡ false`; see the S02–S05/I05/I06 closures). It is closed here at the SLOT PRODUCERS named by
`H00.Target` (`verifier` P01, `C` R00, `κ` = the declared ledger that H00 passes literally):

* `target`: for EVERY `P : Params` (admissible), sparse index, decoder slot `decCol`, **every
  prover slot** and CA counts `ca, ca2`, the frozen
  `S06.Target P idx decCol prover (P01.verifier P.code idx.denote) (declaredLedger ca ca2 q P.shape)
     (R00.chain idx.denote P.code (P01.verifier P.code idx.denote)) ca ca2`
  — exactly H00's conjunct form, with the frozen `G06R2.declaredLedger`;
* `target_named`: the same at the P00 prover (P05 named slots, `I07.s06_named`);
* `terminal`: the `∃ hterm` witness is S05's `target` at `C := R00.chain` (frozen `S05.Target`);
* `knowledgeSound`, `knowledgeSound_model(_mode)`: the UNCHANGED contract predicate
  `IOP.KnowledgeSound idx.denote.Sat κ` with `κ` = the explicit declared ledger, for the frozen
  `mkModel` at any prover slot and for `P05.bizookModelCA` / `P05.bizookModel`
  (`Generic.Targets.knowledgeFor`);
* RS bundles, unconditionally: `rs_discharge` (the frozen `RS.discharge`, assembled from the
  integrated C01/C02/C03/C08), `codeHyps_rs`, `target_rs`, `knowledgeFor_rs`, and the GF(2^128)
  corollaries `knowledgeFor_128` (every RS bundle), `knowledgeFor_128_rsParams20` (SM-R profile).

The proof is assembly only: I07 `instance_mk` (whose four generic premises are I06
`i07_premises`) supplies the body for the `hterm` of I05/S05; the premises are exactly the frozen
`CodeHyps` and `C07.DC`. No budget fact, no `sorry`, no `axiom`, no `native_decide`.
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2

namespace Zook.Char2.Capstone.S06

section Generic
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- the `∃ hterm` witness at R00's chain: S05's frozen target (I05 `terminalLaw_chain`), for every
prover slot -/
theorem terminal (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (prover : ProverFn F p q P.shape) :
    TerminalLaw (mkIOP prover (P01.verifier P.code idx.denote)) idx.denote.Sat (DB P.code decCol)
      (chainBad (R00.chain idx.denote P.code (P01.verifier P.code idx.denote)))
      (roundsOf_pos p q P.shape) :=
  Zook.Char2.Capstone.S05.target idx.denote P.code decCol prover (P01.verifier P.code idx.denote)

/-- **S06 (frozen `G06R2.S06.Target`) at the slot producers, every prover slot.** For every
admissible `P : Params`, sparse index, decoder slot, prover slot and CA counts: the frozen target
with `verifier := P01.verifier`, `κ := declaredLedger ca ca2 q P.shape` (the frozen ledger, exactly
as `H00.Target` passes it) and `C := R00.chain`. Its only premises are the target's own
`CodeHyps` and `C07.DC`. -/
theorem target (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (prover : ProverFn F p q P.shape)
    (ca : CACounts) (ca2 : ℕ) :
    G06R2.S06.Target P idx decCol prover (P01.verifier P.code idx.denote)
      (G06R2.declaredLedger ca ca2 q P.shape)
      (R00.chain idx.denote P.code (P01.verifier P.code idx.denote)) ca ca2 :=
  fun hC hDC => ⟨terminal P idx decCol prover,
    Zook.Char2.Capstone.I07.instance_mk P idx decCol prover ca ca2 hC hDC⟩

/-- the frozen target at the P05 named slots (P00 prover, P01 verifier, declared ledger, R00
chain) — the H00 instantiation -/
theorem target_named (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.S06.Target P idx decCol (P00.prover P.code idx.denote) (P01.verifier P.code idx.denote)
      (G06R2.declaredLedger ca ca2 q P.shape)
      (R00.chain idx.denote P.code (P01.verifier P.code idx.denote)) ca ca2 :=
  target P idx decCol (P00.prover P.code idx.denote) ca ca2

/-- the same in the P05 vocabulary (`bizookProver`, `bizookVerifier`, `bizookLedgerCA`,
`bizookChain`) -/
theorem s06_named_model (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.S06.Target P idx decCol (P05.bizookProver P idx) (P05.bizookVerifier P idx)
      (P05.bizookLedgerCA P ca ca2) (P05.bizookChain P idx) ca ca2 :=
  target P idx decCol (P05.bizookProver P idx) ca ca2

/-- the UNCHANGED contract predicate `IOP.KnowledgeSound` (Review) for the frozen model at every
prover slot, with the explicit declared ledger as `κ` -/
theorem knowledgeSound (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (prover : ProverFn F p q P.shape)
    (ca : CACounts) (ca2 : ℕ) (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    letI := (mkModel P idx prover (P01.verifier P.code idx.denote)
      (G06R2.declaredLedger ca ca2 q P.shape)).randomFinite
    letI := (mkModel P idx prover (P01.verifier P.code idx.denote)
      (G06R2.declaredLedger ca ca2 q P.shape)).randomNonempty
    letI := (mkModel P idx prover (P01.verifier P.code idx.denote)
      (G06R2.declaredLedger ca ca2 q P.shape)).relationDecidable
    (mkIOP prover (P01.verifier P.code idx.denote)).KnowledgeSound idx.denote.Sat
      (G06R2.declaredLedger ca ca2 q P.shape) := by
  obtain ⟨_, h⟩ := target P idx decCol prover ca ca2 hC hDC
  exact ⟨Unit, inferInstance, inferInstance, _, _, h⟩

/-- `Generic.Targets.knowledgeFor` (= `Model.KnowledgeSoundness`) for the frozen model at every
prover slot -/
theorem knowledgeFor (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (prover : ProverFn F p q P.shape)
    (ca : CACounts) (ca2 : ℕ) (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    Zook.Char2.Capstone.Generic.Targets.knowledgeFor
      (mkModel P idx prover (P01.verifier P.code idx.denote) (G06R2.declaredLedger ca ca2 q P.shape)) :=
  knowledgeSound P idx decCol prover ca ca2 hC hDC

/-- the contract `KnowledgeSound` for `P05.bizookModelCA`, `κ` = the explicit declared ledger
(= the model's `bounds.knowledgeError`, by `rfl`) -/
theorem knowledgeSound_model (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    letI := (P05.bizookModelCA P idx ca ca2).randomFinite
    letI := (P05.bizookModelCA P idx ca ca2).randomNonempty
    letI := (P05.bizookModelCA P idx ca ca2).relationDecidable
    (P05.bizookModelCA P idx ca ca2).protocol.KnowledgeSound idx.denote.Sat
      (G06R2.declaredLedger ca ca2 q P.shape) :=
  knowledgeSound P idx decCol (P00.prover P.code idx.denote) ca ca2 hC hDC

/-- `knowledgeFor` of `P05.bizookModelCA` -/
theorem knowledgeFor_model (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    Zook.Char2.Capstone.Generic.Targets.knowledgeFor (P05.bizookModelCA P idx ca ca2) :=
  knowledgeSound_model P idx decCol ca ca2 hC hDC

/-- `knowledgeFor` of `P05.bizookModel P idx mode` (ledger `caOf mode`, `ca2 = n2`) -/
theorem knowledgeFor_model_mode (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (mode : G4Mode)
    (hC : CodeHyps P.code P.shape (caOf mode) P.shape.aux.n2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    Zook.Char2.Capstone.Generic.Targets.knowledgeFor (P05.bizookModel P idx mode) :=
  knowledgeSound_model P idx decCol (caOf mode) P.shape.aux.n2 hC hDC

end Generic

/-! ## RS bundles: both premises discharged -/

section RS
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **the frozen `RS.discharge`** for every G-4 mode, assembled from the integrated
C01 (INJ), C02 (U), C03 (CA) and C08 (PAD) -/
theorem rs_discharge (mode : G4Mode) : G06R2.RS.discharge (F := F) (p := p) (q := q) mode := by
  intro P hN
  obtain ⟨hca, hlast, haux⟩ := C03.caHyps_rsParams mode P
  have hU := C02.uHyps_rsParams P
  have hPad := C08.rsParams_padHyps P
  exact ⟨fun l hl => ⟨C01.level_inj _ hN (P.rsLevels l hl), hU.1 l hl, hPad.1 l hl, hca l hl⟩,
    hlast, C01.aux_inj _ hN P.rsAux, hU.2, hPad.2, haux⟩

/-- `CodeHyps` on every RS bundle (normalizers from F04) -/
theorem codeHyps_rs (mode : G4Mode) (P : RSParams F p q) :
    CodeHyps (rsFam P.field.β) P.shape (caOf mode) P.shape.aux.n2 :=
  rs_discharge mode P (F04.rs_normalizers P)

/-- the frozen S06 target at the slot producers on every RS bundle, with the C07 decoder slot —
premises discharged (stated with the premises applied) -/
theorem target_rs (mode : G4Mode) (P : RSParams F p q) (idx : SparseIndex F p q)
    (prover : ProverFn F p q P.shape) :
    ∃ hterm : TerminalLaw (mkIOP prover (P01.verifier P.toParams.code idx.denote)) idx.denote.Sat
        (DB P.toParams.code (C07.decColRS P))
        (chainBad (R00.chain idx.denote P.toParams.code (P01.verifier P.toParams.code idx.denote)))
        (roundsOf_pos p q P.shape),
      knowledgeWithFor
        (mkModel P.toParams idx prover (P01.verifier P.toParams.code idx.denote)
          (G06R2.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape))
        Unit (EB P.toParams.code (C07.decColRS P) prover (P01.verifier P.toParams.code idx.denote))
        (nativeState (mkIOP prover (P01.verifier P.toParams.code idx.denote)) idx.denote.Sat
          (DB P.toParams.code (C07.decColRS P))
          (chainBad (R00.chain idx.denote P.toParams.code (P01.verifier P.toParams.code idx.denote)))
          (roundsOf_pos p q P.shape) hterm) :=
  target P.toParams idx (C07.decColRS P) prover (caOf mode) P.shape.aux.n2 (codeHyps_rs mode P)
    (C07.c07_target P)

/-- contract `knowledgeFor` of `P05.bizookModel` on every RS bundle, unconditionally -/
theorem knowledgeFor_rs (mode : G4Mode) (P : RSParams F p q) (idx : SparseIndex F p q) :
    Zook.Char2.Capstone.Generic.Targets.knowledgeFor (P05.bizookModel P.toParams idx mode) :=
  knowledgeFor_model_mode P.toParams idx (C07.decColRS P) mode (codeHyps_rs mode P)
    (C07.c07_target P)

end RS

section GF128
/-- the same `DecidableEq` instance P05 uses for `bizookModel128` -/
noncomputable local instance : DecidableEq Field128 := Classical.decEq _

/-- GF(2^128): contract KS of `P05.bizookModel128` for every RS bundle and G-4 mode, with the
explicit ledger `declaredLedger (caOf mode) n2 q P.shape`, unconditionally -/
theorem knowledgeSound_128 {p q : ℕ} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q)
    (mode : G4Mode) :
    letI := (P05.bizookModel128 P idx mode).randomFinite
    letI := (P05.bizookModel128 P idx mode).randomNonempty
    letI := (P05.bizookModel128 P idx mode).relationDecidable
    (P05.bizookModel128 P idx mode).protocol.KnowledgeSound idx.denote.Sat
      (G06R2.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape) :=
  knowledgeSound_model P.toParams idx (C07.decColRS P) (caOf mode) P.shape.aux.n2
    (codeHyps_rs mode P) (C07.c07_target P)

/-- `knowledgeFor (P05.bizookModel128 P idx mode)` for every RS bundle -/
theorem knowledgeFor_128 {p q : ℕ} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q)
    (mode : G4Mode) :
    Zook.Char2.Capstone.Generic.Targets.knowledgeFor (P05.bizookModel128 P idx mode) :=
  knowledgeSound_128 P idx mode

/-- the SM-R profile bundle `rsParams20` (`p = 64`, `q = 2^20 - 64`) over GF(2^128) -/
theorem knowledgeFor_128_rsParams20 (idx : SparseIndex Field128 64 (2 ^ 20 - 64)) (mode : G4Mode) :
    Zook.Char2.Capstone.Generic.Targets.knowledgeFor
      (P05.bizookModel128 G06R2.Profiles.rsParams20 idx mode) :=
  knowledgeFor_128 _ idx mode

end GF128

end Zook.Char2.Capstone.S06
