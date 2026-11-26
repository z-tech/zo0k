import Zook.Char2.Capstone.Work.H00

/-!
# H04 — the GF(2^128) corollary of the Zook.Char2 capstone (RS instance)

Frozen target `G06R2.H04.Target mode prover verifier decCol C Psi canon`
(`Zook.Char2/Capstone/TargetsRev2.lean`, rev 7): for all `p q`, `P : RSParams Field128 p q` and sparse
index `idx`,

  `p + q ≤ 2^24 → P.knowledgeBudget = 1/2^100 → V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams →
     Targets.capstoneFor (mkModel P.toParams idx (prover P idx) (verifier P idx) κ) ∧
     (∃ hterm, knowledgeWithFor (mkModel …) Unit (EB (rsFam P.field.β) (decCol P) …) (nativeState …)) ∧
     privacyWithFor (mkModel …) (Chals × SimCoins) (M03.simOf (verifier P idx) (Psi P idx) (canon P idx))`

with `κ := declaredLedger (caOf mode) P.shape.aux.n2 q P.shape`.

Delivered at the INTEGRATED slot families (`slot*` below, all `abbrev`s of producer definitions):
`prover P idx := P00.prover P.toParams.code idx.denote`, `verifier P idx := P01.verifier …`,
`decCol P := C07.decColRS P`, `C P idx := R00.chain idx.denote P.toParams.code (verifier P idx)`,
`Psi P idx := M02.psi P.toParams.code idx.denote`, `canon _ _ := M02.canon`.

**Hypotheses: exactly the frozen three.** Two of them (`p + q ≤ 2^24`, budget `2^-100`) are not
used by the proof (the RS H00 bundle holds without them); the numeric `V03.budgetHyp` is used for
`BoundsValid` only. `CodeHyps` (S06.codeHyps_rs) and `C07.DC` (C07.c07_target) are discharged
inside H00.rs, not premises.

**Deliverables.**
* `target mode` : the frozen `H04.Target` at the integrated slot families (both G-4 modes).
* `body` : its body as a named theorem at one `P idx` (same three premises).
* `profile mode k hk idx` : the body at the V04 exhibited GF(2^128) RS bundle
  `V04.rsParams mode k hk` (`p = 64`, `q = 2^k − 64`, `k ∈ {16,19,20,23,24}`), NO premise left
  (all three frozen premises from `V04.h04_premises`).
* `corollary_bizookModel128` / `corollary_profile` : the same three conjuncts stated at the P05
  named model `P05.bizookModel128 P idx mode` with the named extractor `EB` and the named simulator
  `P05.bizookSim` (the paper's form).

Pure specialization of integrated H00 (`H00.rs`) and V04 (`h04_premises`). No `sorry`, `admit`,
`axiom` or `native_decide`; no hypothesis is introduced.
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2

namespace Zook.Char2.Capstone.H04
open Zook.Char2.Capstone

/-- the same `DecidableEq Field128` instance the frozen `H04` namespace, P05, H00 and V04 use -/
noncomputable local instance : DecidableEq Field128 := Classical.decEq _

/-! ## 1. The integrated slot families (producer definitions, over `RSParams Field128`) -/

/-- prover slot family (P00): the honest prover at the RS code family `P.toParams.code` -/
noncomputable abbrev slotProver {p q : ℕ} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q) :
    ProverFn Field128 p q P.shape :=
  Zook.Char2.Capstone.P00.prover P.toParams.code idx.denote

/-- verifier slot family (P01): the total Query verifier -/
noncomputable abbrev slotVerifier {p q : ℕ} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q) :
    QueryFn Field128 p q P.shape :=
  Zook.Char2.Capstone.P01.verifier P.toParams.code idx.denote

/-- decoder slot family (C07): the explicit Berlekamp–Welch column decoder -/
noncomputable abbrev slotDecCol {p q : ℕ} (P : RSParams Field128 p q) :
    ColDecoder Field128 P.shape.level0.n P.shape.level0.K :=
  C07.decColRS P

/-- claim-chain slot family (R00) -/
noncomputable abbrev slotC {p q : ℕ} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q) :
    ClaimFamily Field128 p q P.shape :=
  Zook.Char2.Capstone.R00.chain idx.denote P.toParams.code (slotVerifier P idx)

/-- `Ψ` slot family (M02) -/
noncomputable abbrev slotPsi {p q : ℕ} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q) :
    M02.PsiFn Field128 p q P.shape :=
  Zook.Char2.Capstone.M02.psi P.toParams.code idx.denote

/-- `canon` slot family (M02) -/
noncomputable abbrev slotCanon {p q : ℕ} (P : RSParams Field128 p q) (_idx : SparseIndex Field128 p q) :
    M02.CanonFn Field128 p q P.shape :=
  Zook.Char2.Capstone.M02.canon

/-! ## 2. The frozen target -/

/-- **H04 body** at one RS bundle and index (the three frozen premises, the three conclusions) -/
theorem body (mode : G4Mode) {p q : ℕ} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q)
    (_hN : p + q ≤ 2 ^ 24) (_hBud : P.knowledgeBudget = 1 / 2 ^ 100)
    (hB : V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams) :
    Zook.Char2.Capstone.Targets.capstoneFor (cs := idx.denote)
        (mkModel P.toParams idx (slotProver P idx) (slotVerifier P idx)
          (declaredLedger (caOf mode) P.shape.aux.n2 q P.shape)) ∧
      (∃ hterm, knowledgeWithFor
        (mkModel P.toParams idx (slotProver P idx) (slotVerifier P idx)
          (declaredLedger (caOf mode) P.shape.aux.n2 q P.shape)) Unit
        (EB (rsFam P.field.β) (slotDecCol P) (slotProver P idx) (slotVerifier P idx))
        (nativeState (mkIOP (slotProver P idx) (slotVerifier P idx)) idx.denote.Sat
          (DB (rsFam P.field.β) (slotDecCol P)) (chainBad (slotC P idx))
          (roundsOf_pos p q P.shape) hterm)) ∧
      privacyWithFor
        (mkModel P.toParams idx (slotProver P idx) (slotVerifier P idx)
          (declaredLedger (caOf mode) P.shape.aux.n2 q P.shape))
        (Chals Field128 p q P.shape × SimCoins Field128 (ell p q) P.shape)
        (M03.simOf (slotVerifier P idx) (slotPsi P idx) (slotCanon P idx)) :=
  Zook.Char2.Capstone.H00.rs mode P idx hB

/-- **H04 (frozen `G06R2.H04.Target`, rev 7)** at the integrated slot families, both G-4 modes.
Premises: exactly the frozen `p + q ≤ 2^24`, `P.knowledgeBudget = 1/2^100`, `V03.budgetHyp`. -/
theorem target (mode : G4Mode) :
    G06R2.H04.Target mode (fun P idx => slotProver P idx) (fun P idx => slotVerifier P idx)
      (fun P => slotDecCol P) (fun P idx => slotC P idx) (fun P idx => slotPsi P idx)
      (fun P idx => slotCanon P idx) :=
  fun _ _ P idx hN hBud hB => body mode P idx hN hBud hB

/-! ## 3. Non-vacuity: the exhibited GF(2^128) SM-R profiles, NO premise -/

/-- **H04 at every V04 exhibited profile** (`p = 64`, `q = 2^k − 64`, `k ∈ {16,19,20,23,24}`,
both G-4 modes, Q4 reading (A), budget `2^-100`): the three conclusions with NO hypothesis; the
three frozen premises are `V04.h04_premises` -/
theorem profile (mode : G4Mode) (k : ℕ) (hk : k ∈ RS.smrExps)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    Zook.Char2.Capstone.Targets.capstoneFor (cs := idx.denote)
        (mkModel (V04.rsParams mode k hk).toParams idx
          (slotProver (V04.rsParams mode k hk) idx) (slotVerifier (V04.rsParams mode k hk) idx)
          (declaredLedger (caOf mode) (V04.rsParams mode k hk).shape.aux.n2 (2 ^ k - 64)
            (V04.rsParams mode k hk).shape)) ∧
      (∃ hterm, knowledgeWithFor
        (mkModel (V04.rsParams mode k hk).toParams idx
          (slotProver (V04.rsParams mode k hk) idx) (slotVerifier (V04.rsParams mode k hk) idx)
          (declaredLedger (caOf mode) (V04.rsParams mode k hk).shape.aux.n2 (2 ^ k - 64)
            (V04.rsParams mode k hk).shape)) Unit
        (EB (rsFam (V04.rsParams mode k hk).field.β) (slotDecCol (V04.rsParams mode k hk))
          (slotProver (V04.rsParams mode k hk) idx) (slotVerifier (V04.rsParams mode k hk) idx))
        (nativeState (mkIOP (slotProver (V04.rsParams mode k hk) idx)
            (slotVerifier (V04.rsParams mode k hk) idx)) idx.denote.Sat
          (DB (rsFam (V04.rsParams mode k hk).field.β) (slotDecCol (V04.rsParams mode k hk)))
          (chainBad (slotC (V04.rsParams mode k hk) idx))
          (roundsOf_pos 64 (2 ^ k - 64) (V04.rsParams mode k hk).shape) hterm)) ∧
      privacyWithFor
        (mkModel (V04.rsParams mode k hk).toParams idx
          (slotProver (V04.rsParams mode k hk) idx) (slotVerifier (V04.rsParams mode k hk) idx)
          (declaredLedger (caOf mode) (V04.rsParams mode k hk).shape.aux.n2 (2 ^ k - 64)
            (V04.rsParams mode k hk).shape))
        (Chals Field128 64 (2 ^ k - 64) (V04.rsParams mode k hk).shape ×
          SimCoins Field128 (ell 64 (2 ^ k - 64)) (V04.rsParams mode k hk).shape)
        (M03.simOf (slotVerifier (V04.rsParams mode k hk) idx) (slotPsi (V04.rsParams mode k hk) idx)
          (slotCanon (V04.rsParams mode k hk) idx)) :=
  have h := V04.h04_premises mode k hk
  target mode 64 (2 ^ k - 64) (V04.rsParams mode k hk) idx h.1 h.2.1 h.2.2

/-! ## 4. Paper form: the P05 named model `bizookModel128`, named extractor, named simulator -/

/-- **GF(2^128) corollary, named-model form.** For every RS bundle over GF(2^128) with
`p + q ≤ 2^24`, budget `2^-100` and the numeric `V03.budgetHyp`: the named model
`P05.bizookModel128 P idx mode` satisfies the contract capstone (GF(2^128) `Targets.capstoneFor`),
knowledge soundness with the named straight-line extractor `E_B` (Unit extractor coins, native
state function), and HVZK (error 0) with the named simulator `P05.bizookSim`. -/
theorem corollary_bizookModel128 (mode : G4Mode) {p q : ℕ} (P : RSParams Field128 p q)
    (idx : SparseIndex Field128 p q)
    (hN : p + q ≤ 2 ^ 24) (hBud : P.knowledgeBudget = 1 / 2 ^ 100)
    (hB : V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams) :
    Zook.Char2.Capstone.Targets.capstoneFor (cs := idx.denote) (P05.bizookModel128 P idx mode) ∧
      (∃ hterm, knowledgeWithFor (P05.bizookModel128 P idx mode) Unit
        (EB (rsFam P.field.β) (C07.decColRS P) (P05.bizookProver P.toParams idx)
          (P05.bizookVerifier P.toParams idx))
        (nativeState (P05.bizookIOP P.toParams idx) idx.denote.Sat
          (DB (rsFam P.field.β) (C07.decColRS P)) (chainBad (P05.bizookChain P.toParams idx))
          (roundsOf_pos p q P.shape) hterm)) ∧
      privacyWithFor (P05.bizookModel128 P idx mode)
        (Chals Field128 p q P.shape × SimCoins Field128 (ell p q) P.shape)
        (P05.bizookSim P.toParams idx) :=
  body mode P idx hN hBud hB

/-- **GF(2^128) corollary at the exhibited profiles, NO hypothesis** (named-model form) -/
theorem corollary_profile (mode : G4Mode) (k : ℕ) (hk : k ∈ RS.smrExps)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    Zook.Char2.Capstone.Targets.capstoneFor (cs := idx.denote)
        (P05.bizookModel128 (V04.rsParams mode k hk) idx mode) ∧
      (∃ hterm, knowledgeWithFor (P05.bizookModel128 (V04.rsParams mode k hk) idx mode) Unit
        (EB (rsFam (V04.rsParams mode k hk).field.β) (C07.decColRS (V04.rsParams mode k hk))
          (P05.bizookProver (V04.rsParams mode k hk).toParams idx)
          (P05.bizookVerifier (V04.rsParams mode k hk).toParams idx))
        (nativeState (P05.bizookIOP (V04.rsParams mode k hk).toParams idx) idx.denote.Sat
          (DB (rsFam (V04.rsParams mode k hk).field.β) (C07.decColRS (V04.rsParams mode k hk)))
          (chainBad (P05.bizookChain (V04.rsParams mode k hk).toParams idx))
          (roundsOf_pos 64 (2 ^ k - 64) (V04.rsParams mode k hk).shape) hterm)) ∧
      privacyWithFor (P05.bizookModel128 (V04.rsParams mode k hk) idx mode)
        (Chals Field128 64 (2 ^ k - 64) (V04.rsParams mode k hk).shape ×
          SimCoins Field128 (ell 64 (2 ^ k - 64)) (V04.rsParams mode k hk).shape)
        (P05.bizookSim (V04.rsParams mode k hk).toParams idx) :=
  have h := V04.h04_premises mode k hk
  corollary_bizookModel128 mode (V04.rsParams mode k hk) idx h.1 h.2.1 h.2.2

/-- the capstone conjunct alone at the exhibited profiles, under the retained GF(2^128) name -/
theorem capstone_profile128 (mode : G4Mode) (k : ℕ) (hk : k ∈ RS.smrExps)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    Zook.Char2.Capstone.Targets.capstoneFor (cs := idx.denote)
      (P05.bizookModel128 (V04.rsParams mode k hk) idx mode) :=
  (corollary_profile mode k hk idx).1

end Zook.Char2.Capstone.H04
