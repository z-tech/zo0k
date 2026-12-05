import Zook.Char2.Capstone.Work.V04
import Zook.Char2.Capstone.Work.H00

/-! Specialize the single certified protocol to the concrete field and profiles. -/

open IOPContract Zook.Char2.Bsm2 G06R2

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

private abbrev CertifiedAt {p q : ℕ} (mode : G4Mode) (P : RSParams Field128 p q)
    (idx : SparseIndex Field128 p q) :=
  H00.Certified P.toParams idx (C07.decColRS P) (caOf mode) P.shape.aux.n2

theorem body (mode : G4Mode) {p q : ℕ} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q)
    (_hN : p + q ≤ 2 ^ 24) (_hBud : P.knowledgeBudget = 1 / 2 ^ 100)
    (budget : V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams) : CertifiedAt mode P idx :=
  H00.rs mode P idx budget

/-- **H04 (frozen `G06R2.H04.Target`, rev 7)** at the integrated slot families, both G-4 modes.
Premises: exactly the frozen `p + q ≤ 2^24`, `P.knowledgeBudget = 1/2^100`, `V03.budgetHyp`. -/
theorem target (mode : G4Mode) :
    G06R2.H04.Target mode (fun P idx => slotProver P idx) (fun P idx => slotVerifier P idx)
      (fun P => slotDecCol P) (fun P idx => slotC P idx) (fun P idx => slotPsi P idx)
      (fun P idx => slotCanon P idx) :=
  fun _ _ P idx hN hBud hB => body mode P idx hN hBud hB

theorem profile (mode : G4Mode) (k : ℕ) (hk : k ∈ RS.smrExps)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) : CertifiedAt mode (V04.rsParams mode k hk) idx :=
  H00.rs mode _ idx (V04.h04_premises mode k hk).2.2

alias corollary_zookModel128 := body
alias corollary_profile := profile

/-- the capstone conjunct alone at the exhibited profiles, under the retained GF(2^128) name -/
theorem capstone_profile128 (mode : G4Mode) (k : ℕ) (hk : k ∈ RS.smrExps)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    Zook.Char2.Capstone.Targets.capstoneFor (cs := idx.denote)
      (P05.zookModel128 (V04.rsParams mode k hk) idx mode) :=
  (corollary_profile mode k hk idx).1

end Zook.Char2.Capstone.H04
