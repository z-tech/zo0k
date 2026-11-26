import Bizook.Capstone.Work.H04

/-! H04 frozen check (TargetsRev2 rev 7, sha256 f892871d…). Each `example` restates a FROZEN type
with the integrated producer definitions written out INLINE (no H04 slot names) and closes it with
a delivered H04 theorem.

1. `G06R2.H04.Target mode` at the integrated slot families, both modes.
2. The frozen body unfolded BY HAND (exactly the three frozen premises).
3. Non-vacuity: every frozen premise at `V04.rsParams mode k hk` (from `V04.h04_premises`), and the
   body with no premise at the exhibited profiles.
4. Paper form: the P05 named model `bizookModel128` IS the frozen H04 model (`rfl`), and the
   named-model corollary. -/

open IOPContract Bizook.Bsm2 G06R2

#check @G06R2.H04.Target

noncomputable local instance : DecidableEq Bizook.Capstone.Field128 := Classical.decEq _

open Bizook.Capstone in
/-- 1. the frozen target, slot families written inline -/
example (mode : G4Mode) :
    G06R2.H04.Target mode
      (fun P idx => Bizook.Capstone.P00.prover P.toParams.code idx.denote)
      (fun P idx => Bizook.Capstone.P01.verifier P.toParams.code idx.denote)
      (fun P => C07.decColRS P)
      (fun P idx => Bizook.Capstone.R00.chain idx.denote P.toParams.code
        (Bizook.Capstone.P01.verifier P.toParams.code idx.denote))
      (fun P idx => Bizook.Capstone.M02.psi P.toParams.code idx.denote)
      (fun _ _ => Bizook.Capstone.M02.canon) :=
  Bizook.Capstone.H04.target mode

open Bizook.Capstone in
example : G06R2.H04.Target .factor1
      (fun P idx => Bizook.Capstone.P00.prover P.toParams.code idx.denote)
      (fun P idx => Bizook.Capstone.P01.verifier P.toParams.code idx.denote)
      (fun P => C07.decColRS P)
      (fun P idx => Bizook.Capstone.R00.chain idx.denote P.toParams.code
        (Bizook.Capstone.P01.verifier P.toParams.code idx.denote))
      (fun P idx => Bizook.Capstone.M02.psi P.toParams.code idx.denote)
      (fun _ _ => Bizook.Capstone.M02.canon) ∧
    G06R2.H04.Target .columnUnion
      (fun P idx => Bizook.Capstone.P00.prover P.toParams.code idx.denote)
      (fun P idx => Bizook.Capstone.P01.verifier P.toParams.code idx.denote)
      (fun P => C07.decColRS P)
      (fun P idx => Bizook.Capstone.R00.chain idx.denote P.toParams.code
        (Bizook.Capstone.P01.verifier P.toParams.code idx.denote))
      (fun P idx => Bizook.Capstone.M02.psi P.toParams.code idx.denote)
      (fun _ _ => Bizook.Capstone.M02.canon) :=
  ⟨Bizook.Capstone.H04.target .factor1, Bizook.Capstone.H04.target .columnUnion⟩

open Bizook.Capstone in
/-- 2. the frozen body unfolded BY HAND: premises exactly `p+q ≤ 2^24`, budget `2^-100`,
`V03.budgetHyp`; conclusions capstone ∧ named extractor ∧ named simulator -/
example (mode : G4Mode) : ∀ (p q : ℕ) (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q),
    p + q ≤ 2 ^ 24 → P.knowledgeBudget = 1 / 2 ^ 100 →
    V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams →
    Targets.capstoneFor (cs := idx.denote)
      (mkModel P.toParams idx (P00.prover P.toParams.code idx.denote)
        (P01.verifier P.toParams.code idx.denote)
        (declaredLedger (caOf mode) P.shape.aux.n2 q P.shape)) ∧
    (∃ hterm, knowledgeWithFor
       (mkModel P.toParams idx (P00.prover P.toParams.code idx.denote)
         (P01.verifier P.toParams.code idx.denote)
         (declaredLedger (caOf mode) P.shape.aux.n2 q P.shape)) Unit
       (EB (rsFam P.field.β) (C07.decColRS P) (P00.prover P.toParams.code idx.denote)
         (P01.verifier P.toParams.code idx.denote))
       (nativeState (mkIOP (P00.prover P.toParams.code idx.denote)
           (P01.verifier P.toParams.code idx.denote)) idx.denote.Sat
         (DB (rsFam P.field.β) (C07.decColRS P))
         (chainBad (R00.chain idx.denote P.toParams.code (P01.verifier P.toParams.code idx.denote)))
         (roundsOf_pos p q P.shape) hterm)) ∧
    privacyWithFor
      (mkModel P.toParams idx (P00.prover P.toParams.code idx.denote)
        (P01.verifier P.toParams.code idx.denote)
        (declaredLedger (caOf mode) P.shape.aux.n2 q P.shape))
      (Chals Field128 p q P.shape × SimCoins Field128 (ell p q) P.shape)
      (M03.simOf (P01.verifier P.toParams.code idx.denote) (M02.psi P.toParams.code idx.denote)
        M02.canon) :=
  Bizook.Capstone.H04.target mode

open Bizook.Capstone in
/-- 3a. every frozen premise holds at the exhibited bundle (both modes, k ∈ {16,19,20,23,24}) -/
example (mode : G4Mode) (k : ℕ) (hk : k ∈ RS.smrExps) :
    64 + (2 ^ k - 64) ≤ 2 ^ 24 ∧ (V04.rsParams mode k hk).knowledgeBudget = 1 / 2 ^ 100 ∧
      V03.budgetHyp (caOf mode) (V04.rsParams mode k hk).shape.aux.n2
        (V04.rsParams mode k hk).toParams :=
  V04.h04_premises mode k hk

open Bizook.Capstone in
/-- 3b. the exhibited profile set is exactly {16,19,20,23,24}; N = 2^20 instance, both modes -/
example : RS.smrExps = [16, 19, 20, 23, 24] := rfl

open Bizook.Capstone in
example (idx : SparseIndex Field128 64 (2 ^ 20 - 64)) :
    Targets.capstoneFor (cs := idx.denote)
        (P05.bizookModel128 (V04.rsParams .factor1 20 (by decide)) idx .factor1) ∧
      Targets.capstoneFor (cs := idx.denote)
        (P05.bizookModel128 (V04.rsParams .columnUnion 20 (by decide)) idx .columnUnion) :=
  ⟨(H04.corollary_profile .factor1 20 _ idx).1, (H04.corollary_profile .columnUnion 20 _ idx).1⟩

open Bizook.Capstone in
/-- 4. the P05 named model is the frozen H04 model (rfl), so the paper corollary is the frozen body -/
example {p q : ℕ} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q) (mode : G4Mode) :
    P05.bizookModel128 P idx mode =
      mkModel P.toParams idx (P00.prover P.toParams.code idx.denote)
        (P01.verifier P.toParams.code idx.denote)
        (declaredLedger (caOf mode) P.shape.aux.n2 q P.shape) := rfl

open Bizook.Capstone in
example {p q : ℕ} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q) :
    P05.bizookSim P.toParams idx =
      M03.simOf (P01.verifier P.toParams.code idx.denote) (M02.psi P.toParams.code idx.denote)
        M02.canon := rfl
