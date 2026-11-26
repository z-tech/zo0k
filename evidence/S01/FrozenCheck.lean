import Bizook.Capstone.Work.S01

/-! S01 frozen check against `Bizook/Capstone/TargetsRev2.lean` (rev 7). -/

open IOPContract Bizook.Bsm2 G06R2

#check @G06R2.S01.Target
#check @Bizook.Capstone.S01.target

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- the frozen S01 target at the P00/P01 slots, every ledger -/
example (P : Params F p q) (idx : SparseIndex F p q) (κ : Ledger F p) :
    G06R2.S01.Target P idx (Bizook.Capstone.P00.prover P.code idx.denote)
      (Bizook.Capstone.P01.verifier P.code idx.denote) κ :=
  Bizook.Capstone.S01.target P idx κ

/-- the same, with the frozen body restated by hand -/
example (P : Params F p q) (idx : SparseIndex F p q) (κ : Ledger F p) :
    Bizook.Capstone.Generic.Targets.completenessFor
      (mkModel P idx (Bizook.Capstone.P00.prover P.code idx.denote)
        (Bizook.Capstone.P01.verifier P.code idx.denote) κ) :=
  Bizook.Capstone.S01.target P idx κ

/-- the contract form, unfolded: Pr over (coins, challenges) of acceptance is exactly 1 -/
example (P : Params F p q) (idx : SparseIndex F p q) (κ : Ledger F p) (x : Fin p → F)
    (w : Fin q → F) (hsat : idx.denote.Sat x w) :
    prob (fun cρ : Coins F p q P.shape × Chals F p q P.shape =>
      (mkIOP (Bizook.Capstone.P00.prover P.code idx.denote)
          (Bizook.Capstone.P01.verifier P.code idx.denote)).decision x
        ((mkIOP (Bizook.Capstone.P00.prover P.code idx.denote)
          (Bizook.Capstone.P01.verifier P.code idx.denote)).honest x w cρ.1 cρ.2) cρ.2) = 1 :=
  Bizook.Capstone.S01.target P idx κ x w hsat

/-- at the P05 named slots, and for the named models -/
example (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    G06R2.S01.Target P idx (Bizook.Capstone.P05.bizookProver P idx)
      (Bizook.Capstone.P05.bizookVerifier P idx) (Bizook.Capstone.P05.bizookLedger P mode) :=
  Bizook.Capstone.S01.target_named P idx mode

example (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    Bizook.Capstone.Generic.Targets.completenessFor (Bizook.Capstone.P05.bizookModel P idx mode) :=
  (Bizook.Capstone.P05.s01_iff P idx mode).1 (Bizook.Capstone.S01.target P idx _)

example (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    Bizook.Capstone.Generic.Targets.completenessFor (Bizook.Capstone.P05.bizookModelCA P idx ca ca2) :=
  Bizook.Capstone.S01.target P idx _

/-- RS bundles: no code hypothesis is needed, but the target also holds alongside C02's UHyps -/
example (P : RSParams F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    G06R2.UHyps (rsFam P.field.β) P.shape ∧
      Bizook.Capstone.Generic.Targets.completenessFor
        (Bizook.Capstone.P05.bizookModel P.toParams idx mode) :=
  ⟨Bizook.Capstone.C02.uHyps_rsParams P, Bizook.Capstone.S01.completeness_bizookModel _ idx mode⟩
end

#check @Bizook.Capstone.S01.completeness_bizookModel128
