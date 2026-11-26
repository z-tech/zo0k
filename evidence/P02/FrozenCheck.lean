import Bizook.Capstone.Work.P02

/-! P02 frozen check (TargetsRev2.lean rev 5). Every `example` closes the FROZEN statement with
the delivered theorem; no hypothesis beyond the frozen target's own premises. -/

open G06R2 Bizook.Bsm2

#check @G06R2.P02.Target
#check @Bizook.Capstone.P02.target
#check @Bizook.Capstone.P02.target_params

/-- the frozen target at the P00 prover slot and the R00 claim slot, EVERY verifier slot -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
    (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (verifier : QueryFn F p q sh) :
    G06R2.P02.Target cs b (Bizook.Capstone.P00.prover b cs) verifier
      (Bizook.Capstone.R00.chain cs b verifier) :=
  Bizook.Capstone.P02.target cs b verifier

/-- the same, with the frozen body restated by hand (no unfolding tricks) -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
    (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (verifier : QueryFn F p q sh) :
    Adm p q sh → UHyps b sh → ∀ x w (c : Coins F p q sh) (ρ : Chals F p q sh), cs.Sat x w →
      ∀ r (h : r ≤ roundsOf p q sh), 1 ≤ r → (r ≤ ell p q + 4 ∨ IsFoldRound (ell p q) sh r) →
        Bizook.Capstone.R00.chain cs b verifier r x
          (((mkIOP (Bizook.Capstone.P00.prover b cs) verifier).honest x w c ρ).take r h)
          (ρ.take r h) = true :=
  Bizook.Capstone.P02.target cs b verifier

/-- the H00-level instantiation `(idx.denote, P.code, P.shape)` -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : Params F p q) (idx : SparseIndex F p q) (verifier : QueryFn F p q P.shape) :
    G06R2.P02.Target idx.denote P.code (Bizook.Capstone.P00.prover P.code idx.denote) verifier
      (Bizook.Capstone.R00.chain idx.denote P.code verifier) :=
  Bizook.Capstone.P02.target_params P idx verifier

/-- concrete GF(2^8) instance with the G06 sanity slots (`paramsGeneric`, `idx0`, `verifier0`) -/
example : G06R2.P02.Target G06R2.Sanity.idx0.denote paramsGeneric.code
    (Bizook.Capstone.P00.prover paramsGeneric.code G06R2.Sanity.idx0.denote) G06R2.Sanity.verifier0
    (Bizook.Capstone.R00.chain G06R2.Sanity.idx0.denote paramsGeneric.code G06R2.Sanity.verifier0) :=
  Bizook.Capstone.P02.target _ _ _
