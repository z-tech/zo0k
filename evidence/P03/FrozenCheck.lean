import Bizook.Capstone.Work.P03

/-! P03 frozen check against `Bizook/Capstone/TargetsRev2.lean` rev 5+ (`Adm p q sh →` first). -/

open IOPContract Bizook.Bsm2 G06R2 Bizook.Capstone

#check @G06R2.P03.Target
#check @P03.target

/-- the frozen target at the integrated slots: P00 prover, P01 verifier, R00 chain -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
    (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) :
    G06R2.P03.Target (sh := sh) cs b (P00.prover b cs) (P01.verifier b cs)
      (R00.chain cs b (P01.verifier b cs)) :=
  P03.target cs b

/-- the same with the rev-5 body restated by hand -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
    (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) :
    Adm p q sh → UHyps b sh → ∀ x w (c : Coins F p q sh) (ρ : Chals F p q sh), cs.Sat x w →
      ∀ r (h : r ≤ roundsOf p q sh), 1 ≤ r → ¬ (r ≤ ell p q + 4 ∨ IsFoldRound (ell p q) sh r) →
        R00.chain cs b (P01.verifier b cs) r x
          (((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w c ρ).take r h) (ρ.take r h) = true :=
  P03.target cs b

/-- H00 instantiation `(idx.denote, P.code, P.shape)`; `Adm` is `P.adm` -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : Params F p q) (idx : SparseIndex F p q) :
    G06R2.P03.Target (sh := P.shape) idx.denote P.code (P00.prover P.code idx.denote)
      (P01.verifier P.code idx.denote) (R00.chain idx.denote P.code (P01.verifier P.code idx.denote)) :=
  P03.target_params P idx

/-- perfect completeness of the decision bit (unfolded `r = k` case) -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : Params F p q) (idx : SparseIndex F p q) (hU : UHyps P.code P.shape) (x : Fin p → F)
    (w : Fin q → F) (c : Coins F p q P.shape) (ρ : Chals F p q P.shape) (hsat : idx.denote.Sat x w) :
    (mkIOP (P00.prover P.code idx.denote) (P01.verifier P.code idx.denote)).decision x
      ((mkIOP (P00.prover P.code idx.denote) (P01.verifier P.code idx.denote)).honest x w c ρ) ρ = true :=
  P03.decision_honest idx.denote P.code P.adm hU x w c ρ hsat

/-- P02 + P03 together cover every round `1 ≤ r ≤ k` (S01's completeness chain) -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
    (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) (hadm : Adm p q sh)
    (hU : UHyps b sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh) (ρ : Chals F p q sh)
    (hsat : cs.Sat x w) (r : ℕ) (h : r ≤ roundsOf p q sh) (h1 : 1 ≤ r) :
    R00.chain cs b (P01.verifier b cs) r x
      (((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w c ρ).take r h) (ρ.take r h) = true := by
  by_cases hr : r ≤ ell p q + 4 ∨ IsFoldRound (ell p q) sh r
  · exact P02.target cs b (P01.verifier b cs) hadm hU x w c ρ hsat r h h1 hr
  · exact P03.target cs b hadm hU x w c ρ hsat r h h1 hr

/-! Regression control: the rev-4 body (no `Adm`) is false, at a non-admissible shape. -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (cs : Bizook.Capstone.Generic.ConstraintSystem F 0 0) (verifier : QueryFn F 0 0 P03.Control.shE) :
    ¬ P03.Control.preP03 cs (P03.Control.idCode (F := F)) (P00.prover P03.Control.idCode cs) verifier
        (R00.chain cs P03.Control.idCode verifier) :=
  P03.Control.p03_preRepair_false cs verifier
example (p q : ℕ) : ¬ Adm p q P03.Control.shE := P03.Control.shE_not_adm p q
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
    (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) (C : ClaimFamily F p q sh) :
    G06R2.P03.Target cs b prover verifier C ↔ (Adm p q sh → P03.Control.preP03 cs b prover verifier C) :=
  P03.Control.target_iff_pre cs b prover verifier C
