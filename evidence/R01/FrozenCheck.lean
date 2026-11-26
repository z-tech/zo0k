import Bizook.Capstone.Work.R01

/-! R01 frozen check: each `example` restates a FROZEN `TargetsRev2` (rev 3) type and closes it by
the delivered R01 theorem. -/

open Bizook.Bsm2 G06R2 Bizook.Capstone.R1CSIndex

section Generic
variable {F : Type} [Field F] {p q : ℕ}

example : G06R2.R01.satIff (F := F) (p := p) (q := q) := Bizook.Capstone.R01.satIff
example : G06R2.R01.mleAgree (F := F) (p := p) (q := q) := Bizook.Capstone.R01.mleAgree
example : G06R2.R01.rowComb (F := F) (p := p) (q := q) := Bizook.Capstone.R01.rowComb

/-- the children, unfolded by hand (exact frozen bodies) -/
example : ∀ (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F),
    cs.Sat x w ↔ residualMLE cs x (pow2Witness w) = 0 := Bizook.Capstone.R01.satIff
example : ∀ (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F)
    (M : R1CS.MatrixIdx) (α : Fin (ell p q) → F),
    mleEval (rowTable cs x w M) α = mleEval (rowTable cs x 0 M) α + ∑ i, rW cs M α i * w i :=
  Bizook.Capstone.R01.rowComb
end Generic

section CharTwo
variable {F : Type} [Field F] {p q : ℕ} [CharP F 2]

example : G06R2.R01.resTable (F := F) (p := p) (q := q) := Bizook.Capstone.R01.resTable

/-- **the frozen target** `G06R2.R01.Target` -/
example : G06R2.R01.Target (F := F) (p := p) (q := q) := Bizook.Capstone.R01.target

/-- exact elaborated form `@G06R2.R01.Target : {F} → [Field F] → {p q} → [CharP F 2] → Prop` -/
example : ∀ {F : Type} [Field F] {p q : ℕ} [CharP F 2], G06R2.R01.Target (F := F) (p := p) (q := q) :=
  fun {_} [_] {_ _} [_] => Bizook.Capstone.R01.target

/-- R00 premise shape (`C1leaf_iff_mle` hypotheses) discharged in characteristic two -/
example [Fintype F] [DecidableEq F] (cs : Bizook.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (w : Fin q → F) (τ : Fin (ell p q) → F) :
    C1leaf cs x w τ ↔
      mleEval (fun b => rowTable cs x w .A b * rowTable cs x w .B b + rowTable cs x w .C b) τ = 0 :=
  Bizook.Capstone.R00.C1leaf_iff_mle Bizook.Capstone.R01.mleAgree Bizook.Capstone.R01.resTable cs x w τ
end CharTwo

/-- concrete instance: GF(2^128) -/
example (p q : ℕ) : G06R2.R01.Target (F := Bizook.Capstone.Field128) (p := p) (q := q) :=
  Bizook.Capstone.R01.target
