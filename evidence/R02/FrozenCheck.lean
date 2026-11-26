import Bizook.Capstone.Work.R02

/-! Frozen-target check for R02 (rev 3). Empty output = success. -/

example {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} :
    G06R2.R02.Target (F := F) (p := p) (q := q) :=
  Bizook.Capstone.R02.target

/-- The frozen statement, unfolded verbatim (no definitional slack in the statement itself). -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ}
    (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F)
    (h : Bizook.Capstone.R1CSIndex.residualMLE cs x (Bizook.Capstone.R1CSIndex.pow2Witness w) ≠ 0) :
    IOPContract.prob (fun τ : Fin (Bizook.Bsm2.ell p q) → F =>
        decide (MvPolynomial.eval τ
          (Bizook.Capstone.R1CSIndex.residualMLE cs x (Bizook.Capstone.R1CSIndex.pow2Witness w)) = 0))
      ≤ (Bizook.Bsm2.ell p q : ℚ) / Fintype.card F :=
  Bizook.Capstone.R02.target cs x w h

/-- Sharpness sanity (non-vacuity of the premise and tightness of the `|F|` denominator):
over `ZMod 2` with one row variable (`ℓ = 1`, e.g. `p + q = 2`), the nonzero polynomial `X 0` vanishes at exactly the one
row point `τ = 0`, so the probability is `1/2 = ℓ/|F|`; zero is a counted challenge. -/
example : IOPContract.prob (fun τ : Fin 1 → ZMod 2 => decide (MvPolynomial.eval τ
    (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) = 0)) = 1 / 2 := by
  simp only [IOPContract.prob, MvPolynomial.eval_X]
  have h1 : (Finset.univ.filter fun τ : Fin 1 → ZMod 2 => decide (τ 0 = 0) = true).card = 1 := by
    decide
  have h2 : Fintype.card (Fin 1 → ZMod 2) = 2 := by decide
  rw [h1, h2]; norm_num
