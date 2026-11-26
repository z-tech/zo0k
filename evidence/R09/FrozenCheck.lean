import Bizook.Capstone.Work.R09

/-! Frozen-target check for R09 (TargetsRev2, current on disk). Empty output = success. -/

example {F : Type} [Field F] [Fintype F] {p q : ℕ}
    (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (l0 : Bizook.Bsm2.LevelShape) :
    G06R2.R09.Target cs l0 :=
  Bizook.Capstone.R09.target cs l0

-- The frozen statement, unfolded verbatim (classical `decide`, as in the frozen `open Classical in`).
open Classical in
example {F : Type} [Field F] [Fintype F] {p q : ℕ}
    (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (l0 : Bizook.Bsm2.LevelShape)
    (x : Fin p → F) (V : Fin l0.m → Fin l0.K → F) (h : ¬ cs.Sat x (Bizook.Bsm2.wpart l0 q V)) :
    IOPContract.prob (fun τ : Fin (Bizook.Bsm2.ell p q) → F =>
        decide (G06R2.C1leaf cs x (Bizook.Bsm2.wpart l0 q V) τ))
      ≤ (Bizook.Bsm2.ell p q : ℚ) / Fintype.card F :=
  Bizook.Capstone.R09.target cs l0 x V h

/-- `Sat` is the ORIGINAL square public+private relation, public block = the statement `x`. -/
example {F : Type} [Field F] {p q : ℕ} (cs : Bizook.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (w : Fin q → F) :
    cs.Sat x w ↔ ∀ i : Fin p ⊕ Fin q,
      (cs.A.mulVec (Sum.elim x w)) i * (cs.B.mulVec (Sum.elim x w)) i = (cs.C.mulVec (Sum.elim x w)) i :=
  Iff.rfl

/-- Non-vacuity of the premise: over `ZMod 2` with `p = 0`, `q = 1` and the one-row system
`0 · 0 = w₀` (`A = B = 0`, `C = 1`), any witness with `w₀ ≠ 0` (e.g. `w₀ = 1`) is unsatisfied. -/
example : ¬ (show Bizook.Capstone.Generic.ConstraintSystem (ZMod 2) 0 1 from
    ⟨0, 0, 1⟩).Sat (fun i => Fin.elim0 i) (fun _ => (1 : ZMod 2)) := by
  intro h
  have := h (Sum.inr 0)
  simp [Matrix.mulVec, dotProduct] at this
