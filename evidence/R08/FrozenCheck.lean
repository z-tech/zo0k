import Bizook.Capstone.Work.R08

/-! R08 frozen check (TargetsRev2 rev 4). Each `example` restates a FROZEN type and closes it by the
delivered R08 theorem. Empty output = success. -/

open Bizook.Bsm2 G06R2

/-- **the frozen target** `G06R2.R08.Target cs sh` (rev 4), exact elaborated binder list
`{F} → [Field F] → [Fintype F] → [DecidableEq F] → {p q} → [CharP F 2] → ConstraintSystem F p q → Shape → Prop` -/
example : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} [CharP F 2]
    (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (sh : Shape), G06R2.R08.Target cs sh :=
  fun {_} [_] [_] [_] {_ _} [_] cs sh => Bizook.Capstone.R08.target cs sh

section Components
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
variable (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (sh : Shape)

example : G06R2.R08.lam cs := Bizook.Capstone.R08.lam_holds cs

/-- `R08.lam` unfolded by hand (exact frozen body) -/
example : ∀ (pub : FrontPub F p (ell p q)) (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F)
    (aux : F × F × F × F),
    Qfront (ell p q) pub.ε pub.τ (rowTable cs pub.x w .A) (rowTable cs pub.x w .B) (rowTable cs pub.x w .C)
      M pub.α ≠ pub.R →
      IOPContract.prob (fun L : F => decide (PhiLam cs { pub with lam := L } w M aux = 0)) ≤
        2 / (Fintype.card F : ℚ) :=
  Bizook.Capstone.R08.lam_holds cs

example : G06R2.R08.eta cs sh := Bizook.Capstone.R08.eta_holds cs sh

/-- `R08.eta` unfolded by hand (exact frozen body) -/
example : Level0Adm (N1 p q) sh.level0 → ∀ (pub : FrontPub F p (ell p q))
    (f1 : Fin sh.level0.m → Fin sh.level0.K → F) (f2 : Fin sh.K2 → F),
    PhiLam cs pub (wpart sh.level0 q f1) (frontMaskOf sh.level0 q (ell p q) f1) (auxOf sh f2) ≠ 0 →
      IOPContract.prob (fun E : F => decide (
        (∑ c, ∑ i, f1 c i * sigma1 cs { pub with η := E } sh.level0 c i) +
          (∑ i, f2 i * sigma2Init { pub with η := E } sh i) = muBatch cs { pub with η := E }))
        ≤ 2 / (Fintype.card F : ℚ) :=
  Bizook.Capstone.R08.eta_holds cs sh

/-- the frozen closure, unfolded -/
example : G06R2.R08.lam cs ∧ G06R2.R08.eta cs sh := Bizook.Capstone.R08.target cs sh

/-- non-vacuity of the λ premise: `R := Qfront(α) + 1` makes the claim before λ false -/
example (pub : FrontPub F p (ell p q)) (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F) :
    let Qα := Qfront (ell p q) pub.ε pub.τ (rowTable cs pub.x w .A) (rowTable cs pub.x w .B)
      (rowTable cs pub.x w .C) M pub.α
    Qα ≠ ({ pub with R := Qα + 1 } : FrontPub F p (ell p q)).R := by
  intro Qα h
  exact one_ne_zero (add_eq_left.mp h.symm)

end Components

/-- concrete instance: GF(2^128), for every `DecidableEq` instance -/
example [DecidableEq Bizook.Capstone.Field128] {p q : ℕ}
    (cs : Bizook.Capstone.Generic.ConstraintSystem Bizook.Capstone.Field128 p q) (sh : Shape) :
    G06R2.R08.Target cs sh :=
  Bizook.Capstone.R08.target_field128 cs sh
