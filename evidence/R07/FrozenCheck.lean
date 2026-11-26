import Bizook.Capstone.Work.R07

/-! R07 frozen check: each `example` restates a FROZEN `TargetsRev2` (rev 4) type and closes it by
the delivered R07 theorem. -/

open Bizook.Bsm2 G06R2

section CharTwo
variable {F : Type} [Field F] {p q : ℕ} [CharP F 2]
  (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (sh : Shape)

example : G06R2.R07.I4 cs sh := Bizook.Capstone.R07.I4_holds cs sh
example : G06R2.R07.I5 cs := Bizook.Capstone.R07.I5_holds cs
example : G06R2.R07.comp cs sh := Bizook.Capstone.R07.comp_holds cs sh
example : G06R2.R07.stageEnd (F := F) := Bizook.Capstone.R07.stageEnd_holds
example : G06R2.R07.termHonest (F := F) := Bizook.Capstone.R07.termHonest_holds

/-- **the frozen target** `G06R2.R07.Target cs sh` -/
example : G06R2.R07.Target cs sh := Bizook.Capstone.R07.target cs sh

/-- I4, the frozen body unfolded by hand (ARBITRARY decoded `f1, f2`; frozen `σ1`, `wpart`) -/
example : Level0Adm (N1 p q) sh.level0 → ∀ (pub : FrontPub F p (ell p q))
    (f1 : Fin sh.level0.m → Fin sh.level0.K → F) (f2 : Fin sh.K2 → F),
    (∑ c, ∑ i, f1 c i * sigma1 cs pub sh.level0 c i) + (∑ i, f2 i * sigma2Init pub sh i) +
        muBatch cs pub =
      eL1 cs pub (wpart sh.level0 q f1) (auxOf sh f2) +
        pub.η * eL2 cs pub (wpart sh.level0 q f1) (auxOf sh f2) +
        pub.η ^ 2 * eL3 cs pub (wpart sh.level0 q f1) (frontMaskOf sh.level0 q (ell p q) f1)
          (auxOf sh f2) :=
  Bizook.Capstone.R07.I4_holds cs sh

/-- I5, unfolded -/
example : ∀ (pub : FrontPub F p (ell p q)) (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F)
    (aux : F × F × F × F),
    eL3 cs { pub with T := aux.1 + pub.lam * zA cs pub w, U := aux.2.1 + pub.lam * zB cs pub w }
        w M aux = PhiLam cs pub w M aux :=
  Bizook.Capstone.R07.I5_holds cs
end CharTwo

/-- exact elaborated form `@G06R2.R07.Target : {F} → [Field F] → {p q} → [CharP F 2] → cs → sh → Prop` -/
example : ∀ {F : Type} [Field F] {p q : ℕ} [CharP F 2]
    (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (sh : Shape), G06R2.R07.Target cs sh :=
  fun {_} [_] {_ _} [_] cs sh => Bizook.Capstone.R07.target cs sh

/-- the frozen `C09.pair0` child, delivered as a by-product (any field) -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] : G06R2.C09.pair0 (F := F) :=
  Bizook.Capstone.R07.pair0_holds

/-- concrete instance: GF(2^128) -/
example (p q : ℕ) (cs : Bizook.Capstone.Generic.ConstraintSystem Bizook.Capstone.Field128 p q)
    (sh : Shape) : G06R2.R07.Target cs sh :=
  Bizook.Capstone.R07.target cs sh
