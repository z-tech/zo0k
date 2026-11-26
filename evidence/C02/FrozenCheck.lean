import Bizook.Capstone.Work.C02

/-! C02 frozen-type check against `Bizook/Capstone/TargetsRev2.lean` (rev 3, explicit
`[CharP F 2]` on RS.C02). Each frozen target is stated by name (and once unfolded by hand) and
closed with the delivered theorem. -/

open Bizook.Bsm2

-- generic C02.Target by name (frozen signature: {F} [Field F] [DecidableEq F])
example {F : Type} [Field F] [DecidableEq F] : G06R2.C02.Target (F := F) :=
  Bizook.Capstone.C02.c02

-- in the CardTargets section context (extra instances are harmless)
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] : G06R2.C02.Target (F := F) :=
  Bizook.Capstone.C02.c02

-- generic, unfolded by hand
example {F : Type} [Field F] [DecidableEq F] :
    (∀ (cf : CodeFam F) (l : LevelShape) (w : ℕ) (v : Fin w → Fin l.K → F) (y : Fin l.n → Fin w → F),
      (levelCode cf l).Close w v y ↔ Close cf l.n l.K w l.rad v y) ∧
    (∀ (L : LevelCode F), L.U → ∀ (w : ℕ) (v v' : Fin w → Fin L.K → F) y,
      L.Close w v y → L.Close w v' y → v = v') ∧
    (∀ (cf : CodeFam F) (n : ℕ+) (K rad : ℕ), (G06R2.codeAt cf n K rad).U → ∀ (m : ℕ) y,
      (∀ v, Close cf n K m rad v y → decSpec cf n K m rad y = some v) ∧
      (decSpec cf n K m rad y = none → ∀ v, ¬ Close cf n K m rad v y)) ∧
    (∀ (L : LevelCode F), L.U → L.Inj) :=
  Bizook.Capstone.C02.c02

-- RS.C02 by name (frozen signature: {F} [Field F] [DecidableEq F] [CharP F 2] β e)
example {F : Type} [Field F] [DecidableEq F] [CharP F 2] (β : ℕ → F) (e : ℕ) :
    G06R2.RS.C02 β e := Bizook.Capstone.C02.rs_c02 β e

-- in the RS section context
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (β : ℕ → F) (e : ℕ) :
    G06R2.RS.C02 β e := Bizook.Capstone.C02.rs_c02 β e

-- RS.C02 unfolded by hand
example {F : Type} [Field F] [DecidableEq F] [CharP F 2] (β : ℕ → F) (e : ℕ) :
    G06R2.Normalizers β e → (∀ l, RSLevel e l → (levelCode (rsFam β) l).U) ∧
      (∀ sh : Shape, RSAux e sh → (auxCode (rsFam β) sh).U) :=
  Bizook.Capstone.C02.rs_c02 β e

-- for every RS bundle: UHyps with O1 discharged (F04)
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : RSParams F p q) : G06R2.UHyps (rsFam P.field.β) P.shape :=
  Bizook.Capstone.C02.uHyps_rsParams P

#check @G06R2.C02.Target
#check @G06R2.RS.C02
