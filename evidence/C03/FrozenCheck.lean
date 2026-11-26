import Bizook.Capstone.Work.C03

/-! C03 frozen-type check against `Bizook/Capstone/TargetsRev2.lean` (rev 3, explicit
`[CharP F 2]` on RS.C03). The frozen target is stated by name (in its own signature and in the RS
section context), once unfolded by hand down to the `InterfacesRev2` definitions of `CA` /
`JointlyClose` / `Close`, for both G-4 modes, and closed with the delivered theorem. -/

open Bizook.Bsm2

-- RS.C03 by name (frozen signature: {F} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] β e mode)
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (β : ℕ → F) (e : ℕ)
    (mode : G06R2.G4Mode) : G06R2.RS.C03 β e mode :=
  Bizook.Capstone.C03.rs_c03 β e mode

-- both modes by name
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (β : ℕ → F) (e : ℕ) :
    G06R2.RS.C03 β e .factor1 ∧ G06R2.RS.C03 β e .columnUnion :=
  ⟨Bizook.Capstone.C03.rs_c03 β e _, Bizook.Capstone.C03.rs_c03 β e _⟩

-- RS.C03 unfolded by hand (one level of the frozen def)
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (β : ℕ → F) (e : ℕ)
    (mode : G06R2.G4Mode) :
    G06R2.Normalizers β e →
      (∀ l, RSLevel e l → ∀ w, 1 ≤ w → (levelCode (rsFam β) l).CA w (G06R2.caCount mode l.n w)) ∧
      (∀ sh : Shape, RSAux e sh → (auxCode (rsFam β) sh).CA 1 sh.aux.n2) :=
  Bizook.Capstone.C03.rs_c03 β e mode

-- factor 1 unfolded to the body of the frozen `CA` (InterfacesRev2 §4, elaborated under
-- `open Classical in` exactly like the frozen def)
open Classical in
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (β : ℕ → F) (e : ℕ)
    (hN : G06R2.Normalizers β e) (l : LevelShape) (hl : RSLevel e l) (w : ℕ) (hw : 1 ≤ w)
    (u0 u1 : Fin l.n → Fin w → F) (hfar : ¬ (levelCode (rsFam β) l).JointlyClose w u0 u1) :
    (Finset.univ.filter fun θ : F =>
      ∃ v, (levelCode (rsFam β) l).Close w v (fun x c => u0 x c + θ * u1 x c)).card ≤ l.n :=
  (Bizook.Capstone.C03.rs_c03 β e .factor1 hN).1 l hl w hw u0 u1 hfar

-- the frozen `JointlyClose` is ONE common row set for both words and all columns, and the frozen
-- `Close` is the row-counted radius (both by `Iff.rfl`; no `open Classical`)
example {F : Type} [Field F] [DecidableEq F] (L : LevelCode F) (w : ℕ)
    (u0 u1 : Fin L.n → Fin w → F) :
    L.JointlyClose w u0 u1 ↔ ∃ v0 v1 : Fin w → Fin L.K → F,
      (Finset.univ.filter fun x => ∃ c, L.encI w v0 x c ≠ u0 x c ∨
        L.encI w v1 x c ≠ u1 x c).card ≤ L.rad := Iff.rfl

example {F : Type} [Field F] [Fintype F] [DecidableEq F] (L : LevelCode F) (w : ℕ)
    (v : Fin w → Fin L.K → F) (y : Fin L.n → Fin w → F) :
    L.Close w v y ↔ (Finset.univ.filter fun x => ∃ c, L.encI w v x c ≠ y x c).card ≤ L.rad :=
  Iff.rfl

-- for every RS bundle (O1 discharged by F04): the frozen body and the CA clauses of CodeHyps
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (mode : G06R2.G4Mode) (P : RSParams F p q) :
    (∀ l ∈ P.shape.levels, ∀ j, j < l.μ →
      (levelCode (rsFam P.field.β) l).CA (2 ^ (l.μ - (j + 1)))
        (G06R2.caOf mode l (2 ^ (l.μ - (j + 1))))) ∧
    (levelCode (rsFam P.field.β) P.shape.last).CA 1 (G06R2.caOf mode P.shape.last 1) ∧
    (auxCode (rsFam P.field.β) P.shape).CA 1 P.shape.aux.n2 :=
  Bizook.Capstone.C03.caHyps_rsParams mode P

-- inhabited instances: the F04 bundles over GF(2^8) and GF(2^128) (shape S2, two levels, W2)
example : (∀ l ∈ Bizook.Capstone.F04.rsParamsS2.shape.levels, ∀ j, j < l.μ →
      (levelCode (rsFam Bizook.Capstone.F04.rsParamsS2.field.β) l).CA (2 ^ (l.μ - (j + 1)))
        (G06R2.caOf .factor1 l (2 ^ (l.μ - (j + 1))))) ∧
    (levelCode (rsFam Bizook.Capstone.F04.rsParamsS2.field.β)
      Bizook.Capstone.F04.rsParamsS2.shape.last).CA 1
        (G06R2.caOf .factor1 Bizook.Capstone.F04.rsParamsS2.shape.last 1) ∧
    (auxCode (rsFam Bizook.Capstone.F04.rsParamsS2.field.β)
      Bizook.Capstone.F04.rsParamsS2.shape).CA 1 Bizook.Capstone.F04.rsParamsS2.shape.aux.n2 :=
  Bizook.Capstone.C03.caHyps_rsParams .factor1 Bizook.Capstone.F04.rsParamsS2

noncomputable local instance : DecidableEq Bizook.Capstone.Field128 := Classical.decEq _

example : G06R2.RS.C03 Bizook.Capstone.F04.rsParamsS2_128.field.β
    Bizook.Capstone.F04.rsParamsS2_128.field.e .factor1 :=
  Bizook.Capstone.C03.rs_c03 _ _ _

#check @G06R2.RS.C03
#check @G06R2.caCount
#check @Bizook.Bsm2.LevelCode.CA
#check @Bizook.Bsm2.LevelCode.JointlyClose
