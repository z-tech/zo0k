import Bizook.Capstone.Work.C07

/-! C07 frozen-type check against `Bizook/Capstone/TargetsRev2.lean` (rev 4/5; the C07 / RS.C07
definitions are unchanged between rev 4 and rev 5). Each frozen target is stated by name, once
unfolded by hand, and closed with the delivered theorem; the slot is pinned by `rfl`. -/

open Bizook.Bsm2
open Bizook.Capstone.C07

#check @G06R2.C07.DC
#check @G06R2.C07.Target
#check @G06R2.RS.C07
#check @G06R2.ColDecoder

-- RS.C07 by name, for EVERY RS bundle (frozen binders only)
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : RSParams F p q) : G06R2.RS.C07 P (decColRS P) := rs_c07 P

-- RS.C07 unfolded by hand (DC at rad0 for the level-0 code `rsFam β`)
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : RSParams F p q) :
    ∀ (v : Fin P.shape.level0.K → F) (z : Fin P.shape.level0.n → F),
      G06R2.colDist (enc (rsFam P.field.β) P.shape.level0.n P.shape.level0.K) v z ≤
          P.shape.level0.rad →
        decColRS P z = some v := rs_c07 P

-- generic C07.Target at the RS instance `P.toParams` (code := rsFam β)
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : RSParams F p q) : G06R2.C07.Target P.toParams (decColRS P) := c07_target P

-- C07.DC (generic def) for the explicit decoder at any RS length/dimension/radius in the BW regime
example {F : Type} [Field F] [DecidableEq F] [CharP F 2] (β : ℕ → F) (n : ℕ+) (K e : ℕ)
    (hn : (n : ℕ) = 2 ^ Nat.log 2 n)
    (hO1 : ∀ j < Nat.log 2 n, (LinearCodes.NovelBasis.Wpoly β j).eval (β j) ≠ 0)
    (hrad : 2 * e + K ≤ n) : G06R2.C07.DC (rsFam β) n K e (bwDecCol β n K e) :=
  bwDecCol_dc β n K e hn hO1 hrad

-- H04 slot-family shape over GF(2^128) (H04 uses a classical `DecidableEq Field128`)
section H04Slot
open Bizook.Capstone
noncomputable local instance : DecidableEq Field128 := Classical.decEq _
noncomputable example : ∀ {p q : ℕ} (P : RSParams Field128 p q),
    G06R2.ColDecoder Field128 P.shape.level0.n P.shape.level0.K := fun P => decColRS P
example : ∀ {p q : ℕ} (P : RSParams Field128 p q), G06R2.RS.C07 P (decColRS P) :=
  fun P => rs_c07 P
end H04Slot

-- the slot IS BW + explicit degree check + NovelCoefficients (pinned by rfl)
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : RSParams F p q) :
    decColRS P = fun z =>
      match BerlekampWelch.decoder P.shape.level0.rad P.shape.level0.K
          (fun x : Fin P.shape.level0.n => domN P.field.β (Nat.log 2 P.shape.level0.n) x) z with
      | some f =>
          if f.degree < P.shape.level0.K then
            some (triCoeffs (LinearCodes.NovelBasis.basis P.field.β (Nat.log 2 P.shape.level0.n))
              P.shape.level0.K f)
          else none
      | none => none := rfl

-- FAIL otherwise: none iff no message within rad0 (arbitrary received word)
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : RSParams F p q) (z : Fin P.shape.level0.n → F) :
    decColRS P z = none ↔ ∀ v : Fin P.shape.level0.K → F,
      P.shape.level0.rad <
        G06R2.colDist (enc (rsFam P.field.β) P.shape.level0.n P.shape.level0.K) v z :=
  decColRS_eq_none_iff P z

-- agreement with the frozen analysis decoder `decSpec` (column, width 1)
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : RSParams F p q) (z : Fin P.shape.level0.n → F) :
    decColRS P z =
      (decSpec (rsFam P.field.β) P.shape.level0.n P.shape.level0.K 1 P.shape.level0.rad
        (fun x _ => z x)).map (fun V => V 0) := decColRS_eq_decSpec P z

-- interleaved AGR direction at level 0 (feeds I04.agree)
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : RSParams F p q) (y : Fin P.shape.level0.n → Fin P.shape.level0.m → F)
    (V : Fin P.shape.level0.m → Fin P.shape.level0.K → F)
    (h : decSpec (rsFam P.field.β) P.shape.level0.n P.shape.level0.K P.shape.level0.m
      P.shape.level0.rad y = some V) :
    G06R2.decAll (decColRS P) y = some V := decAll_decColRS_of_decSpec P h
