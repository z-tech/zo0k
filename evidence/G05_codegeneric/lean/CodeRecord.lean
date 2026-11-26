import Mathlib

/-! Scratch interface sketch for a code-generic Bizook back end (evidence/G05_codegeneric).
Data and `Prop`-valued hypotheses only. Nothing here is a security statement, and no
hypothesis is assumed anywhere: each is a named obligation for an instance to discharge. -/

noncomputable section
open Classical

namespace Bizook.CodeGeneric

variable (F : Type) [Field F] [Fintype F]

/-- A word with `w` columns over the positions `Fin n` (one row per position). -/
abbrev Word (n w : ℕ) : Type := Fin n → Fin w → F

/-- One level's base code: a linear encoder, a set of pad coordinates, a decoding radius
(in rows), and the two numbers the error ledger carries. -/
structure LevelCode where
  /-- block length (rows) -/
  n : ℕ
  /-- message dimension, pads included -/
  K : ℕ
  /-- the encoder -/
  enc : (Fin K → F) →ₗ[F] (Fin n → F)
  /-- pad coordinates of one column -/
  pad : Finset (Fin K)
  /-- decoding radius: number of rows allowed to disagree -/
  rad : ℕ
  /-- a lower bound on the minimum distance -/
  dist : ℕ
  /-- a bound on the number of bad line parameters in correlated agreement -/
  caCount : ℕ

namespace LevelCode
variable {F} (C : LevelCode F)

/-- generator row: `enc c x = ∑ i, c i * gen x i` -/
def gen (x : Fin C.n) (i : Fin C.K) : F := C.enc (Pi.single i 1) x

/-- row-wise interleaved encoding with `w` columns -/
def encI (w : ℕ) (c : Fin w → Fin C.K → F) : Word F C.n w := fun x j => C.enc (c j) x

/-- `y` disagrees with the codeword of `c` on at most `rad` rows -/
def Close (w : ℕ) (c : Fin w → Fin C.K → F) (y : Word F C.n w) : Prop :=
  (Finset.univ.filter (fun x => C.encI w c x ≠ y x)).card ≤ C.rad

def IsClose (w : ℕ) (y : Word F C.n w) : Prop := ∃ c, C.Close w c y

/-- both words are close on one common set of rows -/
def JointlyClose (w : ℕ) (a b : Word F C.n w) : Prop :=
  ∃ ca cb, (Finset.univ.filter
    (fun x => C.encI w ca x ≠ a x ∨ C.encI w cb x ≠ b x)).card ≤ C.rad

/-- **INJ**: the encoder is injective. -/
def Inj : Prop := Function.Injective C.enc

/-- **U**: minimum distance at least `dist`, and the radius is below half of it. -/
def UniqueDecoding : Prop :=
  (∀ c : Fin C.K → F, c ≠ 0 → C.dist ≤ (Finset.univ.filter (fun x => C.enc c x ≠ 0)).card)
    ∧ 2 * C.rad < C.dist

/-- **CA(w)**: correlated agreement on an affine line of `w`-column words. -/
def CA (w : ℕ) : Prop :=
  ∀ a b : Word F C.n w, ¬ C.JointlyClose w a b →
    (Finset.univ.filter
      (fun θ : F => C.IsClose w (fun x j => a x j + θ * b x j))).card ≤ C.caCount

/-- **PAD**: at any set of at most `|pad|` positions, the pads reach every value vector. -/
def PadSurjective : Prop :=
  ∀ X : Finset (Fin C.n), X.card ≤ C.pad.card →
    Function.Surjective
      (fun (p : C.pad → F) (x : X) => ∑ i : C.pad, p i * C.gen x.1 i.1)

/-- per-query agreement bound used by the switch and terminal rounds -/
def agree : ℕ := C.n - C.rad - 1

end LevelCode

/-- One level of the schedule: fold bits, queries, and the code. -/
structure Level where
  μ : ℕ
  t : ℕ
  code : LevelCode F

namespace Level
variable {F} (L : Level F)
def m : ℕ := 2 ^ L.μ
/-- shape conditions of one level -/
def Adm : Prop := 0 < L.code.n ∧ 1 ≤ L.t ∧ L.t ≤ L.code.pad.card
/-- the widths at which correlated agreement is used by the fold rounds -/
def CAAll : Prop := ∀ j, j < L.μ → L.code.CA (2 ^ (L.μ - (j + 1)))
end Level

/-- Placement of the folded vector of the previous level into the non-pad cells of this
level's columns (the generic form of "reshape"). -/
structure Placement (prevK : ℕ) (L : Level F) where
  place : Fin prevK → Fin L.m × Fin L.code.K
  inj : Function.Injective place
  avoidsPads : ∀ i, (place i).2 ∉ L.code.pad

end Bizook.CodeGeneric
