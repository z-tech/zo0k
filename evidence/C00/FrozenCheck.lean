import Bizook.Capstone.Work.C00

/-! C00 frozen-type check. Each `example` states a FROZEN target of
`Bizook/Capstone/TargetsRev2.lean` (by its frozen name, and once more fully unfolded by hand)
and closes it with the delivered theorem. A change of a frozen definition or of a delivered
type breaks this file. Quantified over every field `F` (the frozen defs take only `[Field F]`)
and every `β : ℕ → F`. -/

open Bizook.Bsm2

-- RS.C00.1 by name
example {F : Type} [Field F] (β : ℕ → F) : G06R2.RS.C00spec β := Bizook.Capstone.C00.c00spec β
-- RS.C00.2 by name
example {F : Type} [Field F] (β : ℕ → F) : G06R2.RS.C00dom β := Bizook.Capstone.C00.c00dom β
-- RS.C00.3 by name
example {F : Type} [Field F] (β : ℕ → F) : G06R2.RS.C00enc β := Bizook.Capstone.C00.c00enc β

-- unfolded by hand
example {F : Type} [Field F] (β : ℕ → F) :
    ∀ (d K : ℕ) (x : Fin (2 ^ d)) (i : Fin K),
      rsFam β (G06R2.RS.pow2 d) K x i =
        (LinearCodes.NovelBasis.basis β d i).eval (domN β d x) :=
  Bizook.Capstone.C00.c00spec β
example {F : Type} [Field F] (β : ℕ → F) :
    ∀ d (x : Fin (2 ^ d)), domN β d x =
      β d + LinearCodes.NovelBasis.FFT.span β ((LinearCodes.NovelBasis.FFT.addressEquiv d).symm x) :=
  Bizook.Capstone.C00.c00dom β
example {F : Type} [Field F] (β : ℕ → F) :
    ∀ (d K : ℕ) (c : Fin K → F),
      enc (rsFam β) (G06R2.RS.pow2 d) K c =
        LinearCodes.NovelBasis.encode β d K (2 ^ d) (fun x => domN β d x) c :=
  Bizook.Capstone.C00.c00enc β

-- the `RS.pow2` length is literally `2^d`
example (d : ℕ) : ((G06R2.RS.pow2 d : ℕ+) : ℕ) = 2 ^ d := rfl

-- for every RS bundle (the frozen O1 premise discharged by F04), the three targets hold for its β
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : RSParams F p q) :
    G06R2.RS.C00spec P.field.β ∧ G06R2.RS.C00dom P.field.β ∧ G06R2.RS.C00enc P.field.β :=
  Bizook.Capstone.C00.target P.field.β

-- sanity: the RS code at level shapes of the frozen RS bundle is the family encoder, linear
example {F : Type} [Field F] [Fintype F] [DecidableEq F] (β : ℕ → F) (l : LevelShape)
    (c : Fin l.K → F) :
    (levelCode (rsFam β) l).enc c = Bizook.Capstone.C00.encL (rsFam β) l.n l.K c := rfl
