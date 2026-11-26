import Bizook.Capstone.Work.C08

/-! C08 frozen-type check. Each `example` states a FROZEN target of
`Bizook/Capstone/TargetsRev2.lean` (rev 3) by its frozen name, and once more unfolded by hand,
and closes it with the delivered theorem. Quantified over every field with exactly the binders
of the frozen definitions (`C08.Target`: `[Field F] [Fintype F]`; `RS.C08`: `[Field F]
[CharP F 2]`). -/

open IOPContract
open Bizook.Bsm2

-- generic C08 by name
example {F : Type} [Field F] [Fintype F] (b : CodeFam F) : G06R2.C08.Target b :=
  Bizook.Capstone.C08.target b
example {F : Type} [Field F] [Fintype F] (b : CodeFam F) : G06R2.C08.rawOfPAD b :=
  Bizook.Capstone.C08.rawOfPAD b
example {F : Type} [Field F] [Fintype F] (b : CodeFam F) : G06R2.C08.rawOfPADAux b :=
  Bizook.Capstone.C08.rawOfPADAux b

-- RS C08 by name
example {F : Type} [Field F] [CharP F 2] (β : ℕ → F) (e : ℕ) : G06R2.RS.C08 β e :=
  Bizook.Capstone.C08.rs_target β e

-- unfolded by hand
example {F : Type} [Field F] [Fintype F] (b : CodeFam F) :
    (∀ (l : LevelShape), (levelCode b l).PAD →
      ∀ (t : ℕ) (Q : QueryTuple t l.n), (Finset.univ.image Q).card ≤ l.κ →
        ∀ (src : Fin l.n → Fin l.m → F) (ev : (Fin t → Fin l.m → F) → Bool),
          prob (fun pads : Fin l.m → Fin l.κ → F =>
              ev (fun i c => G06R2.C08.padRows b l Q pads i c + src (Q i) c)) =
            prob (fun pads : Fin l.m → Fin l.κ → F => ev (G06R2.C08.padRows b l Q pads))) ∧
    (∀ (sh : Shape), (auxCode b sh).PAD →
      ∀ (t : ℕ) (S2 : QueryTuple t sh.aux.n2), (Finset.univ.image S2).card ≤ sh.aux.κ2 →
        ∀ (src : Fin sh.aux.n2 → F) (ev : (Fin t → F) → Bool),
          prob (fun pads : Fin sh.aux.κ2 → F =>
              ev (fun i => (∑ j, pads j * (auxCode b sh).genAt (S2 i) j) + src (S2 i))) =
            prob (fun pads : Fin sh.aux.κ2 → F =>
              ev (fun i => ∑ j, pads j * (auxCode b sh).genAt (S2 i) j))) :=
  Bizook.Capstone.C08.target b

example {F : Type} [Field F] [CharP F 2] (β : ℕ → F) (e : ℕ) :
    G06R2.Normalizers β e → (∀ l, RSLevel e l → (levelCode (rsFam β) l).PAD) ∧
      (∀ sh : Shape, RSAux e sh → (auxCode (rsFam β) sh).PAD) :=
  Bizook.Capstone.C08.rs_target β e

-- PAD unfolded (level form actually proved)
example {F : Type} [Field F] [CharP F 2] (β : ℕ → F) (e : ℕ) (hN : G06R2.Normalizers β e)
    (l : LevelShape) (hl : RSLevel e l) :
    ∀ (r : ℕ) (rows : Fin r → Fin l.n), Function.Injective rows → r ≤ l.κ →
      Function.Surjective (fun pads : Fin l.κ → F =>
        fun i => ∑ j : Fin l.κ, pads j * (levelCode (rsFam β) l).genAt (rows i) (l.body + j)) :=
  Bizook.Capstone.C08.rs_level_pad β e hN l hl

-- GF(2^8) instance sanity: the shapeS2 RS clauses are dischargeable inputs
example (β : ℕ → GF8) (hN : G06R2.Normalizers β 8) :
    ∀ l ∈ shapeS2.levels, (levelCode (rsFam β) l).PAD := fun l hl =>
  Bizook.Capstone.C08.rs_level_pad β 8 hN l (shapeS2_rs l hl)

-- every RS bundle satisfies the frozen PADHyps (hypothesis-free)
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : RSParams F p q) : G06R2.PADHyps (rsFam P.field.β) P.shape :=
  Bizook.Capstone.C08.rsParams_padHyps P
