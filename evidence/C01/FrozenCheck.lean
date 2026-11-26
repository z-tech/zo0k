import Bizook.Capstone.Work.C01

/-! C01 frozen-type check. States the FROZEN target `G06R2.RS.C01` of
`Bizook/Capstone/TargetsRev2.lean` (by name, and once more fully unfolded by hand) and closes it
with the delivered theorem. Frozen revision after coordinator fix D-C01: `RS.C01` takes an
explicit `[CharP F 2]` (TargetsRev2.lean sha256 20d54df2…77c5). The last block is the control:
the OLD reading (no characteristic premise) is FALSE over `ZMod 3`. -/

open Bizook.Bsm2

-- RS.C01 by name, in the RS section context
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (β : ℕ → F) (e : ℕ) :
    G06R2.RS.C01 β e := Bizook.Capstone.C01.c01 β e

-- RS.C01 by name, over every (possibly infinite) characteristic-two field
example {F : Type} [Field F] [CharP F 2] (β : ℕ → F) (e : ℕ) :
    G06R2.RS.C01 β e := Bizook.Capstone.C01.c01 β e

-- unfolded by hand (verbatim body of the frozen def)
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (β : ℕ → F) (e : ℕ) :
    G06R2.Normalizers β e →
      (∀ l, RSLevel e l → (levelCode (rsFam β) l).Inj) ∧
      (∀ d K (hinj : Function.Injective (fun x : Fin (2 ^ d) => domN β d x)), d + 1 ≤ e → K ≤ 2 ^ d →
        Set.range (enc (rsFam β) (G06R2.RS.pow2 d) K) =
          ((ReedSolomon.code ⟨fun x : Fin (2 ^ d) => domN β d x, hinj⟩ K :
              Submodule F (Fin (2 ^ d) → F)) : Set (Fin (2 ^ d) → F))) :=
  Bizook.Capstone.C01.c01 β e

-- for every RS bundle: O1 discharged by F04, so the conclusion is hypothesis-free
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : RSParams F p q) : G06R2.RS.C01 P.field.β P.field.e :=
  Bizook.Capstone.C01.c01 P.field.β P.field.e
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : RSParams F p q) : (∀ l ∈ P.shape.levels, (levelCode (rsFam P.field.β) l).Inj) ∧
      (auxCode (rsFam P.field.β) P.shape).Inj :=
  ⟨fun l hl => Bizook.Capstone.C01.level_inj P.field.β (Bizook.Capstone.F04.rs_normalizers P)
      (P.rsLevels l hl),
   Bizook.Capstone.C01.aux_inj P.field.β (Bizook.Capstone.F04.rs_normalizers P) P.rsAux⟩

-- the frozen def's elaborated signature now carries the characteristic premise
example : @G06R2.RS.C01 =
    fun {F : Type} [Field F] [CharP F 2] (β : ℕ → F) (e : ℕ) => G06R2.RS.C01 β e := rfl

-- control: in char 2 the old (premise-free) body is the frozen target; in char 3 it FAILS
example {F : Type} [Field F] [CharP F 2] (β : ℕ → F) (e : ℕ) :
    Bizook.Capstone.C01.C01OldReading β e ↔ G06R2.RS.C01 β e := Iff.rfl
example : ¬ Bizook.Capstone.C01.C01OldReading (fun _ => (1 : ZMod 3)) 4 :=
  Bizook.Capstone.C01.counterexample_char3
example : RSLevel 4 Bizook.Capstone.C01.lvl8 := Bizook.Capstone.C01.lvl8_rsLevel
example : G06R2.Normalizers (fun _ => (1 : ZMod 3)) 4 := Bizook.Capstone.C01.normalizers_one 4
