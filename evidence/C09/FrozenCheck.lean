import Bizook.Capstone.Work.C09

/-! C09 frozen check: each `example` restates a FROZEN `TargetsRev2` (rev 4) type and closes it by
the delivered C09 theorem. -/

open Bizook.Bsm2 G06R2

section Frozen
variable {F : Type} [Field F] (b : CodeFam F)

example : G06R2.C09.pair0 (F := F) := Bizook.Capstone.C09.pair0_holds
example : G06R2.C09.pairNext (F := F) := Bizook.Capstone.C09.pairNext_holds
example : G06R2.C09.placeNextInv (F := F) := Bizook.Capstone.C09.placeNextInv_holds
example : G06R2.C09.foldEnc b := Bizook.Capstone.C09.foldEnc_holds b
example : G06R2.C09.eqwFold (F := F) := Bizook.Capstone.C09.eqwFold_holds
example : G06R2.C09.blinderLin b := Bizook.Capstone.C09.blinderLin_holds b

/-- **the frozen target** `G06R2.C09.Target b` -/
example : G06R2.C09.Target b := Bizook.Capstone.C09.target b

/-- the frozen bodies unfolded by hand -/
example : ∀ (l l' : LevelShape), StepAdm l l' → ∀ (V : Fin l'.m → Fin l'.K → F) (k : Fin l.K → F),
    (∑ c, ∑ i, V c i * placeNext l l' k (fun _ _ => 0) c i) = ∑ i : Fin l.K, msgCell l' V i * k i :=
  Bizook.Capstone.C09.pairNext_holds
example : ∀ (l l' : LevelShape), StepAdm l l' →
    ∀ (v : Fin l.K → F) (pads : Fin l'.m → Fin l'.κ → F) (i : Fin l.K),
      msgCell l' (placeNext l l' v pads) i = v i :=
  Bizook.Capstone.C09.placeNextInv_holds
example : ∀ (n : ℕ+) (K r : ℕ) (V : Fin (2 ^ (r + 1)) → Fin K → F) (θ : F),
    encInter b n K (2 ^ r) (foldCols θ V) = fun x => foldCols θ (encInter b n K (2 ^ (r + 1)) V x) :=
  Bizook.Capstone.C09.foldEnc_holds b
example : ∀ (θs : List F) (cols : Fin (2 ^ θs.length) → F), foldAll θs cols = ∑ c, eqw θs c * cols c :=
  Bizook.Capstone.C09.eqwFold_holds
example : ∀ (n : ℕ+) (K : ℕ) (g v : Fin K → F) (γ : F) x,
    enc b n K (fun i => g i + γ * v i) x = enc b n K g x + γ * enc b n K v x :=
  Bizook.Capstone.C09.blinderLin_holds b

end Frozen

/-- also at a characteristic-two field carrying the full CardTargets context -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (b : CodeFam F) :
    G06R2.C09.Target b := Bizook.Capstone.C09.target b

#check @G06R2.C09.Target
