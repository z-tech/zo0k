import Bizook.Capstone.Work.R05

/-! R05 frozen check: each `example` restates a FROZEN `TargetsRev2` (rev 4) type and closes it by
the delivered R05 theorem. Rev 4: `R05.Target := front ∧ fold ∧ ((∃ a, a ≠ 0 ∧ a ≠ 1) →
frontBij ∧ foldBij)`. GF(2) controls (last section): the bijections themselves fail at ZMod 2. -/

open Bizook.Bsm2 G06R2

section CharTwo
variable {F : Type} [Field F] [CharP F 2]

example : G06R2.R05.front (F := F) := Bizook.Capstone.R05.front_holds
example : G06R2.R05.fold (F := F) := Bizook.Capstone.R05.fold_holds

/-- R05.front unfolded by hand (exact frozen body) -/
example : ∀ (run : F) (msg : FrontMsg F) (Y : F),
    R05.frontHat run msg 0 + R05.frontHat run msg 1 = run ∧
      frontStep run msg Y = R05.frontHat run msg Y := Bizook.Capstone.R05.front_holds

/-- R05.fold unfolded by hand (exact frozen body) -/
example : ∀ (run : F) (msg : FoldMsg F) (Y : F),
    R05.foldHat run msg 0 + R05.foldHat run msg 1 = run ∧
      foldStep run msg Y = R05.foldHat run msg Y := Bizook.Capstone.R05.fold_holds

/-- frontBij / foldBij under the (necessary and sufficient) premise `F ≠ GF(2)` -/
example (hF : ∃ a : F, a ≠ 0 ∧ a ≠ 1) : G06R2.R05.frontBij (F := F) :=
  Bizook.Capstone.R05.frontBij_of hF
example (hF : ∃ a : F, a ≠ 0 ∧ a ≠ 1) : G06R2.R05.foldBij (F := F) :=
  Bizook.Capstone.R05.foldBij_of hF
example : (G06R2.R05.frontBij (F := F) ∧ G06R2.R05.foldBij (F := F)) ↔ ∃ a : F, a ≠ 0 ∧ a ≠ 1 :=
  Bizook.Capstone.R05.bij_iff

/-- **the frozen target** `G06R2.R05.Target` (rev 4) -/
example : G06R2.R05.Target (F := F) := Bizook.Capstone.R05.target

/-- R05.Target (rev 4) unfolded by hand (exact frozen body) -/
example : G06R2.R05.front (F := F) ∧ G06R2.R05.fold (F := F) ∧
    ((∃ a : F, a ≠ 0 ∧ a ≠ 1) → G06R2.R05.frontBij (F := F) ∧ G06R2.R05.foldBij (F := F)) :=
  Bizook.Capstone.R05.target
end CharTwo

/-- exact elaborated form `@G06R2.R05.Target : {F} → [Field F] → [CharP F 2] → Prop` -/
example : ∀ {F : Type} [Field F] [CharP F 2], G06R2.R05.Target (F := F) :=
  fun {_} [_] [_] => Bizook.Capstone.R05.target

/-- concrete instance: GF(2^128) (premise discharged; bijections hold outright) -/
example : G06R2.R05.Target (F := Bizook.Capstone.Field128) := Bizook.Capstone.R05.target_field128
example : G06R2.R05.frontBij (F := Bizook.Capstone.Field128) ∧
    G06R2.R05.foldBij (F := Bizook.Capstone.Field128) := Bizook.Capstone.R05.bij_field128

/-- GF(2): the closure holds (bijection clause vacuous) -/
example : G06R2.R05.Target (F := ZMod 2) := Bizook.Capstone.R05.target_zmod2

/-- **documented controls**: the bijections themselves are false at GF(2) = ZMod 2 -/
example : ¬ G06R2.R05.frontBij (F := ZMod 2) := Bizook.Capstone.R05.not_frontBij_zmod2
example : ¬ G06R2.R05.foldBij (F := ZMod 2) := Bizook.Capstone.R05.not_foldBij_zmod2

/-- the frozen `front`/`fold` DO hold at GF(2) (zero/one challenges are the whole field) -/
example : G06R2.R05.front (F := ZMod 2) := Bizook.Capstone.R05.front_holds
example : G06R2.R05.fold (F := ZMod 2) := Bizook.Capstone.R05.fold_holds

/-- explicit witnesses of the GF(2) failure: two distinct compressed messages, same function -/
example : ∀ Y : ZMod 2, R05.frontHat 0 (0, 1, 0) Y = R05.frontHat 0 (0, 0, 0) Y := by
  unfold R05.frontHat; decide
example : ∀ Y : ZMod 2, R05.foldHat 0 (0, 1) Y = R05.foldHat 0 (0, 0) Y := by
  unfold R05.foldHat; decide
