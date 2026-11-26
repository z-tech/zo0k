import Bizook.Capstone.Work.R03

/-! R03 frozen check: each `example` restates a FROZEN `TargetsRev2` (rev 3) type and closes it by
the delivered R03 theorem. -/

open Bizook.Bsm2 G06R2

section Generic
variable {F : Type} [Field F]

example : G06R2.R03.degree3 (F := F) := Bizook.Capstone.R03.degree3
example : G06R2.R03.partialSum (F := F) := Bizook.Capstone.R03.partialSum

/-- R03.2 unfolded by hand (exact frozen body) -/
example : ∀ ℓ (ε : F) (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F)
    (α : Fin ℓ → F) (j : Fin ℓ), ∃ c : Fin 4 → F, ∀ Y,
      frontSumAfter (Qfront ℓ ε τ az bz cz M) (Function.update α j Y) (j.val + 1) =
        ∑ e : Fin 4, c e * Y ^ (e : ℕ) := Bizook.Capstone.R03.degree3

/-- R03.3 unfolded by hand (exact frozen body) -/
example : ∀ ℓ (G : (Fin ℓ → F) → F) (α : Fin ℓ → F) (j : Fin ℓ),
    frontSumAfter G (Function.update α j 0) (j.val + 1) +
      frontSumAfter G (Function.update α j 1) (j.val + 1) = frontSumAfter G α j.val :=
  Bizook.Capstone.R03.partialSum
end Generic

section CharTwo
variable {F : Type} [Field F] [CharP F 2]

example : G06R2.R03.sumQ (F := F) := Bizook.Capstone.R03.sumQ

/-- R03.1 unfolded by hand (exact frozen body) -/
example : ∀ ℓ, 1 ≤ ℓ → ∀ (ε : F) (τ α : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F),
    frontSumAfter (Qfront ℓ ε τ az bz cz M) α 0 =
      ε * mleEval (fun b => az b * bz b + cz b) τ + frontObsMu ℓ M := Bizook.Capstone.R03.sumQ

/-- **the frozen target** `G06R2.R03.Target` -/
example : G06R2.R03.Target (F := F) := Bizook.Capstone.R03.target
end CharTwo

/-- exact elaborated form `@G06R2.R03.Target : {F} → [Field F] → [CharP F 2] → Prop` -/
example : ∀ {F : Type} [Field F] [CharP F 2], G06R2.R03.Target (F := F) :=
  fun {_} [_] [_] => Bizook.Capstone.R03.target

/-- concrete instance: GF(2^128) -/
example : G06R2.R03.Target (F := Bizook.Capstone.Field128) := Bizook.Capstone.R03.target

/-- non-vacuity at ℓ = 1 over ZMod 2: the round-0 sum equals `ε·res̃(τ) + M₀+M₁+M₂`
(instantiated, not just quantified) -/
example (ε : ZMod 2) (τ : Fin 1 → ZMod 2) (az bz cz : (Fin 1 → Fin 2) → ZMod 2)
    (M : Fin 4 → ZMod 2) :
    frontSumAfter (Qfront 1 ε τ az bz cz M) τ 0 =
      ε * mleEval (fun b => az b * bz b + cz b) τ + (M 0 + M 1 + M 2) := by
  rw [Bizook.Capstone.R03.sumQ 1 le_rfl ε τ τ az bz cz M]
  rfl
