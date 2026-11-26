import Bizook.Capstone.Work.R06

/-! R06 frozen check (TargetsRev2 rev 4). Each `example` restates a FROZEN type and closes it by the
delivered R06 theorem. Empty output = success. -/

open Bizook.Bsm2 G06R2

/-- **the frozen target** `G06R2.R06.Target` (rev 4), exact elaborated binder list
`{F} → [Field F] → [Fintype F] → [DecidableEq F] → [CharP F 2] → Prop` -/
example : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2], G06R2.R06.Target (F := F) :=
  fun {_} [_] [_] [_] [_] => Bizook.Capstone.R06.target

section Components
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `R06.eps` is characteristic-independent (rev 4 leaves it without `[CharP F 2]`) -/
example : G06R2.R06.eps (F := F) := Bizook.Capstone.R06.eps_holds

/-- `R06.eps` unfolded by hand (exact frozen body) -/
example : ∀ ℓ, 1 ≤ ℓ → ∀ (τ α : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) (μt : F),
    mleEval (fun b => az b * bz b + cz b) τ ≠ 0 →
      IOPContract.prob (fun ε : F => decide (frontSumAfter (Qfront ℓ ε τ az bz cz M) α 0 = μt)) ≤
        1 / (Fintype.card F : ℚ) :=
  Bizook.Capstone.R06.eps_holds

variable [CharP F 2]

example (ℓ : ℕ) (j : Fin ℓ) : G06R2.R06.alpha (F := F) ℓ j := Bizook.Capstone.R06.alpha_holds ℓ j

/-- `R06.alpha` unfolded by hand (exact frozen body) -/
example (ℓ : ℕ) (j : Fin ℓ) : ∀ (ε : F) (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) (α : Fin ℓ → F) (run : F) (msg : FrontMsg F),
    frontSumAfter (Qfront ℓ ε τ az bz cz M) α j.val ≠ run →
      IOPContract.prob (fun Y : F => decide (frontSumAfter (Qfront ℓ ε τ az bz cz M)
        (Function.update α j Y) (j.val + 1) = frontStep run msg Y)) ≤ 3 / (Fintype.card F : ℚ) :=
  Bizook.Capstone.R06.alpha_holds ℓ j

example (μ j r K : ℕ) : G06R2.R06.foldRoot (F := F) μ j r K :=
  Bizook.Capstone.R06.foldRoot_holds μ j r K

-- `R06.foldRoot` unfolded by hand (exact frozen body; same `open Classical in` as the target)
open Classical in
example (μ j r K : ℕ) : j + 1 + r = μ → ∀ (v k : Fin (2 ^ (r + 1)) → Fin K → F) (M : Fin (2 * μ) → F)
    (θs : List F) (c' run : F) (msg : FoldMsg F), θs.length = j → PS μ j (r + 1) K v k M θs c' ≠ run →
      (Finset.univ.filter fun θ : F =>
        PS μ (j + 1) r K (foldCols θ v) (foldCols θ k) M (θs ++ [θ]) c' = foldStep run msg θ).card ≤ 2 :=
  Bizook.Capstone.R06.foldRoot_holds μ j r K

/-- the frozen closure, unfolded -/
example : G06R2.R06.eps (F := F) ∧ (∀ ℓ j, G06R2.R06.alpha (F := F) ℓ j) ∧
    (∀ μ j r K, G06R2.R06.foldRoot (F := F) μ j r K) :=
  Bizook.Capstone.R06.target

end Components

/-- concrete instance: GF(2^128), for every `DecidableEq` instance -/
example [DecidableEq Bizook.Capstone.Field128] : G06R2.R06.Target (F := Bizook.Capstone.Field128) :=
  Bizook.Capstone.R06.target_field128

/-- non-vacuity of the ε premise: at a cube point `τ = bits(b₀)` with the constant `cz = 1` table,
`res̃(τ) = 1 ≠ 0`; then the bound `1/|F|` is attained exactly (`prob_eps_eq`). -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] (ℓ : ℕ) (b₀ : Fin ℓ → Fin 2)
    (α : Fin ℓ → F) (M : Fin (3 * ℓ + 1) → F) (μt : F) :
    IOPContract.prob (fun ε : F => decide (frontSumAfter
        (Qfront ℓ ε (bitsF b₀) (fun _ => 0) (fun _ => 0) (fun _ => 1) M) α 0 = μt)) =
      1 / (Fintype.card F : ℚ) := by
  refine Bizook.Capstone.R06.prob_eps_eq ℓ (bitsF b₀) α _ _ _ M μt ?_
  rw [Bizook.Capstone.R03.mleEval_bits]
  simp
