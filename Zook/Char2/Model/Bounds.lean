import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Soundness-error building blocks (honest shapes, with range proofs)

The per-contribution error terms the bizook knowledge-soundness bound is built
from (`DESIGN.md`): degree-2 folding rounds cost `2/q`, one-root/batching
challenges cost `1/q`, and a query phase of `t` queries costs `((1+rate)/2)^t`
(`q = |K|`). Each is proved to lie in `[0,1]`, which is what the eventual
`BoundsValid` premise needs; assembling them into per-round `κ_i` is part of the
(research-grade) knowledge-soundness proof. -/
namespace Zook.Char2.Model

/-- Degree-2 folding-sumcheck per-round soundness error `2/q`. -/
def foldError (q : ℕ) : ℚ := 2 / q
/-- One-root / batching-challenge soundness error `1/q`. -/
def rootError (q : ℕ) : ℚ := 1 / q
/-- Per-phase query soundness error `((1+rate)/2)^t`. -/
def queryError (rate : ℚ) (t : ℕ) : ℚ := ((1 + rate) / 2) ^ t

theorem foldError_nonneg (q : ℕ) : 0 ≤ foldError q :=
  div_nonneg (by norm_num) (Nat.cast_nonneg q)

theorem rootError_nonneg (q : ℕ) : 0 ≤ rootError q :=
  div_nonneg (by norm_num) (Nat.cast_nonneg q)

theorem foldError_le_one {q : ℕ} (hq : 2 ≤ q) : foldError q ≤ 1 := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast lt_of_lt_of_le (by norm_num) hq
  rw [foldError, div_le_one hq']; exact_mod_cast hq

theorem rootError_le_one {q : ℕ} (hq : 1 ≤ q) : rootError q ≤ 1 := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast lt_of_lt_of_le (by norm_num) hq
  rw [rootError, div_le_one hq']; exact_mod_cast hq

theorem queryError_nonneg {rate : ℚ} (h : 0 ≤ rate) (t : ℕ) : 0 ≤ queryError rate t :=
  pow_nonneg (div_nonneg (by linarith) (by norm_num)) t

theorem queryError_le_one {rate : ℚ} (h0 : 0 ≤ rate) (h1 : rate ≤ 1) (t : ℕ) :
    queryError rate t ≤ 1 :=
  pow_le_one₀ (div_nonneg (by linarith) (by norm_num)) (by linarith)

end Zook.Char2.Model
