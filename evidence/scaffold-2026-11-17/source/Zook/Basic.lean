import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Zook — basic algebra

Notation shared by the whole model. Paper = Chiesa–Fenzi–Weissenberg,
"Zero-Knowledge IOPPs for Constrained Interleaved Codes", ePrint 2026/391.

Conventions fixed here (an implementation must agree with them, they are *not* forced by the paper):

* `Cube k = Fin k → Bool` is `{0,1}^k`; coordinate `i : Fin k` is the paper's variable `X_{i+1}`.
* A vector of length `2^k · ℓ` is a function on `Cube k × L`: the pair `(b, l)` is the paper's index
  `[b, a]` (Definition 3.22: the first `k` multilinear variables select the interleaved row).
* Univariate polynomials are coefficient vectors `Fin d → F` (low degree first).
-/

namespace Zook

/-- The Boolean hypercube `{0,1}^k`. -/
abbrev Cube (k : ℕ) : Type := Fin k → Bool

/-- A bit as a field element. -/
def bit (F : Type) [Field F] (b : Bool) : F := if b then 1 else 0

variable {F : Type} [Field F] {k : ℕ}

/-- `eq(b, γ) = ∏ᵢ (bᵢ·γᵢ + (1-bᵢ)·(1-γᵢ))` for Boolean `b` (paper §3, notation). -/
def eqW (b : Cube k) (γ : Fin k → F) : F :=
  ∏ i, if b i then γ i else 1 - γ i

/-- Interleaved fold of all `k` row variables, in any `F`-module (Definition 3.24 with `i = k`). -/
def fold {M : Type} [AddCommGroup M] [Module F M] (γ : Fin k → F) (f : Cube k → M) : M :=
  ∑ b, eqW b γ • f b

/-- Fold of a message / randomness / linear-form vector indexed by `Cube k × L`
(Definition 3.24 on messages, Definition 5.7 `⊙ₖ` on linear forms). -/
def foldVec {L : Type} (γ : Fin k → F) (f : Cube k × L → F) : L → F :=
  fun l => ∑ b, eqW b γ * f (b, l)

/-- Fold of an interleaved word. Position `p` holds a symbol in `Σ^{2^k}`, i.e. a function on
`Cube k × A` where `Σ = F^A`. One query to the folded word costs one query to the original. -/
def foldWord {P A : Type} (γ : Fin k → F) (u : P → Cube k × A → F) : P → A → F :=
  fun p a => ∑ b, eqW b γ * u p (b, a)

/-- Evaluation of a univariate polynomial given by `d` coefficients. -/
def peval {d : ℕ} (c : Fin d → F) (x : F) : F := ∑ i, c i * x ^ (i : ℕ)

/-- Inner product `⟨u, v⟩`. -/
def dot {ι : Type} [Fintype ι] (u v : ι → F) : F := ∑ i, u i * v i

section dot
variable {ι : Type} [Fintype ι]

theorem dot_add_left (u u' v : ι → F) : dot (u + u') v = dot u v + dot u' v := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_smul_left (c : F) (u v : ι → F) : dot (c • u) v = c * dot u v := by
  simp [dot, Finset.mul_sum, mul_assoc]

theorem dot_add_right (u v v' : ι → F) : dot u (v + v') = dot u v + dot u v' := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_smul_right (c : F) (u v : ι → F) : dot u (c • v) = c * dot u v := by
  simp [dot, Finset.mul_sum, mul_left_comm]

end dot

/-- Probability of an event under the uniform distribution on a finite type. -/
noncomputable def prob {Ω : Type} [Fintype Ω] (p : Ω → Prop) : ℝ :=
  open Classical in ((Finset.univ.filter p).card : ℝ) / Fintype.card Ω

/-- A finitely supported probability distribution, as its mass function. -/
def IsDist {α : Type} [Fintype α] (p : α → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- The distribution of `g ω` for uniform `ω`. -/
noncomputable def pushUniform {Ω α : Type} [Fintype Ω] (g : Ω → α) : α → ℝ :=
  fun a => prob fun ω => g ω = a

/-- Statistical (total variation) distance between two mass functions. -/
noncomputable def tvDist {α : Type} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2) * ∑ a, |p a - q a|

/-- Fractional Hamming distance `Δ(u, v)` (paper §3). -/
noncomputable def relDist {P S : Type} [Fintype P] (u v : P → S) : ℝ :=
  prob fun p => u p ≠ v p

end Zook
