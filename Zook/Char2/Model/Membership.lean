import Zook.Char2.Model.Relation

/-! # GF(2^16) membership via the squaring chain (completeness C2)

The bizook extended witness encodes `w[m] ∈ GF(2^16)` as a 16-step Frobenius
squaring chain forcing `x^(2^16) = x`. This file proves the chain computes
`x^(2^k)` and so returns to `x` after 16 steps iff `x ∈ GF(2^16)`. -/
namespace Zook.Char2.Model
variable {F : Type} [Field F]

/-- The squaring chain `x, x², x⁴, …`: `squareChain k x = x^(2^k)`. The witness
stores `squareChain 1 … squareChain 15` per member; honest membership forces
`squareChain 16 x = x`. -/
def squareChain : ℕ → F → F
  | 0,     x => x
  | (k+1), x => (squareChain k x) ^ 2

theorem squareChain_eq_pow (k : ℕ) (x : F) : squareChain k x = x ^ (2 ^ k) := by
  induction k with
  | zero => simp [squareChain]
  | succ k ih => rw [squareChain, ih, ← pow_mul, ← pow_succ]

/-- `x ∈ GF(2^16)` exactly when the 16-step squaring chain returns to `x`. -/
theorem inGF16_iff_squareChain (x : F) : inGF16 x ↔ squareChain 16 x = x := by
  unfold inGF16; rw [squareChain_eq_pow]

/-- GF(2^16) is closed under squaring: if `x ∈ GF(2^16)` then `x² ∈ GF(2^16)`.
(The subfield is a ring; here it follows from `(x²)^N = (x^N)²`.) -/
theorem inGF16_sq (x : F) (h : inGF16 x) : inGF16 (x ^ 2) := by
  unfold inGF16 at h ⊢
  rw [← pow_mul, mul_comm, pow_mul, h]

/-- The squaring chain composes: `squareChain (a+b) = squareChain a ∘ squareChain b`. -/
theorem squareChain_add (a b : ℕ) (x : F) :
    squareChain (a + b) x = squareChain a (squareChain b x) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    have h : a + 1 + b = a + b + 1 := Nat.add_right_comm a 1 b
    rw [h]
    show (squareChain (a + b) x) ^ 2 = (squareChain a (squareChain b x)) ^ 2
    rw [ih]

end Zook.Char2.Model
