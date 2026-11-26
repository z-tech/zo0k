import Bizook.Capstone.InterfacesRev2
open Bizook.Bsm2
open scoped BigOperators

namespace CharGen
variable {F : Type} [Field F]

/-- generalized fold: multilinear binding (lerp) -/
def foldOnceG {V : Type} [AddCommGroup V] [Module F V] (θ : F) {m : ℕ} (cols : Fin (2 * m) → V) : Fin m → V :=
  fun i => cols ⟨i, by have := i.isLt; omega⟩ +
    θ • (cols ⟨i + m, by have := i.isLt; omega⟩ - cols ⟨i, by have := i.isLt; omega⟩)

theorem foldOnceG_eq_char2 [CharP F 2] {V : Type} [AddCommGroup V] [Module F V] (θ : F) {m : ℕ}
    (cols : Fin (2 * m) → V) : foldOnceG θ cols = foldOnce θ cols := by
  funext i
  simp only [foldOnceG, foldOnce]
  have h2 : ∀ x : V, x + x = 0 := fun x => by
    rw [← two_smul F x, CharTwo.two_eq_zero, zero_smul]
  congr 2
  generalize cols ⟨i + m, by have := i.isLt; omega⟩ = y
  have := h2 (cols ⟨i, by have := i.isLt; omega⟩)
  generalize cols ⟨i, by have := i.isLt; omega⟩ = x at this ⊢
  rw [add_comm, sub_eq_add_neg, neg_eq_of_add_eq_zero_right this]

/-- generalized compressed-round reconstruction: c1 := run - 2 c0 - c2 - c3 -/
def frontStepG (run : F) (msg : FrontMsg F) (α : F) : F :=
  msg.1 + (run - 2 * msg.1 - msg.2.1 - msg.2.2) * α + msg.2.1 * α ^ 2 + msg.2.2 * α ^ 3
def foldStepG (run : F) (msg : FoldMsg F) (θ : F) : F :=
  msg.1 + (run - 2 * msg.1 - msg.2) * θ + msg.2 * θ ^ 2

theorem frontStepG_eq_char2 [CharP F 2] (run : F) (msg : FrontMsg F) (α : F) :
    frontStepG run msg α = frontStep run msg α := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hn : ∀ x : F, -x = x := fun x => CharTwo.neg_eq x
  simp only [frontStepG, frontStep, h2, zero_mul, sub_zero, sub_eq_add_neg, hn, add_zero]
theorem foldStepG_eq_char2 [CharP F 2] (run : F) (msg : FoldMsg F) (θ : F) :
    foldStepG run msg θ = foldStep run msg θ := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hn : ∀ x : F, -x = x := fun x => CharTwo.neg_eq x
  simp only [foldStepG, foldStep, h2, zero_mul, sub_zero, sub_eq_add_neg, hn, add_zero]

/-- the generalized sum-zero correction `κ = Σ_{j≥2} 2^{j-1}(a_j+b_j) + 2^μ tail` (coins as in `stageUni`) -/
def kappaG (μ : ℕ) (M : Fin (2 * μ) → F) : F :=
  ∑ j ∈ Finset.Icc 2 μ, (2 : F) ^ (j - 1) * (coin M (2 * j - 3) + coin M (2 * j - 2)) +
    (2 : F) ^ μ * stageTail μ M

def stageUniG (μ : ℕ) (M : Fin (2 * μ) → F) (j : ℕ) (Y : F) : F :=
  if j = 1 then coin M 0 * (Y ^ 2 - Y) - kappaG μ M * Y
  else coin M (2 * j - 3) * Y + coin M (2 * j - 2) * Y ^ 2

theorem kappaG_char2 [CharP F 2] (μ : ℕ) (M : Fin (2 * μ) → F) : kappaG μ M = 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  unfold kappaG
  have : ∀ j ∈ Finset.Icc 2 μ, (2 : F) ^ (j - 1) * (coin M (2 * j - 3) + coin M (2 * j - 2)) = 0 := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    obtain ⟨k, hk⟩ : ∃ k, j - 1 = k + 1 := ⟨j - 2, by omega⟩
    rw [hk, pow_succ, h2, mul_zero, zero_mul]
  rw [Finset.sum_eq_zero this]
  rcases Nat.eq_zero_or_pos μ with h | h
  · subst h; simp [stageTail]
  · have hp : (2 : F) ^ μ = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, μ = k + 1 := ⟨μ - 1, by omega⟩
      rw [hk, pow_succ, h2, mul_zero]
    rw [hp, zero_mul, add_zero]

theorem stageUniG_eq_char2 [CharP F 2] (μ : ℕ) (M : Fin (2 * μ) → F) (j : ℕ) (Y : F) :
    stageUniG μ M j Y = stageUni μ M j Y := by
  have hn : ∀ x : F, -x = x := fun x => CharTwo.neg_eq x
  unfold stageUniG stageUni
  split_ifs with h
  · rw [kappaG_char2, zero_mul, sub_zero, sub_eq_add_neg, hn]
  · rfl


/-- generalized σ2-update coefficients of the `2μ` mask cells (existing coin order) -/
def maskCoeffG (μ : ℕ) (θ : Fin μ → F) : Fin (2 * μ) → F := fun i =>
  let c := thetaAt θ 0 * suffixProd θ 0
  if i.val + 1 = 2 * μ then 1 - (2 : F) ^ μ * c
  else if i.val = 0 then (thetaAt θ 0 ^ 2 - thetaAt θ 0) * suffixProd θ 0
  else if i.val % 2 = 1 then
    thetaAt θ ((i.val + 1) / 2) * suffixProd θ ((i.val + 1) / 2) - (2 : F) ^ ((i.val + 1) / 2) * c
  else thetaAt θ (i.val / 2) ^ 2 * suffixProd θ (i.val / 2) - (2 : F) ^ (i.val / 2) * c

theorem maskCoeffG_eq_char2 [CharP F 2] (μ : ℕ) (θ : Fin μ → F) :
    maskCoeffG μ θ = maskCoeff μ θ := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hn : ∀ x : F, -x = x := fun x => CharTwo.neg_eq x
  have hp : ∀ k : ℕ, 1 ≤ k → (2 : F) ^ k = 0 := fun k hk => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ, h2, mul_zero]
  funext i
  unfold maskCoeffG maskCoeff
  by_cases h1 : i.val + 1 = 2 * μ
  · have : 1 ≤ μ := by omega
    rw [if_pos h1, if_pos h1, hp μ this, zero_mul, sub_zero]
  · rw [if_neg h1, if_neg h1]
    by_cases h0 : i.val = 0
    · rw [if_pos h0, if_pos h0, sub_eq_add_neg, hn]
    · rw [if_neg h0, if_neg h0]
      by_cases ho : i.val % 2 = 1
      · have : 1 ≤ (i.val + 1) / 2 := by omega
        rw [if_pos ho, if_pos ho, hp _ this, zero_mul, sub_zero]
      · have : 1 ≤ i.val / 2 := by omega
        rw [if_neg ho, if_neg ho, hp _ this, zero_mul, sub_zero]

end CharGen
