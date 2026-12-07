import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

namespace IOPKnowledge.RoundCodec
open Polynomial

variable {F : Type*} [Field F]

/-- A compressed degree-`(d+1)` round message: the constant coefficient and the coefficients of
degrees `2, …, d+1`. The linear coefficient is not sent; it is recovered from the running claim. -/
structure Msg (F : Type*) (d : ℕ) where
  c0 : F
  hi : Fin d → F

/-- The round function the verifier reconstructs from the running claim `run`. -/
def decode {d : ℕ} (run : F) (m : Msg F d) (Y : F) : F :=
  m.c0 + (run - 2 * m.c0 - ∑ i, m.hi i) * Y + ∑ i, m.hi i * Y ^ (i.val + 2)

theorem decode_endpoints {d : ℕ} (run : F) (m : Msg F d) :
    decode run m 0 + decode run m 1 = run := by
  simp only [decode]
  have h0 : ∀ i : Fin d, m.hi i * (0 : F) ^ (i.val + 2) = 0 := fun i => by simp
  simp only [h0, Finset.sum_const_zero, one_pow, mul_one, mul_zero, add_zero]
  ring

theorem decode_poly {d : ℕ} (run : F) (m : Msg F d) :
    ∃ p : F[X], p.natDegree ≤ d + 1 ∧ ∀ Y, decode run m Y = p.eval Y := by
  refine ⟨C m.c0 + C (run - 2 * m.c0 - ∑ i, m.hi i) * X + ∑ i, C (m.hi i) * X ^ (i.val + 2),
    ?_, fun Y => by simp [decode, eval_finsetSum]⟩
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
  · rw [natDegree_C]; omega
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))
  · refine (natDegree_sum_le_of_forall_le _ _ fun i _ => ?_)
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- Honest reconstruction: for the true round function `h Y = Σ_e c_e Y^e` of degree `≤ d+1`,
decoding the compressed honest message against the true running claim `h 0 + h 1` gives `h`. -/
theorem decode_honest {d : ℕ} (c : Fin (d + 2) → F) (Y : F) :
    decode ((∑ e, c e * (0 : F) ^ (e : ℕ)) + ∑ e, c e * (1 : F) ^ (e : ℕ))
      (⟨c 0, fun i => c i.succ.succ⟩ : Msg F d) Y = ∑ e, c e * Y ^ (e : ℕ) := by
  simp only [decode, Fin.sum_univ_succ, one_pow, mul_one, pow_zero, Fin.val_zero, Fin.val_succ,
    zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero]
  ring

end IOPKnowledge.RoundCodec
