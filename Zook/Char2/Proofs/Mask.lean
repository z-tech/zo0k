import Zook.Char2.MaskTargets

/-! Proofs of the M01, M03-M06 normalized-suffix-mask targets (TASKS.txt tasks
03-04). Local linear algebra of the stored masks; not adaptive/joint ZK.
M02 (terminal_suffix) is proved in `Mask2.lean`. -/
namespace Zook.Char2.Mask.Proofs
open scoped BigOperators
variable {F : Type} [Field F] [CharP F 2] {k : Nat}

/-- Characteristic-two cancellation of two repeated summands. -/
private theorem cancel2 (x a b : F) : x + a + b + a + b = x := by
  linear_combination CharTwo.add_self_eq_zero a + CharTwo.add_self_eq_zero b

private theorem aac (a b : F) : a + (a + b) = b := by
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

private theorem Data.ext' {m₁ m₂ : Data F k} (ht : m₁.tail = m₂.tail)
    (hl : ∀ j, m₁.linear j = m₂.linear j) (hq : ∀ j, m₁.quadratic j = m₂.quadratic j)
    (hc : ∀ j, m₁.cubic j = m₂.cubic j) : m₁ = m₂ := by
  cases m₁; cases m₂; simp only [Data.mk.injEq]
  exact ⟨ht, funext hl, funext hq, funext hc⟩

private theorem Obs.ext' {o₁ o₂ : Observation F k} (hi : o₁.initial = o₂.initial)
    (hr : ∀ j, o₁.rounds j = o₂.rounds j) : o₁ = o₂ := by
  cases o₁; cases o₂; simp only [Observation.mk.injEq]
  exact ⟨hi, funext hr⟩

private theorem RM.ext' {a b : RoundMessage F} (h0 : a.c0 = b.c0) (h2 : a.c2 = b.c2)
    (h3 : a.c3 = b.c3) : a = b := by
  cases a; cases b; simp only [RoundMessage.mk.injEq]; exact ⟨h0, h2, h3⟩

/-- M01 -/
theorem compressed_round : Targets.compressed_round (F := F) (k := k) := by
  intro m gamma j
  refine RM.ext' ?_ rfl rfl
  show (polynomial m j).c0 + nextSum m j = ((observe m).rounds j).c0
  simp only [polynomial, normalizedMask, observe]
  by_cases hj : j.val + 1 = k
  · have hns : nextSum m j = 0 := by simp only [nextSum]; rw [dif_neg (by omega)]
    simp [hj, hns]
  · simp [hj]

/-- M03 -/
theorem recover_observe : Targets.recover_observe (F := F) (k := k) := by
  intro hk m
  refine Data.ext' ?_ ?_ (fun j => rfl) (fun j => rfl)
  · show (atRound (observe m) (k - 1)).c0 = m.tail
    rw [atRound, dif_pos (by omega : k - 1 < k)]
    simp only [observe]
    rw [if_pos (by omega : (k - 1) + 1 = k)]
  · intro j
    simp only [recover, observe, atRound]
    by_cases hj0 : j.val = 0
    · rw [if_pos hj0, dif_pos hk]
      rw [show (⟨0, hk⟩ : Fin k) = j from Fin.ext hj0.symm]
      exact cancel2 _ _ _
    · rw [if_neg hj0, dif_pos (by omega : j.val - 1 < k)]
      rw [if_neg (by omega : (j.val - 1) + 1 ≠ k)]
      simp only [nextSum]
      rw [dif_pos (by omega : (j.val - 1) + 1 < k)]
      rw [show (⟨(j.val - 1) + 1, by omega⟩ : Fin k) = j from
        Fin.ext (show (j.val - 1) + 1 = j.val by omega)]
      exact cancel2 _ _ _

/-- M04 -/
theorem observe_recover : Targets.observe_recover (F := F) (k := k) := by
  intro hk o
  refine Obs.ext' ?_ (fun j => ?_)
  · show (if _h : 0 < k then
        (recover o).linear ⟨0, _h⟩ + (recover o).quadratic ⟨0, _h⟩ + (recover o).cubic ⟨0, _h⟩
      else 0) = o.initial
    rw [dif_pos hk]
    simp only [recover, atRound, if_true]
    exact cancel2 _ _ _
  · refine RM.ext' ?_ rfl rfl
    show (if j.val + 1 = k then (recover o).tail else nextSum (recover o) j) = (o.rounds j).c0
    by_cases hj : j.val + 1 = k
    · rw [if_pos hj]
      show (atRound o (k - 1)).c0 = (o.rounds j).c0
      rw [atRound, dif_pos (by omega : k - 1 < k)]
      rw [show (⟨k - 1, by omega⟩ : Fin k) = j from Fin.ext (show k - 1 = j.val by omega)]
    · rw [if_neg hj]
      simp only [nextSum]
      rw [dif_pos (by omega : j.val + 1 < k)]
      simp only [recover, atRound]
      rw [if_neg (by omega : j.val + 1 ≠ 0), dif_pos (by omega : (j.val + 1) - 1 < k)]
      rw [show (⟨(j.val + 1) - 1, by omega⟩ : Fin k) = j from
        Fin.ext (show (j.val + 1) - 1 = j.val by omega)]
      exact cancel2 _ _ _

/-- M05 -/
theorem observation_bijective : Targets.observation_bijective (F := F) (k := k) := by
  intro hk
  exact Function.bijective_iff_has_inverse.mpr
    ⟨recover, recover_observe hk, observe_recover hk⟩

/-- M06 -/
theorem translated_bijective : Targets.translated_bijective (F := F) (k := k) := by
  intro hk delta
  have hself : ∀ o : Observation F k, translate delta (translate delta o) = o := by
    intro o
    refine Obs.ext' ?_ (fun j => RM.ext' ?_ ?_ ?_) <;> exact aac _ _
  have h2 : Function.Bijective (translate delta) :=
    Function.bijective_iff_has_inverse.mpr ⟨translate delta, hself, hself⟩
  exact h2.comp (observation_bijective hk)

end Zook.Char2.Mask.Proofs
