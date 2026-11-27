import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Sampling a linear code at repeated query positions

A pad generator surjective on distinct rows realizes precisely the observations
that agree at repeated positions. No protocol, schedule, or code family is fixed.
-/

namespace LinearCodes.Sampling
open scoped BigOperators
variable {F : Type} [Field F]

/-- Surjectivity of the pad map at every set of `≤ P` DISTINCT rows realizes any source on an
arbitrary (repeating) tuple whose image has `≤ P` elements, by a single pad vector. -/
theorem exists_shift {X : Type} [DecidableEq X] {P : ℕ} (g : X → Fin P → F)
    (hsurj : ∀ (r : ℕ) (rows : Fin r → X), Function.Injective rows → r ≤ P →
      Function.Surjective (fun pads : Fin P → F => fun i => ∑ j, pads j * g (rows i) j))
    {t : ℕ} (Q : Fin t → X) (hQ : (Finset.univ.image Q).card ≤ P) (v : X → F) :
    ∃ δ : Fin P → F, ∀ i, ∑ j, δ j * g (Q i) j = v (Q i) := by
  set D := Finset.univ.image Q with hD
  let rows : Fin D.card → X := fun k => (D.equivFin.symm k).val
  have hinj : Function.Injective rows :=
    Subtype.val_injective.comp D.equivFin.symm.injective
  obtain ⟨δ, hδ⟩ := hsurj D.card rows hinj hQ (fun k => v (rows k))
  refine ⟨δ, fun i => ?_⟩
  have hmem : Q i ∈ D := Finset.mem_image_of_mem Q (Finset.mem_univ i)
  have hrow : rows (D.equivFin ⟨Q i, hmem⟩) = Q i := by simp [rows]
  have := congrFun hδ (D.equivFin ⟨Q i, hmem⟩)
  simp only at this
  rw [hrow] at this
  exact this

/-- Repeated positions carry equal values; extend those values to the query domain once. -/
theorem exists_sample {X : Type} [DecidableEq X] {P : ℕ} (g : X → Fin P → F)
    (hsurj : ∀ (r : ℕ) (rows : Fin r → X), Function.Injective rows → r ≤ P →
      Function.Surjective (fun pads : Fin P → F => fun i => ∑ j, pads j * g (rows i) j))
    {t : ℕ} (Q : Fin t → X) (hQ : (Finset.univ.image Q).card ≤ P) (Y : Fin t → F)
    (hY : ∀ i i', Q i = Q i' → Y i = Y i') :
    ∃ δ : Fin P → F, ∀ i, ∑ j, δ j * g (Q i) j = Y i := by
  classical
  obtain ⟨δ, hδ⟩ := exists_shift g hsurj Q hQ
    (fun x => if h : ∃ i, Q i = x then Y h.choose else 0)
  refine ⟨δ, fun i => ?_⟩
  have h : ∃ i', Q i' = Q i := ⟨i, rfl⟩
  simpa only [h, ↓reduceDIte, hY _ _ h.choose_spec] using hδ i

end LinearCodes.Sampling
