import Zook.Char2.Capstone.Work.R07
/-! Prototype W08: `pair_placeLevel0` by Equiv reindexing (finProdFinEquiv, Fin.sum_univ_add)
instead of a hand-built bijection with div/mod uniqueness. Same statement as R07. -/
open Zook.Char2.Bsm2 G06R2
open scoped BigOperators
namespace Proto
variable {F : Type} [Field F]

theorem divNat_pack {m n : ℕ} (c : Fin m) (j : Fin n) : (finProdFinEquiv (c, j)).divNat = c := by
  have h := finProdFinEquiv.symm_apply_apply (c, j); rw [finProdFinEquiv_symm_apply] at h
  exact congrArg Prod.fst h
theorem modNat_pack {m n : ℕ} (c : Fin m) (j : Fin n) : (finProdFinEquiv (c, j)).modNat = j := by
  have h := finProdFinEquiv.symm_apply_apply (c, j); rw [finProdFinEquiv_symm_apply] at h
  exact congrArg Prod.snd h

/-- body cells: column-major message block `Fin m × Fin body ≃ Fin (m*body)` -/
theorem msgCell_bodyBlock (l0 : LevelShape) (V : Fin l0.m → Fin l0.K → F) (n : Fin (l0.m * l0.body)) :
    msgCell l0 V n = V n.divNat (bodyPos l0 n.modNat) := by
  have hB : 0 < l0.body := Nat.pos_of_ne_zero fun h => by have := n.isLt; simp [h] at this
  unfold msgCell; rw [dite_eq_left ⟨hB, n.isLt⟩]; rfl

theorem msgCell_carBlock (l0 : LevelShape) (V : Fin l0.m → Fin l0.K → F) (k : Fin (l0.m * l0.carried)) :
    msgCell l0 V (l0.m * l0.body + k) = V k.divNat (carriedPos l0 k.modNat) := by
  have hC : 0 < l0.carried := Nat.pos_of_ne_zero fun h => by have := k.isLt; simp [h] at this
  unfold msgCell
  rw [dite_eq_right (by omega), dite_eq_left ⟨hC, by simp⟩]
  congr <;> simp

theorem pair_placeLevel0 (l0 : LevelShape) (V : Fin l0.m → Fin l0.K → F) (σ : ℕ → F) :
    (∑ c, ∑ i, V c i * placeLevel0 l0 σ (fun _ _ => 0) c i) =
      ∑ n ∈ Finset.range (l0.m * (l0.body + l0.carried)), msgCell l0 V n * σ n := by
  rw [Nat.mul_add, Finset.sum_range_add, Finset.sum_range, Finset.sum_range,
    ← finProdFinEquiv.sum_comp, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  change ∑ i : Fin (l0.body + l0.κ + l0.carried), _ = _
  have pad : ∀ j : Fin l0.κ,
      placeLevel0 l0 σ (fun _ _ => 0) c (Fin.castAdd l0.carried (Fin.natAdd l0.body j) : Fin l0.K) = 0 :=
    fun j => by simp [placeLevel0, layoutCol]
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [pad, mul_zero, Finset.sum_const_zero, add_zero]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
  · have hj : (Fin.castAdd l0.carried (Fin.castAdd l0.κ j) : Fin l0.K).val < l0.body := by simp
    rw [msgCell_bodyBlock, divNat_pack, modNat_pack, show placeLevel0 l0 σ _ c _ = _ from
      layoutCol_of_body _ _ _ _ _ _ hj, finProdFinEquiv_apply_val]
    exact congrArg₂ (· * ·) rfl (congrArg σ (by simp; ring))
  · have hj : l0.body + l0.κ ≤ (Fin.natAdd (l0.body + l0.κ) j : Fin l0.K).val := by simp
    rw [msgCell_carBlock, divNat_pack, modNat_pack, show placeLevel0 l0 σ _ c _ = _ from
      layoutCol_of_carried _ _ _ _ _ _ hj, finProdFinEquiv_apply_val]
    exact congrArg₂ (· * ·) rfl (congrArg σ (by simp [Nat.mul_comm]; omega))
theorem msgCell_placeLevel0' (l0 : LevelShape) (msg1 : ℕ → F) (pads : Fin l0.m → Fin l0.κ → F)
    (i : ℕ) (hi : i < l0.m * (l0.body + l0.carried)) :
    msgCell l0 (placeLevel0 l0 msg1 pads) i = msg1 i := by
  rcases lt_or_ge i (l0.m * l0.body) with h | h
  · rw [show i = ((⟨i, h⟩ : Fin _) : ℕ) from rfl, msgCell_bodyBlock, placeLevel0,
      layoutCol_of_body _ _ _ _ _ _ (by
      simpa [bodyPos] using Nat.mod_lt i (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h))]
    simp [bodyPos, Fin.divNat, Fin.modNat, Nat.div_add_mod']
  · obtain ⟨k, rfl⟩ : ∃ k, i = l0.m * l0.body + k := ⟨i - l0.m * l0.body, by omega⟩
    rw [show k = ((⟨k, by rw [Nat.mul_add] at hi; omega⟩ : Fin (l0.m * l0.carried)) : ℕ) from rfl,
      msgCell_carBlock, placeLevel0, layoutCol_of_carried _ _ _ _ _ _ (by simp [carriedPos])]
    simp only [carriedPos, Fin.divNat, Fin.modNat]
    congr 1; have := Nat.div_add_mod' k l0.carried; omega

end Proto

example : type_of% @Proto.msgCell_placeLevel0' = type_of% @Zook.Char2.Capstone.R07.msgCell_placeLevel0' := rfl
example : type_of% @Proto.pair_placeLevel0 = type_of% @Zook.Char2.Capstone.R07.pair_placeLevel0 := rfl
#print axioms Proto.pair_placeLevel0
#print axioms Proto.msgCell_placeLevel0'
