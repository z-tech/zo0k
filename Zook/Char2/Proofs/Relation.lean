import Zook.Char2.Relation

/-! Proofs of the B01-B03 Boolean-relation targets (TASKS.txt task 01).
Generic field mathematics; no protocol security is claimed here. -/
namespace Zook.Char2.Relation.Proofs

variable {F : Type} [Field F] {n m : Nat}

private theorem foldl_add_eq {α : Type} (l : List α) (f : α → F) (init : F) :
    l.foldl (fun acc t => acc + f t) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

/-- B01 -/
theorem bits_boolean : Targets.bits_boolean (F := F) (n := n) := by
  intro bits i
  cases hb : bits i <;> simp [ofBits, hb]

/-- B02 -/
theorem boolean_iff_bits : Targets.boolean_iff_bits (F := F) (n := n) := by
  intro w
  constructor
  · intro hw
    classical
    refine ⟨fun i => if w i = 1 then true else false, ?_⟩
    funext i
    simp only [ofBits]
    by_cases h1 : w i = 1
    · simp [h1]
    · have h0 : w i = 0 := (hw i).resolve_right h1
      simp only [if_neg h1]
      simp [h0]
  · rintro ⟨bits, rfl⟩
    exact bits_boolean bits

/-- B03 -/
theorem affine_eval_sum : Targets.affine_eval_sum (F := F) (n := n) := by
  intro a w
  simpa only [Affine.eval] using foldl_add_eq a.terms (fun t => t.2 * w t.1) a.constant

end Zook.Char2.Relation.Proofs
