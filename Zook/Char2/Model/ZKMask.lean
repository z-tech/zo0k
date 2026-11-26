import Zook.Char2.Model.Relation
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring

/-! # Pad uniformity (zero-knowledge ZK1/ZK2)

The honest simulator samples masked values directly because an additive one-time
pad is a bijection: translating a uniform `r` by any constant stays uniform, so
`r + c` (and the whole-vector mask `r + λ·w`) reveals nothing about the hidden
value. -/
namespace Zook.Char2.Model
variable {F : Type} [Field F]

/-- Translation by a constant is a bijection (so an additive pad is uniform). -/
theorem add_const_bijective (c : F) : Function.Bijective (fun r : F => r + c) := by
  constructor
  · intro a b h; exact add_right_cancel h
  · intro y; exact ⟨y - c, by ring⟩

/-- The whole-vector mask `r ↦ r + λ·w` is a per-coordinate bijection (ZK2). -/
theorem mask_bijective (lam w : F) : Function.Bijective (fun r : F => r + lam * w) :=
  add_const_bijective (lam * w)

end Zook.Char2.Model
