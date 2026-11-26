import Zook.Char2.Model.Relation
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Tactic.NormNum

/-! # Easy facts about the bizook relation `Rel`

Membership base cases and decidability — the latter supplies the
`relationDecidable` field the `ProofTargets.Model` bundle needs. -/
namespace Zook.Char2.Model
variable {F : Type} [Field F] {n : Nat}

@[simp] theorem inGF16_zero : inGF16 (0 : F) := by
  unfold inGF16; exact zero_pow (by norm_num)

@[simp] theorem inGF16_one : inGF16 (1 : F) := by
  unfold inGF16; exact one_pow _

/-- `Rel` is decidable when equality in `F` is. -/
instance decidableRel [DecidableEq F] (s : Statement F n) (w : Fin n → F) :
    Decidable (Rel s w) := by
  unfold Rel inGF16
  infer_instance

end Zook.Char2.Model
