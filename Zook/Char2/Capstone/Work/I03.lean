import Zook.Char2.Capstone.Work.I02

/-!
# I03: field-cell length of the blinder proof string (Interfaces REVISION 2)

The length of every round's proof string is the frozen
`len p q sh r = (roundKind (ell p q) sh r).cells` (definitional). This file keeps the one length
fact the capstone consumes: `len_blind`, the blinder round has `n_{S-1} + n2 + 1` field cells
(also when `sh.levels = []`), used by P01. The round-kind position lemmas come from I02.
-/

open Zook.Char2.Bsm2 IOPContract

namespace Zook.Char2.Capstone.I03

open G06R2

/-! ## Lengths per phase -/

section Lens
variable (p q : ℕ) (sh : Shape)

/-- holds even for `sh.levels = []` -/
theorem len_blind : len p q sh (blindIdx (ell p q) sh) = sh.last.n + sh.n2 + 1 := by
  rw [len, I02.roundKind_blind]; rfl

end Lens

end Zook.Char2.Capstone.I03
