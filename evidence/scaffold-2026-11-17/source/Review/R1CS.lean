import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Field.Defs

/-!
# R1CS (ePrint 2026/391, Definition 11.2)

The relation the proof system is built for. The application statement is encoded into it.
-/

namespace Zook

variable {F : Type} [Field F]

/-- An R1CS instance over `n0` public and `ℓ` private variables (Definition 11.2). -/
structure R1CS (F n0 ℓ : Type) [Fintype n0] [Fintype ℓ] where
  A : Matrix (n0 ⊕ ℓ) (n0 ⊕ ℓ) F
  B : Matrix (n0 ⊕ ℓ) (n0 ⊕ ℓ) F
  C : Matrix (n0 ⊕ ℓ) (n0 ⊕ ℓ) F

/-- **Definition 11.2**: `(A z) ∘ (B z) = C z` for `z = (v, w)`. -/
def R1CS.Sat {n0 ℓ : Type} [Fintype n0] [Fintype ℓ] (cs : R1CS F n0 ℓ)
    (v : n0 → F) (w : ℓ → F) : Prop :=
  ∀ i, cs.A.mulVec (Sum.elim v w) i * cs.B.mulVec (Sum.elim v w) i = cs.C.mulVec (Sum.elim v w) i

end Zook
