import Zook.Char2.MaskAlgebra
import Mathlib.Algebra.BigOperators.Fin

/-! The actual cubic coefficient formula in r1cs.rs:223-245, shared by the
packed frontend. Global row padding, most-significant-coordinate folding order,
and the link to Circuit.satisfies are still construction tasks.
-/
namespace Zook.Char2.Sumcheck
open scoped BigOperators
variable {F : Type} [Field F]

structure Segment (F : Type) where
  e0 : F
  e1 : F
  a0 : F
  a1 : F
  b0 : F
  b1 : F
  c0 : F
  c1 : F

def interpolate (left right x : F) : F := left + (left+right)*x

def segmentCubic (s : Segment F) : Cubic F :=
  let de := s.e0+s.e1
  let da := s.a0+s.a1
  let db := s.b0+s.b1
  let ab0 := s.a0*s.b0+s.c0
  let ab1 := s.a0*db+da*s.b0+s.c0+s.c1
  let ab2 := da*db
  ⟨s.e0*ab0, s.e0*ab1+de*ab0, s.e0*ab2+de*ab1, de*ab2⟩

def foldedResidual (s : Segment F) (x : F) : F :=
  interpolate s.e0 s.e1 x *
    (interpolate s.a0 s.a1 x * interpolate s.b0 s.b1 x + interpolate s.c0 s.c1 x)

def roundCubic {h : Nat} (segments : Fin h → Segment F) : Cubic F :=
  ⟨∑ i, (segmentCubic (segments i)).c0, ∑ i, (segmentCubic (segments i)).c1,
   ∑ i, (segmentCubic (segments i)).c2, ∑ i, (segmentCubic (segments i)).c3⟩

def combine (epsilon : F) (relation mask : Cubic F) : Cubic F :=
  ⟨epsilon*relation.c0+mask.c0, epsilon*relation.c1+mask.c1,
   epsilon*relation.c2+mask.c2, epsilon*relation.c3+mask.c3⟩

namespace Targets

/-- S01: interpolation endpoints; char two is explicit, not a dropped section variable. -/
def interpolation_endpoints [CharP F 2] : Prop := ∀ a b : F,
  interpolate a b 0 = a ∧ interpolate a b 1 = b

/-- S02: verify every coefficient against the product of interpolated rows. -/
def segment_eval [CharP F 2] : Prop := ∀ (s : Segment F) (x : F),
  (segmentCubic s).eval x = foldedResidual s x

/-- S03: aggregation across all paired rows. -/
def round_eval [CharP F 2] : Prop := ∀ (h : Nat) (segments : Fin h → Segment F) (x : F),
  (roundCubic segments).eval x = ∑ i, foldedResidual (segments i) x

/-- S04: one sumcheck step preserves the Boolean sum of weighted row residuals. -/
def round_boolean_sum [CharP F 2] : Prop := ∀ (h : Nat) (segments : Fin h → Segment F),
  (roundCubic segments).booleanSum = ∑ i,
    let s := segments i
    s.e0*(s.a0*s.b0+s.c0) + s.e1*(s.a1*s.b1+s.c1)

/-- S05: the full cubic is epsilon times the constraint cubic plus its mask. -/
def combined_eval [CharP F 2] : Prop := ∀ (epsilon : F) (relation mask : Cubic F) (x : F),
  (combine epsilon relation mask).eval x = epsilon*relation.eval x + mask.eval x

/-- S06: valid initial rows give zero unmasked Boolean sum. This is not yet global completeness. -/
def satisfied_round_sum [CharP F 2] : Prop := ∀ (h : Nat) (segments : Fin h → Segment F),
  (∀ i, (segments i).a0*(segments i).b0 = (segments i).c0 ∧
    (segments i).a1*(segments i).b1 = (segments i).c1) →
  (roundCubic segments).booleanSum = 0

end Targets
end Zook.Char2.Sumcheck
