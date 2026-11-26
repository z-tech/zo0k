import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-! Mathematical targets for packing.rs, degree 128. These are coordinate/trace
identities, never a field homomorphism from 128 independent F2 coordinates.
Concrete field construction, polynomial-basis selection, and trace-dual Gaussian
inversion conformance remain construction tasks. BasisData contains DATA ONLY.
-/
namespace Zook.Char2.Packing
open scoped BigOperators
variable {F : Type} [Field F]

structure BasisData (F : Type) where
  basis : Fin 128 → F
  dual : Fin 128 → F

def trace128 (x : F) : F := ∑ i : Fin 128, x^(2^i.val)
def frobenius (r : Nat) (x : F) : F := x^(2^r)
def bit (b : Bool) : F := if b then 1 else 0
def pack (data : BasisData F) (bits : Fin 128 → Bool) : F :=
  ∑ i : Fin 128, bit (F := F) (bits i) * data.basis i
def coordinate (data : BasisData F) (x : F) (i : Fin 128) : F :=
  trace128 (x * data.dual i)
def unpack [DecidableEq F] (data : BasisData F) (x : F) : Fin 128 → Bool :=
  fun i => decide (coordinate data x i = 1)
def TraceDual (data : BasisData F) : Prop :=
  ∀ i j, trace128 (data.basis i * data.dual j) = if i = j then 1 else 0
def FrobeniusPeriod : Prop := ∀ x : F, frobenius 128 x = x

/-- Exactly the public transformed forms, with inverse Frobenius exponent modulo 128. -/
def form {groups : Nat} (data : BasisData F) (weights : Fin groups → Fin 128 → F)
    (r : Fin 128) (g : Fin groups) : F :=
  frobenius ((128-r.val)%128)
    (∑ i : Fin 128, frobenius r.val (data.dual i) * weights g i)

def ringValue {groups : Nat} (data : BasisData F) (weights : Fin groups → Fin 128 → F)
    (packed : Fin groups → F) : F :=
  ∑ r : Fin 128, frobenius r.val (∑ g : Fin groups, form data weights r g * packed g)

def coordinateValue {groups : Nat} (data : BasisData F)
    (weights : Fin groups → Fin 128 → F) (packed : Fin groups → F) : F :=
  ∑ g : Fin groups, ∑ i : Fin 128, weights g i * coordinate data (packed g) i

def horner (values : List F) : F := values.foldr (fun x rest => x + rest^2) 0

/-- cells[127] is the last independent mask, not an extra stored Horner cell. -/
def HornerConsistent (sigma cells : Fin 128 → F) : Prop :=
  cells ⟨127,by decide⟩ = sigma ⟨127,by decide⟩ ∧
  ∀ i : Fin 127, cells i.castSucc = sigma i.castSucc + (cells i.succ)^2

namespace Targets

/-- K01: linearity of the explicit absolute trace in characteristic two. -/
def trace_add [CharP F 2] : Prop := ∀ x y : F, trace128 (x+y) = trace128 x + trace128 y

/-- K02: coordinate roundtrip, conditional only on the separately-proved duality. -/
def coordinate_roundtrip [CharP F 2] : Prop := ∀ data : BasisData F, TraceDual data →
  ∀ (bits : Fin 128 → Bool) (i : Fin 128),
    coordinate data (pack data bits) i = bit (bits i)

/-- K08: every arbitrary committed field element has these Boolean coordinates.
K02 gives injectivity of pack; equal finite cardinalities give surjectivity.
This is stronger than only proving unpack(pack(bits))=bits. -/
def coordinate_complete [Fintype F] [DecidableEq F] [CharP F 2] : Prop :=
  Fintype.card F = 2^128 → ∀ data : BasisData F, TraceDual data →
    ∀ x : F, pack data (unpack data x) = x

/-- K03: field period implies every trace value is Boolean. -/
def trace_boolean [CharP F 2] : Prop := FrobeniusPeriod (F := F) →
  ∀ x : F, trace128 x = 0 ∨ trace128 x = 1

/-- K04: the transformed F128 forms evaluate exactly the logical bit-weight claim. -/
def ring_identity [CharP F 2] : Prop := FrobeniusPeriod (F := F) →
  ∀ (groups : Nat) (data : BasisData F) (weights : Fin groups → Fin 128 → F)
    (packed : Fin groups → F), ringValue data weights packed = coordinateValue data weights packed

/-- K05: reverse Horner's 127 squarings equal the Frobenius-weighted sum. -/
def horner_expansion [CharP F 2] : Prop := ∀ values : Fin 128 → F,
  horner (List.ofFn values) = ∑ i : Fin 128, frobenius i.val (values i)

/-- K06: the 127 committed square relations force the claimed correction cell. -/
def horner_constraints [CharP F 2] : Prop := ∀ sigma cells : Fin 128 → F, HornerConsistent sigma cells →
  cells ⟨0,by decide⟩ = horner (List.ofFn sigma)

/-- K07: combine linear masked responses and the Horner correction. -/
def masked_correction [CharP F 2] : Prop := ∀ (values sigma : Fin 128 → F),
  horner (List.ofFn fun i => values i + sigma i) =
    horner (List.ofFn values) + horner (List.ofFn sigma)

end Targets
end Zook.Char2.Packing
