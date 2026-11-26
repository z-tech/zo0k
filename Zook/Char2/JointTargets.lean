import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Fin

/-! ZJ01 terminal algebra, not the separate recursive PCS. Rust: joint.rs:28-72.
Every member can have a different degree bound. Forms here extend the source
message form by zeros in padding coordinates; truncation/extension conformance
must be proved when constructing the full protocol.
-/
namespace Zook.Char2.Joint
open scoped BigOperators
variable {F : Type} [Field F] {members : Nat} {degree : Fin members → Nat}

abbrev Coefficients (F : Type) (members : Nat) (degree : Fin members → Nat) :=
  (j : Fin members) → Fin (degree j) → F

def aggregate (forms values : Coefficients F members degree) : F :=
  ∑ j : Fin members, ∑ i : Fin (degree j), forms j i * values j i

def response (source blinder : Coefficients F members degree) (lambda : F) :
    Coefficients F members degree := fun j i => blinder j i + lambda*source j i

def evaluate {d : Nat} (coefficients : Fin d → F) (x : F) : F :=
  ∑ i : Fin d, coefficients i * x^i.val

/-- Response pairs from the same source and blinder at two distinct challenges. -/
def extract (first second : Coefficients F members degree) (lambda₁ lambda₂ : F) :
    Coefficients F members degree :=
  fun j i => (first j i-second j i)/(lambda₁-lambda₂)

/-- High-coefficient random padding, evaluated at the requested oracle points. -/
def paddingEvaluation {q r : Nat} (messageLength : Nat) (points : Fin q → F)
    (padding : Fin r → F) : Fin q → F :=
  fun i => ∑ j : Fin r, padding j * (points i)^(messageLength+j.val)

namespace Targets

/-- J01: one aggregate equation; no individual member blinder claim is public. -/
def aggregate_complete : Prop := ∀ (forms source blinder : Coefficients F members degree)
    (lambda : F),
  aggregate forms (response source blinder lambda) =
    aggregate forms blinder + lambda*aggregate forms source

/-- J02: the original and blinder share query positions, so evaluate both at the same x. -/
def evaluation_complete : Prop := ∀ (source blinder : Coefficients F members degree)
    (lambda : F) (j : Fin members) (x : F),
  evaluate (response source blinder lambda j) x =
    evaluate (blinder j) x + lambda*evaluate (source j) x

/-- J03 is algebra only. It is not a straight-line extractor for the shared contract. -/
def two_response_extract : Prop := ∀ (source blinder : Coefficients F members degree)
    (lambda₁ lambda₂ : F), lambda₁ ≠ lambda₂ →
  extract (response source blinder lambda₁) (response source blinder lambda₂)
    lambda₁ lambda₂ = source

/-- J04: square Vandermonde padding map; zero points are explicitly excluded. -/
def padding_bijective : Prop := ∀ (q messageLength : Nat) (points : Fin q → F),
  Function.Injective points → (∀ i, points i ≠ 0) →
  Function.Bijective (paddingEvaluation (r := q) messageLength points)

/-- J05: the source may have more padding coefficients than queried locations. -/
def padding_surjective : Prop := ∀ (q r messageLength : Nat) (points : Fin q → F),
  q ≤ r → Function.Injective points → (∀ i, points i ≠ 0) →
  Function.Surjective (paddingEvaluation (r := r) messageLength points)

end Targets
end Zook.Char2.Joint
