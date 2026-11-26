import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Nodup

/-! Algebraic reduction targets from product.rs:66-115 and square.rs:65-88.
These targets concern scalar values after evaluating the committed affine forms.
They do not assert commitments bind those values or establish an IOP security bound.
Auxiliary values are deliberately arbitrary in soundness targets: assuming honest
auxiliaries would remove the malicious-prover case that must be proved.
-/
namespace Zook.Char2.Components
open scoped BigOperators
variable {F : Type} [Field F]
open Polynomial

structure ProductAux (F : Type) where
  rho : F
  tau : F
  product : F
  mixed : F

def honestProductAux (a b rho tau : F) : ProductAux F :=
  ⟨rho, tau, rho*tau, rho*b + tau*a⟩

def productChecks (a b c : F) (aux : ProductAux F) (lambda t u : F) : Prop :=
  t = aux.rho + lambda*a ∧ u = aux.tau + lambda*b ∧
  t*u = aux.product + lambda*aux.mixed + lambda^2*c

noncomputable def productPolynomial (a b c : F) (aux : ProductAux F) : Polynomial F :=
  C (aux.rho*aux.tau + aux.product) +
    C (aux.rho*b + aux.tau*a + aux.mixed)*X + C (a*b+c)*X^2

structure SquareAux (F : Type) where
  rho : F
  square : F

def squareChecks (a b : F) (aux : SquareAux F) (lambda t : F) : Prop :=
  t = aux.rho + lambda*a ∧ t^2 = aux.square + lambda^2*b

noncomputable def squarePolynomial (a b : F) (aux : SquareAux F) : Polynomial F :=
  C (aux.rho^2 + aux.square) + C (a^2+b)*X^2

/-- Rust starts batching power at 1 and multiplies it by eta after every row. -/
noncomputable def batchPolynomial {n : Nat} (residuals : Fin n → F) : Polynomial F :=
  ∑ i : Fin n, C (residuals i)*X^i.val

namespace Targets

/-- P01: honest product auxiliaries satisfy all three equations. -/
def product_complete [CharP F 2] : Prop := ∀ a b rho tau lambda : F,
  productChecks a b (a*b) (honestProductAux a b rho tau) lambda
    (rho+lambda*a) (tau+lambda*b)

/-- P02: eliminate the two masked responses; this is the exact quadratic defect. -/
def product_eliminate [CharP F 2] : Prop := ∀ (a b c : F) (aux : ProductAux F) (lambda : F),
  (aux.rho+lambda*a)*(aux.tau+lambda*b) +
    (aux.product+lambda*aux.mixed+lambda^2*c) =
      (productPolynomial a b c aux).eval lambda

/-- P03: false source products give nonzero polynomials despite arbitrary auxiliaries. -/
def product_nonzero [CharP F 2] : Prop := ∀ (a b c : F) (aux : ProductAux F),
  a*b ≠ c → productPolynomial a b c aux ≠ 0

/-- P04: accepted masked equations imply a root. -/
def product_accepts_root [CharP F 2] : Prop := ∀ (a b c : F) (aux : ProductAux F) (lambda t u : F),
  productChecks a b c aux lambda t u → (productPolynomial a b c aux).eval lambda = 0

/-- P05: at most two distinct lambda values can satisfy a false committed product. -/
def product_root_count [CharP F 2] : Prop := ∀ (a b c : F) (aux : ProductAux F), a*b ≠ c →
  ∀ roots : List F, roots.Nodup →
    (∀ x ∈ roots, (productPolynomial a b c aux).eval x = 0) → roots.length ≤ 2

/-- Q01-Q04: analogous statements for the Frobenius-square reduction. -/
def square_complete [CharP F 2] : Prop := ∀ a rho lambda : F,
  squareChecks a (a^2) ⟨rho,rho^2⟩ lambda (rho+lambda*a)

def square_eliminate [CharP F 2] : Prop := ∀ (a b : F) (aux : SquareAux F) (lambda : F),
  (aux.rho+lambda*a)^2 + (aux.square+lambda^2*b) =
    (squarePolynomial a b aux).eval lambda

def square_nonzero [CharP F 2] : Prop := ∀ (a b : F) (aux : SquareAux F),
  a^2 ≠ b → squarePolynomial a b aux ≠ 0

def square_accepts_root [CharP F 2] : Prop := ∀ (a b : F) (aux : SquareAux F) (lambda t : F),
  squareChecks a b aux lambda t → (squarePolynomial a b aux).eval lambda = 0

def square_root_count [CharP F 2] : Prop := ∀ (a b : F) (aux : SquareAux F), a^2 ≠ b →
  ∀ roots : List F, roots.Nodup →
    (∀ x ∈ roots, (squarePolynomial a b aux).eval x = 0) → roots.length ≤ 2

/-- A01-A03: generic batching. Fixed residuals are chosen before eta in the protocol. -/
def batch_coeff [CharP F 2] : Prop := ∀ (n : Nat) (rs : Fin n → F) (i : Fin n),
  (batchPolynomial rs).coeff i.val = rs i

def batch_nonzero [CharP F 2] : Prop := ∀ (n : Nat) (rs : Fin n → F),
  (∃ i, rs i ≠ 0) → batchPolynomial rs ≠ 0

def batch_root_count [CharP F 2] : Prop := ∀ (n : Nat) (rs : Fin n → F), (∃ i, rs i ≠ 0) →
  ∀ roots : List F, roots.Nodup →
    (∀ x ∈ roots, (batchPolynomial rs).eval x = 0) → roots.length ≤ n-1

end Targets
end Zook.Char2.Components
