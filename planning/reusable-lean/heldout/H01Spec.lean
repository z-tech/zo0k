import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic

/-!
# H01 — held-out round/reduction client: triple-product sumcheck (FROZEN)

Frozen 2026-11-29 by the lead (task F01), before any sumcheck component design (S00).
The solver of H01 may only ADD a separate proof file proving `H01.Completeness` and
`H01.Soundness` (and optionally `H01.PartialReduction`) using public library APIs; this
specification file must not change. Failed applications are evidence about the API.

Client (independent of Zook and of the z-lean inner-product development client):
* three multilinear polynomials `f g h` over an arbitrary finite field; the claim is
  `Σ_{b ∈ {0,1}^n} f(b)·g(b)·h(b)` (degree 3 in each variable, no masks, no char-2);
* round messages are arbitrary Mathlib univariate polynomials chosen by an adaptive, causal
  prover (message `j` may depend only on challenges `r₀ … r_{j-1}`);
* the verifier checks degree ≤ 3 and the endpoint-sum identity in each round and outputs the
  residual claim `P(r) = q_{n-1}(r_{n-1})` (claim reduction: it never evaluates `P` itself).
-/

namespace HeldOut.H01

open Polynomial Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- Substitution for round `j`: coordinates `< j` are challenges, coordinate `j` is the
indeterminate, coordinates `> j` are Boolean. -/
noncomputable def subst (j : ℕ) (r : Fin n → F) (b : Fin n → Fin 2) (i : Fin n) : F[X] :=
  if i.val < j then C (r i) else if i.val = j then X else C ((b i : ℕ) : F)

/-- Boolean assignments that are zero on coordinates `≤ j` (one representative per suffix). -/
def suffixCube (j : ℕ) : Finset (Fin n → Fin 2) :=
  univ.filter fun b => ∀ i : Fin n, i.val ≤ j → b i = 0

/-- The true round polynomial `s_j(X) = Σ_{b ∈ {0,1}^{n-j-1}} P(r₀,…,r_{j-1}, X, b)`. -/
noncomputable def roundPoly (P : MvPolynomial (Fin n) F) (j : ℕ) (r : Fin n → F) : F[X] :=
  ∑ b ∈ suffixCube j, MvPolynomial.aeval (subst j r b) P

/-- The Boolean-hypercube sum of `P`. -/
noncomputable def hsum (P : MvPolynomial (Fin n) F) : F :=
  ∑ b : Fin n → Fin 2, MvPolynomial.eval (fun i => ((b i : ℕ) : F)) P

/-- Multilinear: degree at most one in every variable. -/
def Multilinear (f : MvPolynomial (Fin n) F) : Prop := ∀ i, f.degreeOf i ≤ 1

/-- An adaptive prover strategy. `msg j r` is the round-`j` message. -/
abbrev Strategy (F : Type) [Field F] (n : ℕ) := ℕ → (Fin n → F) → F[X]

/-- Causality: the round-`j` message depends only on the challenges of earlier rounds. -/
def Causal (q : Strategy F n) : Prop :=
  ∀ j (r r' : Fin n → F), (∀ i : Fin n, i.val < j → r i = r' i) → q j r = q j r'

/-- The value the round-`j` message must sum to over `{0,1}`. -/
def target (claim : F) (q : Strategy F n) (r : Fin n → F) (j : Fin n) : F :=
  if h : j.val = 0 then claim
  else (q (j.val - 1) r).eval (r ⟨j.val - 1, by omega⟩)

/-- All round checks of the verifier pass. -/
def Checks (claim : F) (q : Strategy F n) (r : Fin n → F) : Prop :=
  ∀ j : Fin n, (q j.val r).natDegree ≤ 3 ∧
    (q j.val r).eval 0 + (q j.val r).eval 1 = target claim q r j

/-- The residual claim's right-hand side output by the verifier. -/
def residual (claim : F) (q : Strategy F n) (r : Fin n → F) : F :=
  if h : n = 0 then claim else (q (n - 1) r).eval (r ⟨n - 1, by omega⟩)

/-- The honest strategy sends the true round polynomials. -/
noncomputable def honest (P : MvPolynomial (Fin n) F) : Strategy F n := roundPoly P

/-- **Obligation 1 (honest correctness).** For multilinear `f g h`, a true claim, and every
challenge vector: every check passes and the residual claim is true. -/
def Completeness : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (f g h : MvPolynomial (Fin n) F),
    Multilinear f → Multilinear g → Multilinear h →
    ∀ r : Fin n → F,
      Checks (hsum (f * g * h)) (honest (f * g * h)) r ∧
        MvPolynomial.eval r (f * g * h) = residual (hsum (f * g * h)) (honest (f * g * h)) r

open Classical in
/-- **Obligation 2 (adaptive soundness of the reduction).** For multilinear `f g h`, a FALSE
claim and EVERY causal prover strategy, the probability over uniform challenges that all checks
pass AND the output residual claim is true is at most `3n/|F|`. -/
def Soundness : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (f g h : MvPolynomial (Fin n) F),
    Multilinear f → Multilinear g → Multilinear h →
    ∀ (claim : F), claim ≠ hsum (f * g * h) →
    ∀ q : Strategy F n, Causal q →
      ((univ.filter fun r : Fin n → F =>
          Checks claim q r ∧ MvPolynomial.eval r (f * g * h) = residual claim q r).card : ℚ) /
        (Fintype.card F : ℚ) ^ n ≤ 3 * n / Fintype.card F

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- **Negative control (must stay provable; guards against vacuity).** Over `ZMod 5` with
`n = 1`, `f = g = h = X₀`, the claim `0` is false (the true sum is `1`). -/
def NegativeControl : Prop :=
  (0 : ZMod 5) ≠ hsum ((MvPolynomial.X 0 * MvPolynomial.X 0 * MvPolynomial.X 0 :
    MvPolynomial (Fin 1) (ZMod 5)))

end HeldOut.H01
