import Zook.Char2.Capstone.Work.R07
import Zook.Char2.Capstone.Work.I01
import IOPKnowledge.RoundReduction

import IOPKnowledge.PolynomialTest

open Finset Polynomial
open scoped BigOperators
namespace Zook.Char2.Capstone.R08

open IOPContract Zook.Char2.Capstone.I01 IOPKnowledge.PolynomialTest
open Zook.Char2.Bsm2 G06R2

-- `prob` over a fresh full-field challenge from a fiber count: the shared library lemma.
export IOPKnowledge.RoundReduction (prob_le_of_card)

/-! ### λ round -/

section Lam
variable {F : Type} [Field F] {p q : ℕ}
variable (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (pub : FrontPub F p (ell p q))

/-- constant coefficient of `Φ'` in `λ`: `εE(π' + ρ1'ρ2')` -/
def lamC0 (aux : F × F × F × F) : F :=
  pub.ε * eqPoly pub.τ pub.α * (aux.2.2.1 + aux.1 * aux.2.1)

/-- linear coefficient of `Φ'` in `λ`: `εE(σ' + ρ1'b + ρ2'a)` -/
def lamC1 (w : Fin q → F) (aux : F × F × F × F) : F :=
  pub.ε * eqPoly pub.τ pub.α * (aux.2.2.2 + (aux.1 * zB cs pub w + aux.2.1 * zA cs pub w))

/-- quadratic coefficient of `Φ'` in `λ`: `Δ = εE(ab + c) + M'(α) + R` -/
def lamC2 (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F) : F :=
  pub.ε * eqPoly pub.τ pub.α * (zA cs pub w * zB cs pub w + zC cs pub w) +
    frontMask (ell p q) M pub.α + pub.R

/-- **The prefix-fixed λ polynomial** `c0 + c1 X + c2 X²`: a function of `x, τ, ε, α, R` and the
decoded `w', M', aux'` only (all fixed before `λ`); it does not read `pub.lam`, `η`, `T`, `U`. -/
noncomputable def lamPoly (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F) (aux : F × F × F × F) :
    F[X] :=
  quadPoly (lamC0 pub aux) (lamC1 cs pub w aux) (lamC2 cs pub w M)

theorem lamPoly_eval (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F) (aux : F × F × F × F)
    (L : F) : (lamPoly cs pub w M aux).eval L = PhiLam cs { pub with lam := L } w M aux := by
  rw [lamPoly, quadPoly_eval]
  simp only [lamC0, lamC1, lamC2, PhiLam, zA, zB, zC]
  ring

/-- `Δ = Qfront(α) + R` -/
theorem lamC2_eq (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F) :
    lamC2 cs pub w M = Qfront (ell p q) pub.ε pub.τ (rowTable cs pub.x w .A)
      (rowTable cs pub.x w .B) (rowTable cs pub.x w .C) M pub.α + pub.R := by
  simp only [lamC2, Qfront, zA, zB, zC]
  ring

/-- characteristic two: a false claim `Qfront(α) ≠ R` gives a nonzero leading coefficient
`Δ ≠ 0`, whatever `ε·E` is (the λ² coefficient is nonzero even when `εE = 0`). -/
theorem lamC2_ne_zero [CharP F 2] (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F)
    (hne : Qfront (ell p q) pub.ε pub.τ (rowTable cs pub.x w .A) (rowTable cs pub.x w .B)
      (rowTable cs pub.x w .C) M pub.α ≠ pub.R) :
    lamC2 cs pub w M ≠ 0 :=
  fun h => hne (CharTwo.add_eq_zero.mp ((lamC2_eq cs pub w M).symm.trans h))

/-- **R08.1 (frozen `G06R2.R08.lam cs`)**: `Q'(α) ≠ R` ⇒ `Pr_λ[Φ'(λ) = 0] ≤ 2/|F|`. -/
theorem lam_holds [Fintype F] [DecidableEq F] [CharP F 2] : G06R2.R08.lam cs := by
  intro pub w M aux hne
  apply prob_quad _ _ _ (Or.inr (Or.inr (lamC2_ne_zero cs pub w M hne)))
  intro L ok
  exact (lamPoly_eval cs pub w M aux L).trans (of_decide_eq_true ok)

end Lam

/-! ### η round (with T, U elimination) -/

section Eta
variable {F : Type} [Field F] {p q : ℕ}
variable (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (pub : FrontPub F p (ell p q))

/-- **The prefix-fixed η polynomial** `e1 + e2 X + e3 X²` (`e_i = eL_i`): a function of the
public data INCLUDING `λ` and the adaptive responses `(T, U)` and of the decoded `w', M', aux'`;
it never reads `pub.η`. -/
noncomputable def etaPoly (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F) (aux : F × F × F × F) :
    F[X] :=
  quadPoly (eL1 cs pub w aux) (eL2 cs pub w aux) (eL3 cs pub w M aux)

variable [CharP F 2]

/-- **T, U elimination.** If the L1/L2 residuals vanish, the responses `(T, U)` sent after `λ` are
pinned to `(ρ1' + λa, ρ2' + λb)` and `e3 = Φ'(λ)` (R07 `eL3_eq_PhiLam`); hence a false claim
`Φ'(λ) ≠ 0` makes the coefficient vector `(e1, e2, e3)` nonzero for EVERY choice of `(T, U)`. -/
theorem eL_ne_zero (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F) (aux : F × F × F × F)
    (hne : PhiLam cs pub w M aux ≠ 0) :
    eL1 cs pub w aux ≠ 0 ∨ eL2 cs pub w aux ≠ 0 ∨ eL3 cs pub w M aux ≠ 0 := by
  by_contra h
  simp only [not_or, not_not] at h
  exact hne ((R07.eL3_eq_PhiLam cs pub w M aux (CharTwo.add_eq_zero.mp h.1).symm
    (CharTwo.add_eq_zero.mp h.2.1).symm).symm.trans h.2.2)

/-- **The batched claim at η is a root of `etaPoly`** (R07 `I4_holds`, char 2: `S = µ ⇔ S + µ = 0`),
for ARBITRARY decoded `f1, f2`. -/
theorem batched_iff (sh : Shape) (hadm : Level0Adm (N1 p q) sh.level0)
    (f1 : Fin sh.level0.m → Fin sh.level0.K → F) (f2 : Fin sh.K2 → F) (E : F) :
    (∑ c, ∑ i, f1 c i * sigma1 cs { pub with η := E } sh.level0 c i) +
        (∑ i, f2 i * sigma2Init { pub with η := E } sh i) = muBatch cs { pub with η := E } ↔
      (etaPoly cs pub (wpart sh.level0 q f1) (frontMaskOf sh.level0 q (ell p q) f1)
        (auxOf sh f2)).eval E = 0 := by
  have h4 := Zook.Char2.Capstone.R07.I4_holds cs sh hadm { pub with η := E } f1 f2
  rw [etaPoly, quadPoly_eval]
  change _ = eL1 cs pub _ _ + E * eL2 cs pub _ _ + E ^ 2 * eL3 cs pub _ _ _ at h4
  rw [← CharTwo.add_eq_zero, h4]
  constructor <;> intro h <;> linear_combination h

/-- **R08.2 (frozen `G06R2.R08.eta cs sh`)**: `Φ'(λ) ≠ 0` ⇒ the batched claim holds for at most
two `η`, i.e. probability `≤ 2/|F|`. -/
theorem eta_holds [Fintype F] [DecidableEq F] (sh : Shape) : G06R2.R08.eta cs sh := by
  intro hadm pub f1 f2 hne
  apply prob_quad _ _ _ (eL_ne_zero cs pub _ _ _ hne)
  intro E ok
  exact (batched_iff cs pub sh hadm f1 f2 E).mp (of_decide_eq_true ok)

end Eta
end Zook.Char2.Capstone.R08
