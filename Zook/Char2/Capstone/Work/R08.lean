import Zook.Char2.Capstone.Work.R07
import Zook.Char2.Capstone.Work.I01

/-!
# R08 — random aggregation failure bounds (λ, η rounds; degree 2 each)

Task R08 ("Random aggregation failure bounds"), against the FROZEN `Zook.Char2/Capstone/TargetsRev2.lean`
rev 4 (namespace `G06R2.R08`): `lam cs`, `eta cs sh` and `Target cs sh := lam cs ∧ eta cs sh`, each
with an explicit `[CharP F 2]` binder (REVIEW D5: without it `lam` is false, `Δ = Qfront(α) + R`).

Coin space and freshness. Both challenges (`λ`, `η`) range over ALL of `F` (zero included): the
denominator is `|F|`, never `|F| − 1`. In every statement the polynomial is a function of data
fixed BEFORE the challenge only, and the data are ARBITRARY (malicious decoded `w', M', aux'`,
arbitrary `R`, `T`, `U`), not only honest ones.

* λ round. Fixed before `λ`: the statement `x`, `τ, ε, α`, the sumcheck output `R`, and the
  committed `W1`/`W2` cells (`w', M'` and `aux' = (ρ1', ρ2', π', σ')`). `Φ'(λ)` is the quadratic
  `lamPoly = c0 + c1·λ + c2·λ²` with `c2 = Δ = Qfront(α) + R` (char 2). A false claim
  `Qfront(α) ≠ R` makes `c2 ≠ 0` (nonzero EVEN WHEN `εE = 0`), so `Φ'` has at most two roots.
* η round. Fixed before `η`: everything above plus `λ` and the prover's adaptive responses
  `(T, U)` sent after `λ`. By R07 `I4_holds` the batched claim at `η` is
  `e1 + η·e2 + η²·e3 = 0` (char 2: `S = µ ⇔ S + µ = 0`) with `e_i = eL_i` independent of `η`
  (`etaPoly`). **T, U elimination**: if `e1 = e2 = 0` then `(T, U)` are PINNED to
  `(ρ1' + λa, ρ2' + λb)` by L1/L2, and then R07 `eL3_eq_PhiLam` gives `e3 = Φ'(λ) ≠ 0`; so the
  coefficient vector is nonzero whatever `(T, U)` the prover chose, and at most two `η` pass.

Two layers.

1. `Zook.Char2.Capstone.R08.BatchRoots` (generic, Mathlib + the staged z-lean `FiberConditioning`
   (here: I01's verbatim copy); staged for z-lean at
   `/private/tmp/bizook-swarm/z-lean-work/Upstream/Probability/BatchRoots.lean`, namespace
   `BatchRoots`; VERBATIM copy up to the namespace prefix — delete once pinned in z-lean):
   a NONZERO coefficient list `e : Fin (d+1) → F` fixed before the challenge aggregates
   `Σ e_i x^i` to zero for at most `d` challenges; the quadratic specialisation; ratio and
   conditional product forms.
2. Zook.Char2 instances (`Zook.Char2.Capstone.R08.*`): `lam_holds`, `eta_holds`, `target`,
   `target_field128`, and conditional fixed-prefix forms `condProb_lam_le`, `condProb_eta_le` on
   I01's contract coin space `T × F × E` via `condProb_triple_fresh_field_polynomial_le`.

Reuse: Mathlib `Polynomial` (`card_roots'` through I01 `FiberConditioning.card_fiber_le_natDegree`;
`natDegree_sum_le_of_forall_le`, `natDegree_monomial_le`, `finset_sum_coeff`, `coeff_monomial`),
`CharTwo.add_eq_zero`; integrated I01 (`card_fiber_le_natDegree`, `condRatio_le_of_fiber_card`,
`prob_fiber_eq`, `condProb_triple_fresh_field_polynomial_le`) and R07 (`I4_holds`,
`eL3_eq_PhiLam`). No `sorry`, no `axiom`, no `native_decide`.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial
open scoped BigOperators

/-! ## Generic core (Mathlib + staged `FiberConditioning`; staged for z-lean) -/

namespace Zook.Char2.Capstone.R08.BatchRoots

open Zook.Char2.Capstone.I01.FiberConditioning

variable {F : Type*} [Field F]

/-- The aggregation polynomial `Σ_i e_i X^i` of a coefficient list `e : Fin n → F`. -/
noncomputable def batchPoly {n : ℕ} (e : Fin n → F) : F[X] :=
  ∑ i : Fin n, monomial (i : ℕ) (e i)

theorem batchPoly_eval {n : ℕ} (e : Fin n → F) (x : F) :
    (batchPoly e).eval x = ∑ i : Fin n, e i * x ^ (i : ℕ) := by
  simp [batchPoly, eval_finsetSum, eval_monomial]

theorem batchPoly_coeff {n : ℕ} (e : Fin n → F) (i : Fin n) : (batchPoly e).coeff i = e i := by
  simp only [batchPoly, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [ite_eq_right]
    exact fun h => hj (Fin.ext h)
  · simp

/-- A nonzero coefficient list gives a nonzero aggregation polynomial. -/
theorem batchPoly_ne_zero {n : ℕ} (e : Fin n → F) (he : e ≠ 0) : batchPoly e ≠ 0 := by
  intro h
  apply he
  funext i
  rw [← batchPoly_coeff e i, h, coeff_zero]
  rfl

theorem batchPoly_natDegree_le {d : ℕ} (e : Fin (d + 1) → F) : (batchPoly e).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp i.isLt)

/-- **Batch roots.** A NONZERO list of `d + 1` residual claims fixed before the challenge
aggregates to zero (`Σ e_i x^i = 0`) for at most `d` challenges of `F` (zero included); any
event forcing that aggregation has at most `d` elements. -/
theorem card_batch_le [Fintype F] {d : ℕ} (e : Fin (d + 1) → F) (he : e ≠ 0)
    (event : F → Prop) [DecidablePred event]
    (hroot : ∀ x, event x → ∑ i : Fin (d + 1), e i * x ^ (i : ℕ) = 0) :
    (univ.filter event).card ≤ d :=
  (card_fiber_le_natDegree id Function.injective_id _ (batchPoly_ne_zero e he) event
    fun x hx => by rw [id, batchPoly_eval]; exact hroot x hx).trans (batchPoly_natDegree_le e)

/-- The quadratic aggregation polynomial `a + bX + cX²`. -/
noncomputable def quadPoly (a b c : F) : F[X] := batchPoly ![a, b, c]

theorem quadPoly_eval (a b c x : F) : (quadPoly a b c).eval x = a + b * x + c * x ^ 2 := by
  simp [quadPoly, batchPoly_eval, Fin.sum_univ_three]

theorem quadPoly_natDegree_le (a b c : F) : (quadPoly a b c).natDegree ≤ 2 :=
  batchPoly_natDegree_le _

theorem quadPoly_ne_zero {a b c : F} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : quadPoly a b c ≠ 0 := by
  refine batchPoly_ne_zero _ fun h0 => ?_
  have h0' : ∀ i, (![a, b, c] : Fin 3 → F) i = 0 := fun i => congrFun h0 i
  rcases h with h | h | h
  · exact h (h0' 0)
  · exact h (h0' 1)
  · exact h (h0' 2)

/-- **Quadratic batch.** `a + bx + cx² = 0` with `(a, b, c) ≠ 0` for at most two `x ∈ F`. -/
theorem card_quad_le [Fintype F] (a b c : F) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (event : F → Prop) [DecidablePred event] (hroot : ∀ x, event x → a + b * x + c * x ^ 2 = 0) :
    (univ.filter event).card ≤ 2 :=
  (card_fiber_le_natDegree id Function.injective_id _ (quadPoly_ne_zero h) event
    fun x hx => by rw [id, quadPoly_eval]; exact hroot x hx).trans (quadPoly_natDegree_le a b c)

/-- Ratio form of `card_batch_le` (uniform challenge on all of `F`). -/
theorem ratio_batch_le [Fintype F] {d : ℕ} (e : Fin (d + 1) → F) (he : e ≠ 0)
    (event : F → Prop) [DecidablePred event]
    (hroot : ∀ x, event x → ∑ i : Fin (d + 1), e i * x ^ (i : ℕ) = 0) :
    ((univ.filter event).card : ℚ) / Fintype.card F ≤ (d : ℚ) / Fintype.card F :=
  div_le_div_of_nonneg_right (by exact_mod_cast card_batch_le e he event hroot)
    (Nat.cast_nonneg _)

/-- **Conditional batch roots** on the uniform product `P × F`: the coefficient list `e p` is
fixed by the prior coins `p` (never by the fresh challenge) and nonzero under the condition; the
bad event may adapt to the challenge but forces the aggregation to vanish. -/
theorem condRatio_batch_le [Fintype F] {P : Type*} [Fintype P] {d : ℕ} (e : P → Fin (d + 1) → F)
    (cond : P → Prop) [DecidablePred cond] (bad : P → F → Prop) [∀ p x, Decidable (bad p x)]
    (hne : ∀ p, cond p → e p ≠ 0)
    (hroot : ∀ p x, cond p → bad p x → ∑ i : Fin (d + 1), e p i * x ^ (i : ℕ) = 0) :
    ((univ.filter fun z : P × F => bad z.1 z.2 ∧ cond z.1).card : ℚ) /
      (univ.filter fun z : P × F => cond z.1).card ≤ (d : ℚ) / Fintype.card F :=
  condRatio_le_of_fiber_card cond bad d fun p hp =>
    card_batch_le (e p) (hne p hp) (bad p) fun x hx => hroot p x hp hx

end Zook.Char2.Capstone.R08.BatchRoots

/-! ## Zook.Char2 instances -/

namespace Zook.Char2.Capstone.R08

open IOPContract Zook.Char2.Capstone.I01 Zook.Char2.Capstone.R08.BatchRoots
open Zook.Char2.Bsm2 G06R2

section Prob
variable {F : Type} [Field F] [Fintype F]

/-- `prob` over a fresh full-field challenge from a fiber count (`prob_fiber_eq`). -/
theorem prob_le_of_card (event : F → Bool) (d : ℕ)
    (h : (univ.filter fun Y => event Y = true).card ≤ d) :
    prob event ≤ (d : ℚ) / Fintype.card F := by
  rw [prob_fiber_eq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

end Prob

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

theorem lamPoly_natDegree_le (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F)
    (aux : F × F × F × F) : (lamPoly cs pub w M aux).natDegree ≤ 2 :=
  quadPoly_natDegree_le _ _ _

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
    lamC2 cs pub w M ≠ 0 := by
  rw [lamC2_eq]
  exact fun h => hne (CharTwo.add_eq_zero.mp h)

theorem lamPoly_ne_zero [CharP F 2] (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F)
    (aux : F × F × F × F)
    (hne : Qfront (ell p q) pub.ε pub.τ (rowTable cs pub.x w .A) (rowTable cs pub.x w .B)
      (rowTable cs pub.x w .C) M pub.α ≠ pub.R) :
    lamPoly cs pub w M aux ≠ 0 :=
  quadPoly_ne_zero (Or.inr (Or.inr (lamC2_ne_zero cs pub w M hne)))

/-- λ-round fiber count: at most TWO challenges `λ` make `Φ'(λ) = 0` -/
theorem card_lam_le [Fintype F] [CharP F 2] (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F)
    (aux : F × F × F × F)
    (hne : Qfront (ell p q) pub.ε pub.τ (rowTable cs pub.x w .A) (rowTable cs pub.x w .B)
      (rowTable cs pub.x w .C) M pub.α ≠ pub.R)
    (event : F → Prop) [DecidablePred event]
    (hroot : ∀ L, event L → PhiLam cs { pub with lam := L } w M aux = 0) :
    (univ.filter event).card ≤ 2 :=
  (FiberConditioning.card_fiber_le_natDegree id Function.injective_id _
    (lamPoly_ne_zero cs pub w M aux hne) event
    fun L hL => by rw [id, lamPoly_eval]; exact hroot L hL).trans
    (lamPoly_natDegree_le cs pub w M aux)

/-- **R08.1 (frozen `G06R2.R08.lam cs`)**: `Q'(α) ≠ R` ⇒ `Pr_λ[Φ'(λ) = 0] ≤ 2/|F|`. -/
theorem lam_holds [Fintype F] [DecidableEq F] [CharP F 2] : G06R2.R08.lam cs := by
  intro pub w M aux hne
  have h := prob_le_of_card (fun L : F => decide (PhiLam cs { pub with lam := L } w M aux = 0)) 2
    (card_lam_le cs pub w M aux hne _ fun _ h => of_decide_eq_true h)
  simpa using h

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

theorem etaPoly_natDegree_le (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F)
    (aux : F × F × F × F) : (etaPoly cs pub w M aux).natDegree ≤ 2 :=
  quadPoly_natDegree_le _ _ _

/-- `etaPoly` does not depend on the η field of the record (it is fixed before η). -/
theorem etaPoly_eta (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F) (aux : F × F × F × F)
    (E : F) : etaPoly cs { pub with η := E } w M aux = etaPoly cs pub w M aux := rfl

variable [CharP F 2]

/-- **T, U elimination.** If the L1/L2 residuals vanish, the responses `(T, U)` sent after `λ` are
pinned to `(ρ1' + λa, ρ2' + λb)` and `e3 = Φ'(λ)` (R07 `eL3_eq_PhiLam`); hence a false claim
`Φ'(λ) ≠ 0` makes the coefficient vector `(e1, e2, e3)` nonzero for EVERY choice of `(T, U)`. -/
theorem eL_ne_zero (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F) (aux : F × F × F × F)
    (hne : PhiLam cs pub w M aux ≠ 0) :
    eL1 cs pub w aux ≠ 0 ∨ eL2 cs pub w aux ≠ 0 ∨ eL3 cs pub w M aux ≠ 0 := by
  by_cases h1 : eL1 cs pub w aux = 0
  · by_cases h2 : eL2 cs pub w aux = 0
    · refine Or.inr (Or.inr ?_)
      have hT : pub.T = aux.1 + pub.lam * zA cs pub w := (CharTwo.add_eq_zero.mp h1).symm
      have hU : pub.U = aux.2.1 + pub.lam * zB cs pub w := (CharTwo.add_eq_zero.mp h2).symm
      rw [Zook.Char2.Capstone.R07.eL3_eq_PhiLam cs pub w M aux hT hU]
      exact hne
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1

theorem etaPoly_ne_zero (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F) (aux : F × F × F × F)
    (hne : PhiLam cs pub w M aux ≠ 0) : etaPoly cs pub w M aux ≠ 0 :=
  quadPoly_ne_zero (eL_ne_zero cs pub w M aux hne)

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

/-- η-round fiber count: at most TWO challenges `η` satisfy the batched claim -/
theorem card_eta_le [Fintype F] (sh : Shape) (hadm : Level0Adm (N1 p q) sh.level0)
    (f1 : Fin sh.level0.m → Fin sh.level0.K → F) (f2 : Fin sh.K2 → F)
    (hne : PhiLam cs pub (wpart sh.level0 q f1) (frontMaskOf sh.level0 q (ell p q) f1)
      (auxOf sh f2) ≠ 0)
    (event : F → Prop) [DecidablePred event]
    (hev : ∀ E, event E →
      (∑ c, ∑ i, f1 c i * sigma1 cs { pub with η := E } sh.level0 c i) +
        (∑ i, f2 i * sigma2Init { pub with η := E } sh i) = muBatch cs { pub with η := E }) :
    (univ.filter event).card ≤ 2 :=
  (FiberConditioning.card_fiber_le_natDegree id Function.injective_id _
    (etaPoly_ne_zero cs pub _ _ _ hne) event
    fun E hE => (batched_iff cs pub sh hadm f1 f2 E).mp (hev E hE)).trans
    (etaPoly_natDegree_le cs pub _ _ _)

/-- **R08.2 (frozen `G06R2.R08.eta cs sh`)**: `Φ'(λ) ≠ 0` ⇒ the batched claim holds for at most
two `η`, i.e. probability `≤ 2/|F|`. -/
theorem eta_holds [Fintype F] [DecidableEq F] (sh : Shape) : G06R2.R08.eta cs sh := by
  intro hadm pub f1 f2 hne
  have h := prob_le_of_card (fun E : F => decide (
      (∑ c, ∑ i, f1 c i * sigma1 cs { pub with η := E } sh.level0 c i) +
        (∑ i, f2 i * sigma2Init { pub with η := E } sh i) = muBatch cs { pub with η := E })) 2
    (card_eta_le cs pub sh hadm f1 f2 hne _ fun _ h => of_decide_eq_true h)
  simpa using h

end Eta

/-! ### The frozen closure -/

/-- **frozen target** `G06R2.R08.Target cs sh` (rev 4; every finite field of characteristic two) -/
theorem target {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} [CharP F 2]
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (sh : Shape) :
    G06R2.R08.Target cs sh :=
  ⟨lam_holds cs, eta_holds cs sh⟩

/-- concrete instance: GF(2^128) -/
theorem target_field128 [DecidableEq Zook.Char2.Capstone.Field128] {p q : ℕ}
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem Zook.Char2.Capstone.Field128 p q) (sh : Shape) :
    G06R2.R08.Target cs sh := target cs sh

/-! ### Conditional fixed-prefix forms (I01 contract coin space `T × F × E`)

Prior coins `T` (malicious prover coins; earlier challenges enter through `history`), the FRESH
full-field challenge, independent extractor coins `E`. Every datum is a function `Prefix → E → _`
evaluated at `(history t, e)`, so the polynomial handed to I01 is fixed before the challenge BY
TYPE; the condition depends on `(t, e)`; the event may adapt to the challenge but forces a root.
For η the prefix includes `λ` and the adaptive `(T, U)` (inside `pubOf`). -/

section Conditional
variable {F : Type} [Field F] [Fintype F] {p q : ℕ}
variable {T E Prefix : Type} [Fintype T] [Fintype E]

/-- **λ round, conditional form** (characteristic two): `Pr[event | cond] ≤ 2/|F|`. -/
theorem condProb_lam_le [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (history : T → Prefix) (pubOf : Prefix → E → FrontPub F p (ell p q))
    (wOf : Prefix → E → Fin q → F) (MOf : Prefix → E → Fin (3 * ell p q + 1) → F)
    (auxOf' : Prefix → E → F × F × F × F) (cond : T → E → Bool) (event : T → F → E → Bool)
    (hne : ∀ t e, cond t e = true →
      Qfront (ell p q) (pubOf (history t) e).ε (pubOf (history t) e).τ
        (rowTable cs (pubOf (history t) e).x (wOf (history t) e) .A)
        (rowTable cs (pubOf (history t) e).x (wOf (history t) e) .B)
        (rowTable cs (pubOf (history t) e).x (wOf (history t) e) .C)
        (MOf (history t) e) (pubOf (history t) e).α ≠ (pubOf (history t) e).R)
    (hroot : ∀ t L e, cond t e = true → event t L e = true →
      PhiLam cs { pubOf (history t) e with lam := L } (wOf (history t) e) (MOf (history t) e)
        (auxOf' (history t) e) = 0) :
    condProb (Ω := T × F × E) (fun ω => event ω.1 ω.2.1 ω.2.2) (fun ω => cond ω.1 ω.2.2) ≤
      2 / (Fintype.card F : ℚ) := by
  have h := condProb_triple_fresh_field_polynomial_le history
    (fun pre e => lamPoly cs (pubOf pre e) (wOf pre e) (MOf pre e) (auxOf' pre e)) cond event 2
    (fun t e hc => lamPoly_ne_zero cs _ _ _ _ (hne t e hc))
    (fun t e _ => lamPoly_natDegree_le cs _ _ _ _)
    (fun t L e hc hev => by rw [lamPoly_eval]; exact hroot t L e hc hev)
  simpa using h

/-- **η round, conditional form** (characteristic two): `Pr[event | cond] ≤ 2/|F|`. The record
`pubOf` (fixed before η) carries `λ` and the adaptive `(T, U)`; the event is the batched claim at
the fresh `η`. -/
theorem condProb_eta_le [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (sh : Shape) (hadm : Level0Adm (N1 p q) sh.level0)
    (history : T → Prefix) (pubOf : Prefix → E → FrontPub F p (ell p q))
    (f1Of : Prefix → E → Fin sh.level0.m → Fin sh.level0.K → F) (f2Of : Prefix → E → Fin sh.K2 → F)
    (cond : T → E → Bool) (event : T → F → E → Bool)
    (hne : ∀ t e, cond t e = true →
      PhiLam cs (pubOf (history t) e) (wpart sh.level0 q (f1Of (history t) e))
        (frontMaskOf sh.level0 q (ell p q) (f1Of (history t) e)) (auxOf sh (f2Of (history t) e)) ≠ 0)
    (hev : ∀ t η e, cond t e = true → event t η e = true →
      (∑ c, ∑ i, f1Of (history t) e c i * sigma1 cs { pubOf (history t) e with η := η } sh.level0 c i) +
        (∑ i, f2Of (history t) e i * sigma2Init { pubOf (history t) e with η := η } sh i) =
          muBatch cs { pubOf (history t) e with η := η }) :
    condProb (Ω := T × F × E) (fun ω => event ω.1 ω.2.1 ω.2.2) (fun ω => cond ω.1 ω.2.2) ≤
      2 / (Fintype.card F : ℚ) := by
  have h := condProb_triple_fresh_field_polynomial_le history
    (fun pre e => etaPoly cs (pubOf pre e) (wpart sh.level0 q (f1Of pre e))
      (frontMaskOf sh.level0 q (ell p q) (f1Of pre e)) (auxOf sh (f2Of pre e))) cond event 2
    (fun t e hc => etaPoly_ne_zero cs _ _ _ _ (hne t e hc))
    (fun t e _ => etaPoly_natDegree_le cs _ _ _ _)
    (fun t η e hc hev' => (batched_iff cs _ sh hadm _ _ η).mp (hev t η e hc hev'))
  simpa using h

end Conditional

end Zook.Char2.Capstone.R08
