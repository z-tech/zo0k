import Zook.Char2.Capstone.TargetsRev2
import Zook.Char2.Capstone.Work.R01
import Zook.Char2.Capstone.Work.I01

/-!
# R02 — row randomization: Schwartz–Zippel failure bound `ℓ/|F|`

Task R02 ("Row-randomization failure bound"), against the FROZEN `Zook.Char2/Capstone/TargetsRev2.lean`
rev 3 (`G06R2.R02.Target`).

Coin space. The row point `τ ∈ F^ℓ` is drawn uniformly from ALL of `Fin ℓ → F` (zero coordinates
included), so the denominator is `|F|`, not `|F| - 1`. In the conditional forms the residual
(i.e. `cs`, `x`, `w`) is a function of the prior coins / transcript prefix and independent
extractor coins only; it is fixed BEFORE `τ` and never depends on `τ`. The bad event may adapt
to `τ` but must force a root of that fixed residual polynomial.

Two layers.

1. `Zook.Char2.Capstone.R02.SchwartzZippelFiber` (generic, Mathlib-only; staged for z-lean at
   `/private/tmp/bizook-swarm/z-lean-work/Upstream/Probability/SchwartzZippelFiber.lean`,
   namespace `SchwartzZippelFiber`): Mathlib's `MvPolynomial.schwartz_zippel_totalDegree`
   (`Mathlib.Algebra.MvPolynomial.SchwartzZippel`, imported transitively via `TargetsRev2`) at
   `S = univ`, read as an exact `ℚ` count ratio on the full cube `Fin n → F`, the multilinear
   degree bound `totalDegree ≤ n` from `degreeOf ≤ 1`, and the conditional product-coin ratio
   (`condRatio_le_of_fresh_mvPolynomial`, via I01 `FiberConditioning.condRatio_le_of_fiber`).
   VERBATIM copy of the staged file up to the namespace prefix; delete once pinned in z-lean.
2. Contract adapters (`Zook.Char2.Capstone.R02.*`): `IOPContract.prob` form, the conditional
   fixed-prefix form through I01's `condProb_triple_le_of_fiber` (coin space `T × (Fin n → F) × E`),
   and the residual instance: `target : G06R2.R02.Target`.

Nonzeroness: `residualMLE ≠ 0` is the frozen premise; `¬ cs.Sat x w` gives it by R01 `satIff`
(F03: nonzero residual vector ⇔ nonzero MLE, via Boolean-cube evaluation, no Boolean-witness
hypothesis). Degree: F03 `residualMLE_degreeOf_le` (ArkLib `MLE_degreeOf`).

No `sorry`, no `axiom`, no `native_decide`.
-/

open Finset MvPolynomial
open scoped BigOperators

/-! ## Generic core (Mathlib only; staged for z-lean) -/

namespace Zook.Char2.Capstone.R02.SchwartzZippelFiber

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

omit [Fintype F] [DecidableEq F] in
/-- A polynomial of individual degree `≤ 1` in each of `n` variables has total degree `≤ n`. -/
theorem totalDegree_le_of_degreeOf_le_one (P : MvPolynomial (Fin n) F)
    (h : ∀ i, degreeOf i P ≤ 1) : P.totalDegree ≤ n := by
  refine Finset.sup_le fun m hm => ?_
  calc (m.sum fun _ e => e) = ∑ i, m i := Finsupp.sum_fintype _ _ (fun _ => rfl)
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => (monomial_le_degreeOf i hm).trans (h i)
    _ = n := by simp

/-- **Schwartz–Zippel on the full cube** (exact `ℚ` ratio). A nonzero `P` vanishes on at most a
`totalDegree P / |F|` fraction of ALL points `τ : Fin n → F` (zero coordinates included). -/
theorem card_roots_ratio_le (P : MvPolynomial (Fin n) F) (hP : P ≠ 0) :
    ((univ.filter fun τ : Fin n → F => eval τ P = 0).card : ℚ) / Fintype.card (Fin n → F) ≤
      (P.totalDegree : ℚ) / Fintype.card F := by
  have h := schwartz_zippel_totalDegree hP (univ : Finset F)
  rw [Fintype.piFinset_univ, card_univ] at h
  have h' := (NNRat.cast_le (K := ℚ)).mpr h
  push_cast at h'
  simpa [Fintype.card_fun, Fintype.card_fin] using h'

/-- Any event forcing a root of a nonzero `P` has the same bound. -/
theorem card_event_ratio_le (P : MvPolynomial (Fin n) F) (hP : P ≠ 0) (d : ℕ)
    (hdeg : P.totalDegree ≤ d) (event : (Fin n → F) → Prop) [DecidablePred event]
    (hroot : ∀ τ, event τ → eval τ P = 0) :
    ((univ.filter event).card : ℚ) / Fintype.card (Fin n → F) ≤ (d : ℚ) / Fintype.card F := by
  calc ((univ.filter event).card : ℚ) / Fintype.card (Fin n → F)
      ≤ ((univ.filter fun τ : Fin n → F => eval τ P = 0).card : ℚ) / Fintype.card (Fin n → F) := by
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact_mod_cast card_le_card fun τ hτ => by
          simp only [mem_filter, mem_univ, true_and] at hτ ⊢
          exact hroot τ hτ
    _ ≤ (P.totalDegree : ℚ) / Fintype.card F := card_roots_ratio_le P hP
    _ ≤ (d : ℚ) / Fintype.card F := by gcongr

/-- Multilinear corollary: bound `n/|F|`. -/
theorem card_event_ratio_le_of_multilinear (P : MvPolynomial (Fin n) F) (hP : P ≠ 0)
    (hml : ∀ i, degreeOf i P ≤ 1) (event : (Fin n → F) → Prop) [DecidablePred event]
    (hroot : ∀ τ, event τ → eval τ P = 0) :
    ((univ.filter event).card : ℚ) / Fintype.card (Fin n → F) ≤ (n : ℚ) / Fintype.card F :=
  card_event_ratio_le P hP n (totalDegree_le_of_degreeOf_le_one P hml) event hroot

/-- **Conditional fresh-point bound** on the uniform product `P' × (Fin n → F)`. The polynomial
`polynomial p` is fixed by the prior coins `p` (never by `τ`); the condition depends on `p` only;
the bad event may adapt to `τ` but forces a root. -/
theorem condRatio_le_of_fresh_mvPolynomial {P' : Type*} [Fintype P']
    (polynomial : P' → MvPolynomial (Fin n) F) (cond : P' → Prop) [DecidablePred cond]
    (bad : P' → (Fin n → F) → Prop) [∀ p τ, Decidable (bad p τ)] (d : ℕ)
    (hne : ∀ p, cond p → polynomial p ≠ 0) (hdeg : ∀ p, cond p → (polynomial p).totalDegree ≤ d)
    (hroot : ∀ p τ, cond p → bad p τ → eval τ (polynomial p) = 0) :
    ((univ.filter fun z : P' × (Fin n → F) => bad z.1 z.2 ∧ cond z.1).card : ℚ) /
      (univ.filter fun z : P' × (Fin n → F) => cond z.1).card ≤ (d : ℚ) / Fintype.card F :=
  I01.FiberConditioning.condRatio_le_of_fiber cond bad
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) fun p hp =>
      card_event_ratio_le _ (hne p hp) d (hdeg p hp) (bad p) fun τ h => hroot p τ hp h

end Zook.Char2.Capstone.R02.SchwartzZippelFiber

/-! ## Contract adapters and the frozen target -/

namespace Zook.Char2.Capstone.R02

open IOPContract Zook.Char2.Capstone.I01
open Zook.Char2.Bsm2 Zook.Char2.Capstone.R1CSIndex

section Generic

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- `prob` form of fresh-point Schwartz–Zippel with an event that may adapt to `τ`. -/
theorem prob_le_of_root (P : MvPolynomial (Fin n) F) (hP : P ≠ 0) (d : ℕ)
    (hdeg : P.totalDegree ≤ d) (event : (Fin n → F) → Bool)
    (hroot : ∀ τ, event τ = true → eval τ P = 0) :
    prob event ≤ (d : ℚ) / Fintype.card F := by
  rw [prob_fiber_eq]
  exact SchwartzZippelFiber.card_event_ratio_le P hP d hdeg (fun τ => event τ = true) hroot

/-- `Pr_τ[P(τ) = 0] ≤ totalDegree P / |F|` for nonzero `P`, `τ` uniform on all of `F^n`. -/
theorem prob_eval_eq_zero_le (P : MvPolynomial (Fin n) F) (hP : P ≠ 0) :
    prob (fun τ : Fin n → F => decide (eval τ P = 0)) ≤ (P.totalDegree : ℚ) / Fintype.card F :=
  prob_le_of_root P hP _ le_rfl _ fun _ h => of_decide_eq_true h

/-- **Conditional fixed-prefix form** (I01 contract coin space `T × (Fin n → F) × E`). The
polynomial `polynomial (history t) e` is fixed by the prior coins `t` (through the prefix) and the
independent extractor coins `e`, BEFORE the fresh row point `τ`; the event may adapt to `τ` but
forces a root. Bound `d/|F|` (full field, zero included). -/
theorem condProb_triple_fresh_mvPolynomial_le {T E Prefix : Type} [Fintype T] [Fintype E]
    (history : T → Prefix) (polynomial : Prefix → E → MvPolynomial (Fin n) F)
    (cond : T → E → Bool) (event : T → (Fin n → F) → E → Bool) (d : ℕ)
    (hne : ∀ t e, cond t e = true → polynomial (history t) e ≠ 0)
    (hdeg : ∀ t e, cond t e = true → (polynomial (history t) e).totalDegree ≤ d)
    (hroot : ∀ t τ e, cond t e = true → event t τ e = true →
      eval τ (polynomial (history t) e) = 0) :
    condProb (Ω := T × (Fin n → F) × E) (fun ω => event ω.1 ω.2.1 ω.2.2)
      (fun ω => cond ω.1 ω.2.2) ≤ (d : ℚ) / Fintype.card F :=
  condProb_triple_le_of_fiber cond event (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    fun t e hc => prob_le_of_root _ (hne t e hc) d (hdeg t e hc) _ fun τ h => hroot t τ e hc h

/-- Multilinear conditional form: bound `n/|F|`. -/
theorem condProb_triple_fresh_multilinear_le {T E Prefix : Type} [Fintype T] [Fintype E]
    (history : T → Prefix) (polynomial : Prefix → E → MvPolynomial (Fin n) F)
    (cond : T → E → Bool) (event : T → (Fin n → F) → E → Bool)
    (hne : ∀ t e, cond t e = true → polynomial (history t) e ≠ 0)
    (hml : ∀ t e, cond t e = true → ∀ i, degreeOf i (polynomial (history t) e) ≤ 1)
    (hroot : ∀ t τ e, cond t e = true → event t τ e = true →
      eval τ (polynomial (history t) e) = 0) :
    condProb (Ω := T × (Fin n → F) × E) (fun ω => event ω.1 ω.2.1 ω.2.2)
      (fun ω => cond ω.1 ω.2.2) ≤ (n : ℚ) / Fintype.card F :=
  condProb_triple_fresh_mvPolynomial_le history polynomial cond event n hne
    (fun t e hc => SchwartzZippelFiber.totalDegree_le_of_degreeOf_le_one _ (hml t e hc)) hroot

end Generic

section Residual

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ}

omit [Fintype F] [DecidableEq F] in
/-- The residual MLE has total degree `≤ ℓ = ell p q` (multilinear in `ℓ` variables). -/
theorem residualMLE_totalDegree_le (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (w : Fin q → F) :
    (residualMLE cs x (pow2Witness w)).totalDegree ≤ ell p q :=
  SchwartzZippelFiber.totalDegree_le_of_degreeOf_le_one _
    (residualMLE_degreeOf_le cs x (pow2Witness w))

/-- **R02 (frozen target, rev 3).** Nonzero residual MLE ⇒ `Pr_τ[res̃(τ) = 0] ≤ ℓ/|F|`,
`τ` uniform on all of `Fin ℓ → F`. -/
theorem target : G06R2.R02.Target (F := F) (p := p) (q := q) := fun cs x w hne =>
  (prob_eval_eq_zero_le _ hne).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast residualMLE_totalDegree_le cs x w)
      (Nat.cast_nonneg _))

/-- Same bound from `¬ Sat` (R01 `satIff`: nonzero vector ⇔ nonzero MLE). -/
theorem prob_residual_le_of_not_sat (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (w : Fin q → F) (hns : ¬ cs.Sat x w) :
    prob (fun τ : Fin (ell p q) → F =>
        decide (MvPolynomial.eval τ (residualMLE cs x (pow2Witness w)) = 0)) ≤
      (ell p q : ℚ) / Fintype.card F :=
  target cs x w fun h => hns ((R01.satIff cs x w).mpr h)

/-- Function-level form (R01 `mleAgree`): `Pr_τ[mleEval(cubeResidual)(τ) = 0] ≤ ℓ/|F|`. -/
theorem prob_mleEval_residual_le_of_not_sat (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (w : Fin q → F) (hns : ¬ cs.Sat x w) :
    prob (fun τ : Fin (ell p q) → F =>
        decide (G06R2.mleEval (cubeResidual cs x (pow2Witness w)) τ = 0)) ≤
      (ell p q : ℚ) / Fintype.card F := by
  have h := prob_residual_le_of_not_sat cs x w hns
  simp only [R01.mleAgree cs x w] at h
  exact h

/-- **Conditional fixed-prefix residual form** (the shape I01 lifts; consumer R09). The instance
`(cs, x, w)` is chosen from the prefix `history t` and extractor coins `e` only (never from `τ`);
on the conditioning event it is unsatisfied (or directly: its residual MLE is nonzero), and the bad
event forces `res̃(τ) = 0`. Then `Pr[bad | cond] ≤ ℓ/|F|`. -/
theorem condProb_residual_le {T E Prefix : Type} [Fintype T] [Fintype E]
    (history : T → Prefix) (csOf : Prefix → E → Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (xOf : Prefix → E → Fin p → F) (wOf : Prefix → E → Fin q → F)
    (cond : T → E → Bool) (event : T → (Fin (ell p q) → F) → E → Bool)
    (hne : ∀ t e, cond t e = true →
      residualMLE (csOf (history t) e) (xOf (history t) e) (pow2Witness (wOf (history t) e)) ≠ 0)
    (hroot : ∀ t τ e, cond t e = true → event t τ e = true →
      eval τ (residualMLE (csOf (history t) e) (xOf (history t) e)
        (pow2Witness (wOf (history t) e))) = 0) :
    condProb (Ω := T × (Fin (ell p q) → F) × E) (fun ω => event ω.1 ω.2.1 ω.2.2)
      (fun ω => cond ω.1 ω.2.2) ≤ (ell p q : ℚ) / Fintype.card F :=
  condProb_triple_fresh_mvPolynomial_le (n := ell p q) history
    (fun pre e => residualMLE (csOf pre e) (xOf pre e) (pow2Witness (wOf pre e)))
    cond event (ell p q) hne (fun _ _ _ => residualMLE_totalDegree_le _ _ _) hroot

/-- `¬ Sat` version of `condProb_residual_le`. -/
theorem condProb_residual_le_of_not_sat {T E Prefix : Type} [Fintype T] [Fintype E]
    (history : T → Prefix) (csOf : Prefix → E → Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (xOf : Prefix → E → Fin p → F) (wOf : Prefix → E → Fin q → F)
    (cond : T → E → Bool) (event : T → (Fin (ell p q) → F) → E → Bool)
    (hns : ∀ t e, cond t e = true →
      ¬ (csOf (history t) e).Sat (xOf (history t) e) (wOf (history t) e))
    (hroot : ∀ t τ e, cond t e = true → event t τ e = true →
      eval τ (residualMLE (csOf (history t) e) (xOf (history t) e)
        (pow2Witness (wOf (history t) e))) = 0) :
    condProb (Ω := T × (Fin (ell p q) → F) × E) (fun ω => event ω.1 ω.2.1 ω.2.2)
      (fun ω => cond ω.1 ω.2.2) ≤ (ell p q : ℚ) / Fintype.card F :=
  condProb_residual_le history csOf xOf wOf cond event
    (fun t e hc h => hns t e hc ((R01.satIff _ _ _).mpr h)) hroot

end Residual

end Zook.Char2.Capstone.R02
