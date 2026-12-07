import HeldOut.H01Spec
import Mathlib
import IOPKnowledge.RoundDegree

namespace HeldOut.H01.ClientV2

open Polynomial Finset HeldOut.H01 IOPKnowledge.RoundDegree

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-! ## (a) glue: the spec's objects as the library's message families and hypercube function -/

/-- The library's decoded message family of a spec strategy. -/
def msOf (q : Strategy F n) : ℕ → (Fin n → F) → F → F := fun j r Y => (q j r).eval Y

/-- The pointwise function whose hypercube sum the spec's polynomial claim is. -/
abbrev ev (P : MvPolynomial (Fin n) F) : (Fin n → F) → F := fun x => MvPolynomial.eval x P

theorem causal_msOf {q : Strategy F n} (hq : HeldOut.H01.Causal q) :
    IOPKnowledge.PartialReduction.Causal (msOf q) := fun j r r' h =>
  funext fun Y => by simp only [msOf, hq j r r' h]

theorem target_eq (claim : F) (q : Strategy F n) (r : Fin n → F) (j : Fin n) :
    HeldOut.H01.target claim q r j =
      IOPKnowledge.PartialReduction.target claim (msOf q) r j.val := by
  unfold HeldOut.H01.target IOPKnowledge.PartialReduction.target
  by_cases h : j.val = 0
  · simp [h]
  · simp only [h, dite_false, if_false, msOf]
    rw [IOPKnowledge.PartialReduction.chal_of_lt r (by omega : j.val - 1 < n)]

theorem residual_eq (claim : F) (q : Strategy F n) (r : Fin n → F) :
    residual claim q r = IOPKnowledge.PartialReduction.target claim (msOf q) r n := by
  unfold HeldOut.H01.residual IOPKnowledge.PartialReduction.target
  by_cases h : n = 0
  · simp [h]
  · simp only [h, dite_false, if_false, msOf]
    rw [IOPKnowledge.PartialReduction.chal_of_lt r (by omega : n - 1 < n)]

theorem checks_to_lib (claim : F) (q : Strategy F n) (r : Fin n → F)
    (h : HeldOut.H01.Checks claim q r) :
    IOPKnowledge.PartialReduction.Checks n 3 claim (msOf q) r := fun j hj => by
  obtain ⟨hd, he⟩ := h ⟨j, hj⟩
  exact ⟨⟨q j r, hd, fun Y => rfl⟩, he.trans (target_eq claim q r ⟨j, hj⟩)⟩

/-- The spec's polynomial round function evaluates to the library's `roundFn`. -/
theorem eval_roundPoly (P : MvPolynomial (Fin n) F) (j : ℕ) (r : Fin n → F) (Y : F) :
    (roundPoly P j r).eval Y = roundFn (ev P) j r Y := by
  have hs : suffixCube (n := n) j = prefixCube n (j + 1) := by
    ext b; simp [suffixCube, prefixCube, Nat.lt_succ_iff]
  rw [roundPoly, Polynomial.eval_finset_sum, roundFn, ← hs]
  refine sum_congr rfl fun b _ => ?_
  have h := MvPolynomial.comp_aeval_apply (f := subst j r b) (Polynomial.aeval Y) P
  rw [← Polynomial.coe_aeval_eq_eval, h, MvPolynomial.aeval_eq_eval]
  refine congrArg (fun x => MvPolynomial.eval x P) (funext fun i => ?_)
  unfold subst roundPt
  split_ifs <;> simp

theorem msOf_honest (P : MvPolynomial (Fin n) F) : msOf (honest P) = roundFn (ev P) :=
  funext fun j => funext fun r => funext fun Y => eval_roundPoly P j r Y

/-! ## (b) client mathematics: multilinear factors have degree <= 1 along a line -/

/-- Substituting polynomials of degree `≤ 1` at `j` and `0` elsewhere gives degree `≤ degreeOf j`. -/
theorem natDegree_aeval_le (P : MvPolynomial (Fin n) F) (j : Fin n) (σ : Fin n → F[X])
    (hi : ∀ i, (σ i).natDegree ≤ if i = j then 1 else 0) :
    (MvPolynomial.aeval σ P).natDegree ≤ P.degreeOf j := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  refine (natDegree_C_mul_le _ _).trans ?_
  unfold Finsupp.prod
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ m.support, (σ i ^ m i).natDegree
      ≤ ∑ i ∈ m.support, (if i = j then m i else 0) := by
        refine sum_le_sum fun i _ => natDegree_pow_le.trans ?_
        by_cases h : i = j
        · simp only [h, if_true] at hi ⊢
          simpa using Nat.mul_le_mul_left (m j) (hi j)
        · have := hi i
          simp only [h, if_false, nonpos_iff_eq_zero] at this ⊢
          simp [this]
    _ ≤ m j := by rw [sum_ite_eq']; split_ifs <;> simp
    _ ≤ P.degreeOf j := MvPolynomial.monomial_le_degreeOf j hm

/-- The line substitution at `x` along `j`: the indeterminate at `j`, constants elsewhere. -/
noncomputable def lineσ (j : Fin n) (x : Fin n → F) : Fin n → F[X] :=
  fun i => if i = j then X else C (x i)

theorem lineσ_deg (j : Fin n) (x : Fin n → F) (i : Fin n) :
    (lineσ j x i).natDegree ≤ if i = j then 1 else 0 := by
  unfold lineσ; split_ifs <;> simp

theorem eval_aeval_lineσ (P : MvPolynomial (Fin n) F) (j : Fin n) (x : Fin n → F) (Y : F) :
    (MvPolynomial.aeval (lineσ j x) P).eval Y = MvPolynomial.eval (Function.update x j Y) P := by
  have h := MvPolynomial.comp_aeval_apply (f := lineσ j x) (Polynomial.aeval Y) P
  rw [← Polynomial.coe_aeval_eq_eval, h, MvPolynomial.aeval_eq_eval]
  refine congrArg (fun x => MvPolynomial.eval x P) (funext fun i => ?_)
  unfold lineσ
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Function.update_of_ne hij]

theorem line_deg_one (f : MvPolynomial (Fin n) F) (hf : Multilinear f) (j : Fin n) (x : Fin n → F) :
    Deg 1 fun Y => MvPolynomial.eval (Function.update x j Y) f :=
  ⟨MvPolynomial.aeval (lineσ j x) f, (natDegree_aeval_le f j _ (lineσ_deg j x)).trans (hf j),
    fun Y => (eval_aeval_lineσ f j x Y).symm⟩

theorem line_deg (f g h : MvPolynomial (Fin n) F) (hf : Multilinear f) (hg : Multilinear g)
    (hh : Multilinear h) (j : Fin n) (x : Fin n → F) :
    Deg 3 fun Y => ev (f * g * h) (Function.update x j Y) := by
  simp only [ev, map_mul]
  exact Deg.mono (by norm_num)
    (((line_deg_one f hf j x).mul (line_deg_one g hg j x)).mul (line_deg_one h hh j x))

/-- Polynomial-level degree of the spec's round polynomial (the library's `Deg` is functional). -/
theorem natDegree_roundPoly_le (f g h : MvPolynomial (Fin n) F) (hf : Multilinear f)
    (hg : Multilinear g) (hh : Multilinear h) (j : Fin n) (r : Fin n → F) :
    (roundPoly (f * g * h) j.val r).natDegree ≤ 3 := by
  refine natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
  have hi : ∀ i, (subst j.val r b i).natDegree ≤ if i = j then 1 else 0 := fun i => by
    unfold subst
    by_cases h1 : i.val < j.val
    · have : i ≠ j := fun h => by subst h; omega
      simp [h1, this]
    · by_cases h2 : i.val = j.val
      · simp [h1, h2, Fin.ext h2]
      · simp [h1, h2, show i ≠ j from fun h => h2 (by rw [h])]
  have d := fun P : MvPolynomial (Fin n) F => natDegree_aeval_le P j _ hi
  rw [map_mul, map_mul]
  have h1 := natDegree_mul_le (p := MvPolynomial.aeval (subst j.val r b) f * MvPolynomial.aeval (subst j.val r b) g)
    (q := MvPolynomial.aeval (subst j.val r b) h)
  have h2 := natDegree_mul_le (p := MvPolynomial.aeval (subst j.val r b) f)
    (q := MvPolynomial.aeval (subst j.val r b) g)
  have := (d f).trans (hf j); have := (d g).trans (hg j); have := (d h).trans (hh j)
  omega

/-! ## (c) applications of the library theorems -/

theorem completeness : HeldOut.H01.Completeness := by
  intro F _ _ _ n f g h hf hg hh r
  have hG := line_deg f g h hf hg hh
  obtain ⟨hc, hd, hs⟩ := honest_structure (ev (f * g * h)) hG
  have hres : residual (hsum (f * g * h)) (honest (f * g * h)) r =
      MvPolynomial.eval r (f * g * h) := by
    rw [residual_eq, msOf_honest]
    exact (truth_eq_prefixSum (ev (f * g * h)) r n le_rfl).trans (prefixSum_last _ r)
  refine ⟨fun j => ⟨natDegree_roundPoly_le f g h hf hg hh j r, ?_⟩, hres.symm⟩
  rw [target_eq, msOf_honest]
  simp only [honest, eval_roundPoly]
  exact roundFn_endpoints (ev (f * g * h)) j.isLt r

theorem soundness : HeldOut.H01.Soundness := by
  intro F _ _ _ n f g h hf hg hh claim hne q hq
  have key := sumcheck_reduction (ev (f * g * h)) (line_deg f g h hf hg hh) n le_rfl
    (claim := claim) hne (causal_msOf hq)
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card ?_))
    (by positivity)) (key.trans (le_of_eq (by push_cast; ring)))
  intro r hr
  simp only [mem_filter, mem_univ, true_and] at hr ⊢
  refine ⟨checks_to_lib _ _ _ hr.1, ?_⟩
  rw [← residual_eq, prefixSum_last]
  exact hr.2.symm

theorem negative_control : HeldOut.H01.NegativeControl := by
  unfold HeldOut.H01.NegativeControl HeldOut.H01.hsum
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _
    (fun y : Fin 2 => ((y : ℕ) : ZMod 5) ^ 3) (fun b => by simp [pow_succ])]
  simp [Fin.sum_univ_two]

end HeldOut.H01.ClientV2

theorem h01_completeness : HeldOut.H01.Completeness := HeldOut.H01.ClientV2.completeness
theorem h01_soundness : HeldOut.H01.Soundness := HeldOut.H01.ClientV2.soundness
theorem h01_negative_control : HeldOut.H01.NegativeControl := HeldOut.H01.ClientV2.negative_control

#print axioms h01_completeness
#print axioms h01_soundness
#print axioms h01_negative_control
