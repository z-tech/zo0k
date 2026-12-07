import HeldOut.H01Spec
import Mathlib
import IOPKnowledge.RoundAgreement
import IOPKnowledge.RoundReduction
import IOPKnowledge.PartialReduction
import IOPKnowledge.Conditioning

namespace HeldOut.H01.Client

open Polynomial Finset HeldOut.H01

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-! ## (a) glue: the spec's strategies as the library's message families -/

/-- The library's decoded message family of a spec strategy. -/
def msOf (q : Strategy F n) : ℕ → (Fin n → F) → F → F := fun j r Y => (q j r).eval Y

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

/-- The library's "true round function" family for `P`. -/
noncomputable def trOf (P : MvPolynomial (Fin n) F) : ℕ → (Fin n → F) → F → F :=
  fun j r Y => (roundPoly P j r).eval Y

theorem causal_roundPoly (P : MvPolynomial (Fin n) F) :
    IOPKnowledge.PartialReduction.Causal (trOf P) := fun j r r' h => by
  have hs : subst j r = subst j r' := by
    funext b i
    unfold subst
    split_ifs with h1
    · rw [h i h1]
    · rfl
    · rfl
  funext Y
  simp only [trOf, roundPoly, hs]

/-! ## (b) client mathematics -/

/-- Challenges below `m`, Boolean casts elsewhere. -/
def pt (m : ℕ) (r : Fin n → F) (b : Fin n → Fin 2) : Fin n → F :=
  fun i => if i.val < m then r i else ((b i : ℕ) : F)

/-- The running true claim entering round `m`. -/
noncomputable def Vm (P : MvPolynomial (Fin n) F) (r : Fin n → F) (m : ℕ) : F :=
  ∑ b ∈ univ.filter (fun b : Fin n → Fin 2 => ∀ i : Fin n, i.val < m → b i = 0),
    MvPolynomial.eval (pt m r b) P

theorem cube_split (j : Fin n) (G : (Fin n → Fin 2) → F) :
    ∑ b ∈ univ.filter (fun b : Fin n → Fin 2 => ∀ i : Fin n, i.val < j.val → b i = 0), G b =
    ∑ b ∈ univ.filter (fun b : Fin n → Fin 2 => ∀ i : Fin n, i.val ≤ j.val → b i = 0),
      (G (Function.update b j 0) + G (Function.update b j 1)) := by
  have h2 : ∀ b : Fin n → Fin 2, G (Function.update b j 0) + G (Function.update b j 1) =
      ∑ e : Fin 2, G (Function.update b j e) := fun b => by rw [Fin.sum_univ_two]
  simp only [h2]
  rw [← Finset.sum_product'
    (s := univ.filter (fun b : Fin n → Fin 2 => ∀ i : Fin n, i.val ≤ j.val → b i = 0))
    (t := (univ : Finset (Fin 2))) (f := fun b e => G (Function.update b j e))]
  refine Finset.sum_nbij' (fun b => (Function.update b j 0, b j))
    (fun x => Function.update x.1 j x.2) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_filter, mem_univ, true_and, mem_product, and_true] at hb ⊢
    refine fun i hi => ?_
    by_cases h : i = j
    · subst h; simp
    · rw [Function.update_of_ne h]
      exact hb i (by have := Fin.val_ne_of_ne h; omega)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_product, and_true] at hx ⊢
    intro i hi
    have h : i ≠ j := fun h => by subst h; omega
    rw [Function.update_of_ne h]
    exact hx i (by omega)
  · intro b _
    simp
  · intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_product, and_true] at hx
    have h0 : x.1 j = 0 := hx j le_rfl
    ext1 <;> simp [h0]
  · intro b _
    simp

theorem pt_update (j : Fin n) (r : Fin n → F) (b : Fin n → Fin 2) (e : Fin 2) (a : F)
    (ha : a = ((e : ℕ) : F)) :
    (fun i : Fin n => if i.val < j.val then r i else if i.val = j.val then a
      else ((b i : ℕ) : F)) = pt j.val r (Function.update b j e) := by
  funext i
  unfold pt
  by_cases h1 : i.val < j.val
  · simp [h1]
  · by_cases h2 : i.val = j.val
    · have : i = j := Fin.ext h2
      subst this
      simp [ha]
    · have : i ≠ j := fun h => h2 (by rw [h])
      simp [h1, h2, Function.update_of_ne this]

theorem eval_roundPoly (P : MvPolynomial (Fin n) F) (j : ℕ) (r : Fin n → F) (a : F) :
    (roundPoly P j r).eval a = ∑ b ∈ suffixCube j, MvPolynomial.eval
      (fun i : Fin n => if i.val < j then r i else if i.val = j then a
        else ((b i : ℕ) : F)) P := by
  rw [roundPoly, Polynomial.eval_finset_sum]
  refine sum_congr rfl fun b _ => ?_
  have h := MvPolynomial.comp_aeval_apply (f := subst j r b) (Polynomial.aeval a) P
  rw [← Polynomial.coe_aeval_eq_eval, h, MvPolynomial.aeval_eq_eval]
  refine congrArg (fun x => MvPolynomial.eval x P) (funext fun i => ?_)
  unfold subst
  split_ifs <;> simp

theorem endpoint (P : MvPolynomial (Fin n) F) (j : Fin n) (r : Fin n → F) :
    (roundPoly P j.val r).eval 0 + (roundPoly P j.val r).eval 1 = Vm P r j.val := by
  rw [eval_roundPoly, eval_roundPoly, ← sum_add_distrib, Vm, cube_split]
  refine sum_congr rfl fun b _ => ?_
  rw [pt_update j r b 0 0 (by simp), pt_update j r b 1 1 (by simp)]

theorem eval_roundPoly_chal (P : MvPolynomial (Fin n) F) (r : Fin n → F) {m : ℕ} (hm : m < n) :
    (roundPoly P m r).eval (r ⟨m, hm⟩) = Vm P r (m + 1) := by
  rw [eval_roundPoly]
  have hs : suffixCube (n := n) m =
      univ.filter (fun b : Fin n → Fin 2 => ∀ i : Fin n, i.val < m + 1 → b i = 0) := by
    ext b; simp [suffixCube, Nat.lt_succ_iff]
  rw [hs, Vm]
  refine sum_congr rfl fun b _ => ?_
  refine congrArg (fun x => MvPolynomial.eval x P) (funext fun i => ?_)
  simp only [pt]
  by_cases h1 : i.val < m
  · simp [h1, show i.val < m + 1 by omega]
  · by_cases h2 : i.val = m
    · have : i = ⟨m, hm⟩ := Fin.ext h2
      subst this
      simp
    · simp [h1, h2, show ¬ i.val < m + 1 by omega]

theorem Vm_zero (P : MvPolynomial (Fin n) F) (r : Fin n → F) : Vm P r 0 = hsum P := by
  unfold Vm hsum
  rw [Finset.filter_true_of_mem (fun b _ i hi => absurd hi (Nat.not_lt_zero _))]
  refine sum_congr rfl fun b _ => ?_
  refine congrArg (fun x => MvPolynomial.eval x P) (funext fun i => ?_)
  simp [pt]

theorem Vm_last (P : MvPolynomial (Fin n) F) (r : Fin n → F) : Vm P r n = MvPolynomial.eval r P := by
  have hs : univ.filter (fun b : Fin n → Fin 2 => ∀ i : Fin n, i.val < n → b i = 0) =
      {fun _ => 0} := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => funext fun i => h i i.isLt, fun h i _ => by rw [h]⟩
  have hp : pt n r (fun _ => (0 : Fin 2)) = r := by
    funext i; simp [pt, i.isLt]
  rw [Vm, hs, sum_singleton, hp]

/-- Telescoping of the true running claim (library `truth` = `Vm`). -/
theorem truth_eq (P : MvPolynomial (Fin n) F) (r : Fin n → F) :
    ∀ m, m ≤ n → IOPKnowledge.PartialReduction.truth (hsum P) (trOf P) r m = Vm P r m
  | 0, _ => by
    rw [IOPKnowledge.PartialReduction.truth, IOPKnowledge.PartialReduction.target_zero, Vm_zero]
  | m + 1, hm => by
    rw [IOPKnowledge.PartialReduction.truth_succ, trOf,
      IOPKnowledge.PartialReduction.chal_of_lt r (by omega : m < n)]
    exact eval_roundPoly_chal P r (by omega)

/-- Round-polynomial degree of a single monomial-substitution. -/
theorem natDegree_aeval_subst_le (P : MvPolynomial (Fin n) F) (j : Fin n) (r : Fin n → F)
    (b : Fin n → Fin 2) :
    (MvPolynomial.aeval (subst j.val r b) P).natDegree ≤ P.degreeOf j := by
  have hi : ∀ i : Fin n, (subst j.val r b i).natDegree ≤ if i = j then 1 else 0 := by
    intro i
    unfold subst
    by_cases h1 : i.val < j.val
    · have : i ≠ j := fun h => by subst h; omega
      simp [h1, this]
    · by_cases h2 : i.val = j.val
      · have : i = j := Fin.ext h2
        simp [h1, h2, this]
      · have : i ≠ j := fun h => h2 (by rw [h])
        simp [h1, h2, this]
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  refine (natDegree_C_mul_le _ _).trans ?_
  unfold Finsupp.prod
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ m.support, (subst j.val r b i ^ m i).natDegree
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

theorem natDegree_roundPoly_le (f g h : MvPolynomial (Fin n) F) (hf : Multilinear f)
    (hg : Multilinear g) (hh : Multilinear h) (j : Fin n) (r : Fin n → F) :
    (roundPoly (f * g * h) j.val r).natDegree ≤ 3 := by
  refine natDegree_sum_le_of_forall_le _ _ fun b _ => (natDegree_aeval_subst_le _ j r b).trans ?_
  have h1 := MvPolynomial.degreeOf_mul_le j (f * g) h
  have h2 := MvPolynomial.degreeOf_mul_le j f g
  have := hf j; have := hg j; have := hh j
  omega

/-! ## (c) applications of the library theorems -/

theorem hdeg_lib (f g h : MvPolynomial (Fin n) F) (hf : Multilinear f) (hg : Multilinear g)
    (hh : Multilinear h) :
    ∀ j < n, ∀ r : Fin n → F, ∃ p : F[X], p.natDegree ≤ 3 ∧ ∀ Y, trOf (f * g * h) j r Y = p.eval Y :=
  fun j hj r => ⟨roundPoly (f * g * h) j r, natDegree_roundPoly_le f g h hf hg hh ⟨j, hj⟩ r,
    fun _ => rfl⟩

theorem hsum_lib (P : MvPolynomial (Fin n) F) :
    ∀ j < n, ∀ r : Fin n → F, trOf P j r 0 + trOf P j r 1 =
      IOPKnowledge.PartialReduction.truth (hsum P) (trOf P) r j := fun j hj r => by
  rw [truth_eq P r j hj.le]
  exact endpoint P ⟨j, hj⟩ r

theorem target_honest (P : MvPolynomial (Fin n) F) (r : Fin n → F) (j : Fin n) :
    HeldOut.H01.target (hsum P) (honest P) r j = Vm P r j.val := by
  unfold HeldOut.H01.target
  by_cases h : j.val = 0
  · simp only [h, dite_true]; rw [Vm_zero]
  · simp only [h, dite_false]
    have hj : j.val - 1 < n := by omega
    have := eval_roundPoly_chal P r hj
    have e : j.val - 1 + 1 = j.val := by omega
    rw [e] at this
    exact this

theorem residual_honest (f g h : MvPolynomial (Fin n) F) (hf : Multilinear f)
    (hg : Multilinear g) (hh : Multilinear h) (r : Fin n → F) :
    MvPolynomial.eval r (f * g * h) = residual (hsum (f * g * h)) (honest (f * g * h)) r := by
  rw [residual_eq]
  have h2 := (IOPKnowledge.PartialReduction.honest_preservation n 3 (hsum (f * g * h))
    (trOf (f * g * h)) (hdeg_lib f g h hf hg hh) (hsum_lib _) r).2
  exact (Vm_last _ r).symm.trans ((truth_eq _ r n le_rfl).symm.trans h2.symm)

theorem completeness : HeldOut.H01.Completeness := by
  intro F _ _ _ n f g h hf hg hh r
  refine ⟨fun j => ⟨natDegree_roundPoly_le f g h hf hg hh j r, ?_⟩,
    residual_honest f g h hf hg hh r⟩
  rw [target_honest]
  exact endpoint (f * g * h) j r

theorem soundness : HeldOut.H01.Soundness := by
  intro F _ _ _ n f g h hf hg hh claim hne q hq
  have key := IOPKnowledge.PartialReduction.adaptive_soundness n 3 le_rfl
    (claim := claim) (trueClaim := hsum (f * g * h)) hne (causal_msOf hq) (causal_roundPoly _)
    (hdeg_lib f g h hf hg hh) (hsum_lib _)
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card ?_))
    (by positivity)) (key.trans (le_of_eq ?_))
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    refine ⟨checks_to_lib _ _ _ hr.1, ?_⟩
    rw [← residual_eq, truth_eq _ r n le_rfl, Vm_last]
    exact hr.2.symm
  · push_cast; ring

theorem negative_control : HeldOut.H01.NegativeControl := by
  unfold HeldOut.H01.NegativeControl HeldOut.H01.hsum
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _
    (fun y : Fin 2 => ((y : ℕ) : ZMod 5) ^ 3) (fun b => by simp [pow_succ])]
  simp [Fin.sum_univ_two]

end HeldOut.H01.Client

theorem h01_completeness : HeldOut.H01.Completeness := HeldOut.H01.Client.completeness
theorem h01_soundness : HeldOut.H01.Soundness := HeldOut.H01.Client.soundness
theorem h01_negative_control : HeldOut.H01.NegativeControl := HeldOut.H01.Client.negative_control

#print axioms h01_completeness
#print axioms h01_soundness
#print axioms h01_negative_control
