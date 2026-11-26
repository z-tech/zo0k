import Zook.Char2.Capstone.Work.I00
import LinearCodes.MCA.Definitions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

/-! # M06: generic finite sequential simulation composition (hybrid argument)

Two layers.

1. `Zook.Char2.Capstone.M06.Generic`: verbatim copy of the staged z-lean module
   `Probability/M06SequentialSimulation.lean` (namespace `LinearCodes.SeqSim` renamed to `Generic`).
   Exact rational weights over adaptive finite histories `Hist Obs n = (j : Fin n) → Obs j`:
   chain rule with explicit zero-mass conditioning (`seqLaw_condK`), the hybrid bound
   (`l1_seqLaw_le`, `mass_seqLaw_close`, `mass_seqLaw_eq`, `mass_close_of_cond`), and the exact law of
   a stagewise simulator on independent uniform coins (`push_run_unif`, `seedProb_run`), combined
   in `seedProb_view_run_close`. No Zook.Char2, Review, protocol, InteractiveProtocol or ArkLib import.
2. `Zook.Char2.Capstone.M06`: the same theorem with the contract's `IOPContract.prob` / `condProb`,
   obtained through I00 (`prob_eq_seedProb`, `condProb_eq_prob_div`), plus projection, exact and
   simulator-existence (ZeroKnowledge-shaped) corollaries.
-/

namespace Zook.Char2.Capstone.M06


namespace Generic

open scoped BigOperators
open Finset

/-! ## Finite rational weights, test masses and `l1` -/

section Weights

variable {X Y : Type*} [Fintype X]

/-- Probability of the Boolean test `T` under the weights `μ`. -/
def mass (μ : X → ℚ) (T : X → Bool) : ℚ := ∑ x, if T x then μ x else 0

/-- `∑ |μ x - ν x|` (twice the statistical distance for distributions). -/
def l1 (μ ν : X → ℚ) : ℚ := ∑ x, |μ x - ν x|

/-- A finite probability distribution: nonnegative weights summing to `1`. -/
def IsDist (μ : X → ℚ) : Prop := (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

/-- Uniform weights on a finite type. -/
def unif (X : Type*) [Fintype X] : X → ℚ := fun _ => (Fintype.card X : ℚ)⁻¹

/-- Push-forward of weights along a function. -/
def push [DecidableEq Y] (g : X → Y) (μ : X → ℚ) (y : Y) : ℚ :=
  ∑ x, if g x = y then μ x else 0

theorem l1_nonneg (μ ν : X → ℚ) : 0 ≤ l1 μ ν :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- The test-difference plus the difference on the complement is the total-mass difference. -/
theorem mass_sub_add_compl (μ ν : X → ℚ) (T : X → Bool) :
    (mass μ T - mass ν T) + (∑ x, if T x then 0 else μ x - ν x) =
      (∑ x, μ x) - ∑ x, ν x := by
  unfold mass
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases T x <;> simp

/-- For equal total masses, every test difference is at most half the `l1` distance. -/
theorem abs_mass_sub_le_half_l1 (μ ν : X → ℚ) (hsum : ∑ x, μ x = ∑ x, ν x) (T : X → Bool) :
    |mass μ T - mass ν T| ≤ l1 μ ν / 2 := by
  have hc := mass_sub_add_compl μ ν T
  rw [hsum, sub_self] at hc
  have hA : |mass μ T - mass ν T| ≤ ∑ x, if T x then |μ x - ν x| else 0 := by
    have : mass μ T - mass ν T = ∑ x, if T x then μ x - ν x else 0 := by
      unfold mass; rw [← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      cases T x <;> simp
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
    cases T x <;> simp
  have hB : |∑ x, (if T x then 0 else μ x - ν x)| ≤ ∑ x, if T x then 0 else |μ x - ν x| := by
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
    cases T x <;> simp
  have hl : l1 μ ν = (∑ x, if T x then |μ x - ν x| else 0) +
      ∑ x, if T x then 0 else |μ x - ν x| := by
    unfold l1; rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    cases T x <;> simp
  have hneg : (∑ x, if T x then 0 else μ x - ν x) = -(mass μ T - mass ν T) := by linarith
  rw [hneg, abs_neg] at hB
  linarith

/-- For equal total masses, an all-test bound `ε` gives `l1 ≤ 2 ε`. -/
theorem l1_le_of_forall_mass (μ ν : X → ℚ) (hsum : ∑ x, μ x = ∑ x, ν x) (ε : ℚ)
    (h : ∀ T : X → Bool, |mass μ T - mass ν T| ≤ ε) : l1 μ ν ≤ 2 * ε := by
  let T : X → Bool := fun x => decide (ν x ≤ μ x)
  have hc := mass_sub_add_compl μ ν T
  rw [hsum, sub_self] at hc
  have hl : l1 μ ν = (mass μ T - mass ν T) - ∑ x, if T x then 0 else μ x - ν x := by
    have : mass μ T - mass ν T = ∑ x, if T x then μ x - ν x else 0 := by
      unfold mass; rw [← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      cases T x <;> simp
    rw [this, ← sum_sub_distrib]
    unfold l1
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : ν x ≤ μ x
    · simp [T, hx, abs_of_nonneg (sub_nonneg.mpr hx)]
    · have hx' : μ x - ν x < 0 := by linarith [not_le.mp hx]
      simp [T, hx, abs_of_neg hx']
  have hT := h T
  rw [hl]
  linarith [le_abs_self (mass μ T - mass ν T)]

/-- The mass of a push-forward is the mass of the pulled-back test. -/
theorem mass_push [DecidableEq Y] [Fintype Y] (g : X → Y) (μ : X → ℚ) (T : Y → Bool) :
    mass (push g μ) T = mass μ (fun x => T (g x)) := by
  unfold mass push
  calc (∑ y, if T y then ∑ x, (if g x = y then μ x else 0) else 0)
      = ∑ y, ∑ x, (if g x = y then (if T y then μ x else 0) else 0) := by
        refine sum_congr rfl fun y _ => ?_
        cases T y <;> simp
    _ = ∑ x, ∑ y, (if g x = y then (if T y then μ x else 0) else 0) := sum_comm
    _ = ∑ x, if T (g x) then μ x else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_ite_eq]
        simp

end Weights

/-! ## Adaptive histories -/

/-- Histories `(o₀, …, o_{n-1})` with `o_j : Obs j`. -/
abbrev Hist (Obs : ℕ → Type*) (n : ℕ) : Type _ := (j : Fin n) → Obs j.val

namespace Hist

variable {Obs : ℕ → Type*} {n : ℕ}

/-- Append the stage-`n` observation. -/
def snoc (h : Hist Obs n) (o : Obs n) : Hist Obs (n + 1) :=
  Fin.snoc (α := fun j : Fin (n + 1) => Obs j.val) h o

/-- Drop the last observation. -/
def init (h : Hist Obs (n + 1)) : Hist Obs n := fun j => h (Fin.castSucc j)

/-- The last observation. -/
def last (h : Hist Obs (n + 1)) : Obs n := h (Fin.last n)

@[simp] theorem init_snoc (h : Hist Obs n) (o : Obs n) : (h.snoc o).init = h :=
  Fin.init_snoc (α := fun j : Fin (n + 1) => Obs j.val) _ _

@[simp] theorem last_snoc (h : Hist Obs n) (o : Obs n) : (h.snoc o).last = o :=
  Fin.snoc_last (α := fun j : Fin (n + 1) => Obs j.val) _ _

@[simp] theorem snoc_init_last (h : Hist Obs (n + 1)) : h.init.snoc h.last = h :=
  Fin.snoc_init_self (α := fun j : Fin (n + 1) => Obs j.val) _

theorem snoc_inj {h h' : Hist Obs n} {o o' : Obs n} :
    h.snoc o = h'.snoc o' ↔ h = h' ∧ o = o' := by
  constructor
  · intro e
    exact ⟨by simpa using congrArg init e, by simpa using congrArg last e⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- `Hist Obs (n+1) ≃ Hist Obs n × Obs n`. -/
def snocEquiv : Hist Obs n × Obs n ≃ Hist Obs (n + 1) where
  toFun p := p.1.snoc p.2
  invFun h := (h.init, h.last)
  left_inv p := by simp
  right_inv h := by simp

/-- The first `i` observations of a length-`n` history (`i ≤ n`). -/
def restrict (x : Hist Obs n) (i : ℕ) (hi : i ≤ n) : Hist Obs i :=
  fun j => x ⟨j.val, lt_of_lt_of_le j.isLt hi⟩

theorem restrict_self (x : Hist Obs n) : x.restrict n le_rfl = x := rfl

theorem restrict_succ (x : Hist Obs n) (i : ℕ) (hi : i < n) :
    x.restrict (i + 1) hi = (x.restrict i hi.le).snoc (x ⟨i, hi⟩) := by
  conv_lhs => rw [← snoc_init_last (x.restrict (i + 1) hi)]
  rfl

theorem subsingleton_zero : Subsingleton (Hist Obs 0) :=
  ⟨fun _ _ => funext fun j => j.elim0⟩

variable [∀ i, Fintype (Obs i)]

theorem sum_succ {M : Type*} [AddCommMonoid M] (f : Hist Obs (n + 1) → M) :
    ∑ h, f h = ∑ h : Hist Obs n, ∑ o, f (h.snoc o) := by
  rw [← (snocEquiv (Obs := Obs) (n := n)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem card_succ :
    Fintype.card (Hist Obs (n + 1)) = Fintype.card (Hist Obs n) * Fintype.card (Obs n) := by
  rw [← Fintype.card_prod]
  exact (Fintype.card_congr snocEquiv).symm

theorem card_zero : Fintype.card (Hist Obs 0) = 1 := by
  have := subsingleton_zero (Obs := Obs)
  exact Fintype.card_eq_one_iff.mpr ⟨fun j => j.elim0, fun _ => Subsingleton.elim _ _⟩

end Hist

/-! ## Kernel families and their sequential laws -/

/-- `K i h o`: weight of stage-`i` observation `o` after history `h`. -/
abbrev Kernels (Obs : ℕ → Type*) : Type _ := (i : ℕ) → Hist Obs i → Obs i → ℚ

section Seq

variable {Obs : ℕ → Type*}

/-- Whole-history law generated by the kernels (chain rule product). -/
def seqLaw (K : Kernels Obs) : (n : ℕ) → Hist Obs n → ℚ
  | 0, _ => 1
  | n + 1, h => seqLaw K n h.init * K n h.init h.last

@[simp] theorem seqLaw_zero (K : Kernels Obs) (h : Hist Obs 0) : seqLaw K 0 h = 1 := rfl

@[simp] theorem seqLaw_snoc (K : Kernels Obs) (n : ℕ) (h : Hist Obs n) (o : Obs n) :
    seqLaw K (n + 1) (h.snoc o) = seqLaw K n h * K n h o := by
  simp [seqLaw]

variable [∀ i, Fintype (Obs i)]

/-- The sequential law is a distribution as soon as each kernel is a distribution after every
history of positive mass (nothing is required after zero-mass histories). -/
theorem seqLaw_isDist (K : Kernels Obs) (n : ℕ)
    (hK : ∀ i < n, ∀ h : Hist Obs i, seqLaw K i h ≠ 0 → IsDist (K i h)) :
    IsDist (seqLaw K n) := by
  induction n with
  | zero =>
    refine ⟨fun _ => by simp, ?_⟩
    simp
  | succ n ih =>
    have ih := ih fun i hi => hK i (Nat.lt_succ_of_lt hi)
    refine ⟨fun x => ?_, ?_⟩
    · rw [← Hist.snoc_init_last x, seqLaw_snoc]
      by_cases h0 : seqLaw K n x.init = 0
      · simp [h0]
      · exact mul_nonneg (ih.1 _) ((hK n (Nat.lt_succ_self n) _ h0).1 _)
    · rw [Hist.sum_succ, ← ih.2]
      refine sum_congr rfl fun h _ => ?_
      simp only [seqLaw_snoc, ← mul_sum]
      by_cases h0 : seqLaw K n h = 0
      · simp [h0]
      · rw [(hK n (Nat.lt_succ_self n) _ h0).2, mul_one]

/-- **Hybrid bound in `l1`.** Real kernels `K` (distributions on positive-mass histories only),
simulator kernels `K'` (distributions after every history). If at every positive-real-mass
history the stage-`i` kernels are within `δ i` in `l1`, the whole-history laws are within
`∑_{i<n} δ i`. -/
theorem l1_seqLaw_le (K K' : Kernels Obs) (n : ℕ) (δ : ℕ → ℚ)
    (hK : ∀ i < n, ∀ h : Hist Obs i, seqLaw K i h ≠ 0 → IsDist (K i h))
    (hK' : ∀ i < n, ∀ h : Hist Obs i, IsDist (K' i h))
    (hδ : ∀ i < n, ∀ h : Hist Obs i, seqLaw K i h ≠ 0 → l1 (K i h) (K' i h) ≤ δ i) :
    l1 (seqLaw K n) (seqLaw K' n) ≤ ∑ i ∈ range n, δ i := by
  induction n with
  | zero => simp [l1]
  | succ n ih =>
    have hK₀ : ∀ i < n, ∀ h : Hist Obs i, seqLaw K i h ≠ 0 → IsDist (K i h) :=
      fun i hi => hK i (Nat.lt_succ_of_lt hi)
    have ih := ih hK₀ (fun i hi => hK' i (Nat.lt_succ_of_lt hi))
      (fun i hi => hδ i (Nat.lt_succ_of_lt hi))
    have hμ := seqLaw_isDist K n hK₀
    -- pointwise bound after history `h`
    have step : ∀ h : Hist Obs n,
        ∑ o, |seqLaw K n h * K n h o - seqLaw K' n h * K' n h o| ≤
          seqLaw K n h * δ n + |seqLaw K n h - seqLaw K' n h| := by
      intro h
      have hK'h := hK' n (Nat.lt_succ_self n) h
      calc ∑ o, |seqLaw K n h * K n h o - seqLaw K' n h * K' n h o|
          ≤ ∑ o, (seqLaw K n h * |K n h o - K' n h o| +
              |seqLaw K n h - seqLaw K' n h| * K' n h o) := by
            refine sum_le_sum fun o _ => ?_
            have e : seqLaw K n h * K n h o - seqLaw K' n h * K' n h o =
                seqLaw K n h * (K n h o - K' n h o) +
                  (seqLaw K n h - seqLaw K' n h) * K' n h o := by ring
            rw [e]
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg (hμ.1 h), abs_of_nonneg (hK'h.1 o)]
        _ = seqLaw K n h * l1 (K n h) (K' n h) + |seqLaw K n h - seqLaw K' n h| := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum, hK'h.2, mul_one]; rfl
        _ ≤ seqLaw K n h * δ n + |seqLaw K n h - seqLaw K' n h| := by
            by_cases h0 : seqLaw K n h = 0
            · simp [h0]
            · exact add_le_add_left
                (mul_le_mul_of_nonneg_left (hδ n (Nat.lt_succ_self n) h h0) (hμ.1 h)) _
    calc l1 (seqLaw K (n + 1)) (seqLaw K' (n + 1))
        = ∑ h : Hist Obs n, ∑ o, |seqLaw K n h * K n h o - seqLaw K' n h * K' n h o| := by
          unfold l1; rw [Hist.sum_succ]; simp only [seqLaw_snoc]
      _ ≤ ∑ h : Hist Obs n, (seqLaw K n h * δ n + |seqLaw K n h - seqLaw K' n h|) :=
          sum_le_sum fun h _ => step h
      _ = δ n + l1 (seqLaw K n) (seqLaw K' n) := by
          rw [sum_add_distrib, ← sum_mul, hμ.2, one_mul]; rfl
      _ ≤ ∑ i ∈ range (n + 1), δ i := by
          rw [sum_range_succ]; linarith

/-- **Hybrid bound, all-test form.** If at every positive-real-mass history the stage-`i`
kernels are `ε i`-close for EVERY test, the whole-history laws are `∑_{i<n} ε i`-close for
EVERY test. -/
theorem mass_seqLaw_close (K K' : Kernels Obs) (n : ℕ) (ε : ℕ → ℚ)
    (hK : ∀ i < n, ∀ h : Hist Obs i, seqLaw K i h ≠ 0 → IsDist (K i h))
    (hK' : ∀ i < n, ∀ h : Hist Obs i, IsDist (K' i h))
    (hε : ∀ i < n, ∀ h : Hist Obs i, seqLaw K i h ≠ 0 →
      ∀ T : Obs i → Bool, |mass (K i h) T - mass (K' i h) T| ≤ ε i)
    (T : Hist Obs n → Bool) :
    |mass (seqLaw K n) T - mass (seqLaw K' n) T| ≤ ∑ i ∈ range n, ε i := by
  have hl := l1_seqLaw_le K K' n (fun i => 2 * ε i) hK hK' fun i hi h h0 =>
    l1_le_of_forall_mass _ _ (by rw [(hK i hi h h0).2, (hK' i hi h).2]) _ (hε i hi h h0)
  have hsum : ∑ x, seqLaw K n x = ∑ x, seqLaw K' n x := by
    rw [(seqLaw_isDist K n hK).2, (seqLaw_isDist K' n fun i hi h _ => hK' i hi h).2]
  have := abs_mass_sub_le_half_l1 _ _ hsum T
  rw [← mul_sum] at hl
  linarith

/-- **Exact case.** Equal kernels on every positive-real-mass history give equal laws for every
test. -/
theorem mass_seqLaw_eq (K K' : Kernels Obs) (n : ℕ)
    (hK : ∀ i < n, ∀ h : Hist Obs i, seqLaw K i h ≠ 0 → IsDist (K i h))
    (hK' : ∀ i < n, ∀ h : Hist Obs i, IsDist (K' i h))
    (heq : ∀ i < n, ∀ h : Hist Obs i, seqLaw K i h ≠ 0 → K i h = K' i h)
    (T : Hist Obs n → Bool) :
    mass (seqLaw K n) T = mass (seqLaw K' n) T := by
  have := mass_seqLaw_close K K' n (fun _ => 0) hK hK'
    (fun i hi h h0 T => by rw [heq i hi h h0, sub_self, abs_zero]) T
  simp only [sum_const_zero] at this
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

end Seq

/-! ## Chain rule: every history distribution is the law of its conditional kernels -/

section Chain

variable {Obs : ℕ → Type*} [∀ i, Fintype (Obs i)] [∀ i, DecidableEq (Obs i)] {n : ℕ}

/-- Marginal law of the first `i` observations. -/
def marg (P : Hist Obs n → ℚ) (i : ℕ) (hi : i ≤ n) : Hist Obs i → ℚ :=
  push (fun x => x.restrict i hi) P

/-- Conditional law of the stage-`i` observation given the prefix `h`. It is `0` after a
zero-mass prefix (and for `i ≥ n`): no conditioning on null events is performed. -/
def condK (P : Hist Obs n → ℚ) : Kernels Obs := fun i h o =>
  if hi : i < n then
    (if marg P i hi.le h = 0 then 0 else marg P (i + 1) hi (h.snoc o) / marg P i hi.le h)
  else 0

theorem marg_nonneg (P : Hist Obs n → ℚ) (hP : ∀ x, 0 ≤ P x) (i : ℕ) (hi : i ≤ n)
    (h : Hist Obs i) : 0 ≤ marg P i hi h :=
  sum_nonneg fun x _ => by split_ifs <;> simp [hP x]

theorem marg_self (P : Hist Obs n → ℚ) : marg P n le_rfl = P := by
  funext x
  change (∑ y, if y = x then P y else 0) = P x
  simp

theorem marg_zero (P : Hist Obs n → ℚ) (h : Hist Obs 0) : marg P 0 (Nat.zero_le n) h = ∑ x, P x := by
  have := Hist.subsingleton_zero (Obs := Obs)
  unfold marg push
  exact sum_congr rfl fun x _ => ite_eq_left (Subsingleton.elim _ _)

/-- `marg` of the next stage sums back to `marg` of the current stage. -/
theorem sum_marg_succ (P : Hist Obs n → ℚ) (i : ℕ) (hi : i < n) (h : Hist Obs i) :
    ∑ o, marg P (i + 1) hi (h.snoc o) = marg P i hi.le h := by
  unfold marg push
  simp only [Hist.restrict_succ, Hist.snoc_inj]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x.restrict i hi.le = h
  · simp [hx]
  · simp [hx]

theorem marg_succ_eq_zero (P : Hist Obs n → ℚ) (hP : ∀ x, 0 ≤ P x) (i : ℕ) (hi : i < n)
    (h : Hist Obs i) (h0 : marg P i hi.le h = 0) (o : Obs i) :
    marg P (i + 1) hi (h.snoc o) = 0 := by
  rw [← sum_marg_succ P i hi h] at h0
  exact (sum_eq_zero_iff_of_nonneg fun o _ => marg_nonneg P hP _ _ _).mp h0 o (mem_univ o)

/-- **Chain rule** (exact, including zero-mass prefixes). -/
theorem seqLaw_condK_eq_marg (P : Hist Obs n → ℚ) (hP : IsDist P) :
    ∀ (i : ℕ) (hi : i ≤ n) (h : Hist Obs i), seqLaw (condK P) i h = marg P i hi h := by
  intro i
  induction i with
  | zero => intro hi h; rw [seqLaw_zero, marg_zero, hP.2]
  | succ i ih =>
    intro hi x
    rw [← Hist.snoc_init_last x, seqLaw_snoc, ih (Nat.le_of_succ_le hi)]
    have hlt : i < n := hi
    simp only [condK, dite_eq_left hlt]
    by_cases h0 : marg P i hlt.le x.init = 0
    · rw [ite_eq_left h0, mul_zero, marg_succ_eq_zero P hP.1 i hlt _ h0]
    · rw [ite_eq_right h0, mul_div_cancel₀ _ h0]

/-- The distribution is the sequential law of its own conditional kernels. -/
theorem seqLaw_condK (P : Hist Obs n → ℚ) (hP : IsDist P) : seqLaw (condK P) n = P := by
  funext x
  rw [seqLaw_condK_eq_marg P hP n le_rfl, marg_self]

/-- The conditional kernels are distributions after every positive-mass prefix. -/
theorem condK_isDist (P : Hist Obs n → ℚ) (hP : IsDist P) (i : ℕ) (hi : i < n)
    (h : Hist Obs i) (h0 : marg P i hi.le h ≠ 0) : IsDist (condK P i h) := by
  unfold IsDist
  simp only [condK, hi, h0, dite_true, ite_false]
  refine ⟨fun o => div_nonneg (marg_nonneg P hP.1 _ _ _) (marg_nonneg P hP.1 _ _ _), ?_⟩
  rw [← sum_div, sum_marg_succ P i hi h, div_self h0]

/-- The conditional mass of a test, as a ratio of joint masses. -/
theorem mass_condK (P : Hist Obs n → ℚ) (i : ℕ) (hi : i < n) (h : Hist Obs i)
    (T : Obs i → Bool) :
    mass (condK P i h) T =
      mass P (fun x => decide (x.restrict i hi.le = h) && T (x ⟨i, hi⟩)) /
        mass P (fun x => decide (x.restrict i hi.le = h)) := by
  have hm : marg P i hi.le h = mass P (fun x => decide (x.restrict i hi.le = h)) := by
    unfold marg push mass
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x.restrict i hi.le = h <;> simp [hx]
  have hj : (∑ o, if T o then marg P (i + 1) hi (h.snoc o) else 0) =
      mass P (fun x => decide (x.restrict i hi.le = h) && T (x ⟨i, hi⟩)) := by
    unfold marg push mass
    simp only [Hist.restrict_succ, Hist.snoc_inj]
    calc (∑ o, if T o then ∑ x, (if x.restrict i hi.le = h ∧ x ⟨i, hi⟩ = o then P x else 0)
            else 0)
        = ∑ o, ∑ x, (if x ⟨i, hi⟩ = o then
            (if decide (x.restrict i hi.le = h) && T o then P x else 0) else 0) := by
          refine sum_congr rfl fun o _ => ?_
          cases hT : T o
          · simp
          · refine sum_congr rfl fun x _ => ?_
            by_cases hx : x.restrict i hi.le = h <;> by_cases ho : x ⟨i, hi⟩ = o <;> simp [hx, ho]
      _ = ∑ x, ∑ o, (if x ⟨i, hi⟩ = o then
            (if decide (x.restrict i hi.le = h) && T o then P x else 0) else 0) := sum_comm
      _ = _ := by
          refine sum_congr rfl fun x _ => ?_
          rw [sum_ite_eq]
          simp
  rw [← hm, ← hj]
  unfold mass condK
  simp only [dite_eq_left hi]
  by_cases h0 : marg P i hi.le h = 0
  · simp [h0]
  · simp only [ite_eq_right h0]
    rw [sum_div]
    refine sum_congr rfl fun o _ => ?_
    cases T o <;> simp

/-- **Conditional hybrid theorem.** `P` is any finite distribution on length-`n` histories (for
instance the real verifier view); `K'` are simulator kernels. If, after every prefix `h` of
POSITIVE `P`-mass, the conditional law of the next observation is `ε i`-close to `K' i h`
for every test, then `P` and the simulator law are `∑_{i<n} ε i`-close for every test. -/
theorem mass_close_of_cond (P : Hist Obs n → ℚ) (hP : IsDist P) (K' : Kernels Obs)
    (hK' : ∀ i < n, ∀ h : Hist Obs i, IsDist (K' i h)) (ε : ℕ → ℚ)
    (hstage : ∀ (i : ℕ) (hi : i < n) (h : Hist Obs i), marg P i hi.le h ≠ 0 →
      ∀ T : Obs i → Bool, |mass (condK P i h) T - mass (K' i h) T| ≤ ε i)
    (T : Hist Obs n → Bool) :
    |mass P T - mass (seqLaw K' n) T| ≤ ∑ i ∈ range n, ε i := by
  have key := mass_seqLaw_close (condK P) K' n ε
    (fun i hi h h0 => condK_isDist P hP i hi h
      (by rwa [seqLaw_condK_eq_marg P hP i hi.le] at h0))
    hK'
    (fun i hi h h0 => hstage i hi h (by rwa [seqLaw_condK_eq_marg P hP i hi.le] at h0)) T
  rwa [seqLaw_condK P hP] at key


omit [∀ i, Fintype (Obs i)] [∀ i, DecidableEq (Obs i)] in
theorem restrict_snoc (x : Hist Obs n) (o : Obs n) (i : ℕ) (hi : i ≤ n) :
    (x.snoc o).restrict i (Nat.le_succ_of_le hi) = x.restrict i hi := by
  funext j
  change Fin.snoc (α := fun j : Fin (n + 1) => Obs j.val) x o
      (Fin.castSucc ⟨j.val, lt_of_lt_of_le j.isLt hi⟩) = _
  rw [Fin.snoc_castSucc]
  rfl

/-- Marginals of a sequential law are the shorter sequential laws (valid kernels). -/
theorem marg_seqLaw (K : Kernels Obs) (n : ℕ) (hK : ∀ i < n, ∀ h : Hist Obs i, IsDist (K i h))
    (i : ℕ) (hi : i ≤ n) : marg (seqLaw K n) i hi = seqLaw K i := by
  induction n with
  | zero =>
    obtain rfl := Nat.le_zero.mp hi
    exact marg_self _
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · have hin : i ≤ n := Nat.lt_succ_iff.mp hlt
      rw [← ih (fun j hj => hK j (Nat.lt_succ_of_lt hj)) hin]
      funext h
      unfold marg push
      rw [Hist.sum_succ]
      refine sum_congr rfl fun x _ => ?_
      simp only [restrict_snoc x _ i hin, seqLaw_snoc]
      by_cases hx : x.restrict i hin = h
      · simp only [hx, ite_true]
        rw [← mul_sum, (hK n (Nat.lt_succ_self n) x).2, mul_one]
      · simp [hx]
    · exact marg_self _

/-- The conditional kernels of a sequential law are its generating kernels on every
positive-mass prefix: the stagewise premise is exactly satisfiable. -/
theorem condK_seqLaw (K : Kernels Obs) (n : ℕ) (hK : ∀ i < n, ∀ h : Hist Obs i, IsDist (K i h))
    (i : ℕ) (hi : i < n) (h : Hist Obs i) (h0 : seqLaw K i h ≠ 0) :
    condK (seqLaw K n) i h = K i h := by
  funext o
  have e1 := congrFun (marg_seqLaw K n hK i hi.le) h
  have e2 := congrFun (marg_seqLaw K n hK (i + 1) hi) (h.snoc o)
  simp only [condK, dite_eq_left hi, e1, e2, seqLaw_snoc, ite_eq_right h0]
  field_simp

end Chain

/-! ## Uniform coins: real views and stagewise simulators -/

section Coins

variable {X Y : Type*} [Fintype X]

theorem seedProb_eq_card_div' (P : X → Prop) [DecidablePred P] :
    LinearCodes.seedProb P = ((Finset.univ.filter P).card : ℚ) / Fintype.card X := by
  unfold LinearCodes.seedProb
  congr 3
  ext x
  simp only [Finset.mem_filter]

/-- Test mass under uniform weights is `seedProb`. -/
theorem mass_unif (T : X → Bool) :
    mass (unif X) T = LinearCodes.seedProb (fun x => T x = true) := by
  rw [seedProb_eq_card_div', mass, ← sum_filter]
  simp only [unif, sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem unif_isDist [Nonempty X] : IsDist (unif X) := by
  refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  simp only [unif, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem push_isDist [DecidableEq Y] (g : X → Y) (μ : X → ℚ) (hμ : IsDist μ) [Fintype Y] :
    IsDist (push g μ) := by
  refine ⟨fun y => sum_nonneg fun x _ => by split_ifs <;> simp [hμ.1 x], ?_⟩
  unfold push
  rw [sum_comm, ← hμ.2]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq]; simp

variable {Obs C : ℕ → Type*} [∀ i, Fintype (Obs i)] [∀ i, DecidableEq (Obs i)]
  [∀ i, Fintype (C i)]

/-- Stagewise simulator: at stage `i` draw fresh coins `c i : C i` and output `f i h (c i)`
from the simulated history `h` so far. -/
def run (f : (i : ℕ) → Hist Obs i → C i → Obs i) : (n : ℕ) → Hist C n → Hist Obs n
  | 0, _ => fun j => j.elim0
  | n + 1, c => (run f n c.init).snoc (f n (run f n c.init) c.last)

omit [∀ i, Fintype (Obs i)] [∀ i, DecidableEq (Obs i)] [∀ i, Fintype (C i)] in
@[simp] theorem run_snoc (f : (i : ℕ) → Hist Obs i → C i → Obs i) (n : ℕ) (c : Hist C n)
    (a : C n) : run f (n + 1) (c.snoc a) = (run f n c).snoc (f n (run f n c) a) := by
  simp [run]

/-- The simulator's stage kernels: law of `f i h` on uniform `C i`. -/
def coinK (f : (i : ℕ) → Hist Obs i → C i → Obs i) : Kernels Obs :=
  fun i h => push (f i h) (unif (C i))

theorem coinK_isDist (f : (i : ℕ) → Hist Obs i → C i → Obs i) (i : ℕ) [Nonempty (C i)]
    (h : Hist Obs i) : IsDist (coinK f i h) :=
  push_isDist _ _ unif_isDist

omit [∀ i, Fintype (Obs i)] in
/-- The stagewise simulator on independent uniform coins has exactly the sequential law of its
stage kernels. -/
theorem push_run_unif (f : (i : ℕ) → Hist Obs i → C i → Obs i) (n : ℕ) :
    push (run f n) (unif (Hist C n)) = seqLaw (coinK f) n := by
  induction n with
  | zero =>
    funext x
    have := Hist.subsingleton_zero (Obs := Obs)
    simp only [push, unif, Hist.card_zero, Nat.cast_one, inv_one, seqLaw_zero]
    rw [sum_congr rfl fun c _ => ite_eq_left (Subsingleton.elim _ _)]
    simp
  | succ n ih =>
    funext x
    rw [← Hist.snoc_init_last x, seqLaw_snoc, ← ih]
    simp only [push, coinK, unif]
    rw [Hist.sum_succ, Hist.card_succ, Nat.cast_mul, mul_inv, sum_mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun a _ => ?_
    simp only [run_snoc, Hist.snoc_inj]
    by_cases hc : run f n c = x.init
    · rw [hc]; by_cases ha : f n x.init a = x.last <;> simp [ha]
    · simp [hc]

/-- Test probability of the stagewise simulator, as a sequential law. -/
theorem seedProb_run (f : (i : ℕ) → Hist Obs i → C i → Obs i) (n : ℕ)
    (T : Hist Obs n → Bool) :
    LinearCodes.seedProb (fun c : Hist C n => T (run f n c) = true) =
      mass (seqLaw (coinK f) n) T := by
  rw [← push_run_unif, mass_push, mass_unif]

/-- **Uniform-coin hybrid theorem.** A real view `view : Ω → Hist Obs n` on uniform finite coins
`Ω`, and a stagewise simulator `f` with nonempty finite coin types `C i`. If after every
prefix `h` of POSITIVE real probability the conditional probability of every stage-`i` test
is within `ε i` of the simulator's stage-`i` probability, then every whole-history test has
real and simulated probabilities within `∑_{i<n} ε i`. Zero-probability prefixes are excluded
explicitly; the conditional probability is written as an explicit ratio. -/
theorem seedProb_view_run_close {Ω : Type*} [Fintype Ω] [Nonempty Ω] [∀ i, Nonempty (C i)]
    (n : ℕ) (view : Ω → Hist Obs n) (f : (i : ℕ) → Hist Obs i → C i → Obs i) (ε : ℕ → ℚ)
    (hstage : ∀ (i : ℕ) (hi : i < n) (h : Hist Obs i),
      LinearCodes.seedProb (fun ω => (view ω).restrict i hi.le = h) ≠ 0 →
      ∀ T : Obs i → Bool,
        |LinearCodes.seedProb (fun ω => (view ω).restrict i hi.le = h ∧ T (view ω ⟨i, hi⟩) = true) /
            LinearCodes.seedProb (fun ω => (view ω).restrict i hi.le = h) -
          LinearCodes.seedProb (fun c : C i => T (f i h c) = true)| ≤ ε i)
    (T : Hist Obs n → Bool) :
    |LinearCodes.seedProb (fun ω => T (view ω) = true) -
        LinearCodes.seedProb (fun c : Hist C n => T (run f n c) = true)| ≤
      ∑ i ∈ range n, ε i := by
  set P := push view (unif Ω)
  have hP : IsDist P := push_isDist _ _ unif_isDist
  -- translate every probability into masses of `P`
  have hmassP : ∀ S : Hist Obs n → Bool,
      mass P S = LinearCodes.seedProb (fun ω => S (view ω) = true) := fun S => by
    rw [mass_push, mass_unif]
  have hmarg : ∀ (i : ℕ) (hi : i < n) (h : Hist Obs i),
      marg P i hi.le h = LinearCodes.seedProb (fun ω => (view ω).restrict i hi.le = h) := by
    intro i hi h
    have : marg P i hi.le h = mass P (fun x => decide (x.restrict i hi.le = h)) := by
      unfold marg push mass
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x.restrict i hi.le = h <;> simp [hx]
    rw [this, hmassP]
    simp
  have key := mass_close_of_cond P hP (coinK f) (fun i _ h => coinK_isDist f i h) ε
    (fun i hi h h0 S => by
      rw [mass_condK P i hi h S, hmassP, hmassP, coinK, mass_push, mass_unif]
      rw [hmarg i hi h] at h0
      have := hstage i hi h h0 S
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using this) T
  rwa [hmassP, ← seedProb_run] at key


/-- Self-consistency of the stagewise simulator: after every simulated prefix of nonzero
probability, the conditional probability of every stage-`i` test equals the stage simulator's
probability. Hence the premise of `seedProb_view_run_close` holds with `ε = 0` for
`view := run f n` (nonvacuity). -/
theorem seedProb_run_cond [∀ i, Nonempty (C i)] (f : (i : ℕ) → Hist Obs i → C i → Obs i)
    (n : ℕ) (i : ℕ) (hi : i < n) (h : Hist Obs i)
    (h0 : LinearCodes.seedProb (fun c : Hist C n => (run f n c).restrict i hi.le = h) ≠ 0)
    (T : Obs i → Bool) :
    LinearCodes.seedProb (fun c : Hist C n =>
        (run f n c).restrict i hi.le = h ∧ T (run f n c ⟨i, hi⟩) = true) /
      LinearCodes.seedProb (fun c : Hist C n => (run f n c).restrict i hi.le = h) =
    LinearCodes.seedProb (fun c : C i => T (f i h c) = true) := by
  set P := push (run f n) (unif (Hist C n))
  have hPK : P = seqLaw (coinK f) n := push_run_unif f n
  have hK : ∀ j < n, ∀ g : Hist Obs j, IsDist (coinK f j g) := fun j _ g => coinK_isDist f j g
  have hmassP : ∀ S : Hist Obs n → Bool,
      mass P S = LinearCodes.seedProb (fun c => S (run f n c) = true) := fun S => by
    rw [mass_push, mass_unif]
  have hm : marg P i hi.le h = LinearCodes.seedProb (fun c => (run f n c).restrict i hi.le = h) := by
    have : marg P i hi.le h = mass P (fun x => decide (x.restrict i hi.le = h)) := by
      unfold marg push mass
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x.restrict i hi.le = h <;> simp [hx]
    rw [this, hmassP]
    simp
  have hs : seqLaw (coinK f) i h ≠ 0 := by
    rw [← congrFun (marg_seqLaw (coinK f) n hK i hi.le) h, ← hPK, hm]; exact h0
  have := mass_condK P i hi h T
  rw [hPK, condK_seqLaw (coinK f) n hK i hi h hs, coinK, mass_push, mass_unif, ← hPK,
    hmassP, hmassP] at this
  rw [this]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

end Coins

end Generic

open IOPContract Finset
open Generic (Hist run)

variable {Obs C : ℕ → Type} [∀ i, Fintype (Obs i)] [∀ i, DecidableEq (Obs i)]
  [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]

/-- **Stagewise simulation composition, contract form.** `view : Ω → Hist Obs n` is a real
history on uniform finite coins `Ω` (e.g. `Coins × Seq Rand k`); `f i h c` is the stage-`i`
simulator on fresh uniform coins `c : C i`, run adaptively on the simulated history (`run f n`).
If after every real prefix `h` of NONZERO probability, the contract conditional probability of
every stage-`i` test is within `ε i` of the simulator's stage-`i` probability at `h`, then every
whole-history test is `∑_{i<n} ε i`-close. Prefixes of probability `0` are excluded explicitly
(no condition is imposed there). -/
theorem prob_view_run_close {Ω : Type} [Fintype Ω] [Nonempty Ω] (n : ℕ)
    (view : Ω → Hist Obs n) (f : (i : ℕ) → Hist Obs i → C i → Obs i) (ε : ℕ → ℚ)
    (hstage : ∀ (i : ℕ) (hi : i < n) (h : Hist Obs i),
      prob (fun ω => decide ((view ω).restrict i hi.le = h)) ≠ 0 →
      ∀ T : Obs i → Bool,
        |condProb (fun ω => T (view ω ⟨i, hi⟩))
            (fun ω => decide ((view ω).restrict i hi.le = h)) -
          prob (fun c : C i => T (f i h c))| ≤ ε i)
    (test : Hist Obs n → Bool) :
    |prob (fun ω => test (view ω)) - prob (fun c : Hist C n => test (run f n c))| ≤
      ∑ i ∈ range n, ε i := by
  rw [I00.prob_eq_seedProb, I00.prob_eq_seedProb]
  refine Generic.seedProb_view_run_close n view f ε (fun i hi h h0 T => ?_) test
  have hc : prob (fun ω => decide ((view ω).restrict i hi.le = h)) =
      LinearCodes.seedProb (fun ω => (view ω).restrict i hi.le = h) := by
    rw [I00.prob_eq_seedProb]; simp
  have := hstage i hi h (by rwa [hc]) T
  rw [I00.condProb_eq_prob_div, hc, I00.prob_eq_seedProb, I00.prob_eq_seedProb] at this
  simpa only [Bool.and_eq_true, decide_eq_true_eq, and_comm] using this

/-- Projection form: the bound transfers to every test of any deterministic function `proj` of
the history (e.g. the contract `View`). -/
theorem prob_view_run_close_map {Ω V : Type} [Fintype Ω] [Nonempty Ω] (n : ℕ)
    (view : Ω → Hist Obs n) (f : (i : ℕ) → Hist Obs i → C i → Obs i) (ε : ℕ → ℚ)
    (hstage : ∀ (i : ℕ) (hi : i < n) (h : Hist Obs i),
      prob (fun ω => decide ((view ω).restrict i hi.le = h)) ≠ 0 →
      ∀ T : Obs i → Bool,
        |condProb (fun ω => T (view ω ⟨i, hi⟩))
            (fun ω => decide ((view ω).restrict i hi.le = h)) -
          prob (fun c : C i => T (f i h c))| ≤ ε i)
    (proj : Hist Obs n → V) (test : V → Bool) :
    |prob (fun ω => test (proj (view ω))) - prob (fun c : Hist C n => test (proj (run f n c)))| ≤
      ∑ i ∈ range n, ε i :=
  prob_view_run_close n view f ε hstage (fun x => test (proj x))

/-- Exact case: equal conditional next-observation laws on every nonzero-probability prefix give
equal probabilities for every test of every projection. -/
theorem prob_view_run_eq {Ω V : Type} [Fintype Ω] [Nonempty Ω] (n : ℕ)
    (view : Ω → Hist Obs n) (f : (i : ℕ) → Hist Obs i → C i → Obs i)
    (hstage : ∀ (i : ℕ) (hi : i < n) (h : Hist Obs i),
      prob (fun ω => decide ((view ω).restrict i hi.le = h)) ≠ 0 →
      ∀ T : Obs i → Bool,
        condProb (fun ω => T (view ω ⟨i, hi⟩))
            (fun ω => decide ((view ω).restrict i hi.le = h)) =
          prob (fun c : C i => T (f i h c)))
    (proj : Hist Obs n → V) (test : V → Bool) :
    prob (fun ω => test (proj (view ω))) = prob (fun c : Hist C n => test (proj (run f n c))) := by
  have := prob_view_run_close_map n view f (fun _ => 0)
    (fun i hi h h0 T => by rw [hstage i hi h h0 T, sub_self, abs_zero]) proj test
  simp only [sum_const_zero] at this
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

/-- **ZeroKnowledge-shaped corollary.** Under the stagewise premise there is a simulator with a
finite NONEMPTY coin type (`Hist C n`, independent uniform stage coins) whose output is
`∑ ε i`-close to the projected real history for every test. -/
theorem exists_simulator_of_stagewise {Ω V : Type} [Fintype Ω] [Nonempty Ω] (n : ℕ)
    (view : Ω → Hist Obs n) (f : (i : ℕ) → Hist Obs i → C i → Obs i) (ε : ℕ → ℚ)
    (hstage : ∀ (i : ℕ) (hi : i < n) (h : Hist Obs i),
      prob (fun ω => decide ((view ω).restrict i hi.le = h)) ≠ 0 →
      ∀ T : Obs i → Bool,
        |condProb (fun ω => T (view ω ⟨i, hi⟩))
            (fun ω => decide ((view ω).restrict i hi.le = h)) -
          prob (fun c : C i => T (f i h c))| ≤ ε i)
    (proj : Hist Obs n → V) :
    ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (sim : S → V),
      ∀ test : V → Bool,
        |prob (fun ω => test (proj (view ω))) - prob (fun s : S => test (sim s))| ≤
          ∑ i ∈ range n, ε i :=
  ⟨Hist C n, inferInstance, inferInstance, fun c => proj (run f n c),
    prob_view_run_close_map n view f ε hstage proj⟩

/-- Contract form of simulator self-consistency: the stagewise simulator's own history satisfies
the premise of `prob_view_run_eq` (so the premises are satisfiable for every `f`, `n`). -/
theorem condProb_run_stage (f : (i : ℕ) → Hist Obs i → C i → Obs i) (n : ℕ) (i : ℕ)
    (hi : i < n) (h : Hist Obs i)
    (h0 : prob (fun c : Hist C n => decide ((run f n c).restrict i hi.le = h)) ≠ 0)
    (T : Obs i → Bool) :
    condProb (fun c : Hist C n => T (run f n c ⟨i, hi⟩))
        (fun c => decide ((run f n c).restrict i hi.le = h)) =
      prob (fun c : C i => T (f i h c)) := by
  have hc : prob (fun c : Hist C n => decide ((run f n c).restrict i hi.le = h)) =
      LinearCodes.seedProb (fun c => (run f n c).restrict i hi.le = h) := by
    rw [I00.prob_eq_seedProb]; simp
  rw [hc] at h0
  rw [I00.condProb_eq_prob_div, hc, I00.prob_eq_seedProb, I00.prob_eq_seedProb,
    ← Generic.seedProb_run_cond f n i hi h h0 T]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_comm]

end Zook.Char2.Capstone.M06
