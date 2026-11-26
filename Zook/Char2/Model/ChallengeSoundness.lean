import Review.IOPContract
import Zook.Char2.Proofs.Components
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Fresh challenge bounds in the shared contract's exact probability model

The polynomial is a function of the prior coins/prefix, never of the fresh
challenge. Responses and acceptance may depend on that challenge. This is the
missing bridge from deterministic root bounds to an actual round probability;
it does not assume honest auxiliaries or uniform transcript prefixes.
-/
namespace Zook.Char2.Model.ChallengeSoundness
open scoped BigOperators
open Polynomial

/-- Count an event under independent finite coins by its conditional fibers. -/
theorem card_event_product {Ω C : Type} [Fintype Ω] [Fintype C]
    (event : Ω → C → Bool) :
    (Finset.univ.filter (fun z : Ω × C => event z.1 z.2)).card =
      ∑ ω : Ω, (Finset.univ.filter (fun c : C => event ω c)).card := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]

/-- Pointwise conditional counting implies an unconditional probability bound.
`Ω` can contain all earlier verifier and malicious-prover coins. -/
theorem prob_product_le_of_fiber_count {Ω C : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype C] [Nonempty C] (event : Ω → C → Bool) (d : ℕ)
    (h : ∀ ω, (Finset.univ.filter (fun c : C => event ω c)).card ≤ d) :
    IOPContract.prob (fun z : Ω × C => event z.1 z.2) ≤
      (d : ℚ) / Fintype.card C := by
  have hc : (0 : ℚ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have ho : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have count : (Finset.univ.filter (fun z : Ω × C => event z.1 z.2)).card ≤
      Fintype.card Ω * d := by
    rw [card_event_product]
    calc (∑ ω : Ω, (Finset.univ.filter (fun c : C => event ω c)).card)
        ≤ ∑ _ : Ω, d := Finset.sum_le_sum (fun ω _ => h ω)
      _ = Fintype.card Ω * d := by simp
  unfold IOPContract.prob
  rw [Fintype.card_prod, Nat.cast_mul]
  calc _ ≤ ((Fintype.card Ω : ℚ) * d) / (Fintype.card Ω * Fintype.card C) :=
      div_le_div_of_nonneg_right (by exact_mod_cast count) (le_of_lt (mul_pos ho hc))
    _ = (d : ℚ) / Fintype.card C := by field_simp

/-- A prefix-only conditioning event keeps every fresh challenge available.
In particular its sample count is exactly selected-prefix count times `|C|`. -/
theorem card_prefix_condition {Ω C : Type} [Fintype Ω] [Fintype C]
    (condition : Ω → Bool) :
    (Finset.univ.filter (fun z : Ω × C => condition z.1)).card =
      (Finset.univ.filter (fun ω : Ω => condition ω)).card * Fintype.card C := by
  classical
  rw [card_event_product (fun ω _ => condition ω)]
  calc (∑ ω : Ω, (Finset.univ.filter (fun _ : C => condition ω)).card)
      = ∑ ω ∈ Finset.univ.filter (fun ω : Ω => condition ω), Fintype.card C := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro ω _
        cases condition ω <;> simp
    _ = _ := by simp

/-- The shared contract's conditional probability, including its zero-mass
conditioning convention. A rare bad prefix does not dilute this bound: only
selected prefixes appear in numerator AND denominator. -/
theorem condProb_product_le_of_fiber_count {Ω C : Type} [Fintype Ω]
    [Fintype C] [Nonempty C] (condition : Ω → Bool) (event : Ω → C → Bool) (d : ℕ)
    (h : ∀ ω, condition ω = true →
      (Finset.univ.filter (fun c : C => event ω c)).card ≤ d) :
    IOPContract.condProb (fun z : Ω × C => event z.1 z.2)
      (fun z : Ω × C => condition z.1) ≤ (d : ℚ) / Fintype.card C := by
  classical
  have hc : (0 : ℚ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have count : (Finset.univ.filter (fun z : Ω × C => event z.1 z.2 && condition z.1)).card ≤
      (Finset.univ.filter (fun ω : Ω => condition ω)).card * d := by
    rw [card_event_product (fun ω c => event ω c && condition ω)]
    calc (∑ ω : Ω, (Finset.univ.filter (fun c : C => event ω c && condition ω)).card)
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Ω => condition ω), d := by
          rw [Finset.sum_filter]
          apply Finset.sum_le_sum
          intro ω _
          cases hb : condition ω with
          | false => simp
          | true => simpa using h ω hb
      _ = _ := by simp
  unfold IOPContract.condProb
  rw [card_prefix_condition, Nat.cast_mul]
  by_cases hz : (Finset.univ.filter (fun ω : Ω => condition ω)).card = 0
  · simp only [hz, Nat.cast_zero, zero_mul, div_zero]
    exact div_nonneg (Nat.cast_nonneg d) (le_of_lt hc)
  · have hs : (0 : ℚ) < (Finset.univ.filter (fun ω : Ω => condition ω)).card := by
      exact_mod_cast Nat.pos_of_ne_zero hz
    calc _ ≤ (((Finset.univ.filter (fun ω : Ω => condition ω)).card : ℚ) * d) /
          ((Finset.univ.filter (fun ω : Ω => condition ω)).card * Fintype.card C) :=
        div_le_div_of_nonneg_right (by exact_mod_cast count) (le_of_lt (mul_pos hs hc))
      _ = (d : ℚ) / Fintype.card C := by field_simp

variable {F C : Type} [Field F] [DecidableEq F] [Fintype C]

/-- Root counting for any injectively represented finite challenge domain. -/
theorem roots_on_domain_le (embed : C → F) (hinj : Function.Injective embed)
    (p : F[X]) (hp : p ≠ 0) :
    (Finset.univ.filter (fun c : C => p.eval (embed c) = 0)).card ≤ p.natDegree := by
  classical
  let s := Finset.univ.filter (fun c : C => p.eval (embed c) = 0)
  have hsub : s.image embed ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact (Finset.mem_filter.mp hc).2
  calc s.card = (s.image embed).card := (Finset.card_image_of_injective s hinj).symm
    _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := p.roots.toFinset_card_le
    _ ≤ p.natDegree := Polynomial.card_roots' p

/-- Conditional fresh-challenge soundness in the exact `KnowledgeSound`
probability semantics: `Pr[event | bad prior state] ≤ d/|C|`. The bad-state
predicate is prefix-only, so it cannot select a favorable fresh challenge.
Zero-probability bad states are handled by the contract's `condProb = 0` rule. -/
theorem fresh_polynomial_conditional_bound {Ω Prefix : Type} [Fintype Ω]
    [Nonempty C] (embed : C → F) (hinj : Function.Injective embed)
    (history : Ω → Prefix) (polynomial : Prefix → F[X])
    (bad : Ω → Bool) (event : Ω → C → Bool) (d : ℕ)
    (hne : ∀ ω, bad ω = true → polynomial (history ω) ≠ 0)
    (hdeg : ∀ ω, bad ω = true → (polynomial (history ω)).natDegree ≤ d)
    (hroot : ∀ ω c, bad ω = true → event ω c = true →
      (polynomial (history ω)).eval (embed c) = 0) :
    IOPContract.condProb (fun z : Ω × C => event z.1 z.2)
      (fun z : Ω × C => bad z.1) ≤ (d : ℚ) / Fintype.card C := by
  classical
  apply condProb_product_le_of_fiber_count bad event d
  intro ω hb
  have hsub : (Finset.univ.filter (fun c : C => event ω c)) ⊆
      (Finset.univ.filter (fun c : C => (polynomial (history ω)).eval (embed c) = 0)) := by
    intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ c,
      hroot ω c hb (Finset.mem_filter.mp hc).2⟩
  exact (Finset.card_le_card hsub).trans
    ((roots_on_domain_le embed hinj _ (hne ω hb)).trans (hdeg ω hb))

/-- Conditional version for the packed frontend's nonzero challenge domain. -/
theorem fresh_nonzero_polynomial_conditional_bound [Fintype F]
    {Ω Prefix : Type} [Fintype Ω]
    (history : Ω → Prefix) (polynomial : Prefix → F[X])
    (bad : Ω → Bool) (event : Ω → Fˣ → Bool) (d : ℕ)
    (hne : ∀ ω, bad ω = true → polynomial (history ω) ≠ 0)
    (hdeg : ∀ ω, bad ω = true → (polynomial (history ω)).natDegree ≤ d)
    (hroot : ∀ ω c, bad ω = true → event ω c = true →
      (polynomial (history ω)).eval (c : F) = 0) :
    IOPContract.condProb (fun z : Ω × Fˣ => event z.1 z.2)
      (fun z : Ω × Fˣ => bad z.1) ≤ (d : ℚ) / (Fintype.card F - 1 : ℕ) := by
  simpa only [Fintype.card_units] using
    fresh_polynomial_conditional_bound (fun c : Fˣ => (c : F)) Units.val_injective
      history polynomial bad event d hne hdeg hroot

/-- Actual root-event bound with arbitrary prior prefix generation and adaptive
responses. Coefficients are frozen by the type `polynomial : Prefix → F[X]`
before the independent `C` coordinate is sampled. -/
theorem fresh_polynomial_bound {Ω Prefix : Type} [Fintype Ω] [Nonempty Ω]
    [Nonempty C] (embed : C → F) (hinj : Function.Injective embed)
    (history : Ω → Prefix) (polynomial : Prefix → F[X]) (event : Ω → C → Bool)
    (d : ℕ) (hne : ∀ ω, polynomial (history ω) ≠ 0)
    (hdeg : ∀ ω, (polynomial (history ω)).natDegree ≤ d)
    (hroot : ∀ ω c, event ω c = true → (polynomial (history ω)).eval (embed c) = 0) :
    IOPContract.prob (fun z : Ω × C => event z.1 z.2) ≤
      (d : ℚ) / Fintype.card C := by
  classical
  apply prob_product_le_of_fiber_count event d
  intro ω
  have hsub : (Finset.univ.filter (fun c : C => event ω c)) ⊆
      (Finset.univ.filter (fun c : C => (polynomial (history ω)).eval (embed c) = 0)) := by
    intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, hroot ω c (Finset.mem_filter.mp hc).2⟩
  exact (Finset.card_le_card hsub).trans
    ((roots_on_domain_le embed hinj _ (hne ω)).trans (hdeg ω))

/-- A bad-prefix event may have arbitrary probability under the prior coins.
Only false prefixes need a nonzero defect polynomial; no uniformity or honesty
of the induced transcript prefix is assumed. -/
theorem fresh_polynomial_bad_prefix_bound {Ω Prefix : Type} [Fintype Ω] [Nonempty Ω]
    [Nonempty C] (embed : C → F) (hinj : Function.Injective embed)
    (history : Ω → Prefix) (polynomial : Prefix → F[X])
    (bad : Ω → Bool) (event : Ω → C → Bool) (d : ℕ)
    (hne : ∀ ω, bad ω = true → polynomial (history ω) ≠ 0)
    (hdeg : ∀ ω, (polynomial (history ω)).natDegree ≤ d)
    (hroot : ∀ ω c, bad ω = true → event ω c = true →
      (polynomial (history ω)).eval (embed c) = 0) :
    IOPContract.prob (fun z : Ω × C => bad z.1 && event z.1 z.2) ≤
      (d : ℚ) / Fintype.card C := by
  classical
  apply prob_product_le_of_fiber_count (fun ω c => bad ω && event ω c) d
  intro ω
  cases hb : bad ω with
  | false => simp
  | true =>
    have hsub : (Finset.univ.filter (fun c : C => bad ω && event ω c)) ⊆
        (Finset.univ.filter (fun c : C => (polynomial (history ω)).eval (embed c) = 0)) := by
      intro c hc
      have he : event ω c = true := by simpa [hb] using (Finset.mem_filter.mp hc).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, hroot ω c hb he⟩
    simpa only [hb] using (Finset.card_le_card hsub).trans
      ((roots_on_domain_le embed hinj _ (hne ω hb)).trans (hdeg ω))

/-- Fresh nonzero field challenges have denominator `|F|-1`, not `|F|`. -/
theorem fresh_nonzero_polynomial_bound [Fintype F]
    {Ω Prefix : Type} [Fintype Ω] [Nonempty Ω]
    (history : Ω → Prefix) (polynomial : Prefix → F[X])
    (bad : Ω → Bool) (event : Ω → Fˣ → Bool) (d : ℕ)
    (hne : ∀ ω, bad ω = true → polynomial (history ω) ≠ 0)
    (hdeg : ∀ ω, (polynomial (history ω)).natDegree ≤ d)
    (hroot : ∀ ω c, bad ω = true → event ω c = true →
      (polynomial (history ω)).eval (c : F) = 0) :
    IOPContract.prob (fun z : Ω × Fˣ => bad z.1 && event z.1 z.2) ≤
      (d : ℚ) / (Fintype.card F - 1 : ℕ) := by
  simpa only [Fintype.card_units] using
    fresh_polynomial_bad_prefix_bound (fun c : Fˣ => (c : F)) Units.val_injective
      history polynomial bad event d hne hdeg hroot

local instance productChecksDecidable (a b c : F) (aux : Zook.Char2.Components.ProductAux F)
    (challenge t u : F) :
    Decidable (Zook.Char2.Components.productChecks a b c aux challenge t u) := by
  unfold Zook.Char2.Components.productChecks
  infer_instance

local instance squareChecksDecidable (a b : F) (aux : Zook.Char2.Components.SquareAux F)
    (challenge t : F) :
    Decidable (Zook.Char2.Components.squareChecks a b aux challenge t) := by
  unfold Zook.Char2.Components.squareChecks
  infer_instance

/-- Packed-frontend (`ComponentTargets`, not the standalone Rust backend)
product soundness with arbitrary pre-challenge auxiliaries and arbitrary
post-challenge response functions. Prior coins may choose different source
values on every prefix; only acceptance of a false source product is charged.
This instantiates P03/P04 in the shared contract's probability semantics. -/
theorem product_forgery_probability [Fintype F] [CharP F 2]
    {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (a b c : Ω → F) (aux : Ω → Zook.Char2.Components.ProductAux F)
    (respondA respondB : Ω → Fˣ → F) :
    IOPContract.prob (fun z : Ω × Fˣ =>
      decide (a z.1 * b z.1 ≠ c z.1) &&
      decide (Zook.Char2.Components.productChecks (a z.1) (b z.1) (c z.1) (aux z.1)
        (z.2 : F) (respondA z.1 z.2) (respondB z.1 z.2))) ≤
      (2 : ℚ) / (Fintype.card F - 1 : ℕ) := by
  refine fresh_nonzero_polynomial_bound (F := F) (Ω := Ω) (Prefix := Ω) id
    (fun ω => Zook.Char2.Components.productPolynomial (a ω) (b ω) (c ω) (aux ω))
    (fun ω => decide (a ω * b ω ≠ c ω))
    (fun ω challenge => decide (Zook.Char2.Components.productChecks (a ω) (b ω) (c ω)
      (aux ω) (challenge : F) (respondA ω challenge) (respondB ω challenge))) 2 ?_ ?_ ?_
  · intro ω h
    exact Zook.Char2.Components.Proofs.product_nonzero (a ω) (b ω) (c ω) (aux ω)
      (of_decide_eq_true h)
  · intro ω
    simp only [Zook.Char2.Components.productPolynomial]
    compute_degree
  · intro ω challenge _ h
    exact Zook.Char2.Components.Proofs.product_accepts_root (a ω) (b ω) (c ω) (aux ω)
      (challenge : F) (respondA ω challenge) (respondB ω challenge) (of_decide_eq_true h)

/-- The packed-frontend square reduction's responses can likewise be adaptive, while its
committed source and square auxiliary are fixed before the fresh challenge. -/
theorem square_forgery_probability [Fintype F] [CharP F 2]
    {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (a b : Ω → F) (aux : Ω → Zook.Char2.Components.SquareAux F)
    (respond : Ω → Fˣ → F) :
    IOPContract.prob (fun z : Ω × Fˣ =>
      decide ((a z.1)^2 ≠ b z.1) &&
      decide (Zook.Char2.Components.squareChecks (a z.1) (b z.1) (aux z.1)
        (z.2 : F) (respond z.1 z.2))) ≤
      (2 : ℚ) / (Fintype.card F - 1 : ℕ) := by
  refine fresh_nonzero_polynomial_bound (F := F) (Ω := Ω) (Prefix := Ω) id
    (fun ω => Zook.Char2.Components.squarePolynomial (a ω) (b ω) (aux ω))
    (fun ω => decide ((a ω)^2 ≠ b ω))
    (fun ω challenge => decide (Zook.Char2.Components.squareChecks (a ω) (b ω)
      (aux ω) (challenge : F) (respond ω challenge))) 2 ?_ ?_ ?_
  · intro ω h
    exact Zook.Char2.Components.Proofs.square_nonzero (a ω) (b ω) (aux ω)
      (of_decide_eq_true h)
  · intro ω
    simp only [Zook.Char2.Components.squarePolynomial]
    compute_degree
  · intro ω challenge _ h
    exact Zook.Char2.Components.Proofs.square_accepts_root (a ω) (b ω) (aux ω)
      (challenge : F) (respond ω challenge) (of_decide_eq_true h)

/-- Packed-frontend power batching: nonzero residuals fixed by the prior prefix
can cancel under fresh power
batching at most `(n-1)/(|F|-1)` of the time. The residual array may depend on
all earlier challenges and responses, but not on this fresh batching scalar. -/
theorem batch_cancellation_probability [Fintype F] [CharP F 2]
    {Ω : Type} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (residuals : Ω → Fin n → F) :
    IOPContract.prob (fun z : Ω × Fˣ =>
      decide (∃ i, residuals z.1 i ≠ 0) &&
      decide ((Zook.Char2.Components.batchPolynomial (residuals z.1)).eval (z.2 : F) = 0)) ≤
      ((n - 1 : ℕ) : ℚ) / (Fintype.card F - 1 : ℕ) := by
  refine fresh_nonzero_polynomial_bound (F := F) (Ω := Ω) (Prefix := Ω) id
    (fun ω => Zook.Char2.Components.batchPolynomial (residuals ω))
    (fun ω => decide (∃ i, residuals ω i ≠ 0))
    (fun ω challenge => decide ((Zook.Char2.Components.batchPolynomial (residuals ω)).eval
      (challenge : F) = 0)) (n - 1) ?_ ?_ ?_
  · intro ω h
    exact Zook.Char2.Components.Proofs.batch_nonzero n (residuals ω) (of_decide_eq_true h)
  · intro ω
    simp only [Zook.Char2.Components.batchPolynomial]
    apply natDegree_sum_le_of_forall_le
    intro i _
    refine le_trans ?_ (Nat.le_sub_one_of_lt i.isLt)
    compute_degree
  · intro _ _ _ h
    exact of_decide_eq_true h

/-- The standalone `rust/bizook` backend uses one response, full-field t, and
an affine defect. This differs from `ComponentTargets`' two-response frontend.
The auxiliary `pi` is arbitrary, not assumed to be `rho*b`. -/
noncomputable def backendProductDefect (a b c rho pi : F) : F[X] :=
  Polynomial.C (rho * b - pi) + Polynomial.C (a * b - c) * X

omit [DecidableEq F] in
theorem backend_product_defect_nonzero (a b c rho pi : F) (h : a * b ≠ c) :
    backendProductDefect a b c rho pi ≠ 0 := by
  intro hp
  have hc := congrArg (fun p : F[X] => p.coeff 1) hp
  have hz : a * b - c = 0 := by simpa [backendProductDefect] using hc
  exact h (sub_eq_zero.mp hz)

omit [DecidableEq F] in
theorem backend_product_accepts_root (a b c rho pi t z : F)
    (hz : z = rho + t * a) (hcheck : z * b = pi + t * c) :
    (backendProductDefect a b c rho pi).eval t = 0 := by
  simp only [backendProductDefect, eval_add, eval_mul, eval_C, eval_X]
  linear_combination hcheck - b * hz

/-- Backend product reduction: for arbitrary prior coins, arbitrary committed
auxiliary values and challenge-dependent responses, accepting BOTH linear
relations for a false source product has probability at most `1/|F|`.
The full field is sampled, including zero, exactly as `protocol.rs::prove`.
A separate aggregation/binding proof must connect these two relations to the
actual verifier; it is not presumed here. -/
theorem backend_product_forgery_probability [Fintype F]
    {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (a b c rho pi : Ω → F) (respond : Ω → F → F) :
    IOPContract.prob (fun z : Ω × F =>
      decide (a z.1 * b z.1 ≠ c z.1) &&
      decide (respond z.1 z.2 = rho z.1 + z.2 * a z.1 ∧
        respond z.1 z.2 * b z.1 = pi z.1 + z.2 * c z.1)) ≤
      (1 : ℚ) / Fintype.card F := by
  refine fresh_polynomial_bad_prefix_bound (F := F) (C := F)
    (Ω := Ω) (Prefix := Ω) id Function.injective_id id
    (fun ω => backendProductDefect (a ω) (b ω) (c ω) (rho ω) (pi ω))
    (fun ω => decide (a ω * b ω ≠ c ω))
    (fun ω challenge => decide (respond ω challenge = rho ω + challenge * a ω ∧
      respond ω challenge * b ω = pi ω + challenge * c ω)) 1 ?_ ?_ ?_
  · intro ω h
    exact backend_product_defect_nonzero _ _ _ _ _ (of_decide_eq_true h)
  · intro ω
    simp only [backendProductDefect]
    compute_degree
  · intro ω challenge _ h
    obtain ⟨hz, hc⟩ := of_decide_eq_true h
    exact backend_product_accepts_root _ _ _ _ _ _ _ hz hc

/-- Backend R3/R4 conditional soundness, with no probability dilution from rare
false-product prefixes. This is the `condProb` form needed by the round-by-round
state-function contract; the remaining binding/aggregation connection is separate. -/
theorem backend_product_conditional_probability [Fintype F]
    {Ω : Type} [Fintype Ω]
    (a b c rho pi : Ω → F) (respond : Ω → F → F) :
    IOPContract.condProb (fun z : Ω × F =>
      decide (respond z.1 z.2 = rho z.1 + z.2 * a z.1 ∧
        respond z.1 z.2 * b z.1 = pi z.1 + z.2 * c z.1))
      (fun z : Ω × F => decide (a z.1 * b z.1 ≠ c z.1)) ≤
      (1 : ℚ) / Fintype.card F := by
  refine fresh_polynomial_conditional_bound (F := F) (C := F)
    (Ω := Ω) (Prefix := Ω) id Function.injective_id id
    (fun ω => backendProductDefect (a ω) (b ω) (c ω) (rho ω) (pi ω))
    (fun ω => decide (a ω * b ω ≠ c ω))
    (fun ω challenge => decide (respond ω challenge = rho ω + challenge * a ω ∧
      respond ω challenge * b ω = pi ω + challenge * c ω)) 1 ?_ ?_ ?_
  · intro ω h
    exact backend_product_defect_nonzero _ _ _ _ _ (of_decide_eq_true h)
  · intro ω _
    simp only [backendProductDefect]
    compute_degree
  · intro ω challenge _ h
    obtain ⟨hz, hc⟩ := of_decide_eq_true h
    exact backend_product_accepts_root _ _ _ _ _ _ _ hz hc

end Zook.Char2.Model.ChallengeSoundness
