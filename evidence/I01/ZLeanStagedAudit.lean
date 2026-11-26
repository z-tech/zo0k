import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp

/-!
# Fiber bounds lift to exact conditional probabilities (uniform finite coins)

Staged for z-lean by the Bizook proof swarm (task I01). Mathlib-only; no z-lean or ArkLib
import, so it can sit under any z-lean library (including `LinearCodes`) without the
`InteractiveProtocol`/ArkLib `Prover` clash. Not yet in any `lean_lib`.

Setting. The sample space is a product `P × R` of two finite types, drawn uniformly:

* `P` is everything sampled BEFORE (or independently of) the fresh challenge: prior prover and
  verifier coins, and any independent extractor coins. Its induced law on transcript
  prefixes is arbitrary (no uniformity of prefixes is assumed or used).
* `R` is the fresh challenge, independent of `P` because the space is a product.

The conditioning event `cond : P → Prop` depends only on `P`, never on the fresh challenge.
The bad event `bad : P → R → Prop` may depend on both (responses may adapt to the challenge).
The conditional probability is the exact ratio
`#{(p, r) | bad p r ∧ cond p} / #{(p, r) | cond p}` with `x / 0 = 0` (Lean's `ℚ` division),
which is the zero-mass convention. The main theorem `condRatio_le_of_fiber` turns a pointwise
bound `#{r | bad p r} / |R| ≤ ε` at every selected `p` into the conditional bound `≤ ε`.

Zero mass. If no `p` satisfies `cond` the ratio is `0`, so `0 ≤ ε` is REQUIRED (the fiber
hypothesis is then vacuous). `condRatio_le_of_fiber` asks for it; `condRatio_eq_zero_of_mass_zero`
records the zero-mass value. No nonemptiness of `P` or `R` is needed: an empty `R` gives `0/0 = 0`.

Corollaries: counting form (`≤ d/|R|`), fresh nonzero polynomial roots (coefficients fixed by
`p`, i.e. before the challenge; any injective challenge embedding, so zero challenges are
included or excluded by the choice of `R`), and `m` INDEPENDENT queries (`R = ι → R₀`, product
coins) with prefix-fixed bad sets, giving `(b/|R₀|)^|ι|`. Sampling WITHOUT replacement is a
different coin space and is not covered by the product corollary (the general theorem still
applies to any finite `R`).
-/

namespace FiberConditioning

open Finset
open scoped BigOperators

section Product

variable {P R : Type*} [Fintype P] [Fintype R]

/-- Counting a product event by its fibers over the first coordinate. -/
theorem card_filter_prod_eq_sum (bad : P → R → Prop) [∀ p r, Decidable (bad p r)] :
    (univ.filter fun z : P × R => bad z.1 z.2).card =
      ∑ p, (univ.filter fun r => bad p r).card := by
  simp only [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]

/-- A condition on the first coordinate keeps every fresh challenge: its count is
`#{p | cond p} * |R|`. -/
theorem card_filter_prod_fst (cond : P → Prop) [DecidablePred cond] :
    (univ.filter fun z : P × R => cond z.1).card =
      (univ.filter cond).card * Fintype.card R := by
  rw [card_filter_prod_eq_sum (fun p (_ : R) => cond p), ← sum_filter_add_sum_filter_not univ cond]
  have h1 : ∀ p ∈ univ.filter cond, (univ.filter fun _ : R => cond p).card = Fintype.card R := by
    intro p hp
    rw [filter_true_of_mem (fun _ _ => (mem_filter.mp hp).2), card_univ]
  have h2 : ∀ p ∈ univ.filter (fun p => ¬ cond p),
      (univ.filter fun _ : R => cond p).card = 0 := by
    intro p hp
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun _ _ => (mem_filter.mp hp).2
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const_zero, smul_eq_mul, add_zero]

/-- The joint count is the sum over SELECTED prefixes of their bad fibers. -/
theorem card_filter_prod_and_fst (cond : P → Prop) [DecidablePred cond] (bad : P → R → Prop)
    [∀ p r, Decidable (bad p r)] :
    (univ.filter fun z : P × R => bad z.1 z.2 ∧ cond z.1).card =
      ∑ p ∈ univ.filter cond, (univ.filter fun r => bad p r).card := by
  rw [card_filter_prod_eq_sum (fun p r => bad p r ∧ cond p), sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : cond p
  · simp [hp]
  · simp [hp]

/-- Zero conditioning mass: the conditional ratio is `0`. -/
theorem condRatio_eq_zero_of_mass_zero (cond : P → Prop) [DecidablePred cond]
    (bad : P → R → Prop) [∀ p r, Decidable (bad p r)] (h : ∀ p, ¬ cond p) :
    ((univ.filter fun z : P × R => bad z.1 z.2 ∧ cond z.1).card : ℚ) /
      (univ.filter fun z : P × R => cond z.1).card = 0 := by
  have : (univ.filter fun z : P × R => cond z.1) = ∅ :=
    filter_eq_empty_iff.mpr fun z _ => h z.1
  rw [this, card_empty, Nat.cast_zero, div_zero]

/-- **Fiber bounds lift to the exact conditional probability.** If at every selected prefix
`p` the fresh-challenge probability of `bad p` is at most `ε`, then
`Pr[bad | cond] ≤ ε` over the product of uniform finite coins. `0 ≤ ε` is needed for the
zero-mass case (where the hypothesis is vacuous and the ratio is `0`). -/
theorem condRatio_le_of_fiber (cond : P → Prop) [DecidablePred cond] (bad : P → R → Prop)
    [∀ p r, Decidable (bad p r)] {ε : ℚ} (hε : 0 ≤ ε)
    (h : ∀ p, cond p → ((univ.filter fun r => bad p r).card : ℚ) / Fintype.card R ≤ ε) :
    ((univ.filter fun z : P × R => bad z.1 z.2 ∧ cond z.1).card : ℚ) /
      (univ.filter fun z : P × R => cond z.1).card ≤ ε := by
  rw [card_filter_prod_and_fst, card_filter_prod_fst]
  -- each selected fiber has at most `ε * |R|` bad challenges (also when `R` is empty)
  have hfib : ∀ p ∈ univ.filter cond,
      ((univ.filter fun r => bad p r).card : ℚ) ≤ ε * Fintype.card R := by
    intro p hp
    rcases Nat.eq_zero_or_pos (Fintype.card R) with h0 | hpos
    · have : (univ.filter fun r => bad p r).card = 0 :=
        Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans (card_univ.trans h0).le)
      simp [this, h0]
    · have hR : (0 : ℚ) < Fintype.card R := by exact_mod_cast hpos
      exact (div_le_iff₀ hR).mp (h p (mem_filter.mp hp).2)
  have hnum : ((∑ p ∈ univ.filter cond, (univ.filter fun r => bad p r).card : ℕ) : ℚ) ≤
      ε * (((univ.filter cond).card * Fintype.card R : ℕ) : ℚ) := by
    push_cast
    calc (∑ p ∈ univ.filter cond, ((univ.filter fun r => bad p r).card : ℚ))
        ≤ ∑ _p ∈ univ.filter cond, ε * (Fintype.card R : ℚ) := sum_le_sum hfib
      _ = ε * ((univ.filter cond).card * Fintype.card R) := by
        rw [sum_const, nsmul_eq_mul]; ring
  rcases Nat.eq_zero_or_pos ((univ.filter cond).card * Fintype.card R) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]; exact hε
  · rw [div_le_iff₀ (by exact_mod_cast hpos)]
    exact hnum

/-- Counting form: at most `d` bad fresh challenges at every selected prefix gives
`Pr[bad | cond] ≤ d/|R|`. -/
theorem condRatio_le_of_fiber_card (cond : P → Prop) [DecidablePred cond] (bad : P → R → Prop)
    [∀ p r, Decidable (bad p r)] (d : ℕ)
    (h : ∀ p, cond p → (univ.filter fun r => bad p r).card ≤ d) :
    ((univ.filter fun z : P × R => bad z.1 z.2 ∧ cond z.1).card : ℚ) /
      (univ.filter fun z : P × R => cond z.1).card ≤ (d : ℚ) / Fintype.card R :=
  condRatio_le_of_fiber cond bad (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    fun p hp => div_le_div_of_nonneg_right (by exact_mod_cast h p hp) (Nat.cast_nonneg _)

end Product

section Roots

variable {R F : Type*} [Fintype R] [CommRing F] [IsDomain F]

/-- A nonzero polynomial fixed before the challenge vanishes on at most `natDegree` challenges
of any injectively embedded challenge domain. Any event forcing a root has at most that many
challenges. -/
theorem card_fiber_le_natDegree (embed : R → F) (hinj : Function.Injective embed)
    (p : Polynomial F) (hp : p ≠ 0) (event : R → Prop) [DecidablePred event]
    (hroot : ∀ r, event r → p.eval (embed r) = 0) :
    (univ.filter event).card ≤ p.natDegree := by
  classical
  have hsub : (univ.filter event).image embed ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hroot r (mem_filter.mp hr).2
  calc (univ.filter event).card = ((univ.filter event).image embed).card :=
        (card_image_of_injective _ hinj).symm
    _ ≤ p.roots.toFinset.card := card_le_card hsub
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

/-- Conditional fresh-root bound. `polynomial p` is fixed by the prior coins `p` (it cannot
depend on the fresh challenge); the bad event may adapt to the challenge but implies a root. -/
theorem condRatio_le_of_fresh_polynomial {P : Type*} [Fintype P] (embed : R → F)
    (hinj : Function.Injective embed) (polynomial : P → Polynomial F)
    (cond : P → Prop) [DecidablePred cond] (bad : P → R → Prop) [∀ p r, Decidable (bad p r)]
    (d : ℕ) (hne : ∀ p, cond p → polynomial p ≠ 0)
    (hdeg : ∀ p, cond p → (polynomial p).natDegree ≤ d)
    (hroot : ∀ p r, cond p → bad p r → (polynomial p).eval (embed r) = 0) :
    ((univ.filter fun z : P × R => bad z.1 z.2 ∧ cond z.1).card : ℚ) /
      (univ.filter fun z : P × R => cond z.1).card ≤ (d : ℚ) / Fintype.card R :=
  condRatio_le_of_fiber_card cond bad d fun p hp =>
    (card_fiber_le_natDegree embed hinj _ (hne p hp) _ fun r hr => hroot p r hp hr).trans
      (hdeg p hp)

end Roots

section Queries

variable {ι R₀ : Type*} [Fintype ι] [DecidableEq ι] [Fintype R₀]

/-- `|ι|` INDEPENDENT queries (product coins `ι → R₀`): if each query must land in a fixed set
of at most `b` points, at most `b ^ |ι|` query vectors qualify. -/
theorem card_queries_le (B : ι → Finset R₀) (b : ℕ) (hB : ∀ i, (B i).card ≤ b)
    (event : (ι → R₀) → Prop) [DecidablePred event] (hit : ∀ r, event r → ∀ i, r i ∈ B i) :
    (univ.filter event).card ≤ b ^ Fintype.card ι := by
  calc (univ.filter event).card ≤ (Fintype.piFinset B).card :=
        card_le_card fun r hr => Fintype.mem_piFinset.mpr (hit r (mem_filter.mp hr).2)
    _ = ∏ i, (B i).card := Fintype.card_piFinset B
    _ ≤ b ^ (univ : Finset ι).card := prod_le_pow_card _ _ _ fun i _ => hB i
    _ = b ^ Fintype.card ι := by rw [card_univ]

/-- Conditional bound for `|ι|` independent fresh queries whose bad sets `B p i` (size `≤ b`)
are fixed by the prior coins `p`: `Pr[bad | cond] ≤ (b/|R₀|)^|ι|`. -/
theorem condRatio_le_of_queries {P : Type*} [Fintype P] (B : P → ι → Finset R₀) (b : ℕ)
    (cond : P → Prop) [DecidablePred cond] (bad : P → (ι → R₀) → Prop)
    [∀ p r, Decidable (bad p r)] (hB : ∀ p, cond p → ∀ i, (B p i).card ≤ b)
    (hit : ∀ p r, cond p → bad p r → ∀ i, r i ∈ B p i) :
    ((univ.filter fun z : P × (ι → R₀) => bad z.1 z.2 ∧ cond z.1).card : ℚ) /
      (univ.filter fun z : P × (ι → R₀) => cond z.1).card ≤
        ((b : ℚ) / Fintype.card R₀) ^ Fintype.card ι := by
  have h := condRatio_le_of_fiber_card cond bad (b ^ Fintype.card ι) fun p hp =>
    card_queries_le (B p) b (hB p hp) (bad p) fun r hr => hit p r hp hr
  rwa [Fintype.card_fun, Nat.cast_pow, Nat.cast_pow, ← div_pow] at h

end Queries

end FiberConditioning

#check @FiberConditioning.card_filter_prod_eq_sum
#print axioms FiberConditioning.card_filter_prod_eq_sum
#check @FiberConditioning.card_filter_prod_fst
#print axioms FiberConditioning.card_filter_prod_fst
#check @FiberConditioning.card_filter_prod_and_fst
#print axioms FiberConditioning.card_filter_prod_and_fst
#check @FiberConditioning.condRatio_eq_zero_of_mass_zero
#print axioms FiberConditioning.condRatio_eq_zero_of_mass_zero
#check @FiberConditioning.condRatio_le_of_fiber
#print axioms FiberConditioning.condRatio_le_of_fiber
#check @FiberConditioning.condRatio_le_of_fiber_card
#print axioms FiberConditioning.condRatio_le_of_fiber_card
#check @FiberConditioning.card_fiber_le_natDegree
#print axioms FiberConditioning.card_fiber_le_natDegree
#check @FiberConditioning.condRatio_le_of_fresh_polynomial
#print axioms FiberConditioning.condRatio_le_of_fresh_polynomial
#check @FiberConditioning.card_queries_le
#print axioms FiberConditioning.card_queries_le
#check @FiberConditioning.condRatio_le_of_queries
#print axioms FiberConditioning.condRatio_le_of_queries
