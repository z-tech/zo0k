import Zook.Char2.Proofs.Joint2
import Review.IOPContract
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact finite-distribution privacy of polynomial pads. The probabilities use
`IOPContract.prob`, so these are event-distribution equalities, not just claims
that a map is bijective. The final specialization concerns the high-monomial
padding in `JointTargets`; novel-basis padding needs its separate basis bridge.
No claim about an adaptive complete verifier view is made here. -/
namespace Zook.Char2.Model.PadPrivacy
open scoped BigOperators

/-- Uniform finite coins are invariant under a bijection, for every event. -/
theorem prob_bijective {A B : Type} [Fintype A] [Fintype B]
    (f : A → B) (hf : Function.Bijective f) (event : B → Bool) :
    IOPContract.prob (fun a => event (f a)) = IOPContract.prob event := by
  classical
  let e := Equiv.ofBijective f hf
  have hcard : (Finset.univ.filter fun a => event (f a)).card =
      (Finset.univ.filter fun b => event b).card := by
    rw [← Finset.map_univ_equiv e, Finset.filter_map, Finset.card_map]
    rfl
  unfold IOPContract.prob
  rw [hcard, Fintype.card_congr e]

/-- A surjective additive map sends uniform input coins to uniform output coins.
The proof counts all fibers, including a nontrivial kernel: injectivity of the
padding map is unnecessary when there are more pads than observations. -/
theorem prob_surjective_addHom {A B : Type} [AddGroup A] [AddGroup B]
    [Fintype A] [Fintype B] (f : A →+ B) (hf : Function.Surjective f)
    (event : B → Bool) :
    IOPContract.prob (fun a => event (f a)) = IOPContract.prob event := by
  classical
  let k := (Finset.univ.filter fun a : A => f a = 0).card
  have hcount (test : B → Bool) :
      (Finset.univ.filter fun a => test (f a)).card =
        (Finset.univ.filter fun b => test b).card * k := by
    have hc := Finset.sum_card_fiberwise_eq_card_filter Finset.univ
      (Finset.univ.filter fun b => test b) f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [← hc]
    apply Finset.sum_const_nat
    intro b _
    exact AddMonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf 0)
  have hdom : Fintype.card A = Fintype.card B * k := by
    simpa using hcount (fun _ => true)
  have hk : k ≠ 0 := by
    apply Nat.ne_of_gt
    apply Finset.card_pos.mpr
    exact ⟨0, by simp⟩
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  unfold IOPContract.prob
  rw [hcount, hdom, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ hkQ

/-- Adding any hidden source vector to a surjective linear pad leaves the
complete observation vector uniform, not merely each coordinate separately. -/
theorem prob_masked_surjective {A B : Type} [AddGroup A] [AddGroup B]
    [Fintype A] [Fintype B] (f : A →+ B) (hf : Function.Surjective f)
    (source : B) (event : B → Bool) :
    IOPContract.prob (fun a => event (f a + source)) = IOPContract.prob event := by
  calc
    _ = IOPContract.prob (fun b => event (b + source)) :=
      prob_surjective_addHom f hf (fun b => event (b + source))
    _ = IOPContract.prob event :=
      prob_bijective (fun b => b + source) (Equiv.addRight source).bijective event

/-- A dependent one-time pad is a bijection on the *joint* coin space. The
shift may depend arbitrarily on all the first coins, not only on their view. -/
def triangularMask {A C : Type} [AddGroup C] (shift : A → C) :
    A × C ≃ A × C where
  toFun x := (x.1, x.2 + shift x.1)
  invFun x := (x.1, x.2 - shift x.1)
  left_inv x := by simp
  right_inv x := by simp

/-- Preserve an independent full vector alongside a surjective pad map. -/
def jointMap {A B C : Type} [AddGroup A] [AddGroup B] [AddGroup C]
    (f : A →+ B) : (A × C) →+ (B × C) where
  toFun x := (f x.1, x.2)
  map_zero' := by simp
  map_add' x y := by simp

/-- Joint simulation ingredient: sampled padded evaluations and a full masked
vector are jointly uniform. The full-vector shift may depend on the same pad
coins and the hidden witness. Thus the claim is stronger than two separate
marginal-uniformity statements. The source and shift are fixed parameters;
this is not yet the adaptive full-transcript simulator. -/
theorem prob_joint_mask {A B C : Type} [AddGroup A] [AddGroup B] [AddGroup C]
    [Fintype A] [Fintype B] [Fintype C] (f : A →+ B)
    (hf : Function.Surjective f) (source : B) (shift : A → C)
    (event : B × C → Bool) :
    IOPContract.prob (fun coins : A × C =>
      event (f coins.1 + source, coins.2 + shift coins.1)) =
      IOPContract.prob event := by
  have hsurj : Function.Surjective (jointMap (C := C) f) := by
    rintro ⟨b,c⟩
    obtain ⟨a,ha⟩ := hf b
    exact ⟨(a,c), by simp [jointMap, ha]⟩
  let test : A × C → Bool := fun x => event (f x.1 + source, x.2)
  calc
    _ = IOPContract.prob test :=
      prob_bijective (triangularMask shift) (triangularMask shift).bijective test
    _ = IOPContract.prob event := by
      simpa [test, jointMap] using
        prob_masked_surjective (jointMap (C := C) f) hsurj (source,0) event

private theorem prob_product {A B : Type} [Fintype A] [Fintype B]
    (event : A → B → Bool) :
    IOPContract.prob (fun x : A × B => event x.1 x.2) =
      (∑ a : A, IOPContract.prob (event a)) / Fintype.card A := by
  classical
  have hcard : (Finset.univ.filter fun x : A × B => event x.1 x.2).card =
      ∑ a : A, (Finset.univ.filter fun b => event a b).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  unfold IOPContract.prob
  rw [hcard, Nat.cast_sum, Fintype.card_prod, Nat.cast_mul,
    ← Finset.sum_div, div_div, mul_comm (Fintype.card A : ℚ)]

/-- The query/padding map may be selected after seeing the full masked vector.
For every such vector its observation map must be surjective. Conditional
uniformity in each vector fiber then gives the joint uniform view. This models
that adaptive query-selection step, not an entire protocol simulator. -/
theorem prob_adaptive_joint_mask {A B C : Type} [AddGroup A] [AddGroup B] [AddGroup C]
    [Fintype A] [Fintype B] [Fintype C] (f : C → A →+ B)
    (hf : ∀ u, Function.Surjective (f u)) (source : C → B) (shift : A → C)
    (event : B × C → Bool) :
    IOPContract.prob (fun coins : A × C =>
      let u := coins.2 + shift coins.1
      event (f u coins.1 + source u,u)) = IOPContract.prob event := by
  let test : A × C → Bool := fun x => event (f x.2 x.1+source x.2,x.2)
  calc
    _ = IOPContract.prob test :=
      prob_bijective (triangularMask shift) (triangularMask shift).bijective test
    _ = IOPContract.prob (fun x : C × A => event (f x.1 x.2+source x.1,x.1)) := by
      exact (prob_bijective (Equiv.prodComm C A) (Equiv.prodComm C A).bijective test).symm
    _ = (∑ u : C, IOPContract.prob (fun a : A => event (f u a+source u,u))) /
        Fintype.card C := prob_product (fun u : C => fun a : A => event (f u a+source u,u))
    _ = (∑ u : C, IOPContract.prob (fun b : B => event (b,u))) / Fintype.card C := by
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      exact prob_masked_surjective (f u) (hf u) (source u) (fun b => event (b,u))
    _ = IOPContract.prob (fun x : C × B => event (x.2,x.1)) :=
      (prob_product (fun u : C => fun b : B => event (b,u))).symm
    _ = IOPContract.prob event :=
      prob_bijective (Equiv.prodComm C B) (Equiv.prodComm C B).bijective event

variable {F : Type} [Field F]

/-- The existing high-degree polynomial pad map, bundled as an additive map. -/
def highPaddingHom {q r : Nat} (messageLength : Nat) (points : Fin q → F) :
    (Fin r → F) →+ (Fin q → F) where
  toFun := Joint.paddingEvaluation messageLength points
  map_zero' := by ext i; simp [Joint.paddingEvaluation]
  map_add' a b := by
    ext i
    simp only [Joint.paddingEvaluation, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Up to r distinct nonzero queries to an r-coefficient high pad are exactly
uniform as one joint vector, even in the rectangular q<r case. -/
theorem highPadding_uniform [Fintype F] {q r : Nat} (messageLength : Nat)
    (points : Fin q → F) (hqr : q ≤ r) (hinj : Function.Injective points)
    (hnz : ∀ i, points i ≠ 0) (source : Fin q → F) (event : (Fin q → F) → Bool) :
    IOPContract.prob (fun pad : Fin r → F =>
      event (Joint.paddingEvaluation messageLength points pad + source)) =
      IOPContract.prob event := by
  exact prob_masked_surjective (highPaddingHom messageLength points)
    (Joint.Proofs2.padding_surjective q r messageLength points hqr hinj hnz) source event

/-- Two arbitrary hidden source evaluations induce the same complete sampled
vector distribution; the statement includes all Boolean predicates on that vector. -/
theorem highPadding_source_independent [Fintype F] {q r : Nat} (messageLength : Nat)
    (points : Fin q → F) (hqr : q ≤ r) (hinj : Function.Injective points)
    (hnz : ∀ i, points i ≠ 0) (source₁ source₂ : Fin q → F)
    (event : (Fin q → F) → Bool) :
    IOPContract.prob (fun pad : Fin r → F =>
      event (Joint.paddingEvaluation messageLength points pad + source₁)) =
    IOPContract.prob (fun pad : Fin r → F =>
      event (Joint.paddingEvaluation messageLength points pad + source₂)) := by
  rw [highPadding_uniform messageLength points hqr hinj hnz,
    highPadding_uniform messageLength points hqr hinj hnz]

/-- Polynomial-pad specialization of the joint simulator ingredient. In the
whole-vector-mask application, `shift pad` is `lambda • paddedWitness pad`. -/
theorem highPadding_joint_uniform [Fintype F] {q r n : Nat} (messageLength : Nat)
    (points : Fin q → F) (hqr : q ≤ r) (hinj : Function.Injective points)
    (hnz : ∀ i, points i ≠ 0) (source : Fin q → F)
    (shift : (Fin r → F) → (Fin n → F))
    (event : (Fin q → F) × (Fin n → F) → Bool) :
    IOPContract.prob (fun coins : (Fin r → F) × (Fin n → F) =>
      event (Joint.paddingEvaluation messageLength points coins.1 + source,
        coins.2 + shift coins.1)) = IOPContract.prob event := by
  exact prob_joint_mask (highPaddingHom messageLength points)
    (Joint.Proofs2.padding_surjective q r messageLength points hqr hinj hnz)
    source shift event

end Zook.Char2.Model.PadPrivacy
