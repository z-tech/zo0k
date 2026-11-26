import Zook.Char2.PackingTargets
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Proofs of the degree-128 trace/Horner packing targets (TASKS.txt task 08).
Characteristic-two Frobenius identities; no concrete field/basis conformance. -/
namespace Zook.Char2.Packing.Proofs
open scoped BigOperators
variable {F : Type} [Field F] [CharP F 2]

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Characteristic-two squaring is additive. -/
private theorem sq_add (a b : F) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := add_pow_char (p := 2) a b

/-- Frobenius powers are additive. -/
private theorem frob_add (a b : F) (n : Nat) : (a + b) ^ 2 ^ n = a ^ 2 ^ n + b ^ 2 ^ n :=
  add_pow_char_pow (p := 2) (n := n) a b

/-- The square of a finite sum is the sum of squares in characteristic two. -/
private theorem sum_sq {ι : Type} (s : Finset ι) (g : ι → F) :
    (∑ i ∈ s, g i) ^ 2 = ∑ i ∈ s, (g i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sq_add, ih]

/-- Horner's reverse-squaring fold expands to a Frobenius-weighted sum. -/
private theorem horner_ofFn {n : Nat} (v : Fin n → F) :
    horner (List.ofFn v) = ∑ i : Fin n, (v i) ^ 2 ^ i.val := by
  induction n with
  | zero => simp [horner]
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    show v 0 + (horner (List.ofFn fun i : Fin n => v i.succ)) ^ 2 = _
    rw [ih, sum_sq]
    simp only [Fin.val_succ, Fin.val_zero, pow_zero, pow_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul, ← pow_succ]

/-- K05 -/
theorem horner_expansion : Targets.horner_expansion (F := F) := by
  intro values
  simp only [frobenius]
  exact horner_ofFn values

/-- K01 -/
theorem trace_add : Targets.trace_add (F := F) := by
  intro x y
  simp only [trace128]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => frob_add x y i.val)

/-- K07 -/
theorem masked_correction : Targets.masked_correction (F := F) := by
  intro values sigma
  rw [horner_ofFn, horner_ofFn, horner_ofFn, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => frob_add (values i) (sigma i) i.val)

private theorem trace_zero : trace128 (0 : F) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact zero_pow (by positivity)

/-- `trace128` is additive over a finite sum. -/
private theorem trace_sum {ι : Type} (s : Finset ι) (f : ι → F) :
    trace128 (∑ i ∈ s, f i) = ∑ i ∈ s, trace128 (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, trace_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, trace_add, ih, Finset.sum_insert ha]

/-- K02 -/
theorem coordinate_roundtrip : Targets.coordinate_roundtrip (F := F) := by
  intro data hdual bits i
  simp only [coordinate, pack, Finset.sum_mul, trace_sum]
  have key : ∀ j, trace128 (bit (F := F) (bits j) * data.basis j * data.dual i)
      = bit (bits j) * (if j = i then 1 else 0) := by
    intro j
    cases bits j
    · show trace128 ((0 : F) * data.basis j * data.dual i) = (0 : F) * (if j = i then 1 else 0)
      rw [zero_mul, zero_mul, trace_zero, zero_mul]
    · show trace128 ((1 : F) * data.basis j * data.dual i) = (1 : F) * (if j = i then 1 else 0)
      rw [one_mul, one_mul, hdual j i]
  rw [Finset.sum_congr rfl (fun j _ => key j)]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq' Finset.univ i (fun j => bit (bits j))]
  simp

private theorem horner_cons (x : F) (L : List F) : horner (x :: L) = x + (horner L) ^ 2 := rfl

/-- K06 -/
theorem horner_constraints : Targets.horner_constraints (F := F) := by
  intro sigma cells hc
  obtain ⟨hlast, hstep⟩ := hc
  have hlen : (List.ofFn sigma).length = 128 := by rw [List.length_ofFn]
  -- `cells i` is the Horner fold of the suffix of `ofFn sigma` starting at `i`.
  have key : ∀ d (i : Fin 128), 128 - i.val = d + 1 →
      cells i = horner ((List.ofFn sigma).drop i.val) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hv : i.val = 127 := by omega
      have hlt : i.val < (List.ofFn sigma).length := by rw [hlen]; omega
      rw [List.drop_eq_getElem_cons hlt, horner_cons, List.getElem_ofFn,
        List.drop_eq_nil_of_le (show (List.ofFn sigma).length ≤ i.val + 1 by rw [hlen]; omega),
        Fin.eta, show i = (⟨127, by decide⟩ : Fin 128) from Fin.ext hv, hlast]
      simp [horner]
    | succ d ih =>
      intro i hi
      have hvlt : i.val + 1 < 128 := by omega
      have hlt : i.val < (List.ofFn sigma).length := by rw [hlen]; omega
      have hstep' := hstep ⟨i.val, by omega⟩
      rw [show ((⟨i.val, by omega⟩ : Fin 127).castSucc) = i from Fin.ext rfl,
        show ((⟨i.val, by omega⟩ : Fin 127).succ) = (⟨i.val + 1, hvlt⟩ : Fin 128) from Fin.ext rfl]
        at hstep'
      rw [hstep', ih ⟨i.val + 1, hvlt⟩ (show 128 - (i.val + 1) = d + 1 by omega),
        List.drop_eq_getElem_cons hlt, horner_cons, List.getElem_ofFn, Fin.eta]
  have h0 := key 127 ⟨0, by decide⟩ (by decide)
  rw [h0, List.drop_zero]

/-- K03 -/
theorem trace_boolean : Targets.trace_boolean (F := F) := by
  intro hperiod x
  have hp : x ^ 2 ^ 128 = x := by have h := hperiod x; simpa [frobenius] using h
  -- Shifting the Frobenius exponent by one fixes the trace, using the period.
  have shift : (∑ k ∈ Finset.range 128, x ^ 2 ^ (k + 1)) = ∑ k ∈ Finset.range 128, x ^ 2 ^ k := by
    have h1 := Finset.sum_range_succ' (fun k => x ^ 2 ^ k) 128
    have h2 := Finset.sum_range_succ (fun k => x ^ 2 ^ k) 128
    rw [h2, hp] at h1
    simp only [pow_zero, pow_one] at h1
    exact (add_right_cancel h1).symm
  have hsq : (trace128 x) ^ 2 = trace128 x := by
    simp only [trace128]
    rw [sum_sq, Fin.sum_univ_eq_sum_range (fun k => (x ^ 2 ^ k) ^ 2) 128,
      Fin.sum_univ_eq_sum_range (fun k => x ^ 2 ^ k) 128]
    rw [Finset.sum_congr rfl (fun k _ => by rw [← pow_mul, ← pow_succ] :
      ∀ k ∈ Finset.range 128, (x ^ 2 ^ k) ^ 2 = x ^ 2 ^ (k + 1))]
    exact shift
  have hfac : trace128 x * (trace128 x - 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

end Zook.Char2.Packing.Proofs
