import SumcheckProtocol.Properties.Lemmas.SoundnessLemmas

/-!
# Sumcheck round agreement through z-lean

Representation adapter from Mathlib univariate polynomials to z-lean's sumcheck
messages. The cardinality bound uses z-lean's `agreement_set_card_le`, the same
lemma used in its per-round soundness proof. No protocol, mask or characteristic
assumptions are required. This is component reuse, not a full protocol equivalence.
-/
namespace Upstreaming.SumcheckAgreement
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def message (p : F[X]) : CPoly.CMvPolynomial 1 F :=
  CPoly.toCMvPolynomial ((MvPolynomial.uniqueAlgEquiv F (Fin 1)).symm p)

omit [Fintype F] in
@[simp] theorem nextClaim_message (p : F[X]) (a : F) :
    nextClaim a (message p) = p.eval a := by
  simp only [nextClaim, message, CPoly.eval_equiv,
    CPoly.fromCMvPolynomial_toCMvPolynomial]
  exact MvPolynomial.eval₂_const_uniqueAlgEquiv_symm

/-- A function-level event can use the existing sumcheck agreement bound without
constructing a whole prover or requiring acceptance of the remaining transcript. -/
theorem card_agree_le (p q : F[X]) (d : ℕ) (hne : p ≠ q)
    (hd : (p - q).natDegree ≤ d) (event : F → Prop) [DecidablePred event]
    (hagree : ∀ a, event a → p.eval a = q.eval a) :
    (univ.filter event).card ≤ d := by
  have hmsg : message p ≠ message q := by
    intro h
    have he := congrArg CPoly.fromCMvPolynomial h
    simp only [message, CPoly.fromCMvPolynomial_toCMvPolynomial] at he
    exact hne (AlgEquiv.injective _ he)
  have hdeg : MvPolynomial.degreeOf (0 : Fin 1)
      (differencePoly (message p) (message q)) ≤ d := by
    simp only [differencePoly, message, CPoly.fromCMvPolynomial_toCMvPolynomial,
      ← map_sub]
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro m hm
    have hc := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_uniqueAlgEquiv_symm] at hc
    exact (Polynomial.le_natDegree_of_ne_zero hc).trans hd
  refine le_trans (Finset.card_le_card ?_) (agreement_set_card_le _ _ d hmsg hdeg)
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _, by
    simpa only [nextClaim_message] using hagree a (mem_filter.mp ha).2⟩

end Upstreaming.SumcheckAgreement
