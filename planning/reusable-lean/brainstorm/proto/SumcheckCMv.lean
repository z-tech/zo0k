import SumcheckMv
import CompPoly.Multivariate.MvPolyEquiv.Eval

/-! The sumcheck IOP for CompPoly's computable `CMvPolynomial` (z-lean SumcheckProtocol's
representation), through CompPoly's `fromCMvPolynomial` with `eval_equiv` and `degreeOf_equiv`. -/
open CPoly

namespace SCCMv
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}
  (P : CMvPolynomial (m+1) F) (hd : ∀ i, P.degreeOf i ≤ d)

def oracle : SC.Oracle F m d :=
  SCMv.oracle (fromCMvPolynomial P) (fun i => by
    rw [← congrFun (degreeOf_equiv (S := F) (p := P)) i]; exact hd i)

/-- the claimed sum is the hypercube sum of the computable polynomial's evaluation -/
theorem total_eq : (oracle P hd).total = ∑ b : Fin (m+1) → Bool, P.eval (fun i => SCMv.bit (b i)) := by
  rw [oracle, SCMv.total_eq]; simp only [eval_equiv]

def knowledge := SC.knowledge (oracle P hd)

theorem complete_hypercube : (SC.author (oracle P hd)).toIOP.Complete
    (fun v _ => v = ∑ b : Fin (m+1) → Bool, P.eval (fun i => SCMv.bit (b i))) := by
  rw [← total_eq P hd]; exact SC.complete _

end
end SCCMv
#print axioms SCCMv.complete_hypercube
#print axioms SCCMv.knowledge
