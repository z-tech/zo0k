import IOPKnowledge.Stages

/-! Library-side prototype: a claim with a reject sink, so verifier checks need no encoding trick. -/
open IOPContract
namespace StageProgram

/-- `none` is the verifier's reject state; it is never valid. -/
def Claim.withReject (B : Claim) : Claim where
  State := Option B.State
  valid s := s.elim false B.valid

/-- a checked transition: on a failed check the run moves to the reject sink -/
def checked {S M R T : Type} (ok : S → M → Bool) (next : S → M → R → T) (s : S) (m : M) (r : R) :
    Option T := if ok s m then some (next s m r) else none

theorem prob_checked_le {R S M : Type} [Fintype R] (B : Claim)
    (ok : S → M → Bool) (next : S → M → R → B.State) (s : S) (m : M) {ε : ℚ} (hε : 0 ≤ ε)
    (h : ok s m = true → prob (fun r => B.valid (next s m r)) ≤ ε) :
    prob (fun r => B.withReject.valid (checked ok next s m r)) ≤ ε := by
  by_cases hok : ok s m = true
  · simpa [Claim.withReject, checked, hok] using h hok
  · exact IOPKnowledge.Conditioning.prob_le_of_false (fun r => by simp [Claim.withReject, checked, hok]) hε

end StageProgram
