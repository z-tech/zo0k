import IOPKnowledge.JointLaw

namespace BoundaryLaw
open IOPContract IOPKnowledge.JointLaw

/-- Real and simulated experiments induce the same finite output distribution. -/
def SameLaw {R S T : Type} [Fintype R] [Fintype S] (r : R → T) (s : S → T) : Prop :=
  ∀ test : T → Bool, prob (fun c => test (r c)) = prob (fun c => test (s c))

/-- The summary can retain the public history and any hidden state needed across the cut.
Both continuations must have the common transition law at every realized private prefix.
The transition may choose reads or a branch from the summary. The output can include a
new hidden summary for the next cut. Only the terminal projection needs to be public. -/
theorem compose {R S A D K B V : Type}
    [Fintype R] [Fintype S] [Fintype A] [Fintype D] [Fintype K]
    (r : R → B) (s : S → B) (before : SameLaw r s)
    (nextR : R → A → V) (nextS : S → D → V) (transition : B → K → V)
    (real : ∀ c, SameLaw (nextR c) (transition (r c)))
    (sim : ∀ c, SameLaw (nextS c) (transition (s c))) :
    SameLaw (fun ac : A × R => (r ac.2, nextR ac.2 ac.1))
      (fun sd : S × D => (s sd.1, nextS sd.1 sd.2)) := by
  intro test
  calc
    _ = prob (fun rk : R × K => test (r rk.1, transition (r rk.1) rk.2)) :=
      prob_joint_of_fiber nextR (fun c => transition (r c)) real
        (fun c v => test (r c, v))
    _ = prob (fun ks : K × S => test (s ks.2, transition (s ks.2) ks.1)) :=
      prob_joint_of_fiber (fun _ c => r c) (fun _ c => s c) (fun _ => before)
        (fun k b => test (b, transition b k))
    _ = _ :=
      prob_joint_of_fiber (fun c => transition (s c)) nextS
        (fun c e => (sim c e).symm) (fun c v => test (s c, v))

theorem project {R S B V : Type} [Fintype R] [Fintype S] {r : R → B} {s : S → B}
    (h : SameLaw r s) (publicView : B → V) : SameLaw (publicView ∘ r) (publicView ∘ s) :=
  prob_map_eq r s h publicView

/-- A single pad hides either witness in one output. Reusing it a second time
reveals the witness through the relation between the two public coordinates. -/
theorem sharedPad :
    SameLaw (fun k : Bool => k) (fun k => k) ∧
    SameLaw (fun k : Bool => k) (fun k => !k) ∧
    ¬ SameLaw (fun k : Bool => (k, k)) (fun k => (k, !k)) := by
  refine ⟨fun _ => rfl, fun e => ?_, ?_⟩
  · have hinv : Function.Involutive Bool.not := fun b => by cases b <;> rfl
    exact (IOPKnowledge.ProbBridge.prob_bijective Bool.not hinv.bijective e).symm
  · intro h
    have he := h (fun v => v.1 == v.2)
    have hne : prob (fun k : Bool => k == k) ≠ prob (fun k : Bool => k == !k) := by
      have hfalse (k : Bool) : (k == !k) = false := by cases k <;> rfl
      norm_num [prob, hfalse, Fintype.card_bool]
    exact hne he

#print axioms compose
#print axioms sharedPad
end BoundaryLaw
