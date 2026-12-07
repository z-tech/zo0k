import IOPKnowledge.JointLaw
import ProductLaw2

/-! Adapter (a) of W51/W56: the answer table of a `seq p q` block (`k = m + n` rounds) is a pair of
answer tables, the right one on the shifted families. Offset-left indexing makes the right half's
types line up by `rfl`. With `prob_pair_law`, independent per-phase answer laws give the law of the
whole table for every test. -/
open IOPContract IOPKnowledge

namespace AnswerSplit
variable {Sym : ℕ → Type} {len : ℕ → ℕ} {m n : ℕ}

/-- split an answer table at round `m` -/
def split (a : QueryAnswers Sym len (m + n)) :
    QueryAnswers Sym len m × QueryAnswers (fun i => Sym (m + i)) (fun i => len (m + i)) n :=
  (fun i => a (Fin.castAdd n i), fun i => a (Fin.natAdd m i))

/-- join two answer tables -/
def join (a : QueryAnswers Sym len m × QueryAnswers (fun i => Sym (m + i)) (fun i => len (m + i)) n) :
    QueryAnswers Sym len (m + n) :=
  Fin.addCases (motive := fun j => Fin (len (j.val + 1)) → Option (Sym (j.val + 1))) a.1 a.2

theorem join_split (a : QueryAnswers Sym len (m + n)) : join (split a) = a := by
  funext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [join, split, Fin.addCases_left]
  · simp only [join, split, Fin.addCases_right]

/-- **Per-phase answer laws compose to the law of the whole table.** -/
theorem prob_table_law {C₁ C₂ Y₁ Y₂ : Type} [Fintype C₁] [Fintype C₂] [Fintype Y₁] [Fintype Y₂]
    (f₁ : C₁ → QueryAnswers Sym len m) (s₁ : Y₁ → QueryAnswers Sym len m)
    (f₂ : C₂ → QueryAnswers (fun i => Sym (m + i)) (fun i => len (m + i)) n)
    (s₂ : Y₂ → QueryAnswers (fun i => Sym (m + i)) (fun i => len (m + i)) n)
    (h₁ : ∀ ev : QueryAnswers Sym len m → Bool, prob (fun c => ev (f₁ c)) = prob (fun y => ev (s₁ y)))
    (h₂ : ∀ ev : QueryAnswers (fun i => Sym (m + i)) (fun i => len (m + i)) n → Bool,
      prob (fun c => ev (f₂ c)) = prob (fun y => ev (s₂ y)))
    (ev : QueryAnswers Sym len (m + n) → Bool) :
    prob (fun c : C₁ × C₂ => ev (join (f₁ c.1, f₂ c.2))) =
      prob (fun y : Y₁ × Y₂ => ev (join (s₁ y.1, s₂ y.2))) :=
  ProductLaw2.prob_pair_law f₁ s₁ f₂ s₂ h₁ h₂ (fun a => ev (join a))

end AnswerSplit
#print axioms AnswerSplit.join_split
#print axioms AnswerSplit.prob_table_law
