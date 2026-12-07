import AnswerSplit
import ObservedVerifier

/-! Generic half of MaskedSeq's factorization: a compiled read expression's answer at round `j` is a
function of proof string `j` alone, so each half of `AnswerSplit.split` depends only on its own
phase's proof strings. A client then only shows that phase k's honest strings depend on its coins. -/
open IOPContract IOPKnowledge ObservedVerifier

namespace AnswerLocal
variable {F : Type} [Zero F] {len : ℕ → ℕ} {m n : ℕ}

theorem answers_round (e : Expr (Cells len (m + n)) F Bool) (pf : WordSeq F len (m + n)) (j pos) :
    ((compile e).run pf).2 j pos = if pos ∈ byRound e j then some (pf j pos) else none :=
  IOPKnowledge.Query.run_readThenDecide_snd _ _ _ j pos

theorem split_fst_local (e : Expr (Cells len (m + n)) F Bool) (pf pf' : WordSeq F len (m + n))
    (h : ∀ i : Fin m, pf (Fin.castAdd n i) = pf' (Fin.castAdd n i)) :
    (AnswerSplit.split (m := m) (n := n) ((compile e).run pf).2).1 =
      (AnswerSplit.split (m := m) (n := n) ((compile e).run pf').2).1 := by
  funext i pos; simp only [AnswerSplit.split, answers_round, h i]

theorem split_snd_local (e : Expr (Cells len (m + n)) F Bool) (pf pf' : WordSeq F len (m + n))
    (h : ∀ i : Fin n, pf (Fin.natAdd m i) = pf' (Fin.natAdd m i)) :
    (AnswerSplit.split (m := m) (n := n) ((compile e).run pf).2).2 =
      (AnswerSplit.split (m := m) (n := n) ((compile e).run pf').2).2 := by
  funext i pos; simp only [AnswerSplit.split, answers_round, h i]

end AnswerLocal
#print axioms AnswerLocal.split_fst_local
#print axioms AnswerLocal.split_snd_local
