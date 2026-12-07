import AnswerSplit
import LoopLaw
import ForEach

/-! The answer table of `loop n` (Zook's per-level `foreach`) is the nest of its rows' tables, each
on its offset families; `AnswerSplit` at every loop boundary, by induction like `loopLayout`. With
`LoopLaw.prob_loop_law`, per-row answer laws give the law of the whole loop's table. -/
open IOPContract IOPKnowledge StageProgram

namespace LoopSplit
variable {Sym : ℕ → Type} {len : ℕ → ℕ}
variable (claims : ℕ → Claim) (row : (i : ℕ) → Block (claims i) (claims (i+1)))

/-- row `i`'s answer table, on the families shifted by the loop prefix -/
abbrev RowAns (Sym : ℕ → Type) (len : ℕ → ℕ) (i : ℕ) : Type :=
  QueryAnswers (fun k => Sym ((loop claims row i).length + k)) (fun k => len ((loop claims row i).length + k))
    (row i).length

def splitLoop : ∀ n, QueryAnswers Sym len (loop claims row n).length → LoopLaw.Nest (RowAns claims row Sym len) n
  | 0 => fun _ => ()
  | n+1 => fun a =>
      (splitLoop n (AnswerSplit.split (m := (loop claims row n).length) (n := (row n).length) a).1,
        (AnswerSplit.split (m := (loop claims row n).length) (n := (row n).length) a).2)

def joinLoop : ∀ n, LoopLaw.Nest (RowAns claims row Sym len) n → QueryAnswers Sym len (loop claims row n).length
  | 0 => fun _ j => j.elim0
  | n+1 => fun c => AnswerSplit.join (m := (loop claims row n).length) (n := (row n).length) (joinLoop n c.1, c.2)

theorem joinLoop_splitLoop : ∀ n (a : QueryAnswers Sym len (loop claims row n).length),
    joinLoop claims row n (splitLoop claims row n a) = a
  | 0, a => funext fun j => j.elim0
  | n+1, a => by
      show AnswerSplit.join (m := (loop claims row n).length) (n := (row n).length)
        (joinLoop claims row n (splitLoop claims row n _), _) = a
      rw [joinLoop_splitLoop n]
      exact AnswerSplit.join_split (m := (loop claims row n).length) (n := (row n).length) a

end LoopSplit
#print axioms LoopSplit.joinLoop_splitLoop
