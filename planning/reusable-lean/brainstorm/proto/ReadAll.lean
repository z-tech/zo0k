import SeqSteps

/-! Library candidate: the read-all final read. Gathering every cell and running the compiled chain
on the answers satisfies `FinalLaw` for any block by `rfl` (query cost: the whole proof). -/
open IOPContract StageProgram ObservedVerifier

namespace StageProgram
variable {A B : Claim} {Stmt Wit Coins F : Type} [Zero F] {len : ℕ → ℕ} {Rnd : ℕ → Type}

/-- read every cell, then decide by the compiled chain -/
noncomputable def readAll (p : Block A B) (start : Stmt → A.State) (wire : p.Layout (ProofString (fun _ => F) len) Rnd)
    (x : Stmt) (ρ : Seq Rnd p.length) : Expr (Cells len p.length) F Bool :=
  (Expr.gather fun q : Cells len p.length => Expr.read q).map
    fun ans => CausalRounds.chain (p.compile start wire) p.length x (fun j i => ans ⟨j, i⟩) ρ

theorem readAll_finalLaw (hp : Block.LocalProver Stmt Wit Coins F len Rnd) (p : Block A B)
    (start : Stmt → A.State) (wire : p.Layout (ProofString (fun _ => F) len) Rnd) :
    (hp.author start wire (readAll p start wire)).FinalLaw := fun _ _ _ => rfl
end StageProgram
