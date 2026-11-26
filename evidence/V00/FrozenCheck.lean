import Bizook.Capstone.Work.V00

/-! V00 frozen-type check: the delivered theorems against the EXACT frozen targets
`G06R2.V00.{lread, card, mono, Target}` (Bizook/Capstone/TargetsRev2.lean). -/

example : G06R2.V00.Target := Bizook.Capstone.V00.target
example : G06R2.V00.lread := Bizook.Capstone.V00.lread
example : G06R2.V00.card := Bizook.Capstone.V00.card
example : G06R2.V00.mono := Bizook.Capstone.V00.mono

-- `readSet` is literally the frozen `card` / `QueryComplexity` Finset
example {Sym : ℕ → Type} {len : ℕ → ℕ} {k : ℕ} (pf : IOPContract.Seq (IOPContract.ProofString Sym len) k)
    (Q : IOPContract.Query Sym len k) (j : Fin k) :
    Bizook.Capstone.V00.readSet pf Q j = Finset.univ.filter fun pos => ((Q.run pf).2 j pos).isSome :=
  rfl

-- non-vacuity: a query reading position 0 of string 0 twice (repeat counts once), then rejecting
section Nonvacuous
open IOPContract
def twice : Query (fun _ => Bool) (fun _ => 2) 1 :=
  .read 0 0 fun _ => .read 0 0 fun _ => .done false
def R0 : (j : Fin 1) → Finset (Fin 2) := fun _ => {0}
example : G06R2.ReadsWithin R0 twice := ⟨by simp [R0], fun _ => ⟨by simp [R0], fun _ => trivial⟩⟩
example (pf : Seq (ProofString (fun _ => Bool) (fun _ => 2)) 1) :
    (Bizook.Capstone.V00.readSet pf twice 0).card = 1 ∧ Bizook.Capstone.V00.numReads pf twice = 2 := by
  constructor
  · rw [twice, Bizook.Capstone.V00.readSet_read_self, Bizook.Capstone.V00.readSet_read_self,
      Bizook.Capstone.V00.readSet_done]; rfl
  · rfl
end Nonvacuous
