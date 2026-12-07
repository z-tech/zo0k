import SeqComplete
import E2E

/-! Client test of `complete_seq`: the fixed-n fold IOP (E2E) as `seq (atom row0) (repeat round 2)`,
one layout and one invariant per phase, no cursor casts in the invariants. -/
open IOPContract IOPKnowledge StageProgram ObservedVerifier

namespace E2ESeq
variable (F : Type) [Field F] [Fintype F] [DecidableEq F] (N : ℕ)

abbrev P := Block.atom (E2E.row0 F N)
abbrev Q := (Block.atom (FoldClient.round F N)).repeatBlock 2

theorem past {D E : Claim} (b : Block D E) {j : ℕ} (h : b.length ≤ j) (T : Cursor E → Type)
    (hT : T ⟨E, .done E⟩ = Unit) : T (b.cursor j) = Unit := by rw [Block.cursor_ge_length b h]; exact hT

def wp : (P F N).Layout (ProofString (fun _ => F) (E2E.len N)) (E2E.Rnd F) where
  message
    | 0 => fun m => m
    | j+1 => fun _ => cast (past (P F N) (by simp [Block.length]) (fun c => c.head.Msg) rfl).symm ()
  challenge
    | 0 => fun r => r
    | j+1 => fun _ => cast (past (P F N) (by simp [Block.length]) (fun c => c.head.Rand) rfl).symm ()
  uniform j hj := by
    match j, hj with
    | 0, _ => exact ⟨Equiv.refl _, fun _ => rfl⟩

def wq : (Q F N).Layout (fun k => ProofString (fun _ => F) (E2E.len N) ((P F N).length + k))
    (fun k => E2E.Rnd F ((P F N).length + k)) where
  message
    | 0 => fun _ => ()
    | 1 => fun _ => ()
    | j+2 => fun _ => cast (past (Q F N) (by rw [Block.length_repeat]; omega) (fun c => c.head.Msg) rfl).symm ()
  challenge
    | 0 => fun r => r
    | 1 => fun r => r
    | j+2 => fun _ => cast (past (Q F N) (by rw [Block.length_repeat]; omega) (fun c => c.head.Rand) rfl).symm ()
  uniform j hj := by
    rw [Block.length_repeat] at hj
    match j, hj with
    | 0, _ => exact ⟨Equiv.refl _, fun _ => rfl⟩
    | 1, _ => exact ⟨Equiv.refl _, fun _ => rfl⟩

noncomputable abbrev author :=
  (E2E.honest F N).author (fun x => x) (Block.Layout.seq (P F N) (Q F N) (wp F N) (wq F N)) (E2E.finalRead F N)

theorem finalLaw : (author F N).FinalLaw := by intro x pf ρ; rfl

def Ip (x w : Fin N → F) : (j : ℕ) → ((P F N).cursor j).input.State → (Fin N → F) → Prop
  | 0, s, m => (s : Fin N → F) = x ∧ m = w ∧ w = x
  | j+1, s, m => ((P F N).cursor (j+1)).input.valid s = true ∧ m = w

def Iq (x w : Fin N → F) (k : ℕ) (s : ((Q F N).cursor k).input.State) (m : Fin N → F) : Prop :=
  ((Q F N).cursor k).input.valid s = true ∧ m = w

theorem fold_valid (s : (FoldClient.claim F N).State) (r : F) (h : (FoldClient.claim F N).valid s = true) :
    (FoldClient.claim F N).valid (FoldClient.fold F N s.1 r, FoldClient.fold F N s.2 r) = true := by
  have : s.1 = s.2 := of_decide_eq_true h
  exact decide_eq_true (by rw [this])

theorem complete : (author F N).toIOP.Complete (fun x w => w = x) :=
  complete_seq (P F N) (Q F N) (E2E.honest F N) (wp F N) (wq F N) (fun x => x) (E2E.finalRead F N)
    (Ip F N) (Iq F N) _ (finalLaw F N)
    (fun x w c h => ⟨rfl, rfl, h⟩)
    (fun x w j hj s m r hi => by
      match j, hj, s, hi with
      | 0, _, s, ⟨hs, hm, hw⟩ => subst hs hm hw; exact ⟨decide_eq_true rfl, rfl⟩)
    (fun x w s s' m hs ⟨hv, hm⟩ => by cases hs; exact ⟨hv, hm⟩)
    (fun x w k hk s m r ⟨hv, hm⟩ => by
      rw [Block.length_repeat] at hk
      match k, hk, s, hv with
      | 0, _, s, hv => exact ⟨fold_valid F N s r hv, hm⟩
      | 1, _, s, hv => exact ⟨fold_valid F N s r hv, hm⟩)
    (fun x w s m hi => hi.1)

end E2ESeq
#print axioms E2ESeq.complete
#print axioms StageProgram.complete_seq
