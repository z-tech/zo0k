import SeqSteps2
import E2E

/-! E2E fold completeness through `steps_seq` + `complete_of_steps` (no `complete_seq`). -/
open IOPContract StageProgram ObservedVerifier

namespace E2ESeq2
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

theorem fold_valid (s : (FoldClient.claim F N).State) (r : F) (h : (FoldClient.claim F N).valid s = true) :
    (FoldClient.claim F N).valid (FoldClient.fold F N s.1 r, FoldClient.fold F N s.2 r) = true := by
  have : s.1 = s.2 := of_decide_eq_true h
  exact decide_eq_true (by rw [this])


def Ip : (j : ℕ) → ((P F N).cursor j).input.State → (Fin N → F) → Prop
  | 0, _, _ => True
  | j+1, s, _ => ((P F N).cursor (j+1)).input.valid s = true

def Iq (k : ℕ) (s : ((Q F N).cursor k).input.State) (_ : Fin N → F) : Prop :=
  ((Q F N).cursor k).input.valid s = true

abbrev IP (x w : Fin N → F) (j : ℕ) (s : ((P F N).cursor j).input.State) (m : Fin N → F) : Prop :=
  Ip F N j s m ∧ m = w ∧ w = x ∧ (j = 0 → HEq s x)
abbrev IQ (w : Fin N → F) (k : ℕ) (s : ((Q F N).cursor k).input.State) (m : Fin N → F) : Prop :=
  Iq F N k s m ∧ m = w

theorem glue (x w : Fin N → F) : ∀ s m, AtEnd (E2E.honest F N).prep (P F N) (IP F N x w) s m →
    AtStart ((E2E.honest F N).prep.shift (P F N).length) (Q F N) (IQ F N w) s m :=
  fun s m ⟨s', hs, hv, hm, _⟩ => ⟨s, HEq.rfl, by obtain rfl := eq_of_heq hs; exact (hv : _), hm⟩

theorem complete : (author F N).toIOP.Complete (fun x w => w = x) :=
  complete_of_steps (E2E.honest F N) (Block.seq (P F N) (Q F N)) _ (fun x => x) _ _ (finalLaw F N)
    (fun x w => SeqI (E2E.honest F N).prep (P F N) (Q F N) (IP F N x w) (IQ F N w))
    (fun x w c h => ⟨x, HEq.rfl, Or.inl ⟨Nat.zero_le _, x, HEq.rfl, trivial, rfl, h, fun _ => HEq.rfl⟩⟩)
    (fun x w => steps_seq _ _ _ _ _ _ _
      (fun j hj s m r ⟨_, hm, hw, h0⟩ => by
        match j, hj, s, h0 with
        | 0, _, s, h0 =>
          obtain rfl := eq_of_heq (h0 rfl); subst hm hw; exact ⟨decide_eq_true rfl, rfl, rfl, nofun⟩)
      (fun k hk s m r ⟨hv, hm⟩ => by
        rw [Block.length_repeat] at hk
        match k, hk, s, hv with
        | 0, _, s, hv => exact ⟨fold_valid F N s r hv, hm⟩
        | 1, _, s, hv => exact ⟨fold_valid F N s r hv, hm⟩)
      (glue F N x w))
    (fun x w s m he => by
      obtain ⟨s', hs, hv, _⟩ := atEnd_seq _ _ _ _ _ (glue F N x w) s m he
      obtain rfl := eq_of_heq hs; exact hv)
end E2ESeq2
#print axioms E2ESeq2.complete
