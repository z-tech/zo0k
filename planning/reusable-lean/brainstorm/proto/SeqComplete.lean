import SeqCursor

/-! Library candidate: **compositional completeness for `seq p q`**.
The right phase is indexed as `p.length + k`, so `p.length + (k+1)` reduces to `(p.length + k) + 1`
and no index casts reach the client. The client supplies a layout and an invariant per phase,
stated over each phase's own cursors, and one glue fact at the boundary. -/
open IOPContract StageProgram ObservedVerifier

namespace StageProgram
variable {A B C : Claim}

-- ### generic transports along cursor equalities
theorem Cursor.advance_heq {D : Claim} {cur cur' : Cursor D} (h : cur = cur')
    (s : cur.input.State) (s' : cur'.input.State) (hs : HEq s s')
    (m : cur.head.Msg) (m' : cur'.head.Msg) (hm : HEq m m')
    (r : cur.head.Rand) (r' : cur'.head.Rand) (hr : HEq r r') :
    HEq (cur.head.advance s m r) (cur'.head.advance s' m' r') := by
  subst h; cases hs; cases hm; cases hr; rfl

theorem Cursor.advance_appendTail_heq {c : Cursor B} {t : Schedule B C} {I D : Claim} {a : Reduction I D}
    {u : Schedule D B} (hc : c = ⟨I, .more a u⟩) {cur : Cursor C} (hcur : cur = c.appendTail t)
    (s : cur.input.State) (s' : c.input.State) (hs : HEq s s')
    (m : cur.head.Msg) (m' : c.head.Msg) (hm : HEq m m')
    (r : cur.head.Rand) (r' : c.head.Rand) (hr : HEq r r') :
    HEq (cur.head.advance s m r) (c.head.advance s' m' r') := by
  subst hcur; subst hc; cases hs; cases hm; cases hr; rfl

theorem Cursor.valid_heq {D : Claim} {cur cur' : Cursor D} (h : cur = cur')
    (s : cur.input.State) (s' : cur'.input.State) (hs : HEq s s') :
    cur.input.valid s = cur'.input.valid s' := by
  subst h; cases hs; rfl

-- ### cursors of a sequence, in the offset-left form
variable (p : Block A B) (q : Block B C)

theorem Block.cursor_seq_right' (k : ℕ) : (Block.seq p q).cursor (p.length + k) = q.cursor k := by
  rw [Nat.add_comm]; exact Block.cursor_seq_right p q k

theorem Block.cursor_more {j : ℕ} (h : j < p.length) :
    ∃ (I D : Claim) (a : Reduction I D) (u : Schedule D B), p.cursor j = ⟨I, .more a u⟩ := by
  have hl := Cursor.tail_length_drop p.schedule j
  rw [Block.schedule_length] at hl
  unfold Block.cursor
  generalize (Cursor.mk A p.schedule).drop j = c at hl ⊢
  rcases c with ⟨I, _ | ⟨a, u⟩⟩
  · simp [Schedule.length] at hl; omega
  · exact ⟨I, _, a, u, rfl⟩

theorem Block.head_seq_left {j : ℕ} (h : j < p.length) :
    ((Block.seq p q).cursor j).head.Msg = (p.cursor j).head.Msg ∧
    ((Block.seq p q).cursor j).head.Rand = (p.cursor j).head.Rand := by
  rw [Block.cursor_seq_left p q h.le]
  obtain ⟨I, D, a, u, hc⟩ := Block.cursor_more p h
  rw [hc]; exact ⟨rfl, rfl⟩

theorem Block.head_seq_ge {j : ℕ} (h : p.length ≤ j) :
    ((Block.seq p q).cursor j).head.Msg = (q.cursor (j - p.length)).head.Msg ∧
    ((Block.seq p q).cursor j).head.Rand = (q.cursor (j - p.length)).head.Rand := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, Block.cursor_seq_right']; exact ⟨rfl, rfl⟩

-- ### the sequential layout
variable {Msg Rand : ℕ → Type} (wp : p.Layout Msg Rand)
  (wq : q.Layout (fun k => Msg (p.length + k)) (fun k => Rand (p.length + k)))

def Block.Layout.seq : (Block.seq p q).Layout Msg Rand where
  message j x := if h : j < p.length then cast (Block.head_seq_left p q h).1.symm (wp.message j x)
    else cast (Block.head_seq_ge p q (by omega)).1.symm
      (wq.message (j - p.length) (cast (congrArg Msg (by omega)) x))
  challenge j x := if h : j < p.length then cast (Block.head_seq_left p q h).2.symm (wp.challenge j x)
    else cast (Block.head_seq_ge p q (by omega)).2.symm
      (wq.challenge (j - p.length) (cast (congrArg Rand (by omega)) x))
  uniform j hj := by
    by_cases h : j < p.length
    · obtain ⟨e, he⟩ := wp.uniform j h
      exact ⟨e.trans (Equiv.cast (Block.head_seq_left p q h).2.symm), fun r => by simp [h, he]⟩
    · have hj' : j - p.length < q.length := by simp only [Block.length] at hj; omega
      obtain ⟨e, he⟩ := wq.uniform (j - p.length) hj'
      exact ⟨(Equiv.cast (congrArg Rand (by omega))).trans
        (e.trans (Equiv.cast (Block.head_seq_ge p q (by omega)).2.symm)), fun r => by simp [h, he]⟩

theorem Block.Layout.seq_left {j : ℕ} (h : j < p.length) (x : Msg (j+1)) (y : Rand (j+1)) :
    HEq ((Block.Layout.seq p q wp wq).message j x) (wp.message j x) ∧
    HEq ((Block.Layout.seq p q wp wq).challenge j y) (wp.challenge j y) := by
  simp only [Block.Layout.seq, dif_pos h]; exact ⟨cast_heq _ _, cast_heq _ _⟩

theorem Block.Layout.seq_right (k : ℕ) (x : Msg (p.length + k + 1)) (y : Rand (p.length + k + 1)) :
    HEq ((Block.Layout.seq p q wp wq).message (p.length + k) x) (wq.message k x) ∧
    HEq ((Block.Layout.seq p q wp wq).challenge (p.length + k) y) (wq.challenge k y) := by
  simp only [Block.Layout.seq, dif_neg (show ¬ p.length + k < p.length by omega)]
  have key : ∀ k' (_ : k' = k) (x' : Msg (p.length + (k'+1))) (y' : Rand (p.length + (k'+1))),
      HEq x' x → HEq y' y → HEq (wq.message k' x') (wq.message k x) ∧ HEq (wq.challenge k' y') (wq.challenge k y) := by
    intro k' hk; subst hk; intro x' y' hx hy; cases hx; cases hy; exact ⟨HEq.rfl, HEq.rfl⟩
  obtain ⟨h1, h2⟩ := key (p.length + k - p.length) (by omega) _ _ (cast_heq _ _) (cast_heq _ _)
  exact ⟨(cast_heq _ _).trans h1, (cast_heq _ _).trans h2⟩

-- ### compositional completeness
section Complete
variable {Stmt Wit Coins F : Type} [Zero F] {len : ℕ → ℕ} {Rnd : ℕ → Type}
  [Fintype Coins] [Nonempty Coins] [∀ j, Fintype (Rnd j)] [∀ j, Nonempty (Rnd j)]
  (hp : Block.LocalProver Stmt Wit Coins F len Rnd)
  (wp' : p.Layout (ProofString (fun _ => F) len) Rnd)
  (wq' : q.Layout (fun k => ProofString (fun _ => F) len (p.length + k)) (fun k => Rnd (p.length + k)))
  (start : Stmt → A.State)
  (fin : Stmt → Seq Rnd (Block.seq p q).length → Expr (Cells len (Block.seq p q).length) F Bool)
  (Ip : Stmt → Wit → (j : ℕ) → (p.cursor j).input.State → hp.Memory j → Prop)
  (Iq : Stmt → Wit → (k : ℕ) → (q.cursor k).input.State → hp.Memory (p.length + k) → Prop)

/-- the right-phase form of the combined invariant -/
def SeqRight (x : Stmt) (w : Wit) (j : ℕ) (s : ((Block.seq p q).cursor j).input.State) (m : hp.Memory j) : Prop :=
  ∃ k, ∃ _ : j = p.length + k, ∃ s' : (q.cursor k).input.State, HEq s s' ∧
    ∃ m' : hp.Memory (p.length + k), HEq m m' ∧ Iq x w k s' m'

/-- the combined invariant on the sequence's cursors -/
def SeqInv (x : Stmt) (w : Wit) (j : ℕ) (s : ((Block.seq p q).cursor j).input.State) (m : hp.Memory j) : Prop :=
  (j ≤ p.length ∧ ∃ s' : (p.cursor j).input.State, HEq s s' ∧ Ip x w j s' m) ∨ SeqRight p q hp Iq x w j s m

theorem toRight
    (glue : ∀ x w (s : (p.cursor p.length).input.State) (s' : (q.cursor 0).input.State) m,
      HEq s s' → Ip x w p.length s m → Iq x w 0 s' m)
    {x w j s m} (hj : p.length ≤ j) (hi : SeqInv p q hp Ip Iq x w j s m) : SeqRight p q hp Iq x w j s m := by
  rcases hi with ⟨hjp, s', hs, hI⟩ | hr
  · obtain rfl : j = p.length := by omega
    have e : ((Block.seq p q).cursor (p.length + 0)).input.State = (q.cursor 0).input.State := by
      rw [Block.cursor_seq_right']
    exact ⟨0, rfl, cast e s, (cast_heq e s).symm, m, HEq.rfl, glue x w s' _ m (hs.symm.trans (cast_heq _ _).symm) hI⟩
  · exact hr

/-- **Completeness of `seq p q` from per-phase invariants**, each over its phase's own cursors. -/
theorem complete_seq (R : Stmt → Wit → Prop)
    (law : (hp.author start (Block.Layout.seq p q wp' wq') fin).FinalLaw)
    (initial : ∀ x w c, R x w → Ip x w 0 (start x) (hp.initial x w c))
    (stepP : ∀ x w j, j < p.length → ∀ s m r, Ip x w j s m →
      Ip x w (j+1) ((p.cursor j).head.advance s (wp'.message j (hp.prepare j m).1) (wp'.challenge j r))
        ((hp.prepare j m).2 r))
    (glue : ∀ x w (s : (p.cursor p.length).input.State) (s' : (q.cursor 0).input.State) m,
      HEq s s' → Ip x w p.length s m → Iq x w 0 s' m)
    (stepQ : ∀ x w k, k < q.length → ∀ s m r, Iq x w k s m →
      Iq x w (k+1) ((q.cursor k).head.advance s (wq'.message k (hp.prepare (p.length + k) m).1)
        (wq'.challenge k r)) ((hp.prepare (p.length + k) m).2 r))
    (finish : ∀ x w s m, Iq x w q.length s m → (q.cursor q.length).input.valid s = true) :
    (hp.author start (Block.Layout.seq p q wp' wq') fin).toIOP.Complete R := by
  refine hp.complete (start := start) (wire := Block.Layout.seq p q wp' wq') (finalRead := fin)
    (R := R) (law := ?law) (Inv := SeqInv p q hp Ip Iq) ?_ ?_ ?_
  case law => exact law
  · intro x w c hx; exact Or.inl ⟨Nat.zero_le _, _, HEq.rfl, initial x w c hx⟩
  · intro x w j hj s m r hi
    simp only [Block.length] at hj
    by_cases hjp : j < p.length
    · rcases hi with ⟨_, s', hs, hI⟩ | ⟨k, hk, _⟩
      · obtain ⟨hm, hr⟩ := Block.Layout.seq_left p q wp' wq' hjp (hp.prepare j m).1 r
        obtain ⟨I, D, a, u, hc⟩ := Block.cursor_more p hjp
        exact Or.inl ⟨by omega, _, Cursor.advance_appendTail_heq hc (Block.cursor_seq_left p q hjp.le)
          _ _ hs _ _ hm _ _ hr, stepP x w j hjp s' m r hI⟩
      · omega
    · obtain ⟨k, hk, s', hs, m', hm, hI⟩ := toRight p q hp Ip Iq glue (by omega) hi
      subst hk
      obtain rfl := eq_of_heq hm
      obtain ⟨hmsg, hrnd⟩ := Block.Layout.seq_right p q wp' wq' k (hp.prepare (p.length + k) m).1 r
      exact Or.inr ⟨k+1, rfl, _, Cursor.advance_heq (Block.cursor_seq_right' p q k) _ _ hs _ _ hmsg _ _ hrnd,
        _, HEq.rfl, stepQ x w k (by omega) s' m r hI⟩
  · intro x w s m hi
    obtain ⟨k, hk, s', hs, m', _, hI⟩ := toRight p q hp Ip Iq glue (by simp only [Block.length]; omega) hi
    obtain rfl : k = q.length := by simp only [Block.length] at hk; omega
    have hc : (Block.seq p q).cursor (Block.seq p q).length = q.cursor q.length := Block.cursor_seq_right' p q _
    rw [Cursor.valid_heq hc s s' hs]; exact finish x w s' m' hI
end Complete
end StageProgram
