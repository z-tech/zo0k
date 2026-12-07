import RepCursor
import FoldClient

/-! The fold IOP with a VARIABLE number `n` of fold rounds, on the pilot IOP compiler. -/

open IOPContract IOPKnowledge StageProgram ObservedVerifier

namespace E2EVar
variable (F : Type) [Field F] [Fintype F] [DecidableEq F] (N n : ℕ)

-- ### client: claims, first row, block (as in E2EFold)
def claim0 : Claim where
  State := Fin N → F
  valid _ := true

def row0 : Reduction (claim0 F N) (FoldClient.claim F N) where
  Msg := Fin N → F
  Rand := F
  finite := inferInstance
  advance g f r := (FoldClient.fold F N f r, FoldClient.fold F N g r)
  error := 1 / Fintype.card F
  nonneg := by positivity
  sound s _ h := by simp [claim0] at h

def proto : Block (claim0 F N) (FoldClient.claim F N) :=
  .seq (.atom (row0 F N)) ((Block.atom (FoldClient.round F N)).repeatBlock n)

theorem proto_length : (proto F N n).length = 1 + n := by
  simp only [proto, Block.length, Block.length_repeat]

def len : ℕ → ℕ
  | 1 => N
  | _ => 0

abbrev Rnd : ℕ → Type := fun _ => F

-- ### cursor facts for this block (from the generic RepCursor lemmas)
theorem cursor_succ (j : ℕ) :
    (proto F N n).cursor (j+1) = ⟨_, Schedule.rep (FoldClient.round F N) (n - j)⟩ := by
  rw [Block.cursor, Cursor.drop_add]
  show (Cursor.mk _ ((Block.atom (FoldClient.round F N)).repeatBlock n).schedule).drop j = _
  rw [Block.schedule_repeat, Cursor.drop_rep]

theorem msg_succ (j : ℕ) : ((proto F N n).cursor (j+1)).head.Msg = Unit := by
  rw [cursor_succ]; generalize n - j = k; cases k <;> rfl

theorem rand_lt {j : ℕ} (h : j < n) : ((proto F N n).cursor (j+1)).head.Rand = F := by
  rw [cursor_succ]; obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - j - 1, by omega⟩
  rw [hk]; rfl

theorem rand_ge {j : ℕ} (h : ¬ j < n) : ((proto F N n).cursor (j+1)).head.Rand = Unit := by
  rw [cursor_succ, show n - j = 0 by omega]; rfl

theorem state_succ (j : ℕ) : ((proto F N n).cursor (j+1)).input.State = (FoldClient.claim F N).State := by
  rw [cursor_succ]

-- ### client: layout
def layout : (proto F N n).Layout (ProofString (fun _ => F) (len N)) (Rnd F) where
  message
    | 0 => fun m => m
    | j+1 => fun _ => cast (msg_succ F N n j).symm ()
  challenge
    | 0 => fun r => r
    | j+1 => fun r => if h : j < n then cast (rand_lt F N n h).symm r else cast (rand_ge F N n h).symm ()
  uniform j hj := by
    rw [proto_length] at hj
    match j, hj with
    | 0, _ => exact ⟨Equiv.refl _, fun _ => rfl⟩
    | j+1, hj =>
      have h : j < n := by omega
      exact ⟨Equiv.cast (rand_lt F N n h).symm, fun r => by simp [h]⟩

-- ### transport: one fold step through the cursor-indexed program
theorem head_advance {B : Claim} {cur : Cursor B} {t : Schedule (FoldClient.claim F N) B}
    (h : cur = ⟨_, .more (FoldClient.round F N) t⟩) (s : cur.input.State) (m : cur.head.Msg)
    (r : cur.head.Rand) (hs : cur.input.State = (FoldClient.claim F N).State)
    (hn : cur.next.input.State = (FoldClient.claim F N).State) (hr : cur.head.Rand = F) :
    cast hn (cur.head.advance s m r) =
      (FoldClient.fold F N (cast hs s).1 (cast hr r), FoldClient.fold F N (cast hs s).2 (cast hr r)) := by
  subst h; rfl

-- ### client: total accessors and the iterated fold
def acc {k : ℕ} (ρ : Seq (Rnd F) k) (i : ℕ) : F := if h : i < k then ρ ⟨i, h⟩ else 0

def iter (v : Fin N → F) (ρ : ℕ → F) : ℕ → (Fin N → F)
  | 0 => v
  | k+1 => FoldClient.fold F N (iter v ρ k) (ρ k)

theorem iter_congr (v : Fin N → F) {ρ σ : ℕ → F} (m : ℕ) (h : ∀ k < m, ρ k = σ k) :
    iter F N v ρ m = iter F N v σ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [iter]; rw [ih (fun k hk => h k (by omega)), h m (by omega)]

-- ### FinalLaw for variable n: the cursor-indexed state, transported, is the iterated fold
theorem evalS (x : Fin N → F) : ∀ j, j ≤ n → ∀ (pf : Seq (ProofString (fun _ => F) (len N)) (j+1))
    (ρ : Seq (Rnd F) (j+1)),
    cast (state_succ F N n j)
      (CausalRounds.eval ((proto F N n).compile (Stmt := Fin N → F) (fun x => x) (layout F N n)) x (j+1) pf ρ) =
      (iter F N (pf 0) (acc F ρ) (j+1), iter F N x (acc F ρ) (j+1))
  | 0, _, pf, ρ => by
      show (FoldClient.fold F N (pf 0) (ρ 0), FoldClient.fold F N x (ρ 0)) = _
      simp [iter, acc]
  | j+1, hj, pf, ρ => by
      have hjn : j < n := by omega
      obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - j - 1, by omega⟩
      have h : (proto F N n).cursor (j+1) =
          ⟨_, .more (FoldClient.round F N) (Schedule.rep (FoldClient.round F N) k)⟩ := by
        rw [cursor_succ, hk]; rfl
      have ih := evalS x j (by omega) (pf.take (j+1) (Nat.le_succ _)) (ρ.take (j+1) (Nat.le_succ _))
      refine (head_advance F N h _ _ _ (state_succ F N n j) (state_succ F N n (j+1))
        (rand_lt F N n hjn)).trans ?_
      rw [ih]
      have hc : cast (rand_lt F N n hjn) ((layout F N n).challenge (j+1) (ρ (Fin.last (j+1)))) =
          ρ (Fin.last (j+1)) := by
        simp [layout, hjn]
      rw [hc]
      have hacc : ∀ i < j+1, acc F (ρ.take (j+1) (Nat.le_succ _)) i = acc F ρ i := by
        intro i hi; simp only [acc, dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true (show i < j+2 by omega))]; rfl
      have hlast : acc F ρ (j+1) = ρ (Fin.last (j+1)) := by simp [acc]; rfl
      have e1 := iter_congr F N (pf.take (j+1) (Nat.le_succ _) 0) (j+1) hacc
      have e2 := iter_congr F N x (j+1) hacc
      simp only [e1, e2]
      conv_rhs => simp only [iter, hlast]
      rfl

theorem valid_cast {B : Claim} {cur : Cursor B} {t : Schedule (FoldClient.claim F N) B}
    (h : cur = ⟨_, t⟩) (s : cur.input.State) (hs : cur.input.State = (FoldClient.claim F N).State) :
    cur.input.valid s = (FoldClient.claim F N).valid (cast hs s) := by
  subst h; rfl

theorem length_pos : 0 < (proto F N n).length := by rw [proto_length]; omega

def first : Fin (proto F N n).length := ⟨0, length_pos F N n⟩

-- ### client: final read (reads all of `f`, folds `length` times), honest prover, IOP
def finalRead (x : Fin N → F) (ρ : Seq (Rnd F) (proto F N n).length) :
    Expr (Cells (len N) (proto F N n).length) F Bool :=
  (Expr.gather fun i : Fin N =>
      Expr.read (⟨first F N n, i⟩ : Cells (len N) (proto F N n).length)).map
    fun f => decide (iter F N f (acc F ρ) (proto F N n).length = iter F N x (acc F ρ) (proto F N n).length)

def honest : Block.LocalProver (Fin N → F) (Fin N → F) Unit F (len N) (Rnd F) where
  Memory _ := Fin N → F
  initial _ w _ := w
  prepare j m := (match j with
    | 0 => m
    | _+1 => fun k => k.elim0, fun _ => m)

noncomputable abbrev author := (honest F N).author (fun x => x) (layout F N n) (finalRead F N n)

theorem chain_eq (x : Fin N → F) : ∀ (L : ℕ), L = n + 1 → ∀ (pf : WordSeq F (len N) L)
    (ρ : Seq (Rnd F) L) (h0 : 0 < L),
    CausalRounds.chain ((proto F N n).compile (Stmt := Fin N → F) (fun x => x) (layout F N n)) L x pf ρ =
      decide (iter F N (pf ⟨0, h0⟩) (acc F ρ) L = iter F N x (acc F ρ) L) := by
  intro L hL; subst hL; intro pf ρ _
  show ((proto F N n).cursor (n+1)).input.valid _ = _
  refine (valid_cast F N (cursor_succ F N n n) _ (state_succ F N n n)).trans ?_
  refine (congrArg (FoldClient.claim F N).valid (evalS F N n x n le_rfl pf ρ)).trans ?_
  rfl

theorem finalLaw : (author F N n).FinalLaw := fun x pf ρ =>
  chain_eq F N n x _ ((proto_length F N n).trans (by omega)) pf ρ (length_pos F N n)

theorem queries : (author F N n).toIOP.QueryComplexity (fun k _ => len N k) :=
  (author F N n).queries _ fun _ _ _ => (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)

-- ### completeness for variable n
def Inv (x w : Fin N → F) (j : ℕ) (s : ((proto F N n).cursor j).input.State) (m : Fin N → F) : Prop :=
  ((proto F N n).cursor j).input.valid s = true ∧ m = w ∧ w = x ∧ (j = 0 → HEq s x)

theorem complete : (author F N n).toIOP.Complete (fun x w => w = x) := by
  refine (honest F N).complete (start := fun x => x) (wire := layout F N n) (finalRead := finalRead F N n)
    (R := fun x w => w = x) (law := ?law) (Inv := Inv F N n) ?_ ?_ ?_
  case law => exact finalLaw F N n
  · intro x w c h; exact ⟨rfl, rfl, h, fun _ => HEq.rfl⟩
  · intro x w j hj s m r ⟨hv, hm, hw, h0⟩
    rw [proto_length] at hj
    refine ⟨?_, hm, hw, fun h => absurd h (Nat.succ_ne_zero j)⟩
    match j, hj, s, hv, h0 with
    | 0, _, s, _, h0 =>
      have hs : (s : Fin N → F) = x := eq_of_heq (h0 rfl)
      subst hm hw
      show decide (_ = _) = true
      rw [hs]; exact decide_eq_true rfl
    | j+1, hj, s, hv, _ =>
      have hjn : j < n := by omega
      obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - j - 1, by omega⟩
      have h : (proto F N n).cursor (j+1) =
          ⟨_, .more (FoldClient.round F N) (Schedule.rep (FoldClient.round F N) k)⟩ := by
        rw [cursor_succ, hk]; rfl
      have hv' := (valid_cast F N (cursor_succ F N n j) s (state_succ F N n j)).symm.trans hv
      have heq : (cast (state_succ F N n j) s).1 = (cast (state_succ F N n j) s).2 := of_decide_eq_true hv'
      refine (valid_cast F N (cursor_succ F N n (j+1)) _ (state_succ F N n (j+1))).trans ?_
      refine (congrArg (FoldClient.claim F N).valid (head_advance F N h s _ _ (state_succ F N n j)
        (state_succ F N n (j+1)) (rand_lt F N n hjn))).trans ?_
      exact decide_eq_true (by rw [heq])
  · intro x w s m hi; exact hi.1

-- ### the public theorem
noncomputable def knowledge :=
  (author F N n).knowledge (fun x w => w = x) (fun _ m => m) (length_pos F N n)
    (finalLaw F N n) (fun x m h => FoldClient.round_sound F N (m, x) h)

end E2EVar
