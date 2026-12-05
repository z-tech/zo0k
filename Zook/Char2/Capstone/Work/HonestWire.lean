import Zook.Char2.Capstone.Work.P00
import Zook.Char2.Capstone.Work.M02

open IOPContract Zook.Char2.Bsm2 G06R2
namespace Zook.Char2.Capstone.HonestWire

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- A real cell of a round kind certifies its position in the schedule.
Out-of-range lookups select the zero-width barrier. -/
theorem bounds {r i : ℕ} {k : RoundKind} (hk : roundKind (ell p q) sh r = k) (hi : i < k.cells) :
    0 < r ∧ r ≤ roundsOf p q sh := by
  subst k
  cases r with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ r =>
    refine ⟨Nat.zero_lt_succ _, ?_⟩
    by_contra h
    have hlen : (schedule (ell p q) sh).length ≤ r := by unfold roundsOf at h; omega
    simp only [roundKind, List.getD_eq_default _ _ hlen, RoundKind.cells] at hi
    omega

/-- Authoring and observing a word use the same earlier challenge prefix. -/
theorem cell (b : CodeFam F) (cs : Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F)
    (ρ : Chals F p q sh) (c : Coins F p q sh) {r : ℕ} {k : RoundKind}
    (hk : roundKind (ell p q) sh r = k) (i : ℕ) (hi : i < k.cells) :
    M02.cellAt (M02.honestOf (P00.prover b cs) x w c ρ) r i =
      P00.proverKind b cs x w c ((P00.chv ρ).trunc (r-1)) k i := by
  obtain ⟨hr, hmax⟩ := bounds hk hi
  obtain ⟨r, rfl⟩ : ∃ j, r = j+1 := ⟨r-1, by omega⟩
  have hl : i < len p q sh (r+1) := by simpa only [len, hk] using hi
  rw [M02.cellAt_succ _ (by omega), M02.cellD, dite_eq_left hl, ← hk]
  exact congrArg (fun V => P00.proverKind b cs x w c V _ i) (P00.chv_take ρ r (by omega))

/-- The row-major projection used by the stage machine is the oracle cell of the
observation schedule, at every stage including the initial commitment. -/
theorem oracle_address (V : R00.TView F p q sh) (s y col : ℕ) :
    R00.Trace.oracle V s y col = V.cell (M02.oracleRound p q sh s) (y*(sh.levelAt s).m+col) := by
  cases s with
  | zero => simp [R00.Trace.oracle, M02.oracleRound, R00.levelAt_zero]
  | succ s => simp [R00.Trace.oracle, M02.oracleRound]

def prior (ρ : Chals F p q sh) (s : ℕ) : R00.TView F p q sh :=
  (P00.chv ρ).trunc (M02.oracleRound p q sh s - 1)

/-- Each oracle commitment carries the interleaved codeword of its prior
columns, independently of the later challenges and the verifier. -/
theorem oracle (b : CodeFam F) (cs : Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F)
    (ρ : Chals F p q sh) (c : Coins F p q sh) (s : ℕ) (hs : s < sh.S)
    (y : Fin (sh.levelAt s).n) (col : Fin (sh.levelAt s).m) :
    M02.cellAt (M02.honestOf (P00.prover b cs) x w c ρ) (M02.oracleRound p q sh s)
      (y.val*(sh.levelAt s).m+col.val) =
      encInter b (sh.levelAt s).n (sh.levelAt s).K (sh.levelAt s).m
        (P00.oracleCols w c (prior ρ s) s) y col := by
  have flatten {n : ℕ+} {m : ℕ} (v : Fin n → Fin m → F) (a : Fin n) (i : Fin m) :
      P00.wordCell v (a.val*m+i.val) = v a i := by
    rw [show a.val*m+i.val = i.val+m*a.val by ring, P00.wordCell_flat]
  cases s with
  | zero =>
    have h := cell b cs x w ρ c (roundKind_one _ _) (y.val*sh.level0.m+col.val)
      (M02.mul_add_lt (by simpa only [R00.levelAt_zero] using y.isLt)
        (by simpa only [R00.levelAt_zero] using col.isLt))
    obtain ⟨_ | ⟨l, tail⟩, aux⟩ := sh
    · exact (Nat.not_lt_zero _ hs).elim
    refine h.trans ?_
    change P00.wordCell (encInter b l.n l.K l.m (P00.w1Cols w c)) (y.val*l.m+col.val) = _
    refine (flatten (n := l.n) (m := l.m) _ y col).trans ?_
    unfold encInter enc P00.oracleCols P00.colsAt
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [R00.natOf2, Shape.level0, (show col.val < l.m from col.isLt), i.isLt]; rfl
  | succ s =>
    simp only [M02.oracleRound, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [cell b cs x w ρ c (I02.roundKind_switch _ _ hs) _ (M02.mul_add_lt y.isLt col.isLt)]
    simp only [P00.proverKind, flatten, prior, M02.oracleRound, Nat.add_one_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel]

end Zook.Char2.Capstone.HonestWire
