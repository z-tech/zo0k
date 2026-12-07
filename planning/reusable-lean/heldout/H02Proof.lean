import HeldOut.H02Spec
import Mathlib.Tactic.Abel
import IOPKnowledge.JointLaw
import Mathlib.Tactic.LinearCombination
import IOPKnowledge.Query
import IOPKnowledge.ClaimChain
import IOPKnowledge.RoundAgreement
import IOPKnowledge.RoundReduction

namespace HeldOut.H02
open IOPContract

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}

private def canonical (s : F) : Fin (k+1) → F := Fin.snoc 0 s

omit [Fintype F] [DecidableEq F] in
/-- Translating the free coins moves any valid witness to the canonical representative. -/
private theorem translate (w : Fin (k+1) → F) (c : Fin k → F) (s : F)
    (h : ∑ j, w j = s) (j : Fin (k+1)) :
    w j + sumZero c j =
      canonical s j + sumZero (fun i => c i + w i.castSucc) j := by
  induction j using Fin.lastCases with
  | cast i => simp [sumZero, canonical, add_comm]
  | last =>
    rw [← h, Fin.sum_univ_castSucc]
    simp [sumZero, canonical, Finset.sum_add_distrib]
    abel

private def representative (x : F × F) : Wit F k := (canonical x.1, canonical x.2)

private def offset (w : Wit F k) : Coins F k :=
  (fun i => w.1 i.castSucc, fun i => w.2 i.castSucc)

omit [Fintype F] [DecidableEq F] in
private theorem masked_eq (x : F × F) (w : Wit F k) (h : R k x w) (c : Coins F k) :
    honestString w c = honestString (representative x) (c + offset w) := by
  funext j
  unfold honestString
  split
  · exact translate w.1 c.1 x.1 h.1 _
  · exact translate w.2 c.2 x.2 h.2 _

/-- Perfect equality of full honest-verifier view laws, including the repeated read at position zero. -/
theorem privacy : ZeroKnowledge := by
  intro F _ _ _ k
  let π := iop (F := F) k
  let Rnd := Seq (fun _ => F) 1
  refine ⟨Rnd × Coins F k, inferInstance, inferInstance,
    fun x r => π.view x (representative x) r.2 r.1, ?_⟩
  intro x w h test
  have hf (r : Rnd) (ev : _ → Bool) :
      prob (fun c : Coins F k => ev (π.view x w c r)) =
      prob (fun c : Coins F k => ev (π.view x (representative x) c r)) := by
    have hv (c : Coins F k) : π.view x w c r =
        π.view x (representative x) (c + offset w) r := by
      unfold IOP.view
      rw [show π.honest x w c r = π.honest x (representative x) (c + offset w) r from
        funext (fun _ => masked_eq x w h c)]
    simp only [hv]
    exact IOPKnowledge.ProbBridge.prob_bijective _ (Equiv.addRight (offset w)).bijective
      (fun y => ev (π.view x (representative x) y r))
  have he := IOPKnowledge.JointLaw.prob_joint_of_fiber
    (fun r c => π.view x w c r) (fun r c => π.view x (representative x) c r) hf (fun _ z => test z)
  exact abs_sub_le_iff.mpr ⟨le_of_eq (sub_eq_zero.mpr he), le_of_eq (sub_eq_zero.mpr he.symm)⟩

private abbrev Word (F : Type) (k : ℕ) := Fin (2 * (k+1)) → F
private abbrev Strings (F : Type) (k n : ℕ) := Seq (ProofString (fun _ => F) (fun _ => 2 * (k+1))) n

omit [Field F] [Fintype F] [DecidableEq F] in
private theorem readLoop_fst (q : Word F k → Query (fun _ => F) (fun _ => 2*(k+1)) 1)
    (pf : Strings F k 1) (m : ℕ) (hm : m ≤ 2*(k+1)) (acc : Word F k)
    (h : ∀ p : Fin (2*(k+1)), p.val < 2*(k+1)-m → acc p = pf 0 p) :
    ((readLoop q m hm acc).run pf).1 = ((q (pf 0)).run pf).1 := by
  induction m generalizing acc with
  | zero =>
    have ha : acc = pf 0 := funext (fun p => h p (by have := p.isLt; omega))
    simp [readLoop,ha]
  | succ m ih =>
    rw [readLoop, IOPKnowledge.Query.run_read_fst]
    apply ih
    intro p hp
    by_cases he : p = ⟨2*(k+1)-(m+1), by omega⟩
    · rw [he, Function.update_self]; rfl
    · rw [Function.update_of_ne he]; apply h
      have hh : p.val ≠ 2*(k+1)-(m+1) := fun e => he (Fin.ext e)
      omega

private def splitWord (p : Word F k) : Wit F k :=
  (fun i => p ⟨i.val, by have := i.isLt; omega⟩,
   fun i => p ⟨i.val + (k+1), by have := i.isLt; omega⟩)

private def batch (x : F × F) (w : Wit F k) (r : F) : Bool :=
  decide ((∑ i, w.1 i) + r * (∑ i, w.2 i) = x.1 + r * x.2)

omit [Fintype F] in
private theorem decision_eq (x : F × F) (pf : Strings F k 1) (r : Seq (fun _ => F) 1) :
    (iop k).decision x pf r = batch x (splitWord (pf 0)) (r 0) := by
  unfold IOP.decision
  change ((readLoop (finish x (r 0)) _ _ _).run pf).1 = _
  rw [readLoop_fst _ _ _ _ _ (by intros; omega), finish, IOPKnowledge.Query.run_read_fst]
  simp [batch, splitWord]; rfl

omit [Fintype F] [DecidableEq F] in
private theorem sum_mask (s : Fin k → F) : ∑ j, sumZero s j = 0 := by
  rw [Fin.sum_univ_castSucc]; simp [sumZero]

omit [Fintype F] in
private theorem split_honest (w : Wit F k) (c : Coins F k) :
    splitWord (honestString w c) = (w.1 + sumZero c.1, w.2 + sumZero c.2) := by
  apply Prod.ext <;> funext i
  · simp [splitWord, honestString]; omega
  · simp [splitWord, honestString]; omega

theorem completeness : Completeness := by
  intro F _ _ _ k x w h
  apply (IOPKnowledge.ProbBridge.prob_eq_one_iff _).mpr
  intro cr
  rw [decision_eq (k := k) x ((iop k).honest x w cr.1 cr.2) cr.2]
  change batch x (splitWord (honestString w cr.1)) (cr.2 ⟨0, Nat.one_pos⟩) = true
  rw [split_honest]
  simp [batch, Finset.sum_add_distrib, sum_mask, h.1, h.2]

theorem negativeControl : NegativeControl := by
  intro F _ _ _ h
  simpa using h.1

/-- If either extracted sum is wrong, at most one challenge can accept. -/
private theorem batch_bound (x : F × F) (w : Wit F k) (bad : ¬R k x w) :
    prob (batch x w) ≤ 1 / (Fintype.card F : ℚ) := by
  let a := ∑ i, w.1 i
  let b := ∑ i, w.2 i
  have event (c : F) (hc : batch x w c = true) : a + c*b = x.1 + c*x.2 := of_decide_eq_true hc
  by_cases hb : b = x.2
  · apply IOPKnowledge.Conditioning.prob_le_of_false _ (by positivity)
    intro c; apply Bool.eq_false_iff.mpr; intro hc
    have ha := event c hc
    rw [hb] at ha
    exact bad ⟨add_right_cancel ha, hb⟩
  · apply IOPKnowledge.RoundReduction.prob_le_of_card _ 1
    apply IOPKnowledge.RoundReduction.card_affine_eq_le_one (b-x.2) a x.1 (sub_ne_zero.mpr hb)
    intro c hc
    have h := event c hc
    linear_combination h

private def claims : (n : ℕ) → F × F → Strings F k n → Seq (fun _ => F) n → Bool
  | 1, x, p, r => batch x (splitWord (p 0)) (r 0)
  | _, _, _, _ => false

/-- The extractor returns the two halves of the adversary's first proof word. -/
theorem knowledgeSoundness : KnowledgeSoundness := by
  intro F _ _ _ k
  apply IOPKnowledge.ClaimChain.knowledgeSound_of_claimChain (iop k) (R k)
    (fun _ p => splitWord p) Nat.one_pos (claims (k := k))
  · intro x p r; exact (decision_eq (k := k) x p r).symm
  · intros; positivity
  · intro x pf r bad
    exact batch_bound x (splitWord (pf 0)) bad
  · intro x n hn; change n + 1 < 1 at hn; omega

end HeldOut.H02

#print axioms HeldOut.H02.completeness
#print axioms HeldOut.H02.knowledgeSoundness
#print axioms HeldOut.H02.privacy
#print axioms HeldOut.H02.negativeControl
