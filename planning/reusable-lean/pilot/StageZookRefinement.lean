import StageZook
import Zook.Char2.Capstone.Work.S02

open StageProgram IOPContract Zook.Char2.Bsm2 G06R2
open Zook.Char2.Capstone
namespace ZookStageProgram

section
variable {F : Type} [Field F] [DecidableEq F] [Fintype F] [CharP F 2]
    {ℓ : ℕ} (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F)

/-- The first j iterations of the very same α loop used by frontProgram. -/
noncomputable def alphaPrefix (j : ℕ) (hj : j ≤ ℓ) :
    Block (running τ az bz cz M 0) (running τ az bz cz M j) :=
  .foreach (running τ az bz cz M) j fun i => .atom (alphaRow τ az bz cz M ⟨i, i.isLt.trans_le hj⟩)

noncomputable def frontPrefix (j : ℕ) (hj : j ≤ ℓ) :
    Block (residual τ az bz cz) (running τ az bz cz M j) :=
  .seq (.atom (epsRow τ az bz cz M)) (alphaPrefix τ az bz cz M j hj)

theorem frontPrefix_full : frontPrefix τ az bz cz M ℓ le_rfl = frontProgram τ az bz cz M := rfl

variable (msgs : Fin ℓ → FrontMsg F) (α : Fin ℓ → F)

noncomputable def alphaTape : (j : ℕ) → (hj : j ≤ ℓ) → (alphaPrefix τ az bz cz M j hj).Transcript
  | 0, _ => ()
  | j+1, hj => (alphaTape j (Nat.le_of_succ_le hj), (msgs ⟨j, hj⟩, α ⟨j, hj⟩))

/-- The generated block executes the actual mask-sum message and its challenge,
then each of the raw verifier's cubic messages and challenges, in order. -/
noncomputable def frontExecution (μ ε : F) (j : ℕ) (hj : j ≤ ℓ) : FrontState F ℓ :=
  (frontPrefix τ az bz cz M j hj).run () ((μ, ε), alphaTape τ az bz cz M msgs α j hj)

private theorem execute_succ (μ ε : F) (j : ℕ) (hj : j < ℓ) :
    let s := frontExecution τ az bz cz M msgs α μ ε j hj.le
    frontExecution τ az bz cz M msgs α μ ε (j+1) hj =
      ⟨s.eps, Function.update s.alpha ⟨j, hj⟩ (α ⟨j, hj⟩), frontStep s.value (msgs ⟨j, hj⟩) (α ⟨j, hj⟩)⟩ :=
  rfl

private theorem execute_agrees (μ ε : F) (j : ℕ) (hj : j ≤ ℓ) :
    let s := frontExecution τ az bz cz M msgs α μ ε j hj
    s.eps = ε ∧ s.value = frontRun μ msgs α j ∧ ∀ i : Fin ℓ, i.val < j → s.alpha i = α i := by
  induction j with
  | zero => exact ⟨rfl, rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ j ih =>
    obtain ⟨he, hv, ha⟩ := ih (Nat.le_of_succ_le hj)
    dsimp only
    rw [execute_succ _ _ _ _ _ _ _ _ _ j hj]
    refine ⟨he, ?_, ?_⟩
    · dsimp only
      rw [hv, R00.frontRun_succ _ _ _ j hj]
    · intro i hi
      dsimp only
      by_cases h : i = ⟨j, hj⟩
      · subst i; exact Function.update_self _ _ _
      · rw [Function.update_of_ne h]
        apply ha
        have hne : i.val ≠ j := fun he => h (Fin.ext he)
        omega

theorem execute_valid (μ ε : F) (j : ℕ) (hj : j ≤ ℓ) :
    (running τ az bz cz M j).valid (frontExecution τ az bz cz M msgs α μ ε j hj) =
      decide (frontSumAfter (Qfront ℓ ε τ az bz cz M) α j = frontRun μ msgs α j) := by
  obtain ⟨he, hv, ha⟩ := execute_agrees τ az bz cz M msgs α μ ε j hj
  unfold running
  dsimp only
  rw [he, hv, R00.frontSumAfter_congr _ _ α j ha]
end

section Legacy
variable {F : Type} [Field F] [CharP F 2] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- The ε/α abstract syntax tree and the live R00 contract agree after every
prefix on arbitrary raw transcripts, including failed decoding and dimension zero. -/
theorem deployed_front_ast (cs : Generic.ConstraintSystem F p q) (b : CodeFam F)
    (verifier : QueryFn F p q sh) (x : Fin p → F) (j : ℕ) (hj : j ≤ ell p q)
    (pf : Seq (ProofString (fun _ => F) (len p q sh)) (j+2)) (ρ : Seq (Rand F p q sh) (j+2)) :
    R00.chain cs b verifier (j+2) x pf ρ = true ↔
      let V := R00.viewOf pf ρ
      ∃ v, R00.D1 V b = some v ∧
        let w := wpart sh.level0 q v
        let a := rowTable cs x w .A
        let b' := rowTable cs x w .B
        let c := rowTable cs x w .C
        let M := frontMaskOf sh.level0 q (ell p q) v
        (running V.tau a b' c M j).valid (frontExecution V.tau a b' c M
          (R00.fmsg V) (R00.alpha V) (R00.muT V) (R00.eps V) j hj) = true := by
  rw [R00.chain_of_ne cs b verifier (Nat.ne_of_lt (S02.lt_roundsOf p q sh _ (by omega))),
    S02.claimAt_front _ cs b x j hj]
  simp only [S02.frontClaim, execute_valid, decide_eq_true_eq, R00.Qp]

end Legacy
#print axioms deployed_front_ast
end ZookStageProgram
