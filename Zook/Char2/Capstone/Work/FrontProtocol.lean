import IOPKnowledge.Stages
import Zook.Char2.Capstone.Work.R06

open StageProgram IOPContract Zook.Char2.Bsm2 G06R2
namespace ZookStageProgram

section
variable {F : Type} [Field F] [DecidableEq F] [Fintype F] [CharP F 2]
    {ℓ : ℕ} (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F)

noncomputable def residual : Claim :=
  ⟨Unit, fun _ => decide (mleEval (fun b => az b * bz b + cz b) τ = 0)⟩

structure FrontState (F : Type) (ℓ : ℕ) where
  eps : F
  alpha : Fin ℓ → F
  value : F

noncomputable def running (j : ℕ) : Claim :=
  ⟨FrontState F ℓ, fun s => decide (frontSumAfter (Qfront ℓ s.eps τ az bz cz M) s.alpha j = s.value)⟩

noncomputable def epsRow :
    Reduction (residual τ az bz cz) (running τ az bz cz M 0) where
  Msg := F
  Rand := F
  finite := inferInstance
  advance _ μ ε := ⟨ε, fun _ => 0, μ⟩
  error := 1 / (Fintype.card F : ℚ)
  nonneg := by positivity
  sound _ μ h := by
    have bad : mleEval (fun b => az b * bz b + cz b) τ ≠ 0 := by
      simpa [residual] using h
    have bound := Zook.Char2.Capstone.R06.prob_le_of_card
      (fun ε : F => decide (frontSumAfter (Qfront ℓ ε τ az bz cz M) (fun _ => 0) 0 = μ)) 1
      (Zook.Char2.Capstone.R06.card_eps_le ℓ τ _ az bz cz M μ bad _ fun _ hw => of_decide_eq_true hw)
    simpa [running] using bound

noncomputable def alphaRow (j : Fin ℓ) :
    Reduction (running τ az bz cz M j.val) (running τ az bz cz M (j.val+1)) where
  Msg := FrontMsg F
  Rand := F
  finite := inferInstance
  advance s m α := ⟨s.eps, Function.update s.alpha j α, frontStep s.value m α⟩
  error := 3 / (Fintype.card F : ℚ)
  nonneg := by positivity
  sound s m h := Zook.Char2.Capstone.R06.alpha_holds ℓ j s.eps τ az bz cz M s.alpha s.value m
    (by simpa [running] using h)

/-- Actual heterogeneous Zook segment: one field element for the mask-sum
message, followed by ℓ cubic messages, each consisting of three field elements. -/
noncomputable def frontProgram :
    Block (residual τ az bz cz) (running τ az bz cz M ℓ) :=
  .seq (.atom (epsRow τ az bz cz M))
    (.foreach (running τ az bz cz M) ℓ (fun j => .atom (alphaRow τ az bz cz M j)))

theorem front_rounds : (frontProgram τ az bz cz M).length = 1 + ℓ :=
  congrArg (1 + ·) (Block.length_foreach_atoms _ ℓ (alphaRow τ az bz cz M))

/-- Every contract round has its original local conditioning and budget,
with arbitrary correlated prior challenges and adversarial messages. -/
theorem front_conditional : (frontProgram τ az bz cz M).Certified :=
  Block.certified _

end

end ZookStageProgram
