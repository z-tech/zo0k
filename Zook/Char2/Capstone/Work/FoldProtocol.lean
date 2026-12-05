import IOPKnowledge.Stages
import Zook.Char2.Capstone.Work.C06
import Zook.Char2.Capstone.Work.R00
import Zook.Char2.Capstone.Work.M01

namespace Zook.Char2.Capstone.FoldSwitch
open IOPContract StageProgram Zook.Char2.Bsm2 G06R2
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

structure Frame (F : Type) (l : LevelShape) (j r : ℕ) where
  oracle : Fin l.n → Fin (2^r) → F
  kernel : Fin (2^r) → Fin l.K → F
  coins : List F
  length : coins.length = j
  aux : F
  value : F

open Classical in
noncomputable def claim (b : CodeFam F) (l : LevelShape) (mask : Fin (2*l.μ) → F) (j r : ℕ) : Claim :=
  ⟨Frame F l j r, fun f => decide (DClaim b l j r f.oracle f.kernel mask f.coins f.aux f.value)⟩

omit [CharP F 2] [Fintype F] in
private theorem claim_true (b : CodeFam F) (l : LevelShape) (mask : Fin (2*l.μ) → F) {j r : ℕ} (f : Frame F l j r) :
    (claim b l mask j r).valid f = true ↔ DClaim b l j r f.oracle f.kernel mask f.coins f.aux f.value := by
  simp only [claim, decide_eq_true_eq]

variable (b : CodeFam F) (l : LevelShape) (mask : Fin (2*l.μ) → F)

noncomputable def fold {j r e : ℕ} (width : j+1+r = l.μ) (hu : (levelCode b l).U)
    (hca : (levelCode b l).CA (2^r) e) : Reduction (claim b l mask j (r+1)) (claim b l mask (j+1) r) where
  Msg := FoldMsg F
  Rand := F
  finite := inferInstance
  advance f msg t := ⟨fun x => foldCols t (f.oracle x), foldCols t f.kernel,
    f.coins ++ [t], by simp [f.length], f.aux, foldStep f.value msg t⟩
  error := (max e 2 : ℕ) / (Fintype.card F : ℚ)
  nonneg := by positivity
  sound f msg invalid := C06.prob_fold_le b l j r e width hu hca f.oracle f.kernel mask
    f.coins f.aux f.value msg f.length (by simpa [claim] using invalid)

private def carry (f : Frame F l l.μ 0) : F :=
  Mstage l.μ mask (stageX l.μ l.μ 0 f.coins 0) + f.aux * f.coins.prod

omit [CharP F 2] in
private theorem end_iff (f : Frame F l l.μ 0) :
    DClaim b l l.μ 0 f.oracle f.kernel mask f.coins f.aux f.value ↔
    StageEnd b l (fun x => f.oracle x 0) (f.kernel 0) (carry l mask f) f.value := by
  have zero (i : Fin (2^0)) : i = 0 := by exact (Fin.eq_zero i)
  have constant (v : Fin (2^0) → Fin l.K → F) : v = fun _ => v 0 := funext fun i => congrArg v (zero i)
  have oracle : f.oracle = fun x _ => f.oracle x 0 := funext fun x => funext fun i => congrArg (f.oracle x) (zero i)
  unfold DClaim StageEnd
  simp_rw [R00.PS_end, add_assoc]
  constructor <;> rintro ⟨v, hv, he⟩
  · exact ⟨v 0, by rw [oracle, constant v] at hv; exact hv, he⟩
  · exact ⟨fun _ => v, by rwa [oracle], he⟩

variable (l' : LevelShape) (mask' : Fin (2*l'.μ) → F)

noncomputable def switch (step : StepAdm l l') (hu : (levelCode b l').U) :
    Reduction (claim b l mask l.μ 0) (claim b l' mask' 0 l'.μ) where
  Msg := Fin l'.n → Fin l'.m → F
  Rand := QueryTuple l.t l.n × (Fin l.t → F)
  finite := inferInstance
  advance f word r := ⟨word, switchKernel b l l' (f.kernel 0) r.1 r.2, [], rfl,
    carry l mask f, f.value + ∑ i, r.2 i * f.oracle (r.1 i) 0⟩
  error := ((agreeA l.n l.rad : ℚ) / (l.n : ℕ)) ^ l.t * (1 - 1 / (Fintype.card F : ℚ)) + 1 / (Fintype.card F : ℚ)
  nonneg := C06.switchBound_nonneg (F := F) _ _ _
  sound f word invalid := by
    classical
    have bad : ¬ StageEnd b l (fun x => f.oracle x 0) (f.kernel 0) (carry l mask f) f.value :=
      fun good => (by simpa [claim] using invalid : ¬ _) ((end_iff b l mask f).mpr good)
    have bound := C06.switch_holds b l l' step hu word (fun x => f.oracle x 0) (f.kernel 0) _ _ bad
    apply le_trans (IOPKnowledge.Conditioning.prob_mono _) bound
    intro r acc
    simp only [claim, decide_eq_true_eq] at acc ⊢
    obtain ⟨v, close, val⟩ := acc
    exact ⟨v, close, (M01.stageStart_holds l'.μ l'.K v _ mask' _).symm.trans val⟩

/-- The shared claim between the final encoded fold and the padded switch is literal. -/
noncomputable def lastFoldSwitch {j e : ℕ} (width : j+1 = l.μ) (hu : (levelCode b l).U)
    (hca : (levelCode b l).CA 1 e) (step : StepAdm l l') (hu' : (levelCode b l').U) :
    Block (claim b l mask j 1) (claim b l' mask' 0 l'.μ) :=
  .seq (.atom (fold b l mask (r := 0) (by omega) hu hca))
    (width.symm ▸ Block.atom (switch b l mask l' mask' step hu'))

/-- All μ encoded folds followed by the padded switch. -/
noncomputable def level (e : ℕ → ℕ) (hu : (levelCode b l).U)
    (hca : ∀ j : Fin l.μ, (levelCode b l).CA (2^(l.μ - (j.val+1))) (e j.val))
    (step : StepAdm l l') (hu' : (levelCode b l').U) :
    Block (claim b l mask 0 l.μ) (claim b l' mask' 0 l'.μ) := by
  let C := fun j => claim b l mask j (l.μ-j)
  have rows (j : Fin l.μ) : Block (C j.val) (C (j.val+1)) := by
    dsimp only [C]
    have hi := j.isLt
    rw [show l.μ - j.val = (l.μ - (j.val+1))+1 by omega]
    exact .atom (fold b l mask (by omega) hu (hca j))
  have folds : Block (claim b l mask 0 l.μ) (claim b l mask l.μ 0) := by
    simpa only [C, Nat.sub_zero, Nat.sub_self] using Block.foreach C l.μ rows
  exact .seq folds (.atom (switch b l mask l' mask' step hu'))

theorem level_certified (e : ℕ → ℕ) (hu : (levelCode b l).U)
    (hca : ∀ j : Fin l.μ, (levelCode b l).CA (2^(l.μ-(j.val+1))) (e j.val))
    (step : StepAdm l l') (hu' : (levelCode b l').U) :
    (level b l mask l' mask' e hu hca step hu').Certified := Block.certified _

section Correspondence
variable {p q : ℕ} {sh : Shape} (view : R00.TView F p q sh) (st : R00.StageIn F sh.K2)
    (s : ℕ) (auxWord : Fin sh.K2 → F)

def actualEnd : Frame F (sh.levelAt s) (sh.levelAt s).μ 0 where
  oracle x _ := R00.FEnd view st (sh.levelAt s) s x
  kernel _ := R00.kEnd view st (sh.levelAt s) s
  coins := R00.thetaList view s (sh.levelAt s).μ
  length := by simp [R00.thetaList]
  aux := ∑ i, auxWord i * st.σ2 i
  value := R00.runEnd view st s

omit [CharP F 2] in
/-- The scalar crossing the boundary is precisely the frozen update applied to the auxiliary word. -/
theorem carry_eq :
    carry (sh.levelAt s) (stageMaskOf sh auxWord s (sh.levelAt s).μ) (actualEnd view st s auxWord) =
      ∑ i, auxWord i * R00.σ2End view st s i :=
  R00.boundary_value M01.maskCoeffEq_holds view s st auxWord

omit [CharP F 2] in
theorem input_iff :
    (claim b (sh.levelAt s) (stageMaskOf sh auxWord s (sh.levelAt s).μ) (sh.levelAt s).μ 0).valid
      (actualEnd view st s auxWord) = true ↔
      R00.foldClaim view b (sh.levelAt s) s (sh.levelAt s).μ st auxWord := by
  simp only [claim, decide_eq_true_eq, end_iff, carry_eq]
  exact (R00.foldClaim_end_iff M01.maskCoeffEq_holds b view s st auxWord).symm

/-- At any fixed prefix, the prospective next claim is the padded switch equation
for the particular fresh query tuple and batching challenges. -/
theorem switch_valid (step : StepAdm (sh.levelAt s) (sh.levelAt (s+1)))
    (hu : (levelCode b (sh.levelAt (s+1))).U)
    (word : Fin (sh.levelAt (s+1)).n → Fin (sh.levelAt (s+1)).m → F)
    (fresh : QueryTuple (sh.levelAt s).t (sh.levelAt s).n × (Fin (sh.levelAt s).t → F)) :
    let mask₀ := stageMaskOf sh auxWord s (sh.levelAt s).μ
    let mask₁ := stageMaskOf sh auxWord (s+1) (sh.levelAt (s+1)).μ
    let atom := switch b (sh.levelAt s) mask₀ (sh.levelAt (s+1)) mask₁ step hu
    (claim b (sh.levelAt (s+1)) mask₁ 0 (sh.levelAt (s+1)).μ).valid
      (atom.advance (actualEnd view st s auxWord) word fresh) = true ↔
      SwitchAfter b (sh.levelAt s) (sh.levelAt (s+1)) word (R00.kEnd view st (sh.levelAt s) s)
        (∑ i, auxWord i * R00.σ2End view st s i) (R00.runEnd view st s)
        (R00.FEnd view st (sh.levelAt s) s) fresh.1 fresh.2 := by
  dsimp only
  erw [claim_true]
  simp only [switch, DClaim, SwitchAfter, carry_eq]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  erw [M01.stageStart_holds (sh.levelAt (s+1)).μ (sh.levelAt (s+1)).K]
  rfl

/-- Instantiating the oracle word and joint challenge with a legacy transcript reproduces exactly
its next-stage DClaim for any view, prior state and decoded auxiliary word. -/
theorem output_iff (step : StepAdm (sh.levelAt s) (sh.levelAt (s+1)))
    (hu : (levelCode b (sh.levelAt (s+1))).U) :
    let mask₀ := stageMaskOf sh auxWord s (sh.levelAt s).μ
    let mask₁ := stageMaskOf sh auxWord (s+1) (sh.levelAt (s+1)).μ
    let atom := switch b (sh.levelAt s) mask₀ (sh.levelAt (s+1)) mask₁ step hu
    let word := fun (y : Fin (sh.levelAt (s+1)).n) (c : Fin (sh.levelAt (s+1)).m) => view.cell (switchIdx (ell p q) sh s) (y.val * (sh.levelAt (s+1)).m + c.val)
    (claim b (sh.levelAt (s+1)) mask₁ 0 (sh.levelAt (s+1)).μ).valid
      (atom.advance (actualEnd view st s auxWord) word (R00.swChal view s)) = true ↔
        R00.foldClaim view b (sh.levelAt (s+1)) (s+1) 0 (R00.switchStep view st b s) auxWord := by
  dsimp only
  rw [R00.switchClaim_iff_start M01.stageStart_holds]
  exact switch_valid b view st s auxWord step hu _ _

end Correspondence
end Zook.Char2.Capstone.FoldSwitch



namespace Zook.Char2.Capstone.FoldSwitch.Replay
open StageProgram IOPContract Zook.Char2.Bsm2 G06R2
variable {F : Type} [Field F] [DecidableEq F] [Fintype F] [CharP F 2]
    {p q : ℕ} {sh : Shape} (v : R00.TView F p q sh) (st : R00.StageIn F sh.K2) (s : ℕ)
    (aux : Fin sh.K2 → F) (b : CodeFam F)


def observed (j r : ℕ) : Frame F (sh.levelAt s) j r where
  oracle x i := R00.wordAt v st s j x.val i.val
  kernel c i := R00.kerAt v st s j c.val i.val
  coins := R00.thetaList v s j
  length := by simp [R00.thetaList]
  aux := ∑ i, aux i * st.σ2 i
  value := R00.runAt v st s j

theorem one (j r e : ℕ) (width : j+1+r=(sh.levelAt s).μ) (hu : (levelCode b (sh.levelAt s)).U)
    (hca : (levelCode b (sh.levelAt s)).CA (2^r) e) :
    (fold b (sh.levelAt s) (stageMaskOf sh aux s (sh.levelAt s).μ) width hu hca).advance (observed v st s aux j (r+1))
      (R00.foldMsg v s (j+1)) (R00.theta v s (j+1)) = observed v st s aux (j+1) r := by
  have hr : r = (sh.levelAt s).μ - (j+1) := by omega
  dsimp [fold, observed]
  congr 1
  · exact funext fun x =>
      (R00.foldN_eq_foldCols' (R00.theta v s (j+1)) _ j r hr (R00.wordAt v st s j x.val)).symm
  · have hh := R00.foldN_eq_foldCols' (R00.theta v s (j+1)) _ j r hr (R00.kerAt v st s j)
    exact funext fun c => funext fun i => (congrFun (congrFun hh c) i.val).symm
  · exact (R00.thetaList_succ v s j).symm


end Zook.Char2.Capstone.FoldSwitch.Replay
