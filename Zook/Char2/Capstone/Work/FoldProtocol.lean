import IOPKnowledge.Stages
import Zook.Char2.Capstone.Work.C06
import Zook.Char2.Capstone.Work.R00
import Zook.Char2.Capstone.Work.M01

namespace Zook.Char2.Capstone.FoldSwitch
open IOPContract StageProgram Zook.Char2.Bsm2 G06R2
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

structure Frame (F : Type) (l : LevelShape) (j r : ℕ) where
  oracle : Fin l.n → Fin (2^r) → F
  kernel : Fin (2^r) → Fin l.K → F
  coins : List F
  length : coins.length = j
  aux : F
  value : F

open Classical in
noncomputable def claim (b : CodeFam F) (l : LevelShape) (mask : Fin (2*l.μ+1) → F) (j r : ℕ) : Claim :=
  ⟨Frame F l j r, fun f => decide (DClaim b l j r f.oracle f.kernel mask f.coins f.aux f.value)⟩

omit [Fintype F] in
private theorem claim_true (b : CodeFam F) (l : LevelShape) (mask : Fin (2*l.μ+1) → F) {j r : ℕ} (f : Frame F l j r) :
    (claim b l mask j r).valid f = true ↔ DClaim b l j r f.oracle f.kernel mask f.coins f.aux f.value := by
  simp only [claim, decide_eq_true_eq]

variable (b : CodeFam F) (l : LevelShape) (mask : Fin (2*l.μ+1) → F)

open Classical in
/-- the mask-free level-start claim `⟨v, k⟩ + c = run` (before the level's mask-sum round) -/
noncomputable def start : Claim :=
  ⟨Frame F l 0 l.μ, fun f => decide (∃ v, Close b l.n l.K (2^l.μ) l.rad v f.oracle ∧
    (∑ c, ∑ i, v c i * f.kernel c i) + f.aux = f.value)⟩

/-- the batched level-start claim in explicit form (`M01.stageStart`) -/
theorem batched_iff (f : Frame F l 0 l.μ) (μ ε : F) :
    DClaim b l 0 l.μ f.oracle (fun c i => ε * f.kernel c i) mask [] (ε * f.aux) (μ + ε * f.value) ↔
      ∃ v, Close b l.n l.K (2^l.μ) l.rad v f.oracle ∧
        ε * ((∑ c, ∑ i, v c i * f.kernel c i) + f.aux) + stageObsMu l.μ mask = μ + ε * f.value := by
  simp only [DClaim]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  have hs : ∑ c, ∑ i, v c i * (ε * f.kernel c i) = ε * ∑ c, ∑ i, v c i * f.kernel c i := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [M01.stageStart_holds, hs]
  constructor <;> intro h <;> linear_combination h

/-- the mask-sum round: the prover sends `µ̃`, the verifier draws `ε`; the claim becomes
`µ̃ + ε·run` on the kernel `ε·k` and the scalar `ε·c` (premise U: at most one `ε` is bad) -/
noncomputable def batch (hu : (levelCode b l).U) : Reduction (start b l) (claim b l mask 0 l.μ) where
  Msg := F
  Rand := F
  finite := inferInstance
  advance f μ ε := ⟨f.oracle, fun c i => ε * f.kernel c i, [], rfl, ε * f.aux, μ + ε * f.value⟩
  error := 1 / (Fintype.card F : ℚ)
  nonneg := by positivity
  sound f μ invalid := by
    have form (ε : F) (h : _) := (batched_iff b l mask f μ ε).mp ((claim_true b l mask
      (⟨f.oracle, fun c i => ε * f.kernel c i, [], rfl, ε * f.aux, μ + ε * f.value⟩ : Frame F l 0 l.μ)).mp h)
    have bound := R06.prob_le_of_card (fun ε : F => (claim b l mask 0 l.μ).valid
      ⟨f.oracle, fun c i => ε * f.kernel c i, [], rfl, ε * f.aux, μ + ε * f.value⟩) 1
      (Finset.card_le_one.mpr fun a ha a' ha' =>
        R00.batch_unique Zook.Char2.Capstone.C02.decSpecOfU b l hu f.oracle f.kernel f.aux f.value _ μ
          (by simpa [start] using invalid) (form a (Finset.mem_filter.mp ha).2) (form a' (Finset.mem_filter.mp ha').2))
    rwa [Nat.cast_one] at bound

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

variable (l' : LevelShape)

noncomputable def switch (step : StepAdm l l') (hu : (levelCode b l').U) :
    Reduction (claim b l mask l.μ 0) (start b l') where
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
    simp only [start, decide_eq_true_eq] at acc
    exact decide_eq_true acc

/-- The shared claim between the final encoded fold and the padded switch is literal. -/
noncomputable def lastFoldSwitch {j e : ℕ} (width : j+1 = l.μ) (hu : (levelCode b l).U)
    (hca : (levelCode b l).CA 1 e) (step : StepAdm l l') (hu' : (levelCode b l').U) :
    Block (claim b l mask j 1) (start b l') :=
  .seq (.atom (fold b l mask (r := 0) (by omega) hu hca))
    (width.symm ▸ Block.atom (switch b l mask l' step hu'))

/-- The mask-sum round, all μ encoded folds, then the padded switch. -/
noncomputable def level (e : ℕ → ℕ) (hu : (levelCode b l).U)
    (hca : ∀ j : Fin l.μ, (levelCode b l).CA (2^(l.μ - (j.val+1))) (e j.val))
    (step : StepAdm l l') (hu' : (levelCode b l').U) :
    Block (start b l) (start b l') := by
  let C := fun j => claim b l mask j (l.μ-j)
  have rows (j : Fin l.μ) : Block (C j.val) (C (j.val+1)) := by
    dsimp only [C]
    have hi := j.isLt
    rw [show l.μ - j.val = (l.μ - (j.val+1))+1 by omega]
    exact .atom (fold b l mask (by omega) hu (hca j))
  have folds : Block (claim b l mask 0 l.μ) (claim b l mask l.μ 0) := by
    simpa only [C, Nat.sub_zero, Nat.sub_self] using Block.foreach C l.μ rows
  exact .seq (.atom (batch b l mask hu)) (.seq folds (.atom (switch b l mask l' step hu')))

theorem level_certified (e : ℕ → ℕ) (hu : (levelCode b l).U)
    (hca : ∀ j : Fin l.μ, (levelCode b l).CA (2^(l.μ-(j.val+1))) (e j.val))
    (step : StepAdm l l') (hu' : (levelCode b l').U) :
    (level b l mask l' e hu hca step hu').Certified := Block.certified _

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

/-- the level-start frame of a stage input, before the level's mask-sum round -/
def startFrame : Frame F (sh.levelAt s) 0 (sh.levelAt s).μ where
  oracle y c := st.word y.val c.val
  kernel c i := st.ker c.val i.val
  coins := []
  length := rfl
  aux := ∑ i, auxWord i * st.σ2 i
  value := st.run

theorem start_iff :
    (start b (sh.levelAt s)).valid (startFrame st s auxWord) = true ↔ R00.startClaim b (sh.levelAt s) st auxWord := by
  simp only [start, decide_eq_true_eq]; rfl

/-- the mask-sum round with the transcript's `(µ̃_s, ε_s)` produces the R00 batched claim -/
theorem batch_iff (hu : (levelCode b (sh.levelAt s)).U) :
    (claim b (sh.levelAt s) (stageMaskOf sh auxWord s (sh.levelAt s).μ) 0 (sh.levelAt s).μ).valid
      ((batch b _ _ hu).advance (startFrame st s auxWord) (R00.muS view s : F) (R00.epsS view s : F)) = true ↔
      R00.foldClaim view b (sh.levelAt s) s 0 (R00.batchStep view s st) auxWord := by
  rw [R00.batch_iff M01.stageStart_holds b view s (sh.levelAt s) st auxWord]
  exact (claim_true b _ _ _).trans (batched_iff b (sh.levelAt s) (stageMaskOf sh auxWord s (sh.levelAt s).μ)
    (startFrame st s auxWord) (R00.muS view s) (R00.epsS view s))

/-- The scalar crossing the boundary is precisely the frozen update applied to the auxiliary word. -/
theorem carry_eq :
    carry (sh.levelAt s) (stageMaskOf sh auxWord s (sh.levelAt s).μ) (actualEnd view st s auxWord) =
      ∑ i, auxWord i * R00.σ2End view st s i :=
  R00.boundary_value M01.maskCoeffEq_holds view s st auxWord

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
    let atom := switch b (sh.levelAt s) (stageMaskOf sh auxWord s (sh.levelAt s).μ) (sh.levelAt (s+1)) step hu
    (start b (sh.levelAt (s+1))).valid (atom.advance (actualEnd view st s auxWord) word fresh) = true ↔
      SwitchAfter b (sh.levelAt s) (sh.levelAt (s+1)) word (R00.kEnd view st (sh.levelAt s) s)
        (∑ i, auxWord i * R00.σ2End view st s i) (R00.runEnd view st s)
        (R00.FEnd view st (sh.levelAt s) s) fresh.1 fresh.2 := by
  simp only [start, switch, SwitchAfter, decide_eq_true_eq, carry_eq]
  rfl

/-- Instantiating the oracle word and joint challenge with a legacy transcript reproduces exactly
the mask-free start claim of the next level for any view, prior state and decoded auxiliary word. -/
theorem output_iff (step : StepAdm (sh.levelAt s) (sh.levelAt (s+1)))
    (hu : (levelCode b (sh.levelAt (s+1))).U) :
    let atom := switch b (sh.levelAt s) (stageMaskOf sh auxWord s (sh.levelAt s).μ) (sh.levelAt (s+1)) step hu
    let word := fun (y : Fin (sh.levelAt (s+1)).n) (c : Fin (sh.levelAt (s+1)).m) => view.cell (switchIdx (ell p q) sh s) (y.val * (sh.levelAt (s+1)).m + c.val)
    (start b (sh.levelAt (s+1))).valid (atom.advance (actualEnd view st s auxWord) word (R00.swChal view s)) = true ↔
        R00.startClaim b (sh.levelAt (s+1)) (R00.switchStep view st b s) auxWord :=
  (switch_valid b view st s auxWord step hu _ _).trans (R00.switchClaim_iff_start b view s st auxWord).symm

end Correspondence
end Zook.Char2.Capstone.FoldSwitch



namespace Zook.Char2.Capstone.FoldSwitch.Replay
open StageProgram IOPContract Zook.Char2.Bsm2 G06R2
variable {F : Type} [Field F] [DecidableEq F] [Fintype F]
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
