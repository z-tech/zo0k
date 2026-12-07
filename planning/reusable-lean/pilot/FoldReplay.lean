import ZookSwitch

namespace Zook.Char2.Capstone.FoldSwitch.Replay
open StageProgram IOPContract Zook.Char2.Bsm2 G06R2
variable {F : Type} [Field F] [DecidableEq F] [Fintype F] [CharP F 2]
    {p q : ℕ} {sh : Shape} (v : R00.TView F p q sh) (st : R00.StageIn F sh.K2) (s : ℕ)
    (aux : Fin sh.K2 → F) (b : CodeFam F)


private noncomputable abbrev C (j : ℕ) := claim b (sh.levelAt s) (stageMaskOf sh aux s (sh.levelAt s).μ) j ((sh.levelAt s).μ-j)

/-- Reindex only the number of columns before the step. The equality of widths changes no message
or challenge, so the transcript is the actual pair extracted from the adversarial transcript. -/
private noncomputable def adapted {j a r e : ℕ} (ha : a = r+1) (width : j+1+r=(sh.levelAt s).μ)
    (hu : (levelCode b (sh.levelAt s)).U) (hca : (levelCode b (sh.levelAt s)).CA (2^r) e) :
    Block (claim b (sh.levelAt s) (stageMaskOf sh aux s (sh.levelAt s).μ) j a) (claim b (sh.levelAt s) (stageMaskOf sh aux s (sh.levelAt s).μ) (j+1) r) := by
  rw [ha]; exact .atom (fold b (sh.levelAt s) (stageMaskOf sh aux s (sh.levelAt s).μ) width hu hca)

private def pair {j a r e : ℕ} (ha : a = r+1) (width : j+1+r=(sh.levelAt s).μ)
    (hu : (levelCode b (sh.levelAt s)).U) (hca : (levelCode b (sh.levelAt s)).CA (2^r) e) :
    (adapted (sh := sh) s aux b ha width hu hca).Transcript := by
  subst a; exact (R00.foldMsg v s (j+1), R00.theta v s (j+1))

private theorem advance {j a r e : ℕ} (ha : a = r+1) (width : j+1+r=(sh.levelAt s).μ)
    (hu : (levelCode b (sh.levelAt s)).U) (hca : (levelCode b (sh.levelAt s)).CA (2^r) e) :
    (adapted (sh := sh) s aux b ha width hu hca).run (observed v st s aux j a)
      (pair v s aux b ha width hu hca) = observed v st s aux (j+1) r := by
  subst a; exact one v st s aux b _ _ _ width hu hca

private def tape {C : ℕ → Claim} : (n : ℕ) → (row : (j : Fin n) → Block (C j.val) (C (j.val+1))) →
    ((j : Fin n) → (row j).Transcript) → (Block.foreach C n row).Transcript
  | 0, _, _ => ()
  | n+1, row, t => (tape n (fun j => row j.castSucc) (fun j => t j.castSucc), t (Fin.last n))

private theorem runTape {C : ℕ → Claim} (state : (j : ℕ) → (C j).State) :
    ∀ (n : ℕ) (row : (j : Fin n) → Block (C j.val) (C (j.val+1))) (t : (j : Fin n) → (row j).Transcript),
      (∀ j, (row j).run (state j.val) (t j) = state (j.val+1)) →
      (Block.foreach C n row).run (state 0) (tape n row t) = state n
  | 0, _, _, _ => rfl
  | n+1, row, t, h => by
    change (row (Fin.last n)).run ((Block.foreach C n _).run (state 0) (tape n _ _)) _ = _
    rw [runTape state n _ _ (fun j => h j.castSucc)]
    exact h (Fin.last n)

noncomputable def block (n : ℕ) (hn : n ≤ (sh.levelAt s).μ) (e : ℕ → ℕ) (hu : (levelCode b (sh.levelAt s)).U)
    (hca : ∀ j : Fin n, (levelCode b (sh.levelAt s)).CA (2^((sh.levelAt s).μ-(j.val+1))) (e j.val)) :
    Block (C (sh:=sh) s aux b 0) (C (sh:=sh) s aux b n) :=
  Block.foreach _ n fun j => adapted (sh:=sh) s aux b (by have := j.isLt; omega) (by have := j.isLt; omega) hu (hca j)

noncomputable def transcript (n : ℕ) (hn : n ≤ (sh.levelAt s).μ) (e : ℕ → ℕ) (hu : (levelCode b (sh.levelAt s)).U)
    (hca : ∀ j : Fin n, (levelCode b (sh.levelAt s)).CA (2^((sh.levelAt s).μ-(j.val+1))) (e j.val)) :
    (block (sh:=sh) s aux b n hn e hu hca).Transcript :=
  tape n _ fun j => pair v s aux b (by have := j.isLt; omega) (by have := j.isLt; omega) hu (hca j)

theorem runPrefix (n : ℕ) (hn : n ≤ (sh.levelAt s).μ) (e : ℕ → ℕ) (hu : (levelCode b (sh.levelAt s)).U)
    (hca : ∀ j : Fin n, (levelCode b (sh.levelAt s)).CA (2^((sh.levelAt s).μ-(j.val+1))) (e j.val)) :
    (block (sh:=sh) s aux b n hn e hu hca).run (observed v st s aux 0 ((sh.levelAt s).μ-0))
      (transcript v s aux b n hn e hu hca) = observed v st s aux n ((sh.levelAt s).μ-n) := by
  apply runTape (C := C (sh:=sh) s aux b) (fun j => observed v st s aux j ((sh.levelAt s).μ-j))
  intro j
  apply advance

/-- Reindex the already-checked prefix by the equality μ−μ=0, as done by `level`. -/
private def finish {A : Claim} {D : ℕ → Claim} {r : ℕ} (hr : r=0) (xs : Block A (D r)) : Block A (D 0) :=
  Eq.mp (congrArg (fun d => Block A (D d)) hr) xs

private def finishTape {A : Claim} {D : ℕ → Claim} {r : ℕ} (hr : r=0) (xs : Block A (D r)) (t : xs.Transcript) :
    (finish hr xs).Transcript := by subst r; exact t

private theorem finishRun {A : Claim} {D : ℕ → Claim} {r : ℕ} (hr : r=0) (xs : Block A (D r)) (t : xs.Transcript)
    (input : A.State) (result : (r : ℕ) → (D r).State) (known : xs.run input t = result r) :
    (finish hr xs).run input (finishTape hr xs t) = result 0 := by subst r; exact known

section Entire
variable (e : ℕ → ℕ) (hu : (levelCode b (sh.levelAt s)).U)
    (hca : ∀ j : Fin (sh.levelAt s).μ, (levelCode b (sh.levelAt s)).CA (2^((sh.levelAt s).μ-(j.val+1))) (e j.val))
    (step : StepAdm (sh.levelAt s) (sh.levelAt (s+1))) (hu' : (levelCode b (sh.levelAt (s+1))).U)

private noncomputable abbrev full := block (sh:=sh) s aux b (sh.levelAt s).μ le_rfl e hu hca
private noncomputable abbrev ready := finish (D := claim b (sh.levelAt s) (stageMaskOf sh aux s (sh.levelAt s).μ) (sh.levelAt s).μ)
  (Nat.sub_self _) (full (sh:=sh) s aux b e hu hca)
private noncomputable abbrev tail := switch b (sh.levelAt s) (stageMaskOf sh aux s (sh.levelAt s).μ)
    (sh.levelAt (s+1)) (stageMaskOf sh aux (s+1) (sh.levelAt (s+1)).μ) step hu'
private noncomputable abbrev whole := level b (sh.levelAt s) (stageMaskOf sh aux s (sh.levelAt s).μ)
    (sh.levelAt (s+1)) (stageMaskOf sh aux (s+1) (sh.levelAt (s+1)).μ) e hu hca step hu'

private theorem whole_eq : whole (sh:=sh) s aux b e hu hca step hu' =
    .seq (ready (sh:=sh) s aux b e hu hca) (.atom (tail (sh:=sh) s aux b step hu')) := rfl

private def switchWord := fun (x : Fin (sh.levelAt (s+1)).n) (i : Fin (sh.levelAt (s+1)).m) =>
  v.cell (switchIdx (ell p q) sh s) (x.val*(sh.levelAt (s+1)).m+i.val)

noncomputable def levelTranscript : (whole (sh:=sh) s aux b e hu hca step hu').Transcript :=
  (finishTape (D := claim b (sh.levelAt s) (stageMaskOf sh aux s (sh.levelAt s).μ) (sh.levelAt s).μ)
    (Nat.sub_self _) (full (sh:=sh) s aux b e hu hca) (transcript v s aux b _ le_rfl e hu hca),
    (switchWord v s, R00.swChal v s))

/-- Running the exact compiled level, with both fold and switch messages from the arbitrary
transcript, yields the frozen next-stage claim. -/
theorem runLevel :
    (claim b (sh.levelAt (s+1)) (stageMaskOf sh aux (s+1) (sh.levelAt (s+1)).μ) 0 (sh.levelAt (s+1)).μ).valid
      ((whole (sh:=sh) s aux b e hu hca step hu').run (observed v st s aux 0 (sh.levelAt s).μ)
        (levelTranscript v s aux b e hu hca step hu')) = true ↔
      R00.foldClaim v b (sh.levelAt (s+1)) (s+1) 0 (R00.switchStep v st b s) aux := by
  let source := observed v st s aux 0 (sh.levelAt s).μ
  let tr := transcript v s aux b (sh.levelAt s).μ le_rfl e hu hca
  let D := claim b (sh.levelAt s) (stageMaskOf sh aux s (sh.levelAt s).μ) (sh.levelAt s).μ
  have result := finishRun (D := D) (Nat.sub_self _) (full (sh:=sh) s aux b e hu hca) tr source
    (fun r => observed v st s aux (sh.levelAt s).μ r) (runPrefix v st s aux b _ le_rfl e hu hca)
  change (claim b (sh.levelAt (s+1)) (stageMaskOf sh aux (s+1) (sh.levelAt (s+1)).μ) 0 (sh.levelAt (s+1)).μ).valid
    ((tail (sh:=sh) s aux b step hu').advance ((ready (sh:=sh) s aux b e hu hca).run source (finishTape (D:=D) _ _ tr))
    (switchWord v s) (R00.swChal v s)) = true ↔ _
  erw [result]
  let endState : Frame F (sh.levelAt s) (sh.levelAt s).μ 0 :=
    ⟨fun x _ => R00.FEnd v st (sh.levelAt s) s x, fun _ => R00.kEnd v st (sh.levelAt s) s,
     R00.thetaList v s (sh.levelAt s).μ, by simp [R00.thetaList], ∑ i, aux i * st.σ2 i, R00.runEnd v st s⟩
  have ident : observed v st s aux (sh.levelAt s).μ 0 = endState := by
    dsimp [observed, endState]
    congr 1
    · funext x i; have h : i = 0 := Fin.eq_zero i; rw [h]; rfl
    · funext i; have h : i = 0 := Fin.eq_zero i; rw [h]; rfl
  rw [ident]
  exact FoldSwitch.output_iff b v st s aux step hu'

end Entire
end Zook.Char2.Capstone.FoldSwitch.Replay
#print axioms Zook.Char2.Capstone.FoldSwitch.Replay.runPrefix
#print axioms Zook.Char2.Capstone.FoldSwitch.Replay.runLevel
