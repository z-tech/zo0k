import Bizook.Capstone.TargetsRev2

/-!
# G06 review — slot-free char-2 targets that elaborate WITHOUT `[CharP F 2]` are false in odd
characteristic (same defect class as the coordinator's RS.C01 finding)

`SigDump.out` shows that the section variable `[CharP F 2]` was dropped from every target whose body
does not syntactically need it. For slot-free algebraic targets (no `Params`/`mkModel`/`LeafCert` in
the signature) nothing else can supply characteristic two, and several of them are characteristic-2
identities. Kernel-checked counterexamples:

* `R05.front` / `R05.Target` over `ZMod 3` (G06's own negative control, `TargetsRev2.lean` l.2047,
  shows `¬ R05.front (F := ZMod 3)`; the TARGET `R05.Target` has the same signature);
* `M01.sm1` / `M01.Target` over `ZMod 3` (μ = 1, tail coin 1);
* `R06.foldRoot` / `R06.Target` over `ZMod 5` (μ = 1: all 5 challenges pass a false claim).

The other members of the class (R01.resTable, R03.sumQ, R07.I4/I5/comp, R08.lam/eta, M01.stageStart/
sm23/frontA1, C05.switchIff, C06.fold) are argued in `REVIEW.md` §6 (paper).

Run: `lake env lean evidence/G06_review/lean/CharTwoMissing.lean`
-/

open IOPContract Bizook.Bsm2 G06R2

namespace G06Review.CharTwo

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- R05: the target itself (not only its `front` conjunct) is false over `ZMod 3`. -/
theorem R05_target_false_char3 : ¬ R05.Target (F := ZMod 3) := by
  intro h
  have : R05.front (F := ZMod 3) := h.1
  revert this
  unfold R05.front R05.frontHat frontStep
  decide

/-- M01.sm1 (SM1, "sum zero for every coin value") is false over `ZMod 3`. -/
theorem M01_sm1_false_char3 : ¬ M01.sm1 (F := ZMod 3) := by
  intro h
  have h1 := h 1 (fun i => if i.val = 1 then 1 else 0)
  revert h1
  unfold Mstage stageX stageTail stageUni coin suffixProd
  decide

theorem M01_target_false_char3 : ¬ M01.Target (F := ZMod 3) := fun h => M01_sm1_false_char3 h.1

/-- R06.foldRoot (≤ 2 roots) is false over `ZMod 5`: with `v = k = (0,1)`, `M = 0`, `c' = 0`,
`PS_0 = 1 ≠ run = 4`, but `PS_1(fold θ) = θ² = foldStep 4 (0,1) θ` for EVERY `θ`. -/
theorem R06_foldRoot_false_char5 : ¬ R06.foldRoot (F := ZMod 5) 1 0 0 1 := by
  intro h
  let v : Fin (2 ^ (0 + 1)) → Fin 1 → ZMod 5 := fun b _ => if b.val = 0 then 0 else 1
  have hall : ∀ θ : ZMod 5,
      PS 1 (0 + 1) 0 1 (foldCols θ v) (foldCols θ v) (fun _ => 0) ([] ++ [θ]) 0 =
        foldStep 4 ((0 : ZMod 5), (1 : ZMod 5)) θ := by
    unfold PS foldCols foldOnce foldStep Mstage stageX stageTail stageUni coin suffixProd
    decide
  have hne : PS 1 0 (0 + 1) 1 v v (fun _ => 0) [] 0 ≠ 4 := by
    unfold PS Mstage stageX stageTail stageUni coin suffixProd
    decide
  have hc := h rfl v v (fun _ => 0) [] 0 4 (0, 1) rfl hne
  rw [Finset.filter_true_of_mem (fun θ _ => hall θ)] at hc
  exact absurd hc (by decide)

theorem R06_target_false_char5 : ¬ R06.Target (F := ZMod 5) :=
  fun h => R06_foldRoot_false_char5 (h.2.2 1 0 0 1)

end G06Review.CharTwo

#print axioms G06Review.CharTwo.R05_target_false_char3
#print axioms G06Review.CharTwo.M01_target_false_char3
#print axioms G06Review.CharTwo.R06_target_false_char5
