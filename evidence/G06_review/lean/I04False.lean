import Bizook.Capstone.TargetsRev2

/-!
# G06 review — `I04.agree` is FALSE as stated (missing premises DC / U)

G06.md §5 lists `I04`'s hypotheses as "DC (C07), U (C02), F04.radDC", but the Lean target
`G06R2.I04.agree P b decCol prover verifier` has NO premise. `decCol` is the C07 slot, which in the
generic H00 is a universally quantified decoder constrained only by the premise `C07.DC`.

Counterexample (all data explicit, field `ZMod 2`):
* shape `shR0`: one level, `μ = 0` (one column), body 4, κ 1, carried 1, `n = K = 6`, `rad = 0`;
  `Adm 1 1 shR0` holds (`decide`);
* code family `idCode` (`gen x i = [x = i]`): at level 0 it is the identity code, and it satisfies
  the generic hypothesis `U` (proved below), so the failure is NOT a failure of U;
* decoder `decNone := fun _ => none` (violates DC);
* proof sequence `pf := fun _ _ => 1`: its first word is the codeword of the all-ones message, so
  the analysis decoder returns `some 1`, and `wpart` of it is `1`;
* `E_B` returns the default `0`.

Run: `lake env lean evidence/G06_review/lean/I04False.lean`
-/

open IOPContract Bizook.Bsm2 G06R2

namespace G06Review.I04False

abbrev F2 := ZMod 2

def shR0 : Shape where
  levels := [{ μ := 0, body := 4, κ := 1, carried := 1, n := 6, rad := 0, t := 1 }]
  aux := { κ2 := 1, n2 := 8, rad2 := 0, t2 := 1 }

theorem shR0_adm : ShapeAdm 5 shR0 := by decide

/-- identity-like code family: `gen n K x i = [x = i]` -/
def idCode : CodeFam F2 := fun _ _ x i => if (x : ℕ) = (i : ℕ) then 1 else 0

def paramsR0 : Params F2 1 1 where
  shape := shR0
  adm := ⟨by norm_num, by rw [N1_one_one]; exact shR0_adm⟩
  code := idCode
  terminalOK := by decide
  knowledgeBudget := 1 / 2

abbrev l0 : LevelShape := paramsR0.shape.level0

theorem l0_n : (l0.n : ℕ) = 6 := rfl
theorem l0_K : l0.K = 6 := rfl
theorem l0_m : l0.m = 1 := rfl

def decNone : ColDecoder F2 l0.n l0.K := fun _ => none
def prover0 : ProverFn F2 1 1 paramsR0.shape := fun _ _ _ _ _ _ => 0
def verifier0 : QueryFn F2 1 1 paramsR0.shape := fun _ _ => .done true

/-- the identity code evaluates a message at row `x` to its `x`-th coefficient -/
theorem encInter_id {m : ℕ} (v : Fin m → Fin l0.K → F2) (x : Fin l0.n) (c : Fin m) :
    encInter paramsR0.code l0.n l0.K m v x c =
      v c ⟨x.val, by have := x.isLt; simpa [l0_K, l0_n] using this⟩ := by
  show (∑ j : Fin l0.K, v c j * idCode l0.n l0.K x j) = _
  rw [Finset.sum_eq_single ⟨x.val, by have := x.isLt; simpa [l0_K, l0_n] using this⟩]
  · simp [idCode]
  · intro j _ hj
    have : (x : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
    simp [idCode, this]
  · simp

/-- the level-0 code satisfies the generic hypothesis `U` (so only DC is missing) -/
theorem idCode_U : (levelCode paramsR0.code l0).U := by
  intro w v v' hne
  show 2 * 0 < disagreeRows (encInter paramsR0.code l0.n l0.K w v) (encInter paramsR0.code l0.n l0.K w v')
  obtain ⟨c, i, hci⟩ : ∃ c i, v c i ≠ v' c i := by
    by_contra h
    push Not at h
    exact hne (funext fun c => funext fun i => h c i)
  apply Finset.card_pos.mpr
  refine ⟨⟨i.val, by exact i.isLt⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨c, fun heq => hci ?_⟩
  have e1 := encInter_id (m := w) v ⟨i.val, by exact i.isLt⟩ c
  have e2 := encInter_id (m := w) v' ⟨i.val, by exact i.isLt⟩ c
  exact e1.symm.trans (heq.trans e2)

theorem decAll_none (y : Fin l0.n → Fin l0.m → F2) : decAll decNone y = none := by
  unfold decAll
  rw [dif_neg]
  intro h
  have := h ⟨0, by decide⟩
  simp [decNone] at this

/-- every column of every word is decoded to `none`, so `E_B` returns the default `0` -/
theorem EB_zero (x : Fin 1 → F2) (pf : Proofs F2 1 1 paramsR0.shape) :
    EB paramsR0.code decNone prover0 verifier0 x pf () = 0 := by
  simp only [EB, firstMessageExtractor, DB, extractCore]
  rw [decAll_none]

/-- the all-ones proof: its first word is the all-ones `6 × 1` word -/
def pfOnes : Proofs F2 1 1 paramsR0.shape := fun _ _ => 1

theorem firstWord_ones : firstWord 1 1 paramsR0.shape pfOnes = fun _ _ => 1 := by
  funext x c
  simp [firstWord, unflatten, pfOnes]

theorem close_iff_ones (v : Fin l0.m → Fin l0.K → F2) :
    Close paramsR0.code l0.n l0.K l0.m l0.rad v (fun _ _ => 1) ↔ v = fun _ _ => 1 := by
  constructor
  · intro h
    have h0 : disagreeRows (encInter paramsR0.code l0.n l0.K l0.m v) (fun _ _ => (1 : F2)) = 0 :=
      Nat.le_zero.mp h
    simp only [disagreeRows, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
      true_implies, not_exists, not_not] at h0
    funext c i
    have := @h0 ⟨i.val, by exact i.isLt⟩ c
    rw [encInter_id] at this
    simpa using this
  · rintro rfl
    show disagreeRows _ _ ≤ 0
    simp only [disagreeRows, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Finset.mem_univ, true_implies, not_exists, not_not]
    intro x c
    rw [encInter_id]

theorem decSpec_ones :
    decSpec paramsR0.code l0.n l0.K l0.m l0.rad (fun _ _ => 1) = some (fun _ _ => 1) := by
  have hEU : ∃! v, Close paramsR0.code l0.n l0.K l0.m l0.rad v (fun _ _ => 1) :=
    ⟨fun _ _ => 1, (close_iff_ones _).mpr rfl, fun v hv => (close_iff_ones v).mp hv⟩
  unfold decSpec
  rw [dif_pos hEU]
  exact congrArg some ((close_iff_ones _).mp hEU.exists.choose_spec)

/-- **`I04.agree` is false** at an admissible `Params` whose level-0 code satisfies `U`. -/
theorem I04_agree_false : ¬ I04.agree paramsR0 paramsR0.code decNone prover0 verifier0 := by
  intro h
  have h1 := congrFun (h 0 pfOnes ()) ⟨0, by decide⟩
  rw [EB_zero] at h1
  have hfw : firstWord 1 1 paramsR0.shape pfOnes = fun _ _ => 1 := firstWord_ones
  rw [hfw, decSpec_ones] at h1
  simp only [Option.elim, wpart, msgCell] at h1
  revert h1
  decide

/-- hence `I04.Target` (and anything implying it) is unprovable for a generic decoder slot -/
theorem I04_target_false : ¬ I04.Target paramsR0 paramsR0.code decNone prover0 verifier0 :=
  fun h => I04_agree_false h.1

end G06Review.I04False

#print axioms G06Review.I04False.idCode_U
#print axioms G06Review.I04False.I04_target_false
