import Zook.Char2.Capstone.TargetsRev2

/-!
# I02: transcript rounds and challenge indices (Interfaces REVISION 2)

Proves the FROZEN target `G06R2.I02.Target` (`Zook.Char2/Capstone/TargetsRev2.lean`) for EVERY
`p q : ℕ`, every `sh : Shape` and every challenge alphabet `F : Type`:

* `frontKinds`  rounds `1 … ℓ+4` are `commitW1, maskSum, front 1 … front ℓ, commitW2, gadget`;
* `foldKinds`   round `foldIdx ℓ sh s j` is `fold s j` (`s < S`, `1 ≤ j ≤ μ_s`);
* `switchKinds` round `switchIdx ℓ sh s` is the `s → s+1` switch (`s + 1 < S`);
* `endKinds`    rounds `k-1`, `k` are the blinders and terminal rounds;
* `partition`   every actual round `1 ≤ r ≤ k` is front, a fold, a switch, blinders or terminal;
* `order`       INV-3 as index inequalities;
* `chalLaws`    the actual challenge type of every round with a field view IS `F` (`Equiv.refl`),
                and of every switch round IS `QueryTuple t n × F^t`.

The `ℓ`-generic index lemmas (`roundKind_*`, `partition_all`, …) hold for arbitrary `ℓ`; the target
instantiates them at `ℓ = ell p q`.  Out-of-range behaviour is total by construction of the frozen
`roundKind` (round `0` and rounds `> k` are `.barrier`); `roundKind_zero` and
`roundKind_gt_length` record this.

Only the frozen interface definitions are used; Mathlib/core list lemmas only (no z-lean, no
ArkLib protocol layer).
-/

open Zook.Char2.Bsm2

namespace Zook.Char2.Capstone.I02

open G06R2

/-! ## Stage offsets -/

/-- `Σ_{i < s} (μ_i + 1)`: the number of back rounds before stage `s` (folds plus one switch per
completed stage).  `stageBase ℓ sh s = ℓ + 4 + pre sh.levels s` holds by `rfl`. -/
def pre (ls : List LevelShape) (s : ℕ) : ℕ := ((ls.take s).map (fun l => l.μ + 1)).sum

@[simp] theorem pre_zero (ls : List LevelShape) : pre ls 0 = 0 := by simp [pre]

@[simp] theorem pre_cons_succ (l : LevelShape) (ls : List LevelShape) (s : ℕ) :
    pre (l :: ls) (s + 1) = l.μ + 1 + pre ls s := by
  simp [pre, List.take_succ_cons]

theorem stageBase_eq (ℓ : ℕ) (sh : Shape) (s : ℕ) : stageBase ℓ sh s = ℓ + 4 + pre sh.levels s :=
  rfl

/-- `pre` increases by `μ_s + 1` across an existing stage `s`. -/
theorem pre_succ : ∀ (ls : List LevelShape) (s : ℕ), s < ls.length →
    pre ls (s + 1) = pre ls s + (ls.getD s default).μ + 1
  | [], _, h => absurd h (by simp)
  | l :: _, 0, _ => by simp
  | l :: ls, s + 1, h => by
    have ih := pre_succ ls s (by simpa using h)
    rw [pre_cons_succ, pre_cons_succ, ih]
    simp
    omega

theorem stageBase_succ (ℓ : ℕ) (sh : Shape) (s : ℕ) (h : s < sh.S) :
    stageBase ℓ sh (s + 1) = stageBase ℓ sh s + (sh.levelAt s).μ + 1 := by
  rw [stageBase_eq, stageBase_eq, pre_succ _ _ h]
  simp [Shape.levelAt]
  omega

theorem pre_mono : ∀ (ls : List LevelShape) (a b : ℕ), a ≤ b → pre ls a ≤ pre ls b
  | [], _, _, _ => by simp [pre]
  | _ :: _, 0, _, _ => by simp
  | _ :: _, _ + 1, 0, h => absurd h (by omega)
  | l :: ls, a + 1, b + 1, h => by
    rw [pre_cons_succ, pre_cons_succ]
    have := pre_mono ls a b (by omega)
    omega

theorem pre_length : ∀ ls : List LevelShape, pre ls ls.length = (ls.map LevelShape.μ).sum + ls.length
  | [] => by simp
  | l :: ls => by
    rw [List.length_cons, pre_cons_succ, pre_length ls]
    simp
    omega

/-! ## Positions inside `backRounds` -/

/-- fold `j+1` of stage `i` sits at back position `pre ls i + j`. -/
theorem back_fold : ∀ (ls : List LevelShape) (s0 i j : ℕ), i < ls.length →
    j < (ls.getD i default).μ → (backRounds s0 ls)[pre ls i + j]? = some (.fold (s0 + i) (j + 1))
  | [], _, _, _, h, _ => absurd h (by simp)
  | [l], s0, i, j, hi, hj => by
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp at hj
    simp [backRounds, foldsOf, hj]
  | l :: l' :: rest, s0, 0, j, _, hj => by
    simp at hj
    have e : backRounds s0 (l :: l' :: rest) =
        foldsOf s0 l.μ ++ ([.switch s0 (l'.n * l'.m) l.t l.n] ++ backRounds (s0 + 1) (l' :: rest)) := by
      simp [backRounds]
    rw [e, pre_zero, Nat.zero_add, List.getElem?_append_left (by simpa [foldsOf] using hj)]
    simp [foldsOf, hj]
  | l :: l' :: rest, s0, i + 1, j, hi, hj => by
    have ih := back_fold (l' :: rest) (s0 + 1) i j (by simpa using hi) (by simpa using hj)
    have e : backRounds s0 (l :: l' :: rest) =
        (foldsOf s0 l.μ ++ [.switch s0 (l'.n * l'.m) l.t l.n]) ++ backRounds (s0 + 1) (l' :: rest) :=
      rfl
    have hlen : (foldsOf s0 l.μ ++ [RoundKind.switch s0 (l'.n * l'.m) l.t l.n]).length = l.μ + 1 := by
      simp [foldsOf]
    rw [e, pre_cons_succ, List.getElem?_append_right (by omega), hlen]
    have : l.μ + 1 + pre (l' :: rest) i + j - (l.μ + 1) = pre (l' :: rest) i + j := by omega
    rw [this, ih]
    congr 2
    omega

/-- the switch `i → i+1` sits at back position `pre ls i + μ_i`. -/
theorem back_switch : ∀ (ls : List LevelShape) (s0 i : ℕ), i + 1 < ls.length →
    (backRounds s0 ls)[pre ls i + (ls.getD i default).μ]? =
      some (.switch (s0 + i) ((ls.getD (i + 1) default).n * (ls.getD (i + 1) default).m)
        (ls.getD i default).t (ls.getD i default).n)
  | [], _, _, h => absurd h (by simp)
  | [_], _, i, h => absurd h (by simp)
  | l :: l' :: rest, s0, 0, _ => by
    have e : backRounds s0 (l :: l' :: rest) =
        (foldsOf s0 l.μ ++ [.switch s0 (l'.n * l'.m) l.t l.n]) ++ backRounds (s0 + 1) (l' :: rest) :=
      rfl
    have hlen : (foldsOf s0 l.μ ++ [RoundKind.switch s0 (l'.n * l'.m) l.t l.n]).length = l.μ + 1 := by
      simp [foldsOf]
    rw [e, List.getElem?_append_left (by simp [hlen])]
    simp [foldsOf]
  | l :: l' :: rest, s0, i + 1, hi => by
    have ih := back_switch (l' :: rest) (s0 + 1) i (by simpa using hi)
    have e : backRounds s0 (l :: l' :: rest) =
        (foldsOf s0 l.μ ++ [.switch s0 (l'.n * l'.m) l.t l.n]) ++ backRounds (s0 + 1) (l' :: rest) :=
      rfl
    have hlen : (foldsOf s0 l.μ ++ [RoundKind.switch s0 (l'.n * l'.m) l.t l.n]).length = l.μ + 1 := by
      simp [foldsOf]
    rw [e, pre_cons_succ, List.getElem?_append_right (by omega), hlen]
    have : l.μ + 1 + pre (l' :: rest) i + ((l :: l' :: rest).getD (i + 1) default).μ - (l.μ + 1) =
        pre (l' :: rest) i + ((l' :: rest).getD i default).μ := by
      rw [List.getD_cons_succ]; omega
    rw [this, ih]
    simp only [List.getD_cons_succ]
    congr 2
    omega

/-- every back position is a fold or a switch position. -/
theorem back_cover : ∀ (ls : List LevelShape) (s0 k : ℕ), k < (backRounds s0 ls).length →
    (∃ i j, i < ls.length ∧ j < (ls.getD i default).μ ∧ k = pre ls i + j) ∨
      (∃ i, i + 1 < ls.length ∧ k = pre ls i + (ls.getD i default).μ)
  | [], _, _, h => absurd h (by simp [backRounds])
  | [l], s0, k, h => by
    left
    refine ⟨0, k, by simp, ?_, by simp⟩
    simpa [backRounds, foldsOf] using h
  | l :: l' :: rest, s0, k, h => by
    have e : backRounds s0 (l :: l' :: rest) =
        (foldsOf s0 l.μ ++ [.switch s0 (l'.n * l'.m) l.t l.n]) ++ backRounds (s0 + 1) (l' :: rest) :=
      rfl
    rw [e, List.length_append] at h
    simp only [List.length_append, foldsOf, List.length_map, List.length_range,
      List.length_singleton] at h
    rcases Nat.lt_or_ge k l.μ with hk | hk
    · left; exact ⟨0, k, by simp, by simpa using hk, by simp⟩
    rcases Nat.eq_or_lt_of_le hk with hk | hk
    · right; exact ⟨0, by simp, by simp [hk]⟩
    rcases back_cover (l' :: rest) (s0 + 1) (k - (l.μ + 1)) (by omega) with
      ⟨i, j, hi, hj, hk'⟩ | ⟨i, hi, hk'⟩
    · left
      refine ⟨i + 1, j, by simpa using hi, by simpa using hj, ?_⟩
      rw [pre_cons_succ]; omega
    · right
      refine ⟨i + 1, by simpa using hi, ?_⟩
      rw [pre_cons_succ]; simp only [List.getD_cons_succ]; omega

/-! ## Positions inside `schedule` -/

section Sched
variable (ℓ : ℕ) (sh : Shape)

/-- the front block of the schedule -/
abbrev front : List RoundKind := frontRounds (sh.level0.n * sh.level0.m) ℓ sh.aux.n2

/-- the back block of the schedule -/
abbrev back : List RoundKind := backRounds 0 sh.levels

theorem schedule_eq : schedule ℓ sh = (front ℓ sh ++ back sh) ++
    [.blinders (sh.last.n + sh.aux.n2 + 1),
     .terminal (sh.NS + sh.K2) sh.last.t sh.last.n sh.aux.t2 sh.aux.n2] := rfl

theorem length_schedule_eq : (schedule ℓ sh).length = ℓ + 4 + (back sh).length + 2 := by
  rw [schedule_eq]; simp [length_frontRounds]; omega

theorem roundKind_succ (r : ℕ) : roundKind ℓ sh (r + 1) = (schedule ℓ sh).getD r .barrier := rfl

theorem roundKind_of_getElem? {r : ℕ} {k : RoundKind} (h : (schedule ℓ sh)[r]? = some k) :
    roundKind ℓ sh (r + 1) = k := by
  rw [roundKind_succ, List.getD_eq_getElem?_getD, h, Option.getD_some]

/-- out-of-range (low): round `0` is the barrier -/
theorem roundKind_zero : roundKind ℓ sh 0 = .barrier := rfl

/-- out-of-range (high): every round past `k` is the barrier -/
theorem roundKind_gt_length {r : ℕ} (h : (schedule ℓ sh).length < r) :
    roundKind ℓ sh r = .barrier := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [roundKind_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

/-- a back position `k` is schedule position `ℓ + 4 + k` (round `ℓ + 5 + k`) -/
theorem schedule_back {k : ℕ} {x : RoundKind} (h : (back sh)[k]? = some x) :
    (schedule ℓ sh)[ℓ + 4 + k]? = some x := by
  have hk : k < (back sh).length := (List.getElem?_eq_some_iff.mp h).1
  rw [schedule_eq, List.getElem?_append_left (by simp [length_frontRounds]; omega),
    List.getElem?_append_right (by simp [length_frontRounds])]
  simpa [length_frontRounds] using h

theorem schedule_front {r : ℕ} (h : r < ℓ + 4) : (schedule ℓ sh)[r]? = (front ℓ sh)[r]? := by
  rw [schedule_eq, List.getElem?_append_left (by simp [length_frontRounds]; omega),
    List.getElem?_append_left (by simp [length_frontRounds]; omega)]

/-! ### Kinds -/

theorem roundKind_two : roundKind ℓ sh 2 = .maskSum := by
  apply roundKind_of_getElem?
  rw [schedule_front _ _ (by omega)]
  simp [frontRounds]

theorem roundKind_front {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ ℓ) : roundKind ℓ sh (2 + j) = .front j := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [show 2 + (j + 1) = (j + 2) + 1 by omega]
  apply roundKind_of_getElem?
  rw [schedule_front _ _ (by omega)]
  simp only [front, frontRounds]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
  simp
  exact List.getElem?_range (by omega)

theorem roundKind_commitW2 : roundKind ℓ sh (ℓ + 3) = .commitW2 sh.n2 := by
  rw [show ℓ + 3 = (ℓ + 2) + 1 by omega]
  apply roundKind_of_getElem?
  rw [schedule_front _ _ (by omega)]
  simp only [front, frontRounds]
  rw [List.getElem?_append_right (by simp)]
  simp [Shape.n2]

theorem roundKind_gadget : roundKind ℓ sh (ℓ + 4) = .gadget := by
  rw [show ℓ + 4 = (ℓ + 3) + 1 by omega]
  apply roundKind_of_getElem?
  rw [schedule_front _ _ (by omega)]
  simp only [front, frontRounds]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem roundKind_fold {s j : ℕ} (hs : s < sh.S) (h1 : 1 ≤ j) (h2 : j ≤ (sh.levelAt s).μ) :
    roundKind ℓ sh (foldIdx ℓ sh s j) = .fold s j := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hb := back_fold sh.levels 0 s j hs (by simpa [Shape.levelAt] using h2)
  rw [Nat.zero_add] at hb
  rw [foldIdx, stageBase_eq, show ℓ + 4 + pre sh.levels s + (j + 1) =
    (ℓ + 4 + (pre sh.levels s + j)) + 1 by omega]
  exact roundKind_of_getElem? ℓ sh (schedule_back ℓ sh hb)

theorem roundKind_switch {s : ℕ} (hs : s + 1 < sh.S) :
    roundKind ℓ sh (switchIdx ℓ sh s) =
      .switch s ((sh.levelAt (s + 1)).n * (sh.levelAt (s + 1)).m) (sh.levelAt s).t
        (sh.levelAt s).n := by
  have hb := back_switch sh.levels 0 s hs
  rw [Nat.zero_add] at hb
  rw [switchIdx, stageBase_eq, show ℓ + 4 + pre sh.levels s + (sh.levelAt s).μ + 1 =
    (ℓ + 4 + (pre sh.levels s + (sh.levels.getD s default).μ)) + 1 by simp [Shape.levelAt]; omega]
  exact roundKind_of_getElem? ℓ sh (schedule_back ℓ sh hb)

theorem blindIdx_eq : blindIdx ℓ sh = ℓ + 4 + (back sh).length + 1 := by
  rw [blindIdx, length_schedule_eq]; omega

theorem termIdx_eq : termIdx ℓ sh = ℓ + 4 + (back sh).length + 2 := by
  rw [termIdx, length_schedule_eq]

theorem roundKind_blind : roundKind ℓ sh (blindIdx ℓ sh) = .blinders (sh.last.n + sh.n2 + 1) := by
  rw [blindIdx_eq]
  apply roundKind_of_getElem?
  rw [schedule_eq, List.getElem?_append_right (by simp [length_frontRounds])]
  simp [length_frontRounds, Shape.n2]

theorem roundKind_term : roundKind ℓ sh (termIdx ℓ sh) =
    .terminal (sh.NS + sh.K2) sh.last.t sh.last.n sh.aux.t2 sh.aux.n2 := by
  rw [termIdx_eq, show ℓ + 4 + (back sh).length + 2 = (ℓ + 4 + (back sh).length + 1) + 1 by omega]
  apply roundKind_of_getElem?
  rw [schedule_eq, List.getElem?_append_right (by simp [length_frontRounds])]
  simp [length_frontRounds]

/-! ### Target components (generic in `ℓ`) -/

theorem frontKinds_all : I02.frontKinds ℓ sh :=
  ⟨roundKind_one ℓ sh, roundKind_two ℓ sh, fun _ h1 h2 => roundKind_front ℓ sh h1 h2,
    roundKind_commitW2 ℓ sh, roundKind_gadget ℓ sh⟩

theorem foldKinds_all : I02.foldKinds ℓ sh :=
  fun _ hs _ h1 h2 => roundKind_fold ℓ sh hs h1 h2

theorem switchKinds_all : I02.switchKinds ℓ sh :=
  fun _ hs => roundKind_switch ℓ sh hs

/-- holds even for `sh.levels = []` (the hypothesis of `endKinds` is not needed) -/
theorem endKinds_all : I02.endKinds ℓ sh :=
  fun _ => ⟨roundKind_blind ℓ sh, roundKind_term ℓ sh⟩

theorem partition_all : I02.partition ℓ sh := by
  intro _ r h1 h2
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [length_schedule_eq] at h2
  rcases Nat.lt_or_ge r (ℓ + 4) with hr | hr
  · left; omega
  rcases Nat.lt_or_ge (r - (ℓ + 4)) (back sh).length with hk | hk
  · rcases back_cover sh.levels 0 _ hk with ⟨i, j, hi, hj, he⟩ | ⟨i, hi, he⟩
    · right; left
      refine ⟨i, j + 1, hi, by omega, by simpa [Shape.levelAt] using hj, ?_⟩
      rw [foldIdx, stageBase_eq]; omega
    · right; right; left
      refine ⟨i, hi, ?_⟩
      rw [switchIdx, stageBase_eq]; simp only [Shape.levelAt]; omega
  · right; right; right
    rw [blindIdx_eq, termIdx_eq]
    omega

theorem pre_le_back {s : ℕ} (hs : s < sh.S) :
    pre sh.levels s + (sh.levelAt s).μ + s ≤ (back sh).length + s := by
  have h := pre_succ sh.levels s hs
  have hmono := pre_mono sh.levels (s + 1) sh.S (by omega)
  have hfull := pre_length sh.levels
  have hne : sh.levels ≠ [] := by
    intro h0; simp [Shape.S, h0] at hs
  have hback : (back sh).length = sh.sumMu + (sh.S - 1) := by
    simp only [back, length_backRounds 0 _ hne, Shape.sumMu, Shape.S]
  simp only [Shape.levelAt, Shape.S, Shape.sumMu] at h hmono hback hs ⊢
  omega

theorem order_all : I02.order ℓ sh := by
  refine ⟨?_, ?_, ?_⟩
  · intro s j hs h1 h2
    have := pre_le_back sh hs
    rw [foldIdx, stageBase_eq, blindIdx_eq]
    constructor
    · omega
    · omega
  · intro s hs j h1
    rw [switchIdx, foldIdx, ← stageBase_succ ℓ sh s (by omega)]
    omega
  · intro _
    rw [blindIdx_eq, termIdx_eq]

end Sched

/-! ## Challenge laws -/

/-- the challenge-type facts, for an ARBITRARY round kind -/
theorem chalLaws_kind {F : Type} (k : RoundKind) :
    (∀ c₀ : k.Chal F, (ChalView.asField k c₀).isSome →
      ∃ e : k.Chal F ≃ F, ∀ c, ChalView.asField k c = some (e c)) ∧
    (∀ s n t d, k = .switch s n t d →
      ∃ e : k.Chal F ≃ QueryTuple t d × (Fin t → F),
        ∀ c, ChalView.asSwitch k c = some ⟨t, d, e c⟩) := by
  refine ⟨?_, ?_⟩
  · intro c₀ h
    cases k <;> simp [ChalView.asField] at h <;> exact ⟨Equiv.refl _, fun _ => rfl⟩
  · intro s n t d h
    subst h
    exact ⟨Equiv.refl _, fun _ => rfl⟩

theorem chalLaws_all {F : Type} (p q : ℕ) (sh : Shape) : I02.chalLaws (F := F) p q sh :=
  fun r => chalLaws_kind (F := F) (roundKind (ell p q) sh r)

/-! ## The frozen target -/

/-- **I02** (frozen `G06R2.I02.Target`), for every `F`, `p`, `q`, `sh`. -/
theorem target {F : Type} (p q : ℕ) (sh : Shape) : I02.Target (F := F) p q sh :=
  ⟨frontKinds_all _ sh, foldKinds_all _ sh, switchKinds_all _ sh, endKinds_all _ sh,
    partition_all _ sh, order_all _ sh, chalLaws_all p q sh⟩

end Zook.Char2.Capstone.I02
