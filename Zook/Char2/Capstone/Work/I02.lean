import IOPKnowledge.BlockLayout
import Zook.Char2.Capstone.TargetsRev2

/-!
# I02: transcript rounds and challenge indices (Interfaces REVISION 2)

Index facts for the FROZEN round schedule (`Zook.Char2/Capstone/TargetsRev2.lean`), for EVERY
`ℓ`, every `sh : Shape` and every challenge alphabet:

* the layout of the back half (`pre`, `stageBase`, `emitted`, `back_fold`, `back_switch`,
  `back_cover`) and the schedule itself (`schedule_eq`, `length_schedule_eq`, `schedule_front`,
  `schedule_back`);
* the kind of each round: `roundKind_two`, `roundKind_front`, `roundKind_commitW2`,
  `roundKind_gadget`, `roundKind_fold`, `roundKind_switch`, `roundKind_blind`, `roundKind_term`
  (with `blindIdx_eq`, `termIdx_eq`);
* coverage and order: `positions`, `site`, `eq_blind_of_kind`, `order_all` (INV-3 as index
  inequalities).

Out-of-range behaviour is total by construction of the frozen `roundKind` (round `0` and rounds
`> k` are `.barrier`). The frozen `I02.Target` itself is not assembled here.

Only the frozen interface definitions are used; Mathlib/core list lemmas only (no z-lean, no
ArkLib protocol layer).
-/

open Zook.Char2.Bsm2

namespace Zook.Char2.Capstone.I02

open G06R2

/-! ## Stage offsets -/

/-- `Σ_{i < s} (μ_i + 2)`: the number of back rounds before stage `s` (one mask-sum round, the
folds, and one switch per completed stage).  `stageBase ℓ sh s = ℓ + 4 + pre sh.levels s` holds by
`rfl`. -/
def pre (ls : List LevelShape) (s : ℕ) : ℕ := ((ls.take s).map (fun l => l.μ + 2)).sum

@[simp] theorem pre_zero (ls : List LevelShape) : pre ls 0 = 0 := by simp [pre]

@[simp] theorem pre_cons_succ (l : LevelShape) (ls : List LevelShape) (s : ℕ) :
    pre (l :: ls) (s + 1) = l.μ + 2 + pre ls s := by
  simp [pre, List.take_succ_cons]

theorem stageBase_eq (ℓ : ℕ) (sh : Shape) (s : ℕ) : stageBase ℓ sh s = ℓ + 4 + pre sh.levels s :=
  rfl

/-- `pre` increases by `μ_s + 2` across an existing stage `s`. -/
theorem pre_succ : ∀ (ls : List LevelShape) (s : ℕ), s < ls.length →
    pre ls (s + 1) = pre ls s + (ls.getD s default).μ + 2 := by
  intro ls i hi
  simp [pre, List.getD, hi, Nat.add_assoc]

theorem stageBase_succ (ℓ : ℕ) (sh : Shape) (s : ℕ) (h : s < sh.S) :
    stageBase ℓ sh (s + 1) = stageBase ℓ sh s + (sh.levelAt s).μ + 2 := by
  rw [stageBase_eq, stageBase_eq, pre_succ _ _ h]
  simp [Shape.levelAt]
  omega

theorem pre_mono : ∀ (ls : List LevelShape) (a b : ℕ), a ≤ b → pre ls a ≤ pre ls b :=
  fun ls _ _ h => IOPKnowledge.BlockLayout.monotone (fun l : LevelShape => l.μ + 2) ls h

theorem pre_length : ∀ ls : List LevelShape,
    pre ls ls.length = (ls.map LevelShape.μ).sum + 2 * ls.length
  | [] => by simp
  | l :: ls => by simp [pre_length ls]; omega

/-! ## Positions inside `backRounds` -/

private abbrev wid (l : LevelShape) : ℕ := l.μ + 1
private abbrev foldBody (s : ℕ) (l : LevelShape) := foldsOf s l.μ
private abbrev switchAt (s : ℕ) (a b : LevelShape) : RoundKind := .switch s (b.n*b.m) a.t a.n
private theorem foldWidth (s : ℕ) (a : LevelShape) : (foldBody s a).length = wid a := by
  simp [foldBody, foldsOf]

private theorem emitted : ∀ s ls, IOPKnowledge.BlockLayout.emit foldBody switchAt s ls = backRounds s ls
  | _, [] | _, [_] => rfl
  | s, a::b::ls => by rw [IOPKnowledge.BlockLayout.emit, backRounds, emitted (s+1) (b::ls)]

private theorem pre_offset (ls : List LevelShape) (i : ℕ) :
    IOPKnowledge.BlockLayout.offset (fun a => wid a + 1) ls i = pre ls i := rfl

/-- position `j ≤ μ_i` of stage `i`'s body: the mask-sum round at `j = 0`, fold `j` after it -/
theorem back_body : ∀ (ls : List LevelShape) (s0 i j : ℕ), i < ls.length →
    j ≤ (ls.getD i default).μ →
      (backRounds s0 ls)[pre ls i + j]? = (foldsOf (s0 + i) (ls.getD i default).μ)[j]? := by
  intro ls s i j hi hj
  have h := IOPKnowledge.BlockLayout.get wid foldBody switchAt foldWidth ls s i j hi
    (by simp only [wid]; split <;> omega)
  rwa [emitted, pre_offset, if_pos (by simp only [wid]; omega)] at h

/-- the mask-sum round of stage `i` sits at back position `pre ls i`. -/
theorem back_sum (ls : List LevelShape) (s0 i : ℕ) (hi : i < ls.length) :
    (backRounds s0 ls)[pre ls i]? = some (.stageSum (s0 + i)) := by
  have h := back_body ls s0 i 0 hi (Nat.zero_le _)
  rw [Nat.add_zero] at h
  rw [h]; simp [foldsOf]

/-- fold `j+1` of stage `i` sits at back position `pre ls i + (j + 1)`. -/
theorem back_fold : ∀ (ls : List LevelShape) (s0 i j : ℕ), i < ls.length →
    j < (ls.getD i default).μ →
      (backRounds s0 ls)[pre ls i + (j + 1)]? = some (.fold (s0 + i) (j + 1)) := by
  intro ls s i j hi hj
  rw [back_body ls s i (j + 1) hi hj]
  simp only [foldsOf, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range hj,
    Option.map_some]

/-- the switch `i → i+1` sits at back position `pre ls i + μ_i + 1`. -/
theorem back_switch : ∀ (ls : List LevelShape) (s0 i : ℕ), i + 1 < ls.length →
    (backRounds s0 ls)[pre ls i + (ls.getD i default).μ + 1]? =
      some (.switch (s0 + i) ((ls.getD (i + 1) default).n * (ls.getD (i + 1) default).m)
        (ls.getD i default).t (ls.getD i default).n) := by
  intro ls s i hi
  have h := IOPKnowledge.BlockLayout.get wid foldBody switchAt foldWidth ls s i
    ((ls.getD i default).μ + 1) (by omega) (by simp [hi])
  simpa [emitted, switchAt, pre_offset, Nat.add_assoc] using h

/-- every back position is a stage-body position or a switch position. -/
theorem back_cover : ∀ (ls : List LevelShape) (s0 k : ℕ), k < (backRounds s0 ls).length →
    (∃ i j, i < ls.length ∧ j ≤ (ls.getD i default).μ ∧ k = pre ls i + j) ∨
      (∃ i, i + 1 < ls.length ∧ k = pre ls i + (ls.getD i default).μ + 1) := by
  intro ls s k hk
  obtain ⟨i,j,hi,hj,rfl⟩ := IOPKnowledge.BlockLayout.covers wid foldBody switchAt foldWidth
    ls s k (by rwa [emitted])
  simp only [wid] at hj
  rw [pre_offset]
  by_cases lt : j ≤ (ls.getD i default).μ
  · exact Or.inl ⟨i,j,hi,lt,rfl⟩
  · split at hj
    · exact Or.inr ⟨i,by assumption,by omega⟩
    · omega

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
  simp [List.getElem?_range (show j < ℓ by omega)]

theorem roundKind_commitW2 : roundKind ℓ sh (ℓ + 3) = .commitW2 sh.n2 := by
  apply roundKind_of_getElem?
  rw [schedule_front _ _ (by omega)]
  simp only [front, frontRounds]
  rw [List.getElem?_append_right (by simp)]
  simp [Shape.n2]

theorem roundKind_gadget : roundKind ℓ sh (ℓ + 4) = .gadget := by
  apply roundKind_of_getElem?
  rw [schedule_front _ _ (by omega)]
  simp only [front, frontRounds]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem roundKind_stageSum {s : ℕ} (hs : s < sh.S) :
    roundKind ℓ sh (sumIdx ℓ sh s) = .stageSum s := by
  have hb := back_sum sh.levels 0 s hs
  rw [Nat.zero_add] at hb
  rw [sumIdx, stageBase_eq]
  exact roundKind_of_getElem? ℓ sh (schedule_back ℓ sh hb)

theorem roundKind_fold {s j : ℕ} (hs : s < sh.S) (h1 : 1 ≤ j) (h2 : j ≤ (sh.levelAt s).μ) :
    roundKind ℓ sh (foldIdx ℓ sh s j) = .fold s j := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hb := back_fold sh.levels 0 s j hs (by simpa [Shape.levelAt] using h2)
  rw [Nat.zero_add] at hb
  rw [foldIdx, stageBase_eq, show ℓ + 4 + pre sh.levels s + 1 + (j + 1) =
    (ℓ + 4 + (pre sh.levels s + (j + 1))) + 1 by omega]
  exact roundKind_of_getElem? ℓ sh (schedule_back ℓ sh hb)

theorem roundKind_switch {s : ℕ} (hs : s + 1 < sh.S) :
    roundKind ℓ sh (switchIdx ℓ sh s) =
      .switch s ((sh.levelAt (s + 1)).n * (sh.levelAt (s + 1)).m) (sh.levelAt s).t
        (sh.levelAt s).n := by
  have hb := back_switch sh.levels 0 s hs
  rw [Nat.zero_add] at hb
  rw [switchIdx, stageBase_eq, show ℓ + 4 + pre sh.levels s + (sh.levelAt s).μ + 2 =
    (ℓ + 4 + (pre sh.levels s + (sh.levels.getD s default).μ + 1)) + 1 by simp [Shape.levelAt]; omega]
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
  rw [termIdx_eq]
  apply roundKind_of_getElem?
  rw [schedule_eq, List.getElem?_append_right (by simp [length_frontRounds])]
  simp [length_frontRounds]

/-! ### Target components (generic in `ℓ`) -/

private theorem positions (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ (schedule ℓ sh).length) :
    r ≤ ℓ + 4 ∨ (∃ s, s < sh.S ∧ r = sumIdx ℓ sh s) ∨
    (∃ s j, s < sh.S ∧ 1 ≤ j ∧ j ≤ (sh.levelAt s).μ ∧ r = foldIdx ℓ sh s j) ∨
    (∃ s, s + 1 < sh.S ∧ r = switchIdx ℓ sh s) ∨ r = blindIdx ℓ sh ∨ r = termIdx ℓ sh := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [length_schedule_eq] at h2
  rcases Nat.lt_or_ge r (ℓ + 4) with hr | hr
  · left; omega
  rcases Nat.lt_or_ge (r - (ℓ + 4)) (back sh).length with hk | hk
  · rcases back_cover sh.levels 0 _ hk with ⟨i, j, hi, hj, he⟩ | ⟨i, hi, he⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · right; left
        exact ⟨i, hi, by rw [sumIdx, stageBase_eq]; omega⟩
      · right; right; left
        refine ⟨i, j, hi, hj0, by simpa [Shape.levelAt] using hj, ?_⟩
        rw [foldIdx, stageBase_eq]; omega
    · right; right; right; left
      exact ⟨i, hi, by rw [switchIdx, stageBase_eq]; simp only [Shape.levelAt]; omega⟩
  · right; right; right; right
    rw [blindIdx_eq, termIdx_eq]
    omega

/-- A physical position identifies both its typed payload and its round number.
The classification also covers the empty-level schedule used by the controls. -/
inductive Site (ℓ : ℕ) (sh : Shape) (r : ℕ) (k : RoundKind) : Prop
  | first : r = 1 → k = .commitW1 (sh.level0.n * sh.level0.m) ℓ → Site ℓ sh r k
  | mask : r = 2 → k = .maskSum → Site ℓ sh r k
  | front (j) : 1 ≤ j → j ≤ ℓ → r = j+2 → k = .front j → Site ℓ sh r k
  | aux : r = ℓ+3 → k = .commitW2 sh.n2 → Site ℓ sh r k
  | gadget : r = ℓ+4 → k = .gadget → Site ℓ sh r k
  | stageSum (s) : s < sh.S → r = sumIdx ℓ sh s → k = .stageSum s → Site ℓ sh r k
  | fold (s j) : s < sh.S → 1 ≤ j → j ≤ (sh.levelAt s).μ → r = foldIdx ℓ sh s j →
      k = .fold s j → Site ℓ sh r k
  | switch (s) : s+1 < sh.S → r = switchIdx ℓ sh s →
      k = .switch s ((sh.levelAt (s+1)).n * (sh.levelAt (s+1)).m) (sh.levelAt s).t (sh.levelAt s).n →
      Site ℓ sh r k
  | blind : r = blindIdx ℓ sh → k = .blinders (sh.last.n + sh.n2 + 1) → Site ℓ sh r k
  | terminal : r = termIdx ℓ sh →
      k = .terminal (sh.NS + sh.K2) sh.last.t sh.last.n sh.aux.t2 sh.aux.n2 → Site ℓ sh r k

theorem site {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ (schedule ℓ sh).length) :
    Site ℓ sh r (roundKind ℓ sh r) := by
  rcases positions ℓ sh r h1 h2 with front | ⟨s,hs,rfl⟩ | ⟨s,j,hs,hj,hμ,rfl⟩ | ⟨s,hs,rfl⟩ | rfl | rfl
  · by_cases a : r = 1
    · exact .first a (by rw [a]; exact roundKind_one ℓ sh)
    by_cases b : r = 2
    · exact .mask b (by rw [b]; exact roundKind_two ℓ sh)
    by_cases c : r ≤ ℓ+2
    · exact .front (r-2) (by omega) (by omega) (by omega)
        (by convert roundKind_front ℓ sh (j := r-2) (by omega) (by omega) using 2; omega)
    rcases (show r = ℓ+3 ∨ r = ℓ+4 by omega) with rfl | rfl
    · exact .aux rfl (roundKind_commitW2 ℓ sh)
    · exact .gadget rfl (roundKind_gadget ℓ sh)
  · exact .stageSum s hs rfl (roundKind_stageSum ℓ sh hs)
  · exact .fold s j hs hj hμ rfl (roundKind_fold ℓ sh hs hj hμ)
  · exact .switch s hs rfl (roundKind_switch ℓ sh hs)
  · exact .blind rfl (roundKind_blind ℓ sh)
  · exact .terminal rfl (roundKind_term ℓ sh)

theorem eq_blind_of_kind {r cells : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ (schedule ℓ sh).length)
    (hk : roundKind ℓ sh r = .blinders cells) : r = blindIdx ℓ sh := by
  cases site ℓ sh h1 h2 <;> grind

theorem pre_le_back {s : ℕ} (hs : s < sh.S) :
    pre sh.levels s + (sh.levelAt s).μ + 1 ≤ (back sh).length := by
  have h := pre_succ sh.levels s hs
  have hmono := pre_mono sh.levels (s + 1) sh.S (by omega)
  have hfull := pre_length sh.levels
  have hne : sh.levels ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hs)
  have hback : (back sh).length = sh.sumMu + sh.S + (sh.S - 1) := by
    simp only [back, length_backRounds 0 _ hne, Shape.sumMu, Shape.S]
  simp only [Shape.levelAt, Shape.S, Shape.sumMu] at h hmono hback hs ⊢
  omega

theorem order_all : I02.order ℓ sh := by
  refine ⟨?_, ?_, ?_⟩
  · intro s j hs h1 h2
    have := pre_le_back sh hs
    rw [foldIdx, stageBase_eq, blindIdx_eq]
    exact ⟨by omega, by omega⟩
  · intro s hs j h1
    rw [switchIdx, foldIdx, ← stageBase_succ ℓ sh s (by omega)]
    omega
  · intro _
    rw [blindIdx_eq, termIdx_eq]

end Sched

/-! ## Challenge laws -/

/-! ## The frozen target -/

end Zook.Char2.Capstone.I02
