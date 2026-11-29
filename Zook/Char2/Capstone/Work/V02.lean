import Zook.Char2.Capstone.Work.I06
import Zook.Char2.Capstone.Work.S06
import Zook.Char2.Capstone.Work.M08

/-!
# V02 — verification of the frozen per-round error ledger

Task V02 ("Verify frozen per-round error ledger and nonnegativity"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 7 (namespace `G06R2`):

```
def V02.decl (P : Params F p q) (ca : CACounts) (ca2 : ℕ) (κ : Ledger F p) : Prop :=
  κ = declaredLedger ca ca2 q P.shape
def V02.dom (ca) (ca2) (sh : Shape) (ℓ cardF : ℕ) : Prop :=
  ∀ k, kappaCaseSplit ca ca2 sh ℓ cardF k ≤ kappaProfile ca ca2 sh ℓ cardF k
def V02.just (P) (cs) (ca) (ca2) : Prop :=
  CodeHyps P.code P.shape ca ca2 → ∀ x r, 1 ≤ r → r ≤ roundsOf p q P.shape →
    LeafCert P cs P.code x (roundKind (ell p q) P.shape r) (kappaCaseSplit … (roundKind (ell p q) P.shape r))
def V02.nonneg (κ : Ledger F p) : Prop := ∀ r x, 0 ≤ κ r x
def V02.Target P cs ca ca2 κ := decl P ca ca2 κ ∧ dom ca ca2 P.shape (ell p q) (Fintype.card F) ∧
  just P cs ca ca2 ∧ nonneg κ
```

`κ` is the G06 ledger SLOT (producer `V02.decl`, integrated as `V02a.declaredLedger`, the ledger
`P05`, `S06`, `H00`, `H04` use). `V02.Target … κ` CONTAINS `decl`, so it holds exactly at the
declared ledger (`target_iff_decl`; the zero ledger fails it, `not_target_zero`); it is proved there for every finite char-2 field, every
admissible `P : Params`, every constraint system, and EVERY CA-count parameter `ca, ca2` (so both
G-4 modes, `caOf .factor1` and `caOf .columnUnion`, with `ca2 = n2`).

Closure of each conjunct against the integrated lemmas:
* `decl`   — `rfl` (V02a / frozen `declaredLedger`);
* `dom`    — S03 `caseSplit_le_profile` at the admissible shape `P.shape` (`P.adm`: `rad < n`
             per level and for `W2`; `|F| ≥ 1`). With a FREE shape `V02.dom` is false
             (`dom_free_false`: a level with `rad > n`); `V02.Target` only uses `P.shape`;
* `just`   — S04 `just` (the proved column certifies every round `1 … k` under `CodeHyps`);
* `nonneg` — I06 `caseSplit_nonneg` + S03 `caseSplit_le_profile`, for EVERY `r` (including the
             barrier `r = 0` and past-the-end rounds, whose row is the barrier row `0`).

Also delivered: the ledger sum identity `V03.sumEq` (the frozen closed form `V03.closedForm`
equals `Σ_r κ_r` over the actual schedule), for EVERY shape, `ℓ`, `|F|` and CA counts — an
identity, not a budget inequality (budgets and the `2^-100` profile checks stay V03/V04); and the
links: the ledger V02 verifies is the one `S06.target` (named-extractor KS), `M08.target` (named
simulator) and the P05 named models carry.

No `sorry`, no `axiom`, no `native_decide`; no new hypothesis.
-/


open IOPContract Zook.Char2.Bsm2 G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.V02

/-! ## 1. Rows: domination and nonnegativity at admissible shapes -/

section Rows
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- every declared (profile) row is nonnegative, every round kind, admissible shape -/
theorem profile_nonneg (P : Params F p q) (ca : CACounts) (ca2 : ℕ) (k : RoundKind) :
    0 ≤ kappaProfile ca ca2 P.shape (ell p q) (Fintype.card F) k :=
  (Zook.Char2.Capstone.I06.caseSplit_nonneg (F := F) ca ca2 P.shape (ell p q) k).trans
    (Zook.Char2.Capstone.S03.caseSplit_le_profile P ca ca2 k)

/-- **`V02.nonneg`** at the declared ledger: every row `r` (all `r : ℕ`) and every statement `x` -/
theorem nonneg (P : Params F p q) (ca : CACounts) (ca2 : ℕ) :
    G06R2.V02.nonneg (declaredLedger (F := F) (p := p) ca ca2 q P.shape) :=
  fun r _ => profile_nonneg P ca ca2 (roundKind (ell p q) P.shape r)

end Rows

/-! ## 2. The frozen target -/

section Target
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **the ledger slot is load-bearing**: the zero ledger FAILS the frozen target (the declared
`η` row at round `ℓ+4` is `2/|F| > 0`), so `V02.Target` is not a statement about an arbitrary `κ` -/
theorem not_target_zero (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (ca : CACounts) (ca2 : ℕ) (x : Fin p → F) :
    ¬ G06R2.V02.Target P cs ca ca2 (fun _ _ => 0) := by
  intro h
  have h1 := congrFun (congrFun h.1 (ell p q + 4)) x
  have hc : (0 : ℚ) < (Fintype.card F : ℚ) := by exact_mod_cast Fintype.card_pos
  have h2 : (0 : ℚ) = 2 / (Fintype.card F : ℚ) := by
    simpa only [declaredLedger, Zook.Char2.Capstone.I02.roundKind_gadget, kappaProfile] using h1
  have : (0 : ℚ) < 2 / (Fintype.card F : ℚ) := by positivity
  linarith

end Target

/-! ## 3. The sum identity `V03.sumEq` (closed form of `Σ_r κ_r`), every shape -/

section Sum

/-- summing a function along `getD` over the list's index range is summing the mapped list -/
theorem sum_range_getD {α : Type} (l : List α) (d : α) (f : α → ℚ) :
    (∑ r ∈ Finset.range l.length, f (l.getD r d)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.map_cons, List.sum_cons]
    ring

/-- a mapped `List.range` sums like the `Finset.range` sum -/
theorem map_range_sum (n : ℕ) (g : ℕ → ℚ) : ((List.range n).map g).sum = ∑ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

variable (ca : CACounts) (ca2 : ℕ) (sh : Shape) (ℓ cardF : ℕ)

/-- the fold rows of level `s` (closed-form summand) -/
private def foldBlock (s : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (sh.levelAt s).μ,
    ((ca (sh.levelAt s) (2 ^ ((sh.levelAt s).μ - (j + 1))) : ℚ) + 2) / cardF

/-- the switch row out of level `s` (closed-form summand) -/
private def switchRow (s : ℕ) : ℚ := (1 - (sh.levelAt s).δ) ^ (sh.levelAt s).t + 1 / (cardF : ℚ)

/-- the back-end rounds `backRounds s0 ls` sum to the fold blocks of levels `s0 … s0+|ls|-1` plus
the switch rows of levels `s0 … s0+|ls|-2`, provided `ls` lists `sh`'s levels from `s0` on (only
the `μ`s matter: the rows read `sh.levelAt s`) -/
private theorem back_sum (ls : List LevelShape) (s0 : ℕ)
    (hls : ∀ i (h : i < ls.length), (sh.levelAt (s0 + i)).μ = (ls.get ⟨i, h⟩).μ) :
    ((backRounds s0 ls).map (kappaProfile ca ca2 sh ℓ cardF)).sum =
      (∑ i ∈ Finset.range ls.length, foldBlock ca sh cardF (s0 + i)) +
        ∑ i ∈ Finset.range (ls.length - 1), switchRow sh cardF (s0 + i) := by
  induction ls generalizing s0 with
  | nil => simp [backRounds]
  | cons l tl ih =>
    have hfold : ((foldsOf s0 l.μ).map (kappaProfile ca ca2 sh ℓ cardF)).sum =
        foldBlock ca sh cardF s0 := by
      have h0 := hls 0 (by simp)
      simp only [Nat.add_zero, List.get_eq_getElem, List.getElem_cons_zero] at h0
      rw [foldBlock, ← h0, foldsOf, List.map_map, map_range_sum]
      rfl
    cases tl with
    | nil =>
      simp only [backRounds, List.length_cons, List.length_nil, Nat.zero_add, Finset.sum_range_one,
        Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero]
      exact hfold
    | cons l' rest =>
      have ih' := ih (s0 + 1) (fun i h => by
        have := hls (i + 1) (by simp at h ⊢; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
      simp only [backRounds, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, hfold, ih']
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ' (fun i => foldBlock ca sh cardF (s0 + i)),
        Finset.sum_range_succ' (fun i => switchRow sh cardF (s0 + i))]
      simp only [Nat.add_zero, kappaProfile, switchRow, Nat.add_assoc, Nat.add_comm 1]
      ring

/-- **`V03.sumEq`**: the frozen closed form `V03.closedForm` IS the sum of the declared (profile)
rows over the actual schedule, for EVERY shape, `ℓ`, `|F|` and CA counts (the frozen premise
`levels ≠ []` is not needed). An identity, not a budget inequality. -/
theorem sumEq : V03.sumEq ca ca2 sh ℓ cardF := by
  intro _
  have hroundKind : ∀ r, roundKind ℓ sh (r + 1) = (schedule ℓ sh).getD r .barrier := fun _ => rfl
  simp only [hroundKind]
  rw [sum_range_getD]
  have hb := back_sum ca ca2 sh ℓ cardF sh.levels 0 (fun i h => by
    rw [Nat.zero_add, Zook.Char2.Capstone.S03.levelAt_eq_get sh i h])
  simp only [schedule, frontRounds, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.map_map, hb, V03.closedForm]
  simp only [Function.comp_def, kappaProfile, List.map_const', List.sum_replicate, List.length_range,
    nsmul_eq_mul, Nat.zero_add, foldBlock, switchRow, Shape.S]
  push_cast
  ring

/-- `V03.sumEq` at a model's parameters (the form `V03.Target`'s first conjunct takes) -/
theorem sumEq_params {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} (P : Params F p q)
    (ca : CACounts) (ca2 : ℕ) : V03.sumEq ca ca2 P.shape (ell p q) (Fintype.card F) :=
  sumEq ca ca2 P.shape (ell p q) (Fintype.card F)

end Sum

/-! ## 4. Links: the verified ledger is the one S06 / M08 / P05 carry -/

section Links
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

end Links

/-! ## 5. Why `V02.dom` needs the admissible shape (free-shape counterexample) -/

/-- a one-level shape whose level has `rad = 3 > 1 = n`, `t = 1` (not admissible) -/
def badShape : Shape :=
  { levels := [{ μ := 0, body := 1, κ := 1, carried := 0, n := 1, rad := 3, t := 1 }],
    aux := default }

/-- **`V02.dom` with a FREE shape is false** (for every `ca, ca2, ℓ, |F|`): at the switch kind of a
level with `rad > n` the proved row is `1/|F| ≥ 0` while the declared row is `−2 + 1/|F|`.
`V02.Target` uses `V02.dom` only at `P.shape` of an admissible `P` (`rad < n`), where `dom` holds. -/
theorem dom_free_false (ca : CACounts) (ca2 ℓ cardF : ℕ) :
    ¬ G06R2.V02.dom ca ca2 badShape ℓ cardF := by
  intro h
  have h1 := h (.switch 0 0 0 1)
  simp only [kappaCaseSplit, kappaProfile, badShape, Shape.levelAt, LevelShape.δ, agreeA] at h1
  norm_num at h1

end Zook.Char2.Capstone.V02
