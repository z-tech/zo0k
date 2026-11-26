import Zook.Char2.Capstone.Work.I02

/-!
# I03: field-cell maps of every proof string (Interfaces REVISION 2)

Proves the FROZEN target `G06R2.I03.Target` (`Zook.Char2/Capstone/TargetsRev2.lean`) for EVERY
`p q : ℕ`, every `sh : Shape` and every symbol type `F : Type` (no instances):

* `lens`    the length, in field cells, of the proof string of every actual phase:
            `commitW1` (interface `len_one`), `maskSum` 1, `front j` 3, `commitW2` `n2`,
            `gadget` 2, every fold 2, every switch `n_{s+1}·m_{s+1}`, blinders `n_{S-1}+n2+1`,
            terminal `NS+K2`;
* `wordBij` the row-major reshape `wordOf h : F^{len r} → (Fin n → Fin m → F)` is a bijection for
            every round `r` and every factorisation `len r = n * m`.

Supporting "one read per field cell" API (beyond the frozen target, for V00/V01/V02/I06):

* `wordEquiv`/`cellsEquiv`: the reshapes as `Equiv`s; `wordEquiv_symm_apply` (inverse = `flatten`);
* `cellIdx h x c` is THE string position of word cell `(x, c)`, with `(cellIdx h x c).val = x·m + c`
  (`cellIdx_val`), `wordOf_apply`, and `cellIdx` a bijection `Fin n × Fin m ≃ Fin (len r)`
  (`cellIdxEquiv`): distinct word cells are distinct string positions and every position is a cell;
* `rowCells h x`: the `m` string positions of row `x` (`card_rowCells = m`, pairwise disjoint rows,
  `mem_rowCells`), and `wordOf_row_eq_iff`: two strings give the same row `x` IFF they agree on
  all `m` positions of `rowCells h x` — a row answer is determined by, and determines, exactly its
  `m` field cells (no whole row as one symbol);
* `cellsOf_bijective`: scalar (non-oracle) messages are read cell by cell, `len r` cells each;
* totality: `len_zero`, `len_gt_length` (rounds `0` and `> k` have `0` cells).

Only frozen-interface definitions and Mathlib (`finProdFinEquiv`, `Fin.castOrderIso`/`Fin.cast`)
are used; the round-kind position lemmas come from the integrated I02.
-/

open Zook.Char2.Bsm2 IOPContract

namespace Zook.Char2.Capstone.I03

open G06R2

/-! ## Lengths per phase -/

section Lens
variable (p q : ℕ) (sh : Shape)

theorem len_eq (r : ℕ) : len p q sh r = (roundKind (ell p q) sh r).cells := rfl

theorem len_maskSum : len p q sh 2 = 1 := by
  rw [len_eq, I02.roundKind_two]; rfl

theorem len_front {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ ell p q) : len p q sh (2 + j) = 3 := by
  rw [len_eq, I02.roundKind_front _ _ h1 h2]; rfl

theorem len_commitW2 : len p q sh (ell p q + 3) = sh.n2 := by
  rw [len_eq, I02.roundKind_commitW2]; rfl

theorem len_gadget : len p q sh (ell p q + 4) = 2 := by
  rw [len_eq, I02.roundKind_gadget]; rfl

theorem len_fold {s j : ℕ} (hs : s < sh.S) (h1 : 1 ≤ j) (h2 : j ≤ (sh.levelAt s).μ) :
    len p q sh (foldIdx (ell p q) sh s j) = 2 := by
  rw [len_eq, I02.roundKind_fold _ _ hs h1 h2]; rfl

theorem len_switch {s : ℕ} (hs : s + 1 < sh.S) :
    len p q sh (switchIdx (ell p q) sh s) = (sh.levelAt (s + 1)).n * (sh.levelAt (s + 1)).m := by
  rw [len_eq, I02.roundKind_switch _ _ hs]; rfl

/-- holds even for `sh.levels = []` -/
theorem len_blind : len p q sh (blindIdx (ell p q) sh) = sh.last.n + sh.n2 + 1 := by
  rw [len_eq, I02.roundKind_blind]; rfl

/-- holds even for `sh.levels = []` -/
theorem len_term : len p q sh (termIdx (ell p q) sh) = sh.NS + sh.K2 := by
  rw [len_eq, I02.roundKind_term]; rfl

/-- out of range (low): round `0` carries no cells -/
theorem len_zero : len p q sh 0 = 0 := by
  rw [len_eq, I02.roundKind_zero]; rfl

/-- out of range (high): rounds past `k` carry no cells -/
theorem len_gt_length {r : ℕ} (h : (schedule (ell p q) sh).length < r) : len p q sh r = 0 := by
  rw [len_eq, I02.roundKind_gt_length _ _ h]; rfl

theorem lens_all : I03.lens p q sh :=
  ⟨len_maskSum p q sh, fun _ h1 h2 => len_front p q sh h1 h2, len_commitW2 p q sh,
    len_gadget p q sh, fun _ _ hs h1 h2 => len_fold p q sh hs h1 h2,
    fun _ hs => len_switch p q sh hs, fun _ => ⟨len_blind p q sh, len_term p q sh⟩⟩

end Lens

/-! ## The reshape maps are equivalences -/

section Cells
variable {F : Type} {p q : ℕ} {sh : Shape}

/-- the string position of word cell `(x, c)` (row-major) -/
def cellIdx {r n m : ℕ} (h : len p q sh r = n * m) (x : Fin n) (c : Fin m) : Fin (len p q sh r) :=
  Fin.cast h.symm (finProdFinEquiv (x, c))

/-- the cell map as an equivalence `Fin n × Fin m ≃ Fin (len r)` -/
def cellIdxEquiv {r n m : ℕ} (h : len p q sh r = n * m) : Fin n × Fin m ≃ Fin (len p q sh r) :=
  finProdFinEquiv.trans (finCongr h.symm)

theorem cellIdxEquiv_apply {r n m : ℕ} (h : len p q sh r = n * m) (x : Fin n) (c : Fin m) :
    cellIdxEquiv h (x, c) = cellIdx h x c := rfl

/-- row-major: word cell `(x, c)` is string position `x·m + c` -/
theorem cellIdx_val {r n m : ℕ} (h : len p q sh r = n * m) (x : Fin n) (c : Fin m) :
    (cellIdx h x c).val = x.val * m + c.val := by
  simp [cellIdx, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

theorem wordOf_apply {r n m : ℕ} (h : len p q sh r = n * m)
    (s : ProofString (fun _ => F) (len p q sh) r) (x : Fin n) (c : Fin m) :
    wordOf h s x c = s (cellIdx h x c) := rfl

theorem cellIdx_injective {r n m : ℕ} (h : len p q sh r = n * m) {x x' : Fin n} {c c' : Fin m}
    (he : cellIdx h x c = cellIdx h x' c') : x = x' ∧ c = c' := by
  have := (cellIdxEquiv h).injective (a₁ := (x, c)) (a₂ := (x', c')) he
  exact Prod.mk.inj this

theorem cellIdx_surjective {r n m : ℕ} (h : len p q sh r = n * m) (pos : Fin (len p q sh r)) :
    ∃ x c, cellIdx h x c = pos :=
  let ⟨⟨x, c⟩, he⟩ := (cellIdxEquiv h).surjective pos
  ⟨x, c, he⟩

/-- `wordOf` as an equivalence of the string with its `n × m` word -/
def wordEquiv {r n m : ℕ} (h : len p q sh r = n * m) :
    ProofString (fun _ => F) (len p q sh) r ≃ (Fin n → Fin m → F) :=
  ((cellIdxEquiv h).arrowCongr (Equiv.refl F)).symm.trans (Equiv.curry (Fin n) (Fin m) F)

theorem wordEquiv_apply {r n m : ℕ} (h : len p q sh r = n * m)
    (s : ProofString (fun _ => F) (len p q sh) r) : wordEquiv h s = wordOf h s := by
  funext x c
  simp [wordEquiv, Equiv.arrowCongr, wordOf_apply, cellIdxEquiv_apply]

/-- the inverse of `wordOf` is `flatten` (transported along `len r = n * m`) -/
theorem wordEquiv_symm_apply {r n m : ℕ} (h : len p q sh r = n * m) (y : Fin n → Fin m → F)
    (pos : Fin (len p q sh r)) :
    (wordEquiv h).symm y pos = flatten y (Fin.cast h pos) := by
  simp [wordEquiv, Equiv.arrowCongr, cellIdxEquiv, flatten]

theorem wordOf_bijective {r n m : ℕ} (h : len p q sh r = n * m) :
    Function.Bijective (wordOf (F := F) h) := by
  have : (wordOf (F := F) h) = wordEquiv h := funext fun s => (wordEquiv_apply h s).symm
  rw [this]; exact (wordEquiv h).bijective

theorem wordBij_all : I03.wordBij (F := F) p q sh :=
  fun _ _ _ h => wordOf_bijective h

/-- `cellsOf` (scalar, non-oracle messages) as an equivalence -/
def cellsEquiv {r N : ℕ} (h : len p q sh r = N) :
    ProofString (fun _ => F) (len p q sh) r ≃ (Fin N → F) :=
  (finCongr h).arrowCongr (Equiv.refl F)

theorem cellsEquiv_apply {r N : ℕ} (h : len p q sh r = N)
    (s : ProofString (fun _ => F) (len p q sh) r) : cellsEquiv h s = cellsOf h s := by
  funext i; simp [cellsEquiv, Equiv.arrowCongr, cellsOf]

theorem cellsOf_bijective {r N : ℕ} (h : len p q sh r = N) :
    Function.Bijective (cellsOf (F := F) h) := by
  have : (cellsOf (F := F) h) = cellsEquiv h := funext fun s => (cellsEquiv_apply h s).symm
  rw [this]; exact (cellsEquiv h).bijective

/-! ### Rows are exactly `m` field cells -/

/-- the `m` string positions holding row `x` -/
def rowCells {r n m : ℕ} (h : len p q sh r = n * m) (x : Fin n) : Finset (Fin (len p q sh r)) :=
  Finset.univ.image (cellIdx h x)

theorem mem_rowCells {r n m : ℕ} (h : len p q sh r = n * m) (x : Fin n)
    (pos : Fin (len p q sh r)) : pos ∈ rowCells h x ↔ ∃ c, cellIdx h x c = pos := by
  simp [rowCells]

/-- reading row `x` costs exactly `m` distinct field cells -/
theorem card_rowCells {r n m : ℕ} (h : len p q sh r = n * m) (x : Fin n) :
    (rowCells h x).card = m := by
  rw [rowCells, Finset.card_image_of_injective _ (fun c c' he => (cellIdx_injective h he).2),
    Finset.card_univ, Fintype.card_fin]

theorem disjoint_rowCells {r n m : ℕ} (h : len p q sh r = n * m) {x x' : Fin n} (hx : x ≠ x') :
    Disjoint (rowCells h x) (rowCells h x') := by
  rw [Finset.disjoint_left]
  intro pos h1 h2
  obtain ⟨c, rfl⟩ := (mem_rowCells h x _).1 h1
  obtain ⟨c', he⟩ := (mem_rowCells h x' _).1 h2
  exact hx (cellIdx_injective h he).1.symm

/-- a row answer is determined by, and determines, its `m` field cells -/
theorem wordOf_row_eq_iff {r n m : ℕ} (h : len p q sh r = n * m)
    (s s' : ProofString (fun _ => F) (len p q sh) r) (x : Fin n) :
    wordOf h s x = wordOf h s' x ↔ ∀ pos ∈ rowCells h x, s pos = s' pos := by
  constructor
  · intro he pos hp
    obtain ⟨c, rfl⟩ := (mem_rowCells h x _).1 hp
    exact congrFun he c
  · intro ha
    funext c
    exact ha _ ((mem_rowCells h x _).2 ⟨c, rfl⟩)

end Cells

/-! ## The frozen target -/

/-- **I03** (frozen `G06R2.I03.Target`), for every `F`, `p`, `q`, `sh`. -/
theorem target {F : Type} (p q : ℕ) (sh : Shape) : I03.Target (F := F) p q sh :=
  ⟨lens_all p q sh, wordBij_all⟩

end Zook.Char2.Capstone.I03
