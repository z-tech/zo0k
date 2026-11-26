import Zook.Char2.Capstone.Work.I03

/-!
# V00: generic Query support and distinct-read lemmas

Proves the FROZEN target `G06R2.V00.Target` (`Zook.Char2/Capstone/TargetsRev2.lean`)
`= V00.lread ∧ V00.card ∧ V00.mono` for the contract's `IOPContract.Query` / `Query.run`
(answer-table semantics: `(Q.run pf).2 j pos = some _` iff position `pos` of string `j` was read
on the path that `Q` takes on `pf`). Everything holds for EVERY `Sym`, `len`, `k`, every query
tree (branch-dependent / adaptive) and every proof sequence (no honesty assumption).

Supporting API (beyond the frozen target; for V01/V02/P01/M07/I04 consumers):

* `readSet pf Q j` — THE set of distinct positions of string `j` read on the path of `Q` on `pf`,
  a `Finset` defined as exactly the frozen expression `univ.filter (isSome ∘ answer)`
  (`mem_readSet`); `readSet_done` (a terminal — accepting OR rejecting — reads nothing),
  `readSet_read_self` (`insert p`, so a repeated read counts once: `readSet_read_repeat`),
  `readSet_read_of_ne`;
* `run_snd_eq` — answer-table characterisation: the answer at `(j, pos)` is
  `if pos ∈ readSet pf Q j then some (pf j pos) else none` (answers are the TRUE cells);
* `readSet_subset_of_readsWithin` / `card_readSet_le` — a non-adaptive read list bounds the read
  set and its card on every path, whatever the decision bit (early rejection included);
* `numReads pf Q` (number of read steps on the path) and `sum_card_readSet_le_numReads`,
  `card_readSet_le_numReads` — distinct reads never exceed read steps;
* `readsWithin_mono` (= `V00.mono`), `readsWithin_union_left/right`, `readsWithin_inter`;
* composition `Query.bind'` (`bind`), with `run_bind_fst`, `readSet_bind` (union of the two
  phases' read sets) and `readsWithin_bind`;
* flattened vector reads `readVec j ps cont` (read the positions `ps` of string `j` in order, then
  continue on the answer list), with `run_readVec_fst`, `readSet_readVec_self` (`ps.toFinset ∪ …`),
  `readSet_readVec_of_ne`, `readsWithin_readVec`, and `toFinset_ofFn_cellIdx` (reading row `x`
  of an I03 word reads exactly `I03.rowCells h x`, `m` distinct cells);
* contract bridge `queryComplexity_of_readsWithin` — read lists with card `≤ q` give
  `IOP.QueryComplexity q`.

Reuse: the objects are the Zook.Char2/Review contract's own `Query` inductive and `run`; neither
pinned z-lean nor ArkLib/VCVio has a result about it (their query bounds are for `OracleComp`
free monads — `IsQueryBound`, query logs — with a different, count-based semantics; an adapter
would need a `Query → OracleComp` translation plus a log-to-answer-table bridge, more work than
the direct inductions here). Only Mathlib `Finset`/`Function.update` lemmas are used. Nothing is
staged for z-lean: every lemma is about `IOPContract.Query`, which z-lean does not have.
-/

open IOPContract

namespace Zook.Char2.Capstone.V00

open G06R2

section QueryLemmas
variable {Sym : ℕ → Type} {len : ℕ → ℕ} {k : ℕ}

/-! ## Unfolding `Query.run` -/

@[simp] theorem run_done (pf : Seq (ProofString Sym len) k) (b : Bool) :
    (Query.done b : Query Sym len k).run pf = (b, fun _ _ => none) := rfl

theorem run_read_fst (pf : Seq (ProofString Sym len) k) (j : Fin k) (p : Fin (len (j.val + 1)))
    (next : Sym (j.val + 1) → Query Sym len k) :
    ((Query.read j p next).run pf).1 = ((next (pf j p)).run pf).1 := rfl

theorem run_read_snd (pf : Seq (ProofString Sym len) k) (j : Fin k) (p : Fin (len (j.val + 1)))
    (next : Sym (j.val + 1) → Query Sym len k) :
    ((Query.read j p next).run pf).2 =
      Function.update ((next (pf j p)).run pf).2 j
        (Function.update (((next (pf j p)).run pf).2 j) p (some (pf j p))) := rfl

theorem run_read_snd_self (pf : Seq (ProofString Sym len) k) (j : Fin k)
    (p : Fin (len (j.val + 1))) (next : Sym (j.val + 1) → Query Sym len k)
    (pos : Fin (len (j.val + 1))) :
    ((Query.read j p next).run pf).2 j pos =
      if pos = p then some (pf j p) else ((next (pf j p)).run pf).2 j pos := by
  rw [run_read_snd, Function.update_self]
  by_cases h : pos = p
  · subst h; simp
  · simp [h]

theorem run_read_snd_of_ne (pf : Seq (ProofString Sym len) k) {j j' : Fin k}
    (p : Fin (len (j.val + 1))) (next : Sym (j.val + 1) → Query Sym len k) (h : j' ≠ j)
    (pos : Fin (len (j'.val + 1))) :
    ((Query.read j p next).run pf).2 j' pos = ((next (pf j p)).run pf).2 j' pos := by
  rw [run_read_snd, Function.update_of_ne h]

/-! ## The read set -/

/-- THE set of distinct positions of string `j` read on the path of `Q` on `pf` (exactly the
frozen `V00.card` / `QueryComplexity` expression). -/
def readSet (pf : Seq (ProofString Sym len) k) (Q : Query Sym len k) (j : Fin k) :
    Finset (Fin (len (j.val + 1))) :=
  Finset.univ.filter fun pos => ((Q.run pf).2 j pos).isSome

theorem mem_readSet {pf : Seq (ProofString Sym len) k} {Q : Query Sym len k} {j : Fin k}
    {pos : Fin (len (j.val + 1))} : pos ∈ readSet pf Q j ↔ ((Q.run pf).2 j pos).isSome := by
  simp [readSet]

/-- a terminal (accept or reject) reads nothing -/
@[simp] theorem readSet_done (pf : Seq (ProofString Sym len) k) (b : Bool) (j : Fin k) :
    readSet pf (Query.done b : Query Sym len k) j = ∅ := by
  ext pos; simp [readSet]

theorem readSet_read_self (pf : Seq (ProofString Sym len) k) (j : Fin k)
    (p : Fin (len (j.val + 1))) (next : Sym (j.val + 1) → Query Sym len k) :
    readSet pf (Query.read j p next) j = insert p (readSet pf (next (pf j p)) j) := by
  ext pos
  rw [Finset.mem_insert, mem_readSet, mem_readSet, run_read_snd_self]
  by_cases h : pos = p <;> simp [h]

theorem readSet_read_of_ne (pf : Seq (ProofString Sym len) k) {j j' : Fin k}
    (p : Fin (len (j.val + 1))) (next : Sym (j.val + 1) → Query Sym len k) (h : j' ≠ j) :
    readSet pf (Query.read j p next) j' = readSet pf (next (pf j p)) j' := by
  ext pos
  rw [mem_readSet, mem_readSet, run_read_snd_of_ne pf p next h]

/-- **a repeated read counts once** -/
theorem readSet_read_repeat (pf : Seq (ProofString Sym len) k) (j : Fin k)
    (p : Fin (len (j.val + 1))) (next : Sym (j.val + 1) → Query Sym len k)
    (hp : p ∈ readSet pf (next (pf j p)) j) :
    readSet pf (Query.read j p next) j = readSet pf (next (pf j p)) j := by
  rw [readSet_read_self, Finset.insert_eq_of_mem hp]

theorem card_readSet_read_self_le (pf : Seq (ProofString Sym len) k) (j : Fin k)
    (p : Fin (len (j.val + 1))) (next : Sym (j.val + 1) → Query Sym len k) :
    (readSet pf (Query.read j p next) j).card ≤ (readSet pf (next (pf j p)) j).card + 1 := by
  rw [readSet_read_self]; exact Finset.card_insert_le _ _

/-- **answer-table characterisation**: every answer is `none` or the TRUE cell `pf j pos` -/
theorem run_snd_eq_none_or (pf : Seq (ProofString Sym len) k) (Q : Query Sym len k) (j : Fin k)
    (pos : Fin (len (j.val + 1))) :
    (Q.run pf).2 j pos = none ∨ (Q.run pf).2 j pos = some (pf j pos) := by
  induction Q with
  | done b => exact Or.inl rfl
  | read j0 p next ih =>
    by_cases hj : j = j0
    · subst hj
      rw [run_read_snd_self]
      by_cases h : pos = p
      · subst h; simp
      · simpa [h] using ih (pf j p)
    · rw [run_read_snd_of_ne pf p next hj]; exact ih (pf j0 p)

theorem run_snd_eq (pf : Seq (ProofString Sym len) k) (Q : Query Sym len k) (j : Fin k)
    (pos : Fin (len (j.val + 1))) :
    (Q.run pf).2 j pos = if pos ∈ readSet pf Q j then some (pf j pos) else none := by
  rcases run_snd_eq_none_or pf Q j pos with h | h <;> simp [mem_readSet, h]

/-! ## `ReadsWithin` bounds the read set on every path -/

theorem readSet_subset_of_readsWithin {R : (j : Fin k) → Finset (Fin (len (j.val + 1)))}
    {Q : Query Sym len k} (hQ : ReadsWithin R Q) (pf : Seq (ProofString Sym len) k) (j : Fin k) :
    readSet pf Q j ⊆ R j := by
  induction Q with
  | done b => simp
  | read j0 p next ih =>
    obtain ⟨hp, hnext⟩ := hQ
    by_cases hj : j = j0
    · subst hj
      rw [readSet_read_self]
      exact Finset.insert_subset hp (ih _ (hnext _))
    · rw [readSet_read_of_ne pf p next hj]; exact ih _ (hnext _)

theorem card_readSet_le {R : (j : Fin k) → Finset (Fin (len (j.val + 1)))}
    {Q : Query Sym len k} (hQ : ReadsWithin R Q) (pf : Seq (ProofString Sym len) k) (j : Fin k) :
    (readSet pf Q j).card ≤ (R j).card :=
  Finset.card_le_card (readSet_subset_of_readsWithin hQ pf j)

/-- answers off the read list are `none` -/
theorem run_snd_eq_none_of_not_mem {R : (j : Fin k) → Finset (Fin (len (j.val + 1)))}
    {Q : Query Sym len k} (hQ : ReadsWithin R Q) (pf : Seq (ProofString Sym len) k) (j : Fin k)
    {pos : Fin (len (j.val + 1))} (hpos : pos ∉ R j) : (Q.run pf).2 j pos = none := by
  rw [run_snd_eq]
  have : pos ∉ readSet pf Q j := fun h => hpos (readSet_subset_of_readsWithin hQ pf j h)
  simp [this]

/-! ## Read steps vs distinct reads -/

/-- number of read steps on the path of `Q` on `pf` (repeats counted every time) -/
def numReads (pf : Seq (ProofString Sym len) k) : Query Sym len k → ℕ
  | .done _ => 0
  | .read j p next => numReads pf (next (pf j p)) + 1

theorem sum_card_readSet_le_numReads (pf : Seq (ProofString Sym len) k) (Q : Query Sym len k) :
    ∑ j, (readSet pf Q j).card ≤ numReads pf Q := by
  induction Q with
  | done b => simp [numReads]
  | read j0 p next ih =>
    have hpt : ∀ j ∈ (Finset.univ : Finset (Fin k)), (readSet pf (Query.read j0 p next) j).card ≤
        (readSet pf (next (pf j0 p)) j).card + if j = j0 then 1 else 0 := by
      intro j _
      by_cases hj : j = j0
      · subst hj; simpa using card_readSet_read_self_le pf j p next
      · simp [hj, readSet_read_of_ne pf p next hj]
    calc ∑ j, (readSet pf (Query.read j0 p next) j).card
        ≤ ∑ j, ((readSet pf (next (pf j0 p)) j).card + if j = j0 then 1 else 0) :=
          Finset.sum_le_sum hpt
      _ = (∑ j, (readSet pf (next (pf j0 p)) j).card) + 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
      _ ≤ numReads pf (next (pf j0 p)) + 1 := Nat.add_le_add_right (ih _) 1
      _ = numReads pf (Query.read j0 p next) := rfl

theorem card_readSet_le_numReads (pf : Seq (ProofString Sym len) k) (Q : Query Sym len k)
    (j : Fin k) : (readSet pf Q j).card ≤ numReads pf Q :=
  le_trans (Finset.single_le_sum (f := fun j => (readSet pf Q j).card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    (sum_card_readSet_le_numReads pf Q)

/-! ## The frozen components -/

/-- V00.1 (L-READ) -/
theorem run_eq_of_agreeOn {R : (j : Fin k) → Finset (Fin (len (j.val + 1)))}
    {Q : Query Sym len k} {pf pf' : Seq (ProofString Sym len) k} (hQ : ReadsWithin R Q)
    (hA : AgreeOn R pf pf') : Q.run pf = Q.run pf' := by
  induction Q with
  | done b => rfl
  | read j p next ih =>
    obtain ⟨hp, hnext⟩ := hQ
    have he : pf j p = pf' j p := hA j p hp
    show ((let r := (next (pf j p)).run pf
      (r.1, Function.update r.2 j (Function.update (r.2 j) p (some (pf j p))))) :
        Bool × QueryAnswers Sym len k) =
      (let r := (next (pf' j p)).run pf'
      (r.1, Function.update r.2 j (Function.update (r.2 j) p (some (pf' j p)))))
    rw [he, ih (pf' j p) (hnext _)]

/-- V00.3 -/
theorem readsWithin_mono {R R' : (j : Fin k) → Finset (Fin (len (j.val + 1)))}
    {Q : Query Sym len k} (hQ : ReadsWithin R Q) (hR : ∀ j, R j ⊆ R' j) : ReadsWithin R' Q := by
  induction Q with
  | done b => trivial
  | read j p next ih => exact ⟨hR j hQ.1, fun a => ih a (hQ.2 a)⟩

theorem readsWithin_union_left {R : (j : Fin k) → Finset (Fin (len (j.val + 1)))}
    (R' : (j : Fin k) → Finset (Fin (len (j.val + 1)))) {Q : Query Sym len k}
    (hQ : ReadsWithin R Q) : ReadsWithin (fun j => R j ∪ R' j) Q :=
  readsWithin_mono hQ fun _ => Finset.subset_union_left

theorem readsWithin_union_right (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    {R' : (j : Fin k) → Finset (Fin (len (j.val + 1)))} {Q : Query Sym len k}
    (hQ : ReadsWithin R' Q) : ReadsWithin (fun j => R j ∪ R' j) Q :=
  readsWithin_mono hQ fun _ => Finset.subset_union_right

theorem readsWithin_inter {R R' : (j : Fin k) → Finset (Fin (len (j.val + 1)))}
    {Q : Query Sym len k} (hQ : ReadsWithin R Q) (hQ' : ReadsWithin R' Q) :
    ReadsWithin (fun j => R j ∩ R' j) Q := by
  induction Q with
  | done b => trivial
  | read j p next ih =>
    exact ⟨Finset.mem_inter.2 ⟨hQ.1, hQ'.1⟩, fun a => ih a (hQ.2 a) (hQ'.2 a)⟩

/-! ## Composition -/

/-- run `Q`, then the continuation chosen by `Q`'s bit -/
def bind (Q : Query Sym len k) (f : Bool → Query Sym len k) : Query Sym len k :=
  match Q with
  | .done b => f b
  | .read j p next => .read j p (fun a => bind (next a) f)

theorem run_bind_fst (pf : Seq (ProofString Sym len) k) (Q : Query Sym len k)
    (f : Bool → Query Sym len k) : ((bind Q f).run pf).1 = ((f (Q.run pf).1).run pf).1 := by
  induction Q with
  | done b => rfl
  | read j p next ih => exact ih (pf j p)

theorem readSet_bind (pf : Seq (ProofString Sym len) k) (Q : Query Sym len k)
    (f : Bool → Query Sym len k) (j : Fin k) :
    readSet pf (bind Q f) j = readSet pf Q j ∪ readSet pf (f (Q.run pf).1) j := by
  induction Q with
  | done b => simp [bind]
  | read j0 p next ih =>
    show readSet pf (Query.read j0 p fun a => bind (next a) f) j = _
    rw [run_read_fst]
    by_cases hj : j = j0
    · subst hj
      rw [readSet_read_self, readSet_read_self, ih, Finset.insert_union]
    · rw [readSet_read_of_ne pf p _ hj, readSet_read_of_ne pf p _ hj, ih]

theorem readsWithin_bind {R R' : (j : Fin k) → Finset (Fin (len (j.val + 1)))}
    {Q : Query Sym len k} {f : Bool → Query Sym len k} (hQ : ReadsWithin R Q)
    (hf : ∀ b, ReadsWithin R' (f b)) : ReadsWithin (fun j => R j ∪ R' j) (bind Q f) := by
  induction Q with
  | done b => exact readsWithin_union_right R (hf b)
  | read j p next ih => exact ⟨Finset.mem_union_left _ hQ.1, fun a => ih a (hQ.2 a)⟩

/-! ## Flattened vector reads -/

/-- read positions `ps` of string `j` in order, then continue on the list of answers -/
def readVec (j : Fin k) :
    List (Fin (len (j.val + 1))) → (List (Sym (j.val + 1)) → Query Sym len k) → Query Sym len k
  | [], cont => cont []
  | p :: ps, cont => .read j p (fun a => readVec j ps (fun as => cont (a :: as)))

theorem run_readVec_fst (pf : Seq (ProofString Sym len) k) (j : Fin k)
    (ps : List (Fin (len (j.val + 1)))) (cont : List (Sym (j.val + 1)) → Query Sym len k) :
    ((readVec j ps cont).run pf).1 = ((cont (ps.map (pf j))).run pf).1 := by
  induction ps generalizing cont with
  | nil => rfl
  | cons p ps ih => exact ih (fun as => cont (pf j p :: as))

theorem readSet_readVec_self (pf : Seq (ProofString Sym len) k) (j : Fin k)
    (ps : List (Fin (len (j.val + 1)))) (cont : List (Sym (j.val + 1)) → Query Sym len k) :
    readSet pf (readVec j ps cont) j = ps.toFinset ∪ readSet pf (cont (ps.map (pf j))) j := by
  induction ps generalizing cont with
  | nil => simp [readVec]
  | cons p ps ih =>
    show readSet pf (Query.read j p fun a => readVec j ps (fun as => cont (a :: as))) j = _
    rw [readSet_read_self, ih, List.toFinset_cons, Finset.insert_union]
    rfl

theorem readSet_readVec_of_ne (pf : Seq (ProofString Sym len) k) {j j' : Fin k}
    (ps : List (Fin (len (j.val + 1)))) (cont : List (Sym (j.val + 1)) → Query Sym len k)
    (h : j' ≠ j) :
    readSet pf (readVec j ps cont) j' = readSet pf (cont (ps.map (pf j))) j' := by
  induction ps generalizing cont with
  | nil => rfl
  | cons p ps ih =>
    show readSet pf (Query.read j p fun a => readVec j ps (fun as => cont (a :: as))) j' = _
    rw [readSet_read_of_ne pf p _ h, ih]
    rfl

theorem readsWithin_readVec {R : (j : Fin k) → Finset (Fin (len (j.val + 1)))} (j : Fin k)
    {ps : List (Fin (len (j.val + 1)))} {cont : List (Sym (j.val + 1)) → Query Sym len k}
    (hps : ∀ p ∈ ps, p ∈ R j) (hcont : ∀ as, ReadsWithin R (cont as)) :
    ReadsWithin R (readVec j ps cont) := by
  induction ps generalizing cont with
  | nil => exact hcont []
  | cons p ps ih =>
    exact ⟨hps p List.mem_cons_self,
      fun a => ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) (fun as => hcont (a :: as))⟩

end QueryLemmas

/-- reading row `x` of an I03 word (positions `cellIdx h x 0, …, cellIdx h x (m-1)`) reads exactly
the `m` cells `I03.rowCells h x` -/
theorem toFinset_ofFn_cellIdx {p q : ℕ} {sh : Zook.Char2.Bsm2.Shape} {r n m : ℕ}
    (h : Zook.Char2.Bsm2.len p q sh r = n * m) (x : Fin n) :
    (List.ofFn (Zook.Char2.Capstone.I03.cellIdx h x)).toFinset = Zook.Char2.Capstone.I03.rowCells h x := by
  ext pos
  simp [Zook.Char2.Capstone.I03.rowCells, List.mem_ofFn]

/-! ## Contract bridge -/

/-- read lists of card `≤ q` give the contract's `QueryComplexity q` -/
theorem queryComplexity_of_readsWithin {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ}
    {Rand : ℕ → Type} (π : IOP Stmt Wit Sym len Rand Coins)
    (L : Stmt → Seq Rand π.rounds → (j : Fin π.rounds) → Finset (Fin (len (j.val + 1))))
    (hL : ∀ x ρ, ReadsWithin (L x ρ) (π.verifier x ρ)) (q : ℕ → Stmt → ℕ)
    (hq : ∀ x ρ j, (L x ρ j).card ≤ q (j.val + 1) x) : π.QueryComplexity q :=
  fun x ρ pf j => le_trans (card_readSet_le (hL x ρ) pf j) (hq x ρ j)

/-! ## The frozen target -/

theorem lread : G06R2.V00.lread :=
  fun _ _ _ _ _ _ _ hQ hA => run_eq_of_agreeOn hQ hA

theorem card : G06R2.V00.card :=
  fun _ _ _ _ _ hQ pf j => card_readSet_le hQ pf j

theorem mono : G06R2.V00.mono :=
  fun _ _ _ _ _ _ hQ hR => readsWithin_mono hQ hR

theorem target : G06R2.V00.Target := ⟨lread, card, mono⟩

end Zook.Char2.Capstone.V00
