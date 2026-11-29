import Zook.Char2.Capstone.Work.I03
import IOPKnowledge.Query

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

Reuse: the generic read-set / answer-table / locality laws now live in z-lean's
`IOPKnowledge.Query` (namespace `IOPKnowledge.Query`, module `IOPKnowledge/Query.lean`); this file
keeps every public name here by `export` and, for the lemmas whose statements mention the frozen
`G06R2.ReadsWithin`/`G06R2.AgreeOn`, by thin theorems through `readsWithin_iff` (the library
defines the same two predicates by the same recursion). Their query bounds are for the contract's
`Query`, not for `OracleComp` free monads (ArkLib/VCVio `IsQueryBound`).
-/

open IOPContract

namespace Zook.Char2.Capstone.V00

open G06R2

export IOPKnowledge.Query
  (run_done run_read_fst run_read_snd run_read_snd_self run_read_snd_of_ne readSet mem_readSet
    readSet_done readSet_read_self readSet_read_of_ne card_readSet_read_self_le run_snd_eq_none_or
    run_snd_eq numReads sum_card_readSet_le_numReads bind readVec)

section QueryLemmas
variable {Sym : ℕ → Type} {len : ℕ → ℕ} {k : ℕ}

/-- the frozen `G06R2.ReadsWithin` is the library's `IOPKnowledge.Query.ReadsWithin` -/
theorem readsWithin_iff {R : (j : Fin k) → Finset (Fin (len (j.val + 1)))} (Q : Query Sym len k) :
    ReadsWithin R Q ↔ IOPKnowledge.Query.ReadsWithin R Q := by
  induction Q with
  | done b => exact Iff.rfl
  | read j p next ih =>
    exact and_congr Iff.rfl (forall_congr' fun a => ih a)

/-! ## `ReadsWithin` bounds the read set on every path -/

theorem readSet_subset_of_readsWithin {R : (j : Fin k) → Finset (Fin (len (j.val + 1)))}
    {Q : Query Sym len k} (hQ : ReadsWithin R Q) (pf : Seq (ProofString Sym len) k) (j : Fin k) :
    readSet pf Q j ⊆ R j :=
  IOPKnowledge.Query.readSet_subset_of_readsWithin ((readsWithin_iff Q).1 hQ) pf j

theorem card_readSet_le {R : (j : Fin k) → Finset (Fin (len (j.val + 1)))}
    {Q : Query Sym len k} (hQ : ReadsWithin R Q) (pf : Seq (ProofString Sym len) k) (j : Fin k) :
    (readSet pf Q j).card ≤ (R j).card :=
  IOPKnowledge.Query.card_readSet_le ((readsWithin_iff Q).1 hQ) pf j

/-! ## The frozen components -/

/-- V00.1 (L-READ) -/
theorem run_eq_of_agreeOn {R : (j : Fin k) → Finset (Fin (len (j.val + 1)))}
    {Q : Query Sym len k} {pf pf' : Seq (ProofString Sym len) k} (hQ : ReadsWithin R Q)
    (hA : AgreeOn R pf pf') : Q.run pf = Q.run pf' :=
  IOPKnowledge.Query.run_eq_of_agreeOn ((readsWithin_iff Q).1 hQ) hA

/-- V00.3 -/
theorem readsWithin_mono {R R' : (j : Fin k) → Finset (Fin (len (j.val + 1)))}
    {Q : Query Sym len k} (hQ : ReadsWithin R Q) (hR : ∀ j, R j ⊆ R' j) : ReadsWithin R' Q :=
  (readsWithin_iff Q).2 (IOPKnowledge.Query.readsWithin_mono ((readsWithin_iff Q).1 hQ) hR)

theorem readsWithin_union_right (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    {R' : (j : Fin k) → Finset (Fin (len (j.val + 1)))} {Q : Query Sym len k}
    (hQ : ReadsWithin R' Q) : ReadsWithin (fun j => R j ∪ R' j) Q :=
  readsWithin_mono hQ fun _ => Finset.subset_union_right

end QueryLemmas

/-! ## Contract bridge -/

/-- read lists of card `≤ q` give the contract's `QueryComplexity q` -/
theorem queryComplexity_of_readsWithin {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ}
    {Rand : ℕ → Type} (π : IOP Stmt Wit Sym len Rand Coins)
    (L : Stmt → Seq Rand π.rounds → (j : Fin π.rounds) → Finset (Fin (len (j.val + 1))))
    (hL : ∀ x ρ, ReadsWithin (L x ρ) (π.verifier x ρ)) (q : ℕ → Stmt → ℕ)
    (hq : ∀ x ρ j, (L x ρ j).card ≤ q (j.val + 1) x) : π.QueryComplexity q :=
  IOPKnowledge.Query.queryComplexity_of_readsWithin π L (fun x ρ => (readsWithin_iff _).1 (hL x ρ))
    q hq

/-! ## The frozen target -/

theorem lread : G06R2.V00.lread :=
  fun _ _ _ _ _ _ _ hQ hA => run_eq_of_agreeOn hQ hA

theorem card : G06R2.V00.card :=
  fun _ _ _ _ _ hQ pf j => card_readSet_le hQ pf j

theorem mono : G06R2.V00.mono :=
  fun _ _ _ _ _ _ hQ hR => readsWithin_mono hQ hR

theorem target : G06R2.V00.Target := ⟨lread, card, mono⟩

end Zook.Char2.Capstone.V00
