import Zook.Char2.Capstone.Work.P05
import Zook.Char2.Capstone.TargetsProfiles

/-!
# V01 — per-round query bounds of the actual Zook.Char2 verifier

Task V01 ("Per-round actual verifier query bounds"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 7 (namespace `G06R2`):

* `G06R2.V01.perRound readList := ∀ ρ j, (readList ρ j).card ≤ queriesOf sh (roundKind (ell p q) sh (j+1))`
* `G06R2.V01.Target P idx prover verifier κ := Generic.Targets.queriesFor (mkModel P idx prover verifier κ)`,
  i.e. the contract's `QueryComplexity (queries p q P.shape)` for the model's protocol.

Both are PROVED upstream (P01 `perRound_holds` / `queriesFor_verifier`, via V00
`queryComplexity_of_readsWithin`; P05 `v01` at the named model). This module restates them with the
exact frozen types and adds:

1. **Every path, per round** (§2). For every statement, challenge sequence and ARBITRARY proof
   strings (accepting or rejecting path alike), the set of DISTINCT positions of string `j` that
   the actual verifier `P01.verifier` reads (`V00.readSet`, literally the contract's count
   `univ.filter (isSome ∘ answers j)`, so repeated positions are counted once) has card
   `≤ queriesOf sh (roundKind (ell p q) sh (j+1))` = the frozen `queries p q sh (j+1) x`.
   Rejecting paths exist (P01 non-vacuity) and obey the same bound (`rejecting_path_bounded`).
2. **Per-kind count formulas** (§3), at the I02 round indices: `commitW1` `m_0·t_0`, `maskSum` 1,
   `front` 3, `commitW2` `t2`, `gadget` 2, `fold` 2, `switch s` `m_{s+1}·t_{s+1}` (the next level's
   rows, all `m` cells each), `blinders` `t_{S−1} + t2 + 1`, `terminal` `N_S + K2`; the barrier
   (round 0 and rounds `> k`) 0. Each is stated both for the frozen `queries` function and for the
   actual verifier's distinct read set.
3. **Total** (§4): `Σ_r queriesOf (kind r)` over the schedule EQUALS the interface counter
   `readBound ℓ sh = 3ℓ + 3 + 2Σμ + Σ m_s t_s + 1 + N_S + K2 + t_{S−1} + 2 t2` (SPEC v3.3 §12.2
   "Distinct reads"), for every shape (no admissibility hypothesis). Hence the actual verifier's
   total distinct reads are `≤ readBound (ell p q) sh` on every path.
4. **Profiles** (§5): the per-round lists `(schedule ℓ sh).map (queriesOf sh)` at SM-R 2^16 / 2^20 /
   2^24 (and the 2^24 fallback) by `decide`; their sums 5,637 / 7,678 / 9,654 (9,757) by `decide`
   independently and via §4 + `TargetsProfiles.smr*_reads`; and the named model's actual verifier
   at `p = 64`, `q = 2^k − 64`, `P.shape = smr*` reads at most that many distinct cells in total.

Scope: query COUNTS only (distinct cells per proof string). No claim on verifier work, field
operations or randomness, and no claim that the bounds are tight (they are upper bounds: a query
tuple with repeated indices reads fewer rows).

No `sorry`, no `axiom`, no `native_decide`.
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.V01

/-! ## 1. The frozen targets (re-exported with the exact frozen types) -/

section Frozen
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- **frozen `G06R2.V01.perRound`** for the actual read list (`M02.readList`, P01's slot) -/
theorem perRound : G06R2.V01.perRound (F := F) (p := p) (q := q) (sh := sh) M02.readList :=
  P01.perRound_holds

/-- **frozen `G06R2.V01.Target`** for the actual verifier `P01.verifier P.code idx.denote`, every
prover slot and every ledger -/
theorem target [CharP F 2] (P : Params F p q) (idx : SparseIndex F p q)
    (prover : ProverFn F p q P.shape) (κ : Ledger F p) :
    G06R2.V01.Target P idx prover (P01.verifier P.code idx.denote) κ :=
  P01.queriesFor_verifier P idx prover κ

/-- **frozen `G06R2.V01.Target` at the named model** (P05 slots, declared ledger of mode `mode`) -/
theorem target_named [CharP F 2] (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    G06R2.V01.Target P idx (P05.bizookProver P idx) (P05.bizookVerifier P idx)
      (P05.bizookLedger P mode) :=
  P05.v01 P idx mode

/-- the same at the generic CA parameter `(ca, ca2)` (the H00/V03 quantification) -/
theorem target_namedCA [CharP F 2] (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts)
    (ca2 : ℕ) :
    G06R2.V01.Target P idx (P05.bizookProver P idx) (P05.bizookVerifier P idx)
      (P05.bizookLedgerCA P ca ca2) :=
  P05.queriesFor P idx ca ca2

/-- the frozen target unfolded: the named model's protocol has the contract's `QueryComplexity` with
EXACTLY the frozen per-round function `queries p q P.shape` -/
theorem queryComplexity_named [CharP F 2] (P : Params F p q) (idx : SparseIndex F p q)
    (mode : G4Mode) :
    (P05.bizookModel P idx mode).protocol.QueryComplexity (queries p q P.shape) :=
  P05.v01 P idx mode

/-- the model's `bounds.queries` IS the frozen `queries p q P.shape` -/
theorem bounds_queries_named [CharP F 2] (P : Params F p q) (idx : SparseIndex F p q)
    (mode : G4Mode) : (P05.bizookModel P idx mode).bounds.queries = queries p q P.shape := rfl

end Frozen

/-! ## 2. The actual verifier, every path, per round -/

section Paths
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)

/-- the contract's count (`QueryComplexity`) is `V00.readSet`: a `Finset` of positions, so a position
read several times is counted once -/
theorem contractCount_eq (x : Fin p → F) (ρ : Chals F p q sh) (pf : Proofs F p q sh)
    (j : Fin (roundsOf p q sh)) :
    (Finset.univ.filter fun pos => (((P01.verifier b cs x ρ).run pf).2 j pos).isSome) =
      V00.readSet pf (P01.verifier b cs x ρ) j := rfl

/-- **per-round bound on every path**: distinct positions of string `j` read by the actual verifier,
for any statement, challenges and ARBITRARY proof strings, are at most `queriesOf` of the round's
kind -/
theorem readSet_card_le (x : Fin p → F) (ρ : Chals F p q sh) (pf : Proofs F p q sh)
    (j : Fin (roundsOf p q sh)) :
    (V00.readSet pf (P01.verifier b cs x ρ) j).card ≤
      queriesOf sh (roundKind (ell p q) sh (j.val + 1)) := by
  rw [P01.readSet_verifier]
  exact perRound ρ j

/-- the same against the frozen per-round function `queries p q sh` -/
theorem readSet_card_le_queries (x : Fin p → F) (ρ : Chals F p q sh) (pf : Proofs F p q sh)
    (j : Fin (roundsOf p q sh)) :
    (V00.readSet pf (P01.verifier b cs x ρ) j).card ≤ queries p q sh (j.val + 1) x :=
  readSet_card_le b cs x ρ pf j

/-- the bound for a round of known kind `k` -/
theorem readSet_card_le_of_kind (x : Fin p → F) (ρ : Chals F p q sh) (pf : Proofs F p q sh)
    (j : Fin (roundsOf p q sh)) {k : RoundKind} (hk : roundKind (ell p q) sh (j.val + 1) = k) :
    (V00.readSet pf (P01.verifier b cs x ρ) j).card ≤ queriesOf sh k :=
  hk ▸ readSet_card_le b cs x ρ pf j

/-- **rejection paths**: whatever the decision bit, the per-round bound holds -/
theorem readSet_card_le_of_decision (x : Fin p → F) (ρ : Chals F p q sh) (pf : Proofs F p q sh)
    (d : Bool) (_hd : ((P01.verifier b cs x ρ).run pf).1 = d) (j : Fin (roundsOf p q sh)) :
    (V00.readSet pf (P01.verifier b cs x ρ) j).card ≤
      queriesOf sh (roundKind (ell p q) sh (j.val + 1)) :=
  readSet_card_le b cs x ρ pf j

/-- rejecting paths EXIST for every statement and challenge sequence (P01 non-vacuity), and they are
bounded per round -/
theorem rejecting_path_bounded (x : Fin p → F) (ρ : Chals F p q sh) :
    ∃ pf : Proofs F p q sh, ((P01.verifier b cs x ρ).run pf).1 = false ∧
      ∀ j : Fin (roundsOf p q sh), (V00.readSet pf (P01.verifier b cs x ρ) j).card ≤
        queriesOf sh (roundKind (ell p q) sh (j.val + 1)) := by
  obtain ⟨_, pf', _, h'⟩ := P01.verifier_nonconst b cs x ρ
  exact ⟨pf', h', readSet_card_le b cs x ρ pf'⟩

/-- accepting paths exist too, with the same bound -/
theorem accepting_path_bounded (x : Fin p → F) (ρ : Chals F p q sh) :
    ∃ pf : Proofs F p q sh, ((P01.verifier b cs x ρ).run pf).1 = true ∧
      ∀ j : Fin (roundsOf p q sh), (V00.readSet pf (P01.verifier b cs x ρ) j).card ≤
        queriesOf sh (roundKind (ell p q) sh (j.val + 1)) := by
  obtain ⟨pf, _, h, _⟩ := P01.verifier_nonconst b cs x ρ
  exact ⟨pf, h, readSet_card_le b cs x ρ pf⟩

end Paths

/-! ## 3. Per-kind count formulas at the I02 round indices -/

section Kinds
variable {F : Type} {p q : ℕ} {sh : Shape} (x : Fin p → F)

theorem queries_commitW1 : queries p q sh 1 x = sh.level0.m * sh.level0.t := by
  simp only [queries, roundKind_one, queriesOf]

theorem queries_maskSum : queries p q sh 2 x = 1 := by
  simp only [queries, I02.roundKind_two, queriesOf]

theorem queries_front {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ ell p q) : queries p q sh (2 + i) x = 3 := by
  simp only [queries, I02.roundKind_front _ _ h1 h2, queriesOf]

theorem queries_commitW2 : queries p q sh (ell p q + 3) x = sh.aux.t2 := by
  simp only [queries, I02.roundKind_commitW2, queriesOf]

theorem queries_gadget : queries p q sh (ell p q + 4) x = 2 := by
  simp only [queries, I02.roundKind_gadget, queriesOf]

theorem queries_fold {s i : ℕ} (hs : s < sh.S) (h1 : 1 ≤ i) (h2 : i ≤ (sh.levelAt s).μ) :
    queries p q sh (foldIdx (ell p q) sh s i) x = 2 := by
  simp only [queries, I02.roundKind_fold _ _ hs h1 h2, queriesOf]

/-- switch `s → s+1`: the rows of the NEXT level at its query tuple, all `m_{s+1}` cells per row -/
theorem queries_switch {s : ℕ} (hs : s + 1 < sh.S) :
    queries p q sh (switchIdx (ell p q) sh s) x = (sh.levelAt (s + 1)).m * (sh.levelAt (s + 1)).t := by
  simp only [queries, I02.roundKind_switch _ _ hs, queriesOf]

theorem queries_blind : queries p q sh (blindIdx (ell p q) sh) x = sh.last.t + sh.aux.t2 + 1 := by
  simp only [queries, I02.roundKind_blind, queriesOf]

theorem queries_term : queries p q sh (termIdx (ell p q) sh) x = sh.NS + sh.K2 := by
  simp only [queries, I02.roundKind_term, queriesOf]

theorem queries_zero : queries p q sh 0 x = 0 := rfl

theorem queries_gt {r : ℕ} (h : roundsOf p q sh < r) : queries p q sh r x = 0 := by
  simp only [queries, I02.roundKind_gt_length _ _ h, queriesOf]

end Kinds

section KindsActual
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
  (x : Fin p → F) (ρ : Chals F p q sh) (pf : Proofs F p q sh) (j : Fin (roundsOf p q sh))


/-- `W1` (string 0): at most `t_0` rows of `m_0` cells -/
theorem reads_commitW1 (hj : j.val = 0) : (V00.readSet pf (P01.verifier b cs x ρ) j).card ≤ sh.level0.m * sh.level0.t :=
  (readSet_card_le_queries b cs x ρ pf j).trans_eq (by rw [hj]; exact queries_commitW1 x)

theorem reads_maskSum (hj : j.val + 1 = 2) : (V00.readSet pf (P01.verifier b cs x ρ) j).card ≤ 1 :=
  (readSet_card_le_queries b cs x ρ pf j).trans_eq (by rw [hj]; exact queries_maskSum x)

theorem reads_front {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ ell p q) (hj : j.val + 1 = 2 + i) :
    (V00.readSet pf (P01.verifier b cs x ρ) j).card ≤ 3 :=
  (readSet_card_le_queries b cs x ρ pf j).trans_eq (by rw [hj]; exact queries_front x h1 h2)

theorem reads_commitW2 (hj : j.val + 1 = ell p q + 3) : (V00.readSet pf (P01.verifier b cs x ρ) j).card ≤ sh.aux.t2 :=
  (readSet_card_le_queries b cs x ρ pf j).trans_eq (by rw [hj]; exact queries_commitW2 x)

theorem reads_gadget (hj : j.val + 1 = ell p q + 4) : (V00.readSet pf (P01.verifier b cs x ρ) j).card ≤ 2 :=
  (readSet_card_le_queries b cs x ρ pf j).trans_eq (by rw [hj]; exact queries_gadget x)

theorem reads_fold {s i : ℕ} (hs : s < sh.S) (h1 : 1 ≤ i) (h2 : i ≤ (sh.levelAt s).μ)
    (hj : j.val + 1 = foldIdx (ell p q) sh s i) : (V00.readSet pf (P01.verifier b cs x ρ) j).card ≤ 2 :=
  (readSet_card_le_queries b cs x ρ pf j).trans_eq (by rw [hj]; exact queries_fold x hs h1 h2)

theorem reads_switch {s : ℕ} (hs : s + 1 < sh.S) (hj : j.val + 1 = switchIdx (ell p q) sh s) :
    (V00.readSet pf (P01.verifier b cs x ρ) j).card ≤ (sh.levelAt (s + 1)).m * (sh.levelAt (s + 1)).t :=
  (readSet_card_le_queries b cs x ρ pf j).trans_eq (by rw [hj]; exact queries_switch x hs)

theorem reads_blind (hj : j.val + 1 = blindIdx (ell p q) sh) :
    (V00.readSet pf (P01.verifier b cs x ρ) j).card ≤ sh.last.t + sh.aux.t2 + 1 :=
  (readSet_card_le_queries b cs x ρ pf j).trans_eq (by rw [hj]; exact queries_blind x)

theorem reads_term (hj : j.val + 1 = termIdx (ell p q) sh) : (V00.readSet pf (P01.verifier b cs x ρ) j).card ≤ sh.NS + sh.K2 :=
  (readSet_card_le_queries b cs x ρ pf j).trans_eq (by rw [hj]; exact queries_term x)

end KindsActual

/-! ## 4. Total: the per-round counts sum to `readBound` (SPEC §12.2 distinct reads) -/

section Total

theorem sum_getD_eq {α : Type} (f : α → ℕ) (d : α) :
    ∀ l : List α, ∑ j : Fin l.length, f (l.getD j.val d) = (l.map f).sum
  | [] => by simp
  | a :: l => by
    show ∑ j : Fin (l.length + 1), f ((a :: l).getD j.val d) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ,
      List.getD_cons_succ, List.map_cons, List.sum_cons]
    rw [sum_getD_eq f d l]

theorem sum_map_foldsOf (sh : Shape) (s μ : ℕ) : ((foldsOf s μ).map (queriesOf sh)).sum = 2 * μ := by
  simp only [foldsOf, List.map_map]
  rw [show (queriesOf sh ∘ fun j => RoundKind.fold s (j + 1)) = fun _ => 2 from rfl,
    List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, mul_comm]

/-- the back block (folds and switches) from stage `s` on -/
theorem sum_map_backRounds (sh : Shape) :
    ∀ (L : List LevelShape) (s : ℕ), sh.levels.drop s = L →
      ((backRounds s L).map (queriesOf sh)).sum =
        2 * (L.map LevelShape.μ).sum + ((L.drop 1).map fun l => l.m * l.t).sum
  | [], _, _ => by simp [backRounds]
  | [l], s, _ => by simp [backRounds, sum_map_foldsOf]
  | l :: l' :: rest, s, h => by
    have hl' : sh.levelAt (s + 1) = l' := by
      have : (sh.levels.drop s)[1]? = some l' := by rw [h]; rfl
      rw [List.getElem?_drop] at this
      simp [Shape.levelAt, List.getD_eq_getElem?_getD, this]
    have hd : sh.levels.drop (s + 1) = l' :: rest := by
      rw [← List.drop_drop, h]; rfl
    simp only [backRounds, List.map_append, List.sum_append, sum_map_foldsOf, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, queriesOf, hl',
      sum_map_backRounds sh (l' :: rest) (s + 1) hd]
    simp only [List.drop_succ_cons, List.drop_zero, List.map_cons, List.sum_cons]
    ring

theorem sum_map_frontRounds (sh : Shape) (a ℓ b : ℕ) :
    ((frontRounds a ℓ b).map (queriesOf sh)).sum = sh.level0.m * sh.level0.t + 1 + 3 * ℓ + sh.aux.t2 + 2 := by
  simp only [frontRounds, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, List.map_map]
  rw [show (queriesOf sh ∘ fun j => RoundKind.front (j + 1)) = fun _ => 3 from rfl,
    List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  simp only [queriesOf]
  ring

/-- `m_0 t_0 + Σ_{s ≥ 1} m_s t_s = Σ_s m_s t_s` (also for `levels = []`: the default level has
`t = 0`) -/
theorem level0_add_drop (sh : Shape) :
    sh.level0.m * sh.level0.t + ((sh.levels.drop 1).map fun l => l.m * l.t).sum =
      (sh.levels.map fun l => l.m * l.t).sum := by
  rcases h : sh.levels with _ | ⟨l, rest⟩
  · simp [Shape.level0, h]; exact Or.inr rfl
  · simp [Shape.level0, h]

/-- **the per-round query counts of the schedule sum to the interface counter `readBound`**, i.e.
SPEC v3.3 §12.2 "Distinct reads" `3ℓ + 3 + 2Σμ + Σ m_s t_s + 1 + N_S + K2 + t_{S−1} + 2t2`; every
shape, no admissibility -/
theorem sum_schedule_queriesOf (ℓ : ℕ) (sh : Shape) :
    ((schedule ℓ sh).map (queriesOf sh)).sum = readBound ℓ sh := by
  have hb := sum_map_backRounds sh sh.levels 0 rfl
  have h0 := level0_add_drop sh
  simp only [schedule, List.map_append, List.sum_append, sum_map_frontRounds, hb, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, queriesOf]
  unfold readBound Shape.sumMu
  omega

/-- the frozen `queries` summed over all rounds `1..k` -/
theorem sum_queries {F : Type} (p q : ℕ) (sh : Shape) (x : Fin p → F) :
    ∑ j : Fin (roundsOf p q sh), queries p q sh (j.val + 1) x = readBound (ell p q) sh := by
  rw [← sum_schedule_queriesOf]
  exact sum_getD_eq (queriesOf sh) RoundKind.barrier (schedule (ell p q) sh)

section Actual
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)

/-- **total distinct reads of the actual verifier on every path** `≤ readBound (ell p q) sh` -/
theorem total_reads_le (x : Fin p → F) (ρ : Chals F p q sh) (pf : Proofs F p q sh) :
    ∑ j, (V00.readSet pf (P01.verifier b cs x ρ) j).card ≤ readBound (ell p q) sh := by
  rw [← sum_queries p q sh x]
  exact Finset.sum_le_sum fun j _ => readSet_card_le_queries b cs x ρ pf j

/-- the total for the named model's verifier, through `P.shape` -/
theorem total_reads_named [CharP F 2] (P : Params F p q) (idx : SparseIndex F p q) (x : Fin p → F)
    (ρ : Chals F p q P.shape) (pf : Proofs F p q P.shape) :
    ∑ j, (V00.readSet pf (P05.bizookVerifier P idx x ρ) j).card ≤ readBound (ell p q) P.shape :=
  total_reads_le P.code idx.denote x ρ pf

end Actual
end Total

/-! ## 5. Exhibited SM-R profiles (`p = 64`, `N = p + q = 2^k`) -/

section Profiles
open G06R2.Profiles

/-- SM-R 2^16 per-round counts: `W1, mask, 16 front, W2, gadget, 4 folds, switch, 4 folds,
blinders, terminal` -/
theorem smr16_perRound : (schedule 16 smr16).map (queriesOf smr16) =
    [2432, 1] ++ List.replicate 16 3 ++ [127, 2] ++ List.replicate 4 2 ++ [2192] ++
      List.replicate 4 2 ++ [265, 554] := by decide

theorem smr20_perRound : (schedule 20 smr20).map (queriesOf smr20) =
    [2416, 1] ++ List.replicate 20 3 ++ [133, 2] ++ List.replicate 4 2 ++ [1984] ++
      List.replicate 4 2 ++ [2208] ++ List.replicate 4 2 ++ [272, 578] := by decide

theorem smr24_perRound : (schedule 24 smr24).map (queriesOf smr24) =
    [2416, 1] ++ List.replicate 24 3 ++ [131, 2] ++ List.replicate 4 2 ++ [1968] ++
      List.replicate 4 2 ++ [1984] ++ List.replicate 4 2 ++ [2208] ++ List.replicate 4 2 ++
      [270, 570] := by decide

/-- independent kernel checks of the totals (no use of §4) -/
theorem smr16_sum : ((schedule 16 smr16).map (queriesOf smr16)).sum = 5637 := by decide
theorem smr20_sum : ((schedule 20 smr20).map (queriesOf smr20)).sum = 7678 := by decide
theorem smr24_sum : ((schedule 24 smr24).map (queriesOf smr24)).sum = 9654 := by decide
theorem smr24fb_sum : ((schedule 24 smr24fb).map (queriesOf smr24fb)).sum = 9757 := by decide

/-- the same totals via §4 and the frozen interface counter checks `TargetsProfiles.smr*_reads` -/
theorem smr16_sum' : ((schedule 16 smr16).map (queriesOf smr16)).sum = 5637 :=
  (sum_schedule_queriesOf 16 smr16).trans smr16_reads
theorem smr20_sum' : ((schedule 20 smr20).map (queriesOf smr20)).sum = 7678 :=
  (sum_schedule_queriesOf 20 smr20).trans smr20_reads
theorem smr24_sum' : ((schedule 24 smr24).map (queriesOf smr24)).sum = 9654 :=
  (sum_schedule_queriesOf 24 smr24).trans smr24_reads
theorem smr24fb_sum' : ((schedule 24 smr24fb).map (queriesOf smr24fb)).sum = 9757 :=
  (sum_schedule_queriesOf 24 smr24fb).trans smr24fb_reads

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- **SM-R 2^16**: the named model's actual verifier reads at most 5,637 distinct cells in total,
on every path -/
theorem named_reads_smr16 (P : Params F 64 (2 ^ 16 - 64)) (hP : P.shape = smr16)
    (idx : SparseIndex F 64 (2 ^ 16 - 64)) (x : Fin 64 → F) (ρ : Chals F 64 (2 ^ 16 - 64) P.shape)
    (pf : Proofs F 64 (2 ^ 16 - 64) P.shape) :
    ∑ j, (V00.readSet pf (P05.bizookVerifier P idx x ρ) j).card ≤ 5637 :=
  (total_reads_named P idx x ρ pf).trans_eq (by rw [hP, ell_16, smr16_reads])

/-- **SM-R 2^20**: at most 7,678 distinct cells -/
theorem named_reads_smr20 (P : Params F 64 (2 ^ 20 - 64)) (hP : P.shape = smr20)
    (idx : SparseIndex F 64 (2 ^ 20 - 64)) (x : Fin 64 → F) (ρ : Chals F 64 (2 ^ 20 - 64) P.shape)
    (pf : Proofs F 64 (2 ^ 20 - 64) P.shape) :
    ∑ j, (V00.readSet pf (P05.bizookVerifier P idx x ρ) j).card ≤ 7678 :=
  (total_reads_named P idx x ρ pf).trans_eq (by rw [hP, ell_20, smr20_reads])

/-- **SM-R 2^24**: at most 9,654 distinct cells (factor 1) -/
theorem named_reads_smr24 (P : Params F 64 (2 ^ 24 - 64)) (hP : P.shape = smr24)
    (idx : SparseIndex F 64 (2 ^ 24 - 64)) (x : Fin 64 → F) (ρ : Chals F 64 (2 ^ 24 - 64) P.shape)
    (pf : Proofs F 64 (2 ^ 24 - 64) P.shape) :
    ∑ j, (V00.readSet pf (P05.bizookVerifier P idx x ρ) j).card ≤ 9654 :=
  (total_reads_named P idx x ρ pf).trans_eq (by rw [hP, ell_24, smr24_reads])

/-- **SM-R 2^24, column-union fallback**: at most 9,757 distinct cells -/
theorem named_reads_smr24fb (P : Params F 64 (2 ^ 24 - 64)) (hP : P.shape = smr24fb)
    (idx : SparseIndex F 64 (2 ^ 24 - 64)) (x : Fin 64 → F) (ρ : Chals F 64 (2 ^ 24 - 64) P.shape)
    (pf : Proofs F 64 (2 ^ 24 - 64) P.shape) :
    ∑ j, (V00.readSet pf (P05.bizookVerifier P idx x ρ) j).card ≤ 9757 :=
  (total_reads_named P idx x ρ pf).trans_eq (by rw [hP, ell_24, smr24fb_reads])

end Profiles

end Zook.Char2.Capstone.V01
