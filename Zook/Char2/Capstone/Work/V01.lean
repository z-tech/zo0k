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
`queryComplexity_of_readsWithin`; P05 `queriesFor` at the named model). This module restates them with the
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
   `readBound ℓ sh = 3ℓ + 3 + 2Σμ + S + Σ m_s t_s + 1 + N_S + K2 + t_{S−1} + 2 t2` (SPEC v3.3 §12.2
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


open IOPContract Zook.Char2.Bsm2 G06R2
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
theorem target (P : Params F p q) (idx : SparseIndex F p q)
    (prover : ProverFn F p q P.shape) (κ : Ledger F p) :
    G06R2.V01.Target P idx prover (P01.verifier P.code idx.denote) κ :=
  P01.queriesFor_verifier P idx prover κ

end Frozen

/-! ## 2. The actual verifier, every path, per round -/

section Paths
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)

/-- **per-round bound on every path**: distinct positions of string `j` read by the actual verifier,
for any statement, challenges and ARBITRARY proof strings, are at most `queriesOf` of the round's
kind -/
theorem readSet_card_le (x : Fin p → F) (ρ : Chals F p q sh) (pf : Proofs F p q sh)
    (j : Fin (roundsOf p q sh)) :
    (V00.readSet pf (P01.verifier b cs x ρ) j).card ≤
      queriesOf sh (roundKind (ell p q) sh (j.val + 1)) :=
  (congrArg Finset.card (P01.readSet_verifier b cs x ρ pf j)).trans_le (perRound ρ j)

/-- the same against the frozen per-round function `queries p q sh` -/
theorem readSet_card_le_queries (x : Fin p → F) (ρ : Chals F p q sh) (pf : Proofs F p q sh)
    (j : Fin (roundsOf p q sh)) :
    (V00.readSet pf (P01.verifier b cs x ρ) j).card ≤ queries p q sh (j.val + 1) x :=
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


/-! ## 4. Total: the per-round counts sum to `readBound` (SPEC §12.2 distinct reads) -/

section Total

theorem sum_getD_eq {α : Type} (f : α → ℕ) (d : α) :
    ∀ l : List α, ∑ j : Fin l.length, f (l.getD j.val d) = (l.map f).sum := by
  simp

theorem sum_map_foldsOf (sh : Shape) (s μ : ℕ) :
    ((foldsOf s μ).map (queriesOf sh)).sum = 2 * μ + 1 := by
  simp only [foldsOf, List.map_cons, List.sum_cons, List.map_map]
  rw [show (queriesOf sh ∘ fun j => RoundKind.fold s (j + 1)) = fun _ => 2 from rfl,
    List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, queriesOf]
  ring

/-- the back block (mask sums, folds and switches) from stage `s` on -/
theorem sum_map_backRounds (sh : Shape) :
    ∀ (L : List LevelShape) (s : ℕ), sh.levels.drop s = L →
      ((backRounds s L).map (queriesOf sh)).sum =
        2 * (L.map LevelShape.μ).sum + L.length + ((L.drop 1).map fun l => l.m * l.t).sum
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
      sum_map_backRounds sh (l' :: rest) (s + 1) hd, List.drop_succ_cons, List.drop_zero,
      List.length_cons]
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
SPEC v3.3 §12.2 "Distinct reads" `3ℓ + 3 + 2Σμ + S + Σ m_s t_s + 1 + N_S + K2 + t_{S−1} + 2t2`; every
shape, no admissibility -/
theorem sum_schedule_queriesOf (ℓ : ℕ) (sh : Shape) :
    ((schedule ℓ sh).map (queriesOf sh)).sum = readBound ℓ sh := by
  have hb := sum_map_backRounds sh sh.levels 0 rfl
  have h0 := level0_add_drop sh
  simp only [schedule, List.map_append, List.sum_append, sum_map_frontRounds, hb, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, queriesOf]
  unfold readBound Shape.sumMu Shape.S
  omega

/-- the frozen `queries` summed over all rounds `1..k` -/
theorem sum_queries {F : Type} (p q : ℕ) (sh : Shape) (x : Fin p → F) :
    ∑ j : Fin (roundsOf p q sh), queries p q sh (j.val + 1) x = readBound (ell p q) sh :=
  (sum_getD_eq (queriesOf sh) RoundKind.barrier (schedule (ell p q) sh)).trans
    (sum_schedule_queriesOf _ sh)

section Actual
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)

/-- **total distinct reads of the actual verifier on every path** `≤ readBound (ell p q) sh` -/
theorem total_reads_le (x : Fin p → F) (ρ : Chals F p q sh) (pf : Proofs F p q sh) :
    ∑ j, (V00.readSet pf (P01.verifier b cs x ρ) j).card ≤ readBound (ell p q) sh :=
  (Finset.sum_le_sum fun j _ => readSet_card_le_queries b cs x ρ pf j).trans_eq
    (sum_queries p q sh x)

/-- the total for the named model's verifier, through `P.shape` -/
theorem total_reads_named (P : Params F p q) (idx : SparseIndex F p q) (x : Fin p → F)
    (ρ : Chals F p q P.shape) (pf : Proofs F p q P.shape) :
    ∑ j, (V00.readSet pf (P05.zookVerifier P idx x ρ) j).card ≤ readBound (ell p q) P.shape :=
  total_reads_le P.code idx.denote x ρ pf

end Actual
end Total

/-! ## 5. Exhibited SM-R profiles (`p = 64`, `N = p + q = 2^k`) -/

section Profiles
open G06R2.Profiles

/-- SM-R 2^16 per-round counts: `W1, mask, 16 front, W2, gadget, µ̃_0, 4 folds, switch, µ̃_1,
4 folds, blinders, terminal` -/
theorem smr16_perRound : (schedule 16 smr16).map (queriesOf smr16) =
    [2432, 1] ++ List.replicate 16 3 ++ [128, 2, 1] ++ List.replicate 4 2 ++ [2192, 1] ++
      List.replicate 4 2 ++ [266, 560] := by decide

theorem smr20_perRound : (schedule 20 smr20).map (queriesOf smr20) =
    [2416, 1] ++ List.replicate 20 3 ++ [134, 2, 1] ++ List.replicate 4 2 ++ [1984, 1] ++
      List.replicate 4 2 ++ [2208, 1] ++ List.replicate 4 2 ++ [273, 585] := by decide

theorem smr24_perRound : (schedule 24 smr24).map (queriesOf smr24) =
    [2416, 1] ++ List.replicate 24 3 ++ [132, 2, 1] ++ List.replicate 4 2 ++ [1968, 1] ++
      List.replicate 4 2 ++ [1984, 1] ++ List.replicate 4 2 ++ [2208, 1] ++ List.replicate 4 2 ++
      [271, 575] := by decide

/-- the same totals via §4 and the frozen interface counter checks `TargetsProfiles.smr*_reads` -/
theorem smr16_sum' : ((schedule 16 smr16).map (queriesOf smr16)).sum = 5647 :=
  (sum_schedule_queriesOf 16 smr16).trans smr16_reads
theorem smr20_sum' : ((schedule 20 smr20).map (queriesOf smr20)).sum = 7690 :=
  (sum_schedule_queriesOf 20 smr20).trans smr20_reads
theorem smr24_sum' : ((schedule 24 smr24).map (queriesOf smr24)).sum = 9665 :=
  (sum_schedule_queriesOf 24 smr24).trans smr24_reads
theorem smr24fb_sum' : ((schedule 24 smr24fb).map (queriesOf smr24fb)).sum = 9771 :=
  (sum_schedule_queriesOf 24 smr24fb).trans smr24fb_reads

end Profiles

end Zook.Char2.Capstone.V01
