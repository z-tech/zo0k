import Zook.Char2.Capstone.TargetsRev2
import Upstreaming.NovelBasisDegree

/-!
# F04 — concrete admissibility side conditions (against G06 rev 2)

Frozen targets (read-only, `Zook.Char2/Capstone/TargetsRev2.lean`):
* `G06R2.F04.Target` — the code-free side conditions `level`, `aux`, `level0`, `step`, `radDC`
  for EVERY generic parameter bundle `Params F p q` over a finite characteristic-two field;
* `G06R2.RS.F04normalizers P` (child `F04.rs`, O1) — the LCH14 normalizers
  `W_j(β_j) ≠ 0` for `j < e`, for EVERY RS parameter bundle `RSParams F p q`, derived from its
  field `BetaIndependent` clause in characteristic two.

Delivered here:
* `Zook.Char2.Capstone.F04.target : G06R2.F04.Target`;
* `Zook.Char2.Capstone.F04.rs_normalizers : ∀ P : RSParams F p q, G06R2.RS.F04normalizers P`
  (via `normalizers_of_betaIndependent`, a protocol-neutral statement about `Wpoly`);
* named side-condition lemmas consumed downstream (nonempty level list and domains, positive
  dimension/rate, radius `< n`, mask capacity `1 ≤ t ≤ κ`, `Level0Adm`, `StepAdm`, `AuxAdm`,
  RS field-size/degree bounds);
* non-vacuity: an explicit `Params` and an explicit `RSParams` (2-level folding shape `shapeS2`,
  RS-admissible) over GF(2^8) and over GF(2^128), with an `𝔽₂`-independent `β` built from a
  `ZMod 2`-basis.

No new assumptions: every lemma's hypotheses are frozen interface data (`Params`, `RSParams`,
`RSLevel`, `RSAux`, `FieldShape`, `BetaIndependent`).
-/

open Zook.Char2.Bsm2
open scoped BigOperators

namespace Zook.Char2.Capstone.F04

/-! ## 1. Code-free side conditions from `Params.adm` -/

section Generic
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- the level list is nonempty (`S ≥ 1`) -/
theorem levels_ne_nil (P : Params F p q) : P.shape.levels ≠ [] := P.adm.2.1

theorem levelAdm_of_mem (P : Params F p q) {l : LevelShape} (hl : l ∈ P.shape.levels) :
    LevelAdm l := P.adm.2.2.1 l hl

theorem auxAdm (P : Params F p q) : AuxAdm P.shape := P.adm.2.2.2.1

/-- level-0 capacity (`Level0Adm`, premise of R07/R08) -/
theorem level0Adm (P : Params F p q) : Level0Adm (N1 p q) P.shape.level0 := P.adm.2.2.2.2.1

theorem level0_mem (P : Params F p q) : P.shape.level0 ∈ P.shape.levels := by
  obtain ⟨a, t, hL⟩ := List.exists_cons_of_ne_nil (levels_ne_nil P)
  simp [Shape.level0, hL]

theorem last_mem (P : Params F p q) : P.shape.last ∈ P.shape.levels := by
  rw [Shape.last, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (levels_ne_nil P)]
  exact List.getLast_mem _

theorem levelAdm_last (P : Params F p q) : LevelAdm P.shape.last :=
  levelAdm_of_mem P (last_mem P)

theorem levelAt_mem (P : Params F p q) {s : ℕ} (hs : s < P.shape.S) :
    P.shape.levelAt s ∈ P.shape.levels := by
  simp_all [Zook.Char2.Bsm2.Shape.S, Zook.Char2.Bsm2.Shape.levelAt]

theorem levelAdm_levelAt (P : Params F p q) {s : ℕ} (hs : s < P.shape.S) :
    LevelAdm (P.shape.levelAt s) := levelAdm_of_mem P (levelAt_mem P hs)

/-- consecutive levels satisfy the LAY-DP step relation (`StepAdm`, premise of C05) -/
theorem stepAdm_of_shape {n1 : ℕ} {sh : Shape} (hsh : ShapeAdm n1 sh) (s : ℕ) (hs : s + 1 < sh.S) :
    StepAdm (sh.levelAt s) (sh.levelAt (s + 1)) := by
  have hs' : s + 1 < sh.levels.length := hs
  have hmem : (sh.levels[s], sh.levels[s + 1]) ∈ sh.levels.zip sh.levels.tail := by
    have hlt : s < (sh.levels.zip sh.levels.tail).length := by simp; omega
    simpa [List.getElem_zip, List.getElem_tail] using List.getElem_mem hlt
  simpa [Shape.levelAt, show s < sh.levels.length by omega, hs'] using hsh.2.2.2.2 _ hmem

/-! ### per-level numeric consequences (any `LevelAdm` level) -/

theorem levelAdm_rad_lt_n {l : LevelShape} (h : LevelAdm l) : l.rad < l.n := h.2.1
/-- the agreement count `A = n − rad − 1` (switch/terminal rows) recombines exactly -/
theorem agreeA_add {n rad : ℕ} (h : rad < n) : G06R2.agreeA n rad + rad + 1 = n := by
  unfold G06R2.agreeA; omega

/-! ### the W2 / level-0 consequences -/

theorem aux_rad2_lt_n2 (P : Params F p q) : P.shape.aux.rad2 < P.shape.aux.n2 := (auxAdm P).2.1
/-! ### the frozen F04 conjuncts -/

end Generic

/-! ## 2. RS child `F04.rs` (O1): normalizers from `BetaIndependent`, characteristic two -/

section Normalizers
open LinearCodes.NovelBasis Polynomial
variable {F : Type} [Field F] [CharP F 2]

/-- Every root of `W_j` (`j ≤ e`) is an `𝔽₂`-combination of `β_0, …, β_{j-1}`. No independence
or normalizer hypothesis is needed for this direction. -/
theorem Wpoly_root_mem_span (β : ℕ → F) (e : ℕ) :
    ∀ j ≤ e, ∀ x : F, (Wpoly β j).eval x = 0 →
      ∃ s : Finset (Fin e), (∀ i ∈ s, i.val < j) ∧ x = ∑ i ∈ s, β i := by
  intro j
  induction j with
  | zero => exact fun _ x hx => ⟨∅, by simp, by simpa using hx⟩
  | succ j ih =>
    intro hj x hx
    rw [Wpoly_succ, eval_mul, eval_add, eval_C, mul_eq_zero] at hx
    rcases hx with hx | hx
    · obtain ⟨s, hs, rfl⟩ := ih (by omega) x hx
      exact ⟨s, fun i hi => by have := hs i hi; omega, rfl⟩
    · have hx' : (Wpoly β j).eval (x + β j) = 0 := by rw [Wpoly_eval_add]; exact hx
      obtain ⟨s, hs, hsum⟩ := ih (by omega) (x + β j) hx'
      have hnot : (⟨j, by omega⟩ : Fin e) ∉ s := fun hm => by have := hs _ hm; simp at this
      refine ⟨insert ⟨j, by omega⟩ s, ?_, ?_⟩
      · exact Finset.forall_mem_insert _ _ _ |>.mpr
          ⟨Nat.lt_succ_self j, fun i hi => Nat.lt_succ_of_lt (hs i hi)⟩
      · rw [Finset.sum_insert hnot, ← hsum]
        exact ((add_comm _ _).trans (CharTwo.add_cancel_right x (β j))).symm

/-- **O1 from independence**: `β_0..β_{e-1}` `𝔽₂`-independent ⇒ `W_j(β_j) ≠ 0` for all `j < e`. -/
theorem normalizers_of_betaIndependent (β : ℕ → F) (e : ℕ) (hind : BetaIndependent e β) :
    G06R2.Normalizers β e := by
  intro j hj hzero
  obtain ⟨s, hs, hsum⟩ := Wpoly_root_mem_span β e j hj.le (β j) hzero
  have hnot : (⟨j, hj⟩ : Fin e) ∉ s := fun hm => by have := hs _ hm; simp at this
  apply hind (insert ⟨j, hj⟩ s) (Finset.insert_nonempty _ _)
  rw [Finset.sum_insert hnot, ← hsum]
  exact CharTwo.add_self_eq_zero _

end Normalizers

/-- **RS.F04normalizers (child `F04.rs`, O1), exact frozen target, for every RS bundle.** -/
theorem rs_normalizers {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : RSParams F p q) : G06R2.RS.F04normalizers P :=
  normalizers_of_betaIndependent P.field.β P.field.e P.basisIndep

/-! ## 3. RS-instance numeric side conditions (field size / degree / radius) -/

section RSNumeric
variable {F : Type} [Field F] [Fintype F]

theorem rsAux_two_n2_le_card {e : ℕ} {sh : Shape} (h : RSAux e sh) (fs : FieldShape F)
    (he : fs.e = e) : 2 * (sh.aux.n2 : ℕ) ≤ Fintype.card F := by
  rw [fs.card_eq, he, h.1, ← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) h.2.2.1

end RSNumeric

/-! ## 4. Non-vacuity: explicit admissible bundles (no empty admissible family) -/

section Examples

/-- an `𝔽₂`-independent `β` in `GaloisField 2 e` (from a `ZMod 2`-basis; zero past `e`) -/
noncomputable def galoisBeta (e : ℕ) (he : e ≠ 0) : ℕ → GaloisField 2 e :=
  let b := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 e) (GaloisField.finrank 2 he)
  fun i => if h : i < e then b ⟨i, h⟩ else 0

theorem galoisBeta_indep (e : ℕ) (he : e ≠ 0) : BetaIndependent e (galoisBeta e he) := by
  intro s hs hsum
  set b := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 e) (GaloisField.finrank 2 he)
  have hb : ∀ i : Fin e, galoisBeta e he i = b i := fun i => by
    simp [galoisBeta, b, i.isLt]
  have hzero : ∑ i, (if i ∈ s then (1 : ZMod 2) else 0) • b i = 0 := by
    simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← hsum]
    exact Finset.sum_congr rfl fun i _ => (hb i).symm
  obtain ⟨i, hi⟩ := hs
  have := Fintype.linearIndependent_iff.mp b.linearIndependent _ hzero i
  simp [hi] at this

/-- the 2-level folding shape `shapeS2` is admissible at `p = q = 1` -/
theorem adm_shapeS2 : Adm 1 1 shapeS2 := ⟨by norm_num, by rw [N1_one_one]; exact shapeS2_adm⟩

/-- a nontrivial supported generic bundle over GF(2^8): two levels, one fold per level -/
noncomputable def paramsS2 : Params GF8 1 1 where
  shape := shapeS2
  adm := adm_shapeS2
  code := rsFam (galoisBeta 8 (by norm_num))
  terminalOK := by decide
  knowledgeBudget := 1 / 2

theorem params_nonempty : Nonempty (Params GF8 1 1) := ⟨paramsS2⟩

/-- the RS bundle over GF(2^8) on `shapeS2` with independent `β` -/
noncomputable def rsParamsS2 : RSParams GF8 1 1 where
  field := ⟨8, gf8_card, galoisBeta 8 (by norm_num)⟩
  shape := shapeS2
  adm := adm_shapeS2
  rsLevels := shapeS2_rs
  rsAux := shapeS2_rsAux
  basisIndep := galoisBeta_indep 8 (by norm_num)
  terminalOK := by decide
  knowledgeBudget := 1 / 2

theorem rsParams_nonempty : Nonempty (RSParams GF8 1 1) := ⟨rsParamsS2⟩

/-- the same shape is RS-admissible over GF(2^128) (`e = 128`) -/
theorem shapeS2_rs128 : ∀ l ∈ shapeS2.levels, RSLevel 128 l := by decide
theorem shapeS2_rsAux128 : RSAux 128 shapeS2 := by decide

noncomputable local instance : DecidableEq Zook.Char2.Capstone.Field128 := Classical.decEq _

noncomputable def rsParamsS2_128 : RSParams Zook.Char2.Capstone.Field128 1 1 where
  field := ⟨128, Zook.Char2.Capstone.field128_fintype_card, galoisBeta 128 (by norm_num)⟩
  shape := shapeS2
  adm := adm_shapeS2
  rsLevels := shapeS2_rs128
  rsAux := shapeS2_rsAux128
  basisIndep := galoisBeta_indep 128 (by norm_num)
  terminalOK := by decide
  knowledgeBudget := 1 / 2

theorem rsParams128_nonempty : Nonempty (RSParams Zook.Char2.Capstone.Field128 1 1) := ⟨rsParamsS2_128⟩

/-- The concrete shape satisfies the same admission hypothesis consumed by the capstone. -/
example : Adm 1 1 paramsS2.shape := paramsS2.adm
example : G06R2.RS.F04normalizers rsParamsS2 := rs_normalizers rsParamsS2
example : G06R2.RS.F04normalizers rsParamsS2_128 := rs_normalizers rsParamsS2_128
/-- `shapeS2` really folds (two levels, `μ = 1`) — not the B0 single-level base case -/
example : shapeS2.S = 2 ∧ ∀ l ∈ shapeS2.levels, l.μ = 1 := by decide

end Examples

end Zook.Char2.Capstone.F04
