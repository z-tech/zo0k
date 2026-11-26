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

theorem two_le_inputs (P : Params F p q) : 2 ≤ p + q := P.adm.1

theorem shapeAdm (P : Params F p q) : ShapeAdm (N1 p q) P.shape := P.adm.2

/-- the level list is nonempty (`S ≥ 1`) -/
theorem levels_ne_nil (P : Params F p q) : P.shape.levels ≠ [] := P.adm.2.1

theorem S_pos (P : Params F p q) : 0 < P.shape.S := by
  unfold Shape.S
  exact List.length_pos_iff.mpr (levels_ne_nil P)

theorem levelAdm_of_mem (P : Params F p q) {l : LevelShape} (hl : l ∈ P.shape.levels) :
    LevelAdm l := P.adm.2.2.1 l hl

theorem levelAdm_get (P : Params F p q) (s : Fin P.shape.levels.length) :
    LevelAdm (P.shape.levels.get s) := levelAdm_of_mem P (List.get_mem _ _)

theorem auxAdm (P : Params F p q) : AuxAdm P.shape := P.adm.2.2.2.1

/-- level-0 capacity (`Level0Adm`, premise of R07/R08) -/
theorem level0Adm (P : Params F p q) : Level0Adm (N1 p q) P.shape.level0 := P.adm.2.2.2.2.1

theorem level0_mem (P : Params F p q) : P.shape.level0 ∈ P.shape.levels := by
  have h := levels_ne_nil P
  unfold Shape.level0
  cases hL : P.shape.levels with
  | nil => exact absurd hL h
  | cons a t => simp

theorem levelAdm_level0 (P : Params F p q) : LevelAdm P.shape.level0 :=
  levelAdm_of_mem P (level0_mem P)

theorem last_mem (P : Params F p q) : P.shape.last ∈ P.shape.levels := by
  have h := levels_ne_nil P
  unfold Shape.last
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]
  exact List.getLast_mem h

theorem levelAdm_last (P : Params F p q) : LevelAdm P.shape.last :=
  levelAdm_of_mem P (last_mem P)

theorem levelAt_mem (P : Params F p q) {s : ℕ} (hs : s < P.shape.S) :
    P.shape.levelAt s ∈ P.shape.levels := by
  unfold Shape.levelAt
  unfold Shape.S at hs
  rw [List.getD_eq_getElem _ _ hs]
  exact List.getElem_mem hs

theorem levelAdm_levelAt (P : Params F p q) {s : ℕ} (hs : s < P.shape.S) :
    LevelAdm (P.shape.levelAt s) := levelAdm_of_mem P (levelAt_mem P hs)

/-- consecutive levels satisfy the LAY-DP step relation (`StepAdm`, premise of C05) -/
theorem stepAdm (P : Params F p q) (s : Fin P.shape.levels.length)
    (h : s.val + 1 < P.shape.levels.length) :
    StepAdm (P.shape.levels.get s) (P.shape.levels.get ⟨s.val + 1, h⟩) := by
  have hz : s.val < (P.shape.levels.zip P.shape.levels.tail).length := by
    simp only [List.length_zip, List.length_tail]; omega
  have hmem := List.getElem_mem hz
  rw [List.getElem_zip, List.getElem_tail] at hmem
  exact P.adm.2.2.2.2.2 _ hmem

/-! ### per-level numeric consequences (any `LevelAdm` level) -/

theorem levelAdm_K_le_n {l : LevelShape} (h : LevelAdm l) : l.K ≤ l.n := h.1
theorem levelAdm_rad_lt_n {l : LevelShape} (h : LevelAdm l) : l.rad < l.n := h.2.1
theorem levelAdm_one_le_t {l : LevelShape} (h : LevelAdm l) : 1 ≤ l.t := h.2.2.1
/-- mask capacity: the per-column pad count covers the `t` queried rows -/
theorem levelAdm_t_le_κ {l : LevelShape} (h : LevelAdm l) : l.t ≤ l.κ := h.2.2.2.1
theorem levelAdm_one_le_κ {l : LevelShape} (h : LevelAdm l) : 1 ≤ l.κ := le_trans h.2.2.1 h.2.2.2.1
theorem levelAdm_one_le_body {l : LevelShape} (h : LevelAdm l) : 1 ≤ l.body := h.2.2.2.2

/-- positive dimension -/
theorem levelAdm_K_pos {l : LevelShape} (h : LevelAdm l) : 0 < l.K := by
  have := (levelAdm_one_le_body h); unfold LevelShape.K; omega

/-- the pad block `[B, B+κ)` lies inside the column -/
theorem levelAdm_pad_block_le_K {l : LevelShape} (_h : LevelAdm l) : l.body + l.κ ≤ l.K := by
  unfold LevelShape.K; omega

/-- positive rate `0 < K/n ≤ 1` -/
theorem levelAdm_rate_pos {l : LevelShape} (h : LevelAdm l) : 0 < (l.K : ℚ) / (l.n : ℕ) := by
  have := (levelAdm_K_pos h)
  positivity

theorem levelAdm_rate_le_one {l : LevelShape} (h : LevelAdm l) : (l.K : ℚ) / (l.n : ℕ) ≤ 1 := by
  rw [div_le_one (by exact_mod_cast l.n.pos)]
  exact_mod_cast (levelAdm_K_le_n h)

/-- relative radius `0 ≤ δ < 1` -/
theorem levelAdm_δ_nonneg (l : LevelShape) : 0 ≤ l.δ := by
  unfold LevelShape.δ; positivity

theorem levelAdm_δ_lt_one {l : LevelShape} (h : LevelAdm l) : l.δ < 1 := by
  unfold LevelShape.δ
  rw [div_lt_one (by exact_mod_cast l.n.pos)]
  exact_mod_cast (levelAdm_rad_lt_n h)

/-- the agreement count `A = n − rad − 1` (switch/terminal rows) recombines exactly -/
theorem agreeA_add {n rad : ℕ} (h : rad < n) : G06R2.agreeA n rad + rad + 1 = n := by
  unfold G06R2.agreeA; omega

theorem agreeA_lt {n rad : ℕ} (h : rad < n) : G06R2.agreeA n rad < n := by
  unfold G06R2.agreeA; omega

theorem levelAdm_agreeA_add {l : LevelShape} (h : LevelAdm l) :
    G06R2.agreeA l.n l.rad + l.rad + 1 = l.n := Zook.Char2.Capstone.F04.agreeA_add (levelAdm_rad_lt_n h)

/-- nonempty evaluation domain / nonempty query space at every level -/
theorem domain_nonempty (l : LevelShape) : Nonempty (Fin l.n) := ⟨⟨0, l.n.pos⟩⟩

theorem query_nonempty (l : LevelShape) (t : ℕ) : Nonempty (QueryTuple t l.n) :=
  ⟨fun _ => ⟨0, l.n.pos⟩⟩

theorem m_pos (l : LevelShape) : 0 < l.m := by unfold LevelShape.m; positivity

/-! ### the W2 / level-0 consequences -/

theorem aux_K2_le_n2 (P : Params F p q) : P.shape.K2 ≤ P.shape.aux.n2 := (auxAdm P).1
theorem aux_rad2_lt_n2 (P : Params F p q) : P.shape.aux.rad2 < P.shape.aux.n2 := (auxAdm P).2.1
theorem aux_one_le_t2 (P : Params F p q) : 1 ≤ P.shape.aux.t2 := (auxAdm P).2.2.1
theorem aux_t2_le_κ2 (P : Params F p q) : P.shape.aux.t2 ≤ P.shape.aux.κ2 := (auxAdm P).2.2.2
/-- W2 holds its `κ2` pads, the four γ cells and the `2·Σμ` stage-mask cells -/
theorem aux_capacity (P : Params F p q) : P.shape.aux.κ2 + 4 ≤ P.shape.K2 := by
  unfold Shape.K2; omega
theorem aux_rate_pos (P : Params F p q) : 0 < (P.shape.K2 : ℚ) / (P.shape.aux.n2 : ℕ) := by
  have : 0 < P.shape.K2 := by unfold Shape.K2; omega
  positivity
theorem aux_δ2_lt_one (P : Params F p q) : P.shape.δ2 < 1 := by
  unfold Shape.δ2
  rw [div_lt_one (by exact_mod_cast P.shape.aux.n2.pos)]
  exact_mod_cast aux_rad2_lt_n2 P

theorem q_le_N1 (p q : ℕ) : q ≤ N1 p q := by unfold N1; omega

/-- witness capacity of `W1` (feeds `wpart`, `msgCell_placeLevel0`, `C09.pair0`) -/
theorem level0_q_le (P : Params F p q) :
    q ≤ P.shape.level0.m * (P.shape.level0.body + P.shape.level0.carried) :=
  le_trans (q_le_N1 p q) (level0Adm P)

/-! ### the frozen F04 conjuncts -/

theorem level_holds (P : Params F p q) (s : Fin P.shape.levels.length) : G06R2.F04.level P s := by
  have h := levelAdm_get P s
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, (levelAdm_agreeA_add h)⟩

theorem aux_holds (P : Params F p q) : G06R2.F04.aux P :=
  ⟨aux_K2_le_n2 P, aux_rad2_lt_n2 P, aux_one_le_t2 P, aux_t2_le_κ2 P, aux_capacity P⟩

theorem level0_holds (P : Params F p q) : G06R2.F04.level0 P :=
  ⟨level0_q_le P, level0Adm P, levelAdm_one_le_body (levelAdm_level0 P)⟩

theorem step_holds (P : Params F p q) (s : Fin P.shape.levels.length)
    (h : s.val + 1 < P.shape.levels.length) : G06R2.F04.step P s h :=
  stepAdm P s h

theorem radDC_holds (P : Params F p q) : G06R2.F04.radDC P := by
  unfold G06R2.F04.radDC; omega

end Generic

/-- **F04 (code-free part), exact frozen target.** -/
theorem target : G06R2.F04.Target := by
  intro F _ _ _ _ p q P
  exact ⟨level_holds P, aux_holds P, level0_holds P, step_holds P, radDC_holds P⟩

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
  | zero =>
    intro _ x hx
    refine ⟨∅, by simp, ?_⟩
    simpa using hx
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
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simp
        · have := hs i hi; omega
      · rw [Finset.sum_insert hnot, ← hsum]
        simp only
        rw [add_comm (β j), add_assoc, CharTwo.add_self_eq_zero, add_zero]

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

theorem rsLevel_n_eq {e : ℕ} {l : LevelShape} (h : RSLevel e l) :
    (l.n : ℕ) = 2 ^ Nat.log 2 l.n := h.1

/-- unique-decoding radius relation `2·rad + K ≤ n` and `0 < rad` -/
theorem rsLevel_two_rad_add_K_le {e : ℕ} {l : LevelShape} (h : RSLevel e l) :
    2 * l.rad + l.K ≤ l.n := h.2.2.2.2.1

theorem rsLevel_rad_pos {e : ℕ} {l : LevelShape} (h : RSLevel e l) : 0 < l.rad := h.2.2.2.1

/-- field-size bound: the evaluation domain (an affine `𝔽₂`-subspace of dimension `log n`,
shifted by `β_{log n}`) fits: `2·n ≤ |F|` -/
theorem rsLevel_two_n_le_card {e : ℕ} {l : LevelShape} (h : RSLevel e l) (fs : FieldShape F)
    (he : fs.e = e) : 2 * (l.n : ℕ) ≤ Fintype.card F := by
  rw [fs.card_eq, he, h.1, ← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) h.2.2.1

/-- degree bound: `deg < K ≤ n < |F|` -/
theorem rsLevel_K_lt_card {e : ℕ} {l : LevelShape} (h : RSLevel e l) (fs : FieldShape F)
    (he : fs.e = e) : l.K < Fintype.card F := by
  have h1 := (rsLevel_two_n_le_card h) fs he
  have h2 := (rsLevel_two_rad_add_K_le h)
  have h3 := l.n.pos
  omega

theorem rsAux_two_n2_le_card {e : ℕ} {sh : Shape} (h : RSAux e sh) (fs : FieldShape F)
    (he : fs.e = e) : 2 * (sh.aux.n2 : ℕ) ≤ Fintype.card F := by
  rw [fs.card_eq, he, h.1, ← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) h.2.2.1

theorem rsAux_two_rad2_add_K2_le {e : ℕ} {sh : Shape} (h : RSAux e sh) :
    2 * sh.aux.rad2 + sh.K2 ≤ sh.aux.n2 := h.2.2.2.2

theorem rsAux_K2_lt_card {e : ℕ} {sh : Shape} (h : RSAux e sh) (fs : FieldShape F)
    (he : fs.e = e) : sh.K2 < Fintype.card F := by
  have h1 := (rsAux_two_n2_le_card h) fs he
  have h2 := (rsAux_two_rad2_add_K2_le h)
  have h3 := sh.aux.n2.pos
  omega

end RSNumeric

theorem rs_level_two_n_le_card {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {p q : ℕ} (P : RSParams F p q) {l : LevelShape} (hl : l ∈ P.shape.levels) :
    2 * (l.n : ℕ) ≤ Fintype.card F :=
  rsLevel_two_n_le_card (P.rsLevels l hl) P.field rfl

theorem rs_aux_two_n2_le_card {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {p q : ℕ} (P : RSParams F p q) : 2 * (P.shape.aux.n2 : ℕ) ≤ Fintype.card F :=
  (rsAux_two_n2_le_card P.rsAux) P.field rfl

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
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [← hsum]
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

/-- the delivered lemmas fire on the exhibited bundles (both F04 parts, both fields) -/
example : (∀ s, G06R2.F04.level paramsS2 s) ∧ G06R2.F04.aux paramsS2 ∧
    G06R2.F04.level0 paramsS2 ∧ (∀ s h, G06R2.F04.step paramsS2 s h) ∧ G06R2.F04.radDC paramsS2 :=
  target GF8 1 1 paramsS2
example : G06R2.RS.F04normalizers rsParamsS2 := rs_normalizers rsParamsS2
example : G06R2.RS.F04normalizers rsParamsS2_128 := rs_normalizers rsParamsS2_128
/-- `shapeS2` really folds (two levels, `μ = 1`) — not the B0 single-level base case -/
example : shapeS2.S = 2 ∧ ∀ l ∈ shapeS2.levels, l.μ = 1 := by decide

end Examples

end Zook.Char2.Capstone.F04
