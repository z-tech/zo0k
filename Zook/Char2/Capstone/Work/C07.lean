import Zook.Char2.Capstone.Work.C02
import ArkLib.Data.CodingTheory.BerlekampWelch.BerlekampWelch

/-!
# C07 — explicit column decoder for the level-0 RS code (Berlekamp–Welch + degree check +
novel-basis coefficients)

Frozen targets (read-only, `Zook.Char2/Capstone/TargetsRev2.lean` rev 4):

```
def C07.DC (b : CodeFam F) (n : ℕ+) (K e : ℕ) (decCol : ColDecoder F n K) : Prop :=
  ∀ (v : Fin K → F) (z : Fin n → F), colDist (enc b n K) v z ≤ e → decCol z = some v
def C07.Target (P : Params F p q) (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) : Prop :=
  DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol
def RS.C07 (P : RSParams F p q) (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) : Prop :=
  C07.DC (rsFam P.field.β) P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol
```

What the slot `decCol` actually is (SPEC v3.3 §7.3, G04_FINAL §3.3 table):

```
bwDecCol β n K e z :=
  match BerlekampWelch.decoder e K (colDom β n) z with      -- ArkLib BW on the affine domain
  | some f => if f.degree < K then some (novelCoeffs β (log₂ n) K f) else none   -- degree check
  | none   => none                                                                -- FAIL
```

* `colDom β n x = domN β (log₂ n) x` (the frozen affine RS domain of `rsFam`).
* `novelCoeffs β d K f = triCoeffs (basis β d) K f`: EXPLICIT top-down coefficient recovery in
  the novel basis, a degree-triangular family (`natDegree (basis β d i) = i`): `a_{K-1} :=
  coeff_{K-1}(f) / lc(basis_{K-1})`, subtract `a_{K-1}·basis_{K-1}`, recurse on `K-1`. No search,
  no `Classical.choose`. Proved inverse to the message polynomial `C01.msgPoly` on both sides
  (`novelCoeffs_msgPoly`, `msgPoly_novelCoeffs`).
* The decoder reads only the column word `z`; it mentions no relation, witness, challenge or coin.

Noncomputability (precise): `bwDecCol` is a `noncomputable def` because
  (1) ArkLib's `BerlekampWelch.decoder` calls `linsolve`, which decides solvability of the BW
      linear system with a classical `if h : ∃ x, A *ᵥ x = b` and returns `Classical.choose h`
      (a choice of ONE solution of a linear system over `F`; not a search over the relation or
      the witness); and
  (2) Mathlib's `Polynomial` arithmetic used by BW (`%`, `/`, `eval`, `degree`) and by
      `novelCoeffs` (`coeff`, `leadingCoeff`, `-`, `*`) is itself noncomputable in Lean.
  The decoder's VALUE does not depend on the choice in (1): `bwDecCol_eq_some_iff` /
  `bwDecCol_eq_none_iff` characterize it extensionally (some `v` iff `v` is within `e`; none iff no
  message is). Section 6 proves that swapping `linsolve` for ANY solver satisfying linsolve's
  two-sided specification gives the same decoder correctness (`decoderWith_eq_some`, a small
  adapter), but a Lean-computable (`#eval`) decoder would additionally need computable polynomial
  arithmetic (e.g. CompPoly) and bridging lemmas: NOT done, NOT claimed (D-4 stays OUT).

Delivered (namespace `Zook.Char2.Capstone.C07`):
* §1 `triCoeffs`, `triCoeffs_sum` (left inverse), `sum_triCoeffs` (right inverse), any field.
* §2 `novelCoeffs`, `novelCoeffs_msgPoly`, `msgPoly_novelCoeffs`.
* §3 generic DC facts (any code, any decoder): `dc_unique`, `decAll_of_close`,
  `decAll_of_decSpec_some`, `close_one_iff`, `eq_decSpec_of_dc`.
* §4 `colDom`, `bwDecCol`, `bwDecCol_dc` (DC), `bwDecCol_sound`, `bwDecCol_eq_some_iff`,
  `bwDecCol_eq_none_iff`, `bwDecCol_eq_decSpec` (column agreement with the analysis decoder).
* §5 RS slot `decColRS P`, frozen `rs_c07 : RS.C07 P (decColRS P)`, `c07_target :
  C07.Target P.toParams (decColRS P)`, plus soundness/none/decSpec-agreement at level 0.
  `decColRS_def` pins the slot definition by `rfl`.
* §6 solver-swap adapter `SolverSpec`, `decoderWith`, `decoderWith_linsolve` (rfl),
  `linsolve_spec`, `decoderWith_eq_some`, `hammingDist_le_of_decoderWith_eq_some`, and at column
  level `bwDecColWith`, `bwDecColWith_linsolve` (rfl), `bwDecColWith_dc`, `bwDecColWith_sound`.
-/

open Zook.Char2.Bsm2
open scoped BigOperators
open Polynomial LinearCodes.NovelBasis

namespace Zook.Char2.Capstone.C07

/-! ## 1. Explicit coefficient recovery in a degree-triangular polynomial family (any field) -/

section Triangular
variable {F : Type} [Field F]

/-- **Top-down coefficients** of `f` in a family `b` with `natDegree (b i) = i`: the top
coefficient is `coeff_{K-1}(f) / lc(b_{K-1})`; subtract it and recurse. Explicit structural
recursion on `K`; no choice. -/
noncomputable def triCoeffs (b : ℕ → F[X]) : (K : ℕ) → F[X] → Fin K → F
  | 0, _ => fun i => i.elim0
  | K + 1, f =>
      let a := f.coeff K / (b K).leadingCoeff
      let rest := triCoeffs b K (f - C a * b K)
      fun i => if h : i.val < K then rest ⟨i.val, h⟩ else a

theorem triCoeffs_succ (b : ℕ → F[X]) (K : ℕ) (f : F[X]) (i : Fin (K + 1)) :
    triCoeffs b (K + 1) f i =
      if h : i.val < K then
        triCoeffs b K (f - C (f.coeff K / (b K).leadingCoeff) * b K) ⟨i.val, h⟩
      else f.coeff K / (b K).leadingCoeff := rfl

/-- a combination of the first `K` members of a degree-triangular family has degree `< K` -/
theorem sum_mem_degreeLT (b : ℕ → F[X]) {K : ℕ} (hb : ∀ i < K, (b i).natDegree = i ∧ b i ≠ 0)
    (v : Fin K → F) : (∑ i : Fin K, C (v i) * b i.val) ∈ degreeLT F K := by
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (mem_degreeLT.mpr ?_)
  calc (b i.val).degree ≤ ((b i.val).natDegree : WithBot ℕ) := degree_le_natDegree
    _ = (i.val : WithBot ℕ) := by rw [(hb i.val i.isLt).1]
    _ < (K : WithBot ℕ) := by exact_mod_cast i.isLt

/-- **Left inverse**: `triCoeffs` recovers the coefficients of any combination. -/
theorem triCoeffs_sum (b : ℕ → F[X]) :
    ∀ (K : ℕ), (∀ i < K, (b i).natDegree = i ∧ b i ≠ 0) →
      ∀ v : Fin K → F, triCoeffs b K (∑ i : Fin K, C (v i) * b i.val) = v
  | 0, _, v => funext fun i => i.elim0
  | K + 1, hb, v => by
    have hb' : ∀ i < K, (b i).natDegree = i ∧ b i ≠ 0 := fun i hi => hb i (by omega)
    have hbK := hb K (by omega)
    have hlc : (b K).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hbK.2
    have hcoeffK : (b K).coeff K = (b K).leadingCoeff := by
      rw [leadingCoeff, hbK.1]
    have hsum : (∑ i : Fin (K + 1), C (v i) * b i.val) =
        (∑ i : Fin K, C (v (Fin.castSucc i)) * b i.val) + C (v (Fin.last K)) * b K := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
    have hSK : (∑ i : Fin K, C (v (Fin.castSucc i)) * b i.val).coeff K = 0 :=
      coeff_eq_zero_of_degree_lt (mem_degreeLT.mp (sum_mem_degreeLT b hb' _))
    have ha : ((∑ i : Fin K, C (v (Fin.castSucc i)) * b i.val) +
        C (v (Fin.last K)) * b K).coeff K / (b K).leadingCoeff = v (Fin.last K) := by
      rw [coeff_add, hSK, coeff_C_mul, hcoeffK, zero_add, mul_div_assoc, div_self hlc, mul_one]
    funext i
    rw [hsum, triCoeffs_succ, ha]
    split_ifs with h
    · rw [add_sub_cancel_right, triCoeffs_sum b K hb']
      rfl
    · have : i = Fin.last K := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      rw [this]

/-- **Right inverse**: every polynomial of degree `< K` is the combination of its `triCoeffs`. -/
theorem sum_triCoeffs (b : ℕ → F[X]) :
    ∀ (K : ℕ), (∀ i < K, (b i).natDegree = i ∧ b i ≠ 0) →
      ∀ f : F[X], f.degree < K → (∑ i : Fin K, C (triCoeffs b K f i) * b i.val) = f
  | 0, _, f, hf => by
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    ext m
    rw [coeff_zero, (degree_lt_iff_coeff_zero f 0).mp hf m (Nat.zero_le m)]
  | K + 1, hb, f, hf => by
    have hb' : ∀ i < K, (b i).natDegree = i ∧ b i ≠ 0 := fun i hi => hb i (by omega)
    have hbK := hb K (by omega)
    have hlc : (b K).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hbK.2
    set a := f.coeff K / (b K).leadingCoeff with ha
    have hf' : (f - C a * b K).degree < K := by
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub, coeff_C_mul]
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · rw [show (b K).coeff K = (b K).leadingCoeff by rw [leadingCoeff, hbK.1], ha,
          div_mul_cancel₀ _ hlc, sub_self]
      · rw [(degree_lt_iff_coeff_zero f (K + 1)).mp hf m hlt,
          coeff_eq_zero_of_natDegree_lt (by rw [hbK.1]; exact hlt), mul_zero, sub_zero]
    have hIH := sum_triCoeffs b K hb' (f - C a * b K) hf'
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin K, triCoeffs b (K + 1) f (Fin.castSucc i) =
        triCoeffs b K (f - C a * b K) i := fun i => by
      rw [triCoeffs_succ, dite_eq_left (by simp only [Fin.val_castSucc]; exact i.isLt)]
      rfl
    have hlast : triCoeffs b (K + 1) f (Fin.last K) = a := by
      rw [triCoeffs_succ, dite_eq_right (by simp only [Fin.val_last]; omega)]
    simp only [hcast, hlast, Fin.val_castSucc, Fin.val_last]
    rw [hIH, sub_add_cancel]

end Triangular

/-! ## 2. Novel-basis coefficients (`NovelCoefficients` of SPEC §7.3) -/

section Novel
variable {F : Type} [Field F]

/-- `NovelCoefficients`: the first `K` novel-basis coefficients of `f` (explicit, top-down). -/
noncomputable def novelCoeffs (β : ℕ → F) (d K : ℕ) (f : F[X]) : Fin K → F :=
  triCoeffs (basis β d) K f

/-- the novel-basis prefix is degree-triangular under O1 below `d` and `K ≤ 2^d` -/
theorem basis_triangular (β : ℕ → F) {d K : ℕ} (hK : K ≤ 2 ^ d)
    (h : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0) :
    ∀ i < K, (basis β d i).natDegree = i ∧ basis β d i ≠ 0 :=
  fun i hi => ⟨basis_natDegree β d i (by omega) h, basis_nonzero β d i h⟩

/-- **`NovelCoefficients ∘ msgPoly = id`** (the left-inverse lemma of G04_FINAL §3.3) -/
theorem novelCoeffs_msgPoly (β : ℕ → F) {d K : ℕ} (hK : K ≤ 2 ^ d)
    (h : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0) (v : Fin K → F) :
    novelCoeffs β d K (C01.msgPoly β d K v) = v :=
  triCoeffs_sum (basis β d) K (basis_triangular β hK h) v

/-- **`msgPoly ∘ NovelCoefficients = id` on `degreeLT K`** (encode ∘ coefficients inverse) -/
theorem msgPoly_novelCoeffs (β : ℕ → F) {d K : ℕ} (hK : K ≤ 2 ^ d)
    (h : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0) {f : F[X]} (hf : f.degree < K) :
    C01.msgPoly β d K (novelCoeffs β d K f) = f :=
  sum_triCoeffs (basis β d) K (basis_triangular β hK h) f hf

end Novel

/-! ## 3. Generic facts about ANY decoder satisfying `C07.DC` (any code family) -/

section GenericDC
variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] in
/-- `colDist` is the (Mathlib/ArkLib) Hamming distance of the codeword to the word -/
theorem colDist_eq_hammingDist {n K : ℕ} (enc' : (Fin K → F) → Fin n → F) (v : Fin K → F)
    (z : Fin n → F) : G06R2.colDist enc' v z = hammingDist z (enc' v) := by
  rw [hammingDist_comm]
  rfl

/-- DC forces unique decoding at radius `e`: two messages within `e` of one word coincide.
(So `C07.Target P` is only satisfiable for codes that are uniquely decodable at `rad0`.) -/
theorem dc_unique {b : CodeFam F} {n : ℕ+} {K e : ℕ} {decCol : G06R2.ColDecoder F n K}
    (hDC : G06R2.C07.DC b n K e decCol) {v v' : Fin K → F} {z : Fin n → F}
    (hv : G06R2.colDist (enc b n K) v z ≤ e) (hv' : G06R2.colDist (enc b n K) v' z ≤ e) :
    v = v' :=
  Option.some_injective _ ((hDC v z hv).symm.trans (hDC v' z hv'))

/-- column `c` of an interleaved word is within `rad` of `enc (V c)` when the word is `Close` -/
theorem colDist_le_of_close {b : CodeFam F} {n : ℕ+} {K m rad : ℕ} {V : Fin m → Fin K → F}
    {y : Fin n → Fin m → F} (hC : Close b n K m rad V y) (c : Fin m) :
    G06R2.colDist (enc b n K) (V c) (G06R2.col y c) ≤ rad := by
  refine le_trans ?_ hC
  unfold G06R2.colDist disagreeRows
  refine Finset.card_le_card fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact ⟨c, hx⟩

/-- **AGR core**: a DC decoder decodes every column of a `Close` interleaved word to `V`. -/
theorem decAll_of_close {b : CodeFam F} {n : ℕ+} {K m e : ℕ} {decCol : G06R2.ColDecoder F n K}
    (hDC : G06R2.C07.DC b n K e decCol) {V : Fin m → Fin K → F} {y : Fin n → Fin m → F}
    (hC : Close b n K m e V y) : G06R2.decAll decCol y = some V := by
  have hcol : ∀ c, decCol (G06R2.col y c) = some (V c) := fun c =>
    hDC _ _ (colDist_le_of_close hC c)
  have hs : ∀ c, (decCol (G06R2.col y c)).isSome := fun c => by rw [hcol c]; rfl
  unfold G06R2.decAll
  rw [dite_eq_left hs]
  congr 1
  funext c
  simp only [hcol c, Option.get_some]

/-- the analysis decoder's output is `Close` -/
theorem close_of_decSpec_some {b : CodeFam F} {n : ℕ+} {K m rad : ℕ} {y : Fin n → Fin m → F}
    {V : Fin m → Fin K → F} (h : decSpec b n K m rad y = some V) : Close b n K m rad V y := by
  classical
  unfold decSpec at h
  split_ifs at h with hex
  cases h
  convert hex.exists.choose_spec

/-- **Agreement with the analysis decoder (interleaved, AGR direction)**: whenever `decSpec`
returns `V`, the explicit per-column decoding returns the same `V`. -/
theorem decAll_of_decSpec_some {b : CodeFam F} {n : ℕ+} {K m e : ℕ}
    {decCol : G06R2.ColDecoder F n K} (hDC : G06R2.C07.DC b n K e decCol)
    {y : Fin n → Fin m → F} {V : Fin m → Fin K → F} (h : decSpec b n K m e y = some V) :
    G06R2.decAll decCol y = some V :=
  decAll_of_close hDC (close_of_decSpec_some h)

/-- width-1 `Close` is the column distance -/
theorem close_one_iff {b : CodeFam F} {n : ℕ+} {K rad : ℕ} (V : Fin 1 → Fin K → F)
    (y : Fin n → Fin 1 → F) :
    Close b n K 1 rad V y ↔ G06R2.colDist (enc b n K) (V 0) (G06R2.col y 0) ≤ rad := by
  unfold Close disagreeRows G06R2.colDist
  have : (Finset.univ.filter fun x : Fin n => ∃ c, encInter b n K 1 V x c ≠ y x c) =
      Finset.univ.filter fun x : Fin n => enc b n K (V 0) x ≠ G06R2.col y 0 x := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.exists_fin_one]
    rfl
  rw [this]

/-- **Column agreement with the analysis decoder**: a DC decoder that is also SOUND (returns only
messages within `e`) equals `decSpec` at width 1. -/
theorem eq_decSpec_of_dc {b : CodeFam F} {n : ℕ+} {K e : ℕ} {decCol : G06R2.ColDecoder F n K}
    (hDC : G06R2.C07.DC b n K e decCol)
    (hsound : ∀ z v, decCol z = some v → G06R2.colDist (enc b n K) v z ≤ e) (z : Fin n → F) :
    decCol z = (decSpec b n K 1 e (fun x _ => z x)).map (fun V => V 0) := by
  classical
  have hcol : G06R2.col (fun (x : Fin n) (_ : Fin 1) => z x) 0 = z := rfl
  cases hz : decCol z with
  | some v =>
    have hv := hsound z v hz
    have hU : ∃! V : Fin 1 → Fin K → F, Close b n K 1 e V (fun x _ => z x) := by
      refine ⟨fun _ => v, (close_one_iff _ _).mpr (by rw [hcol]; exact hv), ?_⟩
      intro V hV
      rw [close_one_iff, hcol] at hV
      funext c
      rw [Fin.fin_one_eq_zero c]
      exact dc_unique hDC hV hv
    have hdec : decSpec b n K 1 e (fun x _ => z x) = some hU.exists.choose := by
      unfold decSpec
      rw [dite_eq_left hU]
    rw [hdec, Option.map_some]
    congr 1
    have hc := hU.exists.choose_spec
    rw [close_one_iff, hcol] at hc
    exact dc_unique hDC hv hc
  | none =>
    have hno : ¬ ∃! V : Fin 1 → Fin K → F, Close b n K 1 e V (fun x _ => z x) := by
      rintro ⟨V, hV, -⟩
      rw [close_one_iff, hcol] at hV
      rw [hDC _ _ hV] at hz
      cases hz
    have hdec : decSpec b n K 1 e (fun x _ => z x) = none := by
      unfold decSpec
      rw [dite_eq_right hno]
    rw [hdec, Option.map_none]

end GenericDC

/-! ## 4. The explicit Berlekamp–Welch column decoder for `rsFam β` -/

section Decoder
variable {F : Type} [Field F]

/-- the RS evaluation domain of `rsFam β` at length `n`: `x ↦ domN β (log₂ n) x` (affine) -/
def colDom (β : ℕ → F) (n : ℕ+) : Fin n → F := fun x => domN β (Nat.log 2 n) x

variable [DecidableEq F]

/-- **The explicit column decoder** (SPEC §7.3 `UniqueRSDecode` + degree check +
`NovelCoefficients`): ArkLib Berlekamp–Welch at radius `e` and degree bound `K` on the affine
domain, then the EXPLICIT check `deg f < K`, then the novel-basis coefficients. `none` = FAIL. -/
noncomputable def bwDecCol (β : ℕ → F) (n : ℕ+) (K e : ℕ) : G06R2.ColDecoder F n K := fun z =>
  match BerlekampWelch.decoder e K (colDom β n) z with
  | some f => if f.degree < K then some (novelCoeffs β (Nat.log 2 n) K f) else none
  | none => none

/-- unfolding: `bwDecCol` returns `v` iff BW returned some `f` of degree `< K` with coefficients `v` -/
theorem bwDecCol_eq_some_iff_decoder (β : ℕ → F) (n : ℕ+) (K e : ℕ) (z : Fin n → F)
    (v : Fin K → F) :
    bwDecCol β n K e z = some v ↔
      ∃ f, BerlekampWelch.decoder e K (colDom β n) z = some f ∧ f.degree < K ∧
        novelCoeffs β (Nat.log 2 n) K f = v := by
  unfold bwDecCol
  cases hd : BerlekampWelch.decoder e K (colDom β n) z with
  | none => simp
  | some f =>
    simp only [Option.some.injEq, exists_eq_left']
    split_ifs with hf
    · simp [hf]
    · simp [hf]

omit [DecidableEq F] in
/-- the frozen RS encoder is evaluation of the message polynomial on `colDom` -/
theorem enc_eq_eval_comp (β : ℕ → F) (n : ℕ+) (K : ℕ) (v : Fin K → F) :
    enc (rsFam β) n K v =
      (fun x => (C01.msgPoly β (Nat.log 2 n) K v).eval x) ∘ colDom β n := by
  funext x
  exact C01.enc_rsFam_eq_eval β n K v x

omit [DecidableEq F] in
/-- the affine domain is injective when `n = 2^(log₂ n)` and O1 holds below `log₂ n` -/
theorem colDom_injective [CharP F 2] (β : ℕ → F) (n : ℕ+) (hn : (n : ℕ) = 2 ^ Nat.log 2 n)
    (hO1 : ∀ j < Nat.log 2 n, (Wpoly β j).eval (β j) ≠ 0) :
    Function.Injective (colDom β n) := fun x y hxy =>
  Fin.ext (C00.domN_injOn β (Nat.log 2 n) hO1 (hn ▸ x.isLt) (hn ▸ y.isLt) hxy)

/-- **DC for the explicit decoder** (generic RS form): if `n = 2^(log₂ n)`, O1 holds below
`log₂ n` and `2e + K ≤ n`, then `bwDecCol β n K e` returns `some v` on EVERY word `z` (codeword or
not) within distance `e` of `enc v`. Any `K` (including `K = 0`). -/
theorem bwDecCol_dc [CharP F 2] (β : ℕ → F) (n : ℕ+) (K e : ℕ)
    (hn : (n : ℕ) = 2 ^ Nat.log 2 n) (hO1 : ∀ j < Nat.log 2 n, (Wpoly β j).eval (β j) ≠ 0)
    (hrad : 2 * e + K ≤ n) : G06R2.C07.DC (rsFam β) n K e (bwDecCol β n K e) := by
  intro v z hz
  have hKd : K ≤ 2 ^ Nat.log 2 n := by omega
  have hinj := colDom_injective β n hn hO1
  have hdist : Δ₀(z, (fun x => (C01.msgPoly β (Nat.log 2 n) K v).eval x) ∘ colDom β n) ≤ e := by
    rw [← enc_eq_eval_comp, ← colDist_eq_hammingDist]
    exact hz
  have hdeg : (C01.msgPoly β (Nat.log 2 n) K v).degree < K :=
    mem_degreeLT.mp (C01.msgPoly_mem_degreeLT β hKd hO1 v)
  have hdec : BerlekampWelch.decoder e K (colDom β n) z =
      some (C01.msgPoly β (Nat.log 2 n) K v) := by
    rcases Nat.eq_zero_or_pos K with hK0 | hKpos
    · subst hK0
      have h0 : C01.msgPoly β (Nat.log 2 n) 0 v = 0 := by
        simp [C01.msgPoly]
      rw [h0] at hdist ⊢
      have hnorm : ‖z‖₀ ≤ e := by
        have hz0 : ((fun x => (0 : F[X]).eval x) ∘ colDom β n) = 0 := by
          funext x; simp
        rw [hz0, hammingDist_zero_right] at hdist
        exact hdist
      simp [BerlekampWelch.decoder, hnorm]
    · have hnat : (C01.msgPoly β (Nat.log 2 n) K v).natDegree < K := by
        by_cases h0 : C01.msgPoly β (Nat.log 2 n) K v = 0
        · rw [h0, natDegree_zero]; exact hKpos
        · exact (natDegree_lt_iff_degree_lt h0).mpr hdeg
      exact BerlekampWelch.decoder_eq_some (by omega) (by omega) hinj hnat hdist
  rw [bwDecCol_eq_some_iff_decoder]
  exact ⟨_, hdec, hdeg, novelCoeffs_msgPoly β hKd hO1 v⟩

/-- **Soundness (FAIL otherwise)**: `bwDecCol` returns only messages within `e` of the word.
Needs only `K ≤ 2^(log₂ n)` and O1 (no radius condition, no characteristic). -/
theorem bwDecCol_sound (β : ℕ → F) (n : ℕ+) (K e : ℕ) (hK : K ≤ 2 ^ Nat.log 2 n)
    (hO1 : ∀ j < Nat.log 2 n, (Wpoly β j).eval (β j) ≠ 0) {z : Fin n → F} {v : Fin K → F}
    (h : bwDecCol β n K e z = some v) : G06R2.colDist (enc (rsFam β) n K) v z ≤ e := by
  obtain ⟨f, hdec, hdeg, rfl⟩ := (bwDecCol_eq_some_iff_decoder β n K e z v).mp h
  rw [colDist_eq_hammingDist, enc_eq_eval_comp, msgPoly_novelCoeffs β hK hO1 hdeg]
  exact BerlekampWelch.hammingDist_le_of_decoder_eq_some hdec

/-- **Exact characterization** (`some`): `bwDecCol z = some v ↔ colDist (enc v) z ≤ e`. -/
theorem bwDecCol_eq_some_iff [CharP F 2] (β : ℕ → F) (n : ℕ+) (K e : ℕ)
    (hn : (n : ℕ) = 2 ^ Nat.log 2 n) (hO1 : ∀ j < Nat.log 2 n, (Wpoly β j).eval (β j) ≠ 0)
    (hrad : 2 * e + K ≤ n) (z : Fin n → F) (v : Fin K → F) :
    bwDecCol β n K e z = some v ↔ G06R2.colDist (enc (rsFam β) n K) v z ≤ e :=
  ⟨bwDecCol_sound β n K e (by omega) hO1, bwDecCol_dc β n K e hn hO1 hrad v z⟩

/-- **Exact characterization** (`none` = FAIL): iff NO message is within `e` of the word. -/
theorem bwDecCol_eq_none_iff [CharP F 2] (β : ℕ → F) (n : ℕ+) (K e : ℕ)
    (hn : (n : ℕ) = 2 ^ Nat.log 2 n) (hO1 : ∀ j < Nat.log 2 n, (Wpoly β j).eval (β j) ≠ 0)
    (hrad : 2 * e + K ≤ n) (z : Fin n → F) :
    bwDecCol β n K e z = none ↔ ∀ v : Fin K → F, e < G06R2.colDist (enc (rsFam β) n K) v z := by
  constructor
  · intro h v
    by_contra hv
    rw [bwDecCol_dc β n K e hn hO1 hrad v z (by omega)] at h
    cases h
  · intro h
    cases hz : bwDecCol β n K e z with
    | none => rfl
    | some v =>
      have := bwDecCol_sound β n K e (by omega) hO1 hz
      have := h v
      omega

/-- **Column agreement with the analysis decoder `decSpec`** (width 1, radius `e`). -/
theorem bwDecCol_eq_decSpec [CharP F 2] (β : ℕ → F) (n : ℕ+) (K e : ℕ)
    (hn : (n : ℕ) = 2 ^ Nat.log 2 n) (hO1 : ∀ j < Nat.log 2 n, (Wpoly β j).eval (β j) ≠ 0)
    (hrad : 2 * e + K ≤ n) (z : Fin n → F) :
    bwDecCol β n K e z = (decSpec (rsFam β) n K 1 e (fun x _ => z x)).map (fun V => V 0) :=
  eq_decSpec_of_dc (bwDecCol_dc β n K e hn hO1 hrad)
    (fun _ _ h => bwDecCol_sound β n K e (by omega) hO1 h) z

end Decoder

/-! ## 5. The RS slot `decCol` and the frozen targets -/

section RSSlot
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **SLOT `decCol` (producer C07)** for an RS bundle: the BW column decoder of the level-0 code
at radius `rad0`. As a family over `RSParams` this is exactly H04's `decCol` slot type. -/
noncomputable def decColRS (P : RSParams F p q) :
    G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K :=
  bwDecCol P.field.β P.shape.level0.n P.shape.level0.K P.shape.level0.rad

/-- what the slot IS, by `rfl` (REVIEW C07 concern: "explicit" is not enforced by the slot
type, so the definition is pinned here for H02/B01): ArkLib Berlekamp–Welch on the affine level-0
domain at radius `rad0` and degree bound `K0`, the explicit degree check, then `NovelCoefficients`. -/
theorem decColRS_def (P : RSParams F p q) :
    decColRS P = fun z =>
      match BerlekampWelch.decoder P.shape.level0.rad P.shape.level0.K
          (fun x : Fin P.shape.level0.n => domN P.field.β (Nat.log 2 P.shape.level0.n) x) z with
      | some f =>
          if f.degree < P.shape.level0.K then
            some (triCoeffs (basis P.field.β (Nat.log 2 P.shape.level0.n)) P.shape.level0.K f)
          else none
      | none => none := rfl

/-- level 0 is an RS level of the bundle -/
theorem level0_rsLevel (P : RSParams F p q) : RSLevel P.field.e P.shape.level0 :=
  P.rsLevels _ (F04.level0_mem P.toParams)

/-- O1 below `log₂ n0` for every RS bundle (F04 `rs_normalizers`) -/
theorem level0_O1 (P : RSParams F p q) :
    ∀ j < Nat.log 2 P.shape.level0.n, (Wpoly P.field.β j).eval (P.field.β j) ≠ 0 :=
  C01.normalizers_below (F04.rs_normalizers P) (level0_rsLevel P).2.2.1

/-- **RS.C07 (frozen target)**: the explicit BW decoder satisfies DC at `rad0` for EVERY RS
bundle. No hypothesis beyond the frozen binders. -/
theorem rs_c07 (P : RSParams F p q) : G06R2.RS.C07 P (decColRS P) :=
  bwDecCol_dc P.field.β _ _ _ (level0_rsLevel P).1 (level0_O1 P) (level0_rsLevel P).2.2.2.2.1

/-- **C07.Target (frozen generic target) at the RS instance** `P.toParams` (code `rsFam β`). -/
theorem c07_target (P : RSParams F p q) : G06R2.C07.Target P.toParams (decColRS P) :=
  rs_c07 P

/-- soundness at level 0: FAIL/none unless the returned message is within `rad0` -/
theorem decColRS_eq_some_iff (P : RSParams F p q) (z : Fin P.shape.level0.n → F)
    (v : Fin P.shape.level0.K → F) :
    decColRS P z = some v ↔
      G06R2.colDist (enc (rsFam P.field.β) P.shape.level0.n P.shape.level0.K) v z ≤
        P.shape.level0.rad :=
  bwDecCol_eq_some_iff P.field.β _ _ _ (level0_rsLevel P).1 (level0_O1 P)
    (level0_rsLevel P).2.2.2.2.1 z v

theorem decColRS_eq_none_iff (P : RSParams F p q) (z : Fin P.shape.level0.n → F) :
    decColRS P z = none ↔ ∀ v : Fin P.shape.level0.K → F,
      P.shape.level0.rad <
        G06R2.colDist (enc (rsFam P.field.β) P.shape.level0.n P.shape.level0.K) v z :=
  bwDecCol_eq_none_iff P.field.β _ _ _ (level0_rsLevel P).1 (level0_O1 P)
    (level0_rsLevel P).2.2.2.2.1 z

/-- agreement with the analysis decoder `decSpec` (width 1) at level 0 -/
theorem decColRS_eq_decSpec (P : RSParams F p q) (z : Fin P.shape.level0.n → F) :
    decColRS P z =
      (decSpec (rsFam P.field.β) P.shape.level0.n P.shape.level0.K 1 P.shape.level0.rad
        (fun x _ => z x)).map (fun V => V 0) :=
  bwDecCol_eq_decSpec P.field.β _ _ _ (level0_rsLevel P).1 (level0_O1 P)
    (level0_rsLevel P).2.2.2.2.1 z

/-- interleaved AGR at level 0: `decSpec W1 = some V ⇒ decAll decColRS W1 = some V` -/
theorem decAll_decColRS_of_decSpec (P : RSParams F p q)
    {y : Fin P.shape.level0.n → Fin P.shape.level0.m → F}
    {V : Fin P.shape.level0.m → Fin P.shape.level0.K → F}
    (h : decSpec (rsFam P.field.β) P.shape.level0.n P.shape.level0.K P.shape.level0.m
      P.shape.level0.rad y = some V) :
    G06R2.decAll (decColRS P) y = some V :=
  decAll_of_decSpec_some (rs_c07 P) h

end RSSlot

/-! ## 6. Solver-swap adapter (D-4 analysis; NOT a computability claim)

ArkLib's `decoder` hard-codes `linsolve` (`Classical.choose`). `decoderWith solve` is the same
algorithm with the linear solver as a parameter. Its correctness needs only linsolve's two-sided
specification (`some x → A *ᵥ x = b`, `none → no solution`), via ArkLib's public lemmas.
`decoderWith linsolve = decoder` definitionally. A computable `solve` would still leave Mathlib's
noncomputable `Polynomial` arithmetic in place. -/

section SolverSwap
variable {F : Type} [Field F] [DecidableEq F]

/-- a linear solver over `F` meeting `linsolve`'s two-sided specification -/
structure SolverSpec (solve : ∀ {a b : ℕ}, Matrix (Fin a) (Fin b) F → (Fin a → F) →
    Option (Fin b → F)) : Prop where
  some_sol : ∀ {a b : ℕ} {A : Matrix (Fin a) (Fin b) F} {r : Fin a → F} {x : Fin b → F},
    solve A r = some x → A.mulVec x = r
  none_sol : ∀ {a b : ℕ} {A : Matrix (Fin a) (Fin b) F} {r : Fin a → F},
    solve A r = none → ¬ ∃ x, A.mulVec x = r

/-- ArkLib's `BerlekampWelch.decoder` with the linear solver as a parameter -/
noncomputable def decoderWith
    (solve : ∀ {a b : ℕ}, Matrix (Fin a) (Fin b) F → (Fin a → F) → Option (Fin b → F))
    {n : ℕ} (e k : ℕ) [NeZero n] (ωs f : Fin n → F) : Option F[X] :=
  if ‖f‖₀ ≤ e
  then some 0
  else
    match solve (BerlekampWelch.BerlekampWelchMatrix e k ωs f) (BerlekampWelch.Rhs e ωs f) with
    | none => none
    | some x =>
      let E := BerlekampWelch.solutionToE e k x
      let Q := BerlekampWelch.solutionToQ e k x
      if Q % E = 0 then
        let p := Q / E
        if Δ₀(f, p.eval ∘ ωs) ≤ e then some p else none
      else none

/-- with ArkLib's own solver, `decoderWith` IS `BerlekampWelch.decoder` -/
theorem decoderWith_linsolve {n : ℕ} (e k : ℕ) [NeZero n] (ωs f : Fin n → F) :
    decoderWith (fun A r => linsolve A r) e k ωs f = BerlekampWelch.decoder e k ωs f := rfl

omit [DecidableEq F] in
/-- `linsolve` meets the specification (ArkLib `linsolve_some` / `linsolve_none`) -/
theorem linsolve_spec : SolverSpec (F := F) (fun A r => linsolve A r) :=
  ⟨fun h => linsolve_some h, fun h => linsolve_none h⟩

/-- soundness of `decoderWith` for ANY solver -/
theorem hammingDist_le_of_decoderWith_eq_some
    {solve : ∀ {a b : ℕ}, Matrix (Fin a) (Fin b) F → (Fin a → F) → Option (Fin b → F)}
    {n : ℕ} {e k : ℕ} [NeZero n] {ωs f : Fin n → F} {p : F[X]}
    (h : decoderWith solve e k ωs f = some p) : Δ₀(f, p.eval ∘ ωs) ≤ e := by
  unfold decoderWith at h
  split_ifs at h with h0
  · cases h
    have hz : ((fun x => (0 : F[X]).eval x) ∘ ωs) = 0 := by funext x; simp
    rw [hz, hammingDist_zero_right]
    exact h0
  · split at h
    · cases h
    · simp only at h
      split_ifs at h with h1 h2
      cases h
      exact h2

/-- **completeness of `decoderWith` for any solver meeting the spec** (= ArkLib
`decoder_eq_some`, re-proved from ArkLib's public BW lemmas) -/
theorem decoderWith_eq_some
    {solve : ∀ {a b : ℕ}, Matrix (Fin a) (Fin b) F → (Fin a → F) → Option (Fin b → F)}
    (hs : SolverSpec solve) {n : ℕ} {e k : ℕ} [NeZero n] {ωs f : Fin n → F} {p : F[X]}
    (he : 2 * e < n - k + 1) (hn : k ≤ n) (h_inj : Function.Injective ωs)
    (h_deg : p.natDegree < k) (h_dist : Δ₀(f, p.eval ∘ ωs) ≤ e) :
    decoderWith solve e k ωs f = some p := by
  have hlin := BerlekampWelch.decoder_eq_some he hn h_inj h_deg h_dist
  unfold decoderWith
  split_ifs with hif
  · -- `‖f‖₀ ≤ e`: ArkLib's decoder takes the same branch
    rw [← hlin]
    simp [BerlekampWelch.decoder, hif]
  · split
    · rename_i hsol
      exfalso
      have hno := hs.none_sol hsol
      apply BerlekampWelch.linsolve_always_some_berlekamp_welch h_deg h_dist
      classical
      unfold linsolve
      convert dite_eq_right hno
    · rename_i x hsol
      have hcond : BerlekampWelch.BerlekampWelchCondition e k ωs f
          (BerlekampWelch.solutionToE e k x) (BerlekampWelch.solutionToQ e k x) :=
        BerlekampWelch.BerlekampWelchCondition_iff_Solution.mp (hs.some_sol hsol)
      obtain ⟨hdvd, hdiv⟩ := BerlekampWelch.Q'_div_E'_eq_p h_deg he hn h_dist h_inj hcond
      have hmod : BerlekampWelch.solutionToQ e k x % BerlekampWelch.solutionToE e k x = 0 :=
        (EuclideanDomain.mod_eq_zero).mpr hdvd
      simp only [hmod, ite_true, hdiv, h_dist]

/-- the column decoder with the BW linear solver as a parameter -/
noncomputable def bwDecColWith
    (solve : ∀ {a b : ℕ}, Matrix (Fin a) (Fin b) F → (Fin a → F) → Option (Fin b → F))
    (β : ℕ → F) (n : ℕ+) (K e : ℕ) : G06R2.ColDecoder F n K := fun z =>
  match decoderWith solve e K (colDom β n) z with
  | some f => if f.degree < K then some (novelCoeffs β (Nat.log 2 n) K f) else none
  | none => none

/-- with ArkLib's `linsolve`, `bwDecColWith` IS the slot decoder `bwDecCol` -/
theorem bwDecColWith_linsolve (β : ℕ → F) (n : ℕ+) (K e : ℕ) :
    bwDecColWith (fun A r => linsolve A r) β n K e = bwDecCol β n K e := rfl

theorem bwDecColWith_eq_some_iff_decoder
    (solve : ∀ {a b : ℕ}, Matrix (Fin a) (Fin b) F → (Fin a → F) → Option (Fin b → F))
    (β : ℕ → F) (n : ℕ+) (K e : ℕ) (z : Fin n → F) (v : Fin K → F) :
    bwDecColWith solve β n K e z = some v ↔
      ∃ f, decoderWith solve e K (colDom β n) z = some f ∧ f.degree < K ∧
        novelCoeffs β (Nat.log 2 n) K f = v := by
  unfold bwDecColWith
  cases hd : decoderWith solve e K (colDom β n) z with
  | none => simp
  | some f =>
    simp only [Option.some.injEq, exists_eq_left']
    split_ifs with hf
    · simp [hf]
    · simp [hf]

/-- **DC for ANY solver meeting the specification** (the solver swap preserves C07.DC) -/
theorem bwDecColWith_dc [CharP F 2]
    {solve : ∀ {a b : ℕ}, Matrix (Fin a) (Fin b) F → (Fin a → F) → Option (Fin b → F)}
    (hs : SolverSpec solve) (β : ℕ → F) (n : ℕ+) (K e : ℕ)
    (hn : (n : ℕ) = 2 ^ Nat.log 2 n) (hO1 : ∀ j < Nat.log 2 n, (Wpoly β j).eval (β j) ≠ 0)
    (hrad : 2 * e + K ≤ n) : G06R2.C07.DC (rsFam β) n K e (bwDecColWith solve β n K e) := by
  intro v z hz
  have hKd : K ≤ 2 ^ Nat.log 2 n := by omega
  have hinj := colDom_injective β n hn hO1
  have hdist : Δ₀(z, (fun x => (C01.msgPoly β (Nat.log 2 n) K v).eval x) ∘ colDom β n) ≤ e := by
    rw [← enc_eq_eval_comp, ← colDist_eq_hammingDist]
    exact hz
  have hdeg : (C01.msgPoly β (Nat.log 2 n) K v).degree < K :=
    mem_degreeLT.mp (C01.msgPoly_mem_degreeLT β hKd hO1 v)
  have hdec : decoderWith solve e K (colDom β n) z = some (C01.msgPoly β (Nat.log 2 n) K v) := by
    rcases Nat.eq_zero_or_pos K with hK0 | hKpos
    · subst hK0
      have h0 : C01.msgPoly β (Nat.log 2 n) 0 v = 0 := by
        simp [C01.msgPoly]
      rw [h0] at hdist ⊢
      have hnorm : ‖z‖₀ ≤ e := by
        have hz0 : ((fun x => (0 : F[X]).eval x) ∘ colDom β n) = 0 := by
          funext x; simp
        rw [hz0, hammingDist_zero_right] at hdist
        exact hdist
      simp [decoderWith, hnorm]
    · have hnat : (C01.msgPoly β (Nat.log 2 n) K v).natDegree < K := by
        by_cases h0 : C01.msgPoly β (Nat.log 2 n) K v = 0
        · rw [h0, natDegree_zero]; exact hKpos
        · exact (natDegree_lt_iff_degree_lt h0).mpr hdeg
      exact decoderWith_eq_some hs (by omega) (by omega) hinj hnat hdist
  rw [bwDecColWith_eq_some_iff_decoder]
  exact ⟨_, hdec, hdeg, novelCoeffs_msgPoly β hKd hO1 v⟩

/-- soundness for ANY solver (no specification needed: the final distance check is in BW) -/
theorem bwDecColWith_sound
    (solve : ∀ {a b : ℕ}, Matrix (Fin a) (Fin b) F → (Fin a → F) → Option (Fin b → F))
    (β : ℕ → F) (n : ℕ+) (K e : ℕ) (hK : K ≤ 2 ^ Nat.log 2 n)
    (hO1 : ∀ j < Nat.log 2 n, (Wpoly β j).eval (β j) ≠ 0) {z : Fin n → F} {v : Fin K → F}
    (h : bwDecColWith solve β n K e z = some v) : G06R2.colDist (enc (rsFam β) n K) v z ≤ e := by
  obtain ⟨f, hdec, hdeg, rfl⟩ := (bwDecColWith_eq_some_iff_decoder solve β n K e z v).mp h
  rw [colDist_eq_hammingDist, enc_eq_eval_comp, msgPoly_novelCoeffs β hK hO1 hdeg]
  exact hammingDist_le_of_decoderWith_eq_some hdec

end SolverSwap

end Zook.Char2.Capstone.C07
