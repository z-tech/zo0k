import LinearCodes.GradedCoefficients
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

/-- The concrete extractor computes the graded polynomial decoder. -/
theorem triCoeffs_eq (b : ℕ → F[X]) : ∀ K f,
    triCoeffs b K f = LinearCodes.GradedCoefficients.triCoeffs b K f
  | 0, _ => rfl
  | K+1, f => by
    funext i
    rw [triCoeffs_succ, LinearCodes.GradedCoefficients.triCoeffs_succ, triCoeffs_eq b K]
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
    novelCoeffs β d K (C01.msgPoly β d K v) = v := by
  rw [novelCoeffs, triCoeffs_eq]
  exact LinearCodes.GradedCoefficients.triCoeffs_sum _ K (basis_triangular β hK h) v

/-- **`msgPoly ∘ NovelCoefficients = id` on `degreeLT K`** (encode ∘ coefficients inverse) -/
theorem msgPoly_novelCoeffs (β : ℕ → F) {d K : ℕ} (hK : K ≤ 2 ^ d)
    (h : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0) {f : F[X]} (hf : f.degree < K) :
    C01.msgPoly β d K (novelCoeffs β d K f) = f := by
  rw [novelCoeffs, triCoeffs_eq]
  exact LinearCodes.GradedCoefficients.sum_triCoeffs _ K (basis_triangular β hK h) f hf

end Novel

/-! ## 3. Generic facts about ANY decoder satisfying `C07.DC` (any code family) -/

section GenericDC
variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] in
/-- `colDist` is the (Mathlib/ArkLib) Hamming distance of the codeword to the word -/
theorem colDist_eq_hammingDist {n K : ℕ} (enc' : (Fin K → F) → Fin n → F) (v : Fin K → F)
    (z : Fin n → F) : G06R2.colDist enc' v z = hammingDist z (enc' v) :=
  hammingDist_comm (enc' v) z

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
  exact congrArg some (funext fun c => by simp only [hcol c, Option.get_some])

/-- the analysis decoder's output is `Close` -/
theorem close_of_decSpec_some {b : CodeFam F} {n : ℕ+} {K m rad : ℕ} {y : Fin n → Fin m → F}
    {V : Fin m → Fin K → F} (h : decSpec b n K m rad y = some V) : Close b n K m rad V y :=
  (LinearCodes.RowAgreement.decode_some (near := fun v => Close b n K m rad v y) h).1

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
    Close b n K 1 rad V y ↔ G06R2.colDist (enc b n K) (V 0) (G06R2.col y 0) ≤ rad :=
  Iff.rfl

/-- **Column agreement with the analysis decoder**: a DC decoder that is also SOUND (returns only
messages within `e`) equals `decSpec` at width 1. -/
theorem eq_decSpec_of_dc {b : CodeFam F} {n : ℕ+} {K e : ℕ} {decCol : G06R2.ColDecoder F n K}
    (hDC : G06R2.C07.DC b n K e decCol)
    (hsound : ∀ z v, decCol z = some v → G06R2.colDist (enc b n K) v z ≤ e) (z : Fin n → F) :
    decCol z = (decSpec b n K 1 e (fun x _ => z x)).map (fun V => V 0) := by
  let repr : (Fin 1 → Fin K → F) ≃ (Fin K → F) := Equiv.funUnique (Fin 1) _
  apply LinearCodes.RowAgreement.realize repr (near := fun V => Close b n K 1 e V (fun x _ => z x))
  intro V
  rw [close_one_iff]
  exact ⟨hDC _ _, hsound _ _⟩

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
  cases BerlekampWelch.decoder e K (colDom β n) z <;> simp

omit [DecidableEq F] in
/-- the frozen RS encoder is evaluation of the message polynomial on `colDom` -/
theorem enc_eq_eval_comp (β : ℕ → F) (n : ℕ+) (K : ℕ) (v : Fin K → F) :
    enc (rsFam β) n K v =
      (fun x => (C01.msgPoly β (Nat.log 2 n) K v).eval x) ∘ colDom β n :=
  funext (C01.enc_rsFam_eq_eval β n K v)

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
    rwa [← enc_eq_eval_comp, ← colDist_eq_hammingDist]
  have hdeg : (C01.msgPoly β (Nat.log 2 n) K v).degree < K :=
    mem_degreeLT.mp (C01.msgPoly_mem_degreeLT β hKd hO1 v)
  have hdec : BerlekampWelch.decoder e K (colDom β n) z =
      some (C01.msgPoly β (Nat.log 2 n) K v) := by
    rcases Nat.eq_zero_or_pos K with hK0 | hKpos
    · subst hK0
      rw [show C01.msgPoly β (Nat.log 2 n) 0 v = 0 by simp [C01.msgPoly]] at hdist ⊢
      rw [show (fun x => (0 : F[X]).eval x) ∘ colDom β n = 0 from funext fun _ => eval_zero,
        hammingDist_zero_right] at hdist
      simp [BerlekampWelch.decoder, hdist]
    · refine BerlekampWelch.decoder_eq_some (by omega) (by omega) hinj ?_ hdist
      by_cases h0 : C01.msgPoly β (Nat.log 2 n) K v = 0
      · simp [h0, hKpos]
      · exact (natDegree_lt_iff_degree_lt h0).mpr hdeg
  exact (bwDecCol_eq_some_iff_decoder ..).mpr ⟨_, hdec, hdeg, novelCoeffs_msgPoly β hKd hO1 v⟩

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
  simp only [Option.eq_none_iff_forall_ne_some, ne_eq, bwDecCol_eq_some_iff β n K e hn hO1 hrad,
    not_le]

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

end RSSlot


end Zook.Char2.Capstone.C07
