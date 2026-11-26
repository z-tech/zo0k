import Zook.Char2.Capstone.Work.C00

/-!
# C01 — identify the novel-basis RS encoder image with ArkLib's `ReedSolomon.code`

Frozen target (read-only, `Zook.Char2/Capstone/TargetsRev2.lean`, namespace `G06R2.RS`):

```
def C01 [CharP F 2] (β : ℕ → F) (e : ℕ) : Prop :=
  Normalizers β e →
    (∀ l, RSLevel e l → (levelCode (rsFam β) l).Inj) ∧
    (∀ d K (hinj : Function.Injective (fun x : Fin (2 ^ d) => domN β d x)), d + 1 ≤ e → K ≤ 2 ^ d →
      Set.range (enc (rsFam β) (pow2 d) K) =
        ((ReedSolomon.code ⟨fun x : Fin (2 ^ d) => domN β d x, hinj⟩ K : Submodule F _) : Set _))
```

After the coordinator's fix D-C01 the frozen def takes an explicit `[CharP F 2]`
(`RS.C01 : {F} → [Field F] → [CharP F 2] → (ℕ → F) → ℕ → Prop`). Control: without it the INJ
conjunct is FALSE in odd characteristic (`counterexample_char3` on `C01OldReading`: `F = ZMod 3`,
`β ≡ 1`, `e = 4`, a legal `RSLevel 4` level with `n = 8`, `K = 6`); the range conjunct holds over
every field. `c01` needs no `Fintype`/`DecidableEq`.

Contents
* `msgPoly β d K c = ∑ᵢ C(cᵢ)·X_i^{(d)}`: the message polynomial in the novel basis.
* `enc_rsFam_eq_eval`: the frozen family encoder is evaluation of `msgPoly` on `domN β (log n)`.
* `msgPoly_mem_degreeLT`, `range_enc_rsFam` (any `n`, any field): code identification with
  ArkLib's `ReedSolomon.code` on the RS domain (`NovelBasisRank.prefix_span_degreeLT`,
  `exists_prefix_coefficients`).
* `enc_rsFam_injective` (char 2): rank / INJ at any `K ≤ n` with `n = 2^d` points.
* `level_inj`, `aux_inj`, `range_levelCode`, `range_auxCode`: per RS level and for `W2`.
* `c01`: the frozen target; `target_rsParams`: for every `RSParams` (O1 from F04).
-/

open Zook.Char2.Bsm2
open scoped BigOperators
open Polynomial LinearCodes.NovelBasis

namespace Zook.Char2.Capstone.C01

/-! ## 1. The message polynomial and the evaluation identity (any field) -/

section AnyField
variable {F : Type} [Field F]

/-- message polynomial `Σᵢ cᵢ·X_i` in the novel basis of order `d` -/
noncomputable def msgPoly (β : ℕ → F) (d K : ℕ) (c : Fin K → F) : F[X] :=
  ∑ i : Fin K, C (c i) * basis β d i.val

/-- the frozen family encoder at any length `n` is evaluation of `msgPoly` on `domN β (log₂ n)` -/
theorem enc_rsFam_eq_eval (β : ℕ → F) (n : ℕ+) (K : ℕ) (c : Fin K → F) (x : Fin n) :
    enc (rsFam β) n K c x = (msgPoly β (Nat.log 2 n) K c).eval (domN β (Nat.log 2 n) x) := by
  simp only [enc, msgPoly, eval_finsetSum, eval_mul, eval_C]
  rfl

/-- same at `n = pow2 d`, in terms of `d` -/
theorem enc_pow2_eq_eval (β : ℕ → F) (d K : ℕ) (c : Fin K → F) (x : Fin (2 ^ d)) :
    enc (rsFam β) (G06R2.RS.pow2 d) K c x = (msgPoly β d K c).eval (domN β d x) := by
  rw [Zook.Char2.Capstone.C00.c00enc β d K c, encode_eq_eval]
  rfl

/-- a length-`K` message is a polynomial of degree `< K` (O1 below `d`, `K ≤ 2^d`; `K = 0` ok) -/
theorem msgPoly_mem_degreeLT (β : ℕ → F) {d K : ℕ} (hK : K ≤ 2 ^ d)
    (h : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0) (c : Fin K → F) :
    msgPoly β d K c ∈ degreeLT F K := by
  rw [← prefix_span_degreeLT β d K hK h]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Code identification (generic length).** For any length `n` whose RS order is `d`
(`log₂ n = d`), any dimension `K ≤ 2^d` and any injective domain, the encoder image is exactly
ArkLib's Reed–Solomon code of degree bound `K` on `domN β d`. -/
theorem range_enc_rsFam (β : ℕ → F) (n : ℕ+) {d K : ℕ} (hd : Nat.log 2 n = d) (hK : K ≤ 2 ^ d)
    (h : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0)
    (hinj : Function.Injective (fun x : Fin n => domN β d x)) :
    Set.range (enc (rsFam β) n K) =
      ((ReedSolomon.code ⟨fun x : Fin n => domN β d x, hinj⟩ K : Submodule F (Fin n → F)) :
        Set (Fin n → F)) := by
  subst hd
  ext f
  constructor
  · rintro ⟨c, rfl⟩
    rw [SetLike.mem_coe, ReedSolomon.mem_code_iff_eval]
    exact ⟨msgPoly β _ K c, mem_degreeLT.mp (msgPoly_mem_degreeLT β hK h c),
      fun x => (enc_rsFam_eq_eval β n K c x).symm⟩
  · intro hf
    rw [SetLike.mem_coe, ReedSolomon.mem_code_iff_eval] at hf
    obtain ⟨p, hp, hpe⟩ := hf
    obtain ⟨c, hc⟩ := exists_prefix_coefficients β _ K hK h p hp
    refine ⟨c, funext fun x => ?_⟩
    rw [enc_rsFam_eq_eval, msgPoly, hc]
    exact hpe x

/-- **Code identification at `n = pow2 d`** (the frozen second conjunct's form). -/
theorem range_enc_pow2 (β : ℕ → F) {d K : ℕ} (hK : K ≤ 2 ^ d)
    (h : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0)
    (hinj : Function.Injective (fun x : Fin (2 ^ d) => domN β d x)) :
    Set.range (enc (rsFam β) (G06R2.RS.pow2 d) K) =
      ((ReedSolomon.code ⟨fun x : Fin (2 ^ d) => domN β d x, hinj⟩ K :
          Submodule F (Fin (2 ^ d) → F)) : Set (Fin (2 ^ d) → F)) :=
  range_enc_rsFam β (G06R2.RS.pow2 d) (Zook.Char2.Capstone.C00.log_pow2 d) hK h hinj

end AnyField

/-! ## 2. Injectivity (rank) in characteristic two -/

section CharTwo
variable {F : Type} [Field F] [CharP F 2]

/-- distinct messages give distinct message polynomials (FFT `message_polynomial_injective`) -/
theorem msgPoly_injective (β : ℕ → F) {d K : ℕ} (hK : K ≤ 2 ^ d)
    (h : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0) : Function.Injective (msgPoly β d K) :=
  FFT.message_polynomial_injective β d K hK h

/-- **INJ (generic length).** If `n = 2^d` with `log₂ n = d`, O1 below `d` and `K ≤ n`, the
encoder `enc (rsFam β) n K` is injective: two messages with equal codewords give polynomials of
degree `< K ≤ n` agreeing on the `n` distinct points of the affine domain. -/
theorem enc_rsFam_injective (β : ℕ → F) (n : ℕ+) {d K : ℕ} (hn : (n : ℕ) = 2 ^ d)
    (hd : Nat.log 2 n = d) (hK : K ≤ n) (h : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0) :
    Function.Injective (enc (rsFam β) n K) := by
  classical
  subst hd
  have hK' : K ≤ 2 ^ Nat.log 2 n := hn ▸ hK
  have hdom : Function.Injective (fun x : Fin n => domN β (Nat.log 2 n) x) := by
    intro x y hxy
    exact Fin.ext (Zook.Char2.Capstone.C00.domN_injOn β _ h (hn ▸ x.isLt) (hn ▸ y.isLt) hxy)
  intro a b hab
  apply msgPoly_injective β hK' h
  have hcard : (Finset.univ.image (fun x : Fin n => domN β (Nat.log 2 n) x)).card = n := by
    rw [Finset.card_image_of_injective _ hdom, Finset.card_univ, Fintype.card_fin]
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
    (Finset.univ.image (fun x : Fin n => domN β (Nat.log 2 n) x))
  · rw [hcard]
    have hsub : msgPoly β _ K a - msgPoly β _ K b ∈ degreeLT F K :=
      Submodule.sub_mem _ (msgPoly_mem_degreeLT β hK' h a) (msgPoly_mem_degreeLT β hK' h b)
    exact lt_of_lt_of_le (mem_degreeLT.mp hsub) (by exact_mod_cast hK)
  · intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    rw [← enc_rsFam_eq_eval, ← enc_rsFam_eq_eval, hab]

omit [CharP F 2] in
/-- O1 normalizers below `e` give O1 below any `d < e` -/
theorem normalizers_below {β : ℕ → F} {e d : ℕ} (hN : G06R2.Normalizers β e) (hd : d + 1 ≤ e) :
    ∀ j < d, (Wpoly β j).eval (β j) ≠ 0 :=
  fun j hj => hN j (by omega)

/-- **INJ at every RS level** -/
theorem level_inj (β : ℕ → F) {e : ℕ} (hN : G06R2.Normalizers β e) {l : LevelShape}
    (hl : RSLevel e l) : (levelCode (rsFam β) l).Inj :=
  show Function.Injective (enc (rsFam β) l.n l.K) from enc_rsFam_injective β l.n hl.1 rfl (by have := hl.2.2.2.2.1; omega)
    (normalizers_below hN hl.2.2.1)

/-- **INJ at the aux code `W2`** (not part of the frozen `RS.C01`; feeds `CodeHyps`) -/
theorem aux_inj (β : ℕ → F) {e : ℕ} (hN : G06R2.Normalizers β e) {sh : Shape}
    (ha : RSAux e sh) : (auxCode (rsFam β) sh).Inj :=
  show Function.Injective (enc (rsFam β) sh.aux.n2 sh.K2) from enc_rsFam_injective β sh.aux.n2 ha.1 rfl (by have := ha.2.2.2.2; omega)
    (normalizers_below hN ha.2.2.1)

/-- **Range at every RS level**: the level code's image is ArkLib's RS code of degree bound
`K` on the level domain (`C00.levelDomEmb`). Feeds C03's T2 bridges. -/
theorem range_levelCode (β : ℕ → F) {e : ℕ} (hN : G06R2.Normalizers β e) {l : LevelShape}
    (hl : RSLevel e l) :
    Set.range (enc (rsFam β) l.n l.K) =
      ((ReedSolomon.code (Zook.Char2.Capstone.C00.levelDomEmb β hN hl) l.K :
        Submodule F (Fin l.n → F)) : Set (Fin l.n → F)) :=
  range_enc_rsFam β l.n rfl (hl.1 ▸ (by have := hl.2.2.2.2.1; omega))
    (normalizers_below hN hl.2.2.1) _

/-- **Range at `W2`** on `C00.auxDomEmb` -/
theorem range_auxCode (β : ℕ → F) {e : ℕ} (hN : G06R2.Normalizers β e) {sh : Shape}
    (ha : RSAux e sh) :
    Set.range (enc (rsFam β) sh.aux.n2 sh.K2) =
      ((ReedSolomon.code (Zook.Char2.Capstone.C00.auxDomEmb β hN ha) sh.K2 :
        Submodule F (Fin sh.aux.n2 → F)) : Set (Fin sh.aux.n2 → F)) :=
  range_enc_rsFam β sh.aux.n2 rfl (ha.1 ▸ (by have := ha.2.2.2.2; omega))
    (normalizers_below hN ha.2.2.1) _

/-- **RS.C01 (frozen target)**, for every `β`, `e` over every field of characteristic two. -/
theorem c01 (β : ℕ → F) (e : ℕ) : G06R2.RS.C01 β e := by
  intro hN
  refine ⟨fun l hl => level_inj β hN hl, ?_⟩
  intro d K hinj hd hK
  exact range_enc_pow2 β hK (normalizers_below hN hd) hinj

end CharTwo

/-- for every RS bundle (O1 discharged by F04 `rs_normalizers`) -/
theorem target_rsParams {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : RSParams F p q) :
    (∀ l, RSLevel P.field.e l → (levelCode (rsFam P.field.β) l).Inj) ∧
    (∀ d K (hinj : Function.Injective (fun x : Fin (2 ^ d) => domN P.field.β d x)),
      d + 1 ≤ P.field.e → K ≤ 2 ^ d →
      Set.range (enc (rsFam P.field.β) (G06R2.RS.pow2 d) K) =
        ((ReedSolomon.code ⟨fun x : Fin (2 ^ d) => domN P.field.β d x, hinj⟩ K :
          Submodule F (Fin (2 ^ d) → F)) : Set (Fin (2 ^ d) → F))) :=
  c01 P.field.β P.field.e (Zook.Char2.Capstone.F04.rs_normalizers P)

/-! ## 3. Control: the characteristic-two premise is load-bearing for INJ

Documents why the frozen `RS.C01` now carries `[CharP F 2]` (coordinator fix D-C01). Before that
fix the def elaborated with `[Field F]` only; `C01OldReading` below is that body VERBATIM with
no characteristic premise. Over `ZMod 3` with `β ≡ 1`: every `W_j(1) = 2^{2^j-1} ≠ 0`, so `Normalizers β e` holds for all
`e`, but the domain `domN β 3` takes at most 3 values while the level dimension is `K = 6`;
the nonzero message polynomial `X³ − X` (degree `3 < 6`) vanishes on all of `ZMod 3`. -/
section Counterexample

/-- the level `n = 8, K = 6 (body 4, κ 1, carried 1), rad = 1` -/
def lvl8 : LevelShape := ⟨0, 4, 1, 1, 8, 1, 1⟩

theorem lvl8_rsLevel : RSLevel 4 lvl8 := by decide

theorem wpoly_one_ne_zero (j : ℕ) : (Wpoly (fun _ => (1 : ZMod 3)) j).eval 1 ≠ 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Wpoly_succ, eval_mul, eval_add, eval_C]
    refine mul_ne_zero ih ?_
    rw [← two_mul]
    exact mul_ne_zero (by decide) ih

theorem normalizers_one (e : ℕ) : G06R2.Normalizers (fun _ => (1 : ZMod 3)) e :=
  fun j _ => wpoly_one_ne_zero j

/-- the body of `RS.C01` under the OLD (pre-D-C01) reading: any field, no characteristic -/
def C01OldReading {F : Type} [Field F] (β : ℕ → F) (e : ℕ) : Prop :=
  G06R2.Normalizers β e →
    (∀ l, RSLevel e l → (levelCode (rsFam β) l).Inj) ∧
    (∀ d K (hinj : Function.Injective (fun x : Fin (2 ^ d) => domN β d x)), d + 1 ≤ e → K ≤ 2 ^ d →
      Set.range (enc (rsFam β) (G06R2.RS.pow2 d) K) =
        ((ReedSolomon.code ⟨fun x : Fin (2 ^ d) => domN β d x, hinj⟩ K :
            Submodule F (Fin (2 ^ d) → F)) : Set (Fin (2 ^ d) → F)))

/-- in characteristic two the old reading IS the frozen target (definitionally) -/
theorem c01OldReading_iff {F : Type} [Field F] [CharP F 2] (β : ℕ → F) (e : ℕ) :
    C01OldReading β e ↔ G06R2.RS.C01 β e := Iff.rfl

/-- the old reading fails over `ZMod 3` (characteristic 3): `[CharP F 2]` is necessary. -/
theorem counterexample_char3 : ¬ C01OldReading (fun _ => (1 : ZMod 3)) 4 := by
  intro hC
  have hinj := (hC (normalizers_one 4)).1 lvl8 lvl8_rsLevel
  set β : ℕ → ZMod 3 := fun _ => 1
  have hK : lvl8.K ≤ 2 ^ 3 := by decide
  have hO : ∀ j < 3, (Wpoly β j).eval (β j) ≠ 0 := fun j _ => wpoly_one_ne_zero j
  have hdeg : (X ^ 3 - X : (ZMod 3)[X]).degree < lvl8.K := by
    rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X, degree_X_pow]; decide), degree_X_pow]
    decide
  obtain ⟨c, hc⟩ := exists_prefix_coefficients β 3 lvl8.K hK hO _ hdeg
  have hzero : (levelCode (rsFam β) lvl8).enc c = (levelCode (rsFam β) lvl8).enc 0 := by
    change enc (rsFam β) lvl8.n lvl8.K c = enc (rsFam β) lvl8.n lvl8.K 0
    funext x
    have hlog : Nat.log 2 (lvl8.n : ℕ) = 3 := by decide
    rw [enc_rsFam_eq_eval, enc_rsFam_eq_eval, hlog]
    have h0 : msgPoly β 3 lvl8.K 0 = 0 := by simp [msgPoly]
    rw [h0, msgPoly, hc, eval_zero, eval_sub, eval_pow, eval_X, ZMod.pow_card, sub_self]
  have hc0 : c = 0 := hinj hzero
  have : (X ^ 3 - X : (ZMod 3)[X]) = 0 := by
    rw [← hc, hc0]; simp
  have h1 := congrArg (fun p => p.coeff 3) this
  simp [coeff_X] at h1

end Counterexample

end Zook.Char2.Capstone.C01
