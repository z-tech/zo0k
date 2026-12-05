import LinearCodes.CoordinateSplit
import Zook.Char2.Capstone.TargetsRev2
import Zook.Char2.Capstone.Work.F04

/-!
# C00 — the chosen linear code and its evaluation domain (against G06 rev 2)

Frozen targets (read-only, `Zook.Char2/Capstone/TargetsRev2.lean`, namespace `G06R2.RS`):
* `RS.C00spec β` — the RS family `rsFam β` at length `2^d` is the novel basis
  `basis(β, d, i)` evaluated at the affine point `domN β d x`;
* `RS.C00dom β` — `domN β d x` is the `Upstreaming` FFT affine point
  `β_d + span β (addressEquiv⁻¹ x)`;
* `RS.C00enc β` — the interface encoder `enc (rsFam β)` at length `2^d` is
  `LinearCodes.NovelBasis.encode` on that affine domain.

Delivered here (namespace `Zook.Char2.Capstone.C00`):
* `c00spec`, `c00dom`, `c00enc` : the three frozen targets, for EVERY `β : ℕ → F` over every
  field of characteristic two (`c00spec`/`c00enc` need no characteristic hypothesis at all);
* the column layout `colLayout` (body ‖ carried ‖ pads as an `Equiv` onto `Fin l.K`), checked
  against the frozen positions `bodyPos`, `carriedPos`, `padPos` (`layout_body`, `layout_carried`,
  `layout_pad`);
* evaluation domains `rsDom`, `levelDom`, `auxDom` with injectivity (from the O1 normalizers,
  producer F04) and size `n`;
* the explicit additive-FFT algorithm: `enc (rsFam β)` = LCH14 `transform` (Upstreaming).

No code-security conclusion (injectivity of the ENCODER, distance, proximity, pad surjectivity)
is stated or assumed: those are C01/C02/C03/C08. Domain injectivity takes the frozen O1 predicate
`G06R2.Normalizers` as a hypothesis, discharged for every `RSParams` by F04 (`rs_normalizers`).
-/

open Zook.Char2.Bsm2
open scoped BigOperators
open LinearCodes.NovelBasis

namespace Zook.Char2.Capstone.C00

/-! ## 1. Bit decomposition of the FFT affine point -/

section Span
variable {F : Type} [Field F]

/-- the FFT subspace point of a high-bit-first address is the `𝔽₂`-combination of `β_j`
selected by the bits of its integer address -/
theorem span_eq_sum_testBit (β : ℕ → F) :
    ∀ (n : ℕ) (s : FFT.Bits n),
      FFT.span β s = ∑ j : Fin n, if (FFT.address s).testBit j then β j else 0
  | 0, _ => by simp [FFT.span]
  | n + 1, s => by
    rcases s with ⟨b, t⟩
    have ht := FFT.address_lt n t
    rw [Fin.sum_univ_castSucc]
    simp only [FFT.span, FFT.address, Fin.val_castSucc, Fin.val_last]
    rw [span_eq_sum_testBit β n t, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      cases b <;> simp [Nat.testBit_two_pow_add_gt j.isLt]
    · cases b <;> simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ht]

theorem address_addressEquiv_symm (d : ℕ) (x : Fin (2 ^ d)) :
    FFT.address ((FFT.addressEquiv d).symm x) = x :=
  congrArg Fin.val ((FFT.addressEquiv d).apply_symm_apply x)

/-- **RS.C00dom (frozen target).** -/
theorem c00dom (β : ℕ → F) : G06R2.RS.C00dom β := fun d x => by
  rw [domN, span_eq_sum_testBit, address_addressEquiv_symm]

end Span

/-! ## 2. The RS family and encoder at length `2^d` -/

section RSFam
variable {F : Type} [Field F]

theorem log_pow2 (d : ℕ) : Nat.log 2 ((G06R2.RS.pow2 d : ℕ+) : ℕ) = d :=
  Nat.log_pow (by norm_num) d

/-- **RS.C00spec (frozen target).** -/
theorem c00spec (β : ℕ → F) : G06R2.RS.C00spec β := by
  intro d K x i
  show (basis β (Nat.log 2 (2 ^ d)) i).eval (domN β (Nat.log 2 (2 ^ d)) x) = _
  rw [Nat.log_pow (by norm_num) d]

/-- **RS.C00enc (frozen target).** -/
theorem c00enc (β : ℕ → F) : G06R2.RS.C00enc β := by
  intro d K c
  funext x
  simp only [enc, encode, c00spec β d K x]

end RSFam

/-! ## 3. Total linear encoders (any code family) and the interleaved row alphabet -/

/-! ## 4. Source / pad coordinate spaces (LAY-DP column and pad-first `W2`) -/

section Coords
variable {F : Type} [Field F]

open LinearCodes.CoordinateSplit

/-- The stored order is body, padding, carried. The source view joins body and carried. -/
def colLayout (l : LevelShape) : (Fin l.body ⊕ Fin l.carried) ⊕ Fin l.κ ≃ Fin l.K :=
  (Equiv.sumAssoc _ _ _).trans <|
  ((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans <|
  (Equiv.sumAssoc _ _ _).symm.trans <|
  (finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv

@[simp] theorem layout_body (l : LevelShape) (j : Fin l.body) :
    colLayout l (.inl (.inl j)) = bodyPos l j := rfl
@[simp] theorem layout_carried (l : LevelShape) (j : Fin l.carried) :
    colLayout l (.inl (.inr j)) = carriedPos l j := rfl
@[simp] theorem layout_pad (l : LevelShape) (j : Fin l.κ) :
    colLayout l (.inr j) = padPos l j := rfl

end Coords

/-! ## 5. Encoders on SOURCE × PAD coordinates; affine slices -/

/-! ## 6. Evaluation domains: injection and size (O1 normalizers, producer F04) -/

section Domain
variable {F : Type} [Field F]

/-- the RS evaluation domain at length `2^d`: the affine `𝔽₂`-subspace `β_d + ⟨β_0..β_{d-1}⟩` -/
def rsDom (β : ℕ → F) (d : ℕ) : Fin (2 ^ d) → F := fun x => domN β d x

/-- evaluation domain of an RS level (length `n = 2^{log n}`) -/
def levelDom (β : ℕ → F) (l : LevelShape) : Fin l.n → F := fun x => domN β (Nat.log 2 l.n) x

/-- evaluation domain of `W2` -/
def auxDom (β : ℕ → F) (sh : Shape) : Fin sh.aux.n2 → F :=
  fun x => domN β (Nat.log 2 sh.aux.n2) x

variable [CharP F 2]

/-- the affine domain is injective under the normalizers below `d` -/
theorem rsDom_injective (β : ℕ → F) (d : ℕ)
    (h : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0) : Function.Injective (rsDom β d) := by
  rw [show rsDom β d = _ from funext (c00dom β d)]
  exact FFT.affine_domain_injective β d h (β d)

/-- `domN β d` is injective on `[0, 2^d)` -/
theorem domN_injOn (β : ℕ → F) (d : ℕ) (h : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0)
    {x y : ℕ} (hx : x < 2 ^ d) (hy : y < 2 ^ d) (hxy : domN β d x = domN β d y) : x = y :=
  congrArg Fin.val (rsDom_injective β d h (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)

theorem dom_embedding (β : ℕ → F) {n : ℕ+} {d : ℕ} (hn : (n : ℕ) = 2^d)
    (norm : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0) :
    Function.Injective (fun x : Fin n => domN β d x.val) :=
  fun x y eq => Fin.ext (domN_injOn β d norm (hn ▸ x.isLt) (hn ▸ y.isLt) eq)

theorem levelDom_injective (β : ℕ → F) {e : ℕ} {l : LevelShape} (hN : G06R2.Normalizers β e)
    (hl : RSLevel e l) : Function.Injective (levelDom β l) :=
  dom_embedding β hl.1 (fun j hj => hN j (by have := hl.2.2.1; omega))

theorem auxDom_injective (β : ℕ → F) {e : ℕ} {sh : Shape} (hN : G06R2.Normalizers β e)
    (ha : RSAux e sh) : Function.Injective (auxDom β sh) :=
  dom_embedding β ha.1 (fun j hj => hN j (by have := ha.2.2.1; omega))

/-- the level evaluation domain as an embedding `Fin n ↪ F` -/
def levelDomEmb (β : ℕ → F) {e : ℕ} {l : LevelShape} (hN : G06R2.Normalizers β e)
    (hl : RSLevel e l) : Fin l.n ↪ F :=
  ⟨levelDom β l, levelDom_injective β hN hl⟩

def auxDomEmb (β : ℕ → F) {e : ℕ} {sh : Shape} (hN : G06R2.Normalizers β e)
    (ha : RSAux e sh) : Fin sh.aux.n2 ↪ F :=
  ⟨auxDom β sh, auxDom_injective β hN ha⟩

end Domain

/-! ## 7. The explicit algorithm: `enc (rsFam β)` is the LCH14 additive FFT -/

section FFTAlg
variable {F : Type} [Field F] [CharP F 2]

/-- full-length messages: the encoder equals the butterfly transform with offset `β_d` -/
theorem enc_rsFam_eq_transform (β : ℕ → F) (d : ℕ) (h : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0)
    (c : Fin (2 ^ d) → F) (x : Fin (2 ^ d)) :
    enc (rsFam β) (G06R2.RS.pow2 d) (2 ^ d) c x =
      FFT.transform β d (β d) (fun s => c (FFT.addressEquiv d s)) ((FFT.addressEquiv d).symm x) := by
  rw [FFT.transform_eq_encode β d h, c00enc β d (2 ^ d) c, funext (c00dom β d)]

/-- messages of dimension `K ≤ 2^d`: the encoder equals the transform of the zero-extended
coefficient vector -/
theorem enc_rsFam_eq_transform_zeroExtend (β : ℕ → F) (d K : ℕ) (hK : K ≤ 2 ^ d)
    (h : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0) (c : Fin K → F) (x : Fin (2 ^ d)) :
    enc (rsFam β) (G06R2.RS.pow2 d) K c x =
      FFT.transform β d (β d) (fun s => FFT.zeroExtend c (FFT.addressEquiv d s))
        ((FFT.addressEquiv d).symm x) := by
  rw [FFT.transform_zeroExtend_eq_encode β d K hK h, c00enc β d K c, funext (c00dom β d)]

end FFTAlg

/-! ## 8. Frozen-target bundle -/

end Zook.Char2.Capstone.C00
