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
* total, linear, explicit encoders as `LinearMap`s: `encL` (any `CodeFam`), `encInterL`
  (interleaved, row alphabet `Fin m → F`), `rsEncL`, and the per-level / `W2` encoders on the
  SOURCE × PAD coordinate spaces (`levelEncSplit`, `auxEncSplit`) through the explicit linear
  coordinate equivalences `colSplit` (LAY-DP: body ‖ κ pads ‖ carried) and `auxSplit`
  (pad-first `[0, κ2)`), checked against the frozen layout (`bodyPos`, `padPos`, `carriedPos`,
  `w2PadPos`, `layoutCol`);
* the affine-slice decomposition (fixing pad coins gives a translate of the source subcode);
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
    · apply Finset.sum_congr rfl
      intro j _
      cases b
      · simp
      · simp only [↓reduceIte]
        rw [Nat.testBit_two_pow_add_gt j.isLt]
    · cases b
      · simp [Nat.testBit_lt_two_pow ht]
      · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ht]

theorem address_addressEquiv_symm (d : ℕ) (x : Fin (2 ^ d)) :
    FFT.address ((FFT.addressEquiv d).symm x) = x :=
  congrArg Fin.val ((FFT.addressEquiv d).apply_symm_apply x)

/-- **RS.C00dom (frozen target).** -/
theorem c00dom (β : ℕ → F) : G06R2.RS.C00dom β := by
  intro d x
  unfold domN
  rw [span_eq_sum_testBit, address_addressEquiv_symm]

end Span

/-! ## 2. The RS family and encoder at length `2^d` -/

section RSFam
variable {F : Type} [Field F]

theorem log_pow2 (d : ℕ) : Nat.log 2 ((G06R2.RS.pow2 d : ℕ+) : ℕ) = d :=
  Nat.log_pow (by norm_num) d

theorem rsFam_apply (β : ℕ → F) (n : ℕ+) (K : ℕ) (x : Fin n) (i : Fin K) :
    rsFam β n K x i = (basis β (Nat.log 2 n) i).eval (domN β (Nat.log 2 n) x) := rfl

/-- **RS.C00spec (frozen target).** -/
theorem c00spec (β : ℕ → F) : G06R2.RS.C00spec β := by
  intro d K x i
  show (basis β (Nat.log 2 (2 ^ d)) i).eval (domN β (Nat.log 2 (2 ^ d)) x) = _
  rw [Nat.log_pow (by norm_num) d]

/-- **RS.C00enc (frozen target).** -/
theorem c00enc (β : ℕ → F) : G06R2.RS.C00enc β := by
  intro d K c
  funext x
  simp only [enc, encode]
  exact Finset.sum_congr rfl fun i _ => by rw [c00spec β d K x i]

end RSFam

/-! ## 3. Total linear encoders (any code family) and the interleaved row alphabet -/

section Linear
variable {F : Type} [Field F]

/-- the encoder `enc C n K` as an `F`-linear map (total on `Fin K → F`) -/
def encL (C : CodeFam F) (n : ℕ+) (K : ℕ) : (Fin K → F) →ₗ[F] (Fin n → F) where
  toFun := enc C n K
  map_add' a b := by
    funext x; simp only [enc, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext x; simp only [enc, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

@[simp] theorem encL_apply (C : CodeFam F) (n : ℕ+) (K : ℕ) (c : Fin K → F) :
    encL C n K c = enc C n K c := rfl

/-- the interleaved encoder (`m` columns; row alphabet `Fin m → F`) as an `F`-linear map -/
def encInterL (C : CodeFam F) (n : ℕ+) (K m : ℕ) :
    (Fin m → Fin K → F) →ₗ[F] (Fin n → Fin m → F) where
  toFun := encInter C n K m
  map_add' a b := by
    funext x c; simp only [encInter, Pi.add_apply, ← encL_apply, map_add]
  map_smul' a v := by
    funext x c; simp only [encInter, Pi.smul_apply, RingHom.id_apply, ← encL_apply, map_smul]

@[simp] theorem encInterL_apply (C : CodeFam F) (n : ℕ+) (K m : ℕ) (cols : Fin m → Fin K → F) :
    encInterL C n K m cols = encInter C n K m cols := rfl

/-- row `x` of an interleaved codeword is the vector of the column codewords at `x` -/
theorem encInter_row (C : CodeFam F) (n : ℕ+) (K m : ℕ) (cols : Fin m → Fin K → F) (x : Fin n) :
    encInter C n K m cols x = fun c => enc C n K (cols c) x := rfl

omit [Field F] in
/-- the row alphabet is finite of size `|F|^m` -/
theorem card_rowAlphabet [Fintype F] (m : ℕ) : Fintype.card (Fin m → F) = Fintype.card F ^ m := by
  simp

/-- the per-level record's encoder is the family encoder -/
theorem levelCode_enc [Fintype F] [DecidableEq F] (C : CodeFam F) (l : LevelShape)
    (c : Fin l.K → F) : (levelCode C l).enc c = enc C l.n l.K c := rfl

theorem auxCode_enc [Fintype F] [DecidableEq F] (C : CodeFam F) (sh : Shape)
    (c : Fin sh.K2 → F) : (auxCode C sh).enc c = enc C sh.aux.n2 sh.K2 c := rfl

/-- the RS encoder at length `2^d`, dimension `K` -/
noncomputable def rsEncL (β : ℕ → F) (d K : ℕ) : (Fin K → F) →ₗ[F] (Fin (2 ^ d) → F) :=
  encL (rsFam β) (G06R2.RS.pow2 d) K

theorem rsEncL_apply (β : ℕ → F) (d K : ℕ) (c : Fin K → F) :
    rsEncL β d K c = encode β d K (2 ^ d) (fun x => domN β d x) c :=
  c00enc β d K c

end Linear

/-! ## 4. Source / pad coordinate spaces (LAY-DP column and pad-first `W2`) -/

section Coords
variable {F : Type} [Field F]

/-- assemble a LAY-DP column from source (body ⊕ carried) and pad coordinates -/
def assemble (l : LevelShape) (s : Fin l.body ⊕ Fin l.carried → F) (r : Fin l.κ → F) :
    Fin l.K → F := fun i =>
  if h : i.val < l.body then s (Sum.inl ⟨i, h⟩)
  else if h' : i.val < l.body + l.κ then r ⟨i - l.body, by omega⟩
  else s (Sum.inr ⟨i - l.body - l.κ, by
    have := i.isLt; unfold LevelShape.K at this; omega⟩)

omit [Field F] in
theorem assemble_bodyPos (l : LevelShape) (s : Fin l.body ⊕ Fin l.carried → F) (r : Fin l.κ → F)
    (j : Fin l.body) : assemble l s r (bodyPos l j) = s (Sum.inl j) := by
  have hv : (bodyPos l j : ℕ) = j := rfl
  have hj := j.isLt
  unfold assemble
  rw [dite_eq_left (by omega)]
  exact congrArg (fun k => s (Sum.inl k)) (Fin.ext hv)

omit [Field F] in
theorem assemble_padPos (l : LevelShape) (s : Fin l.body ⊕ Fin l.carried → F) (r : Fin l.κ → F)
    (j : Fin l.κ) : assemble l s r (padPos l j) = r j := by
  have hv : (padPos l j : ℕ) = l.body + j := rfl
  have hj := j.isLt
  unfold assemble
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg r (Fin.ext (by show (padPos l j : ℕ) - l.body = j; omega))

omit [Field F] in
theorem assemble_carriedPos (l : LevelShape) (s : Fin l.body ⊕ Fin l.carried → F)
    (r : Fin l.κ → F) (j : Fin l.carried) : assemble l s r (carriedPos l j) = s (Sum.inr j) := by
  have hv : (carriedPos l j : ℕ) = l.body + l.κ + j := rfl
  unfold assemble
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  exact congrArg (fun k => s (Sum.inr k))
    (Fin.ext (by show (carriedPos l j : ℕ) - l.body - l.κ = j; omega))

/-- **level coordinate split**: `Fin K → F ≃ₗ (source = body ⊕ carried) × (κ pads)`, with the
pad block at the frozen LAY-DP positions `[B, B+κ)` (`padPos`) -/
def colSplit (l : LevelShape) :
    (Fin l.K → F) ≃ₗ[F] (Fin l.body ⊕ Fin l.carried → F) × (Fin l.κ → F) where
  toFun v := (Sum.elim (v ∘ bodyPos l) (v ∘ carriedPos l), v ∘ padPos l)
  invFun p := assemble l p.1 p.2
  map_add' a b := by
    refine Prod.ext (funext fun x => ?_) rfl
    cases x <;> rfl
  map_smul' a v := by
    refine Prod.ext (funext fun x => ?_) rfl
    cases x <;> rfl
  left_inv v := by
    funext i
    simp only [assemble, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    split_ifs with h h'
    · exact congrArg v (Fin.ext rfl)
    · exact congrArg v (Fin.ext (by simp [padPos]; omega))
    · exact congrArg v (Fin.ext (by simp [carriedPos]; omega))
  right_inv p := by
    rcases p with ⟨s, r⟩
    refine Prod.ext (funext fun x => ?_) (funext fun j => assemble_padPos l s r j)
    rcases x with j | j
    · exact assemble_bodyPos l s r j
    · exact assemble_carriedPos l s r j

@[simp] theorem colSplit_symm_apply (l : LevelShape) (s : Fin l.body ⊕ Fin l.carried → F)
    (r : Fin l.κ → F) : (colSplit (F := F) l).symm (s, r) = assemble l s r := rfl

@[simp] theorem colSplit_apply (l : LevelShape) (v : Fin l.K → F) :
    colSplit (F := F) l v = (Sum.elim (v ∘ bodyPos l) (v ∘ carriedPos l), v ∘ padPos l) := rfl

omit [Field F] in
/-- the frozen LAY-DP column `layoutCol` IS `assemble` of its body/carried source and pads -/
theorem layoutCol_eq_assemble (l : LevelShape) (body car : ℕ → F) (pads : Fin l.κ → F) (c : ℕ) :
    layoutCol l body car pads c =
      assemble l (Sum.elim (fun j => body (c * l.body + j)) (fun j => car (c * l.carried + j)))
        pads := by
  funext i
  simp only [layoutCol, assemble, Sum.elim_inl, Sum.elim_inr]

omit [Field F] in
/-- the level code's pad region (`padStart = B`, `padLen = κ`) is exactly `padPos` -/
theorem levelCode_pad_region (C : CodeFam F) (l : LevelShape) (j : Fin l.κ) :
    (levelCode C l).padStart + (j : ℕ) = (padPos l j : ℕ) ∧ (levelCode C l).padLen = l.κ :=
  ⟨rfl, rfl⟩

/-- source dimension of `W2` (pad-first block `[0, κ2)`, then `4 + 2·Σμ` source cells) -/
def auxSrc (sh : Shape) : ℕ := 4 + 2 * sh.sumMu

theorem K2_eq (sh : Shape) : sh.K2 = sh.aux.κ2 + auxSrc sh := by
  unfold Shape.K2 auxSrc; omega

def auxSrcPos (sh : Shape) (j : Fin (auxSrc sh)) : Fin sh.K2 :=
  ⟨sh.aux.κ2 + j, by have := K2_eq sh; have := j.isLt; omega⟩

/-- assemble a `W2` column from source and pad coordinates (pads first) -/
def auxAssemble (sh : Shape) (s : Fin (auxSrc sh) → F) (r : Fin sh.aux.κ2 → F) :
    Fin sh.K2 → F := fun i =>
  if h : i.val < sh.aux.κ2 then r ⟨i, h⟩
  else s ⟨i - sh.aux.κ2, by have := i.isLt; have := K2_eq sh; omega⟩

omit [Field F] in
theorem auxAssemble_w2PadPos (sh : Shape) (s : Fin (auxSrc sh) → F) (r : Fin sh.aux.κ2 → F)
    (j : Fin sh.aux.κ2) : auxAssemble sh s r (w2PadPos sh j) = r j := by
  have hv : (w2PadPos sh j : ℕ) = j := rfl
  have hj := j.isLt
  unfold auxAssemble
  rw [dite_eq_left (by omega)]
  exact congrArg r (Fin.ext hv)

omit [Field F] in
theorem auxAssemble_auxSrcPos (sh : Shape) (s : Fin (auxSrc sh) → F) (r : Fin sh.aux.κ2 → F)
    (j : Fin (auxSrc sh)) : auxAssemble sh s r (auxSrcPos sh j) = s j := by
  have hv : (auxSrcPos sh j : ℕ) = sh.aux.κ2 + j := rfl
  unfold auxAssemble
  rw [dite_eq_right (by omega)]
  exact congrArg s (Fin.ext (by show (auxSrcPos sh j : ℕ) - sh.aux.κ2 = j; omega))

/-- **`W2` coordinate split**: `Fin K2 → F ≃ₗ (source) × (κ2 pads)`, pads at `w2PadPos` -/
def auxSplit (sh : Shape) : (Fin sh.K2 → F) ≃ₗ[F] (Fin (auxSrc sh) → F) × (Fin sh.aux.κ2 → F) where
  toFun v := (v ∘ auxSrcPos sh, v ∘ w2PadPos sh)
  invFun p := auxAssemble sh p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    funext i
    simp only [auxAssemble, Function.comp_apply]
    split_ifs with h
    · exact congrArg v (Fin.ext rfl)
    · exact congrArg v (Fin.ext (by simp [auxSrcPos]; omega))
  right_inv p := by
    rcases p with ⟨s, r⟩
    exact Prod.ext (funext fun j => auxAssemble_auxSrcPos sh s r j)
      (funext fun j => auxAssemble_w2PadPos sh s r j)

@[simp] theorem auxSplit_symm_apply (sh : Shape) (s : Fin (auxSrc sh) → F)
    (r : Fin sh.aux.κ2 → F) : (auxSplit (F := F) sh).symm (s, r) = auxAssemble sh s r := rfl

omit [Field F] in
theorem auxCode_pad_region (C : CodeFam F) (sh : Shape) (j : Fin sh.aux.κ2) :
    (auxCode C sh).padStart + (j : ℕ) = (w2PadPos sh j : ℕ) ∧ (auxCode C sh).padLen = sh.aux.κ2 :=
  ⟨by simp [auxCode, w2PadPos], rfl⟩

end Coords

/-! ## 5. Encoders on SOURCE × PAD coordinates; affine slices -/

section SplitEnc
variable {F : Type} [Field F]

/-- level-`l` encoder on (source, pads): `enc C l.n l.K ∘ colSplit⁻¹`, linear in BOTH -/
def levelEncSplit (C : CodeFam F) (l : LevelShape) :
    ((Fin l.body ⊕ Fin l.carried → F) × (Fin l.κ → F)) →ₗ[F] (Fin l.n → F) :=
  (encL C l.n l.K).comp (colSplit l).symm.toLinearMap

theorem levelEncSplit_apply (C : CodeFam F) (l : LevelShape)
    (s : Fin l.body ⊕ Fin l.carried → F) (r : Fin l.κ → F) :
    levelEncSplit C l (s, r) = enc C l.n l.K (assemble l s r) := rfl

/-- **affine slice**: with the pad coins `r` fixed, the codewords form the translate by the
pad codeword of the source subcode (NOT the whole linear code) -/
theorem levelEncSplit_affine (C : CodeFam F) (l : LevelShape)
    (s : Fin l.body ⊕ Fin l.carried → F) (r : Fin l.κ → F) :
    levelEncSplit C l (s, r) = levelEncSplit C l (0, r) + levelEncSplit C l (s, 0) := by
  rw [← map_add]; congr 1; ext <;> simp

theorem levelEncSplit_slice (C : CodeFam F) (l : LevelShape) (r : Fin l.κ → F) :
    Set.range (fun s => levelEncSplit C l (s, r)) =
      (fun y => levelEncSplit C l (0, r) + y) '' Set.range (fun s => levelEncSplit C l (s, 0)) := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨_, ⟨s, rfl⟩, (levelEncSplit_affine C l s r).symm⟩
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨s, levelEncSplit_affine C l s r⟩

/-- the level codewords (all coordinates, message AND pads) are the range of `levelEncSplit` -/
theorem range_levelEncSplit (C : CodeFam F) (l : LevelShape) :
    Set.range (levelEncSplit C l) = Set.range (enc C l.n l.K) := by
  ext y; constructor
  · rintro ⟨p, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨colSplit l c, by
      simp only [levelEncSplit, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, encL_apply]⟩

/-- `W2` encoder on (source, pads) -/
def auxEncSplit (C : CodeFam F) (sh : Shape) :
    ((Fin (auxSrc sh) → F) × (Fin sh.aux.κ2 → F)) →ₗ[F] (Fin sh.aux.n2 → F) :=
  (encL C sh.aux.n2 sh.K2).comp (auxSplit sh).symm.toLinearMap

theorem auxEncSplit_apply (C : CodeFam F) (sh : Shape) (s : Fin (auxSrc sh) → F)
    (r : Fin sh.aux.κ2 → F) : auxEncSplit C sh (s, r) = enc C sh.aux.n2 sh.K2 (auxAssemble sh s r) :=
  rfl

theorem auxEncSplit_affine (C : CodeFam F) (sh : Shape) (s : Fin (auxSrc sh) → F)
    (r : Fin sh.aux.κ2 → F) :
    auxEncSplit C sh (s, r) = auxEncSplit C sh (0, r) + auxEncSplit C sh (s, 0) := by
  rw [← map_add]; congr 1; ext <;> simp

theorem range_auxEncSplit (C : CodeFam F) (sh : Shape) :
    Set.range (auxEncSplit C sh) = Set.range (enc C sh.aux.n2 sh.K2) := by
  ext y; constructor
  · rintro ⟨p, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨auxSplit sh c, by
      simp only [auxEncSplit, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, encL_apply]⟩

end SplitEnc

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

theorem rsFam_eq_levelDom (β : ℕ → F) (l : LevelShape) (K : ℕ) (x : Fin l.n) (i : Fin K) :
    rsFam β l.n K x i = (basis β (Nat.log 2 l.n) i).eval (levelDom β l x) := rfl

theorem rsFam_eq_auxDom (β : ℕ → F) (sh : Shape) (K : ℕ) (x : Fin sh.aux.n2) (i : Fin K) :
    rsFam β sh.aux.n2 K x i = (basis β (Nat.log 2 sh.aux.n2) i).eval (auxDom β sh x) := rfl

variable [CharP F 2]

/-- the affine domain is injective under the normalizers below `d` -/
theorem rsDom_injective (β : ℕ → F) (d : ℕ)
    (h : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0) : Function.Injective (rsDom β d) := by
  have hfun : rsDom β d = fun x => β d + FFT.span β ((FFT.addressEquiv d).symm x) :=
    funext (c00dom β d)
  rw [hfun]
  exact FFT.affine_domain_injective β d h (β d)

theorem rsDom_injective_of_normalizers (β : ℕ → F) {e d : ℕ} (hN : G06R2.Normalizers β e)
    (hd : d ≤ e) : Function.Injective (rsDom β d) :=
  rsDom_injective β d fun j hj => hN j (by omega)

/-- `domN β d` is injective on `[0, 2^d)` -/
theorem domN_injOn (β : ℕ → F) (d : ℕ) (h : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0)
    {x y : ℕ} (hx : x < 2 ^ d) (hy : y < 2 ^ d) (hxy : domN β d x = domN β d y) : x = y :=
  congrArg Fin.val (rsDom_injective β d h (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)

theorem levelDom_injective (β : ℕ → F) {e : ℕ} {l : LevelShape} (hN : G06R2.Normalizers β e)
    (hl : RSLevel e l) : Function.Injective (levelDom β l) := by
  intro x y hxy
  have hn := hl.1
  exact Fin.ext (domN_injOn β (Nat.log 2 l.n) (fun j hj => hN j (by have := hl.2.2.1; omega))
    (by rw [← hn]; exact x.isLt) (by rw [← hn]; exact y.isLt) hxy)

theorem auxDom_injective (β : ℕ → F) {e : ℕ} {sh : Shape} (hN : G06R2.Normalizers β e)
    (ha : RSAux e sh) : Function.Injective (auxDom β sh) := by
  intro x y hxy
  have hn := ha.1
  exact Fin.ext (domN_injOn β (Nat.log 2 sh.aux.n2) (fun j hj => hN j (by have := ha.2.2.1; omega))
    (by rw [← hn]; exact x.isLt) (by rw [← hn]; exact y.isLt) hxy)

/-- domain size: the level domain has exactly `n` distinct points -/
theorem card_image_levelDom [DecidableEq F] (β : ℕ → F) {e : ℕ} {l : LevelShape}
    (hN : G06R2.Normalizers β e) (hl : RSLevel e l) :
    (Finset.univ.image (levelDom β l)).card = l.n := by
  rw [Finset.card_image_of_injective _ (levelDom_injective β hN hl), Finset.card_univ,
    Fintype.card_fin]

theorem card_image_auxDom [DecidableEq F] (β : ℕ → F) {e : ℕ} {sh : Shape}
    (hN : G06R2.Normalizers β e) (ha : RSAux e sh) :
    (Finset.univ.image (auxDom β sh)).card = sh.aux.n2 := by
  rw [Finset.card_image_of_injective _ (auxDom_injective β hN ha), Finset.card_univ,
    Fintype.card_fin]

/-- the level evaluation domain as an embedding `Fin n ↪ F` -/
def levelDomEmb (β : ℕ → F) {e : ℕ} {l : LevelShape} (hN : G06R2.Normalizers β e)
    (hl : RSLevel e l) : Fin l.n ↪ F :=
  ⟨levelDom β l, levelDom_injective β hN hl⟩

def auxDomEmb (β : ℕ → F) {e : ℕ} {sh : Shape} (hN : G06R2.Normalizers β e)
    (ha : RSAux e sh) : Fin sh.aux.n2 ↪ F :=
  ⟨auxDom β sh, auxDom_injective β hN ha⟩

/-- For every RS bundle, every level's and `W2`'s domain is injective (O1 from F04). -/
theorem rsParams_levelDom_injective [Fintype F] [DecidableEq F] {p q : ℕ} (P : RSParams F p q)
    {l : LevelShape} (hl : l ∈ P.shape.levels) : Function.Injective (levelDom P.field.β l) :=
  levelDom_injective P.field.β (Zook.Char2.Capstone.F04.rs_normalizers P) (P.rsLevels l hl)

theorem rsParams_auxDom_injective [Fintype F] [DecidableEq F] {p q : ℕ} (P : RSParams F p q) :
    Function.Injective (auxDom P.field.β P.shape) :=
  auxDom_injective P.field.β (Zook.Char2.Capstone.F04.rs_normalizers P) P.rsAux

end Domain

/-! ## 7. The explicit algorithm: `enc (rsFam β)` is the LCH14 additive FFT -/

section FFTAlg
variable {F : Type} [Field F] [CharP F 2]

/-- full-length messages: the encoder equals the butterfly transform with offset `β_d` -/
theorem enc_rsFam_eq_transform (β : ℕ → F) (d : ℕ) (h : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0)
    (c : Fin (2 ^ d) → F) (x : Fin (2 ^ d)) :
    enc (rsFam β) (G06R2.RS.pow2 d) (2 ^ d) c x =
      FFT.transform β d (β d) (fun s => c (FFT.addressEquiv d s)) ((FFT.addressEquiv d).symm x) := by
  rw [FFT.transform_eq_encode β d h, c00enc β d (2 ^ d) c]
  congr 1
  exact funext (c00dom β d)

/-- messages of dimension `K ≤ 2^d`: the encoder equals the transform of the zero-extended
coefficient vector -/
theorem enc_rsFam_eq_transform_zeroExtend (β : ℕ → F) (d K : ℕ) (hK : K ≤ 2 ^ d)
    (h : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0) (c : Fin K → F) (x : Fin (2 ^ d)) :
    enc (rsFam β) (G06R2.RS.pow2 d) K c x =
      FFT.transform β d (β d) (fun s => FFT.zeroExtend c (FFT.addressEquiv d s))
        ((FFT.addressEquiv d).symm x) := by
  rw [FFT.transform_zeroExtend_eq_encode β d K hK h, c00enc β d K c]
  congr 1
  exact funext (c00dom β d)

end FFTAlg

/-! ## 8. Frozen-target bundle -/

/-- all three frozen C00 targets, for every `β` over every finite characteristic-two field -/
theorem target {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (β : ℕ → F) :
    G06R2.RS.C00spec β ∧ G06R2.RS.C00dom β ∧ G06R2.RS.C00enc β :=
  ⟨c00spec β, c00dom β, c00enc β⟩

end Zook.Char2.Capstone.C00
