import Zook.Char2.Capstone.Work.C01

/-!
# C02 — distance and unique-decoding facts (generic code record + RS instance)

Frozen targets (read-only, `Zook.Char2/Capstone/TargetsRev2.lean`, namespace `G06R2`):

* generic `C02.Target := closeBridge ∧ unique ∧ decSpecOfU ∧ injOfU`
  (`@G06R2.C02.Target : {F} → [Field F] → [DecidableEq F] → Prop`);
* RS `RS.C02 β e := Normalizers β e → (∀ l, RSLevel e l → (levelCode (rsFam β) l).U) ∧
  (∀ sh, RSAux e sh → (auxCode (rsFam β) sh).U)`
  (`@G06R2.RS.C02 : {F} → [Field F] → [DecidableEq F] → [CharP F 2] → (ℕ → F) → ℕ → Prop`).

Regime. `U` is the UNIQUE-decoding regime `2·rad < dist` of every interleaving; nothing here
asserts uniqueness beyond it (no Johnson-range statement). No query-test soundness is inferred.

Contents
* §1 Bridges to ArkLib's Hamming notions: `disagreeRows` IS `hammingDist` over the row alphabet
  `Fin m → F`; the frozen `Close` is `Δ₀(encI v, y) ≤ rad`; triangle inequality.
* §2 `U` ⇔ the row code's pairwise distance exceeds `2·rad` (one differing column suffices):
  `u_iff_row`; with ArkLib's code distance: `u_of_inj_dist`, `dist_of_u`.
* §3 The generic target `c02` (`closeBridge` is definitional; uniqueness by the row triangle
  inequality; `decSpec` returns the close message; `injOfU` is the width-1 case).
* §4 RS: the encoder image is ArkLib's `ReedSolomon.code` (C01 `range_levelCode/range_auxCode`),
  whose distance is `n − K + 1` (`ReedSolomon.dist_eq_of_le`); with `2·rad + K ≤ n` this gives U at
  every RS level and at `W2`. `rs_c02` is the frozen target.
-/

open Zook.Char2.Bsm2
open scoped BigOperators

namespace Zook.Char2.Capstone.C02

/-! ## 1. Row-counted closeness = Hamming distance over the row alphabet -/

section Hamming
variable {F : Type} [DecidableEq F]

/-- `disagreeRows` is ArkLib/Mathlib `hammingDist` with the rows `Fin m → F` as symbols -/
theorem disagreeRows_eq_hammingDist {n m : ℕ} (y y' : Fin n → Fin m → F) :
    disagreeRows y y' = hammingDist y y' := by
  unfold disagreeRows hammingDist
  congr 1
  ext x
  simp [funext_iff, not_forall]

theorem disagreeRows_comm {n m : ℕ} (y y' : Fin n → Fin m → F) :
    disagreeRows y y' = disagreeRows y' y := by
  rw [disagreeRows_eq_hammingDist, disagreeRows_eq_hammingDist, hammingDist_comm]

theorem disagreeRows_triangle {n m : ℕ} (y y' y'' : Fin n → Fin m → F) :
    disagreeRows y y'' ≤ disagreeRows y y' + disagreeRows y' y'' := by
  simp only [disagreeRows_eq_hammingDist]
  exact hammingDist_triangle _ _ _

/-- one column's disagreement is at most the row disagreement -/
theorem hammingDist_col_le {n m : ℕ} (y y' : Fin n → Fin m → F) (c : Fin m) :
    hammingDist (fun x => y x c) (fun x => y' x c) ≤ disagreeRows y y' := by
  unfold disagreeRows hammingDist
  exact Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨c, hx⟩

end Hamming

namespace LevelCodeFacts
variable {F : Type} [Field F] [DecidableEq F] (L : LevelCode F)

/-- the frozen record `Close` as ArkLib's Hamming distance (row alphabet) -/
theorem close_iff_hammingDist (w : ℕ) (v : Fin w → Fin L.K → F) (y : Fin L.n → Fin w → F) :
    L.Close w v y ↔ hammingDist (L.encI w v) y ≤ L.rad := by
  unfold LevelCode.Close
  rw [disagreeRows_eq_hammingDist]

/-- `JointlyClose` as Hamming distance of the stacked pair (row alphabet `Fin w → F × F`) -/
theorem jointlyClose_iff_hammingDist (w : ℕ) (u0 u1 : Fin L.n → Fin w → F) :
    L.JointlyClose w u0 u1 ↔ ∃ v0 v1 : Fin w → Fin L.K → F,
      hammingDist (fun x c => (L.encI w v0 x c, L.encI w v1 x c)) (fun x c => (u0 x c, u1 x c))
        ≤ L.rad := by
  unfold LevelCode.JointlyClose hammingDist
  refine exists_congr fun v0 => exists_congr fun v1 => ?_
  have : (Finset.univ.filter fun x => ∃ c, L.encI w v0 x c ≠ u0 x c ∨ L.encI w v1 x c ≠ u1 x c) =
      Finset.univ.filter fun x => (fun c => (L.encI w v0 x c, L.encI w v1 x c)) ≠
        (fun c => (u0 x c, u1 x c)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, funext_iff, not_forall,
      Prod.ext_iff, not_and_or]
  rw [this]

omit [DecidableEq F] in
/-- the interleaved encoder at column `c` is the row encoder -/
theorem encI_col (w : ℕ) (v : Fin w → Fin L.K → F) (c : Fin w) :
    (fun x => L.encI w v x c) = L.enc (v c) := rfl

/-! ## 2. U ⇔ distance of the row code exceeds `2·rad` -/

/-- **U ⇔ row-code distance** (one differing column suffices): every interleaving uniquely
decodes iff any two distinct messages have codewords at Hamming distance `> 2·rad`. -/
theorem u_iff_row :
    L.U ↔ ∀ a b : Fin L.K → F, a ≠ b → 2 * L.rad < hammingDist (L.enc a) (L.enc b) := by
  constructor
  · intro hU a b hab
    have h := hU 1 (fun _ => a) (fun _ => b) (fun h => hab (congrFun h 0))
    have hcol := hammingDist_col_le (L.encI 1 fun _ => a) (L.encI 1 fun _ => b) 0
    have heq : disagreeRows (L.encI 1 fun _ => a) (L.encI 1 fun _ => b) =
        hammingDist (L.enc a) (L.enc b) := by
      rw [disagreeRows_eq_hammingDist]
      unfold hammingDist
      congr 1
      ext x
      simp [LevelCode.encI, funext_iff]
    omega
  · intro h w v v' hne
    obtain ⟨c, hc⟩ := Function.ne_iff.mp hne
    exact lt_of_lt_of_le (h _ _ hc) (hammingDist_col_le (L.encI w v) (L.encI w v') c)

/-- **U from ArkLib's code distance**: INJ and `2·rad < ‖range enc‖₀` give U -/
theorem u_of_inj_dist (hinj : L.Inj) (hd : 2 * L.rad < ‖(Set.range L.enc)‖₀) : L.U := by
  rw [u_iff_row]
  intro a b hab
  exact lt_of_lt_of_le hd
    (Code.pairDist_ge_code_mindist_of_ne ⟨a, rfl⟩ ⟨b, rfl⟩ fun h => hab (hinj h))

/-- conversely, U gives `2·rad < ‖range enc‖₀` whenever the code has two distinct messages -/
theorem dist_of_u (hU : L.U) (hK : 0 < L.K) : 2 * L.rad < ‖(Set.range L.enc)‖₀ := by
  rw [u_iff_row] at hU
  unfold Code.dist
  have hne : {d | ∃ u ∈ Set.range L.enc, ∃ v ∈ Set.range L.enc, u ≠ v ∧ hammingDist u v ≤ d}.Nonempty := by
    refine ⟨L.n, L.enc 0, ⟨0, rfl⟩, L.enc (fun _ => 1), ⟨_, rfl⟩, ?_, hammingDist_le_card_fintype.trans
      (by simp)⟩
    intro h
    have := hU 0 (fun _ => 1) (fun h' => by simpa using congrFun h' ⟨0, hK⟩)
    rw [h, hammingDist_self] at this
    omega
  obtain ⟨u, ⟨a, rfl⟩, v, ⟨b, rfl⟩, huv, hle⟩ := Nat.sInf_mem hne
  exact lt_of_lt_of_le (hU a b fun h => huv (h ▸ rfl)) hle

end LevelCodeFacts

/-! ## 3. The generic target -/

section Generic
variable {F : Type} [Field F] [DecidableEq F]

/-- C02.g1 -/
theorem closeBridge : G06R2.C02.closeBridge (F := F) := fun _ _ _ _ _ => Iff.rfl

/-- C02.g2 U ⇒ uniqueness of the close message (row triangle inequality) -/
theorem unique : G06R2.C02.unique (F := F) := by
  intro L hU w v v' y hv hv'
  by_contra hne
  have h := hU w v v' hne
  have ht := disagreeRows_triangle (L.encI w v) y (L.encI w v')
  rw [disagreeRows_comm y] at ht
  unfold LevelCode.Close at hv hv'
  omega

/-- C02.g3 U ⇒ `decSpec` returns the close message; `none` means far -/
theorem decSpecOfU : G06R2.C02.decSpecOfU (F := F) := by
  intro cf n K rad hU m y
  have huniq : ∀ v v', Close cf n K m rad v y → Close cf n K m rad v' y → v = v' :=
    fun v v' hv hv' => unique (G06R2.codeAt cf n K rad) hU m v v' y hv hv'
  have hsome : ∀ v, Close cf n K m rad v y → decSpec cf n K m rad y = some v := by
    intro v hv
    have hex : ∃! v, Close cf n K m rad v y := ⟨v, hv, fun v' hv' => huniq v' v hv' hv⟩
    unfold decSpec
    simp only [hex, ↓reduceDIte]
    exact congrArg some (huniq _ _ hex.exists.choose_spec hv)
  refine ⟨hsome, fun hnone v hv => ?_⟩
  rw [hsome v hv] at hnone
  exact Option.some_ne_none _ hnone

/-- C02.g4 U ⇒ INJ (width-1 case) -/
theorem injOfU : G06R2.C02.injOfU (F := F) := by
  intro L hU a b hab
  by_contra hne
  have h := (LevelCodeFacts.u_iff_row L).mp hU a b hne
  rw [hab, hammingDist_self] at h
  omega

/-- **C02.Target (frozen, generic)** over every field with decidable equality -/
theorem c02 : G06R2.C02.Target (F := F) :=
  ⟨closeBridge, unique, decSpecOfU, injOfU⟩

end Generic

/-! ## 4. RS instance: MDS distance `n − K + 1` gives U at every level and at `W2` -/

section RS
variable {F : Type} [Field F] [DecidableEq F] [CharP F 2]

omit [CharP F 2] in
/-- U for a code whose encoder is injective with image an ArkLib RS code of degree bound `K`
on `n` points, when `2·rad + K ≤ n` (`dist = n − K + 1`, ArkLib `ReedSolomon.dist_eq_of_le`) -/
theorem u_of_rs (L : LevelCode F) (α : Fin L.n ↪ F) (hinj : L.Inj)
    (hrange : Set.range L.enc = ((ReedSolomon.code α L.K : Submodule F (Fin L.n → F)) :
      Set (Fin L.n → F)))
    (hrad : 2 * L.rad + L.K ≤ L.n) (hK : 0 < L.K) : L.U := by
  have : NeZero L.K := ⟨hK.ne'⟩
  have hd := ReedSolomon.dist_eq_of_le (α := α) (n := L.K)
    (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hd
  refine LevelCodeFacts.u_of_inj_dist L hinj ?_
  rw [hrange, hd]
  omega

/-- the MDS distance of every RS level code (as ArkLib's `‖·‖₀` of the encoder image) -/
theorem level_dist (β : ℕ → F) {e : ℕ} (hN : G06R2.Normalizers β e) {l : LevelShape}
    (hl : RSLevel e l) :
    ‖(Set.range (levelCode (rsFam β) l).enc)‖₀ = (l.n : ℕ) - l.K + 1 := by
  have hK : 0 < l.K := by have := hl.2.2.2.2.2.2.1; unfold LevelShape.K; omega
  have : NeZero l.K := ⟨hK.ne'⟩
  have h := ReedSolomon.dist_eq_of_le (α := Zook.Char2.Capstone.C00.levelDomEmb β hN hl) (n := l.K)
    (by rw [Fintype.card_fin]; have := hl.2.2.2.2.1; omega)
  rw [Fintype.card_fin] at h
  rw [← h]
  exact congrArg Code.dist (Zook.Char2.Capstone.C01.range_levelCode β hN hl)

/-- the MDS distance of the aux code `W2` -/
theorem aux_dist (β : ℕ → F) {e : ℕ} (hN : G06R2.Normalizers β e) {sh : Shape}
    (ha : RSAux e sh) :
    ‖(Set.range (auxCode (rsFam β) sh).enc)‖₀ = (sh.aux.n2 : ℕ) - sh.K2 + 1 := by
  have hK : 0 < sh.K2 := by unfold Shape.K2; omega
  have : NeZero sh.K2 := ⟨hK.ne'⟩
  have h := ReedSolomon.dist_eq_of_le (α := Zook.Char2.Capstone.C00.auxDomEmb β hN ha) (n := sh.K2)
    (by rw [Fintype.card_fin]; have := ha.2.2.2.2; omega)
  rw [Fintype.card_fin] at h
  rw [← h]
  exact congrArg Code.dist (Zook.Char2.Capstone.C01.range_auxCode β hN ha)

/-- **U at every RS level** -/
theorem level_u (β : ℕ → F) {e : ℕ} (hN : G06R2.Normalizers β e) {l : LevelShape}
    (hl : RSLevel e l) : (levelCode (rsFam β) l).U := by
  refine LevelCodeFacts.u_of_inj_dist _ (Zook.Char2.Capstone.C01.level_inj β hN hl) ?_
  rw [level_dist β hN hl]
  have := hl.2.2.2.2.1
  show 2 * l.rad < (l.n : ℕ) - l.K + 1
  omega

/-- **U at `W2`** -/
theorem aux_u (β : ℕ → F) {e : ℕ} (hN : G06R2.Normalizers β e) {sh : Shape}
    (ha : RSAux e sh) : (auxCode (rsFam β) sh).U := by
  refine LevelCodeFacts.u_of_inj_dist _ (Zook.Char2.Capstone.C01.aux_inj β hN ha) ?_
  rw [aux_dist β hN ha]
  have := ha.2.2.2.2
  show 2 * sh.aux.rad2 < (sh.aux.n2 : ℕ) - sh.K2 + 1
  omega

/-- **RS.C02 (frozen target)** over every field of characteristic two -/
theorem rs_c02 (β : ℕ → F) (e : ℕ) : G06R2.RS.C02 β e :=
  fun hN => ⟨fun _ hl => level_u β hN hl, fun _ ha => aux_u β hN ha⟩

/-- for every RS bundle (O1 discharged by F04 `rs_normalizers`): `UHyps` of the RS instance -/
theorem uHyps_rsParams {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : RSParams F p q) : G06R2.UHyps (rsFam P.field.β) P.shape :=
  ⟨fun l hl => level_u P.field.β (Zook.Char2.Capstone.F04.rs_normalizers P) (P.rsLevels l hl),
   aux_u P.field.β (Zook.Char2.Capstone.F04.rs_normalizers P) P.rsAux⟩

end RS

end Zook.Char2.Capstone.C02
