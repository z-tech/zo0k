import Zook.Char2.Capstone.Work.C00
import Upstreaming.NovelBasisPad
import Upstreaming.NovelBasisRank

/-!
# C08 — rank and privacy of padded encodings (against G06 rev 3)

Frozen targets (read-only, `Zook.Char2/Capstone/TargetsRev2.lean`):
* `G06R2.C08.Target b := rawOfPAD b ∧ rawOfPADAux b` — for ANY code family `b`: PAD (per-column
  pad surjectivity at `≤ padLen` distinct rows) implies that the raw tuple of answers at ANY query
  tuple (repeats allowed) with at most `κ` distinct rows has a source-independent JOINT law (all
  `m` columns at once), and the same for the pad-first `W2`;
* `G06R2.RS.C08 β e` — `[CharP F 2]`, O1 normalizers ⇒ PAD at every RS level (aligned high block
  `[B, B+κ)` on the AFFINE domain, INV-7) and at the pad-first `W2`.

Delivered (namespace `Zook.Char2.Capstone.C08`):
* `exists_shift` — generic: PAD-type surjectivity at the DISTINCT rows of a tuple realizes any
  source on the whole tuple (repeats included) by one pad shift;
* `rawOfPAD`, `rawOfPADAux`, `target` — the generic part, by translation invariance of the
  uniform law (`M00.prob_bijective` with `pads ↦ pads + δ`);
* `rs_level_pad`, `rs_aux_pad`, `rs_target` — the RS instance: `basis_{2^k+j} = basis_{2^k} ·
  basis_j` (`Upstreaming.NovelBasisPad.pad_eval_factor`), the common factor is nonzero on the
  affine domain (`basis_eval_affine_ne_zero`), and the novel-basis prefix evaluation at
  `r ≤ κ` distinct points is surjective (`prefix_evaluation_surjective`); domain injectivity
  is C00 `levelDom_injective` / `auxDom_injective`.
-/

open IOPContract
open Zook.Char2.Bsm2
open scoped BigOperators
open LinearCodes.NovelBasis Polynomial

namespace Zook.Char2.Capstone.C08

/-! ## 1. Generic part (any code family) -/

section Generic
variable {F : Type} [Field F]

/-- Surjectivity of the pad map at every set of `≤ P` DISTINCT rows realizes any source on an
arbitrary (repeating) tuple whose image has `≤ P` elements, by a single pad vector. -/
theorem exists_shift {X : Type} [DecidableEq X] {P : ℕ} (g : X → Fin P → F)
    (hsurj : ∀ (r : ℕ) (rows : Fin r → X), Function.Injective rows → r ≤ P →
      Function.Surjective (fun pads : Fin P → F => fun i => ∑ j, pads j * g (rows i) j))
    {t : ℕ} (Q : Fin t → X) (hQ : (Finset.univ.image Q).card ≤ P) (v : X → F) :
    ∃ δ : Fin P → F, ∀ i, ∑ j, δ j * g (Q i) j = v (Q i) := by
  set D := Finset.univ.image Q with hD
  let rows : Fin D.card → X := fun k => (D.equivFin.symm k).val
  have hinj : Function.Injective rows :=
    Subtype.val_injective.comp D.equivFin.symm.injective
  obtain ⟨δ, hδ⟩ := hsurj D.card rows hinj hQ (fun k => v (rows k))
  refine ⟨δ, fun i => ?_⟩
  have hmem : Q i ∈ D := Finset.mem_image_of_mem Q (Finset.mem_univ i)
  have hrow : rows (D.equivFin ⟨Q i, hmem⟩) = Q i := by simp [rows]
  have := congrFun hδ (D.equivFin ⟨Q i, hmem⟩)
  simp only at this
  rw [hrow] at this
  exact this

variable [Fintype F]

/-- **C08.g1** PAD at a level ⇒ source-independent joint law of the raw tuple (all columns,
repeats allowed). -/
theorem rawOfPAD (b : CodeFam F) : G06R2.C08.rawOfPAD b := by
  intro l hPAD t Q hQ src ev
  have hsurj : ∀ (r : ℕ) (rows : Fin r → Fin l.n), Function.Injective rows → r ≤ l.κ →
      Function.Surjective (fun pads : Fin l.κ → F =>
        fun i => ∑ j, pads j * (levelCode b l).genAt (rows i) (l.body + j)) :=
    fun r rows hinj hr => hPAD r rows hinj hr
  have hex := fun c : Fin l.m =>
    exists_shift (fun x (j : Fin l.κ) => (levelCode b l).genAt x (l.body + j)) hsurj Q hQ
      (fun x => src x c)
  choose δ hδ using hex
  have key : ∀ pads : Fin l.m → Fin l.κ → F,
      G06R2.C08.padRows b l Q (pads + δ) =
        fun i c => G06R2.C08.padRows b l Q pads i c + src (Q i) c := by
    intro pads
    funext i c
    simp only [G06R2.C08.padRows, Pi.add_apply, add_mul, Finset.sum_add_distrib, hδ c i]
  calc prob (fun pads : Fin l.m → Fin l.κ → F =>
          ev (fun i c => G06R2.C08.padRows b l Q pads i c + src (Q i) c))
      = prob (fun pads : Fin l.m → Fin l.κ → F =>
          (fun p => ev (G06R2.C08.padRows b l Q p)) (pads + δ)) := by
        congr 1; funext pads; exact congrArg ev (key pads).symm
    _ = prob (fun pads : Fin l.m → Fin l.κ → F => ev (G06R2.C08.padRows b l Q pads)) :=
        M00.prob_bijective (fun p => p + δ) (Equiv.addRight δ).bijective
          (fun p => ev (G06R2.C08.padRows b l Q p))

/-- **C08.g2** the same for the pad-first `W2` (one column, pads at `[0, κ2)`). -/
theorem rawOfPADAux (b : CodeFam F) : G06R2.C08.rawOfPADAux b := by
  intro sh hPAD t S2 hS src ev
  have hsurj : ∀ (r : ℕ) (rows : Fin r → Fin sh.aux.n2), Function.Injective rows →
      r ≤ sh.aux.κ2 →
      Function.Surjective (fun pads : Fin sh.aux.κ2 → F =>
        fun i => ∑ j, pads j * (auxCode b sh).genAt (rows i) j) := by
    intro r rows hinj hr
    have h : Function.Surjective (fun pads : Fin sh.aux.κ2 → F =>
        fun i => ∑ j : Fin sh.aux.κ2, pads j * (auxCode b sh).genAt (rows i) (0 + j)) :=
      hPAD r rows hinj hr
    simpa only [zero_add] using h
  obtain ⟨δ, hδ⟩ :=
    exists_shift (fun x (j : Fin sh.aux.κ2) => (auxCode b sh).genAt x j) hsurj S2 hS src
  have key : ∀ pads : Fin sh.aux.κ2 → F,
      (fun i => ∑ j, (pads + δ) j * (auxCode b sh).genAt (S2 i) j) =
        fun i => (∑ j, pads j * (auxCode b sh).genAt (S2 i) j) + src (S2 i) := by
    intro pads
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hδ i]
  calc prob (fun pads : Fin sh.aux.κ2 → F =>
          ev (fun i => (∑ j, pads j * (auxCode b sh).genAt (S2 i) j) + src (S2 i)))
      = prob (fun pads : Fin sh.aux.κ2 → F =>
          (fun p : Fin sh.aux.κ2 → F => ev (fun i => ∑ j, p j * (auxCode b sh).genAt (S2 i) j))
            (pads + δ)) := by
        congr 1; funext pads; exact congrArg ev (key pads).symm
    _ = prob (fun pads : Fin sh.aux.κ2 → F =>
          ev (fun i => ∑ j, pads j * (auxCode b sh).genAt (S2 i) j)) :=
        M00.prob_bijective (fun p => p + δ) (Equiv.addRight δ).bijective
          (fun p : Fin sh.aux.κ2 → F => ev (fun i => ∑ j, p j * (auxCode b sh).genAt (S2 i) j))

/-- **C08 generic target** for every code family. -/
theorem target (b : CodeFam F) : G06R2.C08.Target b := ⟨rawOfPAD b, rawOfPADAux b⟩

end Generic

/-! ## 2. RS instance: PAD at every RS level (aligned high block, affine domain) and at `W2` -/

section RS
variable {F : Type} [Field F]

/-- the RS level-domain point is the FFT affine point `β_d + span β s` -/
theorem levelDom_affine (β : ℕ → F) (l : LevelShape) (hn : (l.n : ℕ) = 2 ^ Nat.log 2 l.n)
    (x : Fin l.n) :
    ∃ s : FFT.Bits (Nat.log 2 l.n), C00.levelDom β l x = β (Nat.log 2 l.n) + FFT.span β s :=
  ⟨_, C00.c00dom β (Nat.log 2 l.n) ⟨x.val, hn ▸ x.isLt⟩⟩

variable [CharP F 2]

/-- **RS PAD at a level**: the aligned high pad block `[B, B+κ)` (`B = 2^k ≥ κ`) has full row
rank at any `r ≤ κ` distinct points of the affine domain. -/
theorem rs_level_pad (β : ℕ → F) (e : ℕ) (hN : G06R2.Normalizers β e) (l : LevelShape)
    (hl : RSLevel e l) : (levelCode (rsFam β) l).PAD := by
  intro r rows hinj hr v
  have hr' : r ≤ l.κ := hr
  obtain ⟨hn, _, hde, _, hK, ⟨k, hk, hbody⟩, _, hκ⟩ := id hl
  set d := Nat.log 2 l.n with hd
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
  have hnorm : ∀ j ≤ d, (Wpoly β j).eval (β j) ≠ 0 := fun j hj => hN j (by omega)
  let pt : Fin r → F := fun i => C00.levelDom β l (rows i)
  have hpt : Function.Injective pt :=
    (C00.levelDom_injective β hN hl).comp hinj
  have hfac : ∀ i, (basis β d (2 ^ k * 1)).eval (pt i) ≠ 0 := by
    intro i
    obtain ⟨s, hs⟩ := levelDom_affine β l hn (rows i)
    simp only [pt]
    rw [hs]
    exact Pad.basis_eval_affine_ne_zero β d d d _ le_rfl (by omega) hnorm s
  have hκd : l.κ ≤ 2 ^ d :=
    hκ.trans (hbody ▸ Nat.pow_le_pow_right (by norm_num) hkd)
  obtain ⟨c, hc⟩ := prefix_evaluation_surjective β d l.κ r hr' hκd
    (fun j hj => hN j (by omega)) pt hpt
    (fun i => v i / (basis β d (2 ^ k * 1)).eval (pt i))
  refine ⟨c, funext fun i => ?_⟩
  have hgen : ∀ j : Fin l.κ, (levelCode (rsFam β) l).genAt (rows i) (l.body + j) =
      (basis β d (2 ^ k * 1 + j.val)).eval (pt i) := by
    intro j
    have hlt : l.body + j.val < l.K := by
      have := j.isLt; simp only [LevelShape.K]; omega
    simp only [LevelCode.genAt, levelCode, hlt, dite_true, rsFam, pt, C00.levelDom, ← hd,
      mul_one, hbody]
  have hsum : (∑ j : Fin l.κ, c j * (levelCode (rsFam β) l).genAt (rows i) (l.body + j)) =
      ∑ j : Fin l.κ, c j * (basis β d (2 ^ k * 1 + j.val)).eval (pt i) :=
    Finset.sum_congr rfl fun j _ => by rw [hgen j]
  have hci := congrFun hc i
  simp only [encode] at hci
  show (∑ j : Fin l.κ, c j * (levelCode (rsFam β) l).genAt (rows i) (l.body + j)) = v i
  rw [hsum, Pad.pad_eval_factor β d k 1 l.κ (hbody ▸ hκ) c (pt i), hci,
    mul_div_cancel₀ _ (hfac i)]

/-- **RS PAD at `W2`**: the pad-first prefix block `[0, κ2)` has full row rank at any
`r ≤ κ2` distinct points of the affine domain (prefix Vandermonde in the novel basis). -/
theorem rs_aux_pad (β : ℕ → F) (e : ℕ) (hN : G06R2.Normalizers β e) (sh : Shape)
    (ha : RSAux e sh) : (auxCode (rsFam β) sh).PAD := by
  intro r rows hinj hr v
  have hr' : r ≤ sh.aux.κ2 := hr
  obtain ⟨hn, _, hde, _, hK⟩ := id ha
  set d := Nat.log 2 sh.aux.n2 with hd
  let pt : Fin r → F := fun i => C00.auxDom β sh (rows i)
  have hpt : Function.Injective pt :=
    (C00.auxDom_injective β hN ha).comp hinj
  have hκd : sh.aux.κ2 ≤ 2 ^ d := by
    have h1 : sh.aux.κ2 ≤ sh.K2 := by simp only [Shape.K2]; omega
    have h2 : sh.K2 ≤ (sh.aux.n2 : ℕ) := by omega
    rw [← hn]; exact h1.trans h2
  obtain ⟨c, hc⟩ := prefix_evaluation_surjective β d sh.aux.κ2 r hr' hκd
    (fun j hj => hN j (by omega)) pt hpt v
  refine ⟨c, funext fun i => ?_⟩
  have hgen : ∀ j : Fin sh.aux.κ2, (auxCode (rsFam β) sh).genAt (rows i) (0 + j) =
      (basis β d j.val).eval (pt i) := by
    intro j
    have hlt : 0 + j.val < sh.K2 := by
      have := j.isLt; simp only [Shape.K2]; omega
    have hlt' : j.val < sh.K2 := by omega
    simp only [LevelCode.genAt, auxCode, zero_add, hlt', dite_true, rsFam, pt, C00.auxDom, ← hd]
  have hci := congrFun hc i
  simp only [encode] at hci
  show (∑ j : Fin sh.aux.κ2, c j * (auxCode (rsFam β) sh).genAt (rows i) (0 + j)) = v i
  rw [← hci]
  exact Finset.sum_congr rfl fun j _ => by rw [hgen j]

/-- **RS.C08** the frozen RS target, for every `β` and `e`. -/
theorem rs_target (β : ℕ → F) (e : ℕ) : G06R2.RS.C08 β e := fun hN =>
  ⟨fun l hl => rs_level_pad β e hN l hl, fun sh ha => rs_aux_pad β e hN sh ha⟩

/-- For EVERY RS bundle the privacy premises `PADHyps` hold outright (O1 discharged by
F04 `rs_normalizers`; RS clauses are `RSParams` fields). Consumer: M05 / H04. -/
theorem rsParams_padHyps [Fintype F] [DecidableEq F] {p q : ℕ} (P : RSParams F p q) :
    G06R2.PADHyps (rsFam P.field.β) P.shape :=
  ⟨fun l hl => rs_level_pad P.field.β P.field.e (F04.rs_normalizers P) l (P.rsLevels l hl),
    rs_aux_pad P.field.β P.field.e (F04.rs_normalizers P) P.shape P.rsAux⟩

end RS

end Zook.Char2.Capstone.C08
