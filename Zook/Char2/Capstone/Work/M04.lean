import Zook.Char2.Capstone.Work.P00
import Zook.Char2.Capstone.Work.M03
import Zook.Char2.Capstone.Work.M01
import Zook.Char2.Capstone.Work.C04

/-!
# M04 — joint sumcheck/front/gadget/fold-response prefix simulation (L-TRI)

Task M04 ("Prove joint sumcheck/response prefix simulation"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 4, namespace `G06R2.M04`:

  `G06R2.M04.Target obs := ltri ∧ front obs ∧ gadget obs ∧ ∀ s, fold obs s`   (`[CharP F 2]`)

instantiated at the integrated slot `obs := M02.obsOf (P00.prover b cs)` (the core vector of the
honest transcript of the P00 prover; the coordinator's instantiation, `evidence/M02/CLOSURE.txt`).

Contents.

1. **`ltri_holds`** (child M04.0, generic): the L-TRI step, from `M00.prob_masked_surjective`
   (fibre-uniform translate of a surjective additive map), `C04.prob_prod_eq_sum_div` (averaging
   over the earlier coins) and a push-forward lemma `avg_comp_of_uniform` (an expectation under a
   uniformity-preserving map). Holds for EMPTY coin spaces too (no `Nonempty` premise).
2. **The honest transcript cells** (`cellAt_honest`): every cell of a genuine round of the honest
   transcript is P00's `proverKind` cell of that round's kind, at the challenge view of the prefix
   `ρ_{<r}` (the same view for every coin vector).
3. **`front_holds`** (M04.1, A2): `T_sc − frontObsVec(m) = ε·Δ_P(w,ρ)` is coin-free.
   **`gadget_holds`** (M04.2): `(T,U) − (ρ1,ρ2) = λ(a,b)` is coin-free.
   **`fold_holds`** (M04.3): the fold messages of stage `s` minus `SM3(M_s)` depend only on the
   front masks and the pads `p_{≤ s}` (`colsAt_congr`: the stage columns are a function of those),
   hence only on blocks before `M_s`. No mask `M_{s'}` and no later coin enters.
4. **`target`** : `G06R2.M04.Target (M02.obsOf (P00.prover b cs))` for every characteristic-two
   finite field, code family, constraint system and shape.
5. **The joint law of the whole prefix** (acceptance; NOT marginals, NOT per stage):
   `prefix_law_of` — for EVERY obs slot satisfying `front ∧ gadget ∧ ∀ s, fold` (the
   block-triangular structure with bijective, challenge-free diagonal blocks `frontObsVec` and
   `stageObserve`), the joint law of `(T_sc, (T,U), (c0,c2)_{s,j} for all s, j)` under uniform
   coins is EXACTLY uniform, for every `x`, every `w` (satisfying or not), every `ρ` (zeros and
   repeats included). Proof: the coin map `c ↦ (prefix, unobserved coins)` is injective
   (strong induction over the stage index: once `M_{<s}` agree, `fold` pins `SM3(M_s)`) between
   types of equal cardinality, hence a bijection — every fibre of the prefix map has the same size.
   `prefix_law_honest` instantiates it at the honest prover; `prefix_law_canon` is the simulator's
   (canonical uniform `Y`) prefix law; **`prefix_joint_law`** equates the joint law of
   (challenges, honest-transcript prefix cells) under `Coins × Chals` with that of
   (challenges, simulated-transcript prefix cells `coreOf ρ (Ψ_ρ(canon ρ y))`) under
   `Chals × SimCoins` (the M03 simulator's coin space), for every event.

No `sorry`, no `axiom`, no `native_decide`. No frozen file is edited.
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.M04

/-! ## 1. L-TRI (child M04.0, generic) -/

section LTri

/-- push-forward of an average along a uniformity-preserving map: if `y` carries the uniform law
of `C` to the uniform law of `B` (as `prob` of every event), then averaging `g ∘ y` over `C` is
averaging `g` over `B` (any `g : B → ℚ`; `C` may be empty). -/
theorem avg_comp_of_uniform {C B : Type} [Fintype C] [Fintype B] [DecidableEq B] (y : C → B)
    (hy : ∀ ev : B → Bool, prob (fun c => ev (y c)) = prob ev) (g : B → ℚ) :
    (∑ c, g (y c)) / Fintype.card C = (∑ b, g b) / Fintype.card B := by
  have hfib : ∀ b : B, ((Finset.univ.filter fun c => y c = b).card : ℚ) / Fintype.card C =
      1 / Fintype.card B := by
    intro b
    have h := hy (fun b' => decide (b' = b))
    rw [I00.prob_decide (fun c => y c = b), I00.prob_decide (fun b' => b' = b)] at h
    rw [h, Finset.filter_eq' Finset.univ b]
    simp
  calc (∑ c, g (y c)) / Fintype.card C
      = (∑ b, ∑ c ∈ Finset.univ.filter (fun c => y c = b), g b) / Fintype.card C := by
        rw [Finset.sum_fiberwise' Finset.univ y g]
    _ = ∑ b, ((Finset.univ.filter fun c => y c = b).card : ℚ) / Fintype.card C * g b := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ = ∑ b, 1 / (Fintype.card B : ℚ) * g b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hfib b]
    _ = (∑ b, g b) / Fintype.card B := by
        rw [← Finset.mul_sum]
        ring

/-- **M04.0 (frozen `G06R2.M04.ltri`)**: a uniformity-preserving `y1` on the earlier coins plus a
surjective additive block with an ARBITRARY shift of the earlier coins is uniformity-preserving. -/
theorem ltri_holds : G06R2.M04.ltri := by
  intro C1 B1 C2 B2 _ _ _ _ _ _ y1 hy1 A hA s ev
  classical
  have h1 : prob (fun c : C1 × C2 => ev (y1 c.1, A c.2 + s c.1)) =
      (∑ c1 : C1, prob (fun c2 : C2 => ev (y1 c1, A c2 + s c1))) / Fintype.card C1 :=
    C04.prob_prod_eq_sum_div (fun c1 c2 => ev (y1 c1, A c2 + s c1))
  have h2 : ∀ c1 : C1, prob (fun c2 : C2 => ev (y1 c1, A c2 + s c1)) =
      prob (fun b2 : B2 => ev (y1 c1, b2)) := fun c1 =>
    M00.prob_masked_surjective A hA (s c1) (fun b2 => ev (y1 c1, b2))
  have h3 : prob ev = (∑ b1 : B1, prob (fun b2 : B2 => ev (b1, b2))) / Fintype.card B1 :=
    C04.prob_prod_eq_sum_div (fun b1 b2 => ev (b1, b2))
  rw [h1, Finset.sum_congr rfl (fun c1 _ => h2 c1), h3]
  exact avg_comp_of_uniform y1 hy1 (fun b1 => prob (fun b2 : B2 => ev (b1, b2)))

end LTri

/-! ## 2. Cells of the honest transcript -/

section Honest
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
  (x : Fin p → F) (w : Fin q → F) (ρ : Chals F p q sh)

/-- a cell of a genuine round `r` (`1 ≤ r ≤ k`) of the honest transcript is P00's cell of that
round's kind, at the challenge view of the prefix `ρ_{<r}` — a view that no coin enters -/
theorem cellAt_honest (c : Coins F p q sh) (r i : ℕ) (hr0 : 0 < r) (hr : r ≤ roundsOf p q sh)
    (hi : i < len p q sh r) :
    M02.cellAt (M02.honestOf (P00.prover b cs) x w c ρ) r i =
      P00.proverKind b cs x w c (P00.chv (ρ.take (r - 1) (by omega)))
        (roundKind (ell p q) sh r) i := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [M02.cellAt_succ _ (by omega)]
  unfold M02.cellD
  split
  · rfl
  · rename_i h; exact absurd hi h

end Honest

/-! ## 3. Front block (M04.1, A2) -/

section Front
variable {F : Type} [Field F]

/-- coefficient `e` of a front message `(c0, c2, c3)` (`e = 0, 1, ≥ 2`), as `proverKind` reads it -/
def fcomp (e : ℕ) (t : F × F × F) : F := if e = 0 then t.1 else if e = 1 then t.2.1 else t.2.2

/-- the cells `1 + 3j + e` of `frontObsVec` are the coefficients of `frontObserve` -/
theorem frontObsVec_cell (ℓ : ℕ) (M : Fin (3 * ℓ + 1) → F) (j : Fin ℓ) (e : ℕ) (he : e < 3) :
    G06R2.M04.frontObsVec ℓ M ⟨1 + 3 * j.val + e, by have := j.isLt; omega⟩ =
      fcomp e (frontObserve ℓ M j) := by
  have h0 : ¬ (1 + 3 * j.val + e = 0) := by omega
  have hd : (1 + 3 * j.val + e - 1) / 3 = j.val := by omega
  have hm : (1 + 3 * j.val + e - 1) % 3 = e := by omega
  have hlt : (1 + 3 * j.val + e - 1) / 3 < ℓ := by rw [hd]; exact j.isLt
  have hj : (⟨(1 + 3 * j.val + e - 1) / 3, hlt⟩ : Fin ℓ) = j := Fin.ext hd
  unfold G06R2.M04.frontObsVec
  simp only [h0, ↓reduceIte, hlt, ↓reduceDIte]
  rw [hj, hm]
  rfl

/-- `frontObsVec` is injective (for `ℓ ≥ 1` this is M01's `frontObs_injective`; `ℓ = 0` is direct) -/
theorem frontObsVec_injective (ℓ : ℕ) : Function.Injective (G06R2.M04.frontObsVec (F := F) ℓ) := by
  intro M M' h
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
  · subst hℓ
    funext i
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
    have h0 := congrFun h ⟨0, by omega⟩
    simp [G06R2.M04.frontObsVec, frontObsMu, coin] at h0
    rw [hi]; exact h0
  · apply M01.frontObs_injective ℓ hℓ
    have hmu : frontObsMu ℓ M = frontObsMu ℓ M' := by
      have h0 := congrFun h ⟨0, by omega⟩
      simpa [G06R2.M04.frontObsVec] using h0
    have hob : frontObserve ℓ M = frontObserve ℓ M' := by
      funext j
      have e0 := congrFun h ⟨1 + 3 * j.val + 0, by have := j.isLt; omega⟩
      have e1 := congrFun h ⟨1 + 3 * j.val + 1, by have := j.isLt; omega⟩
      have e2 := congrFun h ⟨1 + 3 * j.val + 2, by have := j.isLt; omega⟩
      rw [frontObsVec_cell ℓ M j 0 (by norm_num), frontObsVec_cell ℓ M' j 0 (by norm_num)] at e0
      rw [frontObsVec_cell ℓ M j 1 (by norm_num), frontObsVec_cell ℓ M' j 1 (by norm_num)] at e1
      rw [frontObsVec_cell ℓ M j 2 (by norm_num), frontObsVec_cell ℓ M' j 2 (by norm_num)] at e2
      simp only [fcomp, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero] at e0 e1 e2
      exact Prod.ext e0 (Prod.ext e1 e2)
    simp only [M01.frontObs, hmu, hob]

end Front

section HonestBlocks
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)

/-- `T_sc` cell `i` of the honest transcript minus the front-mask observation is coin-free -/
theorem tsc_sub_eq (x : Fin p → F) (w : Fin q → F) (ρ : Chals F p q sh) (c c' : Coins F p q sh)
    (i : Fin (3 * ell p q + 1)) :
    M02.tscOf (M02.honestOf (P00.prover b cs) x w c ρ) i.val -
        G06R2.M04.frontObsVec (ell p q) c.1 i =
      M02.tscOf (M02.honestOf (P00.prover b cs) x w c' ρ) i.val -
        G06R2.M04.frontObsVec (ell p q) c'.1 i := by
  have hk := M02.roundsOf_eq p q sh
  unfold M02.tscOf G06R2.M04.frontObsVec
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]
    rw [cellAt_honest b cs x w ρ c 2 0 (by omega) (by omega) (by rw [I03.len_maskSum]; omega),
      cellAt_honest b cs x w ρ c' 2 0 (by omega) (by omega) (by rw [I03.len_maskSum]; omega),
      I02.roundKind_two]
    simp only [P00.proverKind, sub_self]
  · have hj1 : 1 ≤ (i.val - 1) / 3 + 1 := by omega
    have hj2 : (i.val - 1) / 3 + 1 ≤ ell p q := by have := i.isLt; omega
    have hjl : (i.val - 1) / 3 < ell p q := by omega
    have hr : (i.val - 1) / 3 + 3 = 2 + ((i.val - 1) / 3 + 1) := by omega
    have hlen : (i.val - 1) % 3 < len p q sh (2 + ((i.val - 1) / 3 + 1)) := by
      rw [I03.len_front _ _ _ hj1 hj2]; omega
    simp only [h0, ↓reduceIte, hjl, ↓reduceDIte]
    rw [hr, cellAt_honest b cs x w ρ c _ _ (by omega) (by omega) hlen,
      cellAt_honest b cs x w ρ c' _ _ (by omega) (by omega) hlen, I02.roundKind_front _ _ hj1 hj2]
    simp only [P00.proverKind, P00.frontMsgAt, P00.frontMsgOf, P00.frontObsAt, Nat.add_sub_cancel,
      hjl, ↓reduceDIte]
    have he : (i.val - 1) % 3 = 0 ∨ (i.val - 1) % 3 = 1 ∨ (i.val - 1) % 3 = 2 := by omega
    rcases he with he | he | he <;> simp [he]

/-- **M04.1 (frozen `G06R2.M04.front`, A2)** for the honest core vector -/
theorem front_holds : G06R2.M04.front (sh := sh) (M02.obsOf (P00.prover b cs)) := by
  intro x w ρ c c'
  funext i
  exact tsc_sub_eq b cs x w ρ c c' i

/-- **M04.2 (frozen `G06R2.M04.gadget`)**: `(T,U) − (ρ1,ρ2) = λ·(a,b)`, coin-free -/
theorem gadget_holds : G06R2.M04.gadget (sh := sh) (M02.obsOf (P00.prover b cs)) := by
  intro x w ρ c c'
  have hk := M02.roundsOf_eq p q sh
  have hl := I03.len_gadget p q sh
  simp only [M02.obsOf, M02.coreOf]
  rw [cellAt_honest b cs x w ρ c (ell p q + 4) 0 (by omega) (by omega) (by omega),
    cellAt_honest b cs x w ρ c (ell p q + 4) 1 (by omega) (by omega) (by omega),
    cellAt_honest b cs x w ρ c' (ell p q + 4) 0 (by omega) (by omega) (by omega),
    cellAt_honest b cs x w ρ c' (ell p q + 4) 1 (by omega) (by omega) (by omega),
    I02.roundKind_gadget]
  simp only [P00.proverKind, ↓reduceIte, one_ne_zero]
  ext <;> simp

/-- the stage-`s` coefficient columns of the honest prover are a function of the front masks and
the pads `p_{≤ s}` only (no fold mask, no later pad, no `ρ1,ρ2`, no blinder) -/
theorem colsAt_congr (w : Fin q → F) (V : R00.TView F p q sh) {c c' : Coins F p q sh}
    (h1 : c.1 = c'.1) :
    ∀ s : ℕ, (∀ s' : Fin sh.levels.length, s'.val ≤ s → c.2.2.1 s' = c'.2.2.1 s') →
      P00.colsAt w c V s = P00.colsAt w c' V s
  | 0, hp => by
      have hpads : P00.padsL0 c = P00.padsL0 c' := by
        unfold P00.padsL0
        by_cases h0 : 0 < sh.levels.length
        · simp only [h0, ↓reduceDIte]
          unfold G06R2.P00.pads0
          rw [hp ⟨0, h0⟩ (le_refl 0)]
        · simp only [h0, ↓reduceDIte]
      rw [P00.colsAt, P00.colsAt, P00.w1Cols, P00.w1Cols, h1, hpads]
  | s + 1, hp => by
      have ih := colsAt_congr w V h1 s (fun s' hs' => hp s' (by omega))
      have hpad : P00.padsN c (s + 1) = P00.padsN c' (s + 1) := by
        funext a k
        unfold P00.padsN
        by_cases h : s + 1 < sh.levels.length
        · simp only [h, ↓reduceDIte]
          rw [hp ⟨s + 1, h⟩ le_rfl]
        · simp only [h, ↓reduceDIte]
      rw [P00.colsAt, P00.colsAt, ih, hpad]

/-- one fold message of stage `s` minus its SM3 mask observation depends on the coins only
through the stage columns -/
theorem fold_sub_eq (x : Fin p → F) (w : Fin q → F) (ρ : Chals F p q sh)
    (s : Fin sh.levels.length) (c c' : Coins F p q sh)
    (hcols : ∀ V : R00.TView F p q sh, P00.colsAt w c V s.val = P00.colsAt w c' V s.val)
    (j : Fin (sh.levels.get s).μ) :
    (M02.obsOf (P00.prover b cs) x w c ρ).2.2.2.1 s j - stageObserve _ (c.2.2.2.1 s) j =
      (M02.obsOf (P00.prover b cs) x w c' ρ).2.2.2.1 s j - stageObserve _ (c'.2.2.2.1 s) j := by
  have hl : sh.levelAt s.val = sh.levels.get s := M02.levelAt_get sh s
  have hs : s.val < sh.S := s.isLt
  have hj2 : j.val + 1 ≤ (sh.levelAt s.val).μ := by rw [hl]; exact j.isLt
  have hlt := M02.foldIdx_lt (p := p) (q := q) hs (by omega) hj2
  have hpos := M02.foldIdx_pos (p := p) (q := q) (sh := sh) (s := s.val) (j := j.val + 1) (by omega)
  have hlen := I03.len_fold p q sh hs (by omega) hj2
  simp only [M02.obsOf, M02.coreOf]
  rw [cellAt_honest b cs x w ρ c _ 0 hpos hlt.le (by omega),
    cellAt_honest b cs x w ρ c _ 1 hpos hlt.le (by omega),
    cellAt_honest b cs x w ρ c' _ 0 hpos hlt.le (by omega),
    cellAt_honest b cs x w ρ c' _ 1 hpos hlt.le (by omega),
    I02.roundKind_fold _ _ hs (by omega) hj2]
  simp only [P00.proverKind, ↓reduceIte, one_ne_zero, P00.foldMsgAt, P00.foldMsgOf]
  rw [hcols]
  obtain ⟨s, hs0⟩ := s
  obtain ⟨j, hj⟩ := j
  simp only [P00.foldObs, P00.stageObsAt, hs0, ↓reduceDIte, Nat.add_sub_cancel, hj]
  ext <;> simp

/-- **M04.3 (frozen `G06R2.M04.fold`)**: stage `s`'s fold messages are `SM3(M_s)` plus a shift of
the blocks before `M_s` (in fact of the front masks and `p_{≤ s}` only) -/
theorem fold_holds (s : Fin sh.levels.length) :
    G06R2.M04.fold (M02.obsOf (P00.prover b cs)) s := by
  intro x w ρ c c' h
  obtain ⟨⟨h1, -, hpre, -⟩, hat⟩ := h
  have hp : ∀ s' : Fin sh.levels.length, s'.val ≤ s.val → c.2.2.1 s' = c'.2.2.1 s' :=
    fun s' hs' => (Nat.lt_or_eq_of_le hs').elim (hpre s') (hat s')
  funext j
  simp only [Pi.sub_apply]
  exact fold_sub_eq b cs x w ρ s c c' (fun V => colsAt_congr w V h1 s.val hp) j

end HonestBlocks

/-! ## 4. The frozen M04 target for the honest core vector -/

/-- **M04 (frozen `G06R2.M04.Target`, rev 4)** at the integrated slot
`obs := M02.obsOf (P00.prover b cs)`, every characteristic-two finite field, code family,
constraint system and shape. -/
theorem target {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
    (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M04.Target (sh := sh) (M02.obsOf (P00.prover b cs)) :=
  ⟨ltri_holds, front_holds b cs, gadget_holds b cs, fun s => fold_holds b cs s⟩

/-- **Non-vacuity control**: the frozen `front` conjunct is a genuine constraint on the obs slot —
it FAILS for the constant-zero core vector (whose `T_sc` does not carry the front-mask
observation), over every finite field and every shape. -/
theorem not_front_zeroObs {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape} :
    ¬ G06R2.M04.front (sh := sh) (fun _ _ _ _ => (0 : SimCoins F (ell p q) sh)) := by
  intro h
  obtain ⟨ρ⟩ : Nonempty (Chals F p q sh) := inferInstance
  have e := congrFun (h 0 0 ρ (Pi.single (0 : Fin (3 * ell p q + 1)) (1 : F), 0) 0) ⟨0, by omega⟩
  simp [G06R2.M04.frontObsVec, frontObsMu, coin] at e

/-! ## 5. The exact JOINT law of the sumcheck/front/gadget/fold-response prefix -/

section Joint
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- the prefix of a core vector observed by the sumcheck/front/gadget/fold-response rounds:
`T_sc`, `(T,U)` and every fold message `(c0,c2)_{s,j}` of every stage -/
abbrev PrefixObs (F : Type) (ℓ : ℕ) (sh : Shape) : Type :=
  (Fin (3 * ℓ + 1) → F) × (F × F) × ((s : Fin sh.levels.length) → Fin (sh.levels.get s).μ → F × F)

/-- the prefix projection of a core vector (`SimCoins` layout) -/
def prefixOf {ℓ : ℕ} (y : SimCoins F ℓ sh) : PrefixObs F ℓ sh := (y.1, y.2.1, y.2.2.2.1)

/-- the coins the prefix does not observe directly: pads `p_s`, `p2`, `g_a`, `g2` -/
abbrev RestCoins (F : Type) (sh : Shape) : Type :=
  ((s : Fin sh.levels.length) → Fin (sh.levels.get s).m → Fin (sh.levels.get s).κ → F) ×
    (Fin sh.aux.κ2 → F) × (Fin sh.NS → F) × (Fin sh.K2 → F)

/-- the coins on the diagonal of the prefix blocks: front masks, `(ρ1,ρ2)`, fold masks `M_s` -/
abbrev DiagCoins (F : Type) (ℓ : ℕ) (sh : Shape) : Type :=
  (Fin (3 * ℓ + 1) → F) × (F × F) × ((s : Fin sh.levels.length) → Fin (2 * (sh.levels.get s).μ) → F)

/-- the simulator coordinates outside the prefix: rows, `W2` cells, `u_a`, `u2` -/
abbrev SimRest (F : Type) (sh : Shape) : Type :=
  ((s : Fin sh.levels.length) → Fin (sh.levels.get s).t → Fin (sh.levels.get s).m → F) ×
    (Fin sh.aux.t2 → F) × (Fin sh.NS → F) × (Fin sh.K2 → F)

/-- regrouping of the frozen coin vector -/
def coinSplit : Coins F p q sh ≃ DiagCoins F (ell p q) sh × RestCoins F sh where
  toFun c := ((c.1, c.2.1, c.2.2.2.1), (c.2.2.1, c.2.2.2.2))
  invFun z := (z.1.1, z.1.2.1, z.2.1, z.1.2.2, z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- the diagonal blocks as an equivalence (identity on `m`, `(ρ1,ρ2)`; SM3 on each `M_s`) — used
only to COUNT; the actual diagonal map on `m` is `frontObsVec` (injective, `frontObsVec_injective`) -/
def diagEquiv {ℓ : ℕ} : DiagCoins F ℓ sh ≃ PrefixObs F ℓ sh :=
  Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight fun _ => M01.stageObsEquiv _))

/-- regrouping of the simulator's core-vector coins -/
def simSplit {ℓ : ℕ} : SimCoins F ℓ sh ≃ PrefixObs F ℓ sh × SimRest F sh where
  toFun y := ((y.1, y.2.1, y.2.2.2.1), (y.2.2.1, y.2.2.2.2))
  invFun z := (z.1.1, z.1.2.1, z.2.1, z.1.2.2, z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_coins_split :
    Fintype.card (Coins F p q sh) = Fintype.card (PrefixObs F (ell p q) sh × RestCoins F sh) :=
  Fintype.card_congr (coinSplit.trans (Equiv.prodCongr diagEquiv (Equiv.refl _)))

/-- the coin map to (prefix of the core vector, unobserved coins) -/
def splitMap (obs : G06R2.M02.ObsFn F p q sh) (x : Fin p → F) (w : Fin q → F)
    (ρ : Chals F p q sh) (c : Coins F p q sh) : PrefixObs F (ell p q) sh × RestCoins F sh :=
  (prefixOf (obs x w c ρ), (c.2.2.1, c.2.2.2.2))

/-- **block triangularity ⇒ injectivity of the joint coin map** (strong induction over stages:
when `M_{<s}` agree, `fold` pins `SM3(M_s)`, and SM3 is injective) -/
theorem splitMap_injective (obs : G06R2.M02.ObsFn F p q sh) (hfr : G06R2.M04.front obs)
    (hga : G06R2.M04.gadget obs) (hfo : ∀ s, G06R2.M04.fold obs s) (x : Fin p → F)
    (w : Fin q → F) (ρ : Chals F p q sh) : Function.Injective (splitMap obs x w ρ) := by
  intro c c' h
  simp only [splitMap, prefixOf, Prod.mk.injEq] at h
  obtain ⟨⟨hT, hTU, hF⟩, hP, hR⟩ := h
  have h1 : c.1 = c'.1 := by
    apply frontObsVec_injective (ell p q)
    have e := hfr x w ρ c c'
    rw [hT] at e
    exact sub_right_inj.mp e
  have h2 : c.2.1 = c'.2.1 := by
    have e := hga x w ρ c c'
    rw [hTU] at e
    exact sub_right_inj.mp e
  have h3 : ∀ n, ∀ s : Fin sh.levels.length, s.val < n → c.2.2.2.1 s = c'.2.2.2.1 s := by
    intro n
    induction n with
    | zero => intro s hs; omega
    | succ n ih =>
      intro s hs
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
      · exact ih s hlt
      · have hag : G06R2.M04.AgreeBeforeMask s.val c c' :=
          ⟨⟨h1, h2, fun s' _ => congrFun hP s', fun s' hs' => ih s' (by omega)⟩,
            fun s' _ => congrFun hP s'⟩
        have e := hfo s x w ρ c c' hag
        rw [hF] at e
        exact M01.stageObserve_injective _ (sub_right_inj.mp e)
  have h4 : c.2.2.2.1 = c'.2.2.2.1 := funext fun s => h3 (s.val + 1) s (by omega)
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext hP (Prod.ext h4 hR)))

/-- the joint coin map is a bijection onto `PrefixObs × RestCoins`: every fibre of the prefix map
has the same size, `|RestCoins|` -/
theorem splitMap_bijective (obs : G06R2.M02.ObsFn F p q sh) (hfr : G06R2.M04.front obs)
    (hga : G06R2.M04.gadget obs) (hfo : ∀ s, G06R2.M04.fold obs s) (x : Fin p → F)
    (w : Fin q → F) (ρ : Chals F p q sh) : Function.Bijective (splitMap obs x w ρ) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨splitMap_injective obs hfr hga hfo x w ρ, card_coins_split⟩

/-- **Joint prefix law from the frozen block structure**: for EVERY obs slot satisfying
`front ∧ gadget ∧ ∀ s, fold`, every statement, every witness and every challenge sequence, the
JOINT law of `(T_sc, (T,U), all fold messages)` under uniform coins is exactly uniform. -/
theorem prefix_law_of (obs : G06R2.M02.ObsFn F p q sh) (hfr : G06R2.M04.front obs)
    (hga : G06R2.M04.gadget obs) (hfo : ∀ s, G06R2.M04.fold obs s) (x : Fin p → F)
    (w : Fin q → F) (ρ : Chals F p q sh) (ev : PrefixObs F (ell p q) sh → Bool) :
    prob (fun c : Coins F p q sh => ev (prefixOf (obs x w c ρ))) = prob ev :=
  (M00.prob_bijective _ (splitMap_bijective obs hfr hga hfo x w ρ) (fun z => ev z.1)).trans
    (C04.prob_prod_fst ev)

/-- the joint prefix law of the HONEST transcript (P00 prover), every `x`, `w`, `ρ` -/
theorem prefix_law_honest (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (w : Fin q → F) (ρ : Chals F p q sh) (ev : PrefixObs F (ell p q) sh → Bool) :
    prob (fun c : Coins F p q sh => ev (prefixOf (M02.obsOf (P00.prover b cs) x w c ρ))) =
      prob ev :=
  prefix_law_of _ (front_holds b cs) (gadget_holds b cs) (fold_holds b cs) x w ρ ev

/-- the simulator's prefix law: the prefix of the canonical uniform core vector is uniform -/
theorem prefix_law_canon (ρ : Chals F p q sh) (ev : PrefixObs F (ell p q) sh → Bool) :
    prob (fun y : SimCoins F (ell p q) sh => ev (prefixOf (M02.canon ρ y))) = prob ev :=
  (M00.prob_bijective _ simSplit.bijective (fun z => ev z.1)).trans (C04.prob_prod_fst ev)

/-- **Joint prefix simulation (acceptance)**: the joint law of the challenges together with the
sumcheck/front/gadget/fold-response cells of the REAL honest transcript (coins `Coins × Chals`,
the frozen IOP's view order) equals the joint law of the challenges together with the same cells of
the SIMULATED transcript `Ψ_ρ(canon ρ y)` (coins `Chals × SimCoins`, the M03 simulator's), for
EVERY event, statement, witness and verifier slot. -/
theorem prefix_joint_law (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (verifier : QueryFn F p q sh) (x : Fin p → F) (w : Fin q → F)
    (ev : Chals F p q sh → PrefixObs F (ell p q) sh → Bool) :
    prob (fun cρ : Coins F p q sh × Chals F p q sh =>
        ev cρ.2 (prefixOf (M02.coreOf cρ.2
          ((mkIOP (P00.prover b cs) verifier).honest x w cρ.1 cρ.2)))) =
      prob (fun ρy : Chals F p q sh × SimCoins F (ell p q) sh =>
        ev ρy.1 (prefixOf (M02.coreOf ρy.1 (M02.psi b cs x ρy.1 (M02.canon ρy.1 ρy.2))))) := by
  have hL : prob (fun cρ : Coins F p q sh × Chals F p q sh =>
        ev cρ.2 (prefixOf (M02.coreOf cρ.2
          ((mkIOP (P00.prover b cs) verifier).honest x w cρ.1 cρ.2)))) =
      prob (fun ρc : Chals F p q sh × Coins F p q sh =>
        ev ρc.1 (prefixOf (M02.obsOf (P00.prover b cs) x w ρc.2 ρc.1))) :=
    M00.prob_bijective Prod.swap Prod.swap_bijective
      (fun ρc : Chals F p q sh × Coins F p q sh =>
        ev ρc.1 (prefixOf (M02.obsOf (P00.prover b cs) x w ρc.2 ρc.1)))
  have hA : prob (fun ρc : Chals F p q sh × Coins F p q sh =>
        ev ρc.1 (prefixOf (M02.obsOf (P00.prover b cs) x w ρc.2 ρc.1))) =
      (∑ ρ : Chals F p q sh, prob (fun c : Coins F p q sh =>
        ev ρ (prefixOf (M02.obsOf (P00.prover b cs) x w c ρ)))) / Fintype.card (Chals F p q sh) :=
    C04.prob_prod_eq_sum_div (fun ρ c => ev ρ (prefixOf (M02.obsOf (P00.prover b cs) x w c ρ)))
  have hB : prob (fun ρy : Chals F p q sh × SimCoins F (ell p q) sh =>
        ev ρy.1 (prefixOf (M02.coreOf ρy.1 (M02.psi b cs x ρy.1 (M02.canon ρy.1 ρy.2))))) =
      (∑ ρ : Chals F p q sh, prob (fun y : SimCoins F (ell p q) sh =>
        ev ρ (prefixOf (M02.coreOf ρ (M02.psi b cs x ρ (M02.canon ρ y)))))) /
        Fintype.card (Chals F p q sh) :=
    C04.prob_prod_eq_sum_div
      (fun ρ y => ev ρ (prefixOf (M02.coreOf ρ (M02.psi b cs x ρ (M02.canon ρ y)))))
  rw [hL, hA, hB]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [prefix_law_honest b cs x w ρ (ev ρ)]
  simp only [M02.coreOf_psi, M02.canon_idem]
  exact (prefix_law_canon ρ (ev ρ)).symm

end Joint

end Zook.Char2.Capstone.M04
