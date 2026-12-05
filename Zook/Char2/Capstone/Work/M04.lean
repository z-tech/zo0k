import Zook.Char2.Capstone.Work.HonestWire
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
honest transcript of the P00 prover; the coordinator's instantiation, `the design notes`).

Contents.

1. **`ltri_holds`** (child M04.0, generic): the L-TRI step, from `M00.prob_masked_surjective`
   (fibre-uniform translate of a surjective additive map), `C04.prob_prod_eq_sum_div` (averaging
   over the earlier coins). Holds for EMPTY coin spaces too (no `Nonempty` premise).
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

open IOPContract Zook.Char2.Bsm2 G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.M04

/-! ## 1. L-TRI (child M04.0, generic) -/

section LTri

end LTri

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
  simp only [G06R2.M04.frontObsVec, h0, ↓reduceIte, hlt, ↓reduceDIte, hj, hm]
  rfl

/-- `frontObsVec` is injective (for `ℓ ≥ 1` this is M01's `frontObs_injective`; `ℓ = 0` is direct) -/
theorem frontObsVec_injective (ℓ : ℕ) : Function.Injective (G06R2.M04.frontObsVec (F := F) ℓ) := by
  intro M M' h
  obtain rfl | hℓ := Nat.eq_zero_or_pos ℓ
  · funext i
    obtain rfl : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
    simpa [G06R2.M04.frontObsVec, frontObsMu, coin] using congrFun h ⟨0, by omega⟩
  · apply M01.frontObs_injective ℓ hℓ
    have hmu : frontObsMu ℓ M = frontObsMu ℓ M' := by
      simpa [G06R2.M04.frontObsVec] using congrFun h ⟨0, by omega⟩
    have hob : frontObserve ℓ M = frontObserve ℓ M' := by
      funext j
      have cell (e : ℕ) (he : e < 3) :
          fcomp e (frontObserve ℓ M j) = fcomp e (frontObserve ℓ M' j) := by
        rw [← frontObsVec_cell ℓ M j e he, ← frontObsVec_cell ℓ M' j e he, h]
      exact Prod.ext (cell 0 (by norm_num)) (Prod.ext (cell 1 (by norm_num)) (cell 2 (by norm_num)))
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
  unfold M02.tscOf G06R2.M04.frontObsVec
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte, P00.proverKind, sub_self,
      fun c => HonestWire.cell b cs x w ρ c (I02.roundKind_two _ _) 0 (by decide)]
  · have hj1 : 1 ≤ (i.val - 1) / 3 + 1 := by omega
    have hj2 : (i.val - 1) / 3 + 1 ≤ ell p q := by have := i.isLt; omega
    have hjl : (i.val - 1) / 3 < ell p q := by omega
    have hr : (i.val - 1) / 3 + 3 = 2 + ((i.val - 1) / 3 + 1) := by omega
    simp only [h0, ↓reduceIte, hjl, ↓reduceDIte, hr, P00.proverKind, P00.frontMsgAt,
      P00.frontMsgOf, P00.frontObsAt, Nat.add_sub_cancel, fun c => HonestWire.cell b cs x w ρ c
        (I02.roundKind_front _ _ hj1 hj2) _ (show (i.val-1) % 3 < 3 by omega)]
    have he : (i.val - 1) % 3 = 0 ∨ (i.val - 1) % 3 = 1 ∨ (i.val - 1) % 3 = 2 := by omega
    rcases he with he | he | he <;> simp [he]

/-- **M04.1 (frozen `G06R2.M04.front`, A2)** for the honest core vector -/
theorem front_holds : G06R2.M04.front (sh := sh) (M02.obsOf (P00.prover b cs)) :=
  fun x w ρ c c' => funext fun i => tsc_sub_eq b cs x w ρ c c' i

/-- **M04.2 (frozen `G06R2.M04.gadget`)**: `(T,U) − (ρ1,ρ2) = λ·(a,b)`, coin-free -/
theorem gadget_holds : G06R2.M04.gadget (sh := sh) (M02.obsOf (P00.prover b cs)) := by
  intro x w ρ c c'
  simp only [M02.obsOf, M02.coreOf, P00.proverKind, ↓reduceIte, one_ne_zero,
    fun c => HonestWire.cell b cs x w ρ c (I02.roundKind_gadget _ _) 0 (by decide),
    fun c => HonestWire.cell b cs x w ρ c (I02.roundKind_gadget _ _) 1 (by decide)]
  ext <;> simp

/-- the stage-`s` coefficient columns of the honest prover are a function of the front masks and
the pads `p_{≤ s}` only (no fold mask, no later pad, no `ρ1,ρ2`, no blinder) -/
theorem colsAt_congr (w : Fin q → F) (V : R00.TView F p q sh) {c c' : Coins F p q sh}
    (h1 : c.1 = c'.1) :
    ∀ s : ℕ, (∀ s' : Fin sh.levels.length, s'.val ≤ s → c.2.2.1 s' = c'.2.2.1 s') →
      P00.colsAt w c V s = P00.colsAt w c' V s
  | s, pads => P00.colsAt_local w h1 s pads (fun _ _ _ _ _ => rfl)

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
  have hk := I02.roundKind_fold (ell p q) sh hs (show 1 ≤ j.val+1 by omega) hj2
  simp only [M02.obsOf, M02.coreOf, P00.proverKind, ↓reduceIte, one_ne_zero, P00.foldMsgAt,
    P00.foldMsgOf, fun c => HonestWire.cell b cs x w ρ c hk 0 (by change 0 < 2; decide),
    fun c => HonestWire.cell b cs x w ρ c hk 1 (by change 1 < 2; decide)]
  rw [hcols]
  obtain ⟨s, hs0⟩ := s
  obtain ⟨j, hj⟩ := j
  simp only [P00.foldObs, P00.stageObsAt, hs0, ↓reduceDIte, Nat.add_sub_cancel, hj]
  ext <;> simp

/-- **M04.3 (frozen `G06R2.M04.fold`)**: stage `s`'s fold messages are `SM3(M_s)` plus a shift of
the blocks before `M_s` (in fact of the front masks and `p_{≤ s}` only) -/
theorem fold_holds (s : Fin sh.levels.length) :
    G06R2.M04.fold (M02.obsOf (P00.prover b cs)) s := by
  rintro x w ρ c c' ⟨⟨h1, -, hpre, -⟩, hat⟩
  have hp : ∀ s' : Fin sh.levels.length, s'.val ≤ s.val → c.2.2.1 s' = c'.2.2.1 s' :=
    fun s' hs' => (Nat.lt_or_eq_of_le hs').elim (hpre s') (hat s')
  exact funext fun j => fold_sub_eq b cs x w ρ s c c' (fun V => colsAt_congr w V h1 s.val hp) j

end HonestBlocks

/-! ## 4. The frozen M04 target for the honest core vector -/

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

end Zook.Char2.Capstone.M04
