import LinearCodes.CoordinateSplit
import Zook.Char2.Capstone.Work.MaskLayout
import Upstreaming.CodeSampling
import Zook.Char2.Capstone.Work.M04
import Zook.Char2.Capstone.Work.C08

/-!
# Joint simulation of oracle rows and terminal observations

The honest row and terminal equations identify each observation as the sum
of a fresh additive mask and a shift determined by earlier private coins.
`unif_at` instantiates the triangular observation theorem with the Zook
coin layout. Repeated query slots use the first occurrence of the row.
The final section tests failure of simulation for a code without adequate padding.
-/


open IOPContract Zook.Char2.Bsm2 G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.M05

section Unif
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
theorem qOf_firstOcc (ρ : Chals F p q sh) (s : Fin sh.levels.length) (i : Fin (sh.levels.get s).t) :
    M02.qOf ρ s (M02.firstOcc (M02.qv ρ s) i) = M02.qOf ρ s i :=
  Fin.ext (M02.firstOcc_spec (M02.qv ρ s) i)

open MaskLayout

/-- **Joint law of the whole canonical core vector at a read set within the pad budgets**, for
EVERY obs slot with the frozen block-triangular structure, every statement `x`, every witness `w`
(satisfying or not) and every challenge sequence `ρ` (zero and repeated positions included). -/
theorem unif_at (b : CodeFam F) (obs : G06R2.M02.ObsFn F p q sh)
    (hfr : G06R2.M04.front obs) (hga : G06R2.M04.gadget obs) (hfo : ∀ s, G06R2.M04.fold obs s)
    (hrows : ∀ s, G06R2.M05.rows b obs M02.qOf s) (hw2 : G06R2.M05.w2 b obs M02.s2Of)
    (hresp : G06R2.M05.responses obs) (hPAD : PADHyps b sh) (x : Fin p → F) (w : Fin q → F)
    (ρ : Chals F p q sh)
    (hQ : ∀ s, (Finset.univ.image (M02.qOf ρ s)).card ≤ (sh.levels.get s).κ)
    (hS : (Finset.univ.image (M02.s2Of ρ)).card ≤ sh.aux.κ2)
    (ev : SimCoins F (ell p q) sh → Bool) :
    prob (fun c : Coins F p q sh => ev (M02.canon ρ (obs x w c ρ))) =
      prob (fun y : SimCoins F (ell p q) sh => ev (M02.canon ρ y)) := by
  classical
  apply IOPKnowledge.TriangularObservation.simulate (fun j i => rank j < rank i)
    (measure rank).wf coins sim (diagonal b ρ) (project ρ) (images b ρ hPAD hQ hS)
    (fun c => obs x w c ρ) _ sim.symm ev
  intro i c d prev
  cases i with
  | front => exact hfr x w ρ c d
  | gadget => exact hga x w ρ c d
  | pad s =>
    funext j
    change (obs x w c ρ).2.2.1 s _ - C08.levelRow b _ (M02.qOf ρ s j) (c.2.2.1 s) =
      (obs x w d ρ).2.2.1 s _ - C08.levelRow b _ (M02.qOf ρ s j) (d.2.2.1 s)
    rw [← qOf_firstOcc ρ s j]
    exact congrFun (hrows s x w ρ c d (beforePad prev (by rfl))) _
  | mask s =>
    apply hfo s x w ρ c d
    refine ⟨beforePad prev (by simp [rank]), fun j hj => prev (.pad j) ?_⟩
    simp only [rank]; omega
  | aux =>
    funext j
    change (obs x w c ρ).2.2.2.2.1 _ - C08.auxRow b _ (M02.s2Of ρ j) c.2.2.2.2.1 =
      (obs x w d ρ).2.2.2.2.1 _ - C08.auxRow b _ (M02.s2Of ρ j) d.2.2.2.2.1
    rw [← Fin.ext (M02.firstOcc_spec (M02.s2v ρ) j)]
    exact congrFun (hw2 x w ρ c d (beforeAux prev (by rfl))) _
  | ga =>
    exact hresp.1 x w ρ c d (beforeAux prev (by simp [rank]))
      (prev .aux (by simp [rank]))
  | g2 =>
    exact hresp.2 x w ρ c d (beforeAux prev (by simp [rank]))
      (prev .aux (by simp [rank])) (prev .ga (by simp [rank]))

/-- the read budgets of `Adm` (LevelAdm `t ≤ κ`, AuxAdm `t2 ≤ κ2`) bound the DISTINCT read
positions of every challenge sequence -/
theorem readBudget_of_adm (hadm : Adm p q sh) (ρ : Chals F p q sh) :
    (∀ s, (Finset.univ.image (M02.qOf ρ s)).card ≤ (sh.levels.get s).κ) ∧
      (Finset.univ.image (M02.s2Of ρ)).card ≤ sh.aux.κ2 := by
  refine ⟨fun s => Finset.card_image_le.trans ?_, Finset.card_image_le.trans ?_⟩
  · simpa using (hadm.2.2.1 _ (List.get_mem sh.levels s)).2.2.2.1
  · simpa using hadm.2.2.2.1.2.2.2

/-- **`unif` from the frozen block structure** (generic in the obs slot) -/
theorem unif_of (b : CodeFam F) (obs : G06R2.M02.ObsFn F p q sh)
    (hfr : G06R2.M04.front obs) (hga : G06R2.M04.gadget obs) (hfo : ∀ s, G06R2.M04.fold obs s)
    (hrows : ∀ s, G06R2.M05.rows b obs M02.qOf s) (hw2 : G06R2.M05.w2 b obs M02.s2Of)
    (hresp : G06R2.M05.responses obs) : G06R2.M05.unif b obs M02.canon := by
  intro hadm hPAD x w ρ ev
  obtain ⟨hQ, hS⟩ := readBudget_of_adm hadm ρ
  exact unif_at b obs hfr hga hfo hrows hw2 hresp hPAD x w ρ hQ hS ev

end Unif

/-! ## 5. The honest oracle rows, `W2` cells and terminal responses -/

section HonestCells
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- The same padding law applies to the level oracle and the auxiliary oracle. -/
theorem enc_sub_pad (L : LevelCode F) (fits : L.padStart + L.padLen ≤ L.K) (row : Fin L.n)
    (v v' : Fin L.K → F) (p p' : Fin L.padLen → F)
    (inside : ∀ j : Fin L.padLen, ∀ i : Fin L.K, i.val = L.padStart+j.val → v i = p j ∧ v' i = p' j)
    (outside : ∀ i, ¬ (L.padStart ≤ i.val ∧ i.val < L.padStart+L.padLen) → v i = v' i) :
    L.enc v row - ∑ j, p j * L.genAt row (L.padStart+j.val) =
      L.enc v' row - ∑ j, p' j * L.genAt row (L.padStart+j.val) := by
  let e : Fin L.padLen ↪ Fin L.K :=
    ⟨fun j => ⟨L.padStart+j.val, by have := j.isLt; omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have gen (j : Fin L.padLen) : L.genAt row (L.padStart+j.val) = L.gen row (e j) :=
    dite_eq_left (e j).isLt
  simp only [LevelCode.enc, gen]
  refine LinearCodes.CoordinateSplit.cancel_image e _ _ _ _ _ (fun j => inside j _ rfl)
    fun i absent => outside i fun h => absent ⟨i.val - L.padStart, by omega⟩ (Fin.ext ?_)
  change L.padStart + (i.val - L.padStart) = i.val
  omega

theorem natOf2_apply {m K : ℕ} (k : Fin m → Fin K → F) {C i : ℕ} (hC : C < m) (hi : i < K) :
    R00.natOf2 k C i = k ⟨C, hC⟩ ⟨i, hi⟩ := by
  simp [R00.natOf2, hC, hi]

theorem natOf2_cast {L L' : LevelShape} (e : L = L') (X : Fin L.m → Fin L.κ → F) :
    R00.natOf2 (e ▸ X : Fin L'.m → Fin L'.κ → F) = R00.natOf2 X := by
  subst e; rfl

/-- the frozen level-0 pad transport is invisible at ℕ indices -/
theorem natOf2_pads0 (c : Coins F p q sh) (h : 0 < sh.levels.length) :
    R00.natOf2 (G06R2.P00.pads0 c h) = R00.natOf2 (c.2.2.1 ⟨0, h⟩) :=
  natOf2_cast (G06R2.P00.get_zero_eq_level0 sh h) _

/-- the pad block `[B, B+κ)` of the stage-`s` columns holds exactly the pad coins `p_s` -/
theorem colsAt_pad (w : Fin q → F) (c : Coins F p q sh) (V : R00.TView F p q sh) (s : ℕ)
    (hs : s < sh.levels.length) (C J : ℕ) (hC : C < (sh.levelAt s).m) (hJ : J < (sh.levelAt s).κ) :
    P00.colsAt w c V s C ((sh.levelAt s).body + J) = R00.natOf2 (c.2.2.1 ⟨s, hs⟩) C J := by
  cases s with
  | zero =>
    rw [← M02.level0_eq_levelAt] at hC hJ ⊢
    have hK : sh.level0.body + J < sh.level0.K := by unfold LevelShape.K; omega
    rw [P00.colsAt, natOf2_apply _ hC hK]
    simp [P00.w1Cols, placeLevel0, layoutCol, P00.padsL0, hs, hJ]
    rw [← natOf2_pads0 c hs, natOf2_apply _ hC hJ]
  | succ s' =>
    have hK : (sh.levelAt (s' + 1)).body + J < (sh.levelAt (s' + 1)).K := by
      unfold LevelShape.K; omega
    rw [P00.colsAt, natOf2_apply _ hC hK]
    simp [placeNext, layoutCol, P00.padsN, hs, hJ]

/-- outside the pad block a LAY-DP column does not see its pads -/
theorem layoutCol_nonpad (l : LevelShape) (body car : ℕ → F) (pads pads' : Fin l.κ → F) (col : ℕ)
    (i : Fin l.K) (h : ¬ (l.body ≤ i.val ∧ i.val < l.body + l.κ)) :
    layoutCol l body car pads col i = layoutCol l body car pads' col i := by
  unfold layoutCol
  split_ifs <;> first | rfl | omega

/-- the stage-`s` columns outside the pad block depend only on the front masks and `p_{<s}` -/
theorem colsAt_nonpad (w : Fin q → F) (V : R00.TView F p q sh) {c c' : Coins F p q sh}
    (h1 : c.1 = c'.1) (s : ℕ)
    (hp : ∀ s' : Fin sh.levels.length, s'.val < s → c.2.2.1 s' = c'.2.2.1 s') (C k : ℕ)
    (hk : ¬ ((sh.levelAt s).body ≤ k ∧ k < (sh.levelAt s).body + (sh.levelAt s).κ)) :
    P00.colsAt w c V s C k = P00.colsAt w c' V s C k := by
  cases s with
  | zero =>
    rw [← M02.level0_eq_levelAt] at hk
    simp only [P00.colsAt, R00.natOf2, P00.w1Cols, placeLevel0, h1]
    split_ifs <;> first | rfl | exact layoutCol_nonpad _ _ _ _ _ _ _ hk
  | succ s' =>
    have hv := M04.colsAt_congr w V h1 s' (fun s'' hs'' => hp s'' (by omega))
    simp only [P00.colsAt, hv, R00.natOf2, placeNext]
    split_ifs <;> first | rfl | exact layoutCol_nonpad _ _ _ _ _ _ _ hk

theorem observed_row (b : CodeFam F) (cs : Generic.ConstraintSystem F p q) (x : Fin p → F)
    (w : Fin q → F) (ρ : Chals F p q sh) (s : Fin sh.levels.length) (d : Coins F p q sh)
    (i : Fin (sh.levels.get s).t) (col : Fin (sh.levels.get s).m) :
    (M02.obsOf (P00.prover b cs) x w d ρ).2.2.1 s i col =
      (levelCode b (sh.levels.get s)).enc (fun k => P00.colsAt w d (HonestWire.prior ρ s) s col.val k.val)
        (M02.qOf ρ s i) := by
  have read := HonestWire.oracle b cs x w ρ d s.val s.isLt
  unfold P00.oracleCols at read
  rw [M02.levelAt_get] at read
  exact read _ _

/-- **M05.1 (frozen `G06R2.M05.rows`)** for the honest core vector: the read rows of `O_s` are
`padRows(p_s)` plus a shift of the front masks and `p_{<s}` only -/
theorem rows_holds (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (s : Fin sh.levels.length) :
    G06R2.M05.rows b (M02.obsOf (P00.prover b cs)) M02.qOf s := by
  rintro x w ρ c c' ⟨h1, -, hpre, -⟩
  let V := HonestWire.prior ρ s
  let l := sh.levels.get s
  funext i col
  simp only [Pi.sub_apply, observed_row, C08.padRows]
  apply enc_sub_pad (levelCode b l) (by change l.body+l.κ ≤ l.K; unfold LevelShape.K; omega)
  · intro j k eq
    have pad (d : Coins F p q sh) := colsAt_pad w d V s.val s.isLt
    simp only [M02.levelAt_get] at pad
    have one (d : Coins F p q sh) : P00.colsAt w d V s col.val k.val = d.2.2.1 s col j := by
      rw [show k.val = l.body + j.val from eq]
      exact (pad d col.val j.val col.isLt j.isLt).trans (natOf2_apply _ col.isLt j.isLt)
    exact ⟨one c, one c'⟩
  · exact fun i hi => colsAt_nonpad w V h1 s.val hpre _ _ (by rwa [M02.levelAt_get])

theorem f2H_pad (w : Fin q → F) (c : Coins F p q sh) (V : R00.TView F p q sh)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (j : Fin sh.aux.κ2) :
    vecD (P00.f2H w c V cs x) j.val = c.2.2.2.2.1 j := by
  have hj : j.val < sh.K2 := by have := j.isLt; unfold Shape.K2; omega
  simp only [vecD, hj, ↓reduceDIte, P00.f2H, P00.f2Of, j.isLt]

theorem f2H_nonpad (w : Fin q → F) {c c' : Coins F p q sh} (V : R00.TView F p q sh)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (h2 : c.2.1 = c'.2.1)
    (hM : c.2.2.2.1 = c'.2.2.2.1) (k : ℕ) (hk : ¬ k < sh.aux.κ2) :
    vecD (P00.f2H w c V cs x) k = vecD (P00.f2H w c' V cs x) k := by
  simp only [P00.f2H, h2, hM, vecD, P00.f2Of, hk, ↓reduceDIte]

set_option backward.isDefEq.respectTransparency false in
/-- **M05.2 (frozen `G06R2.M05.w2`)** for the honest core vector -/
theorem w2_holds (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M05.w2 b (M02.obsOf (P00.prover (sh := sh) b cs)) M02.s2Of := by
  rintro x w ρ c c' ⟨-, h2, -, hM⟩
  let V := (P00.chv ρ).trunc (ell p q+3-1)
  have cell (d : Coins F p q sh) (i : Fin sh.aux.t2) :
      (M02.obsOf (P00.prover b cs) x w d ρ).2.2.2.2.1 i =
        (auxCode b sh).enc (P00.f2H w d V cs x) (M02.s2Of ρ i) := by
    change M02.cellAt _ (ell p q+3) (M02.s2Of ρ i).val = _
    rw [HonestWire.cell b cs x w ρ d (I02.roundKind_commitW2 _ _) _ (M02.s2Of ρ i).isLt]
    simp [P00.proverKind, (M02.s2Of ρ i).isLt, V, LevelCode.enc, enc, auxCode]
  funext i
  simp only [Pi.sub_apply, cell]
  have cancel := enc_sub_pad (auxCode b sh) (by change 0+sh.aux.κ2 ≤ sh.K2; unfold Shape.K2; omega)
    (M02.s2Of ρ i) (P00.f2H w c V cs x) (P00.f2H w c' V cs x) c.2.2.2.2.1 c'.2.2.2.2.1 ?_ ?_
  · convert! cancel using 3 <;> simp [auxCode]
  · intro j k eq
    have val : k.val = j.val := by change k.val = 0+j.val at eq; omega
    have pair := And.intro (f2H_pad w c V cs x j) (f2H_pad w c' V cs x j)
    simp only [← val, vecD, show k.val < sh.K2 from k.isLt, ↓reduceDIte] at pair
    exact pair
  · intro k outside
    have same := f2H_nonpad w V cs x h2 hM k.val (by
      change ¬ (0 ≤ k.val ∧ k.val < 0+sh.aux.κ2) at outside; omega)
    simp only [vecD, show k.val < sh.K2 from k.isLt, ↓reduceDIte] at same
    exact same

/-- the terminal cells of the honest transcript: `u_a = g_a + γ v^{(S)}`, `u2 = g2 + γ f2` -/
theorem term_cells (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (w : Fin q → F) (ρ : Chals F p q sh) :
    ∃ (γ : F) (V : R00.TView F p q sh), ∀ c : Coins F p q sh,
      (∀ i : Fin sh.NS, (M02.obsOf (P00.prover b cs) x w c ρ).2.2.2.2.2.1 i =
        c.2.2.2.2.2.1 i + γ * P00.vLast w c V i) ∧
      (∀ i : Fin sh.K2, (M02.obsOf (P00.prover b cs) x w c ρ).2.2.2.2.2.2 i =
        c.2.2.2.2.2.2 i + γ * P00.f2H w c V cs x i) := by
  let V := (P00.chv ρ).trunc (termIdx (ell p q) sh - 1)
  refine ⟨V.fch (blindIdx (ell p q) sh), V, fun c => ⟨fun i => ?_, fun i => ?_⟩⟩
  · exact (HonestWire.cell b cs x w ρ c (I02.roundKind_term _ _) i.val
      (show i.val < sh.NS + sh.K2 by omega)).trans (by simp [P00.proverKind, P00.termCell, i.isLt, V])
  · exact (HonestWire.cell b cs x w ρ c (I02.roundKind_term _ _) (sh.NS+i.val)
      (show sh.NS+i.val < sh.NS + sh.K2 by omega)).trans (by
        simp [P00.proverKind, P00.termCell, show ¬ sh.NS+i.val < sh.NS by omega, i.isLt, V])

/-- **M05.3 (frozen `G06R2.M05.responses`)** for the honest core vector -/
theorem responses_holds (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M05.responses (M02.obsOf (P00.prover (sh := sh) b cs)) := by
  refine ⟨fun x w ρ c c' ⟨h1, _, hP, _⟩ _ => ?_, fun x w ρ c c' ⟨_, h2, _, hM⟩ hp2 _ => ?_⟩
  · obtain ⟨γ, V, hV⟩ := term_cells b cs x w ρ
    have hcols := M04.colsAt_congr w V h1 (sh.S - 1) (fun s' _ => congrFun hP s')
    funext i
    simp only [Pi.sub_apply, (hV c).1 i, (hV c').1 i, add_sub_cancel_left, P00.vLast, P00.vEnd,
      hcols]
  · obtain ⟨γ, V, hV⟩ := term_cells b cs x w ρ
    funext i
    simp only [Pi.sub_apply, (hV c).2 i, (hV c').2 i, add_sub_cancel_left, P00.f2H, h2, hM, hp2]

end HonestCells

/-! ## 6. The frozen M05 target for the honest core vector; joint simulation of the core -/

section Target
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- **M05.4 (frozen `G06R2.M05.unif`, rev 5)** for the honest core vector: under `Adm` and
`PADHyps`, the JOINT law of the whole canonical core vector is the simulator's, for every `x`,
every `w` (satisfying or not) and every `ρ`. -/
theorem unif_holds (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M05.unif b (M02.obsOf (P00.prover (sh := sh) b cs)) M02.canon :=
  unif_of b _ (M04.front_holds b cs) (M04.gadget_holds b cs) (M04.fold_holds b cs)
    (rows_holds b cs) (w2_holds b cs) (responses_holds b cs)

end Target

/-! ## 7. Control: one read row more than the pad budget leaks jointly -/

section Control
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- the constant code family: every generator entry is `1` (all rows of every codeword equal) -/
def constCode (F : Type) [One F] : CodeFam F := fun _ _ _ _ => 1

/-- PAD for a one-or-zero-dimensional pad block whose generator entries are all nonzero units -/
theorem pad_le_one (L : LevelCode F) (hκ : L.padLen ≤ 1)
    (hgen : ∀ x (j : Fin L.padLen), L.genAt x (L.padStart + j) = 1) : L.PAD := by
  intro r rows _ hr v
  cases r with
  | zero => exact ⟨0, funext fun i => i.elim0⟩
  | succ r =>
    obtain rfl : r = 0 := by omega
    refine ⟨fun _ => v 0, funext fun i => ?_⟩
    obtain rfl : i = 0 := Fin.ext (by omega)
    beta_reduce
    rw [Fintype.sum_eq_single (⟨0, by omega⟩ : Fin L.padLen)
      fun j hj => absurd (Fin.ext (by omega)) hj, hgen, mul_one]

/-- **the constant code satisfies `PADHyps`** at every shape whose pad budgets are `≤ 1` -/
theorem constCode_padHyps (hκ : ∀ l ∈ sh.levels, l.κ ≤ 1) (hκ2 : sh.aux.κ2 ≤ 1) :
    PADHyps (constCode F) sh := by
  refine ⟨fun l hl => pad_le_one _ (hκ l hl) fun x j => ?_, pad_le_one _ hκ2 fun x j => ?_⟩
  · have hj : l.body + j.val < l.K := by
      have := j.isLt; simp only [levelCode] at this; unfold LevelShape.K; omega
    simp [LevelCode.genAt, levelCode, constCode, hj]
  · have hj : j.val < sh.K2 := by
      have := j.isLt; simp only [auxCode] at this; unfold Shape.K2; omega
    simp [LevelCode.genAt, auxCode, constCode, hj]

/-- with the constant code every two read rows of `O_s` coincide, for every coin vector -/
theorem const_rows_eq (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
    (w : Fin q → F) (ρ : Chals F p q sh) (s : Fin sh.levels.length)
    (i i' : Fin (sh.levels.get s).t) (col : Fin (sh.levels.get s).m) (c : Coins F p q sh) :
    (M02.obsOf (P00.prover (constCode F) cs) x w c ρ).2.2.1 s i col =
      (M02.obsOf (P00.prover (constCode F) cs) x w c ρ).2.2.1 s i' col := by
  rw [observed_row, observed_row]
  rfl

/-- **Extra-row control**: at a read set with TWO distinct rows at a level `s` (with the constant
code, which satisfies `PADHyps` whenever every pad budget is `≤ 1`; then `t_s ≥ 2 > κ_s`, one row
more than the budget, so `Adm` fails), the joint law of the canonical core vector is NOT the
simulator's: the event "the two read rows agree in column 0" has real probability `1` and simulated
probability `< 1`. The budget premise of `unif` is load-bearing; `unif_at`'s read-set hypotheses
cannot be dropped. -/
theorem extra_row_leaks (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
    (w : Fin q → F) (ρ : Chals F p q sh) (s : Fin sh.levels.length)
    (i i' : Fin (sh.levels.get s).t) (hii : M02.qOf ρ s i ≠ M02.qOf ρ s i') :
    ∃ ev : SimCoins F (ell p q) sh → Bool,
      prob (fun c : Coins F p q sh =>
          ev (M02.canon ρ (M02.obsOf (P00.prover (constCode F) cs) x w c ρ))) = 1 ∧
        prob (fun y : SimCoins F (ell p q) sh => ev (M02.canon ρ y)) ≠ 1 := by
  classical
  have hm : 0 < (sh.levels.get s).m := by unfold LevelShape.m; exact Nat.two_pow_pos _
  let col0 : Fin (sh.levels.get s).m := ⟨0, hm⟩
  refine ⟨fun y => decide (y.2.2.1 s i col0 = y.2.2.1 s i' col0), ?_, ?_⟩
  · refine (I00.prob_eq_one_iff _).2 fun c => ?_
    simp only [M02.obsOf, M02.canon_coreOf, decide_eq_true_eq]
    exact const_rows_eq cs x w ρ s i i' col0 c
  · intro h
    have hfo : M02.firstOcc (M02.qv ρ s) i' ≠ M02.firstOcc (M02.qv ρ s) i := fun he =>
      hii (by rw [← qOf_firstOcc ρ s i, ← qOf_firstOcc ρ s i', he])
    let R : (s' : Fin sh.levels.length) → Fin (sh.levels.get s').t → Fin (sh.levels.get s').m → F :=
      Function.update 0 s (fun a _ => if a = M02.firstOcc (M02.qv ρ s) i then 1 else 0)
    have hy := (I00.prob_eq_one_iff _).1 h (0, 0, R, 0, 0, 0, 0)
    simp only [M02.canon, decide_eq_true_eq, R, Function.update_self, hfo, ↓reduceIte] at hy
    exact one_ne_zero hy

theorem asTerminal_cast {K : RoundKind} {cl t : ℕ} {n : ℕ+} {t2 : ℕ} {n2 : ℕ+}
    (hK : K = .terminal cl t n t2 n2) (z : QueryTuple t n × QueryTuple t2 n2) :
    ChalView.asTerminal (F := F) K (cast (congrArg (fun k : RoundKind => k.Chal F) hK.symm) z) =
      some ⟨t, n, t2, n2, z⟩ := by
  subst hK; rfl

/-- every query tuple of the LAST level is the `Q_{S−1}` of some challenge sequence (the terminal
challenge ranges over all of `QueryTuple t n × QueryTuple t2 n2`) -/
theorem exists_chal_last (s : Fin sh.levels.length) (hs : s.val + 1 = sh.levels.length)
    (Q0 : QueryTuple (sh.levels.get s).t (sh.levels.get s).n) :
    ∃ ρ : Chals F p q sh, M02.qOf ρ s = Q0 := by
  classical
  have hk0 := roundsOf_pos p q sh
  have hj : (roundsOf p q sh - 1) + 1 = termIdx (ell p q) sh := Nat.sub_add_cancel hk0
  have hK : roundKind (ell p q) sh ((roundsOf p q sh - 1) + 1) =
      .terminal (sh.NS + sh.K2) (sh.levels.get s).t (sh.levels.get s).n sh.aux.t2 sh.aux.n2 := by
    rw [hj, I02.roundKind_term, M02.last_get sh s hs]
  let S0 : QueryTuple sh.aux.t2 sh.aux.n2 := fun _ => ⟨0, sh.aux.n2.pos⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Chals F p q sh, ρ ⟨roundsOf p q sh - 1, by omega⟩ =
      cast (congrArg (fun k : RoundKind => k.Chal F) hK.symm) (Q0, S0) :=
    ⟨Function.update (fun _ => Classical.arbitrary _) ⟨roundsOf p q sh - 1, by omega⟩
      (cast (congrArg (fun k : RoundKind => k.Chal F) hK.symm) (Q0, S0)),
      Function.update_self _ _ _⟩
  refine ⟨ρ, ?_⟩
  have h := ((M02.qSpec_holds (F := F) p q sh) ρ s ⟨roundsOf p q sh - 1, by omega⟩).2 hs hj
  rw [hρ, asTerminal_cast hK (Q0, S0)] at h
  simp only [Option.some.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq] at h
  exact h.1.symm

/-- **The budget premise cannot be dropped from `unif`**: at every shape whose pad budgets are
`≤ 1` and whose last level reads `t ≥ 2` slots of a code of length `n ≥ 2` (so `t > κ`, `Adm`
fails), the constant code satisfies `PADHyps`, yet the budget-free conclusion of `unif` is FALSE
for the honest prover, over every finite field. -/
theorem unif_needs_budget (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (hκ : ∀ l ∈ sh.levels, l.κ ≤ 1) (hκ2 : sh.aux.κ2 ≤ 1) (s : Fin sh.levels.length)
    (hs : s.val + 1 = sh.levels.length) (ht : 2 ≤ (sh.levels.get s).t)
    (hn : 2 ≤ ((sh.levels.get s).n : ℕ)) :
    PADHyps (constCode F) sh ∧
      ¬ ∀ (x : Fin p → F) (w : Fin q → F) (ρ : Chals F p q sh)
          (ev : SimCoins F (ell p q) sh → Bool),
        prob (fun c : Coins F p q sh =>
            ev (M02.canon ρ (M02.obsOf (P00.prover (constCode F) cs) x w c ρ))) =
          prob (fun y : SimCoins F (ell p q) sh => ev (M02.canon ρ y)) := by
  refine ⟨constCode_padHyps hκ hκ2, fun hall => ?_⟩
  let Q0 : QueryTuple (sh.levels.get s).t (sh.levels.get s).n := fun u =>
    if u.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  obtain ⟨ρ, hρ⟩ := exists_chal_last (F := F) (p := p) (q := q) s hs Q0
  have hii : M02.qOf ρ s ⟨0, by omega⟩ ≠ M02.qOf ρ s ⟨1, by omega⟩ := by simp [hρ, Q0]
  obtain ⟨ev, h1, h2⟩ := extra_row_leaks cs 0 0 ρ s _ _ hii
  exact h2 ((hall 0 0 ρ ev).symm.trans h1)

end Control

end Zook.Char2.Capstone.M05
