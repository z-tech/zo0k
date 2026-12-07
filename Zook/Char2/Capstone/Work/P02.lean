import Zook.Char2.Capstone.Work.HonestWire
import Zook.Char2.Capstone.Work.TranscriptPrefix
import Zook.Char2.Capstone.Work.R04
import Zook.Char2.Capstone.Work.R07
import Zook.Char2.Capstone.Work.C09
import Zook.Char2.Capstone.Work.C02

/-!
# P02 — honest algebraic-stage completeness of `B^sm[Σ]`

Task P02 ("Honest algebraic-stage completeness"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` (rev 5: `G06R2.P02.Target`, premises `Adm p q sh`, `UHyps b sh`).

**Result.** The honest algebraic-stage facts consumed by P03 (and through it S01): for a
satisfying `(x, w)`, all prover coins and ALL challenge sequences (zero challenges included), the
honest front quantities at rounds `1 .. ℓ+4` (τ, ε, α_j, λ, η; §4–5) and the stage invariant at
every fold round `(s, j)`, `1 ≤ j ≤ μ_s`, across every switch (`stage_all`, §7). The frozen
`P02.Target` itself is not proved in this file.

Proof structure.
1. **Prefix agreement** (§1): `AgrC m V V'` / `AgrP m V V'` (challenges / cells of rounds `≤ m`)
   and congruence of every R00 verifier-state object (`eps`, `alpha`, `frontRun`, `pub`, `D1`,
   `D2`, `theta`, `kerAt`, `runAt`, `stageIn`) — each reads only the rounds it should.
2. **Prover causality** (§2): P00's messages of round `r` depend only on challenges `< r`.
3. **Honest view** (§3): the claim view `viewOf (Π_{≤r}) (ρ_{≤r})` is `(HV).trunc r`, where `HV`
   is the view of the full honest transcript; `HV`'s cell of round `i+1` is P00's `proverKind` on
   the challenge view `(chv ρ).trunc i`.
4. **Front end** (§4–5): `W1` decodes (U at level 0, C02) to the honest LAY-DP columns, whose
   `wpart`/`frontMaskOf` read back `w`/`m` (R07, `Level0Adm`); `C1leaf` from Sat (R01); ε, α_j by
   R03.sumQ + R04.front/frontRun_eq; λ: `Φ'(λ) = 0` (every field, `R = Q(α)` by R04.front_terminal);
   η: R07.comp.
5. **Back end** (§6–7): the honest stage words are interleaved codewords of the folded honest
   columns (`foldsN_lin`), so `Close` holds at radius 0; the stage invariant
   `PS_{s,j}(v^{(s,j)}) = run_{s,j}` by induction on `j` (M01.stageStart, R04.fold) and on `s`
   (stage end via M01.maskCoeffEq and `end_eq`, switch via the pairing identity `switch_alg`).

No `sorry`, no `axiom`, no `native_decide`.
-/

open IOPContract Zook.Char2.Bsm2 G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.P02

/-! ## 1. Prefix agreement of transcript views -/

export TranscriptPrefix (AgrC agrC_trunc eps_congr alpha_congr alpha_eq tau_congr
  stageBase_ge stageBase_mono theta_congr foldsN_congr thetas_congr kEnd_congr stageIn_kerσ_congr)

/-! ## 2. The honest prover reads only earlier challenges (prover-side congruence) -/

section ProverCongr
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
  (w : Fin q → F) (c : Coins F p q sh)

theorem frontMsgAt_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (j : ℕ)
    (hm : j + 2 ≤ m) : P00.frontMsgAt w c V cs x j = P00.frontMsgAt w c V' cs x j := by
  unfold P00.frontMsgAt
  rw [eps_congr h (by omega), tau_congr h (by omega)]
  exact P00.frontMsgOf_congr _ _ _ _ _ _ _ fun i hi => alpha_congr h i (by omega)

theorem f2H_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (hm : ell p q + 2 ≤ m) :
    P00.f2H w c V cs x = P00.f2H w c V' cs x := by
  simp only [P00.f2H, P00.aAt, P00.bAt, alpha_eq h hm]

theorem colsAt_congr {V V' : R00.TView F p q sh} :
    ∀ s, (∀ s', s' < s → ∀ i, 1 ≤ i → i ≤ (sh.levelAt s').μ → R00.theta V s' i = R00.theta V' s' i) →
      P00.colsAt w c V s = P00.colsAt w c V' s :=
  fun s => P00.colsAt_local w rfl s (fun _ _ => rfl)

/-- the thetas of every stage `< s` are read by round `stageBase s − 1` -/
theorem thetas_before {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (s : ℕ) (hs : s ≤ sh.S)
    (hm : stageBase (ell p q) sh s ≤ m + 1) :
    ∀ s', s' < s → ∀ i, 1 ≤ i → i ≤ (sh.levelAt s').μ → R00.theta V s' i = R00.theta V' s' i := by
  intro s' hs' i h1 hi
  have e := R00.stageBase_succ (ell p q) sh s' (by omega)
  have mo := stageBase_mono (ell p q) sh (show s' + 1 ≤ s by omega)
  exact theta_congr h s' i (by unfold foldIdx; omega)

theorem colsAt_congr_m {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (s : ℕ) (hs : s ≤ sh.S)
    (hm : stageBase (ell p q) sh s ≤ m + 1) : P00.colsAt w c V s = P00.colsAt w c V' s :=
  colsAt_congr w c s (thetas_before h s hs hm)

theorem foldMsgAt_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (s j : ℕ)
    (hs : s < sh.S) (hj : 1 ≤ j) (hm : foldIdx (ell p q) sh s j ≤ m + 1) :
    P00.foldMsgAt w c V b cs x s j = P00.foldMsgAt w c V' b cs x s j := by
  have hb : sumIdx (ell p q) sh s ≤ m := by unfold foldIdx at hm; unfold sumIdx; omega
  have hb' : stageBase (ell p q) sh s ≤ m := by unfold sumIdx at hb; omega
  unfold P00.foldMsgAt
  have hθ : ∀ i, 1 ≤ i → i ≤ j - 1 → R00.theta V s i = R00.theta V' s i :=
    thetas_congr h s (j - 1) (by unfold foldIdx at hm ⊢; omega)
  simp only [R00.kerAt, (stageIn_kerσ_congr h cs b x s hs.le hb).1,
    colsAt_congr_m w c h s (by omega) (by omega), foldsN_congr _ _ _ _ _ hθ]

end ProverCongr

/-! ## 3. The honest transcript view -/

section HonestView
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
  (verifier : QueryFn F p q sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh)
  (ρ : Chals F p q sh)

/-- the full honest transcript -/
abbrev hpf : Proofs F p q sh := (mkIOP (P00.prover b cs) verifier).honest x w c ρ

/-- the view of the full honest transcript -/
abbrev HV : R00.TView F p q sh := R00.viewOf (hpf b cs verifier x w c ρ) ρ

/-- the full challenge view (what the prover sees after the last round) -/
abbrev GV : R00.TView F p q sh := P00.chv ρ

theorem agrC_HG (m : ℕ) : AgrC m (HV b cs verifier x w c ρ) (GV ρ) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩

theorem agrC_trunc_G (i : ℕ) : AgrC i ((GV ρ).trunc i) (GV ρ) := agrC_trunc _ i

theorem honest_kind {r : ℕ} {k : RoundKind} (hk : roundKind (ell p q) sh r = k) (i : ℕ) (hi : i < k.cells) :
    (HV b cs verifier x w c ρ).cell r i = P00.proverKind b cs x w c ((GV ρ).trunc (r-1)) k i :=
  HonestWire.cell b cs x w ρ c hk i hi

end HonestView

/-! ## 4. Honest front end: `W1`, `τ`, `ε`, `α_j` -/

section HonestFront
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
  (verifier : QueryFn F p q sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh)
  (ρ : Chals F p q sh)

theorem levels_ne (hL0 : Level0Adm (N1 p q) sh.level0) : sh.levels ≠ [] := by
  intro h
  rw [Level0Adm, show sh.level0 = default by simp [Shape.level0, h]] at hL0
  change N1 p q ≤ _ * (0 + 0) at hL0
  simp [N1] at hL0

theorem wpart_w1 (hL0 : Level0Adm (N1 p q) sh.level0) : wpart sh.level0 q (P00.w1Cols w c) = w := by
  funext i
  unfold Level0Adm at hL0
  simp only [wpart, P00.w1Cols]
  rw [R07.msgCell_placeLevel0' _ _ _ _ (lt_of_lt_of_le (by unfold N1; omega) hL0)]
  simp [R07.msg1Of, i.isLt]

theorem fmask_w1 (hL0 : Level0Adm (N1 p q) sh.level0) :
    frontMaskOf sh.level0 q (ell p q) (P00.w1Cols w c) = c.1 := by
  funext i
  have hi := i.isLt
  unfold Level0Adm at hL0
  simp only [frontMaskOf, P00.w1Cols]
  rw [R07.msgCell_placeLevel0' _ _ _ _ (lt_of_lt_of_le (by unfold N1; omega) hL0)]
  simp [R07.msg1Of, coin, hi]

theorem hres_of_sat (hsat : cs.Sat x w) (τ : Fin (ell p q) → F) :
    mleEval (fun bb => rowTable cs x w .A bb * rowTable cs x w .B bb - rowTable cs x w .C bb) τ = 0 :=
  (R01.C1leaf_iff_mle_charTwo cs x w τ).1 (by
    rw [C1leaf, (R01.satIff cs x w).1 hsat]; exact (MvPolynomial.eval τ).map_zero)

theorem Qp_H (hL0 : Level0Adm (N1 p q) sh.level0) (V : R00.TView F p q sh) :
    R00.Qp V cs x (P00.w1Cols w c) =
      Qfront (ell p q) (R00.eps V) V.tau (rowTable cs x w .A) (rowTable cs x w .B)
        (rowTable cs x w .C) c.1 := by
  unfold R00.Qp; rw [wpart_w1 w c hL0, fmask_w1 w c hL0]

theorem muT_H (hne : sh.levels ≠ []) : R00.muT (HV b cs verifier x w c ρ) = frontObsMu (ell p q) c.1 := by
  rfl

theorem fmsg_H (hne : sh.levels ≠ []) :
    R00.fmsg (HV b cs verifier x w c ρ) =
      P00.frontMsgsFn (ell p q) (R00.eps (GV ρ)) (GV ρ).tau (rowTable cs x w .A) (rowTable cs x w .B)
        (rowTable cs x w .C) c.1 (R00.alpha (GV ρ)) := by
  funext i
  have hi := i.isLt
  have hkind : roundKind (ell p q) sh (i.val + 3) = .front (i.val + 1) := by
    rw [show i.val + 3 = 2 + (i.val + 1) by omega]
    exact I02.roundKind_front (ell p q) sh (by omega) (by omega)
  have hcell : ∀ pos, pos < 3 → (HV b cs verifier x w c ρ).cell (i.val + 3) pos =
      P00.proverKind b cs x w c (GV ρ) (.front (i.val + 1)) pos := by
    intro pos hpos
    rw [honest_kind b cs verifier x w c ρ hkind pos hpos]
    simp only [P00.proverKind, Nat.add_sub_cancel]
    rw [frontMsgAt_congr cs x w c (agrC_trunc_G ρ (i.val + 3 - 1)) i.val (by omega)]
  simp [R00.fmsg, hcell 0 (by norm_num), hcell 1 (by norm_num), hcell 2 (by norm_num),
    P00.proverKind, P00.frontMsgsFn, P00.frontMsgAt]

theorem frontClaim_H (hL0 : Level0Adm (N1 p q) sh.level0) (hsat : cs.Sat x w) (hℓ : 1 ≤ ell p q)
    (j : ℕ) (hj : j ≤ ell p q) :
    frontSumAfter (R00.Qp (HV b cs verifier x w c ρ) cs x (P00.w1Cols w c))
        (R00.alpha (HV b cs verifier x w c ρ)) j =
      frontRun (R00.muT (HV b cs verifier x w c ρ)) (R00.fmsg (HV b cs verifier x w c ρ))
        (R00.alpha (HV b cs verifier x w c ρ)) j := by
  have hne := levels_ne hL0
  rw [muT_H b cs verifier x w c ρ hne, fmsg_H b cs verifier x w c ρ hne, Qp_H cs x w c hL0]
  have h0 : frontObsMu (ell p q) c.1 =
      frontSumAfter (Qfront (ell p q) (R00.eps (GV ρ)) (GV ρ).tau (rowTable cs x w .A)
        (rowTable cs x w .B) (rowTable cs x w .C) c.1) (R00.alpha (GV ρ)) 0 := by
    rw [R03.sumQ (ell p q) hℓ, hres_of_sat cs x w hsat, mul_zero, zero_add]
  rw [h0]
  exact (R04.frontRun_eq (R04.front _ _ _ _ _ _ _) _ j hj).symm

theorem R_H (hL0 : Level0Adm (N1 p q) sh.level0) (hsat : cs.Sat x w) (hℓ : 1 ≤ ell p q) :
    frontRun (R00.muT (HV b cs verifier x w c ρ)) (R00.fmsg (HV b cs verifier x w c ρ))
        (R00.alpha (HV b cs verifier x w c ρ)) (ell p q) =
      Qfront (ell p q) (R00.eps (GV ρ)) (GV ρ).tau (rowTable cs x w .A) (rowTable cs x w .B)
        (rowTable cs x w .C) c.1 (R00.alpha (GV ρ)) := by
  rw [← frontClaim_H b cs verifier x w c ρ hL0 hsat hℓ (ell p q) le_rfl, Qp_H cs x w c hL0,
    R00.frontSumAfter_full]
  rfl

end HonestFront

/-! ## 5. Honest `W2`, `λ` and `η` rounds -/

section HonestMid
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
  (verifier : QueryFn F p q sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh)
  (ρ : Chals F p q sh)

theorem W2w_H (hne : sh.levels ≠ []) :
    R00.W2w (HV b cs verifier x w c ρ) = enc b sh.aux.n2 sh.K2 (P00.f2H w c (GV ρ) cs x) := by
  funext y
  simp only [R00.W2w]
  rw [honest_kind b cs verifier x w c ρ (I02.roundKind_commitW2 _ _) _ y.isLt]
  simp only [P00.proverKind, y.isLt, ↓reduceDIte]
  rw [f2H_congr cs x w c (agrC_trunc_G ρ (ell p q + 3 - 1)) (by omega)]

theorem auxOf_f2H (V : R00.TView F p q sh) :
    auxOf sh (P00.f2H w c V cs x) =
      (c.2.1.1, c.2.1.2, c.2.1.1 * c.2.1.2, c.2.1.1 * P00.bAt w V cs x + c.2.1.2 * P00.aAt w V cs x) := by
  rw [P00.f2H, P00.auxOf_f2Of]

theorem gadget_cell (hne : sh.levels ≠ []) (pos : ℕ) (hpos : pos < 2) :
    (HV b cs verifier x w c ρ).cell (ell p q + 4) pos =
      P00.proverKind b cs x w c (GV ρ) .gadget pos := by
  rw [honest_kind b cs verifier x w c ρ (I02.roundKind_gadget _ _) _ hpos]
  have ht := agrC_trunc_G ρ (ell p q + 4 - 1)
  simp only [P00.proverKind, P00.aAt, P00.bAt, alpha_eq ht (by omega),
    ht.1 (ell p q + 3) (by omega) (by omega)]

theorem eta_eq_H (hL0 : Level0Adm (N1 p q) sh.level0) (hsat : cs.Sat x w) (hℓ : 1 ≤ ell p q) :
    (∑ c₀, ∑ i, P00.w1Cols w c c₀ i * sigma1 cs (R00.pub (HV b cs verifier x w c ρ) x) sh.level0 c₀ i) +
      (∑ i, P00.f2H w c (GV ρ) cs x i * sigma2Init (R00.pub (HV b cs verifier x w c ρ) x) sh i) =
      muBatch cs (R00.pub (HV b cs verifier x w c ρ) x) := by
  have hT : (R00.pub (HV b cs verifier x w c ρ) x).T =
      (auxOf sh (P00.f2H w c (GV ρ) cs x)).1 +
        (R00.pub (HV b cs verifier x w c ρ) x).lam * zA cs (R00.pub (HV b cs verifier x w c ρ) x) w :=
    (gadget_cell b cs verifier x w c ρ (levels_ne hL0) 0 (by norm_num)).trans (by rw [auxOf_f2H]; rfl)
  have hU' : (R00.pub (HV b cs verifier x w c ρ) x).U =
      (auxOf sh (P00.f2H w c (GV ρ) cs x)).2.1 +
        (R00.pub (HV b cs verifier x w c ρ) x).lam * zB cs (R00.pub (HV b cs verifier x w c ρ) x) w :=
    (gadget_cell b cs verifier x w c ρ (levels_ne hL0) 1 (by norm_num)).trans (by rw [auxOf_f2H]; rfl)
  exact R07.comp_holds cs sh hL0 (R00.pub (HV b cs verifier x w c ρ) x) w c.1 (P00.padsL0 c)
    (P00.f2H w c (GV ρ) cs x) (by rw [auxOf_f2H]) (by rw [auxOf_f2H]; rfl) hT hU'
    (R_H b cs verifier x w c ρ hL0 hsat hℓ)

end HonestMid

/-! ## 6. Layout, index and fold-linearity facts for the back end -/

section BackFacts
variable {F : Type} [Field F]

theorem stageBase_S (ℓ : ℕ) (sh : Shape) : stageBase ℓ sh sh.S = ℓ + 4 + sh.sumMu + 2 * sh.S := by
  rw [I02.stageBase_eq]
  unfold Shape.S Shape.sumMu
  rw [I02.pre_length]
  omega

theorem roundsOf_eq {p q : ℕ} {sh : Shape} (hne : sh.levels ≠ []) :
    roundsOf p q sh = ell p q + 5 + sh.sumMu + 2 * sh.S := by
  unfold roundsOf; rw [length_schedule _ _ hne]

/-- folding commutes with a linear row functional (the honest word stays an interleaved codeword) -/
theorem foldsN_lin {K : ℕ} (μ : ℕ) (θ : ℕ → F) (gen : Fin K → F) (g : ℕ → F) (cols : ℕ → ℕ → F)
    (hg : ∀ col, col < 2 ^ μ → g col = ∑ i : Fin K, cols col i * gen i) :
    ∀ j, j ≤ μ → ∀ col, col < 2 ^ (μ - j) →
      R00.foldsN μ θ j g col = ∑ i : Fin K, R00.foldsN μ θ j cols col i * gen i := by
  refine IOPKnowledge.Folding.foldsN_rel (fun (a : F) (x : ℕ → F) => a = ∑ i : Fin K, x i.val * gen i) ?_ μ θ (g := g) (h := cols) hg
  intro t a b x y ha hb
  rw [ha, hb]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end BackFacts

/-! ## 7. Honest back end: stage words, fold messages, the stage invariant -/

section HonestBack
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
  (verifier : QueryFn F p q sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh)
  (ρ : Chals F p q sh)

theorem ker_HG (s : ℕ) (hs : s < sh.S) :
    (R00.stageIn (HV b cs verifier x w c ρ) cs b x s).ker = (R00.stageIn (GV ρ) cs b x s).ker :=
  (stageIn_kerσ_congr (agrC_HG b cs verifier x w c ρ _) cs b x s hs.le le_rfl).1

theorem word_H (hne : sh.levels ≠ []) (s : ℕ) (hs : s < sh.S) (y col : ℕ) (hy : y < (sh.levelAt s).n)
    (hc : col < 2 ^ (sh.levelAt s).μ) :
    (R00.stageIn (HV b cs verifier x w c ρ) cs b x s).word y col =
      ∑ i : Fin (sh.levelAt s).K, P00.colsAt w c (HV b cs verifier x w c ρ) s col i *
        b (sh.levelAt s).n (sh.levelAt s).K ⟨y, hy⟩ i := by
  rw [R00.Trace.oracle_eq, HonestWire.oracle_address]
  change M02.cellAt (M02.honestOf (P00.prover b cs) x w c ρ) _ _ = _
  rw [HonestWire.oracle b cs x w ρ c s hs ⟨y, hy⟩ ⟨col, hc⟩]
  change (∑ i : Fin (sh.levelAt s).K, P00.colsAt w c (HonestWire.prior ρ s) s col i * _) = _
  have agree : P00.colsAt w c (HonestWire.prior ρ s) s = P00.colsAt w c (HV b cs verifier x w c ρ) s := by
    cases s with
    | zero => rfl
    | succ s =>
      have e := R00.stageBase_succ (ell p q) sh s (by omega)
      have h := colsAt_congr_m w c (agrC_trunc_G ρ (M02.oracleRound p q sh (s+1)-1)) (s+1)
        (by omega) (by simp only [M02.oracleRound, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; unfold switchIdx; omega)
      exact h.trans (colsAt_congr w c _ (fun _ _ _ _ _ => rfl))
  rw [agree]

theorem fold_cell (hne : sh.levels ≠ []) (s j : ℕ) (hs : s < sh.S) (hj1 : 1 ≤ j)
    (hj : j ≤ (sh.levelAt s).μ) (pos : ℕ) (hpos : pos < 2) :
    (HV b cs verifier x w c ρ).cell (foldIdx (ell p q) sh s j) pos =
      P00.proverKind b cs x w c (GV ρ) (.fold s j) pos := by
  have hb := stageBase_ge (ell p q) sh s
  rw [honest_kind b cs verifier x w c ρ (I02.roundKind_fold _ _ hs hj1 hj) _ hpos]
  simp only [P00.proverKind]
  rw [foldMsgAt_congr b cs x w c (agrC_trunc_G ρ (foldIdx (ell p q) sh s j - 1)) s j hs hj1
    (by unfold foldIdx; omega)]

theorem foldMsg_H (hne : sh.levels ≠ []) (s j : ℕ) (hs : s < sh.S) (hj : j + 1 ≤ (sh.levelAt s).μ) :
    R00.foldMsg (HV b cs verifier x w c ρ) s (j + 1) = P00.foldMsgAt w c (GV ρ) b cs x s (j + 1) := by
  simp [R00.foldMsg, fold_cell b cs verifier x w c ρ hne s (j + 1) hs (by omega) hj 0 (by norm_num),
    fold_cell b cs verifier x w c ρ hne s (j + 1) hs (by omega) hj 1 (by norm_num), P00.proverKind]

theorem foldObs_eq (V : R00.TView F p q sh) (s : ℕ) (hs : s < sh.S) (j : ℕ) :
    P00.foldObs c s j =
      P00.stageObsAt (sh.levelAt s).μ (stageMaskOf sh (P00.f2H w c V cs x) s (sh.levelAt s).μ) j := by
  have hs' : s < sh.levels.length := hs
  unfold P00.foldObs
  rw [dite_eq_left_of_eq_true (eq_true hs'), R00.levelAt_eq_get sh s hs', P00.f2H, P00.stageMaskOf_f2Of sh _ _ _ ⟨s, hs'⟩]

/-- the honest `µ̃_s` is the sum coin of the decoded stage mask -/
theorem stageMu_eq (V : R00.TView F p q sh) (s : ℕ) (hs : s < sh.S) :
    P00.stageMu c s = stageObsMu (sh.levelAt s).μ (stageMaskOf sh (P00.f2H w c V cs x) s (sh.levelAt s).μ) := by
  have hs' : s < sh.levels.length := hs
  unfold P00.stageMu
  rw [dite_eq_left_of_eq_true (eq_true hs'), R00.levelAt_eq_get sh s hs', P00.f2H, P00.stageMaskOf_f2Of sh _ _ _ ⟨s, hs'⟩]

theorem muS_H (s : ℕ) (hs : s < sh.S) : R00.muS (HV b cs verifier x w c ρ) s = P00.stageMu c s := by
  rw [R00.muS, if_pos hs]
  exact honest_kind b cs verifier x w c ρ (I02.roundKind_stageSum _ _ hs) 0 Nat.one_pos

theorem sum_natOf2 (l : LevelShape) (A B : Fin l.m → Fin l.K → F) :
    (∑ bb : Fin (2 ^ l.μ), ∑ i : Fin l.K, R00.natOf2 A bb.val i.val * R00.natOf2 B bb.val i.val) =
      ∑ c₀, ∑ i, A c₀ i * B c₀ i := by
  show (∑ bb : Fin l.m, ∑ i : Fin l.K, R00.natOf2 A bb.val i.val * R00.natOf2 B bb.val i.val) = _
  exact Finset.sum_congr rfl fun bb _ => Finset.sum_congr rfl fun i _ => by
    simp [R00.natOf2, bb.isLt, i.isLt]

/-- the mask-free stage-start identity of the honest run at stage `s`, before the mask-sum round
(`⟨v^{(s)}, k^{(s)}⟩ + ⟨f2, σ2^{(s)}⟩ = run` on `R00.preIn`) -/
def StartAt (s : ℕ) : Prop :=
  (∑ bb : Fin (2 ^ (sh.levelAt s).μ), ∑ i : Fin (sh.levelAt s).K,
      P00.colsAt w c (HV b cs verifier x w c ρ) s bb.val i.val *
        (R00.preIn (HV b cs verifier x w c ρ) cs b x s).ker bb.val i.val) +
    (∑ i, P00.f2H w c (GV ρ) cs x i * (R00.preIn (HV b cs verifier x w c ρ) cs b x s).σ2 i) =
    (R00.preIn (HV b cs verifier x w c ρ) cs b x s).run

/-- the mask-sum round: the honest `µ̃_s` turns the mask-free start into the batched one
(the `M01.stageStart` form on `R00.stageIn`) -/
theorem startBatched (s : ℕ) (hs : s < sh.S) (h : StartAt b cs verifier x w c ρ s) :
    (∑ bb : Fin (2 ^ (sh.levelAt s).μ), ∑ i : Fin (sh.levelAt s).K,
      P00.colsAt w c (HV b cs verifier x w c ρ) s bb.val i.val *
        (R00.stageIn (HV b cs verifier x w c ρ) cs b x s).ker bb.val i.val) +
    (∑ i, P00.f2H w c (GV ρ) cs x i * (R00.stageIn (HV b cs verifier x w c ρ) cs b x s).σ2 i) +
      stageObsMu (sh.levelAt s).μ (stageMaskOf sh (P00.f2H w c (GV ρ) cs x) s (sh.levelAt s).μ) =
    (R00.stageIn (HV b cs verifier x w c ρ) cs b x s).run := by
  unfold StartAt at h
  rw [R00.stageIn_eq]
  simp only [R00.batchStep, mul_left_comm _ (R00.epsS _ s), ← Finset.mul_sum,
    muS_H b cs verifier x w c ρ s hs, stageMu_eq cs x w c (GV ρ) s hs]
  linear_combination R00.epsS (HV b cs verifier x w c ρ) s * h

/-- the honest stage polynomial equals the verifier's running claim after every fold `j` -/
def RunInv (s : ℕ) : Prop :=
  ∀ j r, j + r = (sh.levelAt s).μ →
    PS (sh.levelAt s).μ j r (sh.levelAt s).K
      (fun bb i => R00.foldsN (sh.levelAt s).μ (R00.theta (HV b cs verifier x w c ρ) s) j
        (P00.colsAt w c (HV b cs verifier x w c ρ) s) bb.val i.val)
      (fun bb i => R00.kerAt (HV b cs verifier x w c ρ) (R00.stageIn (HV b cs verifier x w c ρ) cs b x s)
        s j bb.val i.val)
      (stageMaskOf sh (P00.f2H w c (GV ρ) cs x) s (sh.levelAt s).μ)
      (R00.thetaList (HV b cs verifier x w c ρ) s j)
      (∑ i, P00.f2H w c (GV ρ) cs x i * (R00.stageIn (HV b cs verifier x w c ρ) cs b x s).σ2 i) =
    R00.runAt (HV b cs verifier x w c ρ) (R00.stageIn (HV b cs verifier x w c ρ) cs b x s) s j

theorem runInv_of_start (hne : sh.levels ≠ []) (s : ℕ) (hs : s < sh.S)
    (h : StartAt b cs verifier x w c ρ s) : RunInv b cs verifier x w c ρ s := by
  let V := HV b cs verifier x w c ρ
  let st := R00.stageIn V cs b x s
  let L := sh.levelAt s
  let f2 := P00.f2H w c (GV ρ) cs x
  let mask := stageMaskOf sh f2 s L.μ
  let carry := ∑ i, f2 i * st.σ2 i
  let cols (j r : ℕ) (u : Fin (2^r)) (i : Fin L.K) :=
    R00.foldsN L.μ (R00.theta V s) j (P00.colsAt w c V s) u.val i.val
  let ker (j r : ℕ) (u : Fin (2^r)) (i : Fin L.K) := R00.kerAt V st s j u.val i.val
  let residual (j r : ℕ) := PS L.μ j r L.K (cols j r) (ker j r) mask (R00.thetaList V s j) carry
  intro j r width
  symm
  apply IOPKnowledge.HonestRounds.tracks (n := L.μ) (R00.runAt V st s) residual
    (fun i v => foldStep v (R00.foldMsg V s (i.val+1)) (R00.theta V s (i.val+1)))
    ((M01.stageStart_holds _ _ _ _ _ _).trans (startBatched b cs verifier x w c ρ s hs h)).symm
    (fun _ => rfl) _ j r width
  intro i r width
  obtain rfl : r = L.μ - (i.val+1) := by omega
  have agree := colsAt_congr w c (V := GV ρ) (V' := V) s (fun _ _ _ _ _ => rfl)
  rw [show R00.foldMsg V s (i.val+1) = _ from foldMsg_H b cs verifier x w c ρ hne s i hs i.isLt]
  unfold P00.foldMsgAt
  simp only [Nat.add_sub_cancel, agree, foldObs_eq cs x w c (GV ρ) s hs,
    R00.kerAt, ← ker_HG b cs verifier x w c ρ s hs]
  unfold residual
  rw [R00.thetaList_succ]
  exact R04.fold L.μ L.K mask carry i _ width (cols i _) (ker i _) (R00.thetaList V s i)
    (by simp [R00.thetaList]) (R00.theta V s (i.val+1))

theorem startAt_zero (hL0 : Level0Adm (N1 p q) sh.level0) (hsat : cs.Sat x w) (hℓ : 1 ≤ ell p q) :
    StartAt b cs verifier x w c ρ 0 := by
  simp only [StartAt, R00.preIn, R00.start0, P00.colsAt]
  rw [R00.levelAt_zero, sum_natOf2]
  exact eta_eq_H b cs verifier x w c ρ hL0 hsat hℓ

/-- the stage-end identity: the fully folded honest claim is `⟨v', k'⟩ + ⟨f2, σ2^{(s+1)}⟩` -/
theorem end_eq (V : R00.TView F p q sh) (st : R00.StageIn F sh.K2) (s : ℕ) (f2 : Fin sh.K2 → F)
    (g kk : ℕ → ℕ → F) :
    PS (sh.levelAt s).μ (sh.levelAt s).μ 0 (sh.levelAt s).K (fun bb i => g bb.val i.val)
        (fun bb i => kk bb.val i.val) (stageMaskOf sh f2 s (sh.levelAt s).μ)
        (R00.thetaList V s (sh.levelAt s).μ) (∑ i, f2 i * st.σ2 i) =
      (∑ i : Fin (sh.levelAt s).K, g 0 i.val * kk 0 i.val) + ∑ i, f2 i * R00.σ2End V st s i := by
  rw [R00.PS_end, add_assoc, R00.boundary_value M01.maskCoeffEq_holds]
  rfl

theorem FEnd_H (hne : sh.levels ≠ []) (s : ℕ) (hs : s < sh.S) (y : Fin (sh.levelAt s).n) :
    R00.FEnd (HV b cs verifier x w c ρ) (R00.stageIn (HV b cs verifier x w c ρ) cs b x s) (sh.levelAt s) s y =
      ∑ i : Fin (sh.levelAt s).K, R00.foldsN (sh.levelAt s).μ (R00.theta (HV b cs verifier x w c ρ) s)
        (sh.levelAt s).μ (P00.colsAt w c (HV b cs verifier x w c ρ) s) 0 i.val *
          b (sh.levelAt s).n (sh.levelAt s).K y i := by
  unfold R00.FEnd R00.wordAt
  exact foldsN_lin _ _ _ _ _ (fun col hc => word_H b cs verifier x w c ρ hne s hs y.val col y.isLt hc)
    _ le_rfl 0 (by simp)

omit [Fintype F] [DecidableEq F] in
theorem switch_alg {ι κ : Type} [Fintype ι] [Fintype κ] (v k : ι → F) (z : κ → F) (B : κ → ι → F)
    (e : F) :
    (∑ i, v i * (k i + ∑ u, z u * B u i)) + e = (∑ i, v i * k i) + e + ∑ u, z u * ∑ i, v i * B u i := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset κ))]
  simp only [mul_left_comm]
  ring

theorem startAt_succ (hadm : Adm p q sh) (s : ℕ) (hs : s + 1 < sh.S)
    (hrun : RunInv b cs verifier x w c ρ s) : StartAt b cs verifier x w c ρ (s + 1) := by
  have hne : sh.levels ≠ [] := hadm.2.1
  have hstep := F04.stepAdm_of_shape hadm.2 s hs
  have hEnd := hrun (sh.levelAt s).μ 0 (by omega)
  rw [end_eq] at hEnd
  simp only [StartAt, R00.preIn, R00.switchStep, P00.colsAt]
  rw [sum_natOf2, switchKernel, Zook.Char2.Capstone.C09.pairNext_holds _ _ hstep]
  simp only [Zook.Char2.Capstone.C09.placeNextInv_holds _ _ hstep, R00.runEnd, ← hEnd, R00.swChal,
    FEnd_H b cs verifier x w c ρ hne s (by omega), R00.kEnd, R00.kerAt, Bas]
  exact switch_alg _ _ _ _ _

theorem stage_all (hadm : Adm p q sh) (hsat : cs.Sat x w) (hℓ : 1 ≤ ell p q) :
    ∀ s, s < sh.S → RunInv b cs verifier x w c ρ s := by
  intro s hs
  refine runInv_of_start b cs verifier x w c ρ hadm.2.1 s hs ?_
  induction s with
  | zero => exact startAt_zero b cs verifier x w c ρ hadm.2.2.2.2.1 hsat hℓ
  | succ s ih =>
    exact startAt_succ b cs verifier x w c ρ hadm s hs
      (runInv_of_start b cs verifier x w c ρ hadm.2.1 s (by omega) (ih (by omega)))

end HonestBack

/-! ## 8. `ℓ ≥ 1` once `p + q ≥ 2` -/

theorem one_le_ell {p q : ℕ} (h : 2 ≤ p + q) : 1 ≤ ell p q := Nat.clog_pos (by norm_num) (by omega)

end Zook.Char2.Capstone.P02
