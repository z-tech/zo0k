import IOPKnowledge.BlockLayout
import Zook.Char2.Capstone.Work.R00
import Zook.Char2.Capstone.Work.I02

/-!
# P00 — finite prover coins and the causal honest prover `P^sm` of `B^sm[Σ]`

Task P00 ("Construct finite coins and causal honest prover"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 3 (slot `G06R2.ProverFn`; targets `G06R2.P00.W1`,
`G06R2.P00.W2`, `G06R2.P00.Target`) and `Zook.Char2/Capstone/InterfacesRev2.lean` (`Coins`, `Rand`,
`len`, `roundKind`, LAY-DP `placeLevel0`/`placeNext`).

Contents.

1. **Coins** (SPEC v3.3 §6): the frozen coin space `Coins F p q sh` (finite and nonempty by
   instance inference). Derived cells (the copies of
   `M_s` in `W2`, `ρ1ρ2`, `σ`, every oracle cell) are functions of these coins, never extra coins.
2. **Total cell helpers** (§2): `wordCell` (row-major `x·m+c` reader of an `n × m` word, `0` off
   range) and its inverse lemma on the `finProdFinEquiv` flattening.
3. **Front messages** (§3, SPEC §4): `frontMsgOf` = the compressed `(c0, c2, c3)` of
   `h_j(Y) = Σ_b Q(α_{<j}, Y, b)`, `Q = ε·eq(τ,·)(ÃB̃ − C̃) + M`, computed explicitly from the
   values of the multilinear factors at `Y = 0, 1` (affine-product expansion, no interpolation:
   valid over every field, `GF(2)` included) plus the challenge-free mask part `frontObserve`
   (A1). `frontMsgsFn` is in the exact shape of R04.front's `msgs` slot; `frontMsgsFn_causal` is
   R04.front's causality conjunct.
4. **Fold messages** (§4, SPEC §5/§7.1): `foldMsgOf` = `(c0, c2)` of the stage polynomial along one
   top-bit fold (inner products of the low halves / of the fold differences) plus the
   challenge-free mask part `stageObserve` (SM3); the hidden constant and the `µ̃·∏X` term only
   touch `c1` and are not sent. `foldMsgFn` is in the exact shape of R04.fold's `msgFn` slot.
5. **`W2` message** (§5, SPEC §3.2): pad-first `f2Of` `(p2 ‖ aux ‖ M_0 ‖ … ‖ M_{S−1})`, the mask
   block of `2μ_s+1` coins placed at `κ2 + maskOffset s` (`maskCell`, `muPre`).
6. **Honest state** (§6): the challenge view `chv ρ` of a challenge PREFIX (R00's `viewOf` with
   empty proof cells, so its `fch`/`tau`/`sw` are R00's definitionally), stage coefficient columns
   `colsAt` (stage 0 = LAY-DP of `(msg1, p_0)`, stage `s+1` = LAY-DP of the folded `v^{(s+1)}` with
   fresh pads `p_{s+1}`), kernels and `σ2` from R00's verifier recomputation `stageIn` (SPEC §7.1
   `k := σ1`, `k := LAY-DP(k' + Σ ζ Bas(Q), zero pads)`, `σ2 := (∏θ)σ2 + coeff(M_s(θ))`).
7. **The prover** (§7): `proverKind` (cells of each round kind; the mask-sum round of level `s`
   sends `stageMu s = µ̃_s`, the sum coin of `M_s`; the fold messages read R00's batched
   `stageIn`, so their data part is the `ε_s`-scaled one) and
   `prover b cs : ProverFn F p q sh` — CAUSAL BY TYPE (round `i+1` sees only `ρ_{≤i}`), total
   (out-of-range rounds are `barrier` strings of length 0; `levels = []` uses zero pads), lengths
   by type (`len p q sh (i+1)`).
8. **Structural lemmas** (§8): `prover_of_kind` (per-kind unfolding) and `chv_take` (prefix
   stability of the challenge view). The frozen `P00.Target` itself is not proved here.

No honest-prover completeness claim is made here (P02/P03). No `sorry`, no `axiom`, no
`native_decide`. No `Prop` field anywhere.
-/

open IOPContract Zook.Char2.Bsm2 G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.P00

/-! ## 2. Total cell helpers -/

section Cells
variable {F : Type} [Zero F]

/-- row-major reader of an `n × m` word: cell `pos` is row `pos / m`, column `pos % m`; `0` off range -/
def wordCell {n m : ℕ} (W : Fin n → Fin m → F) (pos : ℕ) : F :=
  if h : pos / m < n ∧ pos % m < m then W ⟨pos / m, h.1⟩ ⟨pos % m, h.2⟩ else 0

theorem wordCell_flat {n m : ℕ} (W : Fin n → Fin m → F) (y : Fin n) (c : Fin m) :
    wordCell W (c.val + m * y.val) = W y c := by
  have hdiv : (c.val + m * y.val) / m = y.val := by
    rw [Nat.add_mul_div_left _ _ c.pos, Nat.div_eq_of_lt c.isLt, Nat.zero_add]
  have hmod : (c.val + m * y.val) % m = c.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]
  simp [wordCell, hdiv, hmod]

end Cells

/-! ## 3. Front messages (SPEC §4; R04.front shape) -/

section Front
variable {F : Type} [Field F]

/-- the evaluation point of front round `j` (0-based coordinate): `α_i` below `j`, `y` at `j`,
the cube bit `b_i` above (the point `frontSumAfter … (update α j y) (j+1)` evaluates at) -/
def frontPt {ℓ : ℕ} (α : Fin ℓ → F) (j : ℕ) (y : F) (b : Fin ℓ → Fin 2) : Fin ℓ → F :=
  fun i => if i.val < j then α i else if i.val = j then y else ((b i : ℕ) : F)

/-- the live cube points of front round `j`: bits `0..j` are zero (the `frontSumAfter` filter) -/
def frontCubeSum {ℓ : ℕ} (j : ℕ) (g : (Fin ℓ → Fin 2) → F) : F :=
  ∑ b : Fin ℓ → Fin 2, if (∀ i : Fin ℓ, i.val < j + 1 → b i = 0) then g b else 0

/-- transmitted front-mask coefficients `(c0, c2, c3)` of round `j` (A1, challenge-free) -/
def frontObsAt (ℓ : ℕ) (M : Fin (3 * ℓ + 1) → F) (j : ℕ) : F × F × F :=
  if h : j < ℓ then frontObserve ℓ M ⟨j, h⟩ else (0, 0, 0)

/-- **Honest front message** of round `j` (0-based coordinate): the coefficients `(c0, c2, c3)`
of `h_j(Y) = Σ_b Q(α_{<j}, Y, b)`, `Q = ε·eq(τ,·)·(ÃB̃ − C̃) + M` (the local `C` below is `−C̃`).
Each multilinear factor `f ∈ {eq, Ã, B̃, C̃}` is affine in `Y`: `f(Y) = f(0) + Y·(f(1) − f(0))`; the product expansion
gives the coefficients (no interpolation; valid over every field). The mask part is A1's
`frontObserve`. Only `α_i` with `i < j` is read (`frontMsgOf_congr`). -/
def frontMsgOf (ℓ : ℕ) (ε : F) (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) (α : Fin ℓ → F) (j : ℕ) : FrontMsg F :=
  let E : F → (Fin ℓ → Fin 2) → F := fun y b => eqPoly τ (frontPt α j y b)
  let A : F → (Fin ℓ → Fin 2) → F := fun y b => mleEval az (frontPt α j y b)
  let B : F → (Fin ℓ → Fin 2) → F := fun y b => mleEval bz (frontPt α j y b)
  let C : F → (Fin ℓ → Fin 2) → F := fun y b => -mleEval cz (frontPt α j y b)
  (ε * frontCubeSum j (fun b => E 0 b * (A 0 b * B 0 b + C 0 b)) + (frontObsAt ℓ M j).1,
   ε * frontCubeSum j (fun b =>
      (E 1 b - E 0 b) * (A 1 b - A 0 b) * B 0 b + (E 1 b - E 0 b) * A 0 b * (B 1 b - B 0 b) +
        E 0 b * (A 1 b - A 0 b) * (B 1 b - B 0 b) + (E 1 b - E 0 b) * (C 1 b - C 0 b)) +
     (frontObsAt ℓ M j).2.1,
   ε * frontCubeSum j (fun b => (E 1 b - E 0 b) * (A 1 b - A 0 b) * (B 1 b - B 0 b)) +
     (frontObsAt ℓ M j).2.2)

/-- the front message family in the exact shape of R04.front's `msgs` slot -/
def frontMsgsFn (ℓ : ℕ) (ε : F) (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) : (Fin ℓ → F) → Fin ℓ → FrontMsg F :=
  fun α j => frontMsgOf ℓ ε τ az bz cz M α j.val

theorem frontPt_congr {ℓ : ℕ} {α α' : Fin ℓ → F} {j : ℕ} (h : ∀ i : Fin ℓ, i.val < j → α i = α' i)
    (y : F) (b : Fin ℓ → Fin 2) : frontPt α j y b = frontPt α' j y b := by
  aesop (add simp [frontPt])

/-- the front message of round `j` reads only `α_{<j}` -/
theorem frontMsgOf_congr (ℓ : ℕ) (ε : F) (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) {α α' : Fin ℓ → F} {j : ℕ} (h : ∀ i : Fin ℓ, i.val < j → α i = α' i) :
    frontMsgOf ℓ ε τ az bz cz M α j = frontMsgOf ℓ ε τ az bz cz M α' j := by
  simp only [frontMsgOf, frontPt_congr h]

/-- **R04.front causality conjunct** for the honest message family -/
theorem frontMsgsFn_causal (ℓ : ℕ) (ε : F) (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) :
    ∀ (α α' : Fin ℓ → F) (j : Fin ℓ), (∀ i : Fin ℓ, i < j → α i = α' i) →
      frontMsgsFn ℓ ε τ az bz cz M α j = frontMsgsFn ℓ ε τ az bz cz M α' j :=
  fun _ _ _ h => frontMsgOf_congr ℓ ε τ az bz cz M fun i hi => h i hi

end Front

/-! ## 4. Fold messages (SPEC §5, §7.1; R04.fold shape) -/

section Fold
variable {F : Type} [Field F]

/-- low half column `b` of `2^(r+1)` columns -/
def loIdx {r : ℕ} (b : Fin (2 ^ r)) : Fin (2 ^ (r + 1)) :=
  ⟨b.val, by have := b.isLt; rw [pow_succ]; omega⟩

/-- high half column `b + 2^r` (the partner of `b` in the top-bit fold, `foldOnce`) -/
def hiIdx {r : ℕ} (b : Fin (2 ^ r)) : Fin (2 ^ (r + 1)) :=
  ⟨b.val + 2 ^ r, by have := b.isLt; rw [pow_succ]; omega⟩

/-- transmitted stage-mask coefficients `(c0, c2)` of the fold after `j` earlier folds (SM3) -/
def stageObsAt (μ : ℕ) (M : Fin (2 * μ + 1) → F) (j : ℕ) : F × F :=
  if h : j < μ then stageObserve μ M ⟨j, h⟩ else (0, 0)

/-- **Honest fold message** `(c0, c2)` of `h(Y) = PS μ (j+1) r K (foldCols Y v) (foldCols Y k) …`:
column `b` of `foldCols Y v` is `v_lo + Y·(v_hi − v_lo)`, so `⟨·,·⟩` has `Y^0`-coefficient
`Σ ⟨v_lo, k_lo⟩` and `Y^2`-coefficient `Σ ⟨v_hi − v_lo, k_hi − k_lo⟩`; the mask adds `obs`
(SM3); the hidden constant `c'·∏θ·Y` touches only the unsent `c1`. -/
def foldMsgOf {K r : ℕ} (v k : Fin (2 ^ (r + 1)) → Fin K → F) (obs : F × F) : FoldMsg F :=
  ((∑ b : Fin (2 ^ r), ∑ i, v (loIdx b) i * k (loIdx b) i) + obs.1,
   (∑ b : Fin (2 ^ r), ∑ i, (v (hiIdx b) i - v (loIdx b) i) * (k (hiIdx b) i - k (loIdx b) i)) +
     obs.2)

/-- the fold message family in the exact shape of R04.fold's `msgFn` slot (no `θ` is read) -/
def foldMsgFn (μ K : ℕ) (M : Fin (2 * μ + 1) → F) :
    (j r : ℕ) → (Fin (2 ^ (r + 1)) → Fin K → F) → (Fin (2 ^ (r + 1)) → Fin K → F) → List F →
      FoldMsg F :=
  fun j _ v k _ => foldMsgOf v k (stageObsAt μ M j)

end Fold

/-! ## 5. The `W2` message (SPEC §3.2; pad-first) -/

section W2
variable {F : Type} [Field F]

/-- `Σ_{s' < s} (2μ_{s'} + 1)` (so `maskOffset s = 4 + muPre sh s`) -/
def muPre (sh : Shape) (s : ℕ) : ℕ := ((sh.levels.take s).map (fun l => 2 * l.μ + 1)).sum

theorem maskOffset_eq (sh : Shape) (s : ℕ) : sh.maskOffset s = 4 + muPre sh s := rfl

theorem muPre_succ (sh : Shape) (s : ℕ) (h : s < sh.levels.length) :
    muPre sh (s + 1) = muPre sh s + (2 * (sh.levels.get ⟨s, h⟩).μ + 1) :=
  IOPKnowledge.BlockLayout.offset_succ _ _ ⟨s,h⟩

theorem muPre_mono (sh : Shape) {a b : ℕ} (h : a ≤ b) : muPre sh a ≤ muPre sh b :=
  IOPKnowledge.BlockLayout.monotone _ _ h

theorem muPre_length (sh : Shape) : muPre sh sh.levels.length = 2 * sh.sumMu + sh.S := by
  simp only [muPre, List.take_length, Shape.sumMu, Shape.S]
  induction sh.levels with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-- the stage-mask region of `f2` (offset relative to `κ2 + 4`): `M_s` at `[muPre s, muPre (s+1))` -/
def maskCell (sh : Shape) (Ms : (s : Fin sh.levels.length) → Fin (2 * (sh.levels.get s).μ + 1) → F)
    (t : ℕ) : F :=
  ∑ s : Fin sh.levels.length,
    if h : muPre sh s ≤ t ∧ t < muPre sh s + (2 * (sh.levels.get s).μ + 1) then
      Ms s ⟨t - muPre sh s, by omega⟩
    else 0

theorem maskCell_at (sh : Shape) (Ms : (s : Fin sh.levels.length) → Fin (2 * (sh.levels.get s).μ + 1) → F)
    (s : Fin sh.levels.length) (i : Fin (2 * (sh.levels.get s).μ + 1)) :
    maskCell sh Ms (muPre sh s + i.val) = Ms s i :=
  IOPKnowledge.BlockLayout.lookup (fun n => muPre sh n) (fun t => 2 * (sh.levels.get t).μ + 1)
    (fun _ _ h => muPre_mono sh h)
    (fun t => by cases t with | mk t ht => rw [muPre_succ sh t ht]) Ms s i

/-- **`f2 = (p2 ‖ ρ1, ρ2, π, σ ‖ M_0 ‖ … ‖ M_{S−1})`** (pad-first, SPEC §3.2/§3.3) -/
def f2Of (sh : Shape) (p2 : Fin sh.aux.κ2 → F) (aux : F × F × F × F)
    (Ms : (s : Fin sh.levels.length) → Fin (2 * (sh.levels.get s).μ + 1) → F) : Fin sh.K2 → F :=
  fun i =>
    if h : i.val < sh.aux.κ2 then p2 ⟨i.val, h⟩
    else if i.val = sh.aux.κ2 then aux.1
    else if i.val = sh.aux.κ2 + 1 then aux.2.1
    else if i.val = sh.aux.κ2 + 2 then aux.2.2.1
    else if i.val = sh.aux.κ2 + 3 then aux.2.2.2
    else maskCell sh Ms (i.val - (sh.aux.κ2 + 4))

theorem auxOf_f2Of (sh : Shape) (p2 : Fin sh.aux.κ2 → F) (aux : F × F × F × F)
    (Ms : (s : Fin sh.levels.length) → Fin (2 * (sh.levels.get s).μ + 1) → F) :
    auxOf sh (f2Of sh p2 aux Ms) = aux := by
  have hK : sh.aux.κ2 + 3 < sh.K2 := by unfold Shape.K2; omega
  obtain ⟨a1, a2, a3, a4⟩ := aux
  simp only [auxOf, vecD, f2Of]
  simp [show sh.aux.κ2 < sh.K2 by omega, show sh.aux.κ2 + 1 < sh.K2 by omega,
    show sh.aux.κ2 + 2 < sh.K2 by omega, hK]

theorem stageMaskOf_f2Of (sh : Shape) (p2 : Fin sh.aux.κ2 → F) (aux : F × F × F × F)
    (Ms : (s : Fin sh.levels.length) → Fin (2 * (sh.levels.get s).μ + 1) → F) (s : Fin sh.levels.length) :
    stageMaskOf sh (f2Of sh p2 aux Ms) s (sh.levels.get s).μ = Ms s := by
  funext i
  have hi := i.isLt
  have e1 : muPre sh (s + 1) = muPre sh s + (2 * (sh.levels.get s).μ + 1) := muPre_succ sh s.val s.isLt
  have e2 := muPre_mono sh (show s.val + 1 ≤ sh.levels.length by have := s.isLt; omega)
  rw [muPre_length] at e2
  have hlt : sh.aux.κ2 + sh.maskOffset s + i.val < sh.K2 := by
    rw [maskOffset_eq]; unfold Shape.K2; omega
  have hmo := maskOffset_eq sh s
  simp only [stageMaskOf, vecD, hlt, ↓reduceDIte, f2Of]
  rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega),
    show sh.aux.κ2 + sh.maskOffset s + i.val - (sh.aux.κ2 + 4) = muPre sh s + i.val by omega]
  exact maskCell_at sh Ms s i

end W2

/-! ## 6. Honest prover state (SPEC §7.1) -/

section State
variable {F : Type} [Field F] {p q : ℕ} {sh : Shape}

/-- the empty proof prefix (the prover's view carries challenges only) -/
def zeroPf (i : ℕ) : Seq (ProofString (fun _ => F) (len p q sh)) i := fun _ _ => 0

/-- **the challenge view of a prefix** `ρ_1..ρ_i` (R00's `viewOf` with empty cells): rounds
`> i` read as defaults, so every honest message is causal by type and by construction -/
def chv {i : ℕ} (ρ : Seq (Rand F p q sh) i) : R00.TView F p q sh := R00.viewOf (zeroPf i) ρ

/-- level-0 pads at `sh.level0`'s type: the FROZEN `G06R2.P00.pads0` (zero if `levels = []`) -/
def padsL0 (c : Coins F p q sh) : Fin sh.level0.m → Fin sh.level0.κ → F :=
  if h0 : 0 < sh.levels.length then G06R2.P00.pads0 c h0 else fun _ _ => 0

/-- fresh pads `p_s` at `sh.levelAt s`'s type (ℕ-indexed transport, no cast; zero off range) -/
def padsN (c : Coins F p q sh) (s : ℕ) : Fin (sh.levelAt s).m → Fin (sh.levelAt s).κ → F :=
  fun a k => if h : s < sh.levels.length then R00.natOf2 (c.2.2.1 ⟨s, h⟩) a.val k.val else 0

variable (w : Fin q → F) (c : Coins F p q sh) (V : R00.TView F p q sh)

/-- the `W1` coefficient columns: LAY-DP placement of `(msg1, p_0)` by THE frozen `placeLevel0` -/
def w1Cols : Fin sh.level0.m → Fin sh.level0.K → F :=
  placeLevel0 sh.level0 (R07.msg1Of w c.1) (padsL0 c)

/-- stage-`s` coefficient columns `F` of `O_s` (column, coordinate), ℕ-indexed:
stage 0 = `W1`'s columns; stage `s+1` = LAY-DP of the fully folded `v^{(s+1)}` with fresh `p_{s+1}` -/
def colsAt : ℕ → ℕ → ℕ → F
  | 0 => R00.natOf2 (w1Cols w c)
  | s + 1 => R00.natOf2 (placeNext (sh.levelAt s) (sh.levelAt (s + 1))
      (fun i => R00.foldsN (sh.levelAt s).μ (R00.theta V s) (sh.levelAt s).μ (colsAt s) 0 i.val)
      (padsN c (s + 1)))

/-- The encoded columns at a stage use its own padding, earlier pads and public
fold challenges. This describes both the privacy and honest-replay projections. -/
theorem colsAt_local {c c' : Coins F p q sh} {V V' : R00.TView F p q sh} (mask : c.1 = c'.1) :
    ∀ s, (∀ i : Fin sh.levels.length, i.val ≤ s → c.2.2.1 i = c'.2.2.1 i) →
      (∀ t, t < s → ∀ j, 1 ≤ j → j ≤ (sh.levelAt t).μ → R00.theta V t j = R00.theta V' t j) →
      colsAt w c V s = colsAt w c' V' s
  | 0, pads, _ => by
    simp only [colsAt, w1Cols, mask]
    congr 2
    unfold padsL0
    split <;> first | rfl | simp only [G06R2.P00.pads0, pads ⟨0, by assumption⟩ le_rfl]
  | t+1, pads, theta => by
    have prior := colsAt_local mask t (fun i hi => pads i (by omega)) (fun u hu => theta u (by omega))
    have fresh : padsN c (t+1) = padsN c' (t+1) := by
      funext a k
      unfold padsN
      split <;> first | rfl | rw [pads ⟨t+1, by assumption⟩ le_rfl]
    simp only [colsAt, prior, fresh, IOPKnowledge.Folding.foldsN_congr _ _ _ _ _ (theta t (by omega))]

/-- the folded vector `v^{(s+1)}` at the end of stage `s` (column `0` after `μ_s` folds) -/
def vEnd (s : ℕ) : ℕ → F :=
  R00.foldsN (sh.levelAt s).μ (R00.theta V s) (sh.levelAt s).μ (colsAt w c V s) 0

/-- the coefficient columns of `O_s` typed at `sh.levelAt s` -/
def oracleCols (s : ℕ) : Fin (sh.levelAt s).m → Fin (sh.levelAt s).K → F :=
  fun a i => colsAt w c V s a.val i.val

/-- transmitted stage-mask coefficients of fold `(s, j+1)` (zero off range) -/
def foldObs (s j : ℕ) : F × F :=
  if h : s < sh.levels.length then stageObsAt _ (c.2.2.2.1 ⟨s, h⟩) j else (0, 0)

/-- the stage-mask sum `µ̃_s` sent in level `s`'s mask-sum round (zero off range) -/
def stageMu (s : ℕ) : F :=
  if h : s < sh.levels.length then stageObsMu _ (c.2.2.2.1 ⟨s, h⟩) else 0

variable (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)

/-- `a = Ãz(α)` for the statement and witness, `α` from the view -/
def aAt : F := mleEval (rowTable cs x w .A) (R00.alpha V)
/-- `b = B̃z(α)` -/
def bAt : F := mleEval (rowTable cs x w .B) (R00.alpha V)

/-- the honest `W2` message `f2` (SPEC §3.2): `σ = ρ1·b + ρ2·a` -/
def f2H : Fin sh.K2 → F :=
  f2Of sh c.2.2.2.2.1
    (c.2.1.1, c.2.1.2, c.2.1.1 * c.2.1.2, c.2.1.1 * bAt w V cs x + c.2.1.2 * aAt w V cs x) c.2.2.2.1

/-- honest front message of round `j` (0-based coordinate) -/
def frontMsgAt (j : ℕ) : FrontMsg F :=
  frontMsgOf (ell p q) (R00.eps V) V.tau (rowTable cs x w .A) (rowTable cs x w .B)
    (rowTable cs x w .C) c.1 (R00.alpha V) j

/-- honest fold message of fold `(s, j)`, `1 ≤ j ≤ μ_s`: current columns and kernel after `j−1` folds -/
def foldMsgAt (s j : ℕ) : FoldMsg F :=
  foldMsgOf (K := (sh.levelAt s).K) (r := (sh.levelAt s).μ - j)
    (fun bb i => R00.foldsN (sh.levelAt s).μ (R00.theta V s) (j - 1) (colsAt w c V s) bb.val i.val)
    (fun bb i => R00.kerAt V (R00.stageIn V cs b x s) s (j - 1) bb.val i.val)
    (foldObs c s (j - 1))

/-- the last stage's kernel `k'` (R00 recomputation) -/
def kLast : Fin sh.NS → F := R00.kEnd V (R00.stageIn V cs b x (sh.S - 1)) sh.last (sh.S - 1)

/-- `σ2^{(S)}` after the last stage -/
def σ2Last : Fin sh.K2 → F := R00.σ2End V (R00.stageIn V cs b x (sh.S - 1)) (sh.S - 1)

/-- the fully folded last vector `v^{(S)}` -/
def vLast : Fin sh.NS → F := fun i => vEnd w c V (sh.S - 1) i.val

/-- `µ' = ⟨g_a, k'⟩ + ⟨g2, σ2⟩` -/
def muPrimeH : F :=
  (∑ i, c.2.2.2.2.2.1 i * kLast V b cs x i) + ∑ i, c.2.2.2.2.2.2 i * σ2Last V b cs x i

/-- blinder string `G_a ‖ G2 ‖ µ'` -/
def blindCell (pos : ℕ) : F :=
  if h : pos < sh.last.n then enc b sh.last.n sh.last.K c.2.2.2.2.2.1 ⟨pos, h⟩
  else if h2 : pos - sh.last.n < sh.aux.n2 then enc b sh.aux.n2 sh.K2 c.2.2.2.2.2.2 ⟨pos - sh.last.n, h2⟩
  else muPrimeH c V b cs x

/-- terminal string `u_a ‖ u2 = (g_a + γ v^{(S)}) ‖ (g2 + γ f2)` -/
def termCell (pos : ℕ) : F :=
  let γ := V.fch (blindIdx (ell p q) sh)
  if h : pos < sh.NS then c.2.2.2.2.2.1 ⟨pos, h⟩ + γ * vLast w c V ⟨pos, h⟩
  else if h2 : pos - sh.NS < sh.K2 then
    c.2.2.2.2.2.2 ⟨pos - sh.NS, h2⟩ + γ * f2H w c V cs x ⟨pos - sh.NS, h2⟩
  else 0

end State

/-! ## 7. The honest prover -/

section Prover
variable {F : Type} [Field F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
  (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh) (V : R00.TView F p q sh)

/-- the honest cells of a round of kind `k` (SPEC §6 table, §7.1), given the challenge view -/
def proverKind : RoundKind → ℕ → F
  | .commitW1 _ _, pos =>
      wordCell (encInter b sh.level0.n sh.level0.K sh.level0.m (w1Cols w c)) pos
  | .maskSum, _ => frontObsMu (ell p q) c.1
  | .front j, pos =>
      if pos = 0 then (frontMsgAt w c V cs x (j - 1)).1
      else if pos = 1 then (frontMsgAt w c V cs x (j - 1)).2.1
      else (frontMsgAt w c V cs x (j - 1)).2.2
  | .commitW2 _, pos =>
      if h : pos < sh.aux.n2 then enc b sh.aux.n2 sh.K2 (f2H w c V cs x) ⟨pos, h⟩ else 0
  | .stageSum s, _ => stageMu c s
  | .gadget, pos =>
      if pos = 0 then c.2.1.1 + V.fch (ell p q + 3) * aAt w V cs x
      else c.2.1.2 + V.fch (ell p q + 3) * bAt w V cs x
  | .fold s j, pos =>
      if pos = 0 then (foldMsgAt w c V b cs x s j).1 else (foldMsgAt w c V b cs x s j).2
  | .switch s _ _ _, pos =>
      wordCell (encInter b (sh.levelAt (s + 1)).n (sh.levelAt (s + 1)).K (sh.levelAt (s + 1)).m
        (oracleCols w c V (s + 1))) pos
  | .blinders _, pos => blindCell c V b cs x pos
  | .terminal _ _ _ _ _, pos => termCell w c V cs x pos
  | .barrier, _ => 0

/-- **The honest prover `P^sm`** (slot `ProverFn`, producer P00). Round `i+1`'s string is a
function of the statement, witness, coins and the challenge PREFIX `ρ_1..ρ_i` only (causal by
type); its length is `len p q sh (i+1)` by type; total on every round index. -/
def prover : ProverFn F p q sh :=
  fun x w c i ρ pos => proverKind b cs x w c (chv ρ) (roundKind (ell p q) sh (i + 1)) pos.val

end Prover

/-! ## 8. Structural lemmas and the frozen target -/

section Lemmas
variable {F : Type} [Field F] {p q : ℕ} {sh : Shape}

/-- per-kind unfolding: with an I02 kind equation, round `i+1`'s cells are the kind's cells -/
theorem prover_of_kind (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh) {i : ℕ} (ρ : Seq (Rand F p q sh) i)
    {k : RoundKind} (hk : roundKind (ell p q) sh (i + 1) = k) (pos : Fin (len p q sh (i + 1))) :
    prover b cs x w c i ρ pos = proverKind b cs x w c (chv ρ) k pos.val := by
  simp only [prover, hk]

/-- prefix stability of the prover's challenge view -/
theorem chv_take [Fintype F] [DecidableEq F] {i : ℕ} (ρ : Seq (Rand F p q sh) i) (m : ℕ) (hm : m ≤ i) :
    chv (ρ.take m hm) = (chv ρ).trunc m :=
  R00.viewOf_take (zeroPf i) ρ m hm

end Lemmas

end Zook.Char2.Capstone.P00
