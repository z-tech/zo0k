import Zook.Char2.Capstone.Work.R03
import Zook.Char2.Capstone.Work.P00
import IOPKnowledge.RoundCodec

/-!
# R04 — all-round honest prover / sumcheck representation bridge

Task R04 ("All-round prover/sumcheck representation bridge"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 3 (namespace `G06R2.R04`; targets `R04.front`, `R04.fold`,
both with an explicit `[CharP F 2]` binder; there is NO `R04.Target` declaration in rev 3).

The slots of `R04.front` / `R04.fold` are P00's message functions (`Work/P00.lean`:
`frontMsgsFn`, `foldMsgFn`). This file proves, for EVERY round `j` and EVERY challenge prefix
(zero entries included), for arbitrary tables `az bz cz`, arbitrary mask coins `M`, arbitrary
(malicious) stage columns/kernels `v k` and arbitrary hidden constant `c'`, that the explicit
coefficient-form message the prover sends reconstructs — through the verifier's compressed step
`frontStep` / `foldStep` — the TRUE partial-sum polynomial of the frozen `Qfront` / stage
polynomial `PS` at the challenge prefix.

Delivered.

1. **Generic bridge** (§1, any `Q` / any `msgFn`, characteristic two):
   `frontStep_of_rep`, `foldStep_of_rep` (compressed reconstruction from a coefficient
   representation and the endpoint sum), `front_of_rep`, `fold_of_rep` (frozen targets from
   causality + per-round coefficient representation).
2. **Fold partial-sum identity** (§2, characteristic two): `fold_partial`
   `PS_{j}(v) = h(0) + h(1)` with `h(Y) = PS_{j+1}(foldCols Y v, foldCols Y k, θs ++ [Y])`.
3. **Front representation** (§3, characteristic two; mask part via M01 A1): `front_rep` —
   `h_j(Y)` has coefficients `(c0, ·, c2, c3)` = P00's `frontMsgOf`; via affinity of `eq`/MLE factors in one coordinate
   (`Aff`, `aff_eqPoly`, `aff_mleEval`) and M01's A1 (`frontA1_holds`) for the mask part.
4. **Fold representation** (§4): `fold_rep` — P00's `foldMsgOf` gives `(c0, c2)` of the stage
   polynomial (inner-product expansion + M01 SM2/SM3 `sm23_holds` + hidden-constant term).
5. **Frozen targets** (§5): `front : G06R2.R04.front ℓ (Qfront …) (P00.frontMsgsFn …)` and
   `fold : G06R2.R04.fold μ K M c' (P00.foldMsgFn μ K M)`.
6. **All-round acceptance invariant / terminal claim** (§6): `frontRun_eq` — the verifier's
   running value on the honest messages equals the true partial sum after EVERY round;
   `frontSumAfter_full` — after `ℓ` rounds the partial sum is `Q(α)`; `front_terminal` — for the
   honest prover on a satisfied residual (`ε·res̃(τ) = 0`), the front verifier starting from
   `µ̃ = frontObsMu` ends at exactly `Qfront(α)`.

Reuse: Mathlib (`Finset` sums/products, `Nat.testBit`, `CharTwo`); integrated R03
(`partialSum`, `frontSumAfter_add`, `sumQ`), integrated M01 (`frontA1_holds`, `sm23_holds`,
`getD_append_single`, `sum_last_indicator`), P00 (slot producer; message definitions only).
z-lean's sumcheck prover lives over CompPoly `CMvPolynomial`, and its eval-table (VSBW) prover
bridge is proved at round 0 only (`multi_round_correctness` open, `doc/stability.md`); the frozen
targets here are function-level and char-2-compressed, so no z-lean import is used.
No `sorry`, no `axiom`, no `native_decide`.
-/


open Zook.Char2.Bsm2 G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.R04

/-! ## 1. Generic all-round bridge (characteristic two) -/

section Generic
variable {F : Type} [Field F] [CharP F 2]

/-- the frozen compressed cubic step is the generic codec on `(c0; c2, c3)` (characteristic two:
`run - 2 c0 - (c2 + c3) = run + c2 + c3`) -/
theorem frontStep_eq_decode (run : F) (msg : FrontMsg F) (Y : F) :
    frontStep run msg Y = IOPKnowledge.RoundCodec.decode run ⟨msg.1, ![msg.2.1, msg.2.2]⟩ Y := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  simp only [frontStep, IOPKnowledge.RoundCodec.decode, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
  linear_combination ((msg.1 + msg.2.1 + msg.2.2) * Y) * h2

/-- the frozen compressed quadratic step is the generic codec on `(c0; c2)` -/
theorem foldStep_eq_decode (run : F) (msg : FoldMsg F) (Y : F) :
    foldStep run msg Y = IOPKnowledge.RoundCodec.decode run ⟨msg.1, ![msg.2]⟩ Y := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  simp only [foldStep, IOPKnowledge.RoundCodec.decode, Fin.sum_univ_one, Matrix.cons_val_zero,
    Fin.val_zero]
  linear_combination ((msg.1 + msg.2) * Y) * h2

/-- compressed cubic step: from a coefficient representation of `h` and `run = h(0) + h(1)` -/
theorem frontStep_of_rep (run : F) (msg : FrontMsg F) (h : F → F) (c1 : F)
    (hh : ∀ Y, h Y = msg.1 + c1 * Y + msg.2.1 * Y ^ 2 + msg.2.2 * Y ^ 3)
    (hrun : run = h 0 + h 1) (Y : F) : frontStep run msg Y = h Y := by
  rw [frontStep_eq_decode]
  exact IOPKnowledge.RoundCodec.decode_of_rep run _ h c1
    (fun Y => by simp only [hh, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Fin.val_one]; ring) hrun Y

/-- compressed quadratic step: from a coefficient representation of `h` and `run = h(0) + h(1)` -/
theorem foldStep_of_rep (run : F) (msg : FoldMsg F) (h : F → F) (c1 : F)
    (hh : ∀ Y, h Y = msg.1 + c1 * Y + msg.2 * Y ^ 2)
    (hrun : run = h 0 + h 1) (Y : F) : foldStep run msg Y = h Y := by
  rw [foldStep_eq_decode]
  exact IOPKnowledge.RoundCodec.decode_of_rep run _ h c1
    (fun Y => by simp only [hh, Fin.sum_univ_one, Matrix.cons_val_zero, Fin.val_zero])
    hrun Y

/-- **generic front bridge**: causal messages whose `(c0, c2, c3)` are coefficients of the true
round polynomial `h_j(Y) = frontSumAfter Q (α[j ↦ Y]) (j+1)` satisfy the frozen `R04.front` -/
theorem front_of_rep {ℓ : ℕ} (Q : (Fin ℓ → F) → F) (msgs : (Fin ℓ → F) → Fin ℓ → FrontMsg F)
    (hc : ∀ (α α' : Fin ℓ → F) (j : Fin ℓ), (∀ i : Fin ℓ, i < j → α i = α' i) →
      msgs α j = msgs α' j)
    (hrep : ∀ (α : Fin ℓ → F) (j : Fin ℓ), ∃ c1 : F, ∀ Y,
      frontSumAfter Q (Function.update α j Y) (j.val + 1) =
        (msgs α j).1 + c1 * Y + (msgs α j).2.1 * Y ^ 2 + (msgs α j).2.2 * Y ^ 3) :
    G06R2.R04.front ℓ Q msgs := by
  refine ⟨hc, fun α j Y => ?_⟩
  obtain ⟨c1, hh⟩ := hrep α j
  exact frontStep_of_rep _ _ (fun Y => frontSumAfter Q (Function.update α j Y) (j.val + 1)) c1 hh
    (Zook.Char2.Capstone.R03.partialSum ℓ Q α j).symm Y

end Generic

/-! ## 2. The fold partial-sum identity (characteristic two) -/

section FoldPartial
variable {F : Type} [Field F]

open Zook.Char2.Capstone.P00 (loIdx hiIdx)

/-- split a sum over `2^(r+1)` columns into the low and high halves (the `foldOnce` pairing) -/
theorem sum_pow_succ {N : Type*} [AddCommMonoid N] (r : ℕ) (f : Fin (2 ^ (r + 1)) → N) :
    ∑ b, f b = ∑ b : Fin (2 ^ r), f (loIdx b) + ∑ b : Fin (2 ^ r), f (hiIdx b) := by
  have h : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ]; ring
  have hlo : ∀ b : Fin (2 ^ r), (finCongr h) (Fin.castAdd (2 ^ r) b) = loIdx b :=
    fun b => Fin.ext rfl
  have hhi : ∀ b : Fin (2 ^ r), (finCongr h) (Fin.natAdd (2 ^ r) b) = hiIdx b :=
    fun b => Fin.ext (Nat.add_comm _ _)
  rw [← (finCongr h).sum_comp f, Fin.sum_univ_add]
  simp only [hlo, hhi]

/-- column `b` of a top-bit fold: `v_lo + θ·(v_lo + v_hi)` -/
theorem foldCols_apply {V : Type} [Add V] [SMul F V] (θ : F) {r : ℕ} (v : Fin (2 ^ (r + 1)) → V)
    (b : Fin (2 ^ r)) : foldCols θ v b = v (loIdx b) + θ • (v (loIdx b) + v (hiIdx b)) :=
  rfl

theorem foldCols_zero {K r : ℕ} (v : Fin (2 ^ (r + 1)) → Fin K → F) (b : Fin (2 ^ r)) :
    foldCols (0 : F) v b = v (loIdx b) := by
  rw [foldCols_apply, zero_smul, add_zero]

theorem foldCols_one [CharP F 2] {K r : ℕ} (v : Fin (2 ^ (r + 1)) → Fin K → F) (b : Fin (2 ^ r)) :
    foldCols (1 : F) v b = v (hiIdx b) := by
  rw [foldCols_apply, one_smul]
  funext i
  simp only [Pi.add_apply]
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- the `j`-th prefix coordinate after appending the fresh challenge -/
theorem getD_append_at (θs : List F) (Y : F) (j : ℕ) (hlen : θs.length = j) (i : ℕ) (hi : i < j + 1) :
    (θs ++ [Y]).getD i 0 = if i < j then θs.getD i 0 else Y := by
  split_ifs with h
  · exact List.getD_append _ _ _ _ (by omega)
  · have : i = θs.length := by omega
    subst this
    simp [List.getD_eq_getElem?_getD]

theorem stageX_lo {μ j r : ℕ} (hμ : j + 1 + r = μ) (θs : List F) (hlen : θs.length = j)
    (b : Fin (2 ^ r)) : stageX μ j (r + 1) θs (loIdx b) = stageX μ (j + 1) r (θs ++ [0]) b := by
  funext i
  have hi := i.isLt
  unfold stageX
  by_cases h1 : i.val < j
  · rw [ite_eq_left h1, ite_eq_left (show i.val < j + 1 by omega), getD_append_at θs 0 j hlen i.val (by omega), ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : i.val = j
    · rw [ite_eq_left (show i.val < j + 1 by omega), getD_append_at θs 0 j hlen i.val (by omega), ite_eq_right h1]
      have hb : (loIdx b).val.testBit r = false := Nat.testBit_lt_two_pow b.isLt
      have he : j + r - i.val = r := by omega
      simp [he, hb]
    · rw [ite_eq_right (show ¬ i.val < j + 1 by omega)]
      have hb : (loIdx b).val.testBit (j + (r + 1) - 1 - i.val) =
          b.val.testBit (j + 1 + r - 1 - i.val) := by
        rw [show j + (r + 1) - 1 - i.val = j + 1 + r - 1 - i.val by omega]
        rfl
      simp only [hb]

theorem stageX_hi {μ j r : ℕ} (hμ : j + 1 + r = μ) (θs : List F) (hlen : θs.length = j)
    (b : Fin (2 ^ r)) : stageX μ j (r + 1) θs (hiIdx b) = stageX μ (j + 1) r (θs ++ [1]) b := by
  funext i
  have hi := i.isLt
  have hv : (hiIdx b).val = 2 ^ r + b.val := by
    show b.val + 2 ^ r = 2 ^ r + b.val
    omega
  unfold stageX
  by_cases h1 : i.val < j
  · rw [ite_eq_left h1, ite_eq_left (show i.val < j + 1 by omega), getD_append_at θs 1 j hlen i.val (by omega), ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : i.val = j
    · rw [ite_eq_left (show i.val < j + 1 by omega), getD_append_at θs 1 j hlen i.val (by omega), ite_eq_right h1]
      have hb : (hiIdx b).val.testBit r = true := by
        rw [hv, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow b.isLt]
        rfl
      have he : j + r - i.val = r := by omega
      simp [he, hb]
    · rw [ite_eq_right (show ¬ i.val < j + 1 by omega)]
      have hb : (hiIdx b).val.testBit (j + (r + 1) - 1 - i.val) =
          b.val.testBit (j + 1 + r - 1 - i.val) := by
        rw [show j + (r + 1) - 1 - i.val = j + 1 + r - 1 - i.val by omega, hv,
          Nat.testBit_two_pow_add_gt (by omega)]
      simp only [hb]

/-- **fold partial-sum identity** (characteristic two; every malicious `v k M c'`, every `θs`,
zeros included): `PS_{j}(v) = h(0) + h(1)` for the next-fold round function `h` -/
theorem fold_partial [CharP F 2] (μ j r K : ℕ) (hμ : j + 1 + r = μ)
    (v k : Fin (2 ^ (r + 1)) → Fin K → F) (M : Fin (2 * μ) → F) (θs : List F)
    (hlen : θs.length = j) (c' : F) :
    PS μ j (r + 1) K v k M θs c' =
      PS μ (j + 1) r K (foldCols (0 : F) v) (foldCols (0 : F) k) M (θs ++ [0]) c' +
        PS μ (j + 1) r K (foldCols (1 : F) v) (foldCols (1 : F) k) M (θs ++ [1]) c' := by
  unfold PS
  rw [sum_pow_succ r]
  have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
  congr 1 <;> refine Finset.sum_congr rfl fun b _ => ?_
  · rw [foldCols_zero, foldCols_zero, stageX_lo hμ θs hlen b]
    have hb := b.isLt
    have hn : ¬ ((loIdx b).val + 1 = 2 ^ (r + 1)) := by simp only [loIdx]; omega
    simp only [hn, ite_false, mul_zero, zero_mul, add_zero, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
  · rw [foldCols_one, foldCols_one, stageX_hi hμ θs hlen b]
    have hiff : ((hiIdx b).val + 1 = 2 ^ (r + 1)) ↔ (b.val + 1 = 2 ^ r) := by
      simp only [hiIdx]; omega
    simp only [hiff, List.prod_append, List.prod_cons, List.prod_nil, mul_one]

/-- **generic fold bridge**: stage messages whose `(c0, c2)` are coefficients of the true
next-fold round polynomial satisfy the frozen `R04.fold` -/
theorem fold_of_rep [CharP F 2] (μ K : ℕ) (M : Fin (2 * μ) → F) (c' : F)
    (msgFn : (j r : ℕ) → (Fin (2 ^ (r + 1)) → Fin K → F) → (Fin (2 ^ (r + 1)) → Fin K → F) →
      List F → FoldMsg F)
    (hrep : ∀ j r, j + 1 + r = μ → ∀ (v k : Fin (2 ^ (r + 1)) → Fin K → F) (θs : List F),
      θs.length = j → ∃ c1 : F, ∀ Y,
        PS μ (j + 1) r K (foldCols Y v) (foldCols Y k) M (θs ++ [Y]) c' =
          (msgFn j r v k θs).1 + c1 * Y + (msgFn j r v k θs).2 * Y ^ 2) :
    G06R2.R04.fold μ K M c' msgFn := by
  intro j r hμ v k θs hlen Y
  obtain ⟨c1, hh⟩ := hrep j r hμ v k θs hlen
  exact foldStep_of_rep _ _
    (fun Y => PS μ (j + 1) r K (foldCols Y v) (foldCols Y k) M (θs ++ [Y]) c') c1 hh
    (fold_partial μ j r K hμ v k M θs hlen c') Y

end FoldPartial

/-! ## 3. Front representation: P00's `frontMsgOf` are the true coefficients (characteristic two) -/

section FrontRep
variable {F : Type} [Field F]

open Zook.Char2.Capstone.P00 (frontPt frontCubeSum frontObsAt frontMsgOf frontMsgsFn)

/-- `f` is affine in coordinate `j` -/
def Aff {ℓ : ℕ} (f : (Fin ℓ → F) → F) (j : Fin ℓ) : Prop :=
  ∀ (X : Fin ℓ → F) (y : F), f (Function.update X j y) =
    f (Function.update X j 0) + y * (f (Function.update X j 1) - f (Function.update X j 0))

theorem eqPoly_update {ℓ : ℕ} (τ X : Fin ℓ → F) (j : Fin ℓ) (y : F) :
    eqPoly τ (Function.update X j y) = (τ j * y + (1 - τ j) * (1 - y)) *
      ∏ i ∈ Finset.univ.erase j, (τ i * X i + (1 - τ i) * (1 - X i)) := by
  unfold eqPoly
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem aff_eqPoly {ℓ : ℕ} (τ : Fin ℓ → F) (j : Fin ℓ) : Aff (eqPoly τ) j := by
  intro X y
  rw [eqPoly_update, eqPoly_update, eqPoly_update]
  ring

theorem aff_mleEval {ℓ : ℕ} (T : (Fin ℓ → Fin 2) → F) (j : Fin ℓ) : Aff (mleEval T) j := by
  intro X y
  unfold mleEval
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [aff_eqPoly (bitsF b) j X y]
  ring

theorem frontPt_update {ℓ : ℕ} (α : Fin ℓ → F) (j : Fin ℓ) (y : F) (b : Fin ℓ → Fin 2) :
    Function.update (frontPt α j.val 0 b) j y = frontPt α j.val y b := by
  funext i
  by_cases hij : i = j
  · subst hij; simp [frontPt]
  · rw [Function.update_of_ne hij]
    have : i.val ≠ j.val := fun e => hij (Fin.ext e)
    simp [frontPt, this]

/-- a factor affine in coordinate `j`, along the round-`j` line through cube point `b` -/
theorem aff_frontPt {ℓ : ℕ} {f : (Fin ℓ → F) → F} {j : Fin ℓ} (hf : Aff f j) (α : Fin ℓ → F)
    (b : Fin ℓ → Fin 2) (y : F) :
    f (frontPt α j.val y b) =
      f (frontPt α j.val 0 b) + y * (f (frontPt α j.val 1 b) - f (frontPt α j.val 0 b)) := by
  have := hf (frontPt α j.val 0 b) y
  rwa [frontPt_update, frontPt_update, frontPt_update] at this

/-- the round-`j` evaluation point of `frontSumAfter … (α[j ↦ Y]) (j+1)` is P00's `frontPt` -/
theorem frontSumAfter_pt {ℓ : ℕ} (G : (Fin ℓ → F) → F) (α : Fin ℓ → F) (j : Fin ℓ) (Y : F) :
    frontSumAfter G (Function.update α j Y) (j.val + 1) =
      ∑ b : Fin ℓ → Fin 2, if (∀ i : Fin ℓ, i.val < j.val + 1 → b i = 0) then
        G (frontPt α j.val Y b) else 0 := by
  unfold frontSumAfter
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 2
  funext i
  by_cases hij : i = j
  · subst hij; simp [frontPt]
  · have : i.val ≠ j.val := fun e => hij (Fin.ext e)
    rw [Function.update_of_ne hij]
    by_cases hlt : i.val < j.val
    · simp [frontPt, hlt, show i.val < j.val + 1 by omega]
    · simp [frontPt, hlt, this, show ¬ i.val < j.val + 1 by omega]

/-- **front representation** (characteristic two; every `α` incl. zeros, every table/mask): the true
round polynomial `h_j(Y) = Σ_b Qfront(α_{<j}, Y, b)` has coefficients `(c0, c1, c2, c3)` with
`(c0, c2, c3)` = P00's transmitted `frontMsgOf` -/
theorem front_rep [CharP F 2] (ℓ : ℕ) (ε : F) (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) (α : Fin ℓ → F) (j : Fin ℓ) :
    ∃ c1 : F, ∀ Y,
      frontSumAfter (Qfront ℓ ε τ az bz cz M) (Function.update α j Y) (j.val + 1) =
        (frontMsgsFn ℓ ε τ az bz cz M α j).1 + c1 * Y +
          (frontMsgsFn ℓ ε τ az bz cz M α j).2.1 * Y ^ 2 +
          (frontMsgsFn ℓ ε τ az bz cz M α j).2.2 * Y ^ 3 := by
  obtain ⟨cm, hm⟩ := Zook.Char2.Capstone.M01.frontA1_holds ℓ M α j
  -- the four affine factors along the round-`j` line
  set E : F → (Fin ℓ → Fin 2) → F := fun y b => eqPoly τ (frontPt α j.val y b) with hE
  set A : F → (Fin ℓ → Fin 2) → F := fun y b => mleEval az (frontPt α j.val y b) with hA
  set B : F → (Fin ℓ → Fin 2) → F := fun y b => mleEval bz (frontPt α j.val y b) with hB
  set C : F → (Fin ℓ → Fin 2) → F := fun y b => mleEval cz (frontPt α j.val y b) with hC
  set P : (Fin ℓ → Fin 2) → Prop := fun b => ∀ i : Fin ℓ, i.val < j.val + 1 → b i = 0 with hP
  let k1 : (Fin ℓ → Fin 2) → F := fun b =>
    (E 1 b - E 0 b) * (A 0 b * B 0 b + C 0 b) +
      E 0 b * ((A 1 b - A 0 b) * B 0 b + A 0 b * (B 1 b - B 0 b) + (C 1 b - C 0 b))
  refine ⟨ε * (∑ b, if P b then k1 b else 0) + cm, fun Y => ?_⟩
  have hsplit : Qfront ℓ ε τ az bz cz M = fun X =>
      ε * (eqPoly τ X * (mleEval az X * mleEval bz X + mleEval cz X)) + frontMask ℓ M X := rfl
  rw [hsplit, Zook.Char2.Capstone.R03.frontSumAfter_add, hm, frontSumAfter_pt]
  have hobs : frontObsAt ℓ M j.val = frontObserve ℓ M j := by
    simp [frontObsAt, j.isLt]
  simp only [frontMsgsFn, frontMsgOf, frontCubeSum, hobs]
  -- the core part, per cube point
  have hcore : ∀ b : Fin ℓ → Fin 2,
      (if P b then ε * (eqPoly τ (frontPt α j.val Y b) * (mleEval az (frontPt α j.val Y b) *
        mleEval bz (frontPt α j.val Y b) + mleEval cz (frontPt α j.val Y b))) else 0) =
      ε * (if P b then E 0 b * (A 0 b * B 0 b + C 0 b) else 0) +
        Y * (ε * (if P b then k1 b else 0)) +
        Y ^ 2 * (ε * (if P b then (E 1 b - E 0 b) * (A 1 b - A 0 b) * B 0 b +
          (E 1 b - E 0 b) * A 0 b * (B 1 b - B 0 b) + E 0 b * (A 1 b - A 0 b) * (B 1 b - B 0 b) +
          (E 1 b - E 0 b) * (C 1 b - C 0 b) else 0)) +
        Y ^ 3 * (ε * (if P b then (E 1 b - E 0 b) * (A 1 b - A 0 b) * (B 1 b - B 0 b) else 0)) := by
    intro b
    by_cases hb : P b
    · simp only [ite_eq_left hb]
      rw [aff_frontPt (aff_eqPoly τ j) α b Y, aff_frontPt (aff_mleEval az j) α b Y,
        aff_frontPt (aff_mleEval bz j) α b Y, aff_frontPt (aff_mleEval cz j) α b Y]
      simp only [hE, hA, hB, hC, k1]
      ring
    · simp only [ite_eq_right hb, mul_zero, add_zero]
  rw [Finset.sum_congr rfl fun b _ => hcore b]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end FrontRep

/-! ## 4. Fold representation: P00's `foldMsgOf` are the true coefficients -/

section FoldRep
variable {F : Type} [Field F]

open Zook.Char2.Capstone.P00 (loIdx hiIdx stageObsAt foldMsgOf foldMsgFn)

/-- the inner-product part of the next-fold round polynomial is quadratic in `Y` -/
theorem ip_fold {K r : ℕ} (v k : Fin (2 ^ (r + 1)) → Fin K → F) (Y : F) :
    ∑ b : Fin (2 ^ r), ∑ i, foldCols Y v b i * foldCols Y k b i =
      (∑ b : Fin (2 ^ r), ∑ i, v (loIdx b) i * k (loIdx b) i) +
        Y * (∑ b : Fin (2 ^ r), ∑ i, (v (loIdx b) i * (k (loIdx b) i + k (hiIdx b) i) +
          (v (loIdx b) i + v (hiIdx b) i) * k (loIdx b) i)) +
        Y ^ 2 * (∑ b : Fin (2 ^ r), ∑ i,
          (v (loIdx b) i + v (hiIdx b) i) * (k (loIdx b) i + k (hiIdx b) i)) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [foldCols_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **fold representation** (characteristic two; every malicious `v k M c'`, every `θs` incl.
zeros): the true next-fold round polynomial has coefficients `(c0, c1, c2)` with `(c0, c2)` =
P00's transmitted `foldMsgOf` (the hidden constant only touches `c1`) -/
theorem fold_rep [CharP F 2] (μ K : ℕ) (M : Fin (2 * μ) → F) (c' : F) (j r : ℕ)
    (hμ : j + 1 + r = μ) (v k : Fin (2 ^ (r + 1)) → Fin K → F) (θs : List F)
    (hlen : θs.length = j) :
    ∃ c1 : F, ∀ Y,
      PS μ (j + 1) r K (foldCols Y v) (foldCols Y k) M (θs ++ [Y]) c' =
        (foldMsgFn μ K M j r v k θs).1 + c1 * Y + (foldMsgFn μ K M j r v k θs).2 * Y ^ 2 := by
  obtain ⟨cm, hm⟩ := Zook.Char2.Capstone.M01.sm23_holds μ j r hμ M θs hlen
  refine ⟨(∑ b : Fin (2 ^ r), ∑ i, (v (loIdx b) i * (k (loIdx b) i + k (hiIdx b) i) +
      (v (loIdx b) i + v (hiIdx b) i) * k (loIdx b) i)) + cm + c' * θs.prod, fun Y => ?_⟩
  have hobs : stageObsAt μ M j = stageObserve μ M ⟨j, by omega⟩ := by
    simp [stageObsAt, show j < μ by omega]
  unfold PS
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ip_fold, hm]
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one]
  rw [← Finset.mul_sum, Zook.Char2.Capstone.M01.sum_last_indicator r]
  simp only [foldMsgFn, foldMsgOf, hobs]
  ring

end FoldRep

/-! ## 5. The frozen targets for P00's honest message functions -/

section Targets
variable {F : Type} [Field F] [CharP F 2]

/-- **R04.front** (frozen `G06R2.R04.front`, rev 3) for the honest front messages of the chosen
`Qfront`, every table/mask/`ε`/`τ` -/
theorem front (ℓ : ℕ) (ε : F) (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) :
    G06R2.R04.front ℓ (Qfront ℓ ε τ az bz cz M) (Zook.Char2.Capstone.P00.frontMsgsFn ℓ ε τ az bz cz M) :=
  front_of_rep _ _ (Zook.Char2.Capstone.P00.frontMsgsFn_causal ℓ ε τ az bz cz M)
    (front_rep ℓ ε τ az bz cz M)

/-- **R04.fold** (frozen `G06R2.R04.fold`, rev 3) for the honest stage messages, every
`μ K M c'` -/
theorem fold (μ K : ℕ) (M : Fin (2 * μ) → F) (c' : F) :
    G06R2.R04.fold μ K M c' (Zook.Char2.Capstone.P00.foldMsgFn μ K M) :=
  fold_of_rep μ K M c' _ fun j r hμ v k θs hlen => fold_rep μ K M c' j r hμ v k θs hlen

end Targets

/-! ## 6. All-round acceptance invariant and the actual terminal claim -/

section Run
variable {F : Type} [Field F]

/-- after all `ℓ` rounds the partial sum is the polynomial at the challenge point -/
theorem frontSumAfter_full {ℓ : ℕ} (G : (Fin ℓ → F) → F) (α : Fin ℓ → F) :
    frontSumAfter G α ℓ = G α :=
  R00.frontSumAfter_full G α

/-- **all-round invariant**: on messages satisfying `R04.front`, the verifier's running value
after every round `j ≤ ℓ` is the TRUE partial sum at the challenge prefix -/
theorem frontRun_eq [CharP F 2] {ℓ : ℕ} {Q : (Fin ℓ → F) → F}
    {msgs : (Fin ℓ → F) → Fin ℓ → FrontMsg F} (h : G06R2.R04.front ℓ Q msgs) (α : Fin ℓ → F) :
    ∀ j, j ≤ ℓ → frontRun (frontSumAfter Q α 0) (msgs α) α j = frontSumAfter Q α j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hlt : j < ℓ := by omega
    simp only [frontRun, dite_eq_left hlt]
    rw [ih (by omega)]
    have := h.2 α ⟨j, hlt⟩ (α ⟨j, hlt⟩)
    rwa [Function.update_eq_self] at this

/-- **terminal claim** for the honest front prover: on a satisfied residual (`ε·res̃(τ) = 0`),
the front verifier started at `µ̃ = frontObsMu` (the honest `maskSum` message) and fed the honest
messages ends, after all `ℓ ≥ 1` rounds, at exactly `Qfront(α)` — every `α`, zeros included -/
theorem front_terminal [CharP F 2] (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (ε : F) (τ : Fin ℓ → F)
    (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F)
    (hres : ε * mleEval (fun b => az b * bz b + cz b) τ = 0) (α : Fin ℓ → F) :
    frontRun (frontObsMu ℓ M) (Zook.Char2.Capstone.P00.frontMsgsFn ℓ ε τ az bz cz M α) α ℓ =
      Qfront ℓ ε τ az bz cz M α := by
  have h0 : frontObsMu ℓ M = frontSumAfter (Qfront ℓ ε τ az bz cz M) α 0 := by
    rw [Zook.Char2.Capstone.R03.sumQ ℓ hℓ ε τ α az bz cz M, hres, zero_add]
  rw [h0, frontRun_eq (front ℓ ε τ az bz cz M) α ℓ le_rfl, frontSumAfter_full]

end Run

end Zook.Char2.Capstone.R04
