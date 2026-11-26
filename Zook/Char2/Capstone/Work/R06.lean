import Zook.Char2.Capstone.Work.R05
import Zook.Char2.Capstone.Work.I01

/-!
# R06 — actual sumcheck round certificates (ε, α_j, fold close case)

Task R06 ("Actual sumcheck RBR certificates"), against the FROZEN `Zook.Char2/Capstone/TargetsRev2.lean`
rev 4 (namespace `G06R2.R06`): `eps` (characteristic-independent), `alpha ℓ j` and
`foldRoot μ j r K` (explicit `[CharP F 2]`), `Target := eps ∧ (∀ ℓ j, alpha ℓ j) ∧ (∀ μ j r K, foldRoot μ j r K)`.

Coin space and freshness. Every challenge (`ε`, `α_j`, `θ`) ranges over ALL of `F` (zero included):
the denominator is `|F|`, never `|F| − 1`. In every statement the polynomial is a function of the
data fixed BEFORE the challenge only — tables `az bz cz`, mask coins `M`, `τ`, the earlier
challenges `α` / `θs` (for `α_j` the coordinate `α j` is overwritten by the fresh `Y`), the
running claim `run`/`μt`, the compressed message `msg`, the stage columns `v k` and hidden constant
`c'` — and the event may adapt to the fresh challenge but forces a root of that polynomial. The
data are ARBITRARY (malicious messages, arbitrary decoded tables/masks), not only honest ones.

Two layers.

1. `Zook.Char2.Capstone.R06.RoundAgreement` (generic, Mathlib + the staged z-lean
   `FiberConditioning` (here: I01's verbatim copy); staged for z-lean at
   `/private/tmp/bizook-swarm/z-lean-work/Upstream/Probability/RoundAgreement.lean`, namespace
   `RoundAgreement`; VERBATIM copy up to the namespace prefix — delete once pinned in z-lean):
   distinct univariate polynomials of `natDegree ≤ d` agree on at most `d` points; the sumcheck
   form "two degree-`≤ d` round functions with DIFFERENT endpoint sums `h(0)+h(1) ≠ g(0)+g(1)`
   agree on at most `d` challenges", with an explicit difference polynomial (`diff_poly`); a line
   with nonzero slope hits a value at most once; ratio and conditional product forms.
2. Zook.Char2 instances (`Zook.Char2.Capstone.R06.*`).
   * ε round (every field): `frontSum0_affine` — `Σ_b Q_ε(b) = ε·res̃(τ) + Σ_b frontMask(b)` is
     AFFINE in `ε` with slope `res̃(τ)`; the prefix-fixed polynomial `epsPoly`
     (`= C res̃(τ) * X + C (Σ mask − μt)`, natDegree ≤ 1, nonzero when `res̃(τ) ≠ 0`);
     `eps_holds : G06R2.R06.eps`; sharpness `prob_eps_eq` (the bound `1/|F|` is attained).
   * α_j rounds (characteristic two): the true round function
     `Y ↦ frontSumAfter Q (α[j ↦ Y]) (j+1)` (R03 `round_poly`, degree ≤ 3) and the verifier's
     reconstruction `frontStep run msg` (R05 `frontStep_poly`, degree ≤ 3) have endpoint sums
     `frontSumAfter Q α j` (R03 `partialSum`) and `run` (R05 `frontStep_endpoints`); the
     prefix-fixed difference polynomial `alphaPoly` (natDegree ≤ 3, nonzero when the claim is
     false); `alpha_holds : G06R2.R06.alpha ℓ j`.
   * fold close case (characteristic two): the next-fold round function
     `θ ↦ PS_{j+1}(foldCols θ v, foldCols θ k, θs ++ [θ])` (R04 `fold_rep`, degree ≤ 2) and
     `foldStep run msg` (R05, degree ≤ 2) have endpoint sums `PS_j` (R04 `fold_partial`) and `run`;
     the prefix-fixed difference polynomial `foldPoly` (natDegree ≤ 2);
     `foldRoot_holds : G06R2.R06.foldRoot μ j r K` (`≤ 2` roots) and `prob_foldRoot_le` (`≤ 2/|F|`).
   * `target : G06R2.R06.Target` (every finite char-2 field); `target_field128` (GF(2^128)).
   * Conditional fixed-prefix forms on I01's contract coin space `T × F × E`
     (`condProb_eps_le`, `condProb_alpha_le`, `condProb_foldRoot_le`): every datum is a function of
     `(history t, e)` (prior coins through the prefix, independent extractor coins) and is passed
     to I01's `condProb_triple_fresh_field_polynomial_le` as the explicit polynomial
     `epsPoly / alphaPoly / foldPoly (data (history t) e)`.

Reuse: Mathlib `Polynomial` (`card_roots'` via I01 `card_fiber_le_natDegree`, `natDegree_*`);
integrated I01 (`FiberConditioning.card_fiber_le_natDegree`, `condRatio_le_of_fiber_card`,
`prob_fiber_eq`, `condProb_triple_fresh_field_polynomial_le`), R03 (`round_poly`, `partialSum`,
`frontSumAfter_add`, `frontSumAfter_zero`, `mleEval_bits`, `sum_eq_mleEval_comm`), R04 (`fold_rep`,
`fold_partial`), R05 (`frontStep_poly`, `foldStep_poly`, `frontStep_endpoints`,
`foldStep_endpoints`). z-lean `SumcheckProtocol.soundness_per_round` / `agreement_set_card_le` are
stated for z-lean's `CMvPolynomial` prover/transcript types (uncompressed messages, no masks); the
frozen targets are function-level and char-2-compressed, so a bridge would cost more than the
Mathlib root count (not imported). No `sorry`, no `axiom`, no `native_decide`.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial
open scoped BigOperators

/-! ## Generic core (Mathlib + staged `FiberConditioning`; staged for z-lean) -/

namespace Zook.Char2.Capstone.R06.RoundAgreement

open Zook.Char2.Capstone.I01.FiberConditioning

variable {F : Type*} [Field F]

/-- Two DISTINCT polynomials of `natDegree ≤ d` agree on at most `d` points of `F` (zero
included); any event forcing agreement has at most `d` elements. -/
theorem card_agree_le [Fintype F] (p q : F[X]) (d : ℕ) (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (hne : p ≠ q) (event : F → Prop) [DecidablePred event]
    (hagree : ∀ Y, event Y → p.eval Y = q.eval Y) :
    (univ.filter event).card ≤ d :=
  (card_fiber_le_natDegree id Function.injective_id (p - q) (sub_ne_zero.mpr hne) event
    fun Y hY => by simp only [id, eval_sub, hagree Y hY, sub_self]).trans
    ((natDegree_sub_le p q).trans (max_le hp hq))

/-- **Difference polynomial of two round functions.** If `h`, `g : F → F` are evaluations of
polynomials of `natDegree ≤ d`, there is ONE polynomial `D` of `natDegree ≤ d` with
`D(Y) = h(Y) − g(Y)` for every `Y`, and `D ≠ 0` as soon as the endpoint sums differ. -/
theorem diff_poly (h g : F → F) (d : ℕ)
    (hh : ∃ p : F[X], p.natDegree ≤ d ∧ ∀ Y, h Y = p.eval Y)
    (hg : ∃ q : F[X], q.natDegree ≤ d ∧ ∀ Y, g Y = q.eval Y) :
    ∃ D : F[X], D.natDegree ≤ d ∧ (∀ Y, D.eval Y = h Y - g Y) ∧
      (h 0 + h 1 ≠ g 0 + g 1 → D ≠ 0) := by
  obtain ⟨p, hp, hpe⟩ := hh
  obtain ⟨q, hq, hqe⟩ := hg
  refine ⟨p - q, (natDegree_sub_le p q).trans (max_le hp hq), fun Y => by
    rw [eval_sub, hpe, hqe], fun hsum hD => hsum ?_⟩
  have hpq : p = q := sub_eq_zero.mp hD
  rw [hpe 0, hpe 1, hqe 0, hqe 1, hpq]

/-- **Round agreement (sumcheck form).** Two round functions of degree `≤ d` with DIFFERENT
endpoint sums `h(0) + h(1) ≠ g(0) + g(1)` agree on at most `d` challenges of `F`. -/
theorem card_agree_le_of_endpoints [Fintype F] (h g : F → F) (d : ℕ)
    (hh : ∃ p : F[X], p.natDegree ≤ d ∧ ∀ Y, h Y = p.eval Y)
    (hg : ∃ q : F[X], q.natDegree ≤ d ∧ ∀ Y, g Y = q.eval Y)
    (hsum : h 0 + h 1 ≠ g 0 + g 1) (event : F → Prop) [DecidablePred event]
    (hagree : ∀ Y, event Y → h Y = g Y) :
    (univ.filter event).card ≤ d := by
  obtain ⟨D, hD, hDe, hDne⟩ := diff_poly h g d hh hg
  exact (card_fiber_le_natDegree id Function.injective_id D (hDne hsum) event
    fun Y hY => by simp only [id, hDe, hagree Y hY, sub_self]).trans hD

/-- Ratio form of `card_agree_le_of_endpoints` (uniform challenge on all of `F`). -/
theorem ratio_agree_le_of_endpoints [Fintype F] (h g : F → F) (d : ℕ)
    (hh : ∃ p : F[X], p.natDegree ≤ d ∧ ∀ Y, h Y = p.eval Y)
    (hg : ∃ q : F[X], q.natDegree ≤ d ∧ ∀ Y, g Y = q.eval Y)
    (hsum : h 0 + h 1 ≠ g 0 + g 1) (event : F → Prop) [DecidablePred event]
    (hagree : ∀ Y, event Y → h Y = g Y) :
    ((univ.filter event).card : ℚ) / Fintype.card F ≤ (d : ℚ) / Fintype.card F :=
  div_le_div_of_nonneg_right
    (by exact_mod_cast card_agree_le_of_endpoints h g d hh hg hsum event hagree)
    (Nat.cast_nonneg _)

/-- **Conditional round agreement** on the uniform product `P × F`. The two round functions
`h p`, `g p` are fixed by the prior coins `p` (never by the fresh challenge); the condition
depends on `p` only; the bad event may adapt to the challenge but forces agreement. -/
theorem condRatio_agree_le_of_endpoints [Fintype F] {P : Type*} [Fintype P] (h g : P → F → F)
    (d : ℕ) (cond : P → Prop) [DecidablePred cond] (bad : P → F → Prop)
    [∀ p Y, Decidable (bad p Y)]
    (hh : ∀ p, cond p → ∃ q : F[X], q.natDegree ≤ d ∧ ∀ Y, h p Y = q.eval Y)
    (hg : ∀ p, cond p → ∃ q : F[X], q.natDegree ≤ d ∧ ∀ Y, g p Y = q.eval Y)
    (hsum : ∀ p, cond p → h p 0 + h p 1 ≠ g p 0 + g p 1)
    (hagree : ∀ p Y, cond p → bad p Y → h p Y = g p Y) :
    ((univ.filter fun z : P × F => bad z.1 z.2 ∧ cond z.1).card : ℚ) /
      (univ.filter fun z : P × F => cond z.1).card ≤ (d : ℚ) / Fintype.card F :=
  condRatio_le_of_fiber_card cond bad d fun p hp =>
    card_agree_le_of_endpoints (h p) (g p) d (hh p hp) (hg p hp) (hsum p hp) (bad p)
      fun Y hY => hagree p Y hp hY

/-- **Line with nonzero slope.** `ε ↦ ε·a + b` with `a ≠ 0` takes the value `c` at most once;
any event forcing that equation has at most one element (the root of `C a * X + C (b − c)`). -/
theorem card_affine_eq_le_one [Fintype F] (a b c : F) (ha : a ≠ 0) (event : F → Prop)
    [DecidablePred event] (hroot : ∀ ε, event ε → ε * a + b = c) :
    (univ.filter event).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  have hx' := hroot x (mem_filter.mp hx).2
  have hy' := hroot y (mem_filter.mp hy).2
  exact mul_right_cancel₀ ha (add_right_cancel (hx'.trans hy'.symm))

end Zook.Char2.Capstone.R06.RoundAgreement

/-! ## Zook.Char2 instances -/

namespace Zook.Char2.Capstone.R06

open IOPContract Zook.Char2.Capstone.I01
open Zook.Char2.Bsm2 G06R2

section Prob
variable {F : Type} [Field F] [Fintype F]

/-- `prob` over a fresh full-field challenge from a fiber count (`prob_fiber_eq`). -/
theorem prob_le_of_card (event : F → Bool) (d : ℕ)
    (h : (univ.filter fun Y => event Y = true).card ≤ d) :
    prob event ≤ (d : ℚ) / Fintype.card F := by
  rw [prob_fiber_eq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

end Prob

/-! ### ε round (every field) -/

section Eps
variable {F : Type} [Field F]

/-- **The ε-round claim is affine in `ε`** (every field, every `ℓ`, every table/mask data):
`Σ_b Q_ε(b) = ε · res̃(τ) + Σ_b frontMask(b)`; the intercept does not depend on `ε`. -/
theorem frontSum0_affine (ℓ : ℕ) (ε : F) (τ α : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) :
    frontSumAfter (Qfront ℓ ε τ az bz cz M) α 0 =
      ε * mleEval (fun b => az b * bz b + cz b) τ + frontSumAfter (frontMask ℓ M) α 0 := by
  have hsplit : Qfront ℓ ε τ az bz cz M =
      fun X => ε * (eqPoly τ X * (mleEval az X * mleEval bz X + mleEval cz X)) +
        frontMask ℓ M X := rfl
  rw [hsplit, R03.frontSumAfter_add,
    R03.frontSumAfter_zero (fun X => ε * (eqPoly τ X * (mleEval az X * mleEval bz X + mleEval cz X)))]
  congr 1
  simp_rw [R03.mleEval_bits]
  rw [← R03.sum_eq_mleEval_comm, Finset.mul_sum]

/-- **The prefix-fixed ε polynomial** `res̃(τ)·X + (Σ_b frontMask(b) − μt)`: a function of the
tables, mask coins, `τ` and the claimed sum `μt` only (all fixed before `ε`). -/
noncomputable def epsPoly (ℓ : ℕ) (τ α : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) (μt : F) : F[X] :=
  C (mleEval (fun b => az b * bz b + cz b) τ) * X + C (frontSumAfter (frontMask ℓ M) α 0 - μt)

theorem epsPoly_eval (ℓ : ℕ) (τ α : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) (μt ε : F) :
    (epsPoly ℓ τ α az bz cz M μt).eval ε = frontSumAfter (Qfront ℓ ε τ az bz cz M) α 0 - μt := by
  rw [frontSum0_affine, epsPoly]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

theorem epsPoly_natDegree_le (ℓ : ℕ) (τ α : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) (μt : F) : (epsPoly ℓ τ α az bz cz M μt).natDegree ≤ 1 :=
  natDegree_linear_le

theorem epsPoly_ne_zero (ℓ : ℕ) (τ α : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) (μt : F) (hres : mleEval (fun b => az b * bz b + cz b) τ ≠ 0) :
    epsPoly ℓ τ α az bz cz M μt ≠ 0 := by
  intro h0
  apply hres
  have := congrArg (fun p : F[X] => p.coeff 1) h0
  simpa [epsPoly, coeff_C] using this

/-- ε-round fiber count: at most ONE `ε` makes the Boolean sum equal the claimed `μt`. -/
theorem card_eps_le [Fintype F] (ℓ : ℕ) (τ α : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) (μt : F) (hres : mleEval (fun b => az b * bz b + cz b) τ ≠ 0)
    (event : F → Prop) [DecidablePred event]
    (hroot : ∀ ε, event ε → frontSumAfter (Qfront ℓ ε τ az bz cz M) α 0 = μt) :
    (univ.filter event).card ≤ 1 :=
  RoundAgreement.card_affine_eq_le_one _ (frontSumAfter (frontMask ℓ M) α 0) μt hres event
    fun ε hε => by rw [← frontSum0_affine]; exact hroot ε hε

/-- **R06.1 (frozen `G06R2.R06.eps`)**: `res̃(τ) ≠ 0 ⇒ Pr_ε[Σ_b Q_ε(b) = μt] ≤ 1/|F|`, `ε`
uniform on all of `F` (every field; the frozen premise `1 ≤ ℓ` is not needed). -/
theorem eps_holds [Fintype F] [DecidableEq F] : G06R2.R06.eps (F := F) := by
  intro ℓ _ τ α az bz cz M μt hres
  have h := prob_le_of_card (fun ε : F => decide (frontSumAfter (Qfront ℓ ε τ az bz cz M) α 0 = μt))
    1 (card_eps_le ℓ τ α az bz cz M μt hres _ fun ε hε => of_decide_eq_true hε)
  simpa using h

/-- **Sharpness of R06.1**: when `res̃(τ) ≠ 0` EXACTLY one `ε` (possibly `0`) hits `μt`, so the
probability is exactly `1/|F|`; the denominator `|F|` (zero challenge counted) cannot be improved. -/
theorem prob_eps_eq [Fintype F] [DecidableEq F] (ℓ : ℕ) (τ α : Fin ℓ → F)
    (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F) (μt : F)
    (hres : mleEval (fun b => az b * bz b + cz b) τ ≠ 0) :
    prob (fun ε : F => decide (frontSumAfter (Qfront ℓ ε τ az bz cz M) α 0 = μt)) =
      1 / (Fintype.card F : ℚ) := by
  rw [prob_fiber_eq]
  have hone : (univ.filter fun ε : F =>
      decide (frontSumAfter (Qfront ℓ ε τ az bz cz M) α 0 = μt) = true).card = 1 := by
    refine Finset.card_eq_one.mpr ⟨(μt - frontSumAfter (frontMask ℓ M) α 0) /
      mleEval (fun b => az b * bz b + cz b) τ, ?_⟩
    ext ε
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_singleton,
      frontSum0_affine, eq_div_iff hres]
    constructor
    · intro h; rw [← h]; ring
    · intro h; rw [← sub_eq_zero] at h ⊢; rw [← h]; ring
  rw [hone, Nat.cast_one]

end Eps

/-! ### α_j rounds (characteristic two) -/

section Alpha
variable {F : Type} [Field F] [CharP F 2]

/-- The true round-`j` function and the verifier's reconstruction of ANY compressed message admit a
single difference polynomial of `natDegree ≤ 3`, nonzero when the running claim is false. -/
theorem alpha_diff_poly (ℓ : ℕ) (j : Fin ℓ) (ε : F) (τ : Fin ℓ → F)
    (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F) (α : Fin ℓ → F) (run : F)
    (msg : FrontMsg F) :
    ∃ D : F[X], D.natDegree ≤ 3 ∧
      (∀ Y, D.eval Y = frontSumAfter (Qfront ℓ ε τ az bz cz M) (Function.update α j Y) (j.val + 1) -
        frontStep run msg Y) ∧
      (frontSumAfter (Qfront ℓ ε τ az bz cz M) α j.val ≠ run → D ≠ 0) := by
  obtain ⟨D, hD, hDe, hDne⟩ := RoundAgreement.diff_poly
    (fun Y => frontSumAfter (Qfront ℓ ε τ az bz cz M) (Function.update α j Y) (j.val + 1))
    (frontStep run msg) 3 (R03.round_poly ℓ ε τ az bz cz M α j) (R05.frontStep_poly run msg)
  refine ⟨D, hD, hDe, fun hne => hDne ?_⟩
  show frontSumAfter _ (Function.update α j 0) (j.val + 1) +
      frontSumAfter _ (Function.update α j 1) (j.val + 1) ≠ frontStep run msg 0 + frontStep run msg 1
  rw [R03.partialSum ℓ _ α j, R05.frontStep_endpoints]
  exact hne

/-- **The prefix-fixed α_j polynomial**: (true round function) − (reconstruction of `msg`), a
function of `ε τ az bz cz M`, the earlier challenges `α` (coordinate `j` is not read), `run` and
the compressed message `msg` only. -/
noncomputable def alphaPoly (ℓ : ℕ) (j : Fin ℓ) (ε : F) (τ : Fin ℓ → F)
    (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F) (α : Fin ℓ → F) (run : F)
    (msg : FrontMsg F) : F[X] :=
  Classical.choose (alpha_diff_poly ℓ j ε τ az bz cz M α run msg)

theorem alphaPoly_natDegree_le (ℓ : ℕ) (j : Fin ℓ) (ε : F) (τ : Fin ℓ → F)
    (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F) (α : Fin ℓ → F) (run : F)
    (msg : FrontMsg F) : (alphaPoly ℓ j ε τ az bz cz M α run msg).natDegree ≤ 3 :=
  (Classical.choose_spec (alpha_diff_poly ℓ j ε τ az bz cz M α run msg)).1

theorem alphaPoly_eval (ℓ : ℕ) (j : Fin ℓ) (ε : F) (τ : Fin ℓ → F)
    (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F) (α : Fin ℓ → F) (run : F)
    (msg : FrontMsg F) (Y : F) :
    (alphaPoly ℓ j ε τ az bz cz M α run msg).eval Y =
      frontSumAfter (Qfront ℓ ε τ az bz cz M) (Function.update α j Y) (j.val + 1) -
        frontStep run msg Y :=
  (Classical.choose_spec (alpha_diff_poly ℓ j ε τ az bz cz M α run msg)).2.1 Y

theorem alphaPoly_ne_zero (ℓ : ℕ) (j : Fin ℓ) (ε : F) (τ : Fin ℓ → F)
    (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F) (α : Fin ℓ → F) (run : F)
    (msg : FrontMsg F) (hne : frontSumAfter (Qfront ℓ ε τ az bz cz M) α j.val ≠ run) :
    alphaPoly ℓ j ε τ az bz cz M α run msg ≠ 0 :=
  (Classical.choose_spec (alpha_diff_poly ℓ j ε τ az bz cz M α run msg)).2.2 hne

/-- α_j-round fiber count: at most THREE challenges `Y` make the true round function agree with
the reconstruction of the sent message, when the running claim is false. -/
theorem card_alpha_le [Fintype F] (ℓ : ℕ) (j : Fin ℓ) (ε : F) (τ : Fin ℓ → F)
    (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F) (α : Fin ℓ → F) (run : F)
    (msg : FrontMsg F) (hne : frontSumAfter (Qfront ℓ ε τ az bz cz M) α j.val ≠ run)
    (event : F → Prop) [DecidablePred event]
    (hagree : ∀ Y, event Y → frontSumAfter (Qfront ℓ ε τ az bz cz M) (Function.update α j Y)
      (j.val + 1) = frontStep run msg Y) :
    (univ.filter event).card ≤ 3 :=
  (FiberConditioning.card_fiber_le_natDegree id Function.injective_id _
    (alphaPoly_ne_zero ℓ j ε τ az bz cz M α run msg hne) event
    fun Y hY => by simp only [id, alphaPoly_eval, hagree Y hY, sub_self]).trans
    (alphaPoly_natDegree_le ℓ j ε τ az bz cz M α run msg)

/-- **R06.2 (frozen `G06R2.R06.alpha ℓ j`)**: a false running claim survives the fresh `α_j`
with probability `≤ 3/|F|`, whatever compressed message was sent (characteristic two). -/
theorem alpha_holds [Fintype F] [DecidableEq F] (ℓ : ℕ) (j : Fin ℓ) :
    G06R2.R06.alpha (F := F) ℓ j := by
  intro ε τ az bz cz M α run msg hne
  have h := prob_le_of_card (fun Y : F => decide (frontSumAfter (Qfront ℓ ε τ az bz cz M)
      (Function.update α j Y) (j.val + 1) = frontStep run msg Y)) 3
    (card_alpha_le ℓ j ε τ az bz cz M α run msg hne _ fun Y hY => of_decide_eq_true hY)
  simpa using h

end Alpha

/-! ### Fold close case (characteristic two) -/

section Fold
variable {F : Type} [Field F] [CharP F 2]

/-- the next-fold round function `θ ↦ PS_{j+1}(foldCols θ v, foldCols θ k, θs ++ [θ])` is a
polynomial of `natDegree ≤ 2` (every malicious `v k M c'`, via R04 `fold_rep`) -/
theorem foldRound_poly (μ j r K : ℕ) (hμ : j + 1 + r = μ) (v k : Fin (2 ^ (r + 1)) → Fin K → F)
    (M : Fin (2 * μ) → F) (θs : List F) (hlen : θs.length = j) (c' : F) :
    ∃ p : F[X], p.natDegree ≤ 2 ∧ ∀ θ,
      PS μ (j + 1) r K (foldCols θ v) (foldCols θ k) M (θs ++ [θ]) c' = p.eval θ := by
  obtain ⟨c1, hc⟩ := R04.fold_rep μ K M c' j r hμ v k θs hlen
  set a := (Zook.Char2.Capstone.P00.foldMsgFn μ K M j r v k θs).1
  set b := (Zook.Char2.Capstone.P00.foldMsgFn μ K M j r v k θs).2
  refine ⟨C a + C c1 * X + C b * X ^ 2, ?_, fun θ => by rw [hc]; simp⟩
  have h1 : (C a : F[X]).natDegree ≤ 2 := by rw [natDegree_C]; omega
  have h2 : (C c1 * X : F[X]).natDegree ≤ 2 :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))
  have h3 : (C b * X ^ 2 : F[X]).natDegree ≤ 2 := natDegree_C_mul_X_pow_le _ _
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le h1 h2) h3

/-- The next-fold round function and the reconstruction of ANY compressed fold message admit a
single difference polynomial of `natDegree ≤ 2`, nonzero when the fold claim `PS_j ≠ run`. -/
theorem fold_diff_poly (μ j r K : ℕ) (hμ : j + 1 + r = μ) (v k : Fin (2 ^ (r + 1)) → Fin K → F)
    (M : Fin (2 * μ) → F) (θs : List F) (hlen : θs.length = j) (c' run : F) (msg : FoldMsg F) :
    ∃ D : F[X], D.natDegree ≤ 2 ∧
      (∀ θ, D.eval θ = PS μ (j + 1) r K (foldCols θ v) (foldCols θ k) M (θs ++ [θ]) c' -
        foldStep run msg θ) ∧
      (PS μ j (r + 1) K v k M θs c' ≠ run → D ≠ 0) := by
  obtain ⟨D, hD, hDe, hDne⟩ := RoundAgreement.diff_poly
    (fun θ => PS μ (j + 1) r K (foldCols θ v) (foldCols θ k) M (θs ++ [θ]) c')
    (foldStep run msg) 2 (foldRound_poly μ j r K hμ v k M θs hlen c') (R05.foldStep_poly run msg)
  refine ⟨D, hD, hDe, fun hne => hDne ?_⟩
  show PS μ (j + 1) r K (foldCols 0 v) (foldCols 0 k) M (θs ++ [0]) c' +
      PS μ (j + 1) r K (foldCols 1 v) (foldCols 1 k) M (θs ++ [1]) c' ≠
        foldStep run msg 0 + foldStep run msg 1
  rw [← R04.fold_partial μ j r K hμ v k M θs hlen c', R05.foldStep_endpoints]
  exact hne

/-- **The prefix-fixed fold polynomial** (next-fold round function − reconstruction of `msg`): a
function of `v k M θs c' run msg` only (all fixed before the fresh `θ`). -/
noncomputable def foldPoly (μ j r K : ℕ) (hμ : j + 1 + r = μ) (v k : Fin (2 ^ (r + 1)) → Fin K → F)
    (M : Fin (2 * μ) → F) (θs : List F) (hlen : θs.length = j) (c' run : F) (msg : FoldMsg F) :
    F[X] :=
  Classical.choose (fold_diff_poly μ j r K hμ v k M θs hlen c' run msg)

theorem foldPoly_natDegree_le (μ j r K : ℕ) (hμ : j + 1 + r = μ)
    (v k : Fin (2 ^ (r + 1)) → Fin K → F) (M : Fin (2 * μ) → F) (θs : List F)
    (hlen : θs.length = j) (c' run : F) (msg : FoldMsg F) :
    (foldPoly μ j r K hμ v k M θs hlen c' run msg).natDegree ≤ 2 :=
  (Classical.choose_spec (fold_diff_poly μ j r K hμ v k M θs hlen c' run msg)).1

theorem foldPoly_eval (μ j r K : ℕ) (hμ : j + 1 + r = μ)
    (v k : Fin (2 ^ (r + 1)) → Fin K → F) (M : Fin (2 * μ) → F) (θs : List F)
    (hlen : θs.length = j) (c' run : F) (msg : FoldMsg F) (θ : F) :
    (foldPoly μ j r K hμ v k M θs hlen c' run msg).eval θ =
      PS μ (j + 1) r K (foldCols θ v) (foldCols θ k) M (θs ++ [θ]) c' - foldStep run msg θ :=
  (Classical.choose_spec (fold_diff_poly μ j r K hμ v k M θs hlen c' run msg)).2.1 θ

theorem foldPoly_ne_zero (μ j r K : ℕ) (hμ : j + 1 + r = μ)
    (v k : Fin (2 ^ (r + 1)) → Fin K → F) (M : Fin (2 * μ) → F) (θs : List F)
    (hlen : θs.length = j) (c' run : F) (msg : FoldMsg F)
    (hne : PS μ j (r + 1) K v k M θs c' ≠ run) :
    foldPoly μ j r K hμ v k M θs hlen c' run msg ≠ 0 :=
  (Classical.choose_spec (fold_diff_poly μ j r K hμ v k M θs hlen c' run msg)).2.2 hne

/-- fold close-case fiber count, any event forcing agreement: at most TWO challenges `θ` -/
theorem card_fold_le [Fintype F] (μ j r K : ℕ) (hμ : j + 1 + r = μ)
    (v k : Fin (2 ^ (r + 1)) → Fin K → F) (M : Fin (2 * μ) → F) (θs : List F)
    (hlen : θs.length = j) (c' run : F) (msg : FoldMsg F)
    (hne : PS μ j (r + 1) K v k M θs c' ≠ run) (event : F → Prop) [DecidablePred event]
    (hagree : ∀ θ, event θ →
      PS μ (j + 1) r K (foldCols θ v) (foldCols θ k) M (θs ++ [θ]) c' = foldStep run msg θ) :
    (univ.filter event).card ≤ 2 :=
  (FiberConditioning.card_fiber_le_natDegree id Function.injective_id _
    (foldPoly_ne_zero μ j r K hμ v k M θs hlen c' run msg hne) event
    fun θ hθ => by simp only [id, foldPoly_eval, hagree θ hθ, sub_self]).trans
    (foldPoly_natDegree_le μ j r K hμ v k M θs hlen c' run msg)

/-- **R06.3 (frozen `G06R2.R06.foldRoot μ j r K`)**: in the fold close case a false claim
`PS_j ≠ run` survives at most TWO fresh challenges `θ` (characteristic two). -/
theorem foldRoot_holds [Fintype F] [DecidableEq F] (μ j r K : ℕ) :
    G06R2.R06.foldRoot (F := F) μ j r K := by
  intro hμ v k M θs c' run msg hlen hne
  exact card_fold_le μ j r K hμ v k M θs hlen c' run msg hne _ fun _ h => h

/-- probability form of the fold close case: `≤ 2/|F|`, `θ` uniform on all of `F` -/
theorem prob_foldRoot_le [Fintype F] [DecidableEq F] (μ j r K : ℕ) (hμ : j + 1 + r = μ)
    (v k : Fin (2 ^ (r + 1)) → Fin K → F) (M : Fin (2 * μ) → F) (θs : List F)
    (hlen : θs.length = j) (c' run : F) (msg : FoldMsg F)
    (hne : PS μ j (r + 1) K v k M θs c' ≠ run) :
    prob (fun θ : F => decide (PS μ (j + 1) r K (foldCols θ v) (foldCols θ k) M (θs ++ [θ]) c' =
      foldStep run msg θ)) ≤ 2 / (Fintype.card F : ℚ) := by
  have h := prob_le_of_card (fun θ : F => decide (PS μ (j + 1) r K (foldCols θ v) (foldCols θ k) M
      (θs ++ [θ]) c' = foldStep run msg θ)) 2
    (card_fold_le μ j r K hμ v k M θs hlen c' run msg hne _ fun _ h => of_decide_eq_true h)
  simpa using h

end Fold

/-! ### The frozen closure -/

/-- **frozen target** `G06R2.R06.Target` (rev 4; every finite field of characteristic two) -/
theorem target {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] :
    G06R2.R06.Target (F := F) :=
  ⟨eps_holds, fun ℓ j => alpha_holds ℓ j, fun μ j r K => foldRoot_holds μ j r K⟩

/-- concrete instance: GF(2^128) -/
theorem target_field128 [DecidableEq Zook.Char2.Capstone.Field128] :
    G06R2.R06.Target (F := Zook.Char2.Capstone.Field128) := target

/-! ### Conditional fixed-prefix forms (I01 contract coin space `T × F × E`)

Prior coins `T` (malicious prover coins; earlier challenges enter through `history`), the FRESH
full-field challenge, independent extractor coins `E`. Every datum is a function `Prefix → E → _`
evaluated at `(history t, e)`, so the polynomial handed to I01 is fixed before the challenge by
type; the condition depends on `(t, e)`; the event may adapt to the challenge but forces a root. -/

section Conditional
variable {F : Type} [Field F] [Fintype F]
variable {T E Prefix : Type} [Fintype T] [Fintype E]

/-- **ε round, conditional form**: `Pr[event | cond] ≤ 1/|F|`. -/
theorem condProb_eps_le (ℓ : ℕ) (history : T → Prefix) (τOf αOf : Prefix → E → Fin ℓ → F)
    (azOf bzOf czOf : Prefix → E → (Fin ℓ → Fin 2) → F) (MOf : Prefix → E → Fin (3 * ℓ + 1) → F)
    (μtOf : Prefix → E → F) (cond : T → E → Bool) (event : T → F → E → Bool)
    (hres : ∀ t e, cond t e = true →
      mleEval (fun b => azOf (history t) e b * bzOf (history t) e b + czOf (history t) e b)
        (τOf (history t) e) ≠ 0)
    (hroot : ∀ t ε e, cond t e = true → event t ε e = true →
      frontSumAfter (Qfront ℓ ε (τOf (history t) e) (azOf (history t) e) (bzOf (history t) e)
        (czOf (history t) e) (MOf (history t) e)) (αOf (history t) e) 0 = μtOf (history t) e) :
    condProb (Ω := T × F × E) (fun ω => event ω.1 ω.2.1 ω.2.2) (fun ω => cond ω.1 ω.2.2) ≤
      1 / (Fintype.card F : ℚ) := by
  have h := condProb_triple_fresh_field_polynomial_le history
    (fun pre e => epsPoly ℓ (τOf pre e) (αOf pre e) (azOf pre e) (bzOf pre e) (czOf pre e)
      (MOf pre e) (μtOf pre e)) cond event 1
    (fun t e hc => epsPoly_ne_zero _ _ _ _ _ _ _ _ (hres t e hc))
    (fun t e _ => epsPoly_natDegree_le _ _ _ _ _ _ _ _)
    (fun t ε e hc hev => by rw [epsPoly_eval, hroot t ε e hc hev, sub_self])
  simpa using h

/-- **α_j round, conditional form** (characteristic two): `Pr[event | cond] ≤ 3/|F|`. -/
theorem condProb_alpha_le [CharP F 2] (ℓ : ℕ) (j : Fin ℓ) (history : T → Prefix)
    (εOf : Prefix → E → F) (τOf αOf : Prefix → E → Fin ℓ → F)
    (azOf bzOf czOf : Prefix → E → (Fin ℓ → Fin 2) → F) (MOf : Prefix → E → Fin (3 * ℓ + 1) → F)
    (runOf : Prefix → E → F) (msgOf : Prefix → E → FrontMsg F)
    (cond : T → E → Bool) (event : T → F → E → Bool)
    (hne : ∀ t e, cond t e = true →
      frontSumAfter (Qfront ℓ (εOf (history t) e) (τOf (history t) e) (azOf (history t) e)
        (bzOf (history t) e) (czOf (history t) e) (MOf (history t) e)) (αOf (history t) e) j.val ≠
          runOf (history t) e)
    (hagree : ∀ t Y e, cond t e = true → event t Y e = true →
      frontSumAfter (Qfront ℓ (εOf (history t) e) (τOf (history t) e) (azOf (history t) e)
        (bzOf (history t) e) (czOf (history t) e) (MOf (history t) e))
          (Function.update (αOf (history t) e) j Y) (j.val + 1) =
        frontStep (runOf (history t) e) (msgOf (history t) e) Y) :
    condProb (Ω := T × F × E) (fun ω => event ω.1 ω.2.1 ω.2.2) (fun ω => cond ω.1 ω.2.2) ≤
      3 / (Fintype.card F : ℚ) := by
  have h := condProb_triple_fresh_field_polynomial_le history
    (fun pre e => alphaPoly ℓ j (εOf pre e) (τOf pre e) (azOf pre e) (bzOf pre e) (czOf pre e)
      (MOf pre e) (αOf pre e) (runOf pre e) (msgOf pre e)) cond event 3
    (fun t e hc => alphaPoly_ne_zero _ _ _ _ _ _ _ _ _ _ _ (hne t e hc))
    (fun t e _ => alphaPoly_natDegree_le _ _ _ _ _ _ _ _ _ _ _)
    (fun t Y e hc hev => by rw [alphaPoly_eval, hagree t Y e hc hev, sub_self])
  simpa using h

/-- **Fold close case, conditional form** (characteristic two): `Pr[event | cond] ≤ 2/|F|`. -/
theorem condProb_foldRoot_le [CharP F 2] (μ j r K : ℕ) (hμ : j + 1 + r = μ) (history : T → Prefix)
    (vOf kOf : Prefix → E → Fin (2 ^ (r + 1)) → Fin K → F) (MOf : Prefix → E → Fin (2 * μ) → F)
    (θsOf : Prefix → E → List F) (hlen : ∀ pre e, (θsOf pre e).length = j)
    (c'Of runOf : Prefix → E → F) (msgOf : Prefix → E → FoldMsg F)
    (cond : T → E → Bool) (event : T → F → E → Bool)
    (hne : ∀ t e, cond t e = true →
      PS μ j (r + 1) K (vOf (history t) e) (kOf (history t) e) (MOf (history t) e)
        (θsOf (history t) e) (c'Of (history t) e) ≠ runOf (history t) e)
    (hagree : ∀ t θ e, cond t e = true → event t θ e = true →
      PS μ (j + 1) r K (foldCols θ (vOf (history t) e)) (foldCols θ (kOf (history t) e))
        (MOf (history t) e) (θsOf (history t) e ++ [θ]) (c'Of (history t) e) =
        foldStep (runOf (history t) e) (msgOf (history t) e) θ) :
    condProb (Ω := T × F × E) (fun ω => event ω.1 ω.2.1 ω.2.2) (fun ω => cond ω.1 ω.2.2) ≤
      2 / (Fintype.card F : ℚ) := by
  have h := condProb_triple_fresh_field_polynomial_le history
    (fun pre e => foldPoly μ j r K hμ (vOf pre e) (kOf pre e) (MOf pre e) (θsOf pre e)
      (hlen pre e) (c'Of pre e) (runOf pre e) (msgOf pre e)) cond event 2
    (fun t e hc => foldPoly_ne_zero _ _ _ _ _ _ _ _ _ _ _ _ _ (hne t e hc))
    (fun t e _ => foldPoly_natDegree_le _ _ _ _ _ _ _ _ _ _ _ _ _)
    (fun t θ e hc hev => by rw [foldPoly_eval, hagree t θ e hc hev, sub_self])
  simpa using h

end Conditional

end Zook.Char2.Capstone.R06
