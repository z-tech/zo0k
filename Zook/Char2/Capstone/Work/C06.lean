import Zook.Char2.Capstone.Work.C05
import Zook.Char2.Capstone.Work.C04
import Zook.Char2.Capstone.Work.R06

/-!
# C06 — per-phase fixed-prefix bounds for the CODE rounds (any code family)

Task C06, against the FROZEN `Zook.Char2/Capstone/TargetsRev2.lean` rev 5 (namespace `G06R2.C06`;
the C06 section and every definition it uses are unchanged since rev 4):

`C06.Target sh b ca ca2 :=` (∀ level `s`, fold round `j < μ_s`: `fold b l j (μ−j−1) (ca l 2^(μ−j−1))`)
`∧` (∀ adjacent levels: `switch b l l'`) `∧ gamma b last n2 K2 rad2 (ca last 1) ca2`
`∧ term b last n2 K2 rad2 t2`.

Every frozen child is a FIXED-PREFIX statement: all prior data (oracle words, kernels, decoded
mask coins, earlier challenges `θs`, the claimed fold message, the terminal message `(ua, u2)`,
`γ`) are universally quantified BEFORE the fresh challenge, which is the only bound variable of
the counted/sampled event:

* `fold`  — `#{θ : F | D_{s,j+1}(θ)} ≤ max e 2` given `¬ D_{s,j}` (far case: CA at width `2^r`
            via `C05.foldFar`; close case: U pins the folded message (`C05.foldClose`,
            `C02.unique`) and R06 `foldRoot` gives `≤ 2`). θ ranges over ALL of `F` (zero
            counted); the denominator of the probability form is `|F|`.
* `switch`— `Pr_{(Q,ζ)}[D_{s+1,0}] ≤ (A/n)^t (1 − 1/|F|) + 1/|F|` given `¬ StageEnd`, `Q` with
            replacement (`Fin t → Fin n`), `ζ ∈ F^t` (zeros counted). From `C05.switchNone`
            (undecodable next oracle: probability 0) or `C05.switchAfter_iff_pair` +
            `C05.pair_kernel_split` (the claim is the affine event `a + Σ ζ_u r(Q_u) = 0`) and
            C04 `prob_zeta_eq` / `prob_zeta_le`. Holds in EVERY characteristic (the frozen def
            carries no `CharP`).
* `gamma` — `#{γ : F | C_γ} ≤ max (max ea eb) 1` given `¬ D`: CA(width 1) of either γ code when
            that pair is not jointly close, else `C05.gammaRoot` (`≤ 1`).
* `term`  — `Pr_{(Q,S2)}[TermChecks] ≤ max ((A/n)^t) ((A2/n2)^t2)` given `¬ C_γ`: `C05.termIncl`
            names the failing coordinate (prefix-determined) and C04 `termCoord` evaluates it.

Delivered beyond the frozen target (for S03/S04/I06 consumers):
* `prob_fold_le`, `prob_gamma_le` — the `|F|`-denominator probability forms;
* `condProb_fold_le`, `condProb_switch_le`, `condProb_gamma_le`, `condProb_term_le` — the
  conditional forms on I01's contract coin space `T × Chal × E` (prior coins `T`, fresh challenge,
  independent extractor coins `E`); every prefix datum is a function of `(history t, e)`, so it is
  fixed before the fresh challenge BY TYPE;
* `premises_of_codeHyps` — every code / admissibility premise of the four `C06.Target` conjuncts
  at a `Params` bundle follows from `CodeHyps P.code P.shape ca ca2` (H00's premise; RS producers
  C02/C03) and `P.adm` (F04 `stepAdm`), with the `auxCode` ↔ `codeAt` identification.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

open IOPContract
open Zook.Char2.Bsm2
open G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.C06

/-! ## 0. Small helpers -/

section Helpers

/-- `prob` is monotone in the event (any finite sample space). -/
theorem prob_mono {Ω : Type} [Fintype Ω] {e₁ e₂ : Ω → Bool}
    (h : ∀ ω, e₁ ω = true → e₂ ω = true) : prob e₁ ≤ prob e₂ := by
  unfold prob
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun ω hω => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact h ω hω

/-- an event that never fires has probability zero -/
theorem prob_of_never {Ω : Type} [Fintype Ω] {e : Ω → Bool} (h : ∀ ω, e ω = false) :
    prob e = 0 :=
  (Zook.Char2.Capstone.I00.prob_eq_zero_iff e).mpr h

variable {F : Type} [Field F]

/-- one fold of a `2^(r+1)`-column word is the affine line `lo + θ·(lo + hi)` (frozen `foldCols`,
top bit) -/
theorem foldCols_eq_line {r n : ℕ} (θ : F) (O : Fin n → Fin (2 ^ (r + 1)) → F) (x : Fin n)
    (c : Fin (2 ^ r)) :
    foldCols θ (O x) c = C05.lo O x c + θ * (C05.lo O x c + C05.hi O x c) := rfl

end Helpers

/-! ## 1. Fold round (Theorem F^sm) -/

section Fold
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

open Classical in
/-- **C06.fold** (frozen `G06R2.C06.fold b l j r e`, characteristic two). For every (malformed)
`2^(r+1)`-column oracle `O`, kernel `k`, decoded mask coins `M`, earlier challenges `θs`
(`|θs| = j`), hidden constant `c'`, running value `run` and claimed message `msg`, if the fold
claim `D_{s,j}` is false, at most `max e 2` fresh challenges `θ ∈ F` make `D_{s,j+1}` true.
Premises: U (fold close case) and CA at width `2^r` with count `e` (fold far case). -/
theorem fold_holds [CharP F 2] (b : CodeFam F) (l : LevelShape) (j r e : ℕ) :
    G06R2.C06.fold b l j r e := by
  intro hμ hU hCA O k M θs c' run msg hlen hnot
  by_cases hclose : ∃ V, Close b l.n l.K (2 ^ (r + 1)) l.rad V O
  · -- close case: U pins the folded message, R06 foldRoot counts the roots (≤ 2)
    obtain ⟨V, hV⟩ := hclose
    have hne : PS l.μ j (r + 1) l.K V k M θs c' ≠ run := fun h => hnot ⟨V, hV, h⟩
    have h2 := Zook.Char2.Capstone.R06.foldRoot_holds (F := F) l.μ j r l.K hμ V k M θs c' run msg
      hlen hne
    refine le_trans (Finset.card_le_card fun θ hθ => ?_) (h2.trans (le_max_right _ _))
    rw [Finset.mem_filter] at hθ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨v, hv, hps⟩ := hθ.2
    have hfc := Zook.Char2.Capstone.C05.foldClose_holds b l r V O θ hV
    have hvV : v = foldCols θ V :=
      Zook.Char2.Capstone.C02.unique (levelCode b l) hU (2 ^ r) v (foldCols θ V) _ hv hfc
    rw [hvV] at hps
    exact hps
  · -- far case: (lo, lo + hi) is not jointly close, CA(2^r, e) bounds the closeness set
    have hfar := Zook.Char2.Capstone.C05.foldFar_holds b l r O hclose
    have hca := hCA (C05.lo O) (fun x c => C05.lo O x c + C05.hi O x c) hfar
    refine le_trans (Finset.card_le_card fun θ hθ => ?_) (hca.trans (le_max_left _ _))
    rw [Finset.mem_filter] at hθ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨v, hv, _⟩ := hθ.2
    have hy : (fun x => foldCols θ (O x)) =
        fun x c => C05.lo O x c + θ * (C05.lo O x c + C05.hi O x c) :=
      funext fun x => funext fun c => foldCols_eq_line θ O x c
    rw [hy] at hv
    exact ⟨v, hv⟩

open Classical in
/-- probability form of `fold`: `θ` uniform on ALL of `F` (zero included), bound `max e 2 / |F|` -/
theorem prob_fold_le [CharP F 2] (b : CodeFam F) (l : LevelShape) (j r e : ℕ)
    (hμ : j + 1 + r = l.μ) (hU : (levelCode b l).U) (hCA : (levelCode b l).CA (2 ^ r) e)
    (O : Fin l.n → Fin (2 ^ (r + 1)) → F) (k : Fin (2 ^ (r + 1)) → Fin l.K → F)
    (M : Fin (2 * l.μ) → F) (θs : List F) (c' run : F) (msg : FoldMsg F) (hlen : θs.length = j)
    (hnot : ¬ DClaim b l j (r + 1) O k M θs c' run) :
    prob (fun θ : F => decide (DClaim b l (j + 1) r (fun x => foldCols θ (O x)) (foldCols θ k) M
      (θs ++ [θ]) c' (foldStep run msg θ))) ≤ ((max e 2 : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  refine Zook.Char2.Capstone.R06.prob_le_of_card _ _ (le_trans (Finset.card_le_card fun θ hθ => ?_)
    (fold_holds b l j r e hμ hU hCA O k M θs c' run msg hlen hnot))
  rw [Finset.mem_filter] at hθ ⊢
  exact ⟨hθ.1, of_decide_eq_true hθ.2⟩

end Fold

/-! ## 2. Switch round (Theorem SW with pads) -/

section Switch
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] in
/-- the padded switch claim, for a decodable next oracle, is the affine event
`(⟨mv,k'⟩ + c − run) + Σ_u ζ_u (Enc(mv)(Q_u) − Fs(Q_u)) = 0` with `mv = msgCell l' V` (any
characteristic; `StepAdm` for the LAY-DP kernel pairing) -/
theorem switchAfter_iff_affine (b : CodeFam F) (l l' : LevelShape) (hstep : StepAdm l l')
    (Onext : Fin l'.n → Fin l'.m → F) (V : Fin l'.m → Fin l'.K → F)
    (hdec : decSpec b l'.n l'.K l'.m l'.rad Onext = some V) (k' : Fin l.K → F) (c run : F)
    (Fs : Fin l.n → F) {t : ℕ} (Q : QueryTuple t l.n) (ζ : Fin t → F) :
    SwitchAfter b l l' Onext k' c run Fs Q ζ ↔
      ((∑ i : Fin l.K, msgCell l' V i * k' i) + c - run) +
        ∑ u, ζ u * (enc b l.n l.K (fun i : Fin l.K => msgCell l' V i) (Q u) - Fs (Q u)) = 0 := by
  rw [Zook.Char2.Capstone.C05.switchAfter_iff_pair b l l' hstep Onext V hdec k' c run Fs Q ζ,
    Zook.Char2.Capstone.C05.pair_kernel_split b l (fun i : Fin l.K => msgCell l' V i) k' Q ζ]
  have hs : (∑ u, ζ u * (enc b l.n l.K (fun i : Fin l.K => msgCell l' V i) (Q u) - Fs (Q u))) =
      (∑ u, ζ u * enc b l.n l.K (fun i : Fin l.K => msgCell l' V i) (Q u)) -
        ∑ u, ζ u * Fs (Q u) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hs]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

omit [Fintype F] in
/-- the agreement set of a width-1 message with a word is the zero set of their difference -/
theorem card_zero_eq_agree (b : CodeFam F) (n : ℕ+) (K : ℕ) (mv : Fin K → F) (Fs : Fin n → F) :
    (Finset.univ.filter fun x => enc b n K mv x - Fs x = 0).card =
      (agreeRows b n K 1 (fun _ => mv) (fun x _ => Fs x)).card := by
  unfold agreeRows
  congr 1
  refine Finset.filter_congr fun x _ => ?_
  rw [sub_eq_zero]
  exact ⟨fun h _ => h, fun h => h 0⟩

omit [DecidableEq F] in
/-- the switch bound is nonnegative -/
theorem switchBound_nonneg (A : ℕ) (n : ℕ+) (t : ℕ) :
    0 ≤ ((A : ℚ) / (n : ℕ)) ^ t * (1 - 1 / (Fintype.card F : ℚ)) + 1 / (Fintype.card F : ℚ) := by
  have hq1 : (1 : ℚ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hinv : 1 / (Fintype.card F : ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hq1
  have h0 : 0 ≤ 1 / (Fintype.card F : ℚ) := by positivity
  have hp : 0 ≤ ((A : ℚ) / (n : ℕ)) ^ t := by positivity
  nlinarith

open Classical in
/-- **C06.switch** (frozen `G06R2.C06.switch b l l'`, every characteristic). For every (malformed)
next-level oracle `Onext`, stage-end word `Fs`, kernel `k'`, constant `c` and running value
`run` fixed BEFORE `(Q, ζ)`: if the stage-end claim is false, the padded switch claim holds with
probability `≤ (A/n)^t (1 − 1/|F|) + 1/|F|`, `A = n − rad − 1`, over `Q ∈ (Fin n)^t` (WITH
replacement) and `ζ ∈ F^t` (zero coordinates included). Premises: `StepAdm l l'`, U of `l'`. -/
theorem switch_holds (b : CodeFam F) (l l' : LevelShape) : G06R2.C06.switch b l l' := by
  intro hstep hU Onext Fs k' c run hnot
  rcases hdec : decSpec b l'.n l'.K l'.m l'.rad Onext with _ | V
  · -- undecodable next oracle: the switch claim is false for every (Q, ζ)
    have hfalse : ∀ ω : QueryTuple l.t l.n × (Fin l.t → F),
        ¬ SwitchAfter b l l' Onext k' c run Fs ω.1 ω.2 := fun ω =>
      Zook.Char2.Capstone.C05.switchNone_holds b l l' hU Onext hdec k' c run Fs l.t ω.1 ω.2
    refine le_trans (le_of_eq (prob_of_never fun ω => ?_)) (switchBound_nonneg _ _ _)
    rw [decide_eq_false_iff_not]
    exact hfalse ω
  · -- decodable next oracle `V`: the claim is the affine event `a + Σ_u ζ_u rr(Q_u) = 0`
    set mv : Fin l.K → F := fun i => msgCell l' V i with hmv
    set a : F := (∑ i : Fin l.K, mv i * k' i) + c - run with ha
    set rr : Fin l.n → F := fun x => enc b l.n l.K mv x - Fs x with hrr
    have hev : ∀ ω : QueryTuple l.t l.n × (Fin l.t → F),
        SwitchAfter b l l' Onext k' c run Fs ω.1 ω.2 → a + ∑ i, ω.2 i * rr (ω.1 i) = 0 :=
      fun ω => (switchAfter_iff_affine b l l' hstep Onext V hdec k' c run Fs ω.1 ω.2).mp
    refine le_trans (prob_mono (e₂ := fun ω : QueryTuple l.t l.n × (Fin l.t → F) =>
      decide (a + ∑ i, ω.2 i * rr (ω.1 i) = 0)) fun ω hω =>
        decide_eq_true (hev ω (of_decide_eq_true hω))) ?_
    by_cases hcl : Close b l.n l.K 1 l.rad (fun _ => mv) (fun x _ => Fs x)
    · -- the stage-end word decodes to `mv`, so the false claim is `a ≠ 0`: probability ≤ 1/|F|
      have ha0 : a ≠ 0 := by
        intro h0
        exact hnot ⟨mv, hcl, sub_eq_zero.mp h0⟩
      rw [Zook.Char2.Capstone.C04.prob_zeta_eq, ite_eq_right ha0]
      have hp : 0 ≤ (((Finset.univ.filter fun x => rr x = 0).card : ℚ) / (l.n : ℕ)) ^ l.t := by
        positivity
      have h0 : 0 ≤ 1 / (Fintype.card F : ℚ) := by positivity
      have hq1 : (1 : ℚ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
      have hinv : 1 / (Fintype.card F : ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hq1
      have hA : 0 ≤ ((G06R2.agreeA l.n l.rad : ℚ) / (l.n : ℕ)) ^ l.t := by positivity
      nlinarith
    · -- the stage-end word is far from `Enc(mv)`: at most `A` zeros of `rr`
      have hagr : (agreeRows b l.n l.K 1 (fun _ => mv) (fun x _ => Fs x)).card + l.rad < l.n := by
        by_contra h
        exact hcl ((close_iff_agree _ _ _ _ _ _ _).mpr (by omega))
      have hcard : (Finset.univ.filter fun x => rr x = 0).card ≤ G06R2.agreeA l.n l.rad := by
        rw [hrr, card_zero_eq_agree]
        unfold G06R2.agreeA
        omega
      exact Zook.Char2.Capstone.C04.prob_zeta_le l.t l.n a rr _ hcard

end Switch

/-! ## 3. γ round (Lemma N6′) -/

section Gamma
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

open Classical in
/-- **C06.gamma** (frozen `G06R2.C06.gamma b la n2 K2 rad2 ea eb`, every characteristic). For
every (malformed) `Ga, Fw, G2, W2`, kernels `k', σ2` and claimed `μ', run` fixed BEFORE `γ`: if
the pre-γ claim `D` is false, at most `max (max ea eb) 1` challenges `γ ∈ F` make `C_γ` true.
Premises: U and CA(width 1) of both γ codes. -/
theorem gamma_holds (b : CodeFam F) (la : LevelShape) (n2 : ℕ+) (K2 rad2 ea eb : ℕ) :
    G06R2.C06.gamma b la n2 K2 rad2 ea eb := by
  intro hUa hU2 hCAa hCA2 Ga Fw G2 W2 k' σ2 μ' run hpre
  by_cases hJa : (levelCode b la).JointlyClose 1 (fun x _ => Ga x) (fun x _ => Fw x)
  · by_cases hJ2 : (codeAt b n2 K2 rad2).JointlyClose 1 (fun x _ => G2 x) (fun x _ => W2 x)
    · -- both pairs jointly close: one root (C05.gammaRoot)
      exact (Zook.Char2.Capstone.C05.gammaRoot_holds b la n2 K2 rad2 hUa hU2 Ga Fw G2 W2 k' σ2 μ' run
        hpre hJa hJ2).trans (le_max_right _ _)
    · -- `(G2, W2)` not jointly close: CA(1, eb) of the `W2` code
      have hca := hCA2 (fun x _ => G2 x) (fun x _ => W2 x) hJ2
      refine le_trans (Finset.card_le_card fun γ hγ => ?_)
        (hca.trans ((le_max_right ea eb).trans (le_max_left _ _)))
      rw [Finset.mem_filter] at hγ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨_, v2, _, hv2, _⟩ := hγ.2
      exact ⟨fun _ => v2, hv2⟩
  · -- `(Ga, Fw)` not jointly close: CA(1, ea) of the last level code
    have hca := hCAa (fun x _ => Ga x) (fun x _ => Fw x) hJa
    refine le_trans (Finset.card_le_card fun γ hγ => ?_)
      (hca.trans ((le_max_left ea eb).trans (le_max_left _ _)))
    rw [Finset.mem_filter] at hγ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨va, _, hva, _, _⟩ := hγ.2
    exact ⟨fun _ => va, hva⟩

open Classical in
/-- probability form of `gamma`: `γ` uniform on ALL of `F`, bound `max(ea, eb, 1)/|F|` -/
theorem prob_gamma_le (b : CodeFam F) (la : LevelShape) (n2 : ℕ+) (K2 rad2 ea eb : ℕ)
    (hUa : (levelCode b la).U) (hU2 : (codeAt b n2 K2 rad2).U) (hCAa : (levelCode b la).CA 1 ea)
    (hCA2 : (codeAt b n2 K2 rad2).CA 1 eb) (Ga Fw : Fin la.n → F) (G2 W2 : Fin n2 → F)
    (k' : Fin la.K → F) (σ2 : Fin K2 → F) (μ' run : F)
    (hpre : ¬ GammaPre b la n2 K2 rad2 Fw W2 k' σ2 run) :
    prob (fun γ : F => decide (CGamma b la n2 K2 rad2 Ga Fw G2 W2 k' σ2 μ' γ run)) ≤
      ((max (max ea eb) 1 : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  refine Zook.Char2.Capstone.R06.prob_le_of_card _ _ (le_trans (Finset.card_le_card fun γ hγ => ?_)
    (gamma_holds b la n2 K2 rad2 ea eb hUa hU2 hCAa hCA2 Ga Fw G2 W2 k' σ2 μ' run hpre))
  rw [Finset.mem_filter] at hγ ⊢
  exact ⟨hγ.1, of_decide_eq_true hγ.2⟩

end Gamma

/-! ## 4. Terminal round (TERM) -/

section Term
variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem termBound_nonneg (A : ℕ) (n : ℕ+) (t A2 : ℕ) (n2 : ℕ+) (t2 : ℕ) :
    0 ≤ max (((A : ℚ) / (n : ℕ)) ^ t) (((A2 : ℚ) / (n2 : ℕ)) ^ t2) :=
  le_max_of_le_left (by positivity)

open Classical in
/-- **C06.term** (frozen `G06R2.C06.term b la n2 K2 rad2 t2`, every characteristic, no `Fintype F`).
For every (malformed) word data, `γ`, and transmitted terminal message `(ua, u2)` fixed BEFORE the
spot-check positions: if `C_γ` is false, the terminal checks pass with probability
`≤ max ((A/n)^t, (A2/n2)^t2)` over `(Q, S2) ∈ (Fin n)^t × (Fin n2)^t2` (WITH replacement, one
product coin space). -/
theorem term_holds (b : CodeFam F) (la : LevelShape) (n2 : ℕ+) (K2 rad2 t2 : ℕ) :
    G06R2.C06.term b la n2 K2 rad2 t2 := by
  intro Ga Fw G2 W2 k' σ2 μ' γ run ua u2 hnot
  by_cases hchk : TermStmt.Check (⟨k', σ2, run, μ', γ⟩ : TermStmt F la.K K2) ⟨ua, u2⟩
  · rcases Zook.Char2.Capstone.C05.termIncl_holds b la n2 K2 rad2 Ga Fw G2 W2 k' σ2 μ' γ run ua u2 hnot
      hchk with h1 | h2
    · -- `ua` agrees with `Ga + γ Fw` on fewer than `n − rad` rows: every `Q_i` must hit them
      set D := agreeRows b la.n la.K 1 (fun _ => ua) (fun x _ => Ga x + γ * Fw x) with hD
      have hmono : prob (fun ω : QueryTuple la.t la.n × QueryTuple t2 n2 =>
          decide (TermChecks b la n2 K2 Ga Fw G2 W2 k' σ2 μ' γ run ua u2 ω.1 ω.2)) ≤
          prob (fun ω : QueryTuple la.t la.n × QueryTuple t2 n2 => decide (∀ i, ω.1 i ∈ D)) := by
        refine prob_mono fun ω hω => ?_
        have hT := of_decide_eq_true hω
        refine decide_eq_true fun i => ?_
        rw [hD]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => hT.2.1 i⟩
      rw [(Zook.Char2.Capstone.C04.termCoord la.t la.n t2 n2 D ∅).1] at hmono
      have hcard : D.card ≤ G06R2.agreeA la.n la.rad := by
        unfold G06R2.agreeA; omega
      refine hmono.trans (le_trans ?_ (le_max_left _ _))
      gcongr
    · -- `u2` agrees with `G2 + γ W2` on fewer than `n2 − rad2` rows: every `S2_i` must hit them
      set D2 := agreeRows b n2 K2 1 (fun _ => u2) (fun x _ => G2 x + γ * W2 x) with hD2
      have hmono : prob (fun ω : QueryTuple la.t la.n × QueryTuple t2 n2 =>
          decide (TermChecks b la n2 K2 Ga Fw G2 W2 k' σ2 μ' γ run ua u2 ω.1 ω.2)) ≤
          prob (fun ω : QueryTuple la.t la.n × QueryTuple t2 n2 => decide (∀ i, ω.2 i ∈ D2)) := by
        refine prob_mono fun ω hω => ?_
        have hT := of_decide_eq_true hω
        refine decide_eq_true fun i => ?_
        rw [hD2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => hT.2.2 i⟩
      rw [(Zook.Char2.Capstone.C04.termCoord la.t la.n t2 n2 ∅ D2).2] at hmono
      have hcard : D2.card ≤ G06R2.agreeA n2 rad2 := by
        unfold G06R2.agreeA; omega
      refine hmono.trans (le_trans ?_ (le_max_right _ _))
      gcongr
  · -- the pairing check itself fails: the terminal checks never pass
    refine le_trans (le_of_eq (prob_of_never fun ω => ?_)) (termBound_nonneg _ _ _ _ _ _)
    rw [decide_eq_false_iff_not]
    exact fun hT => hchk hT.1

end Term

/-! ## 5. The frozen closure -/

/-- **the frozen target** `G06R2.C06.Target sh b ca ca2` (every finite field of characteristic
two, every shape, code family and CA counts; the code premises stay INSIDE each conjunct) -/
theorem target {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (sh : Shape)
    (b : CodeFam F) (ca : CACounts) (ca2 : ℕ) : G06R2.C06.Target sh b ca ca2 :=
  ⟨fun s j _ => fold_holds b (sh.levels.get s) j _ _,
   fun s h => switch_holds b (sh.levels.get s) (sh.levels.get ⟨s.val + 1, h⟩),
   gamma_holds b sh.last sh.aux.n2 sh.K2 sh.aux.rad2 (ca sh.last 1) ca2,
   term_holds b sh.last sh.aux.n2 sh.K2 sh.aux.rad2 sh.aux.t2⟩

/-- concrete instance: GF(2^128) -/
theorem target_field128 [DecidableEq Zook.Char2.Capstone.Field128] (sh : Shape)
    (b : CodeFam Zook.Char2.Capstone.Field128) (ca : CACounts) (ca2 : ℕ) :
    G06R2.C06.Target sh b ca ca2 := target sh b ca ca2

/-! ## 6. Premises of the four conjuncts from `CodeHyps` and admissibility -/

section Premises
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] in
/-- U of the `W2` record = U of its pad-free view (`auxCode` and `codeAt` differ only in pads) -/
theorem codeAt_U_iff (cf : CodeFam F) (sh : Shape) :
    (codeAt cf sh.aux.n2 sh.K2 sh.aux.rad2).U ↔ (auxCode cf sh).U := Iff.rfl

/-- CA of the `W2` record = CA of its pad-free view -/
theorem codeAt_CA_iff (cf : CodeFam F) (sh : Shape) (w e : ℕ) :
    (codeAt cf sh.aux.n2 sh.K2 sh.aux.rad2).CA w e ↔ (auxCode cf sh).CA w e := Iff.rfl

/-- the last level of a nonempty shape is one of its levels -/
theorem last_mem {sh : Shape} (hne : sh.levels ≠ []) : sh.last ∈ sh.levels := by
  unfold Shape.last
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
  exact List.getLast_mem hne

/-- **every premise of the four `C06.Target` conjuncts at a `Params` bundle**: fold rounds
(index identity, U, CA at width `2^(μ−j−1)` with count `ca l 2^(μ−j−1)`), switches (`StepAdm`
from `P.adm` via F04, U of the next level), γ (U and CA(1) of the last level code and of the
`W2` code, as `codeAt`). Sources: `CodeHyps` (H00 premise; RS producers C01/C02/C03/C08 via
`RS.discharge`), `P.adm` (G05/F04). -/
theorem premises_of_codeHyps [CharP F 2] {p q : ℕ} (P : Params F p q) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2) :
    (∀ (s : Fin P.shape.levels.length) (j : ℕ), j < (P.shape.levels.get s).μ →
      let l := P.shape.levels.get s
      j + 1 + (l.μ - j - 1) = l.μ ∧ (levelCode P.code l).U ∧
        (levelCode P.code l).CA (2 ^ (l.μ - j - 1)) (ca l (2 ^ (l.μ - j - 1)))) ∧
    (∀ (s : Fin P.shape.levels.length) (h : s.val + 1 < P.shape.levels.length),
      StepAdm (P.shape.levels.get s) (P.shape.levels.get ⟨s.val + 1, h⟩) ∧
        (levelCode P.code (P.shape.levels.get ⟨s.val + 1, h⟩)).U) ∧
    ((levelCode P.code P.shape.last).U ∧
      (codeAt P.code P.shape.aux.n2 P.shape.K2 P.shape.aux.rad2).U ∧
      (levelCode P.code P.shape.last).CA 1 (ca P.shape.last 1) ∧
      (codeAt P.code P.shape.aux.n2 P.shape.K2 P.shape.aux.rad2).CA 1 ca2) := by
  obtain ⟨hlev, hlastCA, _, hauxU, _, hauxCA⟩ := hC
  refine ⟨fun s j hj => ?_, fun s h => ?_, ?_⟩
  · obtain ⟨_, hU, _, hCA⟩ := hlev _ (List.get_mem _ _)
    have hidx : (P.shape.levels.get s).μ - (j + 1) = (P.shape.levels.get s).μ - j - 1 := by omega
    refine ⟨by omega, hU, ?_⟩
    have := hCA j hj
    rw [hidx] at this
    exact this
  · exact ⟨Zook.Char2.Capstone.F04.stepAdm P s h, (hlev _ (List.get_mem _ _)).2.1⟩
  · exact ⟨(hlev _ (last_mem P.adm.2.1)).2.1, hauxU, hlastCA, hauxCA⟩

end Premises

/-! ## 7. Conditional fixed-prefix forms (I01 contract coin space `T × Chal × E`)

Prior coins `T` (malicious prover coins; earlier challenges enter through `history`), the FRESH
challenge of the round, independent extractor coins `E`. Every prefix datum is a function
`Prefix → E → _` evaluated at `(history t, e)`, so it is fixed BEFORE the fresh challenge by type;
the condition may depend on `(t, e)`; the event may adapt to the challenge but must imply the
round's claim. Zero conditioning mass is covered (every bound is `≥ 0`). -/

section Conditional
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {T E Prefix : Type} [Fintype T] [Fintype E]

/-- **fold, conditional form** (characteristic two): `Pr[event | cond] ≤ max e 2 / |F|`. -/
theorem condProb_fold_le [CharP F 2] (b : CodeFam F) (l : LevelShape) (j r e : ℕ)
    (hμ : j + 1 + r = l.μ) (hU : (levelCode b l).U) (hCA : (levelCode b l).CA (2 ^ r) e)
    (history : T → Prefix) (OOf : Prefix → E → Fin l.n → Fin (2 ^ (r + 1)) → F)
    (kOf : Prefix → E → Fin (2 ^ (r + 1)) → Fin l.K → F) (MOf : Prefix → E → Fin (2 * l.μ) → F)
    (θsOf : Prefix → E → List F) (hlen : ∀ pre ex, (θsOf pre ex).length = j)
    (c'Of runOf : Prefix → E → F) (msgOf : Prefix → E → FoldMsg F)
    (cond : T → E → Bool) (event : T → F → E → Bool)
    (hnot : ∀ t ex, cond t ex = true →
      ¬ DClaim b l j (r + 1) (OOf (history t) ex) (kOf (history t) ex) (MOf (history t) ex)
        (θsOf (history t) ex) (c'Of (history t) ex) (runOf (history t) ex))
    (hflip : ∀ t θ ex, cond t ex = true → event t θ ex = true →
      DClaim b l (j + 1) r (fun x => foldCols θ (OOf (history t) ex x))
        (foldCols θ (kOf (history t) ex)) (MOf (history t) ex) (θsOf (history t) ex ++ [θ])
        (c'Of (history t) ex) (foldStep (runOf (history t) ex) (msgOf (history t) ex) θ)) :
    condProb (Ω := T × F × E) (fun ω => event ω.1 ω.2.1 ω.2.2) (fun ω => cond ω.1 ω.2.2) ≤
      ((max e 2 : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  classical
  refine Zook.Char2.Capstone.I01.condProb_triple_le_of_fiber cond event (by positivity)
    fun t ex hc => le_trans (prob_mono fun θ hθ => decide_eq_true (hflip t θ ex hc hθ)) ?_
  exact prob_fold_le b l j r e hμ hU hCA _ _ _ _ _ _ _ (hlen _ _) (hnot t ex hc)

/-- **switch, conditional form** (every characteristic): queries WITH replacement and `ζ ∈ F^t`
fresh after the prefix; `Pr[event | cond] ≤ (A/n)^t (1 − 1/|F|) + 1/|F|`. -/
theorem condProb_switch_le (b : CodeFam F) (l l' : LevelShape) (hstep : StepAdm l l')
    (hU : (levelCode b l').U) (history : T → Prefix)
    (OnextOf : Prefix → E → Fin l'.n → Fin l'.m → F) (FsOf : Prefix → E → Fin l.n → F)
    (k'Of : Prefix → E → Fin l.K → F) (cOf runOf : Prefix → E → F) (cond : T → E → Bool)
    (event : T → (QueryTuple l.t l.n × (Fin l.t → F)) → E → Bool)
    (hnot : ∀ t ex, cond t ex = true →
      ¬ StageEnd b l (FsOf (history t) ex) (k'Of (history t) ex) (cOf (history t) ex)
        (runOf (history t) ex))
    (hflip : ∀ t ω ex, cond t ex = true → event t ω ex = true →
      SwitchAfter b l l' (OnextOf (history t) ex) (k'Of (history t) ex) (cOf (history t) ex)
        (runOf (history t) ex) (FsOf (history t) ex) ω.1 ω.2) :
    condProb (Ω := T × (QueryTuple l.t l.n × (Fin l.t → F)) × E)
      (fun ω => event ω.1 ω.2.1 ω.2.2) (fun ω => cond ω.1 ω.2.2) ≤
      ((G06R2.agreeA l.n l.rad : ℚ) / (l.n : ℕ)) ^ l.t * (1 - 1 / (Fintype.card F : ℚ)) +
        1 / (Fintype.card F : ℚ) := by
  classical
  refine Zook.Char2.Capstone.I01.condProb_triple_le_of_fiber cond event (switchBound_nonneg _ _ _)
    fun t ex hc => le_trans (prob_mono fun ω hω => decide_eq_true (hflip t ω ex hc hω)) ?_
  exact switch_holds b l l' hstep hU _ _ _ _ _ (hnot t ex hc)

/-- **γ, conditional form** (every characteristic): `Pr[event | cond] ≤ max(ea, eb, 1)/|F|`. -/
theorem condProb_gamma_le (b : CodeFam F) (la : LevelShape) (n2 : ℕ+) (K2 rad2 ea eb : ℕ)
    (hUa : (levelCode b la).U) (hU2 : (codeAt b n2 K2 rad2).U) (hCAa : (levelCode b la).CA 1 ea)
    (hCA2 : (codeAt b n2 K2 rad2).CA 1 eb) (history : T → Prefix)
    (GaOf FwOf : Prefix → E → Fin la.n → F) (G2Of W2Of : Prefix → E → Fin n2 → F)
    (k'Of : Prefix → E → Fin la.K → F) (σ2Of : Prefix → E → Fin K2 → F)
    (μ'Of runOf : Prefix → E → F) (cond : T → E → Bool) (event : T → F → E → Bool)
    (hpre : ∀ t ex, cond t ex = true →
      ¬ GammaPre b la n2 K2 rad2 (FwOf (history t) ex) (W2Of (history t) ex) (k'Of (history t) ex)
        (σ2Of (history t) ex) (runOf (history t) ex))
    (hflip : ∀ t γ ex, cond t ex = true → event t γ ex = true →
      CGamma b la n2 K2 rad2 (GaOf (history t) ex) (FwOf (history t) ex) (G2Of (history t) ex)
        (W2Of (history t) ex) (k'Of (history t) ex) (σ2Of (history t) ex) (μ'Of (history t) ex) γ
        (runOf (history t) ex)) :
    condProb (Ω := T × F × E) (fun ω => event ω.1 ω.2.1 ω.2.2) (fun ω => cond ω.1 ω.2.2) ≤
      ((max (max ea eb) 1 : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  classical
  refine Zook.Char2.Capstone.I01.condProb_triple_le_of_fiber cond event (by positivity)
    fun t ex hc => le_trans (prob_mono fun γ hγ => decide_eq_true (hflip t γ ex hc hγ)) ?_
  exact prob_gamma_le b la n2 K2 rad2 ea eb hUa hU2 hCAa hCA2 _ _ _ _ _ _ _ _ (hpre t ex hc)

omit [Fintype F] in
/-- **terminal, conditional form** (every characteristic): spot-check positions WITH
replacement, fresh after the prefix (which includes `γ` and the terminal message `(ua, u2)`);
`Pr[event | cond] ≤ max ((A/n)^t, (A2/n2)^t2)`. -/
theorem condProb_term_le (b : CodeFam F) (la : LevelShape) (n2 : ℕ+) (K2 rad2 t2 : ℕ)
    (history : T → Prefix) (GaOf FwOf : Prefix → E → Fin la.n → F)
    (G2Of W2Of : Prefix → E → Fin n2 → F) (k'Of : Prefix → E → Fin la.K → F)
    (σ2Of : Prefix → E → Fin K2 → F) (μ'Of γOf runOf : Prefix → E → F)
    (uaOf : Prefix → E → Fin la.K → F) (u2Of : Prefix → E → Fin K2 → F) (cond : T → E → Bool)
    (event : T → (QueryTuple la.t la.n × QueryTuple t2 n2) → E → Bool)
    (hnot : ∀ t ex, cond t ex = true →
      ¬ CGamma b la n2 K2 rad2 (GaOf (history t) ex) (FwOf (history t) ex) (G2Of (history t) ex)
        (W2Of (history t) ex) (k'Of (history t) ex) (σ2Of (history t) ex) (μ'Of (history t) ex)
        (γOf (history t) ex) (runOf (history t) ex))
    (hflip : ∀ t ω ex, cond t ex = true → event t ω ex = true →
      TermChecks b la n2 K2 (GaOf (history t) ex) (FwOf (history t) ex) (G2Of (history t) ex)
        (W2Of (history t) ex) (k'Of (history t) ex) (σ2Of (history t) ex) (μ'Of (history t) ex)
        (γOf (history t) ex) (runOf (history t) ex) (uaOf (history t) ex) (u2Of (history t) ex)
        ω.1 ω.2) :
    condProb (Ω := T × (QueryTuple la.t la.n × QueryTuple t2 n2) × E)
      (fun ω => event ω.1 ω.2.1 ω.2.2) (fun ω => cond ω.1 ω.2.2) ≤
      max (((G06R2.agreeA la.n la.rad : ℚ) / (la.n : ℕ)) ^ la.t)
        (((G06R2.agreeA n2 rad2 : ℚ) / (n2 : ℕ)) ^ t2) := by
  classical
  refine Zook.Char2.Capstone.I01.condProb_triple_le_of_fiber cond event (termBound_nonneg _ _ _ _ _ _)
    fun t ex hc => le_trans (prob_mono fun ω hω => decide_eq_true (hflip t ω ex hc hω)) ?_
  exact term_holds b la n2 K2 rad2 t2 _ _ _ _ _ _ _ _ _ _ _ (hnot t ex hc)

end Conditional

end Zook.Char2.Capstone.C06
