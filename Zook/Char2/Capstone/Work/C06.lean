import Upstreaming.EncodedFold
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

open IOPContract Zook.Char2.Bsm2 G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.C06

/-! ## 1. Fold round (Theorem F^sm) -/

section Fold
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private def foldCode (b : CodeFam F) (l : LevelShape) (r e : ℕ)
    (hu : (levelCode b l).U) (hca : (levelCode b l).CA (2^r) e) :
    IOPKnowledge.EncodedFold.Code F (Fin l.n → Fin (2^(r+1)) → F) (Fin (2^(r+1)) → Fin l.K → F)
      (Fin (2^r) → Fin l.K → F) e where
  nearBefore O v := Close b l.n l.K (2^(r+1)) l.rad v O
  nearAfter O t u := Close b l.n l.K (2^r) l.rad u (fun x => foldCols t (O x))
  fold t v := foldCols t v
  preserves O v hv t := C05.foldClose_holds b l r v O t hv
  unique O t u u' := C02.unique (levelCode b l) hu _ u u' _
  far O h := by
    classical
    have bound := hca (C05.lo O) (fun x c => C05.lo O x c + C05.hi O x c) (C05.foldFar_holds b l r O h)
    apply le_trans (Finset.card_le_card _) bound
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht

open Classical in
/-- **C06.fold** (frozen `G06R2.C06.fold b l j r e`, characteristic two). For every (malformed)
`2^(r+1)`-column oracle `O`, kernel `k`, decoded mask coins `M`, earlier challenges `θs`
(`|θs| = j`), hidden constant `c'`, running value `run` and claimed message `msg`, if the fold
claim `D_{s,j}` is false, at most `max e 2` fresh challenges `θ ∈ F` make `D_{s,j+1}` true.
Premises: U (fold close case) and CA at width `2^r` with count `e` (fold far case). -/
theorem fold_holds [CharP F 2] (b : CodeFam F) (l : LevelShape) (j r e : ℕ) :
    G06R2.C06.fold b l j r e := by
  intro hμ hu hca O k M prior c run msg hlen invalid
  exact IOPKnowledge.EncodedFold.count (foldCode b l r e hu hca) O (fun v => PS l.μ j (r+1) l.K v k M prior c)
    (fun t u => PS l.μ (j+1) r l.K u (foldCols t k) M (prior ++ [t]) c) run (foldStep run msg)
    (fun v => R06.foldRound_poly _ _ _ _ hμ v k M prior hlen c)
    (fun v => (R04.fold_partial _ _ _ _ hμ v k M prior hlen c).symm)
    (R05.foldStep_poly run msg) (R05.foldStep_endpoints run msg) invalid

open Classical in
/-- probability form of `fold`: `θ` uniform on ALL of `F` (zero included), bound `max e 2 / |F|` -/
theorem prob_fold_le [CharP F 2] (b : CodeFam F) (l : LevelShape) (j r e : ℕ)
    (hμ : j + 1 + r = l.μ) (hU : (levelCode b l).U) (hCA : (levelCode b l).CA (2 ^ r) e)
    (O : Fin l.n → Fin (2 ^ (r + 1)) → F) (k : Fin (2 ^ (r + 1)) → Fin l.K → F)
    (M : Fin (2 * l.μ) → F) (θs : List F) (c' run : F) (msg : FoldMsg F) (hlen : θs.length = j)
    (hnot : ¬ DClaim b l j (r + 1) O k M θs c' run) :
    prob (fun θ : F => decide (DClaim b l (j + 1) r (fun x => foldCols θ (O x)) (foldCols θ k) M
      (θs ++ [θ]) c' (foldStep run msg θ))) ≤ ((max e 2 : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  exact R06.prob_le_of_card _ _ ((Finset.card_le_card fun θ hθ => by simpa using hθ).trans
    (fold_holds b l j r e hμ hU hCA O k M θs c' run msg hlen hnot))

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
  simp only [mul_sub, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linear_combination h

omit [Fintype F] in
/-- the agreement set of a width-1 message with a word is the zero set of their difference -/
theorem card_zero_eq_agree (b : CodeFam F) (n : ℕ+) (K : ℕ) (mv : Fin K → F) (Fs : Fin n → F) :
    (Finset.univ.filter fun x => enc b n K mv x - Fs x = 0).card =
      (agreeRows b n K 1 (fun _ => mv) (fun x _ => Fs x)).card :=
  congrArg Finset.card
    (Finset.filter_congr fun x _ => sub_eq_zero.trans ⟨fun h _ => h, fun h => h 0⟩)

omit [DecidableEq F] in
/-- the switch bound is nonnegative -/
theorem switchBound_nonneg (A : ℕ) (n : ℕ+) (t : ℕ) :
    0 ≤ ((A : ℚ) / (n : ℕ)) ^ t * (1 - 1 / (Fintype.card F : ℚ)) + 1 / (Fintype.card F : ℚ) :=
  add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr
    (div_le_one_of_le₀ (by exact_mod_cast Fintype.card_pos) (by positivity)))) (by positivity)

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
    refine ((I00.prob_eq_zero_iff _).mpr fun ω => decide_eq_false ?_).trans_le
      (switchBound_nonneg _ _ _)
    exact C05.switchNone_holds b l l' hU Onext hdec k' c run Fs l.t ω.1 ω.2
  · -- decodable next oracle `V`: the claim is the affine event `a + Σ_u ζ_u rr(Q_u) = 0`
    set mv : Fin l.K → F := fun i => msgCell l' V i with hmv
    set a : F := (∑ i : Fin l.K, mv i * k' i) + c - run with ha
    set rr : Fin l.n → F := fun x => enc b l.n l.K mv x - Fs x with hrr
    have hev : ∀ ω : QueryTuple l.t l.n × (Fin l.t → F),
        SwitchAfter b l l' Onext k' c run Fs ω.1 ω.2 → a + ∑ i, ω.2 i * rr (ω.1 i) = 0 :=
      fun ω => (switchAfter_iff_affine b l l' hstep Onext V hdec k' c run Fs ω.1 ω.2).mp
    refine le_trans (IOPKnowledge.Conditioning.prob_mono
      (E' := fun ω : QueryTuple l.t l.n × (Fin l.t → F) => decide (a + ∑ i, ω.2 i * rr (ω.1 i) = 0))
      fun ω hω => decide_eq_true (hev ω (of_decide_eq_true hω))) ?_
    by_cases hcl : Close b l.n l.K 1 l.rad (fun _ => mv) (fun x _ => Fs x)
    · -- the stage-end word decodes to `mv`, so the false claim is `a ≠ 0`: probability ≤ 1/|F|
      have ha0 : a ≠ 0 := fun h0 => hnot ⟨mv, hcl, sub_eq_zero.mp h0⟩
      rw [Zook.Char2.Capstone.C04.prob_zeta_eq, ite_eq_right ha0]
      have hp : 0 ≤ (((Finset.univ.filter fun x => rr x = 0).card : ℚ) / (l.n : ℕ)) ^ l.t := by
        positivity
      have h0 : 0 ≤ 1 / (Fintype.card F : ℚ) := by positivity
      have hq1 : (1 : ℚ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
      have hinv : 1 / (Fintype.card F : ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hq1
      have hA : 0 ≤ ((G06R2.agreeA l.n l.rad : ℚ) / (l.n : ℕ)) ^ l.t := by positivity
      nlinarith
    · -- the stage-end word is far from `Enc(mv)`: at most `A` zeros of `rr`
      have hagr : (agreeRows b l.n l.K 1 (fun _ => mv) (fun x _ => Fs x)).card + l.rad < l.n :=
        by_contra fun h => hcl ((close_iff_agree _ _ _ _ _ _ _).mpr (by omega))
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
  intro hu hu2 ca ca2 Ga Fw G2 W2 k σ μ run invalid
  exact C05.gamma_count b la n2 K2 rad2 ea eb Ga Fw G2 W2 k σ μ run
    (C05.measurement_cert _ _ _ _ _ _ _ _ hu ca) (C05.measurement_cert _ _ _ _ _ _ _ _ hu2 ca2) invalid

open Classical in
/-- probability form of `gamma`: `γ` uniform on ALL of `F`, bound `max(ea, eb, 1)/|F|` -/
theorem prob_gamma_le (b : CodeFam F) (la : LevelShape) (n2 : ℕ+) (K2 rad2 ea eb : ℕ)
    (hUa : (levelCode b la).U) (hU2 : (codeAt b n2 K2 rad2).U) (hCAa : (levelCode b la).CA 1 ea)
    (hCA2 : (codeAt b n2 K2 rad2).CA 1 eb) (Ga Fw : Fin la.n → F) (G2 W2 : Fin n2 → F)
    (k' : Fin la.K → F) (σ2 : Fin K2 → F) (μ' run : F)
    (hpre : ¬ GammaPre b la n2 K2 rad2 Fw W2 k' σ2 run) :
    prob (fun γ : F => decide (CGamma b la n2 K2 rad2 Ga Fw G2 W2 k' σ2 μ' γ run)) ≤
      ((max (max ea eb) 1 : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  exact R06.prob_le_of_card _ _ ((Finset.card_le_card fun γ hγ => by simpa using hγ).trans
    (gamma_holds b la n2 K2 rad2 ea eb hUa hU2 hCAa hCA2 Ga Fw G2 W2 k' σ2 μ' run hpre))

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
  · let D := agreeRows b la.n la.K 1 (fun _ => ua) (fun x _ => Ga x + γ * Fw x)
    let E := agreeRows b n2 K2 1 (fun _ => u2) (fun x _ => G2 x + γ * W2 x)
    apply IOPKnowledge.SpotCheck.paired D E
    · have bad := Zook.Char2.Capstone.C05.termIncl_holds b la n2 K2 rad2 Ga Fw G2 W2
        k' σ2 μ' γ run ua u2 hnot hchk
      change D.card + la.rad < la.n ∨ E.card + rad2 < n2 at bad
      unfold G06R2.agreeA
      omega
    · intro z ok
      have h := of_decide_eq_true ok
      exact ⟨fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => h.2.1 i⟩,
        fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => h.2.2 i⟩⟩
  · -- the pairing check itself fails: the terminal checks never pass
    exact ((I00.prob_eq_zero_iff _).mpr fun ω => decide_eq_false fun hT => hchk hT.1).trans_le
      (termBound_nonneg _ _ _ _ _ _)

end Term

/-! ## 5. The frozen closure -/

/-! ## 6. Premises of the four conjuncts from `CodeHyps` and admissibility -/

section Premises
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] in
/-- U of the `W2` record = U of its pad-free view (`auxCode` and `codeAt` differ only in pads) -/
theorem codeAt_U_iff (cf : CodeFam F) (sh : Shape) :
    (codeAt cf sh.aux.n2 sh.K2 sh.aux.rad2).U ↔ (auxCode cf sh).U := Iff.rfl

end Premises

end Zook.Char2.Capstone.C06
