import Zook.Char2.Capstone.Work.P02
import Zook.Char2.Capstone.Work.P01

/-!
# P03 — honest encoding/terminal completeness of `B^sm[Σ]`

Task P03 ("Honest encoding/terminal completeness"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 5+ (target `G06R2.P03.Target cs b prover verifier C`, premises
`Adm p q sh → UHyps b sh → …`).

**Main result** (§8, `target`): for the integrated slots — the honest prover `P00.prover b cs`, the
verifier `P01.verifier b cs` and the claim chain `R00.chain cs b (P01.verifier b cs)` — every claim
of the chain holds on every honest prefix at every round that is neither `≤ ℓ+4` nor a fold round,
i.e. at
* every switch round `switchIdx s` (`s + 1 < S`): `SwitchAfter`, via `R00.switchClaim_iff_start`
  (M01.stageStart) and P02's honest stage-start claim `claimFold_H (s+1) 0`;
* the blinder round `blindIdx = k − 1`: `CGamma`, with `v_a = g_a + γ v^{(S)}`, `v2 = g2 + γ f2`
  (both decoded at distance 0; `enc` is linear) and the sum identity `R07.termHonest_holds` fed by
  P02's last-stage end identity (`stage_all` + `end_eq`);
* the terminal round `k`: `C k` is the decision bit (`R00.chain_last`), which for P01's verifier is
  `decisionCore` (`P01.chain_last_eq_decisionCore`, from `hypRP_holds`), i.e. `TermChecks` on the
  γ-claim objects with `u_a ‖ u2 = (g_a + γ v^{(S)}) ‖ (g2 + γ f2)`: the sum check is
  `R07.termHonest_holds`, and the spot checks hold at EVERY query position (so for every `Q`, `S2`,
  repeated positions included).
The claim views are truncations of the full honest view `P02.HV` (`R00.viewOf_take`); every γ/terminal
object reads only rounds `≤ k−1` resp. `≤ k` (`gamma_congr`), and the prover's internal challenge
views agree with `HV` on the rounds it reads (`P02.AgrC`).

Verifier facts used (producer P01, integrated): `P01.chain_last_eq_decisionCore`,
`P01.decisionCore_iff` (definition of `decisionCore` as `termOK`). The switch and blinder rounds
need nothing from the verifier (`R00.chain` consults it only at `r = k`).

**Control (§1–§6, namespace `Control`)**: the rev-4 body (no `Adm`) is refuted at the no-level shape
(`Control.p03_preRepair_false`, `Control.p02_preRepair_false`), kept as a documented regression
control stated on `Control.preP03` / `Control.preP02` (the rev-4 bodies; `target_iff_pre` shows the
frozen target is exactly `Adm → preP03`).

No `sorry`, no `axiom`, no `native_decide`.
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.P03

namespace Control

/-! ## 0. The pre-repair (rev 4) bodies, kept for the regression control -/

section Pre
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ}

/-- the rev-4 body of `G06R2.P03.Target` (no `Adm` premise) -/
def preP03 [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) {sh : Shape}
    (b : CodeFam F) (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) (C : ClaimFamily F p q sh) :
    Prop :=
  UHyps b sh → ∀ x w (c : Coins F p q sh) (ρ : Chals F p q sh), cs.Sat x w →
    ∀ r (h : r ≤ roundsOf p q sh), 1 ≤ r → ¬ (r ≤ ell p q + 4 ∨ IsFoldRound (ell p q) sh r) →
      C r x (((mkIOP prover verifier).honest x w c ρ).take r h) (ρ.take r h) = true

/-- the rev-4 body of `G06R2.P02.Target` (no `Adm` premise) -/
def preP02 [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) {sh : Shape}
    (b : CodeFam F) (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) (C : ClaimFamily F p q sh) :
    Prop :=
  UHyps b sh → ∀ x w (c : Coins F p q sh) (ρ : Chals F p q sh), cs.Sat x w →
    ∀ r (h : r ≤ roundsOf p q sh), 1 ≤ r → (r ≤ ell p q + 4 ∨ IsFoldRound (ell p q) sh r) →
      C r x (((mkIOP prover verifier).honest x w c ρ).take r h) (ρ.take r h) = true

/-- the frozen (rev 5+) P03 target is exactly `Adm → preP03` -/
theorem target_iff_pre [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) {sh : Shape}
    (b : CodeFam F) (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) (C : ClaimFamily F p q sh) :
    G06R2.P03.Target cs b prover verifier C ↔ (Adm p q sh → preP03 cs b prover verifier C) := Iff.rfl

/-- the frozen (rev 5+) P02 target is exactly `Adm → preP02` -/
theorem p02_target_iff_pre [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    {sh : Shape} (b : CodeFam F) (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh)
    (C : ClaimFamily F p q sh) :
    G06R2.P02.Target cs b prover verifier C ↔ (Adm p q sh → preP02 cs b prover verifier C) := Iff.rfl

end Pre

/-! ## 1. The instance -/

/-- the empty-level shape: `levels = []` (`S = 0`), `W2` code of length `n2 = 4 = K2`, radius 0 -/
def shE : Shape := ⟨[], ⟨0, 4, 0, 1⟩⟩

theorem ell_zero : ell 0 0 = 0 := by simp [ell]

theorem rounds_shE : roundsOf 0 0 shE = 6 := by rw [roundsOf, ell_zero]; rfl

theorem kind2 : roundKind (ell 0 0) shE 2 = .maskSum := by rw [ell_zero]; rfl
theorem kind3 : roundKind (ell 0 0) shE 3 = .commitW2 4 := by rw [ell_zero]; rfl
theorem kind4 : roundKind (ell 0 0) shE 4 = .gadget := by rw [ell_zero]; rfl
theorem kind5 : roundKind (ell 0 0) shE 5 = .blinders 6 := by rw [ell_zero]; rfl

theorem blindIdx_shE : blindIdx (ell 0 0) shE = 5 := by
  rw [ell_zero]; rfl

section Field
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- the identity-generator code family (`gen x i = [x = i]`) -/
def idCode : CodeFam F := fun _ _ x i => if (x : ℕ) = (i : ℕ) then 1 else 0

theorem enc_idCode (n : ℕ+) (K : ℕ) (u : Fin K → F) (x : Fin n) (i : Fin K) (h : (x : ℕ) = i) :
    enc idCode n K u x = u i := by
  unfold enc idCode
  rw [Finset.sum_eq_single i]
  · simp [h]
  · intro j _ hj
    have : (x : ℕ) ≠ j := by
      intro e; apply hj; apply Fin.ext; omega
    simp [this]
  · simp

/-- `UHyps idCode shE` holds: no level codes, and the `W2` code (`n2 = K2 = 4`, radius 0) is the
identity, which separates every pair of distinct interleaved messages in some row -/
theorem uhyps_idCode : UHyps (idCode (F := F)) shE := by
  refine ⟨fun l hl => by simp [shE] at hl, ?_⟩
  intro w v v' hne
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  have hK : (auxCode (idCode (F := F)) shE).K = 4 := rfl
  have hn : ((auxCode (idCode (F := F)) shE).n : ℕ) = 4 := rfl
  have hi4 : (i : ℕ) < (auxCode (idCode (F := F)) shE).n := by
    rw [hn]; exact lt_of_lt_of_eq i.isLt hK
  let x : Fin (auxCode (idCode (F := F)) shE).n := ⟨i, hi4⟩
  have hrad : (auxCode (idCode (F := F)) shE).rad = 0 := rfl
  rw [hrad, Nat.mul_zero, disagreeRows, Finset.card_pos]
  refine ⟨x, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨c, ?_⟩
  have e : ∀ u : Fin (auxCode (idCode (F := F)) shE).K → F,
      (auxCode (idCode (F := F)) shE).enc u x = u i := by
    intro u
    exact enc_idCode (F := F) _ _ u x i rfl
  simp only [LevelCode.encI, e]
  exact hi

/-! ## 2. Challenges and coins -/

/-- a challenge of every kind: `λ = η = γ = 1`, every other field challenge `0` (so `ε = 0`) -/
def chalOf : (k : RoundKind) → k.Chal F
  | .commitW1 _ _ => fun _ => (0 : F)
  | .maskSum => (0 : F)
  | .front _ => (0 : F)
  | .commitW2 _ => (1 : F)
  | .gadget => (1 : F)
  | .fold _ _ => (0 : F)
  | .switch _ _ _ n => (fun _ => ⟨0, n.pos⟩, fun _ => (0 : F))
  | .blinders _ => (1 : F)
  | .terminal _ _ n _ n2 => (fun _ => ⟨0, n.pos⟩, fun _ => ⟨0, n2.pos⟩)
  | .barrier => PUnit.unit

/-- the field value `chalOf` puts on a kind -/
def fieldVal : RoundKind → F
  | .commitW2 _ => 1
  | .gadget => 1
  | .blinders _ => 1
  | _ => 0

theorem asField_chalOf (k : RoundKind) :
    (ChalView.asField k (chalOf (F := F) k)).getD 0 = fieldVal k := by
  cases k <;> rfl

/-- the challenge vector `ρ0` -/
def ρ0 : Chals F 0 0 shE := fun j => chalOf (roundKind (ell 0 0) shE (j.val + 1))

/-- the coins: front masks all `1` (so `m_0 = 1`), `ρ1 = ρ2 = 0`, every other coin `0` -/
def c0 : Coins F 0 0 shE := (fun _ => 1, 0, 0, 0, 0, 0, 0)

/-! ## 3. Reading the honest transcript through the claim view -/

variable [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F 0 0)
  (verifier : QueryFn F 0 0 shE)

/-- challenge reads of any view of a `ρ0`-prefix -/
theorem fch_ρ0 {m : ℕ} (hm : m ≤ roundsOf 0 0 shE) (pf : Seq (ProofString (fun _ => F) (len 0 0 shE)) m)
    (n : ℕ) (hn0 : 0 < n) (hn : n ≤ m) :
    (R00.viewOf pf ((ρ0 (F := F)).take m hm)).fch n = fieldVal (roundKind (ell 0 0) shE n) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn0)
  rw [R00.fch_viewOf pf _ r (by omega)]
  exact asField_chalOf _

/-- cells of the honest-transcript view (round `n ≤ m`) are the prover's cells on the prefix -/
theorem cell_honest (x : Fin 0 → F) (w : Fin 0 → F) (c : Coins F 0 0 shE) (ρ : Chals F 0 0 shE)
    {m : ℕ} (hm : m ≤ roundsOf 0 0 shE) (r : ℕ) (hr : r < m) (i : ℕ) :
    (R00.viewOf (((mkIOP (P00.prover idCode cs) verifier).honest x w c ρ).take m hm)
        (ρ.take m hm)).cell (r + 1) i =
      R00.cellD (P00.prover idCode cs x w c r (ρ.take r (by omega))) i := by
  have h : 0 < r + 1 ∧ r + 1 ≤ m := ⟨by omega, by omega⟩
  simp only [R00.viewOf, dif_pos h]
  rfl

/-- a cell of the prover's round-`(r+1)` string, given the round kind -/
theorem cellD_prover (x : Fin 0 → F) (w : Fin 0 → F) (c : Coins F 0 0 shE) {r : ℕ}
    (ρ : Seq (Rand F 0 0 shE) r) {k : RoundKind} (hk : roundKind (ell 0 0) shE (r + 1) = k)
    (i : ℕ) (hi : i < k.cells) :
    R00.cellD (P00.prover idCode cs x w c r ρ) i = P00.proverKind idCode cs x w c (P00.chv ρ) k i := by
  have hL : i < len 0 0 shE (r + 1) := by
    show i < (roundKind (ell 0 0) shE (r + 1)).cells
    rw [hk]; exact hi
  unfold R00.cellD
  rw [dif_pos hL]
  exact P00.prover_of_kind idCode cs x w c ρ hk ⟨i, hL⟩

theorem fin0_eq (u v : Fin 0 → F) : u = v := Subsingleton.elim u v

theorem alpha_subsingleton : Subsingleton (Fin (ell 0 0) → F) := by
  rw [ell_zero]; infer_instance

/-- `frontRun` over zero front rounds is its start value -/
theorem frontRun_len_zero {ℓ : ℕ} (h : ℓ = 0) (μt : F) (msgs : Fin ℓ → FrontMsg F) (α : Fin ℓ → F) :
    frontRun μt msgs α ℓ = μt := by
  subst h; rfl

/-- the honest `W2` message vanishes for `c0` (`ρ1 = ρ2 = 0`, no pads, no stage masks) -/
theorem f2H_c0 (w : Fin 0 → F) (V : R00.TView F 0 0 shE) (x : Fin 0 → F) :
    P00.f2H w (c0 (F := F)) V cs x = 0 := by
  funext i
  simp only [P00.f2H, P00.f2Of, c0, P00.maskCell]
  have hl : shE.levels.length = 0 := rfl
  simp [Finset.univ_eq_empty, hl]

/-! ## 4. The honest transcript at `shE`: `W2 = 0` and the batched claim value `µ = 1` -/

/-- the honest `W2` read through any claim view of a prefix of length `m ≥ 3` is `0` -/
theorem W2w_honest {m : ℕ} (hm : m ≤ roundsOf 0 0 shE) (h3 : 3 ≤ m) (y : Fin shE.aux.n2) :
    R00.W2w (R00.viewOf (((mkIOP (P00.prover idCode cs) verifier).honest 0 0 c0 ρ0).take m hm)
      ((ρ0 (F := F)).take m hm)) y = 0 := by
  have hy : (y : ℕ) < 4 := y.isLt
  have h3' : ell 0 0 + 3 = 2 + 1 := by rw [ell_zero]
  simp only [R00.W2w]
  rw [h3', cell_honest cs verifier 0 0 c0 ρ0 hm 2 (by omega) y.val,
    cellD_prover cs 0 0 c0 _ kind3 y.val hy]
  simp only [P00.proverKind, f2H_c0]
  split_ifs
  · simp [enc]
  · rfl

/-- the verifier's batched claim value `µ = muBatch` read from the honest transcript (prefix of
length `m ≥ 4`) is `1`: with `ε = 0`, `λ = η = 1`, `ρ1 = ρ2 = 0`, `R = µ̃ = m_0 = 1`, char 2 -/
theorem muBatch_honest {m : ℕ} (hm : m ≤ roundsOf 0 0 shE) (h4 : 4 ≤ m) :
    muBatch cs (R00.pub (R00.viewOf (((mkIOP (P00.prover idCode cs) verifier).honest 0 0 c0 ρ0).take m hm)
      ((ρ0 (F := F)).take m hm)) 0) = 1 := by
  set V := R00.viewOf (((mkIOP (P00.prover idCode cs) verifier).honest 0 0 c0 ρ0).take m hm)
    ((ρ0 (F := F)).take m hm) with hV
  simp only [muBatch]
  have hlam : (R00.pub V 0).lam = 1 := by
    have h : ell 0 0 + 3 = 3 := by rw [ell_zero]
    show V.fch (ell 0 0 + 3) = 1
    rw [h, hV, fch_ρ0 hm _ 3 (by norm_num) (by omega), kind3]; rfl
  have heta : (R00.pub V 0).η = 1 := by
    have h : ell 0 0 + 4 = 4 := by rw [ell_zero]
    show V.fch (ell 0 0 + 4) = 1
    rw [h, hV, fch_ρ0 hm _ 4 (by norm_num) (by omega), kind4]; rfl
  have heps : (R00.pub V 0).ε = 0 := by
    show V.fch 2 = 0
    rw [hV, fch_ρ0 hm _ 2 (by norm_num) (by omega), kind2]; rfl
  have hR : (R00.pub V 0).R = 1 := by
    show frontRun (R00.muT V) (R00.fmsg V) (R00.alpha V) (ell 0 0) = 1
    rw [frontRun_len_zero ell_zero]
    show V.cell (1 + 1) 0 = 1
    rw [hV, cell_honest cs verifier 0 0 c0 ρ0 hm 1 (by omega) 0,
      cellD_prover cs 0 0 c0 _ kind2 0 (by simp [RoundKind.cells])]
    simp only [P00.proverKind, frontObsMu, coin, c0]
    have h1 : ¬ (1 < 3 * ell 0 0 + 1) := by rw [ell_zero]; norm_num
    have h2 : ¬ (2 < 3 * ell 0 0 + 1) := by rw [ell_zero]; norm_num
    rw [dif_pos (by omega), dif_neg h1, dif_neg h2]
    simp
  have hl3 : (P00.chv ((ρ0 (F := F)).take 3 (by omega))).fch (ell 0 0 + 3) = 1 := by
    have h' : ell 0 0 + 3 = 3 := by rw [ell_zero]
    rw [h']
    exact (fch_ρ0 (by omega) _ 3 (by norm_num) le_rfl).trans (by rw [kind3]; rfl)
  have hx : (R00.pub V (0 : Fin 0 → F)).x = 0 := rfl
  -- `T = ρ1 + λ·a` with `a = Ãz(α)` of the (empty) witness, so `T + λ·zA(0) = 0` (char 2)
  have hTa : (R00.pub V 0).T + (R00.pub V 0).lam * zA cs (R00.pub V 0) 0 = 0 := by
    have h : ell 0 0 + 4 = 3 + 1 := by rw [ell_zero]
    show V.cell (ell 0 0 + 4) 0 + (R00.pub V 0).lam * zA cs (R00.pub V 0) 0 = 0
    rw [h, hV, cell_honest cs verifier 0 0 c0 ρ0 hm 3 (by omega) 0,
      cellD_prover cs 0 0 c0 _ kind4 0 (by simp [RoundKind.cells]), ← hV, hlam]
    simp only [P00.proverKind, if_pos, P00.aAt, zA, c0, hl3, hx]
    have := alpha_subsingleton (F := F)
    rw [Subsingleton.elim (R00.alpha (P00.chv ((ρ0 (F := F)).take 3 (by omega)))) (R00.pub V 0).α]
    simp only [one_mul, Prod.fst_zero, zero_add]
    exact CharTwo.add_self_eq_zero _
  have hUb : (R00.pub V 0).U + (R00.pub V 0).lam * zB cs (R00.pub V 0) 0 = 0 := by
    have h : ell 0 0 + 4 = 3 + 1 := by rw [ell_zero]
    show V.cell (ell 0 0 + 4) 1 + (R00.pub V 0).lam * zB cs (R00.pub V 0) 0 = 0
    rw [h, hV, cell_honest cs verifier 0 0 c0 ρ0 hm 3 (by omega) 1,
      cellD_prover cs 0 0 c0 _ kind4 1 (by simp [RoundKind.cells]), ← hV, hlam]
    simp only [P00.proverKind, one_ne_zero, if_false, P00.bAt, zB, c0, hl3, hx]
    have := alpha_subsingleton (F := F)
    rw [Subsingleton.elim (R00.alpha (P00.chv ((ρ0 (F := F)).take 3 (by omega)))) (R00.pub V 0).α]
    simp only [one_mul, Prod.snd_zero, zero_add]
    exact CharTwo.add_self_eq_zero _
  rw [hTa, heta, hUb, hR, heps, hlam]
  ring

theorem sat_zero : cs.Sat (0 : Fin 0 → F) (0 : Fin 0 → F) := by
  intro i; rcases i with i | i <;> exact i.elim0

/-! ## 5. The refutation of P03 (blinder round `r = 5 = blindIdx`) -/

/-- **CONTROL: the rev-4 P03 body is false** for the integrated slots (P00 prover, R00 chain), for
every characteristic-two finite field, every constraint system with `p = q = 0` and every verifier
(the no-level shape `shE` is not admissible: rev 5 added `Adm`). -/
theorem p03_preRepair_false :
    ¬ preP03 cs (idCode (F := F)) (P00.prover idCode cs) verifier
        (R00.chain cs idCode verifier) := by
  intro hT
  have hm : 5 ≤ roundsOf 0 0 shE := by rw [rounds_shE]; norm_num
  have hnot : ¬ (5 ≤ ell 0 0 + 4 ∨ IsFoldRound (ell 0 0) shE 5) := by
    rintro (h | ⟨s, j, hs, -⟩)
    · rw [ell_zero] at h; omega
    · exact absurd hs (Nat.not_lt_zero s)
  have hC := hT uhyps_idCode 0 0 c0 ρ0 (sat_zero cs) 5 hm (by norm_num) hnot
  rw [R00.chain_of_ne cs idCode verifier (by rw [rounds_shE]; norm_num),
    R00.claimAt_of_kind _ _ _ _ kind5] at hC
  set V := R00.viewOf (((mkIOP (P00.prover idCode cs) verifier).honest 0 0 c0 ρ0).take 5 hm)
    ((ρ0 (F := F)).take 5 hm) with hV
  -- the claim after the blinder round is `C_γ` at stage `S − 1 = 0`
  change R00.gammaClaim V idCode shE.last (R00.stageIn V cs idCode 0 (shE.S - 1)) at hC
  have hS : shE.S - 1 = 0 := rfl
  rw [hS] at hC
  obtain ⟨va, v2, -, hc2, hsum⟩ := hC
  -- γ = 1
  have hγ : V.fch (blindIdx (ell 0 0) shE) = 1 := by
    rw [blindIdx_shE, hV, fch_ρ0 hm _ 5 (by norm_num) le_rfl, kind5]; rfl
  -- the blinder string: `G2 = enc(g2) = 0` and `µ' = 0`
  have hblind : ∀ i, i < 6 → V.cell (blindIdx (ell 0 0) shE) i =
      P00.blindCell (c0 (F := F)) (P00.chv ((ρ0 (F := F)).take 4 (by omega))) idCode cs 0 i := by
    intro i hi
    rw [blindIdx_shE, hV, cell_honest cs verifier 0 0 c0 ρ0 hm 4 (by norm_num) i,
      cellD_prover cs 0 0 c0 _ kind5 i hi]
    rfl
  have hG2 : ∀ y : Fin shE.aux.n2, V.cell (blindIdx (ell 0 0) shE) (shE.last.n + y.val) = 0 := by
    intro y
    have hy : (y : ℕ) < 4 := y.isLt
    have hn : ((shE.last.n : ℕ+) : ℕ) = 1 := rfl
    rw [hblind _ (by rw [hn]; omega)]
    simp only [P00.blindCell, hn]
    rw [dif_neg (by omega), dif_pos (by show 1 + y.val - 1 < 4; omega)]
    simp [enc, c0]
  have hmu' : V.cell (blindIdx (ell 0 0) shE) (shE.last.n + shE.aux.n2) = 0 := by
    have hn : ((shE.last.n : ℕ+) : ℕ) = 1 := rfl
    have hn2 : ((shE.aux.n2 : ℕ+) : ℕ) = 4 := rfl
    rw [hblind _ (by rw [hn, hn2]; norm_num)]
    simp only [P00.blindCell, hn, hn2]
    rw [dif_neg (by norm_num), dif_neg (by norm_num)]
    simp [P00.muPrimeH, c0]
  -- from `Close` at radius 0 with the identity code: `v2 = G2 + γ W2 = 0`
  have hv2 : v2 = 0 := by
    have hdis := hc2
    unfold Close disagreeRows at hdis
    have hzero := Finset.card_eq_zero.mp (Nat.le_zero.mp hdis)
    funext i
    have hi4 : (i : ℕ) < (shE.aux.n2 : ℕ) := i.isLt
    let y : Fin shE.aux.n2 := ⟨i, hi4⟩
    have hy : y ∉ Finset.univ.filter fun x => ∃ c,
        encInter idCode shE.aux.n2 shE.K2 1 (fun _ => v2) x c ≠
          (fun x _ => V.cell (blindIdx (ell 0 0) shE) (shE.last.n + x.val) +
            V.fch (blindIdx (ell 0 0) shE) * R00.W2w V x) x c := by
      rw [hzero]; exact Finset.notMem_empty y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hy
    have e := hy 0
    simp only [encInter] at e
    rw [enc_idCode shE.aux.n2 shE.K2 v2 y i rfl, hG2 y, hV, W2w_honest cs verifier hm (by norm_num) y] at e
    simpa using e
  -- the running claim at the stage end: `run = µ = 1` (`μ = 0` folds, `start0.run = muBatch`)
  have hrun : R00.runEnd V (R00.stageIn V cs idCode 0 0) 0 = 1 := by
    have hμ : (shE.levelAt 0).μ = 0 := rfl
    simp only [R00.runEnd, hμ, R00.runAt, R00.stageIn, R00.start0]
    exact muBatch_honest cs verifier hm (by norm_num)
  -- `(Σ_{Fin 0} va·k') + ⟨v2, σ2⟩ = µ' + γ·run` becomes `0 = 1`
  have hK : shE.last.K = 0 := rfl
  rw [hS, hv2, hmu', hγ, hrun] at hsum
  have h0 : (∑ i : Fin shE.last.K, va i * R00.kEnd V (R00.stageIn V cs idCode 0 0) shE.last 0 i) = 0 := by
    apply Finset.sum_eq_zero; intro i _; exact absurd (lt_of_lt_of_eq i.isLt hK) (Nat.not_lt_zero _)
  rw [h0] at hsum
  simp at hsum

/-! ## 6. The same instance refutes P02 (the `η` round `r = ℓ + 4 = 4`; shared obstruction) -/

/-- **CONTROL: the rev-4 P02 body is false** at the same instance (reported for the coordinator; P02
itself is another worker's card): the honest `η` claim `⟨V1,σ1⟩ + ⟨f2,σ2Init⟩ = µ` fails since
`K0 = 0` (so `⟨V1,σ1⟩ = 0`), `D2 = some 0` and `µ = 1`. -/
theorem p02_preRepair_false :
    ¬ preP02 cs (idCode (F := F)) (P00.prover idCode cs) verifier
        (R00.chain cs idCode verifier) := by
  intro hT
  have hm : 4 ≤ roundsOf 0 0 shE := by rw [rounds_shE]; norm_num
  have hC := hT uhyps_idCode 0 0 c0 ρ0 (sat_zero cs) 4 hm (by norm_num)
    (Or.inl (by rw [ell_zero]))
  rw [R00.chain_of_ne cs idCode verifier (by rw [rounds_shE]; norm_num),
    R00.claimAt_of_kind _ _ _ _ kind4] at hC
  set V := R00.viewOf (((mkIOP (P00.prover idCode cs) verifier).honest 0 0 c0 ρ0).take 4 hm)
    ((ρ0 (F := F)).take 4 hm) with hV
  obtain ⟨V1, f2, -, hD2, hsum⟩ := hC
  -- `D2 = some f2` ⇒ `f2` is (the first column of) a radius-0 decoding of `W2 = 0` ⇒ `f2 = 0`
  have hf2 : f2 = 0 := by
    simp only [R00.D2, decSpec] at hD2
    split at hD2
    · rename_i h
      simp only [Option.map_some, Option.some.injEq] at hD2
      have hc := h.exists.choose_spec
      unfold Close disagreeRows at hc
      have hzero := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
      funext i
      have hi4 : (i : ℕ) < (shE.aux.n2 : ℕ) := i.isLt
      let y : Fin shE.aux.n2 := ⟨i, hi4⟩
      have hy := Finset.eq_empty_iff_forall_notMem.mp hzero y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hy
      have e := hy 0
      simp only [encInter] at e
      have hW : R00.W2w V y = 0 := by rw [hV]; exact W2w_honest cs verifier hm (by norm_num) y
      rw [enc_idCode shE.aux.n2 shE.K2 _ y i rfl, hW] at e
      rw [← hD2]
      exact e
    · simp at hD2
  have hK : shE.level0.K = 0 := rfl
  have h0 : (∑ c, ∑ i : Fin shE.level0.K, V1 c i * sigma1 cs (R00.pub V 0) shE.level0 c i) = 0 := by
    apply Finset.sum_eq_zero; intro c _
    apply Finset.sum_eq_zero; intro i _
    exact absurd (lt_of_lt_of_eq i.isLt hK) (Nat.not_lt_zero _)
  rw [h0, hf2, hV, muBatch_honest cs verifier hm (by norm_num)] at hsum
  simp at hsum

end Field

/-- the control shape is not admissible (so the rev-5 premise `Adm` excludes it) -/
theorem shE_not_adm (p q : ℕ) : ¬ Adm p q shE := fun h => h.2.1 rfl

end Control

/-! ## 7. Generic facts for the end rounds -/

section EndFacts
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

theorem agrC_trans {m : ℕ} {V V' V'' : R00.TView F p q sh} (h1 : P02.AgrC m V V')
    (h2 : P02.AgrC m V' V'') : P02.AgrC m V V'' :=
  ⟨fun r a c => (h1.1 r a c).trans (h2.1 r a c), fun r a c => (h1.2.1 r a c).trans (h2.2.1 r a c),
    fun a => (h1.2.2 a).trans (h2.2.2 a)⟩

theorem S_pos (hne : sh.levels ≠ []) : 0 < sh.S := by
  unfold Shape.S
  cases h : sh.levels with
  | nil => exact absurd h hne
  | cons _ _ => simp

theorem blind_succ : blindIdx (ell p q) sh + 1 = roundsOf p q sh := by
  have h := roundsOf_pos p q sh
  unfold roundsOf at h ⊢
  unfold blindIdx
  omega

theorem term_eq : termIdx (ell p q) sh = roundsOf p q sh := rfl

/-- the last stage's folds end right before the blinder round -/
theorem lastStage_end (hne : sh.levels ≠ []) :
    stageBase (ell p q) sh (sh.S - 1) + (sh.levelAt (sh.S - 1)).μ + 1 = blindIdx (ell p q) sh := by
  have hS := S_pos hne
  have h1 := R00.stageBase_succ (ell p q) sh (sh.S - 1) (by omega)
  rw [show sh.S - 1 + 1 = sh.S by omega, P02.stageBase_S] at h1
  have h2 := P02.roundsOf_eq (p := p) (q := q) hne
  have h3 := blind_succ (p := p) (q := q) (sh := sh)
  omega

omit [Fintype F] [DecidableEq F] in
/-- `enc` is linear (C09.blinderLin's computation) -/
theorem enc_lin (b : CodeFam F) (n : ℕ+) (K : ℕ) (g v : Fin K → F) (γ : F) (y : Fin n) :
    enc b n K (fun i => g i + γ * v i) y = enc b n K g y + γ * enc b n K v y := by
  simp only [enc, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

variable (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) (x : Fin p → F)

/-- the γ-claim objects read only rounds `≤ blindIdx` -/
theorem gamma_congr {m : ℕ} {V V' : R00.TView F p q sh} (hc : P02.AgrC m V V') (hp : P02.AgrP m V V')
    (hne : sh.levels ≠ []) (hm : blindIdx (ell p q) sh ≤ m) :
    R00.stageIn V cs b x (sh.S - 1) = R00.stageIn V' cs b x (sh.S - 1) ∧
    (∀ (la : LevelShape) (st : R00.StageIn F sh.K2),
      R00.FEnd V st la (sh.S - 1) = R00.FEnd V' st la (sh.S - 1) ∧
      R00.kEnd V st la (sh.S - 1) = R00.kEnd V' st la (sh.S - 1)) ∧
    (∀ st : R00.StageIn F sh.K2, R00.σ2End V st (sh.S - 1) = R00.σ2End V' st (sh.S - 1) ∧
      R00.runEnd V st (sh.S - 1) = R00.runEnd V' st (sh.S - 1)) ∧
    R00.W2w V = R00.W2w V' ∧ V.cell (blindIdx (ell p q) sh) = V'.cell (blindIdx (ell p q) sh) ∧
    V.fch (blindIdx (ell p q) sh) = V'.fch (blindIdx (ell p q) sh) := by
  have hS := S_pos hne
  have hend := lastStage_end (p := p) (q := q) hne
  have hb := P02.stageBase_ge (ell p q) sh (sh.S - 1)
  have hbpos : 0 < blindIdx (ell p q) sh := by omega
  have hθ : ∀ i, 1 ≤ i → i ≤ (sh.levelAt (sh.S - 1)).μ →
      R00.theta V (sh.S - 1) i = R00.theta V' (sh.S - 1) i :=
    P02.thetas_congr hc (sh.S - 1) _ (by unfold foldIdx; omega)
  refine ⟨P02.stageIn_congr hc hp cs b x (sh.S - 1) (by omega) (by omega),
    fun la st => ⟨?_, P02.kEnd_congr la _ hθ rfl⟩, fun st => ⟨?_, ?_⟩, ?_, hp _ hbpos hm,
    hc.1 _ hbpos hm⟩
  · funext y
    simp only [R00.FEnd, R00.wordAt]
    rw [P02.foldsN_congr _ _ _ _ _ hθ]
  · have hvec : R00.thetaVec V (sh.S - 1) = R00.thetaVec V' (sh.S - 1) := by
      funext i; exact hθ (i.val + 1) (by omega) (by have := i.isLt; omega)
    simp only [R00.σ2End, hvec]
  · exact P02.runAt_congr hc hp st (sh.S - 1) _ (by unfold foldIdx; omega)
  · funext y
    simp only [R00.W2w, hp (ell p q + 3) (by omega) (by omega)]

theorem gammaClaim_congr {m : ℕ} {V V' : R00.TView F p q sh} (hc : P02.AgrC m V V')
    (hp : P02.AgrP m V V') (hne : sh.levels ≠ []) (hm : blindIdx (ell p q) sh ≤ m) :
    R00.gammaClaim V b sh.last (R00.stageIn V cs b x (sh.S - 1)) ↔
      R00.gammaClaim V' b sh.last (R00.stageIn V' cs b x (sh.S - 1)) := by
  obtain ⟨hst, hFk, hσr, hW, hcell, hγ⟩ := gamma_congr cs b x hc hp hne hm
  unfold R00.gammaClaim
  rw [hst, (hFk _ _).1, (hFk _ _).2, (hσr _).1, (hσr _).2, hW, hcell, hγ]

theorem termOK_congr' {m : ℕ} {V V' : R00.TView F p q sh} (hc : P02.AgrC m V V')
    (hp : P02.AgrP m V V') (hne : sh.levels ≠ []) (hm : blindIdx (ell p q) sh ≤ m)
    (ht : V.cell (termIdx (ell p q) sh) = V'.cell (termIdx (ell p q) sh))
    (Q : QueryTuple sh.last.t sh.last.n) (S2 : QueryTuple sh.aux.t2 sh.aux.n2) :
    P01.termOK b cs x V Q S2 ↔ P01.termOK b cs x V' Q S2 := by
  obtain ⟨hst, hFk, hσr, hW, hcell, hγ⟩ := gamma_congr cs b x hc hp hne hm
  unfold P01.termOK
  rw [hst, (hFk _ _).1, (hFk _ _).2, (hσr _).1, (hσr _).2, hW, hcell, hγ, ht]

end EndFacts

/-! ## 8. The honest end rounds on the full honest view `P02.HV` -/

section HonestEnd
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
  (verifier : QueryFn F p q sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh)
  (ρ : Chals F p q sh)

/-- the fully folded last vector `v^{(S)}` of the honest run (ℕ-indexed) -/
def vH : ℕ → F :=
  R00.foldsN (sh.levelAt (sh.S - 1)).μ (R00.theta (P02.HV b cs verifier x w c ρ) (sh.S - 1))
    (sh.levelAt (sh.S - 1)).μ (P00.colsAt w c (P02.HV b cs verifier x w c ρ) (sh.S - 1)) 0

/-- `F_{S−1} = Enc(v^{(S)})` at the last level (typed at `sh.last`) -/
theorem FEnd_last (hne : sh.levels ≠ []) (y : Fin sh.last.n) :
    R00.FEnd (P02.HV b cs verifier x w c ρ)
        (R00.stageIn (P02.HV b cs verifier x w c ρ) cs b x (sh.S - 1)) sh.last (sh.S - 1) y =
      enc b sh.last.n sh.last.K (fun i => vH b cs verifier x w c ρ i.val) y := by
  have hS := S_pos hne
  have key : ∀ la, sh.levelAt (sh.S - 1) = la → ∀ y : Fin la.n,
      R00.FEnd (P02.HV b cs verifier x w c ρ)
          (R00.stageIn (P02.HV b cs verifier x w c ρ) cs b x (sh.S - 1)) la (sh.S - 1) y =
        enc b la.n la.K (fun i => vH b cs verifier x w c ρ i.val) y := by
    intro la hla
    subst hla
    intro y
    rw [P02.FEnd_H b cs verifier x w c ρ hne (sh.S - 1) (by omega) y]
    rfl
  exact key _ (R00.levelAt_last sh) y

/-- the last stage's end identity `⟨v^{(S)}, k'⟩ + ⟨f2, σ2^{(S)}⟩ = run` (P02 `stage_all`, `end_eq`) -/
theorem run_last (hadm : Adm p q sh) (hsat : cs.Sat x w) :
    (∑ i : Fin sh.last.K, vH b cs verifier x w c ρ i.val *
        R00.kEnd (P02.HV b cs verifier x w c ρ)
          (R00.stageIn (P02.HV b cs verifier x w c ρ) cs b x (sh.S - 1)) sh.last (sh.S - 1) i) +
      (∑ i, P00.f2H w c (P02.GV ρ) cs x i *
        R00.σ2End (P02.HV b cs verifier x w c ρ)
          (R00.stageIn (P02.HV b cs verifier x w c ρ) cs b x (sh.S - 1)) (sh.S - 1) i) =
      R00.runEnd (P02.HV b cs verifier x w c ρ)
        (R00.stageIn (P02.HV b cs verifier x w c ρ) cs b x (sh.S - 1)) (sh.S - 1) := by
  have hne : sh.levels ≠ [] := hadm.2.1
  have hS := S_pos hne
  have hrun := P02.stage_all b cs verifier x w c ρ hadm hsat (P02.one_le_ell hadm.1) (sh.S - 1)
    (by omega) (sh.levelAt (sh.S - 1)).μ 0 (by omega)
  rw [P02.end_eq] at hrun
  have key : ∀ la, sh.levelAt (sh.S - 1) = la →
      (∑ i : Fin la.K, vH b cs verifier x w c ρ i.val *
          R00.kEnd (P02.HV b cs verifier x w c ρ)
            (R00.stageIn (P02.HV b cs verifier x w c ρ) cs b x (sh.S - 1)) la (sh.S - 1) i) +
        (∑ i, P00.f2H w c (P02.GV ρ) cs x i *
          R00.σ2End (P02.HV b cs verifier x w c ρ)
            (R00.stageIn (P02.HV b cs verifier x w c ρ) cs b x (sh.S - 1)) (sh.S - 1) i) =
        R00.runEnd (P02.HV b cs verifier x w c ρ)
          (R00.stageIn (P02.HV b cs verifier x w c ρ) cs b x (sh.S - 1)) (sh.S - 1) := by
    intro la hla
    subst hla
    exact hrun
  exact key _ (R00.levelAt_last sh)

/-- the honest blinder string, read through the full honest view -/
theorem blind_cell (hne : sh.levels ≠ []) (pos : ℕ) (hpos : pos < sh.last.n + sh.n2 + 1) :
    (P02.HV b cs verifier x w c ρ).cell (blindIdx (ell p q) sh) pos =
      P00.blindCell c ((P02.GV ρ).trunc (blindIdx (ell p q) sh - 1)) b cs x pos := by
  have hb := blind_succ (p := p) (q := q) (sh := sh)
  have hend := lastStage_end (p := p) (q := q) hne
  have hlen : pos < len p q sh (blindIdx (ell p q) sh) := by
    show pos < (roundKind (ell p q) sh (blindIdx (ell p q) sh)).cells
    rw [I02.roundKind_blind]
    exact hpos
  rw [P02.honest_cell' b cs verifier x w c ρ _ pos (by omega) (by omega) hlen, I02.roundKind_blind]
  rfl

theorem Ga_H (hne : sh.levels ≠ []) (y : Fin sh.last.n) :
    (P02.HV b cs verifier x w c ρ).cell (blindIdx (ell p q) sh) y.val =
      enc b sh.last.n sh.last.K c.2.2.2.2.2.1 y := by
  rw [blind_cell b cs verifier x w c ρ hne _ (by have := y.isLt; omega)]
  simp only [P00.blindCell, y.isLt, ↓reduceDIte]

theorem G2_H (hne : sh.levels ≠ []) (y : Fin sh.aux.n2) :
    (P02.HV b cs verifier x w c ρ).cell (blindIdx (ell p q) sh) (sh.last.n + y.val) =
      enc b sh.aux.n2 sh.K2 c.2.2.2.2.2.2 y := by
  have hy := y.isLt
  rw [blind_cell b cs verifier x w c ρ hne _ (by simp only [Shape.n2]; omega)]
  simp only [P00.blindCell]
  rw [dif_neg (by omega), dif_pos (by omega)]
  congr 1
  exact Fin.ext (by simp)

/-- the prover's view of the blinder round agrees with `HV` on every round it reads -/
theorem agr_blind :
    P02.AgrC (blindIdx (ell p q) sh - 1) ((P02.GV ρ).trunc (blindIdx (ell p q) sh - 1))
      (P02.HV b cs verifier x w c ρ) :=
  agrC_trans (P02.agrC_trunc_G ρ _) (P02.agrC_HG b cs verifier x w c ρ _).symm

theorem mu'_H (hne : sh.levels ≠ []) :
    (P02.HV b cs verifier x w c ρ).cell (blindIdx (ell p q) sh) (sh.last.n + sh.aux.n2) =
      (∑ i, c.2.2.2.2.2.1 i * R00.kEnd (P02.HV b cs verifier x w c ρ)
          (R00.stageIn (P02.HV b cs verifier x w c ρ) cs b x (sh.S - 1)) sh.last (sh.S - 1) i) +
        ∑ i, c.2.2.2.2.2.2 i * R00.σ2End (P02.HV b cs verifier x w c ρ)
          (R00.stageIn (P02.HV b cs verifier x w c ρ) cs b x (sh.S - 1)) (sh.S - 1) i := by
  have hS := S_pos hne
  have hend := lastStage_end (p := p) (q := q) hne
  rw [blind_cell b cs verifier x w c ρ hne _ (by simp only [Shape.n2]; omega)]
  simp only [P00.blindCell]
  rw [dif_neg (by omega), dif_neg (by omega)]
  have h := agr_blind b cs verifier x w c ρ
  obtain ⟨hk, hσ⟩ := P02.stageIn_kerσ_congr h cs b x (sh.S - 1) (by omega) (by omega)
  have hθ : ∀ i, 1 ≤ i → i ≤ (sh.levelAt (sh.S - 1)).μ →
      R00.theta ((P02.GV ρ).trunc (blindIdx (ell p q) sh - 1)) (sh.S - 1) i =
        R00.theta (P02.HV b cs verifier x w c ρ) (sh.S - 1) i :=
    P02.thetas_congr h (sh.S - 1) _ (by unfold foldIdx; omega)
  have hvec : R00.thetaVec ((P02.GV ρ).trunc (blindIdx (ell p q) sh - 1)) (sh.S - 1) =
      R00.thetaVec (P02.HV b cs verifier x w c ρ) (sh.S - 1) := by
    funext i; exact hθ (i.val + 1) (by omega) (by have := i.isLt; omega)
  simp only [P00.muPrimeH, P00.kLast, P00.σ2Last, P02.kEnd_congr sh.last (sh.S - 1) hθ hk,
    R00.σ2End, hσ, hvec]

/-- the honest terminal string, read through the full honest view -/
theorem term_cell (pos : ℕ) (hpos : pos < sh.NS + sh.K2) :
    (P02.HV b cs verifier x w c ρ).cell (termIdx (ell p q) sh) pos =
      P00.termCell w c ((P02.GV ρ).trunc (termIdx (ell p q) sh - 1)) cs x pos := by
  have hb := blind_succ (p := p) (q := q) (sh := sh)
  have hlen : pos < len p q sh (termIdx (ell p q) sh) := by
    show pos < (roundKind (ell p q) sh (termIdx (ell p q) sh)).cells
    rw [I02.roundKind_term]
    exact hpos
  rw [P02.honest_cell' b cs verifier x w c ρ _ pos (by rw [term_eq]; omega) (le_of_eq (term_eq)) hlen,
    I02.roundKind_term]
  rfl

/-- the prover's view of the terminal round agrees with `HV` on every round it reads -/
theorem agr_term :
    P02.AgrC (termIdx (ell p q) sh - 1) ((P02.GV ρ).trunc (termIdx (ell p q) sh - 1))
      (P02.HV b cs verifier x w c ρ) :=
  agrC_trans (P02.agrC_trunc_G ρ _) (P02.agrC_HG b cs verifier x w c ρ _).symm

theorem term_parts (hne : sh.levels ≠ []) :
    ((P02.GV ρ).trunc (termIdx (ell p q) sh - 1)).fch (blindIdx (ell p q) sh) =
        (P02.HV b cs verifier x w c ρ).fch (blindIdx (ell p q) sh) ∧
      (∀ i : Fin sh.NS, P00.vLast w c ((P02.GV ρ).trunc (termIdx (ell p q) sh - 1)) i =
        vH b cs verifier x w c ρ i.val) ∧
      P00.f2H w c ((P02.GV ρ).trunc (termIdx (ell p q) sh - 1)) cs x = P00.f2H w c (P02.GV ρ) cs x := by
  have hS := S_pos hne
  have hend := lastStage_end (p := p) (q := q) hne
  have hb := blind_succ (p := p) (q := q) (sh := sh)
  have ht : termIdx (ell p q) sh - 1 = blindIdx (ell p q) sh := by rw [term_eq]; omega
  have hbs := P02.stageBase_ge (ell p q) sh (sh.S - 1)
  have h := agr_term b cs verifier x w c ρ
  refine ⟨h.1 _ (by omega) (by omega), fun i => ?_,
    P02.f2H_congr cs x w c (P02.agrC_trunc_G ρ _) (by omega)⟩
  have hθ : ∀ j, 1 ≤ j → j ≤ (sh.levelAt (sh.S - 1)).μ →
      R00.theta ((P02.GV ρ).trunc (termIdx (ell p q) sh - 1)) (sh.S - 1) j =
        R00.theta (P02.HV b cs verifier x w c ρ) (sh.S - 1) j :=
    P02.thetas_congr h (sh.S - 1) _ (by unfold foldIdx; omega)
  simp only [P00.vLast, P00.vEnd, vH]
  rw [P02.colsAt_congr_m w c h (sh.S - 1) (by omega) (by omega), P02.foldsN_congr _ _ _ _ _ hθ]

theorem ua_H (hne : sh.levels ≠ []) (i : Fin sh.NS) :
    (P02.HV b cs verifier x w c ρ).cell (termIdx (ell p q) sh) i.val =
      c.2.2.2.2.2.1 i + (P02.HV b cs verifier x w c ρ).fch (blindIdx (ell p q) sh) *
        vH b cs verifier x w c ρ i.val := by
  obtain ⟨hγ, hv, -⟩ := term_parts b cs verifier x w c ρ hne
  rw [term_cell b cs verifier x w c ρ _ (by have := i.isLt; omega)]
  simp only [P00.termCell, i.isLt, ↓reduceDIte, hγ, hv]

theorem u2_H (hne : sh.levels ≠ []) (i : Fin sh.K2) :
    (P02.HV b cs verifier x w c ρ).cell (termIdx (ell p q) sh) (sh.NS + i.val) =
      c.2.2.2.2.2.2 i + (P02.HV b cs verifier x w c ρ).fch (blindIdx (ell p q) sh) *
        P00.f2H w c (P02.GV ρ) cs x i := by
  obtain ⟨hγ, -, hf⟩ := term_parts b cs verifier x w c ρ hne
  have hi := i.isLt
  rw [term_cell b cs verifier x w c ρ _ (by omega)]
  simp only [P00.termCell, hγ, hf]
  rw [dif_neg (by omega), dif_pos (by omega)]
  simp only [Nat.add_sub_cancel_left]

/-- **honest blinder claim** `C_γ` on the full honest view -/
theorem gamma_H (hadm : Adm p q sh) (hsat : cs.Sat x w) :
    R00.gammaClaim (P02.HV b cs verifier x w c ρ) b sh.last
      (R00.stageIn (P02.HV b cs verifier x w c ρ) cs b x (sh.S - 1)) := by
  have hne : sh.levels ≠ [] := hadm.2.1
  set γ := (P02.HV b cs verifier x w c ρ).fch (blindIdx (ell p q) sh) with hγ
  refine ⟨fun i => c.2.2.2.2.2.1 i + γ * vH b cs verifier x w c ρ i.val,
    fun i => c.2.2.2.2.2.2 i + γ * P00.f2H w c (P02.GV ρ) cs x i, ?_, ?_, ?_⟩
  · have hw : (fun (y : Fin sh.last.n) (_ : Fin 1) =>
        (fun y : Fin sh.last.n => (P02.HV b cs verifier x w c ρ).cell (blindIdx (ell p q) sh) y.val) y +
          γ * R00.FEnd (P02.HV b cs verifier x w c ρ)
            (R00.stageIn (P02.HV b cs verifier x w c ρ) cs b x (sh.S - 1)) sh.last (sh.S - 1) y) =
        encInter b sh.last.n sh.last.K 1
          (fun _ => fun i => c.2.2.2.2.2.1 i + γ * vH b cs verifier x w c ρ i.val) := by
      funext y _
      simp only [encInter]
      rw [Ga_H b cs verifier x w c ρ hne y, FEnd_last b cs verifier x w c ρ hne y]
      exact (enc_lin b _ _ _ (fun i => vH b cs verifier x w c ρ i.val) γ y).symm
    rw [hw]
    exact P02.close_self _ _ _ _ _ _
  · have hw : (fun (y : Fin sh.aux.n2) (_ : Fin 1) =>
        (fun y : Fin sh.aux.n2 =>
          (P02.HV b cs verifier x w c ρ).cell (blindIdx (ell p q) sh) (sh.last.n + y.val)) y +
          γ * R00.W2w (P02.HV b cs verifier x w c ρ) y) =
        encInter b sh.aux.n2 sh.K2 1
          (fun _ => fun i => c.2.2.2.2.2.2 i + γ * P00.f2H w c (P02.GV ρ) cs x i) := by
      funext y _
      simp only [encInter]
      rw [G2_H b cs verifier x w c ρ hne y, P02.W2w_H b cs verifier x w c ρ hne]
      exact (enc_lin b _ _ _ (P00.f2H w c (P02.GV ρ) cs x) γ y).symm
    rw [hw]
    exact P02.close_self _ _ _ _ _ _
  · rw [mu'_H b cs verifier x w c ρ hne]
    exact R07.termHonest_holds sh.last.K sh.K2 c.2.2.2.2.2.1 (fun i => vH b cs verifier x w c ρ i.val)
      c.2.2.2.2.2.2 (P00.f2H w c (P02.GV ρ) cs x) _ _ _ γ (run_last b cs verifier x w c ρ hadm hsat)

/-- **honest terminal checks** on the full honest view, for EVERY pair of query tuples -/
theorem termOK_H (hadm : Adm p q sh) (hsat : cs.Sat x w) (Q : QueryTuple sh.last.t sh.last.n)
    (S2 : QueryTuple sh.aux.t2 sh.aux.n2) :
    P01.termOK b cs x (P02.HV b cs verifier x w c ρ) Q S2 := by
  have hne : sh.levels ≠ [] := hadm.2.1
  set γ := (P02.HV b cs verifier x w c ρ).fch (blindIdx (ell p q) sh) with hγ
  have hua : (fun i : Fin sh.last.K => (P02.HV b cs verifier x w c ρ).cell (termIdx (ell p q) sh) i.val) =
      fun i => c.2.2.2.2.2.1 i + γ * vH b cs verifier x w c ρ i.val :=
    funext fun i => ua_H b cs verifier x w c ρ hne i
  have hu2 : (fun i : Fin sh.K2 =>
      (P02.HV b cs verifier x w c ρ).cell (termIdx (ell p q) sh) (sh.NS + i.val)) =
      fun i => c.2.2.2.2.2.2 i + γ * P00.f2H w c (P02.GV ρ) cs x i :=
    funext fun i => u2_H b cs verifier x w c ρ hne i
  unfold P01.termOK TermChecks
  rw [hua, hu2]
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · rw [mu'_H b cs verifier x w c ρ hne]
    exact R07.termHonest_holds sh.last.K sh.K2 c.2.2.2.2.2.1 (fun i => vH b cs verifier x w c ρ i.val)
      c.2.2.2.2.2.2 (P00.f2H w c (P02.GV ρ) cs x) _ _ _ γ (run_last b cs verifier x w c ρ hadm hsat)
  · have e := enc_lin b sh.last.n sh.last.K c.2.2.2.2.2.1 (fun i => vH b cs verifier x w c ρ i.val) γ (Q i)
    beta_reduce
    rw [Ga_H b cs verifier x w c ρ hne, FEnd_last b cs verifier x w c ρ hne]
    exact e
  · have e := enc_lin b sh.aux.n2 sh.K2 c.2.2.2.2.2.2 (P00.f2H w c (P02.GV ρ) cs x) γ (S2 i)
    beta_reduce
    rw [G2_H b cs verifier x w c ρ hne, P02.W2w_H b cs verifier x w c ρ hne]
    exact e

end HonestEnd

/-! ## 9. The frozen target -/

section Main
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- **P03** (frozen `G06R2.P03.Target`, rev 5+: premises `Adm p q sh`, `UHyps b sh`) for the P00
honest prover, the P01 verifier and the R00 claim chain, for every characteristic-two finite field,
constraint system, code family and shape: for every satisfying `(x, w)`, all coins and all
challenges (zeros and repeated query positions included), the claim chain holds on the honest
prefix at every switch round, at the blinder round and at the terminal round `k`, where `C k` is
the verifier's decision — this is perfect completeness of the decision bit. -/
theorem target [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) :
    G06R2.P03.Target (sh := sh) cs b (P00.prover b cs) (P01.verifier b cs)
      (R00.chain cs b (P01.verifier b cs)) := by
  intro hadm hU x w c ρ hsat r h h1 hr
  have hne : sh.levels ≠ [] := hadm.2.1
  have hS := S_pos hne
  have hend := lastStage_end (p := p) (q := q) hne
  have hbl := blind_succ (p := p) (q := q) (sh := sh)
  have hbs := P02.stageBase_ge (ell p q) sh (sh.S - 1)
  rcases I02.partition_all (ell p q) sh hne r h1 h with hr' | hr' | ⟨s, hs, rfl⟩ | rfl | hr'
  · exact absurd (Or.inl hr') hr
  · exact absurd (Or.inr hr') hr
  · -- switch round `s → s+1`: `SwitchAfter` ⟸ P02's stage-`(s+1)` start claim
    have hk := P02.switchIdx_lt (p := p) (q := q) hne s hs
    rw [R00.chain_of_ne cs b _ (by omega)]
    change R00.claimAt (R00.viewOf ((P02.hpf b cs (P01.verifier b cs) x w c ρ).take _ h) (ρ.take _ h))
      cs b x _
    rw [R00.viewOf_take]
    have hc := P02.agrC_trunc (P02.HV b cs (P01.verifier b cs) x w c ρ) (switchIdx (ell p q) sh s)
    have hp := P02.agrP_trunc (P02.HV b cs (P01.verifier b cs) x w c ρ) (switchIdx (ell p q) sh s)
    have hsb := R00.stageBase_succ (ell p q) sh s (by omega)
    have hb := P02.stageBase_ge (ell p q) sh s
    rw [R00.claimAt, I02.roundKind_switch (ell p q) sh hs]
    simp only [R00.claimOfKind]
    rw [P02.D2_congr hp (by unfold switchIdx; omega) b]
    obtain ⟨f2, hD2, hcl⟩ := P02.claimFold_H b cs (P01.verifier b cs) x w c ρ hadm hU hsat
      (P02.one_le_ell hadm.1) (s + 1) 0 hs (Nat.zero_le _)
    refine ⟨f2, hD2, ?_⟩
    apply (R00.switchClaim_iff_start M01.stageStart_holds b _ s _ f2).1
    change R00.foldClaim _ b (sh.levelAt (s + 1)) (s + 1) 0
      (R00.stageIn ((P02.HV b cs (P01.verifier b cs) x w c ρ).trunc (switchIdx (ell p q) sh s))
        cs b x (s + 1)) f2
    rw [P02.stageIn_congr hc hp cs b x (s + 1) hs (by unfold switchIdx; omega)]
    exact (P02.foldClaim_congr b (sh.levelAt (s + 1)) (s + 1) 0 _ f2
      (fun i h1 h2 => absurd h1 (by omega)) rfl).2 hcl
  · -- blinder round `k − 1`: `C_γ`
    rw [R00.chain_of_ne cs b _ (by omega)]
    change R00.claimAt (R00.viewOf ((P02.hpf b cs (P01.verifier b cs) x w c ρ).take _ h) (ρ.take _ h))
      cs b x _
    rw [R00.viewOf_take]
    have hc := P02.agrC_trunc (P02.HV b cs (P01.verifier b cs) x w c ρ) (blindIdx (ell p q) sh)
    have hp := P02.agrP_trunc (P02.HV b cs (P01.verifier b cs) x w c ρ) (blindIdx (ell p q) sh)
    rw [R00.claimAt, I02.roundKind_blind]
    show R00.gammaClaim _ b sh.last (R00.stageIn _ cs b x (sh.S - 1))
    rw [gammaClaim_congr cs b x hc hp hne le_rfl]
    exact gamma_H b cs (P01.verifier b cs) x w c ρ hadm hsat
  · -- terminal round `k`: the decision bit
    have hk : r = roundsOf p q sh := hr'
    subst hk
    rw [P01.chain_last_eq_decisionCore b cs (P00.prover b cs), P01.decisionCore_iff]
    change P01.termOK b cs x (R00.viewOf ((P02.hpf b cs (P01.verifier b cs) x w c ρ).take _ h)
      (ρ.take _ h)) _ _
    rw [R00.viewOf_take]
    have hc := P02.agrC_trunc (P02.HV b cs (P01.verifier b cs) x w c ρ) (roundsOf p q sh)
    have hp := P02.agrP_trunc (P02.HV b cs (P01.verifier b cs) x w c ρ) (roundsOf p q sh)
    rw [termOK_congr' cs b x hc hp hne (by omega) (hp _ (roundsOf_pos p q sh) le_rfl)]
    exact termOK_H b cs (P01.verifier b cs) x w c ρ hadm hsat _ _

/-- **P03 at the H00 instantiation** `(idx.denote, P.code, P.shape)` -/
theorem target_params [CharP F 2] (P : Params F p q) (idx : SparseIndex F p q) :
    G06R2.P03.Target (sh := P.shape) idx.denote P.code (P00.prover P.code idx.denote)
      (P01.verifier P.code idx.denote)
      (R00.chain idx.denote P.code (P01.verifier P.code idx.denote)) :=
  target idx.denote P.code

/-- **perfect completeness of the decision bit** (the `r = k` case, unfolded): for admissible shapes,
`UHyps`, and `Sat x w`, the honest transcript is accepted for every coin and challenge -/
theorem decision_honest [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (hadm : Adm p q sh) (hU : UHyps b sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh)
    (ρ : Chals F p q sh) (hsat : cs.Sat x w) :
    (mkIOP (P00.prover b cs) (P01.verifier b cs)).decision x
      ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w c ρ) ρ = true := by
  have h := target cs b hadm hU x w c ρ hsat (roundsOf p q sh) le_rfl (roundsOf_pos p q sh)
    (by
      have hne : sh.levels ≠ [] := hadm.2.1
      have := P02.rounds_ge (p := p) (q := q) hne
      rintro (h' | ⟨s, j, hs, -, hj, he⟩)
      · omega
      · have := P02.foldIdx_lt (p := p) (q := q) hne s j hs hj; omega)
  rw [R00.chain_last cs b (P00.prover b cs) (P01.verifier b cs)] at h
  exact h

end Main

end Zook.Char2.Capstone.P03
