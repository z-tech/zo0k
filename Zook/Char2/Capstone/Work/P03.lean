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


open IOPContract Zook.Char2.Bsm2 G06R2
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

theorem ell_zero : ell 0 0 = 0 := rfl

theorem rounds_shE : roundsOf 0 0 shE = 6 := rfl

theorem kind2 : roundKind (ell 0 0) shE 2 = .maskSum := rfl
theorem kind3 : roundKind (ell 0 0) shE 3 = .commitW2 4 := rfl
theorem kind4 : roundKind (ell 0 0) shE 4 = .gadget := rfl
theorem kind5 : roundKind (ell 0 0) shE 5 = .blinders 6 := rfl

theorem blindIdx_shE : blindIdx (ell 0 0) shE = 5 := rfl

section Field
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- the identity-generator code family (`gen x i = [x = i]`) -/
def idCode : CodeFam F := fun _ _ x i => if (x : ℕ) = (i : ℕ) then 1 else 0

theorem enc_idCode (n : ℕ+) (K : ℕ) (u : Fin K → F) (x : Fin n) (i : Fin K) (h : (x : ℕ) = i) :
    enc idCode n K u x = u i := by
  simp [enc, idCode, h, Fin.val_inj]

/-- `UHyps idCode shE` holds: no level codes, and the `W2` code (`n2 = K2 = 4`, radius 0) is the
identity, which separates every pair of distinct interleaved messages in some row -/
theorem uhyps_idCode : UHyps (idCode (F := F)) shE := by
  refine ⟨fun l hl => by simp [shE] at hl, ?_⟩
  exact (C02.LevelCodeFacts.systematic_unique _ (fun _ _ => rfl) (show 4 ≤ 4 from le_rfl) rfl).2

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

/-- a cell of the prover's round-`(r+1)` string, given the round kind -/
theorem cellD_prover (x : Fin 0 → F) (w : Fin 0 → F) (c : Coins F 0 0 shE) {r : ℕ}
    (ρ : Seq (Rand F 0 0 shE) r) {k : RoundKind} (hk : roundKind (ell 0 0) shE (r + 1) = k)
    (i : ℕ) (hi : i < k.cells) :
    R00.cellD (P00.prover idCode cs x w c r ρ) i = P00.proverKind idCode cs x w c (P00.chv ρ) k i := by
  have hL : i < len 0 0 shE (r + 1) := by simpa only [len, hk] using hi
  rw [R00.cellD, dif_pos hL]
  exact P00.prover_of_kind idCode cs x w c ρ hk ⟨i, hL⟩

/-- cells of the honest-transcript view (round `r + 1 ≤ m`, kind `k`) are the prover's cells -/
theorem cell_honest (x : Fin 0 → F) (w : Fin 0 → F) (c : Coins F 0 0 shE) (ρ : Chals F 0 0 shE)
    {m : ℕ} (hm : m ≤ roundsOf 0 0 shE) (r : ℕ) (hr : r < m) {k : RoundKind}
    (hk : roundKind (ell 0 0) shE (r + 1) = k) (i : ℕ) (hi : i < k.cells) :
    (R00.viewOf (((mkIOP (P00.prover idCode cs) verifier).honest x w c ρ).take m hm)
        (ρ.take m hm)).cell (r + 1) i =
      P00.proverKind idCode cs x w c (P00.chv (ρ.take r (by omega))) k i := by
  simp only [R00.viewOf, dif_pos (show 0 < r + 1 ∧ r + 1 ≤ m by omega)]
  exact cellD_prover cs x w c _ hk i hi

/-- the honest `W2` message vanishes for `c0` (`ρ1 = ρ2 = 0`, no pads, no stage masks) -/
theorem f2H_c0 (w : Fin 0 → F) (V : R00.TView F 0 0 shE) (x : Fin 0 → F) :
    P00.f2H w (c0 (F := F)) V cs x = 0 := by
  funext i
  simp [P00.f2H, P00.f2Of, c0, P00.maskCell, Finset.univ_eq_empty, show shE.levels.length = 0 from rfl]

/-- radius-0 closeness to a word under the identity `W2` code reads the word back -/
theorem close_idCode {cols : Fin 1 → Fin shE.K2 → F} {W : Fin shE.aux.n2 → F}
    (h : Close idCode shE.aux.n2 shE.K2 1 0 cols fun x _ => W x) (i : Fin shE.K2) :
    cols 0 i = W ⟨i, i.isLt⟩ := by
  have hy := Finset.eq_empty_iff_forall_notMem.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp h))
    ⟨i, i.isLt⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hy
  simpa only [encInter, enc_idCode shE.aux.n2 shE.K2 (cols 0) ⟨i, i.isLt⟩ i rfl] using hy 0

/-! ## 4. The honest transcript at `shE`: `W2 = 0` and the batched claim value `µ = 1` -/

/-- the honest `W2` read through any claim view of a prefix of length `m ≥ 3` is `0` -/
theorem W2w_honest {m : ℕ} (hm : m ≤ roundsOf 0 0 shE) (h3 : 3 ≤ m) (y : Fin shE.aux.n2) :
    R00.W2w (R00.viewOf (((mkIOP (P00.prover idCode cs) verifier).honest 0 0 c0 ρ0).take m hm)
      ((ρ0 (F := F)).take m hm)) y = 0 := by
  rw [R00.W2w, show ell 0 0 + 3 = 2 + 1 from rfl,
    cell_honest cs verifier 0 0 c0 ρ0 hm 2 (by omega) kind3 _ y.isLt]
  simp [P00.proverKind, f2H_c0, enc]

/-- the verifier's batched claim value `µ = muBatch` read from the honest transcript (prefix of
length `m ≥ 4`) is `1`: with `ε = 0`, `λ = η = 1`, `ρ1 = ρ2 = 0`, `R = µ̃ = m_0 = 1`, char 2 -/
theorem muBatch_honest {m : ℕ} (hm : m ≤ roundsOf 0 0 shE) (h4 : 4 ≤ m) :
    muBatch cs (R00.pub (R00.viewOf (((mkIOP (P00.prover idCode cs) verifier).honest 0 0 c0 ρ0).take m hm)
      ((ρ0 (F := F)).take m hm)) 0) = 1 := by
  set V := R00.viewOf (((mkIOP (P00.prover idCode cs) verifier).honest 0 0 c0 ρ0).take m hm)
    ((ρ0 (F := F)).take m hm) with hV
  have hfch : ∀ n, 0 < n → n ≤ m → V.fch n = fieldVal (roundKind (ell 0 0) shE n) := fch_ρ0 hm _
  have hlam : (R00.pub V 0).lam = 1 := (hfch 3 (by norm_num) (by omega)).trans rfl
  have heta : (R00.pub V 0).η = 1 := (hfch 4 (by norm_num) (by omega)).trans rfl
  have heps : (R00.pub V 0).ε = 0 := (hfch 2 (by norm_num) (by omega)).trans rfl
  have hR : (R00.pub V 0).R = 1 := by
    rw [show (R00.pub V 0).R = V.cell (1 + 1) 0 from rfl,
      cell_honest cs verifier 0 0 c0 ρ0 hm 1 (by omega) kind2 0 (by simp [RoundKind.cells])]
    simp [P00.proverKind, frontObsMu, coin, c0, ell_zero]
  have hα : R00.alpha (P00.chv ((ρ0 (F := F)).take 3 (by omega))) = (R00.pub V 0).α :=
    funext fun i => i.elim0
  -- `(T, U) = λ·(a, b)` with `(a, b) = (Ãz, B̃z)(α)` of the (empty) witness, so both residuals vanish
  have hTU : (R00.pub V 0).T + (R00.pub V 0).lam * zA cs (R00.pub V 0) 0 = 0 ∧
      (R00.pub V 0).U + (R00.pub V 0).lam * zB cs (R00.pub V 0) 0 = 0 := by
    rw [show (R00.pub V 0).T = V.cell (3 + 1) 0 from rfl, show (R00.pub V 0).U = V.cell (3 + 1) 1 from rfl,
      cell_honest cs verifier 0 0 c0 ρ0 hm 3 (by omega) kind4 0 (by simp [RoundKind.cells]),
      cell_honest cs verifier 0 0 c0 ρ0 hm 3 (by omega) kind4 1 (by simp [RoundKind.cells]), hlam]
    have hl3 : (P00.chv ((ρ0 (F := F)).take 3 (by omega))).fch (ell 0 0 + 3) = 1 := rfl
    simp [P00.proverKind, P00.aAt, P00.bAt, zA, zB, c0, hα, hl3, CharTwo.add_self_eq_zero,
      show ∀ y, (R00.pub V y).x = y from fun _ => rfl]
  simp only [muBatch]
  rw [hTU.1, hTU.2, hlam, heta, heps, hR]
  ring

theorem sat_zero : cs.Sat (0 : Fin 0 → F) (0 : Fin 0 → F) := fun i => i.elim (·.elim0) (·.elim0)

/-! ## 5. The refutation of P03 (blinder round `r = 5 = blindIdx`) -/

/-- **CONTROL: the rev-4 P03 body is false** for the integrated slots (P00 prover, R00 chain), for
every characteristic-two finite field, every constraint system with `p = q = 0` and every verifier
(the no-level shape `shE` is not admissible: rev 5 added `Adm`). -/
theorem p03_preRepair_false :
    ¬ preP03 cs (idCode (F := F)) (P00.prover idCode cs) verifier
        (R00.chain cs idCode verifier) := by
  intro hT
  have hm : 5 ≤ roundsOf 0 0 shE := by decide
  have hC := hT uhyps_idCode 0 0 c0 ρ0 (sat_zero cs) 5 hm (by norm_num)
    fun h => h.elim (absurd · (by decide)) fun ⟨s, _, hs, _⟩ => Nat.not_lt_zero s hs
  rw [R00.chain_of_ne cs idCode verifier (by decide), R00.claimAt_of_kind _ _ _ _ kind5] at hC
  set V := R00.viewOf (((mkIOP (P00.prover idCode cs) verifier).honest 0 0 c0 ρ0).take 5 hm)
    ((ρ0 (F := F)).take 5 hm) with hV
  -- the claim after the blinder round is `C_γ` at stage `S − 1 = 0`
  change R00.gammaClaim V idCode shE.last (R00.stageIn V cs idCode 0 0) at hC
  obtain ⟨va, v2, -, hc2, hsum⟩ := hC
  -- the blinder string `G_a ‖ G2 ‖ µ'` is zero (`g_a = g2 = 0`), and γ = 1
  have hB0 : ∀ i, i < 6 → V.cell (blindIdx (ell 0 0) shE) i = 0 := fun i hi => by
    rw [show blindIdx (ell 0 0) shE = 4 + 1 from rfl,
      cell_honest cs verifier 0 0 c0 ρ0 hm 4 (by norm_num) kind5 i hi]
    simp [P00.proverKind, P00.blindCell, P00.muPrimeH, enc, c0]
    exact fun _ => Finset.sum_eq_zero fun _ _ => zero_mul _
  have hγ : V.fch (blindIdx (ell 0 0) shE) = 1 := (fch_ρ0 hm _ 5 (by norm_num) le_rfl).trans rfl
  -- from `Close` at radius 0 with the identity code: `v2 = G2 + γ W2 = 0`
  have hv2 : v2 = 0 := funext fun i => by
    have hi : (i : ℕ) < 4 := i.isLt
    rw [show v2 i = _ from close_idCode hc2 i]
    beta_reduce
    rw [hB0 _ (by change 1 + (i : ℕ) < 6; omega), W2w_honest cs verifier hm (by norm_num)]
    simp
  -- the running claim at the stage end: `run = µ = 1` (`μ = 0` folds, `start0.run = muBatch`)
  have hrun : R00.runEnd V (R00.stageIn V cs idCode 0 0) (shE.S - 1) = 1 :=
    muBatch_honest cs verifier hm (by norm_num)
  -- `(Σ_{Fin 0} va·k') + ⟨v2, σ2⟩ = µ' + γ·run` becomes `0 = 1`
  have : IsEmpty (Fin shE.last.K) := Fin.isEmpty'
  rw [hv2, hB0 _ (by decide), hγ, hrun] at hsum
  simp at hsum

/-! ## 6. The same instance refutes P02 (the `η` round `r = ℓ + 4 = 4`; shared obstruction) -/

/-- **CONTROL: the rev-4 P02 body is false** at the same instance (reported for the coordinator; P02
itself is another worker's card): the honest `η` claim `⟨V1,σ1⟩ + ⟨f2,σ2Init⟩ = µ` fails since
`K0 = 0` (so `⟨V1,σ1⟩ = 0`), `D2 = some 0` and `µ = 1`. -/
theorem p02_preRepair_false :
    ¬ preP02 cs (idCode (F := F)) (P00.prover idCode cs) verifier
        (R00.chain cs idCode verifier) := by
  intro hT
  have hm : 4 ≤ roundsOf 0 0 shE := by decide
  have hC := hT uhyps_idCode 0 0 c0 ρ0 (sat_zero cs) 4 hm (by norm_num) (Or.inl le_rfl)
  rw [R00.chain_of_ne cs idCode verifier (by decide), R00.claimAt_of_kind _ _ _ _ kind4] at hC
  obtain ⟨V1, f2, -, hD2, hsum⟩ := hC
  -- `D2 = some f2` ⇒ `f2` is (the first column of) a radius-0 decoding of `W2 = 0` ⇒ `f2 = 0`
  have hf2 : f2 = 0 := by
    simp only [R00.D2, decSpec] at hD2
    split at hD2
    · rename_i h
      obtain rfl := Option.some.inj hD2
      exact funext fun i => (close_idCode h.exists.choose_spec i).trans
        (W2w_honest cs verifier hm (by norm_num) _)
    · simp at hD2
  have : IsEmpty (Fin shE.level0.K) := Fin.isEmpty'
  rw [hf2, muBatch_honest cs verifier hm (by norm_num)] at hsum
  simp at hsum

end Field

/-- the control shape is not admissible (so the rev-5 premise `Adm` excludes it) -/
theorem shE_not_adm (p q : ℕ) : ¬ Adm p q shE := fun h => h.2.1 rfl

end Control

/-! ## 7. Generic facts for the end rounds -/

section EndFacts
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

theorem S_pos (hne : sh.levels ≠ []) : 0 < sh.S := List.length_pos_iff.2 hne

theorem blind_succ : blindIdx (ell p q) sh + 1 = roundsOf p q sh := rfl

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
  revert y
  rw [← R00.levelAt_last sh]
  exact P02.FEnd_H b cs verifier x w c ρ hne (sh.S - 1) (by omega)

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
  have hS := S_pos hadm.2.1
  have hrun := P02.stage_all b cs verifier x w c ρ hadm hsat (P02.one_le_ell hadm.1) (sh.S - 1)
    (by omega) (sh.levelAt (sh.S - 1)).μ 0 (by omega)
  rw [P02.end_eq] at hrun
  rw [← R00.levelAt_last sh]
  exact hrun

theorem Ga_H (hne : sh.levels ≠ []) (y : Fin sh.last.n) :
    (P02.HV b cs verifier x w c ρ).cell (blindIdx (ell p q) sh) y.val =
      enc b sh.last.n sh.last.K c.2.2.2.2.2.1 y := by
  rw [P02.honest_kind b cs verifier x w c ρ (I02.roundKind_blind _ _) _
    (by have := y.isLt; simp only [RoundKind.cells]; omega)]
  simp only [P00.proverKind, P00.blindCell, y.isLt, ↓reduceDIte]

theorem G2_H (hne : sh.levels ≠ []) (y : Fin sh.aux.n2) :
    (P02.HV b cs verifier x w c ρ).cell (blindIdx (ell p q) sh) (sh.last.n + y.val) =
      enc b sh.aux.n2 sh.K2 c.2.2.2.2.2.2 y := by
  rw [P02.honest_kind b cs verifier x w c ρ (I02.roundKind_blind _ _) _
    (by have := y.isLt; simp only [Shape.n2, RoundKind.cells]; omega)]
  simp [P00.proverKind, P00.blindCell]

/-- the prover's view of a round agrees with `HV` on every round it reads -/
theorem agr_trunc (m : ℕ) : P02.AgrC m ((P02.GV ρ).trunc m) (P02.HV b cs verifier x w c ρ) :=
  P02.agrC_trunc_G ρ m

theorem mu'_H (hne : sh.levels ≠ []) :
    (P02.HV b cs verifier x w c ρ).cell (blindIdx (ell p q) sh) (sh.last.n + sh.aux.n2) =
      (∑ i, c.2.2.2.2.2.1 i * R00.kEnd (P02.HV b cs verifier x w c ρ)
          (R00.stageIn (P02.HV b cs verifier x w c ρ) cs b x (sh.S - 1)) sh.last (sh.S - 1) i) +
        ∑ i, c.2.2.2.2.2.2 i * R00.σ2End (P02.HV b cs verifier x w c ρ)
          (R00.stageIn (P02.HV b cs verifier x w c ρ) cs b x (sh.S - 1)) (sh.S - 1) i := by
  have hS := S_pos hne
  have hend := lastStage_end (p := p) (q := q) hne
  rw [P02.honest_kind b cs verifier x w c ρ (I02.roundKind_blind _ _) _
    (by simp only [Shape.n2, RoundKind.cells]; omega)]
  simp only [P00.proverKind, P00.blindCell]
  rw [dif_neg (by omega), dif_neg (by omega)]
  have h := agr_trunc b cs verifier x w c ρ (blindIdx (ell p q) sh - 1)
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

theorem term_parts (hne : sh.levels ≠ []) :
    ((P02.GV ρ).trunc (termIdx (ell p q) sh - 1)).fch (blindIdx (ell p q) sh) =
        (P02.HV b cs verifier x w c ρ).fch (blindIdx (ell p q) sh) ∧
      (∀ i : Fin sh.NS, P00.vLast w c ((P02.GV ρ).trunc (termIdx (ell p q) sh - 1)) i =
        vH b cs verifier x w c ρ i.val) ∧
      P00.f2H w c ((P02.GV ρ).trunc (termIdx (ell p q) sh - 1)) cs x = P00.f2H w c (P02.GV ρ) cs x := by
  have hS := S_pos hne
  have hend := lastStage_end (p := p) (q := q) hne
  have hb := blind_succ (p := p) (q := q) (sh := sh)
  have ht : termIdx (ell p q) sh - 1 = blindIdx (ell p q) sh := by rw [M02.termIdx_eq_rounds]; omega
  have hbs := P02.stageBase_ge (ell p q) sh (sh.S - 1)
  have h := agr_trunc b cs verifier x w c ρ (termIdx (ell p q) sh - 1)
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
  rw [P02.honest_kind b cs verifier x w c ρ (I02.roundKind_term _ _) _
    (by have := i.isLt; simp only [RoundKind.cells]; omega)]
  simp only [P00.proverKind, P00.termCell, i.isLt, ↓reduceDIte, hγ, hv]

theorem u2_H (hne : sh.levels ≠ []) (i : Fin sh.K2) :
    (P02.HV b cs verifier x w c ρ).cell (termIdx (ell p q) sh) (sh.NS + i.val) =
      c.2.2.2.2.2.2 i + (P02.HV b cs verifier x w c ρ).fch (blindIdx (ell p q) sh) *
        P00.f2H w c (P02.GV ρ) cs x i := by
  obtain ⟨hγ, -, hf⟩ := term_parts b cs verifier x w c ρ hne
  rw [P02.honest_kind b cs verifier x w c ρ (I02.roundKind_term _ _) _
    (by have := i.isLt; simp only [RoundKind.cells]; omega)]
  simp [P00.proverKind, P00.termCell, hγ, hf]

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
  · simp only [Ga_H b cs verifier x w c ρ hne, FEnd_last b cs verifier x w c ρ hne]
    exact enc_lin _ _ _ _ _ _ _
  · simp only [G2_H b cs verifier x w c ρ hne, P02.W2w_H b cs verifier x w c ρ hne]
    exact enc_lin _ _ _ _ _ _ _

end HonestEnd


end Zook.Char2.Capstone.P03
