import Zook.Char2.Capstone.Work.P03

/-!
# P04 — complete execution and observation conformance of `B^sm[Σ]`

Task P04 ("Prove complete execution and observation conformance"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` (rev 6; the P04 namespace is the rev-5 statement:
`G06R2.P04.Target cs prover verifier decisionCore obs Psi := Adm p q sh → ∀ x w c ρ, cs.Sat x w →
(answers of V on the honest transcript) = (answers of V on Ψ(obs)) ∧ decision = decisionCore`).

**Main result** (§6, `target`): for the integrated slots — the honest prover `P00.prover b cs`,
the verifier `P01.verifier b cs`, its decision core `P01.decisionCore b cs`, the real history
`M02.obsOf (P00.prover b cs)` and the witness-free virtual proof `Ψ = M02.psi b cs` — for every
characteristic-two finite field, constraint system, code family and shape, every admissible shape
(`Adm`, the target's only premise; NO `UHyps`), every satisfying `(x, w)`, all coins and all
challenges (zero challenges and repeated query positions included):
* the verifier's complete answer table (every round, every read cell) on the honest transcript
  equals its answer table on `Ψ(obs)`;
* the honest decision bit is the decision core.

**(★)** The content M02/P01 left to P04 is the agreement on the DERIVED cells of the blinder
string, which `Ψ` rebuilds from the core vector `Y = obs` by the verifier's own recomputation:
`G_a[q] = enc(u_a)[q] − γ·z_q`, `G2[x] = enc_2(u2)[x] − γ·W2[x]`, `µ' = ⟨u_a,k'⟩ + ⟨u2,σ2⟩ − γ·run`.
The route:
1. (§2–§3) There is one stage recurrence, R00's: `Ψ` evaluates it on `M02.coreView ρ (readY ρ (coreOf ρ pf))`,
   the claims and the decision on `viewOf pf ρ`. For EVERY proof sequence `pf` the two views agree on
   the observed cells (`obsAgree`, from the O01 reader identities and the cell lemmas) and on the
   queried oracle rows (`rowsAgree`, `row_eq`), so R00's congruence law (`R00.stageIn_congr`,
   `R00.stageEnd_congr`, `R00.FEnd_stageIn_congr`) gives kernels, `σ2`, running claims and the folded
   read rows.
2. (§4) `blind_read`: if the terminal checks hold on `pf` (`P01.termOK`, the decision core's own
   predicate: `TermChecks` at `(Q_{S−1}, S2)` on R00's γ-claim objects), each read cell of
   `G_a ‖ G2 ‖ µ'` is the cell `Ψ(coreOf pf)` derives. Every read `G_a` row is a slot of `Q_{S−1}`
   (`termQ_surj`), every read `G2` cell a slot of `S2`.
3. (§5) `psi_read`: with the core cells (`coreOf_psi` content, kind by kind over
   I02), `Ψ(coreOf pf)` agrees with `pf` on the whole read list `M02.readList ρ`.
4. (§6) the honest transcript passes the terminal checks by P03's `termOK_H` (premises `Adm` and
   `Sat` only), and `obs = coreOf ρ honest` (`M02.obsOf_eq`). The answer tables agree by local
   L-READ (`M02.run_congr`, the verifier reads within the read list: `P01.reads_holds`); the
   decision conjunct is `P01.decision_eq_decisionCore` (HYP-RP).
Corollaries (the shared object of completeness and ZK): `view_eq_simOf` (the honest view IS the
frozen simulator form `M03.simOf V Ψ canon` at `(ρ, obs)`), `view_eq_projectView_psi`,
`decision_eq_psi`, `derived_honest` (the three derived-cell families explicitly).

**Control (§7, namespace `Control`)**: the rev-4 body (no `Adm`) is refuted in Lean at P03's
no-level control instance (`Control.p04_preRepair_false`; `µ'` honest `0` vs `Ψ` `−1`), confirming
REV5_CHANGELOG §3.1; `Control.target_iff_pre` shows the frozen target is exactly `Adm → preP04`.

No `sorry`, no `axiom`, no `native_decide`. No hypothesis beyond the frozen target's `Adm`.
-/


open IOPContract Zook.Char2.Bsm2 G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.P04


/-! ## 2. The canonical reading of a core projection, cell by cell -/

section Reads
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (ρ : Chals F p q sh) (pf : Proofs F p q sh)

theorem cellAt_eq (r i : ℕ) : M02.cellAt pf r i = (R00.viewOf pf ρ).cell r i := rfl

/-! ### Fields of `V = readY ρ (coreOf ρ pf)` -/

theorem tsc_eq {i : ℕ} (hi : i < 3 * ell p q + 1) :
    (M02.readY ρ (M02.coreOf ρ pf)).tsc i = M02.tscOf pf i := by
  simp only [M02.readY, M02.coreOf, M02.cellD, dite_eq_left hi]

theorem tscOf_front (i e : ℕ) (he : e < 3) : M02.tscOf pf (1 + 3 * i + e) = M02.cellAt pf (i + 3) e := by
  unfold M02.tscOf
  rw [ite_eq_right (by omega)]
  congr 1 <;> omega

/-- a read row of `O_s` (`y ∈ set Q_s`, column `c < m_s`) of `V` is the cell of the oracle round -/
theorem row_eq {s y c : ℕ} (hs : s < sh.S) (hy : y ∈ M02.qSet ρ s) (hc : c < (sh.levelAt s).m) :
    (M02.readY ρ (M02.coreOf ρ pf)).row s y c =
      M02.cellAt pf (M02.oracleRound p q sh s) (y * (sh.levelAt s).m + c) := by
  simp only [M02.qSet, dite_eq_left hs] at hy
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
  have hl : sh.levelAt s = sh.levels.get ⟨s, hs⟩ := M02.levelAt_get sh ⟨s, hs⟩
  have h := M02.readY_row ρ (M02.coreOf ρ pf) ⟨s, hs⟩ i ⟨c, hl ▸ hc⟩
  simp only at h
  rw [h]
  simp only [M02.coreOf]
  rw [M02.firstOcc_spec (M02.qv ρ ⟨s, hs⟩) i, hl]

theorem inQ_true {s y : ℕ} (hs : s < sh.S) (hy : y ∈ M02.qSet ρ s) :
    (M02.readY ρ (M02.coreOf ρ pf)).inQ s y = true := by
  simp only [M02.qSet, dite_eq_left hs] at hy
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
  simp only [M02.readY, dite_eq_left hs, M02.firstSlot_at, Option.isSome_some]

theorem w2_eq {y : ℕ} (hy : y ∈ M02.s2Set ρ) :
    (M02.readY ρ (M02.coreOf ρ pf)).w2 y = M02.cellAt pf (ell p q + 3) y := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
  simp only [M02.readY, M02.firstSlot_at, M02.coreOf, M02.firstOcc_spec (M02.s2v ρ) i]

theorem inS2_true {y : ℕ} (hy : y ∈ M02.s2Set ρ) : (M02.readY ρ (M02.coreOf ρ pf)).inS2 y = true := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
  simp only [M02.readY, M02.firstSlot_at, Option.isSome_some]

theorem fold_eq {s j : ℕ} (hs : s < sh.S) (h1 : 1 ≤ j) (h2 : j ≤ (sh.levelAt s).μ) :
    (M02.readY ρ (M02.coreOf ρ pf)).fold s j = R00.foldMsg (R00.viewOf pf ρ) s j := by
  have hl : sh.levelAt s = sh.levels.get ⟨s, hs⟩ := M02.levelAt_get sh ⟨s, hs⟩
  have hj : j - 1 < (sh.levels.get ⟨s, hs⟩).μ := by rw [← hl]; omega
  simp only [M02.readY, dite_eq_left hs, dite_eq_left hj, M02.coreOf, R00.foldMsg]
  rw [Nat.sub_add_cancel h1]
  rfl

theorem ua_eq {i : ℕ} (hi : i < sh.NS) :
    (M02.readY ρ (M02.coreOf ρ pf)).ua i = M02.cellAt pf (termIdx (ell p q) sh) i := by
  simp only [M02.readY, M02.coreOf, M02.cellD, dite_eq_left hi]

theorem u2_eq {i : ℕ} (hi : i < sh.K2) :
    (M02.readY ρ (M02.coreOf ρ pf)).u2 i = M02.cellAt pf (termIdx (ell p q) sh) (sh.NS + i) := by
  simp only [M02.readY, M02.coreOf, M02.cellD, dite_eq_left hi]

end Reads

/-! ## 3. The observed core agrees with R00's stage machine on `viewOf pf ρ`

There is one stage recurrence (R00's). `Ψ` evaluates it on `M02.coreView ρ V`, `V = readY ρ (coreOf ρ pf)`;
the claims and the decision evaluate it on `R00.viewOf pf ρ`. The two views agree on the observed
cells (`obsAgree`: challenges, front/`(T,U)`/fold cells) and on the queried oracle rows
(`rowsAgree`: `y ∈ set Q_s`, `row_eq`), so R00's congruence law `R00.stageIn_congr` applies; no
whole-oracle equality is used or implied. -/

section Stage
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (ρ : Chals F p q sh) (pf : Proofs F p q sh)

theorem oracleRound_zero : M02.oracleRound p q sh 0 = 1 := rfl

theorem oracleRound_succ (s : ℕ) : M02.oracleRound p q sh (s + 1) = switchIdx (ell p q) sh s := rfl

/-- a queried row exists only at a genuine stage -/
theorem lt_S_of_mem_qSet {s y : ℕ} (hy : y ∈ M02.qSet ρ s) : s < sh.S := by
  by_contra hs
  simp [M02.qSet, hs] at hy

/-- Projecting and reading the core recovers every requested physical cell
whose value is stored directly. This holds even when a sampled row repeats. -/
theorem core_read {r i : ℕ} (hr0 : 0 < r) (hr : r ≤ roundsOf p q sh)
    (direct : r ≠ blindIdx (ell p q) sh) (hi : i ∈ M02.revealed ρ r) :
    M02.coreKind sh (M02.readY ρ (M02.coreOf ρ pf)) (roundKind (ell p q) sh r) i =
      M02.cellAt pf r i := by
  unfold M02.revealed at hi
  rcases I02.site (ell p q) sh hr0 hr with
    ⟨rfl,hk⟩ | ⟨rfl,hk⟩ | ⟨j,h1,h2,rfl,hk⟩ | ⟨rfl,hk⟩ | ⟨rfl,hk⟩ |
    ⟨s,j,hs,h1,h2,rfl,hk⟩ | ⟨s,hs,rfl,hk⟩ | ⟨rfl,hk⟩ | ⟨rfl,hk⟩ <;>
    simp only [hk, M02.readsOfKind, M02.coreKind, Finset.mem_range] at hi ⊢
  · obtain ⟨y,hy,c,hc,rfl⟩ := M02.mem_rowsCells.mp hi
    rw [M02.mul_add_div hc, M02.mul_add_mod hc, row_eq ρ pf (lt_S_of_mem_qSet ρ hy) hy hc, oracleRound_zero]
  · obtain rfl : i = 0 := by omega
    exact tsc_eq ρ pf (by omega)
  · rw [tsc_eq ρ pf (by omega), tscOf_front pf _ _ hi]
    congr 1
    omega
  · exact w2_eq ρ pf hi
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  · rw [fold_eq ρ pf hs h1 h2]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  · obtain ⟨y,hy,c,hc,rfl⟩ := M02.mem_rowsCells.mp hi
    rw [M02.mul_add_div hc, M02.mul_add_mod hc, row_eq ρ pf hs hy hc, oracleRound_succ]
  · contradiction
  · split_ifs with h
    · exact ua_eq ρ pf h
    · rw [u2_eq ρ pf (by omega)]
      congr 1
      omega

/-- The same read-list locality that certifies the verifier now transports
all its intermediate stage values to the simulator's core view. -/
theorem coreAgreement : P01.Agree ρ (R00.viewOf pf ρ)
    (M02.coreView ρ (M02.readY ρ (M02.coreOf ρ pf))) := by
  refine ⟨funext fun r => (M02.fch_eq_viewOf ρ pf r).symm, (M02.tauOf_eq_viewOf ρ pf).symm,
    funext fun r => funext fun t => funext fun n => M02.sw_viewOf_eq_coreView ρ _ pf r t n, ?_⟩
  intro r i hi before
  rcases Nat.eq_zero_or_pos r with rfl | pos
  · rfl
  · have bound : r ≤ roundsOf p q sh := (before.trans P01.blindIdx_lt_rounds).le
    rw [M02.coreView_cell ρ _ pos bound, core_read ρ pf pos bound before.ne hi]
    rfl

/-- the switch challenges of the stages below `n < S` query rows of the read sets -/
theorem swQ_qSet {n : ℕ} (hn : n < sh.S) :
    ∀ s, s < n → ∀ u, ((R00.swChal (R00.viewOf pf ρ) s).1 u).val ∈ M02.qSet ρ s :=
  fun _ hs u => P01.swQ_mem pf ρ (by omega) u

end Stage

/-! ## 4. The derived cells `G_a ‖ G2 ‖ µ'` of `Ψ` on an accepted transcript -/

section Derived
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (ρ : Chals F p q sh) (pf : Proofs F p q sh)

/-- every read row of `G_a` (`y ∈ set Q_{S−1}`) is a slot of the terminal tuple `Q_{S−1}` -/
theorem termQ_surj (hne : sh.levels ≠ []) {y : ℕ} (hy : y ∈ M02.qSet ρ (sh.S - 1)) :
    ∃ u : Fin sh.last.t, (P01.termQ ρ u).val = y := by
  have hS : sh.S - 1 < sh.S := by have := P03.S_pos hne; omega
  simp only [M02.qSet, dite_eq_left hS] at hy
  obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hy
  exact ⟨⟨i'.val, by rw [P01.last_eq_get hS]; exact i'.isLt⟩, P01.termQ_val ρ hS _ i' rfl⟩

/-- **(★, derived cells)** on ANY proof sequence whose terminal checks hold (`P01.termOK`, the
decision core's predicate): every read cell of the blinder string `G_a ‖ G2 ‖ µ'` equals the cell
`Ψ` rebuilds from the core projection `Y = coreOf ρ pf` (`G_a[q] = enc(u_a)[q] − γ z_q`,
`G2[x] = enc_2(u2)[x] − γ W2[x]`, `µ' = ⟨u_a,k'⟩ + ⟨u2,σ2⟩ − γ·run`). -/
theorem blind_read (hne : sh.levels ≠ []) (b : CodeFam F)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
    (hT : P01.termOK b cs x (R00.viewOf pf ρ) (P01.termQ ρ) (M02.s2Of ρ))
    {i : ℕ} (hi : i ∈ M02.revealed ρ (blindIdx (ell p q) sh)) :
    M02.blindCell ρ (M02.readY ρ (M02.coreOf ρ pf)) b cs x i =
      (R00.viewOf pf ρ).cell (blindIdx (ell p q) sh) i := by
  have hS : sh.S - 1 < sh.S := by have := P03.S_pos hne; omega
  have hOA := (coreAgreement ρ pf).obs
  have hRA := (coreAgreement ρ pf).rows
  have hQs := swQ_qSet ρ pf hS
  unfold P01.termOK TermChecks at hT
  obtain ⟨hsum, hQ, hS2⟩ := hT
  have hua : (fun k : Fin sh.last.K => (M02.readY ρ (M02.coreOf ρ pf)).ua k.val) =
      fun k => (R00.viewOf pf ρ).cell (termIdx (ell p q) sh) k.val :=
    funext fun k => ua_eq ρ pf k.isLt
  have hu2 : (fun k : Fin sh.K2 => (M02.readY ρ (M02.coreOf ρ pf)).u2 k.val) =
      fun k => (R00.viewOf pf ρ).cell (termIdx (ell p q) sh) (sh.NS + k.val) :=
    funext fun k => u2_eq ρ pf k.isLt
  simp only [M02.revealed, I02.roundKind_blind, M02.readsOfKind, Finset.mem_union, Finset.mem_image,
    Finset.mem_singleton] at hi
  rcases hi with (hq | ⟨y, hy, rfl⟩) | rfl
  · -- `G_a` at a read row
    obtain ⟨u, rfl⟩ := termQ_surj ρ hne hq
    unfold M02.blindCell
    rw [dite_eq_left (P01.termQ ρ u).isLt, inQ_true ρ pf hS hq]
    simp only [↓reduceIte, Fin.eta]
    rw [← R00.FEnd_stageIn_congr cs b x hOA hRA (sh.S - 1) hQs sh.last (P01.termQ ρ u) hq,
      M02.fch_eq_viewOf ρ pf, hua, hQ u]
    ring
  · -- `G2` at a read cell
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 hy
    have hyn : y < sh.aux.n2 := M02.s2Set_lt ρ hy
    have hsu : M02.s2Of ρ u = ⟨y, hyn⟩ := Fin.ext hu
    have e := hS2 u
    simp only [hsu, R00.W2w] at e
    unfold M02.blindCell
    rw [dite_eq_right (by omega), dite_eq_left (by omega : sh.last.n + y - sh.last.n < sh.aux.n2)]
    simp only [Nat.add_sub_cancel_left, inS2_true ρ pf hy, ↓reduceIte]
    rw [hu2, M02.fch_eq_viewOf ρ pf, w2_eq ρ pf hy, cellAt_eq ρ pf, e]
    ring
  · -- `µ'`
    unfold M02.blindCell M02.muPrime
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    unfold TermStmt.Check at hsum
    obtain ⟨hr, hσ, hk⟩ := R00.stageEnd_congr cs b x hOA hRA (sh.S - 1) hQs
    simp_rw [← hk sh.last, ← hσ, ua_eq ρ pf (Fin.isLt _), u2_eq ρ pf (Fin.isLt _)]
    rw [M02.fch_eq_viewOf ρ pf, ← hr]
    simp_rw [cellAt_eq ρ pf]
    exact sub_eq_iff_eq_add.mpr hsum

end Derived

/-! ## 5. Every read cell of `Ψ(coreOf ρ pf)` is the cell of `pf` (accepted transcripts) -/

section Read
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (ρ : Chals F p q sh) (pf : Proofs F p q sh)

/-- per round kind: a revealed cell of `Ψ`'s round `r` is `pf`'s cell. Core cells hold for every
`pf`; the blinder cells use the terminal checks `hT` (`blind_read`). -/
theorem psiKind_read (hne : sh.levels ≠ []) (b : CodeFam F)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
    (hT : P01.termOK b cs x (R00.viewOf pf ρ) (P01.termQ ρ) (M02.s2Of ρ))
    (r i : ℕ) (hr0 : 0 < r) (hr : r ≤ roundsOf p q sh) (hi : i ∈ M02.revealed ρ r) :
    M02.psiKind ρ (M02.readY ρ (M02.coreOf ρ pf)) b cs x (roundKind (ell p q) sh r) i =
      M02.cellAt pf r i := by
  by_cases derived : r = blindIdx (ell p q) sh
  · subst r
    rw [I02.roundKind_blind]
    exact blind_read ρ pf hne b cs x hT hi
  · have raw := core_read ρ pf hr0 hr derived hi
    cases hk : roundKind (ell p q) sh r <;> rw [hk] at raw <;> first
      | exact raw
      | exact False.elim (derived (I02.eq_blind_of_kind _ _ hr0 hr hk))

/-- **(★) for accepted transcripts**: if the terminal checks hold on `pf` (the decision core's
predicate), then `Ψ` applied to the core projection of `pf` reproduces EVERY read cell of `pf`:
the core cells (`coreOf_psi`) and the derived cells `G_a, G2, µ'` (`blind_read`). -/
theorem psi_read (hne : sh.levels ≠ []) (b : CodeFam F)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
    (hT : P01.termOK b cs x (R00.viewOf pf ρ) (P01.termQ ρ) (M02.s2Of ρ))
    (j : Fin (roundsOf p q sh)) (pos : Fin (len p q sh (j.val + 1)))
    (hpos : pos ∈ M02.readList ρ j) :
    M02.psi b cs x ρ (M02.coreOf ρ pf) j pos = pf j pos := by
  rw [M02.mem_readList] at hpos
  have h1 := M02.cellAt_psiOf b cs x ρ (M02.readY ρ (M02.coreOf ρ pf)) (r := j.val + 1)
    (i := pos.val) (by omega) j.isLt pos.isLt
  rw [M02.cellAt_fin] at h1
  show M02.psiOf ρ (M02.readY ρ (M02.coreOf ρ pf)) b cs x j pos = pf j pos
  rw [h1, ← M02.cellAt_fin pf j pos]
  exact psiKind_read ρ pf hne b cs x hT (j.val + 1) pos.val (by omega) j.isLt hpos

end Read

/-! ## 6. The honest execution: the frozen target and the shared objects of completeness/ZK -/

section Honest
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
  (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)

/-- the honest transcript passes the terminal checks (P03 `termOK_H`: needs only `Adm` and `Sat`,
NOT `UHyps`) -/
theorem termOK_honest (hadm : Adm p q sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh)
    (ρ : Chals F p q sh) (hsat : cs.Sat x w) :
    P01.termOK b cs x
      (R00.viewOf ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w c ρ) ρ)
      (P01.termQ ρ) (M02.s2Of ρ) :=
  P03.termOK_H b cs (P01.verifier b cs) x w c ρ hadm hsat _ _

/-- **(★)** every read cell of the honest transcript equals the cell of `Ψ(obs)`: the core cells
(`coreOf_psi_obs`) and the derived cells `G_a`, `G2`, `µ'` -/
theorem honest_agreeOn_psi (hadm : Adm p q sh) (x : Fin p → F) (w : Fin q → F)
    (c : Coins F p q sh) (ρ : Chals F p q sh) (hsat : cs.Sat x w) :
    AgreeOn (M02.readList ρ) ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w c ρ)
      (M02.psi b cs x ρ (M02.obsOf (P00.prover b cs) x w c ρ)) := by
  intro j pos hpos
  rw [M02.obsOf_eq (P00.prover b cs) (P01.verifier b cs)]
  exact (psi_read ρ _ hadm.2.1 b cs x (termOK_honest cs b hadm x w c ρ hsat) j pos hpos).symm

/-- **P04** (frozen `G06R2.P04.Target`, rev 5+: premise `Adm p q sh`) for the integrated slots —
the honest prover `P00.prover b cs`, the verifier `P01.verifier b cs`, the decision core
`P01.decisionCore b cs`, the history `M02.obsOf (P00.prover b cs)` and `Ψ = M02.psi b cs` — for
every characteristic-two finite field, constraint system, code family and shape: for every
satisfying `(x, w)`, all coins and all challenges (zeros and repeated query positions included),
the verifier's answer table on the honest transcript equals its answer table on `Ψ(obs)`, and the
honest decision is the decision core. -/
theorem target :
    G06R2.P04.Target (sh := sh) cs (P00.prover b cs) (P01.verifier b cs) (P01.decisionCore b cs)
      (M02.obsOf (P00.prover b cs)) (M02.psi b cs) := by
  intro hadm x w c ρ hsat
  exact ⟨congrArg Prod.snd (IOPKnowledge.Query.run_eq_of_agreeOn (P01.reads_holds b cs x ρ)
      (honest_agreeOn_psi cs b hadm x w c ρ hsat)),
    P01.decision_eq_decisionCore b cs (P00.prover b cs) x _ ρ⟩

/-- **P04 at the H00 instantiation** `(idx.denote, P.code, P.shape)` -/
theorem target_params (P : Params F p q) (idx : SparseIndex F p q) :
    G06R2.P04.Target (sh := P.shape) idx.denote (P00.prover P.code idx.denote)
      (P01.verifier P.code idx.denote) (P01.decisionCore P.code idx.denote)
      (M02.obsOf (P00.prover P.code idx.denote)) (M02.psi P.code idx.denote) :=
  target idx.denote P.code

/-- **the honest view IS the frozen simulator form at the real history**: `View(P, V, x, w)` with
coins `c`, challenges `ρ` equals `M03.simOf V Ψ canon x (ρ, obs x w c ρ)` (the object M07 compares
in distribution) -/
theorem view_eq_simOf (hadm : Adm p q sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh)
    (ρ : Chals F p q sh) (hsat : cs.Sat x w) :
    (mkIOP (P00.prover b cs) (P01.verifier b cs)).view x w c ρ =
      M03.simOf (P01.verifier b cs) (M02.psi b cs) M02.canon x (ρ, M02.obsOf (P00.prover b cs) x w c ρ) := by
  have hc : M02.canon ρ (M02.obsOf (P00.prover b cs) x w c ρ) = M02.obsOf (P00.prover b cs) x w c ρ :=
    M02.canon_coreOf ρ _
  unfold M03.simOf
  rw [hc]
  exact congrArg (fun A => (x, ρ, A)) ((target cs b) hadm x w c ρ hsat).1

end Honest

/-! ## 7. Regression control: the rev-4 body (no `Adm`) is FALSE (Lean check of REV5 §3.1)

At P03's control instance (no-level shape `shE`, `p = q = 0`, identity code, coins `c0`,
challenges `ρ0` with `γ = 1`), the verifier reads the `µ'` cell. The honest one is
`⟨g_a,k'⟩ + ⟨g2,σ2⟩ = 0`, while `Ψ(obs)` derives `⟨u_a,k'⟩ + ⟨u2,σ2⟩ − γ·run = 0 + 0 − 1·1 = −1`.
So the answer tables differ. The frozen rev-5 target excludes `shE` through `Adm`
(`P03.Control.shE_not_adm`). -/

namespace Control

section Pre
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ}

/-- the rev-4 body of `G06R2.P04.Target` (no `Adm` premise), verbatim from
`the design notes` -/
def preP04 [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) {sh : Shape}
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh)
    (decisionCore : (Fin p → F) → Proofs F p q sh → Chals F p q sh → Bool)
    (obs : M02.ObsFn F p q sh) (Psi : M02.PsiFn F p q sh) : Prop :=
  ∀ x w (c : Coins F p q sh) (ρ : Chals F p q sh), cs.Sat x w →
    ((verifier x ρ).run ((mkIOP prover verifier).honest x w c ρ)).2 =
        ((verifier x ρ).run (Psi x ρ (obs x w c ρ))).2 ∧
      (mkIOP prover verifier).decision x ((mkIOP prover verifier).honest x w c ρ) ρ =
        decisionCore x ((mkIOP prover verifier).honest x w c ρ) ρ

/-- the frozen (rev 5+) P04 target is exactly `Adm → preP04` -/
theorem target_iff_pre [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) {sh : Shape}
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh)
    (decisionCore : (Fin p → F) → Proofs F p q sh → Chals F p q sh → Bool)
    (obs : M02.ObsFn F p q sh) (Psi : M02.PsiFn F p q sh) :
    G06R2.P04.Target cs prover verifier decisionCore obs Psi ↔
      (Adm p q sh → preP04 cs prover verifier decisionCore obs Psi) := Iff.rfl

end Pre

section Generic
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- a cell of a genuine round of the full view -/
theorem view_cell (pf : Proofs F p q sh) (ρ : Chals F p q sh) {r : ℕ} (hr : r < roundsOf p q sh)
    (i : ℕ) : (R00.viewOf pf ρ).cell (r + 1) i = R00.cellD (pf ⟨r, hr⟩) i := by
  simp only [R00.viewOf, dite_eq_left (show 0 < r + 1 ∧ r + 1 ≤ roundsOf p q sh by omega)]
  rfl

/-- the honest `µ'` cell is the prover's `muPrimeH` (any shape) -/
theorem honest_mu (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh) (ρ : Chals F p q sh) :
    M02.honestOf (P00.prover b cs) x w c ρ P01.jB P01.posMu =
      P00.muPrimeH c (P00.chv (ρ.take P01.jB.val (le_of_lt P01.jB.isLt))) b cs x := by
  have hb := P01.blindIdx_pos (p := p) (q := q) (sh := sh)
  have hk : roundKind (ell p q) sh ((P01.jB (p := p) (q := q) (sh := sh)).val + 1) =
      .blinders (sh.last.n + sh.n2 + 1) := by
    show roundKind (ell p q) sh (blindIdx (ell p q) sh - 1 + 1) = _
    rw [Nat.sub_add_cancel hb]; exact I02.roundKind_blind _ _
  rw [M02.honestOf, P00.prover_of_kind b cs x w c _ hk]
  show P00.blindCell c _ b cs x ((sh.last.n : ℕ) + sh.aux.n2) = _
  simp [P00.blindCell]

end Generic

open P03.Control

section Field
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
  (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F 0 0)

theorem kind6 : roundKind (ell 0 0) shE 6 = .terminal 4 0 1 1 4 := rfl

/-- the honest `u2` cells at the control instance vanish (`g2 = 0`, `f2 = 0`) -/
theorem honest_u2 (i : ℕ) (hi : i < shE.K2) :
    M02.cellAt (M02.honestOf (P00.prover idCode cs) 0 0 c0 ρ0)
      (termIdx (ell 0 0) shE) (shE.NS + i) = (0 : F) := by
  have hK2 : shE.K2 = 4 := rfl
  have hNS : shE.NS = 0 := rfl
  rw [show termIdx (ell 0 0) shE = 5 + 1 from rfl, cellAt_eq ρ0, view_cell _ _ (by decide),
    M02.honestOf, cellD_prover cs 0 0 c0 _ kind6 _ (by simp only [RoundKind.cells]; omega)]
  simp only [P00.proverKind, P00.termCell, f2H_c0]
  simp [hNS, hi, c0]

theorem gamma_ρ0 : M02.fch (ρ0 (F := F)) (blindIdx (ell 0 0) shE) = 1 := rfl

/-- `Ψ`'s `µ'` at the control instance is `−1` -/
theorem psi_mu :
    M02.psi idCode cs 0 ρ0 (M02.obsOf (P00.prover idCode cs) 0 0 c0 ρ0) P01.jB P01.posMu = (-1 : F) := by
  show M02.psiKind ρ0 _ idCode cs 0 (.blinders 6) ((shE.last.n : ℕ) + shE.aux.n2) = _
  simp only [M02.psiKind, M02.blindCell, M02.muPrime]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have hS : shE.S - 1 = 0 := rfl
  have hμ : (shE.levelAt 0).μ = 0 := rfl
  have hsum2 : (∑ k : Fin shE.K2,
      (M02.readY ρ0 (M02.obsOf (P00.prover idCode cs) 0 0 c0 ρ0)).u2 k.val *
        R00.σ2End (M02.coreView ρ0 (M02.readY ρ0 (M02.obsOf (P00.prover idCode cs) 0 0 c0 ρ0)))
          (R00.stageIn (M02.coreView ρ0 (M02.readY ρ0 (M02.obsOf (P00.prover idCode cs) 0 0 c0 ρ0)))
            cs idCode 0 (shE.S - 1)) (shE.S - 1) k) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [M02.obsOf, u2_eq ρ0 _ k.isLt, honest_u2 cs k.val k.isLt, zero_mul]
  have hrun : R00.runEnd (M02.coreView ρ0 (M02.readY ρ0 (M02.obsOf (P00.prover idCode cs) 0 0 c0 ρ0)))
      (R00.stageIn (M02.coreView ρ0 (M02.readY ρ0 (M02.obsOf (P00.prover idCode cs) 0 0 c0 ρ0)))
        cs idCode 0 (shE.S - 1)) (shE.S - 1) = 1 := by
    rw [hS]
    simp only [R00.runEnd, hμ, R00.runAt, R00.stageIn, R00.start0]
    rw [M02.obsOf, ← (coreAgreement ρ0 _).obs.pub 0]
    exact muBatch_honest cs (P01.verifier idCode cs) (m := roundsOf 0 0 shE) le_rfl
      (by rw [rounds_shE]; norm_num)
  have : IsEmpty (Fin shE.NS) := Fin.isEmpty'
  rw [Finset.sum_of_isEmpty, hsum2, hrun, gamma_ρ0]
  ring

/-- **CONTROL: the rev-4 P04 body is false** for the integrated slots at P03's control instance,
for every characteristic-two finite field and every constraint system with `p = q = 0` -/
theorem p04_preRepair_false :
    ¬ preP04 (sh := shE) cs (P00.prover idCode cs) (P01.verifier idCode cs) (P01.decisionCore idCode cs)
        (M02.obsOf (P00.prover idCode cs)) (M02.psi idCode cs) := by
  intro hT
  have h := (hT 0 0 c0 ρ0 (sat_zero cs)).1
  have h' : M02.histAnswers ρ0 ((mkIOP (P00.prover idCode cs) (P01.verifier idCode cs)).honest 0 0 c0 ρ0) =
      M02.histAnswers ρ0 (M02.psi idCode cs 0 ρ0 (M02.obsOf (P00.prover idCode cs) 0 0 c0 ρ0)) :=
    (P01.run_verifier_snd idCode cs 0 ρ0 _).symm.trans (h.trans (P01.run_verifier_snd idCode cs 0 ρ0 _))
  have hmem : P01.posMu ∈ M02.readList (ρ0 (F := F)) P01.jB :=
    (M02.mem_readList _ _ _).2 (P01.rev_blindMu ρ0)
  have hc := congrFun (congrFun h' P01.jB) P01.posMu
  simp only [M02.histAnswers, hmem, ↓reduceIte, Option.some.injEq] at hc
  have hc' : M02.honestOf (P00.prover idCode cs) 0 0 c0 ρ0 P01.jB P01.posMu =
      M02.psi idCode cs 0 ρ0 (M02.obsOf (P00.prover idCode cs) 0 0 c0 ρ0) P01.jB P01.posMu := hc
  rw [honest_mu, psi_mu] at hc'
  simp [P00.muPrimeH, c0] at hc'

end Field

end Control

end Zook.Char2.Capstone.P04
