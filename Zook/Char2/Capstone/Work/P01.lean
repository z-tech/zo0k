import Zook.Char2.Capstone.Work.R00
import Zook.Char2.Capstone.Work.M02
import Zook.Char2.Capstone.Work.V00
import Zook.Char2.Capstone.Work.I02
import IOPKnowledge.Query

/-!
# P01 — the total explicit Query verifier `V^sm` of `B^sm[Σ]` (SPEC v3.3 §7.2)

Task P01 ("Construct total explicit Query verifier"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 4 (namespace `G06R2`; slots `QueryFn`, `ReadList` and the
`decisionCore` slot of `G06R2.P01.Target = P01.reads ∧ P01.hypRP`).

Contents.

1. **A generic non-adaptive read program** (§1, any `len`, `k`, symbols in a fixed type `F`):
   `readThenDecide R dec` reads every cell of the read list `R` exactly once (round by round,
   increasing position), records the answers into an all-zero proof sequence, and outputs
   `dec` of that sequence. Lemmas: `readsWithin_readThenDecide` (every path reads inside `R`),
   `readSet_readThenDecide` (the distinct cells read on EVERY path — accepting or rejecting — are
   exactly `R j`, whatever the proof strings), `run_readThenDecide_snd` (the answer table is
   `R`'s true cells), and `run_readThenDecide_fst` (if `dec` only depends on the cells of `R`, the
   decision bit is `dec pf` on the actual, arbitrary proof sequence `pf`).
2. **The decision core** (§2): `termOK` is SPEC §7.2's acceptance predicate, the frozen leaf
   `TermChecks` evaluated on EXACTLY the arguments of R00's γ claim `R00.gammaClaim`
   (`G_a, F_{S−1}, G2, W2, k', σ2, µ', γ, run`, all recomputed by R00's stage machine
   `R00.stageIn` on `R00.viewOf pf ρ`), plus the terminal message `u_a ‖ u2` and the terminal
   query tuples `(Q_{S−1}, S2)` of `ρ`. **SLOT `decisionCore b cs`** = `decide termOK`.
3. **SLOT `verifier b cs : QueryFn`** = `readThenDecide (M02.readList ρ) (decisionCore b cs x · ρ)`:
   the SPEC §7.2 read list (a function of `ρ` only), then the decision. **SLOT `readList`** =
   `M02.readList` (integrated M02; SPEC §7.2 list).
4. **Locality** (§3): `decisionCore_congr` — the decision core reads only the cells of
   `M02.readList ρ` (stage-by-stage agreement `stageIn_agree`, fold locality `R00.foldsN_congr_cols`, and
   the switch/terminal query tuples lie in `M02.qSet`).
5. **The frozen target's components** (§4): `reads_holds`, `hypRP_holds`,
   `decision_eq_decisionCore`, `readSet_verifier`, `run_verifier_snd`; corollaries
   `card_readList_le`, `perRound_holds` (`G06R2.V01.perRound M02.readList`),
   `queryComplexity_verifier`, **`queriesFor_verifier`** (`G06R2.V01.Target` for every prover, `κ`).
6. **Non-vacuity** (§5): `decisionCore_nonconst` / `verifier_nonconst` — for EVERY statement,
   challenge sequence, code family and constraint system some proof sequence is accepted and
   some is rejected (`decisionCore_muOnly`: on "zero except `µ'`" the decision is the single
   equation `0 = µ' + γ·run₀`). The verifier is neither constant-true nor constant-false.

Reuse: integrated R00 (stage machine, `viewOf`, `stageIn`, γ-claim arguments), M02 (read list,
`qSet`/`s2Of`, `chalAt`/`qOfChal`), V00 (`readSet`, `run_snd_eq`, read-step lemmas,
`queryComplexity_of_readsWithin`), I02/I03 (round kinds and lengths). The generic read program of §1 (`readAll`, `overlay`,
`readThenDecide` and their read-set / answer-table / decision laws) and V00's read-set laws are
z-lean's `IOPKnowledge.Query`; this file re-exports them under their old names.

No `sorry`, no `axiom`, no `native_decide`. No witness argument anywhere (by the slot type), no
witness search, no security conclusion. Efficiency (verifier work) is NOT claimed (B01).
-/

open IOPContract Zook.Char2.Bsm2 G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.P01

/-! ## 1. A generic non-adaptive read program -/

export IOPKnowledge.Query
  (Pos setCell readAll overlay run_readAll_fst InL seq_apply_congr overlay_of_InL
    mem_readSet_readAll posList mem_posList InL_posList readThenDecide readSet_readThenDecide
    run_readThenDecide_snd readsWithin_readAll agreeOn_overlay
    readsWithin_readThenDecide run_readThenDecide_fst)

/-! ## 2. The decision core (SPEC §7.2) on R00's stage machine, and the verifier -/

section Core
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- `Q_{S−1}`: the level-`(S−1)` query tuple of the terminal challenge `ρ_k`, at `sh.last`'s
shape (M02's fitted reader; the terminal round's tuple is `(Q_{S−1}, S2)`) -/
def termQ (ρ : Chals F p q sh) : QueryTuple sh.last.t sh.last.n :=
  match M02.chalAt ρ (termIdx (ell p q) sh - 1) with
  | some kc => M02.qOfChal _ _ kc.1 kc.2
  | none => fun _ => ⟨0, sh.last.n.pos⟩

variable (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)

/-- **SPEC §7.2 acceptance** on a transcript view `V`: the frozen leaf `TermChecks` with EXACTLY
the arguments of R00's γ claim (`R00.gammaClaim V b sh.last (R00.stageIn V cs b x (S−1))`:
`G_a`, `F_{S−1}`, `G2`, `W2`, `k'`, `σ2`, `µ'`, `γ`, `run`), the terminal message `u_a ‖ u2`
(round `k`) and the query tuples `(Q, S2)`:
`⟨u_a,k'⟩ + ⟨u2,σ2⟩ = µ' + γ·run`, `enc(u_a)[Q_i] = G_a[Q_i] + γ·F_{S−1}[Q_i]`,
`enc_2(u2)[S2_i] = G2[S2_i] + γ·W2[S2_i]`. -/
def termOK (V : R00.TView F p q sh) (Q : QueryTuple sh.last.t sh.last.n)
    (S2 : QueryTuple sh.aux.t2 sh.aux.n2) : Prop :=
  TermChecks b sh.last sh.aux.n2 sh.K2
    (fun y => V.cell (blindIdx (ell p q) sh) y.val)
    (R00.FEnd V (R00.stageIn V cs b x (sh.S - 1)) sh.last (sh.S - 1))
    (fun y => V.cell (blindIdx (ell p q) sh) (sh.last.n + y.val)) (R00.W2w V)
    (R00.kEnd V (R00.stageIn V cs b x (sh.S - 1)) sh.last (sh.S - 1))
    (R00.σ2End V (R00.stageIn V cs b x (sh.S - 1)) (sh.S - 1))
    (V.cell (blindIdx (ell p q) sh) (sh.last.n + sh.aux.n2)) (V.fch (blindIdx (ell p q) sh))
    (R00.runEnd V (R00.stageIn V cs b x (sh.S - 1)) (sh.S - 1))
    (fun i => V.cell (termIdx (ell p q) sh) i.val)
    (fun i => V.cell (termIdx (ell p q) sh) (sh.NS + i.val)) Q S2

instance termOK.decidable (V : R00.TView F p q sh) (Q : QueryTuple sh.last.t sh.last.n)
    (S2 : QueryTuple sh.aux.t2 sh.aux.n2) : Decidable (termOK b cs x V Q S2) := by
  unfold termOK TermChecks TermStmt.Check; infer_instance

/-- **SLOT `decisionCore`** (P01): the SPEC §7.2 decision on ARBITRARY proof strings, recomputed
by R00's stage machine on the view of the whole transcript. -/
def decisionCore : (Fin p → F) → Proofs F p q sh → Chals F p q sh → Bool :=
  fun x pf ρ => decide (termOK b cs x (R00.viewOf pf ρ) (termQ ρ) (M02.s2Of ρ))

/-- **SLOT `verifier`** (P01): the total Query verifier `V^sm` — read the SPEC §7.2 read list
`M02.readList ρ` (a function of `ρ` only), then decide. -/
def verifier : QueryFn F p q sh :=
  fun x ρ => readThenDecide (M02.readList ρ) (fun A => decisionCore b cs x A ρ)

theorem decisionCore_iff (pf : Proofs F p q sh) (ρ : Chals F p q sh) :
    decisionCore b cs x pf ρ = true ↔ termOK b cs x (R00.viewOf pf ρ) (termQ ρ) (M02.s2Of ρ) := by
  simp [decisionCore]

end Core

/-! ## 3. Locality: the decision core reads only the cells of `M02.readList ρ` -/

section Local
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-! ### Membership of the cells the decision uses in the read list -/

theorem mem_s2Set (ρ : Chals F p q sh) (i : Fin sh.aux.t2) : (M02.s2Of ρ i).val ∈ M02.s2Set ρ :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem rev_W1 (ρ : Chals F p q sh) {y c : ℕ} (hy : y ∈ M02.qSet ρ 0) (hc : c < sh.level0.m) :
    y * sh.level0.m + c ∈ M02.revealed ρ 1 := by
  simp only [M02.revealed, roundKind_one, M02.readsOfKind, R00.levelAt_zero]
  exact M02.mem_rowsCells.2 ⟨y, hy, c, hc, rfl⟩

theorem rev_mask (ρ : Chals F p q sh) : 0 ∈ M02.revealed ρ 2 := by
  simp [M02.revealed, I02.roundKind_two, M02.readsOfKind]

theorem rev_front (ρ : Chals F p q sh) (i : Fin (ell p q)) {e : ℕ} (he : e < 3) :
    e ∈ M02.revealed ρ (i.val + 3) := by
  have hi := i.isLt
  rw [show i.val + 3 = 2 + (i.val + 1) by omega]
  simp [M02.revealed, I02.roundKind_front _ _ (by omega : 1 ≤ i.val + 1) (by omega : i.val + 1 ≤ ell p q),
    M02.readsOfKind, he]

theorem rev_commitW2 (ρ : Chals F p q sh) (i : Fin sh.aux.t2) :
    (M02.s2Of ρ i).val ∈ M02.revealed ρ (ell p q + 3) := by
  simp [M02.revealed, I02.roundKind_commitW2, M02.readsOfKind, mem_s2Set]

theorem rev_gadget (ρ : Chals F p q sh) {e : ℕ} (he : e < 2) : e ∈ M02.revealed ρ (ell p q + 4) := by
  simp [M02.revealed, I02.roundKind_gadget, M02.readsOfKind, he]

theorem rev_fold (ρ : Chals F p q sh) {s j e : ℕ} (hs : s < sh.S) (h1 : 1 ≤ j)
    (h2 : j ≤ (sh.levelAt s).μ) (he : e < 2) : e ∈ M02.revealed ρ (foldIdx (ell p q) sh s j) := by
  simp [M02.revealed, I02.roundKind_fold _ _ hs h1 h2, M02.readsOfKind, he]

theorem rev_stageSum (ρ : Chals F p q sh) {s : ℕ} (hs : s < sh.S) :
    0 ∈ M02.revealed ρ (sumIdx (ell p q) sh s) := by
  simp [M02.revealed, I02.roundKind_stageSum _ _ hs, M02.readsOfKind]

theorem rev_switch (ρ : Chals F p q sh) {s y c : ℕ} (hs : s + 1 < sh.S)
    (hy : y ∈ M02.qSet ρ (s + 1)) (hc : c < (sh.levelAt (s + 1)).m) :
    y * (sh.levelAt (s + 1)).m + c ∈ M02.revealed ρ (switchIdx (ell p q) sh s) := by
  simp only [M02.revealed, I02.roundKind_switch _ _ hs, M02.readsOfKind]
  exact M02.mem_rowsCells.2 ⟨y, hy, c, hc, rfl⟩

theorem rev_blindQ (ρ : Chals F p q sh) {y : ℕ} (hy : y ∈ M02.qSet ρ (sh.S - 1)) :
    y ∈ M02.revealed ρ (blindIdx (ell p q) sh) := by
  simp [M02.revealed, I02.roundKind_blind, M02.readsOfKind, hy]

theorem rev_blindS2 (ρ : Chals F p q sh) (i : Fin sh.aux.t2) :
    (sh.last.n : ℕ) + (M02.s2Of ρ i).val ∈ M02.revealed ρ (blindIdx (ell p q) sh) := by
  simp [M02.revealed, I02.roundKind_blind, M02.readsOfKind, mem_s2Set]

theorem rev_blindMu (ρ : Chals F p q sh) :
    (sh.last.n : ℕ) + (sh.aux.n2 : ℕ) ∈ M02.revealed ρ (blindIdx (ell p q) sh) := by
  simp [M02.revealed, I02.roundKind_blind, M02.readsOfKind]

theorem rev_term (ρ : Chals F p q sh) {i : ℕ} (hi : i < sh.NS + sh.K2) :
    i ∈ M02.revealed ρ (termIdx (ell p q) sh) := by
  simp [M02.revealed, I02.roundKind_term, M02.readsOfKind, hi]

/-! ### Query tuples of the stage machine lie in `M02.qSet` -/

/-- `(fitSwitch … (asSwitch k c)).1` and M02's `qOfChal` read the same positions (non-terminal
kinds; any equal shape parameters) -/
theorem fitSwitch_fst_val (k : RoundKind) (c : k.Chal F)
    (hk : ∀ cells t n t2 n2, k ≠ .terminal cells t n t2 n2) {t₁ t₂ : ℕ} {n₁ n₂ : ℕ+}
    (ht : t₁ = t₂) (hn : n₁ = n₂) (u₁ : Fin t₁) (u₂ : Fin t₂) (hu : u₁.val = u₂.val) :
    ((R00.fitSwitch t₁ n₁ (ChalView.asSwitch k c)).1 u₁).val = (M02.qOfChal t₂ n₂ k c u₂).val := by
  subst ht hn
  obtain rfl : u₁ = u₂ := Fin.ext hu
  cases k with
  | terminal cells t n t2 n2 => exact absurd rfl (hk cells t n t2 n2)
  | switch s cells t n => rfl
  | _ => rfl

theorem qOfChal_val_congr (k : RoundKind) (c : k.Chal F) {t₁ t₂ : ℕ} {n₁ n₂ : ℕ+}
    (ht : t₁ = t₂) (hn : n₁ = n₂) (u₁ : Fin t₁) (u₂ : Fin t₂) (hu : u₁.val = u₂.val) :
    (M02.qOfChal t₁ n₁ k c u₁).val = (M02.qOfChal t₂ n₂ k c u₂).val := by
  subst ht hn
  obtain rfl : u₁ = u₂ := Fin.ext hu
  rfl

/-- the switch tuple `Q_s` used by R00's switch step is read by the verifier (`⊆ set Q_s`) -/
theorem swQ_mem (pf : Proofs F p q sh) (ρ : Chals F p q sh) {s : ℕ} (hs : s + 1 < sh.S)
    (u : Fin (sh.levelAt s).t) :
    ((R00.swChal (R00.viewOf pf ρ) s).1 u).val ∈ M02.qSet ρ s := by
  have hr0 := M02.switchIdx_pos (p := p) (q := q) (sh := sh) s
  have hrk : switchIdx (ell p q) sh s < roundsOf p q sh := M02.switchIdx_lt hs
  have hS : s < sh.S := by omega
  have hkind : roundKind (ell p q) sh (switchIdx (ell p q) sh s - 1 + 1) =
      .switch s ((sh.levelAt (s + 1)).n * (sh.levelAt (s + 1)).m) (sh.levelAt s).t (sh.levelAt s).n := by
    rw [Nat.sub_add_cancel hr0]; exact I02.roundKind_switch _ _ hs
  have hnt : ∀ cells t n t2 n2,
      roundKind (ell p q) sh (switchIdx (ell p q) sh s - 1 + 1) ≠ .terminal cells t n t2 n2 :=
    fun _ _ _ _ _ h => RoundKind.noConfusion (hkind.symm.trans h)
  have hget := M02.levelAt_get sh ⟨s, hS⟩
  simp only [M02.qSet, dite_eq_left hS, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨⟨u.val, by rw [← hget]; exact u.isLt⟩, ?_⟩
  have hq : M02.qRound p q sh s = switchIdx (ell p q) sh s := by simp [M02.qRound, hs]
  simp only [M02.qv, M02.qOf, hq]
  simp only [M02.chalAt, dite_eq_left (show switchIdx (ell p q) sh s - 1 < roundsOf p q sh by omega)]
  simp only [R00.swChal, R00.viewOf, dite_eq_left (show 0 < switchIdx (ell p q) sh s ∧
    switchIdx (ell p q) sh s ≤ roundsOf p q sh from ⟨hr0, hrk.le⟩)]
  exact (fitSwitch_fst_val (F := F) _ _ hnt (congrArg LevelShape.t hget) (congrArg LevelShape.n hget) u
    ⟨u.val, by rw [← hget]; exact u.isLt⟩ rfl).symm

theorem last_t_of_nil (h : sh.levels = []) : sh.last.t = 0 := by
  simp [Shape.last, h]; rfl

theorem last_eq_get (hS : sh.S - 1 < sh.S) : sh.last = sh.levels.get ⟨sh.S - 1, hS⟩ :=
  M02.last_get sh _ (by show sh.S - 1 + 1 = _; unfold Shape.S at hS ⊢; omega)

/-- the terminal tuple `Q_{S−1}` is M02's `Q_{S−1}` (as positions) -/
theorem termQ_val (ρ : Chals F p q sh) (hS : sh.S - 1 < sh.S) (i : Fin sh.last.t)
    (i' : Fin (sh.levels.get ⟨sh.S - 1, hS⟩).t) (h : i.val = i'.val) :
    (termQ ρ i).val = M02.qv ρ ⟨sh.S - 1, hS⟩ i' := by
  have hlast := last_eq_get hS
  have hr := roundsOf_pos p q sh
  have hq : M02.qRound p q sh (sh.S - 1) = termIdx (ell p q) sh := by
    simp only [M02.qRound]; rw [ite_eq_right (by omega)]
  simp only [M02.qv, M02.qOf, hq]
  simp only [termQ, M02.chalAt,
    dite_eq_left (show termIdx (ell p q) sh - 1 < roundsOf p q sh by rw [M02.termIdx_eq_rounds]; omega)]
  exact qOfChal_val_congr (F := F) _ _ (congrArg LevelShape.t hlast) (congrArg LevelShape.n hlast) i
    i' h

theorem termQ_mem (ρ : Chals F p q sh) (i : Fin sh.last.t) :
    (termQ ρ i).val ∈ M02.qSet ρ (sh.S - 1) := by
  by_cases hne : sh.levels = []
  · exact absurd i.isLt (by have := last_t_of_nil (sh := sh) hne; omega)
  · have hS : sh.S - 1 < sh.S := by
      have := List.length_pos_iff.2 hne; unfold Shape.S; omega
    simp only [M02.qSet, dite_eq_left hS, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨i.val, last_eq_get hS ▸ i.isLt⟩, (termQ_val ρ hS i _ rfl).symm⟩

/-! ### Agreement of two transcript views on the read list -/

variable (ρ : Chals F p q sh)

/-- two views agree on every challenge and on every cell of the read list of `ρ` in the rounds
before the blinder round (everything R00's stage machine reads) -/
def Agree (V V' : R00.TView F p q sh) : Prop :=
  V.fch = V'.fch ∧ V.tau = V'.tau ∧ V.sw = V'.sw ∧
    ∀ r i, i ∈ M02.revealed ρ r → r < blindIdx (ell p q) sh → V.cell r i = V'.cell r i

variable {ρ} {V V' : R00.TView F p q sh}

theorem Agree.fch (h : Agree ρ V V') : V.fch = V'.fch := h.1
theorem Agree.tau (h : Agree ρ V V') : V.tau = V'.tau := h.2.1
theorem Agree.sw (h : Agree ρ V V') : V.sw = V'.sw := h.2.2.1
theorem Agree.cell (h : Agree ρ V V') {r i : ℕ} (hi : i ∈ M02.revealed ρ r)
    (hr : r < blindIdx (ell p q) sh) : V.cell r i = V'.cell r i :=
  h.2.2.2 r i hi hr

omit [Fintype F] [DecidableEq F] in
theorem lt_blind_of_le {r : ℕ} (hr : r ≤ ell p q + 4) : r < blindIdx (ell p q) sh := by
  rw [I02.blindIdx_eq]; omega

omit [Fintype F] [DecidableEq F] in
theorem foldIdx_lt_blind {s j : ℕ} (hs : s < sh.S) (h1 : 1 ≤ j) (h2 : j ≤ (sh.levelAt s).μ) :
    foldIdx (ell p q) sh s j < blindIdx (ell p q) sh :=
  ((I02.order_all (ell p q) sh).1 s j hs h1 h2).2

/-- proof sequences agreeing on the read list agree on every read cell of their views -/
theorem viewOf_cell_congr {pf pf' : Proofs F p q sh} (h : AgreeOn (M02.readList ρ) pf pf')
    {r i : ℕ} (hi : i ∈ M02.revealed ρ r) :
    (R00.viewOf pf ρ).cell r i = (R00.viewOf pf' ρ).cell r i := by
  simp only [R00.viewOf, R00.cellD]
  split_ifs with hr hl <;> try rfl
  exact h ⟨r - 1, by omega⟩ ⟨i, hl⟩
    ((M02.mem_readList ρ _ _).2 (by simpa [Nat.sub_add_cancel hr.1] using hi))

/-- proof sequences agreeing on the read list have agreeing views -/
theorem viewOf_agree {pf pf' : Proofs F p q sh} (h : AgreeOn (M02.readList ρ) pf pf') :
    Agree ρ (R00.viewOf pf ρ) (R00.viewOf pf' ρ) :=
  ⟨rfl, rfl, rfl, fun _ _ hi _ => viewOf_cell_congr h hi⟩

omit [Fintype F] [DecidableEq F] in
theorem sumIdx_lt_blind {s : ℕ} (hs : s < sh.S) : sumIdx (ell p q) sh s < blindIdx (ell p q) sh := by
  have := I02.pre_le_back sh hs
  rw [sumIdx, I02.stageBase_eq, I02.blindIdx_eq]; omega

theorem lt_S_of_mu_pos {s : ℕ} (h : 0 < (sh.levelAt s).μ) : s < sh.S := by
  by_contra hs
  rw [Shape.levelAt, List.getD_eq_default _ _ (by unfold Shape.S at hs; omega)] at h
  exact absurd h (by decide)

/-- the read-list agreement is an instance of R00's observed-cell agreement: challenges, front
cells, `(T, U)` and the fold messages are all revealed and before the blinder round -/
theorem Agree.obs (h : Agree ρ V V') : R00.ObsAgree V V' where
  fch := fun r => congrFun h.fch r
  tau := h.tau
  sw := fun r t n => congrFun (congrFun (congrFun h.sw r) t) n
  muT := h.cell (rev_mask ρ) (lt_blind_of_le (by omega))
  front := fun i => by
    have hl : i.val + 3 < blindIdx (ell p q) sh := lt_blind_of_le (by have := i.isLt; omega)
    simp only [R00.fmsg]
    rw [h.cell (rev_front ρ i (by norm_num : 0 < 3)) hl, h.cell (rev_front ρ i (by norm_num : 1 < 3)) hl,
      h.cell (rev_front ρ i (by norm_num : 2 < 3)) hl]
  tu0 := h.cell (rev_gadget ρ (by norm_num : 0 < 2)) (lt_blind_of_le le_rfl)
  tu1 := h.cell (rev_gadget ρ (by norm_num : 1 < 2)) (lt_blind_of_le le_rfl)
  fold := fun s j h1 h2 => by
    have hs : s < sh.S := lt_S_of_mu_pos (by omega)
    have hl := foldIdx_lt_blind (p := p) (q := q) hs h1 h2
    simp only [R00.foldMsg, h.cell (rev_fold ρ hs h1 h2 (by norm_num : 0 < 2)) hl,
      h.cell (rev_fold ρ hs h1 h2 (by norm_num : 1 < 2)) hl]
  muS := fun s => by
    unfold R00.muS
    split_ifs with hs
    · exact h.cell (rev_stageSum ρ hs) (sumIdx_lt_blind hs)
    · rfl

/-- ... and the oracle rows of the read set `set Q_s` (revealed in the commit/switch rounds) agree -/
theorem Agree.rows (h : Agree ρ V V') : R00.RowsAgree V V' fun s y => y ∈ M02.qSet ρ s := by
  refine ⟨fun y hy c hc => ?_, fun s y hy c hc => ?_⟩
  · rw [R00.levelAt_zero] at hc ⊢
    exact h.cell (rev_W1 ρ hy hc) (lt_blind_of_le (by omega))
  · have hs : s + 1 < sh.S := by
      by_contra hs; simp [M02.qSet, hs] at hy
    exact h.cell (rev_switch ρ hs hy hc) (R00.switchIdx_lt_blindIdx _ _ _ hs)

/-- stage-`s` inputs agree: kernel, `σ2`, claim, and the oracle on the read rows `set Q_s` -/
abbrev StageAgree (ρ : Chals F p q sh) (s : ℕ) (st st' : R00.StageIn F sh.K2) : Prop :=
  R00.StageAgree (fun s y => y ∈ M02.qSet ρ s) s st st'

variable (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)

/-- the stage congruence law of R00 at the read-list agreement (one instantiation) -/
theorem stageIn_agree (h : Agree ρ V V')
    (hQ : ∀ s, s + 1 < sh.S → ∀ u, ((R00.swChal V s).1 u).val ∈ M02.qSet ρ s) :
    ∀ s, (s = 0 ∨ s < sh.S) →
      StageAgree ρ s (R00.stageIn V cs b x s) (R00.stageIn V' cs b x s) :=
  fun s hs => R00.stageIn_congr cs b x h.obs h.rows s fun s' hs' u => hQ s' (by omega) u

/-- `TermChecks` only looks at `G_a, F, G2, W2` at the query positions -/
theorem termChecks_congr {la : LevelShape} {n2 : ℕ+} {K2 : ℕ}
    {Ga Fw Ga' Fw' : Fin la.n → F} {G2 W2 G2' W2' : Fin n2 → F} {k₁ k₂ : Fin la.K → F}
    {σ₁ σ₂ : Fin K2 → F} {μ₁ μ₂ γ₁ γ₂ r₁ r₂ : F} {ua₁ ua₂ : Fin la.K → F} {u2₁ u2₂ : Fin K2 → F}
    {t t2 : ℕ} {Q : QueryTuple t la.n} {S2 : QueryTuple t2 n2}
    (hGa : ∀ i, Ga (Q i) = Ga' (Q i)) (hFw : ∀ i, Fw (Q i) = Fw' (Q i))
    (hG2 : ∀ i, G2 (S2 i) = G2' (S2 i)) (hW2 : ∀ i, W2 (S2 i) = W2' (S2 i))
    (hk : k₁ = k₂) (hσ : σ₁ = σ₂) (hμ : μ₁ = μ₂) (hγ : γ₁ = γ₂) (hr : r₁ = r₂)
    (hua : ua₁ = ua₂) (hu2 : u2₁ = u2₂) :
    TermChecks b la n2 K2 Ga Fw G2 W2 k₁ σ₁ μ₁ γ₁ r₁ ua₁ u2₁ Q S2 ↔
      TermChecks b la n2 K2 Ga' Fw' G2' W2' k₂ σ₂ μ₂ γ₂ r₂ ua₂ u2₂ Q S2 := by
  subst hk hσ hμ hγ hr hua hu2
  unfold TermChecks
  simp only [hGa, hFw, hG2, hW2]

theorem termOK_congr (h : Agree ρ V V')
    (hQ : ∀ s, s + 1 < sh.S → ∀ u, ((R00.swChal V s).1 u).val ∈ M02.qSet ρ s)
    (hB : ∀ i, i ∈ M02.revealed ρ (blindIdx (ell p q) sh) →
      V.cell (blindIdx (ell p q) sh) i = V'.cell (blindIdx (ell p q) sh) i)
    (hT : ∀ i, i ∈ M02.revealed ρ (termIdx (ell p q) sh) →
      V.cell (termIdx (ell p q) sh) i = V'.cell (termIdx (ell p q) sh) i) :
    termOK b cs x V (termQ ρ) (M02.s2Of ρ) ↔ termOK b cs x V' (termQ ρ) (M02.s2Of ρ) := by
  obtain ⟨hk, hσ, hr, hw⟩ := stageIn_agree b cs x h hQ (sh.S - 1) (by omega)
  unfold termOK
  apply termChecks_congr b
  · intro i; exact hB _ (rev_blindQ ρ (termQ_mem ρ i))
  · intro i; exact h.obs.FEnd _ _ (hw _ (termQ_mem ρ i))
  · intro i; exact hB _ (rev_blindS2 ρ i)
  · intro i; exact h.cell (rev_commitW2 ρ i) (lt_blind_of_le (by omega))
  · exact h.obs.kEnd hk _
  · exact h.obs.σ2End hσ
  · exact hB _ (rev_blindMu ρ)
  · rw [h.fch]
  · exact h.obs.runEnd hr
  · exact funext fun i => hT _ (rev_term ρ (by have := i.isLt; simp only [Shape.NS]; omega))
  · exact funext fun i => hT _ (rev_term ρ (by have := i.isLt; omega))

/-- **locality of the decision core**: it depends on the proof strings only through the cells of
`M02.readList ρ` -/
theorem decisionCore_congr {pf pf' : Proofs F p q sh} (hpf : AgreeOn (M02.readList ρ) pf pf') :
    decisionCore b cs x pf ρ = decisionCore b cs x pf' ρ := by
  simp only [decisionCore, decide_eq_decide]
  exact termOK_congr b cs x (viewOf_agree hpf) (fun _ hs u => swQ_mem pf ρ hs u)
    (fun _ hi => viewOf_cell_congr hpf hi) (fun _ hi => viewOf_cell_congr hpf hi)

end Local

/-! ## 4. The frozen target and corollaries -/

section Target
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)

/-- **P01.1 (frozen `G06R2.P01.reads`)**: every path of the verifier reads inside the SPEC §7.2
read list, for every statement and every challenge sequence -/
theorem reads_holds : G06R2.P01.reads (verifier (sh := sh) b cs) M02.readList :=
  fun _ _ => readsWithin_readThenDecide _ _

/-- **P01.2 (frozen `G06R2.P01.hypRP`)**: on ARBITRARY proof strings the Query bit is the decision
core -/
theorem hypRP_holds : G06R2.P01.hypRP (verifier (sh := sh) b cs) (decisionCore b cs) :=
  fun x pf _ => run_readThenDecide_fst _ _ (fun _ _ h => decisionCore_congr b cs x h) pf

/-- the distinct cells read on EVERY path (any `x`, any proof strings, accept or reject) are
exactly the SPEC §7.2 read list: non-adaptive, nothing else is read -/
theorem readSet_verifier (x : Fin p → F) (ρ : Chals F p q sh) (pf : Proofs F p q sh)
    (j : Fin (roundsOf p q sh)) : V00.readSet pf (verifier b cs x ρ) j = M02.readList ρ j :=
  readSet_readThenDecide _ _ pf j

/-- the answer table of the verifier is M02's read-list answers of the actual proof strings -/
theorem run_verifier_snd (x : Fin p → F) (ρ : Chals F p q sh) (pf : Proofs F p q sh) :
    ((verifier b cs x ρ).run pf).2 = M02.histAnswers ρ pf := by
  funext j pos
  exact run_readThenDecide_snd _ _ pf j pos

/-- P04's decision conjunct, for any prover: the honest decision is the decision core -/
theorem decision_eq_decisionCore (prover : ProverFn F p q sh) (x : Fin p → F)
    (pf : Proofs F p q sh) (ρ : Chals F p q sh) :
    (mkIOP prover (verifier b cs)).decision x pf ρ = decisionCore b cs x pf ρ :=
  hypRP_holds b cs x pf ρ

/-! ### Query complexity (the read list against the declared per-round counts) -/

theorem card_readList_le (ρ : Chals F p q sh) (j : Fin (roundsOf p q sh)) :
    (M02.readList ρ j).card ≤ (M02.revealed ρ (j.val + 1)).card := by
  refine Finset.card_le_card_of_injOn Fin.val ?_ (fun a _ a' _ h => Fin.ext h)
  intro a ha
  exact (M02.mem_readList ρ j a).1 ha

/-- **V01.perRound** for the delivered read list -/
theorem perRound_holds : G06R2.V01.perRound (F := F) (p := p) (q := q) (sh := sh) M02.readList :=
  fun ρ j => (card_readList_le ρ j).trans (M02.card_revealed_le_queries ρ (j.val + 1))

/-- the contract's `QueryComplexity` with the frozen per-round counts `Interfaces.queries`, for
every prover -/
theorem queryComplexity_verifier (prover : ProverFn F p q sh) :
    (mkIOP prover (verifier b cs)).QueryComplexity (queries (F := F) p q sh) :=
  V00.queryComplexity_of_readsWithin (mkIOP prover (verifier b cs)) (fun _ ρ => M02.readList ρ)
    (fun x ρ => reads_holds b cs x ρ) _ (fun _ ρ j => perRound_holds ρ j)

/-- **frozen `G06R2.V01.Target`** for the delivered verifier (any prover, any ledger) -/
theorem queriesFor_verifier (P : Params F p q) (idx : SparseIndex F p q)
    (prover : ProverFn F p q P.shape) (κ : Ledger F p) :
    G06R2.V01.Target P idx prover (verifier P.code idx.denote) κ :=
  queryComplexity_verifier P.code idx.denote prover

end Target

/-! ## 5. Non-vacuity: for every statement and challenge sequence the decision is not constant

The proof sequence `muOnly v` is zero except the cell `µ'` of the blinder string. Its decision is
`v + γ·run₀ = 0` (`run₀`, `γ` fixed by `x`, `ρ`), so one value of `µ'` is accepted and another
rejected: the verifier is neither constant-true nor constant-false, whatever the code family. -/

section NonVacuity
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)

theorem blindIdx_pos : 0 < blindIdx (ell p q) sh := by rw [I02.blindIdx_eq]; omega

theorem blindIdx_lt_rounds : blindIdx (ell p q) sh < roundsOf p q sh := by
  rw [I02.blindIdx_eq, roundsOf, I02.length_schedule_eq]; omega

theorem termIdx_eq_blind : termIdx (ell p q) sh = blindIdx (ell p q) sh + 1 := by
  rw [I02.termIdx_eq, I02.blindIdx_eq]

/-- the blinder string `G_a ‖ G2 ‖ µ'` (Review round `blindIdx`) -/
def jB : Fin (roundsOf p q sh) :=
  ⟨blindIdx (ell p q) sh - 1, by have := blindIdx_lt_rounds (p := p) (q := q) (sh := sh); omega⟩

/-- the position of `µ'` in the blinder string -/
def posMu : Fin (len p q sh ((jB (p := p) (q := q) (sh := sh)).val + 1)) :=
  ⟨(sh.last.n : ℕ) + sh.aux.n2, by
    show _ < len p q sh (blindIdx (ell p q) sh - 1 + 1)
    rw [Nat.sub_add_cancel blindIdx_pos, I03.len_blind]; simp [Shape.n2]⟩

/-- the proof sequence that is `0` everywhere except `µ' = v` -/
def muOnly (v : F) : Proofs F p q sh := setCell (fun _ _ => 0) jB posMu v

theorem cell_muOnly_ne (v : F) (ρ : Chals F p q sh) {r i : ℕ}
    (h : ¬ (r = blindIdx (ell p q) sh ∧ i = (sh.last.n : ℕ) + sh.aux.n2)) :
    (R00.viewOf (muOnly v) ρ).cell r i = 0 := by
  have hb := blindIdx_pos (p := p) (q := q) (sh := sh)
  simp only [R00.viewOf, R00.cellD, muOnly, setCell, jB, posMu]
  split_ifs with h1 h2 h3 <;> try rfl
  · exact absurd ⟨by omega, h3.2⟩ h
  · exact ite_eq_right h3

theorem cell_muOnly_mu (v : F) (ρ : Chals F p q sh) :
    (R00.viewOf (muOnly v) ρ).cell (blindIdx (ell p q) sh) ((sh.last.n : ℕ) + sh.aux.n2) = v := by
  have hb := blindIdx_pos (p := p) (q := q) (sh := sh)
  have hk := blindIdx_lt_rounds (p := p) (q := q) (sh := sh)
  have hlen : (sh.last.n : ℕ) + sh.aux.n2 < len p q sh (blindIdx (ell p q) sh - 1 + 1) := by
    rw [Nat.sub_add_cancel hb, I03.len_blind]; simp [Shape.n2]
  simp only [R00.viewOf, R00.cellD, muOnly, setCell, jB, posMu]
  split_ifs <;> simp_all
  omega

/-- the stage machine never reads the blinder round: all `muOnly v` agree before it -/
theorem muOnly_agree (v v' : F) (ρ : Chals F p q sh) :
    Agree ρ (R00.viewOf (muOnly v) ρ) (R00.viewOf (muOnly v') ρ) := by
  refine ⟨rfl, rfl, rfl, fun r i _ hr => ?_⟩
  rw [cell_muOnly_ne v ρ (fun h => by omega), cell_muOnly_ne v' ρ (fun h => by omega)]

theorem foldsN_zero (μ : ℕ) (θ : ℕ → F) :
    ∀ j c, R00.foldsN μ θ j (fun _ => (0 : F)) c = 0
  | 0, _ => rfl
  | j + 1, c => by simp only [R00.foldsN, R00.foldN, foldsN_zero μ θ j, sub_zero, smul_zero, add_zero]

/-- every oracle word the stage machine sees in `muOnly v` is zero -/
theorem word_muOnly (v : F) (ρ : Chals F p q sh) {s : ℕ} (hs : s = 0 ∨ s < sh.S) (y c : ℕ) :
    (R00.stageIn (R00.viewOf (muOnly v) ρ) cs b x s).word y c = 0 := by
  rcases s with _ | s
  · simp only [R00.stageIn, R00.batchStep, R00.start0]
    exact cell_muOnly_ne v ρ (fun h => by
      have := lt_blind_of_le (p := p) (q := q) (sh := sh) (r := 1) (by omega); omega)
  · simp only [R00.stageIn, R00.batchStep, R00.switchStep]
    exact cell_muOnly_ne v ρ (fun h => by
      have := R00.switchIdx_lt_blindIdx (ell p q) sh s (by omega); omega)

/-- the two challenge-determined scalars of the `muOnly` family: `γ` and the final claim `run₀` -/
def gamma0 (ρ : Chals F p q sh) : F := (R00.viewOf (muOnly (p := p) (q := q) (0 : F)) ρ).fch (blindIdx (ell p q) sh)

def run0 (ρ : Chals F p q sh) : F :=
  R00.runEnd (R00.viewOf (muOnly (0 : F)) ρ)
    (R00.stageIn (R00.viewOf (muOnly (0 : F)) ρ) cs b x (sh.S - 1)) (sh.S - 1)

/-- the decision on `muOnly v` is the single linear equation `0 = v + γ·run₀` -/
theorem decisionCore_muOnly (v : F) (ρ : Chals F p q sh) :
    decisionCore b cs x (muOnly v) ρ = true ↔ 0 = v + gamma0 ρ * run0 b cs x ρ := by
  have hb := blindIdx_pos (p := p) (q := q) (sh := sh)
  have hte := termIdx_eq_blind (p := p) (q := q) (sh := sh)
  obtain ⟨-, -, hr, -⟩ := stageIn_agree b cs x (muOnly_agree v 0 ρ)
    (fun _ hs u => swQ_mem (muOnly v) ρ hs u) (sh.S - 1) (by omega)
  have hrun : R00.runEnd (R00.viewOf (muOnly v) ρ)
      (R00.stageIn (R00.viewOf (muOnly v) ρ) cs b x (sh.S - 1)) (sh.S - 1) = run0 b cs x ρ :=
    (muOnly_agree v 0 ρ).obs.runEnd hr
  have hua : ∀ i : ℕ, (R00.viewOf (muOnly v) ρ).cell (termIdx (ell p q) sh) i = 0 :=
    fun i => cell_muOnly_ne v ρ (fun h => by omega)
  have hGa : ∀ i : Fin sh.last.t,
      (R00.viewOf (muOnly v) ρ).cell (blindIdx (ell p q) sh) (termQ ρ i).val = 0 :=
    fun i => cell_muOnly_ne v ρ (fun h => by have := (termQ ρ i).isLt; omega)
  have hG2 : ∀ i : Fin sh.aux.t2,
      (R00.viewOf (muOnly v) ρ).cell (blindIdx (ell p q) sh) ((sh.last.n : ℕ) + (M02.s2Of ρ i).val) = 0 :=
    fun i => cell_muOnly_ne v ρ (fun h => by have := (M02.s2Of ρ i).isLt; omega)
  have hW2 : ∀ i : Fin sh.aux.t2, R00.W2w (R00.viewOf (muOnly v) ρ) (M02.s2Of ρ i) = 0 :=
    fun i => cell_muOnly_ne v ρ (fun h => by
      have := lt_blind_of_le (p := p) (q := q) (sh := sh) (r := ell p q + 3) (by omega); omega)
  have hFw : ∀ i : Fin sh.last.t, R00.FEnd (R00.viewOf (muOnly v) ρ)
      (R00.stageIn (R00.viewOf (muOnly v) ρ) cs b x (sh.S - 1)) sh.last (sh.S - 1) (termQ ρ i) = 0 := by
    intro i
    simp only [R00.FEnd, R00.wordAt]
    have hz : (R00.stageIn (R00.viewOf (muOnly v) ρ) cs b x (sh.S - 1)).word (termQ ρ i).val =
        fun _ => 0 := funext fun c => word_muOnly b cs x v ρ (by omega) _ c
    rw [hz, foldsN_zero]
  rw [decisionCore_iff]
  unfold termOK TermChecks TermStmt.Check
  simp only [hua, hGa, hG2, hW2, hFw, hrun, cell_muOnly_mu, zero_mul, Finset.sum_const_zero,
    add_zero, mul_zero, enc]
  simp [show (R00.viewOf (muOnly v) ρ).fch (blindIdx (ell p q) sh) = gamma0 ρ from rfl]

/-- **non-vacuity**: for every statement and challenge sequence, some proof sequence is accepted
and some is rejected by the decision core -/
theorem decisionCore_nonconst (ρ : Chals F p q sh) :
    ∃ pf pf' : Proofs F p q sh, decisionCore b cs x pf ρ = true ∧ decisionCore b cs x pf' ρ = false := by
  refine ⟨muOnly (-(gamma0 ρ * run0 b cs x ρ)), muOnly (-(gamma0 ρ * run0 b cs x ρ) + 1), ?_, ?_⟩
  · rw [decisionCore_muOnly]; ring
  · rw [Bool.eq_false_iff, Ne, decisionCore_muOnly]
    exact fun h => one_ne_zero (by linear_combination -h)

/-- **non-vacuity of the Query verifier itself** (via `hypRP_holds`) -/
theorem verifier_nonconst (ρ : Chals F p q sh) :
    ∃ pf pf' : Proofs F p q sh, ((verifier b cs x ρ).run pf).1 = true ∧
      ((verifier b cs x ρ).run pf').1 = false := by
  obtain ⟨pf, pf', h, h'⟩ := decisionCore_nonconst b cs x ρ
  exact ⟨pf, pf', (hypRP_holds b cs x pf ρ).trans h, (hypRP_holds b cs x pf' ρ).trans h'⟩

end NonVacuity

end Zook.Char2.Capstone.P01
