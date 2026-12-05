import IOPKnowledge.ObservableHistory
import Upstreaming.Folding
import Zook.Char2.Capstone.Work.R00
import Zook.Char2.Capstone.Work.I03
import Zook.Char2.Capstone.Work.F04

/-!
# M02 — full observable history and leakage ledger of `B^sm[Σ]` (Interfaces REVISION 2)

Task M02 ("Define full observable history and leakage ledger"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` (namespace `G06R2.M02`: slots `ObsFn`, `PsiFn`, `CanonFn`,
`qOf`, `s2Of`; laws `qSpec`, `canonSpec`). Definitions only, plus their structural lemmas: nothing
here is, or assumes, a privacy/soundness conclusion.

Contents.

1. **Adapters** (§1): total cell readers, challenge-of-round `chalAt`, query/field/τ/switch views of
   a challenge fitted to statically known shapes (no casts), first-occurrence maps of query slots.
2. **The frozen query slots** `qOf`, `s2Of` (§2) and **`qSpec_holds`** (frozen `M02.qSpec`).
3. **The core history projection** `coreOf ρ pf : SimCoins` (§3): SPEC §9's core vector `Y`
   read off ANY proof sequence in actual field cells (`T_sc`, `(T,U)`, rows of `O_s` at the slots of
   `Q_s`, fold messages, `W2` at `S2`, `u_a`, `u2`); `honestOf` and **`obsOf prover : ObsFn`**.
4. **Canonicalization** `canon : CanonFn` (§4, first occurrence wins).
5. **The witness-free virtual proof** `psi b cs : PsiFn` (§5): the canonical reading `readY` of `Y`,
   the verifier's own recomputation (`run`, `k'`, `σ2`, `z_q`, SPEC §7.2) and the derived cells
   `G_a[q] = enc(u_a)[q] − γ z_q`, `G2[x] = enc_2(u2)[x] − γ W2[x]`, `µ' = ⟨u_a,k'⟩+⟨u2,σ2⟩−γ·run`.
6. **`canonSpec_holds`** (frozen `M02.canonSpec`, for EVERY read list and every prover) and the
   core identities `coreOf_psi : coreOf ρ (psi … x ρ y) = canon ρ y`, `coreOf_psi_obs`.
7. **Read list, revealed/hidden cells, the full history** (§7): `readsOfKind`, `revealed`, `hidden`,
   `readList : ReadList` (SPEC §7.2), `history ρ pf : List Entry` (every read cell, then the
   challenge, round by round), its length, membership and the projection to Review's `View`.
8. **Leakage ledger** (§8): per round kind the revealed-cell budget `budgetOfKind`, the table
   `ledger`, the pad-budget lemmas (`|set Q_s| ≤ t_s ≤ κ_s`, `|set S2| ≤ t2 ≤ κ2`, producer F04),
   `readBound = simDim + derivedCells`, `|SimCoins| = |F|^simDim`, and `psi_hidden` (every
   never-revealed cell of `Ψ` is `0`: unread cells are not simulated).
9. **Sanity** (§9): `muPrime_check` (the derived `µ'` solves the terminal check by algebra) and
   `obsOf_separates` (a dishonest prover slot makes `obs` witness-dependent: the history carries no
   privacy conclusion; privacy is M04/M05's theorem about P00's prover).

Consumers: P04 (★) uses `coreOf_psi_obs` and `view_eq_projectView`; M03/M07 use `psi`, `canon`,
`simOf_eq_projectView`; M04/M05 use `obsOf`, `qOf`, `s2Of`, `canon`. There is ONE stage recurrence,
R00's: `Ψ` (§5: `muPrime`, `blindCell`) evaluates `R00.stageIn` on `coreView ρ V`, the R00 view of the
observed core (O03; the baseline copy of the recurrence lives only in `checks/O03SimEq.lean`, with the
proof that the simulator is unchanged).

No `sorry`, no `axiom`, no `native_decide`. No `Prop` field anywhere.
-/

open IOPContract Zook.Char2.Bsm2 G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.M02

/-! ## 1. Adapters -/

section Adapters
variable {F : Type}

/- total cell reader on a string of statically unknown length (`0` outside) -/
export Upstreaming.Folding (cellD)

theorem cellD_fin [Zero F] {L : ℕ} (s : Fin L → F) (i : Fin L) : cellD s i.val = s i := by
  simp [cellD, i.isLt]

/-- a query tuple fitted to the statically known `(t, n)` (identity when they agree; no cast) -/
def fitQ (t : ℕ) (n : ℕ+) {t' : ℕ} {n' : ℕ+} (Q : QueryTuple t' n') : QueryTuple t n := fun u =>
  if h1 : u.val < t' then
    (if h2 : (Q ⟨u.val, h1⟩ : ℕ) < n then ⟨Q ⟨u.val, h1⟩, h2⟩ else ⟨0, n.pos⟩) else ⟨0, n.pos⟩

theorem fitQ_self (t : ℕ) (n : ℕ+) (Q : QueryTuple t n) : fitQ t n Q = Q := by
  funext u; simp [fitQ, u.isLt, (Q _).isLt]

/-- a scalar vector fitted to the statically known length `t` (zero-extended) -/
def fitV [Zero F] (t : ℕ) {t' : ℕ} (v : Fin t' → F) : Fin t → F :=
  fun u => if h : u.val < t' then v ⟨u.val, h⟩ else 0

/-- query tuple of a switch (`Q_s`) or terminal (`Q_{S−1}`) challenge, fitted to `(t, n)` -/
def qOfChal (t : ℕ) (n : ℕ+) : (k : RoundKind) → k.Chal F → QueryTuple t n
  | .switch _ _ _ _, c => fitQ t n c.1
  | .terminal _ _ _ _ _, c => fitQ t n c.1
  | _, _ => fun _ => ⟨0, n.pos⟩

/-- `S2` of a terminal challenge, fitted to `(t2, n2)` -/
def s2OfChal (t2 : ℕ) (n2 : ℕ+) : (k : RoundKind) → k.Chal F → QueryTuple t2 n2
  | .terminal _ _ _ _ _, c => fitQ t2 n2 c.2
  | _, _ => fun _ => ⟨0, n2.pos⟩

/-- the field challenge of a field kind (`ε, α_j, λ, η, θ, γ`), `0` otherwise -/
def fieldOfChal [Zero F] (k : RoundKind) (c : k.Chal F) : F := (ChalView.asField k c).getD 0

/-- `τ` of the first challenge, fitted to length `ℓ` -/
def tauOfChal [Zero F] (ℓ : ℕ) : (k : RoundKind) → k.Chal F → Fin ℓ → F
  | .commitW1 _ _, c => fitV ℓ c
  | _, _ => fun _ => 0

theorem qOfChal_switch (s cells t : ℕ) (n : ℕ+) (k : RoundKind) (c : k.Chal F)
    (hk : k = .switch s cells t n) :
    ∃ ζ, ChalView.asSwitch k c = some ⟨t, n, (qOfChal t n k c, ζ)⟩ := by
  subst hk
  exact ⟨c.2, by simp [ChalView.asSwitch, qOfChal, fitQ_self]; rfl⟩

theorem qOfChal_terminal (cells t : ℕ) (n : ℕ+) (t2 : ℕ) (n2 : ℕ+) (k : RoundKind) (c : k.Chal F)
    (hk : k = .terminal cells t n t2 n2) :
    ChalView.asTerminal k c = some ⟨t, n, t2, n2, (qOfChal t n k c, s2OfChal t2 n2 k c)⟩ := by
  subst hk
  simp [ChalView.asTerminal, qOfChal, s2OfChal, fitQ_self]; rfl

end Adapters

/-! ### First occurrences of query slots (repeated positions are read once) -/

section Slots
variable {α : Type} [DecidableEq α] {t : ℕ}

/-- the first slot carrying the same position as slot `i` -/
def firstOcc (Q : Fin t → α) (i : Fin t) : Fin t :=
  (Finset.univ.filter fun i' => Q i' = Q i).min' ⟨i, by simp⟩

theorem firstOcc_spec (Q : Fin t → α) (i : Fin t) : Q (firstOcc Q i) = Q i :=
  (Finset.mem_filter.1 (Finset.min'_mem (Finset.univ.filter fun i' => Q i' = Q i) ⟨i, by simp⟩)).2

theorem firstOcc_congr (Q : Fin t → α) {i i' : Fin t} (h : Q i = Q i') :
    firstOcc Q i = firstOcc Q i' := by
  simp only [firstOcc, h]

/-- the first slot reading position `x`, if any -/
def firstSlot (Q : Fin t → α) (x : α) : Option (Fin t) :=
  if h : (Finset.univ.filter fun i => Q i = x).Nonempty then
    some ((Finset.univ.filter fun i => Q i = x).min' h) else none

theorem firstSlot_at (Q : Fin t → α) (i : Fin t) : firstSlot Q (Q i) = some (firstOcc Q i) :=
  dite_eq_left ⟨i, by simp⟩

end Slots

/-! ## 2. Challenges of a round and the frozen query slots -/

section Chal
variable {F : Type} {p q : ℕ} {sh : Shape}

/-- the challenge `ρ_{i+1}` (0-based index `i`) together with its kind; `none` out of range -/
def chalAt (ρ : Chals F p q sh) (i : ℕ) : Option (Σ k : RoundKind, k.Chal F) :=
  if h : i < roundsOf p q sh then some ⟨roundKind (ell p q) sh (i + 1), ρ ⟨i, h⟩⟩ else none

theorem chalAt_val (ρ : Chals F p q sh) (j : Fin (roundsOf p q sh)) :
    chalAt ρ j.val = some ⟨roundKind (ell p q) sh (j.val + 1), ρ j⟩ := by
  simp only [chalAt, j.isLt, ↓reduceDIte]

variable (p q sh) in
/-- the Review round carrying `Q_s`: the switch `s → s+1`, or the terminal round for `s = S−1` -/
def qRound (s : ℕ) : ℕ := if s + 1 < sh.S then switchIdx (ell p q) sh s else termIdx (ell p q) sh

/-- **SLOT `qOf`**: `Q_s`, the level-`s` query tuple, read from the challenge of `qRound s`. -/
def qOf (ρ : Chals F p q sh) (s : Fin sh.levels.length) :
    QueryTuple (sh.levels.get s).t (sh.levels.get s).n :=
  match chalAt ρ (qRound p q sh s.val - 1) with
  | some kc => qOfChal _ _ kc.1 kc.2
  | none => fun _ => ⟨0, (sh.levels.get s).n.pos⟩

/-- **SLOT `s2Of`**: `S2`, read from the terminal challenge. -/
def s2Of (ρ : Chals F p q sh) : QueryTuple sh.aux.t2 sh.aux.n2 :=
  match chalAt ρ (termIdx (ell p q) sh - 1) with
  | some kc => s2OfChal _ _ kc.1 kc.2
  | none => fun _ => ⟨0, sh.aux.n2.pos⟩

/-- `Q_s` as row numbers -/
def qv (ρ : Chals F p q sh) (s : Fin sh.levels.length) : Fin (sh.levels.get s).t → ℕ :=
  fun i => (qOf ρ s i).val

/-- `S2` as cell numbers -/
def s2v (ρ : Chals F p q sh) : Fin sh.aux.t2 → ℕ := fun i => (s2Of ρ i).val

end Chal

theorem levelAt_get (sh : Shape) (s : Fin sh.levels.length) : sh.levelAt s.val = sh.levels.get s := by
  simp [Shape.levelAt]

theorem last_get (sh : Shape) (s : Fin sh.levels.length) (hs : s.val + 1 = sh.levels.length) :
    sh.last = sh.levels.get s := by
  rw [← R00.levelAt_last, ← levelAt_get, show sh.S - 1 = s.val by unfold Shape.S; omega]

theorem level0_eq_levelAt (sh : Shape) : sh.level0 = sh.levelAt 0 := (R00.levelAt_zero sh).symm

/-- **M02.1 (frozen `G06R2.M02.qSpec`)**: the query slots are exactly the challenge components,
for every challenge sequence `ρ` (zeros and repeated positions included). -/
theorem qSpec_holds {F : Type} (p q : ℕ) (sh : Shape) :
    G06R2.M02.qSpec (F := F) (p := p) (q := q) sh qOf s2Of := by
  refine fun ρ s j => ⟨fun hs hj => ?_, fun hs hj => ?_⟩
  · have hr : qRound p q sh s.val - 1 = j.val := by
      simp only [qRound, Shape.S, hs, ite_true]; omega
    have hk : roundKind (ell p q) sh (j.val + 1) =
        .switch s.val ((sh.levelAt (s.val + 1)).n * (sh.levelAt (s.val + 1)).m)
          (sh.levels.get s).t (sh.levels.get s).n := by
      rw [hj, I02.roundKind_switch _ _ hs, levelAt_get]
    rw [qOf, hr, chalAt_val]
    exact qOfChal_switch _ _ _ _ _ _ hk
  · have hr : qRound p q sh s.val - 1 = j.val := by
      simp only [qRound, Shape.S, hs, lt_irrefl, ite_false]; omega
    have hr2 : termIdx (ell p q) sh - 1 = j.val := by omega
    have hk : roundKind (ell p q) sh (j.val + 1) =
        .terminal (sh.NS + sh.K2) (sh.levels.get s).t (sh.levels.get s).n sh.aux.t2 sh.aux.n2 := by
      rw [hj, I02.roundKind_term, last_get sh s hs]
    rw [qOf, s2Of, hr, hr2, chalAt_val]
    exact qOfChal_terminal _ _ _ _ _ _ _ hk

/-! ## 3. The core history projection (SPEC §9 `Y`, in actual field cells) -/

section Core
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- cell `i` of the proof string of Review round `r` (1-based); `0` outside `1..k` or the string -/
def cellAt (pf : Proofs F p q sh) (r i : ℕ) : F :=
  if h : 0 < r ∧ r ≤ roundsOf p q sh then cellD (pf ⟨r - 1, by omega⟩) i else 0

theorem cellAt_succ (pf : Proofs F p q sh) {r : ℕ} (hr : r < roundsOf p q sh) (i : ℕ) :
    cellAt pf (r + 1) i = cellD (pf ⟨r, hr⟩) i :=
  dite_eq_left ⟨Nat.succ_pos r, hr⟩

/-- reading a genuine cell of a genuine round returns that cell -/
theorem cellAt_fin (pf : Proofs F p q sh) (j : Fin (roundsOf p q sh))
    (pos : Fin (len p q sh (j.val + 1))) : cellAt pf (j.val + 1) pos.val = pf j pos := by
  rw [cellAt_succ pf j.isLt, cellD_fin]

variable (p q sh) in
/-- the Review round of oracle `O_s` (`O_0 = W1` in round 1, `O_{s+1}` in the switch `s → s+1`) -/
def oracleRound (s : ℕ) : ℕ := if s = 0 then 1 else switchIdx (ell p q) sh (s - 1)

/-- `T_sc` layout (as `M04.frontObsVec`): cell `0 = µ̃` (round 2), cell `1+3j+e` = coefficient `e`
of front round `j+1` (Review round `j+3`) -/
def tscOf (pf : Proofs F p q sh) (i : ℕ) : F :=
  if i = 0 then cellAt pf 2 0 else cellAt pf ((i - 1) / 3 + 3) ((i - 1) % 3)

/-- **The core history projection** `Y = coreOf ρ pf` of an arbitrary proof sequence (SPEC §9):
`T_sc`, `(T,U)`, for each level the row of `O_s` at every slot of `Q_s`, every fold `(c0,c2)`,
`W2` at every slot of `S2`, `u_a`, `u2` — each one an actual field cell of `pf`. -/
def coreOf (ρ : Chals F p q sh) (pf : Proofs F p q sh) : SimCoins F (ell p q) sh :=
  (fun i => tscOf pf i.val,
   (cellAt pf (ell p q + 4) 0, cellAt pf (ell p q + 4) 1),
   fun s i c => cellAt pf (oracleRound p q sh s.val) (qv ρ s i * (sh.levels.get s).m + c.val),
   fun s j => (cellAt pf (foldIdx (ell p q) sh s.val (j.val + 1)) 0,
     cellAt pf (foldIdx (ell p q) sh s.val (j.val + 1)) 1),
   fun i => cellAt pf (ell p q + 3) (s2v ρ i),
   fun i => cellAt pf (termIdx (ell p q) sh) i.val,
   fun i => cellAt pf (termIdx (ell p q) sh) (sh.NS + i.val))

/-- the honest proof strings of a prover slot (exactly `IOP.honest`, see `honestOf_eq`) -/
def honestOf (prover : ProverFn F p q sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh)
    (ρ : Chals F p q sh) : Proofs F p q sh :=
  fun j => prover x w c j.val (ρ.take j.val (le_of_lt j.isLt))

/-- **SLOT `obs`**: the real core vector of an honest execution = the core projection of the
honest transcript. Defined for EVERY prover slot (P00 supplies the honest one). -/
def obsOf (prover : ProverFn F p q sh) : G06R2.M02.ObsFn F p q sh :=
  fun x w c ρ => coreOf ρ (honestOf prover x w c ρ)

theorem obsOf_eq (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) (x : Fin p → F)
    (w : Fin q → F) (c : Coins F p q sh) (ρ : Chals F p q sh) :
    obsOf prover x w c ρ = coreOf ρ ((mkIOP prover verifier).honest x w c ρ) := rfl

end Core

/-! ## 4. Canonicalization (first occurrence wins) -/

section Canon
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- **SLOT `canon`**: a repeated query slot of `Q_s` / `S2` carries the value of its first
occurrence; every other block is untouched. -/
def canon : G06R2.M02.CanonFn F p q sh := fun ρ y =>
  (y.1, y.2.1, fun s i => y.2.2.1 s (firstOcc (qv ρ s) i), y.2.2.2.1,
   fun i => y.2.2.2.2.1 (firstOcc (s2v ρ) i), y.2.2.2.2.2)

/-- every core projection is canonical (a repeated slot reads the same cell twice) -/
theorem canon_coreOf (ρ : Chals F p q sh) (pf : Proofs F p q sh) :
    canon ρ (coreOf ρ pf) = coreOf ρ pf := by
  simp only [canon, coreOf, firstOcc_spec]

end Canon

/-! ## 5. The witness-free virtual proof `Ψ` -/

/-- the canonical reading of `Y` used by `Ψ`: ℕ-indexed and total (`0` off the read set) -/
structure VCore (F : Type) where
  /-- `T_sc` cell -/
  tsc : ℕ → F
  /-- `(T, U)` -/
  tu : F × F
  /-- `O_s` row `x`, column `c` (first slot reading row `x`; `0` if no slot does) -/
  row : ℕ → ℕ → ℕ → F
  /-- row `x` of `O_s` is in `set Q_s` -/
  inQ : ℕ → ℕ → Bool
  /-- fold message `(c0, c2)` of fold `(s, j)`, `1 ≤ j ≤ μ_s` -/
  fold : ℕ → ℕ → F × F
  /-- `W2` cell `x` (first slot reading `x`; `0` if none) -/
  w2 : ℕ → F
  /-- `x ∈ set S2` -/
  inS2 : ℕ → Bool
  /-- `u_a` cell -/
  ua : ℕ → F
  /-- `u2` cell -/
  u2 : ℕ → F

section Psi
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- the canonical reading of a simulator-coin vector `y` under challenges `ρ` -/
def readY (ρ : Chals F p q sh) (y : SimCoins F (ell p q) sh) : VCore F where
  tsc := cellD y.1
  tu := y.2.1
  row s x c :=
    if hs : s < sh.S then
      match firstSlot (qv ρ ⟨s, hs⟩) x with
      | some i => cellD (y.2.2.1 ⟨s, hs⟩ i) c
      | none => 0
    else 0
  inQ s x := if hs : s < sh.S then (firstSlot (qv ρ ⟨s, hs⟩) x).isSome else false
  fold s j :=
    if hs : s < sh.S then
      (if hj : j - 1 < (sh.levels.get ⟨s, hs⟩).μ then y.2.2.2.1 ⟨s, hs⟩ ⟨j - 1, hj⟩ else (0, 0))
    else (0, 0)
  w2 x :=
    match firstSlot (s2v ρ) x with
    | some i => y.2.2.2.2.1 i
    | none => 0
  inS2 x := (firstSlot (s2v ρ) x).isSome
  ua := cellD y.2.2.2.2.2.1
  u2 := cellD y.2.2.2.2.2.2

/-! ### The verifier's own recomputation from `(x, ρ, Y)` (SPEC §7.2; no witness, no coin)

There is ONE stage recurrence, R00's. `Ψ` evaluates it on `coreView ρ V`, the R00 view of the
observed core `V` (`R00.stageIn (coreView ρ V) cs b x s`, `R00.kEnd`, `R00.σ2End`, `R00.runEnd`,
`R00.FEnd`); this file only supplies the readers of `ρ` and the cell placement. -/

variable (ρ : Chals F p q sh)

/-- field challenge of Review round `r` (`0` for `r = 0`, out of range, or a non-field kind) -/
def fch (r : ℕ) : F :=
  if r = 0 then 0 else
    match chalAt ρ (r - 1) with
    | some kc => fieldOfChal kc.1 kc.2
    | none => 0

/-- `τ` (round 1) -/
def tauOf : Fin (ell p q) → F :=
  match chalAt ρ 0 with
  | some kc => tauOfChal _ kc.1 kc.2
  | none => fun _ => 0

/-- cell `pos` of a round of kind `k` of the observed core: the cell of `Ψ` away from the blinder
round, which is the placeholder `0` here (the blind cells are derived from `V`, never observed) -/
def coreKind (sh : Shape) (V : VCore F) : RoundKind → ℕ → F
  | .commitW1 _ _, pos => V.row 0 (pos / (sh.levelAt 0).m) (pos % (sh.levelAt 0).m)
  | .maskSum, _ => V.tsc 0
  | .front j, pos => V.tsc (1 + 3 * (j - 1) + pos)
  | .commitW2 _, pos => V.w2 pos
  | .gadget, pos => if pos = 0 then V.tu.1 else V.tu.2
  | .fold s j, pos => if pos = 0 then (V.fold s j).1 else (V.fold s j).2
  | .switch s _ _ _, pos =>
      V.row (s + 1) (pos / (sh.levelAt (s + 1)).m) (pos % (sh.levelAt (s + 1)).m)
  | .blinders _, _ => 0
  | .terminal _ _ _ _ _, pos => if pos < sh.NS then V.ua pos else V.u2 (pos - sh.NS)
  | .barrier, _ => 0

/-- **the observed-core view**: R00's transcript view of the observed core `V` under challenges `ρ`
(O01). `fch`, `tau` are `ρ`'s readers; `sw r t n` is the switch challenge of round `r` fitted to
`(t, n)` as `R00.viewOf` produces it; `cell r i` is `coreKind` (`0` outside rounds `1..k`). Total:
rows outside the query set and out-of-range rounds read `0`. -/
def coreView (V : VCore F) : R00.TView F p q sh where
  cell r i := if 0 < r ∧ r ≤ roundsOf p q sh then coreKind sh V (roundKind (ell p q) sh r) i else 0
  fch := fch ρ
  tau := tauOf ρ
  sw r t n :=
    if r = 0 then R00.fitSwitch t n none else
      match chalAt ρ (r - 1) with
      | some kc => R00.fitSwitch t n (ChalView.asSwitch kc.1 kc.2)
      | none => R00.fitSwitch t n none

variable (V : VCore F) (b : CodeFam F)
  (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)

/-- `µ' = ⟨u_a, k'⟩ + ⟨u2, σ2⟩ − γ·run` at the last stage (solves `TermStmt.Check` exactly), the
stage objects being R00's on the core view -/
def muPrime : F :=
  (∑ i : Fin sh.NS, V.ua i.val *
      R00.kEnd (coreView ρ V) (R00.stageIn (coreView ρ V) cs b x (sh.S - 1)) sh.last (sh.S - 1) i) +
    (∑ i : Fin sh.K2, V.u2 i.val *
      R00.σ2End (coreView ρ V) (R00.stageIn (coreView ρ V) cs b x (sh.S - 1)) (sh.S - 1) i) -
    fch ρ (blindIdx (ell p q) sh) *
      R00.runEnd (coreView ρ V) (R00.stageIn (coreView ρ V) cs b x (sh.S - 1)) (sh.S - 1)

/-- the blinder string `G_a ‖ G2 ‖ µ'` on the read cells (`0` elsewhere); `γ = fch (blindIdx)` and
`z_q = F_{S−1}[q]` is R00's folded word `FEnd` of the last stage -/
def blindCell (pos : ℕ) : F :=
  if h : pos < sh.last.n then
    (if V.inQ (sh.S - 1) pos then
      enc b sh.last.n sh.last.K (fun i => V.ua i.val) ⟨pos, h⟩ - fch ρ (blindIdx (ell p q) sh) *
        R00.FEnd (coreView ρ V) (R00.stageIn (coreView ρ V) cs b x (sh.S - 1)) sh.last (sh.S - 1)
          ⟨pos, h⟩
     else 0)
  else if h2 : pos - sh.last.n < sh.aux.n2 then
    (if V.inS2 (pos - sh.last.n) then
      enc b sh.aux.n2 sh.K2 (fun i => V.u2 i.val) ⟨pos - sh.last.n, h2⟩ -
        fch ρ (blindIdx (ell p q) sh) * V.w2 (pos - sh.last.n)
     else 0)
  else muPrime ρ V b cs x

/-- the cell `pos` of a round of kind `k` in `Ψ`: the core cell, or the derived blinder cell -/
def psiKind : RoundKind → ℕ → F
  | .blinders _, pos => blindCell ρ V b cs x pos
  | k, pos => coreKind sh V k pos

/-- the virtual proof sequence of a canonical reading -/
def psiOf : Proofs F p q sh :=
  fun j pos => psiKind ρ V b cs x (roundKind (ell p q) sh (j.val + 1)) pos.val

end Psi

section PsiSlot
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- **SLOT `Psi`**: `Ψ_ρ(Y)`, witness-free by type; parameterized by the public code family and
constraint system (SPEC §9, §7.4). -/
def psi (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M02.PsiFn F p q sh :=
  fun x ρ y => psiOf ρ (readY ρ y) b cs x

end PsiSlot

/-! ## 6. Core identities: `coreOf ∘ Ψ = canon` -/

section Ranges

theorem roundsOf_eq (p q : ℕ) (sh : Shape) :
    roundsOf p q sh = ell p q + 4 + (I02.back sh).length + 2 :=
  I02.length_schedule_eq _ sh

theorem termIdx_eq_rounds (p q : ℕ) (sh : Shape) : termIdx (ell p q) sh = roundsOf p q sh := rfl

theorem foldIdx_pos {p q : ℕ} {sh : Shape} {s j : ℕ} (h1 : 1 ≤ j) :
    0 < foldIdx (ell p q) sh s j := by
  unfold foldIdx; omega

theorem switchIdx_lt {p q : ℕ} {sh : Shape} {s : ℕ} (hs : s + 1 < sh.S) :
    switchIdx (ell p q) sh s < roundsOf p q sh := by
  have := I02.pre_le_back sh (s := s) (by omega)
  rw [switchIdx, I02.stageBase_eq, roundsOf_eq]; omega

theorem mul_add_lt {a n m c : ℕ} (ha : a < n) (hc : c < m) : a * m + c < n * m := by
  nlinarith

theorem mul_add_div {a m c : ℕ} (hc : c < m) : (a * m + c) / m = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, Nat.zero_add]

theorem mul_add_mod {a m c : ℕ} (hc : c < m) : (a * m + c) % m = c := Nat.mul_add_mod_of_lt hc

end Ranges

section CoreLemmas
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
  (ρ : Chals F p q sh)

/-- a cell of `Ψ` inside a genuine round is the kind's cell -/
theorem cellAt_psiOf (V : VCore F) {r i : ℕ} (hr0 : 0 < r) (hr : r ≤ roundsOf p q sh)
    (hi : i < len p q sh r) :
    cellAt (psiOf ρ V b cs x) r i = psiKind ρ V b cs x (roundKind (ell p q) sh r) i := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [cellAt_succ _ (by omega)]
  exact dite_eq_left hi

variable (y : SimCoins F (ell p q) sh)

theorem readY_row (s : Fin sh.levels.length) (i : Fin (sh.levels.get s).t)
    (c : Fin (sh.levels.get s).m) :
    (readY ρ y).row s.val (qv ρ s i) c.val = y.2.2.1 s (firstOcc (qv ρ s) i) c := by
  simp only [readY, show s.val < sh.S from s.isLt, ↓reduceDIte, Fin.eta, firstSlot_at, cellD_fin]

end CoreLemmas

/-! ## 7. Read list, revealed and hidden cells, the full observable history -/

section Reads
variable {F : Type} {p q : ℕ} {sh : Shape}

/-- the row-major cells of rows `X` of an `m`-column word -/
def rowsCells (m : ℕ) (X : Finset ℕ) : Finset ℕ :=
  (X ×ˢ Finset.range m).image fun xc => xc.1 * m + xc.2

theorem mem_rowsCells {m : ℕ} {X : Finset ℕ} {i : ℕ} :
    i ∈ rowsCells m X ↔ ∃ x ∈ X, ∃ c < m, x * m + c = i := by
  simp [rowsCells, and_assoc]

theorem card_rowsCells (m : ℕ) (X : Finset ℕ) : (rowsCells m X).card = m * X.card := by
  unfold rowsCells
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Nat.mul_comm]
  rintro ⟨x, c⟩ hxc ⟨x', c'⟩ hxc' he
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hxc hxc' he
  exact Prod.ext (by rw [← mul_add_div (a := x) hxc.2, he, mul_add_div hxc'.2])
    (by rw [← mul_add_mod (a := x) hxc.2, he, mul_add_mod hxc'.2])

/-- `set Q_s` (distinct rows of `O_s` read; `∅` for `s ≥ S`) -/
def qSet (ρ : Chals F p q sh) (s : ℕ) : Finset ℕ :=
  if hs : s < sh.S then Finset.univ.image (qv ρ ⟨s, hs⟩) else ∅

/-- `set S2` (distinct cells of `W2` and of `G2` read) -/
def s2Set (ρ : Chals F p q sh) : Finset ℕ := Finset.univ.image (s2v ρ)

theorem card_qSet_le (ρ : Chals F p q sh) (s : ℕ) : (qSet ρ s).card ≤ (sh.levelAt s).t := by
  unfold qSet
  split_ifs with hs
  · exact Finset.card_image_le.trans (by simp [levelAt_get sh ⟨s, hs⟩])
  · simp

theorem card_s2Set_le (ρ : Chals F p q sh) : (s2Set ρ).card ≤ sh.aux.t2 :=
  Finset.card_image_le.trans (by simp)

theorem s2Set_lt (ρ : Chals F p q sh) {x : ℕ} (hx : x ∈ s2Set ρ) : x < sh.aux.n2 := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  exact (s2Of ρ i).isLt

/-- **The read set of a round kind** (SPEC §7.2 read list, as cell positions): every cell of a
scalar message; the rows of `O_s` at `set Q_s` (all `m_s` cells of each); `W2` at `set S2`;
`G_a` at `set Q_{S−1}`, `G2` at `set S2` and `µ'`; all of `u_a ‖ u2`. Nothing else. -/
def readsOfKind (ρ : Chals F p q sh) : RoundKind → Finset ℕ
  | .commitW1 _ _ => rowsCells (sh.levelAt 0).m (qSet ρ 0)
  | .maskSum => Finset.range 1
  | .front _ => Finset.range 3
  | .commitW2 _ => s2Set ρ
  | .gadget => Finset.range 2
  | .fold _ _ => Finset.range 2
  | .switch s _ _ _ => rowsCells (sh.levelAt (s + 1)).m (qSet ρ (s + 1))
  | .blinders _ =>
      qSet ρ (sh.S - 1) ∪ (s2Set ρ).image (fun x => (sh.last.n : ℕ) + x) ∪
        {(sh.last.n : ℕ) + (sh.aux.n2 : ℕ)}
  | .terminal c _ _ _ _ => Finset.range c
  | .barrier => ∅

/-- revealed cell positions of Review round `r` under challenges `ρ` -/
def revealed (ρ : Chals F p q sh) (r : ℕ) : Finset ℕ := readsOfKind ρ (roundKind (ell p q) sh r)

/-- never-revealed cell positions of Review round `r` (the cells `Ψ` need not simulate) -/
def hidden (ρ : Chals F p q sh) (r : ℕ) : Finset ℕ := Finset.range (len p q sh r) \ revealed ρ r

/-- **the read list** (slot type `ReadList`, a function of `ρ` only): the revealed cells -/
def readList : ReadList F p q sh :=
  fun ρ j => Finset.univ.filter fun pos => pos.val ∈ revealed ρ (j.val + 1)

theorem mem_readList (ρ : Chals F p q sh) (j : Fin (roundsOf p q sh))
    (pos : Fin (len p q sh (j.val + 1))) : pos ∈ readList ρ j ↔ pos.val ∈ revealed ρ (j.val + 1) := by
  simp [readList]

/-- **read cells against the declared per-round query counts** (`Interfaces.queriesOf`; repeated
query positions counted once). No admissibility hypothesis. -/
theorem card_revealed_le_queries (ρ : Chals F p q sh) (r : ℕ) :
    (revealed ρ r).card ≤ queriesOf sh (roundKind (ell p q) sh r) := by
  unfold revealed
  generalize roundKind (ell p q) sh r = k
  cases k with
  | commitW1 c ℓ =>
      simp only [readsOfKind, queriesOf, card_rowsCells, level0_eq_levelAt]
      exact Nat.mul_le_mul_left _ (card_qSet_le ρ 0)
  | switch s c t n =>
      simp only [readsOfKind, queriesOf, card_rowsCells]
      exact Nat.mul_le_mul_left _ (card_qSet_le ρ (s + 1))
  | commitW2 c => exact card_s2Set_le ρ
  | blinders c =>
      simp only [readsOfKind, queriesOf]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ((card_qSet_le ρ _).trans (by rw [R00.levelAt_last]))
          (Finset.card_image_le.trans (card_s2Set_le ρ)))) (by simp))
  | _ => simp [readsOfKind, queriesOf]

end Reads

/-! ### The full observable history, in round order -/

/- one entry of the verifier's observable history: a read field cell of a proof string, or a
challenge. -/
section History
variable {F : Type} {p q : ℕ} {sh : Shape}
open IOPKnowledge

abbrev Entry (F : Type) (p q : ℕ) (sh : Shape) :=
  ObservableHistory.Entry F (len p q sh) (Rand F p q sh) (roundsOf p q sh)

def history (ρ : Chals F p q sh) (pf : Proofs F p q sh) : List (Entry F p q sh) :=
  ObservableHistory.history (readList ρ) ρ pf

def answersOfHistory (h : List (Entry F p q sh)) := ObservableHistory.answersOfHistory h

def histAnswers (ρ : Chals F p q sh) (pf : Proofs F p q sh) :
    QueryAnswers (fun _ => F) (len p q sh) (roundsOf p q sh) :=
  fun j pos => if pos ∈ readList ρ j then some (pf j pos) else none

def fillOf [Zero F] (A : QueryAnswers (fun _ => F) (len p q sh) (roundsOf p q sh)) :
    Proofs F p q sh := ObservableHistory.fillOf A

end History

section Project
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- the `View` computed from a history projection by the verifier's own read program -/
def projectView (verifier : QueryFn F p q sh) (x : Fin p → F) (ρ : Chals F p q sh)
    (A : QueryAnswers (fun _ => F) (len p q sh) (roundsOf p q sh)) :
    View (Fin p → F) (fun _ => F) (len p q sh) (Rand F p q sh) (roundsOf p q sh) :=
  (x, ρ, ((verifier x ρ).run (fillOf A)).2)

/-- a verifier reading within `readList` runs identically on `pf` and on its history -/
theorem run_history (verifier : QueryFn F p q sh)
    (hreads : ∀ x ρ, ReadsWithin (readList ρ) (verifier x ρ)) (x : Fin p → F) (ρ : Chals F p q sh)
    (pf : Proofs F p q sh) :
    (verifier x ρ).run pf = (verifier x ρ).run (fillOf (answersOfHistory (history ρ pf))) :=
  IOPKnowledge.ObservableHistory.run_history _ _ (hreads x ρ) ρ pf

/-- **Review's `View` is a total projection of the full history** (for any prover; the verifier
reads within `readList`, the P01.reads premise) -/
theorem view_eq_projectView (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh)
    (hreads : ∀ x ρ, ReadsWithin (readList ρ) (verifier x ρ)) (x : Fin p → F) (w : Fin q → F)
    (c : Coins F p q sh) (ρ : Chals F p q sh) :
    (mkIOP prover verifier).view x w c ρ =
      projectView verifier x ρ (answersOfHistory (history ρ ((mkIOP prover verifier).honest x w c ρ))) := by
  have := run_history verifier hreads x ρ ((mkIOP prover verifier).honest x w c ρ)
  simp only [IOP.view, projectView]
  rw [← this]
  rfl

/-- the simulator form `M03.simOf` is the same projection, of the history of `Ψ(canon y)` -/
theorem simOf_eq_projectView [CharP F 2] (verifier : QueryFn F p q sh)
    (hreads : ∀ x ρ, ReadsWithin (readList ρ) (verifier x ρ)) (Psi : G06R2.M02.PsiFn F p q sh)
    (x : Fin p → F) (ρ : Chals F p q sh) (y : SimCoins F (ell p q) sh) :
    M03.simOf verifier Psi canon x (ρ, y) =
      projectView verifier x ρ (answersOfHistory (history ρ (Psi x ρ (canon ρ y)))) := by
  simp only [M03.simOf, projectView, ← run_history verifier hreads]

end Project

/-! ## 8. Leakage ledger -/

section Ledger
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ}

/-- one row of the leakage ledger (data only): round, kind, I03 cell count, static maximum of
distinct revealed cells (`queriesOf`), pad budget -/
structure LedgerRow where
  round : ℕ
  kind : RoundKind
  cells : ℕ
  reveals : ℕ
  budget : ℕ
  deriving DecidableEq, Repr

end Ledger

/-! ### Leakage count: fresh simulator coordinates vs derived cells -/

/-! ## 10. Reader and cell identities of the observed-core view `coreView ρ V` (O01)

`coreView ρ V` (§5) is R00's transcript view of the observed core `V`. These are the identities
P04 composes with R00's stage congruence law (`R00.stageIn_congr`): the challenge readers of `ρ`
against any proof prefix's `R00.viewOf`, and the cells of the core view at the genuine rounds. -/

section CoreView
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
variable (ρ : Chals F p q sh) (V : VCore F)

theorem switchIdx_pos (s : ℕ) : 0 < switchIdx (ell p q) sh s := by
  unfold switchIdx stageBase; omega

/-- a cell of a genuine round of the view is the kind's core cell -/
theorem coreView_cell {r : ℕ} (hr0 : 0 < r) (hr : r ≤ roundsOf p q sh) (i : ℕ) :
    (coreView ρ V).cell r i = coreKind sh V (roundKind (ell p q) sh r) i :=
  ite_eq_left ⟨hr0, hr⟩

/-! ### Challenge readers against the view of any proof prefix -/

/-- the view of ANY proof prefix has the same challenge readers as the core view -/
theorem fch_eq_viewOf (pf : Proofs F p q sh) (r : ℕ) : fch ρ r = (R00.viewOf pf ρ).fch r := by
  unfold fch
  by_cases h0 : r = 0
  · subst h0; simp [R00.viewOf]
  · simp only [h0, ite_false, chalAt, R00.viewOf]
    split_ifs <;> first | rfl | omega

theorem tauOfChal_eq_fit (ℓ : ℕ) (k : RoundKind) (c : k.Chal F) :
    tauOfChal ℓ k c = R00.fitTau ℓ (ChalView.asTau k c) := by
  cases k <;> rfl

theorem tauOf_eq_viewOf (pf : Proofs F p q sh) : tauOf ρ = (R00.viewOf pf ρ).tau := by
  simp only [tauOf, chalAt, dite_eq_left (roundsOf_pos p q sh), R00.viewOf, tauOfChal_eq_fit]

/-- the switch challenges of the core view and of the view of any proof prefix agree at EVERY
round and shape (so `R00.ObsAgree.sw` holds against `viewOf pf ρ`) -/
theorem sw_viewOf_eq_coreView (pf : Proofs F p q sh) (r : ℕ) (t : ℕ) (n : ℕ+) :
    (R00.viewOf pf ρ).sw r t n = (coreView ρ V).sw r t n := by
  by_cases h0 : r = 0
  · simp [R00.viewOf, coreView, h0]
  · simp only [R00.viewOf, coreView, h0, ite_false, chalAt]
    split_ifs <;> first | rfl | omega

end CoreView

end Zook.Char2.Capstone.M02
