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
`simOf_eq_projectView`; M04/M05 use `obsOf`, `qOf`, `s2Of`, `canon`. The verifier recomputation of
§5 (`stageIn`, `zAt`, `muPrime`) is the twin of R00's `TView` machine (same leaf calls); P01 should
build its `decisionCore` on one of the two so that P04's derived-cell equalities are definitional.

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

/-- `ζ_s` of a switch challenge, fitted to length `t` -/
def zetaOfChal [Zero F] (t : ℕ) : (k : RoundKind) → k.Chal F → Fin t → F
  | .switch _ _ _ _, c => fitV t c.2
  | _, _ => fun _ => 0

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

theorem firstOcc_spec (Q : Fin t → α) (i : Fin t) : Q (firstOcc Q i) = Q i := by
  have h := Finset.min'_mem (Finset.univ.filter fun i' => Q i' = Q i) ⟨i, by simp⟩
  rw [Finset.mem_filter] at h
  exact h.2

theorem firstOcc_congr (Q : Fin t → α) {i i' : Fin t} (h : Q i = Q i') :
    firstOcc Q i = firstOcc Q i' := by
  unfold firstOcc
  congr 1
  simp [h]

theorem firstOcc_idem (Q : Fin t → α) (i : Fin t) : firstOcc Q (firstOcc Q i) = firstOcc Q i :=
  firstOcc_congr Q (firstOcc_spec Q i)

/-- the first slot reading position `x`, if any -/
def firstSlot (Q : Fin t → α) (x : α) : Option (Fin t) :=
  if h : (Finset.univ.filter fun i => Q i = x).Nonempty then
    some ((Finset.univ.filter fun i => Q i = x).min' h) else none

theorem firstSlot_at (Q : Fin t → α) (i : Fin t) : firstSlot Q (Q i) = some (firstOcc Q i) := by
  have h : (Finset.univ.filter fun i' => Q i' = Q i).Nonempty := ⟨i, by simp⟩
  simp only [firstSlot, firstOcc, h, ↓reduceDIte]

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
  have hne : sh.levels ≠ [] := by
    intro h; have := s.isLt; simp [h] at this
  simp only [Shape.last, List.getLastD_eq_getLast? , List.getLast?_eq_some_getLast hne, Option.getD_some,
    List.getLast_eq_getElem, List.get_eq_getElem]
  congr 1
  omega

theorem level0_eq_levelAt (sh : Shape) : sh.level0 = sh.levelAt 0 := by
  unfold Shape.level0 Shape.levelAt
  cases sh.levels <;> rfl

/-- **M02.1 (frozen `G06R2.M02.qSpec`)**: the query slots are exactly the challenge components,
for every challenge sequence `ρ` (zeros and repeated positions included). -/
theorem qSpec_holds {F : Type} (p q : ℕ) (sh : Shape) :
    G06R2.M02.qSpec (F := F) (p := p) (q := q) sh qOf s2Of := by
  intro ρ s j
  constructor
  · intro hs hj
    have hr : qRound p q sh s.val - 1 = j.val := by
      simp only [qRound, Shape.S, hs, ite_true]; omega
    have hk : roundKind (ell p q) sh (j.val + 1) =
        .switch s.val ((sh.levelAt (s.val + 1)).n * (sh.levelAt (s.val + 1)).m)
          (sh.levels.get s).t (sh.levels.get s).n := by
      rw [hj, I02.roundKind_switch _ _ hs, levelAt_get]
    unfold qOf
    rw [hr, chalAt_val]
    exact qOfChal_switch _ _ _ _ _ _ hk
  · intro hs hj
    have hr : qRound p q sh s.val - 1 = j.val := by
      simp only [qRound, Shape.S, hs, lt_irrefl, ite_false]; omega
    have hr2 : termIdx (ell p q) sh - 1 = j.val := by omega
    have hk : roundKind (ell p q) sh (j.val + 1) =
        .terminal (sh.NS + sh.K2) (sh.levels.get s).t (sh.levels.get s).n sh.aux.t2 sh.aux.n2 := by
      rw [hj, I02.roundKind_term, last_get sh s hs]
    unfold qOf s2Of
    rw [hr, hr2, chalAt_val]
    exact qOfChal_terminal _ _ _ _ _ _ _ hk

/-! ## 3. The core history projection (SPEC §9 `Y`, in actual field cells) -/

section Core
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- cell `i` of the proof string of Review round `r` (1-based); `0` outside `1..k` or the string -/
def cellAt (pf : Proofs F p q sh) (r i : ℕ) : F :=
  if h : 0 < r ∧ r ≤ roundsOf p q sh then cellD (pf ⟨r - 1, by omega⟩) i else 0

theorem cellAt_succ (pf : Proofs F p q sh) {r : ℕ} (hr : r < roundsOf p q sh) (i : ℕ) :
    cellAt pf (r + 1) i = cellD (pf ⟨r, hr⟩) i := by
  unfold cellAt
  split
  · rfl
  · rename_i h; exact absurd ⟨Nat.succ_pos r, hr⟩ h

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

theorem canon_idem (ρ : Chals F p q sh) (y : SimCoins F (ell p q) sh) :
    canon ρ (canon ρ y) = canon ρ y := by
  simp only [canon, firstOcc_idem]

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

/-! ### The verifier's own recomputation from `(x, ρ, Y)` (SPEC §7.2; no witness, no coin) -/

export Upstreaming.Folding (foldN foldsN natOf2)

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

/-- `(Q_s, ζ_s)` of the switch `s → s+1`, at the level-`s` shape -/
def swAt (s : ℕ) : QueryTuple (sh.levelAt s).t (sh.levelAt s).n × (Fin (sh.levelAt s).t → F) :=
  match chalAt ρ (switchIdx (ell p q) sh s - 1) with
  | some kc => (qOfChal _ _ kc.1 kc.2, zetaOfChal _ kc.1 kc.2)
  | none => (fun _ => ⟨0, (sh.levelAt s).n.pos⟩, fun _ => 0)

/-- `θ_{s,j}` -/
def theta (s j : ℕ) : F := fch ρ (foldIdx (ell p q) sh s j)

/-- `θ_{s,·}` as a vector (the `θ` of `maskCoeff`/`sigma2Next`) -/
def thetaVec (s : ℕ) : Fin (sh.levelAt s).μ → F := fun i => theta ρ s (i.val + 1)

/-- `γ` (blinder round) -/
def gammaOf : F := fch ρ (blindIdx (ell p q) sh)

variable (V : VCore F)

/-- front messages `(c0, c2, c3)` of round `i+1` from `T_sc` -/
def frontMsgs : Fin (ell p q) → FrontMsg F :=
  fun i => (V.tsc (1 + 3 * i.val), V.tsc (2 + 3 * i.val), V.tsc (3 + 3 * i.val))

/-- `α` -/
def alphaOf : Fin (ell p q) → F := fun i => fch ρ (i.val + 3)

/-- front public data after `η` (`R = run_ℓ` recomputed from `T_sc`) -/
def pubOf (x : Fin p → F) : FrontPub F p (ell p q) where
  x := x
  τ := tauOf ρ
  ε := fch ρ 2
  α := alphaOf ρ
  lam := fch ρ (ell p q + 3)
  η := fch ρ (ell p q + 4)
  T := V.tu.1
  U := V.tu.2
  R := frontRun (V.tsc 0) (frontMsgs V) (alphaOf ρ) (ell p q)

/-- stage input: kernel columns (column, coordinate), `σ2^{(s)}`, running claim. Data only. -/
structure StageIn (F : Type) (K2 : ℕ) where
  ker : ℕ → ℕ → F
  σ2 : Fin K2 → F
  run : F

variable (st : StageIn F sh.K2)

/-- running claim after `j` folds of stage `s` -/
def runAt (s : ℕ) : ℕ → F
  | 0 => st.run
  | j + 1 => foldStep (runAt s j) (V.fold s (j + 1)) (theta ρ s (j + 1))

/-- kernel after `j` folds of stage `s` -/
def kerAt (s j : ℕ) : ℕ → ℕ → F := foldsN (sh.levelAt s).μ (theta ρ s) j st.ker

/-- `z = ⟨eq(θ_s), O_s[x]⟩`: row `x` of `O_s` fully folded -/
def zAt (s x : ℕ) : F :=
  foldsN (sh.levelAt s).μ (theta ρ s) (sh.levelAt s).μ (fun c => V.row s x c) 0

/-- `σ2^{(s+1)}` -/
def σ2End (s : ℕ) : Fin sh.K2 → F :=
  sigma2Next (sh.aux.κ2 + sh.maskOffset s) (sh.levelAt s).μ st.σ2 (thetaVec ρ s)

/-- stage-end kernel `k'` -/
def kEnd (s : ℕ) : Fin (sh.levelAt s).K → F := fun i => kerAt ρ st s (sh.levelAt s).μ 0 i.val

/-- running claim at the end of stage `s` -/
def runEnd (s : ℕ) : F := runAt ρ V st s (sh.levelAt s).μ

/-- the switch `s → s+1`: LAY-DP kernel with zero pads, `σ2` after stage `s`,
`run += Σ_u ζ_u z(Q_u)` -/
def switchStep (b : CodeFam F) (s : ℕ) : StageIn F sh.K2 where
  ker := natOf2 (switchKernel b (sh.levelAt s) (sh.levelAt (s + 1)) (kEnd ρ st s) (swAt ρ s).1
    (swAt ρ s).2)
  σ2 := σ2End ρ st s
  run := runEnd ρ V st s + ∑ u, (swAt ρ s).2 u * zAt ρ V s ((swAt ρ s).1 u).val

variable (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)

/-- stage 0 starts after `η`: kernel `σ1`, `σ2Init`, claim `µ` -/
def start0 : StageIn F sh.K2 where
  ker := natOf2 (sigma1 cs (pubOf ρ V x) sh.level0)
  σ2 := sigma2Init (pubOf ρ V x) sh
  run := muBatch cs (pubOf ρ V x)

/-- stage inputs, by recursion over the switches -/
def stageIn : ℕ → StageIn F sh.K2
  | 0 => start0 ρ V cs x
  | s + 1 => switchStep ρ V (stageIn s) b s

/-- `µ' = ⟨u_a, k'⟩ + ⟨u2, σ2⟩ − γ·run` at the last stage (solves `TermStmt.Check` exactly) -/
def muPrime : F :=
  (∑ i : Fin sh.NS, V.ua i.val * kerAt ρ (stageIn ρ V b cs x (sh.S - 1)) (sh.S - 1)
      (sh.levelAt (sh.S - 1)).μ 0 i.val) +
    (∑ i : Fin sh.K2, V.u2 i.val * σ2End ρ (stageIn ρ V b cs x (sh.S - 1)) (sh.S - 1) i) -
    gammaOf ρ * runEnd ρ V (stageIn ρ V b cs x (sh.S - 1)) (sh.S - 1)

/-- the blinder string `G_a ‖ G2 ‖ µ'` on the read cells (`0` elsewhere) -/
def blindCell (pos : ℕ) : F :=
  if h : pos < sh.last.n then
    (if V.inQ (sh.S - 1) pos then
      enc b sh.last.n sh.last.K (fun i => V.ua i.val) ⟨pos, h⟩ - gammaOf ρ * zAt ρ V (sh.S - 1) pos
     else 0)
  else if h2 : pos - sh.last.n < sh.aux.n2 then
    (if V.inS2 (pos - sh.last.n) then
      enc b sh.aux.n2 sh.K2 (fun i => V.u2 i.val) ⟨pos - sh.last.n, h2⟩ - gammaOf ρ * V.w2 (pos - sh.last.n)
     else 0)
  else muPrime ρ V b cs x

/-- the cell `pos` of a round of kind `k` in `Ψ` -/
def psiKind : RoundKind → ℕ → F
  | .commitW1 _ _, pos => V.row 0 (pos / (sh.levelAt 0).m) (pos % (sh.levelAt 0).m)
  | .maskSum, _ => V.tsc 0
  | .front j, pos => V.tsc (1 + 3 * (j - 1) + pos)
  | .commitW2 _, pos => V.w2 pos
  | .gadget, pos => if pos = 0 then V.tu.1 else V.tu.2
  | .fold s j, pos => if pos = 0 then (V.fold s j).1 else (V.fold s j).2
  | .switch s _ _ _, pos =>
      V.row (s + 1) (pos / (sh.levelAt (s + 1)).m) (pos % (sh.levelAt (s + 1)).m)
  | .blinders _, pos => blindCell ρ V b cs x pos
  | .terminal _ _ _ _ _, pos => if pos < sh.NS then V.ua pos else V.u2 (pos - sh.NS)
  | .barrier, _ => 0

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

theorem foldIdx_lt {p q : ℕ} {sh : Shape} {s j : ℕ} (hs : s < sh.S) (h1 : 1 ≤ j)
    (h2 : j ≤ (sh.levelAt s).μ) : foldIdx (ell p q) sh s j < roundsOf p q sh := by
  have := ((I02.order_all (ell p q) sh).1 s j hs h1 h2).2
  rw [I02.blindIdx_eq] at this; rw [roundsOf_eq]; omega

theorem foldIdx_pos {p q : ℕ} {sh : Shape} {s j : ℕ} (h1 : 1 ≤ j) :
    0 < foldIdx (ell p q) sh s j := by
  unfold foldIdx; omega

theorem switchIdx_lt {p q : ℕ} {sh : Shape} {s : ℕ} (hs : s + 1 < sh.S) :
    switchIdx (ell p q) sh s < roundsOf p q sh := by
  have := I02.pre_le_back sh (s := s) (by omega)
  rw [switchIdx, I02.stageBase_eq, roundsOf_eq]; omega

theorem mul_add_lt {a n m c : ℕ} (ha : a < n) (hc : c < m) : a * m + c < n * m := by
  calc a * m + c < a * m + m := by omega
    _ = (a + 1) * m := by ring
    _ ≤ n * m := Nat.mul_le_mul_right _ ha

theorem mul_add_div {a m c : ℕ} (hc : c < m) : (a * m + c) / m = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, Nat.zero_add]

theorem mul_add_mod {a m c : ℕ} (hc : c < m) : (a * m + c) % m = c := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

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
  unfold cellD
  split
  · rfl
  · rename_i h; exact absurd hi h

variable (y : SimCoins F (ell p q) sh)

theorem readY_row (s : Fin sh.levels.length) (i : Fin (sh.levels.get s).t)
    (c : Fin (sh.levels.get s).m) :
    (readY ρ y).row s.val (qv ρ s i) c.val = y.2.2.1 s (firstOcc (qv ρ s) i) c := by
  obtain ⟨s, hs⟩ := s
  have hs' : s < sh.S := hs
  simp only [readY, hs', ↓reduceDIte]
  rw [firstSlot_at]
  exact cellD_fin _ _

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
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hxc hxc'
  simp only at he
  have h1 : x = x' := by rw [← mul_add_div (a := x) hxc.2, he, mul_add_div hxc'.2]
  have h2 : c = c' := by rw [← mul_add_mod (a := x) hxc.2, he, mul_add_mod hxc'.2]
  rw [h1, h2]

/-- `set Q_s` (distinct rows of `O_s` read; `∅` for `s ≥ S`) -/
def qSet (ρ : Chals F p q sh) (s : ℕ) : Finset ℕ :=
  if hs : s < sh.S then Finset.univ.image (qv ρ ⟨s, hs⟩) else ∅

/-- `set S2` (distinct cells of `W2` and of `G2` read) -/
def s2Set (ρ : Chals F p q sh) : Finset ℕ := Finset.univ.image (s2v ρ)

theorem card_qSet_le (ρ : Chals F p q sh) (s : ℕ) : (qSet ρ s).card ≤ (sh.levelAt s).t := by
  unfold qSet
  split
  · rename_i hs
    refine (Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, levelAt_get sh ⟨s, hs⟩]
  · simp

theorem card_s2Set_le (ρ : Chals F p q sh) : (s2Set ρ).card ≤ sh.aux.t2 := by
  unfold s2Set
  exact (Finset.card_image_le).trans (by simp)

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
      refine (Finset.card_union_le _ _).trans ?_
      refine Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) (by simp)
      · refine (card_qSet_le ρ _).trans (le_of_eq ?_)
        unfold Shape.levelAt Shape.last Shape.S
        rcases List.eq_nil_or_concat sh.levels with h | ⟨L, l, h⟩
        · simp [h]
        · simp [h, List.getD_eq_getElem?_getD]
      · exact Finset.card_image_le.trans (card_s2Set_le ρ)
  | terminal c t n t2 n2 => simp [readsOfKind, queriesOf]
  | maskSum => simp [readsOfKind, queriesOf]
  | front j => simp [readsOfKind, queriesOf]
  | gadget => simp [readsOfKind, queriesOf]
  | fold s j => simp [readsOfKind, queriesOf]
  | barrier => simp [readsOfKind, queriesOf]

end Reads

/-! ### The full observable history, in round order -/

/-- one entry of the verifier's observable history: a read field cell of a proof string, or a
challenge. -/
inductive Entry (F : Type) (p q : ℕ) (sh : Shape) where
  | cell (j : Fin (roundsOf p q sh)) (pos : Fin (len p q sh (j.val + 1))) (v : F)
  | chal (j : Fin (roundsOf p q sh)) (c : Rand F p q sh (j.val + 1))

section History
variable {F : Type} {p q : ℕ} {sh : Shape}

/-- round `j+1` of the history: its read cells in increasing position, then `ρ_{j+1}` -/
def roundEntries (ρ : Chals F p q sh) (pf : Proofs F p q sh) (j : Fin (roundsOf p q sh)) :
    List (Entry F p q sh) :=
  ((readList ρ j).sort (· ≤ ·)).map (fun pos => .cell j pos (pf j pos)) ++ [.chal j (ρ j)]

/-- **The full observable history** of the verifier on proof strings `pf` and challenges `ρ`:
for each round `1..k` in the order of the round schedule, every read field cell (every cell of a
scalar message, the read cells of each oracle) and then the challenge. Total; causal: round
`j`'s entries mention only `pf j` and `ρ j`. -/
def history (ρ : Chals F p q sh) (pf : Proofs F p q sh) : List (Entry F p q sh) :=
  (List.finRange (roundsOf p q sh)).flatMap (roundEntries ρ pf)

theorem length_roundEntries (ρ : Chals F p q sh) (pf : Proofs F p q sh)
    (j : Fin (roundsOf p q sh)) : (roundEntries ρ pf j).length = (readList ρ j).card + 1 := by
  simp [roundEntries, Finset.length_sort]

/-- history length = read cells + one challenge per round -/
theorem history_length (ρ : Chals F p q sh) (pf : Proofs F p q sh) :
    (history ρ pf).length = ∑ j, (readList ρ j).card + roundsOf p q sh := by
  rw [history, List.length_flatMap]
  simp only [length_roundEntries]
  rw [← Fin.sum_univ_def, Finset.sum_add_distrib]
  simp

theorem mem_history_cell (ρ : Chals F p q sh) (pf : Proofs F p q sh) (j : Fin (roundsOf p q sh))
    (pos : Fin (len p q sh (j.val + 1))) (v : F) :
    Entry.cell j pos v ∈ history ρ pf ↔ pos ∈ readList ρ j ∧ v = pf j pos := by
  simp only [history, roundEntries, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_append, List.mem_map, Finset.mem_sort, List.mem_singleton, reduceCtorEq, or_false]
  constructor
  · rintro ⟨j', pos', hp, he⟩
    cases he
    exact ⟨hp, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨j, pos, hp, rfl⟩

theorem mem_history_chal (ρ : Chals F p q sh) (pf : Proofs F p q sh) (j : Fin (roundsOf p q sh))
    (c : Rand F p q sh (j.val + 1)) : Entry.chal j c ∈ history ρ pf ↔ c = ρ j := by
  simp only [history, roundEntries, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_append, List.mem_map, List.mem_singleton, reduceCtorEq, and_false, exists_false,
    false_or]
  constructor
  · rintro ⟨j', he⟩; cases he; rfl
  · rintro rfl; exact ⟨j, rfl⟩

/-! ### Projection of the history to Review's `View` -/

/-- the answer an entry gives for cell `pos` of round `j+1` -/
def entryAnswer (j : Fin (roundsOf p q sh)) (pos : Fin (len p q sh (j.val + 1))) :
    Entry F p q sh → Option F
  | .cell j' pos' v => if j' = j ∧ pos'.val = pos.val then some v else none
  | .chal _ _ => none

/-- **total projection** of a history to Review's `QueryAnswers` (`none` = cell not in history) -/
def answersOfHistory (h : List (Entry F p q sh)) :
    QueryAnswers (fun _ => F) (len p q sh) (roundsOf p q sh) :=
  fun j pos => h.findSome? (entryAnswer j pos)

/-- the read-list answers of proof strings `pf` -/
def histAnswers (ρ : Chals F p q sh) (pf : Proofs F p q sh) :
    QueryAnswers (fun _ => F) (len p q sh) (roundsOf p q sh) :=
  fun j pos => if pos ∈ readList ρ j then some (pf j pos) else none

theorem entryAnswer_some {j : Fin (roundsOf p q sh)} {pos : Fin (len p q sh (j.val + 1))}
    {e : Entry F p q sh} {v : F} (h : entryAnswer j pos e = some v) : e = .cell j pos v := by
  cases e with
  | chal _ _ => simp [entryAnswer] at h
  | cell j' pos' v' =>
      simp only [entryAnswer] at h
      split_ifs at h with hc
      obtain ⟨rfl, hp⟩ := hc
      cases h
      rw [Fin.ext hp]

/-- the projection recovers exactly the read-list answers -/
theorem answersOfHistory_history (ρ : Chals F p q sh) (pf : Proofs F p q sh) :
    answersOfHistory (history ρ pf) = histAnswers ρ pf := by
  funext j pos
  simp only [answersOfHistory, histAnswers]
  split_ifs with hmem
  · cases hf : (history ρ pf).findSome? (entryAnswer j pos) with
    | none =>
        rw [List.findSome?_eq_none_iff] at hf
        have := hf _ ((mem_history_cell ρ pf j pos _).2 ⟨hmem, rfl⟩)
        simp [entryAnswer] at this
    | some v =>
        obtain ⟨e, he, hv⟩ := List.exists_of_findSome?_eq_some hf
        rw [entryAnswer_some hv] at he
        rw [((mem_history_cell ρ pf j pos v).1 he).2]
  · rw [List.findSome?_eq_none_iff]
    intro e he
    cases hv : entryAnswer j pos e with
    | none => rfl
    | some v =>
        rw [entryAnswer_some hv] at he
        exact absurd ((mem_history_cell ρ pf j pos v).1 he).1 hmem

/-- `Query.run` sees only the cells of a read list it stays within (local L-READ; V00 owns the
generic statement `V00.lread`) -/
theorem run_congr {Sym : ℕ → Type} {ln : ℕ → ℕ} {k : ℕ} (R : (j : Fin k) → Finset (Fin (ln (j.val + 1))))
    (Q : Query Sym ln k) (hQ : ReadsWithin R Q) (pf pf' : Seq (ProofString Sym ln) k)
    (h : AgreeOn R pf pf') : Q.run pf = Q.run pf' := by
  induction Q with
  | done b => rfl
  | read j pos next ih =>
      simp only [ReadsWithin] at hQ
      simp only [Query.run]
      rw [h j pos hQ.1, ih _ (hQ.2 _)]

variable [Zero F]

/-- proof strings filled from answers (`0` at unanswered cells) -/
def fillOf (A : QueryAnswers (fun _ => F) (len p q sh) (roundsOf p q sh)) : Proofs F p q sh :=
  fun j pos => (A j pos).getD 0

theorem agreeOn_fill (ρ : Chals F p q sh) (pf : Proofs F p q sh) :
    AgreeOn (readList ρ) pf (fillOf (answersOfHistory (history ρ pf))) := by
  intro j pos hpos
  simp [answersOfHistory_history, fillOf, histAnswers, hpos]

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
  run_congr _ _ (hreads x ρ) _ _ (agreeOn_fill ρ pf)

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
  have := run_history verifier hreads x ρ (Psi x ρ (canon ρ y))
  simp only [M03.simOf, projectView]
  rw [← this]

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

variable [CharP F 2]

end Ledger

/-! ### Leakage count: fresh simulator coordinates vs derived cells -/

/-! ## 9. Well-formedness and "no security conclusion" -/

section Sanity
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

end Sanity

/-! ### Hidden cells of `Ψ` are never simulated (they are `0`) -/

section Hidden
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
  (ρ : Chals F p q sh) (y : SimCoins F (ell p q) sh)

end Hidden

/-! ## 10. The observed-core view `coreView ρ V : R00.TView` (O01)

`coreView ρ V` is R00's transcript view of the observed core `V : VCore F` under challenges `ρ`:

* `fch`, `tau` are M02's own readers `fch ρ`, `tauOf ρ`;
* `sw r t n` is the switch challenge of round `r` fitted to `(t, n)` exactly as `R00.viewOf`
  produces it (`fitSwitch ∘ asSwitch`; the terminal round reads as the zero tuple, as in `viewOf`);
* `cell r i` places the core cells with the SAME placement as `Ψ` (`psiKind`), except that the blind
  round is the placeholder `0` (the blind cells are derived from `V`, never observed): `coreKind` is
  `psiKind` with the `blinders` case `0` (`psiKind_eq_coreKind`), so no `b, cs, x` are needed.

The reader identities below are the content of P04's bridge lemmas (`fch_eq` .. `zAt_eq`) once and
for all: they hold for every `V`, with no observed-cell premise. -/

section CoreView
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- cell `pos` of a round of kind `k` of the observed core: `psiKind`, with the blind round `0` -/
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

/-- **the observed-core view**: total, `0` outside rounds `1..k`, in the blind round and at kinds
without cells -/
def coreView (ρ : Chals F p q sh) (V : VCore F) : R00.TView F p q sh where
  cell r i := if 0 < r ∧ r ≤ roundsOf p q sh then coreKind sh V (roundKind (ell p q) sh r) i else 0
  fch := fch ρ
  tau := tauOf ρ
  sw r t n :=
    if r = 0 then R00.fitSwitch t n none else
      match chalAt ρ (r - 1) with
      | some kc => R00.fitSwitch t n (ChalView.asSwitch kc.1 kc.2)
      | none => R00.fitSwitch t n none

/-- `coreKind` IS `psiKind` away from the blinder kind (the placement of `Ψ` is reused verbatim) -/
theorem psiKind_eq_coreKind (ρ : Chals F p q sh) (V : VCore F) (b : CodeFam F)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (k : RoundKind)
    (hk : ∀ c, k ≠ .blinders c) (pos : ℕ) : psiKind ρ V b cs x k pos = coreKind sh V k pos := by
  cases k with
  | blinders c => exact absurd rfl (hk c)
  | _ => rfl

variable (ρ : Chals F p q sh) (V : VCore F)

theorem ell_add_six_le_roundsOf : ell p q + 6 ≤ roundsOf p q sh := by
  rw [roundsOf_eq]; omega

theorem switchIdx_pos (s : ℕ) : 0 < switchIdx (ell p q) sh s := by
  unfold switchIdx stageBase; omega

theorem lt_S_of_mu_pos {s : ℕ} (h : 0 < (sh.levelAt s).μ) : s < sh.S := by
  by_contra hs
  have hd : sh.levelAt s = default := by
    unfold Shape.levelAt
    exact List.getD_eq_default _ _ (by unfold Shape.S at hs; omega)
  rw [hd] at h
  exact absurd h (by decide)

/-- a cell of a genuine round of the view is the kind's core cell -/
theorem coreView_cell {r : ℕ} (hr0 : 0 < r) (hr : r ≤ roundsOf p q sh) (i : ℕ) :
    (coreView ρ V).cell r i = coreKind sh V (roundKind (ell p q) sh r) i := by
  simp only [coreView]
  exact ite_eq_left ⟨hr0, hr⟩

/-- a core cell of a non-blind round is the cell of `Ψ` -/
theorem coreView_cell_psiOf (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) {r : ℕ} (hr0 : 0 < r) (hr : r ≤ roundsOf p q sh)
    (hk : ∀ c, roundKind (ell p q) sh r ≠ .blinders c) (i : ℕ) :
    (coreView ρ V).cell r i = psiKind ρ V b cs x (roundKind (ell p q) sh r) i := by
  rw [coreView_cell ρ V hr0 hr, psiKind_eq_coreKind ρ V b cs x _ hk]

/-! ### Challenge readers -/

theorem fch_coreView (r : ℕ) : fch ρ r = (coreView ρ V).fch r := rfl

theorem tauOf_coreView : tauOf ρ = (coreView ρ V).tau := rfl

theorem theta_coreView : theta ρ = R00.theta (coreView ρ V) := rfl

theorem thetaVec_coreView (s : ℕ) : thetaVec ρ s = R00.thetaVec (coreView ρ V) s := rfl

theorem gamma_coreView : gammaOf ρ = (coreView ρ V).fch (blindIdx (ell p q) sh) := rfl

/-- M02's switch-challenge reader and R00's `fitSwitch` agree on every non-terminal kind -/
theorem swPair_fit (t : ℕ) (n : ℕ+) (k : RoundKind) (c : k.Chal F)
    (hk : ∀ cells t n t2 n2, k ≠ .terminal cells t n t2 n2) :
    (qOfChal t n k c, zetaOfChal t k c) = R00.fitSwitch t n (ChalView.asSwitch k c) := by
  cases k with
  | terminal cells t' n' t2 n2 => exact absurd rfl (hk cells t' n' t2 n2)
  | _ => rfl

/-- `(Q_s, ζ_s)` of the switch `s → s+1`: M02's `swAt` is R00's `swChal` of the core view -/
theorem swAt_coreView {s : ℕ} (hs : s + 1 < sh.S) : swAt ρ s = R00.swChal (coreView ρ V) s := by
  have hr0 := switchIdx_pos (p := p) (q := q) (sh := sh) s
  have hrk : switchIdx (ell p q) sh s < roundsOf p q sh := switchIdx_lt hs
  have hne : switchIdx (ell p q) sh s ≠ 0 := by omega
  have hkind : roundKind (ell p q) sh (switchIdx (ell p q) sh s - 1 + 1) =
      .switch s ((sh.levelAt (s + 1)).n * (sh.levelAt (s + 1)).m) (sh.levelAt s).t
        (sh.levelAt s).n := by
    rw [Nat.sub_add_cancel hr0]; exact I02.roundKind_switch _ _ hs
  have hnt : ∀ cells t n t2 n2,
      roundKind (ell p q) sh (switchIdx (ell p q) sh s - 1 + 1) ≠ .terminal cells t n t2 n2 := by
    intro cells t n t2 n2 h; rw [hkind] at h; cases h
  have hlt : switchIdx (ell p q) sh s - 1 < roundsOf p q sh := by omega
  simp only [swAt, chalAt, dite_eq_left hlt]
  simp only [R00.swChal, coreView, hne, ite_false, chalAt, dite_eq_left hlt]
  exact swPair_fit _ _ _ _ hnt

/-- the view of ANY proof prefix has the same challenge readers as the core view -/
theorem fch_eq_viewOf (pf : Proofs F p q sh) (r : ℕ) : fch ρ r = (R00.viewOf pf ρ).fch r := by
  unfold fch
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0; simp [R00.viewOf]
  · rw [ite_eq_right (by omega)]
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    by_cases hr : r < roundsOf p q sh
    · rw [R00.fch_viewOf pf ρ r hr]
      simp only [Nat.add_sub_cancel, chalAt, dite_eq_left hr]
      rfl
    · have h1 : ¬ (0 < r + 1 ∧ r + 1 ≤ roundsOf p q sh) := by omega
      simp only [Nat.add_sub_cancel, chalAt, dite_eq_right hr, R00.viewOf, dite_eq_right h1]

theorem tauOfChal_eq_fit (ℓ : ℕ) (k : RoundKind) (c : k.Chal F) :
    tauOfChal ℓ k c = R00.fitTau ℓ (ChalView.asTau k c) := by
  cases k <;> rfl

theorem tauOf_eq_viewOf (pf : Proofs F p q sh) : tauOf ρ = (R00.viewOf pf ρ).tau := by
  have h0 := roundsOf_pos p q sh
  simp only [tauOf, chalAt, dite_eq_left h0, R00.viewOf]
  exact tauOfChal_eq_fit _ _ _

/-- the switch challenges of the core view and of the view of any proof prefix agree at EVERY
round and shape (so `R00.ObsAgree.sw` holds against `viewOf pf ρ`) -/
theorem sw_viewOf_eq_coreView (pf : Proofs F p q sh) (r : ℕ) (t : ℕ) (n : ℕ+) :
    (R00.viewOf pf ρ).sw r t n = (coreView ρ V).sw r t n := by
  by_cases h0 : r = 0
  · subst h0
    simp [R00.viewOf, coreView]
  · obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    by_cases hr : r < roundsOf p q sh
    · have h1 : 0 < r + 1 ∧ r + 1 ≤ roundsOf p q sh := ⟨by omega, hr⟩
      simp only [R00.viewOf, coreView, dite_eq_left h1, h0, ite_false, Nat.add_sub_cancel, chalAt,
        dite_eq_left hr]
    · have h1 : ¬ (0 < r + 1 ∧ r + 1 ≤ roundsOf p q sh) := by omega
      simp only [R00.viewOf, coreView, dite_eq_right h1, h0, ite_false, Nat.add_sub_cancel, chalAt,
        dite_eq_right hr]

/-! ### Front end -/

theorem cell_mask (i : ℕ) : (coreView ρ V).cell 2 i = V.tsc 0 := by
  have := ell_add_six_le_roundsOf (p := p) (q := q) (sh := sh)
  rw [coreView_cell ρ V (r := 2) (by omega) (by omega), I02.roundKind_two]
  rfl

theorem cell_front {i : ℕ} (hi : i < ell p q) (e : ℕ) :
    (coreView ρ V).cell (i + 3) e = V.tsc (1 + 3 * i + e) := by
  have := ell_add_six_le_roundsOf (p := p) (q := q) (sh := sh)
  rw [coreView_cell ρ V (r := i + 3) (by omega) (by omega),
    show i + 3 = 2 + (i + 1) by omega, I02.roundKind_front _ _ (by omega) (by omega)]
  simp only [coreKind, Nat.add_sub_cancel]

theorem cell_gadget (i : ℕ) :
    (coreView ρ V).cell (ell p q + 4) i = if i = 0 then V.tu.1 else V.tu.2 := by
  have := ell_add_six_le_roundsOf (p := p) (q := q) (sh := sh)
  rw [coreView_cell ρ V (r := ell p q + 4) (by omega) (by omega), I02.roundKind_gadget]
  rfl

/-- `W2` cell (round `ℓ+3`): the core cell `V.w2` -/
theorem cell_commitW2 (i : ℕ) : (coreView ρ V).cell (ell p q + 3) i = V.w2 i := by
  have := ell_add_six_le_roundsOf (p := p) (q := q) (sh := sh)
  rw [coreView_cell ρ V (r := ell p q + 3) (by omega) (by omega), I02.roundKind_commitW2]
  rfl

/-- the front messages read from `T_sc` are R00's front messages of the core view -/
theorem fmsg_coreView : frontMsgs V = R00.fmsg (coreView ρ V) := by
  funext i
  have h0 := cell_front ρ V i.isLt 0
  have h1 := cell_front ρ V i.isLt 1
  have h2 := cell_front ρ V i.isLt 2
  show (V.tsc (1 + 3 * i.val), V.tsc (2 + 3 * i.val), V.tsc (3 + 3 * i.val)) =
    ((coreView ρ V).cell (i.val + 3) 0, (coreView ρ V).cell (i.val + 3) 1,
      (coreView ρ V).cell (i.val + 3) 2)
  rw [h0, h1, h2]
  exact Prod.ext rfl (Prod.ext (congrArg V.tsc (by omega)) (congrArg V.tsc (by omega)))

theorem muT_coreView : R00.muT (coreView ρ V) = V.tsc 0 := cell_mask ρ V 0

/-- the front public data of `Ψ`'s recomputation is R00's `pub` of the core view -/
theorem pubOf_coreView (x : Fin p → F) : pubOf ρ V x = R00.pub (coreView ρ V) x := by
  have hT : (coreView ρ V).cell (ell p q + 4) 0 = V.tu.1 := by rw [cell_gadget]; simp
  have hU : (coreView ρ V).cell (ell p q + 4) 1 = V.tu.2 := by rw [cell_gadget]; simp
  have hmu : (coreView ρ V).cell 2 0 = V.tsc 0 := cell_mask ρ V 0
  have hfm : R00.fmsg (coreView ρ V) = frontMsgs V := (fmsg_coreView ρ V).symm
  simp only [pubOf, R00.pub, R00.eps, R00.muT, hT, hU, hmu, hfm]
  rfl

/-! ### Fold messages, oracle rows, `z` -/

/-- the fold message cells `(c0, c2)` of fold `(s, j)` are `V.fold s j` -/
theorem foldMsg_coreView {s j : ℕ} (hs : s < sh.S) (h1 : 1 ≤ j) (h2 : j ≤ (sh.levelAt s).μ) :
    R00.foldMsg (coreView ρ V) s j = V.fold s j := by
  have hc := coreView_cell ρ V (r := foldIdx (ell p q) sh s j) (foldIdx_pos h1)
    (foldIdx_lt hs h1 h2).le
  simp [R00.foldMsg, hc, I02.roundKind_fold _ _ hs h1 h2, coreKind]

/-- same, from the index range alone (`μ_s > 0` forces `s < S`) -/
theorem foldMsg_coreView_of_le {s j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ (sh.levelAt s).μ) :
    R00.foldMsg (coreView ρ V) s j = V.fold s j :=
  foldMsg_coreView ρ V (lt_S_of_mu_pos (by omega)) h1 h2

/-- **the oracle-row identity**: the core view's cell of the round carrying `O_s`, at row `y`,
column `c < m_s`, IS the observed row `V.row s y c` (every row `y`; nothing is assumed about
which rows are queried: `V.row` is total) -/
theorem cell_oracle {s : ℕ} (hs : s < sh.S) (y : ℕ) {c : ℕ} (hc : c < (sh.levelAt s).m) :
    (coreView ρ V).cell (oracleRound p q sh s) (y * (sh.levelAt s).m + c) = V.row s y c := by
  have := ell_add_six_le_roundsOf (p := p) (q := q) (sh := sh)
  rcases s with _ | s
  · show (coreView ρ V).cell 1 (y * (sh.levelAt 0).m + c) = V.row 0 y c
    rw [coreView_cell ρ V (r := 1) (by omega) (by omega), roundKind_one]
    simp only [coreKind]
    rw [mul_add_div hc, mul_add_mod hc]
  · have hsw : s + 1 < sh.S := hs
    show (coreView ρ V).cell (switchIdx (ell p q) sh s) (y * (sh.levelAt (s + 1)).m + c) =
      V.row (s + 1) y c
    rw [coreView_cell ρ V (r := switchIdx (ell p q) sh s) (switchIdx_pos s) (switchIdx_lt hsw).le,
      I02.roundKind_switch _ _ hsw]
    simp only [coreKind]
    rw [mul_add_div hc, mul_add_mod hc]

variable (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)

/-- the oracle `O_s` that R00's stage recurrence folds, at stage `s < S`, is the observed rows:
`word y c = V.row s y c` for EVERY row `y` and column `c < m_s` -/
theorem word_stageIn_coreView {s : ℕ} (hs : s < sh.S) (y : ℕ) {c : ℕ} (hc : c < (sh.levelAt s).m) :
    (R00.stageIn (coreView ρ V) cs b x s).word y c = V.row s y c := by
  rcases s with _ | s
  · show (coreView ρ V).cell 1 (y * sh.level0.m + c) = V.row 0 y c
    rw [level0_eq_levelAt]
    exact cell_oracle ρ V hs y hc
  · exact cell_oracle ρ V hs y hc

/-- a fully folded read row of `O_s` (`Ψ`'s `z`) is R00's folded word `F_s` at that row, for any
stage input whose oracle agrees with the observed row -/
theorem zAt_coreView {s : ℕ} {stR : R00.StageIn F sh.K2} (l : LevelShape) (y : Fin l.n)
    (hw : ∀ c < (sh.levelAt s).m, V.row s y.val c = stR.word y.val c) :
    zAt ρ V s y.val = R00.FEnd (coreView ρ V) stR l s y := by
  simp only [zAt, R00.FEnd, R00.wordAt, theta_coreView ρ V]
  exact R00.foldsN_congr_cols _ _ (fun c hc => hw c hc) _ le_rfl 0 (by simp)

/-- at R00's own stage input (`s < S`) no oracle premise is needed -/
theorem zAt_stageIn_coreView {s : ℕ} (hs : s < sh.S) (l : LevelShape) (y : Fin l.n) :
    zAt ρ V s y.val = R00.FEnd (coreView ρ V) (R00.stageIn (coreView ρ V) cs b x s) l s y :=
  zAt_coreView ρ V l y fun c hc => (word_stageIn_coreView ρ V b cs x hs y.val hc).symm

/-! ### M02's stage recurrence is R00's on the core view (so O03 may delete M02's copy) -/

theorem kerAt_coreView {s : ℕ} {stM : StageIn F sh.K2} {stR : R00.StageIn F sh.K2}
    (hk : stM.ker = stR.ker) (j : ℕ) : kerAt ρ stM s j = R00.kerAt (coreView ρ V) stR s j := by
  unfold kerAt R00.kerAt
  rw [hk, theta_coreView ρ V]

theorem kEnd_coreView {s : ℕ} {stM : StageIn F sh.K2} {stR : R00.StageIn F sh.K2}
    (hk : stM.ker = stR.ker) : kEnd ρ stM s = R00.kEnd (coreView ρ V) stR (sh.levelAt s) s := by
  funext i
  simp only [kEnd, R00.kEnd, kerAt_coreView ρ V hk]

theorem σ2End_coreView {s : ℕ} {stM : StageIn F sh.K2} {stR : R00.StageIn F sh.K2}
    (hσ : stM.σ2 = stR.σ2) : σ2End ρ stM s = R00.σ2End (coreView ρ V) stR s := by
  simp only [σ2End, R00.σ2End, hσ, thetaVec_coreView ρ V]

theorem runAt_coreView {s : ℕ} {stM : StageIn F sh.K2} {stR : R00.StageIn F sh.K2}
    (hr : stM.run = stR.run) :
    ∀ j, j ≤ (sh.levelAt s).μ → runAt ρ V stM s j = R00.runAt (coreView ρ V) stR s j
  | 0, _ => hr
  | j + 1, hj => by
    simp only [runAt, R00.runAt]
    rw [runAt_coreView hr j (by omega), foldMsg_coreView_of_le ρ V (by omega) hj,
      theta_coreView ρ V]

theorem runEnd_coreView {s : ℕ} {stM : StageIn F sh.K2} {stR : R00.StageIn F sh.K2}
    (hr : stM.run = stR.run) : runEnd ρ V stM s = R00.runEnd (coreView ρ V) stR s :=
  runAt_coreView ρ V hr _ le_rfl

/-- **M02's stage inputs are R00's on the core view**, at every stage `s < S` (kernel, `σ2`,
running claim; the oracle is `word_stageIn_coreView`). No observed-cell premise. -/
theorem stageIn_coreView : ∀ s, s < sh.S →
    (stageIn ρ V b cs x s).ker = (R00.stageIn (coreView ρ V) cs b x s).ker ∧
      (stageIn ρ V b cs x s).σ2 = (R00.stageIn (coreView ρ V) cs b x s).σ2 ∧
      (stageIn ρ V b cs x s).run = (R00.stageIn (coreView ρ V) cs b x s).run
  | 0, _ => by
    have hp := pubOf_coreView ρ V x
    refine ⟨?_, ?_, ?_⟩ <;> simp only [stageIn, start0, R00.stageIn, R00.start0, hp]
  | s + 1, hs => by
    have hs' : s < sh.S := by omega
    obtain ⟨hk, hσ, hr⟩ := stageIn_coreView s hs'
    have hsw := swAt_coreView ρ V hs
    refine ⟨?_, ?_, ?_⟩
    · simp only [stageIn, switchStep, R00.stageIn, R00.switchStep]
      rw [kEnd_coreView ρ V hk, hsw]
    · exact σ2End_coreView ρ V hσ
    · simp only [stageIn, switchStep, R00.stageIn, R00.switchStep]
      rw [runEnd_coreView ρ V hr, hsw]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [zAt_stageIn_coreView ρ V b cs x hs' (sh.levelAt s) ((R00.swChal (coreView ρ V) s).1 u)]

end CoreView

end Zook.Char2.Capstone.M02
