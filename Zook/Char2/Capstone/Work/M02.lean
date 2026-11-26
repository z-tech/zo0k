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

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.M02

/-! ## 1. Adapters -/

section Adapters
variable {F : Type}

/-- total cell reader on a string of statically unknown length (`0` outside) -/
def cellD [Zero F] {L : ℕ} (s : Fin L → F) (i : ℕ) : F := if h : i < L then s ⟨i, h⟩ else 0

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

theorem fitV_self [Zero F] (t : ℕ) (v : Fin t → F) : fitV t v = v := by
  funext u; simp [fitV, u.isLt]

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

theorem firstOcc_le (Q : Fin t → α) (i : Fin t) : firstOcc Q i ≤ i :=
  Finset.min'_le _ _ (by simp)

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

theorem firstSlot_isSome_iff (Q : Fin t → α) (x : α) :
    (firstSlot Q x).isSome ↔ ∃ i, Q i = x := by
  unfold firstSlot
  split_ifs with h
  · simp only [Option.isSome_some, true_iff]
    obtain ⟨i, hi⟩ := h
    exact ⟨i, by simpa using hi⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨i, hi⟩
    exact h ⟨i, by simp [hi]⟩

/-- a slot returned by `firstSlot` is its own first occurrence -/
theorem firstOcc_of_firstSlot (Q : Fin t → α) {x : α} {i : Fin t} (h : firstSlot Q x = some i) :
    firstOcc Q i = i := by
  have hx : Q i = x := by
    unfold firstSlot at h
    split_ifs at h with hne
    cases h
    have := Finset.min'_mem _ hne
    simpa using this
  subst hx
  rw [firstSlot_at] at h
  exact Option.some.inj h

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

theorem honestOf_eq (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) (x : Fin p → F)
    (w : Fin q → F) (c : Coins F p q sh) (ρ : Chals F p q sh) :
    honestOf prover x w c ρ = (mkIOP prover verifier).honest x w c ρ := rfl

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

/-- `Ψ` reads canonical slots only -/
theorem readY_canon (ρ : Chals F p q sh) (y : SimCoins F (ell p q) sh) :
    readY ρ (canon ρ y) = readY ρ y := by
  simp only [readY, canon, VCore.mk.injEq, true_and, and_true]
  constructor
  · funext s x c
    split
    · rename_i hs
      cases h : firstSlot (qv ρ ⟨s, hs⟩) x with
      | none => rfl
      | some i => simp only [firstOcc_of_firstSlot _ h]
    · rfl
  · funext x
    cases h : firstSlot (s2v ρ) x with
    | none => rfl
    | some i => simp only [firstOcc_of_firstSlot _ h]

/-! ### The verifier's own recomputation from `(x, ρ, Y)` (SPEC §7.2; no witness, no coin) -/

/-- one top-bit fold of ℕ-indexed columns, `half` columns after the fold (`foldOnce` pattern) -/
def foldN {W : Type} [Add W] [SMul F W] (θ : F) (half : ℕ) (g : ℕ → W) : ℕ → W :=
  fun c => g c + θ • (g c + g (c + half))

/-- `j` folds of a stage with `μ` column bits; `θ i` is `θ_i` (`1 ≤ i ≤ j`) -/
def foldsN {W : Type} [Add W] [SMul F W] (μ : ℕ) (θ : ℕ → F) : ℕ → (ℕ → W) → ℕ → W
  | 0, g => g
  | j + 1, g => foldN (θ (j + 1)) (2 ^ (μ - (j + 1))) (foldsN μ θ j g)

/-- a typed `m × K` matrix as ℕ-indexed data (zero outside) -/
def natOf2 {m K : ℕ} (k : Fin m → Fin K → F) : ℕ → ℕ → F :=
  fun c i => if h : c < m ∧ i < K then k ⟨c, h.1⟩ ⟨i, h.2⟩ else 0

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

theorem psi_canon (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (ρ : Chals F p q sh) (y : SimCoins F (ell p q) sh) :
    psi b cs x ρ (canon ρ y) = psi b cs x ρ y := by
  simp only [psi, readY_canon]

/-- **M02.2 (frozen `G06R2.M02.canonSpec`)** for `obs = obsOf prover`, `Ψ = psi b cs`,
`canon`, for EVERY read list and EVERY prover slot. -/
theorem canonSpec_holds (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (prover : ProverFn F p q sh) (readList : ReadList F p q sh) :
    G06R2.M02.canonSpec readList (obsOf prover) (psi b cs) canon :=
  ⟨canon_idem, fun _ _ _ ρ => canon_coreOf ρ _, fun x ρ y _ _ _ => by rw [psi_canon]⟩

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

theorem core_tsc (i : Fin (3 * ell p q + 1)) :
    tscOf (psiOf ρ (readY ρ y) b cs x) i.val = y.1 i := by
  have hk := roundsOf_eq p q sh
  unfold tscOf
  split
  · rename_i h0
    rw [cellAt_psiOf b cs x ρ _ (by omega) (by omega)
      (by rw [I03.len_maskSum]; omega), I02.roundKind_two]
    simp only [psiKind, readY]
    rw [show (0 : ℕ) = i.val from h0.symm, cellD_fin]
  · rename_i h0
    have hj1 : 1 ≤ (i.val - 1) / 3 + 1 := by omega
    have hj2 : (i.val - 1) / 3 + 1 ≤ ell p q := by have := i.isLt; omega
    rw [show (i.val - 1) / 3 + 3 = 2 + ((i.val - 1) / 3 + 1) by omega]
    rw [cellAt_psiOf b cs x ρ _ (by omega) (by omega)
      (by rw [I03.len_front _ _ _ hj1 hj2]; omega), I02.roundKind_front _ _ hj1 hj2]
    simp only [psiKind, readY]
    rw [show 1 + 3 * ((i.val - 1) / 3 + 1 - 1) + (i.val - 1) % 3 = i.val by omega, cellD_fin]

theorem core_tu :
    (cellAt (psiOf ρ (readY ρ y) b cs x) (ell p q + 4) 0,
      cellAt (psiOf ρ (readY ρ y) b cs x) (ell p q + 4) 1) = y.2.1 := by
  have hk := roundsOf_eq p q sh
  have hl := I03.len_gadget p q sh
  rw [cellAt_psiOf b cs x ρ _ (by omega) (by omega) (by omega),
    cellAt_psiOf b cs x ρ _ (by omega) (by omega) (by omega), I02.roundKind_gadget]
  simp [psiKind, readY]

theorem readY_row (s : Fin sh.levels.length) (i : Fin (sh.levels.get s).t)
    (c : Fin (sh.levels.get s).m) :
    (readY ρ y).row s.val (qv ρ s i) c.val = y.2.2.1 s (firstOcc (qv ρ s) i) c := by
  obtain ⟨s, hs⟩ := s
  have hs' : s < sh.S := hs
  simp only [readY, hs', ↓reduceDIte]
  rw [firstSlot_at]
  exact cellD_fin _ _

theorem core_row (s : Fin sh.levels.length) (i : Fin (sh.levels.get s).t)
    (c : Fin (sh.levels.get s).m) :
    cellAt (psiOf ρ (readY ρ y) b cs x) (oracleRound p q sh s.val)
      (qv ρ s i * (sh.levels.get s).m + c.val) = y.2.2.1 s (firstOcc (qv ρ s) i) c := by
  have hk := roundsOf_eq p q sh
  have hl : sh.levelAt s.val = sh.levels.get s := levelAt_get sh s
  have hq : qv ρ s i < (sh.levels.get s).n := (qOf ρ s i).isLt
  have hpos := mul_add_lt hq c.isLt
  unfold oracleRound
  split
  · rename_i h0
    have hl0 : sh.levelAt 0 = sh.levels.get s := by rw [← h0]; exact hl
    rw [cellAt_psiOf b cs x ρ _ (by omega) (by omega)
      (by rw [len_one, level0_eq_levelAt, hl0]; exact hpos), roundKind_one]
    simp only [psiKind]
    rw [hl0, mul_add_div c.isLt, mul_add_mod c.isLt, ← readY_row, h0]
  · rename_i h0
    have hs1 : s.val - 1 + 1 < sh.S := by have := s.isLt; simp only [Shape.S]; omega
    have hss : s.val - 1 + 1 = s.val := by omega
    have hsw := switchIdx_lt (p := p) (q := q) hs1
    rw [cellAt_psiOf b cs x ρ _ (by unfold switchIdx; omega) (by omega)
      (by rw [I03.len_switch _ _ _ hs1, hss, hl]; exact hpos), I02.roundKind_switch _ _ hs1]
    simp only [psiKind]
    rw [hss, hl, mul_add_div c.isLt, mul_add_mod c.isLt, ← readY_row]

theorem core_fold (s : Fin sh.levels.length) (j : Fin (sh.levels.get s).μ) :
    (cellAt (psiOf ρ (readY ρ y) b cs x) (foldIdx (ell p q) sh s.val (j.val + 1)) 0,
      cellAt (psiOf ρ (readY ρ y) b cs x) (foldIdx (ell p q) sh s.val (j.val + 1)) 1) =
      y.2.2.2.1 s j := by
  have hl : sh.levelAt s.val = sh.levels.get s := levelAt_get sh s
  have hs : s.val < sh.S := s.isLt
  have hj2 : j.val + 1 ≤ (sh.levelAt s.val).μ := by rw [hl]; exact j.isLt
  have hlt := foldIdx_lt (p := p) (q := q) hs (by omega) hj2
  have hpos := foldIdx_pos (p := p) (q := q) (sh := sh) (s := s.val) (j := j.val + 1) (by omega)
  have hlen := I03.len_fold p q sh hs (by omega) hj2
  rw [cellAt_psiOf b cs x ρ _ hpos hlt.le (by omega), cellAt_psiOf b cs x ρ _ hpos hlt.le (by omega),
    I02.roundKind_fold _ _ hs (by omega) hj2]
  obtain ⟨s, hs0⟩ := s
  simp only [psiKind, readY, hs, ↓reduceDIte, Nat.add_sub_cancel, j.isLt]
  rfl

theorem core_w2 (i : Fin sh.aux.t2) :
    cellAt (psiOf ρ (readY ρ y) b cs x) (ell p q + 3) (s2v ρ i) =
      y.2.2.2.2.1 (firstOcc (s2v ρ) i) := by
  have hk := roundsOf_eq p q sh
  have hi : s2v ρ i < sh.n2 := (s2Of ρ i).isLt
  rw [cellAt_psiOf b cs x ρ _ (by omega) (by omega) (by rw [I03.len_commitW2]; exact hi),
    I02.roundKind_commitW2]
  simp only [psiKind, readY]
  rw [firstSlot_at]

theorem core_ua (i : Fin sh.NS) :
    cellAt (psiOf ρ (readY ρ y) b cs x) (termIdx (ell p q) sh) i.val = y.2.2.2.2.2.1 i := by
  have hk := roundsOf_eq p q sh
  rw [cellAt_psiOf b cs x ρ _ (by rw [termIdx_eq_rounds]; omega) (by rw [termIdx_eq_rounds])
    (by rw [I03.len_term]; omega), I02.roundKind_term]
  simp only [psiKind, readY, i.isLt, ↓reduceIte, cellD_fin]

theorem core_u2 (i : Fin sh.K2) :
    cellAt (psiOf ρ (readY ρ y) b cs x) (termIdx (ell p q) sh) (sh.NS + i.val) =
      y.2.2.2.2.2.2 i := by
  have hk := roundsOf_eq p q sh
  rw [cellAt_psiOf b cs x ρ _ (by rw [termIdx_eq_rounds]; omega) (by rw [termIdx_eq_rounds])
    (by rw [I03.len_term]; omega), I02.roundKind_term]
  simp only [psiKind, readY, show ¬ (sh.NS + i.val < sh.NS) by omega, ↓reduceIte,
    Nat.add_sub_cancel_left, cellD_fin]

/-- **Core identity**: the core projection of `Ψ_ρ(Y)` is the canonical `Y` (every core cell of
the virtual proof is the corresponding simulator coordinate, at its first slot). -/
theorem coreOf_psi : coreOf ρ (psi b cs x ρ y) = canon ρ y := by
  simp only [psi, coreOf, canon]
  refine Prod.ext (funext fun i => core_tsc b cs x ρ y i) (Prod.ext (core_tu b cs x ρ y)
    (Prod.ext (funext fun s => funext fun i => funext fun c => core_row b cs x ρ y s i c)
    (Prod.ext (funext fun s => funext fun j => core_fold b cs x ρ y s j)
    (Prod.ext (funext fun i => core_w2 b cs x ρ y i)
    (Prod.ext (funext fun i => core_ua b cs x ρ y i) (funext fun i => core_u2 b cs x ρ y i))))))

/-- **(★, core part)**: `Ψ` applied to the real history reproduces every core cell of the honest
transcript: `coreOf ρ (Ψ(obs)) = obs` (P04 adds the derived cells `G_a, G2, µ'`). -/
theorem coreOf_psi_obs (prover : ProverFn F p q sh) (w : Fin q → F) (c : Coins F p q sh) :
    coreOf ρ (psi b cs x ρ (obsOf prover x w c ρ)) = obsOf prover x w c ρ := by
  rw [coreOf_psi, obsOf, canon_coreOf]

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

theorem qSet_lt (ρ : Chals F p q sh) {s x : ℕ} (hx : x ∈ qSet ρ s) : x < (sh.levelAt s).n := by
  unfold qSet at hx
  split at hx
  · rename_i hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rw [levelAt_get sh ⟨s, hs⟩]; exact (qOf ρ _ i).isLt
  · simp at hx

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

/-- scalar (non-oracle) messages: fully revealed -/
def IsScalar : RoundKind → Bool
  | .maskSum => true
  | .front _ => true
  | .gadget => true
  | .fold _ _ => true
  | .terminal _ _ _ _ _ => true
  | _ => false

theorem readsOfKind_scalar (ρ : Chals F p q sh) (k : RoundKind) (hk : IsScalar k = true) :
    readsOfKind ρ k = Finset.range k.cells := by
  cases k <;> simp_all [IsScalar, readsOfKind, RoundKind.cells]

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

theorem mem_hidden (ρ : Chals F p q sh) (j : Fin (roundsOf p q sh))
    (pos : Fin (len p q sh (j.val + 1))) : pos.val ∈ hidden ρ (j.val + 1) ↔ pos ∉ readList ρ j := by
  simp [hidden, readList, pos.isLt]

/-- every cell of a genuine round is revealed XOR hidden -/
theorem revealed_hidden_partition (ρ : Chals F p q sh) (r : ℕ) :
    Disjoint (revealed ρ r) (hidden ρ r) ∧
      revealed ρ r ∩ Finset.range (len p q sh r) ∪ hidden ρ r = Finset.range (len p q sh r) := by
  refine ⟨Finset.disjoint_sdiff, ?_⟩
  ext i; simp only [hidden, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

/-- **every revealed position is a genuine cell** of its round (I03 lengths) -/
theorem revealed_sub (ρ : Chals F p q sh) (hne : sh.levels ≠ []) (r : ℕ) :
    revealed ρ r ⊆ Finset.range (len p q sh r) := by
  unfold revealed
  rcases Nat.eq_zero_or_pos r with h0 | hr0
  · subst h0; simp [I02.roundKind_zero, readsOfKind]
  by_cases hrk : r ≤ roundsOf p q sh
  swap
  · rw [I02.roundKind_gt_length _ _ (by simpa [roundsOf] using hrk)]; simp [readsOfKind]
  intro i hi
  rw [Finset.mem_range]
  rcases I02.partition_all (ell p q) sh hne r hr0 hrk with h4 | ⟨s, j, hs, h1, h2, rfl⟩ |
    ⟨s, hs, rfl⟩ | rfl | rfl
  · -- front phase `r ≤ ℓ + 4`
    rcases (by omega : r = 1 ∨ r = 2 ∨ (3 ≤ r ∧ r ≤ ell p q + 2) ∨ r = ell p q + 3 ∨
      r = ell p q + 4) with rfl | rfl | ⟨h3, h3'⟩ | rfl | rfl
    · rw [roundKind_one] at hi; rw [len_one]
      simp only [readsOfKind] at hi
      obtain ⟨x, hx, c, hc, rfl⟩ := mem_rowsCells.1 hi
      rw [level0_eq_levelAt]
      exact mul_add_lt (qSet_lt ρ hx) hc
    · rw [I02.roundKind_two] at hi; rw [I03.len_maskSum]; simpa [readsOfKind] using hi
    · obtain ⟨j, rfl⟩ : ∃ j, r = 2 + j := ⟨r - 2, by omega⟩
      rw [I02.roundKind_front _ _ (by omega) (by omega)] at hi
      rw [I03.len_front _ _ _ (by omega) (by omega)]; simpa [readsOfKind] using hi
    · rw [I02.roundKind_commitW2] at hi; rw [I03.len_commitW2]
      exact s2Set_lt ρ hi
    · rw [I02.roundKind_gadget] at hi; rw [I03.len_gadget]; simpa [readsOfKind] using hi
  · rw [I02.roundKind_fold _ _ hs h1 h2] at hi; rw [I03.len_fold _ _ _ hs h1 h2]
    simpa [readsOfKind] using hi
  · rw [I02.roundKind_switch _ _ hs] at hi; rw [I03.len_switch _ _ _ hs]
    simp only [readsOfKind] at hi
    obtain ⟨x, hx, c, hc, rfl⟩ := mem_rowsCells.1 hi
    exact mul_add_lt (qSet_lt ρ hx) hc
  · rw [I02.roundKind_blind] at hi; rw [I03.len_blind]
    simp only [readsOfKind, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hi
    rcases hi with (hq | ⟨x, hx, rfl⟩) | rfl
    · have hpos : 0 < sh.S := by
        unfold Shape.S; exact List.length_pos_iff.2 hne
      have hS : sh.S - 1 < sh.S := by omega
      have hS' : (⟨sh.S - 1, hS⟩ : Fin sh.levels.length).val + 1 = sh.levels.length := by
        show sh.S - 1 + 1 = sh.S; omega
      have := qSet_lt ρ hq
      rw [levelAt_get sh ⟨sh.S - 1, hS⟩, ← last_get sh ⟨sh.S - 1, hS⟩ hS'] at this
      simp only [Shape.n2]; omega
    · have := s2Set_lt ρ hx; simp only [Shape.n2]; omega
    · simp only [Shape.n2]; omega
  · rw [I02.roundKind_term] at hi; rw [I03.len_term]; simpa [readsOfKind] using hi

/-- the read list has exactly the revealed cells (no position is dropped) -/
theorem card_readList (ρ : Chals F p q sh) (hne : sh.levels ≠ []) (j : Fin (roundsOf p q sh)) :
    (readList ρ j).card = (revealed ρ (j.val + 1)).card := by
  have hsub := revealed_sub ρ hne (j.val + 1)
  have himg : (readList ρ j).image Fin.val = revealed ρ (j.val + 1) := by
    ext i
    simp only [Finset.mem_image, readList, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨pos, h, rfl⟩; exact h
    · intro h
      exact ⟨⟨i, Finset.mem_range.1 (hsub h)⟩, h, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ Fin.val_injective]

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

/-- **history length = Σ I03 cell counts of the scalar rounds + distinct read cells of the
oracle rounds + `k` challenges** -/
theorem history_length_cells (ρ : Chals F p q sh) (pf : Proofs F p q sh) (hne : sh.levels ≠ []) :
    (history ρ pf).length =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (roundsOf p q sh) =>
          IsScalar (roundKind (ell p q) sh (j.val + 1)) = true), len p q sh (j.val + 1)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (roundsOf p q sh) =>
          ¬ IsScalar (roundKind (ell p q) sh (j.val + 1)) = true), (revealed ρ (j.val + 1)).card) +
      roundsOf p q sh := by
  rw [history_length]
  simp only [card_readList ρ hne]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (roundsOf p q sh) => IsScalar (roundKind (ell p q) sh (j.val + 1)) = true)]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_filter] at hj
  rw [revealed, readsOfKind_scalar ρ _ hj.2, Finset.card_range]
  rfl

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

/-- the decision bit is the same projection's bit -/
theorem decision_eq_project (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh)
    (hreads : ∀ x ρ, ReadsWithin (readList ρ) (verifier x ρ)) (x : Fin p → F)
    (pf : Proofs F p q sh) (ρ : Chals F p q sh) :
    (mkIOP prover verifier).decision x pf ρ =
      ((verifier x ρ).run (fillOf (answersOfHistory (history ρ pf)))).1 := by
  have := run_history verifier hreads x ρ pf
  simp only [IOP.decision]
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

/-- a cell inside the read list is a history cell: agreement on the history gives agreement -/
theorem cellAt_congr (ρ : Chals F p q sh) {pf pf' : Proofs F p q sh}
    (h : AgreeOn (readList ρ) pf pf') {r i : ℕ} (hr0 : 0 < r) (hr : r ≤ roundsOf p q sh)
    (hmem : i ∈ revealed ρ r) : cellAt pf r i = cellAt pf' r i := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [cellAt_succ _ (by omega), cellAt_succ _ (by omega)]
  unfold cellD
  split
  · rename_i hi
    exact h ⟨r, by omega⟩ ⟨i, hi⟩ ((mem_readList ρ _ _).2 hmem)
  · rfl

/-- **`Y` is part of the observable history**: the core projection depends on the proof strings
only through the read cells. -/
theorem coreOf_congr (ρ : Chals F p q sh) {pf pf' : Proofs F p q sh}
    (h : AgreeOn (readList ρ) pf pf') : coreOf ρ pf = coreOf ρ pf' := by
  have hk := roundsOf_eq p q sh
  simp only [coreOf]
  refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ (Prod.ext (funext fun s => funext fun i =>
    funext fun c => ?_) (Prod.ext (funext fun s => funext fun j => ?_) (Prod.ext (funext fun i => ?_)
    (Prod.ext (funext fun i => ?_) (funext fun i => ?_))))))
  · -- `T_sc`
    dsimp only
    unfold tscOf
    split
    · exact cellAt_congr ρ h (by omega) (by omega) (by simp [revealed, I02.roundKind_two, readsOfKind])
    · have hj2 : (i.val - 1) / 3 + 1 ≤ ell p q := by have := i.isLt; omega
      rw [show (i.val - 1) / 3 + 3 = 2 + ((i.val - 1) / 3 + 1) by omega]
      refine cellAt_congr ρ h (by omega) (by omega) ?_
      simp only [revealed, I02.roundKind_front _ _ (by omega : 1 ≤ (i.val - 1) / 3 + 1) hj2,
        readsOfKind, Finset.mem_range]
      omega
  · dsimp only
    have hr : revealed ρ (ell p q + 4) = Finset.range 2 := by
      simp [revealed, I02.roundKind_gadget, readsOfKind]
    exact Prod.ext (cellAt_congr ρ h (by omega) (by omega) (by simp [hr]))
      (cellAt_congr ρ h (by omega) (by omega) (by simp [hr]))
  · -- rows of `O_s` at the slots of `Q_s`
    dsimp only
    have hl : sh.levelAt s.val = sh.levels.get s := levelAt_get sh s
    have hq : qv ρ s i ∈ qSet ρ s.val := by
      have hs : s.val < sh.S := s.isLt
      simp only [qSet, hs, ↓reduceDIte]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    unfold oracleRound
    split
    · rename_i h0
      refine cellAt_congr ρ h (by omega) (by omega) ?_
      simp only [revealed, roundKind_one, readsOfKind]
      rw [← h0, hl]
      exact mem_rowsCells.2 ⟨_, hq, c.val, c.isLt, rfl⟩
    · rename_i h0
      have hs1 : s.val - 1 + 1 < sh.S := by have := s.isLt; simp only [Shape.S]; omega
      have hss : s.val - 1 + 1 = s.val := by omega
      refine cellAt_congr ρ h (by unfold switchIdx; omega) (switchIdx_lt hs1).le ?_
      simp only [revealed, I02.roundKind_switch _ _ hs1, readsOfKind]
      rw [hss, hl]
      exact mem_rowsCells.2 ⟨_, hq, c.val, c.isLt, rfl⟩
  · -- fold messages
    dsimp only
    have hs : s.val < sh.S := s.isLt
    have hj2 : j.val + 1 ≤ (sh.levelAt s.val).μ := by rw [levelAt_get]; exact j.isLt
    have hlt := foldIdx_lt (p := p) (q := q) hs (by omega) hj2
    have hpos := foldIdx_pos (p := p) (q := q) (sh := sh) (s := s.val) (j := j.val + 1) (by omega)
    have hr : revealed ρ (foldIdx (ell p q) sh s.val (j.val + 1)) = Finset.range 2 := by
      simp [revealed, I02.roundKind_fold _ _ hs (by omega) hj2, readsOfKind]
    exact Prod.ext (cellAt_congr ρ h hpos hlt.le (by simp [hr]))
      (cellAt_congr ρ h hpos hlt.le (by simp [hr]))
  · dsimp only
    refine cellAt_congr ρ h (by omega) (by omega) ?_
    simp only [revealed, I02.roundKind_commitW2, readsOfKind, s2Set]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · dsimp only
    refine cellAt_congr ρ h (by rw [termIdx_eq_rounds]; omega) (by rw [termIdx_eq_rounds]) ?_
    simp only [revealed, I02.roundKind_term, readsOfKind, Finset.mem_range]
    omega
  · dsimp only
    refine cellAt_congr ρ h (by rw [termIdx_eq_rounds]; omega) (by rw [termIdx_eq_rounds]) ?_
    simp only [revealed, I02.roundKind_term, readsOfKind, Finset.mem_range]
    omega

/-- the real history determines the real core vector: `obs = coreOf ρ (fill(history))` -/
theorem obsOf_of_history (prover : ProverFn F p q sh) (x : Fin p → F) (w : Fin q → F)
    (c : Coins F p q sh) (ρ : Chals F p q sh) :
    obsOf prover x w c ρ =
      coreOf ρ (fillOf (answersOfHistory (history ρ (honestOf prover x w c ρ)))) :=
  coreOf_congr ρ (agreeOn_fill ρ _)

end Project

/-! ## 8. Leakage ledger -/

section Ledger
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ}

/-- **pad budget of a round kind**: the maximal number of distinct revealed cells permitted by the
frozen per-level budgets (SPEC §9): `m_s·κ_s` cells (≤ `κ_s` rows) of `O_s` (`O_0 = W1`), `κ2`
cells of `W2`, `κ_{S−1} + κ2 + 1` cells of `G_a ‖ G2 ‖ µ'` (`G_a` at `set Q_{S−1}`, `G2` at
`set S2`); scalar messages (`µ̃`, front, `(T,U)`, folds, `u_a ‖ u2`) are revealed in full. -/
def budgetOfKind (sh : Shape) : RoundKind → ℕ
  | .commitW1 _ _ => sh.level0.m * sh.level0.κ
  | .switch s _ _ _ => (sh.levelAt (s + 1)).m * (sh.levelAt (s + 1)).κ
  | .commitW2 _ => sh.aux.κ2
  | .blinders _ => sh.last.κ + sh.aux.κ2 + 1
  | k => queriesOf sh k

/-- one row of the leakage ledger (data only): round, kind, I03 cell count, static maximum of
distinct revealed cells (`queriesOf`), pad budget -/
structure LedgerRow where
  round : ℕ
  kind : RoundKind
  cells : ℕ
  reveals : ℕ
  budget : ℕ
  deriving DecidableEq, Repr

/-- **the leakage ledger** of a shape, one row per Review round `1..k` (schedule order) -/
def ledger (p q : ℕ) (sh : Shape) : List LedgerRow :=
  (List.range (roundsOf p q sh)).map fun i =>
    ⟨i + 1, roundKind (ell p q) sh (i + 1), len p q sh (i + 1),
      queriesOf sh (roundKind (ell p q) sh (i + 1)), budgetOfKind sh (roundKind (ell p q) sh (i + 1))⟩

theorem ledger_length (p q : ℕ) (sh : Shape) : (ledger p q sh).length = roundsOf p q sh := by
  simp [ledger]

variable [CharP F 2]

/-- the declared reveals respect the pad budgets under the frozen admissibility (`t_s ≤ κ_s`,
`t2 ≤ κ2`; producer F04) -/
theorem queriesOf_le_budget (P : Params F p q) (k : RoundKind) :
    queriesOf P.shape k ≤ budgetOfKind P.shape k := by
  cases k with
  | commitW1 c ℓ =>
      exact Nat.mul_le_mul_left _
        (Zook.Char2.Capstone.F04.levelAdm_t_le_κ (Zook.Char2.Capstone.F04.levelAdm_level0 P))
  | switch s c t n =>
      simp only [queriesOf, budgetOfKind]
      by_cases hs : s + 1 < P.shape.S
      · exact Nat.mul_le_mul_left _
          (Zook.Char2.Capstone.F04.levelAdm_t_le_κ (Zook.Char2.Capstone.F04.levelAdm_levelAt P hs))
      · have hd : P.shape.levelAt (s + 1) = default := by
          unfold Shape.levelAt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [Shape.S] at hs; omega)]
          rfl
        rw [hd]; exact Nat.zero_le _
  | commitW2 c => exact Zook.Char2.Capstone.F04.aux_t2_le_κ2 P
  | blinders c =>
      simp only [queriesOf, budgetOfKind]
      have := Zook.Char2.Capstone.F04.levelAdm_t_le_κ (Zook.Char2.Capstone.F04.levelAdm_last P)
      have := Zook.Char2.Capstone.F04.aux_t2_le_κ2 P
      omega
  | maskSum => exact le_rfl
  | front j => exact le_rfl
  | gadget => exact le_rfl
  | fold s j => exact le_rfl
  | terminal c t n t2 n2 => exact le_rfl
  | barrier => exact le_rfl

/-- **every round's revealed cells are within its pad budget** -/
theorem card_revealed_le_budget (P : Params F p q) (ρ : Chals F p q P.shape) (r : ℕ) :
    (revealed ρ r).card ≤ budgetOfKind P.shape (roundKind (ell p q) P.shape r) :=
  (card_revealed_le_queries ρ r).trans (queriesOf_le_budget P _)

/-- distinct revealed rows of `O_s` (for `s = S−1` also of `G_a`): `|set Q_s| ≤ t_s ≤ κ_s` -/
theorem card_qSet_le_kappa (P : Params F p q) (ρ : Chals F p q P.shape) {s : ℕ}
    (hs : s < P.shape.S) : (qSet ρ s).card ≤ (P.shape.levelAt s).κ :=
  (card_qSet_le ρ s).trans
    (Zook.Char2.Capstone.F04.levelAdm_t_le_κ (Zook.Char2.Capstone.F04.levelAdm_levelAt P hs))

/-- distinct revealed cells of `W2` and of `G2` (the same positions): `|set S2| ≤ t2 ≤ κ2` -/
theorem card_s2Set_le_kappa2 (P : Params F p q) (ρ : Chals F p q P.shape) :
    (s2Set ρ).card ≤ P.shape.aux.κ2 :=
  (card_s2Set_le ρ).trans (Zook.Char2.Capstone.F04.aux_t2_le_κ2 P)

end Ledger

/-! ### Leakage count: fresh simulator coordinates vs derived cells -/

/-- number of fresh uniform coordinates of the core vector (`SimCoins` blocks):
`T_sc` `3ℓ+1`, `(T,U)` 2, rows `Σ m_s t_s`, folds `2Σμ_s`, `W2` `t2`, `u_a` `N_S`, `u2` `K2` -/
def simDim (ℓ : ℕ) (sh : Shape) : ℕ :=
  (3 * ℓ + 1) + 2 + (sh.levels.map fun l => l.m * l.t).sum + 2 * sh.sumMu + sh.aux.t2 + sh.NS + sh.K2

/-- read slots that are derived (functions of `(x, ρ, Y)`): `G_a` (`t_{S−1}`), `G2` (`t2`), `µ'` -/
def derivedCells (sh : Shape) : ℕ := sh.last.t + sh.aux.t2 + 1

/-- **the slot-counted read bound splits as fresh coordinates + derived cells** -/
theorem readBound_eq (ℓ : ℕ) (sh : Shape) : readBound ℓ sh = simDim ℓ sh + derivedCells sh := by
  simp only [readBound, simDim, derivedCells]; ring

theorem card_simCoins {F : Type} [Field F] [Fintype F] [DecidableEq F] (ℓ : ℕ) (sh : Shape) :
    Fintype.card (SimCoins F ℓ sh) = Fintype.card F ^ simDim ℓ sh := by
  have hrows : ∑ s : Fin sh.levels.length, (sh.levels.get s).m * (sh.levels.get s).t =
      (sh.levels.map fun l => l.m * l.t).sum := by
    rw [← Fin.sum_univ_fun_getElem sh.levels (fun l => l.m * l.t)]; rfl
  have hmu : ∑ s : Fin sh.levels.length, 2 * (sh.levels.get s).μ = 2 * sh.sumMu := by
    rw [← Finset.mul_sum, Shape.sumMu, ← Fin.sum_univ_fun_getElem sh.levels LevelShape.μ]; rfl
  simp only [SimCoins, Fintype.card_prod, Fintype.card_fun, Fintype.card_pi, Fintype.card_fin]
  simp only [← pow_mul, ← pow_two, Finset.prod_pow_eq_pow_sum, ← pow_add]
  rw [show (fun s : Fin sh.levels.length => (sh.levels.get s).m * (sh.levels.get s).t) =
      (fun s => (sh.levels.get s).m * (sh.levels.get s).t) from rfl]
  congr 1
  simp only [Nat.mul_comm 2] at hmu ⊢
  simp only [simDim]
  rw [← hrows, hmu]
  ring

/-! ## 9. Well-formedness and "no security conclusion" -/

section Sanity
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- `µ'` of `Ψ` solves the verifier's terminal linear check `⟨u_a,k'⟩+⟨u2,σ2⟩ = µ'+γ·run` by
construction (pure algebra, every field) -/
theorem muPrime_check (ρ : Chals F p q sh) (V : VCore F) (b : CodeFam F)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) :
    (∑ i : Fin sh.NS, V.ua i.val * kerAt ρ (stageIn ρ V b cs x (sh.S - 1)) (sh.S - 1)
        (sh.levelAt (sh.S - 1)).μ 0 i.val) +
      (∑ i : Fin sh.K2, V.u2 i.val * σ2End ρ (stageIn ρ V b cs x (sh.S - 1)) (sh.S - 1) i) =
      muPrime ρ V b cs x + gammaOf ρ * runEnd ρ V (stageIn ρ V b cs x (sh.S - 1)) (sh.S - 1) := by
  unfold muPrime; ring

/-- **M02 contains no privacy conclusion**: for a (dishonest) prover slot that writes `w 0` into
every cell, the history `obsOf` separates witnesses. Privacy of `Y` is a property of the P00
prover, proved by M04/M05 — never assumed by these definitions. -/
theorem obsOf_separates (hq : 0 < q) (x : Fin p → F) (c : Coins F p q sh) (ρ : Chals F p q sh) :
    obsOf (fun _ w _ _ _ _ => w ⟨0, hq⟩) x (fun _ => 0) c ρ ≠
      obsOf (fun _ w _ _ _ _ => w ⟨0, hq⟩) x (fun _ => 1) c ρ := by
  intro h
  have hk := roundsOf_eq p q sh
  have hT := congrArg (fun y : SimCoins F (ell p q) sh => y.2.1.1) h
  have hl : 0 < len p q sh (ell p q + 3 + 1) := by rw [I03.len_gadget]; omega
  simp only [obsOf, coreOf] at hT
  rw [cellAt_succ _ (by omega), cellAt_succ _ (by omega)] at hT
  simp only [cellD, hl, ↓reduceDIte, honestOf] at hT
  exact zero_ne_one hT

end Sanity

/-! ### Hidden cells of `Ψ` are never simulated (they are `0`) -/

section Hidden
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
  (ρ : Chals F p q sh) (y : SimCoins F (ell p q) sh)

theorem mem_qSet_of_firstSlot {s z : ℕ} (hs : s < sh.S)
    (h : (firstSlot (qv ρ ⟨s, hs⟩) z).isSome) : z ∈ qSet ρ s := by
  obtain ⟨i, hi⟩ := (firstSlot_isSome_iff _ _).1 h
  simp only [qSet, hs, ↓reduceDIte]
  exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩

theorem mem_s2Set_of_firstSlot {z : ℕ} (h : (firstSlot (s2v ρ) z).isSome) : z ∈ s2Set ρ := by
  obtain ⟨i, hi⟩ := (firstSlot_isSome_iff _ _).1 h
  exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩

theorem readY_row_zero {s z c : ℕ} (h : z ∉ qSet ρ s) : (readY ρ y).row s z c = 0 := by
  simp only [readY]
  split
  · rename_i hs
    cases hf : firstSlot (qv ρ ⟨s, hs⟩) z with
    | none => rfl
    | some i => exact absurd (mem_qSet_of_firstSlot ρ hs (by rw [hf]; rfl)) h
  · rfl

theorem readY_inQ_false {s z : ℕ} (h : z ∉ qSet ρ s) : (readY ρ y).inQ s z = false := by
  simp only [readY]
  split
  · rename_i hs
    cases hf : firstSlot (qv ρ ⟨s, hs⟩) z with
    | none => rfl
    | some i => exact absurd (mem_qSet_of_firstSlot ρ hs (by rw [hf]; rfl)) h
  · rfl

theorem readY_w2_zero {z : ℕ} (h : z ∉ s2Set ρ) : (readY ρ y).w2 z = 0 := by
  simp only [readY]
  cases hf : firstSlot (s2v ρ) z with
  | none => rfl
  | some i => exact absurd (mem_s2Set_of_firstSlot ρ (by rw [hf]; rfl)) h

theorem readY_inS2_false {z : ℕ} (h : z ∉ s2Set ρ) : (readY ρ y).inS2 z = false := by
  simp only [readY]
  cases hf : firstSlot (s2v ρ) z with
  | none => rfl
  | some i => exact absurd (mem_s2Set_of_firstSlot ρ (by rw [hf]; rfl)) h

theorem rows_zero {s m pos : ℕ} (hm : 0 < m) (h : pos ∉ rowsCells m (qSet ρ s)) :
    (readY ρ y).row s (pos / m) (pos % m) = 0 := by
  apply readY_row_zero
  intro hq
  exact h (mem_rowsCells.2 ⟨_, hq, pos % m, Nat.mod_lt _ hm, Nat.div_add_mod' pos m⟩)

/-- **every hidden cell of `Ψ_ρ(Y)` is `0`**: `Ψ` simulates the read cells only (the unread
rows of every `O_s`, the unread cells of `W2`, `G_a`, `G2` carry no simulated value) -/
theorem psi_hidden (hne : sh.levels ≠ []) (j : Fin (roundsOf p q sh))
    (pos : Fin (len p q sh (j.val + 1))) (h : pos ∉ readList ρ j) : psi b cs x ρ y j pos = 0 := by
  rw [mem_readList] at h
  have hp := pos.isLt
  show psiKind ρ (readY ρ y) b cs x (roundKind (ell p q) sh (j.val + 1)) pos.val = 0
  unfold revealed at h
  revert hp h
  generalize pos.val = i
  intro h hp
  rcases I02.partition_all (ell p q) sh hne (j.val + 1) (by omega)
    (by have := j.isLt; simp only [roundsOf] at this; omega) with h4 | ⟨s, jj, hs, h1, h2, he⟩ |
    ⟨s, hs, he⟩ | he | he
  · rcases (by omega : j.val + 1 = 1 ∨ j.val + 1 = 2 ∨ (3 ≤ j.val + 1 ∧ j.val + 1 ≤ ell p q + 2) ∨
      j.val + 1 = ell p q + 3 ∨ j.val + 1 = ell p q + 4) with he | he | ⟨h3, h3'⟩ | he | he
    · rw [he, roundKind_one] at h ⊢
      exact rows_zero ρ y (Zook.Char2.Capstone.F04.m_pos _) h
    · rw [he, I02.roundKind_two] at h ⊢; rw [he, I03.len_maskSum] at hp
      simp [readsOfKind] at h; omega
    · obtain ⟨t, ht⟩ : ∃ t, j.val + 1 = 2 + t := ⟨j.val - 1, by omega⟩
      rw [ht, I02.roundKind_front _ _ (by omega) (by omega)] at h ⊢
      rw [ht, I03.len_front _ _ _ (by omega) (by omega)] at hp
      simp [readsOfKind] at h; omega
    · rw [he, I02.roundKind_commitW2] at h ⊢
      exact readY_w2_zero ρ y h
    · rw [he, I02.roundKind_gadget] at h ⊢; rw [he, I03.len_gadget] at hp
      simp [readsOfKind] at h; omega
  · rw [he, I02.roundKind_fold _ _ hs h1 h2] at h ⊢; rw [he, I03.len_fold _ _ _ hs h1 h2] at hp
    simp [readsOfKind] at h; omega
  · rw [he, I02.roundKind_switch _ _ hs] at h ⊢
    exact rows_zero ρ y (Zook.Char2.Capstone.F04.m_pos _) h
  · rw [he, I02.roundKind_blind] at h ⊢; rw [he, I03.len_blind] at hp
    simp only [readsOfKind, Finset.mem_union, Finset.mem_image, Finset.mem_singleton, not_or,
      not_exists, not_and] at h
    simp only [psiKind, blindCell]
    split
    · rw [readY_inQ_false ρ y h.1.1]; rfl
    · rename_i hn
      split
      · have hs2 : i - sh.last.n ∉ s2Set ρ := fun hm => h.1.2 _ hm (by omega)
        rw [readY_inS2_false ρ y hs2]; rfl
      · rename_i hn2
        simp only [Shape.n2] at hp
        exact absurd (by omega) h.2
  · rw [he, I02.roundKind_term] at h ⊢; rw [he, I03.len_term] at hp
    simp [readsOfKind] at h; omega

end Hidden

end Zook.Char2.Capstone.M02
