import Zook.Char2.Capstone.Work.R00
import Zook.Char2.Capstone.Work.M02
import Zook.Char2.Capstone.Work.V00
import Zook.Char2.Capstone.Work.I02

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
   `M02.readList ρ` (stage-by-stage agreement `stageIn_agree`, fold locality `foldsN_congr`, and
   the switch/terminal query tuples lie in `M02.qSet`).
5. **The frozen target** (§4): `reads_holds`, `hypRP_holds`, **`target`**
   `: G06R2.P01.Target (verifier b cs) M02.readList (decisionCore b cs)` for every field, shape,
   code family, constraint system (no hypothesis). Corollaries: `perRound_holds`
   (`G06R2.V01.perRound M02.readList`), `queryComplexity_verifier`, **`queriesFor_verifier`**
   (`G06R2.V01.Target` for every prover, `κ`), `chain_last_eq_decisionCore` (R00's last claim IS
   the decision core), `decisionCore_iff_termChecks` (the decision core is `TermChecks` on R00's
   γ-claim arguments).
6. **Non-vacuity** (§5): `decisionCore_nonconst` / `verifier_nonconst` — for EVERY statement,
   challenge sequence, code family and constraint system some proof sequence is accepted and
   some is rejected (`decisionCore_muOnly`: on "zero except `µ'`" the decision is the single
   equation `0 = µ' + γ·run₀`). The verifier is neither constant-true nor constant-false.

Reuse: integrated R00 (stage machine, `viewOf`, `stageIn`, γ-claim arguments), M02 (read list,
`qSet`/`s2Of`, `chalAt`/`qOfChal`), V00 (`readSet`, `run_snd_eq`, read-step lemmas,
`queryComplexity_of_readsWithin`), I02/I03 (round kinds and lengths). Mathlib only otherwise;
z-lean/ArkLib have nothing on the contract's `IOPContract.Query`.

No `sorry`, no `axiom`, no `native_decide`. No witness argument anywhere (by the slot type), no
witness search, no security conclusion. Efficiency (verifier work) is NOT claimed (B01).
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.P01

/-! ## 1. A generic non-adaptive read program -/

section ReadProgram
variable {F : Type} {len : ℕ → ℕ} {k : ℕ}

/-- a cell address `(j, pos)`: position `pos` of proof string `j` -/
abbrev Pos (len : ℕ → ℕ) (k : ℕ) : Type := Σ j : Fin k, Fin (len (j.val + 1))

/-- overwrite one cell (indices compared by value: no cast) -/
def setCell (A : Seq (ProofString (fun _ => F) len) k) (j : Fin k) (pos : Fin (len (j.val + 1)))
    (a : F) : Seq (ProofString (fun _ => F) len) k :=
  fun j' pos' => if j'.val = j.val ∧ pos'.val = pos.val then a else A j' pos'

/-- read the cells of `L` in order, recording each answer into `A`; then `done (cont A)` -/
def readAll (cont : Seq (ProofString (fun _ => F) len) k → Bool) :
    List (Pos len k) → Seq (ProofString (fun _ => F) len) k → Query (fun _ => F) len k
  | [], A => .done (cont A)
  | e :: L, A => .read e.1 e.2 (fun a => readAll cont L (setCell A e.1 e.2 a))

/-- the record of a run of `readAll` on `pf`: `A` overwritten by `pf` at the cells of `L` -/
def overlay (pf : Seq (ProofString (fun _ => F) len) k) (L : List (Pos len k))
    (A : Seq (ProofString (fun _ => F) len) k) : Seq (ProofString (fun _ => F) len) k :=
  L.foldl (fun acc e => setCell acc e.1 e.2 (pf e.1 e.2)) A

theorem run_readAll_fst (cont : Seq (ProofString (fun _ => F) len) k → Bool)
    (pf : Seq (ProofString (fun _ => F) len) k) (L : List (Pos len k))
    (A : Seq (ProofString (fun _ => F) len) k) :
    ((readAll cont L A).run pf).1 = cont (overlay pf L A) := by
  induction L generalizing A with
  | nil => rfl
  | cons e L ih => exact ih _

/-- `(j, pos)` is a cell of `L` (index comparison by value) -/
def InL (L : List (Pos len k)) (j : Fin k) (pos : Fin (len (j.val + 1))) : Prop :=
  ∃ e ∈ L, e.1.val = j.val ∧ e.2.val = pos.val

theorem seq_apply_congr (pf : Seq (ProofString (fun _ => F) len) k) {j j' : Fin k}
    {pos : Fin (len (j.val + 1))} {pos' : Fin (len (j'.val + 1))} (hj : j.val = j'.val)
    (hp : pos.val = pos'.val) : pf j pos = pf j' pos' := by
  obtain rfl : j = j' := Fin.ext hj
  obtain rfl : pos = pos' := Fin.ext hp
  rfl

theorem overlay_of_InL (pf : Seq (ProofString (fun _ => F) len) k) (L : List (Pos len k))
    (A : Seq (ProofString (fun _ => F) len) k) {j : Fin k} {pos : Fin (len (j.val + 1))}
    (h : InL L j pos) : overlay pf L A j pos = pf j pos := by
  induction L generalizing A with
  | nil => obtain ⟨e, he, -⟩ := h; simp at he
  | cons e L ih =>
    show overlay pf L (setCell A e.1 e.2 (pf e.1 e.2)) j pos = pf j pos
    by_cases hL : InL L j pos
    · exact ih _ hL
    · obtain ⟨e', he', h1, h2⟩ := h
      rcases List.mem_cons.1 he' with rfl | he''
      · have hnil : ∀ (L' : List (Pos len k)) (A' : Seq (ProofString (fun _ => F) len) k),
            ¬ InL L' j pos → overlay pf L' A' j pos = A' j pos := by
          intro L'
          induction L' with
          | nil => intro A' _; rfl
          | cons e'' L'' ih' =>
            intro A' hn
            show overlay pf L'' (setCell A' e''.1 e''.2 (pf e''.1 e''.2)) j pos = A' j pos
            rw [ih' _ (fun hh => hn (by
              obtain ⟨e3, he3, h3, h4⟩ := hh
              exact ⟨e3, List.mem_cons_of_mem _ he3, h3, h4⟩))]
            have hne : ¬ (j.val = e''.1.val ∧ pos.val = e''.2.val) := fun hh =>
              hn ⟨e'', List.mem_cons_self, hh.1.symm, hh.2.symm⟩
            exact ite_eq_right_of_eq_false _ _ (eq_false hne)
        rw [hnil L _ hL]
        simp only [setCell]
        split_ifs with hh
        · exact seq_apply_congr pf h1 h2
        · exact absurd ⟨h1.symm, h2.symm⟩ hh
      · exact absurd ⟨e', he'', h1, h2⟩ hL

theorem overlay_of_not_InL (pf : Seq (ProofString (fun _ => F) len) k) (L : List (Pos len k))
    (A : Seq (ProofString (fun _ => F) len) k) {j : Fin k} {pos : Fin (len (j.val + 1))}
    (h : ¬ InL L j pos) : overlay pf L A j pos = A j pos := by
  induction L generalizing A with
  | nil => rfl
  | cons e L ih =>
    show overlay pf L (setCell A e.1 e.2 (pf e.1 e.2)) j pos = A j pos
    rw [ih _ (fun hh => h (by
      obtain ⟨e3, he3, h3, h4⟩ := hh
      exact ⟨e3, List.mem_cons_of_mem _ he3, h3, h4⟩))]
    have hne : ¬ (j.val = e.1.val ∧ pos.val = e.2.val) := fun hh =>
      h ⟨e, List.mem_cons_self, hh.1.symm, hh.2.symm⟩
    exact ite_eq_right_of_eq_false _ _ (eq_false hne)

/-- every read of `readAll` is inside `R` when the cells of `L` are -/
theorem readsWithin_readAll (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (cont : Seq (ProofString (fun _ => F) len) k → Bool) (L : List (Pos len k))
    (hL : ∀ e ∈ L, e.2 ∈ R e.1) (A : Seq (ProofString (fun _ => F) len) k) :
    ReadsWithin R (readAll cont L A) := by
  induction L generalizing A with
  | nil => trivial
  | cons e L ih =>
    exact ⟨hL e List.mem_cons_self,
      fun a => ih (fun e' he' => hL e' (List.mem_cons_of_mem _ he')) _⟩

/-- the distinct cells read by `readAll` on ANY proof sequence are exactly the cells of `L` -/
theorem mem_readSet_readAll (cont : Seq (ProofString (fun _ => F) len) k → Bool)
    (pf : Seq (ProofString (fun _ => F) len) k) (L : List (Pos len k))
    (A : Seq (ProofString (fun _ => F) len) k) (j : Fin k) (pos : Fin (len (j.val + 1))) :
    pos ∈ V00.readSet pf (readAll cont L A) j ↔ InL L j pos := by
  induction L generalizing A with
  | nil => simp [readAll, InL]
  | cons e L ih =>
    obtain ⟨j0, p0⟩ := e
    show pos ∈ V00.readSet pf (Query.read j0 p0 (fun a => readAll cont L (setCell A j0 p0 a))) j ↔ _
    by_cases hj : j = j0
    · subst hj
      rw [V00.readSet_read_self, Finset.mem_insert, ih]
      constructor
      · rintro (rfl | ⟨e, he, h1, h2⟩)
        · exact ⟨⟨j, pos⟩, List.mem_cons_self, rfl, rfl⟩
        · exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
      · rintro ⟨e, he, h1, h2⟩
        rcases List.mem_cons.1 he with rfl | he'
        · exact Or.inl (Fin.ext h2.symm)
        · exact Or.inr ⟨e, he', h1, h2⟩
    · rw [V00.readSet_read_of_ne pf p0 _ hj, ih]
      constructor
      · rintro ⟨e, he, h1, h2⟩
        exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
      · rintro ⟨e, he, h1, h2⟩
        rcases List.mem_cons.1 he with rfl | he'
        · exact absurd (Fin.ext h1.symm) hj
        · exact ⟨e, he', h1, h2⟩

/-- the cells of a read list, round by round, each round in increasing position -/
def posList (R : (j : Fin k) → Finset (Fin (len (j.val + 1)))) : List (Pos len k) :=
  (List.finRange k).flatMap (fun j => ((R j).sort (· ≤ ·)).map (fun pos => (⟨j, pos⟩ : Pos len k)))

theorem mem_posList (R : (j : Fin k) → Finset (Fin (len (j.val + 1)))) (e : Pos len k) :
    e ∈ posList R ↔ e.2 ∈ R e.1 := by
  simp only [posList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    Finset.mem_sort]
  constructor
  · rintro ⟨j, pos, hpos, rfl⟩
    exact hpos
  · intro h
    exact ⟨e.1, e.2, h, rfl⟩

theorem InL_posList (R : (j : Fin k) → Finset (Fin (len (j.val + 1)))) (j : Fin k)
    (pos : Fin (len (j.val + 1))) : InL (posList R) j pos ↔ pos ∈ R j := by
  constructor
  · rintro ⟨⟨j', pos'⟩, he, h1, h2⟩
    rw [mem_posList] at he
    obtain rfl : j' = j := Fin.ext h1
    obtain rfl : pos' = pos := Fin.ext h2
    exact he
  · intro h
    exact ⟨⟨j, pos⟩, (mem_posList R _).2 h, rfl, rfl⟩

theorem agreeOn_overlay (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (pf A : Seq (ProofString (fun _ => F) len) k) : AgreeOn R (overlay pf (posList R) A) pf :=
  fun _ _ h => overlay_of_InL pf _ A ((InL_posList R _ _).2 h)

variable [Zero F]

/-- **The non-adaptive read program**: read every cell of `R` once (positions are fixed by `R`
alone, never by an answer), then output `dec` of the answers (unread cells `0`). Total: every
proof sequence reaches a leaf after the same reads. -/
def readThenDecide (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (dec : Seq (ProofString (fun _ => F) len) k → Bool) : Query (fun _ => F) len k :=
  readAll dec (posList R) (fun _ _ => 0)

theorem readsWithin_readThenDecide (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (dec : Seq (ProofString (fun _ => F) len) k → Bool) : ReadsWithin R (readThenDecide R dec) :=
  readsWithin_readAll R dec _ (fun e he => (mem_posList R e).1 he) _

/-- the distinct cells read on every path (any proof sequence, accept or reject) are exactly `R` -/
theorem readSet_readThenDecide (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (dec : Seq (ProofString (fun _ => F) len) k → Bool) (pf : Seq (ProofString (fun _ => F) len) k)
    (j : Fin k) : V00.readSet pf (readThenDecide R dec) j = R j := by
  ext pos
  rw [readThenDecide, mem_readSet_readAll, InL_posList]

/-- the answer table: the TRUE cells of `R`, `none` elsewhere (repeated slots are one cell) -/
theorem run_readThenDecide_snd (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (dec : Seq (ProofString (fun _ => F) len) k → Bool) (pf : Seq (ProofString (fun _ => F) len) k)
    (j : Fin k) (pos : Fin (len (j.val + 1))) :
    ((readThenDecide R dec).run pf).2 j pos = if pos ∈ R j then some (pf j pos) else none := by
  rw [V00.run_snd_eq, readSet_readThenDecide]

/-- the record of a run is `pf` on `R` and `0` off `R` -/
theorem overlay_posList (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (pf : Seq (ProofString (fun _ => F) len) k) :
    overlay pf (posList R) (fun _ _ => 0) = fun j pos => if pos ∈ R j then pf j pos else 0 := by
  funext j pos
  split_ifs with h
  · exact overlay_of_InL pf _ _ ((InL_posList R j pos).2 h)
  · exact overlay_of_not_InL pf _ _ (fun hh => h ((InL_posList R j pos).1 hh))

/-- **decision bit**: on an ARBITRARY proof sequence, a `dec` that only depends on the cells of
`R` is computed exactly -/
theorem run_readThenDecide_fst (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (dec : Seq (ProofString (fun _ => F) len) k → Bool)
    (hloc : ∀ pf pf', AgreeOn R pf pf' → dec pf = dec pf')
    (pf : Seq (ProofString (fun _ => F) len) k) : ((readThenDecide R dec).run pf).1 = dec pf := by
  rw [readThenDecide, run_readAll_fst]
  exact hloc _ _ (agreeOn_overlay R pf _)

end ReadProgram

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

/-- **SLOT `readList`** (P01): the SPEC §7.2 read list (M02) -/
abbrev readList : ReadList F p q sh := M02.readList

theorem verifier_eq (ρ : Chals F p q sh) :
    verifier b cs x ρ = readThenDecide (M02.readList ρ) (fun A => decisionCore b cs x A ρ) := rfl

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
  simp only [M02.revealed, roundKind_one, M02.readsOfKind]
  rw [R00.levelAt_zero]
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
  simp only [M02.revealed, I02.roundKind_commitW2, M02.readsOfKind]
  exact mem_s2Set ρ i

theorem rev_gadget (ρ : Chals F p q sh) {e : ℕ} (he : e < 2) : e ∈ M02.revealed ρ (ell p q + 4) := by
  simp [M02.revealed, I02.roundKind_gadget, M02.readsOfKind, he]

theorem rev_fold (ρ : Chals F p q sh) {s j e : ℕ} (hs : s < sh.S) (h1 : 1 ≤ j)
    (h2 : j ≤ (sh.levelAt s).μ) (he : e < 2) : e ∈ M02.revealed ρ (foldIdx (ell p q) sh s j) := by
  simp [M02.revealed, I02.roundKind_fold _ _ hs h1 h2, M02.readsOfKind, he]

theorem rev_switch (ρ : Chals F p q sh) {s y c : ℕ} (hs : s + 1 < sh.S)
    (hy : y ∈ M02.qSet ρ (s + 1)) (hc : c < (sh.levelAt (s + 1)).m) :
    y * (sh.levelAt (s + 1)).m + c ∈ M02.revealed ρ (switchIdx (ell p q) sh s) := by
  simp only [M02.revealed, I02.roundKind_switch _ _ hs, M02.readsOfKind]
  exact M02.mem_rowsCells.2 ⟨y, hy, c, hc, rfl⟩

theorem rev_blindQ (ρ : Chals F p q sh) {y : ℕ} (hy : y ∈ M02.qSet ρ (sh.S - 1)) :
    y ∈ M02.revealed ρ (blindIdx (ell p q) sh) := by
  simp only [M02.revealed, I02.roundKind_blind, M02.readsOfKind, Finset.mem_union]
  exact Or.inl (Or.inl hy)

theorem rev_blindS2 (ρ : Chals F p q sh) (i : Fin sh.aux.t2) :
    (sh.last.n : ℕ) + (M02.s2Of ρ i).val ∈ M02.revealed ρ (blindIdx (ell p q) sh) := by
  simp only [M02.revealed, I02.roundKind_blind, M02.readsOfKind, Finset.mem_union]
  exact Or.inl (Or.inr (Finset.mem_image_of_mem _ (mem_s2Set ρ i)))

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

theorem switchIdx_pos (s : ℕ) : 0 < switchIdx (ell p q) sh s := by
  unfold switchIdx stageBase; omega

/-- the switch tuple `Q_s` used by R00's switch step is read by the verifier (`⊆ set Q_s`) -/
theorem swQ_mem (pf : Proofs F p q sh) (ρ : Chals F p q sh) {s : ℕ} (hs : s + 1 < sh.S)
    (u : Fin (sh.levelAt s).t) :
    ((R00.swChal (R00.viewOf pf ρ) s).1 u).val ∈ M02.qSet ρ s := by
  have hr0 := switchIdx_pos (p := p) (q := q) (sh := sh) s
  have hrk : switchIdx (ell p q) sh s < roundsOf p q sh := M02.switchIdx_lt hs
  have hS : s < sh.S := by omega
  have hkind : roundKind (ell p q) sh (switchIdx (ell p q) sh s - 1 + 1) =
      .switch s ((sh.levelAt (s + 1)).n * (sh.levelAt (s + 1)).m) (sh.levelAt s).t (sh.levelAt s).n := by
    rw [Nat.sub_add_cancel hr0]; exact I02.roundKind_switch _ _ hs
  have hnt : ∀ cells t n t2 n2,
      roundKind (ell p q) sh (switchIdx (ell p q) sh s - 1 + 1) ≠ .terminal cells t n t2 n2 := by
    intro cells t n t2 n2 h; rw [hkind] at h; cases h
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

/-- the terminal tuple `Q_{S−1}` is M02's `Q_{S−1}` (as positions) -/
theorem termQ_val (ρ : Chals F p q sh) (hne : sh.levels ≠ []) (i : Fin sh.last.t) :
    ∃ i' : Fin (sh.levels.get ⟨sh.S - 1, by
        have := List.length_pos_iff.2 hne; unfold Shape.S; omega⟩).t,
      (termQ ρ i).val = M02.qv ρ ⟨sh.S - 1, by
        have := List.length_pos_iff.2 hne; unfold Shape.S; omega⟩ i' := by
  have hpos := List.length_pos_iff.2 hne
  have hS : sh.S - 1 < sh.S := by unfold Shape.S; omega
  have hlast := M02.last_get sh ⟨sh.S - 1, hS⟩ (by show sh.S - 1 + 1 = sh.levels.length; unfold Shape.S; omega)
  refine ⟨⟨i.val, by rw [← hlast]; exact i.isLt⟩, ?_⟩
  have hk : 0 < termIdx (ell p q) sh := by rw [M02.termIdx_eq_rounds]; exact roundsOf_pos p q sh
  have hq : M02.qRound p q sh (sh.S - 1) = termIdx (ell p q) sh := by
    simp only [M02.qRound]; rw [ite_eq_right (by omega)]
  have hr := roundsOf_pos p q sh
  simp only [M02.qv, M02.qOf, hq]
  simp only [termQ, M02.chalAt,
    dite_eq_left (show termIdx (ell p q) sh - 1 < roundsOf p q sh by rw [M02.termIdx_eq_rounds]; omega)]
  exact qOfChal_val_congr (F := F) _ _ (congrArg LevelShape.t hlast) (congrArg LevelShape.n hlast) i
    ⟨i.val, by rw [← hlast]; exact i.isLt⟩ rfl

theorem termQ_mem (ρ : Chals F p q sh) (i : Fin sh.last.t) :
    (termQ ρ i).val ∈ M02.qSet ρ (sh.S - 1) := by
  by_cases hne : sh.levels = []
  · exact absurd i.isLt (by have := last_t_of_nil (sh := sh) hne; omega)
  · have hS : sh.S - 1 < sh.S := by
      have := List.length_pos_iff.2 hne; unfold Shape.S; omega
    obtain ⟨i', hi'⟩ := termQ_val ρ hne i
    simp only [M02.qSet, dite_eq_left hS, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨i', hi'.symm⟩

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
  simp only [R00.viewOf]
  split_ifs with hr
  · simp only [R00.cellD]
    split_ifs with hl
    · refine h ⟨r - 1, by omega⟩ ⟨i, hl⟩ ((M02.mem_readList ρ _ _).2 ?_)
      show i ∈ M02.revealed ρ (r - 1 + 1)
      rwa [Nat.sub_add_cancel hr.1]
    · rfl
  · rfl

/-- proof sequences agreeing on the read list have agreeing views -/
theorem viewOf_agree {pf pf' : Proofs F p q sh} (h : AgreeOn (M02.readList ρ) pf pf') :
    Agree ρ (R00.viewOf pf ρ) (R00.viewOf pf' ρ) :=
  ⟨rfl, rfl, rfl, fun _ _ hi _ => viewOf_cell_congr h hi⟩

theorem theta_congr (h : Agree ρ V V') : R00.theta V = R00.theta V' := by
  funext s j; simp only [R00.theta, h.fch]

theorem pub_congr (h : Agree ρ V V') (x : Fin p → F) : R00.pub V x = R00.pub V' x := by
  have hmu : R00.muT V = R00.muT V' := h.cell (rev_mask ρ) (lt_blind_of_le (by omega))
  have hfm : R00.fmsg V = R00.fmsg V' := by
    funext i
    have hl : i.val + 3 < blindIdx (ell p q) sh := lt_blind_of_le (by have := i.isLt; omega)
    simp only [R00.fmsg]
    rw [h.cell (rev_front ρ i (by norm_num : 0 < 3)) hl, h.cell (rev_front ρ i (by norm_num : 1 < 3)) hl,
      h.cell (rev_front ρ i (by norm_num : 2 < 3)) hl]
  have hT := h.cell (rev_gadget ρ (by norm_num : 0 < 2)) (lt_blind_of_le le_rfl)
  have hU := h.cell (rev_gadget ρ (by norm_num : 1 < 2)) (lt_blind_of_le le_rfl)
  unfold R00.pub R00.eps R00.alpha
  rw [hmu, hfm, h.fch, h.tau, hT, hU]

/-- one top-bit fold sequence reads only the first `2^μ` columns -/
theorem foldsN_congr (μ : ℕ) (θ : ℕ → F) {g g' : ℕ → F} (hg : ∀ c < 2 ^ μ, g c = g' c) :
    ∀ j, j ≤ μ → ∀ c, c < 2 ^ (μ - j) → R00.foldsN μ θ j g c = R00.foldsN μ θ j g' c
  | 0, _, c, hc => hg c (by simpa using hc)
  | j + 1, hj, c, hc => by
    have h2 : 2 ^ (μ - j) = 2 * 2 ^ (μ - (j + 1)) := by
      rw [show μ - j = (μ - (j + 1)) + 1 by omega, pow_succ]; ring
    simp only [R00.foldsN, R00.foldN]
    rw [foldsN_congr μ θ hg j (by omega) c (by omega),
      foldsN_congr μ θ hg j (by omega) (c + 2 ^ (μ - (j + 1))) (by omega)]

theorem lt_S_of_mu_pos {s : ℕ} (h : 0 < (sh.levelAt s).μ) : s < sh.S := by
  by_contra hs
  have hd : sh.levelAt s = default := by
    unfold Shape.levelAt
    exact List.getD_eq_default _ _ (by unfold Shape.S at hs; omega)
  rw [hd] at h
  exact absurd h (by decide)

/-- stage-`s` inputs agree: kernel, `σ2`, claim, and the oracle on the read rows `set Q_s` -/
def StageAgree (ρ : Chals F p q sh) (s : ℕ) (st st' : R00.StageIn F sh.K2) : Prop :=
  st.ker = st'.ker ∧ st.σ2 = st'.σ2 ∧ st.run = st'.run ∧
    ∀ y ∈ M02.qSet ρ s, ∀ c < (sh.levelAt s).m, st.word y c = st'.word y c

theorem runAt_congr (h : Agree ρ V V') {s : ℕ} {st st' : R00.StageIn F sh.K2}
    (hrun : st.run = st'.run) : ∀ j, j ≤ (sh.levelAt s).μ → R00.runAt V st s j = R00.runAt V' st' s j
  | 0, _ => hrun
  | j + 1, hj => by
    have hs : s < sh.S := lt_S_of_mu_pos (by omega)
    have hm : R00.foldMsg V s (j + 1) = R00.foldMsg V' s (j + 1) := by
      simp only [R00.foldMsg]
      have hl := foldIdx_lt_blind (p := p) (q := q) hs (by omega : 1 ≤ j + 1) hj
      rw [h.cell (rev_fold ρ hs (by omega) hj (by norm_num : 0 < 2)) hl,
        h.cell (rev_fold ρ hs (by omega) hj (by norm_num : 1 < 2)) hl]
    simp only [R00.runAt]
    rw [runAt_congr h hrun j (by omega), hm, theta_congr h]

theorem kerAt_congr (h : Agree ρ V V') {s : ℕ} {st st' : R00.StageIn F sh.K2}
    (hk : st.ker = st'.ker) (j : ℕ) : R00.kerAt V st s j = R00.kerAt V' st' s j := by
  simp only [R00.kerAt, hk, theta_congr h]

theorem kEnd_congr (h : Agree ρ V V') {s : ℕ} {st st' : R00.StageIn F sh.K2}
    (hk : st.ker = st'.ker) (l : LevelShape) : R00.kEnd V st l s = R00.kEnd V' st' l s := by
  funext i; simp only [R00.kEnd, kerAt_congr h hk]

theorem σ2End_congr (h : Agree ρ V V') {s : ℕ} {st st' : R00.StageIn F sh.K2}
    (hσ : st.σ2 = st'.σ2) : R00.σ2End V st s = R00.σ2End V' st' s := by
  have ht : R00.thetaVec V s = R00.thetaVec V' s := by
    unfold R00.thetaVec; rw [theta_congr h]
  simp only [R00.σ2End, hσ, ht]

theorem runEnd_congr (h : Agree ρ V V') {s : ℕ} {st st' : R00.StageIn F sh.K2}
    (hrun : st.run = st'.run) : R00.runEnd V st s = R00.runEnd V' st' s :=
  runAt_congr h hrun _ le_rfl

theorem FEnd_congr (h : Agree ρ V V') {s : ℕ} {st st' : R00.StageIn F sh.K2}
    (hw : ∀ y ∈ M02.qSet ρ s, ∀ c < (sh.levelAt s).m, st.word y c = st'.word y c)
    (l : LevelShape) (y : Fin l.n) (hy : y.val ∈ M02.qSet ρ s) :
    R00.FEnd V st l s y = R00.FEnd V' st' l s y := by
  simp only [R00.FEnd, R00.wordAt]
  rw [theta_congr h]
  exact foldsN_congr _ _ (fun c hc => hw _ hy c hc) _ le_rfl 0 (by simp)

variable (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)

theorem start0_agree (h : Agree ρ V V') :
    StageAgree ρ 0 (R00.start0 V cs x) (R00.start0 V' cs x) := by
  have hp := pub_congr h x
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [R00.start0, hp]
  · simp only [R00.start0, hp]
  · simp only [R00.start0, hp]
  · intro y hy c hc
    rw [R00.levelAt_zero] at hc
    exact h.cell (rev_W1 ρ hy hc) (lt_blind_of_le (by omega))

theorem switchStep_agree (h : Agree ρ V V') {s : ℕ} (hs : s + 1 < sh.S)
    (hQ : ∀ u, ((R00.swChal V s).1 u).val ∈ M02.qSet ρ s) {st st' : R00.StageIn F sh.K2}
    (hst : StageAgree ρ s st st') :
    StageAgree ρ (s + 1) (R00.switchStep V st b s) (R00.switchStep V' st' b s) := by
  obtain ⟨hk, hσ, hr, hw⟩ := hst
  have hsw : R00.swChal V s = R00.swChal V' s := by simp only [R00.swChal, h.sw]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [R00.switchStep, kEnd_congr h hk, hsw]
  · simp only [R00.switchStep, σ2End_congr h hσ]
  · simp only [R00.switchStep]
    rw [← hsw, runEnd_congr h hr]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [FEnd_congr h hw _ _ (hQ u)]
  · intro y hy c hc
    simp only [R00.switchStep]
    exact h.cell (rev_switch ρ hs hy hc) (R00.switchIdx_lt_blindIdx _ _ _ hs)

theorem stageIn_agree (h : Agree ρ V V')
    (hQ : ∀ s, s + 1 < sh.S → ∀ u, ((R00.swChal V s).1 u).val ∈ M02.qSet ρ s) :
    ∀ s, (s = 0 ∨ s < sh.S) →
      StageAgree ρ s (R00.stageIn V cs b x s) (R00.stageIn V' cs b x s)
  | 0, _ => start0_agree cs x h
  | s + 1, hs => by
    have hs' : s + 1 < sh.S := by omega
    exact switchStep_agree b h hs' (hQ s hs') (stageIn_agree h hQ s (Or.inr (by omega)))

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
  · intro i; exact FEnd_congr h hw _ _ (termQ_mem ρ i)
  · intro i; exact hB _ (rev_blindS2 ρ i)
  · intro i; exact h.cell (rev_commitW2 ρ i) (lt_blind_of_le (by omega))
  · exact kEnd_congr h hk _
  · exact σ2End_congr h hσ
  · exact hB _ (rev_blindMu ρ)
  · rw [h.fch]
  · exact runEnd_congr h hr
  · funext i
    exact hT _ (rev_term ρ (by have := i.isLt; simp only [Shape.NS]; omega))
  · funext i
    exact hT _ (rev_term ρ (by have := i.isLt; omega))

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

/-- **The frozen target `G06R2.P01.Target`** for the delivered slots, every field, shape, code
family and constraint system. -/
theorem target : G06R2.P01.Target (verifier (sh := sh) b cs) M02.readList (decisionCore b cs) :=
  ⟨reads_holds b cs, hypRP_holds b cs⟩

/-- the distinct cells read on EVERY path (any `x`, any proof strings, accept or reject) are
exactly the SPEC §7.2 read list: non-adaptive, nothing else is read -/
theorem readSet_verifier (x : Fin p → F) (ρ : Chals F p q sh) (pf : Proofs F p q sh)
    (j : Fin (roundsOf p q sh)) : V00.readSet pf (verifier b cs x ρ) j = M02.readList ρ j :=
  readSet_readThenDecide _ _ pf j

/-- the answer table of the verifier is M02's read-list answers of the actual proof strings -/
theorem run_verifier_snd (x : Fin p → F) (ρ : Chals F p q sh) (pf : Proofs F p q sh) :
    ((verifier b cs x ρ).run pf).2 = M02.histAnswers ρ pf := by
  funext j pos
  rw [verifier_eq, run_readThenDecide_snd]
  rfl

/-- the decision core is `TermChecks` on the arguments of R00's γ claim (`R00.gammaClaim`) -/
theorem decisionCore_iff_termChecks (x : Fin p → F) (pf : Proofs F p q sh) (ρ : Chals F p q sh) :
    decisionCore b cs x pf ρ = true ↔
      let V := R00.viewOf pf ρ
      let st := R00.stageIn V cs b x (sh.S - 1)
      TermChecks b sh.last sh.aux.n2 sh.K2
        (fun y => V.cell (blindIdx (ell p q) sh) y.val) (R00.FEnd V st sh.last (sh.S - 1))
        (fun y => V.cell (blindIdx (ell p q) sh) (sh.last.n + y.val)) (R00.W2w V)
        (R00.kEnd V st sh.last (sh.S - 1)) (R00.σ2End V st (sh.S - 1))
        (V.cell (blindIdx (ell p q) sh) (sh.last.n + sh.aux.n2)) (V.fch (blindIdx (ell p q) sh))
        (R00.runEnd V st (sh.S - 1))
        (fun i => V.cell (termIdx (ell p q) sh) i.val)
        (fun i => V.cell (termIdx (ell p q) sh) (sh.NS + i.val)) (termQ ρ) (M02.s2Of ρ) :=
  decisionCore_iff b cs x pf ρ

/-- the `CGamma` half: R00's γ claim on the same view has the same first nine arguments -/
theorem gammaClaim_iff (V : R00.TView F p q sh) (x : Fin p → F) :
    R00.gammaClaim V b sh.last (R00.stageIn V cs b x (sh.S - 1)) ↔
      CGamma b sh.last sh.aux.n2 sh.K2 sh.aux.rad2
        (fun y => V.cell (blindIdx (ell p q) sh) y.val)
        (R00.FEnd V (R00.stageIn V cs b x (sh.S - 1)) sh.last (sh.S - 1))
        (fun y => V.cell (blindIdx (ell p q) sh) (sh.last.n + y.val)) (R00.W2w V)
        (R00.kEnd V (R00.stageIn V cs b x (sh.S - 1)) sh.last (sh.S - 1))
        (R00.σ2End V (R00.stageIn V cs b x (sh.S - 1)) (sh.S - 1))
        (V.cell (blindIdx (ell p q) sh) (sh.last.n + sh.aux.n2)) (V.fch (blindIdx (ell p q) sh))
        (R00.runEnd V (R00.stageIn V cs b x (sh.S - 1)) (sh.S - 1)) :=
  Iff.rfl

/-- R00's last claim, for the delivered verifier and ANY prover, is the decision core -/
theorem chain_last_eq_decisionCore [CharP F 2] (prover : ProverFn F p q sh) (x : Fin p → F)
    (pf : Proofs F p q sh) (ρ : Chals F p q sh) :
    R00.chain cs b (verifier b cs) (roundsOf p q sh) x pf ρ = decisionCore b cs x pf ρ := by
  rw [R00.chain_last cs b prover (verifier b cs) x pf ρ]
  exact hypRP_holds b cs x pf ρ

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
theorem queriesFor_verifier [CharP F 2] (P : Params F p q) (idx : SparseIndex F p q)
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
  | j + 1, c => by simp only [R00.foldsN, R00.foldN, foldsN_zero μ θ j, add_zero, smul_zero]

/-- every oracle word the stage machine sees in `muOnly v` is zero -/
theorem word_muOnly (v : F) (ρ : Chals F p q sh) {s : ℕ} (hs : s = 0 ∨ s < sh.S) (y c : ℕ) :
    (R00.stageIn (R00.viewOf (muOnly v) ρ) cs b x s).word y c = 0 := by
  rcases s with _ | s
  · simp only [R00.stageIn, R00.start0]
    exact cell_muOnly_ne v ρ (fun h => by
      have := lt_blind_of_le (p := p) (q := q) (sh := sh) (r := 1) (by omega); omega)
  · simp only [R00.stageIn, R00.switchStep]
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
    runEnd_congr (muOnly_agree v 0 ρ) hr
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
  have hg : (R00.viewOf (muOnly v) ρ).fch (blindIdx (ell p q) sh) = gamma0 ρ := rfl
  rw [hg]
  simp

/-- **non-vacuity**: for every statement and challenge sequence, some proof sequence is accepted
and some is rejected by the decision core -/
theorem decisionCore_nonconst (ρ : Chals F p q sh) :
    ∃ pf pf' : Proofs F p q sh, decisionCore b cs x pf ρ = true ∧ decisionCore b cs x pf' ρ = false := by
  refine ⟨muOnly (-(gamma0 ρ * run0 b cs x ρ)), muOnly (-(gamma0 ρ * run0 b cs x ρ) + 1), ?_, ?_⟩
  · rw [decisionCore_muOnly]; ring
  · rw [Bool.eq_false_iff]
    intro h
    rw [decisionCore_muOnly] at h
    have h1 : (1 : F) = 0 := by linear_combination -h
    exact one_ne_zero h1

/-- **non-vacuity of the Query verifier itself** (via `hypRP_holds`) -/
theorem verifier_nonconst (ρ : Chals F p q sh) :
    ∃ pf pf' : Proofs F p q sh, ((verifier b cs x ρ).run pf).1 = true ∧
      ((verifier b cs x ρ).run pf').1 = false := by
  obtain ⟨pf, pf', h, h'⟩ := decisionCore_nonconst b cs x ρ
  exact ⟨pf, pf', (hypRP_holds b cs x pf ρ).trans h, (hypRP_holds b cs x pf' ρ).trans h'⟩

end NonVacuity

end Zook.Char2.Capstone.P01
