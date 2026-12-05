import VectorCommitment.Contract.AuthenticatedBatches
import Zook.Char2.Capstone.Work.S01
import VectorCommitment.Instances.SeparatedForestContract

/-! Verify authenticated Zook openings for a fixed transcript. The verifier chooses the
batches from its challenges. Roots and inline messages belong to the transcript; each
opening supplies exactly one symbol per distinct queried row. -/
open IOPContract Zook.Char2.Bsm2 G06R2

namespace Zook.Char2.Capstone.CommittedVerifier

inductive Oracle (sh : Shape) where
  | level (s : Fin sh.S)
  | w2 | ga | g2
  deriving DecidableEq

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

def oracles (sh : Shape) : List (Oracle sh) :=
  (List.finRange sh.S).map .level ++ [.w2, .ga, .g2]

def requested (ρ : Chals F p q sh) : Oracle sh → Finset ℕ
  | .level s => M02.qSet ρ s
  | .ga => M02.qSet ρ (sh.S - 1)
  | .w2 | .g2 => M02.s2Set ρ

/-- A cell is either sent inline or belongs to a particular authenticated row and column. -/
private def address (sh : Shape) (k : RoundKind) (pos : ℕ) : Option (Oracle sh × ℕ × ℕ) :=
  let level (s : ℕ) :=
    if hs : s < sh.S then
      let m := (sh.levelAt s).m
      some (.level ⟨s, hs⟩, pos / m, pos % m)
    else none
  match k with
  | .commitW1 .. => level 0
  | .switch s .. => level (s + 1)
  | .commitW2 .. => some (.w2, pos, 0)
  | .blinders .. =>
    if pos < sh.last.n then some (.ga, pos, 0)
    else if pos < sh.last.n + sh.aux.n2 then some (.g2, pos - sh.last.n, 0)
    else none -- the scalar µ′
  | _ => none

variable {V : Oracle sh → Type} [∀ o, HidingVectorCommitment (V o)]
  (I : (o : Oracle sh) → VCContract.Instance (V o))
  (ρ : Chals F p q sh)
  (fits : ∀ o i, i ∈ requested ρ o → i < (I o).length)

def batch (o : Oracle sh) : VCContract.Batch (I o).length :=
  let rows := (requested ρ o).attachFin (fits o)
  ⟨rows.sort, rows.sortedLT_sort.pairwise⟩

/-- The wire response carries values and a multiproof, never a prover-selected index list. -/
structure Opening (o : Oracle sh) where
  values : Vector (VectorCommitment.Alphabet (V o)) (batch I ρ fits o).val.length
  proof : VectorCommitment.Proof (V o)

variable (column : (o : Oracle sh) → VectorCommitment.Alphabet (V o) → ℕ → F)

def cells (inline : Proofs F p q sh) (row : (o : Oracle sh) → ℕ → ℕ → F) : Proofs F p q sh :=
  fun j pos => match address sh (roundKind (ell p q) sh (j.val + 1)) pos with
    | none => inline j pos
    | some (o, i, c) => row o i c

def openedRow (op : ∀ o, Opening I ρ fits o) (o : Oracle sh) (i c : ℕ) : F :=
  let qs := (batch I ρ fits o).val
  if hi : i ∈ requested ρ o then
    let idx : Fin (I o).length := ⟨i, fits o i hi⟩
    have mem : idx ∈ qs := by simpa [qs, batch, Finset.mem_attachFin, idx] using hi
    column o ((op o).values.get ⟨qs.idxOf idx, List.idxOf_lt_length_of_mem mem⟩) c
  else 0

def verify (b : CodeFam F) (cs : Generic.ConstraintSystem F p q) (x : Fin p → F)
    (roots : ∀ o, VectorCommitment.Commitment (V o)) (inline : Proofs F p q sh)
    (op : ∀ o, Opening I ρ fits o) : Bool :=
  (oracles sh).all (fun o => VectorCommitment.check (I o).vk (roots o)
    (VCContract.indices (I o) (batch I ρ fits o)) (op o).values.toList (op o).proof) &&
  ((P01.verifier b cs x ρ).run (cells inline (openedRow I ρ fits column op))).1

def claim {o : Oracle sh} (op : Opening I ρ fits o) : VCContract.Claim (I o) :=
  ⟨batch I ρ fits o, op.values, op.proof⟩

/-- Every accepting run checks the opening for each oracle, including terminal blinders. -/
theorem checked_of_verify (b : CodeFam F) (cs : Generic.ConstraintSystem F p q) (x : Fin p → F)
    (roots : ∀ o, VectorCommitment.Commitment (V o)) (inline : Proofs F p q sh)
    (op : ∀ o, Opening I ρ fits o) (accept : verify I ρ fits column b cs x roots inline op = true)
    (o : Oracle sh) : VectorCommitment.check (I o).vk (roots o)
      (VCContract.indices (I o) (batch I ρ fits o)) (op o).values.toList (op o).proof = true := by
  exact VCContract.checked_of_accept I (os := oracles sh) (roots := roots)
    (claims := fun o => claim I ρ fits (op o)) accept (by cases o <;> simp [oracles])

/-- A conflicting accepted opening for the same root, even on a different batch,
gives the VC contract's binding-break event. -/
theorem binding_break_of_verify (b : CodeFam F) (cs : Generic.ConstraintSystem F p q)
    (x : Fin p → F) (roots : ∀ o, VectorCommitment.Commitment (V o)) (inline : Proofs F p q sh)
    (op : ∀ o, Opening I ρ fits o) (accept : verify I ρ fits column b cs x roots inline op = true)
    (o : Oracle sh) (other : VCContract.Claim (I o))
    (checked : VectorCommitment.check (I o).vk (roots o) (VCContract.indices (I o) other.qs)
      other.answers.toList other.proof = true)
    (conflict : (claim I ρ fits (op o)).disagrees other) :
    (VCContract.Break.mk (roots o) (claim I ρ fits (op o)) other).AcceptedAt (I o).vk :=
  ⟨checked_of_verify I ρ fits column b cs x roots inline op accept o, checked, conflict⟩

variable (msg : ∀ o, VCContract.Message (I o))
  (coins : ∀ o, HidingVectorCommitment.Randomness (V := V o) (I o).ck)

def committed (o : Oracle sh) :=
  HidingVectorCommitment.commit_hiding (V := V o) (I o).ck (msg o).toList (coins o)

def honestOpening (o : Oracle sh) : Opening I ρ fits o :=
  let qs := batch I ρ fits o
  let (cm, st) := committed I msg coins o
  ⟨Vector.ofFn (fun i => (msg o).get (qs.val.get i)),
    VectorCommitment.«open» (I o).ck (msg o).toList cm (VCContract.indices (I o) qs)
      (VCContract.values (msg o) qs) st⟩

theorem openedRow_honest (o : Oracle sh) {i : ℕ} (hi : i ∈ requested ρ o) (c : ℕ) :
    openedRow I ρ fits column (honestOpening I ρ fits msg coins) o i c =
      column o ((msg o).get ⟨i, fits o i hi⟩) c := by
  have mem : (⟨i, fits o i hi⟩ : Fin (I o).length) ∈ (batch I ρ fits o).val := by
    simpa [batch, Finset.mem_attachFin] using hi
  unfold openedRow
  rw [dite_eq_left hi]
  exact congrArg (fun v => column o v c) (VCContract.opening_symbol (I := I o) (msg o)
    (batch I ρ fits o) (committed I msg coins o).1 (committed I msg coins o).2 _ mem)

/-- Table supplied by an honest encoding at the disclosed positions. -/
def disclosed (inline : Proofs F p q sh) : Proofs F p q sh :=
  cells inline (fun o i c => if hi : i ∈ requested ρ o then
    column o ((msg o).get ⟨i, fits o i hi⟩) c else 0)

/-- The committed verifier has exactly the ideal decision whenever the transcript's inline
messages and honest queried rows encode the ideal proof on Zook's read list. -/
theorem verify_honest (complete : ∀ o, VCContract.HidingComplete (I o))
    (b : CodeFam F) (cs : Generic.ConstraintSystem F p q) (x : Fin p → F)
    (inline ideal : Proofs F p q sh)
    (encoding : AgreeOn (M02.readList ρ)
      (disclosed I ρ fits column msg inline) ideal) :
    verify I ρ fits column b cs x (fun o => (committed I msg coins o).1) inline
      (honestOpening I ρ fits msg coins) = ((P01.verifier b cs x ρ).run ideal).1 := by
  have checks := VCContract.honest_checkAll I (oracles sh) complete msg (batch I ρ fits) coins
  unfold verify
  change (VCContract.checkAll I (oracles sh) (fun o => (committed I msg coins o).1)
    (fun o => claim I ρ fits (honestOpening I ρ fits msg coins o)) && _) = _
  rw [show VCContract.checkAll I (oracles sh) (fun o => (committed I msg coins o).1)
    (fun o => claim I ρ fits (honestOpening I ρ fits msg coins o)) = true from checks, Bool.true_and]
  apply congrArg Prod.fst
  apply IOPKnowledge.Query.run_eq_of_agreeOn ((V00.readsWithin_iff _).mp (P01.reads_holds b cs x ρ))
  have rows : openedRow I ρ fits column (honestOpening I ρ fits msg coins) =
      fun o i c => if hi : i ∈ requested ρ o then column o ((msg o).get ⟨i, fits o i hi⟩) c else 0 := by
    funext o i c
    by_cases hi : i ∈ requested ρ o
    · simpa only [dite_eq_left hi] using openedRow_honest I ρ fits column msg coins o hi c
    · simp [openedRow, hi]
  rw [rows]
  exact encoding

/-- Lift Zook's pointwise completeness to authenticated openings for every satisfying
witness, prover coin string, and challenge transcript, given a faithful row encoding. -/
theorem accepts_honest [CharP F 2] (complete : ∀ o, VCContract.HidingComplete (I o))
    (b : CodeFam F) (cs : Generic.ConstraintSystem F p q) (hadm : Adm p q sh)
    (x : Fin p → F) (w : Fin q → F) (sat : cs.Sat x w) (c : Coins F p q sh)
    (inline : Proofs F p q sh)
    (encoding : AgreeOn (M02.readList ρ) (disclosed I ρ fits column msg inline)
      ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w c ρ)) :
    verify I ρ fits column b cs x (fun o => (committed I msg coins o).1) inline
      (honestOpening I ρ fits msg coins) = true :=
  (verify_honest I ρ fits column msg coins complete b cs x inline _ encoding).trans
    (S01.decision_honest cs b hadm x w c ρ sat)

/-! Specialization to the draft's separated Merkle forests. Each oracle has its own
public tree layout and row width. Zook's roots carry 32-byte digests. -/
section Forest
variable (tag : Oracle sh → Type) (width : Oracle sh → ℕ)
    [∀ o, SeparatedForest.Parameters (tag o) (width o) 32]
    (layout : ∀ o, SeparatedForest.Contract.Layout (width o) 32)

abbrev forestInstance (o : Oracle sh) :=
  SeparatedForest.Contract.instanceFor (tag := tag o) (layout o)

abbrev verifyForest := verify (F := F) (p := p) (q := q) (forestInstance tag width layout)

theorem forestComplete (honest : ∀ o, SeparatedForest.Contract.HonestBatches (layout o).profile) :
    ∀ o, VCContract.HidingComplete (forestInstance tag width layout o) :=
  fun o => (SeparatedForest.Contract.hidingComplete_iff (tag := tag o) (layout o)).2 (honest o)

end Forest

end Zook.Char2.Capstone.CommittedVerifier
