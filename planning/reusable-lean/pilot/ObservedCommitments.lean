import ObservedVerifier
import VectorCommitment.Contract.AuthenticatedBatches

namespace ObservedVerifier.Authenticated

open VectorCommitment
variable {Addr F A O : Type} {V : O → Type} [∀ o, HidingVectorCommitment (V o)]
    (I : (o : O) → VCContract.Instance (V o))
abbrev Row := (o : O) × Fin (I o).length

variable (e : Expr Addr F A) (route : Addr → Option (Row I)) [DecidableEq O]

/-- Only the expression's finite read set is traversed. Multiple column reads
from the same committed row request that row exactly once. -/
def requested (o : O) : Finset (Fin (I o).length) :=
  e.reads.biUnion fun p => match route p with
    | none => ∅
    | some ⟨q, i⟩ => if h : q = o then {h ▸ i} else ∅

def batch (o : O) : VCContract.Batch (I o).length :=
  let rows := requested I e route o
  ⟨rows.sort, rows.sortedLT_sort.pairwise⟩

theorem mem_batch {p : Addr} (hp : p ∈ e.reads) {o : O} {i : Fin (I o).length}
    (hr : route p = some ⟨o, i⟩) : i ∈ (batch I e route o).val := by
  have h : i ∈ requested I e route o := Finset.mem_biUnion.mpr ⟨p, hp, by simp [hr]⟩
  simpa [batch] using h

structure Reply (o : O) where
  answers : Vector (Alphabet (V o)) (batch I e route o).val.length
  proof : Proof (V o)

def claim {o : O} (a : Reply I e route o) : VCContract.Claim (I o) :=
  ⟨batch I e route o, a.answers, a.proof⟩

def symbol {o : O} (a : Reply I e route o) (i : Fin (I o).length) (hi : i ∈ (batch I e route o).val) :=
  a.answers.get ⟨(batch I e route o).val.idxOf i, List.idxOf_lt_length_of_mem hi⟩

variable (column : Addr → (o : O) → Alphabet (V o) → F) (inline : Addr → F)

def cell (a : (o : O) → Reply I e route o) (p : Addr) : F :=
  match route p with
  | none => inline p
  | some ⟨o, i⟩ => if h : i ∈ (batch I e route o).val then column p o (symbol I e route (a o) i h)
                    else inline p

def checked (roots : (o : O) → Commitment (V o)) (a : (o : O) → Reply I e route o) (o : O) : Bool :=
  check (I o).vk (roots o) (VCContract.indices (I o) (batch I e route o)) (a o).answers.toList (a o).proof

/-- A successful check yields the value computed by the original expression.
The VC proof responses contain no attacker-chosen row indices. -/
def evaluate [Fintype O] (roots : (o : O) → Commitment (V o)) (a : (o : O) → Reply I e route o) : Option A :=
  if ∀ o, checked I e route roots a o = true then
    some (e.eval (cell I e route column inline a))
  else none

section Honest
variable (msg : ∀ o, VCContract.Message (I o)) (coins : ∀ o, HidingVectorCommitment.Randomness (I o).ck)

def committed (o : O) := HidingVectorCommitment.commit_hiding (V := V o) (I o).ck (msg o).toList (coins o)

def honest (o : O) : Reply I e route o :=
  let qs := batch I e route o
  let (cm, st) := committed I msg coins o
  ⟨Vector.ofFn (fun i => (msg o).get (qs.val.get i)),
    «open» (I o).ck (msg o).toList cm (VCContract.indices (I o) qs) (VCContract.values (msg o) qs) st⟩

private theorem honest_values (o : O) :
    (honest I e route msg coins o).answers.toList = VCContract.values (msg o) (batch I e route o) :=
  VCContract.opening_values (msg o) _ (committed I msg coins o).1 (committed I msg coins o).2

private theorem honest_symbol (o : O) (i : Fin (I o).length) (hi : i ∈ (batch I e route o).val) :
    symbol I e route (honest I e route msg coins o) i hi = (msg o).get i :=
  VCContract.opening_symbol (msg o) _ (committed I msg coins o).1 (committed I msg coins o).2 i hi

/-- No agreement-on-reads premise: the batch is generated from the same
expression that consumes replies. This applies also to multi-column symbols. -/
theorem evaluate_honest [Fintype O] (complete : ∀ o, VCContract.HidingComplete (I o)) :
    evaluate I e route column inline (fun o => (committed I msg coins o).1) (honest I e route msg coins) =
      some (e.eval (fun p => match route p with
        | none => inline p
        | some ⟨o, i⟩ => column p o ((msg o).get i))) := by
  have hcheck : ∀ o, checked I e route
      (fun o => (committed I msg coins o).1) (honest I e route msg coins) o = true := by
    intro o
    unfold checked
    rw [honest_values]
    exact complete o (msg o) (batch I e route o) (coins o)
  rw [evaluate, ite_eq_left hcheck]
  apply congrArg some
  apply e.local_eval
  intro p hp
  cases hr : route p with
  | none => simp [cell, hr]
  | some row =>
    rcases row with ⟨o, i⟩
    simp [cell, hr, mem_batch I e route hp hr, honest_symbol]

end Honest

private theorem symbol_mem {o : O} (a : Reply I e route o) {i : Fin (I o).length}
    (hi : i ∈ (batch I e route o).val) :
    (i, symbol I e route a i hi) ∈ (batch I e route o).val.zip a.answers.toList :=
  (claim I e route a).symbol_mem i hi

/-- When two checked executions under the same roots and inline answers give
different expression results, they exhibit a winning break at an actual oracle. -/
theorem break_of_different_outputs [Fintype O] (roots : (o : O) → Commitment (V o))
    (a b : (o : O) → Reply I e route o) {x y : A}
    (ha : evaluate I e route column inline roots a = some x)
    (hb : evaluate I e route column inline roots b = some y) (hne : x ≠ y) :
    ∃ o, (VCContract.Break.mk (roots o) (claim I e route (a o)) (claim I e route (b o))).AcceptedAt (I o).vk := by
  classical
  unfold evaluate at ha hb
  split at ha <;> try contradiction
  rename_i hca
  split at hb <;> try contradiction
  rename_i hcb
  have hd : ∃ p ∈ e.reads, cell I e route column inline a p ≠ cell I e route column inline b p := by
    by_contra! h
    exact hne ((Option.some.inj ha).symm.trans ((e.local_eval _ _ h).trans (Option.some.inj hb)))
  obtain ⟨p, hp, hd⟩ := hd
  cases hr : route p with
  | none => simp [cell, hr] at hd
  | some row =>
    rcases row with ⟨o, i⟩
    have hi := mem_batch I e route hp hr
    refine ⟨o, hca o, hcb o, i, _, _, symbol_mem I e route (a o) hi,
      symbol_mem I e route (b o) hi, ?_⟩
    intro eq
    exact hd (by simp [cell, hr, hi, eq])

#print axioms evaluate_honest
#print axioms break_of_different_outputs
end ObservedVerifier.Authenticated
