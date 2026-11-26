import Mathlib

/-! G03_recursive_soundness, small-mask extension (EVIDENCE ONLY; not a repo module).

The Review round schedule of `B^sm[Σ]` (`evidence/G03_smallmask/DESIGN.md` §1, sha256 4554fca1…) as a
list of round kinds (one prover string followed by one challenge per entry; Review round `r` is entry
`r-1`):

  front end `τ, ε, α_1..α_ℓ, λ, η` (the string of the `λ` round is `W2`, which carries every fold-mask
  coin); then per stage `s`: `μ_s` fold rounds and, for `s < S-1`, one switch round; then `blind`
  (`G_a ‖ G2 ‖ µ'`, challenge `γ`) and `term` (`u_a ‖ u2`, challenge `(Q_{S-1}, S2)`).

Checked here:
* `length_schedule`: `rounds = ℓ + 4 + Σ_s μ_s + (S - 1) + 2` (S = number of stages ≥ 1);
* `lam_index`: the `λ` round (string `W2`) is Review round `ℓ + 3`;
* `fold_index_ge`: every fold round is Review round `≥ ℓ + 5`, so `W2` (and every mask coin in it) is
  fixed before every fold challenge;
* `blind_index`, `fold_index_lt_blind`: the blinder round comes after every fold round.
These are the ordering facts the soundness argument (SOUNDNESS_SMALLMASK.md §4) consumes. -/

namespace G03RS.SmallMaskSchedule

inductive Kind where
  | tau | eps | alpha (j : ℕ) | lam | eta | fold (s j : ℕ) | switch (s : ℕ) | blind | term
  deriving DecidableEq

def front (ℓ : ℕ) : List Kind :=
  [Kind.tau, Kind.eps] ++ (List.range ℓ).map (fun j => Kind.alpha (j + 1)) ++ [Kind.lam, Kind.eta]

def foldsOf (s μ : ℕ) : List Kind := (List.range μ).map (fun j => Kind.fold s (j + 1))

def stages : ℕ → List ℕ → List Kind
  | _, [] => []
  | s, [μ] => foldsOf s μ
  | s, μ :: ν :: rest => foldsOf s μ ++ [Kind.switch s] ++ stages (s + 1) (ν :: rest)

def schedule (ℓ : ℕ) (μs : List ℕ) : List Kind := front ℓ ++ stages 0 μs ++ [Kind.blind, Kind.term]

theorem length_front (ℓ : ℕ) : (front ℓ).length = ℓ + 4 := by
  simp [front]

theorem length_stages : ∀ (s : ℕ) (μs : List ℕ), μs ≠ [] →
    (stages s μs).length = μs.sum + (μs.length - 1)
  | _, [], h => absurd rfl h
  | s, [μ], _ => by simp [stages, foldsOf]
  | s, μ :: ν :: rest, _ => by
    have ih := length_stages (s + 1) (ν :: rest) (List.cons_ne_nil _ _)
    have e : stages s (μ :: ν :: rest) = foldsOf s μ ++ [Kind.switch s] ++ stages (s + 1) (ν :: rest) := rfl
    rw [e, List.length_append, List.length_append, ih]
    simp [foldsOf]
    omega

theorem length_schedule (ℓ : ℕ) (μs : List ℕ) (h : μs ≠ []) :
    (schedule ℓ μs).length = ℓ + 4 + μs.sum + (μs.length - 1) + 2 := by
  simp only [schedule, List.length_append, length_front, length_stages 0 μs h, List.length_cons,
    List.length_nil]
  omega

theorem lam_index (ℓ : ℕ) (μs : List ℕ) : (schedule ℓ μs)[ℓ + 2]? = some Kind.lam := by
  have hf : ℓ + 2 < (front ℓ).length := by rw [length_front]; omega
  rw [schedule, List.append_assoc, List.getElem?_append_left hf]
  simp [front]

theorem fold_not_mem_front (ℓ s j : ℕ) : Kind.fold s j ∉ front ℓ := by
  simp [front]

theorem fold_index_ge (ℓ : ℕ) (μs : List ℕ) (s j i : ℕ)
    (hi : (schedule ℓ μs)[i]? = some (Kind.fold s j)) : ℓ + 4 ≤ i := by
  by_contra hlt
  have hf : i < (front ℓ).length := by rw [length_front]; exact Nat.lt_of_not_le hlt
  rw [schedule, List.append_assoc, List.getElem?_append_left hf] at hi
  exact fold_not_mem_front ℓ s j (List.mem_of_getElem? hi)

theorem blind_index (ℓ : ℕ) (μs : List ℕ) :
    (schedule ℓ μs)[(front ℓ ++ stages 0 μs).length]? = some Kind.blind := by
  simp [schedule]

theorem fold_index_lt_blind (ℓ : ℕ) (μs : List ℕ) (s j i : ℕ)
    (hi : (schedule ℓ μs)[i]? = some (Kind.fold s j)) : i < (front ℓ ++ stages 0 μs).length := by
  by_contra hge
  rw [schedule, List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
  have hmem := List.mem_of_getElem? hi
  simp at hmem

end G03RS.SmallMaskSchedule

#print axioms G03RS.SmallMaskSchedule.length_schedule
#print axioms G03RS.SmallMaskSchedule.lam_index
#print axioms G03RS.SmallMaskSchedule.fold_index_ge
#print axioms G03RS.SmallMaskSchedule.fold_index_lt_blind
#print axioms G03RS.SmallMaskSchedule.blind_index
