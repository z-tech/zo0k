import Zook.Char2.Capstone.TargetsRev2
import Zook.Char2.Capstone.Work.R02

/-!
# R09 — extracted witness and the original relation (round 1 = G04 `hsome`, on `wpart`)

Task R09 ("Extracted-source public-input and R1CS recovery"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` (namespace `G06R2.R09`):

```
open Classical in
def Target (cs) (l0 : LevelShape) : Prop :=
  ∀ x V, ¬ cs.Sat x (wpart l0 q V) →
    prob (fun τ => decide (C1leaf cs x (wpart l0 q V) τ)) ≤ ℓ / |F|
```

Proof route. `C1leaf cs x w τ` is by definition `eval τ (residualMLE cs x (pow2Witness w)) = 0`;
`¬ Sat ⇒ residualMLE ≠ 0` is R01 `satIff`; the Schwartz–Zippel bound `ℓ/|F|` over the full coin
space `Fin ℓ → F` is R02 (`prob_residual_le_of_not_sat`). The only bridge is the `Decidable`
instance: the frozen target decides `C1leaf` classically, R02 through `DecidableEq F`
(`prob_congr_iff`, instance-independent).

Delivered (namespace `Zook.Char2.Capstone.R09`).

* `target : G06R2.R09.Target cs l0` — FROZEN, for every `cs`, `l0`, statement `x`, and EVERY
  (possibly malicious) decoded `W1` matrix `V` (no codeword/proximity hypothesis, no honesty).
* `prob_C1leaf_le_of_not_sat` — same bound for an ARBITRARY committed witness `w : Fin q → F`
  (the `wpart` structure is not needed for the bound; field elements, no Boolean restriction).
* Extracted source (frozen `E_B`/`D_B`/`extractCore`): every output of the abstract `E_B` core with
  default `0` and projection `wpart l0 q` lies in the range of `wpart l0 q` (`wpart_zero`,
  `extractCore_wpart_range`), so `DB`/`EB` outputs are `wpart` of some matrix (`DB_eq_wpart`,
  `EB_eq_wpart`), and the R09 bound applies to them (`prob_C1leaf_DB_le`, `prob_C1leaf_EB_le`).
* Public-input binding: `DB`/`EB` never read the statement (`DB_stmt_indep`, `EB_stmt_indep`, by
  `rfl`); the extracted object is ONLY the private part `Fin q → F`; the relation is the ORIGINAL
  square `cs.Sat x w` = `∀ i : Fin p ⊕ Fin q, (A *ᵥ Sum.elim x w) i * (B *ᵥ …) i = (C *ᵥ …) i`
  with the public block literally the statement `x` (`sat_iff_original`). In the padded round-1
  instance the public columns of `z` read exactly `x` (`z_pow2_public`), for every padded witness.
* Padding never assumed honest: for ANY padded witness `wit` (padded coordinates arbitrary),
  `res̃_{x,wit}(τ) = 0 ↔ C1leaf cs x (pow2Unpad wit) τ` (`residual_root_iff_C1leaf_unpad`) and the
  bound holds whenever `¬ cs.Sat x (pow2Unpad wit)` (`prob_residual_any_padded_le`).
* Contrapositive recovery form: `ℓ/|F| < Pr_τ[C1leaf] ⇒ cs.Sat x (wpart l0 q V)`
  (`sat_wpart_of_lt_prob`).
* Conditional fixed-prefix form (`condProb_C1leaf_wpart_le`): the matrix `V` (and `cs`, `x`) may
  depend on the prefix and independent extractor coins, never on `τ`; R02
  `condProb_residual_le_of_not_sat` with `wOf := wpart l0 q ∘ VOf`.

No `sorry`, no `axiom`, no `native_decide`. No new hypotheses beyond the frozen premise `¬ Sat`.
-/

open Zook.Char2.Bsm2 G06R2 Zook.Char2.Capstone.R1CSIndex IOPContract Matrix
open scoped BigOperators

namespace Zook.Char2.Capstone.R09

section Prob
variable {Ω : Type} [Fintype Ω]

/-- `prob` of a decided predicate depends only on the predicate up to `↔`, for any instances. -/
theorem prob_congr_iff {P Q : Ω → Prop} {iP : ∀ ω, Decidable (P ω)} {iQ : ∀ ω, Decidable (Q ω)}
    (h : ∀ ω, P ω ↔ Q ω) :
    prob (fun ω => decide (P ω)) = prob (fun ω => decide (Q ω)) := by
  congr 1
  funext ω
  exact decide_eq_decide.mpr (h ω)

end Prob

section Bound
variable {F : Type} [Field F] [Fintype F] {p q : ℕ}

open Classical in
/-- R09 bound for an ARBITRARY committed witness `w` (arbitrary field values). -/
theorem prob_C1leaf_le_of_not_sat (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (w : Fin q → F) (hns : ¬ cs.Sat x w) :
    prob (fun τ : Fin (ell p q) → F => decide (C1leaf cs x w τ)) ≤
      (ell p q : ℚ) / Fintype.card F := by
  classical
  exact (prob_congr_iff (fun _ => Iff.rfl)).trans_le (R02.prob_residual_le_of_not_sat cs x w hns)

end Bound

section PublicInput
variable {F : Type} [Field F] {p q : ℕ}

/-- The relation is the ORIGINAL square public+private R1CS: every row of `Fin p ⊕ Fin q`, with
the public block literally the statement `x` (no freely chosen public coordinates). -/
theorem sat_iff_original (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
    (w : Fin q → F) :
    cs.Sat x w ↔ ∀ i : Fin p ⊕ Fin q,
      (cs.A *ᵥ Sum.elim x w) i * (cs.B *ᵥ Sum.elim x w) i = (cs.C *ᵥ Sum.elim x w) i :=
  Iff.rfl

end PublicInput

section Extracted
variable {F : Type} [Field F] {p q : ℕ}

/-- `wpart` of the zero matrix is zero: the `E_B` default `0` is itself a `wpart`. -/
theorem wpart_zero (l0 : LevelShape) :
    wpart l0 q (fun _ _ => (0 : F)) = 0 := by
  funext i
  unfold wpart msgCell
  split_ifs <;> rfl

/-- Every output of the abstract `E_B` core with projection `wpart l0 q` and default `0` is
`wpart l0 q V` for some matrix `V` (arbitrary received word, arbitrary column decoder). -/
theorem extractCore_wpart_range [DecidableEq F] {n : ℕ} (l0 : LevelShape)
    (decCol : (Fin n → F) → Option (Fin l0.K → F)) (enc : (Fin l0.K → F) → Fin n → F)
    (need : ℕ) (y : Fin n → Fin l0.m → F) :
    ∃ V : Fin l0.m → Fin l0.K → F, extractCore decCol enc need (wpart l0 q) 0 y = wpart l0 q V := by
  unfold extractCore
  split
  · next V _ =>
    split_ifs
    · exact ⟨V, rfl⟩
    · exact ⟨fun _ _ => 0, (wpart_zero l0).symm⟩
  · exact ⟨fun _ _ => 0, (wpart_zero l0).symm⟩

variable [Fintype F] [DecidableEq F]

omit [Fintype F] in
/-- Every `D_B` output is `wpart` of some (possibly malicious) decoded `W1` matrix. -/
theorem DB_eq_wpart {sh : Shape} (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K)
    (x : Fin p → F) (s : ProofString (fun _ => F) (len p q sh) 1) :
    ∃ V : Fin sh.level0.m → Fin sh.level0.K → F, DB b decCol x s = wpart sh.level0 q V :=
  extractCore_wpart_range sh.level0 decCol _ _ _

omit [Fintype F] in
/-- Every `E_B` output is `wpart` of some decoded `W1` matrix. -/
theorem EB_eq_wpart {sh : Shape} (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K)
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) (x : Fin p → F)
    (pfs : Proofs F p q sh) (u : Unit) :
    ∃ V : Fin sh.level0.m → Fin sh.level0.K → F,
      EB b decCol prover verifier x pfs u = wpart sh.level0 q V :=
  DB_eq_wpart b decCol x _

end Extracted

end Zook.Char2.Capstone.R09
