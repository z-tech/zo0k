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

open Zook.Char2.Bsm2
open G06R2
open Zook.Char2.Capstone.R1CSIndex
open IOPContract
open Matrix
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

/-- **R09 closure**: the frozen `G06R2.R09.Target`. -/
theorem target (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (l0 : LevelShape) :
    G06R2.R09.Target cs l0 := fun x V hns =>
  prob_C1leaf_le_of_not_sat cs x (wpart l0 q V) hns

open Classical in
/-- Contrapositive (recovery) form: a round-1 leaf accepted with probability above `ℓ/|F|`
forces the ORIGINAL relation at the decoded `wpart`, with public input exactly `x`. -/
theorem sat_wpart_of_lt_prob (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (l0 : LevelShape) (x : Fin p → F) (V : Fin l0.m → Fin l0.K → F)
    (h : (ell p q : ℚ) / Fintype.card F <
      prob (fun τ : Fin (ell p q) → F => decide (C1leaf cs x (wpart l0 q V) τ))) :
    cs.Sat x (wpart l0 q V) := by
  by_contra hns
  exact absurd (target cs l0 x V hns) (not_le.mpr h)

omit [Fintype F] in
/-- Padding is never assumed honest: for ANY padded witness (padded coordinates arbitrary) the
round-1 residual root event is the `C1leaf` event of its committed part. -/
theorem residual_root_iff_C1leaf_unpad (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (wit : R1CS.Witness F (pow2Size p q)) (τ : Fin (ell p q) → F) :
    MvPolynomial.eval τ (residualMLE cs x wit) = 0 ↔ C1leaf cs x (pow2Unpad wit) τ := by
  unfold C1leaf
  rw [← R01.residualMLE_unpad cs x wit]

open Classical in
/-- The R09 bound for ANY padded witness, with the original relation read through `pow2Unpad`. -/
theorem prob_residual_any_padded_le (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (wit : R1CS.Witness F (pow2Size p q)) (hns : ¬ cs.Sat x (pow2Unpad wit)) :
    prob (fun τ : Fin (ell p q) → F => decide (MvPolynomial.eval τ (residualMLE cs x wit) = 0)) ≤
      (ell p q : ℚ) / Fintype.card F := by
  exact (prob_congr_iff (residual_root_iff_C1leaf_unpad cs x wit)).trans_le
    (prob_C1leaf_le_of_not_sat cs x (pow2Unpad wit) hns)

/-- Conditional fixed-prefix form (consumer: the RBR round-1 state). The instance and the decoded
matrix are functions of the prefix `history t` and the extractor coins `e` only, never of `τ`; on
the conditioning event the extracted `wpart` fails the ORIGINAL relation, and the bad event forces
the round-1 leaf `C1leaf`. -/
theorem condProb_C1leaf_wpart_le [DecidableEq F] {T E Prefix : Type} [Fintype T] [Fintype E]
    (l0 : LevelShape) (history : T → Prefix)
    (csOf : Prefix → E → Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (xOf : Prefix → E → Fin p → F) (VOf : Prefix → E → Fin l0.m → Fin l0.K → F)
    (cond : T → E → Bool) (event : T → (Fin (ell p q) → F) → E → Bool)
    (hns : ∀ t e, cond t e = true →
      ¬ (csOf (history t) e).Sat (xOf (history t) e) (wpart l0 q (VOf (history t) e)))
    (hleaf : ∀ t τ e, cond t e = true → event t τ e = true →
      C1leaf (csOf (history t) e) (xOf (history t) e) (wpart l0 q (VOf (history t) e)) τ) :
    condProb (Ω := T × (Fin (ell p q) → F) × E) (fun ω => event ω.1 ω.2.1 ω.2.2)
      (fun ω => cond ω.1 ω.2.2) ≤ (ell p q : ℚ) / Fintype.card F :=
  R02.condProb_residual_le_of_not_sat history csOf xOf (fun pre e => wpart l0 q (VOf pre e))
    cond event hns hleaf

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

/-- In the padded round-1 instance the public columns of `z` are exactly the statement `x`, for
EVERY padded witness (the verifier recomputes the public part from `x`). -/
theorem z_pow2_public (x : Fin p → F) (wit : R1CS.Witness F (pow2Size p q)) (j : Fin p) :
    R1CS.𝕫 (pow2Statement (q := q) x) wit
      (colIndex (pow2Size p q) (pow2_hx p q) (pow2_hw p q) (Sum.inl j)) = x j := by
  unfold pow2Statement
  rw [z_pad_colIndex]
  rfl

/-- ... and the private columns read the unpadded witness, for every padded witness. -/
theorem z_pow2_private (x : Fin p → F) (wit : R1CS.Witness F (pow2Size p q)) (k : Fin q) :
    R1CS.𝕫 (pow2Statement (q := q) x) wit
      (colIndex (pow2Size p q) (pow2_hx p q) (pow2_hw p q) (Sum.inr k)) = pow2Unpad wit k := by
  unfold pow2Statement
  rw [z_pad_colIndex]
  rfl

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
/-- `D_B` never reads the statement: the public input cannot be overridden by the extractor. -/
theorem DB_stmt_indep {sh : Shape} (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K)
    (x x' : Fin p → F) (s : ProofString (fun _ => F) (len p q sh) 1) :
    DB (p := p) (q := q) b decCol x s = DB b decCol x' s := rfl

omit [Fintype F] in
/-- Every `D_B` output is `wpart` of some (possibly malicious) decoded `W1` matrix. -/
theorem DB_eq_wpart {sh : Shape} (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K)
    (x : Fin p → F) (s : ProofString (fun _ => F) (len p q sh) 1) :
    ∃ V : Fin sh.level0.m → Fin sh.level0.K → F, DB b decCol x s = wpart sh.level0 q V :=
  extractCore_wpart_range sh.level0 decCol _ _ _

omit [Fintype F] in
/-- `E_B` never reads the statement. -/
theorem EB_stmt_indep {sh : Shape} (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K)
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) (x x' : Fin p → F)
    (pfs : Proofs F p q sh) (u : Unit) :
    EB b decCol prover verifier x pfs u = EB b decCol prover verifier x' pfs u := rfl

omit [Fintype F] in
/-- Every `E_B` output is `wpart` of some decoded `W1` matrix. -/
theorem EB_eq_wpart {sh : Shape} (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K)
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) (x : Fin p → F)
    (pfs : Proofs F p q sh) (u : Unit) :
    ∃ V : Fin sh.level0.m → Fin sh.level0.K → F,
      EB b decCol prover verifier x pfs u = wpart sh.level0 q V :=
  DB_eq_wpart b decCol x _

open Classical in
/-- R09 at the frozen `D_B` output. -/
theorem prob_C1leaf_DB_le (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) {sh : Shape}
    (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K) (x : Fin p → F)
    (s : ProofString (fun _ => F) (len p q sh) 1) (hns : ¬ cs.Sat x (DB b decCol x s)) :
    prob (fun τ : Fin (ell p q) → F => decide (C1leaf cs x (DB b decCol x s) τ)) ≤
      (ell p q : ℚ) / Fintype.card F := by
  obtain ⟨V, hV⟩ := DB_eq_wpart b decCol x s
  rw [hV] at hns ⊢
  exact target cs sh.level0 x V hns

open Classical in
/-- R09 at the frozen `E_B` output, for every proof sequence and every statement. -/
theorem prob_C1leaf_EB_le (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) {sh : Shape}
    (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K)
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) (x : Fin p → F)
    (pfs : Proofs F p q sh) (u : Unit)
    (hns : ¬ cs.Sat x (EB b decCol prover verifier x pfs u)) :
    prob (fun τ : Fin (ell p q) → F =>
        decide (C1leaf cs x (EB b decCol prover verifier x pfs u) τ)) ≤
      (ell p q : ℚ) / Fintype.card F := by
  obtain ⟨V, hV⟩ := EB_eq_wpart b decCol prover verifier x pfs u
  rw [hV] at hns ⊢
  exact target cs sh.level0 x V hns

end Extracted

end Zook.Char2.Capstone.R09
