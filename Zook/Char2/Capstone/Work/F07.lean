import Zook.Char2.Capstone.Work.F05
import Mathlib.FieldTheory.Finite.Basic

/-!
# F07: generic-parameter lifts of the foundational adapters

Audit companion: `evidence/F07/AUDIT.md`.

The main target (`Zook.Char2.Capstone.Generic`, F06) is parameterized over a field `F` with
`[CharP F 2]`; GF(2^128) (`Field128`) is a concrete corollary. This module

1. records the GF128 target layer as a *definitional* instance of the generic layer
   (`constraintSystem_eq_generic`, `candidate_eq_generic`, the six `*For_eq_generic`);
2. restates every `capstone_*` relation bridge of F02/F03 at `Generic.ConstraintSystem F p q`
   (`generic_*`, hypotheses `[Field F]` only: F02/F03 proofs are reused, nothing re-proved),
   and proves each concrete `capstone_*` theorem is the generic theorem at `Field128`
   (`capstone_*_eq_generic : @capstone_x = @generic_x Field128 _ := rfl`; the `rfl` succeeds
   only because the two statements are definitionally the same proposition);
3. lifts F05's GF128-only acceptance/binding examples to an arbitrary field, exposing the one
   genuine field-size hypothesis (`2 < Fintype.card F`, i.e. `F ≠ GF(2)` in characteristic two)
   and proving it is necessary (`zmod_two_rejects_nonboolean`);
4. provides a generic IOP/Model transport along a statement map and witness encode/decode
   (`pullbackIOP`, `pullbackModel`) and instantiates it to turn a `ProofTargets.Model` for
   ArkLib's square, padded, or power-of-two R1CS relation into a `Generic.Candidate F cs`
   with ALL five target predicates (and `Capstone`) transferred, with identical errors,
   query bounds, rounds, alphabets, lengths and coin spaces.

No security theorem is claimed: every transfer theorem takes the source model's property as
a premise. The probability modules I00/I01/M00/M06 need no lift (see AUDIT.md).
-/

namespace Zook.Char2.Capstone.F07

open IOPContract Zook.Char2.Capstone.R1CSBridge Zook.Char2.Capstone.R1CSIndex
  Zook.Char2.Capstone.R1CSExamples

/-! ## 1. GF128 target layer is the generic layer at `Field128` -/

section TargetBridge

/-- `Field128` satisfies the generic interface's characteristic hypothesis (Mathlib instance). -/
theorem field128_charP : CharP Field128 2 := inferInstance

theorem field128_two_lt_card : 2 < Fintype.card Field128 := by
  rw [field128_fintype_card]; norm_num

variable {p q : ℕ}

theorem constraintSystem_eq_generic (p q : ℕ) :
    ConstraintSystem p q = Generic.ConstraintSystem Field128 p q := rfl

theorem candidate_eq_generic (cs : ConstraintSystem p q) :
    Candidate cs = Generic.Candidate Field128 cs := rfl

theorem completenessFor_eq_generic {cs : ConstraintSystem p q} (m : Candidate cs) :
    Targets.completenessFor m = Generic.Targets.completenessFor (F := Field128) m := rfl

theorem knowledgeFor_eq_generic {cs : ConstraintSystem p q} (m : Candidate cs) :
    Targets.knowledgeFor m = Generic.Targets.knowledgeFor (F := Field128) m := rfl

theorem privacyFor_eq_generic {cs : ConstraintSystem p q} (m : Candidate cs) :
    Targets.privacyFor m = Generic.Targets.privacyFor (F := Field128) m := rfl

theorem queriesFor_eq_generic {cs : ConstraintSystem p q} (m : Candidate cs) :
    Targets.queriesFor m = Generic.Targets.queriesFor (F := Field128) m := rfl

theorem budgetsFor_eq_generic {cs : ConstraintSystem p q} (m : Candidate cs) :
    Targets.budgetsFor m = Generic.Targets.budgetsFor (F := Field128) m := rfl

theorem capstoneFor_eq_generic {cs : ConstraintSystem p q} (m : Candidate cs) :
    Targets.capstoneFor m = Generic.Targets.capstoneFor (F := Field128) m := rfl

end TargetBridge

/-! ## 2. Generic versions of the F02/F03 `capstone_*` bridges, and specialization bridges

All F02/F03 core theorems are already stated for `{F} [Field F]` (or weaker); the only
GF128-specific statements are the `capstone_*` wrappers. The `generic_*` names below restate
them at the generic target's `Generic.ConstraintSystem F p q`. Their hypotheses are `[Field F]`
only; in particular they apply verbatim under `[CharP F 2]`. -/

section RelationBridges

variable {F : Type} [Field F] {p q : ℕ}

theorem generic_relation_iff (cs : Generic.ConstraintSystem F p q)
    (x : R1CS.Statement F (squareSize p q)) (wit : R1CS.Witness F (squareSize p q)) :
    R1CS.relation F (squareSize p q) x (toArkMatrices cs) wit ↔
      cs.Sat (ofArkStatement x) (ofArkWitness wit) :=
  relation_iff_sat cs x wit

theorem generic_sat_of_relation (cs : Generic.ConstraintSystem F p q) (v : Fin p → F)
    (wit : R1CS.Witness F (squareSize p q))
    (h : R1CS.relation F (squareSize p q) (toArkStatement v) (toArkMatrices cs) wit) :
    cs.Sat v (ofArkWitness wit) :=
  sat_of_relation cs v wit h

theorem generic_relation_of_sat (cs : Generic.ConstraintSystem F p q) (v : Fin p → F)
    (w : Fin q → F) (h : cs.Sat v w) :
    R1CS.relation F (squareSize p q) (toArkStatement v) (toArkMatrices cs) (toArkWitness w) :=
  relation_of_sat cs v w h

theorem generic_padded_relation_iff (sz : R1CS.Size) (hm : p + q ≤ sz.m)
    (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w) (cs : Generic.ConstraintSystem F p q) (v : Fin p → F)
    (wit : R1CS.Witness F sz) :
    R1CS.relation F sz (padStatement p q sz v) (padMatrices sz cs) wit ↔
      cs.Sat v (unpadWitness p q sz hw wit) :=
  padded_relation_iff sz hm hx hw cs v wit

theorem generic_pow2_relation_iff (cs : Generic.ConstraintSystem F p q) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) :
    R1CS.relation F (pow2Size p q) (pow2Statement v) (pow2Matrices cs) wit ↔
      cs.Sat v (pow2Unpad wit) :=
  pow2_relation_iff cs v wit

theorem generic_sat_iff_cubeResidual (cs : Generic.ConstraintSystem F p q) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) :
    cs.Sat v (pow2Unpad wit) ↔ ∀ b, cubeResidual cs v wit b = 0 :=
  sat_iff_cubeResidual cs v wit

theorem generic_sat_iff_residualMLE_eq_zero (cs : Generic.ConstraintSystem F p q)
    (v : Fin p → F) (wit : R1CS.Witness F (pow2Size p q)) :
    cs.Sat v (pow2Unpad wit) ↔ residualMLE cs v wit = 0 :=
  sat_iff_residualMLE_eq_zero cs v wit

theorem generic_sat_withOne_iff (cs : Generic.ConstraintSystem F (p + 1) q) (v : Fin p → F)
    (w : Fin q → F) :
    cs.Sat (withOne v) w ↔ (AffineR1CS.ofR1CS cs).Sat v w :=
  sat_withOne_iff cs v w

/-- Language-level form of the power-of-two bridge: the set of accepted public inputs is the
same for the target relation and for ArkLib's padded relation (arbitrary padded witnesses). -/
theorem generic_pow2_language_iff (cs : Generic.ConstraintSystem F p q) (v : Fin p → F) :
    (∃ w, cs.Sat v w) ↔
      ∃ wit, R1CS.relation F (pow2Size p q) (pow2Statement v) (pow2Matrices cs) wit :=
  ⟨fun ⟨w, h⟩ => ⟨pow2Witness w, pow2_relation_of_sat cs v w h⟩,
    fun ⟨wit, h⟩ => ⟨pow2Unpad wit, (pow2_relation_iff cs v wit).1 h⟩⟩

end RelationBridges

/-! ### Specialization bridges: each GF128 `capstone_*` theorem IS the generic one at
`Field128`. These are equalities of proofs; they elaborate only because the two statements
are definitionally equal propositions (checked by the kernel). -/

section RelationSpecialization

theorem capstone_relation_iff_eq_generic :
    @R1CSBridge.capstone_relation_iff = @generic_relation_iff Field128 _ := rfl

theorem capstone_sat_of_relation_eq_generic :
    @R1CSBridge.capstone_sat_of_relation = @generic_sat_of_relation Field128 _ := rfl

theorem capstone_relation_of_sat_eq_generic :
    @R1CSBridge.capstone_relation_of_sat = @generic_relation_of_sat Field128 _ := rfl

theorem capstone_padded_relation_iff_eq_generic :
    @R1CSBridge.capstone_padded_relation_iff = @generic_padded_relation_iff Field128 _ := rfl

theorem capstone_pow2_relation_iff_eq_generic :
    @R1CSIndex.capstone_pow2_relation_iff = @generic_pow2_relation_iff Field128 _ := rfl

theorem capstone_sat_iff_cubeResidual_eq_generic :
    @R1CSIndex.capstone_sat_iff_cubeResidual = @generic_sat_iff_cubeResidual Field128 _ := rfl

theorem capstone_sat_iff_residualMLE_eq_zero_eq_generic :
    @R1CSIndex.capstone_sat_iff_residualMLE_eq_zero =
      @generic_sat_iff_residualMLE_eq_zero Field128 _ := rfl

theorem capstone_sat_withOne_iff_eq_generic :
    @R1CSIndex.capstone_sat_withOne_iff = @generic_sat_withOne_iff Field128 _ := rfl

end RelationSpecialization

/-! ## 3. F05 lifts: field-size hypothesis made explicit -/

section NonBit

/-- Exact field-size condition for a non-bit element (any finite field). -/
theorem exists_non_bit_iff_two_lt_card (F : Type) [Field F] [Fintype F] :
    (∃ g : F, g ≠ 0 ∧ g ≠ 1) ↔ 2 < Fintype.card F := by
  classical
  refine ⟨fun ⟨g, h0, h1⟩ => ?_, exists_non_bit F⟩
  have h3 : ({0, 1, g} : Finset F).card = 3 :=
    Finset.card_eq_three.2 ⟨0, 1, g, zero_ne_one, h0.symm, h1.symm, rfl⟩
  have := Finset.card_le_univ ({0, 1, g} : Finset F)
  omega

/-- Characteristic two: the field size is a positive power of two (Mathlib `FiniteField.card`). -/
theorem charTwo_card_eq_two_pow (F : Type) [Field F] [Fintype F] [CharP F 2] :
    ∃ n : ℕ, 0 < n ∧ Fintype.card F = 2 ^ n := by
  obtain ⟨n, -, hn⟩ := FiniteField.card F 2
  exact ⟨n, n.pos, hn⟩

/-- Characteristic two: a non-bit element exists iff `F` is not GF(2), i.e. `|F| = 2^n`, `n > 1`. -/
theorem charTwo_exists_non_bit_iff (F : Type) [Field F] [Fintype F] [CharP F 2] :
    (∃ g : F, g ≠ 0 ∧ g ≠ 1) ↔ ∃ n : ℕ, 1 < n ∧ Fintype.card F = 2 ^ n := by
  rw [exists_non_bit_iff_two_lt_card]
  have key : ∀ n : ℕ, 2 < 2 ^ n ↔ 1 < n := fun n => by
    simpa using Nat.pow_lt_pow_iff_right (a := 2) (n := 1) (m := n) (by norm_num)
  obtain ⟨n, -, hn⟩ := charTwo_card_eq_two_pow F
  exact ⟨fun h => ⟨n, (key n).1 (hn ▸ h), hn⟩, fun ⟨m, hm, hm'⟩ => hm' ▸ (key m).2 hm⟩

/-- The size hypothesis cannot be dropped in characteristic two: GF(2) has no non-bit. -/
theorem zmod_two_no_non_bit : ¬ ∃ g : ZMod 2, g ≠ 0 ∧ g ≠ 1 := by decide

end NonBit

section ExampleLift

variable (F : Type) [Field F]

/-- Over ANY field, the example system accepts a non-Boolean witness iff the field has a
non-bit element. -/
theorem accepts_nonboolean_witness_iff :
    (∃ g : F, g ≠ 0 ∧ g ≠ 1 ∧ (exSys F).Sat (withOne (fun _ : Fin 1 => g)) ![0, g]) ↔
      ∃ g : F, g ≠ 0 ∧ g ≠ 1 :=
  ⟨fun ⟨g, h0, h1, _⟩ => ⟨g, h0, h1⟩,
    fun ⟨g, h0, h1⟩ => ⟨g, h0, h1, free_coordinate_arbitrary g 0 (Or.inl rfl)⟩⟩

/-- Generic form of F05 `target_accepts_nonboolean_witness`. -/
theorem generic_target_accepts_nonboolean_witness [Fintype F] (hcard : 2 < Fintype.card F) :
    ∃ g : F, g ≠ 0 ∧ g ≠ 1 ∧ (exSys F).Sat (withOne (fun _ : Fin 1 => g)) ![0, g] :=
  (accepts_nonboolean_witness_iff F).2 (exists_non_bit F hcard)

/-- Generic form of F05 `ark_relation_accepts_nonboolean_witness`. -/
theorem generic_ark_relation_accepts_nonboolean_witness [Fintype F]
    (hcard : 2 < Fintype.card F) :
    ∃ g : F, g ≠ 0 ∧ g ≠ 1 ∧
      R1CS.relation F (squareSize 2 2)
        (toArkStatement (withOne (fun _ : Fin 1 => g))) (toArkMatrices (exSys F))
        (toArkWitness ![0, g]) := by
  obtain ⟨g, h0, h1, h⟩ := generic_target_accepts_nonboolean_witness F hcard
  exact ⟨g, h0, h1, relation_of_sat (exSys F) _ _ h⟩

/-- Generic form of F05 `pow2_relation_accepts_nonboolean_witness`. -/
theorem generic_pow2_relation_accepts_nonboolean_witness [Fintype F]
    (hcard : 2 < Fintype.card F) :
    ∃ g : F, g ≠ 0 ∧ g ≠ 1 ∧ ∀ wit : R1CS.Witness F (pow2Size 2 2),
      pow2Unpad wit = ![0, g] →
      R1CS.relation F (pow2Size 2 2) (pow2Statement (withOne (fun _ : Fin 1 => g)))
        (pow2Matrices (exSys F)) wit := by
  obtain ⟨g, h0, h1, h⟩ := generic_target_accepts_nonboolean_witness F hcard
  refine ⟨g, h0, h1, fun wit hw => ?_⟩
  rw [pow2_relation_iff, hw]
  exact h

/-- Generic form of F05 `target_public_binding` (no field-size hypothesis). -/
theorem generic_target_public_binding (x x' : F) (hne : x' ≠ x) :
    (exSys F).Sat (withOne (fun _ : Fin 1 => x)) ![0, x] ∧
    ¬ (exSys F).Sat (withOne (fun _ : Fin 1 => x')) ![0, x] :=
  ⟨free_coordinate_arbitrary x 0 (Or.inl rfl), public_binding x x' 0 x hne
    (free_coordinate_arbitrary x 0 (Or.inl rfl))⟩

/-- Generic form of F05 `ark_public_binding`. -/
theorem generic_ark_public_binding (x x' : F) (hne : x' ≠ x) :
    ¬ R1CS.relation F (squareSize 2 2)
        (toArkStatement (withOne (fun _ : Fin 1 => x'))) (toArkMatrices (exSys F))
        (toArkWitness ![0, x]) := fun h =>
  (generic_target_public_binding F x x' hne).2 (sat_of_relation (exSys F) _ _ h)

/-- Generic form of F05 `target_unpinned_accepts_wrong`. -/
theorem generic_target_unpinned_accepts_wrong (x : F) (hx : x ≠ 0) :
    (exSys F).Sat ![0, x] ![0, 0] ∧
      ¬ (exSys F).Sat (withOne (fun _ : Fin 1 => x)) ![0, 0] := by
  refine ⟨unpinned_loses_binding x, fun h => hx ?_⟩
  rw [exSys_sat_withOne_iff] at h
  simpa using h.2.symm

end ExampleLift

/-- The size hypothesis of `generic_target_accepts_nonboolean_witness` is necessary for
characteristic-two fields: over GF(2) = `ZMod 2` the conclusion is false. -/
theorem zmod_two_rejects_nonboolean :
    ¬ ∃ g : ZMod 2, g ≠ 0 ∧ g ≠ 1 ∧
      (exSys (ZMod 2)).Sat (withOne (fun _ : Fin 1 => g)) ![0, g] := fun h =>
  zmod_two_no_non_bit ((accepts_nonboolean_witness_iff (ZMod 2)).1 h)

section ExampleSpecialization

theorem field128_exists_non_bit_eq_generic :
    field128_exists_non_bit = (exists_non_bit_iff_two_lt_card Field128).2 field128_two_lt_card :=
  rfl

theorem target_accepts_nonboolean_witness_eq_generic :
    target_accepts_nonboolean_witness =
      generic_target_accepts_nonboolean_witness Field128 field128_two_lt_card := rfl

theorem ark_relation_accepts_nonboolean_witness_eq_generic :
    ark_relation_accepts_nonboolean_witness =
      generic_ark_relation_accepts_nonboolean_witness Field128 field128_two_lt_card := rfl

theorem pow2_relation_accepts_nonboolean_witness_eq_generic :
    pow2_relation_accepts_nonboolean_witness =
      generic_pow2_relation_accepts_nonboolean_witness Field128 field128_two_lt_card := rfl

theorem target_sat_iff_eq_generic :
    @target_sat_iff = @exSys_sat_withOne_iff Field128 _ := rfl

theorem target_public_binding_eq_generic :
    @target_public_binding = @generic_target_public_binding Field128 _ := rfl

theorem ark_public_binding_eq_generic :
    @ark_public_binding = @generic_ark_public_binding Field128 _ := rfl

theorem target_unpinned_accepts_wrong_eq_generic :
    @target_unpinned_accepts_wrong = @generic_target_unpinned_accepts_wrong Field128 _ := rfl

end ExampleSpecialization

/-! ## 4. Generic IOP / Model transport along statement and witness maps -/

/-- Conditional probability is monotone in the event (same conditioning event). -/
theorem condProb_mono {Ω : Type} [Fintype Ω] {e e' c : Ω → Bool}
    (h : ∀ ω, e ω = true → c ω = true → e' ω = true) : condProb e c ≤ condProb e' c := by
  unfold condProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun ω hω => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hω ⊢
    exact ⟨h ω hω.1 hω.2, hω.2⟩

section Transport

variable {Stmt Wit Stmt' Wit' Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}

/-- Run `π` on the mapped statement `s x` and the encoded witness `enc w`. The verifier,
rounds, alphabets, lengths and coins are unchanged. -/
def pullbackIOP (π : IOP Stmt' Wit' Sym len Rand Coins) (s : Stmt → Stmt') (enc : Wit → Wit') :
    IOP Stmt Wit Sym len Rand Coins where
  rounds := π.rounds
  prover x w c := π.prover (s x) (enc w) c
  verifier x := π.verifier (s x)

/-- A state function of `π` read at the mapped statement. -/
def pullbackState (π : IOP Stmt' Wit' Sym len Rand Coins) (s : Stmt → Stmt') (enc : Wit → Wit')
    (st : IOP.StateFunction π) : IOP.StateFunction (pullbackIOP π s enc) where
  afterVerifier x := st.afterVerifier (s x)
  afterProver x := st.afterProver (s x)
  empty x := st.empty (s x)
  proverMoves x := st.proverMoves (s x)
  full x := st.full (s x)

theorem pullbackIOP_decision (π : IOP Stmt' Wit' Sym len Rand Coins) (s : Stmt → Stmt')
    (enc : Wit → Wit') (x : Stmt) (pf : Seq (ProofString Sym len) π.rounds)
    (ρ : Seq Rand π.rounds) :
    (pullbackIOP π s enc).decision x pf ρ = π.decision (s x) pf ρ := rfl

theorem complete_pullback [Fintype Coins] [Nonempty Coins] [∀ j, Fintype (Rand j)]
    [∀ j, Nonempty (Rand j)] (π : IOP Stmt' Wit' Sym len Rand Coins) (s : Stmt → Stmt')
    (enc : Wit → Wit') {R : Stmt → Wit → Prop} {R' : Stmt' → Wit' → Prop}
    (hR : ∀ x w, R x w → R' (s x) (enc w)) (h : π.Complete R') :
    (pullbackIOP π s enc).Complete R :=
  fun x w hxw => h (s x) (enc w) (hR x w hxw)

theorem knowledgeSound_pullback [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)]
    (π : IOP Stmt' Wit' Sym len Rand Coins) (s : Stmt → Stmt') (enc : Wit → Wit')
    (dec : Wit' → Wit) {R : Stmt → Wit → Prop} {R' : Stmt' → Wit' → Prop}
    [∀ x w, Decidable (R x w)] [∀ x w, Decidable (R' x w)] {κ : ℕ → Stmt' → ℚ}
    (hdec : ∀ x w', R' (s x) w' → R x (dec w')) (h : π.KnowledgeSound R' κ) :
    (pullbackIOP π s enc).KnowledgeSound R (fun n x => κ n (s x)) := by
  obtain ⟨C, hC, hne, E, st, hE⟩ := h
  refine ⟨C, hC, hne, fun x pf c => dec (E (s x) pf c), pullbackState π s enc st, ?_⟩
  intro x n hn T _ _ Aux P₁ P₂
  refine le_trans (condProb_mono ?_) (hE (s x) n hn T Aux P₁ P₂)
  intro ω he _
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at he ⊢
  exact ⟨fun hR' => he.1 (hdec _ _ hR'), he.2⟩

theorem zeroKnowledge_pullback [Fintype Coins] [Nonempty Coins] [∀ j, Fintype (Rand j)]
    [∀ j, Nonempty (Rand j)] (π : IOP Stmt' Wit' Sym len Rand Coins) (s : Stmt → Stmt')
    (enc : Wit → Wit') {R : Stmt → Wit → Prop} {R' : Stmt' → Wit' → Prop} {ζ : Stmt' → ℚ}
    (hR : ∀ x w, R x w → R' (s x) (enc w)) (h : π.ZeroKnowledge R' ζ) :
    (pullbackIOP π s enc).ZeroKnowledge R (fun x => ζ (s x)) := by
  obtain ⟨C, hC, hne, S, hS⟩ := h
  exact ⟨C, hC, hne, fun x c => (x, (S (s x) c).2), fun x w hxw test =>
    hS (s x) (enc w) (hR x w hxw) (fun v => test (x, v.2))⟩

theorem queryComplexity_pullback (π : IOP Stmt' Wit' Sym len Rand Coins) (s : Stmt → Stmt')
    (enc : Wit → Wit') {qb : ℕ → Stmt' → ℕ} (h : π.QueryComplexity qb) :
    (pullbackIOP π s enc).QueryComplexity (fun j x => qb j (s x)) :=
  fun x ρ pf j => h (s x) ρ pf j

end Transport

section ModelTransport

variable {F Stmt Wit Stmt' Wit' : Type} {R' : Stmt' → Wit' → Prop}

/-- Transport a `ProofTargets.Model` for `R'` to a model for `R` along a statement map `s`
and an honest witness encoding `enc`. Coins, randomness, lengths and rounds are unchanged;
error and query functions are read at `s x`. Relation decidability is classical (it only
fixes how `decide` is computed; `condProb` events are the same propositions). -/
noncomputable def pullbackModel (m : ProofTargets.Model F Stmt' Wit' R')
    (R : Stmt → Wit → Prop) (s : Stmt → Stmt') (enc : Wit → Wit') :
    ProofTargets.Model F Stmt Wit R where
  len := m.len
  Rand := m.Rand
  Coins := m.Coins
  protocol := pullbackIOP m.protocol s enc
  coinsFinite := m.coinsFinite
  coinsNonempty := m.coinsNonempty
  randomFinite := m.randomFinite
  randomNonempty := m.randomNonempty
  relationDecidable := fun _ _ => Classical.propDecidable _
  bounds :=
    { knowledgeError := fun n x => m.bounds.knowledgeError n (s x)
      privacyError := fun x => m.bounds.privacyError (s x)
      queries := fun n x => m.bounds.queries n (s x) }
  budgets :=
    { knowledge := fun x => m.budgets.knowledge (s x)
      privacy := fun x => m.budgets.privacy (s x) }

variable (m : ProofTargets.Model F Stmt' Wit' R') (R : Stmt → Wit → Prop) (s : Stmt → Stmt')
  (enc : Wit → Wit')

theorem pullbackModel_rounds : (pullbackModel m R s enc).protocol.rounds = m.protocol.rounds :=
  rfl

theorem pullbackModel_knowledgeError (n : ℕ) (x : Stmt) :
    (pullbackModel m R s enc).bounds.knowledgeError n x = m.bounds.knowledgeError n (s x) := rfl

theorem pullbackModel_privacyError (x : Stmt) :
    (pullbackModel m R s enc).bounds.privacyError x = m.bounds.privacyError (s x) := rfl

theorem pullbackModel_queries (n : ℕ) (x : Stmt) :
    (pullbackModel m R s enc).bounds.queries n x = m.bounds.queries n (s x) := rfl

theorem completeness_pullbackModel (hR : ∀ x w, R x w → R' (s x) (enc w))
    (h : m.Completeness) : (pullbackModel m R s enc).Completeness := by
  unfold ProofTargets.Model.Completeness at h ⊢
  let _ := m.coinsFinite
  let _ := m.coinsNonempty
  let _ := m.randomFinite
  let _ := m.randomNonempty
  exact complete_pullback m.protocol s enc hR h

theorem knowledgeSoundness_pullbackModel (dec : Wit' → Wit)
    (hdec : ∀ x w', R' (s x) w' → R x (dec w')) (h : m.KnowledgeSoundness) :
    (pullbackModel m R s enc).KnowledgeSoundness := by
  unfold ProofTargets.Model.KnowledgeSoundness at h ⊢
  let _ := m.randomFinite
  let _ := m.randomNonempty
  let _ := m.relationDecidable
  let _ : ∀ x w, Decidable (R x w) := fun _ _ => Classical.propDecidable _
  exact knowledgeSound_pullback m.protocol s enc dec hdec h

theorem honestVerifierZK_pullbackModel (hR : ∀ x w, R x w → R' (s x) (enc w))
    (h : m.HonestVerifierZK) : (pullbackModel m R s enc).HonestVerifierZK := by
  unfold ProofTargets.Model.HonestVerifierZK at h ⊢
  let _ := m.coinsFinite
  let _ := m.coinsNonempty
  let _ := m.randomFinite
  let _ := m.randomNonempty
  exact zeroKnowledge_pullback m.protocol s enc hR h

theorem queryBound_pullbackModel (h : m.QueryBound) : (pullbackModel m R s enc).QueryBound :=
  queryComplexity_pullback m.protocol s enc h

theorem boundsValid_pullbackModel (h : m.BoundsValid) : (pullbackModel m R s enc).BoundsValid :=
  fun x => h (s x)

theorem capstone_pullbackModel (dec : Wit' → Wit) (hR : ∀ x w, R x w → R' (s x) (enc w))
    (hdec : ∀ x w', R' (s x) w' → R x (dec w')) (h : m.Capstone) :
    (pullbackModel m R s enc).Capstone := by
  unfold ProofTargets.Model.Capstone ProofTargets.Model.Contract at h
  obtain ⟨⟨hc, hk, hz, hq⟩, hb⟩ := h
  exact ProofTargets.Model.capstone_of_parts _
    (completeness_pullbackModel m R s enc hR hc)
    (knowledgeSoundness_pullbackModel m R s enc dec hdec hk)
    (honestVerifierZK_pullbackModel m R s enc hR hz)
    (queryBound_pullbackModel m R s enc hq)
    (boundsValid_pullbackModel m R s enc hb)

end ModelTransport

/-! ## 5. Generic Candidate adapters for the F02/F03 relation bridges -/

section CandidateAdapters

variable {F : Type} [Field F] {p q : ℕ}

/-- ArkLib's power-of-two R1CS relation, at the verifier-computed padded statement. -/
def pow2Rel (cs : Generic.ConstraintSystem F p q) :
    (Fin p → F) → R1CS.Witness F (pow2Size p q) → Prop :=
  fun v wit => R1CS.relation F (pow2Size p q) (pow2Statement v) (pow2Matrices cs) wit

/-- ArkLib's relation for an arbitrary padded size `sz`, on ArkLib statements. -/
def paddedRel (sz : R1CS.Size) (cs : Generic.ConstraintSystem F p q) :
    R1CS.Statement F sz → R1CS.Witness F sz → Prop :=
  fun x wit => R1CS.relation F sz x (padMatrices sz cs) wit

/-- ArkLib's relation for the unpadded square layout, on ArkLib statements. -/
def squareRel (cs : Generic.ConstraintSystem F p q) :
    R1CS.Statement F (squareSize p q) → R1CS.Witness F (squareSize p q) → Prop :=
  fun x wit => R1CS.relation F (squareSize p q) x (toArkMatrices cs) wit

variable [CharP F 2]

/-- A model for the power-of-two ArkLib relation, read as a generic target Candidate. -/
noncomputable def candidateOfPow2 (cs : Generic.ConstraintSystem F p q)
    (m : ProofTargets.Model F (Fin p → F) (R1CS.Witness F (pow2Size p q)) (pow2Rel cs)) :
    Generic.Candidate F cs :=
  pullbackModel m cs.Sat id pow2Witness

/-- A model for a padded ArkLib relation, read as a generic target Candidate
(statement `padStatement`, honest witness `padWitness`). -/
noncomputable def candidateOfPadded (sz : R1CS.Size) (cs : Generic.ConstraintSystem F p q)
    (m : ProofTargets.Model F (R1CS.Statement F sz) (R1CS.Witness F sz) (paddedRel sz cs)) :
    Generic.Candidate F cs :=
  pullbackModel m cs.Sat (padStatement p q sz) (padWitness p q sz)

/-- A model for the square ArkLib relation, read as a generic target Candidate. -/
noncomputable def candidateOfSquare (cs : Generic.ConstraintSystem F p q)
    (m : ProofTargets.Model F (R1CS.Statement F (squareSize p q))
      (R1CS.Witness F (squareSize p q)) (squareRel cs)) :
    Generic.Candidate F cs :=
  pullbackModel m cs.Sat toArkStatement toArkWitness

section Pow2Candidate

variable (cs : Generic.ConstraintSystem F p q)
  (m : ProofTargets.Model F (Fin p → F) (R1CS.Witness F (pow2Size p q)) (pow2Rel cs))

omit [CharP F 2] in
theorem pow2Rel_enc (v : Fin p → F) (w : Fin q → F) (h : cs.Sat v w) :
    pow2Rel cs (id v) (pow2Witness w) :=
  pow2_relation_of_sat cs v w h

omit [CharP F 2] in
theorem pow2Rel_dec (v : Fin p → F) (wit : R1CS.Witness F (pow2Size p q))
    (h : pow2Rel cs (id v) wit) : cs.Sat v (pow2Unpad wit) :=
  (pow2_relation_iff cs v wit).1 h

theorem candidateOfPow2_knowledgeError :
    (candidateOfPow2 cs m).bounds.knowledgeError = m.bounds.knowledgeError := rfl

theorem candidateOfPow2_privacyError :
    (candidateOfPow2 cs m).bounds.privacyError = m.bounds.privacyError := rfl

theorem candidateOfPow2_queries :
    (candidateOfPow2 cs m).bounds.queries = m.bounds.queries := rfl

theorem candidateOfPow2_rounds :
    (candidateOfPow2 cs m).protocol.rounds = m.protocol.rounds := rfl

theorem completenessFor_candidateOfPow2 (h : m.Completeness) :
    Generic.Targets.completenessFor (candidateOfPow2 cs m) :=
  completeness_pullbackModel m cs.Sat id pow2Witness (pow2Rel_enc cs) h

theorem knowledgeFor_candidateOfPow2 (h : m.KnowledgeSoundness) :
    Generic.Targets.knowledgeFor (candidateOfPow2 cs m) :=
  knowledgeSoundness_pullbackModel m cs.Sat id pow2Witness pow2Unpad (pow2Rel_dec cs) h

theorem privacyFor_candidateOfPow2 (h : m.HonestVerifierZK) :
    Generic.Targets.privacyFor (candidateOfPow2 cs m) :=
  honestVerifierZK_pullbackModel m cs.Sat id pow2Witness (pow2Rel_enc cs) h

theorem queriesFor_candidateOfPow2 (h : m.QueryBound) :
    Generic.Targets.queriesFor (candidateOfPow2 cs m) :=
  queryBound_pullbackModel m cs.Sat id pow2Witness h

theorem budgetsFor_candidateOfPow2 (h : m.BoundsValid) :
    Generic.Targets.budgetsFor (candidateOfPow2 cs m) :=
  boundsValid_pullbackModel m cs.Sat id pow2Witness h

theorem capstoneFor_candidateOfPow2 (h : m.Capstone) :
    Generic.Targets.capstoneFor (candidateOfPow2 cs m) :=
  capstone_pullbackModel m cs.Sat id pow2Witness pow2Unpad (pow2Rel_enc cs) (pow2Rel_dec cs) h

end Pow2Candidate

section PaddedCandidate

variable (sz : R1CS.Size) (hm : p + q ≤ sz.m) (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w)
  (cs : Generic.ConstraintSystem F p q)
  (m : ProofTargets.Model F (R1CS.Statement F sz) (R1CS.Witness F sz) (paddedRel sz cs))

omit [CharP F 2] in
include hm hx hw in
theorem paddedRel_enc (v : Fin p → F) (w : Fin q → F) (h : cs.Sat v w) :
    paddedRel sz cs (padStatement p q sz v) (padWitness p q sz w) :=
  padded_relation_of_sat sz hm hx hw cs v w h

omit [CharP F 2] in
include hm hx in
theorem paddedRel_dec (v : Fin p → F) (wit : R1CS.Witness F sz)
    (h : paddedRel sz cs (padStatement p q sz v) wit) :
    cs.Sat v (unpadWitness p q sz hw wit) :=
  padded_sat_of_relation sz hm hx hw cs v wit h

include hm hx hw in
theorem completenessFor_candidateOfPadded (h : m.Completeness) :
    Generic.Targets.completenessFor (candidateOfPadded sz cs m) :=
  completeness_pullbackModel m cs.Sat _ _ (paddedRel_enc sz hm hx hw cs) h

include hm hx hw in
theorem knowledgeFor_candidateOfPadded (h : m.KnowledgeSoundness) :
    Generic.Targets.knowledgeFor (candidateOfPadded sz cs m) :=
  knowledgeSoundness_pullbackModel m cs.Sat _ _ (unpadWitness p q sz hw)
    (paddedRel_dec sz hm hx hw cs) h

include hm hx hw in
theorem privacyFor_candidateOfPadded (h : m.HonestVerifierZK) :
    Generic.Targets.privacyFor (candidateOfPadded sz cs m) :=
  honestVerifierZK_pullbackModel m cs.Sat _ _ (paddedRel_enc sz hm hx hw cs) h

theorem queriesFor_candidateOfPadded (h : m.QueryBound) :
    Generic.Targets.queriesFor (candidateOfPadded sz cs m) :=
  queryBound_pullbackModel m cs.Sat _ _ h

theorem budgetsFor_candidateOfPadded (h : m.BoundsValid) :
    Generic.Targets.budgetsFor (candidateOfPadded sz cs m) :=
  boundsValid_pullbackModel m cs.Sat _ _ h

include hm hx hw in
theorem capstoneFor_candidateOfPadded (h : m.Capstone) :
    Generic.Targets.capstoneFor (candidateOfPadded sz cs m) :=
  capstone_pullbackModel m cs.Sat _ _ (unpadWitness p q sz hw) (paddedRel_enc sz hm hx hw cs)
    (paddedRel_dec sz hm hx hw cs) h

end PaddedCandidate

section SquareCandidate

variable (cs : Generic.ConstraintSystem F p q)
  (m : ProofTargets.Model F (R1CS.Statement F (squareSize p q))
    (R1CS.Witness F (squareSize p q)) (squareRel cs))

omit [CharP F 2] in
theorem squareRel_enc (v : Fin p → F) (w : Fin q → F) (h : cs.Sat v w) :
    squareRel cs (toArkStatement v) (toArkWitness w) :=
  relation_of_sat cs v w h

omit [CharP F 2] in
theorem squareRel_dec (v : Fin p → F) (wit : R1CS.Witness F (squareSize p q))
    (h : squareRel cs (toArkStatement v) wit) : cs.Sat v (ofArkWitness wit) :=
  sat_of_relation cs v wit h

theorem completenessFor_candidateOfSquare (h : m.Completeness) :
    Generic.Targets.completenessFor (candidateOfSquare cs m) :=
  completeness_pullbackModel m cs.Sat _ _ (squareRel_enc cs) h

theorem knowledgeFor_candidateOfSquare (h : m.KnowledgeSoundness) :
    Generic.Targets.knowledgeFor (candidateOfSquare cs m) :=
  knowledgeSoundness_pullbackModel m cs.Sat _ _ ofArkWitness (squareRel_dec cs) h

theorem privacyFor_candidateOfSquare (h : m.HonestVerifierZK) :
    Generic.Targets.privacyFor (candidateOfSquare cs m) :=
  honestVerifierZK_pullbackModel m cs.Sat _ _ (squareRel_enc cs) h

theorem queriesFor_candidateOfSquare (h : m.QueryBound) :
    Generic.Targets.queriesFor (candidateOfSquare cs m) :=
  queryBound_pullbackModel m cs.Sat _ _ h

theorem budgetsFor_candidateOfSquare (h : m.BoundsValid) :
    Generic.Targets.budgetsFor (candidateOfSquare cs m) :=
  boundsValid_pullbackModel m cs.Sat _ _ h

theorem capstoneFor_candidateOfSquare (h : m.Capstone) :
    Generic.Targets.capstoneFor (candidateOfSquare cs m) :=
  capstone_pullbackModel m cs.Sat _ _ ofArkWitness (squareRel_enc cs) (squareRel_dec cs) h

end SquareCandidate

section AffineFromCandidate

/-! Affine constants (F03 `withOne`). The direction is Candidate → affine model: the Candidate
for `S.toR1CS` is read on pinned statements `withOne v`. The converse (affine model →
Candidate) is impossible in general: by F03 `pin_required`, unpinned statements (`u 0 ≠ 1`)
can be in the homogenized relation while the affine relation rejects. -/

variable (S : AffineR1CS F (Fin (p + 1) ⊕ Fin q) p q) (m : Generic.Candidate F S.toR1CS)

/-- A generic Candidate for the homogenized system, read as a model for the affine relation
at pinned public inputs. -/
noncomputable def affineModelOfCandidate :
    ProofTargets.Model F (Fin p → F) (Fin q → F) S.Sat :=
  pullbackModel m S.Sat withOne id

theorem capstone_affineModelOfCandidate (h : Generic.Targets.capstoneFor m) :
    (affineModelOfCandidate S m).Capstone :=
  capstone_pullbackModel m S.Sat withOne id id (fun v w h => (toR1CS_sat_iff S v w).2 h)
    (fun v w h => (toR1CS_sat_iff S v w).1 h) h

end AffineFromCandidate

end CandidateAdapters

/-! ### GF128 instance of the Candidate adapter (a corollary, not a separate proof) -/

section CandidateSpecialization

variable {p q : ℕ}

/-- GF128 corollary of `capstoneFor_candidateOfPow2`, at the concrete target names. -/
theorem capstone_capstoneFor_candidateOfPow2 (cs : ConstraintSystem p q)
    (m : ProofTargets.Model Field128 (Fin p → Field128) (R1CS.Witness Field128 (pow2Size p q))
      (pow2Rel cs)) (h : m.Capstone) :
    Targets.capstoneFor (candidateOfPow2 cs m) :=
  capstoneFor_candidateOfPow2 cs m h

theorem capstone_capstoneFor_candidateOfPow2_eq_generic :
    @capstone_capstoneFor_candidateOfPow2 =
      fun {p q} => @capstoneFor_candidateOfPow2 Field128 _ p q _ := rfl

end CandidateSpecialization

end Zook.Char2.Capstone.F07
