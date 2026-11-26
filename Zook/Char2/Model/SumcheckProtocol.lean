import Zook.Char2.Model.FoldRound
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! # Executable quadratic sumcheck and whole-transcript completeness

This is the two-coefficient sumcheck actually used in `rust/bizook`:
`round_message` sends `(c0,c2)`, the verifier updates its claim to
`c0 + g * (claim + c2 + g*c2)`, and both tables fold their top index bit.
A stage leaves `width` coefficients, exactly as the Rust stage-0 and stage-1
loops do. `runningClaim` and `foldAll` model either stage without revealing its
residual witness. The terminal verifier models the explicit stage-1 disclosure;
stage 0 instead commits its residual table for the separate code-switch check.
The verifier recomputes its public kernel folds and terminal inner product.

This proves completeness of a whole sumcheck stage, not Merkle consistency,
code switching, extraction, or the full Zook.Char2 capstone. -/
namespace Zook.Char2.Model.SumcheckProtocol
open scoped BigOperators

/-- The top Boolean coordinate selects the low/high half. The residual width
need not be a power of two (nor positive); zero rounds retain all of it. -/
@[reducible] def Index (width : Nat) : Nat → Type
  | 0 => Fin width
  | k + 1 => Bool × Index width k

instance indexFintype (width : Nat) : (k : Nat) → Fintype (Index width k)
  | 0 => inferInstanceAs (Fintype (Fin width))
  | k + 1 => letI := indexFintype width k; inferInstanceAs (Fintype (Bool × Index width k))

/-- Row-major integer indexing: the first Boolean coordinate is the top bit,
so its true branch is offset by the length of the entire lower half. -/
def indexEquiv (width : Nat) : (rounds : Nat) → Index width rounds ≃ Fin (2^rounds * width)
  | 0 => finCongr (by simp)
  | k+1 =>
    ((Equiv.prodCongr finTwoEquiv.symm (indexEquiv width k)).trans finProdFinEquiv).trans
      (finCongr (by rw [pow_succ]; ring))

theorem indexEquiv_low (width rounds : Nat) (i : Index width rounds) :
    (indexEquiv width (rounds+1) (false,i)).val = (indexEquiv width rounds i).val := by
  simp [indexEquiv, finProdFinEquiv, finTwoEquiv]

theorem indexEquiv_high (width rounds : Nat) (i : Index width rounds) :
    (indexEquiv width (rounds+1) (true,i)).val =
      2^rounds * width + (indexEquiv width rounds i).val := by
  simp [indexEquiv, finProdFinEquiv, finTwoEquiv, add_comm]

theorem index_card (width rounds : Nat) : Fintype.card (Index width rounds) = 2^rounds * width := by
  rw [Fintype.card_congr (indexEquiv width rounds), Fintype.card_fin]

abbrev Table (F : Type) (width rounds : Nat) := Index width rounds → F

structure Message (F : Type) where
  c0 : F
  c2 : F

/-- Exactly two explicit field elements in every prover round. -/
def Messages (F : Type) : Nat → Type
  | 0 => PUnit
  | k + 1 => Message F × Messages F k

structure Proof (F : Type) (width rounds : Nat) where
  messages : Messages F rounds
  terminal : Fin width → F

variable {F : Type} [Field F]

def dot {width rounds : Nat} (u a : Table F width rounds) : F := ∑ i, u i * a i

def fold {width rounds : Nat} (u : Table F width (rounds + 1)) (g : F) :
    Table F width rounds := fun i => u (false,i) + g * (u (false,i) + u (true,i))

def roundMessage {width rounds : Nat} (u a : Table F width (rounds + 1)) : Message F :=
  ⟨∑ i, u (false,i) * a (false,i),
   ∑ i, (u (false,i) + u (true,i)) * (a (false,i) + a (true,i))⟩

def update (claim : F) (message : Message F) (g : F) : F :=
  message.c0 + g * (claim + message.c2 + g * message.c2)

/-- Challenge-indexed honest prover: the head challenge folds the top bit.
No challenge, including zero, is excluded. -/
def prove {width : Nat} : (rounds : Nat) → Table F width rounds →
    Table F width rounds → (Fin rounds → F) → Proof F width rounds
  | 0, u, _, _ => ⟨PUnit.unit, u⟩
  | k + 1, u, a, g =>
    let tail := prove k (fold u (g 0)) (fold a (g 0)) (Fin.tail g)
    ⟨(roundMessage u a, tail.messages), tail.terminal⟩

/-- Table remaining after all top-bit folds; this is private after stage 0. -/
def foldAll {width : Nat} : (rounds : Nat) → Table F width rounds →
    (Fin rounds → F) → (Fin width → F)
  | 0, u, _ => u
  | k+1, u, g => foldAll k (fold u (g 0)) (Fin.tail g)

/-- Transcript-only claim replay, usable before the stage-0 code switch
without any terminal-witness disclosure. -/
def runningClaim : (rounds : Nat) → F → (Fin rounds → F) → Messages F rounds → F
  | 0, claim, _, _ => claim
  | k+1, claim, g, messages =>
    runningClaim k (update claim messages.1 (g 0)) (Fin.tail g) messages.2

/-- The verifier uses only the public kernel, claimed scalar, transmitted
messages, challenges, and the transmitted terminal table. -/
def verify {width : Nat} : (rounds : Nat) → Table F width rounds → F →
    (Fin rounds → F) → Proof F width rounds → Prop
  | 0, a, claim, _, proof => claim = dot proof.terminal a
  | k + 1, a, claim, g, proof =>
    verify k (fold a (g 0)) (update claim proof.messages.1 (g 0)) (Fin.tail g)
      ⟨proof.messages.2, proof.terminal⟩

/-- A full table's inner product is the sum of its two half-table pairings. -/
theorem dot_split {width rounds : Nat} (u a : Table F width (rounds + 1)) :
    dot u a = (∑ i, u (false,i)*a (false,i)) + (∑ i, u (true,i)*a (true,i)) := by
  change (∑ i : Bool × Index width rounds, u i * a i) = _
  rw [Fintype.sum_prod_type]
  simp [add_comm]

private theorem scalar_round [CharP F 2] (u0 u1 a0 a1 g : F) :
    u0*a0 + g*((u0*a0 + u1*a1) + (u0+u1)*(a0+a1) + g*((u0+u1)*(a0+a1))) =
    (u0+g*(u0+u1))*(a0+g*(a0+a1)) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  linear_combination (g * u1 * a1) * h2

/-- The actual sent message preserves the running-claim invariant under one
native fold, including degenerate challenges and zero-width tables. -/
theorem update_eq_folded_dot [CharP F 2] {width rounds : Nat}
    (u a : Table F width (rounds + 1)) (g : F) :
    update (dot u a) (roundMessage u a) g = dot (fold u g) (fold a g) := by
  rw [dot_split]
  simp only [update, roundMessage, dot, fold]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact scalar_round (u (false,i)) (u (true,i)) (a (false,i)) (a (true,i)) g

/-- Both Rust folding loops preserve the complete inner-product claim.
This theorem does not send the residual witness to the verifier. -/
theorem runningClaim_prove [CharP F 2] {width : Nat} (rounds : Nat)
    (u a : Table F width rounds) (g : Fin rounds → F) :
    runningClaim rounds (dot u a) g (prove rounds u a g).messages =
      dot (width := width) (rounds := 0) (foldAll rounds u g) (foldAll rounds a g) := by
  induction rounds with
  | zero => rfl
  | succ k ih =>
    simp only [prove, runningClaim, foldAll]
    rw [update_eq_folded_dot]
    exact ih (fold u (g 0)) (fold a (g 0)) (Fin.tail g)

/-- The honest terminal is computed by the actual repeated folds. -/
theorem prove_terminal {width : Nat} (rounds : Nat)
    (u a : Table F width rounds) (g : Fin rounds → F) :
    (prove rounds u a g).terminal = foldAll rounds u g := by
  induction rounds with
  | zero => rfl
  | succ k ih => exact ih (fold u (g 0)) (fold a (g 0)) (Fin.tail g)

/-- Whole-transcript perfect completeness of the actual compressed quadratic
sumcheck stage: every honest transcript is accepted for every challenge vector.
The induction covers any number of rounds and any residual vector width. -/
theorem complete [CharP F 2] {width : Nat} (rounds : Nat)
    (u a : Table F width rounds) (g : Fin rounds → F) :
    verify rounds a (dot u a) g (prove rounds u a g) := by
  induction rounds with
  | zero => rfl
  | succ k ih =>
    simp only [prove, verify]
    rw [update_eq_folded_dot]
    exact ih (fold u (g 0)) (fold a (g 0)) (Fin.tail g)

/-- The recursive verifier is exactly final equality after transcript replay. -/
theorem verify_iff_replay {width : Nat} (rounds : Nat)
    (a : Table F width rounds) (claim : F) (g : Fin rounds → F)
    (proof : Proof F width rounds) :
    verify rounds a claim g proof ↔ runningClaim rounds claim g proof.messages =
      dot (width := width) (rounds := 0) proof.terminal (foldAll rounds a g) := by
  induction rounds generalizing claim with
  | zero => rfl
  | succ k ih =>
    exact ih (fold a (g 0)) (update claim proof.messages.1 (g 0)) (Fin.tail g)
      ⟨proof.messages.2, proof.terminal⟩

/-- Executable terminal-stage verifier; this computes field arithmetic and
compares one scalar, rather than deciding witness satisfiability. -/
def verifyBool [DecidableEq F] {width : Nat} (rounds : Nat)
    (a : Table F width rounds) (claim : F) (g : Fin rounds → F)
    (proof : Proof F width rounds) : Bool :=
  decide (runningClaim rounds claim g proof.messages =
    dot (width := width) (rounds := 0) proof.terminal (foldAll rounds a g))

theorem verifyBool_complete [CharP F 2] [DecidableEq F] {width : Nat} (rounds : Nat)
    (u a : Table F width rounds) (g : Fin rounds → F) :
    verifyBool rounds a (dot u a) g (prove rounds u a g) = true := by
  simp [verifyBool, runningClaim_prove, prove_terminal]

/-- Convert a literal contiguous vector to its top-bit decomposition. -/
def ofFlat {width rounds : Nat} (u : Fin (2^rounds * width) → F) : Table F width rounds :=
  fun i => u (indexEquiv width rounds i)

theorem dot_ofFlat {width rounds : Nat} (u a : Fin (2^rounds * width) → F) :
    dot (ofFlat u) (ofFlat a) = ∑ i, u i * a i := by
  exact Fintype.sum_equiv (indexEquiv width rounds) _ _ (fun _ => rfl)

/-- Completeness from literal flat input vectors, with no assumption that a
folded terminal table is honest: the concrete prover constructs it. -/
theorem flat_complete [CharP F 2] (width rounds : Nat)
    (u a : Fin (2^rounds * width) → F) (g : Fin rounds → F) :
    verify rounds (ofFlat a) (∑ i, u i*a i) g
      (prove rounds (ofFlat u) (ofFlat a) g) := by
  rw [← dot_ofFlat]
  exact complete rounds (ofFlat u) (ofFlat a) g

/-- The first round message is fixed before any of its verifier challenges;
the challenge vector is consumed only after emitting this message. -/
theorem first_message_independent {width rounds : Nat}
    (u a : Table F width (rounds+1)) (g h : Fin (rounds+1) → F) :
    (prove (rounds+1) u a g).messages.1 = (prove (rounds+1) u a h).messages.1 := rfl

/-- Flatten explicit messages without hiding an array in a single symbol. -/
def messageFields : (rounds : Nat) → Messages F rounds → List F
  | 0, _ => []
  | k+1, messages => messages.1.c0 :: messages.1.c2 :: messageFields k messages.2

omit [Field F] in
theorem messageFields_length (rounds : Nat) (messages : Messages F rounds) :
    (messageFields rounds messages).length = 2*rounds := by
  induction rounds with
  | zero => rfl
  | succ k ih => simp [messageFields, ih, Nat.mul_add, Nat.add_comm]; omega

/-- Includes every coordinate of the revealed terminal vector. -/
def proofFields {width rounds : Nat} (proof : Proof F width rounds) : List F :=
  messageFields rounds proof.messages ++ List.ofFn proof.terminal

omit [Field F] in
theorem proofFields_length {width rounds : Nat} (proof : Proof F width rounds) :
    (proofFields proof).length = 2*rounds + width := by
  simp [proofFields, messageFields_length]

/-- Native resize-by-zero, followed by the public reshape into stage-1 columns. -/
def zeroPad {n extra target : Nat} (shape : n + extra = target)
    (v : Fin n → F) : Fin target → F :=
  fun i => Fin.append v (fun _ : Fin extra => (0:F)) ((finCongr shape).symm i)

/-- Resizing both coefficient and kernel vectors with zeros preserves their
inner product. This covers the explicit `resize(COLS1*l1, ZERO)` calls. -/
theorem zeroPad_dot {n extra target : Nat} (shape : n + extra = target)
    (u a : Fin n → F) :
    (∑ i, zeroPad shape u i * zeroPad shape a i) = ∑ i, u i * a i := by
  rw [← Fintype.sum_equiv (finCongr shape)
    (fun i => Fin.append u (fun _ : Fin extra => (0:F)) i *
      Fin.append a (fun _ : Fin extra => (0:F)) i)
    (fun i => zeroPad shape u i * zeroPad shape a i) (by intro i; simp [zeroPad])]
  rw [Fin.sum_univ_add]
  simp

/-- Add the sampled evaluation forms to the public kernel, exactly as
`accumulate_points` followed by the zeta-weighted running-claim update. -/
def absorbKernel {n q : Nat} (a : Fin n → F) (forms : Fin q → Fin n → F)
    (zeta : Fin q → F) : Fin n → F :=
  fun i => a i + ∑ j, zeta j * forms j i

/-- Honest evaluation answers preserve the claim after query absorption.
The evaluation equalities are explicit premises: this lemma does not assume
or manufacture Merkle binding or codeword consistency. -/
theorem absorbQueries_complete {n q : Nat} (u a : Fin n → F)
    (forms : Fin q → Fin n → F) (observed zeta : Fin q → F)
    (answers : ∀ j, observed j = ∑ i, u i * forms j i) :
    (∑ i, u i * absorbKernel a forms zeta i) =
      (∑ i, u i * a i) + ∑ j, zeta j * observed j := by
  simp only [absorbKernel, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [answers j, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Two native sumcheck stages compose across zero padding and query-form
absorption. Only correctness of the supplied code evaluation answers remains
an explicit component premise; the provers, folds, message replay and terminal
check are the concrete functions above. In Rust, rounds0=3 and rounds1=4. -/
theorem twoStage_complete [CharP F 2]
    (width0 width1 extra rounds0 rounds1 q : Nat)
    (shape : width0 + extra = 2^rounds1 * width1)
    (u a : Table F width0 rounds0)
    (g0 : Fin rounds0 → F) (g1 : Fin rounds1 → F)
    (forms : Fin q → Fin (2^rounds1 * width1) → F)
    (observed zeta : Fin q → F)
    (answers : ∀ j, observed j = ∑ i, zeroPad shape (foldAll rounds0 u g0) i * forms j i) :
    let u1 := zeroPad shape (foldAll rounds0 u g0)
    let a1 := absorbKernel (zeroPad shape (foldAll rounds0 a g0)) forms zeta
    let claim0 := runningClaim rounds0 (dot u a) g0 (prove rounds0 u a g0).messages
    verify rounds1 (ofFlat a1) (claim0 + ∑ j, zeta j * observed j) g1
      (prove rounds1 (ofFlat u1) (ofFlat a1) g1) := by
  dsimp only
  rw [runningClaim_prove]
  have h := absorbQueries_complete (zeroPad shape (foldAll rounds0 u g0))
    (zeroPad shape (foldAll rounds0 a g0)) forms observed zeta answers
  rw [zeroPad_dot] at h
  change verify rounds1 _ ((∑ i, foldAll rounds0 u g0 i * foldAll rounds0 a g0 i) + _) _ _
  rw [← h]
  exact flat_complete width1 rounds1 _ _ g1

end Zook.Char2.Model.SumcheckProtocol
