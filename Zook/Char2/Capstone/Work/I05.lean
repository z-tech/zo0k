import Zook.Char2.Capstone.Work.I04
import Zook.Char2.Capstone.Work.R00

/-!
# I05 — the exact Review state of `B^sm[Σ]` and its structural laws

Frozen target (read-only, `Zook.Char2/Capstone/TargetsRev2.lean`, rev 6, unchanged since rev 3):

```
def I05.Target [CharP F 2] (cs : ConstraintSystem F p q) {sh : Shape} (b : CodeFam F)
    (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) (C : ClaimFamily F p q sh) : Prop :=
  ∀ hterm : TerminalLaw (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh),
    ∀ x (pf : Seq (ProofString (fun _ => F) (len p q sh)) 1) (ρ : Seq (Rand F p q sh) 0),
      (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
        hterm).afterProver x 0 pf ρ = false
```

The state is the FROZEN `G06R2.nativeState` (nothing is redefined here):
`afterVerifier x i Π ρ = [0 < i] ∧ (Sat(x, D_B Π₁) ∨ ∃ j < i, chainBad C j (Π_{≤j+1}, ρ_{≤j+1}))`,
`afterProver x i` the same expression on the `(i+1)`-string prefix.

Delivered (namespace `Zook.Char2.Capstone.I05`):
* §1 generic, ANY Review IOP and ANY `StateFunction`: `seq_one_eq_snoc`,
  `afterProver_zero_eq_false` (the first-message law of G04_prep, re-proved: it follows from the
  `empty` and `proverMoves` fields alone).
* §2 generic laws of the frozen `nativeState` (ANY `π`, `R`, `D`, `bad`, `hterm`): exact
  unfoldings, `true`-characterizations, `native_afterProver_snoc` (a prover move NEVER changes the
  state, for every index `i`, with no `i < rounds` premise: strictly stronger than `proverMoves`),
  `native_afterVerifier_snoc` (the challenge transition law: new state = valid first message OR old
  state OR the fresh bad event), monotonicity, and the conditional-event reduction.
* §3 the ACTUAL Zook.Char2 state (`π = mkIOP prover verifier`, `R = cs.Sat`, `D = D_B`,
  `bad = chainBad C`) for ANY claim family `C`, ANY code `b`, decoder, prover, verifier slot:
  `empty`, `proverMoves`, `afterProver_zero` (definitional), `afterProver_snoc`,
  `afterVerifier_snoc`, `full` (from the given `hterm`), and the KnowledgeSound integrand with the
  named extractor `E_B` on every glued continuation (`eb_glue`, `event_eq`).
* §4 the decoded first-word witness (I04 `db_agree`, R00 `W1w_viewOf`): under `C07.DC` and the
  level-0 `U`, `D_B Π₁ = (D1 (viewOf Π ρ)).elim 0 wpart` for EVERY prefix, so the state is stated in
  R00's vocabulary (`afterVerifier_eq_true_iff_D1`); unconditional at every RS bundle (`db_rs`).
* §5 R00's claim family `chain cs b verifier`: the generic `terminalLaw_of_chain` (G04_final,
  re-proved) and `terminalLaw_chain` give a CLOSED, hypothesis-free actual state `chainState`;
  `chainState_full` is its final rejection law.
* §6 the frozen target: `target : G06R2.I05.Target cs b decCol prover verifier C` (no hypotheses
  beyond the frozen binders, every `C`), `target_chain`.

No `sorry`, no `axiom`, no `native_decide`.
-/

open IOPContract
open Zook.Char2.Bsm2
open G06R2

namespace Zook.Char2.Capstone.I05

/-! ## 1. Generic: the first-message law holds in EVERY Review state function -/

section Generic
variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}

/-- every one-element sequence is the `snoc` of the empty sequence -/
theorem seq_one_eq_snoc {α : ℕ → Type} (s : Seq α 1) :
    s = Seq.snoc (fun j => Fin.elim0 j) (s ⟨0, Nat.zero_lt_one⟩) := by
  funext j
  fin_cases j
  simp [Seq.snoc, Fin.snoc]

/-- **First-message law** (G04_prep `afterProver_zero_eq_false`): in EVERY state function of
EVERY Review IOP with at least one round, the state right after the first prover message is
`false`, for every statement, every (malformed) first message and the empty challenge prefix.
It is forced by the structural fields `empty` and `proverMoves` alone. -/
theorem afterProver_zero_eq_false (π : IOP Stmt Wit Sym len Rand Coins) (S : π.StateFunction)
    (hk : 0 < π.rounds) (x : Stmt) (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0) :
    S.afterProver x 0 pf ρ = false := by
  rw [seq_one_eq_snoc pf]
  exact S.proverMoves x 0 _ ρ hk (S.empty x _ ρ) _

end Generic

/-! ## 2. Generic laws of the frozen `nativeState` -/

section Native
variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}
  (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
  (D : Stmt → ProofString Sym len 1 → Wit)
  (bad : (j : ℕ) → Stmt → Seq (ProofString Sym len) (j + 1) → Seq Rand (j + 1) → Bool)
  (hk : 0 < π.rounds) (hterm : TerminalLaw π R D bad hk)

theorem take_self {α : ℕ → Type} {n : ℕ} (s : Seq α n) (h : n ≤ n) : s.take n h = s := rfl

theorem take_take {α : ℕ → Type} {n m i : ℕ} (s : Seq α n) (hm : m ≤ n) (hi : i ≤ m) :
    (s.take m hm).take i hi = s.take i (hi.trans hm) := rfl

/-- `afterVerifier` of the frozen state, unfolded (definitional) -/
theorem native_afterVerifier_apply (x : Stmt) (i : ℕ) (pf : Seq (ProofString Sym len) i)
    (ρ : Seq Rand i) :
    (nativeState π R D bad hk hterm).afterVerifier x i pf ρ =
      if h : 0 < i then firstValid R D x pf h || badBefore bad x i pf ρ le_rfl le_rfl
      else false := rfl

/-- `afterProver` of the frozen state, unfolded (definitional) -/
theorem native_afterProver_apply (x : Stmt) (i : ℕ) (pf : Seq (ProofString Sym len) (i + 1))
    (ρ : Seq Rand i) :
    (nativeState π R D bad hk hterm).afterProver x i pf ρ =
      if _h : 0 < i then
        firstValid R D x pf (Nat.succ_pos i) || badBefore bad x i pf ρ (Nat.le_succ i) le_rfl
      else false := rfl

/-- the state after the verifier's `i`-th challenge is true iff `i > 0` and the decoded first
message is a valid witness or some bad event `j < i` occurred on the prefix -/
theorem native_afterVerifier_eq_true_iff (x : Stmt) (i : ℕ) (pf : Seq (ProofString Sym len) i)
    (ρ : Seq Rand i) :
    (nativeState π R D bad hk hterm).afterVerifier x i pf ρ = true ↔
      ∃ h : 0 < i, R x (D x (pf ⟨0, h⟩)) ∨
        ∃ j : Fin i, bad j.val x (pf.take (j.val + 1) j.isLt) (ρ.take (j.val + 1) j.isLt) = true := by
  rw [native_afterVerifier_apply]
  by_cases h : 0 < i
  · simp only [h, dite_true, Bool.or_eq_true, firstValid, badBefore, decide_eq_true_eq,
      exists_true_left]
  · simp [h]

/-- the state after the prover's `(i+1)`-st message is true iff `i > 0` and the decoded first
message is valid or some bad event `j < i` occurred (the new string is never looked at) -/
theorem native_afterProver_eq_true_iff (x : Stmt) (i : ℕ) (pf : Seq (ProofString Sym len) (i + 1))
    (ρ : Seq Rand i) :
    (nativeState π R D bad hk hterm).afterProver x i pf ρ = true ↔
      ∃ _ : 0 < i, R x (D x (pf ⟨0, Nat.succ_pos i⟩)) ∨
        ∃ j : Fin i, bad j.val x (pf.take (j.val + 1) (Nat.le_succ_of_le j.isLt))
          (ρ.take (j.val + 1) j.isLt) = true := by
  rw [native_afterProver_apply]
  by_cases h : 0 < i
  · simp only [h, dite_true, Bool.or_eq_true, firstValid, badBefore, decide_eq_true_eq,
      exists_true_left]
  · simp [h]

/-- index zero: the state after the first prover message is `false` (definitional) -/
theorem native_afterProver_zero (x : Stmt) (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0) :
    (nativeState π R D bad hk hterm).afterProver x 0 pf ρ = false := rfl

/-- index zero: the empty-transcript state is `false` (the `empty` field) -/
theorem native_afterVerifier_zero (x : Stmt) (pf : Seq (ProofString Sym len) 0) (ρ : Seq Rand 0) :
    (nativeState π R D bad hk hterm).afterVerifier x 0 pf ρ = false :=
  (nativeState π R D bad hk hterm).empty x pf ρ

/-- **Causality of prover moves** (strengthens `proverMoves`): appending ANY (malformed) string
leaves the state EXACTLY as it was, at EVERY index `i` (no `i < rounds` premise, both truth
values). -/
theorem native_afterProver_snoc (x : Stmt) (i : ℕ) (pf : Seq (ProofString Sym len) i)
    (ρ : Seq Rand i) (s : ProofString Sym len (i + 1)) :
    (nativeState π R D bad hk hterm).afterProver x i (pf.snoc s) ρ =
      (nativeState π R D bad hk hterm).afterVerifier x i pf ρ := by
  rw [native_afterProver_apply, native_afterVerifier_apply]
  by_cases h0 : 0 < i
  · have hfirst : firstValid R D x (pf.snoc s) (Nat.succ_pos i) = firstValid R D x pf h0 := by
      simp only [firstValid, snoc_apply_lt pf s ⟨0, Nat.succ_pos i⟩ h0]
    have hbad : badBefore bad x i (pf.snoc s) ρ (Nat.le_succ i) le_rfl =
        badBefore bad x i pf ρ le_rfl le_rfl := by
      unfold badBefore
      congr 1
      apply propext
      refine exists_congr fun j => ?_
      rw [take_snoc_of_le pf s (Nat.lt_of_lt_of_le j.isLt le_rfl)]
    simp only [h0, dite_true]
    rw [hfirst, hbad]
  · simp [h0]

/-- **Challenge transition law**: after the verifier's `(n+1)`-st challenge `r`, the state is
"decoded first message valid" OR the previous state OR the fresh bad event `bad n` on the full
`(n+1)`-prefix. Holds for every `n` (index zero included: there `afterProver x 0 = false`). -/
theorem native_afterVerifier_snoc (x : Stmt) (n : ℕ) (pf : Seq (ProofString Sym len) (n + 1))
    (ρ : Seq Rand n) (r : Rand (n + 1)) :
    (nativeState π R D bad hk hterm).afterVerifier x (n + 1) pf (ρ.snoc r) =
      ((decide (R x (D x (pf ⟨0, Nat.succ_pos n⟩))) ||
          (nativeState π R D bad hk hterm).afterProver x n pf ρ) ||
        bad n x pf (ρ.snoc r)) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, native_afterVerifier_eq_true_iff,
    native_afterProver_eq_true_iff]
  constructor
  · rintro ⟨_, hR | ⟨j, hj⟩⟩
    · exact Or.inl (Or.inl hR)
    · induction j using Fin.lastCases with
      | last => exact Or.inr hj
      | cast j =>
        refine Or.inl (Or.inr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt, Or.inr ⟨j, ?_⟩⟩)
        have hρ : (ρ.snoc r).take (j.val + 1) (Fin.castSucc j).isLt = ρ.take (j.val + 1) j.isLt :=
          take_snoc_of_le ρ r j.isLt
        simpa [hρ] using hj
  · rintro ((hR | ⟨_, hR | ⟨j, hj⟩⟩) | hb)
    · exact ⟨Nat.succ_pos n, Or.inl hR⟩
    · exact ⟨Nat.succ_pos n, Or.inl hR⟩
    · refine ⟨Nat.succ_pos n, Or.inr ⟨Fin.castSucc j, ?_⟩⟩
      have hρ : (ρ.snoc r).take (j.val + 1) (Fin.castSucc j).isLt = ρ.take (j.val + 1) j.isLt :=
        take_snoc_of_le ρ r j.isLt
      simpa [hρ] using hj
    · exact ⟨Nat.succ_pos n, Or.inr ⟨Fin.last n, hb⟩⟩

/-- monotonicity: a true state stays true across a verifier challenge -/
theorem native_afterVerifier_snoc_of_afterProver (x : Stmt) (n : ℕ)
    (pf : Seq (ProofString Sym len) (n + 1)) (ρ : Seq Rand n) (r : Rand (n + 1))
    (h : (nativeState π R D bad hk hterm).afterProver x n pf ρ = true) :
    (nativeState π R D bad hk hterm).afterVerifier x (n + 1) pf (ρ.snoc r) = true := by
  rw [native_afterVerifier_snoc, h]
  simp

/-- **Conditional-event reduction**: on the conditioning event (previous state `false`), the
KnowledgeSound integrand "invalid decoded witness AND state flips" is exactly "invalid decoded
witness AND the fresh bad event `bad n`". -/
theorem native_event_eq (x : Stmt) (n : ℕ) (pf : Seq (ProofString Sym len) (n + 1))
    (ρ : Seq Rand n) (r : Rand (n + 1)) :
    ((!decide (R x (D x (pf ⟨0, Nat.succ_pos n⟩))) &&
        (nativeState π R D bad hk hterm).afterVerifier x (n + 1) pf (ρ.snoc r)) &&
      !(nativeState π R D bad hk hterm).afterProver x n pf ρ) =
    ((!decide (R x (D x (pf ⟨0, Nat.succ_pos n⟩))) && bad n x pf (ρ.snoc r)) &&
      !(nativeState π R D bad hk hterm).afterProver x n pf ρ) := by
  rw [native_afterVerifier_snoc]
  generalize decide (R x (D x (pf ⟨0, Nat.succ_pos n⟩))) = a
  generalize (nativeState π R D bad hk hterm).afterProver x n pf ρ = b
  generalize bad n x pf (ρ.snoc r) = c
  cases a <;> cases b <;> cases c <;> rfl

end Native

/-! ## 3. The ACTUAL Zook.Char2 state: `π = mkIOP prover verifier`, `R = cs.Sat`, `D = D_B`,
`bad = chainBad C` -/

section Actual
variable {F : Type} [Field F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
  (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
  (verifier : QueryFn F p q sh) (C : ClaimFamily F p q sh)
  (hterm : TerminalLaw (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C)
    (roundsOf_pos p q sh))

/-- **`empty`** for the actual state: `false` on the empty transcript, for every statement -/
theorem empty (x : Fin p → F) (pf : Seq (ProofString (fun _ => F) (len p q sh)) 0)
    (ρ : Seq (Rand F p q sh) 0) :
    (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
      hterm).afterVerifier x 0 pf ρ = false :=
  (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
      hterm).empty x pf ρ

/-- **`proverMoves`** for the actual state, exactly the Review field: a prover move keeps a
`false` state `false`, for every prefix and every (malformed) next string -/
theorem proverMoves (x : Fin p → F) (i : ℕ) (pf : Seq (ProofString (fun _ => F) (len p q sh)) i)
    (ρ : Seq (Rand F p q sh) i) (hi : i < (mkIOP prover verifier).rounds)
    (h : (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C)
      (roundsOf_pos p q sh) hterm).afterVerifier x i pf ρ = false)
    (s : ProofString (fun _ => F) (len p q sh) (i + 1)) :
    (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
      hterm).afterProver x i (pf.snoc s) ρ = false :=
  (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
      hterm).proverMoves x i pf ρ hi h s

/-- **first-message law** for the actual state (definitional: the `else false` branch) -/
theorem afterProver_zero (x : Fin p → F) (pf : Seq (ProofString (fun _ => F) (len p q sh)) 1)
    (ρ : Seq (Rand F p q sh) 0) :
    (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
      hterm).afterProver x 0 pf ρ = false := rfl

/-- causality: a prover move never changes the actual state (every index, every string) -/
theorem afterProver_snoc (x : Fin p → F) (i : ℕ)
    (pf : Seq (ProofString (fun _ => F) (len p q sh)) i) (ρ : Seq (Rand F p q sh) i)
    (s : ProofString (fun _ => F) (len p q sh) (i + 1)) :
    (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
      hterm).afterProver x i (pf.snoc s) ρ =
    (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
      hterm).afterVerifier x i pf ρ :=
  native_afterProver_snoc _ _ _ _ _ _ x i pf ρ s

/-- the actual state, characterized: `[0 < i] ∧ (Sat(x, D_B Π₁) ∨ ∃ j < i, chainBad C j)` -/
theorem afterVerifier_eq_true_iff (x : Fin p → F) (i : ℕ)
    (pf : Seq (ProofString (fun _ => F) (len p q sh)) i) (ρ : Seq (Rand F p q sh) i) :
    (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
      hterm).afterVerifier x i pf ρ = true ↔
      ∃ h : 0 < i, cs.Sat x (DB b decCol x (pf ⟨0, h⟩)) ∨
        ∃ j : Fin i, chainBad C j.val x (pf.take (j.val + 1) j.isLt) (ρ.take (j.val + 1) j.isLt) =
          true :=
  native_afterVerifier_eq_true_iff _ _ _ _ _ _ x i pf ρ

/-- the actual state after a prover message, characterized -/
theorem afterProver_eq_true_iff (x : Fin p → F) (i : ℕ)
    (pf : Seq (ProofString (fun _ => F) (len p q sh)) (i + 1)) (ρ : Seq (Rand F p q sh) i) :
    (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
      hterm).afterProver x i pf ρ = true ↔
      ∃ _ : 0 < i, cs.Sat x (DB b decCol x (pf ⟨0, Nat.succ_pos i⟩)) ∨
        ∃ j : Fin i, chainBad C j.val x (pf.take (j.val + 1) (Nat.le_succ_of_le j.isLt))
          (ρ.take (j.val + 1) j.isLt) = true :=
  native_afterProver_eq_true_iff _ _ _ _ _ _ x i pf ρ

/-- the actual challenge transition law -/
theorem afterVerifier_snoc (x : Fin p → F) (n : ℕ)
    (pf : Seq (ProofString (fun _ => F) (len p q sh)) (n + 1)) (ρ : Seq (Rand F p q sh) n)
    (r : Rand F p q sh (n + 1)) :
    (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
      hterm).afterVerifier x (n + 1) pf (ρ.snoc r) =
      ((decide (cs.Sat x (DB b decCol x (pf ⟨0, Nat.succ_pos n⟩))) ||
          (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C)
            (roundsOf_pos p q sh) hterm).afterProver x n pf ρ) ||
        chainBad C n x pf (ρ.snoc r)) :=
  native_afterVerifier_snoc _ _ _ _ _ _ x n pf ρ r

/-- **`full`** for the actual state, from the given terminal law `hterm` (S05's content) -/
theorem full (x : Fin p → F) (pf : Proofs F p q sh) (ρ : Chals F p q sh)
    (h : (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C)
      (roundsOf_pos p q sh) hterm).afterVerifier x (roundsOf p q sh) pf ρ = false) :
    (mkIOP prover verifier).decision x pf ρ = false :=
  (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
      hterm).full x pf ρ h

/-- the named extractor `E_B` on ANY glued transcript (malicious prefix `pf` of `n+1` strings, ANY
adaptive continuation `rest`, any statement, any coin) is `D_B` of the prefix's first string -/
theorem eb_glue (x x' : Fin p → F) (n : ℕ) (pf : Seq (ProofString (fun _ => F) (len p q sh)) (n + 1))
    (rest : (j : Fin (mkIOP prover verifier).rounds) → n + 1 ≤ j.val →
      ProofString (fun _ => F) (len p q sh) (j.val + 1)) (c : Unit) :
    EB b decCol prover verifier x (pf.glue rest) c = DB b decCol x' (pf ⟨0, Nat.succ_pos n⟩) := by
  show DB b decCol x ((pf.glue rest) ⟨0, roundsOf_pos p q sh⟩) = _
  rw [glue_apply_lt pf rest ⟨0, roundsOf_pos p q sh⟩ (Nat.succ_pos n)]
  rfl

/-- **the exact KnowledgeSound integrand** (`event && cond` of `KnowledgeSoundWith` for `E_B` and
the actual state), for every prefix, every continuation and every challenge: it is "invalid decoded
witness AND fresh chain bad event `chainBad C n`" on the conditioning event -/
theorem event_eq (x : Fin p → F) (n : ℕ)
    (pf : Seq (ProofString (fun _ => F) (len p q sh)) (n + 1)) (ρ : Seq (Rand F p q sh) n)
    (r : Rand F p q sh (n + 1))
    (rest : (j : Fin (mkIOP prover verifier).rounds) → n + 1 ≤ j.val →
      ProofString (fun _ => F) (len p q sh) (j.val + 1)) (c : Unit) :
    ((!decide (cs.Sat x (EB b decCol prover verifier x (pf.glue rest) c)) &&
        (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C)
          (roundsOf_pos p q sh) hterm).afterVerifier x (n + 1) pf (ρ.snoc r)) &&
      !(nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C)
          (roundsOf_pos p q sh) hterm).afterProver x n pf ρ) =
    ((!decide (cs.Sat x (DB b decCol x (pf ⟨0, Nat.succ_pos n⟩))) && chainBad C n x pf (ρ.snoc r)) &&
      !(nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C)
          (roundsOf_pos p q sh) hterm).afterProver x n pf ρ) := by
  rw [eb_glue b decCol prover verifier x x n pf rest c]
  exact native_event_eq _ _ _ _ _ _ x n pf ρ r

end Actual

/-! ## 4. The decoded first-word witness (I04 `db_agree`, R00 `D1`) -/

section Decoded
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- for EVERY nonempty prefix, `D_B Π₁` is the `wpart` of R00's analysis decoding `D1` of the
prefix's view (DC + level-0 U; the SAME `D1` every claim of `R00.chain` uses) -/
theorem db_eq_D1 (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K)
    (hDC : C07.DC b sh.level0.n sh.level0.K sh.level0.rad decCol) (hU : (levelCode b sh.level0).U)
    (x : Fin p → F) {j : ℕ} (pf : Seq (ProofString (fun _ => F) (len p q sh)) j)
    (ρ : Seq (Rand F p q sh) j) (hj : 0 < j) :
    DB b decCol x (pf ⟨0, hj⟩) = (R00.D1 (R00.viewOf pf ρ) b).elim 0 (wpart sh.level0 q) := by
  rw [Zook.Char2.Capstone.I04.db_agree b decCol hDC hU x, R00.D1, R00.W1w_viewOf pf ρ hj]

/-- the actual state in R00's vocabulary: `[0 < i] ∧ (Sat(x, wpart D1) ∨ ∃ j < i, chainBad C j)` -/
theorem afterVerifier_eq_true_iff_D1 (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K)
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) (C : ClaimFamily F p q sh)
    (hterm : TerminalLaw (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C)
      (roundsOf_pos p q sh))
    (hDC : C07.DC b sh.level0.n sh.level0.K sh.level0.rad decCol) (hU : (levelCode b sh.level0).U)
    (x : Fin p → F) (i : ℕ) (pf : Seq (ProofString (fun _ => F) (len p q sh)) i)
    (ρ : Seq (Rand F p q sh) i) :
    (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
      hterm).afterVerifier x i pf ρ = true ↔
      0 < i ∧ (cs.Sat x ((R00.D1 (R00.viewOf pf ρ) b).elim 0 (wpart sh.level0 q)) ∨
        ∃ j : Fin i, chainBad C j.val x (pf.take (j.val + 1) j.isLt) (ρ.take (j.val + 1) j.isLt) =
          true) := by
  rw [afterVerifier_eq_true_iff]
  constructor
  · rintro ⟨h, hs⟩
    exact ⟨h, by rwa [← db_eq_D1 b decCol hDC hU x pf ρ h]⟩
  · rintro ⟨h, hs⟩
    exact ⟨h, by rwa [db_eq_D1 b decCol hDC hU x pf ρ h]⟩

end Decoded

section RS
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- at EVERY RS bundle with the C07 decoder slot `decColRS P`, unconditionally: `D_B` is the
analysis decoding of the first word (DC := `C07.c07_target`, U := `I04.level0_u_rs`) -/
theorem db_rs (P : RSParams F p q) (x : Fin p → F) (s : ProofString (fun _ => F) (len p q P.shape) 1) :
    DB P.toParams.code (C07.decColRS P) x s =
      (decSpec P.toParams.code P.shape.level0.n P.shape.level0.K P.shape.level0.m
        P.shape.level0.rad (firstWordOf s)).elim 0 (wpart P.shape.level0 q) :=
  Zook.Char2.Capstone.I04.db_agree P.toParams.code (C07.decColRS P) (C07.c07_target P)
    (Zook.Char2.Capstone.I04.level0_u_rs P) x s

end RS

/-! ## 5. R00's claim family: a closed, hypothesis-free actual state -/

section Chain
variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}

open Classical in
/-- **Terminal law of a claim chain** (G04_final `terminalLaw_of_chain`, re-proved; no protocol
input): if the last claim is the decision bit, acceptance forces a chain bad event (at the first
index whose claim is true). -/
theorem terminalLaw_of_chain (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop)
    [∀ x w, Decidable (R x w)] (D : Stmt → ProofString Sym len 1 → Wit) (hk : 0 < π.rounds)
    (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool)
    (hlast : ∀ x pf ρ, C π.rounds x pf ρ = π.decision x pf ρ) :
    TerminalLaw π R D (chainBad C) hk := by
  intro x pf ρ hacc
  right
  let P : ℕ → Prop := fun i => ∃ h : i ≤ π.rounds, 1 ≤ i ∧ C i x (pf.take i h) (ρ.take i h) = true
  have hP : ∃ i, P i := ⟨π.rounds, le_rfl, hk, by rw [take_self, take_self, hlast]; exact hacc⟩
  obtain ⟨i, hPi, hmin⟩ : ∃ i, P i ∧ ∀ i' < i, ¬ P i' :=
    ⟨Nat.find hP, Nat.find_spec hP, fun i' h => Nat.find_min hP h⟩
  obtain ⟨hle, h1, hC⟩ := hPi
  rcases i with _ | _ | j
  · omega
  · exact ⟨⟨0, hk⟩, hC⟩
  · have hjk : j + 1 < π.rounds := by omega
    refine ⟨⟨j + 1, hjk⟩, ?_⟩
    have hprev : C (j + 1) x (pf.take (j + 1) (by omega)) (ρ.take (j + 1) (by omega)) = false := by
      have := hmin (j + 1) (by omega)
      simp only [P, not_exists, not_and] at this
      simpa using this (by omega) (by omega)
    simp only [chainBad, take_take, hprev, Bool.not_false, Bool.true_and]
    exact hC

end Chain

section ChainState
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- the terminal law for R00's claim family `chain cs b verifier`, for EVERY prover/verifier slot,
code and decoder (from `R00.chain_last`) -/
theorem terminalLaw_chain [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) :
    TerminalLaw (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad (R00.chain cs b verifier))
      (roundsOf_pos p q sh) :=
  terminalLaw_of_chain _ _ _ _ _ (R00.chain_last cs b prover verifier)

/-- **the actual Review state for R00's claim family**: the frozen `nativeState` at the frozen
slots, with its terminal law discharged (no hypothesis) -/
noncomputable def chainState [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) : (mkIOP prover verifier).StateFunction :=
  nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad (R00.chain cs b verifier))
    (roundsOf_pos p q sh) (terminalLaw_chain cs b decCol prover verifier)

/-- `chainState` is literally the frozen `nativeState` at R00's family -/
theorem chainState_def [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) :
    chainState cs b decCol prover verifier =
      nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad (R00.chain cs b verifier))
        (roundsOf_pos p q sh) (terminalLaw_chain cs b decCol prover verifier) := rfl

/-- final rejection law of `chainState`: a `false` final state forces the actual decision bit to
reject (every statement, every malformed transcript) -/
theorem chainState_full [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) (x : Fin p → F) (pf : Proofs F p q sh) (ρ : Chals F p q sh)
    (h : (chainState cs b decCol prover verifier).afterVerifier x (roundsOf p q sh) pf ρ = false) :
    (mkIOP prover verifier).decision x pf ρ = false :=
  (chainState cs b decCol prover verifier).full x pf ρ h

/-- first-message law of `chainState` -/
theorem chainState_afterProver_zero [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) (x : Fin p → F)
    (pf : Seq (ProofString (fun _ => F) (len p q sh)) 1) (ρ : Seq (Rand F p q sh) 0) :
    (chainState cs b decCol prover verifier).afterProver x 0 pf ρ = false := rfl

end ChainState

/-! ## 6. The frozen target -/

section Target
variable {F : Type} [Field F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- **I05** (frozen `G06R2.I05.Target`, rev 6): for EVERY constraint system, code, decoder,
prover/verifier slot and claim family, and every terminal law, the actual Review state is `false`
right after the first prover message, for every statement and every (malformed) first string.
Proved through the generic first-message law, i.e. from the state's structural fields `empty` and
`proverMoves` (not merely from the `else false` branch; `afterProver_zero` is the rfl proof). -/
theorem target [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) (C : ClaimFamily F p q sh) :
    G06R2.I05.Target cs b decCol prover verifier C :=
  fun hterm x pf ρ =>
    afterProver_zero_eq_false (mkIOP prover verifier)
      (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
        hterm)
      (roundsOf_pos p q sh) x pf ρ

/-- the frozen target at R00's claim family (the hypothesis `hterm` is satisfiable there:
`terminalLaw_chain`, so the target is not vacuous) -/
theorem target_chain [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) :
    G06R2.I05.Target cs b decCol prover verifier (R00.chain cs b verifier) :=
  target cs b decCol prover verifier _

end Target

end Zook.Char2.Capstone.I05
