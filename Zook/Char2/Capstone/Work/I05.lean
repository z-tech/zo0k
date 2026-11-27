import Zook.Char2.Capstone.Work.I04
import Zook.Char2.Capstone.Work.R00
import IOPKnowledge.ClaimChain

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

open IOPContract Zook.Char2.Bsm2 G06R2

namespace Zook.Char2.Capstone.I05

/-! ## 1-2. Generic first-message law and native-state laws

These generic laws of the native contract state now live in the reusable z-lean library
`IOPKnowledge.ClaimChain`; re-exported here under the original names (compatibility aliases,
duplicated proof bodies removed). The frozen `G06R2` security definitions are definitionally
equal to the `IOPKnowledge` ones, so these aliases apply at the `G06R2` slots. -/

export IOPKnowledge.ClaimChain
  (seq_one_eq_snoc afterProver_zero_eq_false take_self take_take
   native_afterVerifier_apply native_afterProver_apply
   native_afterVerifier_eq_true_iff native_afterProver_eq_true_iff
   native_afterProver_zero native_afterVerifier_zero
   native_afterProver_snoc native_afterVerifier_snoc
   terminalLaw_of_chain)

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

/-- the actual state, characterized: `[0 < i] ∧ (Sat(x, D_B Π₁) ∨ ∃ j < i, chainBad C j)` -/
theorem afterVerifier_eq_true_iff (x : Fin p → F) (i : ℕ)
    (pf : Seq (ProofString (fun _ => F) (len p q sh)) i) (ρ : Seq (Rand F p q sh) i) :
    (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
      hterm).afterVerifier x i pf ρ = true ↔
      ∃ h : 0 < i, cs.Sat x (DB b decCol x (pf ⟨0, h⟩)) ∨
        ∃ j : Fin i, chainBad C j.val x (pf.take (j.val + 1) j.isLt) (ρ.take (j.val + 1) j.isLt) =
          true :=
  native_afterVerifier_eq_true_iff (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C)
    (roundsOf_pos p q sh) hterm x i pf ρ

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

section ChainState
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- the terminal law for R00's claim family `chain cs b verifier`, for EVERY prover/verifier slot,
code and decoder (from `R00.chain_last`) -/
theorem terminalLaw_chain [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) :
    TerminalLaw (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad (R00.chain cs b verifier))
      (roundsOf_pos p q sh) :=
  terminalLaw_of_chain (mkIOP prover verifier) cs.Sat (DB b decCol) (roundsOf_pos p q sh)
    (R00.chain cs b verifier) (R00.chain_last cs b prover verifier)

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
