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
* §1–2 generic laws of the frozen `nativeState` (ANY Review IOP and ANY `π`, `R`, `D`, `bad`,
  `hterm`), now in z-lean `IOPKnowledge.ClaimChain` and re-exported under the original names:
  `seq_one_eq_snoc`, `afterProver_zero_eq_false` (the first-message law), exact unfoldings and
  `true`-characterizations, `native_afterProver_snoc` (a prover move NEVER changes the state, for
  every index `i`, with no `i < rounds` premise), `native_afterVerifier_snoc` (the challenge
  transition law: new state = valid first message OR old state OR the fresh bad event), and the
  generic `terminalLaw_of_chain` (G04_final).
* §5 R00's claim family `chain cs b verifier`: `terminalLaw_chain`, its terminal law for EVERY
  prover/verifier slot, code and decoder, so the actual state needs no further hypothesis.

The frozen `I05.Target` itself is not proved in this file.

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

end ChainState


end Zook.Char2.Capstone.I05
