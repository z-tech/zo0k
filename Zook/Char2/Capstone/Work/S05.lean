import Zook.Char2.Capstone.Work.I05
import Zook.Char2.Capstone.Work.P01
import Zook.Char2.Capstone.Work.R09

/-!
# S05 — a final `false` state forces rejection (the terminal law `full`)

Frozen target (read-only, `Zook.Char2/Capstone/TargetsRev2.lean`, rev 6):

```
def S05.Target [CharP F 2] (cs : ConstraintSystem F p q) {sh : Shape} (b : CodeFam F)
    (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) (C : ClaimFamily F p q sh) : Prop :=
  TerminalLaw (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
```

i.e. for EVERY statement `x`, EVERY (malformed) transcript `Π` and EVERY challenge string `ρ`:
`decision x Π ρ = true → Sat(x, D_B Π₁) ∨ ∃ j < k, chainBad C j (Π_{≤j+1}, ρ_{≤j+1})`.

**The frozen statement is FALSE for an arbitrary claim family `C`** (§4, Lean-checked):
`C ≡ false` makes every `chainBad C j` false, and an always-accepting verifier on an unsatisfiable
statement then violates the terminal law (`target_false_of_unsat`, concretely over `ZMod 2` with
`p = q = 1` at EVERY shape, code, decoder and prover: `not_target_const_false`,
`exists_not_target`). The slot `C` is the claim chain of R00, whose leaf form `R00.Last` (last
claim = decision bit) is the hypothesis G06.md §S05 lists for this card. Delivered:

* §1 `target_of_last` — the REPAIRED frozen form: `R00.Last prover verifier C → S05.Target … C`
  for EVERY field, shape, code, decoder, prover, verifier and `C` (G04_final
  `terminalLaw_of_chain`, re-proved in I05). `R00.Last` is a definitional/structural fact about the
  claim chain (its last member IS the decision bit), not a security conclusion.
* §2 `target` — the target CLOSED at `C := R00.chain cs b verifier` (I05 `terminalLaw_chain` via
  `R00.chain_last`), no hypothesis beyond the frozen binders (plus `[Fintype F]`, needed only to
  FORM `R00.chain`); `target_eq_of_last` shows it is `target_of_last` at R00's chain.
* §3 consequences: `full` / `full_chain` (a final `false` state forces the ACTUAL decision bit to
  reject), relation recovery for the named extractor `E_B` (`accept_EB`), in the ORIGINAL
  public-input R1CS form with the extracted witness a `wpart` of a decoded `W1` matrix
  (`accept_original`, R09 `sat_iff_original`, `EB_eq_wpart`), and the P01 verifier slot
  (`target_P01`, `accept_decisionCore`: an accepting SPEC §7.2 decision core).
* §4 the counterexample for an arbitrary `C`.

No `sorry`, no `axiom`, no `native_decide`.
-/

open IOPContract
open Zook.Char2.Bsm2
open G06R2

namespace Zook.Char2.Capstone.S05

/-! ## 1. The repaired form: `R00.Last` is the only premise -/

section Last
variable {F : Type} [Field F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- **S05, repaired frozen form**: if the claim family's last member is the decision bit
(`R00.Last`), acceptance forces a valid decoded first message or a chain bad event. EVERY field,
shape, code `b`, decoder, prover and verifier slot; malformed transcripts included. -/
theorem target_of_last [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) (C : ClaimFamily F p q sh)
    (hlast : G06R2.R00.Last prover verifier C) :
    G06R2.S05.Target cs b decCol prover verifier C :=
  Zook.Char2.Capstone.I05.terminalLaw_of_chain (mkIOP prover verifier) cs.Sat (DB b decCol)
    (roundsOf_pos p q sh) C hlast

/-- **final rejection law** for ANY claim family satisfying `R00.Last`: if the frozen native state
built from the S05 terminal law is `false` after the last verifier move, the ACTUAL decision bit
rejects (every statement, every malformed transcript, every challenge string). -/
theorem full [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) (C : ClaimFamily F p q sh)
    (hlast : G06R2.R00.Last prover verifier C) (x : Fin p → F) (pf : Proofs F p q sh)
    (ρ : Chals F p q sh)
    (h : (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C)
      (roundsOf_pos p q sh) (target_of_last cs b decCol prover verifier C hlast)).afterVerifier
        x (roundsOf p q sh) pf ρ = false) :
    (mkIOP prover verifier).decision x pf ρ = false :=
  (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
    (target_of_last cs b decCol prover verifier C hlast)).full x pf ρ h

end Last

/-! ## 2. The target closed at R00's claim chain -/

section Chain
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- **S05 at `C := R00.chain cs b verifier`** — every prover/verifier slot, code, decoder and shape;
no hypothesis (I05 `terminalLaw_chain`, from `R00.chain_last`). -/
theorem target [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) :
    G06R2.S05.Target cs b decCol prover verifier (Zook.Char2.Capstone.R00.chain cs b verifier) :=
  Zook.Char2.Capstone.I05.terminalLaw_chain cs b decCol prover verifier

/-- `target` is the repaired form at R00's chain with `R00.Last := R00.chain_last` -/
theorem target_eq_of_last [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) :
    target cs b decCol prover verifier =
      target_of_last cs b decCol prover verifier (Zook.Char2.Capstone.R00.chain cs b verifier)
        (Zook.Char2.Capstone.R00.chain_last cs b prover verifier) := rfl

/-! ## 3. Consequences: final rejection law and relation recovery -/

/-- the final rejection law of I05's closed state `chainState` (built from `target`) -/
theorem full_chain [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) (x : Fin p → F) (pf : Proofs F p q sh) (ρ : Chals F p q sh)
    (h : (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol)
      (chainBad (Zook.Char2.Capstone.R00.chain cs b verifier)) (roundsOf_pos p q sh)
      (target cs b decCol prover verifier)).afterVerifier x (roundsOf p q sh) pf ρ = false) :
    (mkIOP prover verifier).decision x pf ρ = false :=
  Zook.Char2.Capstone.I05.chainState_full cs b decCol prover verifier x pf ρ h

/-- **relation recovery for the named extractor** `E_B` (reads only `Π₁`, coin `Unit`): an
accepting transcript (arbitrary, possibly malformed) has a satisfying extracted witness for the
FIXED statement `x`, or a bad event of R00's chain. -/
theorem accept_EB [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) (x : Fin p → F) (pf : Proofs F p q sh) (ρ : Chals F p q sh)
    (hacc : (mkIOP prover verifier).decision x pf ρ = true) :
    cs.Sat x (EB b decCol prover verifier x pf ()) ∨
      ∃ j : Fin (roundsOf p q sh), chainBad (Zook.Char2.Capstone.R00.chain cs b verifier) j.val x
        (pf.take (j.val + 1) j.isLt) (ρ.take (j.val + 1) j.isLt) = true :=
  target cs b decCol prover verifier x pf ρ hacc

/-- **relation recovery in the ORIGINAL public-input R1CS form**: on acceptance, either the
extracted witness is `wpart` of some decoded (possibly malicious) `W1` matrix `V` and satisfies
every row `(A z)_i (B z)_i = (C z)_i` of `z = (x, w)` with the public block literally `x`, or R00's
chain has a bad event. -/
theorem accept_original [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) (x : Fin p → F) (pf : Proofs F p q sh) (ρ : Chals F p q sh)
    (hacc : (mkIOP prover verifier).decision x pf ρ = true) :
    (∃ V : Fin sh.level0.m → Fin sh.level0.K → F,
        EB b decCol prover verifier x pf () = wpart sh.level0 q V ∧
        ∀ i : Fin p ⊕ Fin q,
          (cs.A.mulVec (Sum.elim x (EB b decCol prover verifier x pf ()))) i *
              (cs.B.mulVec (Sum.elim x (EB b decCol prover verifier x pf ()))) i =
            (cs.C.mulVec (Sum.elim x (EB b decCol prover verifier x pf ()))) i) ∨
      ∃ j : Fin (roundsOf p q sh), chainBad (Zook.Char2.Capstone.R00.chain cs b verifier) j.val x
        (pf.take (j.val + 1) j.isLt) (ρ.take (j.val + 1) j.isLt) = true := by
  rcases accept_EB cs b decCol prover verifier x pf ρ hacc with hs | hb
  · obtain ⟨V, hV⟩ := Zook.Char2.Capstone.R09.EB_eq_wpart b decCol prover verifier x pf ()
    exact Or.inl ⟨V, hV, (Zook.Char2.Capstone.R09.sat_iff_original cs x _).1 hs⟩
  · exact Or.inr hb

/-- S05 at the P01 verifier slot `V^sm = P01.verifier b cs` (every prover) -/
theorem target_P01 [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh) :
    G06R2.S05.Target cs b decCol prover (Zook.Char2.Capstone.P01.verifier b cs)
      (Zook.Char2.Capstone.R00.chain cs b (Zook.Char2.Capstone.P01.verifier b cs)) :=
  target cs b decCol prover _

/-- an accepting SPEC §7.2 decision core (P01 `decisionCore`, recomputed on ARBITRARY strings)
forces a satisfying decoded first message or a bad event of R00's chain -/
theorem accept_decisionCore [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (x : Fin p → F) (pf : Proofs F p q sh) (ρ : Chals F p q sh)
    (hacc : Zook.Char2.Capstone.P01.decisionCore b cs x pf ρ = true) :
    cs.Sat x (DB b decCol x (pf ⟨0, roundsOf_pos p q sh⟩)) ∨
      ∃ j : Fin (roundsOf p q sh),
        chainBad (Zook.Char2.Capstone.R00.chain cs b (Zook.Char2.Capstone.P01.verifier b cs)) j.val x
          (pf.take (j.val + 1) j.isLt) (ρ.take (j.val + 1) j.isLt) = true :=
  target_P01 cs b decCol prover x pf ρ
    ((Zook.Char2.Capstone.P01.decision_eq_decisionCore b cs prover x pf ρ).trans hacc)

end Chain

/-! ## 4. The frozen target is FALSE for an arbitrary claim family -/

section Counter
variable {F : Type} [Field F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- the always-accepting verifier slot -/
def acceptAll : QueryFn F p q sh := fun _ _ => .done true

/-- the constant-`false` claim family -/
def constFalse : ClaimFamily F p q sh := fun _ _ _ _ => false

omit [Field F] [DecidableEq F] in
theorem chainBad_constFalse (j : ℕ) (x : Fin p → F)
    (pf : Seq (ProofString (fun _ => F) (len p q sh)) (j + 1)) (ρ : Seq (Rand F p q sh) (j + 1)) :
    chainBad (constFalse (F := F) (p := p) (q := q) (sh := sh)) j x pf ρ = false := by
  cases j <;> rfl

/-- **counterexample schema**: whenever some statement `x` is unsatisfiable, `S05.Target` FAILS
for the always-accepting verifier and `C ≡ false` (every shape, code, decoder, prover). -/
theorem target_false_of_unsat [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (x : Fin p → F) (hx : ∀ w, ¬ cs.Sat x w) :
    ¬ G06R2.S05.Target cs b decCol prover acceptAll constFalse := by
  intro h
  have hacc : (mkIOP (sh := sh) prover acceptAll).decision x (fun _ _ => 0)
      (fun _ => Classical.ofNonempty) = true := rfl
  rcases h x _ _ hacc with hs | ⟨j, hj⟩
  · exact hx _ hs
  · rw [chainBad_constFalse] at hj
    exact Bool.false_ne_true hj

/-- a small unsatisfiable R1CS over `ZMod 2`, `p = q = 1`: the single nontrivial row reads
`0 · 0 = x₀`, so `x = 1` has no witness -/
def unsatCS : Zook.Char2.Capstone.Generic.ConstraintSystem (ZMod 2) 1 1 where
  A := 0
  B := 0
  C := Matrix.of fun _ j => if j = Sum.inl 0 then 1 else 0

theorem unsatCS_unsat (w : Fin 1 → ZMod 2) : ¬ unsatCS.Sat (fun _ => 1) w := by
  intro h
  have h0 := h (Sum.inl 0)
  simp [unsatCS, Matrix.mulVec, dotProduct] at h0

end Counter

/-- **concrete control**: over `GF(2) = ZMod 2` with `p = q = 1`, at EVERY shape, code, decoder
and prover, the frozen `S05.Target` fails for `C ≡ false` and the always-accepting verifier. -/
theorem not_target_const_false {sh : Shape} (b : CodeFam (ZMod 2))
    (decCol : ColDecoder (ZMod 2) sh.level0.n sh.level0.K) (prover : ProverFn (ZMod 2) 1 1 sh) :
    ¬ G06R2.S05.Target unsatCS b decCol prover acceptAll constFalse :=
  target_false_of_unsat unsatCS b decCol prover (fun _ => 1) unsatCS_unsat

/-- hence the frozen target cannot be proved for an arbitrary claim family (`∀ C` is false), while
it holds at R00's chain for the SAME slots (`target`) -/
theorem exists_not_target (sh : Shape) (b : CodeFam (ZMod 2))
    (decCol : ColDecoder (ZMod 2) sh.level0.n sh.level0.K) (prover : ProverFn (ZMod 2) 1 1 sh) :
    (∃ C : ClaimFamily (ZMod 2) 1 1 sh,
        ¬ G06R2.S05.Target unsatCS b decCol prover acceptAll C) ∧
      G06R2.S05.Target unsatCS b decCol prover acceptAll
        (Zook.Char2.Capstone.R00.chain unsatCS b acceptAll) :=
  ⟨⟨constFalse, not_target_const_false b decCol prover⟩, target unsatCS b decCol prover acceptAll⟩

end Zook.Char2.Capstone.S05
