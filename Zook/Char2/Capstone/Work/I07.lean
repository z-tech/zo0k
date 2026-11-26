import Zook.Char2.Capstone.Work.I05
import Zook.Char2.Capstone.Work.I06
import Zook.Char2.Capstone.Work.P05

/-!
# I07 — transfer the stage certificates to the Review conditional bounds (named extractor)

Task I07 ("Transfer stage certificates to conditional Review bounds"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 7 (namespace `G06R2`). The frozen target is fully generic:

```
def I07.Target : Prop :=
  ∀ (Stmt Wit Coins : Type) (Sym : ℕ → Type) (len : ℕ → ℕ) (Rand : ℕ → Type)
    [∀ j, Fintype (Rand j)] (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop)
    [∀ x w, Decidable (R x w)] (D : Stmt → ProofString Sym len 1 → Wit) (hk : 0 < π.rounds)
    (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool) (κ : ℕ → Stmt → ℚ),
    (∀ x pf ρ, C π.rounds x pf ρ = π.decision x pf ρ) →                         -- last claim
    (∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x) →                                     -- ledger ≥ 0
    (∀ x pf ρ, ¬ R x (D x (pf ⟨0, _⟩)) → prob (fun r => C 1 x pf (ρ.snoc r)) ≤ κ 1 x) → -- round 1
    (∀ x n, n + 1 < π.rounds → ∀ pf ρ, C (n + 1) x (pf.take (n + 1) _) ρ = false →
        prob (fun r => C (n + 2) x pf (ρ.snoc r)) ≤ κ (n + 2) x) →               -- every step
    ∃ hterm : TerminalLaw π R D (chainBad C) hk,
      KnowledgeSoundWith π R κ Unit (firstMessageExtractor π D hk) (nativeState π R D (chainBad C) hk hterm)
```

Delivered (namespace `Zook.Char2.Capstone.I07`):

* §1 generic (ANY IOP / relation / first-message decoder / claim chain / ledger):
  - `fiber_bound`: at a FIXED prefix `(Π_{≤n+1}, ρ_{≤n})` whose native state is `false`, and for
    ANY adaptive continuation `rest : Rand (n+1) → …` (the malicious `P₂`), the KnowledgeSound
    integrand has probability `≤ κ (n+1) x` over the fresh challenge and the (`Unit`) extractor coins;
  - `knowledgeSoundWith_of_claimChain_of_terminal`: the named target for EVERY terminal-law
    witness `hterm` (from ledger nonnegativity, round 1 and the step bounds; the last-claim premise
    is not needed once `hterm` is given), through I01's `rbr_round_condProb_le_of_fiber`
    (fixed-prefix fiber ⇒ the exact conditional inequality on `T × Rand (n+1) × Unit`, zero
    conditioning mass included);
  - `knowledgeSoundWith_of_claimChain`: the same at `hterm := I05.terminalLaw_of_chain … hlast`;
  - **`target : G06R2.I07.Target`** (the frozen statement, no extra premise);
  - `knowledgeSound_of_claimChain`: the contract predicate `IOP.KnowledgeSound` (Review, unchanged);
  - `knowledgeFor_of_knowledgeWithFor` (G04_final `TargetForm`): named target ⇒
    `Generic.Targets.knowledgeFor` on a capstone candidate.
* §2 the instance at the integrated slots (I06 `i07_premises` fed to `target`'s proof):
  - `instance_mk`: for EVERY `P : Params` (so `Adm p q P.shape`), sparse index, decoder slot,
    prover slot, CA counts, under exactly `CodeHyps` and `C07.DC`:
    `knowledgeWithFor (mkModel P idx prover (P01.verifier …) (V02a.declaredLedger ca ca2 q P.shape))
       Unit (EB P.code decCol prover (P01.verifier …)) (nativeState … (chainBad (R00.chain …)) … hterm)`
    with `hterm := I05.terminalLaw_chain …`;
  - **`«instance»`**: the same at the P05 named model `bizookModelCA P idx ca ca2`
    (P00 prover, P01 verifier, V02a ledger), in the ∃-`hterm` form of the frozen target, which is
    literally the body of `G06R2.S06.Target` at the P05 named slots (`s06_named`);
  - `knowledgeFor_model`: the contract's `KnowledgeSound` for the named model, whose error function
    `κ` IS the model's `bounds.knowledgeError = V02a.declaredLedger ca ca2 q P.shape`.

Ledger facts: the generic theorem takes nonnegativity on rounds `1 … k` as a premise (frozen); at
the instance it is DISCHARGED by I06 `declared_nonneg` (I06 `caseSplit_nonneg` + S03
`caseSplit_le_profile` at admissible shapes). No budget fact is used (budgets belong to
`BoundsValid`, V03).

No `sorry`, no `axiom`, no `native_decide`. Neither protocol layer (z-lean `InteractiveProtocol`,
ArkLib `OracleReduction`) is imported.
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2

namespace Zook.Char2.Capstone.I07

/-! ## 1. The generic lift -/

section Generic
variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}

/-- `Pr` over `A × Unit` of an event of the first coordinate is `Pr` over `A` -/
theorem prob_prod_unit {A : Type} [Fintype A] (e : A → Bool) :
    prob (fun rc : A × Unit => e rc.1) = prob e :=
  S02.prob_comp_equiv (Equiv.prodPUnit A) e

/-- the first-message extractor applied to ANY glued continuation reads the prefix's first string -/
theorem firstMessageExtractor_glue (π : IOP Stmt Wit Sym len Rand Coins)
    (D : Stmt → ProofString Sym len 1 → Wit) (hk : 0 < π.rounds) (x : Stmt) {n : ℕ}
    (pf : Seq (ProofString Sym len) (n + 1))
    (rest : (j : Fin π.rounds) → n + 1 ≤ j.val → ProofString Sym len (j.val + 1)) (c : Unit) :
    firstMessageExtractor π D hk x (pf.glue rest) c = D x (pf ⟨0, Nat.succ_pos n⟩) := by
  show D x ((pf.glue rest) ⟨0, hk⟩) = _
  rw [glue_apply_lt pf rest ⟨0, hk⟩ (Nat.succ_pos n)]

/-- **Fixed-prefix fiber bound.** Fix the prefix `(pf, ρ) = (Π_{≤n+1}, ρ_{≤n})` (the malicious
`P₁` at one prior coin) with native state `false`, and ANY adaptive continuation `rest` (the
malicious `P₂` at that coin's auxiliary state). Then the KnowledgeSound integrand
"extractor output invalid AND state flips" has probability `≤ κ (n+1) x` over the fresh challenge
`ρ_{n+1}` (its FULL type) and the `Unit` extractor coins. -/
theorem fiber_bound [∀ j, Fintype (Rand j)] (π : IOP Stmt Wit Sym len Rand Coins)
    (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)] (D : Stmt → ProofString Sym len 1 → Wit)
    (hk : 0 < π.rounds) (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool)
    (κ : ℕ → Stmt → ℚ) (hterm : TerminalLaw π R D (chainBad C) hk)
    (hκ : ∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x)
    (h1 : ∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0),
      ¬ R x (D x (pf ⟨0, Nat.succ_pos 0⟩)) → prob (fun r : Rand 1 => C 1 x pf (ρ.snoc r)) ≤ κ 1 x)
    (hstep : ∀ x n, n + 1 < π.rounds → ∀ (pf : Seq (ProofString Sym len) (n + 2)) (ρ : Seq Rand (n + 1)),
      C (n + 1) x (pf.take (n + 1) (Nat.le_succ _)) ρ = false →
        prob (fun r : Rand (n + 2) => C (n + 2) x pf (ρ.snoc r)) ≤ κ (n + 2) x)
    (x : Stmt) (n : ℕ) (hn : n < π.rounds) (pf : Seq (ProofString Sym len) (n + 1)) (ρ : Seq Rand n)
    (rest : Rand (n + 1) → (j : Fin π.rounds) → n + 1 ≤ j.val → ProofString Sym len (j.val + 1))
    (ht : (nativeState π R D (chainBad C) hk hterm).afterProver x n pf ρ = false) :
    prob (fun rc : Rand (n + 1) × Unit =>
      !decide (R x (firstMessageExtractor π D hk x (pf.glue (rest rc.1)) rc.2)) &&
        (nativeState π R D (chainBad C) hk hterm).afterVerifier x (n + 1) pf (ρ.snoc rc.1)) ≤
      κ (n + 1) x := by
  -- on the conditioning event the integrand is "decoded first message invalid ∧ chainBad C n"
  have hev : ∀ rc : Rand (n + 1) × Unit,
      (!decide (R x (firstMessageExtractor π D hk x (pf.glue (rest rc.1)) rc.2)) &&
        (nativeState π R D (chainBad C) hk hterm).afterVerifier x (n + 1) pf (ρ.snoc rc.1)) =
      (!decide (R x (D x (pf ⟨0, Nat.succ_pos n⟩))) && chainBad C n x pf (ρ.snoc rc.1)) := by
    intro rc
    rw [firstMessageExtractor_glue,
      I05.native_afterVerifier_snoc π R D (chainBad C) hk hterm x n pf ρ rc.1, ht]
    cases decide (R x (D x (pf ⟨0, Nat.succ_pos n⟩))) <;> simp
  by_cases hR : R x (D x (pf ⟨0, Nat.succ_pos n⟩))
  · -- valid decoded first message: the event is impossible (zero mass, `0 ≤ κ`)
    exact S02.prob_le_of_false (fun rc => by rw [hev rc, decide_eq_true hR]; rfl) (hκ x n hn)
  · -- invalid: bounded by the fresh chain bad event `chainBad C n` at the fixed prefix
    refine le_trans (S02.prob_mono (E' := fun rc : Rand (n + 1) × Unit => chainBad C n x pf (ρ.snoc rc.1))
      fun rc hrc => ?_) ?_
    · rw [hev rc, decide_eq_false hR] at hrc
      simpa using hrc
    rw [prob_prod_unit (fun r : Rand (n + 1) => chainBad C n x pf (ρ.snoc r))]
    rcases n with _ | m
    · -- round 1: `chainBad C 0 = C 1`, the extraction bound
      exact h1 x pf ρ hR
    · -- round `m + 2`: `chainBad C (m+1) = ¬C (m+1)(prefix) ∧ C (m+2)`, the local step bound
      have hρ : ∀ r : Rand (m + 2), (ρ.snoc r).take (m + 1) (Nat.le_succ _) = ρ := fun r =>
        take_snoc_of_le ρ r le_rfl
      by_cases hc : C (m + 1) x (pf.take (m + 1) (Nat.le_succ _)) ρ = true
      · refine S02.prob_le_of_false (fun r => ?_) (hκ x (m + 1) hn)
        simp only [chainBad, hρ r, hc, Bool.not_true, Bool.false_and]
      · have hc' : C (m + 1) x (pf.take (m + 1) (Nat.le_succ _)) ρ = false := by simpa using hc
        refine le_trans (S02.prob_mono (E' := fun r : Rand (m + 2) => C (m + 2) x pf (ρ.snoc r))
          fun r hr => ?_) (hstep x m hn pf ρ hc')
        simp only [chainBad, hρ r, Bool.and_eq_true] at hr
        exact hr.2

/-- **The generic lift, for EVERY terminal-law witness.** Ledger nonnegativity, the round-1
extraction bound and the local step bounds give the NAMED knowledge-soundness target (the body of
the Review contract's `KnowledgeSound`) for the first-message extractor (coins `Unit`) and the
native chain state. Quantifier order is the contract's: every `x`, round `n+1 ≤ k`, malicious
`(T, Aux, P₁, P₂)` with `T` finite nonempty, no restriction beyond their types. -/
theorem knowledgeSoundWith_of_claimChain_of_terminal [∀ j, Fintype (Rand j)]
    (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
    (D : Stmt → ProofString Sym len 1 → Wit) (hk : 0 < π.rounds)
    (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool) (κ : ℕ → Stmt → ℚ)
    (hterm : TerminalLaw π R D (chainBad C) hk)
    (hκ : ∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x)
    (h1 : ∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0),
      ¬ R x (D x (pf ⟨0, Nat.succ_pos 0⟩)) → prob (fun r : Rand 1 => C 1 x pf (ρ.snoc r)) ≤ κ 1 x)
    (hstep : ∀ x n, n + 1 < π.rounds → ∀ (pf : Seq (ProofString Sym len) (n + 2)) (ρ : Seq Rand (n + 1)),
      C (n + 1) x (pf.take (n + 1) (Nat.le_succ _)) ρ = false →
        prob (fun r : Rand (n + 2) => C (n + 2) x pf (ρ.snoc r)) ≤ κ (n + 2) x) :
    KnowledgeSoundWith π R κ Unit (firstMessageExtractor π D hk)
      (nativeState π R D (chainBad C) hk hterm) := by
  intro x n hn T _ _ Aux P₁ P₂
  exact Zook.Char2.Capstone.I01.rbr_round_condProb_le_of_fiber π R (firstMessageExtractor π D hk)
    (nativeState π R D (chainBad C) hk hterm) x n P₁ P₂ (hκ x n hn) fun t ht =>
      fiber_bound π R D hk C κ hterm hκ h1 hstep x n hn (P₁ t).1 (P₁ t).2.1 (P₂ (P₁ t).2.2) ht

/-- **The generic lift** at the canonical terminal-law witness of a claim chain whose last claim is
the decision bit (I05 `terminalLaw_of_chain`). -/
theorem knowledgeSoundWith_of_claimChain [∀ j, Fintype (Rand j)]
    (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
    (D : Stmt → ProofString Sym len 1 → Wit) (hk : 0 < π.rounds)
    (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool) (κ : ℕ → Stmt → ℚ)
    (hlast : ∀ x pf ρ, C π.rounds x pf ρ = π.decision x pf ρ)
    (hκ : ∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x)
    (h1 : ∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0),
      ¬ R x (D x (pf ⟨0, Nat.succ_pos 0⟩)) → prob (fun r : Rand 1 => C 1 x pf (ρ.snoc r)) ≤ κ 1 x)
    (hstep : ∀ x n, n + 1 < π.rounds → ∀ (pf : Seq (ProofString Sym len) (n + 2)) (ρ : Seq Rand (n + 1)),
      C (n + 1) x (pf.take (n + 1) (Nat.le_succ _)) ρ = false →
        prob (fun r : Rand (n + 2) => C (n + 2) x pf (ρ.snoc r)) ≤ κ (n + 2) x) :
    KnowledgeSoundWith π R κ Unit (firstMessageExtractor π D hk)
      (nativeState π R D (chainBad C) hk (I05.terminalLaw_of_chain π R D hk C hlast)) :=
  knowledgeSoundWith_of_claimChain_of_terminal π R D hk C κ _ hκ h1 hstep

/-- **I07 (frozen `G06R2.I07.Target`, rev 7).** -/
theorem target : G06R2.I07.Target := by
  intro Stmt Wit Coins Sym len Rand _ π R _ D hk C κ hlast hκ h1 hstep
  exact ⟨I05.terminalLaw_of_chain π R D hk C hlast,
    knowledgeSoundWith_of_claimChain π R D hk C κ hlast hκ h1 hstep⟩

/-- the contract predicate `IOP.KnowledgeSound` (Review, unchanged) from the same premises; the
extractor coins are `Unit` (finite, nonempty) -/
theorem knowledgeSound_of_claimChain [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)]
    (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
    (D : Stmt → ProofString Sym len 1 → Wit) (hk : 0 < π.rounds)
    (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool) (κ : ℕ → Stmt → ℚ)
    (hlast : ∀ x pf ρ, C π.rounds x pf ρ = π.decision x pf ρ)
    (hκ : ∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x)
    (h1 : ∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0),
      ¬ R x (D x (pf ⟨0, Nat.succ_pos 0⟩)) → prob (fun r : Rand 1 => C 1 x pf (ρ.snoc r)) ≤ κ 1 x)
    (hstep : ∀ x n, n + 1 < π.rounds → ∀ (pf : Seq (ProofString Sym len) (n + 2)) (ρ : Seq Rand (n + 1)),
      C (n + 1) x (pf.take (n + 1) (Nat.le_succ _)) ρ = false →
        prob (fun r : Rand (n + 2) => C (n + 2) x pf (ρ.snoc r)) ≤ κ (n + 2) x) :
    π.KnowledgeSound R κ :=
  ⟨Unit, inferInstance, inferInstance, firstMessageExtractor π D hk, _,
    knowledgeSoundWith_of_claimChain π R D hk C κ hlast hκ h1 hstep⟩

end Generic

/-- the named target on a capstone candidate implies the EXISTING `Generic.Targets.knowledgeFor`
(G04_final `TargetForm.knowledgeFor_of_knowledgeWithFor`, re-proved against the frozen
`knowledgeWithFor`) -/
theorem knowledgeFor_of_knowledgeWithFor {F : Type} [Field F] [CharP F 2] {p q : ℕ}
    {cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q} (model : Zook.Char2.Capstone.Generic.Candidate F cs)
    (C : Type) [Fintype C] [Nonempty C]
    (E : (Fin p → F) → Seq (ProofString (fun _ => F) model.len) model.protocol.rounds → C → (Fin q → F))
    (S : model.protocol.StateFunction) (h : knowledgeWithFor model C E S) :
    Zook.Char2.Capstone.Generic.Targets.knowledgeFor model :=
  ⟨C, inferInstance, inferInstance, E, S, h⟩

/-! ## 2. The instance at the integrated slots -/

section Instance
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **I07 at the integrated slots, every prover slot.** For every admissible parameter bundle
`P : Params` (so `Adm p q P.shape`), sparse index, decoder slot, prover slot and CA counts, under
exactly the frozen premises `CodeHyps` and `C07.DC`: named-extractor knowledge soundness of the
frozen model `mkModel P idx prover (P01.verifier …) (V02a.declaredLedger …)` with the extractor
`E_B` (reads `Π₁` only, coins `Unit`) and the native state on R00's claim chain. The four generic
premises are I06 `i07_premises` (last claim = decision via R00, ledger ≥ 0 via I06/S03, round 1
and every step via I06). -/
theorem instance_mk (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (prover : ProverFn F p q P.shape)
    (ca : CACounts) (ca2 : ℕ) (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    knowledgeWithFor
      (mkModel P idx prover (P01.verifier P.code idx.denote) (V02a.declaredLedger ca ca2 q P.shape))
      Unit (EB P.code decCol prover (P01.verifier P.code idx.denote))
      (nativeState (mkIOP prover (P01.verifier P.code idx.denote)) idx.denote.Sat (DB P.code decCol)
        (chainBad (R00.chain idx.denote P.code (P01.verifier P.code idx.denote)))
        (roundsOf_pos p q P.shape)
        (I05.terminalLaw_chain idx.denote P.code decCol prover (P01.verifier P.code idx.denote))) := by
  obtain ⟨hlast, hκ, h1, hstep⟩ :=
    I06.i07_premises P idx.denote P.code decCol prover ca ca2 hC hDC
  exact knowledgeSoundWith_of_claimChain_of_terminal (mkIOP prover (P01.verifier P.code idx.denote))
    idx.denote.Sat (DB P.code decCol) (roundsOf_pos p q P.shape)
    (R00.chain idx.denote P.code (P01.verifier P.code idx.denote))
    (V02a.declaredLedger ca ca2 q P.shape)
    (I05.terminalLaw_chain idx.denote P.code decCol prover (P01.verifier P.code idx.denote))
    hκ h1 hstep

/-- **`I07.instance`: the frozen target's conclusion at the P05 named model.** For every
`P : Params` (admissible), sparse index, C07 decoder slot and CA counts, under exactly `CodeHyps`
and `C07.DC`: with the P00 prover, the P01 verifier, the V02a declared ledger as the contract's
`κ`, the extractor `E_B` and the native state on R00's chain,
`∃ hterm, knowledgeWithFor (bizookModelCA P idx ca ca2) Unit E_B (nativeState … hterm)`. -/
theorem «instance» (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    ∃ hterm : TerminalLaw (P05.bizookIOP P idx) idx.denote.Sat (DB P.code decCol)
        (chainBad (P05.bizookChain P idx)) (roundsOf_pos p q P.shape),
      knowledgeWithFor (P05.bizookModelCA P idx ca ca2) Unit
        (EB P.code decCol (P05.bizookProver P idx) (P05.bizookVerifier P idx))
        (nativeState (P05.bizookIOP P idx) idx.denote.Sat (DB P.code decCol)
          (chainBad (P05.bizookChain P idx)) (roundsOf_pos p q P.shape) hterm) :=
  ⟨_, instance_mk P idx decCol (P05.bizookProver P idx) ca ca2 hC hDC⟩

/-- the instance has EXACTLY the type of the frozen `G06R2.S06.Target` at the P05 named slots
(P00 prover, P01 verifier, V02a ledger, R00 chain); stated here for the S06 consumer -/
theorem s06_named (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.S06.Target P idx decCol (P05.bizookProver P idx) (P05.bizookVerifier P idx)
      (P05.bizookLedgerCA P ca ca2) (P05.bizookChain P idx) ca ca2 :=
  fun hC hDC => «instance» P idx decCol ca ca2 hC hDC

/-- the contract's `KnowledgeSound` (Review, unchanged) for the named model, whose error function
is the model's `bounds.knowledgeError = V02a.declaredLedger ca ca2 q P.shape` -/
theorem knowledgeFor_model (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    Zook.Char2.Capstone.Generic.Targets.knowledgeFor (P05.bizookModelCA P idx ca ca2) :=
  knowledgeFor_of_knowledgeWithFor _ Unit _ _ (instance_mk P idx decCol (P05.bizookProver P idx) ca ca2 hC hDC)

/-- the same at the G-4 mode form `bizookModel P idx mode` (ledger `caOf mode`, `ca2 = n2`) -/
theorem knowledgeFor_model_mode (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (mode : G4Mode)
    (hC : CodeHyps P.code P.shape (caOf mode) P.shape.aux.n2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    Zook.Char2.Capstone.Generic.Targets.knowledgeFor (P05.bizookModel P idx mode) :=
  knowledgeFor_model P idx decCol (caOf mode) P.shape.aux.n2 hC hDC

end Instance

end Zook.Char2.Capstone.I07
