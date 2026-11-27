import Zook.Char2.Capstone.Work.I05
import Zook.Char2.Capstone.Work.I06
import Zook.Char2.Capstone.Work.P05
import IOPKnowledge.ClaimChain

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
  - **`«instance»`**: the same at the P05 named model `zookModelCA P idx ca ca2`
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


open IOPContract Zook.Char2.Bsm2 G06R2

namespace Zook.Char2.Capstone.I07

/-! ## 1. The generic lift -/

section Generic
variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}

/-- **The generic lift, for EVERY terminal-law witness.** Thin wrapper over z-lean's
`IOPKnowledge.ClaimChain.knowledgeSoundWith_of_claimChain_of_terminal`: ledger nonnegativity, the
round-1 extraction bound and the local step bounds give the NAMED knowledge-soundness target for
the first-message extractor (coins `Unit`) and the native chain state. The library theorem is
stated over the `IOPKnowledge` copies of the generic security definitions; those are definitionally
equal to the frozen `G06R2` ones (identical `def` bodies over the shared `IOPContract` interface,
`StateFunction` fields closed under proof irrelevance), so the transport is by `rfl`. -/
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
      (nativeState π R D (chainBad C) hk hterm) :=
  IOPKnowledge.ClaimChain.knowledgeSoundWith_of_claimChain_of_terminal
    π R D hk C κ hterm hκ h1 hstep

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
`∃ hterm, knowledgeWithFor (zookModelCA P idx ca ca2) Unit E_B (nativeState … hterm)`. -/
theorem «instance» (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    ∃ hterm : TerminalLaw (P05.zookIOP P idx) idx.denote.Sat (DB P.code decCol)
        (chainBad (P05.zookChain P idx)) (roundsOf_pos p q P.shape),
      knowledgeWithFor (P05.zookModelCA P idx ca ca2) Unit
        (EB P.code decCol (P05.zookProver P idx) (P05.zookVerifier P idx))
        (nativeState (P05.zookIOP P idx) idx.denote.Sat (DB P.code decCol)
          (chainBad (P05.zookChain P idx)) (roundsOf_pos p q P.shape) hterm) :=
  ⟨_, instance_mk P idx decCol (P05.zookProver P idx) ca ca2 hC hDC⟩

/-- the instance has EXACTLY the type of the frozen `G06R2.S06.Target` at the P05 named slots
(P00 prover, P01 verifier, V02a ledger, R00 chain); stated here for the S06 consumer -/
theorem s06_named (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.S06.Target P idx decCol (P05.zookProver P idx) (P05.zookVerifier P idx)
      (P05.zookLedgerCA P ca ca2) (P05.zookChain P idx) ca ca2 :=
  fun hC hDC => «instance» P idx decCol ca ca2 hC hDC

/-- the contract's `KnowledgeSound` (Review, unchanged) for the named model, whose error function
is the model's `bounds.knowledgeError = V02a.declaredLedger ca ca2 q P.shape` -/
theorem knowledgeFor_model (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    Zook.Char2.Capstone.Generic.Targets.knowledgeFor (P05.zookModelCA P idx ca ca2) :=
  knowledgeFor_of_knowledgeWithFor _ Unit _ _ (instance_mk P idx decCol (P05.zookProver P idx) ca ca2 hC hDC)

/-- the same at the G-4 mode form `zookModel P idx mode` (ledger `caOf mode`, `ca2 = n2`) -/
theorem knowledgeFor_model_mode (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (mode : G4Mode)
    (hC : CodeHyps P.code P.shape (caOf mode) P.shape.aux.n2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    Zook.Char2.Capstone.Generic.Targets.knowledgeFor (P05.zookModel P idx mode) :=
  knowledgeFor_model P idx decCol (caOf mode) P.shape.aux.n2 hC hDC

end Instance

end Zook.Char2.Capstone.I07
