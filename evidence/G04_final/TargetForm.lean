import Review.IOPContract
import Bizook.Capstone.GenericTargets

/-! G04_final scratch (EVIDENCE ONLY; not a repo module; PROVISIONAL). Checks that the proposed G06
named-extractor target elaborates against the ACTUAL capstone types (`Generic.Candidate`,
`ProofTargets.Model`) and implies the existing target `Generic.Targets.knowledgeFor` unchanged.
`KnowledgeSoundWith` is a verbatim copy of the definition in `NamedExtractor.lean` (scratch files are
not Lake modules). No contract, target or model file is changed. -/

open IOPContract

namespace G04FinalTarget

variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}

/-- The body of `IOP.KnowledgeSound` for GIVEN extractor coins `C`, extractor `E` and state `S`. -/
def KnowledgeSoundWith (π : IOP Stmt Wit Sym len Rand Coins) [∀ j, Fintype (Rand j)]
    (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)] (κ : ℕ → Stmt → ℚ)
    (C : Type) [Fintype C] (E : Stmt → Seq (ProofString Sym len) π.rounds → C → Wit)
    (S : π.StateFunction) : Prop :=
  ∀ (x : Stmt) (n : ℕ), n < π.rounds →
    ∀ (T : Type) [Fintype T] [Nonempty T] (Aux : Type)
      (P₁ : T → Seq (ProofString Sym len) (n + 1) × Seq Rand n × Aux)
      (P₂ : Aux → Rand (n + 1) → (j : Fin π.rounds) → n + 1 ≤ j.val →
        ProofString Sym len (j.val + 1)),
      condProb (Ω := T × Rand (n + 1) × C)
        (fun ω =>
          !decide (R x (E x ((P₁ ω.1).1.glue (P₂ (P₁ ω.1).2.2 ω.2.1)) ω.2.2)) &&
            S.afterVerifier x (n + 1) (P₁ ω.1).1 ((P₁ ω.1).2.1.snoc ω.2.1))
        (fun ω => !S.afterProver x n (P₁ ω.1).1 (P₁ ω.1).2.1)
        ≤ κ (n + 1) x

end G04FinalTarget

namespace G04FinalTarget.Generic

open Bizook.Capstone.Generic

variable {F : Type} [Field F] [CharP F 2] {p q : ℕ} {cs : ConstraintSystem F p q}

/-- Proposed G06 named target on a capstone candidate: the knowledge-soundness body for the GIVEN
extractor `E` (coins `C`) and state `S`, with the model's own errors `bounds.knowledgeError`. -/
def knowledgeWithFor (model : Candidate F cs) (C : Type) [Fintype C]
    (E : (Fin p → F) → Seq (ProofString (fun _ => F) model.len) model.protocol.rounds → C →
      (Fin q → F))
    (S : model.protocol.StateFunction) : Prop :=
  letI := model.randomFinite
  letI := model.relationDecidable
  KnowledgeSoundWith model.protocol cs.Sat model.bounds.knowledgeError C E S

/-- The named target implies the EXISTING capstone target `Targets.knowledgeFor` (unchanged). -/
theorem knowledgeFor_of_knowledgeWithFor (model : Candidate F cs) (C : Type) [Fintype C]
    [Nonempty C]
    (E : (Fin p → F) → Seq (ProofString (fun _ => F) model.len) model.protocol.rounds → C →
      (Fin q → F))
    (S : model.protocol.StateFunction) (h : knowledgeWithFor model C E S) :
    Targets.knowledgeFor model :=
  ⟨C, inferInstance, inferInstance, E, S, h⟩

end G04FinalTarget.Generic

#print axioms G04FinalTarget.Generic.knowledgeFor_of_knowledgeWithFor
#check @G04FinalTarget.Generic.knowledgeWithFor
