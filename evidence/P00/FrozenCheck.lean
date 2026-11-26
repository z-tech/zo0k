import Bizook.Capstone.Work.P00
import Bizook.Capstone.Work.M02

/-! P00 frozen check: each `example` restates a FROZEN `TargetsRev2` / `InterfacesRev2` type (or a
frozen slot shape of a consumer) and closes it by the delivered P00 definition/theorem. -/

open IOPContract Bizook.Bsm2 G06R2
open Bizook.Capstone.P00

section Generic
variable {F : Type} [Field F] {p q : ℕ} {sh : Shape}

/-- the SLOT: `prover b cs` has exactly the frozen slot type `ProverFn` -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) : ProverFn F p q sh :=
  prover b cs

/-- **frozen `G06R2.P00.W1`** (rev 3: pads pinned to `pads0 c h0 = c.2.2.1 ⟨0,_⟩`) -/
example [CharP F 2] (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) :
    G06R2.P00.W1 b (prover (sh := sh) b cs) := w1_holds b cs

/-- **frozen `G06R2.P00.W2`** (rev 3: `σ` cell pinned to `ρ1·B̃z(α) + ρ2·Ãz(α)`) -/
example [CharP F 2] (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) :
    G06R2.P00.W2 cs b (prover (sh := sh) b cs) := w2_holds b cs

/-- **the frozen target `G06R2.P00.Target`** -/
example [CharP F 2] (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) :
    G06R2.P00.Target cs b (prover (sh := sh) b cs) := target b cs

/-- the coins: finite and nonempty, and they are the instances `mkModel` uses -/
example [Fintype F] [DecidableEq F] : Fintype (Coins F p q sh) := coinsFinite F p q sh
example [Fintype F] [DecidableEq F] : Nonempty (Coins F p q sh) := coinsNonempty F p q sh
example [Fintype F] [DecidableEq F] :
    Fintype.card (Coins F p q sh) = Fintype.card F ^ coinDim p q sh := card_coins F p q sh
example [Fintype F] [DecidableEq F] [CharP F 2] (P : Params F p q) (idx : SparseIndex F p q)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) :
    (mkModel P idx (prover P.code idx.denote) verifier κ).coinsFinite = coinsFinite F p q P.shape := rfl

/-- the prover plugs into the frozen assembly at the H00 instantiation `(P.code, idx.denote)` -/
example [Fintype F] [DecidableEq F] [CharP F 2] (P : Params F p q) (idx : SparseIndex F p q)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) :
    Bizook.Capstone.Generic.Candidate F idx.denote :=
  mkModel P idx (prover P.code idx.denote) verifier κ

/-- the honest message families have the exact R04 slot shapes -/
example [Fintype F] [DecidableEq F] [CharP F 2] (ℓ : ℕ) (Q : (Fin ℓ → F) → F) (ε : F)
    (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F) : Prop :=
  R04.front ℓ Q (frontMsgsFn ℓ ε τ az bz cz M)
example [Fintype F] [DecidableEq F] [CharP F 2] (μ K : ℕ) (M : Fin (2 * μ) → F) (c' : F) : Prop :=
  R04.fold μ K M c' (foldMsgFn μ K M)

/-- R04.front's causality conjunct holds for the honest front messages -/
example (ℓ : ℕ) (ε : F) (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F) :
    ∀ (α α' : Fin ℓ → F) (j : Fin ℓ), (∀ i : Fin ℓ, i < j → α i = α' i) →
      frontMsgsFn ℓ ε τ az bz cz M α j = frontMsgsFn ℓ ε τ az bz cz M α' j :=
  frontMsgsFn_causal ℓ ε τ az bz cz M

/-- honest transcript = prover on challenge prefixes (`IOP.honest`, definitional) -/
example [Fintype F] [DecidableEq F] (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q)
    (verifier : QueryFn F p q sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh)
    (ρ : Chals F p q sh) (j : Fin (roundsOf p q sh)) :
    (mkIOP (prover b cs) verifier).honest x w c ρ j = prover b cs x w c j.val (ρ.take j.val (le_of_lt j.isLt)) :=
  honest_apply b cs verifier x w c ρ j

end Generic

section Concrete
open G06R2.Sanity

/-- concrete instance (GF(2^8), shape `shapeN12`, the G06 sanity statement/code) -/
example : G06R2.P00.Target idx0.denote paramsGeneric.code
    (prover (sh := shapeN12) paramsGeneric.code idx0.denote) := target _ _

/-- the delivered prover plugs into every frozen consumer type at the sanity instance -/
example : Prop := P02.Target idx0.denote paramsGeneric.code (prover paramsGeneric.code idx0.denote) verifier0 C0
example : Prop := P03.Target idx0.denote paramsGeneric.code (prover paramsGeneric.code idx0.denote) verifier0 C0
example : Prop := M07.Target idx0.denote paramsGeneric.code (prover paramsGeneric.code idx0.denote) verifier0
  (Bizook.Capstone.M02.psi paramsGeneric.code idx0.denote) Bizook.Capstone.M02.canon

end Concrete
