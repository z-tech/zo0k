import Zook.Char2.Capstone.Work.M07
import Zook.Char2.Capstone.Work.P05

/-!
# M08 — honest-verifier zero knowledge of the named model with the named simulator (`ζ = 0`)

Frozen target: `G06R2.M08.Target P idx prover verifier κ Psi canon`
(`Zook.Char2/Capstone/TargetsRev2.lean`, rev 7, sha256 `f892871d…`):

  `PADHyps P.code P.shape →
     privacyWithFor (mkModel P idx prover verifier κ) (Chals × SimCoins) (M03.simOf verifier Psi canon) ∧
     Generic.Targets.privacyFor (mkModel P idx prover verifier κ)`.

Delivered at the integrated slots `prover := P00.prover P.code idx.denote`,
`verifier := P01.verifier P.code idx.denote`, `Psi := M02.psi P.code idx.denote`,
`canon := M02.canon`, for EVERY ledger `κ` (so in particular P05's named ledgers), every finite
characteristic-two field, every `Params` (code family, admissible shape) and every sparse index:

* `target P idx κ` : THE frozen statement. Premise `PADHyps` only (the frozen one); `Adm` is
  discharged by the `Params` field `P.adm`.
* `target_named` / `target_namedCA` : the same at P05's named slots (`bizookProver`,
  `bizookVerifier`, `bizookLedger(CA)`); `named` / `namedCA` : via P05's `m08_iff` slot tie, the
  statement about the ONE named object `bizookModel P idx mode` (resp. `bizookModelCA`) with the
  named simulator `bizookSim P idx = M03.sim …`.
* `padHyps_of_codeHyps` / `namedCA_of_codeHyps` : H00's privacy component under H00's own premise
  `CodeHyps` (which contains `PADHyps` as a projection).
* `rs_named` / `rs_namedCA` / `target_rs` : RS bundles (`P : RSParams F p q`), premise-free — `PADHyps` is
  discharged by C08 `rsParams_padHyps`.
* Generic unfolding of the frozen ZK predicates (no Zook.Char2 content):
  `zeroKnowledgeWith_zero_iff` (at error `0`, the frozen `ZeroKnowledgeWith` IS exact equality of
  the real and simulated laws for every test of the whole `View`), `zeroKnowledge_of_with` (the
  contract's `IOP.ZeroKnowledge` from a GIVEN finite nonempty simulator), `privacyFor_of_with`
  (the model-level `Generic.Targets.privacyFor` = `Model.HonestVerifierZK` from `privacyWithFor`)
  and `of_m07` (any slots satisfying the frozen M07 target satisfy the frozen M08 target).

Proof. `of_m07`: M07's frozen target (premises `Adm`, `PADHyps`, `Sat`) gives, for every satisfying
`(x, w)` and every Boolean test of the whole contract `View`, EXACT equality of the real law over
`Coins × Chals` and the simulator's law over `Chals × SimCoins`. The model's privacy error is
`fun _ => privacyBudget = 0` (frozen `mkModel`), so `|a - a| = 0 ≤ 0` closes `privacyWithFor`.
`privacyFor` unfolds (`Model.HonestVerifierZK`, `IOP.ZeroKnowledge`) to an existential over a
finite NONEMPTY simulator coin type; it is witnessed by `Chals × SimCoins` (M03 instances:
finite, nonempty, cardinality `|Chals|·|F|^simDim`) and `M03.simOf verifier Psi canon`.
`target` = `of_m07` at M07 `target_params`.

This is single-session honest-verifier ZK in the stated ideal IOP (contract Def. 23.1.8), not
malicious-verifier or Fiat–Shamir ZK.

Reuse: Mathlib (`abs_nonpos_iff`, `sub_eq_zero`, `abs_zero`, `sub_self`); integrated M07 (`target_params`), P05 (named
slots, `m08_iff`), M03 (frozen `simOf`, `Nonempty` instances), C08 (`rsParams_padHyps`). z-lean /
ArkLib: no HVZK notion for this contract (ArkLib HVZK is unformalized at the audited revision), so
nothing applicable; the generic unfolding lemmas are 1–3 line contract adapters and stay here.

No `sorry`, no `admit`, no `axiom`, no `native_decide`. No hypothesis is introduced.
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2

namespace Zook.Char2.Capstone.M08

/-! ## 1. Generic: unfolding the frozen zero-knowledge predicates -/

section GenericIOP
variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}

/-- **At error `0`, the frozen `ZeroKnowledgeWith` is exact equality of laws.** For a given
simulator `S` with finite coins `C`: `ZeroKnowledgeWith π R (fun _ => 0) C S` holds iff for every
`(x, w) ∈ R` and EVERY Boolean test of the whole `View`, the real probability over
`Coins × Seq Rand rounds` equals the simulator's probability over `C`. -/
theorem zeroKnowledgeWith_zero_iff (π : IOP Stmt Wit Sym len Rand Coins) [Fintype Coins]
    [∀ j, Fintype (Rand j)] (R : Stmt → Wit → Prop) (C : Type) [Fintype C]
    (S : Stmt → C → View Stmt Sym len Rand π.rounds) :
    ZeroKnowledgeWith π R (fun _ => 0) C S ↔
      ∀ x w, R x w → ∀ test : View Stmt Sym len Rand π.rounds → Bool,
        prob (fun cρ : Coins × Seq Rand π.rounds => test (π.view x w cρ.1 cρ.2)) =
          prob (fun c : C => test (S x c)) := by
  constructor
  · intro h x w hR test
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (h x w hR test))
  · intro h x w hR test
    rw [h x w hR test, sub_self, abs_zero]

/-- **The contract's `IOP.ZeroKnowledge` from a given simulator.** A finite NONEMPTY simulator coin
type `C` and a simulator `S` meeting the frozen `ZeroKnowledgeWith` body at error `ζ` witness the
contract's existential (Def. 23.1.8). -/
theorem zeroKnowledge_of_with (π : IOP Stmt Wit Sym len Rand Coins) [Fintype Coins]
    [Nonempty Coins] [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)] (R : Stmt → Wit → Prop)
    (ζ : Stmt → ℚ) (C : Type) [Fintype C] [Nonempty C]
    (S : Stmt → C → View Stmt Sym len Rand π.rounds) (h : ZeroKnowledgeWith π R ζ C S) :
    π.ZeroKnowledge R ζ :=
  ⟨C, inferInstance, inferInstance, S, h⟩

end GenericIOP

section GenericModel
variable {F : Type} [Field F] [CharP F 2] {p q : ℕ}
  {cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q}

/-- **Model level**: the frozen `privacyWithFor` (named simulator, finite NONEMPTY coins `C`)
implies the contract target `Generic.Targets.privacyFor` (= `Model.HonestVerifierZK` =
`IOP.ZeroKnowledge` at the model's own coins, challenge sets and privacy error). -/
theorem privacyFor_of_with (model : Zook.Char2.Capstone.Generic.Candidate F cs) (C : Type) [Fintype C]
    [Nonempty C]
    (S : (Fin p → F) → C →
      View (Fin p → F) (fun _ => F) model.len model.Rand model.protocol.rounds)
    (h : privacyWithFor model C S) : Zook.Char2.Capstone.Generic.Targets.privacyFor model :=
  ⟨C, inferInstance, inferInstance, S, h⟩

end GenericModel

/-! ## 2. The frozen target from the frozen M07 target (any slots) -/

section FromM07
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- the frozen model's privacy error is identically `0` (frozen `mkModel`, `privacyBudget = 0`) -/
theorem mkModel_privacyError (P : Params F p q) (idx : SparseIndex F p q)
    (prover : ProverFn F p q P.shape) (verifier : QueryFn F p q P.shape) (κ : Ledger F p)
    (x : Fin p → F) : (mkModel P idx prover verifier κ).bounds.privacyError x = 0 := rfl

/-- **`privacyWithFor` at the frozen model IS exact law equality** (error `0`): for any slots, the
named-simulator ZK predicate of `mkModel P idx prover verifier κ` holds iff, for every satisfying
`(x, w)` of `idx.denote` and every test of the whole `View`, the real law over `Coins × Chals`
equals the law of `M03.simOf verifier Psi canon x` over `Chals × SimCoins`. -/
theorem privacyWithFor_iff (P : Params F p q) (idx : SparseIndex F p q)
    (prover : ProverFn F p q P.shape) (verifier : QueryFn F p q P.shape) (κ : Ledger F p)
    (Psi : M02.PsiFn F p q P.shape) (canon : M02.CanonFn F p q P.shape) :
    privacyWithFor (mkModel P idx prover verifier κ)
        (Chals F p q P.shape × SimCoins F (ell p q) P.shape) (M03.simOf verifier Psi canon) ↔
      ∀ x w, idx.denote.Sat x w →
        ∀ test : View (Fin p → F) (fun _ => F) (len p q P.shape) (Rand F p q P.shape)
            (roundsOf p q P.shape) → Bool,
          prob (fun cρ : Coins F p q P.shape × Chals F p q P.shape =>
              test ((mkIOP prover verifier).view x w cρ.1 cρ.2)) =
            prob (fun ρy : Chals F p q P.shape × SimCoins F (ell p q) P.shape =>
              test (M03.simOf verifier Psi canon x ρy)) :=
  zeroKnowledgeWith_zero_iff (mkIOP prover verifier) idx.denote.Sat
    (Chals F p q P.shape × SimCoins F (ell p q) P.shape) (M03.simOf verifier Psi canon)

/-- **Frozen M07 ⇒ frozen M08, for ANY slots.** If `(prover, verifier, Psi, canon)` satisfy the
frozen M07 target at `(idx.denote, P.code, P.shape)`, then they satisfy the frozen M08 target for
every ledger `κ`. `Adm` is discharged by `P.adm`; `PADHyps` is the frozen premise. -/
theorem of_m07 (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) (Psi : M02.PsiFn F p q P.shape)
    (canon : M02.CanonFn F p q P.shape)
    (h : G06R2.M07.Target (sh := P.shape) idx.denote P.code prover verifier Psi canon) :
    G06R2.M08.Target P idx prover verifier κ Psi canon := by
  intro hPAD
  have hzk : privacyWithFor (mkModel P idx prover verifier κ)
      (Chals F p q P.shape × SimCoins F (ell p q) P.shape) (M03.simOf verifier Psi canon) :=
    (privacyWithFor_iff P idx prover verifier κ Psi canon).2 (h P.adm hPAD)
  exact ⟨hzk, privacyFor_of_with _ _ _ hzk⟩

end FromM07

/-! ## 3. The frozen target at the integrated slots and at the named model -/

section Target
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **M08 (frozen `G06R2.M08.Target`, rev 7)** at the integrated slots `P00.prover`,
`P01.verifier`, `M02.psi`, `M02.canon`, for EVERY ledger `κ`. Under the frozen premise `PADHyps`
(and `Adm := P.adm`): the named simulator `M03.simOf` (coins `Chals × SimCoins`, finite, nonempty)
meets `privacyWithFor` with error `0` — for every satisfying `(x, w)` the joint law of the whole
contract `View` EQUALS the simulator's — and the model satisfies the contract target
`Generic.Targets.privacyFor` (= `Model.HonestVerifierZK`). -/
theorem target (P : Params F p q) (idx : SparseIndex F p q) (κ : Ledger F p) :
    G06R2.M08.Target P idx (Zook.Char2.Capstone.P00.prover P.code idx.denote)
      (Zook.Char2.Capstone.P01.verifier P.code idx.denote) κ (Zook.Char2.Capstone.M02.psi P.code idx.denote)
      Zook.Char2.Capstone.M02.canon :=
  of_m07 P idx _ _ κ _ _ (Zook.Char2.Capstone.M07.target_params P idx)

/-- M08 at P05's named slots and named ledger `bizookLedger P mode` -/
theorem target_named (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    G06R2.M08.Target P idx (P05.bizookProver P idx) (P05.bizookVerifier P idx)
      (P05.bizookLedger P mode) (Zook.Char2.Capstone.M02.psi P.code idx.denote)
      Zook.Char2.Capstone.M02.canon :=
  target P idx _

/-- M08 at P05's named slots and the CA-parameterized ledger `bizookLedgerCA P ca ca2` -/
theorem target_namedCA (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    G06R2.M08.Target P idx (P05.bizookProver P idx) (P05.bizookVerifier P idx)
      (P05.bizookLedgerCA P ca ca2) (Zook.Char2.Capstone.M02.psi P.code idx.denote)
      Zook.Char2.Capstone.M02.canon :=
  target P idx _

/-- **HVZK of THE named model** `bizookModel P idx mode` (P05) with THE named simulator
`bizookSim P idx = M03.sim … = M03.simOf …`, through P05's slot tie `m08_iff` -/
theorem named (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode)
    (hPAD : PADHyps P.code P.shape) :
    privacyWithFor (P05.bizookModel P idx mode)
        (Chals F p q P.shape × SimCoins F (ell p q) P.shape) (P05.bizookSim P idx) ∧
      Zook.Char2.Capstone.Generic.Targets.privacyFor (P05.bizookModel P idx mode) :=
  (P05.m08_iff P idx mode).1 (target_named P idx mode) hPAD

/-- the same for the CA-parameterized named model `bizookModelCA P idx ca ca2` (H00's form) -/
theorem namedCA (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ)
    (hPAD : PADHyps P.code P.shape) :
    privacyWithFor (P05.bizookModelCA P idx ca ca2)
        (Chals F p q P.shape × SimCoins F (ell p q) P.shape) (P05.bizookSim P idx) ∧
      Zook.Char2.Capstone.Generic.Targets.privacyFor (P05.bizookModelCA P idx ca ca2) :=
  target_namedCA P idx ca ca2 hPAD

/-- the frozen `CodeHyps` (H00's code premise) contains `PADHyps` (projection; no new content) -/
theorem padHyps_of_codeHyps {cf : CodeFam F} {sh : Shape} {ca : CACounts} {ca2 : ℕ}
    (h : CodeHyps cf sh ca ca2) : PADHyps cf sh :=
  ⟨fun l hl => (h.1 l hl).2.2.1, h.2.2.2.2.1⟩

/-- **H00's privacy component** under H00's own premise `CodeHyps` (CA form of the named model) -/
theorem namedCA_of_codeHyps (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ)
    (hc : CodeHyps P.code P.shape ca ca2) :
    privacyWithFor (P05.bizookModelCA P idx ca ca2)
        (Chals F p q P.shape × SimCoins F (ell p q) P.shape) (P05.bizookSim P idx) ∧
      Zook.Char2.Capstone.Generic.Targets.privacyFor (P05.bizookModelCA P idx ca ca2) :=
  namedCA P idx ca ca2 (padHyps_of_codeHyps hc)

/-- **RS bundles, premise-free**: `PADHyps` discharged by C08 `rsParams_padHyps` -/
theorem rs_named (P : RSParams F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    privacyWithFor (P05.bizookModel P.toParams idx mode)
        (Chals F p q P.toParams.shape × SimCoins F (ell p q) P.toParams.shape)
        (P05.bizookSim P.toParams idx) ∧
      Zook.Char2.Capstone.Generic.Targets.privacyFor (P05.bizookModel P.toParams idx mode) :=
  named P.toParams idx mode (Zook.Char2.Capstone.C08.rsParams_padHyps P)

theorem rs_namedCA (P : RSParams F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    privacyWithFor (P05.bizookModelCA P.toParams idx ca ca2)
        (Chals F p q P.toParams.shape × SimCoins F (ell p q) P.toParams.shape)
        (P05.bizookSim P.toParams idx) ∧
      Zook.Char2.Capstone.Generic.Targets.privacyFor (P05.bizookModelCA P.toParams idx ca ca2) :=
  namedCA P.toParams idx ca ca2 (Zook.Char2.Capstone.C08.rsParams_padHyps P)

/-- the frozen M08 target at the integrated slots, RS bundle, both conjuncts with no premise left -/
theorem target_rs (P : RSParams F p q) (idx : SparseIndex F p q) (κ : Ledger F p) :
    privacyWithFor (mkModel P.toParams idx (Zook.Char2.Capstone.P00.prover P.toParams.code idx.denote)
          (Zook.Char2.Capstone.P01.verifier P.toParams.code idx.denote) κ)
        (Chals F p q P.toParams.shape × SimCoins F (ell p q) P.toParams.shape)
        (M03.simOf (Zook.Char2.Capstone.P01.verifier P.toParams.code idx.denote)
          (Zook.Char2.Capstone.M02.psi P.toParams.code idx.denote) Zook.Char2.Capstone.M02.canon) ∧
      Zook.Char2.Capstone.Generic.Targets.privacyFor
        (mkModel P.toParams idx (Zook.Char2.Capstone.P00.prover P.toParams.code idx.denote)
          (Zook.Char2.Capstone.P01.verifier P.toParams.code idx.denote) κ) :=
  target P.toParams idx κ (Zook.Char2.Capstone.C08.rsParams_padHyps P)

end Target

end Zook.Char2.Capstone.M08
