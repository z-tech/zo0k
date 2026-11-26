import Zook.Base
import Zook.Instances.Base

/-!
Concrete component goals for the Reed--Solomon specialization of the current
Zook reference model. Every declaration ending in `Target` is an UNPROVED
proposition, not a theorem. No protocol or security certificate is supplied.
The generic code model remains available in Zook.Encoding; this finite profile
gives a smaller first proof task with explicit dimensions and domain conditions.
-/
namespace Zook.Targets

structure Parameters where
  rounds : Nat
  mainLength : Nat
  mainRandomness : Nat
  mainDomain : Nat
  maskLength : Nat
  maskRandomness : Nat
  maskDomain : Nat
  oldMasks : Nat
  sideConstraints : Nat
  coefficients : Nat
  mainQueries : Nat
  maskQueries : Nat
  deriving Repr, DecidableEq

variable {F : Type} [Field F]

/-- Conditions for this component profile. They are not a security-level claim.
Global query reuse, error budgets and the complete protocol still need proofs. -/
def Admissible (p : Parameters) (dom : Fin p.mainDomain → F)
    (maskDom : Fin p.maskDomain → F) : Prop :=
  (2 : F) ≠ 0 ∧
  0 < p.rounds ∧ 0 < p.mainLength ∧ 0 < p.maskLength ∧
  3 ≤ p.coefficients ∧ p.maskLength ≤ p.coefficients ∧
  p.mainLength + p.mainRandomness ≤ p.mainDomain ∧
  p.maskLength + p.maskRandomness ≤ p.maskDomain ∧
  0 < p.mainQueries ∧ p.mainQueries ≤ p.mainRandomness ∧
  0 < p.maskQueries ∧ p.maskQueries ≤ p.maskRandomness ∧
  Function.Injective dom ∧ (∀ i, dom i ≠ 0) ∧
  Function.Injective maskDom ∧ (∀ i, maskDom i ≠ 0)

def mainCode (p : Parameters) (dom : Fin p.mainDomain → F) :
    ZKEnc F (Fin p.mainLength) (Fin p.mainRandomness) (Fin p.mainDomain) Unit :=
  ZKEnc.reedSolomon dom

def maskCode (p : Parameters) (dom : Fin p.maskDomain → F) :
    ZKEnc F (Fin p.maskLength) (Fin p.maskRandomness) (Fin p.maskDomain) Unit :=
  ZKEnc.reedSolomon dom

abbrev SourceInstance (F : Type) (p : Parameters) :=
  Inst F (Cube p.rounds × Fin p.mainLength) (Fin p.maskLength)
    (Fin p.oldMasks) (Fin p.sideConstraints)

abbrev SourceOracles (F : Type) (p : Parameters) :=
  Orc F (Fin p.mainDomain) (Cube p.rounds × Unit)
    (Fin p.maskDomain) Unit (Fin p.oldMasks)

abbrev SourceWitness (F : Type) (p : Parameters) :=
  Wit F (Cube p.rounds × Fin p.mainLength) (Cube p.rounds × Fin p.mainRandomness)
    (Fin p.maskLength) (Fin p.maskRandomness) (Fin p.oldMasks)

abbrev SumcheckCoins (F : Type) (p : Parameters) :=
  Sumcheck.Coins F (Fin p.maskRandomness) p.rounds p.maskLength

abbrev SumcheckMessages (F : Type) (p : Parameters) :=
  Sumcheck.Msgs F (Fin p.maskDomain) Unit p.rounds p.coefficients

abbrev SumcheckChallenges (F : Type) (p : Parameters) :=
  Sumcheck.Chals F p.rounds

abbrev TerminalCoins (F : Type) (p : Parameters) :=
  Base.Coins F (Fin p.mainLength) (Fin p.mainRandomness)
    (Fin p.maskLength) (Fin p.maskRandomness) (Fin p.oldMasks ⊕ Fin p.rounds)

def SourceRelation (p : Parameters) (dom : Fin p.mainDomain → F)
    (maskDom : Fin p.maskDomain → F) (x : SourceInstance F p)
    (y : SourceOracles F p) (w : SourceWitness F p) : Prop :=
  Rel ((mainCode p dom).encodeInt p.rounds) (maskCode p maskDom).encode x y w

/-- C01: all message and mask coefficients are determined by a full codeword. -/
def MainEncodingInjectiveTarget (p : Parameters) (dom : Fin p.mainDomain → F) : Prop :=
  Function.Injective (fun fr : (Fin p.mainLength → F) × (Fin p.mainRandomness → F) =>
    (mainCode p dom).encode fr.1 fr.2)

/-- C02: the corresponding target for the mask code. -/
def MaskEncodingInjectiveTarget (p : Parameters) (dom : Fin p.maskDomain → F) : Prop :=
  Function.Injective (fun fr : (Fin p.maskLength → F) × (Fin p.maskRandomness → F) =>
    (maskCode p dom).encode fr.1 fr.2)

/-- C03: perfect privacy for at most mainRandomness distinct codeword positions.
This is the existing fixed-query-set notion, not adaptive whole-view privacy. -/
def MainCodePrivacyTarget [Fintype F] (p : Parameters)
    (dom : Fin p.mainDomain → F) : Prop :=
  (mainCode p dom).IsZK p.mainRandomness 0

/-- C04: perfect fixed-query-set privacy for the mask code. -/
def MaskCodePrivacyTarget [Fintype F] (p : Parameters)
    (dom : Fin p.maskDomain → F) : Prop :=
  (maskCode p dom).IsZK p.maskRandomness 0

/-- C05: the concrete RS distance lower bound needed by proximity arguments. -/
def MainDistanceTarget (p : Parameters) (dom : Fin p.mainDomain → F) : Prop :=
  ∀ fr gr : (Fin p.mainLength → F) × (Fin p.mainRandomness → F), fr ≠ gr →
    1 - ((p.mainLength + p.mainRandomness - 1 : Nat) : ℝ) / p.mainDomain ≤
      relDist ((mainCode p dom).encode fr.1 fr.2) ((mainCode p dom).encode gr.1 gr.2)

/-- C06: the corresponding distance target for the mask code. -/
def MaskDistanceTarget (p : Parameters) (dom : Fin p.maskDomain → F) : Prop :=
  ∀ fr gr : (Fin p.maskLength → F) × (Fin p.maskRandomness → F), fr ≠ gr →
    1 - ((p.maskLength + p.maskRandomness - 1 : Nat) : ℝ) / p.maskDomain ≤
      relDist ((maskCode p dom).encode fr.1 fr.2) ((maskCode p dom).encode gr.1 gr.2)

/-- S01: actual coefficient messages exist for the existing honest semantics.
An implementation must construct them causally; existence alone is insufficient. -/
def HonestMessagesTarget (p : Parameters) (maskDom : Fin p.maskDomain → F) : Prop :=
  Sumcheck.HonestExists (L := Fin p.mainLength) (R := Fin p.mainRandomness)
    (N := Fin p.oldMasks) (T := Fin p.sideConstraints)
    (maskCode p maskDom) (Sumcheck.MaskWeights.fixed F p.rounds) p.coefficients

/-- S02: the existing sumcheck relation-preservation and check-consistency goal. -/
def SumcheckCompletenessTarget (p : Parameters) (dom : Fin p.mainDomain → F)
    (maskDom : Fin p.maskDomain → F) : Prop :=
  Sumcheck.Complete (N := Fin p.oldMasks) (T := Fin p.sideConstraints)
    (mainCode p dom) (maskCode p maskDom)
    (Sumcheck.MaskWeights.fixed F p.rounds) p.coefficients

/-- S03: the polynomial function sent in round j uses only earlier gamma values.
This does not by itself make an arbitrary choice of coefficient representation causal. -/
def HonestRoundCausalityTarget (p : Parameters) : Prop :=
  ∀ (x : SourceInstance F p) (w : SourceWitness F p) (coins : SumcheckCoins F p)
    (c c' : SumcheckChallenges F p) (j : Fin p.rounds),
    c.ε = c'.ε → (∀ i : Fin p.rounds, i < j → c.γ i = c'.γ i) →
    ∀ z : F,
      Sumcheck.honestRound (Sumcheck.MaskWeights.fixed F p.rounds) x w coins c j z =
      Sumcheck.honestRound (Sumcheck.MaskWeights.fixed F p.rounds) x w coins c' j z

/-- S04: combine the honest sumcheck with the already-proved Base.complete.
This is reference acceptance, not a statement about a shared-interface IOP yet. -/
def CombinedHonestAcceptanceTarget [DecidableEq F] (p : Parameters)
    (dom : Fin p.mainDomain → F) (maskDom : Fin p.maskDomain → F) : Prop :=
  ∀ (x : SourceInstance F p) (y : SourceOracles F p) (w : SourceWitness F p),
    SourceRelation p dom maskDom x y w →
    ∀ (coins : SumcheckCoins F p) (cs : SumcheckChallenges F p)
      (ms : SumcheckMessages F p),
      Sumcheck.IsHonest (maskCode p maskDom) (Sumcheck.MaskWeights.fixed F p.rounds)
        x w coins cs ms →
      ∀ (baseCoins : TerminalCoins F p) (gamma : F)
        (xs : Fin p.mainQueries → Fin p.mainDomain)
        (ys : Fin p.maskQueries → Fin p.maskDomain),
        let x' := Sumcheck.outInst (Sumcheck.MaskWeights.fixed F p.rounds) x cs
          (Sumcheck.claim (Sumcheck.claim0 x ms cs) (fun j => peval (ms.h j)) cs.γ p.rounds)
        let w' := Sumcheck.outWit w coins cs
        Thm1.Accepts (mainCode p dom) (maskCode p maskDom)
          (Sumcheck.MaskWeights.fixed F p.rounds) x y ms cs
          (Base.honest1 (mainCode p dom) (maskCode p maskDom) x' baseCoins)
          gamma (Base.honest2 w' baseCoins gamma) xs ys

end Zook.Targets
