import Zook.ComponentTargets
import Review.IOPContract

/-!
Representation and execution obligations for the existing sumcheck/base
reference. An Adapter contains candidate data only; all agreement properties
below are unproved targets. Initial source oracles are PROOF data, never part
of the public SourceInstance. This reference component is not yet the complete
R1CS protocol: its source witness includes already-chosen encoding randomness.
-/
namespace Zook.Targets
open IOPContract

structure ReferenceProof (F : Type) (p : Parameters) where
  source : SourceOracles F p
  sumcheck : SumcheckMessages F p
  terminalFirst : Base.Msg1 F (Fin p.mainDomain) Unit (Fin p.maskDomain) Unit
    (Fin p.oldMasks ⊕ Fin p.rounds) (Fin p.sideConstraints)
  terminalSecond : Base.Msg2 F (Fin p.mainLength) (Fin p.mainRandomness)
    (Fin p.maskLength) (Fin p.maskRandomness) (Fin p.oldMasks ⊕ Fin p.rounds)

structure ReferenceChallenges (F : Type) (p : Parameters) where
  sumcheck : SumcheckChallenges F p
  combination : F
  mainPositions : Fin p.mainQueries → Fin p.mainDomain
  maskPositions : Fin p.maskQueries → Fin p.maskDomain

/-- Each constructor denotes ONE field element, including interleaved entries. -/
inductive Cell (p : Parameters) where
  | sourceMain (position : Fin p.mainDomain) (row : Cube p.rounds)
  | sourceMask (mask : Fin p.oldMasks) (position : Fin p.maskDomain)
  | sumMask (round : Fin p.rounds) (position : Fin p.maskDomain)
  | sumMu
  | sumCoefficient (round : Fin p.rounds) (coefficient : Fin p.coefficients)
  | baseMain (position : Fin p.mainDomain)
  | baseMask (mask : Fin p.oldMasks ⊕ Fin p.rounds) (position : Fin p.maskDomain)
  | baseMu
  | baseMuSide (mask : Fin p.oldMasks ⊕ Fin p.rounds) (constraint : Fin p.sideConstraints)
  | responseMain (coefficient : Fin p.mainLength)
  | responseRandom (coefficient : Fin p.mainRandomness)
  | responseMask (mask : Fin p.oldMasks ⊕ Fin p.rounds) (coefficient : Fin p.maskLength)
  | responseMaskRandom (mask : Fin p.oldMasks ⊕ Fin p.rounds)
      (coefficient : Fin p.maskRandomness)

/-- Zero-based prover-message index; the complete reference has k+3 messages. -/
def Cell.round {p : Parameters} : Cell p → Nat
  | .sourceMain _ _ | .sourceMask _ _ | .sumMask _ _ | .sumMu => 0
  | .sumCoefficient j _ => j.val + 1
  | .baseMain _ | .baseMask _ _ | .baseMu | .baseMuSide _ _ => p.rounds + 1
  | .responseMain _ | .responseRandom _ | .responseMask _ _ | .responseMaskRandom _ _ =>
      p.rounds + 2

def cellValue {F : Type} {p : Parameters} (tr : ReferenceProof F p) : Cell p → F
  | .sourceMain pos row => tr.source.f pos (row, ())
  | .sourceMask i pos => tr.source.ξ i pos ()
  | .sumMask j pos => tr.sumcheck.s j pos ()
  | .sumMu => tr.sumcheck.μt
  | .sumCoefficient j i => tr.sumcheck.h j i
  | .baseMain pos => tr.terminalFirst.g pos ()
  | .baseMask i pos => tr.terminalFirst.s i pos ()
  | .baseMu => tr.terminalFirst.μ'
  | .baseMuSide i j => tr.terminalFirst.μc' i j
  | .responseMain i => tr.terminalSecond.f i
  | .responseRandom i => tr.terminalSecond.r i
  | .responseMask i j => tr.terminalSecond.ξ i j
  | .responseMaskRandom i j => tr.terminalSecond.ρ i j

/-- All explicit fields are read; oracle entries are read at the sampled positions.
All 2^k scalar coordinates of a sampled interleaved source block are included. -/
def expectedRead {F : Type} {p : Parameters} (c : ReferenceChallenges F p) : Cell p → Prop
  | .sourceMain pos _ | .baseMain pos => ∃ j, c.mainPositions j = pos
  | .sourceMask _ pos | .sumMask _ pos | .baseMask _ pos => ∃ j, c.maskPositions j = pos
  | _ => True

/-- Equality of the first n reference challenges, including their precise order. -/
def ReferencePrefixEq {F : Type} {p : Parameters} (n : Nat)
    (c c' : ReferenceChallenges F p) : Prop :=
  (1 ≤ n → c.sumcheck.ε = c'.sumcheck.ε) ∧
  (∀ j : Fin p.rounds, j.val + 2 ≤ n → c.sumcheck.γ j = c'.sumcheck.γ j) ∧
  (p.rounds + 2 ≤ n → c.combination = c'.combination) ∧
  (p.rounds + 3 ≤ n →
    c.mainPositions = c'.mainPositions ∧ c.maskPositions = c'.maskPositions)

abbrev ScalarAddress (len : Nat → Nat) (rounds : Nat) :=
  Sigma (fun j : Fin rounds => Fin (len (j.val + 1)))

/-- Candidate representation data. No agreement or security properties are fields. -/
structure Adapter (F : Type) (p : Parameters) where
  len : Nat → Nat
  Rand : Nat → Type
  Coins : Type
  protocol : IOP (SourceInstance F p) (SourceWitness F p) (fun _ => F) len Rand Coins
  decodeProof : Seq (ProofString (fun _ => F) len) protocol.rounds → ReferenceProof F p
  decodeChallenges : Seq Rand protocol.rounds → ReferenceChallenges F p
  position : Cell p → ScalarAddress len protocol.rounds
  splitCoins : Coins → SumcheckCoins F p × TerminalCoins F p

variable {F : Type} [Field F] {p : Parameters}

/-- A01: exact round/position representation and values; no untracked positions. -/
def LayoutAgreementTarget (a : Adapter F p) : Prop :=
  a.protocol.rounds = p.rounds + 3 ∧
  Function.Bijective a.position ∧
  (∀ cell, (a.position cell).1.val = cell.round) ∧
  ∀ pf cell, pf (a.position cell).1 (a.position cell).2 = cellValue (a.decodeProof pf) cell

/-- A02: all reference challenges occur once, with no earlier raw challenge
revealing future information. Equip both sides with their actual uniform laws
when using this structural target in a probabilistic theorem. -/
def ChallengeAgreementTarget (a : Adapter F p) : Prop :=
  Function.Bijective a.decodeChallenges ∧
  ∀ rho rho' n (hn : n ≤ a.protocol.rounds),
    rho.take n hn = rho'.take n hn ↔
      ReferencePrefixEq n (a.decodeChallenges rho) (a.decodeChallenges rho')

/-- A03: the candidate's honest randomness is exactly the two independent
reference randomness vectors, not an assumed correlated or empty supply. -/
def CoinAgreementTarget (a : Adapter F p) : Prop :=
  Function.Bijective a.splitCoins

/-- A04: exact read-set agreement for every proof, not only honest executions. -/
def QueryAgreementTarget (a : Adapter F p) : Prop :=
  ∀ x rho pf cell,
    (((a.protocol.verifier x rho).run pf).2 (a.position cell).1 (a.position cell).2).isSome
      = true ↔ expectedRead (a.decodeChallenges rho) cell

/-- A05: actual decision agrees with the existing concrete reference predicate. -/
def DecisionAgreementTarget [DecidableEq F] (a : Adapter F p)
    (dom : Fin p.mainDomain → F) (maskDom : Fin p.maskDomain → F) : Prop :=
  ∀ x pf rho,
    let tr := a.decodeProof pf
    let c := a.decodeChallenges rho
    a.protocol.decision x pf rho = true ↔
      Thm1.Accepts (mainCode p dom) (maskCode p maskDom)
        (Sumcheck.MaskWeights.fixed F p.rounds) x tr.source tr.sumcheck c.sumcheck
        tr.terminalFirst c.combination tr.terminalSecond c.mainPositions c.maskPositions

/-- A06: honest messages and source encodings agree with the existing algorithms.
This is a reference-component target; fresh source encoding in a complete R1CS
protocol must additionally be generated and bound by that construction. -/
def HonestAgreementTarget (a : Adapter F p)
    (dom : Fin p.mainDomain → F) (maskDom : Fin p.maskDomain → F) : Prop :=
  ∀ x w coins rho,
    let tr := a.decodeProof (a.protocol.honest x w coins rho)
    let c := a.decodeChallenges rho
    let sc := (a.splitCoins coins).1
    let bc := (a.splitCoins coins).2
    let x' := Sumcheck.outInst (Sumcheck.MaskWeights.fixed F p.rounds) x c.sumcheck
      (Sumcheck.claim (Sumcheck.claim0 x tr.sumcheck c.sumcheck)
        (fun j => peval (tr.sumcheck.h j)) c.sumcheck.γ p.rounds)
    let w' := Sumcheck.outWit w sc c.sumcheck
    tr.source.f = (mainCode p dom).encodeInt p.rounds w.f w.r ∧
    (∀ i, tr.source.ξ i = (maskCode p maskDom).encode (w.ξ i) (w.ρ i)) ∧
    Sumcheck.IsHonest (maskCode p maskDom) (Sumcheck.MaskWeights.fixed F p.rounds)
      x w sc c.sumcheck tr.sumcheck ∧
    tr.terminalFirst = Base.honest1 (mainCode p dom) (maskCode p maskDom) x' bc ∧
    tr.terminalSecond = Base.honest2 w' bc c.combination

end Zook.Targets
