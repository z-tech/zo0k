import Std

/-!
# Zook.Char2 packed frontend: protocol schedule and size accounting

A descriptive schedule of the current Rust ZK01/ZK02 packed Boolean frontend.
This module does NOT define a prover/verifier or instantiate IOPContract.Fulfils.
Counts exclude Merkle hash operations and computational work. Oracle read counts
are for field-symbol locations in an ideal codeword-oracle model; explicit scalar
messages and the full terminal response are accounted for separately.
-/
namespace Zook.Char2.Schedule

structure Parameters where
  variables : Nat
  /-- Rust uses max(1, ceil(log2(number of constraints))). -/
  sumcheckRounds : Nat
  /-- Common query count; auxiliary profiles set padding equal to this. -/
  queries : Nat
  /-- Source Params may have more padding than queries; validation requires
  queries ≤ sourcePadding. Retained demos use equality. -/
  sourcePadding : Nat
  deriving Repr, DecidableEq

def packedWords (p : Parameters) : Nat := (p.variables + 127) / 128

def sourceElements (p : Parameters) : Nat :=
  packedWords p + 128 + 127 + (3 * p.sumcheckRounds + 1)

def productElements : Nat := 4
def squareElements : Nat := 254

/-- Source uses its declared padding; each auxiliary appends q fresh coefficients. -/
def sourceDegreeBound (p : Parameters) : Nat := sourceElements p + p.sourcePadding
def productDegreeBound (p : Parameters) : Nat := productElements + p.queries
def squareDegreeBound (p : Parameters) : Nat := squareElements + p.queries

inductive Phase where
  | source
  | maskSum
  | sumcheckRound (index : Nat)
  | productAuxiliary
  | productResponses
  /-- Ring responses and the square root have no intervening challenge. -/
  | ringResponsesAndSquareAuxiliary
  | squareResponses
  /-- Three blinder oracles and one aggregate scalar, before a single challenge. -/
  | jointBlindersAndAggregate
  | jointResponseCoefficients
  deriving Repr, DecidableEq, BEq

inductive ChallengeKind where
  /-- Every coordinate includes zero. -/
  | fullFieldVector (length : Nat)
  | fullField
  /-- basecase::challenge rejection-samples zero away. -/
  | nonzeroField
  /-- Three member-specific ordered distinct tuples; a source and its paired
  blinder are queried at the same positions. Domains may have different sizes. -/
  | distinctQueryTuples (members queriesPerMember : Nat)
  deriving Repr, DecidableEq, BEq

def challengeAfter (p : Parameters) : Phase → ChallengeKind
  | .source => .fullFieldVector p.sumcheckRounds
  | .sumcheckRound _ => .fullField
  | .jointResponseCoefficients => .distinctQueryTuples 3 p.queries
  | _ => .nonzeroField

/-- Public-coin interpretation of the actual Fiat–Shamir schedule. This defines
no equivalence between hash-derived challenges and independent public coins.
There is no extra challenge between ring responses and square commitment. -/
def schedule (p : Parameters) : List Phase :=
  [.source, .maskSum] ++
  (List.range p.sumcheckRounds).map Phase.sumcheckRound ++
  [.productAuxiliary, .productResponses, .ringResponsesAndSquareAuxiliary,
   .squareResponses, .jointBlindersAndAggregate, .jointResponseCoefficients]

theorem schedule_length (p : Parameters) :
    (schedule p).length = p.sumcheckRounds + 8 := by
  simp [schedule, Nat.add_comm, Nat.add_left_comm]

/-- The three original oracles contain source, product auxiliary and square
auxiliary codewords. The joint terminal creates three independently blinded
codewords. Each of these SIX oracles is read at q distinct locations. -/
def codewordOracleCount : Nat := 6
def codewordReads (p : Parameters) : Nat := codewordOracleCount * p.queries

/-- Actual prover/auxiliary values in coefficients, not encoded codeword symbols:
source, product and square response coefficient vectors are all sent in full. -/
def responseCoefficients (p : Parameters) : Nat :=
  sourceDegreeBound p + productDegreeBound p + squareDegreeBound p

/-- mu + 3 coefficients per sumcheck round + 2 product responses + 128 ring
responses + 127 square responses + 1 joint aggregate scalar. No individual
source/product/square blinder evaluation is sent. -/
def scalarMessages (p : Parameters) : Nat :=
  1 + 3 * p.sumcheckRounds + 2 + 128 + 127 + 1

def explicitFieldElements (p : Parameters) : Nat :=
  scalarMessages p + responseCoefficients p

/-- If explicit messages are encoded as field-symbol proof strings and read in
full, the query accounting must include these symbols as well as codewords.
This formula is accounting, not an IOPContract.QueryComplexity theorem. -/
def totalFieldSymbolsRead (p : Parameters) : Nat :=
  explicitFieldElements p + codewordReads p

theorem codeword_reads_six (p : Parameters) : codewordReads p = 6 * p.queries := rfl

theorem scalar_message_count (p : Parameters) :
    scalarMessages p = 3 * p.sumcheckRounds + 259 := by
  unfold scalarMessages
  omega

/-- One authenticated opening: 16-byte field value, 32-byte salt and one
32-byte sibling per Merkle level. Pairing means two such openings per query. -/
def openingBytes (depth : Nat) : Nat := 16 + 32 + 32 * depth

/-- Current wire bytes, when the supplied depths are those of the three member
code domains. 168 = ZK magic 4 + two auxiliary roots 64 + ZJ magic 4 + three
blinder roots 96. The original source root is in the public statement, excluded.
ZK01/ZK02 have the same length for fixed layout; their transcript hashes differ.
Neither canonical public circuit encoding nor private witness is proof payload. -/
def proofBytes (p : Parameters) (sourceDepth productDepth squareDepth : Nat) : Nat :=
  168 + 16 * explicitFieldElements p +
  2 * p.queries * (openingBytes sourceDepth + openingBytes productDepth + openingBytes squareDepth)

/-- The retained 24-round Keccak circuit: 40000 bits, 38656 rows padded to
2^16 for sumcheck; four EXPERIMENTAL queries, not an assessed security profile. -/
def keccakExample : Parameters := ⟨40000, 16, 4, 4⟩

end Zook.Char2.Schedule
