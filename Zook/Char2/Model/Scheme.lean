import Zook.Char2.Model.Relation

/-! # The committed-code interface the bizook IOP is built against

The bizook protocol (`rust/bizook`) commits to columns of a Reed–Solomon code
(the LCH14 additive-FFT encoding over an 𝔽₂-subspace of GF(2^128)) in a capped
Merkle tree, then runs folding sumchecks and query openings. To keep the
protocol construction independent of the (large, char-2-specific) code and
commitment formalization, the IOP is built against this abstract interface and
instantiated later from the z-lean substrate (`LinearCodes` + `VectorCommitment`).

This file includes perfect position binding and a decode-after-encode law in
addition to linearity and opening completeness. They are assumptions of this
idealized interface, not proved properties of a cryptographic Merkle tree.
`CommitmentBoundary` proves that unconditional binding and complete openings
force injectivity: a fixed-size hash root cannot instantiate this interface for
larger message spaces. The ideal IOP should use oracle access; computational
Merkle binding and its bad-collision event belong to a separate compiler proof.
Decode-after-encode alone is neither a proximity result nor an extractor. -/
namespace Zook.Char2.Model

/-- An abstract committed linear-code scheme over `F`: encode a column's
coefficient vector to a codeword on the evaluation domain, and commit to the
full `cols × domain` matrix. Instantiated by the char-2 LCH14 RS code + capped
Merkle tree from z-lean. -/
structure CodeCommit (F : Type) [Field F] where
  /-- evaluation-domain size `D` -/
  domain : Nat
  /-- message length (coefficients per column) `m` -/
  msgLen : Nat
  /-- number of committed columns -/
  cols : Nat
  /-- encode a length-`msgLen` coefficient vector to a length-`domain` codeword -/
  encode : (Fin msgLen → F) → (Fin domain → F)
  /-- opaque commitment (a Merkle root) -/
  Commitment : Type
  /-- commit to the `cols × domain` encoded matrix -/
  commit : (Fin cols → Fin domain → F) → Commitment
  /-- whether "the committed row at domain point `i` equals `v`" is a valid
  opening of `cm` (a verified Merkle path in the instantiation) -/
  verifyOpen : Commitment → (i : Fin domain) → (Fin cols → F) → Prop
  /-- honest openings verify: the real row opens under the real commitment -/
  openComplete : ∀ (M : Fin cols → Fin domain → F) (i : Fin domain),
    verifyOpen (commit M) i (fun c => M c i)
  /-- **position binding**: at each location at most one value opens. (In the
  z-lean instantiation this holds under the hash's injectivity/collision laws.) -/
  binding : ∀ (cm : Commitment) (i : Fin domain) (v v' : Fin cols → F),
    verifyOpen cm i v → verifyOpen cm i v' → v = v'
  /-- a left inverse of `encode`: recovers the message from a codeword -/
  decode : (Fin domain → F) → (Fin msgLen → F)
  /-- `encode` is injective — honest codewords decode back to their message.
  This is the extractability backbone; *unique-decoding proximity* for words
  merely close to the code is a separate soundness obligation discharged by the
  z-lean char-2 code object. -/
  decode_encode : ∀ (m : Fin msgLen → F), decode (encode m) = m
  /-- the encoding is additive (completeness-side law) -/
  encode_add : ∀ (a b : Fin msgLen → F) (x : Fin domain),
    encode (fun k => a k + b k) x = encode a x + encode b x
  /-- the encoding sends the zero message to the zero codeword -/
  encode_zero : ∀ x : Fin domain, encode (fun _ => 0) x = 0
  /-- the encoding is homogeneous (completeness-side law) -/
  encode_smul : ∀ (c : F) (a : Fin msgLen → F) (x : Fin domain),
    encode (fun k => c * a k) x = c * encode a x

namespace CodeCommit

variable {F : Type} [Field F] (S : CodeCommit F)

/-- The RS rate `msgLen / domain` as a rational (used in the query-error budget). -/
def rate : ℚ := (S.msgLen : ℚ) / (S.domain : ℚ)

end CodeCommit
end Zook.Char2.Model
