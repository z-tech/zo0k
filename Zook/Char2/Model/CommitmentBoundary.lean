import Zook.Char2.Model.Scheme
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Lean.Elab.Tactic.Omega

/-! # Perfect position binding cannot compress arbitrary messages

`CodeCommit.binding` is unconditional uniqueness, not computational collision
resistance. Together with honest opening completeness it forces the commitment
map itself to be injective. The additional decoding law makes the map from
message matrices to roots injective too. Consequently this interface cannot be
instantiated by fixed-size hash roots when there are more messages than roots.

This is an obstruction theorem about the existing interface, not a proposed
weakening of it. Ideal IOP oracles and the external Merkle/hash compilation must
have separate security statements. -/
namespace Zook.Char2.Model.CodeCommit

variable {F : Type} [Field F] (S : CodeCommit F)

/-- Unconditional position binding and complete honest openings already force
injectivity on every matrix, without even restricting to valid codewords. -/
theorem commit_injective : Function.Injective S.commit := by
  intro M N same
  funext c i
  have rows := S.binding (S.commit M) i (fun j => M j i) (fun j => N j i)
    (S.openComplete M i) (by rw [same]; exact S.openComplete N i)
  exact congrFun rows c

/-- Commit the columnwise encodings of a message matrix. -/
def commitEncoded (messages : Fin S.cols → Fin S.msgLen → F) : S.Commitment :=
  S.commit (fun c => S.encode (messages c))

/-- Decode-after-encode transfers perfect root injectivity to the actual
coefficient/message matrices. -/
theorem commitEncoded_injective : Function.Injective S.commitEncoded := by
  intro M N same
  have encoded := S.commit_injective same
  funext c
  have column := congrArg (fun table => S.decode (table c)) encoded
  simpa only [S.decode_encode] using column

/-- No finite perfectly binding scheme of this interface can have fewer roots
than message matrices. This uses no encoding-linearity assumptions. -/
theorem message_card_le_commitment [Fintype F] [Fintype S.Commitment] :
    (Fintype.card F) ^ (S.msgLen * S.cols) ≤ Fintype.card S.Commitment := by
  have bound := Fintype.card_le_of_injective S.commitEncoded S.commitEncoded_injective
  simpa only [Fintype.card_fun, Fintype.card_fin, ← pow_mul] using bound

/-- Concrete cardinality mismatch makes the existing structure impossible. -/
theorem impossible_of_fewer_commitments [Fintype F] [Fintype S.Commitment]
    (tooSmall : Fintype.card S.Commitment < (Fintype.card F) ^ (S.msgLen * S.cols)) : False :=
  (Nat.not_lt_of_ge S.message_card_le_commitment) tooSmall

/-- In particular, 256-bit roots cannot satisfy this unconditional interface
for three or more GF(2^128) message cells. This says nothing against
computational collision resistance of SHA-256; that is a different property. -/
theorem impossible_gf128_root256 [Fintype F] [Fintype S.Commitment]
    (fieldCard : Fintype.card F = 2^128)
    (rootCard : Fintype.card S.Commitment = 2^256)
    (cells : 3 ≤ S.msgLen * S.cols) : False := by
  apply S.impossible_of_fewer_commitments
  rw [fieldCard, rootCard, ← pow_mul]
  have exponents : 256 < 128 * (S.msgLen * S.cols) := by omega
  exact Nat.pow_lt_pow_right (by decide) exponents

end Zook.Char2.Model.CodeCommit
