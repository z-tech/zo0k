import Review.EID
import CredentialPolicy.Disclosure

/-!
Root-disclosure-array authentication for the scalar profile. Legacy StatementG is
unchanged so its prior compatibility theorem remains meaningful. The structured
profile preserves legacy disclosure hashing and adds concrete payload membership.
The canonical profile uses versioned, unambiguous disclosure bytes; it implies the
legacy profile only when those bytes agree with the legacy encoding.
-/
namespace Zook.EID
namespace Structured
open CredentialPolicy.Disclosure

/-- The existing hash pipeline, now named to make byte-level compatibility explicit. -/
def digest (Pr : Primitives) (bytes : Bytes) : Bytes :=
  Pr.b64 (Pr.sha256 (Pr.b64 bytes))

/-- Strengthen the original statement without changing its hash or signature semantics. -/
def Statement (S : SigScheme) (Pr : Primitives) (render : Value → Bytes)
    (pub : PubG S) (w : WitG S) : Prop :=
  StatementG S Pr render pub w ∧
  (rootDigests w.c).isSome = true ∧
  ∀ o ∈ w.openings,
    containsDigest w.c o.sdOffset (digest Pr (claimBytes render o)) = true

/-- Unconditional refinement: structured acceptance always entails the old statement. -/
theorem Statement.legacy {S : SigScheme} {Pr : Primitives} {render : Value → Bytes}
    {pub : PubG S} {w : WitG S} (h : Statement S Pr render pub w) :
    StatementG S Pr render pub w := h.1

/-- Reverse implication needs precisely the additional payload-membership checks. -/
theorem statement_iff_legacy {S : SigScheme} {Pr : Primitives} {render : Value → Bytes}
    (pub : PubG S) (w : WitG S)
    (valid : (rootDigests w.c).isSome = true)
    (members : ∀ o ∈ w.openings,
      containsDigest w.c o.sdOffset (digest Pr (claimBytes render o)) = true) :
    Statement S Pr render pub w ↔ StatementG S Pr render pub w :=
  ⟨And.left, fun h => ⟨h, valid, members⟩⟩

/-- Each admitted opening identifies an entry in the concrete parser's root array. -/
theorem Statement.authenticated_entry {S : SigScheme} {Pr : Primitives}
    {render : Value → Bytes} {pub : PubG S} {w : WitG S}
    (h : Statement S Pr render pub w) (o : Opening) (mem : o ∈ w.openings) :
    ∃ entries, rootDigests w.c = some entries ∧
      ⟨digest Pr (claimBytes render o), o.sdOffset⟩ ∈ entries :=
  containsDigest_entry w.c o.sdOffset _ (h.2.2 o mem)

/-- The structured profile retains the shared executable policy meaning. -/
theorem Statement.policy_meaning {S : SigScheme} {Pr : Primitives}
    {render : Value → Bytes} {pub : PubG S} {w : WitG S}
    (h : Statement S Pr render pub w) :
    pub.policy.meaning [Opening.claims w.openings] := h.1.policy_meaning

/-- For the embedded age example, the stronger profile implies the original relation. -/
theorem Statement.over18_legacy {S : SigScheme} {Pr : Primitives}
    {render : Value → Bytes} (hr : ∀ n, render (.int n) = Pr.renderDob n)
    (pub : Pub S) (w : Wit S)
    (h : Statement S Pr render (pub.generalize Pr) w.generalize) :
    Zook.EID.Statement S Pr pub w := (statement_eq_over18 hr pub w).mp h.1

/-- Project exactly the fields authenticated by canonical disclosure hashing. -/
def openingValue (o : Opening) : OpeningValue := ⟨o.salt, o.name, o.value⟩

/-- Reuse the unchanged credential core with an empty opening list and true policy.
This removes only disclosure/policy checks; issuer/type/device checks stay intact.
-/
def Core (S : SigScheme) (Pr : Primitives) (pub : PubG S) (w : WitG S) : Prop :=
  StatementG S Pr (fun _ => []) { pub with policy := .tt } { w with openings := [] }

/-- A versioned canonical profile. Encoding is concrete, not supplied by the prover.
The raw-slice condition is retained explicitly for compatibility with the old relation.
There is no claim that existing noncanonical disclosures have the same hashes.
-/
def CanonicalStatement (S : SigScheme) (Pr : Primitives) (pub : PubG S) (w : WitG S) : Prop :=
  Core S Pr pub w ∧
  (w.openings.map Opening.name).Nodup ∧
  pub.policy.eval (lookup w.openings) = true ∧
  (rootDigests w.c).isSome = true ∧
  ∀ o ∈ w.openings,
    0 < o.sdOffset ∧ o.sdOffset < w.c.length ∧ 16 ≤ o.salt.length ∧
    ∃ encoded, encodeOpening (openingValue o) = some encoded ∧
      digest Pr encoded = slice w.c o.sdOffset 43 ∧
      containsDigest w.c o.sdOffset (digest Pr encoded) = true

/-- Canonical acceptance still proves the shared policy meaning. -/
theorem CanonicalStatement.policy_meaning {S : SigScheme} {Pr : Primitives}
    {pub : PubG S} {w : WitG S} (h : CanonicalStatement S Pr pub w) :
    pub.policy.meaning [Opening.claims w.openings] :=
  (policy_meaning_iff pub.policy w.openings h.2.1).mp h.2.2.1

/-- Canonical openings decode to the exact typed salt, name and value. -/
theorem CanonicalStatement.roundtrip {S : SigScheme} {Pr : Primitives}
    {pub : PubG S} {w : WitG S} (h : CanonicalStatement S Pr pub w)
    (o : Opening) (mem : o ∈ w.openings) :
    ∃ encoded, encodeOpening (openingValue o) = some encoded ∧
      decodeOpening encoded = some (openingValue o) := by
  obtain ⟨_, _, _, encoded, encoding, _, _⟩ := h.2.2.2.2 o mem
  exact ⟨encoded, encoding, encodeOpening_roundtrip _ _ encoding⟩

/-- Encoding compatibility is necessary when comparing the two hashing profiles. -/
theorem CanonicalStatement.to_structured {S : SigScheme} {Pr : Primitives}
    {pub : PubG S} {w : WitG S} {render : Value → Bytes}
    (h : CanonicalStatement S Pr pub w)
    (compatible : ∀ o ∈ w.openings,
      encodeOpening (openingValue o) = some (claimBytes render o)) :
    Statement S Pr render pub w := by
  obtain ⟨core, unique, policy, valid, openings⟩ := h
  obtain ⟨header, hdec, hi1, hi2, hd1, hd2, _, _, vct, key, sig, _, dev1, dev2⟩ := core
  have checks : ∀ o ∈ w.openings,
      0 < o.sdOffset ∧ o.sdOffset < w.c.length ∧ 16 ≤ o.salt.length ∧
      digest Pr (claimBytes render o) = slice w.c o.sdOffset 43 ∧
      containsDigest w.c o.sdOffset (digest Pr (claimBytes render o)) = true := by
    intro o mem
    obtain ⟨h1, h2, hs, encoded, encoding, hash, member⟩ := openings o mem
    have equal : encoded = claimBytes render o := Option.some.inj (encoding.symm.trans (compatible o mem))
    subst encoded
    exact ⟨h1, h2, hs, hash, member⟩
  constructor
  · refine ⟨header, hdec, hi1, hi2, hd1, hd2, ?_, unique, vct, key, sig, policy, dev1, dev2⟩
    intro o mem
    obtain ⟨h1, h2, hs, hash, _⟩ := checks o mem
    exact ⟨h1, h2, hs, hash⟩
  · refine ⟨valid, ?_⟩
    intro o mem
    exact (checks o mem).2.2.2.2

end Structured
end Zook.EID
