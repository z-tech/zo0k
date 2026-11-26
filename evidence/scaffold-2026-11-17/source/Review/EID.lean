import Review.R1CS
import Review.Encoding
import CredentialPolicy

/-!
# The e-ID statement "age > 18" (eid-privacy/pq-np-statement, `report/index.typ`)

The predicate the proof system is used for, transcribed from the report's pseudo-code. Cryptographic
and encoding primitives are parameters: this file pins down *how they are combined*, and each
primitive needs its own reference (FIPS 180-4, FIPS 186-5, FIPS 204, FIPS 205, RFC 4648 §5, RFC 8259).

Things the report leaves open, made explicit here as parameters or extra fields:

* `pkD` is used by the pseudo-code but appears in neither the public inputs nor the witness list.
  It is a witness field here.
* "18 years worth of timestamp" is `Primitives.adultAge`. A fixed number of seconds is not the legal
  notion of age, and dates of birth before 1970 are negative, so `dobValue` is a signed integer.
* The textual rendering of `dobValue` inside the disclosure is `Primitives.renderDob`.
* The length of the committed key material is `SigScheme.committed`'s output length.
-/

namespace Zook.EID

abbrev Bytes : Type := List UInt8

def ascii (s : String) : Bytes := s.toUTF8.toList

/-- `b[off .. off+len]`. -/
def slice (b : Bytes) (off len : ℕ) : Bytes := (b.drop off).take len

/-- The signature scheme `Σ ∈ {ECDSA-P256, ML-DSA-65/87, SLH-DSA-*}` (report, Table 1). -/
structure SigScheme where
  PK : Type
  Sig : Type
  /-- `sig_verify(msg, sig, pk)` -/
  verify : Bytes → Sig → PK → Bool
  /-- `sha256` for ECDSA, identity for pure ML-DSA / SLH-DSA -/
  prehash : Bytes → Bytes
  /-- key material as it appears in the header (issuer) and in the credential (device):
  the encoded key, or only the x-coordinate for the ECDSA device key -/
  committed : PK → Bytes

structure Primitives where
  sha256 : Bytes → Bytes
  /-- base64url without padding -/
  b64 : Bytes → Bytes
  b64decode : Bytes → Option Bytes
  /-- the JSON document has `"vct": "<expected>"` at root level -/
  rootContainsVct : Bytes → Bytes → Bool
  renderDob : Int → Bytes
  adultAge : Int

/-- Public inputs `(pk_i, now, t, encoded_header, pk_i_offset, expected_vct)`. -/
structure Pub (S : SigScheme) where
  pkI : S.PK
  now : Int
  t : Bytes
  encodedHeader : Bytes
  pkIOffset : ℕ
  expectedVct : Bytes

/-- Witness `(c, s, dob_salt, dob_sd_offset, dob_value, pk_d_offset, device_s)` plus `pk_d`. -/
structure Wit (S : SigScheme) where
  c : Bytes
  s : S.Sig
  dobSalt : Bytes
  dobSdOffset : ℕ
  dobValue : Int
  pkDOffset : ℕ
  deviceS : S.Sig
  pkD : S.PK

/-- The statement: the verifier accepts iff all six conjuncts of the report hold. -/
def Statement (S : SigScheme) (Pr : Primitives) (pub : Pub S) (w : Wit S) : Prop :=
  ∃ header, Pr.b64decode pub.encodedHeader = some header ∧
    -- range conditions on the offsets and the salt entropy
    0 < pub.pkIOffset ∧ pub.pkIOffset < header.length ∧
    0 < w.dobSdOffset ∧ w.dobSdOffset < w.c.length ∧
    0 < w.pkDOffset ∧ w.pkDOffset < w.c.length ∧
    16 ≤ w.dobSalt.length ∧
    -- vct_valid
    Pr.rootContainsVct w.c pub.expectedVct = true ∧
    -- key_valid
    slice header pub.pkIOffset (S.committed pub.pkI).length = S.committed pub.pkI ∧
    -- signature_valid
    S.verify (S.prehash (pub.encodedHeader ++ ascii "." ++ Pr.b64 w.c)) w.s pub.pkI = true ∧
    -- disclosure_valid
    Pr.b64 (Pr.sha256 (Pr.b64 (ascii "[" ++ w.dobSalt ++ ascii ",birth_date," ++
        Pr.renderDob w.dobValue ++ ascii "]"))) = slice w.c w.dobSdOffset 43 ∧
    -- over_18
    pub.now - w.dobValue > Pr.adultAge ∧
    -- device_binding_valid
    slice w.c w.pkDOffset (S.committed w.pkD).length = S.committed w.pkD ∧
    S.verify (S.prehash pub.t) w.deviceS w.pkD = true

/-- **Obligation on the circuit.** The R1CS instance `cs` with public-input encoding `pubIn`
captures `Statement`: every true statement has a satisfying assignment, and a statement witness can
be read off any satisfying assignment (so knowledge soundness of the proof system for R1CS gives
knowledge soundness for the e-ID statement). -/
structure Encodes {F : Type} [Field F] {n0 ℓ : Type} [Fintype n0] [Fintype ℓ]
    (S : SigScheme) (Pr : Primitives) (cs : R1CS F n0 ℓ) (pubIn : Pub S → n0 → F) : Prop where
  pub_injective : Function.Injective pubIn
  complete : ∀ pub w, Statement S Pr pub w → ∃ z, cs.Sat (pubIn pub) z
  knowledge_sound : ∃ ext : Pub S → (ℓ → F) → Wit S,
    ∀ pub z, cs.Sat (pubIn pub) z → Statement S Pr pub (ext pub z)

/-- **The stronger obligation on the circuit.** `Encodes` only says a satisfying assignment
*exists*; an honest prover needs the function that computes it. A `Compiler` supplies the
public-input encoding, the forward witness compiler and the witness decoder as functions
(`IOPContract.Encoding`), so `IOPContract.IOP.Fulfils.pullback` turns a proof system for R1CS into one for
`Statement`. No running-time bound is stated for these functions. -/
structure Compiler {F : Type} [Field F] {n0 ℓ : Type} [Fintype n0] [Fintype ℓ]
    (S : SigScheme) (Pr : Primitives) (cs : R1CS F n0 ℓ) extends
    IOPContract.Encoding (fun v z => cs.Sat v z) (Statement S Pr) where
  stmt_injective : Function.Injective stmt

/-! ## Arbitrary disclosure policies

`Statement` above proves one fixed property ("over 18"). A real request proves a verifier-requested public
property of hidden attributes: "over 21", "lives in postcode 1008", "nationality ∈ EU".

The generalisation keeps the credential core — issuer signature, type, device binding — unchanged,
and replaces the one birth-date test with:

* a **policy**, which is *public data* (`PubG.policy`): a boolean combination of tests on named
  attributes, carried in the public input and evaluated by the verifier;
* a list of **claim openings** in the witness, one per attribute the policy mentions.

A new property is a new *value* of `Policy`, not a new semantic statement. A bounded universal
circuit and its encoding proof are still separate implementation work. "Over 18" is recovered as one policy below.

Design notes and open points:

* An attribute's name is included in its hashed opening (`claimBytes`). Cryptographic name binding
  additionally requires an unambiguous canonical encoding and the hash security assumptions.
  `Policy.eval` rejects missing or mistyped inputs across the whole policy, including under `not`
  and in both branches of `or`; each referenced name must have a correctly typed opening.
* The leaf tests compare against **constants fixed in the public policy**. A relative test such as
  "age ≥ 18 as of `now`" is expressed by the verifier putting the derived threshold `now − adultAge`
  into the policy constant; `now` is public, so this leaks nothing new.
* Still unaddressed (true of `Statement` too): an opening matches its hash at a prover-chosen offset
  anywhere in `c`, not specifically inside the credential's disclosure-hash array. A structured-payload membership check or an explicit issuer-format assumption is still needed.
* `Value` is `int` or `text`; dates/ages are `int`, postcodes/countries are `text`. Each value type
  needs a canonical, unambiguous rendering (`render`), including quoting/escaping and delimiters.
  Salt length is only a length constraint; it does not establish randomness or entropy.
* Only flat scalar claims are supported here; nested/array values need a separate agreed encoding.
  Policy size, number of openings, and value lengths need bounds before circuit compilation.
  Policies and any externally observable sizes belong in the credential layer's leakage policy.
-/

/- Compatibility aliases: the implementation lives only in CredentialPolicy. -/
export CredentialPolicy (Value Pred Policy)
namespace Value
export CredentialPolicy.Value (int text)
end Value
namespace Pred
export CredentialPolicy.Pred (ltInt leInt gtInt geInt eqInt eqText inText eval acceptsType)
end Pred
namespace Policy
export CredentialPolicy.Policy (claim tt ff and or not names inputsValid evalRaw eval
  eval_inputsValid eval_requires_opening)
end Policy

/-- A single attribute opening in the witness: the salted, named value and where its disclosure hash
sits in the credential `c`. -/
structure Opening where
  salt : Bytes
  name : Bytes
  value : Value
  sdOffset : ℕ
  deriving Repr

/-- The bytes hashed for one disclosure: `[<salt>,<name>,<rendered value>]`. Generalises the fixed
`[<salt>,birth_date,<renderDob>]` of `Statement`; the name is a delimiter-wrapped field. -/
def claimBytes (render : Value → Bytes) (o : Opening) : Bytes :=
  ascii "[" ++ o.salt ++ (ascii "," ++ o.name ++ ascii ",") ++ render o.value ++ ascii "]"

/-- Look an opened value up by attribute name. -/
def lookup (os : List Opening) (name : Bytes) : Option Value :=
  (os.find? (fun o => decide (o.name = name))).map Opening.value

/-- Public inputs of the general statement: the e-ID public inputs, plus the public policy. -/
structure PubG (S : SigScheme) where
  pkI : S.PK
  now : Int
  t : Bytes
  encodedHeader : Bytes
  pkIOffset : ℕ
  expectedVct : Bytes
  policy : Policy

/-- Witness of the general statement: the credential and device parts of `Wit`, with the one
birth-date field replaced by a list of claim openings. -/
structure WitG (S : SigScheme) where
  c : Bytes
  s : S.Sig
  openings : List Opening
  pkDOffset : ℕ
  deviceS : S.Sig
  pkD : S.PK

/-- **The general statement.** Credential core (issuer signature, type, device binding) exactly as in
`Statement`; every opening well-formed and its disclosure hash present in `c`; distinct opened names;
and the public policy satisfied by the opened values. `render` is the canonical value rendering. -/
def StatementG (S : SigScheme) (Pr : Primitives) (render : Value → Bytes)
    (pub : PubG S) (w : WitG S) : Prop :=
  ∃ header, Pr.b64decode pub.encodedHeader = some header ∧
    0 < pub.pkIOffset ∧ pub.pkIOffset < header.length ∧
    0 < w.pkDOffset ∧ w.pkDOffset < w.c.length ∧
    (∀ o ∈ w.openings, 0 < o.sdOffset ∧ o.sdOffset < w.c.length ∧ 16 ≤ o.salt.length ∧
      Pr.b64 (Pr.sha256 (Pr.b64 (claimBytes render o))) = slice w.c o.sdOffset 43) ∧
    (w.openings.map Opening.name).Nodup ∧
    Pr.rootContainsVct w.c pub.expectedVct = true ∧
    slice header pub.pkIOffset (S.committed pub.pkI).length = S.committed pub.pkI ∧
    S.verify (S.prehash (pub.encodedHeader ++ ascii "." ++ Pr.b64 w.c)) w.s pub.pkI = true ∧
    pub.policy.eval (lookup w.openings) = true ∧
    slice w.c w.pkDOffset (S.committed w.pkD).length = S.committed w.pkD ∧
    S.verify (S.prehash pub.t) w.deviceS w.pkD = true

/-- Forget opening randomness/offsets, retaining precisely the shared named values. -/
def Opening.claims (os : List Opening) : CredentialPolicy.Claims :=
  os.map (fun o => (o.name, o.value))

/-- Projecting openings does not change name lookup. -/
theorem Opening.claims_lookup (os : List Opening) (name : Bytes) :
    (Opening.claims os).lookup name = lookup os name := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    by_cases h : o.name = name
    · simp [Opening.claims, CredentialPolicy.Claims.lookup, lookup, h]
    · simpa [Opening.claims, CredentialPolicy.Claims.lookup, lookup, h] using ih

/-- The backend policy clause and the credential model's shared meaning agree.
The hypothesis is exactly the distinct-name clause already required by StatementG.
This is policy agreement, not an equivalence of the two complete credential formats.
-/
theorem policy_meaning_iff (p : Policy) (os : List Opening)
    (unique : (os.map Opening.name).Nodup) :
    p.eval (lookup os) = true ↔ p.meaning [Opening.claims os] := by
  have names : ((Opening.claims os).map Prod.fst).Nodup := by
    simpa only [Opening.claims, List.map_map, Function.comp_def] using unique
  have lookups : (Opening.claims os).lookup = lookup os := by
    funext name
    exact Opening.claims_lookup os name
  rw [CredentialPolicy.Policy.meaning_singleton,
    CredentialPolicy.Policy.onClaims_eq_eval p _ names, lookups]

/-- A valid generalized statement establishes the same public policy meaning. -/
theorem StatementG.policy_meaning {S : SigScheme} {Pr : Primitives}
    {render : Value → Bytes} {pub : PubG S} {w : WitG S}
    (h : StatementG S Pr render pub w) :
    pub.policy.meaning [Opening.claims w.openings] := by
  obtain ⟨_, _, _, _, _, _, _, unique, _, _, _, policy, _, _⟩ := h
  exact (policy_meaning_iff pub.policy w.openings unique).mp policy

/-- "Over 18 as of `now`": the single attribute `birth_date` is strictly earlier than the public
threshold `now − adultAge`. Over-21, a cut-off date, etc. are the same shape with another constant. -/
def over18 (now adultAge : Int) : Policy :=
  .claim (ascii "birth_date") (.ltInt (now - adultAge))

/-- The over-18 policy is correct: against a lookup that returns the birth date `v`, it holds iff the
report's `now − v > adultAge`. -/
theorem over18_eval (now adultAge v : Int) (lk : Bytes → Option Value)
    (h : lk (ascii "birth_date") = some (.int v)) :
    (over18 now adultAge).eval lk = true ↔ now - v > adultAge := by
  simp only [over18, Policy.eval, Policy.inputsValid, Policy.evalRaw, h,
    Pred.acceptsType, Pred.eval, Bool.true_and, decide_eq_true_eq]
  omega

/-- Kernel-checked UTF-8 byte bridge; no extra encoding hypothesis or native axiom. -/
theorem birth_date_bytes :
    ascii "," ++ ascii "birth_date" ++ ascii "," = ascii ",birth_date," := by
  simp +decide [ascii, String.toUTF8, ByteArray.toList, ByteArray.toList.loop]

/-- Embed the legacy public request as a public policy request. -/
def Pub.generalize {S : SigScheme} (Pr : Primitives) (pub : Pub S) : PubG S :=
  { pkI := pub.pkI, now := pub.now, t := pub.t, encodedHeader := pub.encodedHeader,
    pkIOffset := pub.pkIOffset, expectedVct := pub.expectedVct,
    policy := over18 pub.now Pr.adultAge }

/-- Embed the legacy witness using exactly one birth-date opening. -/
def Wit.generalize {S : SigScheme} (w : Wit S) : WitG S :=
  { c := w.c, s := w.s,
    openings := [⟨w.dobSalt, ascii "birth_date", .int w.dobValue, w.dobSdOffset⟩],
    pkDOffset := w.pkDOffset, deviceS := w.deviceS, pkD := w.pkD }

/-- Exact recovery of the legacy statement, conditional only on matching integer rendering.
This preserves the legacy timestamp comparison and payload-offset semantics; it is not a
calendar-age theorem, signature-security theorem, or circuit implementation proof. -/
theorem statement_eq_over18
    {S : SigScheme} {Pr : Primitives} {render : Value → Bytes}
    (hr : ∀ n, render (.int n) = Pr.renderDob n) (pub : Pub S) (w : Wit S) :
    StatementG S Pr render (pub.generalize Pr) w.generalize ↔ Statement S Pr pub w := by
  have hbytes : claimBytes render ⟨w.dobSalt, ascii "birth_date", .int w.dobValue, w.dobSdOffset⟩
      = ascii "[" ++ w.dobSalt ++ ascii ",birth_date," ++ Pr.renderDob w.dobValue ++ ascii "]" := by
    simp only [claimBytes, hr]
    rw [birth_date_bytes]
  have hlk : lookup [(⟨w.dobSalt, ascii "birth_date", .int w.dobValue, w.dobSdOffset⟩ : Opening)]
      (ascii "birth_date") = some (.int w.dobValue) := by
    simp [lookup]
  simp only [StatementG, Statement, Pub.generalize, Wit.generalize]
  constructor
  · rintro ⟨header, hdec, hpk1, hpk2, hpkd1, hpkd2, hopen, _hnodup, hvct, hkey, hsig, hpol, hdev1, hdev2⟩
    obtain ⟨ho1, ho2, ho3, ho4⟩ := hopen _ (List.mem_singleton_self _)
    rw [hbytes] at ho4
    rw [over18_eval pub.now Pr.adultAge w.dobValue _ hlk] at hpol
    exact ⟨header, hdec, hpk1, hpk2, ho1, ho2, hpkd1, hpkd2, ho3, hvct, hkey, hsig, ho4, hpol, hdev1, hdev2⟩
  · rintro ⟨header, hdec, hpk1, hpk2, hsd1, hsd2, hpkd1, hpkd2, hsalt, hvct, hkey, hsig, hdisc, hover, hdev1, hdev2⟩
    rw [← over18_eval pub.now Pr.adultAge w.dobValue _ hlk] at hover
    refine ⟨header, hdec, hpk1, hpk2, hpkd1, hpkd2, ?_, ?_, hvct, hkey, hsig, hover, hdev1, hdev2⟩
    · intro o ho
      rw [List.mem_singleton] at ho
      subst o
      refine ⟨hsd1, hsd2, hsalt, ?_⟩
      rw [hbytes]
      exact hdisc
    · simp

end Zook.EID
