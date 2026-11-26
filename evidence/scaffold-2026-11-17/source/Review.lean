import Review.ProofTargets
import Review.IOPContract
import Review.Encoding
import Review.R1CS
import Review.EID
import Review.EIDStructured
import Review.Conformance

/-!
# Review — what a human must read and approve

Human-reviewed definitions and elementary relation lemmas: Lean checks the lemmas, but cannot
validate that the definitions capture the intended security. EID imports the shared Std-only
CredentialPolicy package, whose language and evaluator are also part of this review boundary.
Cryptographic protocol security is not established by these semantic lemmas.

| Module | Content | Source |
|---|---|---|
| `IOPContract` | what a zero-knowledge IOP must satisfy | Chiesa–Yogev, §23.1, §31.1 |
| `Encoding` | what an encoding of one relation into another must provide | — |
| `R1CS` | the proof system's relation | ePrint 2026/391, Def. 11.2 |
| `EID` | public credential policies, legacy age instance, and circuit obligations | eid-privacy/pq-np-statement |
| `EIDStructured` | root disclosure-array authentication and canonical disclosure profile | shared executable parser |
| `CredentialPolicy` (shared package) | named scalar policies, fail-closed evaluation and shared meaning | shared/credential-policy |
| `Conformance` | what it means for compiled code to implement the reference | — |
-/
