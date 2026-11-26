import Zook.Proofs
import Zook.ComponentTargets
import Zook.ContractTargets
import Zook.ReferenceTargets
import Review.IOPContract
import Zook.Basic
import Zook.Encoding
import Zook.Relation
import Zook.Sumcheck
import Zook.Base
import Zook.Security
import Zook.Instances.Base
import Zook.Statement.EID
import Zook.Tests.SumcheckVectors

/-!
# Zook — Lean model

The common target for Zook and Zook.Char2 is Review.IOPContract. No concrete full
IOPContract.IOP or Fulfils proof for Zook has been constructed yet. The existing
Zook.IOR is an internal reduction model, not a second shared security interface.

Model of the zero-knowledge IOPP of ePrint 2026/391: everything that is neither for human review
(`Review/`) nor for upstreaming (`Upstream/`).

| Module | Paper | Content |
|---|---|---|
| `Basic` | §3 | hypercube, `eq`, folds, distance, probability |
| `Encoding` | §3.2 | zero-knowledge encodings, interleaving, Lemma 3.26 (proved) |
| `Relation` | §5 | committed sumcheck relation, relaxed relation |
| `Sumcheck` | §6 | Construction 6.3: reference verifier, honest prover, completeness obligation |
| `Base` | §7, §8 | Construction 7.2 (completeness proved), Construction 8.2 verifier |
| `Security` | §3.1 | completeness, RBR knowledge soundness for IORs |
| `Statement.EID` | — | a `Compiler` meets the existential circuit obligation (proved) |
| `Tests.SumcheckVectors` | — | executable checks over 𝔽₉₇ |

Obligations are stated as `Prop`-valued definitions; a `theorem` means it is proved. There is no
`sorry` and no `axiom` in this tree.
-/
