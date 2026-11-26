Zook and Zook.Char2 Lean models

This repository, zook, owns the Zook reference model, the current Zook.Char2
component formalization, and their common target interface:
Review/IOPContract.lean. Implementations live directly in Zook/ and Zook.Char2/,
with matching Lean namespaces. The Lean package is named zook.

Neither complete protocol has yet been constructed as an IOPContract.IOP or
proved to satisfy IOPContract.IOP.Fulfils. See STATUS.txt for the distinction
between definitions, proved components and remaining security obligations.

BUILD

From the zook repository root:

  lake build

The default targets include both model libraries and the credential-policy,
structured-credential and Zook.Char2 schedule tests. To check those tests explicitly:

  lake build Review.EIDPolicyTests Review.EIDStructuredTests Zook.Char2.ScheduleTests

The package uses Lean v4.35.0 and the Mathlib revision pinned in
lake-manifest.json. A successful build checks the declarations and examples
imported by its targets; it does not discharge unproved Prop-valued obligations
or verify the Rust implementation. Large Mathlib imports can be memory intensive;
prerequisite module targets can be built serially when needed.

DEPENDENCIES AND LAYOUT

The project directory was renamed from greenfield_zook to zook. Its existing
.lake dependency checkouts and compiled caches move with that directory; no
second Mathlib checkout or separate cache-reuse helper is needed for this move.
A fresh checkout must still obtain the dependencies locked in lake-manifest.json.

The only application dependency is the existing shared credential_policy package:

  ../anonymous_credentials/shared/credential-policy

This is a direct dependency on that small package, not on the root
anonymous_credentials library. The dependency direction is:

  zook -> credential_policy
  zook -> Mathlib

Zook and Zook.Char2 share the same credential-policy definitions. Zook.Char2/Schedule.lean
and Zook.Char2/ScheduleTests.lean belong here, alongside the protocol algebra.
The anonymous_credentials project remains a separate Std-only application model.
There is no formal/ subpackage in that project for these proof-system sources.

SOURCE OWNERSHIP

Review/IOPContract.lean is the authoritative shared IOP specification.
Review/Encoding.lean and Upstream/Lift.lean provide the relation-encoding
interface and conditional transfer theorems. Their existing module names remain
compatible. Zook/Security.lean retains the older internal IOR reduction model;
it is not a second shared acceptance contract.

Active protocol modules are under Zook/ and Zook.Char2/. The project name is
lowercase zook; the characteristic-two model's folder and namespace are Zook.Char2.
Historical source snapshots, patch records and validation logs are preserved
as evidence. They are not alternative contracts in the active import graph.
The inactive pre-repair contract counterexample records a former specification
flaw and is not intended to compile against the repaired contract.

READ NEXT

  HANDOFF.txt                 Instructions for the model doing the proofs
  PROOF_TARGETS.json          Index of 69 unproved typed targets
  Zook/HANDOFF.txt             Zook task dependencies and guarded statements
  Zook.Char2/TASKS.txt             Zook.Char2 task dependencies and construction work

  STATUS.txt                  What exists, what is proved, what remains open
  Review/IOPContract.lean      Common interface and its modelling limits
  Zook.lean                   Zook reference-model module index
  Zook.Char2.lean                 Current Zook.Char2 formalization imports
  Zook.Char2/PROTOCOL_AUDIT.txt    Implemented transcript and code correspondence
  Zook.Char2/OBLIGATIONS.txt       Detailed remaining security obligations

Performance measurements and executable rejection tests are useful engineering
evidence. They do not establish extraction, simulation, quantum security, or
the complete anonymous-credential guarantees.
