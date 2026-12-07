# Audit tooling and size reports from SNARK formalizations (read 2026-12-04, ~17:35)

## 1. Bailey & Miller, "Formalizing Soundness Proofs of Linear PCP SNARKs", USENIX Security 2024
- URL: https://usenix.org/system/files/usenixsecurity24-bailey.pdf (read via pdftotext);
  code: https://github.com/BoltonBailey/formal-snarks-project (exists, last push 2026-08-15).
- Technique, client interface: a protocol is a data record, `AGMProofSystemInstantiation`
  (150 LOC for the record and its soundness predicate). The client supplies the toxic-waste
  variables, the SRS elements as polynomials, the proof elements as linear combinations and the
  verification equations. Soundness is "verify ⇒ relation stmt (extractor prover)", with a named extractor.
- Technique, automation: soundness of each instance is discharged by a domain procedure.
  - `integral_domain_tactic` (recursive case split on `a*b = 0`, "core … around 13 lines") does most of the work.
  - Coefficient extraction by `simp` and `polyrith`/`linear_combination` finish it.
  - Total tactic code is 80 LOC. Six SNARKs (GGPR, Pinocchio, Groth16, Baghery et al., BabySNARK,
    Lipmaa) take ≈3,000 LOC, i.e. ≈500 per protocol.
  - Supporting lemmas are 419 LOC (intended for Mathlib) plus 212 LOC of SNARK-transformation theorems.
- Reported costs:
  - Check times reach 13,741.86 s for Groth16 in Lean 3 (Table 2). Automation moves cost from lines to build time.
  - The uniform record made the Lean 4 port harder than the "organic" Lean 3 proofs, which used
    intermediate lemmas to prepare the proof state before the heavy tactics. Only two of the six were ported.
  - No zero knowledge is formalized.
- Applies to Zook/z-lean as follows.
  1. It confirms the "protocol as data + one generic theorem + domain tactic" shape (FINDINGS
     W18/LIBRARY_SKETCH rule 1) with a measured per-client size of about 500 LOC for algebraic soundness.
  2. It is a warning for the round-step combinator. A rigid record with a heavy tactic can cost build time
     and portability, so keep explicit intermediate lemmas as an escape hatch (matches W02's negative measurement).
  3. Every new tactic in z-lean should come with a build-time budget (W03/W04 prototypes measured
     elaboration time: unchanged within noise).

## 2. Lean reference, "Validating Proofs" (v4.35.0)
- URL: https://lean-lang.org/doc/reference/4.35.0/ValidatingProofs/
- Levels:
  1. Editor check: the kernel accepted the proof.
  2. `#print axioms`: expected output is only propext, Classical.choice and Quot.sound.
  3. `lean4checker --fresh`: replays the oleans through the kernel and assumes they are well formed.
  4. `lake comparator`: sandboxed build, export, replay with the kernel and/or the external checker
     `nanoda`, and a check that the proved statements match a trusted challenge file. It is meant for
     "high risk scenarios".
- Remaining assumptions named on the page include human error or a misleading statement in the challenge
  file, and it warns that a statement's referenced definitions should be checked carefully. Native
  evaluation now produces dedicated axioms, and lean4checker and comparator cannot check it.
- Applies as follows. The auditor's real cost is the size of the challenge file's dependency
  closure, which is what proto/AuditSurface.lean measured (W13: 662 constants, 1,550 lines).
  - Recommendation for z-lean: ship one challenge file per client containing only the public theorem
    statements and the definitions they reach.
  - Run `#print axioms` (scripts/CheckAxioms.lean exists) plus lean4checker in CI.
  - Use comparator only on Linux (bubblewrap sandbox, see W17 note).
  - Keep `decide +kernel` rather than native evaluation, so all levels stay applicable (LIBRARY_SKETCH rule 6).

## 3. SafeVerify (GasStationManager; fork by mistralai)
- URL: https://github.com/GasStationManager/SafeVerify (exists, last push 2026-04-22); listed on
  Reservoir.
- Technique: adapted from lean4checker. It compares a submission olean against a target statement file
  and requires that the submission's theorems use only the three standard axioms. Its README states
  limits, for example noncomputable definitions are hard to catch at the olean level.
- Applies as follows. It is a lightweight macOS-friendly alternative to comparator for checking that
  Zook's public theorems match a frozen statement file. That is the role TargetsRev2/SpecFingerprint
  play today (tools/SpecFingerprint.lean). Not tested here.

## 4. leanprover/comparator
- URL: https://github.com/leanprover/comparator (exists, last push 2026-10-14). Same role as #2 level 4.
  An arXiv study (OEIS Open, arXiv 2608.11941, from the search results; not read in full) used comparator
  to re-check SafeVerify results and reports disagreements in both directions. That is a reason to treat
  either tool as a second opinion, not a replacement for a small, readable challenge file.

## Nothing applicable / not found
- No completed Groth16 formalization with line counts was found beyond #1. The zkproof.org Groth16
  verification proposal (hackmd.io/@jonr/HyS64fESC, from the search results) is a proposal, not a result.
