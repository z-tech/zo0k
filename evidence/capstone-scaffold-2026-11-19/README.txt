GENERAL-R1CS SCAFFOLD VALIDATION — 2026-11-19

New Lean modules:
  Bizook/Capstone/Field.lean
  Bizook/Capstone/Targets.lean
The default Bizook aggregator imports Targets. Historical Boolean targets
remain for compatibility and are not the newly agreed final target.

Checks performed:
  lake build Bizook.Capstone.Targets — passed
  lake build — passed, 3229 jobs; log: build.log
  lake env lean evidence/capstone-scaffold-2026-11-19/AxiomAudit.lean — passed
    log: axioms.log
    field128_card, field128_fintype_card and field128_finrank depend only on
    propext, Classical.choice and Quot.sound.
  python3 Bizook/Scaffold/check_scaffold.py --render — passed
    72 unique tasks, valid source keys, acyclic dependencies, all tasks connected
    to final closure. Two integrated foundational tasks (F00/F01).

Two independent review tracks checked security interfaces and algebra/code
obligations. Corrections incorporated: unique-vs-list decoding separation,
linear full coefficient space vs fixed-pad affine slices, frozen MCA parameters,
incremental upstream integration, independent completeness/privacy work and
immutable error definitions after security proofs.

The scaffold is a task specification, not 72 proved theorems. G00-G06 govern
source/protocol/interface decisions; gated cards need exact typed leaf targets
published after the protocol is frozen. The only new proved math is the direct
Mathlib specialization of GF128. The Capstone predicates are definitions;
there is still no constructed secure named Bizook model or capstone proof.
No z-lean/ArkLib sibling source or dependency pin was changed in this turn.
Existing repository warnings are recorded in build.log.

sources.sha256 covers the new Lean modules, task pack, key contract and package
inputs, and handoff/status documents at validation time.
