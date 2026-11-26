Scope update validation, 2026-11-19

Added parameterized characteristic-two general-R1CS target definitions in
Bizook/Capstone/GenericTargets.lean. Retained concrete GF128 target names.
No new protocol, security theorem, runtime theorem or benchmark claim is proved.

Validation:
* lake build Bizook.Capstone.Targets: passed.
* lake build: passed; build.log.
* lake env lean evidence/capstone-scope-update-2026-11-19/Audit.lean:
  passed; audit.log. Includes a typed GF128-to-generic Candidate compatibility
  check. Printing axioms of the target definition is not a capstone proof.
* Scaffold checker/render: passed with 80 task packages, acyclic graph and
  every package linked to final delivery. Existing integrated task evidence
  preserved. F06 is an integrated definition task; F07 audits generic lifts.

G03 remains working. New E00 must close before G03 is finalized. Cost model,
efficiency theorems, GF128 corollary and benchmark correspondence are explicit
future tasks, not assumed accomplished by broadening the target type.
