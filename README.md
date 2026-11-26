# Zook and Bizook

This project contains the Zook and Bizook Lean formalizations, targeting the same [IOP contract](Review/IOPContract.lean).

- `Zook/`: the existing Zook model and component proofs.
- `Bizook/`: the characteristic-two protocol schedule, local algebra and contract regressions.
- `Review/IOPContract.lean`: shared completeness, knowledge soundness, honest-verifier zero knowledge and query bounds.
- `Upstream/Lift.lean`: proved transfer along relation encodings.

**The characteristic-two protocol is proved.** `Bizook/Capstone/Work/H04All.lean`
`corollary_profileAll` establishes, premise-free over GF(2^128) for sizes 2^16..2^24, the
contract capstone + knowledge soundness (named extractor E_B, native state function) + HVZK
with error 0 (named simulator `bizookSim`); `#print axioms` = {propext, Classical.choice,
Quot.sound}, 0 sorries (verified 2026-11-26). The *generic* `Zook/` model remains an unproved
scaffold (no Fulfils proof). See [STATUS.txt](STATUS.txt) for the full obligation map and
[README.txt](README.txt) for build details.

The [current Bizook proof map](Bizook/Model/OBLIGATIONS.md) records the November
19 progress: recursive sumcheck completeness, conditional fresh-challenge
bounds, joint padding distributions, and the novel-basis degree/FFT proofs.
These modules are included in the default build; they do not assume the
complete security theorem.

Start the next proof task with [HANDOFF.txt](HANDOFF.txt), then follow [Zook/HANDOFF.txt](Zook/HANDOFF.txt) or [Bizook/TASKS.txt](Bizook/TASKS.txt). The scaffold contains precise unproved targets and empty proof-module entry points.

Build with `lake build` from this directory.

[Independent Zlock](rust/zlock/ZLOCK_STATUS.md) adds an experimental masked
prover/verifier to the full optimized Flock source, with no Bizook dependency.
Its concrete zero-knowledge security proof remains open. The earlier
Bizook-backed experiment is preserved in `rust/experiments/zlock-bizook/`.
