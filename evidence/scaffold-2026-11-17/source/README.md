# Zook and Bizook

This project contains the Zook and Bizook Lean formalizations, targeting the same [IOP contract](Review/IOPContract.lean).

- `Zook/`: the existing Zook model and component proofs.
- `Bizook/`: the characteristic-two protocol schedule, local algebra and contract regressions.
- `Review/IOPContract.lean`: shared completeness, knowledge soundness, honest-verifier zero knowledge and query bounds.
- `Upstream/Lift.lean`: proved transfer along relation encodings.

Neither complete protocol has an IOP/Fulfils proof yet. See [STATUS.txt](STATUS.txt) for proved results and open obligations, and [README.txt](README.txt) for build details.

Start the next proof task with [HANDOFF.txt](HANDOFF.txt), then follow [Zook/HANDOFF.txt](Zook/HANDOFF.txt) or [Bizook/TASKS.txt](Bizook/TASKS.txt). The scaffold contains precise unproved targets and empty proof-module entry points.

Build with `lake build` from this directory.
