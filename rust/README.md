# Rust implementations: Zook, Zook and Zlock

The optimized Zook and Zook Rust backends correspond to the two protocols this repository formalizes.

[`zlock/`](zlock/ZLOCK_STATUS.md) contains the full pinned Flock implementation
and an independent experimental masked prover/verifier (`flock_prover::zk`).
It has no Zook dependency; its concrete ZK security proof remains open.
Ordinary Flock entry points remain non-ZK. The previous Zook-backed experiment is preserved under
[`experiments/zlock-zook/`](experiments/zlock-zook/DESIGN.md); its timings are
not an independent comparison of Flock made ZK against Zook.

The isolated [`comparisons/`](comparisons/RESULTS.md) harness now measures the
same linear-opening workload in native Flock hiding and direct Zook, with
security parameters and proof-size tradeoffs reported explicitly.

The Zook and Zook backends below both use a masked-vector code-switching opening configured for a **110-bit
round-by-round target** with no proof of work. Each is a research prototype:
the masking layer is a new construction **without a published security proof**,
the code is single-threaded and not side-channel hardened, and it does not wipe
secrets. See each crate's `DESIGN.md` for the protocol, transcript order, the
zero-knowledge argument (a sketch, not a theorem), and the round-by-round
soundness terms.

| Directory | Crate | Field | Corresponds to |
|---|---|---|---|
| [`zook/`](zook/DESIGN.md) | `whir` | `F_q`, challenges in `F_q[X]/(X^6-7)` (ML-DSA prime q = 8380417) | the `Zook/` Lean model |
| [`zook/`](zook/DESIGN.md) | `zook3` | `GF(2^128)`, polynomial basis | the `Zook/` Lean model |

The crate directory names match the repository's model namespaces (`Zook`,
`Zook`). The Cargo package names are kept as `whir` and `zook3` for
compatibility with code that links `libwhir.a` / `libzook3.a`.

These are the *optimized* implementations. The pre-optimization binary frontend
that `Zook/PROTOCOL_AUDIT.txt` inventories still lives at
`../../zkgolf_ml_dsa/Application/zook_binary/rust_kernel/src/`; that audit's line
references point there, not here.

## Relationship to the Lean models

The Lean sources target `Review/IOPContract.lean`; these crates are the
executable protocols the formalization is meant to correspond to. A `lake build`
checks the Lean declarations only — it does not verify this Rust, and no
`IOPContract.IOP.Fulfils` instance has been constructed for either protocol.
`Zook/OBLIGATIONS.txt` and `Zook/TASKS.txt` list correspondence targets
(eq-weights folding, the final-opening lemma, one-use flags) that relate Lean
statements to this code.

## Build and test

Each crate is self-contained (`zook` depends only on `sha2`; `zook` vendors
its transcript library under `spongefish-local/`). Build out of tree so no
`target/` lands in the repository:

```sh
cd zook   && CARGO_TARGET_DIR=/tmp/zook-target   cargo test --offline --release --no-default-features --lib
cd zook && CARGO_TARGET_DIR=/tmp/zook-target cargo test --offline --release
```

Full-size standalone benchmarks:

```sh
cd zook && cargo run --offline --release --example bench -- 5        # commit/open/verify, proof bytes
cd zook   && cargo run --offline --release --example fast_probe 110 5  # commit/open/verify at target 110
```

`zook/results/` holds a recorded benchmark. Latest standalone medians on an
M1 Pro, one thread: `zook` commit 20 ms, open 4 ms, verify 2 ms, proof
152 KB; `zook` commit 19 ms, open 32 ms, verify 16 ms, proof 126 KB.

## Complete-credential integration

The C++ adapter and the full ML-DSA-65 mdoc benchmark that drive these backends
through the GordieHowe frontend live in the zkgolf repository at
`../../zkgolf_ml_dsa/Application/zook_fast/integration/`. Its `build.py` reaches
into `zook/` and `zook/` here. Measured complete-credential result: 472 ms
prove, 178 ms verify, 315 KB proof (down from 823 ms for the previous build on
the same machine). Full numbers and caveats are in that integration's
`RESULTS.md`.
