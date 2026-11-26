# Rust implementations

Optimized Rust backends related to the Zook formalization in this repository. A `lake build`
checks only the Lean declarations — it does **not** verify this Rust, and no
`IOPContract.IOP.Fulfils` instance is constructed for any of these crates. They are research
prototypes: single-threaded, not side-channel hardened, with masking layers whose
zero-knowledge security is argued (see each `DESIGN.md`) but not proved.

| Directory | Crate | Field | Role |
|---|---|---|---|
| [`zook/`](zook/DESIGN.md) | `whir` | `F_q`, challenges in `F_q[X]/(X^6-7)` (ML-DSA prime q = 8380417) | WHIR-based Zook backend |
| [`zook3/`](zook3/DESIGN.md) | `zook3` | `GF(2^128)`, polynomial basis | characteristic-2 Zook backend; C ABI `bz3_*` (header `zook3/include/zook3.h`) |
| [`zook-pk/`](zook-pk/README.md) | `zook-pk` | `GF(2^128)`, packed Boolean | the packed front-end used for the Flock-workload benchmark (Design Q) |

The Cargo package names (`whir`, `zook3`, `zook-pk`), the `bz3_*` C-ABI symbols, and the BLAKE3
wire/domain tags are kept stable where protocol / proof-byte compatibility requires it; renaming
them would change proof bytes. See each crate's `DESIGN.md` / `README.md` for the protocol,
transcript order, the zero-knowledge argument (a sketch, not a theorem), and the round-by-round
soundness terms.

## Build

Each crate builds out of tree so no `target/` lands in the repository, e.g.:

```sh
cd zook3   && CARGO_TARGET_DIR=/tmp/zook-target cargo build --offline --release
cd zook-pk && CARGO_TARGET_DIR=/tmp/zook-target cargo build --offline --release
```

Recorded benchmarks live in each crate's `results/`. The Flock-workload comparison (the packed
`zook-pk` front end vs. the Flock challenge tree) is documented under
`evidence/FLOCK_COMPARE/DESIGN_Q/e2e/NOTES.md`.
