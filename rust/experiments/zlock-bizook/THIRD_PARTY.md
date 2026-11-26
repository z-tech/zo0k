# Flock kernel provenance

Vendored from https://github.com/Layr-Labs/flock-challenge-multi at commit
`5382d65cbabe2e17df916593eeaebcea2df1f7b3`, downloaded from GitHub after
verifying the current promoted leader at https://www.yukon.org/flock on
18 November 2026 (kshitij-hash, submission c0202046).
[Source metadata and archive hash](results/leader-source-20261118.json).
The initial import used `94eb4bef25079764297c564a76c7afe608c4634b`.
This is a pinned Flock-derived challenge fork, not a claim to track the latest
https://github.com/succinctlabs/flock revision.

The following upstream files under `crates/flock-core/src/field/` map to the
same relative names under `src/flock/`:

- `gf2_128.rs` and `gf2_128/{aarch64,portable,x86_64,frobenius}.rs`
- `f128_slice.rs` and `f128_slice/{aarch64,portable,x86_64}.rs`

These are dual-licensed MIT OR Apache-2.0; both license texts are included here.
Field multiplication includes Binius-derived code: copyright 2025 The Binius
Developers and Irreducible, Inc.; modifications copyright 2026 Succinct Labs,
Benedikt Bunz and William Wang. Original source headers are retained. Headers
were added to source files that inherit the upstream repository license.

Local changes: normalize line endings; change `crate::field` module references
to `crate::flock`; add provenance headers to files without their own; expose
canonical byte conversion and explicit conversion to/from Bizook's field in
`src/flock/mod.rs`. No upstream NTT, transcript, PCS, or circuit protocol is
imported: the new protocol must establish its own hiding and soundness claims.

Optimized target paths require appropriate target features. The portable
fallback and upstream arithmetic/folding tests remain included. On x86,
`RUSTFLAGS="-C target-cpu=native"` enables supported acceleration for a local
build; do not distribute that binary to incompatible CPUs.

`src/keccak.rs` adapts round constants and rho/pi coordinates from
`crates/flock-prover/src/r1cs_hashes/keccak.rs` at the original `94eb4bef` snapshot. Its gate
builder is new; the Flock R1CS encoder is not imported. The zero-state test
vector is credited to XKCP and checked against RustCrypto `keccak` 0.1.6.

Rust formatting is normalized locally. Reverse circuit walking and factoring
equality weights follow the algorithmic techniques described in the Flock
paper; their small adapters here are new code rather than copied upstream
protocol modules.

Leader upgrade adaptations: corrected duplicate annotations on x86 `from_mul`,
restored target-feature/inline annotations on `mul_acc`, and removed a redundant
unsafe block. These affect compilation/dispatch, not arithmetic. The extra x86
paths were compilation-checked for PCLMUL/AVX-512/VPCLMUL/GFNI, but not executed
or benchmarked on the Apple M1 host.

Compact public reduction rows, borrowed circuit structure, Boolean first-round
selection, equality-table suffix contraction and optional indexed parallel
encoding/hashing are local adaptations of performance techniques in the leader.
They do not copy its BLAKE3 Merkle format or modify the hiding transcript.
