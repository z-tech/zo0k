# bizook-pk: prototype of packed Bizook (B^pk) on the tight BLAKE3 layout

**STATUS: PARTIAL PROTOTYPE, UNPROVED, NOT A PROVER.** Packed Bizook (PACKING_STUDY section 7), the tight layout, the zero-column
commitment and the masked-C opening are **unproved**. This crate currently contains kernels only (checkpoints 1 to 3 of the build
order). There is **no end-to-end prover or verifier** and no `zk` switch yet; see `evidence/FLOCK_COMPARE/PROTO/PROGRESS.md` for what
exists, the numbers, and what is missing. Nothing here may be cited as a measured comparison with Flock.

## Contents and provenance

ORIGINAL (written for this crate, MIT OR Apache-2.0):
- `src/tight.rs`: tight block layout (11,249 irreducible slots committed as 88 cells per block; 163 live zero-check rows), scalar
  portable witness generator (rayon over blocks), masked-c table, unit tests against a reference compression.
- `src/commit0.rs`: level-0 commitment for T44 (44 live lanes as lane groups 32+8+4, salted 768-byte leaves, ZK on/off paths), tests.
- `examples/ck1_witness.rs`, `ck2_zerocheck.rs`, `ck3_commit0.rs`: checkpoint micro-benchmarks. `tests/zerocheck_tight.rs`.

COPIED (attribution: "Succinct Labs, Benedikt Bunz, and William Wang", MIT OR Apache-2.0; licence files in the crate root):
- `vendor/flock-core/` is, since 2026-11-23, `flock-core` of `Layr-Labs/flock-challenge` (the Apple-silicon challenge tree, `main` @ `13f9c4b20f0b3c30338641ef2d5d1dd12d314560`, the track leader), copied verbatim except ONE edit: `src/merkle.rs`, the batched BLAKE3 leaf dispatch extended from 64..1024-byte power-of-two leaves to also cover 384, 448, 704 and 768 byte leaves (two lines: the `dispatch!` list and `blake3_leaf_size_is_batchable`). Nothing else is changed; the GPU/Metal code, `epool`, `cpu_keepalive` and `tmark` modules are present but disabled by the kill switches below.
- Before that date the vendored crate was the x86-track tree (`rust/zlock`, `Layr-Labs/flock-challenge-multi@5382d65` minus the project's local zlock files); checkpoint results in `evidence/FLOCK_COMPARE/PROTO/ck{1,2,3}_*.txt` were measured against it and are superseded by `ck_apple_1.txt`.
- `flock-prover` (witness generators, ranked-worker code) is not copied. Edited-file list: `vendor/flock-core/src/merkle.rs` only.

## Deviations from the proved design (all unproved)
- RS domain: the vendored NTT evaluates on the linear subspace span(beta), the SPEC/Lean code uses the affine coset beta_d + span(beta_<d).
- Level 0 at rate 1/2 and 44 of 64 columns: a generator-only profile (lambda_q 103, kappa 249), not in SPEC v3.4.
- Salts come from an OS-seeded BLAKE3 keyed XOF by default (`fill_salts(.., os_salts = false)`), raw OS bytes with `os_salts = true`.

## Build, test, benchmark (single thread, as in the comparison)
```
cargo test --release --offline
export RAYON_NUM_THREADS=1 FLOCK_NO_GPU_COMMIT=1 FLOCK_NO_GPU_METALLIB=1 FLOCK_NO_READY_PAUSE=1 FLOCK_NO_SEED_PIPE=1 \
       FLOCK_NO_EPOOL_RELAY=1 FLOCK_NO_EPOOL_HOT=1 FLOCK_NO_EPOOL_LINGER=1 FLOCK_NO_EXTRA_WARMUP=1 FLOCK_NO_PHASE_POOLS=1 \
       FLOCK_NO_OPEN_POOL=1 FLOCK_NO_HOT_POOL=1 FLOCK_NO_HOT_PROVE=1
cargo run --release --offline --example ck1_witness 18 7
cargo run --release --offline --example ck2_zerocheck 18 7
cargo run --release --offline --example ck3_commit0 20 7 1     # last argument: zk 1/0
```
`.cargo/config.toml` sets `-C target-cpu=native` (as the pinned checkout does). On x86 the vendored AVX2/AVX-512 kernels compile in;
the new code is portable Rust (no intrinsics). Multi-threaded: the witness generation, gather, leaf assembly, salts and Merkle tree
use rayon; the lane-group NTTs call the single-threaded transform and need the `_parallel` variants for a 16-thread run.

## Not done / not claimed
No prover/verifier for B^pk, no masks (front, skip-round, lincheck sum-zero), no hidden product gadget, no trace-dual link, no
code-switching back end, no blinded terminal, no masked-C opening, no `zk` switch beyond the level-0 salts/pads/layer skip, no binding
of inputs or outputs to a public statement, no side-channel protection, no secret wiping. Salts and pads are really sampled.
