# Independent Zlock: implementation status

This directory now contains the full pinned optimized Flock implementation,
not the previous Bizook-backed prototype. Upstream package names and licenses
are retained. Source revision: 5382d65cbabe2e17df916593eeaebcea2df1f7b3,
https://github.com/Layr-Labs/flock-challenge-multi .

**An independent experimental masked prover/verifier is implemented in
`flock_prover::zk`. Its arithmetic and transcript checks pass targeted tests;
the concrete adaptive Merkle/Fiat–Shamir security proof remains open.**
Ordinary `prover`/`verifier` entry points still implement non-ZK Flock.

The previous experiment is preserved at ../experiments/zlock-bizook. Its timings
must not be described as independent Zlock-versus-Bizook measurements.

## Implemented architecture

Keep Flock's packed Boolean representation, optimized circuit reduction,
ring switching, additive transform, Ligerito opening and execution kernels.
There is no Bizook dependency or imported Bizook opening. Bizook is solely a
separate comparison baseline.

`flock_prover::zk::Setup` validates an immutable circuit, hashes the full
statement, and caches the native CSC gather tables. `prove` and `verify` use
fresh OS randomness and real Fiat–Shamir challenges. `prove_with_projections`
accepts the leader's fused witness-generator outputs, avoiding generic matrix
application. The simpler free functions accept a `BlockR1cs` directly.

The composition masks zerocheck, lincheck and both ring-switch tensors before
their challenges. One native hiding Ligerito opening certifies every deferred
linear equation, the terminal mask product, and the Boolean tensor-pad cells.
It retains the original packed witness. It reuses lincheck's captured outer
fold and zerocheck's captured C tensor instead of rescanning the witness for
ring switching. See [ZLOCK_PROTOCOL.md](ZLOCK_PROTOCOL.md) for exact equations.

Supported circuits currently use row-major layout, identity C, k_skip=6,
7<=k_log<=m and 13<=m<=27. Public inputs/outputs must be enforced by the supplied
circuit; a session `context` alone does not enforce a hash or signature claim.
This is not yet an ML-DSA circuit implementation.

The hiding PCS adds low-degree pads and a random lane bank; two fixed tensor
pads add 32,768 field cells. Small proofs therefore have substantial fixed
overhead. Specialized ranked root-DAG/Fold8 and generated round-one pipelines
are retained in the source but are not all wired into the composed path.

## Remaining work before a security or comparative-efficiency claim

1. Prove joint adaptive simulation for the concrete Merkle commitments,
   sampled leaves, recursive messages and frontend transcript.
2. Establish extraction and a complete Fiat–Shamir soundness budget for the
   new masking, nonlinear bridge and aggregation challenges.
3. Independently review the cryptographic construction and expand adversarial
   coverage, including specialized adapters and application public statements.
4. Match relation, disclosure and security assumptions for any full comparison
   with Bizook. The separate linear-opening microbenchmark only compares the
   commitment backends; native Flock includes the Boolean circuit frontend.

The construction and algebraic obligations above are implemented. A full
adaptive simulator/extractor for the concrete commitments and Fiat–Shamir
composition is still required; passing tests is not that proof. Native Secure
profile validation alone does not establish security of the new masking layer.
The previous Bizook-backed timings do not measure this implementation.

## Reproduce the implementation checks and native comparison

From the repository root, enter the workspace so Cargo loads its native-CPU
build configuration:

```sh
cd rust/zlock
cargo test --release -p flock-core --test hiding --test zk_mask --test zk_lincheck --test zk_relations
cargo test --release -p flock-core --lib pcs::zk_relations::tests
cargo test --release -p flock-prover --test zk_roundtrip
cargo run --release -p flock-prover --example zlock_bench -- 64 5 1
```

The local single-thread smoke comparison uses 64 BLAKE3 compressions padded to
256 slots (`m=22`), both with native Secure settings (120-bit parameter target)
and BLAKE3 Merkle hashing, built with `target-cpu=native`.
After one verified warmup, medians of five samples were:

| System | Prove | Verify | Commitment + proof |
|---|---:|---:|---:|
| Native Flock, non-ZK | 13.936 ms | 1.520 ms | 377,200 B |
| Experimental Zlock | 43.430 ms | 16.522 ms | 434,840 B |

These are local smoke measurements, not a leaderboard comparison or an
equal-security proof. Setup and witness generation are separately reported in
[the raw results](results/zlock-vs-flock-blake3-64-1thread-native-20261118.csv).
The separate [Bizook comparison](../comparisons/RESULTS.md) measures an identical
linear-opening statement. At 65,536 cells, native hiding's median commit+open
was 17.745 ms versus Bizook's 25.330 ms, with roughly 2.9 times larger proofs
and slower verification. Native's 120-bit and Bizook's 110-bit parameter targets
are explicitly different; this is not a full circuit-protocol comparison.

Local portability patch: gate the two x86-only DIAG_PF2 prefetch blocks in
`ntt/additive_ntt_f128.rs` with `cfg(target_arch = "x86_64")`; the promoted
x86 snapshot otherwise references x86 intrinsics on ARM.

Three SIMD helper bodies in `r1cs_hashes/blake3.rs` have explicit unsafe
blocks for NEON intrinsics, required by the installed Rust compiler. No
arithmetic or protocol changes are made by these portability patches.

Baseline generic-shape fix: the three AB precomputation calls in `prover.rs`
now obtain the inner-coordinate suffix with `get(1..).unwrap_or(&[])`.
For `k_log == k_skip`, that vector is empty and the previous eager `[1..]`
slice panicked before the helper could select its supported generic fallback.
Nonempty and leaderboard geometry is unchanged.
