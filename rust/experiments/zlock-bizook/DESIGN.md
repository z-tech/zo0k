# Zlock: experimental hiding binary-circuit prover

Zlock is an executable research baseline for making a Flock-style binary
sumcheck reduction hiding. It is **not the complete Flock prover made ZK**,
and it has **no complete security proof**. It reuses pinned Flock field and
folding kernels and the existing Bizook single-use hiding opening backend.
The source and terminal commitments are separate, with one opening each.

The masking and linking identities and their proofs are in [THEORY.md](THEORY.md).
They establish the outer construction in an ideal adaptive hiding/binding
commitment model. The concrete backend's adaptive joint simulation, extraction,
Fiat–Shamir compilation and complete security accounting remain open. Passing
Rust tests is not evidence that these security obligations have been proved.

## API

```rust
use zlock::{Circuit, Gate, prove, verify};
let circuit = Circuit {
    input_count: 2,
    gates: vec![Gate::And(0, 1)],
    outputs: vec![2],
};
let proof = prove(&circuit, &[true, true], &[true], b"application context")?;
assert!(verify(&circuit, &[true], b"application context", &proof));
# Ok::<(), String>(())
```

Wire indices first name the private inputs, then the result of each gate in
order. Gates may only reference previous wires. Output positions and values
are public and bound into the transcript. To expose an input as public, include
its wire in `outputs`. Duplicate output wires and repeated operands are allowed.
The prover evaluates its own witness and rejects mismatched public outputs.
Each invocation obtains fresh OS entropy. There is no reusable commitment API.

Circuit shapes are bounded and checked. The verifier rejects noncanonical proof
lengths and trailing bytes before parsing backend openings. Proofs bind the gate
types, operand indices, output indices, output values and caller context.

## Construction

1. Commit only inputs and AND outputs. Reconstruct XOR/NOT wires as affine
   expressions. Translate input Booleanity, AND correctness and output equality
   to constraint tables A, B, C satisfying A*B+C=0 at each Boolean index.
   Pull terminal linear forms back to committed cells by walking the circuit
   backwards; XOR distributes coefficients and NOT also updates a constant.
2. Commit to those compact circuit cells, three fresh mask coefficients per sumcheck round and
   one fresh linking pad delta, using Bizook. Derive the constraint weighting
   point tau only after this root is fixed.
3. Run cubic sumcheck on eq_tau*(A*B+C)+R. The mask R has zero Boolean sum for
   every coefficient assignment, including malicious ones. Its round i
   contribution is `carry*X + a_i + b_i*(X²+X) + c_i*(X³+X)`. Transmit only
   the constant, quadratic and cubic coefficients (48 bytes per round).
4. Commit to six hidden terminal cells: A(r), B(r), C(r), R(r), A(r)*B(r), delta.
   This second Bizook commitment includes one multiplication constraint.
5. After both roots, sample four link coefficients eta. Send only the padded
   aggregate T=delta+sum eta_j*L_j(W). Derive theta after T.
6. Open each commitment once. The first opening verifies the aggregate T;
   the second simultaneously checks its link to the terminal cells and the
   final sumcheck equation. Public affine constants are included in its target.

No terminal witness evaluation is sent directly. All explicit outer messages
are masked. Masks and the linking pad are never reused.

`QUERY_BITS=110` is the existing backend's query-count parameter, **not** a
proved 110-bit security guarantee for Zlock. The elementary outer soundness
bound is (4m+2)/2^128 conditional on the backend binding properties; backend
errors, circuit-size dependence and Fiat–Shamir losses must be added separately.

## What is reused and what is new

- **Flock:** actual architecture-specific GF(2^128) multiplication, unreduced
  carry-less products, reduction and split-half folding kernels. The pinned
  source is the local Flock challenge fork; [THIRD_PARTY.md](THIRD_PARTY.md)
  records its revision, original paths, licenses and adaptations.
- **Bizook:** the entire existing additive Reed–Solomon/Merkle hiding opening
  backend as a local Cargo dependency, without changing its protocol. In
  particular, retain its affine encoding domain: blindly using Flock's
  unshifted domain would break the current random-padding argument.
- **New here:** the compact characteristic-two cubic mask, hidden terminal
  reduction and shared-pad linking implementation, circuit interface, transcript,
  proof framing, cubic kernel and validation tests. The algebra is spelled out
  without claiming novelty or a published construction.

This baseline represents each committed cell by a full field element and
constructs a linear verification form explicitly. It uses reverse circuit
walking to eliminate XOR/NOT cells, but does not yet implement Flock's packed
Boolean commitment/ring switching or full optimized lincheck,
univariate skip, recursion tower or list-decoding profiles. Optional backend
parallelism is described below.
The verifier is linear in circuit size; this is not a claim of succinct
verification. All randomness and field operations inherit the experimental
backend's side-channel and memory-erasure limitations.

## Build, test and measure

From the repository root:

```sh
CARGO_TARGET_DIR=/tmp/zlock-target cargo test --offline --release --manifest-path rust/zlock/Cargo.toml
CARGO_TARGET_DIR=/tmp/zlock-target cargo run --offline --release --manifest-path rust/zlock/Cargo.toml --example and_xor
CARGO_TARGET_DIR=/tmp/zlock-target cargo run --offline --release --manifest-path rust/zlock/Cargo.toml --example bench -- 4096 5
```

The benchmark reports complete prove time (witness generation and both
commitments included), verification and proof bytes. Compare with a baseline
only at the same relation, machine and security assumptions. Current Flock
throughput numbers are not comparable to a different circuit with ZK overhead.
On x86, optimized Flock kernels require appropriate compile-time CPU features
(e.g. `RUSTFLAGS='-C target-cpu=native'` on the machine that will execute them).

Tests exercise arithmetic compatibility, optimized versus reference kernels,
mask identities, circuit correctness, false circuit witnesses, non-Boolean
witnesses, transcript binding, malformed lengths and tampering with both
commitments and their openings.

## Next engineering steps

The main cost risks are full-field committed-cell storage, the second backend's minimum
commitment size, and materializing dense constraint/verification tables. A
future packed/ring-switched commitment must preserve the adaptive hiding
interface used by the argument. Changing the encoding or revealing terminal
values to import a faster Flock routine would require a new privacy argument.
This crate is not integrated into the ML-DSA credential prover.

## Keccak workload

`keccak::keccak_f1600()` constructs the complete 24-round permutation with
1600 input bits. Its outputs are checked against a published zero-state vector
and the independent RustCrypto implementation on varied states. The example
exposes 256 output bits and benchmarks proving the permutation relation:

```sh
CARGO_TARGET_DIR=/tmp/zlock-target cargo run --offline --release --manifest-path rust/zlock/Cargo.toml --example keccak -- 5
```

This is not SHAKE: it does not implement sponge padding, absorption, squeezing
or domain separation, and it is not an ML-DSA verifier.

## Recorded baseline

On an Apple M1 Pro, one thread, medians of five proofs after one warmup:

| Relation | Prove, including commitments | Verify | Proof bytes |
|---|---:|---:|---:|
| 4,096 mixed gates | 2.044 ms | 0.656 ms | 210,848 |
| One full Keccak-f[1600], 256 output bits public | 21.258 ms | 6.490 ms | 244,448 |

The Keccak circuit has 192,086 gates but commits only 40,000 circuit cells.
These are development measurements on a shared machine, with the security
limitations above. [Raw results and commands](results/bench-20261118.txt).

## Leaderboard optimization update

The field/folding source is now pinned to the promoted Yukon leader
`5382d65cbabe2e17df916593eeaebcea2df1f7b3`. See
[the transfer audit](OPTIMIZATIONS.md) for applied optimizations, measured rejected
experiments and protocol/architecture-specific work that remains unported.
The original baseline table above is historical.

For repeated use of one fixed public statement:

```rust
let prepared = zlock::PreparedCircuit::new(&circuit, &outputs)?;
let proof = prepared.prove(&private_inputs, b"application context")?;
assert!(prepared.verify(b"application context", &proof));
```

Only validated public circuit data is retained; every proof uses fresh witness
storage, OS randomness and commitments. Changing the public outputs requires
new preparation. The default build is serial; optional parallel encoding and
Merkle hashing can be enabled without changing proof bytes:

```sh
RAYON_NUM_THREADS=6 CARGO_TARGET_DIR=/tmp/zlock-target cargo run --offline --release --manifest-path rust/zlock/Cargo.toml --features parallel --example prepared_keccak -- 9
```

Latest same-machine medians: 18.139 ms prove / 4.194 ms verify for the serial
convenience API; 9.444 ms / 2.050 ms with six-worker backend and public preparation
cached (2.614 ms preparation once). Proofs remain 244,448 bytes. This update
changes implementation costs, not the unresolved security claims.
