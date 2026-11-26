# Linear-opening implementation comparison

This standalone crate links native Flock's experimental hiding PCS and direct
`zook3`. It adds no Zook dependency to `rust/zlock`. It compares exactly the
same GF(2^128) vector, public linear form and target, at 16,384 and 65,536 packed
field cells. There are no product or membership claims, circuit constraints,
ML-DSA statements, or frontend reductions in this microbenchmark.

Run from this directory so its native-CPU build configuration is applied:

```sh
cargo run --offline --release -- 5
```

Both systems run on one Rayon worker; Zook's optional parallel feature is
disabled. Each size has one excluded warmup and five measured repetitions by
default. Execution order alternates between systems. Every repetition creates
fresh masks from OS entropy, commits, opens once, verifies, checks rejection of
an incorrect target outside the timer, and checks that commitment roots change.
The two field APIs' inner products are checked equal before timing.

Commit time includes random sampling, masks, encoding and Merkle commitments.
Opening time includes native proof serialization, since Zook's opening API
already returns serialized bytes. Native verification includes deserializing
both proof and commitment; Zook verification parses its native proof format.
Both opening timers include releasing the consumed commitment state.
Public-vector generation, form construction and target calculation are excluded
equally. Median total time is calculated from each repetition's commit+open
sum, not by adding independently calculated medians. Proof sizes exclude the
separately reported commitment and the public form/target common to both.

The workloads match, but the security parameters do **not**: Zook uses its
110-bit per-round target explicitly, while native hiding uses Flock's `Secure`
configuration with a 120-bit target, UDR and configuration-dependent grinding.
The program prints exact layouts, rates, queries and grinding. Neither target
is a claim of an established end-to-end security theorem. Both hiding
constructions are experimental; their respective security documents contain
unproved or conditional arguments. Native uses Blake3 for Merkle and transcript
hashing with SHA-256 form hashing; Zook uses SHA-256 throughout. Native low
coefficient pads and recursive Ligerito differ from Zook's affine-domain pads
and two-stage code switching. These are material algorithm and parameter
differences, not tuning held constant by this benchmark.

Results measure one shared linear-opening primitive. They do not compare full
Zlock circuit proving with Zook, establish equivalent security, or predict
large-instance leaderboard performance.
