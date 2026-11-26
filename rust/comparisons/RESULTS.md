# Shared linear-opening microbenchmark — 2026-11-18

The experimental native Flock hiding PCS had lower median commit-plus-open
time at both measured sizes. Direct Bizook had smaller proofs and faster
verification. This compares the same mathematical linear-opening statement;
the security configurations differ and this is **not** a complete Zlock versus
Bizook protocol comparison.

Five measured repetitions, one excluded warmup per size and system, one thread.
Timings are milliseconds. Total is the median of each trial's commit+open sum.

| Packed GF(2^128) cells | System | Commit | Open | Total | Verify | Proof bytes |
|---:|---|---:|---:|---:|---:|---:|
| 16,384 | Native hiding | 3.782 | 1.496 | 5.386 | 1.708 | 377,280–378,144 |
| 16,384 | Direct Bizook | 4.866 | 0.963 | 5.841 | 0.566 | 125,284 |
| 65,536 | Native hiding | 14.478 | 3.267 | 17.745 | 2.769 | 426,360–427,512 |
| 65,536 | Direct Bizook | 21.303 | 4.047 | 25.330 | 1.738 | 145,620 |

Native total time was about 8% and 30% lower respectively. Its proofs were
about 3.0 and 2.9 times larger. Add 40 commitment bytes for native and 32 for
Bizook. The public form and target are common statement data and are excluded
from both wire-size counts.

These are short local measurements, not confidence intervals. At 65,536 cells,
native trial 5 had a 77.598 ms commit outlier; it remains in the raw data and in
the median calculation. No measured trial was discarded. Native proof length
varies with Merkle multiproof paths. The initial warmup at 16,384 cells also
shows a substantial first-opening setup cost, recorded in the raw output.

## What was held equal

Both systems received exactly the same deterministic full-field vector, public
linear form and target. Their field inner products were checked equal before
timing. The vector can represent 128 packed Boolean bits per field cell, but
the benchmark proves only a K-linear form of those cells. There are no circuit,
product, membership or ML-DSA statements. Every timed proof verified; changing
the target by one was rejected in an untimed check.

Each repetition used fresh OS entropy and one-use masks, and produced a new
commitment root. Timings include random sampling, all hiding pads/banks, encoding,
Merkle commitments, opening, and release of commitment state. Native proof
serialization and verification deserialization are included to match Bizook's
byte-oriented API. Only shared input preparation and target computation were
excluded. System order alternated between repetitions. Other agents' builds
and benchmarks were stopped for this run.

## Material differences

* Native uses Flock `Secure`, whose actual configured target is **120 bits**,
  not 128. Its arithmetic field has 128 bits. Bizook explicitly uses its
  **110-bit per-round target**. These parameter targets are not established
  end-to-end security levels.
* At 16,384 cells, native commits 65,536 padded field cells with initial 64
  lanes, query counts `[294,182,137]`, inverse-rate logs `[1,2,4]` and fold
  grinding `[1,0,0]`. Bizook has 2,304 witness coefficients plus 149 pads per
  witness column, initial domain `2^14`, and queries `[139,124]`.
* At 65,536 cells, native commits 262,144 padded field cells, queries
  `[291,179,148,131]`, inverse-rate logs `[1,2,3,5]` and fold grinding
  `[3,2,0,0]`. Bizook has 8,448 witness coefficients plus 144 pads per witness
  column, initial domain `2^16`, and queries `[135,123]`.
* Native uses Blake3 Merkle/transcript hashing, SHA-256 form hashing, low-degree
  pads on the unshifted additive domain and recursive Ligerito. Bizook uses
  SHA-256, affine-domain high-degree pads and its two-stage code switching.
* Both constructions are experimental. Native's concrete adaptive-Merkle and
  Fiat–Shamir hiding composition remains a security obligation; Bizook's design
  also explicitly states its argument is an unreviewed proof sketch. Neither
  these timings nor successful verification establishes those security claims.

## Reproduction

Environment: aarch64 macOS 27.0.1, Rust
`1.100.0-nightly (787af2b8c 2026-08-25)`, release optimization with thin LTO,
one codegen unit, `target-cpu=native`, AES/PMULL and SHA-2 CPU features enabled.
The CPU model was not recorded. Bizook's optional parallel feature was disabled;
all native Rayon work ran in one worker.

From `rust/comparisons`:

```sh
CARGO_TARGET_DIR=/private/tmp/zlock-comparison-target cargo build --offline --release
/private/tmp/zlock-comparison-target/release/zlock-bizook-comparisons 5
```

The working directory is significant: Cargo discovers the local native-CPU
configuration from it. `--manifest-path` from the repository root does not load
that nested configuration automatically.

See [raw trials and parameters](results-2026-11-18.txt),
[harness and methodology](README.md), [Bizook's design](../bizook/DESIGN.md), and
[native hiding security notes](../zlock/crates/flock-core/src/pcs/HIDING.md).
