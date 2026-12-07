# Zook with zero knowledge off on x86

In the final three-way comparison the retained ZK-off worker measured **148.463 ms**, the starting ZK-off worker **150.565 ms**, and Flock **135.340 ms**. Zook saved **2.102 ms** against zx9 and finished **13.123 ms** behind Flock. Individual timings for the retained worker were 148.025, 148.653 and 148.463 ms. [Final raw scores and harness logs](logs/parity/final.tgz)

The retained worker is `zx10-pruned`. It proves the same four-in-three circuit as the starting revealed worker. Its first commitment covers 17/32 of the ambient transform domain. The prover computes just the right child of the old lower subtree and performs 375, 160, 115 and 99 opening queries, with 18 grinding bits in each round. These changes produced verified proofs below the 500,000-byte cap in every measured trial. The smaller commitment domain is a protocol change. Pruning its transform is an implementation change and reproduced the unpruned canonical proof byte for byte.

## Matched measurements

Each row is a separate session on the existing c7i.4xlarge with 16 vCPUs, 262,144 compressions per proof, two warm-ups and three measured trials per arm. Each system verified its outputs with its own verifier. Flock used the pinned e019293e build. The proof size is the largest measured for the candidate in that row.

| Candidate | Candidate median, ms | Zook control, ms | Flock median, ms | Candidate bytes |
|---|---:|---|---:|---:|
| Smaller commitment domain | 150.281 | 150.878 (starting zx9 revealed) | 135.139 | 480,036 |
| Pruned transform | 147.379 | 148.688 (smaller domain) | 136.124 | 479,108 |
| Three-stage opening | 151.364 | — | 134.734 | 481,004 |
| Batched contiguous leaf hashing | 149.590 | 147.921 (pruned) | 134.947 | 480,816 |
| Contiguous witness writes using an eight-lane transpose | 149.018 | 148.683 (pruned) | 136.179 | 479,004 |
| Final pruned transform | 148.463 | 150.565 (starting zx9 revealed) | 135.340 | 478,952 |

The pruned transform passed the honest, false-witness, sparse and proof-mutation tests. Both implementation variants in the last two rows also reproduced the pruned canonical proof. The witness variant additionally reproduced four full input sequences and verified identical proof bytes for the seed-based and materialized input paths. [Opening and kernel logs](logs/parity/opening-and-kernel.tgz) · [Hashing and witness logs](logs/parity/hash-and-witness.tgz)

Two other experiments were screened in process with three measured proofs per arm. Moving the first-round Reed–Solomon projection into witness generation raised end-to-end latency from 151.9 to 168.5 ms. Witness generation rose from 32.6 to 65.1 ms. Switching the AG accumulator from four carry-less multiplications to three reproduced the original proof but increased the paired median from roughly 148 to 150 ms. Neither kernel was adopted. [Stage logs](logs/parity/opening-and-kernel.tgz)

## Proof and security scope

For the four-stage profile the sizing script gives a worst-case 495,752 bytes and 101.554 bits under the scalar unique-decoding and grinding assumptions. The three-stage profile gives 493,632 bytes and 101.778 bits under the same assumptions. These are conditional model calculations. The revealed-claim reduction, Fiat–Shamir compilation and public input binding have the limitations documented in the project state. The x86 measurements apply to the experimental Zook verifier. [Conditional calculation](src/parity/conditional_bounds.py) · [Project state](../CURRENT_STATE.md)

The largest measured opportunity after the zero-check is still the opening. The four-stage worker before pruning measured 18.9 ms there, and 8.3 ms in the separate witness fold. Flock's previously measured opening was 8.1 ms. Transferring its opening requires a verifier change. Flock reconstructs the 128 claim weights from its skip coordinate and first outer coordinate, whereas Zook's two claims use the C and AB weights derived by its front end. A replacement must authenticate both claims against the same root absorbed before the zero-check and account for building that root in its timing. No hybrid timing has been measured. [Stage logs](logs/parity/opening-and-kernel.tgz) · [Flock stage comparison](ROUND7_STATUS.md)

The source snapshot contains the exact prover, verifier and build script used by the retained worker on the existing zx9-derived tree. The session driver sets the query and grinding overrides in the sandbox worker wrapper. [Retained source](src/parity/zx10-pruned-source.tgz) · [Domain change](src/parity/domain.sh) · [Pruned transform](src/parity/pruned.sh) · [Harness driver](src/parity/compare.sh)
