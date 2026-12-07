# T15 literature and leaderboard sweep (LANDSCAPE_DEC2)

Reading and counting only. No ssh, no benchmark, no code change.
Labels: [S] stated by the source, [C] counted here, [E] estimate with its assumption.
Read levels: FULL TEXT, PARTIAL (sections named), ABSTRACT ONLY.

## Checkpoint, 2026-12-02 12:10 UTC (work in progress; the final structure replaces this section)

This section is a safety copy. Nothing in it is a verdict yet.

### C1. Sources read so far

| Source | Read level | Where the text came from |
|---|---|---|
| AG skip, ePrint 2026/2494 (Dalal, Bünz, Hemo, Rothblum), dated 2026-10-15 | PARTIAL: abstract, Sec. 1.1 to 1.5, 2.2, 2.3 | open copy of the paper in the authors' certificate repository (local text copy from Nov 30); ePrint abstract page |
| SPIN, ePrint 2026/2317 (Peceny, Rachuri, Raghuraman, Rindal), 2026-10-02/04 | ABSTRACT ONLY | ePrint abstract page |
| Flock, ePrint 2026/1329 = arXiv 2607.27491 (Bünz, Rothblum, Wang); ePrint revised 2026-09-19 | ABSTRACT ONLY so far (full text is available on arXiv; not yet re-read for this task) | ePrint abstract page |
| BinarySpartan, ePrint 2026/1656 (Setty), last revision 2026-09-03 | ABSTRACT ONLY | ePrint abstract page |
| Mikros, ePrint 2026/2646 (Cong), 2026-10-26 | ABSTRACT ONLY, plus the top-level README of its public code repository (github.com/mirandaprivate/mikros_flock) | ePrint abstract page; GitHub |
| Sumcheck bit packing, ePrint 2026/2770 (Frigo, shelat), 2026-11-06 | ABSTRACT ONLY | ePrint abstract page |
| Sum-check over the monomial basis, ePrint 2026/762 (Dao et al.) | ABSTRACT ONLY | ePrint abstract page |
| Speeding up sum-check proving (extended), ePrint 2026/587 (Dao et al.) | ABSTRACT ONLY | ePrint abstract page |
| LaBinius, ePrint 2026/2103 (Osadnik, Seiler) | ABSTRACT ONLY | ePrint abstract page |
| Rotor 2026/2175, BitZ 2026/2141, tower-field sumcheck 2025/594 | ABSTRACT ONLY | ePrint abstract pages |
| Challenge README, Layr-Labs/flock-challenge-multi, branch main | FULL TEXT | raw.githubusercontent.com |
| Live leaderboard data | FULL (both Flock tracks, all promoted rows) | api.yukon.org, the public API that the leaderboard page calls |
| Public notes of x86 entries 2, 3 and 4 | FULL TEXT (untrusted submitter text) | api.yukon.org/api/submissions/<id> |

### C2. Leaderboard facts (live, fetched 2026-12-02 about 12:03 UTC)

- snark.fast answers with a 301 redirect to https://www.yukon.org/flock. That page is a client-rendered shell.
  The rows below come from the API the page itself calls:
  `https://api.yukon.org/api/benchmarks` and
  `https://api.yukon.org/api/benchmarks/<name>/submissions?view=board`.
- Score = 262,144 / median of 100 measured trial times. Proof file limit 500,000 bytes. [S, README]
- **Every entry is Flock.** The benchmark text is "Optimize Flock's Rust prover sources". Only
  `crates/flock-core/src` and `crates/flock-prover/src` may be edited. A prebuilt, checksum-pinned verifier
  rebuilds the pristine packed witness, and the submitted commitment root and every PCS parameter must match. [S, README]
  So there is no entry with a different proof system, code or opening on either track.

x86 track (`eigenlabs/flock-challenge-multi/x86`; c7i.4xlarge, Xeon 8488C, 16 vCPU / 32 GB, 16 threads, Rust 1.97.0).
216 promoted submissions, 30 solvers. Baseline score in the API: 400,569 compressions/s (README: 381,080).

| Rank | Solver | Compressions/s | Median time | Largest proof | Published (UTC) | Commit |
|---|---|---|---|---|---|---|
| 1 | ercumentyildirim | 2,429,852.5 | 0.107885 s | 439,503 B | 2026-12-02 10:38 | 50eb6413 |
| 2 | kaankolcu | 2,405,341.0 | 0.108984 s | 439,375 B | 2026-12-02 02:23 | 245addcb |
| 3 | e-man07 | 2,372,627.0 | 0.110487 s | 439,823 B | 2026-12-02 00:05 | 761af502 |
| 4 | e-man07 | 2,348,677.6 | 0.111613 s | 439,567 B | 2026-12-01 17:57 | 1f152049 |
| 5 | e-man07 | 2,324,404.9 | 0.112779 s | 439,503 B | 2026-11-30 18:56 | b20cb312 |
| 6 | fkiene | 2,297,540.4 | 0.114098 s | 439,407 B | 2026-11-21 10:21 | 4e7f729f |

Row 6 (4e7f729f) is the tree this project measures as "top Flock". It is no longer first.
The record moved by 5.4% in time since Nov 21 (0.114098 s to 0.107885 s on the official runner). [C]

Apple Silicon track (`eigenlabs/flock-challenge`; 10 threads). 445 promoted submissions, 62 solvers.
Baseline 516,420 compressions/s.

| Rank | Solver | Compressions/s | Median time | Largest proof | Published (UTC) |
|---|---|---|---|---|---|
| 1 | pepedesigner | 3,230,328.7 | 0.081151 s | 440,143 B | 2026-12-02 10:21 |
| 2 | kaankolcu | 3,228,885.5 | 0.081187 s | 439,663 B | 2026-12-02 09:47 |
| 3 | kaankolcu | 3,226,434.8 | 0.081249 s | 438,991 B | 2026-12-02 08:20 |

Techniques named in the notes of the top x86 entries (submitter text, not verified here): a Karatsuba
accumulator for round two of the zero-check, a carry-less-multiply finalizer for round one, fused NTT layers,
compact A/B stream layouts, 8-row GFNI fold kernels with a baked challenge, a Merkle tree stored from level 3.
All are implementation changes with byte-identical proofs.

### C3. What the SPIN abstract states (ePrint 2026/2317; abstract only)

- SPIN = Single-Permutation INterleaved binary codes: a blockwise outer encoder, one global interleaver, a recursive inner encoder.
- Structured SPIN: rate 1/2, O(N) bit operations for encoding and transposed encoding. Minimum distance above 0.11 N
  with probability 1 - o(1) over the choice of the code. Distance and rate guarantees checked in Lean.
- Finite lengths: rate 1/2, relative distance above 0.10, setup-failure probability below 2^-40, certified at
  message lengths 2^16, 2^18, 2^20, 2^22, 2^24.
- Commitment: "a Brakedown-style polynomial commitment scheme", integrated into Flock in place of Ligerito.
- "Commitment and one opening of 512 MiB take 509 ms on one core, with a 100-bit interactive fixed-matrix testing
  target; this excludes code-setup failure, extraction, and Fiat-Shamir reductions."
- "replacing Ligerito with SPIN-Brakedown improves prover throughput by 1.63 to 2.29x at the measured workloads,
  with larger proofs and slower verification."
- Machine named in the abstract: one Ryzen 9 7950X thread, for the correlation-generator timing only.
  Machine, threads, proof sizes and verifier times of the Flock comparison: not stated in the abstract.

### C4. Still to do

- SPIN: find full text outside ePrint (code repository, slides); proof sizes, verifier times, machine.
- Mikros: read the repository logs and README numbers (batch of 256 hashes, one thread, Xeon Gold 6342).
- BinarySpartan: find proof size and security statement.
- Binius64 AND-reduction and shift-reduction (binius.xyz), current version.
- Flock: arXiv version history, public repository, AG skip status.
- GKR / layered proofs for Boolean hash circuits; small-field and packed sumcheck; RMFE packing: more searches.
- Budget estimates per source, verdict, list of queries and refused pages.

## Checkpoint 2, 2026-12-02 about 13:00 UTC (appended; still work in progress)

### C5. SPIN, full text now read (authors' repository github.com/ladnir/spin_codes, `research/paper/*.tex`)

The repository manuscript is newer than the ePrint abstract (ePrint: 509 ms and 1.63 to 2.29x; repository: 274 ms
and 1.74 to 2.48x, "Turbo SPIN"). Read: abstract, applications section, PCS and Flock appendices, both result tables.

- Commitment: Brakedown-style. Boolean table in R rows of K bits, each row encoded to N = 2K bits (rate 1/2),
  Merkle tree over columns. Opening: one random row combination and one evaluation-weighted row combination, both
  sent in full (K field elements each), then 2045 column samples (standalone) or two openings with 2110 samples each (in Flock). [S]
- Security statement: "conditional 100-bit fixed-matrix testing target". Conditional on code distance above N/10,
  which holds except with setup probability below 2^-62.3 (K = 2^16) and 2^-60.3 (K = 2^18). Excludes the setup event,
  commitment extraction and Fiat-Shamir. "It is not a complete composed security theorem." [S]
- Machine: one Ryzen 9 7950X core, 4.5 GHz requested, boost off, one worker. Rust 1.96.0. [S]
- Flock comparison, BLAKE3 compressions, prover / verifier / proof [S]:
  2^14: SPIN 87 ms / 34 ms / 6.2 MiB; Ligerito Fast100 215 ms / 28 ms / 0.3 MiB (2.48x).
  2^16: SPIN 328 ms / 39 ms / 10.6 MiB; Ligerito Fast100 571 ms / 28 ms / 0.4 MiB (1.74x).
  At 2^16: commitment 51.9 vs 162.0 ms, opening 35.6 vs 141.7 ms; the PCS explains 216 of the 244 ms saved.
  No measurement at 2^18 compressions and none with more than one thread.
- Standalone at 512 MiB of input (our witness volume), one core [S]: 274 ms, verify 14 ms, proof 18.2 MiB (R = K = 2^16);
  273 ms, 9 ms, 12.4 MiB (R = 2^14, K = 2^18). Split: 69 ms encoding, 129 ms column hashing, 64 ms row combinations.
- Under a 500,000 B cap: the proof is 25 to 38 times too large. A smaller-proof composition (Blaze-style code
  switching) is named as theory only: "We give no concrete SPIN-Blaze instantiation, parameters, or performance." [S]
- No public code for the Flock integration was found.

### C6. Other facts collected since checkpoint 1

- Upstream Flock repository (github.com/succinctlabs/flock, pushed 2026-11-29), README, FULL TEXT: on Apple M4 Max,
  10 threads, 2026-10-25, "with the AG zerocheck (the aarch64 default)": 957.7 k BLAKE3 compressions/s at batch 2^18.
  x86 still uses the Reed-Solomon skip ("the AG round-1 kernel is NEON-only").
- Upstream note `docs/yukon-optimizations.tex` (PARTIAL: abstract, preliminaries, sections on the union protocol, the AG
  default, degree-one rows, live-span lookahead, strict-128 audit, closing status). New protocol-level item:
  **degree-one rows leave the zero-check and are checked by the lincheck** (`docs/zeroed-linear-words.md`).
  Measured there (Apple M4, 10 threads, 2^18 BLAKE3): zero-check 140 ms with nothing dropped, 129 ms with the
  7 input and 4 output words of 92 dropped and a lookahead over live spans (tail 62 to 28 ms).
  The project screened only the prover-only variant for the AG kernel (T9a, rejected, at most 0.8 ms).
- Mikros (ePrint 2026/2646), repository logs, FULL (logs) / ABSTRACT ONLY (paper): Xeon Gold 6342, ONE thread.
  Product check alone, N = 2^30: Mikros 684.5 ms, research Flock with skip 7: 995.2 ms (1.45x).
  256 BLAKE3 compressions end to end: Mikros 69.3 ms / proof 180.6 KiB, Flock 104.5 ms / 279.9 KiB (1.51x).
  Its product check is a Reed-Solomon skip over 128 positions with GF(256) interpolation. Not zero knowledge.
- BinarySpartan (ePrint 2026/1656): abstract of the 2026-09-03 revision: 872,000 BLAKE3/s on 12 M4 Max cores.
  A third-party note on an EARLIER revision reports 100-bit unique-decoding parameters, no grinding, proof 519 KiB at
  2^14 BLAKE3, not zero knowledge, univariate skip of 4 rounds. Not verified against the paper.
- Binius64 Blueprint, version dated 2026-11-16 (still the current file at binius.xyz/spec.pdf), PARTIAL (Sec. 1, 4.3, 4.7.1):
  the AND reduction is a Reed-Solomon skip over 64 points in GF(2^8) with three fixed first challenges, then ordinary
  degree-3 rounds over GF(2^128). No newer product check in it.
- Flock paper: arXiv has v1 only (2026-07-29); its comment points to ePrint 2026/1329 (revised 2026-09-19) as current.
