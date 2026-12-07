# Idea log and coverage checklist (X86_FULL)

Status words: OPEN (not started), ACTIVE, SCREENED (stage evidence only), INTEGRATED (in an experimental
full prover, measured end to end), ADOPTED, REJECTED (with scoped evidence), BLOCKED (exact dependency).
Security status is recorded separately from speed: measured / tested / modeled / argued / machine-checked.

## Recent decisions and assignments

Search this log by mechanism and alias before opening a task. Each row covers the stated build or layout. Detailed timings and logs live in the linked report. ACTIVE records the last assignment. Check its report or owner before resuming after an interruption.

| Mechanism and aliases | Decision and scope | What could change the decision | Evidence |
|---|---|---|---|
| R8-B, later zero-check, rounds 2–5, octa-major, leader port, canonical rows | REJECTED on Zook's current row layout. The leader reader ran at control speed. | A producer and consumer for octa-major rows with a counted conversion cost. | [Controlled layout test](LEADER_ROUNDS.md) |
| R8-F, dead-word skip, constant-row elimination, B=1, inactive SIMD lanes | REJECTED by count for the current packing. Estimated upside ≤0.8 ms before repacking. | Show which complete SIMD batches disappear and charge the new packing work. | [T9a](T9.md) |
| R8-F, AG scheduling, port pressure, thread placement, first-round kernel | ACTIVE at last handoff, assigned to zx11-ag. Dead-word skip is separately closed. | Check the existing worker's report or job before starting another screen. | [Round 8 ledger](ROUND7_STATUS.md) |
| R8-D, z-fold, witness fold, opening, L0 fold, sparse L1 kernel update | ACTIVE at last handoff, assigned to zx11-back. | Recover its measurements first. Name the exact pass for any follow-up. | [Round 8 ledger](ROUND7_STATUS.md) |
| ZK off, revealed claims, 17/32 domain, pruned transform, zx10-pruned | ADOPTED as the x86 ZK-off baseline. Final median 148.463 ms against 135.340 ms for Flock. | Use as control for a changed mechanism or an explicit replication. | [Final comparison](PARITY.md) |
| Three-stage opening, fewer commitment rounds | SCREENED on the revealed protocol. 151.364 ms, with Flock at 134.734 ms in that session. | A different opening geometry with a quantified saving and proof-size budget. | [Opening experiments](PARITY.md) |
| Contiguous leaf hashing, batched BLAKE3, unsalted leaves | REJECTED for the tested batched hash implementation. 149.590 ms vs pruned 147.921 ms. | Identify a different source of hash cost. | [Paired timings](PARITY.md) |
| Tiled witness writes, eight-lane transpose, scatter stores | REJECTED for the tested tile. 149.018 ms vs pruned 148.683 ms. | Count the shuffles and stores removed by a different layout. | [Paired timings](PARITY.md) |
| AG Karatsuba, three-multiply accumulator, carry-less multiply | REJECTED in the paired kernel screen. About 150 ms vs 148 ms. | Show how new scheduling or accumulation avoids the offsetting work. | [Kernel screen](PARITY.md) |
| RS projection, Reed–Solomon first round, witness preprojection | REJECTED for the tested port. Moving projection to the witness generator raised total time from 151.9 to 168.5 ms. | Account for the added witness-generation cost. | [Stage timings](PARITY.md) |

## Checklist (Astra backlog PRIORITIES.txt tasks 1-6 + Fable review + T0-T5 + B1)

| # | Idea | Source | Status | Evidence so far |
|---|---|---|---|---|
| 1a | AG skip, suffix kernel | Astra 1, Fable | SCREENED | GFNI kernel 25.6-26.6 ms measured; vs constructed control 38.6-39.0 ms (assumed 9/16 factor) |
| 1b | AG skip, real weights / pinned packing | Astra 1 | INTEGRATED | new pins r_i = X^(2^i)/(1+X^(2^i)); group weights eq(r[7..26)); see 1d |
| 1c | AG skip, folds, C arm, masks, transcript, verifier, tail | Astra 1 | INTEGRATED (tested; security argued, not proved) | zx6-ag: fold table from phi(P); C prefix embedding; 158-coin additive mask; verifier samples P; test/false/sparse PASS |
| 1d | AG skip, integrated end to end | | INTEGRATED, measured | paired A/B/B/A 21 proofs: AG 0.1710/0.1715 s vs RS 0.1823/0.1818 s (-10.8 ms); proofs <= 479,264 B; verifier 4.4 ms |
| 2 | RMFE skip alternative | Astra 1 | REJECTED (op count, estimate) | RMFE.md: est. 46-50 ms vs AG measured 25.6-26.6 ms; suffix 2.99 vs 2.47 bits/constraint; extra transposes |
| 3a | Opening: same-construction speedups | Fable T2 | ACTIVE | 21-proof medians measured; L0 fold overlap: -0.6 ms stage (7.0 vs 7.6), proof identical; other items near compute/bandwidth bound |
| 3b | Opening: alternative hiding opening | Astra 2 | REJECTED by count except LD variant | OPENING_DESIGN.md: VEIL wrapper/Binius64 mask/Flock geometry rejected by count; ZK costs ~0.5 ms; recommended Zook's own IOPP with LD at levels >= 1 (= 4b) |
| 4a | Query bounds: list decoding (Zook paper rev. 2026-11-16) | Astra 3, Fable | SCREENED (modeled bound) | LIST_DECODING.md + ld_model.py: no gain at level 0 (rate 2/3); levels >= 1 drop to ~77/78/70 queries |
| 4b | LD at levels >= 1, halved L1/L2 domains | B1, LD | REJECTED (integrated, measured) | LD_IMPL.md: all tests PASS, max proof 480,760 B measured; -0.28 ms end to end (3 A/B/B/A sessions): -3.8 ms encoding offset by +2.2 ms fold grinding +0.85 ms OOD |
| 5 | Later zero-check rounds | Astra 4 | INTEGRATED (small) | DUMMY_TAIL.md: -1.25 ms on later rounds, proof identical; in zx6-ag; other boundary changes rejected by count (LATER_ROUNDS.md) |
| 6a | KS5 full-cost assessment / adapter | Astra 5 | REJECTED (measured screen) | KS5_CARRY.md: later rounds scale 1.93-2.04x; net -1 to -10 ms; zero value with AG |
| 6b | Carry-aligned circuit screen | Astra 5 | REJECTED (measured screen) | KS5_CARRY.md: +8.1 ms generator+projection (+16%); correct on 4096 compressions; zero value with AG |
| 7 | Structural design reducing committed data / passes | Astra 6 | SCREENED (count + measured screen) | STRUCTURAL.md best est. ~131 ms; its lead (subfield-twiddle NTT domain) REJECTED by measured screen (NTT_DOMAIN.md: net -0.7/-1.9 ms with conversion); tower-basis packing variant: upper bound 8.6-9.2 ms, not integrated (see entry) |
| 8 | Combine and retest | | DONE (Nov 30 session) | zx6-ag 0.1701/0.1696 s vs zx4 0.1846/0.1843 s vs Flock 0.1427/0.1428 s (logs/final) |
| H | Host stop/start diagnostic | Fable, T0, NEXT_PROMPT | DONE: no change | stop/start by the user 13:37 UTC; same unchanged binaries before/after: zx4 0.1848/0.1854 -> 0.1840/0.1855 s, Flock 0.14289 -> 0.14344 s; bandwidth 96.5 -> 97.8 GB/s; same AZ id euc1-az1 and microcode; no quota/throttling. Host hypothesis not supported; ratio unchanged (logs/hostdiag) |

## Entries
(one block per idea: hypothesis, sources, mechanism, cheapest test, result, correctness/security, next step)

### 2. RMFE skip (2026-11-30) — REJECTED on an instruction count
- Hypothesis: RMFE-based skip (Soukhanov, HackMD note + hashcaster2) beats the AG skip on x86.
- Sources/mechanism/counts: RMFE.md (agent research; public sources, nothing blocked).
- Cheapest test: op count in the measured AG kernel's style, scaled by measured AG per-step ns. Result (estimate):
  7.4-8.0 ns per 64 constraints vs AG 4.22 measured -> ~46-50 ms at 16 threads vs AG 25.6-26.6 ms; first message
  4.6-6.1 KB vs 3.8 KB of proof room. No kernel built: the estimate's optimistic bound (~30 ms) already loses to AG.
- Security: not evaluated beyond the round's Schwartz-Zippel error (~2^-119.4, agent's bound).
- Next: none unless AG integration fails for a reason RMFE avoids (e.g. curve sampling cost); then revisit.

### 3a. Opening, same construction (2026-11-30) — ACTIVE
- Measured (21-proof medians, zx6, logs/open-median.log): L1 encode 5.7, L1 kernel update 4.9, L0 witness fold 4.5,
  L0 folded kernel 3.1, L1 fold stage 1.8, Gram 0.9, grinding 1.7 total, rest < 0.7 each; opening 30.5 ms.
- Change 1: run the L0 witness fold (memory-bound, 403 MB at ~90 GB/s) and the L0 kernel fold side by side
  (`ZC_L0_OVERLAP`, default on in zx6). Fixed-input proof byte-identical. Paired A/B/B/A (21 proofs each,
  logs/ovl-*.log): overlapped step 6.9-7.0 ms vs 7.6-7.7 sequential (-0.6 ms); end-to-end 0.1834/0.1857 vs
  0.1846/0.1853 s (within noise). Kept as a small same-protocol gain.
- Remaining items are compute- or bandwidth-bound at their current sizes (kernel update ~ dense transposed layers;
  L1 encode 4.19 M cells); large gains need fewer cells/queries (track 4) or a different opening (track 3b).
- Change 2 (2026-11-30): parallel `kvec += kp` in the kernel update (was a serial loop over 786,758 cells; found by
  OPENING_DESIGN.md S2). L1 kernel update 4.9 -> 3.3-3.5 ms (21-proof medians, logs/kupd-*.log); fixed-input proof
  identical; `test` PASS. Fusing half-dense layers (`ZC_BAS_HALF=1`) measured no gain (3.5 vs 3.3 ms), left off.
  Opening median now 27.5 ms (was 30.5 ms this morning) with changes 1+2. Per-layer timer showed the transform itself is
  ~2.3-2.5 ms of passes over 32 MB; zero fill 0.5 ms.

### 1. AG skip, integrated (2026-11-30) — INTEGRATED, measured; security argued, not proved
- Build: `~/zx6-ag` (sources saved in src/zx6-ag/, hashes logs/ag/sources-sha256.txt). Compile-time `AG = true`.
- Mechanism: flock-core hooks (ZOOK_PINS, ZOOK_AB_HOOK, ZOOK_FOLD8_OUT, ZOOK_FOLD_WEIGHTS; RS behaviour unchanged when unset,
  fixed-input proof identical with AG off). New pins r_i = X^(2^i)/(1+X^(2^i)); round-one AB arm replaced by the GFNI AG
  suffix kernel (group weights eq(r[7..26)) / D7); 158 masked message cells; verifier draws a curve point with the fixed
  sampler (ag_code.rs, step 0 by agent, AG_STEP0.md); round two folds with phi(P); C prefix embedding (vc from the 64-bank
  capture with psi_0..63); witness generator no longer computes the AB projection; both round-one arms share the full pool.
- Correctness (full size): `test` PASS (honest proof verifies under factored and dense engines; all six prover self-checks
  true; all tamperings and other statements rejected); `false` PASS (4 false witnesses rejected); `sparse-test` PASS.
  Proof 477,008 B (front cells 257). Not done: the Step-1 small scalar reference of the whole new round one.
- Speed (measured, paired A/B/B/A, 5 warm-ups + 21 proofs, logs/ag/pair2-*): RS zx6 0.1823/0.1818 s, AG 0.1710/0.1715 s:
  -10.8 ms (-5.9%). Witness 64.5 -> 33.0 ms; zero-check 45.5 -> 66.9 ms (round one 34.4 ms: kernel + C arm on 16 threads).
  First integration (9/7 SMT split) gave only -1.3 ms (pair1-*): the kernel had 9 workers (40 ms).
- Security status: modeled/argued only. Round error < 2^-116 + 19/2^128 per the certificate (verify.py NOT re-run; needs
  SageMath); C prefix embedding and the 158-coin mask follow the existing template but are unproved (AG_DESIGN.md O1, O-ZK);
  the 100.78-bit ledger was not re-derived for K0 + 3 (O5); new pins break nothing tested but the Lean capstone does not
  cover this front end. Not a security claim.
- O5 (modeled, src/ag_ledger.py): with 9 carried level-0 rows and the AG round error 2^-116 in the front term, the sizing
  model keeps queries 320/112/114/111 (W2 102) at 100.784 bits; max proof 497,696 B. Model arithmetic, not a proof.
- Round one now: AG kernel 34.4 ms with the C arm (7.9 ms) on the same 16 threads; the sum matches kernel-only ~26 ms + C,
  so both arms are core-bound and no further overlap is available. Kernel is ~13 cycles per word pair (GFNI-bound design).
- S correctness at full size is implied by the honest proof verifying (the round-two claim binds <S~, psi_suffix>); the
  small-instance scalar reference (Step 1) is not built.
- Next: dead-word skip (est. ~1.5 ms, 6% of words); otherwise AG is done for speed.

### 7. Structural lead: subfield-twiddle NTT domain (2026-11-30) — REJECTED as screened; tower-packing variant PARKED with cost
- Screen (agent, NTT_DOMAIN.md, measured, 16 threads, two sessions): Cantor-basis domain inside GF(2^32) is valid and its
  planar GFNI butterflies are 1.2-3.7x cheaper in L1, but pass 2 is data-movement bound (~19.6 ms vs 10.1 ms memory floor);
  with the GHASH->tower conversion (10.0-10.9 ms) the net is -0.7/-1.9 ms. Rejected.
- Variant without conversion (witness packed directly in the tower basis): -8.6 to -9.2 ms in the screen (pass 1 from memory;
  the real pass 1 is fused into generation, so this is an upper bound). Integration cost (count): planar kernels in both
  fused commitment passes + leaf hashing; 85 code sites that assume the packing basis x^v (link constants, trace dual,
  Frobenius orbits, qopen_code::beta also used by the front end); opening arithmetic on level-0 cells needs a per-cell
  conversion (est. +2.6 ms) or tower arithmetic; verifier domain basis. Expected net ~3-6 ms (estimate).
- Disposition: parked behind items with better effort/gain; would be the next large engineering item. Not dead.

### Round 3 work order (NEXT_PROMPT.txt, 2026-11-30) — started
- Active agents: AG_KERNEL.md (track 1), HASH_GEOMETRY.md (tracks 2+3), REGEN_AB.md (track 4), SPARSE_SKETCH.md (track 5),
  AG_VALIDATION.md (certificate run + whole-AG scalar oracle). Shared server rules: SERVER_RULES.txt.
- LD (4b) finished: rejected as measured (see table). zx6-ag remains the best build.
- Host diagnostic: blocked on management-plane access (needs working AWS CLI/console credentials to start the instance again).

### H. Host stop/start (2026-11-30) — DONE, no change
- Instance i-055520254513ff63f stopped/started by the user (13:37 UTC); address 3.121.211.105 -> 35.159.231.99, host key unchanged.
- Same binaries (sha256 recorded in logs/hostdiag/*/diag.txt), script src/hostdiag.sh, run under the lock before and after:
  Zook zx4 0.1848/0.1854 s -> 0.1840/0.1855 s; Flock official harness 0.142893 -> 0.143444 s (20/20 verified each);
  memory read 96.5 -> 97.8 GB/s, NT write 157.4 -> 157.9 GB/s; container: no CPU quota, nr_throttled 0; perf effective
  clock under Zook load 2.485 GHz (before; the after-sample missed the run). Same AZ id (euc1-az1), microcode 0x2b000670.
- Conclusion: the post-Nov-29 slow state persists across a host change; cause unknown; it affects both provers equally.

### 5. Sparse sketch (Bolt-style, GF(256) coefficients) — REJECTED (count)
- SPARSE_SKETCH.md: systematic code with gamma ~0.098 needs t0 ~1,131-1,931 level-0 queries vs ~409 that fit the cap at 32
  lanes; best variant under two unproved assumptions still 514,200 B max; systematic positions leak witness rows unless masked
  (mask costs 30-37% of today's level-0 transform); encoder random-access traffic >= 33.6 ms (> today's 31.8 ms commitment).

### 1. AG validation (2026-11-30) — certificate PASSED, whole-round scalar oracle PASSED
- AG_VALIDATION.md: `sage -python verify.py` (SageMath 10.8 docker image pinned by the certificate CI, commit 84f045a0) printed
  "PASS: equation-level certificate, 116-bit bound" (n >= 2^128 - 2^92, distance error <= 2248/n ~ 2^-116.87); the 119-bit
  bound is not certified. Certified files hash-match the constants built into zx6-ag.
- Step-1 oracle (ag_step1.rs, real layout toy, 16 trials): S equals its definition, prefix zero, grouped packing and the
  production kernel equal S, identity <S, psi_suffix(P)> holds at sampled points; both false witnesses rejected 16/16;
  production kernel matches a direct eq sum on full-size slices.
- Remaining AG obligations are proofs, not tests: C prefix embedding, 158-coin masking (ZK), new pins in the packed analysis,
  ledger composition (modeled only).

### 4'. Regenerate A/B under the AG schedule (2026-11-30) — REJECTED (measured screen)
- REGEN_AB.md: blockwise regeneration of a+b costs ~8.1 ms per pass vs 8.03 ms to read them; AG round one is core-bound and
  pays it fully (25.8 -> 34.2 ms keep-neither; 31.5 ms regenerate a only). Best-case nets: keep neither -3.4 ms worse,
  keep b / regenerate a -4.3 ms worse; R2/R345-only regeneration ~0.1 ms. Reopen only with a regenerator well under 4 ms/pass.

### 2+3. 28-byte Merkle nodes + halved uniquely decoded L1; geometry retune (2026-11-30) — INTEGRATED (zx6-hg), measured
- HASH_GEOM.md: keyed BLAKE3 nodes truncated to 28 B with KDF-derived key, leaf/parent flags kept distinct, children
  zero-padded to 32 B, roots absorbed as root||0000 (Fiat-Shamir lengths unchanged); profile digest binds the definition.
  Level-1 domain 2^17 with 156 queries (UD). Security: our argument (collision 2^112; hash term <= 2^-20 of the IOP term
  for < 2^100 queries), not proved; sizing-model ledger 100.789 bits, modeled max 489,884 B.
- Tests: test/false/sparse PASS + 7 new shortened-node tampers + 40/40 bit flips rejected.
- Timing (4 sessions, 8x21 proofs per arm, all verified): zx6-hg 167.28 ms vs zx6-ag 170.15 ms (-2.88 ms; every session
  -2.45 to -3.10) vs zx6-ld 170.01 ms; opening 23.95 vs 26.95 ms; proofs 468,212-473,384 B; verifier 4.55 ms.
- Geometry: 16-lane rate-3/4 profiles rejected by count (+5 to +9 ms est.; 437 L0 queries, 2.1 M leaves, new 16-lane
  kernels needed); 35/64 L0 fraction est. -0.3 to -0.6 ms and mutually exclusive with halved L1 - not built.
- zx6-hg is the new best build (supersedes zx6-ag and zx6-ld for L1).

### 1'. AG kernel specialization (2026-11-30) — INTEGRATED (implementation-only), measured
- AG_KERNEL.md: streaming extension per byte position (removes ~110 stack spills/loop), no bounds checks, fused output
  interleave, reduction once per chunk. Kernel 27.0 -> 19.3 ms (16 thr); prover -6.7 ms vs zx6-ag; fixed proof identical.
  Synthesized shared-XOR circuit (1,805 XORs vs 4,864): correct but slower (32.8-40.1 ms), rejected. Pad-to-160 alone: no
  consistent effect. Dead-word skip still open (est. ~6% of kernel).

### 8'. Combined best build zx6-comb = zx6-hg + adopted AG kernel (2026-11-30) — measured
- Fixed proof identical to zx6-hg's (sha256 e916b0ca...); test/false/sparse PASS.
- Same session (logs/final2): Flock 0.143756/0.143525 s (20/20 verified each, max proof 439,503 B); zx4 0.1852/0.1846 s;
  zx6-comb 0.1602/0.1597 s (-24.9 ms, -13.5%; proofs <= 473,576 B; verifier 4.5-4.6 ms). Zook/Flock = 1.11.
  Session target Flock/1.5 = 0.0957 s: NOT met (needs about -40%); historical 0.0777 s: not met.

### 7'. Tower-basis witness packing (2026-11-30) — REJECTED at gate G1 (measured in the real pipeline)
- TOWER_PACKING.md: planar Cantor-domain kernels on raw witness bits inside zx6-comb's fused pass 1 + hashed pass 2:
  witness+commitment 65.4/65.3 -> 63.7/63.7 ms (-1.65 ms) without transpose, -0.3 ms with it; pass 2 is 1.1-1.4 ms slower
  in the hashed pipeline; end to end unchanged (~159-160 ms). Opening-side conversion (est. +2.6 ms) would remove the rest.
  Supersedes NTT_DOMAIN.md's 8.6-9.2 ms upper bound. Not reopened unless pass 2 in the hashed pipeline is understood.

### S5'. RAA / accumulate-type codes for the level-0 commitment, re-assessed (2026-12-01) — REJECTED (counted; nothing built or run)
- Why reopened: user question. S5 in STRUCTURAL.md had read only the Blaze abstract. Read today: the published Blaze text
  (EUROCRYPT 2025, open copy at pure.uva.nl; its benchmark tables are deferred to the full version, not read) and the
  ABSTRACT pages only of ePrint 2026/524, 2026/1903, 2026/2712, 2026/864, 2026/1782 (ePrint PDF downloads return 403 here).
- Blaze, from its text: rates 1/r only ("rates > 1/2 are unachievable"; r = 2 has constant failure probability; largest
  rate analysed 1/4). k = 2^22, rate 1/4: distance 0.19 except with probability 2^-13 (plain sampling), 2^-27 (near-linear
  test), 2^-42 (near-quadratic test, days); one-time setup; efficient certification left open; "no satisfactory distance
  guarantees" below block length 2^21. Proximity lemma used: below one third of the distance. Punctured rate 1/2 with
  distance 0.1 only under a conjecture, with unchanged encoding time. Prover claimed faster than BaseFold/ZeromorphFRI
  from 2^25 field elements up (our witness: 2^24.6 elements, already interleaved over 32 lanes).
- Count for our level 0 (384 MiB witness, 32 lanes, 528 B leaves, 19-bit grinding) [C]: binary RAA at rate 1/4 needs 563
  queries at half the distance, 859 at a third (Zook: 320). Level-0 bytes 494 / 738 kB against about 275 kB today; the
  cap for the whole proof is 500 kB. Codeword 1,536 MiB against 576 MiB: hashing alone about 55.7 ms [E, linear from the
  20.9 ms hashing-only stub, COMMIT_EFF.md 1.2] against 31.2 ms [M] for all of pass 2, transform included.
- General limit [C]: an encoder that only XORs whole symbols is a packed binary code and has the binary code's distance.
  Binary codes at rate 2/3 have distance <= 0.115 (Elias-Bassalygo, asymptotic); best known 0.0615 (GV). That is >= 1,167
  queries (2,220 at GV) at half the distance, no grinding. "XOR-only at rate 2/3" is not a possible design under
  unique-decoding accounting; S5's wording and the 2026-12-01 chat table ("XOR-only encoding") are corrected by this.
- 2026 large-field variants (abstract claims, unverified): RAA rate 1/4 with distance 1/2 (2026/524; 31-bit prime field,
  2^20, failure 2^-20) -> 196 to 308 queries, proof fits, codeword still 1,536 MiB. Chosen-block BAA rate 1/2 with
  certified distance 0.30 for q >= 2^127, failure < 2^-137 at k = 2^20 (2026/1903) -> 346 to 533 queries, level 0 300 to
  454 kB, whole proof about 497 to 651 kB [C, other levels assumed unchanged], codeword 768 MiB (hashing about 27.9 ms
  [E]); needs field multiplications (RS constituents, random scalings) and two global permutations. In characteristic 2
  any distance above the binary code's needs multiplications [our inference from the packing argument].
- Ceiling for any code swap at fixed rate: the transform's marginal cost inside pass 2 is 31.2 - 20.9 = 10.3 ms
  [M-derived]; its share of pass 1 is not isolated; earlier budget for the whole transform 20 to 25 ms [E].
- Reopen only for a code with rate >= 1/2, distance >= about 0.3, a proximity bound at half the distance or better, a
  concrete setup failure below 2^-100, and mixing that stays inside the cache. Count encoding + hashing + opening +
  proof bytes before building anything.

### S5''. Canopy (vector commit-and-reduce, ePrint 2026/2790) paired with the Bolt code (ePrint 2026/310) — OPEN LEAD, not counted from the papers (2026-12-02)
- Read: ABSTRACT pages only of 2026/2790, 2026/310 and 2026/2806 (ePrint PDF downloads are refused here; no local copies).
  A secondary catalog (alinush.github.io/mle-pcs, marked by its author as AI-drafted and unverified) gave Bolt's shape.
- Canopy (abstract): replaces Merkle openings by proximity claims on committed codewords. Bolt-based SNARKs: proof -50%,
  verifier hashes 3x fewer, prover +5 to 15%. Reed-Solomon-based: proof -20%, hashes 1.5x fewer, prover +20%.
- Bolt (abstract; CRYPTO 2026; Gurkan, Novakovic, Rothblum): code-switching commitment on a systematic "sketched"
  (LDPC / expander) code with rate near 1. Commitment about (3+eps)N additions plus a Merkle hash over (1+eps)N elements.
  At N = 2^30 over GF(2^32): commitment 3 to 4x faster than Reed-Solomon schemes; proof about 2 MB in the slower variant.
  2026/2806 (same authors, in submission): proximity gaps for expander codes "up to nearly half of the distance
  guaranteed by their expansion".
- Our proof today [C, from parameters; sum 476 kB against 472 kB measured]: leaves 279 kB, Merkle paths 197 kB (41%).
- With Reed-Solomon kept: no time gain. Proof headroom is not worth time here (B1 sweep: level-0 rate 3/4 fits at 16
  lanes and was estimated +5 to +9 ms) and Canopy costs prover time.
- With a Bolt-type code at level 0 [E, assumptions stated]: witness + commitment 63.5 ms [M] -> about 30 to 39 ms
  (trace 10 [M] + hashing 480 to 576 MiB once, 17.4 to 20.9 ms + sketch 3 to 8 ms); the instance handed to the next
  level grows 4 to 8x (+3 to +9 ms); net about -15 to -30 ms.
- What the 500 kB cap then requires [C]: an additions-only code is a packed binary code, so its distance is at most
  about the GV value: 0.031 at rate 0.8, 0.0615 at rate 2/3. With a half-distance proximity bound and 19-bit grinding
  that is 3,580 / 1,798 level-0 queries; they fit only with 4 / 8 lanes (80 / 144 B leaves, 286 / 259 kB) and only if
  authentication is nearly free (Merkle paths for them would be 1,113 / 572 kB). Rate 0.9 needs 8,619 queries: dead.
- Gates before any build: (1) Bolt's concrete PROVABLE rate, distance and query count near 2^25 elements, and its setup
  failure probability; (2) Canopy's bytes and prover cost per opening for 80 to 144 B leaves; (3) zero knowledge with a
  systematic code (an opened position is witness data in the clear); (4) concrete soundness for the proximity gap and
  for Canopy's round-by-round knowledge soundness. Needs the three PDFs.
- Context: Rothblum's publication page lists Flock (ePrint 2026/1329), Bolt and 2026/2806. Flock's ranked profile uses
  Reed-Solomon.
- **Correction (2026-12-02, coordinator).** Entry S5'' was written without consulting entry 5 / SPARSE_SKETCH.md
  (2026-11-30), which had already costed a Bolt-style sketch for our parameters with Bolt's public repository
  (github.com/bcc-research/bolt-rs, commit 3832e47b) in hand. S5'' is therefore wrong in three places:
  (1) "abstract-level only" is false for Bolt: its construction (c = 8, compression 8, GF(2^8) coefficients, RS rate
  1/2 on the syndrome, gamma = 0.095, 2,395 queries at lambda = 100 under the 1 - gamma/3 rule) is recorded there;
  (2) the "+3 to 8 ms sketch" term is wrong: SPARSE_SKETCH.md counts c x message = 3.22 GB of randomly placed row
  reads, at least 33.6 ms [E at the measured 96 GB/s], more than the whole level-0 commitment; the "(3+eps)N additions"
  of the abstract is the theory instantiation, not the concrete one;
  (3) the "-15 to -30 ms" net is withdrawn. With the encoder term corrected the level-0 commitment is not cheaper,
  before queries, zero knowledge or Canopy's own cost.
  What Canopy changes in the 2026-11-30 rejection is only its byte part (1,931 level-0 queries against about 409
  that fit at 32 lanes with Merkle paths). It does not change the encoder traffic or the masking cost of a
  systematic code. Status of S5'': CLOSED as a time lead for this construction; kept only as a pointer for a
  different cost regime (larger proof cap).
