# AG kernel specialization (Track 1, NEXT_IDEAS.txt item 1) — 2026-11-30

**Result (measured):** the streaming + fused + deferred-reduction kernel is now integrated in `~/zx6-agk`.
- **AG kernel alone, 16 threads:** 27.0 → 19.3 ms (−28%).
- **One thread:** 227 → 143–148 ms.
- **End to end, same-session A/B/B/A, 21 proofs:**
  - `~/zx6-ag` 0.1700 / 0.1707 s vs `~/zx6-agk` 0.1636 / 0.1637 s, a saving of **−6.7 ms (−3.9%)**.
  - The zero-check (lockstep + adapter) dropped from 65.9 / 65.8 to 58.5 / 58.5 ms.
- **Correctness:**
  - The fixed-input proof is byte-identical to `~/zx6-ag`'s.
  - `test` and `false` both PASS.
- **Unchanged:**
  - Verifier time: 4.4–4.5 ms in both builds.
  - Proof sizes: 472,992–480,880 B, within the same range in both builds.
- **Change type:** implementation-only. The protocol, transcript and security status are unchanged. The bit-sliced XOR-circuit option (item 5) was built, checked and **rejected by measurement**.

All numbers are measured on the restarted host (new address, after the host diagnostic), unless marked counted, modeled or estimated.
Builds: rustc 1.97.0, `-C target-cpu=native`, profile `challenge`, Xeon Platinum 8488C (8 cores / 16 threads).

## 1. Assembly findings (server binary, `objdump` of `agk_bench`; logs/ag_kernel/objdump-loops.txt) — counted
- **Bounds checks.** In the incumbent's `extend`, each output byte is a 56-instruction loop body with 8 `vgf2p8affineqb`. **9 of those instructions are scalar `cmp`/`jcc` bounds checks** from `k.m[base + j]` (Vec indexing). Scalar branches share port 0 with GFNI. In total this is about 360 extra scalar µops per 64 words per arm.
- **Stack traffic.** The incumbent's outer per-half loop has **~111 zmm stores to the stack and ~41 loads**:
  - the 2 × 20 extension vectors `ua`/`ub` are materialized on the stack;
  - `h0`/`h1` are written as 160 u64, then copied element-wise into `v` (the F128 array) before `add_scaled`.
- **Streaming.** The streaming variants compute only the 4–6 extension bytes needed per byte position. Their inner loops carry 2–3 compares per 34–51 affines, and there are no extension arrays on the stack.
- **GFNI throughput.** Measured with the probe (logs/ag_kernel/probe.log, 1 thread, 16 independent chains):
  - `vpternlogq` zmm: 0.156 ns (2 per cycle at about 3.2 GHz);
  - `vgf2p8affineqb`, `vpermb`, `vpermt2q`, `vpclmulqdq` zmm: 0.303 ns each, i.e. **1 per cycle, single port**;
  - an affine + ternlog pair costs 1.34× an affine alone.
  - The kernel's 340 GFNI ops per 64 words give a floor of about 5.3 cycles/word (≈1.65 ns/word). The adopted kernel runs at 2.86 ns/word, so roughly 58% of its time is GFNI-bound (modeled from counted ops × measured throughput).

## 2. Variants and correctness
**Sources:**
- `src/ag_kernel_v2/ag_kernel.rs`: all variants; server name `ag_kernel_v2.rs`.
- `src/ag_kernel_v2/ag_kernel_adopted.rs`: the adopted kernel; this is `~/zx6-agk/src/ag_kernel.rs`.
- `ag_bs_circuit.rs`: the generated circuit.
- `xor_cse.rs`: the circuit generator.
- `agk_bench.rs` and `agk.sh`: the screen harness and build script.

**Correctness** (`agk_bench check`, logs/ag_kernel/check.log and check2.log): **RESULT check: PASS**.
- Every variant, the incumbent and the adopted file equal the scalar bit-by-bit reference `ag_suffix_ref`. The reference uses `ag_product` from ag_screen.rs and `F128` multiplication. Inputs: random groups (1, 3, 130 and 4,096 groups). The 130-group case includes an all-ones group and an all-zero group, and the 1/3/130 cases cover a partial rayon chunk and the bit-sliced 4-group tail.
- At 393,216 groups (the prover's live3 size), every variant equals the incumbent.
- The timing mode also asserts equality to the incumbent on every timed call.

| Variant | Mechanism |
|---|---|
| incumbent | `~/zx6-ag` ag_kernel.rs, unchanged (sha256 a9a8a9e1…) |
| base | same algorithm recompiled inside the variants file |
| base-nb | base, unchecked matrix loads (no bounds checks) |
| pad160 / stream-pad / stream-nb-pad | v and `add_scaled` over 160 slots (no scalar 2-element tail); emits 158 |
| stream / stream-nb / stream-bc | streaming per byte position r: compute 4–6 extension bytes, then 2–3 products, then transpose and store immediately. Matrices: checked zmm / unchecked zmm / 8-byte broadcast (1.5 KiB instead of 12 KiB) |
| fused-red | streaming; both halves' 20 transposed zmm are interleaved by `unpacklo/hi_epi64` straight into F128x4 (no h→v copy, internally 160 slots) and multiplied by the broadcast weight (split product, 4 clmul + 1 reduction clmul per 4 slots) |
| fused-def, stream-nb-fused-def, stream-bc-fused-def, base-fused-def | as fused, but **deferred reduction**: 4 clmul per 4 slots, with lo/hi accumulated unreduced (80 zmm = 5 KiB per worker). One reduction of the 40 pairs per rayon chunk; chunks combine by XOR |
| bitslice-150 / bitslice (300) / bitslice-519 | **synthesized fixed map**, a mixed XOR/GFNI circuit. Each arm of a 4-group block (512 words) is transposed to 64 bit planes (GFNI byte planes + affine bit transpose + 8×8 qword transpose). The 158×64 map runs as a generated straight-line XOR circuit with shared gates (Paar greedy CSE capped at 150 / 300 / 519 gates). Products are bitwise, and each product plane already is V[s] for 4 groups (no output transposes). Deferred accumulation uses per-lane weights |

**Circuit counts** (counted, logs/ag_kernel/xor_cse.txt; per 512 words per arm). The map has 5,022 ones (density 0.497).

| | 2-input XORs | ternlog (est.) | other |
|---|---|---|---|
| naive | 4,864 | 2,511 | |
| Paar, cap 150 | 2,412 | | |
| Paar, cap 300 | 2,024 | ≈1,195 | |
| Paar, full | 1,805 | ≈1,200 | 583 signals, depth ≤ 7 |
| incumbent GFNI | 1,120 | | 1,280 affines |

## 3. Timings
Same process, variants interleaved round-robin, 393,216 groups = 50,331,648 words per arm, random data, 2 warm-ups.
Logs: time16.log, time1.log, cache1.log, time16-adopted.log, time1-adopted.log.

| Variant | 16 thr median (ms) | 1 thr in cache (ns/word) | 1 thr full size (ms) |
|---|---|---|---|
| incumbent | **26.92** (26.86–26.98); 27.03 in the second session | 3.978 | 227.2; 227.8 |
| base (same algorithm, recompiled) | 29.72 | 4.766 | |
| pad160 | 28.84 | 4.675 | |
| base-nb | 24.83 | 3.688 | 204.8 |
| stream | 20.93 | 3.258 | 182.6 |
| stream-bc | 21.27 | 3.214 | |
| stream-nb | 21.23 | 3.229 | |
| stream-pad | 20.41 | 3.207 | |
| stream-nb-pad | 21.48 | 3.179 | |
| fused-red | 20.22 | 3.116 | |
| stream-nb-fused-red | 20.48 | 3.083 | |
| fused-def | 19.32 | 2.898 | 165.8 |
| base-fused-def | 24.89 | 3.694 | |
| stream-bc-fused-def | 18.98 (18.61–19.43) | 2.862 | 153.6 (153.2–169.9) |
| **stream-nb-fused-def** | **19.25**; 19.26 in the second session | **2.863** | **142.8** (142.6–143.0) |
| **adopted file** (= stream-nb-fused-def, minimal diff) | **19.34** (19.25–19.59) | | 147.5 (142.9–158.2) |
| bitslice-150 | 32.78 | 4.499 | 289.3 |
| bitslice (300 gates) | 34.57 | 5.100 | |
| bitslice-519 | 40.11 | 5.257 | |

Each change, measured within the variants file at 16 threads:

| Change | Comparison | Effect |
|---|---|---|
| bounds checks removed | base → base-nb | −4.9 ms (incumbent → base-nb: −2.1) |
| streaming | base → stream | −8.8 ms; with streaming, bounds checks no longer matter (stream-nb ≈ stream) |
| fusion | stream → fused-red | −0.7 ms |
| deferred reduction | fused-red → fused-def | −0.9 ms (−1.2 for the -nb pair) |
| padding | 160 vs 158 slots | ±0.5 ms, inconsistent sign. Not separately useful; the fused path is padded to 160 internally anyway |

Deferred reduction is, as NEXT_IDEAS predicted, a bounded secondary gain. Streaming (removing the extension arrays and their stack traffic) is the main one.

**Bit-sliced circuit: REJECTED (measured).** It is 6–13 ms slower at 16 threads and 13–32% slower in cache. Reasons:
- At 1 GFNI op per cycle, the CSE circuit's ~1,200 ternlogs per 512 words per arm (≈1.17 cycles/word on 2 ports) only roughly match the 2.5 affine cycles/word it replaces.
- The bit-plane transposes (≈1.1 permute-port ops per word per arm) and the circuit's spill traffic (static count with nightly LLVM: ≈1,000 spill stores + 2,000 reloads per 512-word block) cost more than the saved output transposes.
- A circuit that beats the GFNI byte-plane map would need far fewer live signals, for example a register-allocated schedule for the circuit or a depth/liveness-aware synthesis (Boyar–Peralta style). That is not attempted further: the counted ceiling (≈1.2 cycles/word/arm for the XORs alone) leaves little margin over the streamed GFNI map.

## 4. Integration (`~/zx6-agk`)
- The only source change: `src/ag_kernel.rs` replaced by `ag_kernel_adopted.rs` (sha256 1e436705…).
- Diff: `src/ag_kernel_v2/ag_kernel_adopted.diff`, 157 lines.
- The other `src` files differ from `~/zx6-ag` only by the `/work/zx6-ag` → `/work/zx6-agk` path rewrite (checked).
- `ag_suffix` keeps its signature and its output.
- **Fixed-input proof:** `run.sh vector` on both builds gives 476,176 B each, `cmp` identical, sha256 844729e9…5e2e (vector-ag.log, vector-agk.log).
- `run.sh test`: **PASS** (all other statements rejected). `run.sh false`: **PASS** (all false witnesses rejected). Logs: test.log, false.log.

**A/B/B/A**, `Q_WARM=5 run.sh time 21` (logs abba-A1/B1/B2/A2). Every run ends `all proofs verified, all self-checks true: true`.

| Run | TOTAL median | front end | zero-check | witness | L0 commit | opening | verifier | proof bytes |
|---|---|---|---|---|---|---|---|---|
| A1 zx6-ag | 0.1700 s | 76.7 ms | 65.9 ms | 32.6 | 32.0 | 27.5 | 4.4 ms | 474,544–478,816 |
| B1 zx6-agk | **0.1636 s** | 69.4 | 58.5 | 32.6 | 32.1 | 27.9 | 4.5 | 474,272–480,880 |
| B2 zx6-agk | **0.1637 s** | 69.2 | 58.5 | 33.2 | 31.9 | 27.8 | 4.5 | 474,016–479,744 |
| A2 zx6-ag | 0.1707 s | 76.7 | 65.8 | 32.9 | 32.2 | 27.2 | 4.5 | 472,992–478,736 |

- Saving: **−6.7 ms total** (mean of pairs), front end −7.4 ms.
- That is close to the standalone −7.7 ms. The kernel still shares 16 threads with the C fold in round one.
- Security level, proof format and the size cap are unchanged (implementation-only).
- The incumbent's 0.1700/0.1707 s matches the pre-restart 0.1701/0.1696 s (logs/final), so the host restart did not shift this baseline.

## 5. Verdict
- **ADOPT** stream-nb-fused-def as the AG kernel. The candidate build is `~/zx6-agk`, and it is a drop-in for `~/zx6-ag` (implementation-only).
- **Rejected:** separate padding (no consistent gain) and the bit-sliced synthesized circuit (measured slower).
- **Remaining in this kernel** (estimates, not measured): about 58% of its time is the GFNI floor (modeled).
  - Dead-word skipping (IDEA_LOG 1, est. ~6%) is unaffected and still open.
  - Embedded-broadcast matrices (stream-bc) are within noise.
- Updating CURRENT_STATE.md, IDEA_LOG.md and CHECKPOINT.md is left to the coordinator, who owns those files.
