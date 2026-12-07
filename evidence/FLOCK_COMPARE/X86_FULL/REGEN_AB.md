# Track 4: regenerate packed A/B under the AG pass schedule (2026-11-30)

Status: **REJECTED by a measured adapter screen.** Nothing was integrated, so there is no A/B/B/A run. The fixed
proof path of `~/zx6-ag` is untouched: the screen is a separate mode in my copy, `~/zx6-regen`.

Labels: [M] measured today on the benchmark host (c7i.4xlarge, new address after the authorized restart, 16 rayon
threads, under `~/bench-run`). [C] counted. [E] estimated. [B] upper bound derived from measured numbers.

## Bottom line

| Option | Writes removed | Reads removed (AG + R2 + R345) | Best-case net (upper bound) |
|---|---|---|---|
| Retain both packed arms (today) | 0 | 0 | 0 |
| Retain b, regenerate a blockwise | 384 MiB, about 2.6 ms [E] | 3 x 384 MiB | **-4.3 ms** [B] (a loss) |
| Retain neither, regenerate a and b at each use | 768 MiB, about 5.2 ms [E] | 3 x 768 MiB | **-3.4 ms** [B] (a loss); -0.8 ms even if all 7.8 ms of z/a/b copy-out were credited |

Regenerating a and b in cache costs about as much as streaming them from DRAM: 8.1 ms against 8.0 ms [M]. The AG
pass is core-bound, so there it pays the full regeneration cost: +8.4 ms [M, exact adapter]. The write saving
cannot cover that.

## 1. How a and b are derived (code reading, q4_triple.rs)

- Carry rows. Every 32-bit BLAKE3 addition `sum = x + y` stores 31 carry slots with
  `a = l = x ^ cin`, `b = r = y ^ cin` and `z = l & r` (`plain_triple`, and `fast8::addp/pair`). C is the identity.
  `x` and `y` are state or message words, so `a = A z` and `b = B z` are GF(2)-linear in the witness. Recomputing
  them, though, means rebuilding the state words of all earlier G functions. In practice that means **replaying the
  compression from its inputs**. z alone is not enough without that replay.
- Identity rows: `a = z` (the input words). Constant rows: `b = 1`. Rows 241..255 are zero. Rows of the dummy
  quarter are public constants (`fill_uniform_dummy_b`).
- The inputs (cv, m, t, block_len, flags) sit in z's identity rows. They also come from the closed-form `BlockSource`
  that the timed prover already uses (`ZC_CLOSED_INPUT=1`). The screen measures both the closed source and a
  materialized slice: 8.16 ms against 8.11 ms [M], so the input fetch costs nothing.
- Unit of regeneration: one triple, which is four compressions, yields block i of sub-instances 0, 1 and 2, 3 x 2 KiB
  per arm. `fast8` generates 8 triples per call: AVX2 8-lane adds and AVX-512 scatter stores into a 144 KiB staging
  area that stays in L2.

## 2. Transcript order

- AG weights `eq(r[7..26))` are sampled after the level-0 commitment of z. Regeneration therefore has to run
  **inside** each pass, after its challenges are known. That is allowed: the regenerated words are bit-identical to
  the stored ones, so the transcript is unchanged and the change is implementation-only.
- The screen does **not** move the weighted sum into witness generation, which the work order excludes.
- z is still committed and still written. The C arm, the z-fold and the level-0 opening all read it.

## 3. Byte counts [C]

- Each arm is 2^25 cells x 16 B = 512 MiB. The live part, 3 sub-instances, is 384 MiB (402.7 MB).
- Uses that read both arms: the AG kernel in round one (768 MiB), round two (768 MiB) and the rounds 3 to 5 pass
  (768 MiB plus one chunk of the dummy quarter).
- Retain neither:
  - Removes the a,b NT copy-out: 805 MB, 5.1 ms at the 157 GB/s floor. The measured copy-out of z, a and b together
    is 7.8 ms (STRUCTURAL.md 1a), so the a,b share is about 5.2 ms [E].
  - Removes 3 x 805 MB of reads.
- Retain one arm: half of each of those.
- Feasibility of the round-two/R345 adapter (code reading, multilinear.rs:2122ff):
  - A leaf is a contiguous chunk of 8192 words, which is 32 blocks of one sub-instance.
  - One 32-triple tile (576 KiB of staging per arm pair) would feed leaves x, x+2048 and x+4096 together.
  - That is possible, but it means changing assembly-backed flock-core kernels. It was not built, because the bound
    below already rules it out.

## 4. Screen: `qe2e_p4 regen-screen` in `~/zx6-regen` (src/regen_ab/regen_screen.rs)

- What the screen does:
  - Generates the real ranked witness once, with the incumbent generator.
  - Runs `q4::regen8`, a copy of `fast8` with a stream mask (z/a/b), into thread-local staging.
  - Checks every live block against the stored arms: 0 mismatches for the zab, ab and a variants.
  - Computes the AG weighted suffix sum from regenerated tiles and compares it with `ag_kernel::ag_suffix` on the
    stored arms. Both adapters gave identical 158 outputs.
- Timing: two sessions, each the median of 15 and 21 interleaved repetitions after 2 warm-ups. Logs are
  `logs/regen_ab/screen1.log` and `logs/regen_ab/screen2.log`.

| Item [M] | Session 1 (ms) | Session 2 (ms) |
|---|---|---|
| read_ab: XOR-reduce of the stored live a+b (768 MiB) | 8.02 | 8.04 |
| read_a: stored live a only | 4.07 | 4.07 |
| regen_ab: regenerate a+b, closed source, consumer reads the tile | 8.09 | 8.16 |
| regen_ab, slice source | 8.09 | 8.11 |
| regen_a: regenerate a only | 4.62 | 4.60 |
| gen_full: incumbent generator, z/a/b with NT copy-out, no pass-1 fusion (reference) | 15.45 | 15.44 |
| ag_stored: incumbent AG kernel over the stored arms | 25.74 | 25.88 |
| ag_regen_ab: AG with a and b regenerated per tile | 34.19 (+8.45) | 34.30 (+8.42) |
| ag_regen_a: AG with a regenerated, b stored | 31.51 (+5.77) | 31.75 (+5.87) |

Notes:

- Regeneration cost is dominated by packing and scatter stores per stream: a alone costs 4.6 ms, a+b costs 8.1 ms
  [M]. The adds are a small part.
- The masked variant with all three streams (`regen_zab`, 16.9 to 17.2 ms) is slower than the incumbent `fast8`
  (15.4 ms including copy-out). That variant is not used by any option above.

## 5. Full-pass effect

Model. A fused pass runs regeneration on the same 16 threads as the consumer. The most it can save is the stored-arm
read time, and only if that read is fully exposed. So:

**per-pass saving <= read time - regeneration time** [B].

Round two (~16 ms) and R345 (~12-13 ms) already exceed their 8.0 ms read [M], so part of each read is overlapped with
compute. The realistic saving is therefore lower than this bound. Under perfect overlap it is simply
-(regeneration time).

| Term | Retain neither | Retain b only |
|---|---|---|
| Copy-out writes removed [E] | +5.2 | +2.6 |
| AG round one, measured adapter [M] | -8.4 | -5.8 |
| Round two, bound (read minus regen) [B] | 8.03 - 8.13 = -0.1 | 4.07 - 4.61 = -0.5 |
| R345, bound [B] | -0.1 | -0.5 |
| **Net, best case** | **-3.4 ms** | **-4.3 ms** |

- Break-even for retain-neither, even under the optimistic bound: regeneration would need to cost at most about 7.1 ms
  per use in all three passes, i.e. (5.2 + 2 x 8.0) / 3. That is 13% below the measured cost [E], and the R2/R345
  reads would also have to be fully exposed, which the measured pass times contradict.
- Hybrid: keep the arms for AG and regenerate only in R2/R345. This removes no writes, and its bound is about
  -0.1 ms per pass. No gain.

## 6. Disposition and what would reopen it

- Rejected. Nothing integrated, so no A/B/B/A run and no `vector` comparison were needed.
- `~/zx6-ag` is unchanged.
- My copy adds only a screen mode:
  - `regen8` is appended to q4_triple.rs.
  - `kconst`, `group_v` and `g` are exposed `pub(crate)` in ag_kernel.rs.
  - Diff: `src/regen_ab/changes-vs-zx6-ag.diff`. SHA-256 sums: `logs/regen_ab/sources-sha256.txt`.
- Reopen only if the mechanism changes:
  - a regenerator well below about 4 ms per a+b pass, for example one that avoids per-word scatter stores, AND
  - evidence that the R2/R345 reads are exposed rather than overlapped.
  - Even then, AG round one pays the full regeneration cost, because it is core-bound.
