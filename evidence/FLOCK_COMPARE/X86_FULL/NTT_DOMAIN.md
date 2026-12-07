# Subfield-twiddle (Cantor-basis) encoding domain: construction, kernels, stage screen (X86_FULL, 2026-11-30)

Status: **built and measured on the benchmark server (c7i.4xlarge, Sapphire Rapids 8488C, 8 cores / 16 threads).
Verdict: reject for integration.** The construction is correct: exact equality with a scalar reference on every
committed row. Per butterfly it is much cheaper when the data is in L1. At the real commitment shape it saves
nothing once the GHASH-to-tower conversion is paid (−0.7 and −1.9 ms, measured). Without the conversion it saves
8.6 to 9.2 ms (measured), which still misses the 10 ms bar that STRUCTURAL.md set for this idea. That variant would
also need a change to the witness packing basis.

Labels: **[M]** measured (log named), **[C]** computed or checked by program, **[E]** estimate (assumption stated).
Server work used only `~/zx6-ntt` (a copy of `~/zx6`), with every build and run under `~/bench-run`. No AWS changes and
no git operations.

## 1. Construction and theory check (local, Python) [C]

Script: `src/ntt_domain/cantor.py`, output `logs/ntt-domain/cantor-theory.log`. All checks are done in Flock's F128
representation: polynomial basis mod x^128+x^7+x^2+x+1, with bit i = coefficient of x^i.

- **Cantor basis.** β_0 = 1 and β_i² + β_i = β_{i−1}. It exists for i < 128: each step solves a GF(2)-linear system,
  taking the root with bit 0 clear. Checked: β_i ∈ GF(2^(2^k)) exactly when i < 2^k (by β^(2^d) = β), and rank 128.
  The 21 domain generators β_0..β_20 all lie in GF(2^32). The domain span{β_0..β_20} is a 21-dimensional F2-subspace
  of GF(2^32).
- **Twiddles.** Flock's `generate_evals_from_subspace` gives W_i(β_i) = 1 with no normalisation needed, and
  Ŵ_i(β_{i+k}) = β_k. Hence Flock's `twiddle(l, b) = Σ_j bit_j(b)·β_{j+1}`, independent of the transform
  dimension. Layer l's twiddles span {β_1..β_l}:

  | Layers (Flock indexing, layer 0 = top) | Twiddle field | Count in the level-0 upper half (layers 1..20) |
  |---|---|---|
  | 1..7 | GF(2^8) (layer 1 in GF(2^2), layers 2-3 in GF(2^4)) | 7 |
  | 8..15 | GF(2^16) | 8 |
  | 16..20 | GF(2^32) | 5 |

  STRUCTURAL.md's table lists the same three classes with the layer index reversed (5/8/7). The correct count, in
  the code's indexing, is 7/8/5. Five layers need GF(2^32).
- **Cheap multiplication.** GF(2^32) is not a sub-block in the GHASH coordinates: each β_j is a dense 123..128-bit
  polynomial, and the conversion map has 256/256 nonzero 8×8 blocks. Use instead the tower coordinates
  E[8k+i] = β_i·β_8^k0·β_16^k1·β_32^k2·β_64^k3 (k = k0 + 2k1 + 4k2 + 8k3). This is a GF(2) basis (rank 128). In it,
  multiplication by t is block diagonal: 1-, 2- or 4-byte blocks for t in GF(2^8), GF(2^16) or GF(2^32) respectively,
  with the same block in every group. This was checked for the basis elements and for 20 random elements of each
  subfield. A GF(2^64) element (β_40) gives 108/256 nonzero blocks.
- **The protocol does not fix the subspace.** The prover uses `AdditiveNttF128::standard(21)` (basis x^i) only because
  the code chooses it. Any 21-dimensional F2-subspace gives an RS code of the same length, dimension and distance.
  `AdditiveNttF128::new(&BETA[..21])` already works with the production kernels: they reproduce the scalar reference
  exactly (§3). The code sites that would have to switch together are listed in §5.

## 2. Kernels and single-core microbenchmark [M]

Program: `src/ntt_domain/ntt_domain.rs` (built as example `ntt_domain`). Constants: `cantor_consts.rs`.

**Kernel design.**
- A row of 32 lanes becomes 16 byte planes of 32 bytes. Zmm j holds planes (2j, 2j+1).
- gf2p8affineqb takes one 8×8 matrix per qword, so each half of a zmm gets its own matrix.
- Butterfly u += t·v, v += u, in vector instructions per butterfly:
  - GF(2^8): 1 affine + 2 XOR per zmm, **0.75** per butterfly.
  - GF(2^16): 2 affine + 1 `vshufi64x2` + 1 ternlog + 1 XOR, **1.25**.
  - GF(2^32), on a quad of two zmm: 8 affine + 2 shuffles + 6 logic, **2.0**.
- The matrices of twiddle(l, b) are linear in b. They come from two 1024-entry tables (8 zmm per twiddle).
- Conversion GHASH → tower: vpermt2b and vpermt2q transpose, then 128 affine per row (4 per cell).

**Oracles** (`logs/ntt-domain/check.log`, `check2.log`), all pass:
- the closed-form twiddles equal `Ntt::new(cantor).twiddle`;
- the vector conversion equals the scalar conversion, and the inverse round-trips;
- the planar row butterflies equal F128 arithmetic for each class;
- the planar fused four-layer step equals production `zook_fused4_range` at every start layer 1..17.

**Command.**
`~/bench-run docker exec bench bash -lc "taskset -c 2 env RAYON_NUM_THREADS=1 .../ntt_domain micro"`

**Results.** ns per butterfly, single thread, best of 7 batches. Source: `logs/ntt-domain/micro2.log`; `micro1.log`
agrees within ±0.06 ns per butterfly. Production uses dense random twiddles; "prod std" uses the real
standard-domain twiddles of layers 17..20.

| Kernel, working set | Production (vpclmulqdq) | Planar GF(2^8) | Planar GF(2^16) | Planar GF(2^32) | GF(2^32) incl. matrix build | XOR-only floor |
|---|---|---|---|---|---|---|
| Fused 4 layers, 8 KiB (L1-hot) | 0.469 (std 0.470) | **0.126 (3.72×)** | **0.231 (2.03×)** | 0.399 (1.18×) | 0.487 (0.96×) | 0.058 |
| Fused 4 layers, 32 KiB | 0.465 | 0.125 (3.72×) | 0.236 (1.98×) | 0.372 (1.25×) | 0.440 | 0.057 |
| Fused 4 layers, 128 KiB (L2) | 0.467 | 0.331 (1.41×) | 0.371 (1.26×) | 0.415 (1.13×) | 0.433 | **0.324** |
| Fused 4 layers, 2 MiB | 0.727 | 0.344 (2.11×) | 0.387 (1.88×) | 0.454 (1.60×) | 0.457 | 0.345 |
| Row butterfly, 8 KiB | 0.508 | 0.189 (2.69×) | 0.248 (2.05×) | 0.361 (1.41×) | | |
| Row butterfly, 64 / 512 KiB | 0.536 / 0.704 | 0.551 / 0.694 | 0.556 / 0.691 | 0.553 / 0.688 | | |
| add_scaled (`zook_add_scaled`), 16 KiB | 0.527 | 0.138 (3.81×) | 0.218 (2.42×) | 0.350 (1.50×) | | |
| add_scaled, 128 KiB | 0.530 | 0.397 (1.33×) | 0.402 (1.32×) | 0.412 (1.29×) | | |
| Conversion GHASH → tower planar, 128 KiB | | | | | | 1.68 ns per cell |

**Reading.**
- In L1 the planar kernels are much cheaper on the GF(2^8) and GF(2^16) layers.
  - Weighted over the 20 layers (7/8/5) with the matrix build: 0.258 against 0.469 ns, **1.8×** [C from M]. This
    passes the step-2 gate of ≥1.5× per butterfly, so step 3 was run.
  - The GF(2^32) layers gain only 1.0 to 1.2×. The quad multiply costs 2 instructions per butterfly on ports 0/5,
    close to what the clmul kernel already achieves.
- At 128 KiB, the working set of pass 2's depth-first steps, the planar kernels run at the XOR-only floor of the
  same access pattern (0.324 against 0.331 for GF(2^8)). Data movement between L2 and L1 binds, not arithmetic.
  The production kernel is about 30% slower there (0.467).
- So the arithmetic saving is mostly hidden wherever the data is not already in L1.

## 3. Stage screen, 16 threads, today's shape [M]

**Shape.**
- 2^21 × 32 ambient domain. Message 3·2^18 body rows plus 326 tail rows (random F128).
- Committed rows: sixteenth 7 plus the upper half (1,179,648 rows).
- Pass 1: layers 1..8, plus the sixteenth-7 shortcut through layer 3, on groups closed under those layers. It reads
  from memory and publishes with non-temporal stores.
- Pass 2: layers 9..20 depth-first on 2 MiB blocks (fused steps 9-12 / 13-16 / 17-20). No leaf hashing in any
  variant.

**Control.** Production `zc::p1_from_memory` (sb = 6) + `zc::p2`, the same code as the measured build, run on
`Ntt::standard(21)` (A) and on `Ntt::new(cantor)` (B).

**Oracle.** Scalar `forward_transform_interleaved_scalar` of `Ntt::new(&BETA[..21])` over the full 2^21 domain. Every
planar variant and the production-kernel Cantor run match it on **all 1,179,648 committed rows × 32 lanes**
(0 mismatches; `screen1.log`, `screen2.log`).

**Command.**
`~/bench-run docker exec bench bash -lc "cd /work/zx6-ntt && env RAYON_NUM_THREADS=16 .../ntt_domain screen 7"`.
Variants alternate forward and reverse, after 2 warm-ups.

Medians of 7 runs per variant, in ms:

| Variant | Pass 1 | Pass 2 | Sum, session 1 | Sum, session 2 |
|---|---|---|---|---|
| A production kernels, standard domain | 27.2 / 27.0 | 21.1 / 21.8 | **48.35** | **48.71** |
| B production kernels, Cantor domain | 26.8 / 27.4 | 21.2 / 21.8 | 48.29 | 49.28 |
| C planar GFNI, Cantor, GHASH → tower conversion at pass-1 entry | 29.4 / 31.0 | 19.6 / 19.5 | 49.02 (−0.67) | 50.60 (−1.88) |
| D planar GFNI, Cantor, input already in tower planar form | 19.4 / 20.1 | 19.8 / 19.7 | 39.18 (**+9.17**) | 40.16 (**+8.56**) |
| E = C, column-tiled in L1 (one quad of 32 KiB through layers 13..20) | 33.2 | 26.3 | | 59.53 (−10.8) |
| F = D, column-tiled | 22.2 | 26.3 | | 48.72 (0.0) |

Pass 1 and pass 2 cells give session 1 / session 2. Numbers in brackets are savings against A.

Findings [M]:
- **Pass 2 gains only 1.5 to 2.3 ms (7 to 10%).** It ran at 19.5 to 19.8 ms against a 10.1 ms memory floor, so it is
  bound by the cache hierarchy, as §2 predicted. Column tiling, which plane independence allows, made it worse
  (26.3 ms).
- **The conversion costs 10.0 to 10.9 ms at 16 threads** (C − D, pass 1). The single-thread rate in an L2-resident
  buffer gives a floor of about 5.3 ms [C: 25.2 M cells × 1.68 ns / 8 cores]. Either way it cancels the whole gain.
- **Without conversion the gain is 8.6 to 9.2 ms**, about 7 ms of it in pass 1, whose layers are all GF(2^8) except
  layer 8. This comparison runs pass 1 from memory. In the production pipeline pass 1 is fused into the witness
  generator: the commitment pass 1 plus trace generation take 19.3 ms there, by difference in X86_PIPELINE. The
  in-pipeline saving is therefore at most about the measured 7 + 2 ms [E].
- B ≈ A: the domain change alone costs nothing with the production kernels.

## 4. Verdict

**Reject for integration** [M].
- As proposed (domain change, ψ conversion fused at pass-1 entry, everything else in GHASH): net change −0.7 and
  −1.9 ms, that is no gain. This meets STRUCTURAL.md's rejection rule: projected saving with ψ under 10 ms.
- STRUCTURAL.md's estimate of 15 to 30 ms is refuted on two points.
  - It assumed pass 2 would drop to max(10.1 ms memory, NTT at 0.8 to 1.2 cycles/butterfly). Measured, the cheap
    butterflies run at the data-movement floor of the fused access pattern, about 0.33 ns per butterfly per thread.
    That is only about 30% below the clmul kernel at the same working set.
  - It assumed ψ costs +2 to 4 ms. Measured: 10 to 11 ms.

**The one variant still standing** (not recommended now): pack the witness bits in the tower basis E, so no ψ is
needed. Measured stage saving: 8.6 to 9.2 ms, still under the 10 ms bar. It changes the packing basis used by the
zero-check and lincheck tables, the z-fold and the front-end/opening images `Λ_ι(β_b)` (`qopen_front_adapter.rs`,
`qopen_fold.rs`). Any consumer that multiplies packed cells as GHASH elements would need ψ⁻¹, which brings the cost
back. None of that was built.

## 5. What an integration would have to change (for the record)

- **Prover, level 0.**
  - `qe2e_x86.rs` `Ctx.ntt = AdditiveNttF128::standard(LOG_D)` → `::new(&BETA[..21])`. `new` is not memoised:
    about 20 µs per construction; cache it.
  - `zc.rs` P1/P2 and `l0_lower_block3` read twiddles through the Ntt object and are domain-generic. Their asserts
    (twiddle(1,0) = 0) hold.
  - Replace the kernels with the planar GFNI kernels, plus the ψ transform and the plane transpose at pass-1 entry
    (or tower packing, see §4).
  - Merkle leaves would hash the planar tower bytes, unless the prover converts back first (another ψ⁻¹ pass over
    604 MB).
- **Opening.** `qopen_code.rs` builds `AdditiveNttF128::standard(dim)` in 5 places (level ≥ 1 encodes, reference
  encodes, `bas_combination_impl`). Later levels may keep their own domains: each level's code is chosen
  independently, so only the level-0 sites must switch.
  - The opened level-0 rows are sent as committed bytes. The verifier applies ψ⁻¹ to 320 × 32 cells: negligible.
- **Verifier.** `qverify_code.rs`: `beta(j)` (domain basis), `BasisCtx::new` (W_j(β_j) becomes 1),
  `Domain::point`, `bas` and `eval` at query points. `qverify_fold.rs` uses `lv.domain.point(pos)` with `ctx.eval`.
  `qopen_code.rs` also has `beta(j)`, `ambient_point(a)` (= integer a as x-polynomial) and `Domain::point`.
  - Caution: `qopen_code::beta` is also the packing basis x^b of the front-end images. A domain switch must split
    the two uses.
- **Statement and profile.** The domain basis enters the parameter or statement digest. RS distance, rate and query
  counts are unchanged, since they depend only on n, k and |F|. Whether the Lean capstone is generic in the
  evaluation subspace was not checked.

## Files

- `src/ntt_domain/cantor.py` (theory check, emits `cantor_consts.rs`); `src/ntt_domain/ntt_domain.rs` (modes
  `check | micro | screen [reps]`); `src/ntt_domain/cantor_consts.rs`.
- Server: `~/zx6-ntt/src/ntt_domain/`, example `~/zx6-ntt/tree/crates/flock-prover/examples/ntt_domain.rs`. Build:
  `cd /work/zx6-ntt/tree && RUSTFLAGS='-C target-cpu=native' CARGO_INCREMENTAL=0 cargo +1.97.0 build --offline --profile challenge -p flock-prover --example ntt_domain`.
  Binary sha256 `17502389…2056` (`logs/ntt-domain/machine.txt`).
- Logs, `logs/ntt-domain/`:
  - `cantor-theory.log`;
  - `check.log`, `check2.log`;
  - `micro1.log`: its "load/store only" column read 0.000 because the compiler removed that body; it was replaced by
    the XOR-only floor in `micro2.log`;
  - `micro2.log`;
  - `screen1.log` (variants A to D);
  - `screen2.log` (A to F);
  - `machine.txt`, `build-tail.log`.
