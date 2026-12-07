# Tower-basis witness packing (X86_FULL, 2026-11-30)

**Verdict: REJECTED at gate G1 (measured).** In the current best build (zx6-comb), running the level-0 commitment with
planar Cantor-domain GFNI kernels on the raw witness bits saves **1.6 ms** of witness + commitment time, against a
3 ms bar. With the per-row byte transpose that a cell-major tower packing needs, it saves **0.3 ms**. The end-to-end
TOTAL does not change (measured). G2 to G4 were not run.

Labels: **[M]** measured (log named), **[C]** computed from measured numbers, **[E]** estimate.

## Setup

- Copy `~/zx6-tower` of `~/zx6-comb`, made per SERVER_RULES.txt. Every build and run went through `~/bench-run`. No AWS
  changes and no git operations.
- Binary sha256 `c6579c62…918e`.
- `ZC_TOWER=0` gives a fixed-input proof byte-identical to zx6-comb's `vec.proof` (`cmp`: IDENTICAL) [M].
- The kernels are ported from `src/ntt_domain/ntt_domain.rs` into `src/tower/tower.rs`. Once per process, a self-check
  compares the planar fused4 kernel at layers 1, 5, 9, 13 and 17 with the production kernel on `Ntt::new(cantor)`. It
  also checks the transpose. Both pass [M].
- Modes (G1 is timing only, so these proofs are invalid; verification fails at the level-1 Merkle check, as expected):
  - `ZC_TOWER=1`: pass 1 runs with planar kernels inside the witness generator (`P1::finish_tower`: layers 1..8 of the
    upper half and sixteenth 7, the s2/s3/s23 shortcut as GF(2^8) `rows_madd8`). Pass 2 uses `dfs4_post_tower`
    (layers 9..20, planar fused4, same leaf hashing). The generator's bytes are taken as planar rows with no
    transpose. This is the upper bound: it assumes the bit-to-(cell, tower coordinate) map is chosen so the generator
    already writes plane-major rows.
  - `ZC_TOWER=2`: as mode 1, plus an in-place cell-major to plane-major byte transpose of the 1,024 staging rows of
    each group. This is what you get if cell bits are tower coordinates but cells stay 16 contiguous bytes.
- Session: one lock hold, order 0, 1, 2, 2, 1, 0. Each run is `Q_WARM=5 run.sh time 11`, 16 threads. No run was
  disturbed.

## G1 results [M] (medians, ms; logs/tower/g1-*.log)

| Mode | witness (incl. pass 1) | L0 commitment | of which transform (pass 2 + leaves) | witness + commitment | TOTAL |
|---|---|---|---|---|---|
| 0 production (×2) | 33.3 / 32.9 | 32.1 / 32.4 | 29.5 / 29.5 | **65.4 / 65.3** | 159.2 / 160.2 |
| 1 planar, raw bits (×2) | 30.3 / 29.7 | 33.4 / 34.0 | 30.6 / 30.9 | **63.7 / 63.7** (−1.65) | 159.3 / 159.4 |
| 2 planar + transpose (×2) | 31.0 / 31.5 | 34.0 / 33.6 | 31.2 / 30.9 | **65.0 / 65.1** (−0.3) | 162.2 / 160.9 |

Readings:
- **Pass 1 (fused into generation) saves 3.0 to 3.6 ms** with raw bits [M]. The transpose costs about 1 ms of that
  [C].
- **Pass 2 in situ is 1.1 to 1.4 ms slower** with planar kernels [M]. The out-of-pipeline screen (NTT_DOMAIN.md) had
  it 1.5 to 2.3 ms faster. In the real pipeline each 16-row block's leaves are hashed right after its last step.
  Layers 13..20 are GF(2^16)/GF(2^32) classes that run near the clmul kernel's speed, and the pass is bound by data
  movement. So the planar version gains nothing there. Why it loses outright (sub-block parallel split, twiddle-matrix
  loads of 15 × 512 B per step, cache interaction with the hasher) was not investigated.
- The commitment-side saving is 1.65 ms (upper bound) or 0.3 ms (transpose), under the 3 ms G1 bar. **Reject.** Even
  a pass-1-only best case (assuming pass 2 could be brought back to parity) is about 3.3 ms [C]. That is before
  paying G2's remaining costs, such as converting level-0 cells in the opening's witness fold (estimated +2.6 ms in
  IDEA_LOG §7). The net would be under 1 ms [E].
- This replaces the 8.6 to 9.2 ms in NTT_DOMAIN.md, which was a from-memory stage screen without hashing. That
  screen's pass-2 gain does not survive in situ.

## Not done (stopped at G1)

- G2 inventory (beta, dual, orbit, Frobenius, lag, `standard(dim)`, sixteenths sites; opening fold conversion cost).
- G3 protocol change and tests. G4 A/B/B/A.

## Open obligations (only if this is ever reopened)

- Check whether the Lean capstone / packed analysis is generic in the packing basis (GHASH x^b vs tower E) and in the
  evaluation subspace (standard vs Cantor span{β_0..β_20}). Not checked.
- Separate the two uses of `qopen_code::beta`: the domain basis and the front-end packing basis.
- Reopen condition: a pass-2 planar kernel that beats production in situ, with hashing interleaved, by ≥ 2 ms, and a
  generator that writes plane-major rows natively. Even then the G2 conversion costs remain.

## Files

- `src/tower/tower.rs`: planar kernels, Cantor twiddle-matrix tables, transpose, self-check. It includes
  `src/ntt_domain/cantor_consts.rs`, which on the server is at `/work/zx6-tower/src/tower/cantor_consts.rs`.
- `src/tower/zc.rs`: the patched zc.rs. `zc.rs.diff` is the diff against zx6-comb (`finish_tower`, `dfs4_post_tower`,
  the dispatch in `P1::finish` and `p2`).
- `logs/tower/g1-<mode>-<n>.log`: the six timing runs. `session.txt` holds the load averages, binary hash and lock log
  lines.
