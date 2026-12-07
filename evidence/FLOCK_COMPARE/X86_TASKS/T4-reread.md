# T4. Reread between round two and rounds 3 to 5 (2026-11-30; code reading, no measurement)

Sources: local copies in the session scratchpad `t4src/` (zerocheck.rs, zerocheck/multilinear.rs,
zerocheck/multilinear/three_var.rs, zfront.rs, lib.rs). Line numbers refer to those copies.

## Verdict: rejected by count

Rereading costs 8 B per 64-bit word per table. Anything round two could keep instead costs at least
8 B per word, which is the same as storing the raw bits again. Any partial result (an F128 per row,
or a form that is linear in the later challenges) costs 16 B per word to write plus 16 B per word
to read back. That is 32 B of traffic per word per table, against 8 B today. For live A+B: about
3 GiB against 0.75 GiB.

## Per word (one 8-byte word of A; B is the same)

| | Bytes per word | What happens |
|---|---|---|
| Round two reads | 8 | 8 byte-table lookups (table at z), XORed into one F128 `A(z,x)` held in registers |
| Round two writes | **0** | Only sums are accumulated: the round-two message, the round-3 lookahead W0..W5, and the round-4 lookahead (18 values) |
| Rounds 3 to 5 reread | 8 | The same word goes through `fold_one_row` again, then is folded at rho1, rho2, rho3 |
| Rounds 3 to 5 other per-row reads | 0 | eq_lo/eq_hi, the w-pair table, the cfold matrices and the B canonical constants are per group or per chunk, not per row |
| Rounds 3 to 5 writes | 2 | One F128 per 8 words |
| Keep the raw bits | 8 | This is the same data as the reread |
| Keep the F128 at z (partial) | 16 write + 16 read | Same as the old materialized route |
| Keep a form linear in rho1 (or rho1..rho3) | 16 write + 16 read | 2 F128 per 2 words, or 8 F128 per 8 words |

## Reasoning (read in code)

- **A word is one round-two row.** It is not 64 rows. Round one's skip covers the 64 bits, and
  `fold_one_row` turns the 8 bytes into one F128 using 8 lookups in an 8x256 table
  (multilinear.rs:783-790). Size: `n = 2^(m-6)` words per table, and `a_packed.len() == n*8`
  (three_var.rs:413-415). With m = 32 (zfront.rs:65-69, 2^25 F cells per buffer) that is 2^26 words,
  or 512 MiB per table.
- **Round two writes nothing per word.** It runs on the no-materialize route
  (`uni_skip_round_pair_lookahead_nomat_packed_padded_with_eq`, zerocheck.rs:967-981). That route
  returns empty `a_mlv`/`b_mlv`, and the kernel is called with empty output slices and
  `WRITE=false` (multilinear.rs:2360-2370, 2428). The code comment says this route replaced a
  2 GiB F128 write with a 1 GiB packed reread (zerocheck.rs:931-938).
- **The old route was the "keep a partial" option.** The materializing lookahead route allocates
  one F128 per word per table (`take_f128(n_out)`, multilinear.rs:1809, 1817-1818), which is
  16 B per word. The code moved away from it, which is the count in this note.
- **Three challenges are unknown, not one.** The pass takes `[mlv_rhos[0], mlv_rhos[1],
  mlv_rhos[2]]` (zerocheck.rs:1330). Rounds 3 and 4 are evaluated from round two's lookaheads with
  no pass, and they sample rho2 and rho3 first (zerocheck.rs:1240-1251).
- **The rounds 3 to 5 pass rereads every word.** In the scalar reference, `fold8` reads rows
  8x..8x+8 through `fold_one_row` and folds them at rho1, rho2, rho3 (three_var.rs:285-291). On
  x86, rho1 and rho2 are built into GFNI matrices (three_var.rs:448-455), and rho3 is applied in
  registers. The output is `n/8` F128 per table (three_var.rs:417-418).
- **Dummy quarter.** With `ZOOK_LIVE_QUARTERS=3` (zfront.rs:81), `zook_live` gives 3/4 of the
  outer chunks (lib.rs:1985-1988). Round two runs over `hi_live` chunks (multilinear.rs:2349,
  2552-2562). The rounds 3 to 5 pass runs `hi_live + 1` chunks and copies the extra chunk's output
  into the rest (three_var.rs:711-733).
- **Totals.** Live reread: 3 * 2^24 words * 8 B = 384 MiB per table, 768 MiB for A+B (plus one
  chunk of the dummy quarter). This matches the 0.75 GB estimate.

## Inference (not read in code)

- **Why nothing beats the reread.** The rows the pass needs are GF(2)-linear images of the
  word's 64 bits. Anything that rebuilds them for rho1..rho3 not yet known therefore needs at
  least 64 bits per word, and the raw word is exactly that.
- **Any F128 form costs 16 B per word.** A pair kept as `(A[2x], A[2x]+A[2x+1])`, or 8
  multilinear coefficients per 8 rows, is 16 B per word. It is also written once and read once,
  where today nothing is written.
- **Live totals for keeping a partial.** 1.5 GiB written plus 1.5 GiB read, against 0.75 GiB
  read today.

## What was not done

- Nothing was run or measured, and no bandwidth or timing was checked.
- I did not read the assembly kernels (gfni_c4_*.S). It is unclear whether the B canonical-line
  path (`fold3_b_canonical_lines`, three_var.rs:231-260: 4 of 32 lines per 256-row block become
  constants) skips those loads. If it does, B's reread drops by at most 1/8, and the verdict
  stays the same.
- I did not check cache residency between the two passes. 768 MiB is far larger than the L3, so
  I assumed it comes from DRAM.
