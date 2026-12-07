# T2. Where the opening's time goes, next to Flock's (2026-11-30, same session as T0)

**Result.** Zook's opening is 29.8 ms (median of 21 proofs). Flock's opening, measured in its worker
with timing marks, is 15.1 ms (median of 39 proofs, 12.8 to 20.8). The gap today is about 15 ms, not
the 20.6 ms that the backlog derived from Flock's 6.6 ms in the first session. Flock exposes no finer
marks inside its opening. On Zook's side the largest groups are:

- the work on the whole level-0 message, 9.4 ms;
- query answers and kernel updates, 8.8 ms;
- building and hashing the level-1 oracle, 6.6 ms.

Zook's level-1 oracle alone has twice the cells of Flock's largest oracle after the first.

## Zook: opening detail of the last of 21 proofs (ms), grouped

| Group | Items | ms |
|---|---|---|
| Whole level-0 message | Gram matrices 1.8, witness fold (K0 x 32 mul-adds) 4.5, folded kernel (byte tables) 3.1 | 9.4 |
| Level-1 oracle | LAY-DP columns 0.3, encode (16 lanes, n = 262,144) 5.6, salts 0.0, salted leaves + Merkle tree 0.7 | 6.6 |
| Query answers and kernel updates | O_0 answers 0.2; kernel updates (transposed transform of query rows) L1 4.7, L2 1.1, L3 0.3; fold stages L1 1.9, L2 0.4, L3 0.1; O_1, O_2, terminal 0.1 | 8.8 |
| Grinding | 19 bits before each of Q_0 to Q_3: 0.1, 0.1, 0.1, 0.2 | 0.5 |
| Levels 2, 3 and terminal | L2 LAY-DP 0.1, encode 0.8, salts 0.1, tree 0.5; L3 encode 0.1, tree 0.7; terminal 0.0 | 2.3 |
| W2 / G2 commit | | 0.3 |
| Sum of items | | 27.9 |

Stage medians of that run: opening 29.8 ms (26.8 to 32.5); CPU use during the opening is 10.2 to 12.4 of
16 threads, lower than every other stage (14.7 to 15.9).

## Flock: worker timing marks (`FLOCK_GAP_TIMING`, bare, not sandboxed), medians over 39 proofs

| Mark | ms |
|---|---|
| open: begin to open: returned | 15.06 (12.83 to 20.77) |
| of which "ligerito recursive prover done" | 14.65 (12.64 to 20.53) |
| everything else in the opening (fold arena, ring switch, combine) | 0.2 to 0.4 |
| lincheck, just before the opening (Zook's lincheck is in its front-end "tail", 2.8 ms) | 6.24 |
| whole proof in this instrumented mode | 175.0 (harness today: 143.1, T0) |

This mode is slower than the official harness (175 against 143 ms per proof), so 15 ms may overstate
Flock's opening in the harness. The first session's 6.6 ms came from a different split and is not
directly comparable.

## Counts (from parameters; Flock's byte counts inferred from config field names, not from its code)

| | Zook (`qopen_params.rs`, `design_q`) | Flock (`m32_fast.toml`) |
|---|---|---|
| Level 0 (main commitment) queries | 320 (rate 2/3, unique decoding in the sizing model) | 218 (rate 1/2, "johnson_ood", eta 0.02) |
| Later levels, queries | 112, 114, 111; W2 102 | 106, 71, 53, 43, 36 |
| Committed oracles after the first | 3 + W2: 16 x 262,144; 16 x 16,384; 17 x 2,048; W2 2 x 2,048 cells | 5: 8 x 2^18, 8 x 2^16, 8 x 2^14, 8 x 2^12, 8 x 2^10 cells |
| Cells in those oracles | 4.49 M (72 MB) | 2.80 M (45 MB) |
| Largest one | 4.19 M cells (level 1) | 2.10 M cells |
| Leaf bytes hashed after the first commitment | about 76 MB (16 B per cell + one 16 B salt per row) | about 45 MB (no salts) |
| Grinding | 19 bits before each of 4 query rounds | "fold_grinding_bits" 19, 14, 11, 8, 6, 4; "grinding_bits" 0 |
| Work on the whole first message | fold of K0 x 32 lanes, Gram matrices, folded kernel (9.4 ms) | inside the recursive prover; no separate mark |

## Commands

`ZC_STAGE_CPU=1 Q_WARM=5 /work/zx5/src/run.sh time 21` (`logs/t2-zook.log`). `wtime.py` copied to `~/gap/`
and run as `python3 /work/gap/wtime.py /work/fcm/target/challenge-candidate/challenge/flock-benchmark-worker 1`
inside the container (`logs/t2-flock.log`, marks in `logs/t2-flock-w1.err`). Flock's per-trial totals from
`wtime.py`: 174.2, 176.8, 176.2, 177.6 ms.

## Not done

No design proposal, no code change. Flock's recursive prover was not split further (it has no marks
inside). The Zook detail is a single proof; the stage median is over 21.
