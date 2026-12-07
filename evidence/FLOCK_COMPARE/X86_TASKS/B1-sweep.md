# B1. Sweep of the parameter sizing model (2026-11-30)

Status: **model arithmetic only. No prover was built or run.** The model is the unproved sizing model in
`../X86_REASSESS/parameter-model/model.py`. `src/sweep.py` runs that file's functions unchanged and loops
over their arguments and over the grinding constant.

## Result

No parameter choice in the swept family makes the prover encode less data and keeps the modeled maximum
proof under 500,000 bytes at 19 or 20 bits of grinding. Today's profile is at the edge of the cap: 32 lanes,
level-0 rate 2/3, 19-bit grinding, 100.785 modeled bits, 475,412 B expected, 496,192 B maximum.

Swept, 990 combinations:

- Today's geometry (32 lanes, four levels): level-0 domain 8 to 12 sixteenths; level-1 domain 2^17, 2^18,
  2^19; level-2 domain 2^13, 2^14, 2^15; level-3 domain 2^10, 2^11, 2^12; grinding 17 to 22 bits.
- Other lane counts (8, 16, 32, 64, 128) with level-0 domains of 7 to 12 sixteenths, later levels chosen
  by the model's own rule; grinding 17 to 22 bits.

| Move (grinding bits) | Modeled maximum | Encoded cells, level 0 + later levels | Outcome |
|---|---|---|---|
| Today (19) | 496,192 B | 37.75 M + 4.49 M | fits |
| Level-0 rate 3/4, 32 lanes (19) | 593,328 B | 33.55 M + 4.49 M | over by 93,328 B |
| Same, best case over all later domains (22) | 561,552 B | 33.55 M + 8.98 M | over by 61,552 B |
| Level-0 rate 3/4, 16 lanes (19) | 503,744 B | 33.55 M + 8.98 M | over by 3,744 B |
| Level-0 rate 3/4, 16 lanes (20) | 498,768 B | 33.55 M + 8.98 M | fits; 42.53 M cells in total against 42.24 M today |
| Level-0 rate 3/4, 8 lanes (19) | 497,672 B | 33.55 M + 17.90 M | fits; more cells in total |
| Level-1 domain halved (19) | 516,352 B | 37.75 M + 2.39 M | over by 16,352 B |
| Level-1 domain halved (22) | 499,584 B | 37.75 M + 2.39 M | fits only with 22-bit grinding |
| Rate 2/3 with 16 lanes (19) | 432,816 B | 37.75 M + 8.98 M | fits; proof 63 KB smaller, level 1 doubles |
| Rate 2/3 with 64 lanes (19) | 629,008 B | 37.75 M + 2.24 M | over |

Nine profiles fit with fewer encoded cells in total than today. All nine need 21 or 22 bits of grinding and
save at most 2.1 M of 42.2 M cells. Grinding alone, on today's geometry: 507,360 B at 17 bits, 501,952 at
18, 496,192 at 19, 490,320 at 20, 486,160 at 21, 479,696 at 22. One bit is worth about 6 KB.

## What those trades cost in time

- Grinding, measured: the saved logs of November 29 and 30 hold 188 samples of one 19-bit grinding round
  (lines `grind 19 bits`): mean 0.48 ms, median 0.40 ms. A proof has four rounds, so about 1.9 ms.
  Estimate: the expected time doubles per bit, so 21 bits adds about 5.8 ms and 22 bits about 13.4 ms.
- Level 1 at today's size, one measured run (`../X86_PIPELINE/logs/paired-B2.log`): encoding 5.4 ms,
  leaves and tree 0.7 ms. Estimate: halving the domain saves at most about 3 ms.
- So the only profiles that encode less cost more in grinding than they save.
- Moving to 16 lanes moves cells from level 0 to level 1 without reducing the total, and the commitment
  code is written for 32 lanes. Reported, not built.

## What this says

The 500,000-byte cap is the binding constraint, not the security target. Every move that encodes less data
needs more queries, and the profile has 3,808 bytes of room. Of the 496,192 bytes, 267,296 are opened rows
and salts, 215,392 are Merkle siblings, 13,504 are everything else.

A parameter move opens up only if proof bytes are freed by something this model does not cover:

- query counts from another decoding regime (task T3; needs a theorem matched to the protocol);
- a different opening (backlog task 2);
- shorter hash digests (not modeled and not proposed here; it changes the hash-security margin and the
  like-for-like comparison with Flock).

Each of these changes the security argument. None is a dial.

## Not covered

- Circuit changes. The model takes the witness size as given.
- Fold factors other than 16 at later levels of today's geometry, level-0 domains finer than a sixteenth,
  and different grinding per round. By hand count these move a few kilobytes, not the 60 to 90 KB a
  higher level-0 rate needs; they were not swept.

## Reproduce

`python3 -I -B src/sweep.py > src/sweep-output.txt` (about 30 seconds). Every row is in
`src/sweep-output.json`.
