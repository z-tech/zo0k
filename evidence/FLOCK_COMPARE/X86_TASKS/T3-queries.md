# T3. Query-count arithmetic (2026-11-30)

**Arithmetic what-if; no theorem has been matched to it; not a parameter proposal.**

**Result.** At today's rate 2/3, the per-query factor `sqrt(rate) + eta` with Flock's eta = 0.02 needs
*more* level-0 queries than the sizing model's unique-decoding factor (327 against 320) and pushes the
modeled maximum proof over 500,000 B. Only eta = 0 or 0.01 saves bytes (27 KB or 12 KB). At eight
sixteenths (rate 3/4) every variant stays over the cap. So this route frees few bytes at rate 2/3, and
none at the rates that would encode less.

The model's formula has the asked-for form. `min_queries` uses the survival factor
`1 - floor((n - k)/2)/n`, which is `(1 + rate)/2` up to rounding. Below, only level 0's factor is replaced, in
both the query count and the ledger term. Pads follow the new count, and the other levels, W2 and the
19-bit grinding are as in the model.

| Level-0 domain | Per-query factor | Level-0 queries | Modeled bits | Expected bytes | Maximum bytes |
|---|---|---|---|---|---|
| 9 sixteenths (rate 0.667) | model, about (1 + rate)/2 | 320 | 100.785 | 475,412 | 496,192 |
| | sqrt(rate) + 0 | 288 | 100.797 | 448,699 | 469,056 |
| | sqrt(rate) + 0.01 | 306 | 100.773 | 463,744 | 484,320 |
| | sqrt(rate) + 0.02 | 327 | 100.791 | 481,235 | 502,128 (over) |
| 8 sixteenths (rate 0.750) | model | 437 | 100.809 | 569,499 | 593,328 (over) |
| | sqrt(rate) + 0 | 406 | 100.823 | 544,259 | 567,040 (over) |
| | sqrt(rate) + 0.01 | 441 | 100.809 | 572,748 | 596,720 (over) |
| | sqrt(rate) + 0.02 | 483 | 100.825 | 606,764 | 632,336 (over) |

Why: sqrt(2/3) + 0.02 = 0.837 is larger than (1 + 2/3)/2 = 0.833. The Johnson-type factor only beats the
unique-decoding one clearly at low rates, as in Flock's rate 1/2 (0.727 against 0.750), and low rates
encode more data.

Blocked, not attempted:
- Matching a theorem to any of these factors. This needs the Zook paper (ePrint 2026/391, revision of
  2026-11-16) from the owner.
- Deciding whether list decoding is allowed in the benchmarked profile. That decision is the owner's.

Reproduce: `python3 -I -B src/t3_queries.py` (output in `src/t3-output.txt`). It runs the model's
functions unchanged and replaces only the level-0 survival factor.
