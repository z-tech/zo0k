# T2 Checkpoint-GKR feasibility count (Round 5, worker B)

Status: **go/no-go = NO-GO for every variant considered; no packed-layer screen launched.** Bytes fit for every variant
(the earlier ripple byte rejection is superseded); the variants fail on prover work. Count and estimates only; no server
run for T2, no security proof. Labels: [C] counted by executed script, [M] measured (quoted), [E] estimate.

Scripts: [src/gkr_count/blake3_graph.py](src/gkr_count/blake3_graph.py) (sha256 `e899d1b1…`),
[src/gkr_count/gkr_count.py](src/gkr_count/gkr_count.py) (`58a90806…`); output
[gkr_count_output.txt](src/gkr_count/gkr_count_output.txt) / [.json](src/gkr_count/gkr_count_output.json).
Run: `python3 -B src/gkr_count/blake3_graph.py` (self-test) and `python3 -B src/gkr_count/gkr_count.py` (about 5 min).

## 1. What was counted

**Graph [C].** BLAKE3 compression as an AND/XOR graph. Base wires are block inputs (checkpoint state and message bits)
and degree-2 gates `AND(x, y) + z` (carries, prefix generates, majority words); XOR and rotation are free linear wires.
Layer = ASAP AND depth of the actual graph. Every block is checked by simulation against an integer BLAKE3 reference,
and seven chained round blocks against `compress` and the published BLAKE3("") digest (all PASS).

Variants: checkpoint block = one G function (copies = compression x half-round x column, 2^24 padded, v_c = 24),
half-round (4 G, v_c = 22) or full round (8 G, v_c = 21); adders ripple, Brent-Kung, Sklansky, Han-Carlson,
Kogge-Stone; three-operand additions sequential (`seq`) or carry-save (`csa`, Fable's majority layer).

**Protocol family [C, stated assumptions].** Data-parallel GKR over GF(2^128): commit the block inputs only
(round blocks: s1..s7 + message + CV/counter = 4,608 padded bits/compression; half/G blocks: 16 x 512 = 8,192),
one sumcheck per nonlinear layer over the copy variables (degree 3 -> 3 cells per copy variable, copy variables kept in
every layer), endpoint reduction by the cheaper of (F1) sending the values of every base wire in the support of the
layer's AND inputs or (F2) a two-phase gate sumcheck (4 ceil(log2 E) cells) + 2 endpoint cells + one partial sum per
producer depth (so each producer layer gets its own claim). Linear wires forward claims at the same point. A base
wire therefore receives one claim point per distinct consumer layer ("A" form); the alternative "PT" form forwards every
live wire through every layer (one point per layer, wider tables). ZK: Zook's template (every sent cell masked by a
committed coin, 3 coins per hidden product), coins in carried level-0 rows. Checkpoint links: top claims and input
claims are linear claims on the committed vector (existing lincheck/HLC/opening; 19 extra cells).

**Opening [C].** The existing serializer/UD-ledger model (X86_REASSESS/parameter-model/model.py) reproduces the incumbent
489,884 B (28-byte nodes, halved L1) exactly; for each variant the script searches level-0 domains (sixteenths), later
domains and level counts at >100.5 model bits, and adds the GKR cells.

**Work [E].** Calibrated from measured stages: zx6-comb zero-check 58.8-59.0 ms; AG arm alone 19.6 ms (measured this
round, `logs/c_fusion/probe-1-*.log`), hence rounds 2+ = 24.3 ps per live constraint row; z-fold = 2.48 ps per
eq-weighted bit; trace generation about 10 ms per 10,416 ANDs/compression; commitment (55 ms) scaled by level-0 codeword
size; the entire opening scaled by committed cells (generous); zero-check, z-fold and tail removed entirely (generous).

## 2. Graph counts [C] (selected; all 30 rows in the output)

| block / adder / 3-op | ANDs per compression | x today | AND depth | claim points per AND column |
|---|---|---|---|---|
| G or half / ripple / seq | 10,416 | 1.00 | **67** | 3.72 |
| G or half / ripple / csa | 10,304 | 0.99 | 67 | 3.87 |
| G or half / Brent-Kung / csa | 26,768 | 2.57 | 36 | 3.82 |
| G or half / Sklansky / csa | 37,072 | 3.56 | 26 | 3.03 |
| G or half / Kogge-Stone / seq | 83,664 | 8.03 | 36 | 2.27 |
| round / ripple / seq | 10,416 | 1.00 | **110** | 12.52 |
| round / Sklansky / csa | 37,072 | 3.56 | 52 | 6.34 |
| round / Kogge-Stone / csa | 58,128 | 5.58 | 52 | 4.23 |

Correction to the screening counts: ripple adders pipeline diagonally through the real graph (a following addition's
carry chain starts as soon as its low sum bits exist), so a G function is 67 AND layers, not 6 x 31 = 186, and a round is
110, not 372. Only ripple adders pass the default 1.2x AND screen; every prefix adder is 2.6-8x.

## 3. Proof size [C]: every variant fits under 500,000 B

| variant (A form) | GKR cells | GKR bytes | coins | level-0 rows | best L0 rate | max proof (28-byte nodes) |
|---|---|---|---|---|---|---|
| G / ripple / seq | 5,889 | 94,224 | 6,231 | 524,288 | 0.552 | 491,240 |
| half / ripple / seq | 6,310 | 100,960 | 6,802 | 524,288 | 0.552 | 497,976 |
| round / ripple / seq | 11,406 | 182,496 | 11,984 | 294,912 | 0.391 | 495,624 |
| round / Sklansky / csa | 6,345 | 101,520 | 6,471 | 294,912 | 0.529 | 458,604 |

The smaller witness buys bytes only through a lower level-0 rate (fewer queries); the profile chosen is the
smallest codeword that fits. Fable's 411-821 KB ripple figure and the 100 KB screening figure are superseded by these
counts. Soundness terms of the layer sumchecks are below 2^-110 in total (degree sums of a few thousand over 2^128);
the GKR ZK masking is a new obligation (Libra-style masks in characteristic 2 are not covered by any existing proof here)
and is NOT claimed.

## 4. Prover work [E]: every variant is rejected

Favourable bound per variant = (ANDs x copies x 24.3 ps: today's measured rounds-2+ cost per row, which presumes the
layer could reuse Flock's packed later rounds although its first round has no pinned/AG point) + (one eq-weighted
Boolean pass, 2.48 ps/bit, per distinct claim point of every AND column and every committed input column; one
evaluation, not three) + generous fixed costs (generation, scaled commitment, scaled opening); no per-layer latency.

| variant | AND ms | claim points ms | input link ms | fixed ms | total ms | vs 160 ms | vs 95.7 ms |
|---|---|---|---|---|---|---|---|
| G or half / ripple / seq | 66.8 | 25.2 | 35.3 | 70.5 | **197.8** | reject | reject |
| G or half / ripple / csa | 66.1 | 26.0 | 41.4 | 70.4 | 203.9 | reject | reject |
| round / ripple / seq | 66.8 | 84.9 | 98.4 | 54.3 | 304.4 | reject | reject |
| G or half / Brent-Kung / csa | 171.7 | 66.6 | 87.8 | 81.6 | 407.6 | reject | reject |
| round / Sklansky / csa | 237.7 | 153.0 | 143.1 | 70.7 | 604.5 | reject | reject |
| best prefix variant overall | >= 171.7 | | | | >= 407 | reject | reject |

Reasons, per variant class:
- **Target (95.7 ms): rejected for all.** Even with claim points and the input link free, ripple G/half needs
  70.5 + 66.8 = 137 ms and ripple round 54.3 + 66.8 = 121 ms; prefix adders exceed 95.7 ms on AND rows alone.
- **Parity with zx6-comb (160 ms):** ripple G/half lands at 198 ms only because claims arrive from different layers at
  different random points (3.7 points per carry column, 68 distinct input-claim points); each distinct point needs its
  own eq-weighted pass. This is intrinsic to GKR over a graph whose wires skip layers: the alternative (PT form: carry
  every live wire through every layer) costs 750-800 ms of identity rows instead [E, output]. Break-even would need the
  per-AND-row cost at about 5 ps (break-even column in the output), 3x below the cheapest measured packed pass (AG round
  one, 16.1 ps per row, which completes only ONE round of ONE sumcheck), with no compensating kernel identified.
- **Prefix adders:** 2.6-8x the AND rows and no packed-kernel argument that recovers that factor (the default 1.2x screen
  fails and the explicit count confirms it: 400-1,000 ms).
- **Full-round blocks:** fewer committed bits (rate 0.39, commitment about -20 ms) but 110 layers and 12.5 claim points
  per carry column; the multi-point and link work exceed the commitment saving several times over.

Most favourable bound (every AND and every (layer, point) pair once at 16.1 ps, no link, no latency) is printed too:
104.5 ms (round/ripple) to 137 ms (G/ripple) - still above the target for every variant; it is NOT a feasible
schedule (it charges one packed round for a whole sumcheck) and is listed only to show that no variant reaches 95.7 ms
even under an impossible kernel.

## 5. Decision

No variant survives, so no representative packed-layer screen (`~/zx7-gkr`) was created. Not established here: a
lower-bound theorem (the bounds are engineering estimates over the stated protocol family); a GKR whose wiring avoids
multi-point claims without pass-through (e.g. re-committing selected intermediate words to cut fan-out) would be a
different design between this one and today's full-carry commitment, and would need its own count before any work.
