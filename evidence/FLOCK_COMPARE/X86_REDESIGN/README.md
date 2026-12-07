# Zook x86 follow-up, November 30: 1.9% less time; 50%-faster target not met

The selected candidate measured **0.1837 / 0.1832 s**, versus the untouched Fable
binary at **0.1872 / 0.1869 s**, in alternating A/B/B/A sessions of 31 measured
proofs and five warmups each. All 124 measured proofs verified. Corresponding
repeats give **1.87% / 1.98% less proving time**. The mean of session medians is
0.18345 versus 0.18705 s; this is not a pooled median.

| This server session | Prover median | Proof bytes | Verification |
|---|---:|---:|---|
| Top Flock `4e7f729f` | 0.142059225 s | largest 438,927 | official harness, pinned verifier, 20 trials |
| Fable preserved binary | 0.1872 / 0.1869 s | 472,320–478,704 | own verifier, 62 measured proofs |
| Selected candidate | 0.1837 / 0.1832 s | 471,904–478,128 | own verifier, 62 measured proofs |

Candidate verifier medians were 4.2 / 4.3 ms. Zook remains **1.29x slower** than
Flock. At this session's Flock speed, 1.5x throughput requires **0.09470615 s**,
another **48.4% time reduction** from the candidate. The historical target at
0.116602 s Flock is 0.077735 s; that is also unmet.

## Preserve the previous result and distinguish the host change

Fable's established 0.1585 / 0.1577 s result against 0.116602 s Flock remains valid
in its saved session. The user's new hostname reaches the same previously trusted
SSH host key, but the server had rebooted. Its unchanged Fable executable initially
measured 0.1867 s (10 warmups, nine proofs), and unchanged Flock subsequently
measured 0.142059225 s. The later paired controls confirm the higher Zook time.
No causal explanation for this host-wide difference has been established. Do not
compare the new 0.183 s candidate directly to the old 0.158 s measurement, call this
a code regression, or normalize it into a purported measured 0.155 s result.

Flock was measured before the final Zook sessions, on the same rebooted machine;
it was not interleaved proof by proof. The new source/binaries are under `~/zx4`.
`~/zx3`, `~/zx-reassess` and `~/fcm` were preserved. No new instance or submission.
Hardware: Xeon Platinum 8488C, eight physical cores / 16 logical CPUs, AVX-512,
GFNI, VPCLMUL, about 30 GiB RAM. Existing Docker container `bench` was restarted.

## Selected changes

1. **Generate inputs at the point of use.** Flock's existing exact counter-based
   `BlockSource::closed` feeds the eight-triple witness generator directly. It
   avoids a separate materialization of the 28 MiB input vector. A fresh seed is
   still read inside the timed boundary, and all input computation remains timed.
   Four full ranked input sequences match the materialized source; complete
   fixed-randomness proofs also match. `ZC_CLOSED_INPUT=0` restores materialization.
2. **Skip fixed zero-A rows in residual projection windows 2 and 29.** Only the six
   and four live K rows respectively are evaluated, with their original field
   weights. Structural checks fall back to the full kernel on a mismatch; no
   assumptions are made about B. `ZC_AB_PARTIAL=0` restores the prior dispatch.
   Window 30 stays on the existing checked-static-B kernel.

The measured 1.9% is the combined executable result. It is not an independently
measured causal split between these changes. Witness, commitment and zerocheck
stage medians are almost unchanged; the separate input prologue is eliminated.

The circuit, parameters, transcript, masks, proof format and verifier are unchanged.
The fixed 475,712-byte proof is byte-identical to Fable's, SHA256
`be7d5df76ac49ab318ba5cc86ae672d789ac089e5b79506c7f0ad2e8a12510a9`.
The 100.7847-bit sizing-model target remains a model, not a packed-protocol security
proof. Privacy mechanisms remain enabled. The existing public-input/digest binding
and harness-scope distinctions still apply; this is not challenge acceptance.

## Completed experiments, including negative results

All following timings are this session's screens, not replacements for the final
paired comparison. Every full proof used for timing verified.

| Experiment | Result |
|---|---|
| Direct 11-stage butterfly map | correct identical proof; 275.5ms versus 188.5/182.9ms controls; rejected |
| Batched GFNI affine map | correct identical proof; 191.8ms versus 184.0/184.2ms controls; rejected |
|27-GFNI Karatsuba map, outlined |186.7/182.8ms versus 183.2/184.0ms controls; no clear gain |
| Same map, inline | small witness-stage improvement; no clear end-to-end gain; retained opt-in |
| Partial windows including30 | no clear advantage over selecting only 2/29;30 off |
| Opening map reuse, byte maps and factored Gram | exact algebra and eight switch routes pass; no clear end-to-end gain; all off |
|8 /12 /16 threads, this changed build |211.8 /202.0 /185.7ms; retain16 |
|KS5 /6 /7 dense AB microbenchmark |4.9140 /6.1954 /24.9012ms for 64 MiB per arm; not whole-prover timings |

The projection experiments and opening factorization are actual implementations,
not estimates. They are disabled in the selected configuration because less
arithmetic did not establish a useful total-time improvement. See
[projection review](projection-review.txt), [opening notes](opening-notes.txt),
[partial-window notes](partial-ab-notes.txt), and the raw logs.

The KS screen uses comparable vector kernels, nine measured repetitions, scalar
weighted-product checks, every direct-NTT basis column, and the existing production
KS6 precompute as an oracle. KS7 does not halve packed witness reads or AB-inner
storage; a full KS7 adapter was not built after its projection screen regressed 4x.
KS5's 20.7% projection gain must pay for more later field work; a full KS5 prover
remains unimplemented. Neither screen establishes a protocol-level speedup.

## What the circuit review establishes

[Detailed assessment](circuit-assessment.txt) and the executable [skip models](skip-model/skip_model.py)
separate calculations from measurements. The retained model reproduces the current
profile and permits KS5/7 below the modeled 500,000-byte maximum; no new profile
was promoted into the prover.

A concrete 32-bit carry-aligned circuit fits the existing committed body. Its
transformed-state reuse removes roughly 18–25% of projection table loads before
extra masks, rotations, XORs and padding products. It does not reduce the 384 MiB
witness commitment and is not a measured speedup. A straightforward layered
GKR/lookup replacement is also not a costed 78 ms design: the naive constructions
exceed the proof-size or auxiliary-memory budget, and privacy costs must be included.

Fable's 22.6 ms projection cost is a measured implementation cost, not a proven
lower bound. But, using the saved 0.158 s budget, even deleting both that projection
and the 37.5 ms zerocheck leaves about 98 ms. A redesign confined to those stages
cannot meet 78 ms. Reaching the target needs commitment/opening savings as well;
this review does not establish a complete design that does so.

## Validation and reproduction

Final selected binary passes `partial-test`, `map-test`, `source-test`,
`sparse-test`, the full honest/dense/factored/tamper/changed-statement `test`, and
all four false-witness cases. Partial projection has 1,606 scalar differential
cases plus guard/no-write fallback checks. The opening oracle checks 1,158 byte-map
inputs and eight factor geometries. All eight opening switch combinations produced
identical fixed proofs during screening. Projection modes 1/2/3 also passed fixed
proof identity. Final A/B/B/A has 62 measured proofs per build, all accepted.

The timer starts at a fresh input seed and ends at proof-file publication. Zook
uses one persistent process per session; Flock uses fresh sandboxed workers and
its pinned verifier. These are the same scope differences as the prior comparison.

On the existing server/container:

```sh
docker exec bench bash /work/zx4/src/run.sh build
docker exec bench bash /work/zx4/src/run.sh test
docker exec bench bash /work/zx4/src/run.sh false
docker exec bench bash /work/zx4/src/run.sh time 31
docker exec bench bash /work/zx4/run-final.sh
```

`src/run.sh` sets the selected defaults: 16 threads, closed input, partial windows 2/29,
lookup projection (`ZC_AB_DIRECT=0`), all three experimental opening flags 0.
`ZC_AB_PARTIAL30=1` adds window 30. `ZC_AB_DIRECT=1/2/3` selects the retained alternative
maps. `ZC_L0_MAP_REUSE=1`, `ZC_L0_MAP_TABLE=1`, `ZC_L0_FACTORED=1` enable opening
experiments. `experiments/direct_t_outlined.rs` preserves the earlier mode 3 variant.

To reconstruct from Fable's source, copy its preserved tree to `~/zx4/tree`, copy
this directory's `src` to `~/zx4/src`, and build with the script. The underlying core
patch is the unchanged `../X86_PIPELINE/flock-tree.patch`; this pass modifies only
example sources. Rust 1.97 challenge profile, `-C target-cpu=native`, offline build.

`logs/` contains all runs; `raw-logs.tar.gz` retains them because `*.log` is gitignored.
`summary.json` is regenerated with `python3 summarize.py`. `run-screen.sh` and
`run-select.sh` retain screen commands; default-dependent early screens used their
then-current source defaults, as recorded above. The final reproduction script
sets all selected switches explicitly. Nothing is committed or published.
