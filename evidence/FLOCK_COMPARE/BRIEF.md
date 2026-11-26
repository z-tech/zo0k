# Brief: is packed Bizook similar to, better than, or worse than Flock?

Author: session `bizook-3b`, 2026-11-22, for the coordinator to dispatch. User priority: get this
answer before further proof work. Nothing here changes the SPEC, a Lean target or `tasks.json`.
Writes only under `evidence/FLOCK_COMPARE/` and, for stage 2, a new crate directory the coordinator
names (not `rust/bizook`, not `rust/zlock`, not `rust/zook`).

## 1. The question

Flock proves batches of Boolean computations, not in zero knowledge. Packed Bizook (`B^pk`, design in
`evidence/PACKING_STUDY/STUDY.md` §7) would prove the same relation in zero knowledge. On Flock's own
workload, single-threaded, on one machine: is packed Bizook's prover faster, similar, or slower, and
how do proof sizes compare?

The packed protocol is **not proved**. This is a performance question only; every output must say so.

## 2. Verdict (rule fixed in advance)

Workload: BLAKE3 compressions in Flock's batch form, at the largest size both systems support
(target: the leaderboard's 2^18 compressions; if packed Bizook has no parameter set there, the largest
size that has one, and say which). Single thread. Same machine, same hash function for Merkle trees
and Fiat–Shamir in both systems. Median of at least 5 runs after one warm-up.

Compare against **two** Flock rows, both run by us from the pinned checkout through its ordinary
non-ZK entry points (`evidence/RUST_ADAPT/PLAN.md` §7.1.3):

- **Flock Secure** (120-bit, unique decoding, no grinding): the like-for-like row.
- **Flock Fast** (100-bit, Johnson + OOD + grinding): the leaderboard row.

For each row report exactly one of, for prover time:

- **FASTER**: packed Bizook's prover time is at least 10% lower.
- **SIMILAR**: within 10% either way.
- **SLOWER**: more than 10% higher; give the ratio.

and separately the proof-size ratio. State the security target and regime of each side next to every
number. A comparison at unequal security targets is reported, and labelled unequal.

Stage 1 gives this verdict as an **estimate**; stage 2 gives it as a **measurement**. Do not word an
estimate as a measurement.

## 3. Stage 1: measured Flock breakdown plus a cost model (fast; do first)

1. Run Flock Secure and Flock Fast single-threaded on the workload and record a per-component time
   breakdown: witness generation and packing, commitment (encoding, hashing), zero-check, lincheck,
   ring switching, PCS opening (per level), serialization. Use the checkout's own timers where they
   exist; add none to files that are SAME as upstream unless in a scratch copy.
2. For packed Bizook, component by component, say which Flock component it equals, and what differs:
   - front end: masked bit zero-check with the skip-round mask, hidden product gadget, masked
     lincheck, trace-dual linking (PACKING_STUDY §7);
   - back end: Bizook code switching with pads, the auxiliary word, fold masks and blinded terminal,
     in the unique-decoding regime, against Flock's recursive Ligerito;
   - parameters: a packed profile at the workload size from the SPEC generator (2^25 cells was
     computed-only in the packing study; restate it and its error budget, and the rate at each
     level). Also give the variant with level 0 at rate 1/2.
3. Estimate each Bizook component from the measured Flock component it corresponds to, scaled by
   counted work (cells encoded, cells hashed, field multiplications, queries). Where no Flock
   component corresponds, use a measured micro-benchmark, not a guess.
4. Report where the time goes in each system, the two verdicts of §2 as estimates, and the three
   largest uncertainties.
5. Reference point, not a comparison row: the measured cost of the existing masked prover in
   `rust/zlock` (`flock_prover::zk`) relative to plain Flock on the same workload, as evidence of what
   masking costs at this scale. It is the project's own experimental work and must not be presented
   as prior work.

## 4. Stage 2: prototype (only if stage 1 does not say SLOWER by more than 2x on both rows)

Build the smallest prover and verifier that run `B^pk` end to end on the workload, reusing Flock's
front-end code where the licence and the layout allow (as `rust/zlock` does) and the proved back end's
structure. Conformance to an unproved design cannot be checked against Lean; instead:

- the verifier must reject a false witness, a tampered proof and a non-Boolean cell, with tests;
- masks, pads and salts must be present and sampled, not stubbed: a prototype that skips them
  measures the wrong thing;
- report the same breakdown as stage 1 and the §2 verdicts as measurements.

Say what the prototype does not do (side channels, secret wiping, any optimisation Flock has and the
prototype lacks, and the reverse).

## 5. What must be stated with the result

- Packed Bizook is unproved; the proved protocol is field-valued R1CS at `N ≤ 2^24`.
- Flock's batch structure (`A = I ⊗ A0`, `C = I`): whether the Bizook numbers exploit it, and what
  general R1CS would cost instead.
- Which Flock optimisations from leaderboard submissions are in the pinned checkout and which are
  not. The leaderboard's 16-thread scores are context only.
- Threads, CPU, compiler flags, hash function, and the exact commands.

## 6. Out of scope

Lean work, SPEC changes, a list-decoding back end, multi-threaded tuning, and any claim of
"faster than Flock" outside the measured rows.
