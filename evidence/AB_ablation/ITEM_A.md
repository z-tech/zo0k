# Item A: controlled ablation (two domains / prime only / binary only), study and plan

Study only. Nothing outside `evidence/AB_ablation/` was written. Sibling repos were read only. One built binary was run, with its output in the session scratchpad (see section 2). SPEC, Lean targets and `Bizook/Scaffold/tasks.json` are untouched. Date 2026-11-22.

Naming. In the front end, domain **H** is the binary field GF(2^128) (hashing, windows, attributes) and domain **A** is the arithmetic field F_q^6 (`pq_mdoc65.h:6-15`, `circuit.txt:30,215`). The brief used the opposite letters. This note uses the front end's letters.

## Summary

1. **The front end does not place groups across domains.** Its planner chooses only the target within one domain: circuit, batch or quadratic triples (`gordiehowe/compiler/placement.h:4-33,179`). Domain assignment is written by hand in the statement source. `pq_mdoc65.h:751-752` declares `H` and `A`, and every cell is created as `H.priv(...)` or `A.priv(...)`. The two domains are joined by a MAC (`pq_mdoc65.h:641-656`).
   - Configuration 1 (two domains) is exactly what exists. The existing complete credential, 476.5 ms and 313.9 KB (`zook_fast/RESULTS.md:3-4`), is the baseline.
2. **Configurations 2 and 3 need new gadgets, not a re-labelling.**
   - Prime only needs odd-characteristic Keccak and SHA-256. `keccak_round` uses `+` as XOR (`keccak.h:105-117`). `Sha256Batch` has `static_assert(F::kCharacteristicTwo && F::kSubFieldBits == 16)` (`sha256.h:226`).
   - Binary only has no Boolean mod-q multiplier. `assert_mod` needs the interval span below the characteristic (`mod.h:11-19`), which is 2 in characteristic 2. I found no integer-multiplier gadget in `lib/`, `ops/` or `compiler/conv.h`.
3. **A modelled figure is available before proving, but only after the statement compiles.** The compile report prints per-group modelled costs and the frontend's own round-by-round soundness bits. It is not available for configurations 2 and 3 until their gadgets exist.
   - **Run:** I ran the existing binary in scratch (compile 13.2 s). The report is byte-identical to `circuit.txt`.
   - **Caveat:** the rates behind the figures come from the upstream Ligero backend on a 128-core EPYC (`lib/params/placement_rates_measured.h:3-7`). They are not bizook3/zook on the M1, and there is no summed total. They say which target a group prefers, not how long bizook3/zook will take.
4. **Recommendation: build partially.** Do not build full configurations 2 and 3 now.
   - Build per-unit micro-ablations through the same front end and backends (odd-characteristic Keccak-f and SHA-256 compression in an F_q^6-only system, and a mod-q multiplier and NTT butterfly in a GF(2^128)-only system). Scale to the credential by counted units and label the result an extrapolation.
   - Keep configuration 1 as the measured full-statement row.
5. **The backends are not the proved protocol.** `rust/bizook` (bizook3) and `rust/zook` (`whir`) are old, unproved constructions. Any number from them is "descriptive only" under the RUST_ADAPT plan (`evidence/RUST_ADAPT/PLAN.md:8-9,71-73`). The ablation uses them as the available backends until the r1cs-zk workspace exists.

## 1. Sources read and what they say

| Source | Used for |
|---|---|
| `anonymous_credentials/BACKEND_SELECTION.txt:3-24,34-41` | Stack: C++ GKR/batch/packing frontend plus both Rust backends. 110-bit round-by-round target, no proof of work, not a whole-proof level. |
| `.../phone-bizook-proof-2026-11-19/REPORT.txt:9-26` | Phone: median prove 394.642 ms, 314,588 B, one prover worker, three samples. Statement `mdoc65-age-window-v3-fixed8-gkr-bizook-zook`. A different statement (v3) from the desktop figure. |
| `zkgolf_ml_dsa/Application/zook_fast/RESULTS.md` | Baseline (configuration 1). Per-domain table at lines 36-39. Security accounting at lines 86-123. |
| `.../zook_fast/integration/results/circuit.txt` | Planner output for configuration 1. |
| `.../end_to_end/RESULTS.md` | The older, different-front-end table the paper cites. |
| `rust/bizook/DESIGN.md`, `rust/zook/DESIGN.md` | Backend interfaces and status. |
| GordieHowe source (patched clone `/private/tmp/mldsa-zook-only/lib/gordiehowe`, upstream pin `e873cfd5`) | `placement.h`, `system.h`, `instances.h`, `lib/*.h`, `examples/pq_mdoc65`. |

Source paths under `/private/tmp` are scratch clones made by `integration/patch_frontend.py` and `build.py`. They can disappear on cleanup.

### Where the paper's three numbers come from

`paper/main.tex:308-319` cites 64 ms, 1,955 ms and 473 to 520 ms. They map to `end_to_end/RESULTS.md`:

- **64 ms:** GordieHowe, native q^6 plus binary, narrow profile, 63.760 ms commit plus proof (`RESULTS.md:54`). This is the front end's original Ligero backend, not bizook3/zook.
- **1,955 ms:** Longfellow ML-DSA, native q^6 (`RESULTS.md:57`).
- **473 to 520 ms:** Binius64 (`RESULTS.md:58-59`).

The signature-only statement derives the matrix from the public key (`RESULTS.md:27-30`). The credential statement hides the key and expands the matrix inside the proof, 180 Keccak permutations (`mdoc65/README.md:25`). The credential is where binary hashing matters, so it is the right ablation statement.

### Configuration 1 baseline (measured, existing)

| Quantity | Value | Source |
|---|---|---|
| Prove (witness to serialized proof), median of 5, M1 Pro, 1 thread | 476.5 ms | `RESULTS.md:3-4,24,30` |
| Proof | 313,916 B | `RESULTS.md:26` |
| Domain H (GF(2^128)): commit / prove / bytes | 24.7 ms / 167.9 ms / 168,048 (opening 151,876) | `RESULTS.md:38` |
| Domain A (F_q^6): commit / prove / bytes | 22.1 ms / 242.1 ms / about 139,300 (opening about 126,500) | `RESULTS.md:39` |
| Committed cells | H: 80,724; A: 41,312 | `circuit.txt:32,217`; `bizook/DESIGN.md:70-75` |
| H circuit: committed, subfield coordinates, quad terms, layers | 1,132,072; 1,132,004; 1,970,608; 17 | `circuit.txt:31` |
| A circuit: committed, quad terms | 239,653; 711,483 | `circuit.txt:216` |
| Cross-domain bits equated by the MAC | 205,312 per domain | `circuit.txt:292-293` |
| SHA/Keccak predicate group in H | 6,700 predicates, n = 9,626,176, degree 2 | `circuit.txt:44` |
| Both backends: round-by-round target | 110 bits, no proof of work | `RESULTS.md:3-5,86-97` |
| Frontend weakest own round | about 114 bits (113.917 in H, 123.422 in A) | `RESULTS.md:115-117`; `circuit.txt:36,221` |

Discrepancy to resolve: the committed `results/summary.json` and `benchmark.log` hold a 3-trial run with median full 497.027 ms and 314,844 B (`benchmark.log:21`). `RESULTS.md` quotes 476.5 ms from five trials. My scratch re-run of one warmup trial gave 551.0 ms and 312,572 B (`scratchpad/run1.log`, not a timing sample). Before using any baseline number, re-run `run.py --trials 5` in scratch on an idle machine.

## 2. Can the front end place hashing in one domain and arithmetic in the other without a rewrite?

**Configuration 1: yes, it already does.**
- H gets Keccak, SHA-256, windows and attributes. A gets the signature relations. Crossings are the MAC (`pq_mdoc65.h:656`, plus `device_key_crossing`).
- The adapter dispatches backends by field type, not by system (`zook_binary_adapter.h:22`). GF(2^128) goes to bizook3 and an 18-byte F_q^6 goes to zook. A single-domain system would use one backend with no change to the adapter.

**Configuration 2 (prime only: hashing in F_q^6): front-end plumbing is small, gadgets are the work.**
- *Plumbing.*
  - `FieldSet<SHA256, Fp24_6>` is a new set in `instances.h`. A single-prime-domain set already exists as precedent (`SetP256`, `instances.h:84`).
  - It needs one new `instantiations/*.cc` (about 12 lines each) and a relation variant in which `H` and `A` are one domain.
  - The MAC lowering, the 205,312-bit crossing and `assert_same_bits` disappear in a single domain.
  - Placement rates exist for `Fp24_6` (`placement_rates_measured.h:45-47`), but only the subfield evaluator. There is no bit-sliced rate for Bit groups.
- *Gadgets: new code.*
  - Keccak: theta, chi and iota use `+` as XOR (`keccak.h:105-117`). In odd characteristic XOR is a+b-2ab, and a 5-way theta XOR has degree 5. Intermediates must be committed or the degree must be lowered.
  - SHA-256: char-2 only (`sha256.h:226`). `arith.h` has an odd-characteristic adder form (`arith.h:22-40`), but `sum_generator` and `Sha256Batch` are char-2 only (`arith.h:110`).
  - Several other library files branch on `kCharacteristicTwo` (`windows.h`, `select.h`, `permutation.h`, `table.h`). I did not audit them for odd-characteristic completeness.
- *Cost signal available now, from counts, not from a run.* The 1,132,004 subfield coordinates in H (`circuit.txt:31`) are packed about 14 per 128-bit cell. A packs F_q coordinates 6 per cell (`circuit.txt:223`: 239,616 coordinates in 39,936 words). Hashing in F_q^6 would need at least 1,132,004 / 6, about 188,700 cells, against 80,724 in H. That is about 2.3 times the cells and about 2.6 times the committed bytes at 18 B versus 16 B per cell, before any extra odd-characteristic XOR intermediates. This is arithmetic on planner counts, a lower bound, not a measurement.
- RUST_ADAPT's own unverified estimate says a Keccak permutation costs about 1.47e5 rows in an odd field against 42,560 used Boolean slots in Flock (`PLAN.md:1447`, label U).

**Configuration 3 (binary only: mod-q arithmetic as Boolean circuits): needs a new arm, not a plumbing change.**
- The emulated arm uses `assert_mod` in a Goldilocks extension (`mldsa_emulated.h:1-20`), which needs characteristic above the value spans. That fails in characteristic 2 (`mod.h:11-19`).
- A new Boolean arm needs a 23-bit modular multiplier with Barrett or Montgomery reduction, NTT butterflies, the norm, hint and UseHint checks as bit logic, and a replacement for the A-domain range tables.
- Scale signal: RUST_ADAPT's unverified estimate puts ML-DSA arithmetic at about 2.8e4 mod-q mults times about 2-3e3 Boolean products, about 7e7 rows, against about 1e5 natively (`PLAN.md:1448`, label U). A's committed 41,312 cells and 711,483 quad terms (`circuit.txt:216-217`) are about 2 orders of magnitude smaller. bizook3's own size limit for a single commitment has not been checked here.

**The planner.**
- `compile()` prints modelled costs per group and the frontend's own soundness bits (`benchmark.cc:56` writes `b.c->report()`). These are available after compile (13.2 s in my run), before any proving.
- They are placement figures for one domain, in microseconds of commit plus prove plus verify (`placement_rates.h` comments, `placement.h:171`). The rates are from the upstream Ligero backend on a 128-core EPYC (`placement_rates_measured.h:3-7`, labelled `benchmarks/2026-10-15-rates-v2`, line 44).
- They are not bizook3/zook-calibrated and not M1-calibrated. As a sanity check, the SHA/Keccak group is modelled at 771.674 ms for the field batch (`circuit.txt:44`), while H's measured whole-domain prove is 167.9 ms (`RESULTS.md:38`). Use them to rank targets, not to predict seconds.
- No total is printed. The only line labelled "(modeled)" is the range-table plan for A (`circuit.txt:15`, 67.139 ms).
- For configurations 2 and 3 the report cannot be produced until each one compiles.

**What I ran, read-only.** `fast_mdoc65 1 <scratch>` with one thread:
- Output went to `scratchpad/run1/` and `scratchpad/run1.log`. Nothing was written to any repo.
- The produced `circuit.txt` is byte-identical to `zook_fast/integration/results/circuit.txt` (`cmp`). The plan is deterministic for a given system and profile, as `placement.h:38-42` states.
- The run's timings are not measurements. The machine was not isolated.

## 3. Cost to build each configuration (effort estimates are mine, unverified)

| | C1 two domains | C2 prime only | C3 binary only |
|---|---|---|---|
| Files to touch | none | `instances.h` (set plus SYS/DOM rows); new `instantiations/*.cc` (about 3); `pq_mdoc65.h` (single-domain variant of `pq_mdoc65_relation`, lines 751-872, and the helper templates at 641-700); `pq_mdoc65_builders.h`, `_fixture.h`, `_testing.h` (system type); `keccak.h`, `sha256.h`, `arith.h`; witness host functions; `build.py` (source list and macro) | `instances.h`; new `instantiations/*.cc`; new Boolean ML-DSA arm (an analogue of `mldsa_native.h`/`mldsa_emulated.h`, plus an arm struct next to `FqArm`/`GoldilocksArm` at `pq_mdoc65.h:592,613`); mod-q multiplier and NTT gadgets; range and UseHint in bits; `build.py` |
| Effort | done | about 3-6 engineer-weeks for odd-characteristic Keccak and SHA-256 plus tests and witness code, then planner and parameter checks | about 6-10 engineer-weeks, because the multiplier, NTT, norm, hint and key crossing are all new |
| Risks | n/a | gadget correctness (needs OpenSSL/FIPS-vector cross-checks as the existing arms have). Hashing grows about 2.3 times in cells (section 2) plus extra XOR intermediates. Compile time and memory grow. Frontend soundness terms must be recomputed in the new domain. | Statement size about 2 orders of magnitude over A (U). bizook3 limits are unchecked. Binary-only forfeits the thing the prime backend is good at, by design. Result may exceed memory or proof-size budgets. |
| Security normalization | already at 110 bits round-by-round on both backends | the one backend (zook) is at 110. The frontend's own rounds change with the field. | the one backend (bizook3) is at 110. The unique-decoding query counts are fixed by GF(2^128) (`RESULTS.md:104-110`). |

Signature-only fallback. It shrinks hashing, since the matrix expands from the public key. That makes the C2 penalty smaller and the experiment less informative about hidden-key credentials. The C3 gap (no Boolean mod-q arm) is identical. It does not remove any gadget work, so it is not a cheaper route.

## 4. Recommendation: build partially

1. Treat C1 as a measured baseline, re-run in scratch with the five-trial protocol to settle the 476.5 versus 497.0 ms discrepancy (section 1).
2. Build **micro-ablations** through this front end and these two backends.
   - C2-micro: one Keccak-f, one SHA-256 compression and one XOR-heavy group in a `FieldSet<SHA256, Fp24_6>` system.
   - C3-micro: one mod-q multiplication and one NTT butterfly layer in a `FieldSet<SHA256, GF2_128>` system.
   - For each, report planner output (rows, cells, modelled group costs, soundness bits), then actual prove time and proof bytes at n large enough that fixed costs amortize.
   - Multiply by counted units (180 ExpandA permutations plus the other SHAKE calls and SHA blocks for hashing. Mod-q multiplication count for arithmetic). The counts must be extracted from the compiled system, not from memory.
   - Label the credential-level figures "extrapolated from per-unit measurements, not a full-statement ablation".
3. Build full C2 only if the micro results put it within a factor that matters for the paper's claim. Do not build full C3 unless the micro C3 result is surprisingly cheap.
4. The paper's claim that matters is cost shape, not an exact third number: a prime-only design pays in cells and XOR gates, a binary-only design pays in Boolean mod-q multipliers. Micro-ablations show that directly and cheaply. The `\todo` in `paper/main.tex:319` asks for "one statement"; if the user wants a literal full-statement ablation, C2 is a feasible multi-week job and C3 is a larger one.

## 5. Relation to the planned r1cs-zk RUST_ADAPT workspace

**What exists.**
- Credential backends: `rust/bizook` (bizook3) and `rust/zook` (`whir`). Their interface is a committed vector plus a public linear form, product triples and GF(2^16)/subfield membership (`bizook/DESIGN.md:10-21`; `zook_binary_adapter.h:34-44`).
  - Their protocols are masked-vector code-switching openings with no published proof (`rust/README.md`, intro; `bizook/DESIGN.md:1-8`).
- Planned: a new workspace `rust/r1cs-zk/` with a shared core and two protocol crates (`bizook`, `zook391`) implementing the proved relation, R1CS over the field (`PLAN.md:64-73,80-86`). The old crate is not moved, since the credential build links it by path (`PLAN.md:281-283`).

**They must not diverge into two unrelated implementations. Proposal [PLAN, unverified]:**
- **One lineage, one-way.** The planned core copies bizook3's field, encoder, Merkle and SHA-256 with recorded provenance (`PLAN.md:68-70`). Add a cross-test (field multiply, LCH encode, Merkle leaf with differing domain tags) so the two crates agree on every shared primitive. That ties the credential kernel and the proved Bizook to the same arithmetic.
- **Backend as a swappable parameter of the ablation harness.** The harness should take "binary backend" and "native backend" as inputs. Today they are bizook3 and `whir`. When r1cs-zk Bizook and Zook391 exist, the same three configurations re-run on the proved protocol.
- **Interface mapping, which needs reading r1cs-zk first.** A product triple is one R1CS row. The batched linear claim is one row with a public multiplier. GF(2^16) membership is the 15-cell squaring chain bizook3 already uses (`bizook/DESIGN.md:50-56`). So a GKR-claims-to-R1CS adapter looks plausible. I have not checked row counts against the planned size limit (`PLAN.md:134-139`, `N` up to 2^25 for GF(2^128)).
- **Numbers policy.** The plan withholds existing bizook3 numbers pending the new crate (`PLAN.md:8-9`; B02 section 6, cited by the plan). The ablation's bizook3 numbers should be labelled descriptive only. The rewritten paragraph in `sec:application` should name the backend on every row.

## 6. Outside what is proved

These statements are in none of the Lean targets, and no number here changes that:
- **Prime-field backend** (`rust/zook`, masked zo0k): its masking layer and direct final step are new constructions with an unwritten proof of two steps (`zook/DESIGN.md:3-7`, `RESULTS.md:111-114`).
- **The binary backend as built** (bizook3): a new construction, proof sketch only (`bizook/DESIGN.md:3-8`). It is not the proved Bizook of the paper.
- **The GKR/batch/packing front end.** Its soundness is its own report's, about 114 bits for the weakest phase (`RESULTS.md:115-117`).
- **Cross-domain linking** (the MAC joining H and A). It exists only in C1. Single-domain configurations do not have it. A comparison therefore also changes the linking assumptions, not only the field.
- **Whole-protocol security.** The 110-bit figure is a per-round target with no proof of work, not a whole-proof bound (`BACKEND_SELECTION.txt:34-41`; `RESULTS.md:86-123`).

## 7. Unresolved questions

1. Which baseline is authoritative for C1: 476.5 ms (five trials, `RESULTS.md`) or 497.0 ms (three trials, committed `summary.json`)? Is a clean five-trial re-run in scratch acceptable?
2. Does the user want a literal full-statement C2/C3, or are labelled micro-ablation extrapolations enough for the paper?
3. Are the other odd-characteristic library branches (`windows.h`, `select.h`, `permutation.h`, `table.h`) complete for the credential's windows and selects? I did not audit them.
4. Does bizook3 have a practical size ceiling for C3-scale witnesses? The PLAN's 2^25 limit is for the planned crate, not for bizook3.
5. The front-end planner rates are Ligero/EPYC. Is re-measuring them for bizook3/zook on the M1 in scope? That would make the modelled costs usable.
6. Where the r1cs-zk workspace is created and whether the cross-test of shared primitives (section 5) belongs in RUST_ADAPT or here.
7. The scratch clones under `/private/tmp` (`mldsa-zook-only`, `mldsa-zook-fast`) are the only copy of the patched front end. They should be pinned or archived before any ablation depends on them.
