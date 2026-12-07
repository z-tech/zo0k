# AG skip: certificate run and Step-1 scalar oracle (2026-11-30)

Status: **both obligations done, both PASS.** (1) The AG code certificate (`python3 verify.py`, SageMath 10.8) was run
on the pinned commit: **PASS, equation-level certificate, 116-bit bound.** This settles the certificate part of open
question O2 in [AG_DESIGN.md](AG_DESIGN.md) §4. (2) A standalone reference of the whole new round one (AG_DESIGN.md §3
Step 1) agrees with the definitions on a toy stacked instance with the real layout. It rejects both false witnesses.
The production suffix kernel matches the direct definition on the full-size real layout, using the hook's exact weight code.

Not covered: O1 (C prefix embedding soundness proof), O-ZK, O4 and O5 remain argued or modeled only (see §3). The
119-bit geometric bound is **not** certified and must not be claimed. Nothing here is a timing. The run times below are
measured wall times of validation jobs.

## 1. Certificate verification

**Source.** succinctlabs/AG-skip-Verification-Certificate at commit `84f045a08292b4a3dadc0cbf257f391fe9641fc5`. The local
clone `scratchpad/agrepo/repo` has HEAD at that commit and a clean tree. It was exported with `git archive` (tarball SHA-256
`8754c45a...a64a7`) to the benchmark host at `~/agval/cert`. Input hashes reported by `verify.py` (`.audit/verification.json`):

```
verify.py                                              86ea58b7a7d09000ddeae0f4a72e0da1441c71820d808e51c88996af94ebe861
F2_human_audit/certify.py                              558a7a83feb4ad5b692d69c9b1168fc7d23a2f8ba8b6333cab6b1a183b1fe27b
F2_human_audit/paper_instance.json                     6675f6f74af854a59818e920e4c29bf25bd76415d62ee97525b2a3bb5479055e
F2_human_audit/F2_genus95_candidate_base_evaluator_polynomials.sage     6b3ebdda...cf80
F2_human_audit/F2_genus95_candidate_product_evaluator_polynomials.sage  3bb834b5...681e
F2_human_audit/R_matrix_F2_genus95_candidate.sage      8240089c...f08461
F2_human_audit/check_F2_coordinate_field.sage          4a8b8b1a70e274a29e10fe8f2fbd8f9a05d2b031d29eb8255ef5dfa0147018ea
F2_human_audit/check_F2_product_properties.sage        97d3907824769ccc041dac40f47e7919eb23f7d0a77b191ec130e4bcf738ea33
paper_revision                                         ddfdf4bcca760adad76c4ab83fa0572f2c27d1a2
```

The data files have the same hashes that [AG_STEP0.md](AG_STEP0.md) recorded for the generator inputs of `ag_code_consts.rs`,
so the certified code is the code compiled into `~/zx6-ag`.

**Environment.** The official image `sagemath/sagemath:10.8@sha256:e2e4747b0e1ea8753a9cb5a399314a8b2c25fcefaf69ba85b22ee075829d09ea`.
This is the exact digest that the repository's CI workflow (`.github/workflows/verify.yml`) pins. Image ID `aeef59a8c172`,
3.04 GB, pulled in 66 s. `sage --version`: `SageMath version 10.8, Release Date: 2025-12-18`. The host was c7i.4xlarge
(Xeon Platinum 8488C, Linux 6.18 x86_64). The job ran under the exclusive lock `~/bench-run`, which kept CPU use inside the lock.

**Command** (`logs/ag_validation/run_cert.sh`; it mirrors the CI step: rejection tests, then the full certificate):

```
~/bench-run ~/agval/run_cert.sh
  docker run --rm --user 0:0 --volume ~/agval/cert:/work --workdir /work --env DOT_SAGE=/tmp/sage \
    --entrypoint /bin/bash sagemath/sagemath:10.8@sha256:e2e4747b... \
    -euc "sage --version; sage -python F2_human_audit/test_certificate.py; sage -python verify.py"
```

**Runtime (measured).** 2026-11-30 13:23:52Z to 13:30:40Z, 6 min 48 s wall in total:
- rejection tests: 22.5 s (7 tests, 18.9 s);
- `verify.py`: 6 min 9 s (it reports `elapsed_seconds: 367.45`; 4096 symbolic basis products take about 285 s of that).

The benchmark instance was stopped about 20 minutes after the run ended. The log had already been written, and all the
results come from that log.

**Full output.** [logs/ag_validation/cert_run.log](logs/ag_validation/cert_run.log) is the complete console output.
The certificate's own files are also saved: `cert_verification.log` and `cert_verification.json` (copies of `.audit/`).
The key lines:

```
Ran 7 tests in 18.902s  OK                                  (rejection tests: corrupted inputs rejected)
mode: FULL DETERMINISTIC CERTIFICATE
paper_matrix_rows: 222 / paper_eta: ok / systematic_extension: ok
product_systematicity_and_binary_preservation: ok
block_convolution_symbolic_check: ok (all 222^2 coefficients)
R_rank: 64 / product_evaluator_numerator_rank: 222 / direct_base_evaluator_symbolic_checks: 64
field_degree: 32 / equation_degrees: [7, 12, 13, 12] / delta: 13104 / denominator_degree: 49
raw_norm_bound: 2560 / raw_zero_bound: 83840 / norm_bound: 2248
point_count_lower_bound: 340282366915986703306233086332171714560      (= 2^128 - 2^92, checked by hand)
equation_bound_bits: 116
geometric_119_bit_claim: not checked by this certificate
coordinate_algebra_degree: 32 / full_constant_field_GF2: ok
symbolic_basis_product_checks: 4096 / binary_and_extension_field_smoke_checks: 6
result: PASS: equation-level certificate, 116-bit bound          rc_verify=0, docker rc=0
```

**Claims that passed** (each one is a line of the certificate output):

| Claim | Result |
|---|---|
| R (222 x 64) matches the paper, is systematic (identity prefix) and has rank 64 | passed |
| Product rule `C(u)C(v) = C*(B(Ru,Rv))` as the Hasse block convolution | passed (symbolic, all 222^2 coefficients) |
| Product-systematic and binary-preserving | passed |
| Product evaluator numerators have rank 222 | passed |
| 64 identities for the direct base evaluator | passed |
| 4096 symbolic basis-product identities | passed |
| Coordinate algebra is a degree-32 field with full constant field GF(2) | passed |
| Point count `n >= 2^128 - 2^92` and `norm_bound = 2248` | passed |
| Relative distance `>= 1 - 2248/n > 1 - 2^-116` (equation-level 116-bit bound) | passed (2248/n ≈ 2^-116.87, computed) |
| Seven rejection tests (corrupted inputs, binary-list interface) | passed |

**Failures:** none.

**Not established:** the 119-bit geometric bound. The certificate itself says so, and nothing in this run changes that.

**Consequence for the round error.** The AG round's error is `eps_1 <= 19/2^128 + 2248/n < 2^-116 + 2^-123.7`. The
certificate term (the code distance) is now machine-checked by exact SageMath arithmetic. It is not a proof-assistant
formalization. The rest of O2 still stands: the error has to be inserted into the 100-bit Fiat-Shamir and state-restoration
ledger. `src/ag_ledger.py` already models that with 2^-116 (IDEA_LOG entry 1), as a model, not a proof.

## 2. Step 1: scalar reference of the whole new round one

**Source.** [src/ag_validation/ag_step1.rs](src/ag_validation/ag_step1.rs), an example program in a private copy:
- `~/zx6-agv` is `cp -a ~/zx6-ag` with paths rewritten as SERVER_RULES requires;
- the example sits at `tree/crates/flock-prover/examples/ag_step1.rs`, SHA-256 `26fe83d5...a0c639`.

It uses the production modules unmodified:
- `ag_kernel.rs`: SHA-256 `a9a8a9e1...b3f5`, identical to `~/zx6-ag`;
- `ag_code_consts.rs`: `8d75195d...0e5830`, identical;
- `ag_code.rs`: differs from `~/zx6-ag` only in the path inside one doc comment, which the copy rule rewrote;
- `eqtab` and `ag_pins` are copied verbatim from `qe2e_fe_x86.rs`.

The sampler is the real `ag_code::sample_point`. Its challenge stream is a SplitMix64 generator, not the Fiat-Shamir
transcript. Transcript binding is covered by the full-size `test` mode.

Build: `cargo +1.97.0 build --offline --profile challenge -p flock-prover --example ag_step1`, with `-C target-cpu=native`.

Run: `ag_step1 16`, 16 independent `(r, P)` trials per section, under `~/bench-run` in container `bench`.

**Toy instance.** It uses the real layout with `nb = 3`, so there are `l = 13` variables:
- variable bits: r[0] = lo/hi half, r[1..7] = cell bits 0..5 (the seven AG pins), r[7] = cell bit 6, r[8..11] = block,
  r[11..13] = quarter;
- size: 8192 u64 words per arm, 64 groups of 128 words;
- quarters 0..2: random `a`, `b`, and `c = a AND b`;
- quarter 3 is the dummy: `A = c = 0`, with a public block-uniform `B`.

**Checks.** All of them are computed from the definitions, with eq taken as the 13-fold product `prod (x_t ? r_t : 1 + r_t)`
and no tables:

| ID | Check | Result |
|---|---|---|
| A0 | `eq(pins, j) == X^j / D7` for all 128 j | ok |
| A0 | Own naive `B(Ra, Rb)` (row parities and block convolution) equals `ag_full_product` on 8192 toy words and 2000 random pairs | ok, 0 mismatches |
| A1 | `S_t = sum_x eq(x,r) suffix_t(a(x) x b(x))` (158 cells); prefix `sum_x eq (a&b + c)_s = 0` for all 64 s | ok, 16/16 |
| A2 | Grouped packing `sum_g eq(r[7..],g) V_g / D7` (V_g bit j = word j of the group) equals S | ok, 16/16 |
| A3 | Production `ag_kernel::ag_suffix` (GFNI) on the toy groups with eq weights, times `D7^-1`, equals S | ok, 16/16 |
| A4 | P from the real sampler; `psi`, `phi` from ag_code: `sum_x eq(x,r)[a'(x) b'(x) + c''(x)] == <S, psi_64..221(P)>` | ok, 16/16 |
| A4 | AB claim `cc = <S, psi_suf> + vc == sum_x eq a'b'` | ok, 16/16 |
| A4 | vc the zfront way equals the direct vc (64-bank capture → `e6 = eqtab(r[1..7])` → `bit_weights_c = psi_(v&63) eq(r[0], v>>6)`) | ok, 16/16 |
| A4 | Mask: `run - vsg == <S, psi_suf>` with `skip = S + M` | ok, 16/16 |
| | S nonzero, so the checks are not vacuous | ok, 16/16 |
| B | Flip one bit of `c` in a live quarter (word 226, bit 24): prefix ≠ 0 and the identity **fails** at P | 16/16 |
| B | Flip one bit of `a` in quarter 3 at a `b = 1` position (word 6251, bit 3; live3 = false): prefix ≠ 0 and the identity **fails** at P | 16/16 |
| C | Full-size real layout (`rf` = 6 zeros, 7 pins, 19 random; `lo = eqtab(rz[..9])`, `hi = eqtab(rz[9..])`, `w[g] = lo[g&511]*hi[g>>9]`, ng = 3·2^17, all copied from the zfront hook): `ag_suffix(...)·D7^-1` equals the direct sum of `eq(x,r)` (26-fold product) times the suffix bits | ok |

Details for rows A2/A3 and B:
- A2/A3 is a combined counter: it counts the trials where both A2 and A3 hold.
- In the false-witness rows, S is recomputed honestly from the false witness, and the packing and kernel still agree with
  the direct S in 16/16 trials.

Details for row C:
- Random `a`, `b` fill three slices of 1024 groups: groups [0, 1024) in quarter 0, [185393, 186417) in quarter 1 and
  [392192, 393216) at the end of quarter 2.
- Each slice was checked on its own, and the whole buffer (zeros outside the slices) in one call.

**Output** ([logs/ag_validation/step1-x86.log](logs/ag_validation/step1-x86.log), 2026-11-30T13:53:42Z, Xeon 8488C):
`RESULT ag_step1: PASS`, 7.9 s wall. The full-buffer kernel call took 36.6 ms with unpinned threads inside a validation
job. That is not a timing.

**Independent local replay.** [logs/ag_validation/step1-local-arm.log](logs/ag_validation/step1-local-arm.log) reran
parts A and B on Apple arm64. It used a stub `flock_core` with a separate software GHASH multiply and inverse, and the
scalar `ag_suffix_ref` in place of the GFNI kernel. Sources are in `src/ag_validation/local_stub/`.
- Result: PASS, 16/16 trials.
- It prints the same trial-0 values (`S[0] = 769f0f1f...748e`, `<S,psi_suf> = caff676e...c9b2`) as the x86 run with the
  real `flock_core::F128`, a cross-check of the field arithmetic.
- The x86 example was also type-checked locally for `x86_64-unknown-linux-gnu` before the server run.

**What this covers, and what it does not.**
- Covered: the algebra of the new round one end to end on the real word and group layout and pins:
  - the message S equals its definition;
  - the zero prefix;
  - the X^j/D7 packing;
  - the production kernel and the hook's weight construction;
  - the reduced claim at a real sampler point;
  - the C embedding's vc formula;
  - mask bookkeeping;
  - rejection of two false witnesses.
- Not covered:
  - Flock's own `fold8` capture (the oracle builds the capture from the definition). That code is exercised by the full-size
    `test`, `false` and `sparse-test` PASS runs (IDEA_LOG entry 1).
  - The transcript-driven sampler. Its replay was checked in Step 0.
  - Any soundness or zero-knowledge proof (O1, O-ZK).

## 3. Status of the AG open questions after this note

- **O2:** the certificate part is now **verified** (116-bit equation-level bound, this run). The ledger insertion is modeled
  only (`src/ag_ledger.py`).
- **Step 1:** **done**, PASS.
- **O1, O-ZK, O4, O5:** unchanged; argued or modeled, not proved.

## Files

- `src/ag_validation/ag_step1.rs`: the oracle program.
- `src/ag_validation/local_stub/`: the local stub `flock_core`, the arm kernel stub and the workspace manifest.
- `logs/ag_validation/`: `cert_run.log` (full console output), `cert_verification.{log,json}`, `run_cert.sh`, `step1-x86.log`
  and `step1-local-arm.log`.
- Host: `~/agval/` (certificate tree, logs), `~/zx6-agv` (private copy with the example; `~/zx6-ag` untouched).
