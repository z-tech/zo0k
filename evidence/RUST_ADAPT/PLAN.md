# RUST_ADAPT (version 1.0): plan to adapt the Rust implementation to the proved Bizook construction, reference-test it, and benchmark it against Flock and Zook

Planning task (read-only research plus this written plan). Date 2026-11-21. Lake root `/Users/zitek/Documents/GitHub/bizook`.

**User decision being planned** (relayed by the coordinator):
- the Rust implementation in `rust/bizook` (crate `bizook3`) is to be **adapted** to the proved protocol and re-measured;
- the paper needs benchmarks against **Flock** and against **Zook** that state which systems are zero-knowledge and
  which are not;
- every existing number stays **withheld** until then (B02 §6).

The protocol is called **Bizook** throughout. `bizook3` names only the old crate in `rust/bizook`.

**Version 1.1 (same day), user instruction relayed by the coordinator.**
- `rust/zlock` is **not** a comparison system in the paper. Its masked prover (`flock_prover::zk`) and its hiding
  opening (`pcs::hiding`) are this project's own experiments and stay internal.
- The comparison set is:
  - **Bizook** (ZK, characteristic 2);
  - **upstream Flock** through its ordinary **non-ZK** entry points;
  - **Zook** (ZK, odd characteristic).
- v1.1 therefore:
  - rewrites §0 items 5–8, §7 and §8;
  - adds the public-source check "does upstream Flock have a ZK or hiding mode of its own?" (§7.1.1; answer: **no**);
  - adds a bibliography attribution (§7.8);
  - adds a file-level inventory of the checkout against the public pinned revision (§7.1.2).
- Everything else is unchanged from v1.0.

**Version 1.2 (same day), user input relayed by the coordinator.** It adds:
- §7.9: Flock anchored to the snark.fast leaderboard (D-D); the leaderboard's security configuration read from source;
  exact BLAKE3 constraint counts; the GF(2^128) size limit and memory at the leaderboard's scale;
- §7.10: the user's workloads (D-E) and a per-workload Zook field (D-K);
- §4.12.5: the D-M estimate;
- serial-first measurement (D-F);
- D-L on hold;
- a revised go/no-go list (§8).

**Write discipline.**
- I wrote only under `evidence/RUST_ADAPT/`. No file in `rust/`, any Lean file, the SPEC or `tasks.json` was edited.
- Cargo builds used target directories in the session scratchpad, with `--offline`. The old crate is byte-identical
  before and after (`checks/bizook3_sha256_{before,after}.txt`), and no `target/` directory appeared in it.
- Python ran with `-I -B`, so no bytecode was written.

**Evidence labels.**

| label | meaning |
|---|---|
| **V** | verified by me in this task, by reading source or running a read-only check |
| **A** | from one of two delegated read-only source audits that cite file:line (§7.1, §7.2). Items I re-read myself are marked **V**. |
| **T** | theorem side, integrated Lean, cited by name |
| **U** | unverified |
| **[PLAN]** | a proposal of this document, not a fact |

---

## 0. Bottom line

0. **Flock ZK check: upstream Flock has NO zero-knowledge or hiding mode of its own** (§7.1.1). This is not a user
   decision; the comparison row is "Flock, not ZK".
   - The paper says the system "currently only offers succinctness and not zero-knowledge" (arXiv 2607.27491v1 §1.1).
   - Its evaluation says "The other systems, including Flock, currently do not" support zero-knowledge (§5).
   - The paper's artifact repository (`github.com/succinctlabs/flock`, HEAD `a03beba7…`, 2026-11-20) and the pinned
     challenge checkout's upstream (`Layr-Labs/flock-challenge-multi@5382d65…`) contain no ZK or hiding code.
   - **Residual gap:** the ePrint revision of 2026-09-19 (2026/1329) returned HTTP 403 and was not read. A human
     download of that PDF closes it. If that revision adds a ZK construction, this becomes a user decision.
1. **Build a new crate; do not adapt `bizook3` in place.**
   - Recommended location (v1.1): a Cargo workspace `rust/r1cs-zk/` with a shared core `r1cs-zk-core` and two
     protocol crates: `bizook` (characteristic 2) and `zook391` (our implementation of ePrint 2026/391, odd
     characteristic). Every differing protocol step sits behind an interface (§3, §4.13).
   - Nothing of `bizook3`'s `protocol.rs` survives, because relation, schedule, masks, terminal and verifier all
     change. Its field, encoder, Merkle and SHA-256 code is copied in with recorded provenance and then changed (per-level
     offset, salts).
   - The old crate stays as it is. B02 pins it by content hash, the external credential integration reaches into
     that path, and its 23 tests still pass (re-run today: 23/23, `checks/bizook3_cargo_test.out`). Its numbers stay
     withheld and are at most descriptive-only (B02 §6).
2. **Target: SPEC v3.4 `B^sm[Σ]` with the single v3.4 profile table.**
   - That table is identical to Lean's `V04.table .columnUnion` (`Profiles.smrProfileFb`) at the five sizes the Lean
     covers.
   - Unconditional Lean coverage: `H04.corollary_profile .columnUnion k`, premise-free, at `k ∈ {16, 19, 20, 23, 24}`.
   - The other four sizes (`k ∈ {17, 18, 21, 22}`) are [COMP] only until V04 is extended. The frozen list
     `RS.smrExps` also has to grow before the corollary covers them (§2.3, §5).
3. **Ordered plan (v1.1): one codebase, both protocols** (§4.0). Rough effort for one engineer, all unverified:
   - Bizook side: about 60 engineer-days;
   - Zook side: about 50 more engineer-days (§4.12), **starting with the Z-1 analytic table** (§7.2.2). The Zook
     implementation's counters must reproduce that table;
   - shared-core refactoring and equal engineering for both sides: about 10;
   - total about 120 engineer-days, or about 3 calendar months with two engineers;
   - in parallel, 1–3 weeks of Lean for the explicit GF(2^128) basis (D33, §5).
4. **Reference tests: four tiers** (§6).
   - **T0:** counters and profile numbers. They come from Lean's computable counters, the SPEC generators and this
     task's `checks/profile_numbers.py`, which already reproduces every SPEC v3.4 number at all nine sizes.
   - **T1:** transcript vectors from two independent Python models over GF(2^8)/GF(16). One is G03's `SMdp`, the other
     the reviewer's `sm_model.py`.
   - **T2:** property tests. These cover completeness; extractor agreement with the brute-force analysis decoder; the
     per-sample identity `view = simOf(ρ, obs)` (Lean `P04.view_eq_simOf`); exact view laws by exhaustive enumeration
     over GF(16)/GF(2^8) (G03's `law` method); and negative controls.
   - **T3 (optional):** Lean-executed vectors through a computable twin of `rsFam` on a tiny computable field.
   - Then a B02-style correspondence re-audit (B03).
5. **Flock (prior work: Bünz, Rothblum, Wang; arXiv 2607.27491 = ePrint 2026/1329; artifact
   `github.com/succinctlabs/flock`; §7.8).**
   - Relation: **Boolean** block-diagonal R1CS over GF(2) with `C = I`, witness bits packed 128 to a cell (**V**).
   - **Not ZK**, by the authors' own statement (§7.1.1).
   - It cannot prove field-valued GF(2^128) R1CS (**A**). Native Ligerito configs exist only for `m = 22..35` (**V**).
   - The local checkout `rust/zlock` is upstream `Layr-Labs/flock-challenge-multi@5382d65` (a Flock benchmark-challenge
     repository, not the paper artifact) plus 19 local-only files and 8 modified files (§7.1.2, **V** by blob hash).
   - Only the ordinary non-ZK entry points are benchmarked (§7.1.3). **zlock's ZK and hiding code and results never
     appear in the paper.**
6. **Zook.**
   - The paper (ePrint 2026/391, Feb 25 text) reports **no implementation and no benchmarks** (**V**, by search of the
     extract).
   - `rust/zook` (crate `whir`) does **not** implement the paper's protocol (**A**, with key lines **V**). It is
     WHIR-derived. Its benchmarked entry point is a linear-form opening run in WHIR's **non-ZK** `Mode::Standard`, plus
     this repo's own masking layer (ZK unproved), over `F_q` (q = 8,380,417) with `F_q^6` challenges.
   - There is **no R1CS reduction** in the crate: Zook's Constr. 11.4 is absent.
   - Zook's ZK needs `char F ≠ 2`, so a fair comparison uses an odd-characteristic field and an R1CS of the same shape,
     **not** the same statement.
   - **User decision D-C = Z-2 (v1.1): we implement Zook ourselves.**
     - The implementation is Construction 11.4 composed with the iterated ZK code-switching IOPP (Thm 10.2: Constr.
       6.3 + Constr. 9.7, base case Constr. 7.2), over an odd-characteristic field, at parameters the paper's
       theorems support.
     - It is labelled "our implementation of ePrint 2026/391, not reviewed by its authors" (§4.12).
     - The Feb 25 text is enough to implement every step. It leaves the concrete parameters and five points open,
       and has two known errata in Constr. 6.3 that the repo's own Lean model already flags (§4.12.3).
     - No Lean theorem covers the Zook side (§6.7).
7. **The old comparison harnesses are unusable for the paper.** `rust/comparisons` and `rust/experiments/zlock-bizook`
   link `bizook3`, which is the withheld old protocol (**A**, linkage **V**). They are also internal zlock experiments.
8. **Comparison rows** (§7.5): Bizook (ZK), Flock (not ZK) and Zook (ZK), each labelled with its field, relation and
   what its security claim rests on.
9. **Go/no-go** (§8).
   - Cheap: the workspace skeleton, the conformance numbers, and Flock runs through its ordinary entry points.
   - Weeks: the R1CS front end, the factored kernel, the reference harness, and the Zook side (Z0–Z7).
   - Research: compiled (Merkle + Fiat–Shamir + hiding) security; pentanomial irreducibility in Lean without
     `native_decide`; the authors' answers on the Zook ambiguities; a proven RS MCA bound for Zook-LD.
   - Thirteen decisions are listed; D-C is decided (Z-2). New in v1.1: D-K (Zook field), D-L (Zook regime) and D-M
     (`ℓ = n0`).
10. **v1.2: leaderboard scale.**
    - The snark.fast instance (2^18 BLAKE3 compressions) is `2^32` Boolean slots in Flock. In Bizook, one GF(2^128)
      element per wire, it is `N = 2^18·15,408 + 1 ≈ 2^31.91`.
    - GF(2^128) SM-R meets 2^-100 only up to **`N = 2^25`** under both ledgers (2^27 under factor 1 alone), computed
      with the SPEC generator. The limit is the fold-round term `15·n_0/|F|`.
    - At the leaderboard's size Bizook would commit ≈ 290 GiB against Flock's ≈ 1 GiB.
    - So the comparison is **1,024 compressions** (Bizook 2^24, Flock `m = 24`) plus a "not comparable at the
      leaderboard scale" row. The leaderboard score is context only.
    - The leaderboard profile, read from source, is **Johnson-regime list decoding at every level, OOD samples at
      levels 1–5 (none at L0), 218 L0 queries and 19 bits of L0 grinding**, each term targeting 100 bits.
11. **v1.2: workloads.**
    - SHA-256 chains and BLAKE3 fit all three systems at ≈500–1,000 compressions.
    - ECDSA-P256 is Zook-only.
    - ML-DSA splits: Keccak hashing goes to Bizook and Flock, mod-`q` arithmetic to Zook.
    - The Zook field is per workload (D-K).

---

## 1. Inputs read, pins, and method

**Theorem and specification side.** All sha256 prefixes are equal to the B01/B02 pins except the SPEC, which is now v3.4.

| object | sha256 prefix | use |
|---|---|---|
| `evidence/G03/SPEC.md` **v3.4 (PROPOSED)** | `35819ee0…` | §2–§7, §12, §13.1, §17, §19 |
| `evidence/B02/B02.md` v1.0 | `d1ae8718…` | D1–D36, IC-1…IC-14 |
| `evidence/B00_draft/B00_DRAFT.md` v0.2 | `281b1297…` | headings and facts; B02 supersedes it |
| `evidence/B01/B01.md` v1.1 | `335d4a93…` | pseudocode P1.1, Lemmas F/S/K/E, cost formulas |
| `evidence/H00/CLOSURE.txt`, `H04/CLOSURE.txt`, `V04/CLOSURE.txt` | `f5012333…`, `2952375c…`, `c976314f…` | statement, slots, premises, `budgetHyp_of_table` |
| `Bizook/Capstone/Work/P00`, `P01`, `M02`, `M03`, `C07`, `R00`, `I04` `.lean` | `302a92f1…`, `ae9b7ec0…`, `79f4a856…`, `63dee42e…`, `5fc1ead8…`, `76fa6ae2…`, `8fbd09ed…` | the algorithms (headers and key definitions read) |
| `Bizook/Capstone/Work/P04.lean`, `P05.lean`, `H04.lean`, `H00.lean`, `V04.lean` | `c368c53f…`, `34d1c92d…`, `f1d6a086…`, `c510f011…`, `a16cabda…` | `view_eq_simOf`, named model |
| `Bizook/Capstone/InterfacesRev2.lean` | `507838dd…` | `Coins`, `RoundKind`, `schedule`, LAY-DP maps, `rsFam`, `RSParams` |
| `Bizook/Capstone/TargetsRev2.lean` rev 7, `TargetsProfiles.lean` | `f892871d…`, `42cdc1a4…` | front leaves, `sigma1`, `sigma2Next`, `switchKernel`, `smrExps`, `gf128Field` |
| `Review/R1CS.lean` | `3599be44…` | `Zook.R1CS.Sat` |
| `evidence/G03/checks/*.py` | (G03's `SHA256SUMS`) | Python reference models, generators |
| Zook paper, Feb 25 2026 | PDF `6a2092b7…` (`evidence/G02/fetch/wayback/`); text extract `evidence/G01/zook-paper/` | contents, char-2 dependence, absence of benchmarks |
| `Bizook/Scaffold/SOURCES.txt` | `a3c7761e…` | Flock arXiv 2607.27491 summary (line 91) |

**Implementation side.**
- `rust/bizook`: every file hash equals B02's `crate_sha256_before.txt` (**V**, `checks/bizook3_sha256_before.txt`).
- Read: `src/code.rs` in full; `field.rs`, `merkle.rs` and `protocol.rs` (structure); `lib.rs`; `Cargo.toml`.
- `rust/zook`, `rust/zlock`, `rust/comparisons` and `rust/experiments/zlock-bizook` went through two delegated
  read-only audits (§7.1, §7.2). I spot-checked their load-bearing lines myself (marked **V** there).

**Method.**
1. Map every IC-n and D-row of B02 to concrete modules and to the Lean definitions they must equal.
2. Re-derive the conformance numbers from the SPEC v3.4 tuples (`checks/profile_numbers.py`).
3. Re-run the SPEC generators read-only (`checks/spec_generator_rerun.txt`: byte-identical outputs).
4. Audit the comparison systems from source.
5. Write the plan.

---

## 2. What the adapted implementation must match

### 2.1 Statement and algorithms (T)

- **Relation.** `Zook.R1CS.Sat`: square R1CS, `(A z) ∘ (B z) = C z` with `z = (x, w)`, `x ∈ F^p` public and
  `w ∈ F^q` field-valued (`Review/R1CS.lean:16–24`).
  - It is given by a `SparseIndex` of `(row, col, value)` triples per matrix, with rows and columns in `Fin p ⊕ Fin q`
    (`InterfacesRev2.lean:60–73`).
  - There is **no implicit constant-1 wire**. A circuit that needs constants must take `x_0 = 1` as a public input, and
    the application checks that.
- **Model and theorem.** `P05.bizookModel128` at `V04.rsParams .columnUnion k hk`. `H04.corollary_profile .columnUnion
  k hk idx` gives three things:
  - `capstoneFor`;
  - the named extractor `EB (rsFam β) (C07.decColRS P)`;
  - the named simulator `M03.simOf …`, with privacy error 0.

  Axioms are the standard three. Unconditional at `k ∈ RS.smrExps = [16, 19, 20, 23, 24]` (`TargetsRev2.lean:2164`).
- **Algorithms the Rust must compute** (B01 maps each to its efficient pseudocode).

  | Rust piece | Lean function it must equal | equality proved as |
  |---|---|---|
  | honest prover | `P00.prover b cs` | B01 Lemmas F, S; C00 FFT |
  | verifier | `P01.verifier b cs` = `readThenDecide (M02.readList ρ) (decisionCore …)` | B01 Lemma K, **paper** |
  | extractor | `G06R2.EB` with `C07.decColRS` | Berlekamp–Welch; Lean `I04.agree_rs` |
  | simulator | `M03.simOf (P01.verifier) (M02.psi) M02.canon` | Lean `P04.view_eq_simOf` |

- **Code.** `rsFam β n K x i = basis(β, log₂ n, i)(domN β (log₂ n) x)`, with `domN β d x = β_d + Σ_{j<d} bit_j(x)·β_j`
  (`InterfacesRev2.lean:639–643`).
- **Field in the corollary.** `Field128 = GaloisField 2 128`, `β = gf128Basis := Module.finBasisOfFinrankEq …`:
  noncomputable and unspecified (`TargetsProfiles.lean:154–160`). This is D33.

### 2.2 Profiles to implement (p = 64, `N = 2^k`, `q = 2^k − 64`, `ℓ = k`)

- Shapes per level `(μ, m, B, κ, C, K, d, rad, t)` and `W2` = `(κ2, K2, d2, rad2, t2)` are SPEC v3.4 §13.1.
- `N1 = q + 3ℓ + 1`, `B_0 = 2^{k−4}`, `n_0 = 2^{k−2}` (SM-R).
- `C_0 = 0` for `k ≤ 21` and `C_0 = 1` for `k ∈ {22, 23, 24}`.
- Every number below was recomputed from the tuples by `checks/profile_numbers.py` and equals SPEC v3.4 (**V**:
  `ALL MATCH SPEC`). The formulas are SPEC §12.2 and B01 §4.

| k | `λ_q` | S | `μ_s` | `N1` | rounds | reads ≤ | explicit | oracle cells | `N_S` / `K2` | prover coins | verifier field + index challenges | Merkle trees | opened salts | Lean status |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 16 | 101 | 2 | 4,4 | 65,521 | 31 | 5,637 | 622 | 299,008 | 403 / 151 | 5,376 | 196 + 416 | 5 | 680 | **T** (V04/H04) |
| 17 | 102 | 3 | 4,4,1 | 131,060 | 34 | 5,911 | 703 | 598,016 | 472 / 158 | 5,642 | 329 + 557 | 6 | 832 | [COMP]; V04 ext. pending |
| 18 | 102 | 3 | 4,4,3 | 262,135 | 37 | 6,375 | 522 | 1,200,128 | 273 / 169 | 6,144 | 330 + 536 | 6 | 793 | [COMP]; pending |
| 19 | 102 | 3 | 4,4,4 | 524,282 | 39 | 7,312 | 522 | 2,396,160 | 262 / 175 | 7,084 | 330 + 533 | 6 | 790 | **T** |
| 20 | 102 | 3 | 4,4,4 | 1,048,573 | 40 | 7,678 | 666 | 4,755,456 | 403 / 175 | 7,420 | 331 + 546 | 6 | 817 | **T** |
| 21 | 102 | 4 | 4,4,4,1 | 2,097,152 | 43 | 7,932 | 746 | 9,510,912 | 472 / 181 | 7,668 | 464 + 685 | 7 | 965 | [COMP]; pending |
| 22 | 102 | 4 | 4,4,4,3 | 4,194,307 | 46 | 8,353 | 536 | 19,025,920 | 272 / 164 | 8,113 | 465 + 657 | 7 | 912 | [COMP]; pending |
| 23 | 102 | 4 | 4,4,4,4 | 8,388,614 | 48 | 9,288 | 534 | 38,047,744 | 262 / 167 | 9,048 | 465 + 654 | 7 | 909 | **T** |
| 24 | 103 | 4 | 4,4,4,4 | 16,777,225 | 49 | 9,757 | 681 | 76,058,624 | 405 / 168 | 9,484 | 470 + 674 | 7 | 946 | **T** (`smr24fb`) |

How some columns are counted:
- **Merkle trees:** `S + 3`, one each for `W1`, `W2`, `O_1…O_{S−1}`, `G_a` and `G2`.
- **Opened salts:** `Σ_s t_s + t_{S−1} + 2t2`, with repeats counted.
- **Field challenges:** `2ℓ + 4 + Σμ_s + Σ_{s<S−1} t_s`.
- **Index challenges:** `Σ_s t_s + t2`.

### 2.3 Discrepancies to carry into the implementation

1. **9,654 is not the published 2^24 profile.** 9,654 is the factor-1 row `smr24` (`λ_q = 102`). SPEC v3.4 publishes
   `smr24fb` (`λ_q = 103`, 9,757 reads), which fails nothing under either ledger.
   - Lean proves both: `v04profile_factor1` on `smrProfile`, and `v04profile_columnUnion` on `smrProfileFb`.
   - The implementation should benchmark the **columnUnion** table (= v3.4) and cite `H04.corollary_profile
     .columnUnion`.
   - It should still carry the factor-1 table as test data, because both are Lean objects.
2. **The four new sizes need more than V04.**
   - `RS.smrExps` is the frozen list `[16, 19, 20, 23, 24]`. After V04 is extended to the v3.4 rule, the
     premise-free corollary at 2^17/2^18/2^21/2^22 needs either a new frozen exponent list or a separate per-size
     instantiation.
   - The separate route would be `H04.target .columnUnion` with `budgetHyp` from a V04-style `decide`. This is
     coordinator work.
3. **B01's op counts cover only 2^16, 2^20 and `smr24`.** They have to be re-pinned to v3.4 before they can be used as
   instrumentation targets at the other sizes (§6.5; SPEC §19.4).

---

## 3. Crate decision and module layout [PLAN]

**Decision (v1.1): a new Cargo workspace that instantiates both protocols from one codebase.**
- Directory `rust/r1cs-zk/`, `publish = false` everywhere. Members:
  - `core/` (`r1cs-zk-core`): fields, codes, sumcheck and fold engines, R1CS front end, Merkle, transcript,
    schedule/counters, op counting, benchmark harness;
  - `bizook/` (`bizook`): the characteristic-2 instance;
  - `zook391/` (`zook391`): our implementation of ePrint 2026/391.
- The name `zook391` avoids any confusion with `rust/zook`, which is the crate `whir` and is **not** the paper's
  protocol (§7.2).
- Dependencies: `sha2` (offline-cached, **V**), optional `rayon`. Dev-dependencies: `serde_json`, `proptest` (both
  cached, **V**).
- v1.0's single-crate layout `rust/bizook-sm/` is superseded. Its module list is kept below, redistributed between
  core and protocol crates.

Reasons:
1. **Reproducibility.** B02 pins `rust/bizook` by content hash, and its tests and logs must stay reproducible for the
   "descriptive-only" appendix.
2. **External coupling.** The external credential build (`zkgolf…/integration/build.py`) reaches into `rust/bizook`
   (`rust/README.md`).
3. **Nothing to adapt.** Every protocol-level part of `bizook3` changes (B02 §5), so in-place adaptation would amount to
   deleting `protocol.rs`.
4. **Naming.** The user's rule: the protocol is "bizook".

Moving the old crate (for example to `rust/legacy/bizook3`) is **not** recommended, since it breaks pins and the
external build path.

**Workspace layout** (v1.1; Lean names in brackets; `[Z: …]` = Zook paper reference, Feb 25 text):

```
rust/r1cs-zk/
  Cargo.toml                       workspace; features per crate: parallel (rayon), reference, opcount, small-fields
  PROVENANCE.md                    copied files with their bizook3 sha256 and every change made
  core/src/field/{mod.rs           trait Field (Copy+Eq+Add+Mul+inv+bytes, CHAR, BITS, sample_uniform)
                  gf128.rs         from bizook3 field.rs (pentanomial, LE bits, NEON/PCLMUL)            [Bizook]
                  gl2.rs           odd field for Zook (decision D-K; e.g. F_{p^2}, p = 2^64−2^32+1)     [Zook]
                  small.rs         GF(2^4), GF(2^8) (G03 moduli); F_97, F_5, F_7 (Zook law tests, Lean vectors)
                  counted.rs}      Counted<F>: M/A/I counts
  core/src/code/{mod.rs            trait ZkCode<F>: Enc(msg, rand), generator rows G#/G$ at a point, domain size,
                                   dimension, interleaving                                [Bizook: rsFam; Z: Def 3.16–3.17]
                 additive_rs.rs    novel basis on β_d + span(β_<d), LCH14 FFT, pads as rand.   [Bizook; C00, IC-8]
                 mult_rs.rs}       monomial RS on a 2-power multiplicative coset, NTT, Enc = f̂ + X^ℓ·r̂  [Z: Lemma 9.5]
  core/src/r1cs/{index.rs, mle.rs, gen.rs}   sparse R1CS, eq/row tables, Lemma S row combos, workload generators (shared)
  core/src/sumcheck/{engine.rs     generic round driver: table folding (Lemma F style), round polynomial from tables,
                                   pluggable MaskContribution, message codec (compressed vs full poly)
                     fold.rs}      interleaved-column fold engine (top-bit-first), Fold(f, γ)        [SPEC §5; Z: Def 3.24]
  core/src/switch/{claims.rs       batched generator-row claims: Σ ζ_q·G[x_q,·] on message (and randomness) [both]
                   kernel_dense.rs}  dense kernel (reference)                                         [R00.stageIn]
  core/src/schedule.rs             Schedule = list of RoundKind; cells, challenges, queries per round; counters
  core/src/compiled/{merkle.rs (salted leaves, one tree per oracle), transcript.rs (FS, exact samplers incl.
                     F∖{0,1}), proof.rs (serialization, proof_len), harness.rs (JSON bench records, §7.6)}
  core/src/rng.rs                  OS seed + SHA-256 DRBG; seeded test RNG
  bizook/src/{params/ (v3.4 table, rule, counts)  [InterfacesRev2, V04]
              coins.rs, layout.rs (LAY-DP)        [Coins, placeLevel0/placeNext/wpart]
              masks.rs  SuffixSelectorMask (front), SumZeroDeg2FoldMask (coins in W2)  [SPEC §4–§5; frontMask, Mstage]
              close.rs  HiddenProductGadget (W2: ρ1, ρ2, π, σ; λ; T, U; η)              [SPEC §4]
              switch.rs UniqueDecodingCarrySwitch (fresh pads, carried region, no OOD)   [SPEC §5; switchKernel]
              terminal.rs, prover.rs, verifier.rs, kernel_factored.rs (Lemma K)          [P00, P01, B01 §6.3]
              reference/{extract.rs, simulate.rs, view.rs}}                              [EB/C07, M03/M02, P04]
  zook391/src/{params/ (Z-1 generator mirror; Thm 10.2 schedule)  [Z: Thm 10.2, Thm 11.3]
               masks.rs  SumOfUnivariatesMask (outer ξ_j oracles; per-sumcheck s_j oracle)  [Z: Constr 11.4 st.4,6,7; Constr 6.3]
               close.rs  RevealMaskedValues (inner ξ̄_{M,i} oracles, v_A, v_B, v_C, u_M, ze(ρ)=(1,ρ,ρ²))  [Z: Constr 11.4 st.1,8,9]
               switch.rs OodPrivateZeSwitch (g = Enc_{C'}(f, r'), s = Enc_Czk((r, s̃)), ρ_ood, y, t queries, ze(ρ))  [Z: Constr 9.7, Lemma 9.3]
               terminal.rs  BaseCase (g, s_1..s_n, µ', γ, f*, r*, ξ*, spot checks)    [Z: Constr 7.2]
               prover.rs, verifier.rs, reference/simulate.rs}                          [Z: Thm 11.3 proof sketch, Lemma 6.4, 7.3, 9.8]
  */tests/                         T0–T2 (§6) and Zook tests (§6.7); vectors/ from evidence-side generators
  */examples/bench.rs              IC-14 harness, one JSON record per trial (§7.6)
```

**Interfaces for the steps that differ** (trait sketch [PLAN]; the protocol crates implement them, the core drives
them):
- `ZeroCheckMask`: `SuffixSelector` (Bizook; coins inside `W1`; compressed `(c0, c2, c3)`) or `SumOfUnivariates`
  (Zook; outer-mask oracles; full `ĥ_j`; revealed `µ̃_j`).
- `ProductClose`: `HiddenProductGadget` (Bizook `W2`) or `RevealMaskedValues` (Zook inner masks, `v_M`, joint
  constraint).
- `FoldMask`: `SumZeroDeg2InAux` (Bizook) or `ZkEncodedMaskOracle` (Zook Constr. 6.3).
- `CodeSwitch`: `UniqueDecodingCarry` (Bizook) or `OodPrivateZe` (Zook Constr. 9.7).
- `MaskOracleLayout`: per-level pads plus one `W2`, versus accumulating `C_zk` mask oracles.
- `Terminal`: one Constr.-7.2-shaped implementation parameterised by the list of mask oracles it blinds.

**Shared code:** fields and codes, the R1CS front end (index, row tables, zero-check tables), the sumcheck and fold
engines, batched generator-row switch claims, Merkle, transcript, schedule counters, serialization and harness.

**Equal-engineering rules** (strawman guard) [PLAN]:
1. Every optimisation in `core` serves both protocols. Protocol-specific hot paths get comparable effort, logged in
   `PROVENANCE.md`.
2. Field arithmetic for both fields is optimised to a comparable level and micro-benchmarked side by side: one
   multiplication, one NTT/FFT butterfly, one hash leaf.
3. The same Merkle and transcript hash, salt policy, parallelism policy and build flags apply to both.
4. No parameter is tuned for one side without stating the analogous choice for the other.
5. A reviewer who did not write the code checks the Zook side against the paper (§6.7).

**Two layers, kept separate.** This mirrors the Lean.
- The **IOP core** (`iop/`) takes explicit coins and explicit challenges. Its outputs are the prover strings of every
  round, the read list and the decision.
- The **compiler** (`compiled/`) adds Merkle and Fiat–Shamir.

Every conformance test runs at the IOP level, where the Lean objects live. The compiled layer is tested on its own
(binding, salts, serialization).

---

## 4. Ordered implementation plan

### 4.0 Phases

Effort is in engineer-days for one engineer who knows the codebase.

| phase | changes | deliverable and exit test | effort | main risk |
|---|---|---|---|---|
| P0 | decisions D-A, D-B, D-J (§8); skeleton; provenance copy of `field.rs`, `code.rs`, `merkle.rs`, `sha.rs` | crate builds offline; field KATs equal `bizook3` on random inputs | 2 | none |
| P1 | IC-5 (data), IC-7 (parameters), D35 | `params/` reproduces §2.2 exactly at nine sizes; `rule.rs` reproduces SPEC §13.1 and `g03_admissible_sweep` (integer `TOK`) | 4 | transcription error; mitigated by two generators |
| P2 | IC-8 (D32), field part of IC-11 | per-level offset encoder; `Enc` = direct `rsFam` evaluation on samples; small fields | 3 | twiddle offsets |
| P3 | IC-1, IC-2, IC-3, IC-4, IC-5 (switch / reshape), IC-6, IC-13; dense reference verifier | IOP core complete with the **dense** kernel; completeness at tiny shapes and at 2^16; T1 vectors agree | 22 | front-end conventions (LSB cube, coin order) |
| P4 | IC-9 | factored kernel equals dense kernel on every switch and terminal (SM11 analogue) at all nine shapes; `V_pf` instrumented | 7 | Lemma K details at `μ_s < 4` |
| P5 | extractor, simulator (reference) | T2: agreement with `decSpec`; `view = simOf(ρ, obs)`; exact laws | 6 | BW cost (tiny shapes only) |
| P6 | IC-10, IC-12 | salted Merkle per oracle, Fiat–Shamir, serialization, `proof_len` equals BD-3 | 6 | serialization/canonicity bugs |
| P7 | IC-11 (complete), B03 re-audit, IC-14 | conformance report; measurements under §7.6 | 10 | none new |

**Zook side (v1.1; D-C = Z-2).** Z0 comes **first**. Z1 onward can run in parallel with P3–P6 once the core
interfaces of §3 are fixed.

| phase | work | deliverable and exit test | effort | main risk |
|---|---|---|---|---|
| Z0 | **Z-1 analytic table** (§7.2.2); decisions D-K, D-L, D-M (§8) | exact-rational generator `zook_params.py` (future, under `evidence/RUST_ADAPT/`): Thm 11.3 + Thm 10.2 counts, RBR error ledger, least query counts at `Σ ≤ 2^-100`, `N = 2^16..2^24` | 7–10 | the MCA bound to use in the list-decoding regime (§4.12.3) |
| Z1 | odd field and multiplicative RS ZK code (`gl2.rs`, `mult_rs.rs`); core refactor into interfaces | field and NTT KATs; `Enc = f̂ + X^ℓ·r̂` = direct evaluation; Prop. 3.19 ZK at small sizes | 6 | NTT performance parity with the additive FFT |
| Z2 | Constr. 6.3 sumcheck with mask oracles, on the shared engine | reproduces the Lean `#guard` vectors of `Zook/Tests/SumcheckVectors.lean` (F_97, `MaskWeights.fixed`) | 4 | the paper's mask-weight erratum (§4.12.3) |
| Z3 | Constr. 11.4 R1CS IOR | completeness; exact message counts of Thm 11.3 | 9 | `ℓ = n0` padding (D-M) |
| Z4 | Constr. 9.7 code switch (OOD, private zero-evader of Lemma 9.3) | completeness; Thm 9.6 counts; OOD answers' law (Lemma 9.8) at small fields | 6 | sampling from `M_{t,r}` |
| Z5 | Constr. 7.2 base case; Thm 10.2 composition schedule; verifier | end-to-end completeness; **all counters equal Z-1** at nine sizes | 7 | schedule ambiguity (round merging) |
| Z6 | reference simulator, law tests, tamper tests, independent Python model (§6.7) | §6.7 passes; errata log | 8 | – |
| Z7 | compiled layer (shared), measurement | same harness as Bizook | 3 | – |

Total ≈ 60 engineer-days on the Bizook side, ≈ 50 on the Zook side (Z0–Z7), and ≈ 10 for shared refactoring and
equal-engineering work. About 120 engineer-days in all; every figure is an unverified estimate. The Lean work of §5
runs in parallel.

### 4.1 Field and explicit basis (D18, D33; IC-11 part 1)

- **Representation.** Keep `bizook3`'s `F128`, i.e. `GF(2)[x]/(x^128 + x^7 + x^2 + x + 1)`, bit `i` the coefficient of
  `x^i`, 16 little-endian bytes (`field.rs:1–4`, **V**).
  - Production multiplication: carry-less (NEON PMULL; PCLMUL on x86).
  - `mul_portable` stays the reference for KATs.
- **Explicit computable β.** `β_j := x^j`, i.e. `F128(1 << j)`, for `j < 128`.
  - Level-`d` domain: `point_d(i) = F128((1 << d) ^ i)`, that is `β_d + Σ bit_j(i)·β_j`.
  - The largest `d` used is 22 (level 0 at 2^24). Normalizers `W_j(β_j) ≠ 0` are needed for `j ≤ 22`.
  - `bizook3` already computes `W_j(x^j)` and asserts it is invertible for `j < 26` (`code.rs:29–46`, **V**). Keep
    that, plus a KAT table of `W_j(β_j)`.
- **What Lean proves about β today (T).**
  - `H04.target mode` and `H04.corollary_bizookModel128` hold for **every** `P : RSParams Field128 p q` whose `budgetHyp`
    holds. β enters only through `P.field.β` and the premise `BetaIndependent 128 β`; O1 normalizers then follow from
    `F04.rs_normalizers`.
  - `V04.budgetHyp128` holds for every `RSParams Field128 64 (2^k−64)` with `shape = V04.table mode k`, **whatever β
    is**.
  - `V04.budgetHyp_of_table` holds for **any** finite characteristic-2 field `F` with `2^128 ≤ |F|`.
  - So the security layer is β-generic. Only the published corollary is stated at the noncomputable `gf128Basis`.
- **What is missing for β_j = x^j (Lean work, §5):**
  1. an object of type `RSParams F 64 (2^k−64)` whose `β` is literally `x^j`;
  2. `BetaIndependent 128 (fun j => x^j)`, which needs `x` to have degree-128 minimal polynomial, i.e. the
     **irreducibility of the pentanomial** over `ZMod 2`.

  Until that exists, the Rust instance is "the theorem at an unspecified basis plus a standard fact (pentanomial
  irreducible, NIST GCM)". That is acceptable for benchmarks if stated, and not acceptable for a "Lean-covered
  instance" claim.
- **Tests.**
  - Field axioms on random triples.
  - `mul` equals `mul_portable`.
  - `x^128 = x^7 + x^2 + x + 1`.
  - `a^(2^128) = a`.
  - Inverse round trips.
  - KATs against an independent Python big-integer implementation of the pentanomial field (T1 generator).

### 4.2 Codes with per-level offsets (D32; IC-8)

- **Change.** `point(i) = F128((1<<64) ^ i)` at every length (`code.rs:15–19`, **V**) becomes `point_d(i)`, with offset
  `β_d = x^d` at a length-`2^d` code.
- **Twiddles.** Twiddles are cached by `(log, offset)`. The `bizook3` cache key is `log` only, and its offset is
  `what(point(0), log)` (`code.rs:66–96`, **V**).
- `basis_values` and `what` are offset-free and unchanged. Point evaluations in the verifier and simulator use
  `point_d` for the level's `d`.
- Recommended over the Spec-side alternative of generalising `rsFam` to any offset `a ∉ span(β_<d)`: the Lean already
  uses `β_d`, so no Lean change is needed.
- **Privacy note (INV-7).** The offset `x^d ∉ span(x^0..x^{d−1})`, so PAD(s) applies. Linear domains are a
  **negative control** that must fail the law test (§6.4).
- **Tests.**
  - `encode` equals direct `Σ c_i·basis(i)(point_d(x))` at every `d ≤ 22`.
  - The transposed encoder equals the point-by-point sum.
  - `basis(2^r + i) = Ŵ_r·basis(i)` (`basis_block_factor`).
  - `basis(B_s)` is nonzero on the affine domain.

### 4.3 Parameters and schedule (IC-5 data part, IC-7, D9, D10, D21, D35)

- **`params/table.rs`.** The nine v3.4 rows (§2.2) and the five V04 factor-1 rows (`smrProfile`), as literal
  `Shape` data, with the source file hash in a comment.
  - **No `f64`** anywhere.
  - No `BZ3_SEC`-style override. A profile is selected by `(k, table)` only.
- **`params/rule.rs`.** Integer transcription of the v3.4 rule:
  - `TOK n rad λ t := (n−rad)^t·2^λ ≤ n^t`, in big integers or `u128` with a checked bound;
  - least-`t` search;
  - the `κ = t` fixed point;
  - per-level largest `μ_s ∈ {4..1}` with `κ_s ≤ B_s`;
  - stop at `K_s ≤ 512`.

  It is **only** a test oracle against `table.rs` and `g03_admissible_sweep.out`, never used at runtime.
- **`params/counts.rs`.** Mirrors of `schedule`, `roundKind`, `len`, `queriesOf`, `readBound`, `oracleCells` and
  `coinDim` (InterfacesRev2 §6, §7, §10).
- **Acceptance.** Every §2.2 column is reproduced at all nine sizes, and the five T sizes match V04's `cost_table`
  (`readBound_table`, CLOSURE §7).

### 4.4 R1CS front end (IC-1, IC-2, IC-13; D1, D2, D3, D20, D26, D34)

**Statement interface.** [PLAN]

```
SparseIndex { A, B, C: Vec<(row: u32, col: Col, val: F128)> }   Col = Pub(u32 < p) | Wit(u32 < q)
Prepared::new(profile: ProfileId, idx: &SparseIndex) -> Prepared  // CSR/CSC, twiddles, idx digest, V_set constants
prove(&Prepared, x: &[F128; p], w: &[F128; q], rng) -> Proof      // commits W1 INSIDE prove, after binding (x, digest, profile)
verify(&Prepared, x, &Proof) -> bool
```

- **No separate commit-then-choose-statement API** (IC-2, D2). Product triples and GF(2^16) membership are not part of
  the benchmarked API (IC-13). If wanted, they are expressed as R1CS rows.
- **Index conventions (T).**
  - Square: `p + q` rows and `p + q` columns.
  - Padded to `2^ℓ`, `ℓ = clog₂(p+q)`, with zero rows.
  - Columns: public `j ↦ j`, private `k ↦ n_x + k` (`F03.colIndex`).
  - Cube index **LSB-first**: row `r` ↔ bits `r_i = (r >> i) & 1` (`F03.cubeIndex`). Front round `j` binds `X_{j−1}`.
  - At the profiles `N = 2^k` exactly, so there is no row padding.
  - The Rust only needs the row combinations, so the internal `n_x` padding of the Lean `pow2Statement` is invisible as
    long as `z = (x ‖ w)` is evaluated column-wise.
  - Duplicate `(row, col)` entries **add** (`denoteMat` sums the stored triples). Rust must sum duplicates, not
    overwrite.
- **`nnz`.** Unrestricted by the theorem. It enters only `V_in` and the prover (`2·nnz + P(N)`). Benchmarks report it.
- **Public inputs.**
  - `p = 64` exactly for the unconditional statement. Unused slots carry 0 and appear in no row.
  - A constant wire is `x_0 = 1`, checked by the application.
  - Statements with `p ≠ 64` or `N ≠ 2^k` are covered only conditionally (H04 generic form). The crate refuses them in
    "theorem mode" and may allow them in an explicitly labelled "unprofiled" mode (decision D-B).
- **Rounds 1…ℓ+4** (SPEC §4, §6; B01 §5.1).
  1. `msg1 = (w ‖ m_{1,1..3} … m_{ℓ,1..3} ‖ tail)`, with `N1 = q + 3ℓ + 1`. Commit `W1 = Enc^{16}_0(placeLevel0(msg1,
     p_0))`.
  2. Receive `τ ∈ F^ℓ`. Send `µ̃ = m_{1,1} + m_{1,2} + m_{1,3}`. Receive `ε`.
  3. For `j = 1..ℓ`: send `(c_{j,0}, c_{j,2}, c_{j,3})` of `εP_τ + M`. The tables are folded Lemma-F style, at 8
     multiplications per pair plus 4 per fold (B01 §5.3), plus `frontObserve(M)_j`. Receive `α_j`.
  4. Commit `W2 = Enc_2(p2 ‖ ρ1, ρ2, ρ1ρ2, ρ1b + ρ2a ‖ M_0 ‖ … ‖ M_{S−1})`. Receive `λ`.
  5. Send `(T, U) = (ρ1 + λa, ρ2 + λb)`. Receive `η`.
  6. Compute `σ1` (`sigma1Msg`, placed by `placeLevel0` with zero pads), `σ2Init` and `µ` (`muBatch`). Row combinations
     cost one pass over the entries (Lemma S).
- **Effort and risk.** About 10 days. Risks: the LSB cube convention, the `frontObserve` coefficient order, and
  `sigma1Msg`'s mask-cell values `η²λ²α_j^e∏_{i>j}α_i`. All three are pinned by T1 vectors before P4.

### 4.5 Coins, masks, pads, LAY-DP, W2 (IC-3, IC-4; D5, D6, D26, D28, D31)

- **Coins**, in the Lean tuple order (`InterfacesRev2.Coins`, **T**):
  1. front masks `F^{3ℓ+1}`;
  2. `(ρ1, ρ2)`;
  3. pads `p_s ∈ F^{m_s × κ_s}` for `s = 0..S−1`;
  4. fold-mask coins `M_s ∈ F^{2μ_s}`;
  5. `p2 ∈ F^{κ2}`;
  6. `g_a ∈ F^{N_S}`;
  7. `g2 ∈ F^{K2}`.

  The count is `coinDim` (§2.2). Flattening order is `(s, c, j)` for the pads, matching the dependent functions.
  Derived cells (`ρ1ρ2`, `σ`, the copies of `M_s` inside `W2`) are never extra coins.
- **LAY-DP columns at every level** (`layoutCol`, **T**). Column `c` of `O_s` is:
  - `body_c` at `[0, B_s)`;
  - fresh pads `p_{s,c}` at `[B_s, B_s + κ_s)`;
  - carried cells at `[B_s + κ_s, K_s)`.

  How they are filled:
  - Level 0: `body_c = msg1[c·B_0, (c+1)·B_0)`, carried `= msg1[16B_0 + c·C_0, …)`, zero-filled (`placeLevel0`).
  - Level `s ≥ 1`: `body_c = v[c·B_s, (c+1)·B_s)`, carried `= v[B_{s−1}, K_{s−1})[c·C_s, …)`, zero-filled
    (`placeNext`).
  - The extractor's `wpart` is `msgCell`: bodies first, then overflow, first `q` cells.
- **`W2`: pad-first.**
  - Cells: `p2` at `[0, κ2)`; `(ρ1, ρ2, π, σ)` at `κ2 + 0..3`; `M_s` at `κ2 + maskOffset s`, where `maskOffset s = 4 +
    2Σ_{s'<s} μ_{s'}`.
  - `K2 = κ2 + 4 + 2Σμ_s`. The code is `n2 = 2^{d2}` (`d2 = 10` at every profile).
  - **INV-1:** the initial `σ2` is zero on `p2` and on every mask cell.
- **Fold masks** (INV-2, exact parameterisation). `s_1(Y) = m_1(Y² + Y)`, `s_j(Y) = m_{j,1}Y + m_{j,2}Y²`, and
  `M_s(X) = tail + Σ_j s_j(X_j)∏_{l>j}X_l`. Coin order is `(m_1, m_{2,1}, m_{2,2}, …, m_{μ,1}, m_{μ,2}, tail)`. A stage
  with `μ_s = 0` has no coins (none occurs in v3.4).
- **Removed from `bizook3`:** the 8 full-length mask columns `r`, `c_r` / `λ` masking, `u = r + λW`, the flat
  `u.resize`, and level-0-only pads (`protocol.rs:13–18, 106–131, 376–377, 471–516`, per B02).

### 4.6 Back end: masked folds, switches, terminal blinder (IC-4, IC-5, IC-6; D11, D13, D25, D27)

- **Fold round `(s, j)`**: send `(c0, c2)` of `h_j(Y) = Σ_b G_s(θ_{<j}, Y, b)`, where `G_s(X) = ⟨F_X, k_X⟩ + M_s(X) +
  c_s·X_1⋯X_μ` and `c_s = ⟨f2, σ2^{(s)}⟩`.
  - The hidden constant touches only the unsent `c1` (SM3).
  - On `θ`: `F, k := fold_θ`, the top bit first, `cols[i] + θ(cols[i] + cols[i+m/2])`.
- **After stage `s`:** `σ2 := (∏θ)σ2 + coeff(M_s(θ))` (`sigma2Next`).
- **Switch `s < S−1`:**
  - commit `O_{s+1} = Enc^{m_{s+1}}(placeNext(v, p_{s+1}))`;
  - receive `(Q_s, ζ_s)` in **one** challenge, drawn after `O_{s+1}`'s root and before any opened row is absorbed (IC-7,
    D27);
  - new kernel `= placeNext(k' + Σ_q ζ_q Bas_s(Q_q), 0)`;
  - `run += Σ_q ζ_q z_q`.
- **Terminal:**
  - send `G_a = Enc_{S−1}(g_a)`, `G2 = Enc_2(g2)` and `µ' = ⟨g_a, k'⟩ + ⟨g2, σ2⟩`;
  - receive `γ`;
  - send `u_a = g_a + γv^{(S)}` and `u2 = g2 + γf2`;
  - receive `(Q_{S−1}, S2)` together.
- **Ordering (INV-3)** is load-bearing: `W2` before every `θ`; `O_{s+1}` before `(Q_s, ζ_s)`; blinders after every `θ`
  and before `γ`; `u_a ‖ u2` before the queries.
- **Queries are drawn with replacement, and zero challenges are allowed (INV-6).** The FS sampler must not reject zero
  and must not deduplicate.

### 4.7 Honest prover `P^sm` (SPEC §7.1; B01 `P_eff`)

- A stateful streaming prover that outputs, round by round, exactly `P00.prover`'s strings. The Lean prover is
  stateless and dense, so equality is per round kind (B01 §5.1).
- Work target: `2·nnz + P(N)`, with `P(N) ≤ 2.5·N·log₂N + 30N` (B01, paper).
- Leading term: the `W1` encode, `2N(log₂N − 3)`.
- The level-0 kernel update uses the **transposed** encoder (P-tenc, `bizook3`'s `accumulate_points`, offset-corrected),
  not `t_0·K_0` point evaluations.
- **Memory** [PLAN]: the front tables `E, A, B, C` (`4·2^ℓ` cells) and the level-0 oracle (`4N` cells) dominate.
  Stream the encodings into the Merkle leaf hasher.

### 4.8 Verifier `V^sm` with the factored kernel (SPEC §7.2, §12.4; B01 §6; IC-9; D12, D15)

- **Read list** (`M02.readList`, a function of `ρ` only):
  1. `µ̃`, the `3ℓ` front cells, `(T, U)`;
  2. every fold `(c0, c2)`;
  3. row `Q_q` of each `O_s` (`m_s` cells);
  4. `µ'`, all of `u_a` and `u2`;
  5. `G_a` at `Q_{S−1}`;
  6. `W2` and `G2` at `S2`.

  Nothing else is read, on any path.
- **Decision:** the three checks of SPEC §7.2 (`TermChecks`).
- **Kernel** (B01 Lemma K, steps 1–16 of §6.2):
  - public part `P`: `σ1` folded densely, inside `V_in`;
  - dense carried part `D` on `[B_s + κ_s, K_s)`;
  - one factored term `(y, a)` per earlier query, with the per-fold factor `∏_h((1+θ_h) + θ_h Ŵ_{log₂B_{s+1}+h}(y))`.
- **Precondition** `K_s − B_s ≤ B_s` at non-terminal levels. It holds at all nine v3.4 shapes; I checked the four new
  ones from §13.1: maximum `K − B = 140` against `B ≥ 512`.
- `V_in = Θ(N + nnz)`. It reads `x`, all index entries and the public kernel. This is **not** sublinear, and every
  timing report must include it (B02 IC-14).
- **Implement the dense R00 kernel first**, as `reference::dense_verifier`, then the factored one. A test asserts
  equality of `k'` at every stage end and of the decision bit.

### 4.9 Reference extractor and simulator (feature `reference`; never in the production API)

- **Extractor `E_B`** (SPEC §7.3; `G06R2.EB`, `C07.decColRS`; I04). It reads only `Π_1`, has no coins, and is
  deterministic.
  1. For each of the 16 columns: Berlekamp–Welch with Gaussian elimination at radius `rad0` (the Lean algorithm
     class), then an explicit `deg < K0` check.
  2. Common agreement `≥ n0 − rad0`.
  3. Novel coefficients by inverse LCH14 on the first `2^{⌈log₂K0⌉}` points.
  4. Return `wpart`, else `0`.

  A Gao decoder (paper, completeness cited) is a second implementation and must agree with BW wherever both run.
  - **Feasibility:** BW is `≤ m0(n0³ + 5n0²)`, i.e. 2^46 multiplications already at 2^16 (B01 §7.3). It is therefore run
    only at tiny shapes; Gao, at `≈ 5n0²` per column, runs up to the 2^16 shape as an ignored-by-default test.
  - **No measured "efficient extraction" claim** is made (B02 D24).
- **Simulator `S^sm`** (SPEC §7.4; `M03.simOf`, `M02.canon`, `M02.psi`).
  1. Canonicalize repeated query slots, first occurrence wins.
  2. Place the uniform core vector `Y` (`T_sc`, `(T, U)`, rows at distinct `Q_s`, folds, `W2` at `S2`, `u_a`, `u2`).
  3. Run the verifier's recomputation.
  4. Derive `G_a[q] = ⟨u_a, Bas(q)⟩ + γz_q`, `G2[x] = ⟨u2, Bas_2(x)⟩ + γW2[x]` and `µ' = ⟨u_a, k'⟩ + ⟨u2, σ2⟩ + γ·run`.
  5. Return the read program's answers.

  Its cost is `≈ V_in + V_pf` (B01 §8). It is usable at every profile.

### 4.10 Compiled layer: salted Merkle, Fiat–Shamir, serialization (IC-10, IC-12; D16, D17, D19, D30)

- **Trees.** One Merkle tree per oracle: `W1`, `W2`, `O_1…O_{S−1}`, `G_a`, `G2`. That is `S + 3` trees, 5–7 per
  profile (§2.2).
  - Leaf `x` of an interleaved word is the whole row (`m_s` cells); `W2`, `G_a` and `G2` have 1-cell rows.
  - Leaf = `H("bizook/leaf" ‖ protocol-id ‖ tree-id ‖ d ‖ x ‖ salt_x ‖ row)`.
  - `salt_x` is a fresh uniform per-leaf salt from the prover's RNG, independent of the IOP coins.
  - Salt length: **decision D-J** [PLAN: 32 bytes]. SPEC §17 leaves it to the hiding proof, which does not exist.
  - Opened salts ship with opened rows: `Σ_s t_s + t_{S−1} + 2t2` per proof, with repeats (§2.2). Multiproofs
    deduplicate repeated positions in the encoding. IOP-level read counting is unaffected.
- **Fiat–Shamir.**
  - One transcript hash (SHA-256 by default; the hash is pluggable for the comparison, decision D-I).
  - Absorb order: protocol id, SPEC v3.4 hash, table and profile id `(k, λ_q, table)`, `p, q`, `x`, the idx digest;
    then each prover string or root, **before** the challenge that follows it, in the exact §6 round order (INV-3).
  - Samplers:
    - a field element is 128 hash bits, exactly uniform because `|F| = 2^128`, with zero allowed;
    - an index in `Fin 2^d` is `d` bits, exactly uniform, with replacement;
    - `(Q_s, ζ_s)` come from one state; `(Q_{S−1}, S2)` from one state after `u_a ‖ u2`.
- **Serialization.**
  - Fixed-length, canonical, little-endian field encodings. Reject non-canonical lengths.
  - `proof_len` must equal the BD-3 template (B02 §7.3) evaluated on the profile. That is a test, not a reported
    number until IC-14.
- **Randomness (IC-12).** An OS seed plus a SHA-256 counter DRBG (carried over from `bizook3`'s `sha.rs`). Recorded as a
  computational assumption: implementation ZK is at best computational. Tests use seeded RNGs.

### 4.11 Compiled-security claims that are NOT proved (state verbatim in the paper)

1. **Knowledge soundness of the non-interactive argument (ROM).**
   - The Lean proves ideal-IOP knowledge soundness with the declared per-round ledger and a straight-line extractor
     (`Σκ ≤ 2^-100`).
   - Not proved: that this is the round-by-round or state-restoration notion a specific Fiat–Shamir/BCS compiler
     theorem requires; the compiler's loss as a function of hash queries; Merkle binding and extractability.
2. **QROM** security: not claimed.
3. **Zero knowledge of the compiled argument.**
   - Proved: HVZK of the ideal IOP (privacy error 0, M07/M08), single session.
   - Not proved: hiding of the salted-leaf Merkle commitment at the chosen salt length; simulatability of
     authentication paths; random-oracle programming; the combination of these.
4. **Malicious-verifier ZK, multi-session ZK, commitment reuse:** not claimed.
5. **Statistical vs computational ZK** under the DRBG: computational at best (D19).
6. **Hash** modelled as a random oracle (SHA-256 or BLAKE3): an assumption.
7. **Side channels, constant time, memory erasure, serialization non-malleability:** not addressed.
8. **Composition** with any application frontend: not claimed (D36).

The same list applies verbatim to the Zook side (§4.12), whose compiled layer is the shared one.

### 4.12 Zook side: our implementation of ePrint 2026/391 (D-C = Z-2; v1.1)

Source: the Feb 25 2026 text. PDF `evidence/G02/fetch/wayback/zook-391-wayback-20260226163803.pdf`
(`6a2092b7…`); extract `evidence/G01/zook-paper/zook-2026-391-v20260225-extract.txt`, cited as `L<line>`. The
Nov 16 revision is unavailable (G02).

#### 4.12.1 What is implemented

1. **R1CS → constrained-code IOR.** Constr. 11.4 (L4050–4250); properties in Thm 11.3 (L3962–4049).
   - Step 1: inner masks `ξ̄_{M,i}`, `M ∈ {A, B, C}`, `i ≤ log ℓ + 1`. Each is a polynomial of degree `< ℓ_in^zk` with
     `ξ̄(0) = ξ̄(1) = 0`, sent as a ZK-encoded oracle.
   - Step 2: the witness codeword `f = Enc_C(w, r)`.
   - Step 3: the constraint polynomial `ĝ`, whose three row products each carry an added `Σ_i ξ̄_{M,i}(X_i)`.
   - Step 4: outer masks `ξ_j` (degree `< ℓ_out^zk`, ZK-encoded oracles) and `µ̃`.
   - Step 5: verifier sends `ε, r`.
   - Step 6: `log ℓ + 1` sumcheck rounds with full polynomials `ĥ_j`; the last challenge is in `F∖{0,1}`.
   - Step 7: revealed outer-mask evaluations `µ̃_j`.
   - Step 8: revealed masked values `v_A, v_B, v_C`. These are uniform only because `char F ≠ 2` (L4338–4345).
   - Step 9: joint constraint `ze(ρ) = (1, ρ, ρ²)`.
   - Step 10: output instance of `R_{C, C_in^zk, C_out^zk, sl}` (Def. 11.1).
2. **Common mask code.** Pad the inner and outer mask codes to one `C_zk` (Def. 11.1 remark, L3946–3949), giving the
   relation of Def. 5.8.
3. **Iterated ZK IOPP** (Thm 10.2, L3646 onward; one level is Thm 9.10).
   - Per level: Constr. 6.3, a `k_i`-round ZK sumcheck. Mask polynomials `s_j` go in one `C_zk` oracle, then `µ̃`,
     then `ε`, then full `ĥ_j`; mask evaluations are carried as linear claims (L2102–2183).
   - Then Constr. 9.7, a code switch (L3184–3270):
     - prover sends `g = Enc_{C'}(f, r')` and the mask oracle `s = Enc_{C_zk}((r, s̃), r'')`, which carries the old
       randomness;
     - OOD sample `ρ_ood`, answered by `y = ze_ood(ρ_ood)·(f, r, s)` through a private zero-evader (Lemma 9.3);
     - `t` in-domain queries;
     - batching by `ze(ρ)` into generator-row claims `sl^#_C`, `sl^$_C` (Def. 9.4).
   - End: base case Constr. 7.2 (L2505–2545). Blinders `g, s_1..s_n` and `µ', µ'_i`; then `γ`; then
     `f* = g + γf`, `r*` and `ξ_i*`; spot checks at `t` and `t_zk` positions.
   - Round complexity `K + 3(n−1) + 2`; query complexity `Σ t_i + N·t_zk`.
4. **Composition:** Thm 4.5 / Constr. 4.6, i.e. concatenation (L1834–1870).
5. **Code.**
   - RS with ZK encoding `f̂ + X^ℓ·r̂`: perfect `r`-query ZK (Prop. 3.19; Lemma 9.5, L3030–3060).
   - Domains are multiplicative cosets with an `O(log m)` bijection `φ`.
6. **Zero-evaders.** Powers `ze⋆_n(ρ) = (1, ρ, …, ρ^{n−1})` (Def. 6.1). OOD rows are made `(r, 0)`-private by
   Lemma 9.3.
7. **Field.** Odd characteristic, `|F| ≈ 2^128`, and 2-adicity at least the log of the largest RS domain (≥ 26 for
   `N = 2^24` at rate 1/4). Decision D-K; candidate `F_{p^2}` with `p = 2^64 − 2^32 + 1`.

#### 4.12.2 Parameters "the paper's theorems support"

- **Per-step errors.** Each RBR error term is a coordinate of Thm 11.3's error vector or of `ε_cs,i` / `ε_base` in
  Thm 10.2. Each is made `≤ 2^{-λ_q}`, and the **sum** is `≤ 2^-100`, the same convention as Bizook's Lean ledger
  (V04).
- **List sizes and MCA.** `|Λ|` is 1 in the unique-decoding regime, or a Johnson bound in the list-decoding regime.
  `ε_mca` comes from a **cited** RS theorem, chosen in Z0 and recorded (§4.12.3 A6).
- **HVZK side conditions**, all checked by the Z0 generator:
  - `ℓ_out^zk ≥ 2·ℓ_in^zk` and `ℓ_in^zk ≥ 4` (Thm 11.3);
  - `ℓ_zk ≥ 2` (Thm 6.2);
  - `ℓ_zk ≥ max_i r_i` (Thm 10.2);
  - randomness lengths `r_i ≥` queries per code (Prop. 3.19);
  - private zero-evader with `r ≥ t_ood` (Lemma 9.3).
- **Starting point mirroring Bizook** (an equal-engineering choice, not a paper requirement): rate 1/4 at level 0,
  `2^{k_i} = 16`, stop when the message is `≤ 512`. Corollary 3 suggests `k = O(log log ℓ)`, and the paper defers to
  the [NA25]/[ACFY25] settings. The generator may explore alternatives, and the table reports the chosen setting.
- **Two regimes** (decision D-L):
  - **Zook-UD:** unique decoding, `|Λ| = 1`, proven bounds only. Like for like with Bizook.
  - **Zook-LD:** Johnson regime with OOD, the paper's headline. Only if a proven RS MCA bound up to the chosen `δ` is
    cited; otherwise labelled conjectural and kept out of the main table.

#### 4.12.3 What the Feb 25 text is enough for, and what is open

**Enough to implement every step.**
- Constr. 6.3, 7.2, 9.7 and 11.4 give complete prover messages, verifier checks and output claims.
- Lemma 9.3 and Lemma 9.5 / Prop. 3.19 give the private zero-evader and the RS ZK encoding with its generator
  matrix.
- Thm 10.2 gives the composition schedule and exact communication and query formulas; Thm 11.3 gives those of the
  R1CS IOR.
- Defs. 3.24 and 5.1–5.8 give the folds and the succinct linear forms.

**Open or ambiguous.** Each item is logged in an errata file and asked of the authors.

| id | item | where | handling [PLAN] |
|---|---|---|---|
| A1 | Thm 11.3 assumes `ℓ = n0` (public length = witness length), a power of 2. With `p = 64` that means padding `v` to `ℓ = 2^k`, giving `2ℓ = 2^{k+1}` rows: one extra sumcheck round and doubled prover tables. | L3962, L4050–4060 | decision **D-M**: "literal" (pad) as primary, plus an "adapted" `z = (v ‖ w)` on a `2^k` cube (Bizook's F03 layout), labelled as an adaptation |
| A2 | Constr. 6.3 mask-constant weights: the literal reading fails completeness once an input mask is present; the consistent weights are `ε·2^{-j}` (needs `char ≠ 2`). | `Zook/Sumcheck.lean:11–19` (deviation 1), executable in `Zook/Tests/SumcheckVectors.lean` (`#guard`, F_97) | implement `MaskWeights.fixed`; log it |
| A3 | Constr. 6.3 degree bound `ĥ_j ∈ F^{<max{2,ℓ_zk}}[X]`: the honest `ĥ_j` has degree 2, so it needs ≥ 3 coefficients. | `Zook/Sumcheck.lean:20–23` (deviation 2) | send `max(3, ℓ_zk)` coefficients; log it |
| A4 | Constr. 11.4 step 1 encodes `ξ̄(0) = ξ̄(1) = 0` with `st1 = (1,0,…)`, `st2 = (0,1,0,…)` under `sl_id`. `st2` selects coefficient 1, not `ξ̄(1) = Σ` coefficients. My reading is that `st2 = (1,…,1)` was meant. | L4063, L4064–4070 | **U**; implement `ξ̄(1) = 0`; ask |
| A5 | Thm 11.3 gives only "`O(log ℓ)`" rounds. Merging of prover messages (steps 1, 2, 4) and of the composition boundary rounds is not fixed. | L3997 | Z-1 states our merging explicitly; counters follow it |
| A6 | No concrete parameters. Corollary 3 is asymptotic; the RS `ε_mca` bound for list decoding is not fixed in the text. | L288–300, Thm 10.2 errors | Z0 cites the theorem it uses; D-L |
| A7 | Private-zero-evader domain `D_ze × M_{t,r}` (matrices whose columns span `F^t`): the sampler (rejection vs. near-uniform) is unspecified. | L2941–2950 | rejection sampling from the FS stream, with the failure probability counted |
| A8 | Last sumcheck challenge in `F∖{0,1}`. | Constr. 11.4 step 6 | exact sampler excluding two values |
| A9 | Whether `t_ood = 0` is admissible in a unique-decoding instantiation. | Thm 9.6 | ask; Zook-UD keeps `t_ood ≥ 1` unless confirmed |
| A10 | The HVZK proof of Thm 11.3 is a sketch. The RBR proofs (Lemmas 6.5, 7.4, 9.9) were not read in G02. | L4237; G02 `SOURCES_FETCHED.txt` | the plan relies on the stated theorems; the paper says so |
| A11 | The Nov 16 revision may change A2–A4. | G02 | the user asks the authors |
| A12 | The compiled layer (Merkle, Fiat–Shamir) is not part of the paper. | – | shared `core` layer (§4.10) |

**Questions for the authors** (the user is at EPFL):
1. the Nov 16 text;
2. whether an implementation exists, for example in ProveKit. `rust/zook` cites a "ProveKit Prover Whitepaper …
   ZO0K" (A);
3. answers to A1–A9;
4. recommended concrete parameters and MCA bound;
5. whether they would review `zook391`.

#### 4.12.4 Label for every Zook number

> our implementation of ePrint 2026/391 (Feb 25 2026 text), not reviewed by its authors

- **Field:** `F_odd` (D-K).
- **Relation:** R1CS over `F_odd` of the same shape as Bizook's, literal (A1 padding) or adapted.
- **ZK:** HVZK by the paper's theorems (perfect for RS ZK encodings), with paper proofs that are not machine-checked.
- **Soundness:** RBR knowledge soundness by the paper's theorems at our Z-1 parameters, unique or list decoding as
  chosen.
- **Compiled:** the §4.11 list.

#### 4.12.5 D-M: "literal" vs "adapted" at `N = 2^20`, `p = 64` (v1.2 estimate; Z0 computes both exactly)

**The reading is confirmed against Constr. 11.4.**
- **Literal** (`ℓ = n0`, a power of two):
  - `w` is padded from `2^20 − 64` to `ℓ = 2^20`, and `v` from 64 to `2^20`;
  - `z` has length `2ℓ = 2^21`; the matrices are `2^21 × 2^21` (our `2^20` rows plus `2^20` zero rows);
  - the sumcheck runs over `log ℓ + 1 = 21` variables;
  - mask oracles: `3·21` inner + `21` outer = 84.
- **Adapted** (Bizook's F03 layout, `z = (v ‖ w)` on one `2^20` cube):
  - 20 variables, `3·20 + 20 = 80` mask oracles.
- **Common to both:** the committed witness codeword `f = Enc_C(w)` has the same message length `2^20`, so the
  dominant witness encoding is unchanged.

| item | adapted | literal | difference |
|---|---|---|---|
| zero-check sumcheck rounds | 20 | 21 | +1 round (+`ℓ_out^zk + 1` explicit cells, +1 revealed `µ̃_j`) |
| mask oracles carried through the IOPP | 80 | 84 | +4 (+5%). Each adds its share of every later sumcheck's linear-form work, `t_zk` base-case queries if kept separate, and `ℓ_zk + r_zk` base-case cells |
| zero-check prover tables | `2^20` | `2^21` | about 2×. The padded half is **not** zero in `ĝ`, because the inner masks `Σ_i ξ̄_{M,i}(X_i)` are nonzero there (my reading, **U**). That is roughly `+12·2^20 ≈ 1.3·10^7` multiplications at the Lemma-F rate |
| `Az, Bz, Cz` | `nnz` | `nnz` | none (the padded rows are empty) |
| witness encoding (rate 1/4, codeword `2^22`) | `≈ 2^21·20 ≈ 4.2·10^7` | same | none |
| verifier `V_in` (`u_M` over `v`) | sparse `v` | sparse `v` (only 64 nonzeros) | none, if the implementation exploits sparsity |

**Estimate** (**U**; every figure is from formulas, nothing is measured):
- The literal variant costs about +15–25% prover work at `N = 2^20`, against an adapted total of roughly 7–8·10^7
  multiplications. For scale, Bizook's B01 count at 2^20 is 6.4·10^7.
- It costs a few percent more proof and verifier work.
- The ratio shrinks as other costs grow.

**Direction (tentative, per the user): adapted as the primary row, literal as a labelled variant, and ask the
authors (A1).**

### 4.13 Same vs different steps (for the paper figure)

Bizook references are to SPEC v3.4 and Lean; Zook references are to the Feb 25 text. "Interface" names the §3
trait.

| # | step | Bizook (char 2) | Zook (odd char) | relation | interface / shared module |
|---|---|---|---|---|---|
| 1 | relation | square R1CS over `F`, `z = (x, w)`, any `p, q`; LSB cube over `clog₂(p+q)` (`Zook.R1CS.Sat`, F03) | the same relation, Def. 11.2 (the repo's `Review/R1CS.lean` cites it), but Thm 11.3 needs `n0 = ℓ` (A1) | **same relation**, different layout | `core::r1cs` |
| 2 | witness oracle | `W1`: 16-column interleaved novel-basis RS on an affine domain; message `w ‖ front-mask coins`; LAY-DP high pads `κ_0` (SPEC §3.3; `P00.w1Cols`) | `f = Enc_C(w, r)`: RS ZK encoding `f̂ + X^ℓ r̂` (Constr. 11.4 st. 2; Lemma 9.5) | **analogous** (message + high random coefficients); Bizook also stores the front-mask coins there | `core::code::ZkCode` |
| 3 | R1CS zero-check mask | suffix-selector mask `tail + Σ s_j(X_{j−1})∏_{i≥j}X_i`, cubic `s_j`, coins inside `W1`, compressed `(c0, c2, c3)`, private in char 2 (SPEC §4; G02 §2; Lean M01–M06) | sum of univariates `Σ_j ξ_j(X_j)`, ZK-encoded outer-mask oracles, `µ̃`, full `ĥ_j`, revealed `µ̃_j = ξ_j(α_j)` (Constr. 11.4 st. 4, 6, 7; ZK needs char ≠ 2, Lemma 6.4) | **different** | `ZeroCheckMask` |
| 4 | masking `Az, Bz, Cz` | none (never revealed) | inner masks `ξ̄_{M,i}`, `3(log ℓ+1)` oracles (st. 1) | **different** | `ProductClose` |
| 5 | zero-check challenges | `τ ∈ F^ℓ`, `ε`; `eq(τ,·)` | `ε`, `r ∈ F^{log ℓ+1}`; `eq(r,·)` | **same** idea | `core::sumcheck` |
| 6 | closing the product | hidden product gadget in `W2` (`ρ1, ρ2, π = ρ1ρ2, σ`), `λ`, `(T, U)`, `η`: no value revealed (SPEC §4; G02 "B0") | revealed `v_A, v_B, v_C`, masked by `2·ξ̄_{M,log ℓ+1}(α)` (char ≠ 2); verifier computes `u_M` and checks `ε(v_A v_B − v_C)eq + Σ µ̃_j = ĥ(α)`; joint constraint `ze(ρ)` (st. 8–9) | **different** | `ProductClose` |
| 7 | output of the R1CS phase | one hidden linear claim `⟨f1, σ1⟩ + ⟨f2, σ2⟩ = µ` on `W1` and `W2` | linear claim on `f` plus mask oracles, with mask constraints (Def. 11.1 → 5.8) | **same shape** (constrained interleaved code relation) | `core::switch::claims` |
| 8 | fold sumcheck mask | degree-2 sum-zero masks, `2μ_s` coins in `W2`, hidden constant, compressed `(c0, c2)`; sum-zero uses char 2 (SPEC §5 SM1–SM3) | mask polynomials `s_j` (degree `< ℓ_zk`) in a fresh `C_zk` oracle per sumcheck, `µ̃`, `ε`, full `ĥ_j` (Constr. 6.3; A2, A3) | **different mask; same fold** | `FoldMask`; `core::sumcheck::fold` |
| 9 | code switch | commit `O_{s+1}` (fresh pads; the previous level's pad images go to the **carried region**); queries `Q_s`; `ζ`-batched generator rows `Bas_s(Q_q)`; unique decoding; **no OOD** (SPEC §5; `switchKernel`) | `g = Enc_{C'}(f, r')`; old randomness into the **mask oracle** `s`; **OOD** `ρ_ood` with a private zero-evader; `t` queries; `ze(ρ)`-batched generator rows `sl^#`, `sl^$`; list decoding (Constr. 9.7; Lemma 9.3) | **shared skeleton** (new oracle + queries + batched generator-row claim); **different** OOD, randomness routing and decoding regime | `CodeSwitch`; `core::switch` |
| 10 | schedule | `S` levels, `m_s = 2^{μ_s}`, stop at `K ≤ 512` (SPEC §2.2) | `n` codes, `k_i` folds, `2^{k_{i+1}}ℓ_{i+1} ≥ ℓ_i` (Thm 10.2) | **same pattern**, different parameters | `core::schedule` |
| 11 | aux mask oracles | per-level pads inside each `O_s`, one `W2`, `G_a`, `G2` (`S + 3` trees) | `4(log ℓ+1)` R1CS mask oracles + one per sumcheck and per switch, accumulating `N = n + K` `C_zk` codewords | **different** | `MaskOracleLayout` |
| 12 | terminal / base case | `G_a, G2, µ'`; `γ`; `u_a ‖ u2`; spot checks at `Q_{S−1}, S2` (SPEC §5; derived from Zook Constr. 7.2) | `g, s_1..s_n, µ', µ'_i`; `γ`; `f*, r*, ξ_i*`; spot checks `t`, `t_zk` (Constr. 7.2) | **same pattern**; Zook blinds every mask oracle and sends the randomness explicitly | `Terminal` |
| 13 | code family | novel-basis RS on affine `β_d + span(β_<d)`; additive FFT | monomial RS on multiplicative cosets; NTT | **different instance of one trait** | `ZkCode` |
| 14 | soundness basis | unique decoding (relUDR); ideal-IOP `Σκ ≤ 2^-100`, **Lean-proved** (V04/H04) | RBR knowledge soundness with `|Λ|`, `ε_mca` (paper proofs, not machine-checked) | **different evidence class** | – |
| 15 | ZK basis | HVZK, privacy 0, **Lean** (M07/M08) | HVZK, error `(4 log ℓ+5)ζ + …` with `ζ = 0` for RS (paper) | **different evidence class** | – |
| 16 | compiled layer | salted Merkle per oracle + FS (§4.10), not proved | the same module, not proved | **shared** | `core::compiled` |

---

## 5. Lean-side and specification-side work

| id | work | why | effort | class |
|---|---|---|---|---|
| L-1 | `pentField := AdjoinRoot (X^128+X^7+X^2+X+1 : (ZMod 2)[X])` under `[Fact (Irreducible P)]`, with `FieldShape` (`e = 128`, `β_j = root^j` for `j < 128`), `BetaIndependent` from `AdjoinRoot.powerBasis`, `card = 2^128`. `rsParamsPent mode k hk` with `shape = V04.table mode k`. Corollary from `H00.rs` + `V04.budgetHyp_of_table` (any finite char-2 `F` with `2^128 ≤ |F|`). | Makes the theorem literally about Rust's field and basis, conditional only on irreducibility (D33). | 2–4 days | cheap |
| L-2 | `Irreducible P` without `native_decide`: a Rabin-test certificate (`P ∣ X^{2^128} − X`, `gcd(P, X^{2^64} − X) = 1`), with the arithmetic checked by kernel `decide` over a verified bit-polynomial representation, plus the Rabin criterion over `ZMod 2`. | Removes L-1's premise. Must keep the axiom audit at `propext`, `Classical.choice`, `Quot.sound`. | 1–3 weeks | engineering/research (Mathlib support for the criterion is **U**) |
| L-3 | (optional) Transfer to `Field128` via an algebra isomorphism (`GaloisField.algEquivGaloisField`-style), so the published GF(2^128) corollary is instantiated at `β_j = φ(x^j)`. | Paper wording "an instance of the GF(2^128) corollary". | 1–2 days after L-1 | cheap |
| L-4 | V04 extension to the v3.4 rule at 2^17/2^18/2^21/2^22, plus an exponent list or a per-size corollary (§2.3). | Lean coverage at all nine benchmark sizes. | coordinator; a finite `decide` per size | cheap/moderate |
| L-5 | (optional, T3 vectors) A computable small field (for example GF(2^6) as a `Fin 64` structure with field axioms by `decide`), plus a lemma `rsFam β n K x i = computable product of Ŵ_j values`, so `#eval` of `P00.prover` / `P01.verifier` / `M03.simOf` runs at tiny shapes. | Lean-executed reference transcripts (strongest tier). | 1–2 weeks | risky (evaluation cost, decidability instances) |
| S-1 | B01 re-pin to SPEC v3.4: prover and `V_pf` counts at all nine sizes, `smr24fb` included (SPEC §19.4). | Instrumentation targets (§6.5). | 1–2 days | B01 owner |
| S-2 | SPEC v3.4 is PROPOSED. Any later SPEC revision re-triggers §2.2 and T1 vector regeneration. | Pinning. | – | process |

---

## 6. Reference-test strategy (ties the Rust to the Lean and the SPEC; agreement on samples only)

No test here is machine-code verification (BD-4). Every vector file records:
- the SPEC hash and the generator file hashes;
- field modulus, β, offset convention;
- shape, `x`, idx, `w`, coins, challenges, and outputs.

### 6.1 Tiers

| tier | source of truth | what is compared | fields and sizes |
|---|---|---|---|
| **T0 counters** | Lean `InterfacesRev2` counters, which are computable ℕ functions, `decide`d by V04 at the five T sizes (`cost_table`, `readBound_table`); SPEC generators (`g03_params`, `g03_admissible_sweep`, re-run byte-identical, §10); `checks/profile_numbers.py` | `schedule`, rounds, `len` per round, `readBound`, oracle and explicit cells, `coinDim`, field/index challenge counts, trees, salts | all nine sizes, both tables |
| **T1 transcripts** | two independent Python models of SPEC LAY-DP (see the list after this table); a big-integer pentanomial field | full honest transcript (every round string), read list, decision, `σ1`/`σ2`/`µ`/`run` trace, factored = dense kernel | GF(16), GF(2^8) at tiny shapes with `μ_s ∈ {1, 2, 3, 4}`, level-0 overflow, `S ∈ {1, 2, 3}`; GF(2^128) at tiny shapes; field and encoder KATs at the real `d ≤ 22` |
| **T2 properties** | Lean theorems used as **specifications** | §6.3 | GF(16)/GF(2^8) exhaustive; GF(2^128) sampled at real profiles |
| **T3 (optional)** | Lean `#eval` via L-5 | T1 transcripts produced by `P00`/`P01`/`M03` themselves | tiny computable field |

The two Python models in T1 are:
- `evidence/G03/checks/g03_sm_check.py` class `SMdp`: GF(2^8) mod `0x11B`, `β_j = 1 << j`, offset `β_d`. This is exactly
  the Rust convention after IC-8 (**V**: `g03_sm_check.py:651–670, 795–796`).
- `evidence/G03_smallmask_review/scripts/sm_model.py`: the reviewer's independent model.

**Generator location** [PLAN]: `evidence/RUST_ADAPT/vectors/gen_vectors.py`, a future task.
- It imports the G03 and reviewer modules **read-only** with `-I -B`, as B01's `costs_check.py` does.
- It maps their coin and challenge layout onto the Lean `Coins` / `RoundKind.Chal` order and emits JSON.
- Rust reads the JSON in `tests/`.
- If the two Python models disagree on any vector, that is a finding to report to the SPEC owner, not something to
  patch around.

### 6.2 Conformance vectors

1. **Profile numbers** (T0): the §2.2 table at nine sizes, plus V04's factor-1 rows, including 9,654 at `smr24`.
2. **Schedule vectors** (T0):
   - per profile, the list of `RoundKind`s with `cells`;
   - the `Chal` type sizes;
   - the read-list cardinality bound per round (`queriesOf`).
3. **Field and encoder KATs** (T1). Field operations on fixed inputs. `W_j(β_j)` for `j ≤ 26`. `Enc_{d,K}` for `(d, K)`
   pairs from the profiles, at sampled rows. `Bas_d(x)` rows.
4. **Tiny transcripts** (T1), with fixed `x`, `idx`, `w`, coins and challenges.
   - Byte-exact prover strings for every round.
   - The read list as a set of `(round, position)`.
   - The decision.
   - Intermediate `run`, `σ2`, `k'` at each stage end.
   - Required shapes: one per `μ_s` pattern (`(4,4)`, `(4,4,1)`, `(4,4,3)`, `(4,4,4,4)` scaled down), at least one with
     `C_0 > 0`, one with repeated query positions, one with zero challenges.
5. **Exhibited-shape transcripts** (T1 at real size). One fixed-seed run at the 2^16 profile (GF(2^128)): the Python
   models are too slow for full transcripts, so compare hashes of round strings with a Rust "reference mode" built on
   the dense kernel and direct encoding. Equality of the two Rust paths (fast vs reference), plus T1 at tiny shapes, is
   the evidence.

### 6.3 Property tests (T2)

| property | Lean anchor | how tested |
|---|---|---|
| completeness | `S01.target`; SPEC §11 | honest proofs accept: every profile at GF(2^128) (2^16 always; larger sizes as ignored-by-default tests); tiny shapes exhaustively over challenge patterns |
| read list exact | `P01.readSet_verifier`, `V01.readSet_card_le` | instrument cell access: the set read equals `readList(ρ)` on accept **and** reject paths; count `≤ readBound` |
| decision locality | `P01.decisionCore_congr` | mutate any unread cell: the decision is unchanged |
| factored = dense kernel | B01 Lemma K (paper), SPEC SM11 | every stage end and the terminal, nine profiles, random challenges |
| extractor = analysis decoder | `I04.agree_rs`: `E_B = (decSpec W1).elim 0 wpart` | GF(16)/GF(2^8), `n0 ≤ 64`, `K0 ≤ 6`: brute-force `decSpec` over all codewords; random words, honest words with `≤ rad0` and with `> rad0` corrupted rows; BW = Gao = brute force |
| extractor recovers the witness | AGR + `wpart` | honest `W1` with `≤ rad0` corrupted rows returns `w` exactly (tiny; Gao at 2^16 as an ignored-by-default test) |
| per-sample HVZK identity | `P04.view_eq_simOf`: honest view = `simOf(V, Ψ, canon, x, (ρ, obsOf(P, x, w, c, ρ)))` | every honest transcript in the test suite, every profile: `view == sim(ρ, coreOf(ρ, proof))` exactly |
| exact view law | M07 (joint `View` law equality, privacy 0); M04/M05 (core uniformity) | port G03's `law` method (`g03_spec_check.py:636`): the view is affine in the coins except the bilinear `(ρ1, ρ2)` part. Compute the image basis by elimination and enumerate `(ρ1, ρ2) ∈ F²` exhaustively over GF(16) and GF(2^8). Check `law(real, w1) = law(real, w2) = law(sim)` for fixed challenges. The Rust exports the view vector for given coins; the law computation runs in Rust or in the existing Python. |
| statistical smoke | – | GF(2^8), random challenges: χ² on view marginals, real vs sim (sanity only; exact laws are the evidence) |
| soundness smoke | – | false statements, tampered cells (every cell class), wrong `µ'`, swapped roots: reject. These are not soundness evidence. |

### 6.4 Negative controls (each must FAIL, proving the tests have teeth)

These are taken from SPEC §5.INV, `g03_sm_check` SM10 and reviewer L1b/S2/S3.
- **Linear domain** (offset 0) at level 0 or level 1: the exact-law test must report `real(w1) ≠ real(w2)`.
- **`κ_s < |set Q_s|`:** law test fails.
- **Unconstrained `s_1`** (a general degree-2 `s_1` instead of `m_1(Y² + Y)`): a false claim passes for every `θ` in
  the reviewer's attack. It must be rejected only by the correct INV-2 verifier. The test replays the attack.
- **Late masks** (`W2` after the first `θ`): the attack succeeds against the mis-ordered verifier and fails against
  the correct one.
- **Unsalted leaves:** a dictionary test on sibling hashes recovers a witness bit at a toy shape (compiled-layer
  control for §4.10).
- **Old `x^64` offset everywhere:** the encoder KATs against `rsFam` fail (D32 guard).

### 6.5 Operation-count instrumentation (feature `opcount`)

`Counted<F>` counts `M`, `A` and `I`. Asserted inequalities:
- prover `M ≤ 2·nnz + P(N)` (B01 §5.2) at 2^16, 2^20 and `smr24`, and at the other sizes after S-1;
- verifier `V_pf ≤` B01's §6.4 value (157,823 / 162,184 / 221,684 / 205,760 / 281,374 / 285,333 at the six B01 shapes);
- `V_in − nnz − nnz_pub ≈ 5N`;
- extractor and simulator counts against B01 §7.3 and §8.3.

These are paper bounds checked on instrumented runs. They are **not** Lean runtime theorems.

### 6.6 B02-style correspondence re-check ("B03")

After P6, an independent reviewer (not the implementer) re-walks D1–D36 against the new crate:
- **V** labels with `file:line`;
- hash pins;
- each MISMATCH-IMPL row moved to MATCH or justified;
- the conformance report attached.

Only after B03 may numbers enter column (4) of B02 §7 (measured bytes and time). D16, D17, D19 and D33 stay
MISMATCH-OTHER until §4.11 and §5 L-1/L-2 are done. The paper labels them.

### 6.7 Zook side (v1.1): what "implementation correctness" evidence is possible

**There is no Lean theorem for the Zook side.**
- The repo's `Zook/` Lean directory holds definitions and **unproved** target propositions: `Zook/HANDOFF.txt` says
  `ComponentTargets`, `ReferenceTargets` and `ContractTargets` "name UNPROVED propositions", and `Zook/Proofs/`
  holds only a README (**V**).
- It also holds an executable reference model of Constr. 6.3 (`Zook/Sumcheck.lean`, `9d9a49ad…`) with `#guard`
  vectors over F_97 (`Zook/Tests/SumcheckVectors.lean`, `5dd75fae…`).
- The Zook side's security rests on the paper's theorems at our parameters, which are not machine-checked. Its
  correctness evidence is agreement with the paper on samples.

| tier | evidence | anchor |
|---|---|---|
| Z-T0 counters | the schedule's rounds, oracle and explicit cells, queries (field cells read), mask-oracle count `N`, and trees equal the Z-1 generator **exactly** at all nine sizes, in both regimes if built | Thm 11.3 and Thm 10.2 formulas (§7.2.2) |
| Z-T1 Lean vectors | Rust Constr. 6.3 over F_97 reproduces every `#guard` value of `Zook/Tests/SumcheckVectors.lean`. The literal weights must fail completeness exactly as the Lean test records (A2). | repo Lean (executable definitions, not proofs) |
| Z-T1 independent model | a Python model of Constr. 11.4 / 6.3 / 9.7 / 7.2 over a small prime field (F_97, F_{2^61−1}), written by someone other than the Rust implementer, from the paper text plus the errata log. It produces byte-exact transcripts for tiny shapes with fixed coins and challenges. | paper |
| Z-T2 completeness | honest proofs accept: tiny shapes exhaustively over challenge patterns; all nine profiles sampled | Thm 11.3 / 10.2 completeness |
| Z-T2 exact HVZK laws | for fixed challenges the view is affine in the coins (up to the product structure), so G03's `law` method (§6.3) applies. Exhaustive over F_5 / F_7 / F_97 at tiny shapes: `law(real, w1) = law(real, w2) = law(sim)`, with the simulator per the Thm 11.3 sketch (L4277–4300), Lemma 6.4, 7.3 and 9.8 | paper (sketch-level for Thm 11.3) |
| Z-T2 char-2 negative control | the same Zook masks over GF(4) or GF(2^8) must **fail** the law test, as G02 showed for the Feb 25 sumcheck mask (G02 §0 item 1). This is also the figure's argument for why Bizook needs different masks. | G02 `checks/mask_checks.py` |
| Z-T2 other controls | OOD answers without the Lemma 9.3 privacy columns change the law; `r_i <` queries breaks Prop. 3.19 ZK; tamper and false-statement rejection | paper |
| Z-T2 op counts | instrumented prover and verifier counts against the paper's `O(·)` forms. Only sanity, since the paper gives no constants. | Thm 10.2, 11.3 |
| review | an independent reviewer audits `zook391` against the paper, row by row (a B02-style table, "Z03"). The errata log (A1–A12) goes to the authors. | – |

**Not possible without new work:**
- any machine-checked statement about the Zook implementation;
- a Lean model of Constr. 11.4 / 9.7 / 7.2, which could be added to `Zook/` as executable definitions (optional,
  2–4 weeks, not proofs);
- authors' confirmation of A1–A11.

---

## 7. Comparison plan

### 7.1 Mini-audit: upstream Flock (prior work) and what `rust/zlock` is

#### 7.1.1 Does upstream Flock ship or describe a ZK or hiding mode of its own? **No.**

Public sources, accessed 2026-11-21. Details are in `checks/flock_public_sources.txt`. Nothing fetched was stored.

| source | evidence (quotes ≤ 15 words) | label |
|---|---|---|
| arXiv 2607.27491v1 (`https://arxiv.org/html/2607.27491v1`), §1.1 Limitations | "the system currently only offers succinctness and not zero-knowledge"; "we expect that zero-knowledge could be added at a relatively low cost" (an expectation, not a construction) | V (fetched) |
| same, §5 Evaluation | "The other systems, including Flock, currently do not." (preceded by "Binius64, Vega-MC support zero-knowledge.") | V |
| arXiv abstract page; ePrint 2026/1329 landing page; Succinct blog (2026-06-25) | no mention of zero-knowledge or hiding for Flock | V |
| `github.com/succinctlabs/flock` (paper artifact; HEAD `a03beba7087f3e910db01535b092773fb4ab5303`, 2026-11-20) | README: "prover and verifier for R1CS-over-GF(2) statements". Code search on the default branch: "zero-knowledge" 0 hits, "blinding" 0. The 6 "hiding" hits are latency/page-fault wording; the 13 "zk" hits are `zk.golf` and `binius-zk` URLs. `pcs/` has no hiding file. | V (`gh api`) |
| `github.com/Layr-Labs/flock-challenge-multi` at `5382d65…` | code search: "zero-knowledge" 0, "blinding" 0, "hiding" 1 (page-fault comment), "zk" 5 (binius64 URLs). Tree at the pinned revision: no `zk.rs`, `hiding.rs`, `HIDING.md`, `zk_relations.rs` or `zk_mask.rs`. | V |
| **not obtained** | the ePrint full text and version list (revision 2026-09-19): HTTP 403 (Cloudflare), not circumvented. Also unread: non-default branches of `succinctlabs/flock` beyond the first branch page; none of the 20 listed names mentions zk/hiding/mask. | U |

**Conclusion.**
- Flock's authors describe Flock as **not zero-knowledge**, and ship no ZK or hiding mode in the paper artifact or in
  the challenge repository at the pinned revision.
- The ZK and hiding code in `rust/zlock` is entirely local, written by this project (§7.1.2).
- Not a user decision, subject to the one residual gap above.

#### 7.1.2 What the checkout `rust/zlock` is (file-level, against the public pinned revision)

- **Method.** Compare git blob SHA-1s: upstream from `gh api …/git/trees/5382d65…?recursive=1` (259 blobs, not
  truncated); local from `git hash-object` (278 files). Output: `checks/zlock_vs_upstream_5382d65.txt`. **V**
- **Same as upstream: 251 files.**
- **Local-only: 19 files.** These are this project's work and are excluded from the paper:
  - `ZLOCK_PROTOCOL.md`, `ZLOCK_STATUS.md`;
  - `flock-core/src/pcs/{hiding.rs, HIDING.md, zk_relations.rs}`;
  - `flock-core/src/{lincheck,zerocheck}/zk_mask.rs`;
  - `flock-prover/src/zk.rs`;
  - `flock-prover/examples/zlock_bench.rs`;
  - six ZK/hiding test files;
  - five `results/` files.
- **Modified: 8 files.** I diffed them against the public pinned content, read through `gh api` into the scratchpad
  only.
  - Module hooks only:
    - `pcs.rs`: `+pub mod hiding; pub mod zk_relations;`
    - `lincheck.rs`, `zerocheck.rs`: `+pub mod zk_mask;`
    - `flock-prover/src/lib.rs`: `+pub mod zk;`
  - Portability (documented in `ZLOCK_STATUS.md`):
    - `ntt/additive_ntt_f128.rs`: two `#[cfg(target_arch = "x86_64")]` gates;
    - `r1cs_hashes/blake3.rs`: NEON `unsafe {}` blocks and comments.
  - Generic-shape panic fix: `prover.rs`, 3 lines, `[1..]` → `.get(1..).unwrap_or(&[])`.
  - `gpu.rs`: test-only edits inside `#[cfg(all(test, target_os = "macos", target_arch = "aarch64"))]`.
  - So the ordinary non-ZK proving and verifying arithmetic is upstream's, by reading the diffs; build-level
    equivalence was not tested.

#### 7.1.3 Upstream Flock as a comparison system

| item | finding | label |
|---|---|---|
| bibliographic identity | §7.8 | V |
| which code is "upstream Flock" | The paper's artifact is `succinctlabs/flock` (paper §5 link; blog). The checkout's upstream is `Layr-Labs/flock-challenge-multi`, a separate, non-fork BLAKE3 proving-challenge repository whose trusted verifier "matches upstream Flock commit `85fc0e7…`" (`rust/zlock/README.md:173–177`). That commit exists in `succinctlabs/flock` (2026-07-17). `5382d65` itself is a bot-validated leaderboard submission (`yukon-autoresearch[bot]`, 2026-11-17), i.e. a prover optimized beyond the paper artifact. | V |
| relation | "Block-diagonal R1CS over GF(2)", `C = I`, i.e. `(A·z) ⊙ (B·z) = z`, with `A = I ⊗ A_0` (`flock-core/src/r1cs.rs:1–10`); Boolean witness packed 128 to a GF(2^128) cell. Paper §3: R1CS over `F_2`, `I_K ⊗ A_0` batches, Boolean witnesses. | V |
| field-valued witnesses | none: no path for a GF(2^128)-valued R1CS witness | A |
| PCS / code | GF(2^128) (binius64-derived), additive NTT, Reed–Solomon, recursive Ligerito, bit-transpose ring switching, zerocheck with univariate skip (`k_skip = 6`) plus lincheck | A |
| ZK | **none** (§7.1.1) | V |
| **ordinary non-ZK entry points in the checkout** (all in files that are SAME as, or only portability/hook-modified from, upstream) | generic: `flock_prover::prover::prove_ligerito(&BlockR1cs, z_packed, &PcsParams, &mut Ch)` (`prover.rs:376`; row-major layout only) with `flock_core::verifier::verify_ligerito(&BlockR1cs, &Commitment, &proof, &dyn LincheckCircuit, &PcsParams, &mut Ch)` (`verifier.rs:53`, SAME). Per-hash: `Blake3Setup::{new, prove_fast, verify}` (`r1cs_hashes/blake3.rs:4696, 4836, 5119`); `KeccakSetup::{new, prove_fast, verify}` (`keccak.rs:870, 956, 980`, SAME; `keccak3.rs:498, 555, 578`, SAME); `sha2.rs` (SAME). Chain and Merkle-path variants exist (`chain_common.rs`, `merkle_path_common.rs`). Upstream benches that drive them: `benches/blake3_proof.rs`, `keccak3_secure_proof.rs`, `sha2_proof.rs` (SAME as upstream). | V |
| security | paper default 100 bits, 120-bit variant in its Table 4. Checkout: Fast/Slim 100-bit (Johnson + OOD + grinding); Secure 120-bit unique decoding, no grinding; PCS-level accounting. The Fast eta differs: TOML 0.02 vs `derive_profile` 0.04 (`ligerito.rs:817–823`). | V (paper, eta), A (profiles) |
| hash | paper: SHA-256 for Merkle and Fiat–Shamir. Checkout default SHA-256; the ranked worker uses BLAKE3 Merkle. | V (paper), A |
| sizes | embedded configs `m = 22..35` only (`ligerito.rs:256`, V). `derive_profile(m, …)` exists for other `m` (`ligerito.rs:817`, V); whether it is validated for `m < 22` is **U**. | V / U |
| harnesses | ranked BLAKE3 harness: x86_64 Linux, 16 threads, writes inside the tree, so run it from a copy. Upstream hash-circuit benches. **No general or random R1CS bench.** `zlock_bench` is local-only and **not used**. | A / V |
| recorded results | `zlock/results/*`: local-only, internal; never cited | V |

**Consequence for a fair comparison.** Flock and Bizook do not prove the same relation in general. Bizook targets
field-valued GF(2^128) witnesses; Flock targets Boolean ones packed 128 per cell. Two honest workloads exist (§7.4).
Flock's row is "**not ZK**" by its authors' statement. This is a ZK system against a non-ZK system, and §7.5 says how
to state it.

### 7.2 Mini-audit: Zook (ePrint 2026/391; `rust/zook`, crate `whir`)

| item | finding | label |
|---|---|---|
| paper | Feb 25 2026 text (PDF `6a2092b7…`): a theory paper. Constr. 6.3 ZK sumcheck, 7.2 base case, 9.7 code switching, Thm 10.2 iterated ZK IOPP ("ZK variant of WHIR"), Constr. 11.4 ZK reduction from R1CS. No implementation section and no benchmark tables: my search of the extract for implementation, benchmark and timing terms finds only asymptotic prover-time statements and the qualitative "concrete efficiency" remark at L1363. The Nov 16 revision was **not obtained** (G02 `SOURCES_FETCHED.txt`). | V (Feb 25), U (Nov 16) |
| characteristic | every ZK clause needs `char F ≠ 2`: the sum-of-univariates mask vanishes in characteristic 2 (G02 §0–§2). The crate enforces it too: "ZK sumcheck requires char(F) ≠ 2" (`src/protocols/sumcheck.rs:82–86`). | V |
| what the crate is | the README is upstream WHIR's. `protocols/zook/mod.rs:1` reads "Zook with overlaid witness masks and a joint mask commitment". Comments cite a "ProveKit Prover Whitepaper … ZO0K", whose section numbers do not match the paper. | V (mod.rs, README), A (citations) |
| benchmarked entry point | `examples/fast_probe` → `mldsa_bridge::Setup`: `w ∈ (F_q^6)^n` with `n ≤ 65,536`, ≤ 64 product triples, subfield membership, one batched linear claim. `Config::derive` with `Mode::Standard`, `DecodingRegime::Unique`, `PowBudget::Forbidden`, `hash::SHA2` (`src/mldsa_bridge.rs:230–262`). The header says "the opening itself is zo0k's standard (non-ZK) mode" with ZK "from the mask and from random pad coefficients" (`mldsa_bridge.rs:1–10`). | V |
| R1CS | **absent**: no `r1cs`, `R1CS` or `spartan` match in `src`, `examples`, `tests` or `benches`. Constr. 11.4 is not implemented; only an experimental CCS example. | V (grep), A (CCS) |
| ZK modes | `Mode::ZeroKnowledge` exists (`params/spec.rs:317`): the ProveKit ZO0K variant, Johnson regime, a PCS / linear-form opening only. The crate's DESIGN says that mode caps near 97 bits at its size, and rejects it. The bridge's own masking layer is "a new construction without a published proof" (`DESIGN.md:1–7`). | V (exists; DESIGN text), A (caps) |
| field and hash | `F_q`, q = 8,380,417; challenges in `F_q[X]/(X^6 − 7)` (~138 bits). SHA-256; unsalted leaves; vendored spongefish Fiat–Shamir. A sweep bench also supports BN254 and a P-256 extension (`benches/zook_sweep.rs:1–12`, V). | A / V |
| security | 110-bit per-step unique decoding, PoW forbidden, own per-step accounting. `fast_probe` defaults to 80 bits without an argument. | V (spec fields), A (rest) |
| tests | `cargo test --offline --locked --release --no-default-features --lib`: 268 passed, 29 ignored, crate unchanged (delegated run) | A |
| relation to the repo's `Zook/` Lean model | `rust/README.md` says the crate corresponds to the `Zook/` Lean model. That model (v1.1 check) is an executable reference of the **paper's** Constr. 6.3 (`Zook/Sumcheck.lean`, "paper §6, Construction 6.3") plus unproved targets (`Zook/HANDOFF.txt`). So the README's correspondence claim is loose: the crate is not the paper protocol. | V (Lean header), A (crate) |

**Verdict.** `rust/zook` is **not** an implementation of the Zook paper's protocol and must not be labelled "Zook" in a
paper table. Its bridge numbers would need the label:

> masked WHIR-style linear-form opening over `F_q` (challenges in `F_q^6`), this repository's construction, ZK
> unproved, not R1CS, 110-bit per-step unique decoding, SHA-256.

**What a fair Zook comparison must use.**
- An **odd-characteristic** field (Zook's ZK needs `char ≠ 2`) of size at least about 2^128, so that query counts at a
  2^-100 target are comparable. Candidates the crate supports: `F_{q^6}` (~138 bits), BN254 scalar (254 bits),
  P-256 extension.
- An **R1CS of the same shape**, not the same statement: same `N = p + q`, `p = 64`, the same sparsity pattern and
  `nnz`, random coefficients in each field.
- A ZK R1CS pipeline on the Zook side: Constr. 11.4 over Thm 10.2's IOPP, or an equivalent.

#### 7.2.1 Decision (v1.1): D-C = Z-2, our own implementation, with Z-1 as its reference

- **Z-2** is the comparison system: `zook391` in the shared workspace (§3, §4.12). It reuses none of `rust/zook`'s
  protocol code.
- **Z-1** comes first. It is the analytic reference that `zook391`'s counters must reproduce exactly (Z-T0, §6.7).
- **Z-3** (an external implementation) is replaced by a question to the authors (§4.12.3); a positive answer would
  add a row, after its own mini-audit.
- **Z-4** (opening layer only) is dropped.

#### 7.2.2 Z-1 analytic table (built in phase Z0, before any Zook code)

**Generator** [PLAN]: `evidence/RUST_ADAPT/zook_params.py`, a future task. Exact rationals, bounded loops, in the
style of `g03_params.py`.
- **Input:** `N = 2^k` (`k = 16..24`), `p = 64`, the A1 option (literal: `ℓ = n0 = 2^k`; adapted: `2^k` cube), the
  regime (UD / LD), `|F|` from D-K, and the code and folding settings of §4.12.2.
- **Output per size:** the columns below, plus the full parameter vector (rates, `k_i`, `t_i`, `t_ood,i`, `ℓ_zk`,
  `r_i`, `δ_i`, `δ_zk`) and the RBR ledger, every term and the sum, with `Σ ≤ 2^-100`.

**Formulas** (the paper's, composed by Thm 4.5, i.e. summed):

| quantity | R1CS IOR (Thm 11.3) | IOPP (Thm 10.2) |
|---|---|---|
| rounds | `O(log ℓ)` (A5: our explicit merging, stated by the generator) | `K + 3(n−1) + 2` |
| oracle cells | `m·ι + 3(log ℓ+1)·m_in^zk·ι_in^zk + (log ℓ+1)·m_out^zk·ι_out^zk` | `Σ_{i<n} 2^{k_{i+1}}·m_{i+1}·ι_{i+1} + m_n·ι_n + (N + Σ k_i)·m_zk·ι_zk` |
| explicit cells | `(log ℓ+1)·(ℓ_out^zk + 1) + 4`. Count `ĥ_j` as `max(3, ℓ_out^zk)` coefficients if A3 applies here too: **U**, to check | `Σ_{i<n}(k_i·ℓ_zk + t_ood,i + 1) + ℓ_n + r_n + N·(ℓ_zk + r_zk)` |
| queries (symbols) | none (queryless) | `Σ_i t_i + N·t_zk`, converted to **field cells read** = symbols × alphabet width (`2^{k_i}·ι_i` or `ι_zk`), with repeats counted, as in Bizook's `readBound` |
| mask oracles carried | `n = 4(log ℓ+1)` | `N = n + K` |
| Merkle trees (compiled) | one per oracle message, per §4.10 | idem |

**Table skeleton** (values are **TBD by Z0**; Bizook's columns are the Lean/SPEC numbers of §2.2):

| `N` | Bizook rounds / reads / proof cells (T or [COMP]) | Zook-UD rounds / reads / proof cells | Zook-LD (if admissible) | Zook params (`n`, `k_i`, `t_i`, `t_ood`, `ℓ_zk`) |
|---|---|---|---|---|
| 2^16 | 31 / 5,637 / 299,630 (T) | TBD | TBD | TBD |
| … | §2.2 | TBD | TBD | TBD |
| 2^24 | 49 / 9,757 / 76,059,305 (T) | TBD | TBD | TBD |

**Labels.**
- Bizook: "Lean (V04/H04)", or "[COMP]" at the four pending sizes.
- Zook: "analytic, our instantiation of ePrint 2026/391 Thm 10.2/11.3 (Feb 25 text) at the stated parameters; paper
  theorems, not machine-checked".

Both columns are IOP-level field-cell counts. They are never mixed with bytes or times.

### 7.3 Existing comparison harnesses

| harness | finding | label | decision |
|---|---|---|---|
| `rust/comparisons` | links `flock-core` and **`bizook3`** (`../bizook`). Workload: a linear-form opening of a random GF(2^128) vector at 16,384 and 65,536 cells. The Flock side is `pcs::hiding` at Secure 120; the Bizook side is SHA-256 at "110 bits per round". RESULTS.md itself says this "is **not** a complete Zlock versus Bizook protocol comparison" and that security configurations differ. | V (RESULTS header), A (rest) | **withheld**: old protocol (B02 D1, D22); unequal security |
| `rust/experiments/zlock-bizook` | a Boolean-circuit masked-sumcheck prover over the `bizook3` backend; vendors only Flock's field and fold kernels; `QUERY_BITS = 110` unproved; documented commands point at the now-different `rust/zlock` | A | **withheld**: neither Flock nor the analysed Bizook (`ZLOCK_STATUS.md:13–14`, V) |

### 7.4 What a fair comparison holds equal, and what it cannot

**Bizook vs Flock: two workloads** (decision D-E).

- **W-Bool (same statement, Boolean).** Flock's own hash circuits (BLAKE3, Keccak, SHA-2; `r1cs_hashes/*`) at `2^m`
  wires.
  - Bizook proves the **same** statement over GF(2^128): the same 0/1 matrices, `C = I`, **plus Booleanity rows
    `z_i·z_i = z_i`** wherever Booleanity is not implied.
  - **v1.2, resolved from source for BLAKE3** (§7.9.3).
    - Every non-input row is an AND of GF(2)-affine forms or a linear identity, so only the input wires need
      Booleanity.
    - Flock's input rows are `z·1 = z` (`blake3.rs:491–497`). Replacing them with `z·z = z` adds Booleanity at **no
      extra rows**.
    - A compression needs 15,408 rows (plus one shared constant), within Flock's `2^14` block. So `N' ≤ 2^m` and no
      doubling is needed.
  - Overlap with the theorem's sizes: Flock native configs `m ≥ 22`; Bizook `N' ≤ 2^24`. That gives
    **`m ∈ {22, 23, 24}`**, i.e. 256 / 512 / 1,024 compressions. Flock's dense matrices are a cost issue for Bizook's
    `Θ(nnz)` verifier (§7.9.3), and a sparse re-encoding may be needed.
  - SHA-256 and Keccak need the same check against `sha2.rs` and `keccak.rs`; it was **not** done (**U**).
  - The paper must state that Bizook commits field cells where Flock packs 128 bits per cell. This workload is
    Flock's design point.
- **W-Field (native workloads, different relations).** Bizook on field-valued GF(2^128) R1CS at `N = 2^16..2^24`,
  next to Flock on Boolean R1CS with `N` constraints.
  - Labelled "**different relations**; per-constraint cost only".
  - A same-statement variant (GF(2^128) arithmetic as a Boolean circuit for Flock, about 16K AND gates per
    multiplication) is possible, but it is the mirror image of W-Bool's unfairness and is optional.

**Bizook vs Zook.** Same shape, different field (§7.2). Labelled "different field and statement, same R1CS
dimensions and sparsity".

**Never equal, so always shown separately:**
- the field and its arithmetic cost (carry-less GF(2^128) vs odd prime);
- the security basis: Bizook's Lean-proved ideal-IOP `Σκ ≤ 2^-100` with unique decoding and no grinding, vs each
  system's own (unproved, or PCS-only) accounting;
- ZK status.

**Security parity rule** (decision D-G) [PLAN]. Each system runs at its own declared target `≥ 100` bits:
- unique decoding where offered, and no grinding, so the numbers stay comparable;
- Flock Secure (120 UD) as the primary Flock row, and Flock Fast (100, Johnson + OOD + grinding) as a secondary row;
- the basis of every figure stated in a column.

### 7.5 What may be put side by side, and with which labels

**Same table, same machine, same thread count:**
- prove time (online, excluding witness generation and index preprocessing; both reported separately);
- verify time (including `V_in`: reading `x` and `idx`);
- serialized proof bytes (everything the verifier receives except the statement);
- peak memory.

**Comparison rows (v1.1; the only systems in the paper's benchmark):**

| row | ZK? | field | relation | security claim rests on | code measured |
|---|---|---|---|---|---|
| **Bizook** (this work) | **yes**: HVZK of the ideal IOP, privacy 0, **Lean** (M07/M08, H04); compiled ZK **not** proved (§4.11) | GF(2^128) (char 2), pentanomial, `β_j = x^j` (D33 status stated) | square R1CS, field-valued witness, `p = 64`, `N = 2^k` | ideal-IOP knowledge error `Σκ ≤ 2^-100`, unique decoding, **Lean** (V04/H04) at 2^16/19/20/23/24; [COMP] at 2^17/18/21/22 until L-4; compiled soundness **not** proved | `rust/r1cs-zk/bizook` |
| **Flock** (Bünz, Rothblum, Wang; prior work) | **no**: "currently only offers succinctness and not zero-knowledge" (authors, §7.1.1) | GF(2^128) arithmetic over a GF(2) relation (Boolean witness packed 128 per cell) | block-diagonal R1CS over GF(2), `C = I`, batches of one circuit | the authors' analysis: 100-bit default (paper), 120-bit Secure variant; PCS-level Ligerito accounting (Johnson + OOD + grinding for Fast; unique decoding for Secure); paper proofs; SHA-256 per the paper | upstream code through the **ordinary non-ZK entry points** (§7.1.3), from the paper artifact or the pinned checkout (decision D-D) |
| **Zook** (Chiesa, Fenzi, Weissenberg; prior work), our implementation | **yes**: HVZK by the paper's theorems (perfect for RS ZK encodings); paper proofs, sketch-level for Thm 11.3; compiled ZK **not** proved | odd characteristic, `|F| ≈ 2^128` (D-K) | square R1CS of the same shape over `F_odd` (literal `ℓ = n0` padding or adapted, D-M): **same shape, not the same statement** | RBR knowledge soundness by the paper's Thm 10.2/11.3 at our Z-1 parameters (UD or LD, D-L), sum `≤ 2^-100`; paper proofs, not machine-checked; compiled soundness **not** proved | `rust/r1cs-zk/zook391`, labelled "our implementation of ePrint 2026/391, not reviewed by its authors" |

`rust/zlock`'s `flock_prover::zk`, its `pcs::hiding` and every zlock result are **internal experiments, not in the
paper**.

**Labels on every row:**
1. ZK status, as in the table above.
2. Field and witness type.
3. Relation and workload, with `N` constraints, `N` variables, `nnz` and committed cells.
4. Security claim and basis: IOP-level vs PCS-level; unique vs list decoding; theorem cited; grinding bits; hash.
5. Hardware, OS, rustc, flags, threads.
6. Trials and statistic.

**Never side by side:**
- Bizook's Lean field-cell counts (reads `≤ 9,757`, proof cells, rounds) next to other systems' **bytes**;
- any `bizook3`, `rust/comparisons` or `experiments` number;
- any credential composite;
- any ratio "faster than Flock" whose numerator and denominator differ in ZK status, unless the non-ZK label sits in
  the same sentence;
- numbers from different machines in one ratio.

**IOP-level table** (separate). Bizook's Lean/B01 counts (§2.2), next to Zook's Z-1 analytic counts (§7.2.2), which
`zook391` reproduces exactly. Flock's IOP-level counts are not computed by its repo, so Flock has no row there unless
derived.

**ZK vs non-ZK honesty rule.**
- Flock appears **only** as a non-ZK baseline.
- Every sentence or ratio that compares Bizook or Zook with Flock states, in the same sentence, that Flock is not
  zero-knowledge and proves Boolean relations.
- No "ZK overhead" for Flock is reported, because no ZK Flock by its authors exists (§7.1.1).

### 7.6 Benchmark protocol [PLAN]

1. **Revisions pinned by content hash** (no git at the Lake root): the `bizook` crate, SPEC, table source, `Cargo.lock`
   of every system, rustc version.
2. **Builds.** Release, `lto = "fat"`, `codegen-units = 1`, the same `target-cpu` policy for all systems (state it),
   `--offline --locked`, target directories outside the repository.
3. **Machine.**
   - Primary: the Apple M1 Pro (8 cores, 16 GiB, macOS 27.0.1, rustc 1.100.0-nightly 2026-08-25; recorded in §10),
     **single thread** for every system. Flock via `RAYON_NUM_THREADS=1` and its single-thread verifier, checked by a
     thread-count probe (§7.9.5).
   - **Serial first (D-F, user, v1.2):** every system is run single-threaded before any multi-thread run.
   - Optional later: a multi-thread run on one machine for all three systems, in a separate table.
   - The snark.fast leaderboard (16-thread x86, 2^18 compressions) is external context only. Our Flock numbers come
     from running the leaderboard's code ourselves (§7.9.5).
   - Record load average before each trial set; abort the set if it is above a threshold (decision).
4. **Sizes.**
   - Bizook: all nine `N = 2^16..2^24` profiles. The four [COMP] sizes are marked until L-4.
   - Flock: `m = 22..24` natively; smaller `m` only if D-H allows derived configs.
   - Zook (`zook391`): all nine sizes at the Z-1 parameters, Zook-UD first, Zook-LD if admissible (D-L).
5. **Trials.** One excluded warm-up, then ≥ 10 measured trials (≥ 5 at 2^24). Report the median and min–max. Raw
   per-trial JSON is kept, and no trial is discarded.
6. **Measured intervals.**
   - `setup` (index preprocessing; `V_set`);
   - `prove` (from `(x, w)` plus prepared index to proof bytes);
   - `verify` (from `(x, idx, proof)` to the bit, `V_in` included);
   - bytes from the serialized proof.
   - Witness generation is separate (Flock harnesses mix it in; use the "prove" figure, not "end-to-end").
7. **Correctness gates per trial.** The proof verifies. A tampered copy is rejected. The proof-byte formula (BD-3)
   matches.
8. **Flock specifics** (v1.1).
   - **Harness.** A thin harness crate in our workspace (`rust/r1cs-zk/bench-flock/`) calls only the ordinary
     entry points of §7.1.3:
     - `Blake3Setup` / `KeccakSetup` / SHA-2 setups with `new` → `prove_fast` → `verify` for W-Bool;
     - `prove_ligerito` / `verify_ligerito` for generic `BlockR1cs` workloads.
   - It never links `flock_prover::zk`, `pcs::hiding` or `zlock_bench`.
   - **Timed interval:** `prove_fast` / `prove_ligerito` and `verify` only. Witness generation and setup are timed
     separately.
   - **Profile:** Secure (120, unique decoding) primary; Fast (100) secondary. Both state the hash (the paper uses
     SHA-256).
   - **Source code** (D-D, v1.2): the leaderboard's repository `Layr-Labs/flock-challenge-multi`, pinned `5382d65`
     (= `rust/zlock`'s pin) or a stated newer validated revision, built pristine or from the checkout's ordinary paths
     (§7.1.2). The paper artifact `succinctlabs/flock` is cited, and its `main` now differs (`F_{2^256}` config, §7.9.2).
   - Whichever is chosen, the paper cites the paper artifact (§7.8), and states the revision benchmarked.
9. **Output.** One JSON schema for all systems: system, version hash, ZK label, field, relation, workload, `N`, `nnz`,
   security label, threads, hardware, per-trial times, bytes, RSS. A Python aggregator produces the tables, and a
   B03-style audit signs off before anything enters the paper.

### 7.7 What stays withheld

- Every B02 §6 number (B-1…B-18).
- `rust/comparisons/RESULTS.md` and `results-*.txt`, `rust/experiments/zlock-bizook/results/*`,
  `rust/zlock/results/*`, `rust/zlock/ZLOCK_STATUS.md` tables and README leaderboard scores: **internal experiments,
  never in the paper** (v1.1 user instruction).
- Any measurement of `flock_prover::zk` or `pcs::hiding`: internal only.
- Any number from `rust/zook` (crate `whir`): it is not the paper's protocol (§7.2); internal only.
- Any new Bizook number until P0–P6, T0–T2 and B03 are done.
- Any number at the four [COMP] sizes is labelled "profile not yet Lean-covered" until L-4.
- Any compiled-security or "ZK argument" claim beyond §4.11.

### 7.8 Bibliography attribution (v1.1)

Public sources accessed 2026-11-21 (`checks/flock_public_sources.txt`). Nothing fetched was stored, so only URLs and
commit SHAs are recorded.

**Flock.**
- **Cite:** B. Bünz, R. D. Rothblum, W. Wang. *Flock: Fast Proving for Batch Boolean Computations.*
  - IACR Cryptology ePrint Archive, Paper 2026/1329: "Preprint"; received 2026-06-28, revised 2026-09-19.
  - Also arXiv:2607.27491 [cs.CR], v1 29 Jul 2026. Its comment points to ePrint for the up-to-date version.
- **Affiliations:** Bünz NYU and Espresso Systems; Rothblum Succinct; Wang NYU.
- No venue is listed on either page. The 2026-09-19 ePrint PDF was **not** read (HTTP 403); a human should check
  that title and authors are unchanged.
- **The paper's artifact** is `https://github.com/succinctlabs/flock`. It is linked in the paper's §5 ("prototype
  Rust implementation of Flock and benchmarking scripts") and in Succinct's blog post of 2026-06-25.
  - Not a fork; Apache-2.0 per GitHub, with README dual MIT/Apache.
  - HEAD `a03beba7087f3e910db01535b092773fb4ab5303` (2026-11-20). No tags or releases.
  - Cite the URL together with the commit actually benchmarked.
- **The pinned checkout's upstream** is `https://github.com/Layr-Labs/flock-challenge-multi` at
  `5382d65cbabe2e17df916593eeaebcea2df1f7b3` (2026-11-17, `yukon-autoresearch[bot]`).
  - It is a separate, non-fork BLAKE3 proving-challenge repository, created 2026-08-14.
  - Its trusted verifier tree "matches upstream Flock commit `85fc0e7…`", which exists in `succinctlabs/flock`
    (2026-07-17).
  - It is **not** the paper's artifact. If benchmarked (D-D options b/c), state it as "Flock prover optimised in the
    Layr-Labs challenge, revision `5382d65`", alongside the paper citation.
- The checkout's `Cargo.toml` and `LICENSE-MIT` credit "Succinct Labs, Benedikt Bunz, and William Wang" (**V**).
- **Third parties, not cited as Flock:** `flock-zorch` (PyPI) is a third-party GPU prover (search result only, **U**).

**Zook.**
- **Cite:** Alessandro Chiesa, Giacomo Fenzi, Guy Weissenberg (all EPFL). *Zero-Knowledge IOPPs for Constrained
  Interleaved Codes.* IACR Cryptology ePrint Archive, Paper 2026/391.
  - Version used: February 25, 2026. Authors and date are from the title page of the stored PDF (sha256 `6a2092b7…`,
    Wayback capture, per G02 `SOURCES_FETCHED.txt`) (**V**).
  - The Nov 16 revision is unread.
  - The Flock paper cites the same title as "[CFW26]" (**V**).
- Our implementation is cited as this paper's artifact (`rust/r1cs-zk/zook391`), "not reviewed by the authors".

### 7.9 Flock anchored to the snark.fast leaderboard (D-D, D-F; v1.2) and the scale question

#### 7.9.1 Leaderboard facts, re-verified 2026-11-21

| relayed claim | status | evidence |
|---|---|---|
| `snark.fast` redirects to `yukon.org/flock`, "Flock Challenge" | **V** | HTTP 301 to `https://www.yukon.org/flock`; page title "Flock Challenge — SNARK.fast". The page body is client-rendered ("Loading page"), so its figures could **not** be read by fetching it. |
| 2^18 = 262,144 BLAKE3 compressions per timed proof; score = 262,144 / median of 100 measured trial seconds; 500,000-byte proof limit; dedicated c7i.4xlarge (Sapphire Rapids, Xeon Platinum 8488C), 16 vCPU / 32 GB, Ubuntu 24.04, all `nproc` threads, Rust 1.97.0, `target-cpu=native` | **V** from the repository the leaderboard names | `rust/zlock/README.md` ranked-contract table and lines 100–118 (pinned copy); the challenge repo's HEAD README has the same baseline line |
| launch baseline ≈ 381,080/s | **V** | README: "a mean of **381,080 verified BLAKE3 compressions per second**" |
| current best 2,297,540/s, proofs ≈ 429 KiB | **U** (page unreadable) | Local record: `rust/experiments/zlock-bizook/results/leader-source-20261118.json` gives `officialScore` 2,273,514.81 for submission `c0202046…` at commit `5382d65` (the `rust/zlock` pin), published 2026-11-17. The challenge repo has a newer validated submission, `4e7f729f5db6` (2026-11-21, `gh api`, **V**); it may be the relayed figure (**U**). |
| Apple Silicon track | **U** | not in the repository README; page unreadable |
| Flock is not ZK | **V** | §7.1.1 |

#### 7.9.2 Security configuration of the leaderboard runs (from source, not from the note)

- **Worker.** `benchmark-tools/worker/src/main.rs:22–29` calls `Blake3Setup::new(1 << log2_size)`, sets
  `merkle_hash = BLAKE3`, and uses `FsChallenger::with_hash(DOMAIN, BLAKE3)`. This file is identical at `5382d65` and
  at the challenge HEAD `4e7f729`.
- **Profile.** `Blake3Setup::new` → `with_log_inv_rate(n, 1)` → `LigeritoProfile::Fast` (`blake3.rs:4696–4707`).
- **Size.** `m = 14 + 18 = 32` selects the embedded `configs/ligerito/m32_fast.toml` (`ligerito.rs:246–259`).
- **That file** has blob `2aa717b9…` and is identical at `5382d65`, at `4e7f729`, and at upstream Flock `85fc0e7`, the
  commit the trusted verifier's tree is stated to match. **V**, by blob hash. The paper artifact's `main` now has a
  different `m32_fast.toml` (`field = "f256"`, `hash = "blake3"`, 244 L0 queries, 16 grinding bits).
- **Contents** (**V**):
  - `analysis_version = "johnson_ood_row_union_over_bchks25_thm_4_6"`, target 100 bits, `field = "f128"`;
  - six levels, every one `regime = "johnson_ood"` (list decoding in the Johnson regime, `eta = 0.02`);
  - **L0:** rate 1/2, **218 queries**, **`ood_samples = 0`**, **`fold_grinding_bits = 19`**,
    `expected_eps_pg_bits = 81.0`;
  - **levels 1–5:** `ood_samples = 1` each, queries 106 / 71 / 53 / 43 / 36, fold grinding 14 / 11 / 8 / 6 / 4 bits.
- **Reading.** The note "Johnson+OOD, L0 queries 218" is correct, with three precisions:
  1. list decoding at every level;
  2. OOD samples at levels 1–5 but **none at L0**;
  3. **proof-of-work grinding** lifts the L0 proximity-gap term from 81 to 100 bits.

  Each error term targets 100 bits separately. The accounting is PCS-level, relies on BCHKS25 Thm 4.6, and is a paper
  analysis.
- Whether the prebuilt trusted verifier embeds exactly this TOML is **U**. It is built from the non-public commit
  `7b3c050`.

**Consequence for security parity (D-G).**
- The leaderboard profile is **not** on Bizook's footing. Bizook uses unique decoding, no grinding, the **sum** of
  every IOP term `≤ 2^-100`, and Lean proofs.
- Rows to show:
  - "Flock (leaderboard profile: Johnson + OOD, 19-bit grinding at L0, per-term 100-bit target, PCS-level)", exactly
    so labelled;
  - "Flock Secure (120-bit unique decoding, no grinding)" as the closest parity row.
- Whether Bizook or Zook should also get list-decoding rows is D-L, on **HOLD** until `evidence/LD_STUDY` reports.

#### 7.9.3 Constraint counts for 2^18 BLAKE3 compressions

| system | per compression | 2^18 compressions | basis |
|---|---|---|---|
| **Flock** (leaderboard circuit) | one block of `2^14 = 16,384` slots, 15,409 used. `C = I` rows. **10,416** AND (carry) rows; the rest are input, linear-identity and output rows. A/B are densely substituted: the per-block CSC transpose is "~21 M nonzeros" (comment, `blake3.rs:4732`; **U** as an exact count). | `m = 32`: `2^32 = 4,294,967,296` slots, of which `4,039,376,896` are used | **V**, `blake3.rs:1–60, 110–113, 190–200, 480–500` |
| **Bizook**, verbatim embedding | Flock's 0/1 rows act identically over GF(2) ⊂ GF(2^128), since XOR is addition in characteristic 2. Flock's input rows `z·1 = z` become `z·z = z`, which enforces Booleanity at no extra rows. One shared constant goes in a public input `x_0 = 1`. That gives **15,408** rows and variables per compression. | `2^18·15,408 + 1 = 4,039,114,753 ≈ 2^31.91`, so `N = 2^32` | **V** (arithmetic from source constants). nnz inherits Flock's density, which Bizook's `Θ(nnz)` verifier and `2·nnz` prover cannot afford. |
| **Bizook**, sparse encoding | sums and words materialised: roughly `56 G × (6 ADDs × 31 carries + 128 lin rows) + 896 inputs + 512 outputs ≈ 1.9·10^4` | `≈ 5·10^9` | **U** (estimate) |
| **Zook** (odd field) | XOR costs one product per bit; ADDs are done by bit decomposition. Roughly `56 G × 266 + 512 output XORs + 896 input Booleanity ≈ 16,304` | `≈ 4.27·10^9` | **U** (estimate) |

**What fits** under the proved Bizook cap `N ≤ 2^24` (`p = 64`):
- Bizook: **1,088** compressions verbatim, about 880 sparse.
- Zook: about 1,029 (estimate).
- In powers of two: **256 / 512 / 1,024 compressions** need 3,944,448 / 7,888,896 / 15,777,792 rows. That is Bizook
  `N = 2^22 / 2^23 / 2^24` (2^22 is [COMP] pending L-4) and Flock `m = 22 / 23 / 24`, whose embedded configs exist.
- **This is the overlap. It is 256× below the leaderboard's 2^18.**

#### 7.9.4 Could Bizook "just handle more"? (user question; computed, not recalled)

**(a) The largest `N` at which the SM-R family meets 2^-100 over GF(2^128).**
- Method: a read-only sweep of the SPEC v3.4 rule with the SPEC generator (`checks/size_limit.{py,out}`, calling
  `g03_params.sm_budgeted_both`, rule `dpmu`, `p = 64`).
- **Both G-4 ledgers (the v3.4 criterion): up to `N = 2^25`.**
  - `k = 25`: `λ_q = 104`, `S = 5`, `μ = (4,4,4,4,1)`, 10,103 reads, 152,117,248 oracle cells, column-union margin
    0.370 bits.
  - From `k = 26` the column-union ledger fails for **every** `λ_q ∈ [101, 129]` (best `2^-99.913`), and loses one bit
    per doubling of `N`.
- **Factor-1 ledger alone:** passes through `2^27` (`2^-100.819`) and fails at `2^28`.
- Shapes exist at every `k ≤ 36`, so the layout is **not** the limit.
- **What limits it.** The fold-round terms `(factor·n_s + 2)/|F|`. Under column union, level 0 contributes
  `15·n_0/|F|` with `n_0 = 2^{k−2}`: `2^-100.09` alone at `k = 26`, independent of `λ_q`. Only a larger field (or
  another code or ledger) lifts it.
- `2^25` is [COMP] only. The frozen Lean statement carries `p + q ≤ 2^24` and `RS.smrExps`.
- Upstream Flock's `main` config has moved to `F_{2^256}` (§7.9.2), which is consistent with field-size pressure at
  large `m` (my interpretation, **U**).

**(b) Memory at the 2^18-compression size**, one 128-bit element per wire, `N = 2^32`. Generator shape at `k = 32`,
`λ_q = 129`; that shape **fails** the budget.

| | Bizook (unpacked) | Flock (packed, `m = 32`) |
|---|---|---|
| witness | `2^32` cells = **64 GiB** | `2^25` cells = **0.5 GiB** |
| committed oracle | 19,470,520,320 cells (4.53 N) ≈ **290 GiB**, of which level 0 is 256 GiB | L0 codeword at rate 1/2: `2^26` cells = **1 GiB** (plus smaller levels) |
| prover tables | front zero-check tables `4·2^32` cells = 256 GiB (streamable) | – |
| prover multiplications | `≈ 2.5·N·log₂N ≈ 3.4·10^11`, plus `2·nnz` (B01's bound, extrapolated outside its range; **U**) | – |

**Conclusion.** Raising the cap does **not** suffice:
- soundness over GF(2^128) stops at 2^25 under both ledgers (2^27 under factor 1 alone);
- the committed data is about 290× Flock's (128× from packing, the rest from rate and levels);
- the Lean statement stops at 2^24.

**Options:**
1. **A smaller batch:** ≤ 1,088 compressions at 2^24, 1,024 as a power of two, or 2,177 at 2^25 ([COMP] only).
2. **A packing front end** (bit packing or ring switching in the style of Flock and Binius): new protocol work, needing
   a new theorem outside the proved statement.
3. **An honest "not comparable at this scale" row**, citing the leaderboard only as context.

**Recommendation: 1 + 3.**

#### 7.9.5 What the leaderboard is used for (D-D with D-F)

- **Which Flock code:** the leaderboard's repository `Layr-Labs/flock-challenge-multi`.
  - Pinned `5382d65`, the Nov 17 leader and `rust/zlock`'s pin, used through its ordinary entry points only.
  - Or a newer validated revision such as `4e7f729`, stated explicitly.
- **Which workload:** BLAKE3 compressions through `Blake3Setup::{new, prove_fast, verify}`, at 256 / 512 / 1,024
  compressions.
- **How it is measured (D-F, user):**
  - serial first: one thread for every system, on the same machine as Bizook and Zook;
  - Flock with `RAYON_NUM_THREADS=1`. `init_perf_thread_pool` respects it (`flock-core/src/lib.rs:73–74`, **V**).
    Whether the zerocheck "half-pools" (`smt_split`) also stay single-threaded is **U**: verify with a thread-count
    probe before trusting serial numbers.
- **The leaderboard score** (16-thread x86, 2^18 compressions, multi-process harness) is **external context only**.
  It never shares a table column or a ratio with our numbers.

### 7.10 Workloads the user expects (D-E; v1.2) and the Zook field (D-K revisited)

Per-system constraint counts. "**V**" is from source; "**U**" is my plan-level estimate from the stated formula;
literature figures are deliberately **not** used.

| workload | nature | Flock (Boolean, packed 128 per cell) | Bizook (GF(2^128), one element per wire, `N ≤ 2^24`) | Zook (odd field, one element per wire) |
|---|---|---|---|---|
| **SHA-256 hash chain** | Boolean: XOR, Ch/Maj, 32-bit ADDs | `2^15` slots per compression, 31,401 used (`sha2.rs:57, 118`, **V**); chains supported (`chain_common.rs`, **V**) | ≈ 31,400 rows per compression verbatim (nnz **U**): **534** compressions at 2^24 | ≈ 3.2·10^4 per compression (**U**: 64 rounds × ≈360 + schedule 48 × ≈162 + feed-forward + inputs): about **526** at 2^24 |
| **BLAKE3 batch** (leaderboard) | Boolean | 15,409 / 16,384 slots (**V**) | 15,408 rows: **1,088** at 2^24 (§7.9.3) | ≈ 16,304 (**U**): about 1,029 |
| **ECDSA-P256 verification** | 256-bit prime-modular | no circuit in the repository. Boolean emulation ≈ `5.5·10^3` modmuls × ≈ `2·10^5` products ≈ **`10^9`** (**U**) | the same Boolean emulation, ≈ 2^30 rows: **out of range** (above 2^24 and above the 2^25 soundness cap) | **native** if the field contains `F_{p256}`. `F_{p256}` itself has 2-adicity 1, so use `F_{p256^2}` (2-adicity **97**, computed). Roughly `2·10^3`–`3·10^3` (affine double-scalar mult with witness slopes) + 512 scalar bits + non-native mod-`n` steps ≈ **`5–10·10^3`** (**U**), padded to the 2^16 profile. One check is needed: that intermediates are forced into `F_p` (they are uniquely determined from `F_p` inputs; **U**). |
| **ML-DSA-65 verification, hashing part** (SHAKE: ExpandA, `tr`, `µ`, `c̃`) | Boolean (Keccak-f[1600]) | `2^16` slots per permutation, 42,560 used (`keccak.rs:437, 452`, **V**); about 170 permutations (**U** count) → `m = 24` | ≈ 7.2·10^6 rows verbatim (dense) or ≈ 1.3·10^7 sparse (**U**): **fits 2^23–2^24** | ≈ 1.47·10^5 per permutation (**U**: XOR and χ cost products) × 170 ≈ 2.5·10^7: **above 2^24** (about 114 permutations fit) |
| **ML-DSA-65 verification, arithmetic part** (mod `q = 8,380,417`: NTTs, `A·z`, `c·t1·2^d`, norm and hint checks) | 23-bit prime-modular | no circuit. ≈ 2.8·10^4 mod-`q` mults × ≈ `2–3·10^3` Boolean products ≈ **`7·10^7`** (**U**) | non-native, ≈ `7·10^7` (**U**): **out of range** (≈ 4× above 2^24) | **native** in a field containing `F_q`: ≈ 2.8·10^4 products + ≈ 6.4·10^4 range-check bits ≈ **`10^5`** (**U**), i.e. the 2^17 profile |

**Reading.**
- SHA-256 chains and BLAKE3 batches are comparable across all three systems at ≤ 2^24, at about 500–1,000
  compressions.
- ECDSA-P256 is a Zook-only workload at these sizes.
- ML-DSA must be **split**:
  - the hashing part is natural for Bizook and Flock, and fits Bizook at 2^23–2^24;
  - the arithmetic part is natural for Zook.
- So no single ML-DSA proof is comparable across all three systems. Each part is compared where it fits, and the
  split itself is stated.

**D-K revisited (Zook field per workload)** [PLAN]. The codebase is field-generic, so Zook is instantiated per
workload:

| workloads | field | why | caveat |
|---|---|---|---|
| hash chains, BLAKE3, generic R1CS | `F_{p^2}`, `p = 2^64 − 2^32 + 1` | `|F| ≈ 2^128`; 2-adicity 33 (computed) | – |
| ECDSA-P256 | `F_{p256^2}` | 2-adicity 97 | needs an `F_p` subfield argument |
| ML-DSA arithmetic | `F_{q^k}` with `k = 6` (as `rust/zook` uses) | contains `q` | 2-adicity of `q^k − 1` is only 13–16 for `k ≤ 8` (computed), so power-of-two multiplicative RS domains stop near 2^14. Zook re-encodes into a fresh code at every switch (Constr. 9.7), so domains need not nest, and a **mixed-radix** domain inside `F_q^×` (order `q − 1 = 2^13·3·11·31`) can reach about 2^23 cells. That is enough for the ≈ 2^17 arithmetic part. It is engineering work (mixed-radix NTT), not research. How `rust/zook` itself encodes over `F_q` was **not** checked (**U**). |

Per-field engineering is part of Z1's effort (§4.0). Each extra field adds about 3–5 days (**U**).

---

## 8. Go/no-go list for the user

**Cheap (days; low risk):**
- crate skeleton and provenance copy;
- profile tables, rule and counters (T0 is already reproduced at nine sizes by `checks/profile_numbers.py`);
- per-level domain offset (IC-8);
- salted Merkle and the FS transcript;
- P04 per-sample identity tests;
- Lean L-1 and L-3;
- Flock runs at `m = 22..24` through the ordinary non-ZK entry points with a thin harness (§7.6 item 8);
- the Z-1 generator skeleton (formulas of §7.2.2) once D-K/D-L/D-M are decided.

**Moderate (weeks):**
- the R1CS front end and the IOP core (P3);
- the factored kernel (P4);
- the Python-to-JSON vector generator (T1);
- the exact-law harness port (T2);
- reference extractor and simulator;
- the comparison harness and JSON schema;
- B03 re-audit;
- V04 extension (L-4); B01 re-pin (S-1);
- the Zook side Z0–Z7 (§4.0): Z-1 parameters and ledger, odd field and multiplicative RS, Constr. 6.3 / 9.7 / 7.2 / 11.4, the composition schedule, the independent Python model, law tests, the Z03 review.

**Research problems (no schedule promised):**
- R-1: compiled security of Bizook (a Fiat–Shamir compiler theorem matched to the Lean ledger; hiding of salted
  Merkle; compiled ZK). Not needed to *run* benchmarks; needed to *claim* a secure argument.
- R-2: pentanomial irreducibility in Lean without `native_decide` (L-2).
- R-3: the faithfulness of `zook391` to the authors' intent. The A1–A11 points (§4.12.3) can be settled only by the
  authors or the Nov 16 text; a review by the authors is not in our control.
- R-4: a proven RS mutual-correlated-agreement bound up to the Johnson radius at our parameters, needed for Zook-LD
  (D-L). If no citable theorem fits, Zook-LD stays out of the main table.
- R-5: Lean-executed transcripts (L-5): engineering with evaluation-cost risk.

**Revised go/no-go (v1.2, concise):**
- **GO now (cheap):** the workspace; Bizook P0–P2; the Z0 generator; Flock runs of the leaderboard code serially at
  256 / 512 / 1,024 BLAKE3 compressions, Secure and leaderboard profiles.
- **GO (weeks):** Bizook P3–P7; Zook Z1–Z7 with adapted primary and literal variant; the SHA-256 and BLAKE3 workloads
  in all three systems; the ML-DSA split parts where each fits; ECDSA in Zook.
- **NO-GO as stated:** any Bizook number at the leaderboard's 2^18-compression scale. It needs `N ≈ 2^32`, which is
  beyond the GF(2^128) soundness cap of 2^25 (both ledgers), costs ≈ 290 GiB of oracle, and is outside the Lean
  statement. Choose a smaller batch plus an honest "not comparable at this scale" row (§7.9.4).
- **Research (no schedule):** a packing front end for Bizook (a new theorem); a larger field for `N > 2^25`; compiled
  security; pentanomial irreducibility in Lean; the authors' answers on the Zook A-items.
- **HOLD:** D-L until `evidence/LD_STUDY` reports.

**Decisions needed:**

| id | decision | recommendation |
|---|---|---|
| D-A | workspace location and names | `rust/r1cs-zk/` with `r1cs-zk-core`, `bizook`, `zook391`; leave `rust/bizook` (`bizook3`) and `rust/zook` (`whir`) frozen |
| D-B | profile table, and the four [COMP] sizes | columnUnion (= v3.4) table; benchmark all nine, labelling 2^17/18/21/22 until L-4; refuse unprofiled `N` in theorem mode |
| D-C | Zook configuration | **DECIDED (user): Z-2**, our own implementation, with Z-1 as its analytic reference (§4.12, §7.2) |
| D-D | which Flock code and workload (v1.2) | **Anchored to the snark.fast leaderboard:** its repository `Layr-Labs/flock-challenge-multi` at the pinned `5382d65` (or a stated newer validated revision), ordinary non-ZK entry points, BLAKE3 at 256 / 512 / 1,024 compressions, run by us serially. The leaderboard score is context only (§7.9). Cite the paper artifact `succinctlabs/flock` (§7.8). |
| D-E | workloads (v1.2) | SHA-256 chain and BLAKE3 batch at ≈500–1,000 compressions in all three systems; ECDSA-P256 in Zook only (≈2^30 Boolean rows elsewhere); ML-DSA **split**: hashing part in Bizook and Flock (Zook partial), arithmetic part in Zook (§7.10). Plus W-Field random R1CS. |
| D-F | hardware and threads (v1.2, user) | **serial first**: one thread for every system on one machine (M1 Pro); multi-thread only later and separately; leaderboard figures never beside ours |
| D-G | security parity (v1.2) | Bizook: unique decoding, sum ≤ 2^-100 (Lean). Flock rows: **Secure** (120-bit unique decoding, no grinding) as the parity row, plus the **leaderboard profile** (Johnson + OOD at L1–5, 19-bit grinding at L0, per-term 100 bits), labelled exactly (§7.9.2). Zook: UD row now; any LD row waits for D-L. |
| D-H | Flock configs for `m < 22` | only via upstream `derive_profile` in a **copy** of `rust/zlock`, if validated; otherwise overlap stays `m = 22..24` |
| D-I | hash for Bizook's compiled layer | SHA-256 default; also BLAKE3 Merkle for parity with Flock's harness; report which |
| D-J | salt length | 32 bytes, pending a hiding proof (§4.11) |
| D-K | Zook field (v1.2: per workload) | `F_{p^2}`, `p = 2^64 − 2^32 + 1` (2-adicity 33) for hash and generic workloads; `F_{p256^2}` (2-adicity 97) for ECDSA; `F_{q^6}` with a mixed-radix domain for the ML-DSA arithmetic part (§7.10) |
| D-L | decoding regime (Zook-LD, any Bizook-LD) | **HOLD** until `evidence/LD_STUDY` reports. Do not decide. Zook-UD is built meanwhile. |
| D-M | Zook `ℓ = n0` (A1) (v1.2) | **tentative:** adapted (Bizook layout) as the primary row, literal as a labelled variant (+1 round, +4 mask oracles, ≈ 2× zero-check tables, ≈ +15–25% prover at 2^20, codeword unchanged; §4.12.5); ask the authors |

---

## 9. Risk register

| risk | effect | mitigation |
|---|---|---|
| Silent convention mismatch (LSB cube, coin order, `frontObserve` order, `maskCoeff`) | wrong transcripts that still pass self-consistency | T1 vectors from **two** independent Python models before P4; per-sample P04 identity; negative controls |
| Lemma K is paper-only | factored-kernel bug accepted by tests on few shapes | dense R00 kernel kept as reference; equality at every stage end at all nine profiles and at random tiny shapes with `μ_s ∈ {1, 2, 3}` |
| SPEC v3.4 is PROPOSED and unreviewed as a whole (§19.5) | a later revision moves profiles | everything table-driven; vectors regenerated from pinned generators; B03 re-runs §2.2 |
| D33 not closed | "Lean-covered instance" claim unavailable | state "unspecified basis + standard irreducibility fact" until L-1/L-2 |
| Zook implementation seen as a strawman | reviewer objection | equal-engineering rules (§3); counters reproduce Z-1 exactly; errata log A1–A12 sent to the authors; independent Z03 review; "literal" and "adapted" variants for A1 |
| Paper errata (A2–A4) or a changed Nov 16 text | `zook391` diverges from the authors' intent | errata log; Lean-executable vectors for Constr. 6.3; ask the authors before the measurements are final |
| No citable RS MCA bound at the Johnson radius | Zook-LD inadmissible | Zook-UD as the primary row (D-L) |
| Field-arithmetic parity (PMULL GF(2^128) vs 64-bit `F_{p^2}`) | timings dominated by field choice | report micro-benchmarks of both fields next to the protocol timings; same optimisation effort |
| Flock W-Bool overlap only at `m ∈ {22, 23, 24}` (256–1,024 BLAKE3 compressions), 256× below the leaderboard | thin comparison; "why not at scale" objection | W-Field as the main table; an explicit "not comparable at the leaderboard scale" row backed by the §7.9.4 size limit and memory computation |
| Flock's dense substituted matrices (nnz) are too costly for Bizook's and Zook's `Θ(nnz)` verifiers | Bizook loses on index reading rather than on protocol | a sparse re-encoding of the same circuit (more rows, fewer nonzeros), stated |
| Proof-size/time surprises at 2^24 (memory, hashing volume of 76M oracle cells) | weak headline | report honestly; `parallel` feature as a separate row; no tuning that changes the protocol |
| Benchmark host noise | unstable medians | load gate, ≥ 10 trials, raw data kept |
| Offline builds and new dependencies | blocked builds | dependency set limited to crates already cached (**V**: `sha2`, `rayon`, `serde_json`, `proptest`, `criterion`) |

---

## 10. Checks run for this plan (all read-only)

| command | result | file |
|---|---|---|
| `CARGO_TARGET_DIR=<scratch> cargo test --offline --locked --release` in `rust/bizook` | 23 passed, 0 failed; crate byte-identical before and after; no `target/` created | `checks/bizook3_cargo_test.out`, `checks/bizook3_sha256_{before,after}.txt` (both equal B02's pins) |
| `python3 -I -B checks/profile_numbers.py` | the §2.2 numbers at nine sizes from the SPEC v3.4 tuples, plus internal consistency of every tuple (`K = B+κ+C`, `rad = ⌊(n−K)/2⌋`, `t ≤ κ ≤ B`, `2rad + K ≤ n`, `m(B+C) ≥ N1` at level 0, `n0 = 4B0`, exact reshape, `K2 = κ2 + 4 + 2Σμ`); **ALL MATCH SPEC** | `checks/profile_numbers.{py,out}` |
| `python3 -I -B g03_params.py`, `g03_admissible_sweep.py` (in `evidence/G03/checks`, outputs to the scratchpad) | exit 0; byte-identical to the committed `.out` files; "ALL PROFILE CHECKS PASSED" / "ALL SWEEP CHECKS PASSED" | `checks/spec_generator_rerun.txt` |
| delegated: `cargo test --offline --locked --release --no-default-features --lib` in `rust/zook` (scratch target) | 268 passed, 29 ignored; lockfile unchanged | not stored (A) |
| delegated: `rust/zlock` build plus a 3-repeat `zlock_bench 64 3 1` smoke run (scratch target) | builds; recorded proof-byte counts reproduced; timings **not used** | not stored (A) |
| hashing of every input (§1); toolchain and hardware (`rustc 1.100.0-nightly 787af2b8c 2026-08-25`, Apple M1 Pro, 8 CPUs, 16 GiB, macOS 27.0.1) | recorded | this file |

| v1.1: WebFetch of `arxiv.org/abs/2607.27491`, `arxiv.org/html/2607.27491v1` (three windows), `eprint.iacr.org/2026/1329`, `blog.succinct.xyz/introducing-flock/`, GitHub pages of both Flock repositories; `gh api` repository and commit metadata, tree listing at `5382d65`, default-branch code search | the Flock ZK check (§7.1.1) and attribution (§7.8). `eprint…/2026/1329.pdf` and the versions page returned 403 and were not retried by other routes. Nothing fetched was stored. | `checks/flock_public_sources.txt` |
| v1.1: blob-hash comparison of the 278 checkout files against the 259-blob public tree at `5382d65` (`git hash-object` vs `gh api …/git/trees`); upstream content of the 8 modified files read into the scratchpad only, to diff | 251 same, 8 modified (hooks, portability, 3-line fix, test-only), 19 local-only, 0 upstream-only | `checks/zlock_vs_upstream_5382d65.txt` |
| v1.1: reading the Zook Feb 25 extract (Thm 1–2, Cor. 3, Thm 6.2 / Constr. 6.3, Thm 7.1 / Constr. 7.2, Thm 9.6 / Constr. 9.7, Lemma 9.3 / 9.5, Prop. 3.19, Thm 10.2, Def. 11.1–11.2, Thm 11.3 / Constr. 11.4) and the repo's `Zook/Sumcheck.lean`, `Zook/Tests/SumcheckVectors.lean`, `Zook/HANDOFF.txt` | §4.12, §4.13, §6.7 | this file |

| v1.2: `python3 -I -B evidence/RUST_ADAPT/checks/size_limit.py evidence/G03/checks` (imports `g03_params` read-only, bytecode off) | v3.4 rule with both ledgers meets 2^-100 up to `k = 25`; column union fails at every `λ_q` from `k = 26`; factor 1 alone up to `k = 27`; shapes exist up to `k = 36`. Shape at `k = 32`: 19,470,520,320 oracle cells. | `checks/size_limit.{py,out}` |
| v1.2: WebFetch `snark.fast` (301) and `www.yukon.org/flock` (client-rendered, figures unreadable); `gh api` commit list of the challenge repo; blob comparison of `m32_fast.toml` and `worker/src/main.rs` at `5382d65`, `4e7f729` and upstream `85fc0e7`; reading `m32_fast.toml`, `blake3.rs` constants and rows, `keccak.rs`, `sha2.rs`, `flock-core/src/lib.rs` | §7.9.1–§7.9.3 | this file |
| v1.2: field 2-adicities (Goldilocks: 32 / 33 for `p^2`; P-256: 1 / 97; `q^k`: 13–16 for `k ≤ 8`) and fit arithmetic (1,088 / 2,177 compressions; 256 / 512 / 1,024 ↔ 2^22 / 2^23 / 2^24) | recorded | this file |

**Not run:** any Bizook, Flock or Zook full-size benchmark; any Lean build; the zkgolf integration; any clone or
download of the Flock repositories.

---

## 11. Completion template

- **Task ID and status:** RUST_ADAPT planning, **completed as a plan (v1.2)**. No implementation change was made.
  All existing numbers remain withheld.
  - v1.1 applies two user instructions relayed by the coordinator: zlock is excluded (comparison set Bizook /
    upstream non-ZK Flock / Zook), and D-C = Z-2.
  - Flock ZK check: **no** ZK or hiding mode by Flock's authors. Residual: the ePrint 2026-09-19 PDF is unread
    (403).
- **Files changed (all new, under `evidence/RUST_ADAPT/`):**
  - `PLAN.md` (this file);
  - `checks/profile_numbers.py`, `checks/profile_numbers.out`;
  - `checks/spec_generator_rerun.txt`;
  - `checks/bizook3_cargo_test.out`, `checks/bizook3_sha256_before.txt`, `checks/bizook3_sha256_after.txt`;
  - v1.1: `checks/flock_public_sources.txt`, `checks/zlock_vs_upstream_5382d65.txt`;
  - v1.2: `checks/size_limit.py`, `checks/size_limit.out`;
  - `SHA256SUMS`.

  Nothing else was written. No `rust/`, Lean, SPEC or `tasks.json` edit. No `target/` or `__pycache__` was created in
  the repository.
- **Theorems:** none delivered. The plan targets `H04.corollary_profile .columnUnion k` (premise-free at `k ∈ {16, 19,
  20, 23, 24}`), `H04.target`, `H00.rs`, `V04.budgetHyp_of_table`, `I04.agree_rs` and `P04.view_eq_simOf`.
- **Verified in this task (V):**
  - B02's delta list and IC list against the current sources: the `bizook3` file hashes are unchanged, and `code.rs`'s
    fixed `x^64` offset and the twiddle cache key were read.
  - SPEC v3.4 §2–§7, §12–§13, §17–§19 read. All nine profiles' derived numbers reproduced, and the generators re-run
    byte-identically.
  - The Lean definitions of `Coins`, `RoundKind`, `schedule`, LAY-DP maps, `rsFam`/`domN`, `RSParams`/`FieldShape`,
    `gf128Basis`, the front leaves (`sigma1Msg`, `sigma2Init`, `muBatch`, `sigma2Next`, `switchKernel`), `R1CS.Sat` and
    `SparseIndex` read at their pinned hashes.
  - The H00/H04/V04 closure statements, including `budgetHyp_of_table` for any finite char-2 field with
    `|F| ≥ 2^128`.
  - Python reference conventions (GF(2^8) mod `0x11B`, `β_j = 1 << j`, offset `β_d`). G03's `law` method.
  - Flock relation, status, ZK limits and config range.
  - The Zook crate's bridge mode (`Mode::Standard`, unique decoding, no PoW, SHA-256, `n ≤ 65,536`), `mod.rs` header,
    char-2 assertion, absence of R1CS/Spartan, existence of `Mode::ZeroKnowledge` and of `zook_sweep`.
  - The Zook paper extract's lack of benchmarks.
  - `rust/comparisons/RESULTS.md`'s own disclaimer.
  - Cached offline crates.
  - v1.1: the Flock paper's own ZK statements and artifact URL; ePrint and arXiv metadata; both repositories' metadata,
    pinned commits, absence of ZK/hiding code on the default branch and at `5382d65`.
  - v1.1: the checkout's file-level relation to `5382d65` and the content of the 8 modified files' diffs; the ordinary
    entry-point signatures (`prover.rs:376`, `verifier.rs:53`, `blake3.rs:4696/4836/5119`, `keccak.rs:870/956/980`).
  - v1.1: Zook paper constructions and theorems as cited in §4.12–§4.13; the repo's Lean Zook model status and its two
    recorded Constr. 6.3 deviations.
  - v1.2: the leaderboard redirect and title; the challenge rules, hardware and baseline from the repository README;
    the leaderboard worker's profile and `m32_fast.toml` contents (blob-identical at `5382d65`, `4e7f729` and
    `85fc0e7`); Flock's BLAKE3, SHA-256 and Keccak block sizes and used slots; the size-limit sweep; memory arithmetic;
    field 2-adicities.
- **Delegated, cited, not re-checked by me (A):**
  - Flock: code-path details (NTT, Ligerito, ring switching), security-profile details and grinding bits, hash
    choices per harness, recorded result rows, patches since import.
  - Zook crate: ZO0K/ProveKit citations, ZK-mode caps, per-step security bits, field details beyond the lines read,
    test-run result.
  - `experiments/zlock-bizook` contents.
- **Unverified (U):**
  - whether Mathlib supports a Rabin criterion (L-2);
  - L-5 feasibility;
  - whether Flock's hash circuits need Booleanity only on input wires, and whether the blocks have slack (§7.4);
  - whether `derive_profile` is validated for `m < 22`;
  - the existence of an external Zook R1CS implementation;
  - the Nov 16 Zook revision; the ePrint 2026-09-19 Flock revision;
  - Flock branches beyond the first branch-list page; code search covers default branches only;
  - my reading of Zook A4 (`st2`), A5 (round merging) and A9 (`t_ood = 0`);
  - which proven RS MCA bound supports Zook-LD;
  - whether the HTML-extracted quotes are character-exact: they were read through a summarising fetch tool, and
    "100-bits" was normalised;
  - v1.2: the leaderboard's current best (2,297,540/s), proof sizes and an Apple Silicon track (page
    client-rendered); whether the trusted verifier embeds `m32_fast.toml` exactly; whether `RAYON_NUM_THREADS=1`
    also serialises Flock's `smt_split` pools;
  - v1.2: every constraint count marked **U** in §7.10 and the sparse/Zook rows of §7.9.3 (formula estimates, not
    circuits); the ML-DSA Keccak permutation count (≈170); Flock's per-block nnz;
  - v1.2: the D-M percentage; how `rust/zook` encodes over `F_q`; the `F_p`-subfield argument for ECDSA in `F_{p^2}`;
  - every effort estimate.
- **Remaining assumptions and producers:**
  - implementation P0–P7: Impl, unassigned;
  - L-1…L-3: Lean (Coord / H04 owner);
  - L-4: coordinator (V04);
  - S-1: B01 owner;
  - B03 and Z03: independent reviewers;
  - Zook side Z0–Z7: Impl, unassigned; author questions (§4.12.3): user;
  - decisions D-A, D-B, D-D…D-M: user (D-C decided: Z-2; D-F decided: serial first; D-L on HOLD pending
    `evidence/LD_STUDY`; D-M tentative: adapted primary).
- **Source/model discrepancies noted:**
  - the brief's "9,654" is the factor-1 `smr24` row; v3.4 publishes 9,757 (`smr24fb`);
  - `RS.smrExps` is frozen at five sizes, so v3.4's nine sizes need L-4 plus an exponent-list change;
  - B01's op counts are not yet at v3.4 (S-1);
  - Flock's Fast eta differs between the TOML (0.02) and `derive_profile` (0.04) (A/V);
  - `rust/README.md`'s "zook … corresponds to the `Zook/` Lean model": the Lean model is the paper's Constr. 6.3, but
    the crate is not the paper protocol;
  - Zook Feb 25 text: A1–A12 (§4.12.3), including the two Constr. 6.3 errata recorded by `Zook/Sumcheck.lean`;
  - `rust/zlock` docs call it "the full pinned Flock implementation". It is the Layr-Labs challenge fork, not the
    paper artifact `succinctlabs/flock` (§7.8).
