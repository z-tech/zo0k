# PACKING_STUDY — bit packing for bizook (scoping study, v1.0)

Scoping study only, 2026-11-22. Nothing was built. Files were written only under `evidence/PACKING_STUDY/`; no SPEC,
Lean file, target or `tasks.json` was edited. "bizook" is the protocol `B^sm[Σ]` of SPEC v3.4; `bizook3` names only
the old crate in `rust/bizook`.

**Labels.** **[S]** sourced: read this session in the cited source (file:line, section or URL). **[D]** derived
here, by argument or by `numbers.py` / `toy_check.py` ([COMP], never a proof), not reviewed. **[U]** unverified
estimate or open point.

---

## 0. Answer

1. **Relation.** Square R1CS over GF(2), witness bits packed 128 per GF(2^128) cell (Flock's batch form
   `A = I_K ⊗ A0`, `C = I` is a special case). The **packed** statement is a **new theorem**: a new first oracle and
   a new front end, not reducible to the field-valued capstone at `o(N)` overhead [D]. The **unpacked** version (one
   cell per bit, `N ≤ 2^24`) follows from the proved capstone through `Upstreaming/Lift.lean` (`Fulfils.pullback`)
   plus one new encoding lemma [S theorems, D composition].
2. **Mechanism.** Every direct packed design keeps bizook's back end (code switching, fold masks, blinded terminal)
   **unchanged**, because packing ends in a K-linear claim on the committed oracle, which is the interface
   `⟨f1,σ1⟩ + ⟨f2,σ2⟩ = µ` [D]. Diamond–Posen ring switching and the trace-dual (Frobenius) linking are two
   parametrizations of one reduction [D, toy T2/T5/T7]: their messages are F2-linearly equivalent, and both end in
   a K-linear query whose operand is an F2-linear map of `eq(r_hi,·)`. The trace-dual algebra is already proved
   here (K01–K08). For zero knowledge it is much cheaper: about 257 auxiliary cells against 16,384 bit-certified
   cells per opening [D; toy T3–T8].
3. **Zero knowledge.** Flock reveals `ŝ` (128 partial evaluations, i.e. 16,384 F2-linear functionals of the bits)
   plus every sumcheck message, evaluation and PCS symbol [S]. With bizook-style masks, perfect HVZK (`ζ = 0`)
   survives at paper level [D, not reviewed]. The ZK routes published by Binius64 are statistical, `O(1)/|K|` [S].
4. **Proof cost.** About 7.7k of the 30.9k capstone lines (19 cards: code, probability and char-2 algebra) are
   reused unchanged, and so is the proved packing/squaring algebra. About 23.2k lines (46 cards: relation, front end,
   protocol objects, privacy and soundness assembly, ledger) would be re-instantiated or extended. In project terms
   this is a second capstone cycle (G03-style gate plus about 50–55 cards), not a lemma [D counts, U estimate].
5. **Numbers.** 2^18 BLAKE3 is 2^32 constraint rows. Unpacked it needs 2^32 cells (256× the largest proved size).
   Packed it needs 2^25 cells: a shape exists at 2^25 [COMP] but none at 2^26 under column union. ML-DSA-65
   verification with a public key is 11.8M rows: unpacked it **fits the proved 2^24 profile**, packed it is 2^17
   cells. Its mod-q part is 93% of the bits and its SHAKE part 4% [D from circuit sources].
6. **Verdict.** Packing is a **follow-up paper**. This paper can carry the **unpacked Boolean corollary** (one
   encoding card), which also settles the two open [U] items of RUST_ADAPT §7.4 W-Bool (§1.3), plus a future-work
   paragraph. **Minimal packing design worth building** (`B^pk`, §7):
   - packed `W1`;
   - bizook's masked zero-check run over bits, with a univariate-skip mask;
   - the unchanged hidden product gadget;
   - one masked lincheck using the back end's sum-zero degree-2 mask;
   - trace-dual linking: 128 masked responses, a 127-square Horner chain and one char-2 squaring bridge;
   - the unchanged back end, plus a 2^25 profile.

---

## 1. Q1 — relation and statement

### 1.1 Relation [S Review/R1CS.lean form; Flock §2.2, §4.1, §4.4, §4.6]
- `R_F2`: `cs : Zook.R1CS (ZMod 2) (Fin p) (Fin q)`, square. `Sat x w :⇔ ∀ i, (Az)_i · (Bz)_i = (Cz)_i` over F2,
  where `z = (x, w)`.
- Flock proves the batch instance `A = I_K ⊗ A0`, `B = I_K ⊗ B0`, `C = I` (paper §4.4: "C0 is simply the identity
  matrix"), plus an IO glue circuit `G` (hash chain or Merkle). Flock handles `G` with a shift-argument sumcheck.
  In bizook's general R1CS, `G` is ordinary linear rows [D].
- **Packing** [S Flock App. B.1; Binius64 Blueprint §4.8]: `P(y) = Σ_{v∈{0,1}^7} w(y,v)·β_v`, so
  `P ∈ K^{q/128}`. Here `P` is the packed oracle; Flock writes `q_pkd`, Binius64 writes `π`, and SPEC's `π` is the
  gadget cell `ρ1ρ2`. Bits are recovered by trace-dual coordinates `coord_v(x) = Tr(x·β*_v)`
  [S Lean `Bizook.Packing.coordinate`; K02 `coordinate_roundtrip` and K08 `coordinate_complete` are proved:
  every cell value is the packing of some bits].

### 1.2 Statement that would be proved [D: proposed target; no Lean statement exists]
`capstoneFor (m : ProofTargets.Model Field128 (Fin p → ZMod 2) (Fin q → ZMod 2) cs.Sat)` for a named packed model:
- perfect completeness;
- RBR knowledge soundness with the straight-line extractor "decode `W1` → `P` → unpack" (Booleanity is automatic
  by K08);
- HVZK with `ζ = 0`;
- query bounds;
- `Σκ ≤ 2^-100` at packed profiles `q/128 ∈ {2^16 … 2^25}`.

New ledger rows, each `O(1)/|K|` [D]:
- the univariate-skip row `2(2^{k_s}−1)/|K|`;
- lincheck rows `2/|K|`;
- linking batch `1/|K|`;
- bridge `2/|K|`;
- pinned zero-check coordinates `(m−k_s−7)/|K|`, only if Flock's friendly challenges are adopted (Flock §4.3,
  App. A).

### 1.3 Relation to the proved capstone

**(a) Unpacked = reduction, hence a corollary** [S capstone `H04All.corollary_profileAll`; S `Lift.lean`
`Fulfils.pullback`; D encoding]. The `IOPContract.Encoding` takes the F2 rows embedded into GF(2^128), plus
Booleanity rows `w·w = w` for free variables. `decode` reads 0/1.

For Flock circuits there is no extra row:
- An input slot's row is `z[slot]·z[Z_CONST] = z[slot]` [S fork `blake3.rs:71`, HEAD `blake3.rs:78`,
  `keccak.rs:46`, `sha2.rs:344–352`]. Over GF(2^128) this does **not** force a bit.
- Re-encode those rows as `z·z = z`.
- Every other slot is then a bit by induction [D]:
  - lin-id slots are F2-affine (XOR = addition in char 2);
  - AND slots are products of affine forms;
  - padding rows force 0.

So the square shape is kept, `N' = 2^m` with no doubling. Public inputs fit in block padding after a column
permutation [D]. This resolves RUST_ADAPT §7.4's two [U] items. Coverage is exactly H04All's: `N = 2^k`,
`16 ≤ k ≤ 24`, `p = 64`.

New Lean: one `Encoding` instance and its soundness lemma (an F05-sized card) [U].

**(b) Packed = new theorem.** It is not a special case: the oracle content and the front end differ. It is not
reducible either [D]. An R1CS over GF(2^128) that certifies the bits of a packed cell needs about one auxiliary cell
per bit:
- either the bit decomposition;
- or the Frobenius orbit `x, x², …, x^{2^127}`, which takes 127 squarings per cell, since coordinates are K-linear
  in the orbit.

Either way the committed size returns to `Θ(N)`.

It **reuses the back-end theory**: once the front end ends in bizook's linear claim with INV-1…INV-7,
FOLD/SWITCH/GAMMA/TERM and PRIV apply unchanged [D]. But `H00` is one same-model theorem: code-generic only, "not
layout-generic" [S H03/BOUNDARY §1.1, §4.6]. So reuse is per component and task, not by citing H00 as a black box.

---

## 2. Q2 — mechanisms

| | O0 unpacked | O1 DP ring switching (Flock, Binius64) | O2 trace-dual / Frobenius linking | O3 composition (Binius64 §7) |
|---|---|---|---|---|
| zero-check | over field cells holding bits; bizook unchanged | over bits; Flock: univariate skip `k_s = 6`, pinned challenges, skip-c [S Flock §4.2–4.4] | over bits (as O1) | inner over bits (Flock unchanged); outer over the field |
| reduction to the oracle | none (K-linear on `W1`) | lincheck → `z̃(r)`; send `ŝ ∈ K^128`; check `Σ eq(r_lo,i)ŝ_i`; sample `r'' ∈ K^7`; target `Σ β_iΛ_{r''}(ŝ_i)`; output a linear query with succinct operand `Λ_{r''}(eq(r_rest,·))`; error `7/|K|` [S Binius64 §4.8 = DP24 Constr. 3.1; Flock B.2] | lincheck → `z̃(r)`; send `e_k = Frob^{-k}(D_k)·P̃(Frob^{-k}(r_hi)) + ν_k`, `k < 128` (computable from Flock's `ŝ` in `O(128²)`) [D, toy T5]; check `horner(e) = z̃(r) + horner(ν)` [D, toy T6; Lean K04–K07]; η-batched binding whose `P`-kernel is `Φ(eq(r_hi,·))`, Φ F2-linear, hence succinct [D, toy T7] | inner as in Flock; outer R1CS certifies the inner verifier on OTP-encrypted messages [S] |
| back end | unchanged | **unchanged**: final query = bizook's `σ1`-claim; replaces Ligerito [D] | **unchanged** [D] | **changed**: `P ‖ keys` committed before the inner challenges, outer witness after → two level-0 oracles (commit-and-prove) [D] |
| ZK cost of the link | 0 | `ŝ + U`; `Λ_{r''}` is only F2-linear, so `U`'s 16,384 bits need committed cells and a batched Booleanity bridge, per opening. zlock uses two such pads, 32,768 cells [S ZLOCK_PROTOCOL]. A separately committed "transpose" passes false claims for every `r''` [D, toy T4] | 128 masks `ν`, 127 squares, 2 bridge cells ≈ 257; the Horner chain is challenge-independent [D] | OTP keys; `Λ_{r''}` bit-decomposed in the outer R1CS (16,384 Booleanity rows per switch) [D] |
| proved algebra here | whole capstone | none for RS (DP full text not obtained) | K01–K08 (`Proofs/Packing*.lean`), Q01–Q05 + A01–A03 (`Proofs/Components.lean`) [S] | capstone (outer); inner Flock soundness not in Lean |
| range / status | N ≤ 2^24, proved | shipped in Flock (non-ZK) and inside Binius64's non-ZK inner LIOP; masked directly only in zlock (unproved, internal) | historical packed frontend (binary_ccs `packed.rs`), unproved | Binius64 spec; statistical ZK there |

"Anything simpler": O0 is the simplest overall. O2 is the simplest ZK packing [D]. Masking `ŝ` by random pad rows
inside the packed witness is at best statistically hiding (an F2-span argument) [D, bound not computed].

### What the gadgets become in characteristic 2 (O1/O2)

**Hidden product gadget**: `T = ρ1+λa`, `U = ρ2+λb`, cells `ρ1ρ2` and `ρ1b+ρ2a` in `W2`, with η batching
[S SPEC §4].
- It is unchanged [D]. `a, b` are field values even for bit witnesses.
- But its claims L1–L3 become **bit-linear** in `P`, so they pass through the lincheck and the link.
- Zook's alternative fails in char 2: revealing `v_A, v_B, v_C` masked by `2·ξ̄` [S RUST_ADAPT §4.13 row 6].
- Binius64's dummy constraints work in char 2 but are statistical [S Blueprint §6.4; D].

**Suffix-selector mask** `tail + Σ s_j(X_{j−1})∏_{i≥j}X_i` [S SPEC §4]:
- **Per-variable rounds over bits**: unchanged.
- **Skip round**: needs `eq(r,x)·V_S(Y)·g(Y)` with `deg g ≤ 2^{k_s}−2` (63 coins at `k_s = 6`).
  - It preserves "vanishes on S", and the transmitted values on Λ have a witness-independent law [D, toy T9].
  - An x-constant mask sums to 0 over the cube in char 2 [D].
- **Lincheck**: reuses the back end's sum-zero mask `s_1(Y) = m_1(Y²+Y)`, coins in `W2` [S SPEC §5 SM1–SM3; D use].
- **Optional**: Gruen-style eq-factored rounds would need the eq-weighted mask of Binius64 Lemma D.1 (`ζ ≈ 1/|K|`)
  or zlock's `q_i` [S].

**New char-2 squaring bridge** [S `rust/bizook/DESIGN.md` R1/R2; Lean Q01–Q05, A01–A03]:
- Reveal `z = ρ + t·Σμ_j x_j`; check `s + t²·Σμ_j² y_j = z²`.
- It is sound because squaring is additive in characteristic 2.
- It certifies Horner squares (O2) or pad bits (O1).

---

## 3. Q3 — zero knowledge

**What Flock reveals** [S App. A, B.2] (Flock is not ZK by its authors' statement, §1.1):
- `P^ab` and `P^z` on Λ (64 + 64 values);
- `m − k_s` zero-check rounds;
- `v_a`, `v_b`, and `P^z(λ) = ẑ(r,λ)`;
- lincheck rounds and `ẑ(r‡)`;
- IO messages and `v*`;
- **`ŝ`** (128 values; `ŝ_v = ẑ(r_hi,v)`, i.e. 16,384 F2-linear functionals of the bits [D]; equivalently the 128
  conjugate evaluations, toy T5);
- the RS sumcheck and the packed evaluation;
- Ligerito symbols, rounds and the final vector.

**What must be masked (direct design)** [D]:
- zero-check messages: suffix-selector plus the skip mask;
- the product claims: the gadget;
- lincheck messages (sum-zero) and its output, as a hidden constant;
- the link: masks `ν`, or bit-certified `U`;
- any IO-glue sumcheck;
- the PCS: bizook's back end (LAY-DP pads, masked folds, blinded terminal);
- in the compiled layer, salted leaves at every oracle [S SPEC §17].

**Perfect HVZK** [D, not reviewed]:
- O1 and O2 keep it. Each revealed block is a translation by fresh uniform coins, and per-oracle read budgets are
  unchanged.
- The masked trace-dual responses have a witness-independent law [toy T8].
- O3 is perfect if the outer proof and the PCS are bizook's (both `ζ = 0`).
- Binius64's IronSpartan ZK MLE check is `O(1)/|K|` (event `α = 0`), and Batched ZK BaseFold is `1/|K|` (event
  `γ = 0`) [S Blueprint Thm 6.3, App. D, §7.2].
- VEIL's ZK flavour is not stated on its landing page [S abstract only].

---

## 4. Q4 — proof cost (Lean `Bizook/Capstone/Work`, 30,890 lines) [D counts; U estimate]

| layer | cards | lines | packed design |
|---|---|---:|---|
| code, decoding, pads, admissibility | C00–C09, F04 | 4,033 | **as-is** |
| generic probability and simulation | I00, I01, M00, M06, V00 | 2,100 | **as-is** |
| char-2 mask, round and aggregation algebra | M01, R05, R08 | 1,585 | **as-is**, reused for new masked sumchecks |
| packing and squaring algebra | `Proofs/Packing*.lean` K01–K08; `Proofs/Components.lean` Q01–Q05, A01–A03 | (outside Work) | **as-is** |
| relation layer | F02, F03, F05, F07, R01, R09 | 2,453 | new ZMod-2 / packed versions; `wpart` → unpack |
| front-end security | R02, R03, R04, R06, R07, S02 | 2,801 | extend: same zero-check algebra; plus the skip round, pinned τ (optional), lincheck and link stages |
| protocol objects | P00–P05 | 4,680 | rebuild (coins, schedule, prover, verifier) |
| privacy assembly | M02–M05, M07, M08 | 3,942 | re-instantiate, plus new L-TRI blocks (skip mask, lincheck mask, ν-masked responses, bridge) |
| soundness assembly | R00, I02–I07, S00, S01, S03–S06 | 5,581 | re-instantiate (longer claim chain; code stages identical) |
| ledger, profiles, capstone | V01–V04All, H00, H04, H04All | 3,715 | re-instantiate; 2^25 profile; lift `h24` |

**Totals:**
- As-is: 7,718 lines, 19 cards.
- Re-instantiated or extended: 23,172 lines, 46 cards, plus a new frozen interface and targets (the current ones
  are 4.4k lines).
- New mathematics: about 6 cards (lincheck, link, bridge, skip, pinned, encoding).

**Estimate [U]:**
- one G03-style gate (SPEC plus independent review);
- about 50–55 cards;
- 15–25k new or changed Lean lines.

In project terms that is a second capstone cycle without the C-wave. The unpacked corollary for this paper is
one card [U].

**Implementation [U].** About 30–50 engineer-days on top of RUST_ADAPT's planned 60 days for the bizook crate.
Unproved internal precedents exist:
- zlock's masked zerocheck, lincheck and ring-switch kernels;
- `binary_ccs/src/packed.rs` trace-dual binding.

---

## 5. Q5 — numbers (`numbers.out`; counts as stated in each source)

2^18 compressions is the size of the ranked Flock BLAKE3 benchmark [S `rust/zlock/README.md`].

**Per instance** [S]:
- **BLAKE3**: `2^14` rows = slots (C = I).
  - ANDs: **10,416** in the fork (Layr-Labs `5382d65`, `blake3.rs:8–10`) and **10,298** at HEAD
    (`succinctlabs/flock@4a7f470`, `blake3.rs:26`).
  - Non-padding slots: 15,409 / 11,707.
- **SHA-256**: `2^15` rows.
  - ANDs: 22,696 in the fork and 22,397 at HEAD (HEAD round aux 13,637, recomputed from the K constants [D]).
  - Non-padding slots: 31,401 / 25,470.
- **Keccak-f**: 38,400 ANDs; 41,600 only-AND committed bits [S paper §4.5]. Not present at Flock HEAD; source is
  `keccak.rs` in the fork.

Sum identities check exactly in `numbers.out` §0 [D].

| workload | constraint rows = bits | AND rows | unpacked cells | packed cells | profile (p = 64) |
|---|---:|---:|---:|---:|---|
| 2^18 BLAKE3 (Flock layout) | 2^32 | 2.700e9 (HEAD) / 2.730e9 (fork) | 2^32 (256× the largest proved size) | **2^25** (dense 2^24.52) | 2^25: λ_q 104, S 5, reads 10,103, oracle 152,117,248, explicit 762, margins 1.380 / 0.370 bits **[COMP, no Lean]** |
| SHA-256 chain, L = 2^9 / 2^14 / 2^16 / 2^17 / 2^18 | L·2^15 | L·22,397 | L·2^15 | L·256 = 2^17 / 2^22 / 2^24 / 2^25 / 2^26 | unpacked: L ≤ 512 within proved sizes; packed: L ≤ 2^16 Lean-proved shapes, 2^17 [COMP], 2^18 none under column union |
| ML-DSA-65 verify, public key | 11,804,242 | 345,600 Keccak (Flock encoding) | 11,576,484: Keccak 9 calls 414,720 (3.6%); **mod-q 10,790,631 (93.2%)**; other 371,133 | 90,442 | unpacked **2^24, Lean-proved shape**; packed 2^17 |
| ML-DSA-65 verify, private key | 39,283,126 | 7,833,600 Keccak | 39,025,795: Keccak 204 calls 9,400,320 (24.1%); mod-q 22,413,612 (57.4%); other 7,211,863 (incl. ExpandA rejection logic 6,840,730) | 304,890 | unpacked 2^26: no column-union shape; packed 2^19 |

**How the ML-DSA rows were counted.**
- **Keccak calls** [D from FIPS 204 Alg. 8 (NIST PDF), with ML-DSA-65 parameters from Table 1, and the rate-136/168
  block rule of `binary_ccs/src/hash.rs`]:
  - `c̃' = H(µ‖w1Encode)`: 832 input bytes, 7 calls;
  - SampleInBall: 2 calls under the 272-byte circuit bound (1 at minimum, 31 at zkGolf's 4096-byte bound);
  - private key only: ExpandA, 180 calls (6 blocks per polynomial; 150 at 5 blocks); `tr = H(pk)`, 15 calls.
- **mod-q and the other rows** are the measured phase deltas of this project's ML-DSA-65 bit circuit
  (`../zkgolf_ml_dsa/Application/binary_ccs/optimized-results/construction.json`; exact 23-bit carry/borrow
  arithmetic with three folds, `arithmetic.rs`). The credential's two signatures are split evenly for the shared
  phases; that split is an assumption.
- Flock has no ML-DSA or mod-q circuit [S tree listing].
- Packing changes committed cells, not constraint rows: the bit-level zero-check still runs over every row [D].

---

## 6. Sources

**Obtained and read:**

| source | what was read |
|---|---|
| Flock arXiv 2607.27491v1 HTML (sha256 `397d5310…`, scratchpad) | full text: §2–5, App. A–C |
| `succinctlabs/flock@4a7f4706e3cd` (2026-11-21, `gh api`) | tree; `blake3.rs`, `sha2.rs` headers and constants |
| `rust/zlock` (fork `5382d65`) | `blake3.rs`, `sha2.rs`, `keccak.rs`, `keccak3.rs`, `ZLOCK_PROTOCOL.md`, `ZLOCK_STATUS.md`, `README.md` |
| Binius64 Blueprint, binius.xyz/spec.pdf, 2026-11-16 (sha256 `4ecd547e…`) | §1.2, §2.3, §4.8 (presents DP24 Construction 3.1), §6–7, App. D |
| FIPS 204 (NIST PDF, sha256 `57239b9f…`) | Table 1, Algorithm 8 |
| ePrint landing pages (abstracts only) | 2024/504 (DP ring switching), 2023/1784 (DP), 2026/683 (VEIL), 2025/1015 (Diamond ZK PCS) |
| this repository | SPEC v3.4, H04All/H00/Targets/GenericTargets, `R1CS.lean`, `Lift.lean`, `Encoding.lean`, PackingTargets and `Proofs/Packing*`, ComponentTargets, RUST_ADAPT v1.1, B01, H03/BOUNDARY, `rust/bizook/DESIGN.md`, `g03_params.py` (imported read-only) |
| local `zkgolf_ml_dsa` | `CHALLENGE.md`, `mldsa65.py`, binary_ccs README/DESIGN/KERNEL_RESULTS/sources/results |

**Not obtained:**
- full text of DP 2024/504 and 2023/1784: ePrint PDF HTTP 403; the Springer DOI gives a 3 KB stub. The construction
  was read via Binius64 §4.8 and Flock App. B instead.
- full text of VEIL 2026/683 and Diamond 2025/1015 (HTTP 403).
- Flock ePrint 2026/1329 revised text (403, per RUST_ADAPT; not retried).
- FIPS 202, for the SHAKE rates (taken from `hash.rs`, which has test vectors).

No bot check was circumvented.

---

## 7. Minimal design worth building: `B^pk` (sketch for a G03-style gate) [D/U]

1. **Commit.** `W1 = Enc^{m0}` of LAY-DP columns of `(P = pack(w) ‖ front-mask coins ‖ skip-mask coins ‖ ν ‖ 127
   squares ‖ ρ_sq, ρ_sq²)`.
2. **Zero-check.** `τ`, `µ̃`, `ε`; bizook's masked zero-check over bits, with the skip round (mask `eq·V_S·g`) and
   then cubic rounds.
3. **`W2` and the product gadget.**
   - `W2` holds `(ρ1, ρ2, ρ1ρ2, ρ1b+ρ2a)`, the lincheck sum-zero coins and the fold-mask coins.
   - Then `λ`, `(T, U)`, `η`. The gadget is unchanged.
4. **Masked lincheck** over the η-batched bit-linear claim. The batch dimension is folded first for `I_K ⊗ A0`, as in
   Flock §4.1.
5. **Link.**
   - Prover sends `e` (128 cells); verifier samples `μ, t` and the prover reveals `z_sq` (bridge); verifier samples
     `η'` (binding batch).
   - All of it folds into one claim `⟨f1,σ1⟩ + ⟨f2,σ2⟩ = µ`.
6. **Back end** as SPEC v3.4, with a profile at `N1 ≈ q/128` (2^25 for 2^18 BLAKE3).

**Open points for the gate [U]:**
- the exact skip-mask/`µ̃` interplay;
- whether to adopt pinned challenges (a DT24-style lemma) and eq-factored rounds;
- Flock's skip-c second evaluation point (bizook's η batching avoids it);
- IO glue: linear rows vs a masked shift sumcheck;
- verifier work: the link operand is succinct, but bizook builds `σ1` densely (`Θ(N/128)`); a succinct kernel fold is
  a back-end cost change outside B01;
- sizes `> 2^25` need a new rule, or several proofs.

---

## 8. Files and reproduction

| file | content |
|---|---|
| `STUDY.md` | this study |
| `numbers.py`, `numbers.out` | all §5 numbers; imports `evidence/G03/checks/g03_params.py` read-only (`-B`, no bytecode) |
| `toy_check.py`, `toy_check.out` | GF(2^4) checks T1–T9 (ALL PASS) of the [D] algebra in §2–§3 |
| `SHA256SUMS` | hashes of the above |

Reproduce from the Lake root:

```
python3 -I -B evidence/PACKING_STUDY/numbers.py
python3 -I -B evidence/PACKING_STUDY/toy_check.py
```
