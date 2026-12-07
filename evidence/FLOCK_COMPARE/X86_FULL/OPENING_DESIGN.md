# Zook's opening: map, attribution of the 29.8 ms, improvements, alternative hiding openings (2026-11-30)

**Status: design only.** No benchmark was run and no code was changed for this note. Every number has a
label:

- **[M]** measured; the source is named, and most come from [T2-opening.md](../X86_TASKS/T2-opening.md).
- **[E]** estimate, from a count or a reading of the source code, not timed.
- **[P]** published theorem or protocol in a public paper or spec.
- **[A]** our own argument, not proved and not reviewed outside this project.
- **[Mod]** output of the unproved sizing model `X86_REASSESS/parameter-model/model.py`, run unchanged with
  scripts in this session's scratchpad (`opening_scripts/alt_bytes.py`, `priv_bytes.py`, `l1_frac.py`;
  re-creatable from the formulas quoted below).

**Result first.** The privacy machinery in Zook's opening (salts, pads, fold masks, W2, blinded terminal)
costs about **0.5 ms of the 29.8 ms [E]** and **about 40 KB of the 496 KB modeled maximum proof [Mod]**. The
15 ms gap to Flock does not come from zero knowledge. It comes from:

- parameters that the 500,000-byte cap forces under unique decoding (UD), about 5 to 6 ms [E]:
  - 320 level-0 queries and a level-0 domain with ambient dimension 21;
  - a level-1 oracle of 4.19 M cells, against Flock's 2.10 M;
  - 19-bit grinding;
- implementation, about 4 to 7 ms [E]:
  - the level-0 fold and the folded kernel run one after the other;
  - the kernel update has a serial loop and unfused sparse layers;
  - the small levels carry fixed overhead;
  - 1.9 ms between the stage median and the timed items is unattributed;
- the rest is inherent to a Ligerito-style recursion on this witness, about 17 to 19 ms [E]. Flock pays the
  same kind of cost.

Same-construction fixes that keep the proof bytes identical add up to about **3 to 7 ms**. One of them, the
L0 fold/kernel overlap, was measured by a concurrent run at -0.6 ms [M], below the estimate made for it
here; the rest are [E]. The best
alternative opening is not a different IOPP. It is Zook's own IOPP with Johnson/list-decoding query counts
at levels 1 and up and a level-1 domain half the size: about **3.5 to 4.5 ms [E]** more, with the modeled
maximum proof at 458,080 B [Mod]. That alternative needs a security decision by the owner (see 3.2).
Wrapping or replacing the opening in the VEIL or Binius64 style costs more than it saves for this
construction (see 3.3 and 3.4).

Sources read: Flock arXiv 2607.27491 (PDF; Section 5 and Appendix C in full); Binius64 spec
(binius.xyz/spec.pdf, Sections 6.3 and 7 in full); Ligerito (author copy angeris.github.io/papers/ligerito.pdf;
it does not cover zero knowledge); VEIL from its ePrint abstract, veil.succinct.xyz and its reference code
(`succinctlabs/sp1`, `slop/crates/veil`, README and `zk/stacked_pcs/prover.rs`); BinarySpartan from its
ePrint abstract only.

**Blocked:** every ePrint PDF returned HTTP 403: 2026/391, 2026/683, 2026/1656 and 2025/1187. No public
copy of 2026/391 (the Zook paper) was found; a third-party proxy mirror exists and was not used. The
following are therefore not verified against the paper:

- the paper's list-decoding statements and their exact error terms (used in 3.2);
- whether its zero-knowledge code-switching covers out-of-domain samples (3.2);
- VEIL's theorem statements beyond its site's lemma index (3.3);
- whether BinarySpartan discusses zero knowledge anywhere (its abstract does not).

For Zook's protocol this note relies on [PROTOCOL_Q.md](../DESIGN_Q/protocol/PROTOCOL_Q.md) and the
opening code (`src/pk/qopen_*.rs`, `qverify_*.rs` of the zx6 mirror).

---

## 1. Map of the opening

### 1.1 What the front end hands over (PROTOCOL_Q steps 7 to 9; `qopen_prover.rs` interface)

The opening proves **one hidden linear claim** [A] (N1 to N8 of PROTOCOL_Q, unproved):

    <msg1, sigma1> + <msg2, sigma2> = mu_hlc

- **`msg1 = M0`.** The level-0 message is a 786,758 x 32 matrix. It holds the packed witness body
  (786,432 = 3 x 2^16 x 4 rows), 320 fresh pad rows and 6 carried rows, which hold the 163 front-end coins
  (`g`, zero-check masks, `rho1, rho2, pi`, lincheck masks).
- **`sigma1`, body part.** On the body it is a sum of two F2-linear images:
  `Lambda_C(eq(x^C, cell)) + Lambda_AB(eq(x^AB, cell))`. These come from the batched relations R1 + eta R2,
  the trace-dual Horner link, and the squaring check BL + BS. Equivalently, it is a sum of 256 K-tensors (N8).
  The opening never materializes it at level 0. It works from the statistics of each claim: the 128 images
  `Lambda(beta_b)` and the lane-bank statistic `S[lane][v]` (`L0Claim`).
- **`sigma1`, carried rows.** It is dense on the carried rows (the table of PROTOCOL_Q step 9) and zero on
  the pads.
- **`msg2 = f2`.** These are the W2 coefficients: 102 pads, then the 129 auxiliary cells
  (`rho_sq, s_sq, q_1..q_127`), then the fold-mask coins `M_s` (2 mu_s per level). `sigma2` is zero on the
  pads and on the mask coins (INV-1).

Front-end evaluation claims (zero-check `a, b, c`, lincheck `V^AB`) are **never revealed**. They enter
only through `mu_hlc`, which is why the kernel is F2-linear and not a single eq-tensor as in Flock.

### 1.2 Oracles, masks, pads, salts, queries (`OpenShape::design_q`)

| Object | Size | Randomness | Queries | Revealed |
|---|---|---|---|---|
| `O_0` (front end commits it) | K0 = 786,758 rows x 32 lanes; domain sixteenths 7..15 of 2^21, n0 = 1,179,648; rate 2/3 | 320 pad rows (kappa0 = 320); one 16 B salt per leaf | t0 = 320, with replacement, 19-bit PoW before | 32 cells + salt per distinct row, multiproof over the forest |
| `W2 \| G2` (one tree, 2 lanes) | K2 = 265 cells; n2 = 2,048 | 102 pads, `M_s` coins, blinder `G2` (265); salts | 102 | W2 and G2 cells at the distinct positions |
| Level-0 fold, 5 rounds over the lane bits | — | `M_0` (10 coins) | — | masked `(c0, c2)` per round |
| `O_1` | K1 = 49,285 x 16; n1 = 2^18 (upper half); rate 0.188 | 112 pad rows, salts | 112, PoW 19 | 16 cells + salt |
| Level-1 fold, 4 rounds | — | `M_1` | — | masked `(c0, c2)` |
| `O_2` | K2 = 3,195 x 16; n = 2^14 | 114 pads, salts | 114, PoW 19 | 16 cells + salt |
| `O_3 \| G_a` (merged) | K3 = 367 x (16 + 1 blinder lane); n = 2,048; pad rule 2 | 111 pads; `G_a` (367); salts | 111, PoW 19 | 17 cells + salt |
| Terminal | `mu'`, `u_a = g_a + gamma v` (367), `u2 = g2 + gamma f2` (265) | `g_a`, `g2` | — | `mu'`, `u_a`, `u2` |

The verifier runs, from the front-end challenges onward:

- one fold challenge per round, followed after each switch by the queries `Q_s` and a batching vector
  `zeta_s`;
- the query answer `z_q = sum_c eqw_c O_s[Q_q][c]`, which updates `run`;
- the new kernel, `LAY-DP(k' + sum_q zeta_q Bas_s(Q_q))`.

At the end it makes three checks: the final linear check, `u_a` against `G_a`, and `u2` against `G2`.
Zero knowledge is argued in PROTOCOL_Q section 6 [A]: opened rows are uniform because pads outnumber the
distinct queries, fold messages are uniform because of `M_s`, `u_a` and `u2` are translations, and leaves are
salted. Proof bytes, as a maximum bound [Mod]:

| Component | Max bytes |
|---|---|
| `O_0` openings | 289,792 |
| `O_1` | 70,400 |
| `O_2` | 56,992 |
| `O_3 \| G_a` | 46,720 |
| `W2 \| G2` | 18,784 |
| `u_a + u2` | 10,112 |
| Other | about 3,400 |
| **Total** | **496,192** |

### 1.3 Attribution of the measured items

Measured items come from T2, a single proof whose items sum to 27.9 ms. The stage median is 29.8 ms over
21 proofs [M]. The opening uses 10.2 to 12.4 of 16 threads [M]. Classes:

- (i) inherent to the construction on this witness;
- (ii) privacy machinery;
- (iii) parameter choice;
- (iv) implementation.

| Item | ms [M] | Class | Reason (counts [E] unless marked) |
|---|---|---|---|
| L0 Gram matrices | 1.8 | (i) | First-round messages of the lane sumcheck, built from statistics. Flock pays for a dense `b_combined` over 2^25 cells plus the round messages instead; its source comment calls that combine "DRAM-store bound". The factored and map-reuse variants were already built and showed no clear end-to-end gain [M, CURRENT_STATE]; do not re-propose them. |
| L0 witness fold, K0 x 32 mul-adds | 4.5 | (i), plus (iv) because it runs alone | Reads 786,758 x 32 x 16 B = 403 MB. At the measured 96 GB/s [M, T0] the floor is 4.2 ms, so it is at bandwidth. Flock reads 2^25 cells (537 MB) in its own fold. **It cannot be fused into an earlier witness pass:** the weights `w = eq(theta_0)` exist only after the masked L0 round messages, which need the Gram matrices, which need `eta'`. That is after the last front-end pass. Fusing it would put a challenge before the data it binds. |
| L0 folded kernel (byte tables) | 3.1 | (i)/(ii) mixed, plus (iv) | Exists because the hidden link makes the kernel F2-linear. 16 table lookups per (claim, sub-instance, block, row group). Compute-bound and independent of the fold, but serialized after it. |
| L1 LAY-DP columns | 0.3 | (iv) | A copy of 12.6 MB. It could be the fold's write layout. |
| L1 encode, 16 lanes, n = 2^18 | 5.6 | (i) about 2.8, (iii) about 2.8 | 4.19 M cells, against Flock's 2.10 M. The factor of 2 is 1.5x (message of 788 K, because L0 folds 32 lanes instead of 64) times 1.33x (rate 0.188 against 1/4). The rate is forced by the UD query budget under the byte cap: halving the domain costs 516,352 B [Mod, B1]. |
| L1 salts, leaves, tree | 0.7 | (i); (ii) is about 1/17 of the leaf bytes, about 0.04 ms | |
| O_0 query answers | 0.2 | (i) | |
| L1 kernel update | 4.7 | (i) about 2, (iii) about 1, (iv) about 1.5 | A transposed transform over ambient dimension 21 with 320 points; Flock's counterpart is `induce_sumcheck_poly`, at 2^20 with 218 queries. Two code findings: (a) `kvec[i] += kp[i]` over 786,758 cells is a **serial loop** in `qopen_prover.rs`, reading and writing about 38 MB on one core; (b) the queries occupy only 9/16 of the ambient space, so the "dense" test (at least 3/4 of blocks active) never fires on the wide layers. These run one layer per pass through the sparse path; the fused path `tr_fused` is never taken. A 32 MB zero-filled buffer is also allocated on every call. |
| L2 and L3 kernel updates | 1.1 + 0.3 | (i) | |
| Fold stages L1, L2, L3 | 1.9 + 0.4 + 0.1 | (i), plus (iv) | Round message and fold are separate passes over 2 x 12.6 MB per round. |
| Grinding, 19 bits x 4 | 0.5 | (iii) | Bought because of the byte cap. Each extra bit is worth about 6 KB [Mod, B1]. |
| L2 and L3: LAY-DP, encode, salts, trees | 2.3 | (i) about 1.0, (ii) about 0.1, (iv) about 1.0 | The L3 tree takes 0.7 ms for 2,048 leaves of 288 B (0.6 MB), and the L2 tree 0.5 ms for 4.4 MB. Both are far above a hashing count. L3 is 367 rows instead of 200 because of rule-2 pads (ii). |
| W2/G2 commit | 0.3 | (ii) | Fold masks; also the link-chain auxiliary cells, which are privacy machinery of the front end. |
| Unaccounted (stage median minus single-proof sum) | 1.9 | (iv) | Transcript glue, the allocation of the 32 MB zero buffer, and the difference between median and sample. |

Totals [E]:

- (ii) privacy: about 0.5 ms, plus part of the folded kernel's shape.
- (iii) parameters: about 5 to 6 ms.
- (iv) implementation: about 4 to 7 ms.
- (i) the rest: about 17 to 19 ms.

Bytes spent on privacy [Mod]:

| Item | Bytes |
|---|---|
| Salts | 12,144 |
| W2/G2 openings | about 18,800 |
| `u_a + u2` beyond a plain final vector of about 200 cells | about 7,000 |
| `G_a` lane | 1,776 |
| **About** | **40 KB** |

Flock's 15.1 ms comes from an instrumented worker that is slower than its harness (175 against 143 ms per
proof) [M]. The gap may be smaller than 15 ms.

---

## 2. Same-construction improvements (ranked by expected ms)

None of these changes the transcript, the parameters, the RNG draw order or the proof format.
**Fixed-input proof identity is expected** for all of S1 to S6. The reference is SHA-256 `be7d5df7...`,
475,712 B (X86_FULL/CHECKPOINT.md). All savings below are [E].

| # | Change | Count behind it | Expected saving | Bytes |
|---|---|---|---|---|
| S1 | **Run the L0 witness fold and the L0 folded kernel concurrently.** Both depend only on `w`. **Already built and measured by a concurrent run, so it is not a proposal any more** (IDEA_LOG 3a, `ZC_L0_OVERLAP`, default on in zx6). | The estimate was 1.5 to 3.0 ms. **Measured [M]: overlapped step 6.9 to 7.0 ms against 7.6 to 7.7, so -0.6 ms**; end-to-end within noise; proof byte-identical (`logs/ovl-*.log`). The two halves contend for the same cores more than the count assumed. | **0.6 ms [M]** | identical [M] |
| S2 | **Kernel update:** (a) parallelize the `kp` add and fuse it into `lay_dp` of the kernel (or into the last transposed pass); (b) block-sparse fused passes: call `tr_fused`-style strips over the active block list whenever at least 8 blocks are active, instead of only above 3/4 density; (c) reuse a pre-faulted transform buffer instead of `zeroed_cells(2^21)` on each call. | (a) 38 MB on one core, about 1 to 2.5 ms on this host (a guess from single-core bandwidth; split it first with the existing `ZC_BAS_T` timer); (b) about 8 wide layers x about 18 MB live, one pass each, against about 2 fused passes; (c) 32 MB of page faults per proof. Applies also to L2 (1.1 ms). | **1.5 to 3.0 ms** | identical (XOR sums; order-independent) |
| S3 | **Fused fold and next message in `DenseStage`:** fold with `theta_j` and accumulate the round j+1 `(c0, c2)` in the same pass (Flock does the same in `fold_and_msg_lsb`). | L1: 4 rounds over 2 x 12.6 MB, falling to about half the passes; L2 is small. | **0.5 to 0.9 ms** | identical |
| S4 | **Small-level fixed costs:** the L3 tree (0.7 ms for 0.6 MB of leaves) and the L2 tree (0.5 ms for 4.4 MB). Check whether `salted_tree` runs serially or wakes the pool for each layer; use one hashing task per small tree, and overlap the L3 tree with the L3 fold stage, whose data is already present. | Expected cost from the hashing count is under 0.15 ms each. | **0.5 to 1.0 ms** | identical |
| S5 | **Fold writes the L1 column layout directly** (LAY-DP fused into `fold_rows_fixed_par`). The pads are drawn before the fold in the same RNG order. | A 12.6 MB copy. | 0.2 to 0.3 ms | identical if the draw order is kept |
| S6 | **Close the 1.9 ms of untimed glue:** add timers around the transcript, the allocations and the `Opening` copies, then fix what appears. | 1.9 ms [M, difference]. | 0 to 1.5 ms | identical |

Total for S1 to S6: **about 3 to 7 ms**, with S1 at its measured 0.6 ms and the rest [E]. That would put the
opening at about 23 to 27 ms.

**Newer medians.** The concurrent run's medians (21 proofs, zx6, `logs/open-median.log`) supersede T2's
single-proof items where they differ [M]:

| Item | ms |
|---|---|
| L1 encode | 5.7 |
| L1 kernel update | 4.9 |
| L0 witness fold | 4.5 |
| L0 folded kernel | 3.1 |
| L1 fold stage | 1.8 |
| **Gram** | **0.9** (not 1.8) |
| **Grinding, total** | **1.7** (not 0.5) |
| Opening | 30.5 |

That run judged the kernel update to be "dense transposed layers, near compute/bandwidth bound". This note
reads the code differently [E, code reading]. The positions lie in sixteenths 7..15, so the active
fraction of blocks stays at 9/16 or less until the blocks reach 2^19 cells. The density test needs at least
3/4. About 10 layers (blocks of 2^9 to 2^18 cells) therefore take the parallel *sparse* path, one
unfused pass each, about 10 x 36 MB, about 3.7 ms at 96 GB/s. That traffic alone would explain most of
the 4.9 ms. Step 1 of section 4.1 (the `ZC_BAS_T` per-layer timer) settles which reading is right before
anything is built. These items
overlap partly with the "opening serial pieces" that CURRENT_STATE estimates in its 10 ms bucket; they
are not additive with it.

Parameter changes that stay in the same construction and theorem form (UD) change the bytes:

| # | Change | Count | Result |
|---|---|---|---|
| P1 | L1 domain of 14/16 of 2^18 (a union of cosets, as at level 0) | t1 112 to 117; 498,544 B max [Mod]; L1 cells 4.19 M to 3.67 M | about 0.7 ms saved [E]; extends risk N9/INV-7' to level 1 [A]. 12/16 is 501,968 B [Mod] (over) and needs about 1 more grinding bit. |
| P2 | Smaller first fold factor (16 lanes at L0) | L1 becomes 8.98 M cells [Mod, B1] | **rejected**: doubles the L1 encode (+5.6 ms [E]) |
| P3 | Larger first fold factor (64 lanes at L0) | 629,008 B [Mod, B1] | **rejected**: over the cap |
| P4 | Fold factor 8 at later levels (Flock's shape) | The cells in later oracles depend on message length and rate, not on the fold factor; more levels add roots, PoW and opening sets | **no gain** [E] |
| P5 | Halve the L1 domain under UD | 516,352 B, or 22-bit grinding (+about 11 ms) [Mod, B1] | **rejected** |

---

## 3. Alternative hiding openings

### 3.1 What the literature does for zero knowledge

| Work | Mechanism for zero knowledge | Revealed view | Status |
|---|---|---|---|
| Flock (arXiv 2607.27491, Section 1.1 and App. C) | none; "only offers succinctness and not zero-knowledge", "expect ... at a relatively low cost (e.g., via [CFW26, DHRR26])", that is, the Zook paper and VEIL | Clear evaluations, sumcheck messages and codeword symbols. Ligerito in the Johnson regime: OOD sample per level (dropped at L0, Remark 11); MCA up to Johnson (Thm 8, from [BCH+25, Thm 4.6]); Lemma 9; query count t = lambda / -log(1 - gamma) | [P] soundness sketch; no zero knowledge |
| Ligerito (author PDF) | none | — | [P] UD only |
| CFW26 (2026/391, Zook) | ZK sumcheck IOR plus ZK code-switching IOR, composed (abstract). As implemented here: sum-zero fold masks `M_s` in W2, `kappa_s >= distinct queries` pad rows, salts, blinded terminal | §1.2 | [P] for the paper's construction (abstract read; body blocked); [A] for packed Design Q |
| Binius64 spec, §7.2 Batched ZK BaseFold | A **full-size uniform mask codeword `omega_r`** committed as a second interleaved row beside each witness-dependent oracle, plus a **ZK pad** of `|P_r| >= q` uniform coordinates. The parties fold the mask coordinate Y first: the prover sends `s' = <omega, T>`, then `gamma`, then `M^gamma = (1 - gamma) M + gamma omega` is uniform, and BaseFold runs **non-ZK** on it. No salts: the mask symbol in each leaf salts it. §6.3: Libra masking fails for a plain sumcheck in characteristic 2 but works for the eq-weighted check (Thm 6.3). §7.1: the rest of the system becomes ZK by composition with IronSpartan, with OTP keys in a precommit segment. | opened `Enc(M)[e]` (uniform by the pad lemma), `Enc(omega)[e]` (determined), `s'`, and a non-ZK BaseFold transcript on uniform data | [P] for the protocol; Lemma 7.2 (pad independence) has its "proof deferred" |
| VEIL (2026/683; site and `slop/crates/veil`) | A compiler: OTP-mask every non-oracle message, prove the verifier's algebraic checks in a small ZK R1CS, and open oracles with a ZK stacked PCS. That PCS has **`EF::D` random mask columns** beside the data and **`query_count` random padding rows**; the evaluations of each column are sent; then a random linear combination over columns (the mask columns make it uniform) and BaseFold on the result. | ciphertexts, the RLC vector's BaseFold transcript, opened rows (pads and mask columns) | [P] per site lemmas 4.3, 4.7, 4.8 ("partial zkness"); measured over a 31-bit field: 3% prover, 22% verifier, 12% proof [P, abstract] |
| BinarySpartan (2026/1656) | Abstract states transparency and polylog proofs only; nothing on zero knowledge was found | — | blocked beyond the abstract |

### 3.2 (A2) Zook's IOPP in the Johnson/list-decoding regime at levels 1 and up, with a halved L1 domain — **recommended alternative**

- **Same construction, different regime and geometry.**
  - Level 0 stays UD. At rate 2/3 the Johnson factor `sqrt(rho) + eta` is worse than UD: 327 against 320
    queries [Mod, T3].
  - Levels 1 to 3 and W2 use the Johnson factor, as in Flock's `m32_fast.toml` (`eta = 0.02`), with
    1 OOD sample per later level.
  - The L1 domain is 2^17 (rate 0.376).
- **Counts [Mod].**

  | | Queries t0..t3 | W2 queries | Max proof | Expected proof | L1 cells |
  |---|---|---|---|---|---|
  | Today | 320/112/114/111 | 102 | 496,192 B | — | 4.19 M |
  | A2, eta 0.02 | 320/**128**/75/67 | 55 | **458,080 B** | 440,389 B | **2.10 M** (Flock's size) |
  | A2, eta 0.05 | 320/142/82/74 | 61 | 472,672 B | — | — |

  At eta 0.02 there are 42 KB of headroom left. The L1 domain alone under Johnson (L1 kept at 2^18):
  430,208 B. The OOD sample is budgeted as one extra pad per level. The ledger in these runs omits the OOD
  and MCA terms (see below).
- **Prover cost [E].**
  - L1 encode 5.6 to about 2.8 ms; L1 tree 0.7 to 0.35 ms.
  - L2 kernel update (dimension 18 to 17) 1.1 to about 0.6 ms.
  - Plus the OOD work: one `eq(z)` tensor added to `kcols` at each later level (788 K products at L1,
    about 0.1 ms) and one inner product for the OOD answer (about 0.1 ms).
  - Plus fold grinding for the MCA error. Using Flock's Thm 8 at L1 (n = 2^17, rho = 0.376,
    eta = 0.02): `mu = 16`, `a` is about 2^38.7, and the error is about 2^-86 per first fold round, so
    about 15 bits of fold grinding are needed (Flock: 14). At the measured 0.48 ms for 19 bits that is
    about 0.03 ms per level.
  - **Net: about 3.5 to 4.5 ms.** The 42 KB of headroom could also buy 19 to about 13 bits of query
    grinding (about 0.4 ms) or a 3/4 level-0 rate. The latter still fails: 527,344 B [Mod].
- **Encodings and hashes.** One encoding of 2.10 M cells instead of 4.19 M at L1. Hashed leaf bytes after
  O_0: 72 MB to about 38 MB [E]. O_0 is unchanged.
- **Revealed view.** Today's view plus one masked OOD answer `y_s = <msg_s, eq(z_s)>` per later level. The
  pad rows carry nonzero eq weight, so `y_s` is uniform provided the pad map is onto for the `t_s`
  query functionals plus the OOD functional. That is the PAD(s) lemma with one more row, and needs
  `kappa_s >= t_s + 1` [A]. The model budgets it.
- **Security status.**
  - [P] MCA up to Johnson ([BCH+25] Thm 4.6, as adapted in Flock's Thm 8) and Flock's Lemma 9 (a sketch,
    not ZK).
  - [P, unverified] per the owner's note, the 2026-11-16 revision of the Zook paper covers list decoding;
    the PDF is blocked here, so its exact statements and whether its ZK code-switching admits OOD samples
    are unchecked.
  - [A] the composition with packed Design Q and the pad lemma with the OOD row.
  - The machine-checked capstone is the UD instantiation. **Whether the benchmarked profile may use list
    decoding is the owner's open decision (2026-11-25)**; this design does not take it.

### 3.3 (A3) VEIL-style wrapper around a non-ZK Flock/Ligerito opening — **not recommended**

- **What it needs here:**
  - OTP keys for every non-oracle message: 17 rounds x 2 fold coefficients, plus the terminal vector (about
    200 cells), plus the per-level OOD answers;
  - an inner ZK R1CS proving the opening verifier's algebra, which needs a second ZK proof system;
  - a ZK stacked PCS at level 0: about 1 mask column (16 B per row) plus `query_count` pad rows.
- **Why it does not fit.** VEIL's PCS needs the kernel to be **one tensor across lanes**: it sends column
  evaluations and then takes a random linear combination. Zook's level-0 kernel is a sum of 256 tensors
  (N8). Sending 256 x 32 column evaluations under OTP would replace the 1.8 ms Gram-from-statistics path
  with 8,192 masked values and a dense kernel build [E, worse].
- **Cost [E].** The privacy it removes is about 0.5 ms and about 40 KB. It adds the inner proof (Binius64's
  IronSpartan route) and a mask column at L0: +1/32 of the commit encode, about 1 to 2 ms of commit.
- **Security.** [P] for VEIL's own setting (its site labels the PCS lemma "partial zkness"); [A] for any
  application to packed Zook.
- It replaces the construction that the Lean capstone tracks, which is the owner's decision.

### 3.4 (A4) Binius64 Batched ZK BaseFold (Aurora-style mask codeword) — **rejected by count**

- **At level 0.** A full-size `omega` doubles the level-0 commitment: +37.75 M encoded cells and about
  +600 MB hashed [E], tens of ms. Opened rows double: +about 164 KB, so it does not fit the 500,000 B cap.
- **At level 1 only.** The masked level-0 lane sumcheck would be kept and `omega_1` (4.19 M cells) added at
  L1, so the later levels run non-ZK. That costs +5.6 ms of encode and saves about 0.5 ms and about 30 KB
  [E].
- **Security.** [P] protocol; pad Lemma 7.2 is unproved in the spec.

### 3.5 (A5) Flock geometry made hiding (64 lanes at L0, rate 1/2, Johnson, 218 L0 queries) — **outside the opening**

- **Opening side [E].** L1 is 524 K at rate 1/4 = 2.10 M cells; the L0 kernel update shrinks with 218
  points at 2^20; the L0 fold reads 33.5 M cells, more than today. Estimated opening saving 6 to 8 ms.
- **Commit side [E].** Level 0 becomes 2^20 x 64 = 67 M encoded cells against 37.75 M (+78%), tens of ms.
- **Bytes [E, Flock's 439,023 B largest proof is the anchor].** L0 openings are about 218 x 1,040 B plus
  siblings, about 300 KB. With salts, W2 and the terminal this is roughly 470 to 480 KB: tight.
- **Security.** [P] Flock's soundness sketch; [A] zero knowledge.
- **Verdict.** A whole-prover trade, not an opening improvement. Not proposed.

### 3.6 Recommendation

Prototype order:

1. **S2** (same construction, identical bytes, no security change). S1 is done (-0.6 ms [M]).
2. **A2**, only if the owner allows the list-decoding profile. It is the only alternative that reduces
   encoded cells after O_0, it keeps Zook's ZK mechanism, and every piece except the OOD pad row has a
   published counterpart.

A3 and A4 add more cost than the privacy machinery they remove (about 0.5 ms).

---

## 4. Prototype plans

### 4.1 S2 (same construction; S1 is already in zx6)

1. **Split the timing; no behavior change.**
   - Run with `ZC_BAS_T=1`, which already prints the per-layer times of `bas_combination`.
   - Add timers around the `kp` add and the kernel `lay_dp` in `qopen_prover.rs::prove`.
   - Needs one authorized server run: `~/bench-run`, the zx6 copy, 21 proofs.
2. **S2(a).** In `qopen_prover.rs`, replace the serial loop with a new
   `qopen_fold::lay_dp_add(&kvec, &kp, ls, nx) -> Vec<F>`, which does a parallel add inside the
   body-row loop of `lay_dp`.
3. **S2(b).** In `qopen_code.rs::bas_combination_impl`, add a branch taken when `!dense && ids.len() >= 8 &&
   bsz >= 2^12`. It runs `tr_fused_blocks(&ntt, w, dim, layer, g, k, &ids_at_layer(l0))` on the active
   blocks of the lowest of g = 4 layers. The function is new: `tr_fused` with an explicit block list.
4. **S2(c).** Keep a `thread_local` or `LazyLock<Mutex<Vec<F>>>` pre-faulted buffer of `2^dim` cells, and
   zero only the active blocks.
5. **S1** is already implemented as `ZC_L0_OVERLAP` in zx6 and measured at -0.6 ms [M]. No further work.
6. **Test oracles.**
   - `bas_combination` against the scalar layer loop, using the explicit differential oracle already in
     `qopen_code.rs`, at reduced shapes and full size, with random points in the 9/16 domain and with
     points concentrated in one coset.
   - `stage0` output `(v, kfold, theta)` equal on both switch settings.
   - `prove(..., Some(claim0))` self-check (claim chain, kernel consistency at each switch, final
     decision).
   - Full-size fixed-input proof SHA-256 equal to `be7d5df7...` (475,712 B).
   - The honest, tamper, false-witness and changed-statement suite, as used for the zx4 selection.
   - Then an A/B/B/A timing run (5 warmups, 31 proofs), only with authorization.

### 4.2 A2 (list-decoding later levels, L1 domain 2^17)

1. **Ledger first; no code.**
   - A concurrent run has started `X86_FULL/ld_model.py` (track 4a). It cites the 2026-11-16 Zook PDF,
     BCHKS 2025/2055, Jo 2026/891 and Flock App. C. Extend that file rather than writing a new one. Add the
     A2 geometry (L0 UD; L1 at 2^17; levels 1 to 3 and W2 in the Johnson regime; one OOD sample per later
     level), with:
     - per later level: the list size `L = 1/(2 eta sqrt(rho))`;
     - OOD error `L^2/2 * m/|F|`;
     - MCA error `2^(mu-i) * a / |F|` from Flock's Thm 8, minus fold-grinding bits;
     - query term `(sqrt(rho) + eta)^t / 2^19`.
   - It solves for t, the pads (`kappa >= t + 1`) and the fold-grinding bits.
   - Output: the profile and the max bytes. Acceptance: at least 100 modeled bits and at most 500,000 B.
   - Get the owner's decision on list decoding and the Zook paper's statements (PDF needed from the owner)
     before step 2.
2. **Parameters.** `qopen_params.rs`: `OpenShape::design_q_ld()` with L1 `up(4, 49_152, 21, kappa, 128, 17,
   false)` and the later t from step 1. Add `ood: Vec<usize>` and `fold_pow_bits: Vec<u32>` to `OpenShape`;
   mirror them in `qverify_params.rs`.
3. **Prover.** `qopen_prover.rs::prove`, after `observe(root(O_{s+1}))`:
   - `grind_pow(fold_pow_bits)` where the ledger needs it;
   - sample `z_s in K^(log K_{s+1})`; send `y_s = <cols, eq_layout(z_s)>`; sample `xi_s`;
   - set `run += xi_s y_s` and `kcols += xi_s eq_layout(z_s)`.
   - `eq_layout` is the eq-tensor permuted by the LAY-DP reshape. It factorizes along the column bits
     (N10).
4. **Verifier.**
   - `qverify_transcript.rs`: the new order.
   - `qverify_fold.rs` and `qverify_factored.rs`: add the `xi_s eq(z_s, .)` term to the kernel.
   - The factored verifier evaluates it at the residual point as an eq product.
   - `qverify_proof.rs`: serialize `y_s` and the fold-PoW nonces.
5. **Test oracles.**
   - Reduced shapes A, B and C with OOD on; `prove(Some(claim0))` self-checks; honest verification.
   - Tamper `y_s`, `xi`-dependent rows and nonces; all four false witnesses.
   - A rank test that the pad map is onto for `t_s` distinct query functionals plus the OOD functional, at
     every level and over random draws. This extends the `simulate()` / T4 test of `ref_q.py`, and the
     reference gets the same OOD step.
   - Proof bytes against the step-1 model.
   - Then a stage timing of the L1 encode and the kernel updates against the zx6 build, with authorization.
