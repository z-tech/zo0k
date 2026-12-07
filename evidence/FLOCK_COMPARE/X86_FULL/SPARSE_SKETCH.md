# Track 5: sparse sketch over GF(256) with Reed-Solomon on the syndrome — costed and REJECTED (2026-11-30)

**Status: model arithmetic and counting only.** No encoder, prover, verifier or serializer was built or run, and the
server was not used. Labels on every number:
- **[M]** measured earlier, with the source named;
- **[C]** counted from parameters or formulas (exact or a rigorous bound);
- **[Mod]** output of the unproved sizing model (`../X86_REASSESS/parameter-model/model.py` via `ld_model.py`);
- **[E]** estimate, with its assumption stated.

Reproduce everything with `python3 -I -B src/sparse_sketch_model.py` (about 2 minutes, standard library only).
The output is saved in `src/sparse_sketch_model_output.txt` and `src/sparse_sketch_model_output.json`.

## 1. Verdict first

**Rejected. The failing quantity is the level-0 query count.** No prototype is proposed, and an encoder screen is
not justified.

- **The construction in NEXT_IDEAS §5.** Systematic message of 786,760 rows × 32 F128 lanes; a GF(256) sketch with
  c = 8 and d = 32 (syndrome m/4); RS over F128 on 458,752 points.
  - With high probability it is a good code. The kernel distance is at least 0.1549·m except with probability
    2^-100 [C], so γ = 0.0978 [C].
  - It needs **t0 = 1,931 level-0 queries** under Bolt's own soundness rule [C]. The cap allows at most about
    **409** at 32 lanes, and that allowance is optimistic: it uses expected bytes and the list-decoded later levels.
  - Expected proof size: **1,684,747 B [Mod]**, against the 500,000 B cap.
- **No variant fits under a published rule.** That includes any compression, any lane count (8, 16, 32), any
  codeword expansion N/m up to 2.5, and the best-case weighted query split. A fit appears only at N/m = 3, where
  the sketch is no longer compressing (a = 1) and the codeword is twice today's (§4).
- **Two unproved relaxations together are still not enough.** These are a unique-decoding-radius proximity gap for
  general linear codes and an optimally weighted query split. The best concrete profile under both (P2: 16 lanes,
  N ≈ 2m) models at **514,200 B maximum** (491,712 B expected) [Mod], over the cap. It also commits **37% more
  hashed bytes** than today [C].
- **The encoder is not cheaper either.** The sparse product alone reads c × message = **3.22 GB of randomly placed
  rows** [C]. At the measured 96 GB/s read peak that is at least **33.6 ms** [E], already more than today's whole
  L0 commitment of **31.8 ms** [M, HASH_GEOM.md §4]. Masking the systematic part for zero knowledge adds a further
  **113 to 138 M butterflies** [C], against roughly 377 M for today's L0 transform.

Why it fails, briefly:
- A systematic code puts most of its length into coordinates protected only by the kernel distance of a
  high-rate sparse matrix.
- For a sketch at today's codeword size (N = 1.5m), the relative distance is at most 1/6 even with an MDS kernel
  (Singleton bound, §4). It is about 0.10 for real GF(256) sketches [C].
- Today's RS code tests at about 0.1665 per query [C]. Here a query catches a far word only about γ/3 ≈ 0.033 of
  the time. That ratio, 5 to 6 times more queries, is what the 500 KB cap cannot absorb.
- Bolt's own profile pays the same price: about 2.4 K queries, with a proof of about 2 MB.

S5 ("binary XOR codes") stays rejected. This note shows the rejection also holds for nonbinary sparse sketches with
subfield coefficients, so it is not an artefact of binary distance.

## 2. Sources

| Key | What | How obtained |
|---|---|---|
| [Bolt] | Gurkan, Novakovic, Rothblum, *Bolt: Faster SNARKs from Sketched Codes*, ePrint 2026/310 (received 2026-02-18, revised 2026-05-20; CRYPTO 2026) | Abstract page https://eprint.iacr.org/2026/310. **The PDF returned HTTP 403 to automated fetch and was not read.** No access control was bypassed: a third-party proxy mirror appeared in search results and was deliberately not used. Every Bolt-specific statement below comes from the public repository, not the paper. |
| [BoltRS] | https://github.com/bcc-research/bolt-rs, commit `3832e47b24e7b3e10525c9c5bcfc1cfe66d525f2` (2026-05-20), shallow-cloned to the session scratchpad | Read: `distance_analysis/q_ldpc.py` and `ldpc.py`; `src/expander/mod.rs` (`new_with_rng`, the construction); `src/sketch_code.rs`; `src/expander/optimized.rs` (the GF(2^8)-coefficient kernel `encode_matrix_inner_product_deferred_opt_8`); `src/bin/code_queries.rs` (query rules and Bolt's proof-size profile); README. |
| [DP23] | Diamond and Posen, proximity gap for tensor combinations of *general* linear codes at e < d/3 | Cited through [BoltRS] `code_queries.rs` ("Ligero / Brakedown (1 − δ/3)"). Not re-read in this task. |
| local | `STRUCTURAL.md` S5/S6, `LIST_DECODING.md`, `ld_model.py`, `OPENING_DESIGN.md`, `HASH_GEOM.md` §4, `NTT_DOMAIN.md` (via CURRENT_STATE), `../X86_TASKS/B1-sweep.md` | repository |

What the Bolt repository fixes:
- **Construction** (`expander/mod.rs`, "biregular construction from Capalbo et al."):
  - repeat each input c times and permute the edges at random;
  - give every edge an independent uniform **nonzero** coefficient;
  - cut the edges into constraints of exactly d;
  - the syndrome length is M = mc/d.
  - Bolt's concrete profile uses c = 8, compression 8 (d = 64), GF(2^8) coefficients on GF(2^32) symbols, and RS
    of rate 1/2 on the syndrome. The codeword is (x, RS(Hx)), of length 1.25m.
- **Query rule** (`code_queries.rs`, quoting Bolt §7.3 and Lemma 5.1). There are two independent pools:
  - q_gen = ⌈λ/−log2(1−γ/3)⌉ over the whole code, where γ is its relative distance;
  - q_rs = ⌈λ/−log2(1−δ_RS/2)⌉ on the RS part.
  - Bolt uses γ = 0.095. At λ = 100 that gives 2,154 + 241 = 2,395 queries, the source of the "about 2 MB" profile.
- **Distance analysis** (`q_ldpc.py`). It computes an **asymptotic** growth-rate root for a regular LDPC ensemble
  over GF(q), with q = 2^32, c = 16, d = 128 in its `__main__`. It gives no finite-length bound and no failure
  probability, so §3 derives them.
- **Open discrepancy.** The GV value for redundancy 1/8 at q = 2^32 is 0.1094, so γ ≤ 0.0875 at N = 1.25m [C]. That
  is below Bolt's 0.095. Without the paper this cannot be resolved, and it does not affect the verdict, which fails
  by a factor of 4 in bytes.

## 3. Item (1): finite-length distance and failure bound for the chosen sketch

### 3.1 Code and the subfield-basis reduction (exact, [C])

Per lane:
- The message is x ∈ F^m, with F = GF(2^128) and m = 786,760. That is K0 = 786,758 (the witness body, 320 pads and
  6 carried rows), rounded up so that 4 | m.
- The syndrome is s = Hx ∈ F^M, with H ∈ GF(256)^{M×m} built as in [BoltRS].
- The codeword is (x, RS_F(s)): RS over F with dimension M on n_rs points.

**Subfield basis.** Since 8 | 128, F is a 16-dimensional GF(256)-space with some basis β_1..β_16. Write
x = Σ_j x_j β_j with each x_j ∈ GF(256)^m. Because H has GF(256) entries:
- Hx = Σ_j (H x_j) β_j, so Hx = 0 if and only if H x_j = 0 for every j;
- supp(x) = ∪_j supp(x_j).

Hence the minimum weight of ker_F(H) **equals** that of ker_GF(256)(H) (call it d_ker). This is exact. The RS part is
an ordinary MDS code over F.

**Code distance.**
- If x ≠ 0 and Hx = 0, the codeword weight is wt(x) ≥ d_ker.
- If Hx ≠ 0, the RS part alone has weight ≥ n_rs − M + 1, and the systematic part adds at least 1.

So D = min(d_ker, n_rs − M + 2), and γ = D/N with N = m + n_rs.

### 3.2 Failure probability of the random construction (rigorous first-moment bound, [C])

Fix x with support S, |S| = ℓ. Each edge term h_e·x_i is uniform on GF(256)*, independently across edges, and this
still holds when one input hits the same constraint twice. A constraint receiving j edges from S vanishes with
probability:

p_j = (1 + (−1)^j (q−1)^{1−j}) / q,  with p_0 = 1 and p_1 = 0.

The cℓ edges of S occupy a uniformly random cℓ-subset of the Md slots. Therefore:
- Pr[Hx = 0] = [z^{cℓ}] g(z)^M / C(Md, cℓ), where g(z) = Σ_j C(d,j) p_j z^j = ((1+z)^d + (q−1)(1 − z/(q−1))^d)/q;
- E[#weight-ℓ kernel vectors] = C(m,ℓ)(q−1)^ℓ · Pr[Hx = 0];
- dividing by q − 1 for scalar multiples, Pr[d_ker ≤ w] ≤ Σ_{ℓ=2..w} E_ℓ/(q−1).

How the coefficient [z^{cℓ}] g^M is evaluated:
- for ℓ ≤ 24, exactly, by a log-domain truncated power (all coefficients are nonnegative);
- above that, by the saddle-point upper bound g(z)^M / z^{cℓ}, which is valid for every z > 0 and minimised over z.

Checks run in this task:
- **Saddle bound against the exact value.** At ℓ = 3, 10 and 24 the saddle bound is 2.6 to 4.0 nats above the exact
  value, so it is a valid upper bound.
- **Brute force.** On GF(4) with m = 6, c = 2, d = 4, all 4,095 nonzero vectors were enumerated in each of 2,500
  random graphs. The formula's expected kernel counts per weight were 1.636 / 3.485 / 7.879 / 19.768 / 22.485 / 12.704,
  against 1.571 / 3.493 / 7.835 / 19.758 / 22.606 / 12.653 simulated. They agree within sampling noise.

**Results** (m = 786,760 unless stated; "rel" = d_ker/m):

| c, d (syndrome M) | d_ker certified, fail ≤ 2^-100 | at 2^-40 | GV_256(M/m) rel | n_rs (RS dist) | γ = D/N | N / today's 1,179,648 |
|---|---|---|---|---|---|---|
| **8, 32 (196,690) = P1** | **121,843 (0.1549)** | 121,851 | 0.1684 | 458,752 (262,063) | **0.0978** | 1.056 |
| 8, 32 | same | same | 0.1684 | 393,216 (196,527) | 0.1033 | 1.000 |
| 12, 48 | 131,580 (0.1672) | 131,587 | 0.1684 | 458,752 | 0.1056 | 1.056 |
| 16, 64 | 132,411 (0.1683) | 132,416 | 0.1684 | 458,752 | 0.1063 | 1.056 |
| 8, 64 (Bolt's compression) | 51,493 (0.0654) | 51,501 | 0.0764 | 262,144 | 0.0491 | 0.889 |
| 8, 16 (m = 786,758) | 293,383 (0.3729) | 293,391 | 0.3805 | 917,504 | 0.1721 | 1.445 |

All entries are [C].

How to read the table:
- The small-weight terms are tiny. For P1, ℓ = 2 contributes 2^-137.8 and dominates the sum until the sharp
  threshold near 0.155m.
- The certified distance therefore sits 1 to 8% below GV, and degree 12 to 16 essentially reaches GV.
- The subfield costs distance at high rate. The GV distance at redundancy 1/8 is 0.0171 / 0.0764 / 0.0964 / 0.1094 /
  0.1208 for q = 2 / 2^8 / 2^16 / 2^32 / 2^128 [C]. GF(256) coefficients give up about 30% of distance against
  2^32 at Bolt's compression. That is less than the binary S5 code loses, but it is not free.

## 4. Item (2): queries for more than 100 bits

Target: the same L0 query error as today, (1 − 196,445/1,179,648)^320 = 2^-84.0 [C]. With 19-bit grinding it fills
the same slot in the existing ledger. All other ledger terms are unchanged. The fold-round proximity error for a
general code under [DP23] is about N/|F| per round, which is ≤ 2^-107 here.

Rules compared:
- (a) Bolt-faithful: (1 − γ/3) for the whole code plus an RS pool at (1 − δ_RS/2);
- (b) a single pool at (1 − γ/3), [DP23];
- (c) a single pool at the unique-decoding radius (1 − γ/2). **No theorem was identified** for general linear codes
  under tensor (lane) folding;
- (d) a Johnson-radius list-decoding rule (√(1−γ)). Hypothetical: the Johnson list bound holds for any code, but
  the correlated-agreement theorems up to Johnson ([BCHKS] Thm 4.6) are **RS-specific**, so list decoding does not
  apply to the sketch part.

**P1 (c = 8, d = 32, γ = 0.0978), level-0 queries [C]:** (a) 1,931 · (b) 1,757 · (c) 1,161 · (d) 1,132.
**Today's RS:** 320 [C].

**Singleton ceiling for any sketch [C].**
- γ ≤ min(d_ker, n_rs − M)/N, with d_ker ≤ M (Singleton for the kernel).
- At N = r·m the best value is γ* = (r − 1)/(2r): 1/6 at r = 1.5 (today's codeword size), 1/4 at r = 2.
- At r = 1.5 that already means t0 ≥ 670 under (c) and ≥ 1,019 under (b), even with an MDS kernel that no sparse
  matrix attains.

**Frontier [C/Mod].**
- Setup: GV-limited kernel distance (above every certified value in §3), the best compression a = M/m for each r,
  later levels list-decoded as in LIST_DECODING.md, and expected bytes (optimistic).
- Weighted queries put a fraction μ of queries on the systematic part. The optimal μ gives distance
  1/(1/δ_ker + n_rs/(n_rs − M)).

| N/m | rule | queries | t0 | expected bytes (32 / 16 / 8 lanes) | fits |
|---|---|---|---|---|---|
| 1.5 | γ/3 | weighted | 1,235 | 1,151,979 / 889,884 / 790,440 | none |
| 1.5 | γ/2 (no thm) | weighted | 814 | 824,136 / 656,218 / 597,162 | none |
| 2.0 | γ/3 | weighted | 768 | 798,011 / 640,365 / 585,718 | none |
| 2.0 | γ/2 (no thm) | weighted | 502 | 581,405 / 483,307 / 454,188 | 16, 8 lanes (expected bytes only) |
| 2.5 | γ/3 | weighted | 597 | 665,531 / 546,156 / 507,918 | none |
| 3.0 | γ/3 | uniform | 497 | 586,589 / 489,601 / 460,960 | 16, 8 (a = 1: no compression left) |

The full grid, uniform and weighted, for r ∈ {1.25, …, 3.0}, is in the output file.

**P2: the frontier point made concrete.**
- Shape: 16 lanes, m = 1,573,516, c = 8, d = 16, M = 786,758, n_rs = 1,572,864, N = 3,146,380 (1.334 × today's
  16-lane L0 domain).
- Certified d_ker = 586,779 (0.3729m, failure ≤ 2^-100) [C].
- γ = 0.1865 with uniform queries, 0.2136 weighted (μ_sys = 0.573) [C].

| rule | t0 | total expected | total max [Mod] |
|---|---|---|---|
| γ/3 uniform | 908 | 721,190 | 754,328 |
| γ/3 weighted | 789 | 652,558 | 683,880 |
| γ/2 uniform (no thm) | 595 | 538,820 | 563,496 |
| **γ/2 weighted (no thm)** | **516** | **491,712** | **514,200: over the cap by 14,200 B** |

## 5. Item (3): privacy of the systematic part

**Today.** Every codeword symbol is an RS combination of all K0 message rows, including κ0 = 320 fresh pad rows.
Any ≤ κ0 opened positions are uniform (the pad lemma), and the privacy machinery costs about 0.5 ms and about
40 KB [E/Mod, OPENING_DESIGN.md §1.3].

**Systematic sketch.** An opened systematic position *is* a message row, so a pad cannot reach it. Without a mask,
the expected witness leakage per proof [C] is:
- P1 (rule a): about 1,220 rows × 32 = **39,040 witness cells**;
- P2: 296 rows × 16 = **4,736 cells**.

That is not zero knowledge.

**Cheapest sound mask identified [A: our argument, unproved].**
- Commit x_sys = w + G·s. Here s holds κ fresh coefficients per lane, and G is an m × κ matrix in which every κ rows
  are independent (RS evaluation: P_i = f_s(α_i), deg f_s < κ), with κ ≥ the number of distinct systematic queries.
- Append r ≥ t_rs fresh pads to the RS message of the syndrome, i.e. encode (Hx, r). This is Zook's existing pad
  rule applied to the RS part.
- s and r are independent, so the opened systematic and RS symbols are jointly uniform.
- σ is zero on s and r, as on today's pads. The code-switch functionals gain the κ-entry rows G_i, which is cheap
  in the kernel update.

Counts [C]:
- P1: κ = 2,048, giving (m/2)·log2 κ·lanes = **138.5 M butterflies**, plus about 711 RS pads.
- P2: κ = 512, giving **113.3 M butterflies**, plus 220 RS pads.
- Either is 30 to 37% of today's roughly 377 M L0 butterflies (STRUCTURAL.md §1; an upper bound). It is also an
  extra pass over the 403 MB message unless fused into the witness generator.
- Proof bytes are unchanged: pads are not opened beyond the rows.

Other options:
- **Not a fix:** VEIL-style mask columns. An opened row still shows its 32 witness cells.
- **About +100% of the commitment:** the Binius-style full mask codeword (OPENING_DESIGN A4).
- **Unanalysed:** sparse random mixing, which would need a rank-failure bound.

## 6. Item (4): code switching, opening work and proof bytes

- **Verifier fold of opened rows:** t0 × lanes F128 mult-adds. P1: 61.8 K [C]. Negligible.
- **Prover L1 kernel update** (today 3.2 ms with 320 points [M, HASH_GEOM §4]):
  - a systematic query adds a unit vector plus its G row;
  - RS queries need a transposed RS transform on the syndrome domain, then Hᵀ, with nnz = c·m: **6.29 M**
    GF(256)×F128 MACs for P1, **12.6 M** for P2 [C];
  - estimated comparable to today [E].
- **Verifier (a new cost).** The final kernel contains Hᵀu for a *random* H, which has no succinct multilinear
  extension.
  - The verifier must build eq(·, r) over all m rows (0.79 M or 1.57 M) and do nnz(H) = 6.29 M or 12.6 M MACs [C].
  - Estimate: 10 to 40 ms on one core at 1 to 3 ns per MAC [E]. That is a verifier-time regression on a reported
    comparison metric.
  - A seed-structured H with a succinct MLE would remove this cost, but the random-construction analysis of §3
    would then no longer apply.
- **Proof bytes** [Mod]. These use the model.py serializer: 528 B per opened 32-lane leaf (272 B at 16 lanes,
  144 B at 8), 32 B multiproof siblings over the forest of N, and the rest of the proof from ld_model.

  | Profile | t0 | L0 bytes (expected) | Rest of proof (exp / max) | Total |
  |---|---|---|---|---|
  | Today, 32 lanes, UD later | 320 | 281,174 exp / 289,792 max | 194,238 / 206,400 | 475,412 / 496,192 max |
  | Today, LD later (modeled, LIST_DECODING) | 320 | same | 144,107 / 152,776 | 425,281 / 442,568 max |
  | P1 rule (a), 32 lanes | 1,931 | 1,540,640 | 144,107 | **1,684,747 expected** |
  | P1 rule (c), 32 lanes | 1,161 | 953,726 | 144,107 | 1,097,833 exp / 1,139,064 max |
  | P1 rule (c), 8 lanes | 1,161 | 582,433 | 177,496 | 759,929 exp / 803,072 max |
  | P2 weighted γ/2 | 516 | 333,283 | 158,429 / 167,640 | 491,712 exp / **514,200 max** |

  The P2 L0 figure is total minus rest.
- **Query allowance under the cap** (expected bytes, LD later levels, so an upper bound) [Mod]: t0 ≤ 409 at
  32 lanes, ≤ 539 at 16, ≤ 606 at 8, for P1's N. The lane count trades leaf bytes against siblings and
  later-level size, but it cannot bridge a 3× query gap.

## 7. Item (5): bytes touched and encoder work against today's commitment

Today's L0 commitment, measured: **31.8 ms** [M, zx6-ag 21-proof medians, HASH_GEOM.md §4]. That is the pass-2
transform with leaf hashing (29.3 ms) plus parents (2.5 ms); pass 1 runs inside the 32.8 ms witness generator.

| | Today (RS, 32 lanes) | P1 (32 lanes, c = 8, d = 32) | P2 (16 lanes, c = 8, d = 16) |
|---|---|---|---|
| Sparse MACs (GF(256)×F128) | 0 | 201.4 M | 201.4 M |
| Sketch gather (pull form; c × message) | 0 | **3.22 GB** of random 512 B rows | **3.22 GB** of random 256 B rows |
| Floor of the gather at 96 GB/s [E] | — | **≥ 33.6 ms** | **≥ 33.6 ms** |
| Syndrome written | — | 100.7 MB | 201.4 MB |
| RS butterflies | ≈ 377 M (upper bound) | 138.0 M | 259.0 M |
| Privacy-mask butterflies | 0 (pads ride in RS) | 138.5 M | 113.3 M |
| Hashed leaf bytes | 622.9 MB | 657.6 MB (+5.6%) | 855.8 MB (+37%) |
| Later-level encoded cells | 4.49 M | 4.49 M | 8.95 M (2×; L1 encode is 5.6 ms today [M]) |

Every number in this table is [C] unless labelled.

Notes [E]:
- **GHASH basis.** Zook's F128 is in the GHASH basis. There, multiplying by an embedded GF(256) element is a full
  F128 multiply, so the 201 M MACs cost about as much as 201 M butterfly multiplications.
- **Byte-diagonal (tower) basis.** Here the multiply is one gf2p8mulb per 4 cells, but the GHASH→tower conversion
  of the message was measured at **10 to 11 ms** [M, NTT_DOMAIN.md], unless the witness is packed in the tower
  basis (backlog).
- **Push form.** Accumulating into the 100 to 200 MB syndrome as rows are generated would turn the gather into
  about 6.4 GB of random read-modify-write traffic beyond L2.
- **Net.** P1 replaces about 377 M butterflies with 138 M + 138 M butterflies + 201 M MACs + 3.2 GB of random
  traffic. P2 is worse. The gather floor alone exceeds today's whole commitment, before any compute.

## 8. Decision and what would reopen it

**Reject.** The exact failing quantities:
1. **Proof bytes, through queries.** The certified P1 needs t0 = 1,931 against at most about 409 allowed, giving
   1,684,747 B expected against the 500,000 B cap. Under every published rule no sparse sketch fits at any
   compression or lane count until the codeword is 3× the message.
2. **The best unproved stack still fails the cap.** P2 is 514,200 B at the modeled maximum.
3. **No encoder saving.** The c × |x| gather of 3.22 GB (≥ 33.6 ms [E]) exceeds the 31.8 ms [M] it would replace.

Reopen only if all of the following appear:
- a published proximity-gap or correlated-agreement theorem for general linear codes under tensor folding at
  radius ≥ γ/2, with weighted query distributions;
- at least 15 KB of bytes freed elsewhere, for example by track 2's shortened digests;
- a cache-local sparse matrix (gather traffic far below c × |x|) with its own finite-length distance bound,
  because §3's random-construction analysis does not cover structured matrices.

Without all three, an encoder screen cannot change the outcome. No server time was used.
