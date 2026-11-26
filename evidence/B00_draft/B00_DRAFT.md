# B00 DRAFT (v0.2): theorem-to-implementation correspondence and delta report

Task B00 ("Draft theorem-to-implementation correspondence and delta report"), 2026-11-19. **Version 0.2 re-bases the
mapping on SPEC v3.2** (the integrated G03 construction). v0.1 (against SPEC v3, `d93f365f...`) is superseded; its rows
are kept in place and revised, with the numbering of E00 D1-D24 unchanged.

**Status: DRAFT for B02 / integration.** G03 is integrated: the authoritative construction is SPEC v3.2 (small masks,
layout LAY-DP, invariants INV-1..INV-7, hiding leaves at every oracle in SPEC section 17). SPEC v3.2 itself is still
labeled PROPOSED and `needs-resolution` in its own header, and its status section 19.5 says v3.2's text as a whole, the
SM8-SM11 checks and the Lean statement of the LAY-DP kernel recursion are not reviewed; privacy and soundness of the
small-mask blocks are ACCEPT in `evidence/G03_smallmask_review/REVIEW.md` (as stated by SPEC; I did not open that
review). Nothing in the construction is proved in Lean beyond what SPEC marks [EST]/[LEAN-scratch]. Every "theorem side"
cell below quotes SPEC v3.2 as written and inherits its evidence class ([PAPER]/[PROP]/[REV-sm]/[COMP]). Nothing here is
final correspondence (that is B02, after H04 and B01).

**What this document is not.**
- It does not license any benchmark claim (task B00 `accept`: "this task alone does not license benchmark claims").
- It does not claim Rust machine-code verification, nor that the Rust source computes what DESIGN.md says. Correspondence
  below is by **reading source** (marked V) or **not inspected** (marked U); reference vectors and Lean-to-Rust tests are
  future work (BD-4, B02).
- It does not prove or review the Rust protocol's own security (DESIGN.md says "no published security proof",
  `rust/bizook/DESIGN.md:3-8`).

**Write discipline.** Written only under `evidence/B00_draft/`. No Rust, Lean, `tasks.json`, or other evidence file was
edited. (v0.2: the Rust sources, DESIGN.md and logs were re-hashed and are byte-identical to v0.1; only the
theorem side changed.) I did not build or run the crate; the arithmetic checks in section 1 re-derive numbers from source and logs
with a short scratch script.

---

## 0. Pins (versions this draft is tied to)

| Object | Path | sha256 (at read time) |
|---|---|---|
| E00 v2 | `evidence/E00/E00.md` | `cdfb6cbadd76f36490dc936c220eb668cbc3047b34cef060ff565a42e49caf4a` |
| **G03 SPEC v3.2** (authoritative; PROPOSED) | `evidence/G03/SPEC.md` | `425ca711a5cbd16d8416ce87fb273ba5eb1bdfcccf4d3df1bbb8ae4a266d991a` (as stated by the coordinator; re-hashed here and equal) |
| SPEC v3 (superseded; v0.1 of this draft) | `evidence/G03/SPEC_v3_archived.md` | `d93f365fa854405ca28e3335d2eb9719ecbf4facd0e01edf45112678e40b70da` (archived layout variant, SPEC section 13.3) |
| SPEC v3.1 (superseded) | `evidence/G03/SPEC_v3.1_archived.md` | `9e92a2cd...` (prefix as quoted in SPEC v3.2 header; not re-hashed here) |
| Scope update | `Bizook/Scaffold/SCOPE_UPDATE.txt` | not hashed here (read in full) |
| Rust crate `bizook3` 0.1.0 | `rust/bizook/` (no git repo at the Lake root, so the revision is pinned by content hash) | |
| `src/protocol.rs` | | `33f1a71060e0425225e82ae7291ea764f73e51c687cdbf40c8651a3d77e95488` |
| `src/code.rs` | | `2066f6dc69a3735ebc9fbdd7034dc5bc525a00e13d8687690562af260764aead` |
| `src/field.rs` | | `ec687b73384f44ac41bdd5261b29ed95247f7be9a23c672b0cf5e1ea7c0232e6` |
| `src/merkle.rs` | | `5d59898a7bc26f190202497c01183dd1a999cbe07bc9d04fbfff59236f774849` |
| `src/sha.rs` | | `3df9964474bbf83484264ae4c9146347c53e1935fd9cbf9c97d947010c23bf99` |
| `src/tests.rs` | | `d97fe4cc28793925e7c335421f770fce9be3b7a6265cfdcfeb8b22f73730c48a` |
| `src/ffi.rs`, `src/lib.rs`, `src/work.rs` | | `11d77a58…`, `4743fcb2…`, `8ef7b444…` |
| `DESIGN.md` | | `837a82e24b4b283dbf34e592fb80c2ac0dbb03b14d4a5401ec17f369ef7f04fa` |
| `include/bizook3.h` | | `5ab09d5e6e5d6af7e92b07494b6e54da73569ee6185afa7c6326cc8a044a4555` |
| `Cargo.lock` | | `e5be934f392f5a55b07d33e5b1270f010062007118d43a3cb893eb0cb9ec6691` |
| `results/bench-20261118.txt` | | `7e3725be41e2abf7376811479764d29cf46d9f6be2d493f11b2ee2d137e061de` |
| `results/parallel-20261118.txt` | | `56090f3d33c48437b887d4fba70be56387f81af512d93869ce168c3cb28df4e2` |

Line numbers below refer to these hashes. All `protocol.rs:N` style citations are relative to `rust/bizook/src/`.
Naming: the protocol is "bizook"; `bizook3` is only the crate/ABI name (memory note).

**Attribution legend** (used in every table):
- **V** = verified by reading the cited source or log in this draft (not by running it).
- **V-E00** = verified by E00's reading and re-confirmed here against the cited line.
- **U** = unverified; nothing in this draft inspected the source of the claim.
- **T** = theorem side, quoted from SPEC v3.2 at the cited section, with its evidence class.

### 0.1 Not inspected (out of scope, so attribution beyond `rust/bizook` is U)
`rust/zook/`, `rust/zlock/`, `rust/experiments/`, `rust/comparisons/` (including `RESULTS.md`), and the zkgolf
repository (`../../zkgolf_ml_dsa/...`), which `rust/README.md:70-77` says holds the C++ adapter, the GordieHowe
frontend and the complete-credential benchmark. `Bizook/PROTOCOL_AUDIT.txt` and `Bizook/Schedule.lean` were not
re-read (E00 D23 is carried unchanged).

---

## 1. Re-verified facts about `rust/bizook` (basis for the rows below)

All of these are source/log reads, re-derived with exact arithmetic.

| # | Fact | Evidence | Attr. |
|---|---|---|---|
| F1 | Relation proved: one batched linear form on an **extended witness**, public triples `w[l]*w[r]=w[o]`, GF(2^16) membership of public indices. The crate takes `(form, target, triples, members)` as inputs. | `DESIGN.md:10-21`; `protocol.rs:73-133` (layout), `236-272` (`batch`), `351-359` (member chain) | V |
| F2 | Order: `commit(w)` (root) first; `form`/`target` supplied only at `prove`; both bound into the transcript start together with the triples, members, root, `SHA256(form)`, target and caller context. | `protocol.rs:328-337`, `410-442`, `193-232` | V |
| F3 | Field: GF(2^128), reduction constant `0x87` (x^128+x^7+x^2+x+1), little-endian bytes. | `field.rs:60` (`0x87`), `134`, `159`; `DESIGN.md:12-14` | V |
| F4 | Code: affine domain `x_i = 2^64 XOR i`; novel (LCH14) basis `beta_j = x^j`; `MAX_LOG = 26`. | `code.rs:13-19`; `DESIGN.md:25-41` | V |
| F5 | Level 0 tree: 16 columns = 8 witness columns (message `W[c*L0..(c+1)*L0]` then `P0` random pad coefficients at positions `L0..L0+P0`) **plus 8 full-length uniform mask columns** `r_c` of `L0+P0` coefficients. One row tree, one root. | `protocol.rs:349-395` (`pads`, `r`, `encode(&parts,...)`), `13`, `318` | V |
| F6 | Mask use: `u = r + lambda*W` over all `8*m0` coefficients **pads included**; `c_r = <abar, r>` is sent **before** `lambda`; kernel is `abar` on message positions and **zero on pads**. | `protocol.rs:471-491`, `276-283` | V |
| F7 | Stage 0: 3 plain (unmasked) sumcheck rounds over the 8-column index of `u`, top bit first; each round sends `(c0,c2)`, middle coefficient is `running + c2`; fold `v_lo + g(v_lo+v_hi)`. | `protocol.rs:293-300` (`fold`), `494-505`, `667-674` | V |
| F8 | Switch: folded `u` (length `L1 = ceil(m0/16)`) laid out as **16 columns, message only, no pads**, rate `L1/D1`, encoded and committed in a second tree. | `protocol.rs:506-516`, `114-115` | V |
| F9 | Stage-0 queries: `t0` row indices (with replacement, low `d0` bits of a SHA-256 digest), rows `(W_c, r_c)` opened; `zeta_q` derived **after** the opened rows are absorbed; kernel updated by `accumulate_points` (transposed encoder on a sparse weight vector). | `protocol.rs:188-191`, `518-541` (prover), `685-704` (verifier); `code.rs:214-268` | V |
| F10 | Stage 1: 4 unmasked sumcheck rounds over the 16-column index; folded vector `v2` of length `L1 = 650` sent **in the clear**; verifier checks `<kernel,v2> = running`, then for each of `t1` queried rows `dot(eq1,row) == evaluate(v2, point(i))`. | `protocol.rs:543-562`, `707-737` | V |
| F11 | No blinder/γ-round after the last fold: nothing like `G_a, G2, µ', gamma, u_a, u2`. No auxiliary oracle `W2`. No front-end sumcheck (no `tau, mu~, epsilon, alpha`). | whole of `protocol.rs` (searched for each round; transcript labels are `t, mu, z, eta, cr, lambda, sc0, g0, root1, q0, open0, zeta, sc1, g1, v2, q1`) | V |
| F12 | Parameters: `t = ceil(SEC/-log2((1+rate)/2)) + 1` in `f64`; `P0 = t(L0+256, D0) + 8`, `L0` a multiple of 256, `D0 = 2^ceil(log2 4(L0+256))`, `D1 = 2^ceil(log2 8 L1)`; `SEC = 110` default; `BZ3_SEC` env override in `1..=200`. | `protocol.rs:10, 30-46, 106-131` | V |
| F13 | Bounds: `n <= 2^24`, triples/members `<= 2^20`, `P0 <= 256`, `d0 <= 26`. | `protocol.rs:74, 110`; `code.rs:13` | V |
| F14 | Hashing: row-leaf SHA-256 over **all** columns of the row, domain-separated by tree id, `log2`, column count, index; **no salt**; node tag `bz3-node`; cap level `CAP = 7`; 2^7 cap nodes carried per tree. | `merkle.rs:1-26, 94-99` (`CAP = 7` at `10`) | V |
| F15 | Fiat-Shamir: SHA-256 chain; challenge = first 16 bytes (field) or first 8 bytes masked to `log` bits (index). | `protocol.rs:162-191` | V |
| F16 | Randomness: 32 bytes from `/dev/urandom`, expanded by SHA-256 counter mode `SHA256("bz3-drbg"||seed||ctr)`; 16 bytes per field cell. | `sha.rs:133-177` | V |
| F17 | One-opening flag set **before** any check; failed attempts also consume it. Verifier rejects any proof of other length. | `protocol.rs:422-425, 630-632, 738` | V |
| F18 | Full-size numbers (credential shape, `n = 80,724`, SEC 110): `L0=10240, P0=150, D0=2^16 (rate 0.15854), t0=141; L1=650, D1=2^13 (rate 0.07935), t1=125`; proof 151,876 B. **Re-derived**: `t` formula gives 141 and 125; the section sum `4+304+16+96+32+4096+141*(256+32*9)+128+16*650+4096+125*(256+32*6)` is 151,876; explicit cells `19+1+6+8+650 = 684`, plus `16*(141+125) = 4,256` opened cells = **4,940 cells read** (caps and paths not counted). Largest single-round query error `141*log2(0.579269) = -111.06` bits. | `DESIGN.md:70-79, 138-153, 224-240`; `tests.rs:190-192` (asserts `141/125/151,876`); `results/bench-20261118.txt:1-14`; scratch arithmetic | V |
| F19 | The bench log's 4th run is `BZ3_SEC=128` (P0=172, t0=164, t1=145, **173,364 B**), not a fourth 110-bit run. | `results/bench-20261118.txt:88-92` | V |
| F20 | Timings in the logs are **standalone `bizook3`** medians: commit 20.3-20.9 ms, prove 4.1-4.2 ms, verify 1.84-1.85 ms (three 110-bit runs, M1 Pro, one thread, loaded host: load average 6.48). | `results/bench-20261118.txt:1-62` | V |
| F21 | Parallel feature changes only scheduling; proof bytes identical. | `src/work.rs`; `results/parallel-20261118.txt` | V |

---

## 2. Correspondence map (Rust backend to SPEC v3.2 `B^sm[Sigma]`, layout LAY-DP)

Legend for the **Match** column: **=** same object (up to naming); **~** same idea, different instantiation;
**≠** structurally different; **∅** no counterpart.

### 2.1 Relation (SPEC §2.3, §4; E00 D1-D3, D17, D20)

| Aspect | SPEC v3.2 (T) | `rust/bizook` | Match | Attr. |
|---|---|---|---|---|
| Statement | `x` public, `cs.Sat x w`, square R1CS over F, sparse `idx` is model data (§2.1, D-5) | `(n, triples, members, form, target, context)`; relation is a **linear form + Hadamard triples + GF(2^16) membership** (F1) | ≠ | V (Rust); T [PROP] |
| Front end | `tau`, masked cubic zero-check sumcheck, gadget `(rho1,rho2,pi,sigma)` in `W2`, batch `(1,eta,eta^2)` (§4) | none; per-triple one-time pads `rho_k, pi_k = rho_k*W[right_k]` in the extended witness, batched squarings by `mu_j` with `(rho, sigma = rho^2)` (F1, F11) | ≠ | V (`protocol.rs:236-272, 368-377, 446-470`) |
| R1CS to this relation | an R1CS adapter would have to supply the form and triples | **not inspected** (zkgolf frontend). Whether a sound R1CS reduction exists with the form fixed after the commit root is an open question. | ∅ | U |
| Commit order | `Pi_1 = W1` is committed after `x` is fixed; `cs` is a model parameter (§6 round 1) | `commit(w)` precedes `(form,target)` (F2) | ~ (committed-witness relation vs adaptive statement) | V |
| Witness layout | witness in `msg1` (length `N1 = q + 3l + 1`: witness, front-mask cells, tail) placed by LAY-DP: `m0` bodies of `B_0` (a power of two) and an overflow region `C_0` (SPEC 2.1, 3.3) | witness `|` 15 chain cells/member `|` `(rho_k,pi_k)` per general triple `|` `(rho,sigma)` `|` zeros, length `8*L0` (`protocol.rs:86-106`) | ≠ | V |
| Statement binding | explicit `x` | form absorbed as `SHA256(form)`; triples/members absorbed raw (`protocol.rs:219-229`) | ~ (needs collision resistance) | V |
| Application feature | general R1CS | GF(2^16) membership chains of 15 cells per member (`protocol.rs:99-104, 351-359`) | ∅ in theorem | V |

### 2.2 Transcript and rounds (SPEC §6; E00 D4, D14)

Rust phases in order (all verified from `protocol.rs:446-562` and `653-737`): root (commit) → `t, mu` → `z` → `eta` → `c_r` →
`lambda` → `sc0` ×3 with `g0` after each → `root1` → `q0` indices → opened rows (`open0`) → `zeta` → `sc1` ×4 with `g1` →
`v2` → `q1` indices.

| SPEC v3 round | SPEC string / challenge | Rust counterpart | Match |
|---|---|---|---|
| 1 | `W1` / `tau` | commit root / `t, mu` (product-batching coins) | ≠ |
| 2 .. l+2 | `mu~`, masked cubic sumcheck / `epsilon`, `alpha_j` | none (F11) | ∅ |
| l+3 | `W2` (aux oracle) / `lambda` | no `W2`; `z` messages / `eta` | ≠ |
| l+4 | `(T,U)` / `eta` | `c_r` / `lambda` (the mask claim goes **before** its challenge; in SPEC the aggregate mask claim `mu'` goes after all folds and before `gamma`) | ≠ |
| fold `(s,j)` | masked `(c0,c2)` / `theta` | unmasked `(c0,c2)` / `g0`, `g1` (7 folds: 3 + 4) | ~ (same message shape and fold convention, different polynomial) |
| switch `s < S-1` | `O_{s+1}` / `(Q_s, zeta_s)` simultaneously | `root1` / `q0`, then rows opened, then `zeta` derived from a transcript that **includes the opened rows** | ~ (ideal IOP merges these because openings are oracle reads, E00 D14; FS ordering differs, see D27) |
| blinders | `G_a ‖ G2 ‖ mu'` / `gamma` | none (F11) | ∅ |
| terminal | `u_a ‖ u2` / `(Q_{S-1}, S2)` | `v2` in clear (650 cells) / `q1` | ≠ |

Round count: SPEC v3.2 `l + 5 + Σμ_s + S` (§6, §12.2; this equals v2's count; Lean-checked in scratch per SPEC section 0; profile values 31 / 40 / 49 at `N = 2^16 / 2^20 / 2^24`). Rust: **13 FS challenge phases = 12 ideal-IOP
rounds** (E00 D14; `q0` and `zeta` merge). The two numbers do not correspond by any formula; Rust has no `l`.

### 2.3 Masks, pads, layout and invariants (SPEC 3.3 LAY-DP, 5, 5.INV, 9; E00 D5, D6; rewritten for v3.2)

| Aspect | SPEC v3.2 `B^sm` (T; [PAPER], privacy/soundness [REV-sm]) | `rust/bizook` | Match | Attr. |
|---|---|---|---|---|
| Level-0 mask | **none beside `W1`**; `kappa_0` pads per column | **8 full-length mask columns `r_c`** beside 8 witness columns, one tree (F5, F6) | ≠ (Rust is a full-mask design at level 0 with 16 physical columns for 8 message columns; closest SPEC object is the v2 reference `B^fm`, which still has a front end Rust lacks) | V |
| Mask mechanism | sum-zero degree-2 fold masks, coins in `W2` (SM1-SM3, INV-2); blinded terminal `G_a` of size `N_S` | none inside the folds; privacy of folds comes from `u = r + lambda*W` being uniform (`DESIGN.md:159-167`) | ≠ | V |
| Mask cells in `W2` | `W2` carries `rho1, rho2, pi, sigma` and fold-mask coins `M_0..M_{S-1}` (`2 mu_s` each); `W2` pad-first with `kappa_2` pads (SPEC 3.2, 3.3) | no `W2`, no fold-mask coins; auxiliary cells `(rho_k, pi_k)`, `(rho, sigma)` sit inside the committed witness (`protocol.rs:368-377`) | ∅ / ≠ | V |
| Level-0 layout | **LAY-DP**: body `B_0` (power of two) at `[0,B_0)`, `kappa_0` pads at the aligned high block `[B_0, B_0+kappa_0)`, carried overflow `C_0` after; affine domain `beta_{d_0}+span` | witness columns `W[c*L0..(c+1)*L0)` then `P0` pads at `L0..L0+P0`, with `L0` a **multiple of 256, not a power of two**, then nothing; points `2^64 XOR i` (an affine coset with a high offset bit) (`protocol.rs:106-113, 349-395`; `code.rs:13-19`) | ~ (structurally close: high pads on an affine domain, body first; **not** the same instance: `B_0` not a power of two, no carried region, pad count `P0 <= 256` forces `L0` alignment) | V |
| Pad count rule | `kappa_s = t_s` (A-query), monotone fixed point | `P0 = t(L0+256, D0) + 8` (`protocol.rs:109`); `+8` slack serves leaf min-entropy (`DESIGN.md:178-181`) | ~ | V |
| Levels `s >= 1` pads | **aligned high pads at every level** (A-query `t_s <= kappa_s`, PAD(s)) | **none** at level 1 (`protocol.rs:506-516`); the 125 opened level-1 rows reveal columns of `fold(u)` | ≠ (level-1 privacy in Rust rests on `u` being uniform, which holds only because of the full-length mask) | V |
| Reshape between levels | **exact body reshape** `m_{s+1} B_{s+1} = B_s`; pad images and carried cells go to a dense carried region `C_{s+1}` (SPEC 2.1, 3.3) | **flat reshape** of the whole folded vector (message, pad images, zero fill) into 16 chunks of `L1 = ceil(m0/16)` (`protocol.rs:114, 506-512`); `L0 + P0 = 10,390` is not divisible by a power of two | ≠ (SPEC 12.4/19.4 identify the flat layout with the "DESIGN default" that fails FC-7; see D15, D31) | V |
| Kernel on pads | zero on every fresh pad (INV-4) | zero on level-0 pads (`protocol.rs:276-283`); level-1 has no pads | = at level 0 | V |
| Pad-query bound | `t_s <= kappa_s`, queries with replacement counted (INV-6) | `t0 <= P0` (`tests.rs:179`); indices independent, repeats allowed (`protocol.rs:524-526`) | = | V |
| Domain premise for pad lemma (INV-7) | every level code on `beta_{d_s} + span(beta_{<d_s})`, `d_s <= e-1`, **and O1 normalizers nonzero** | `x_i = 2^64 XOR i`, `i < 2^d`, `d <= 26 <= 127`: a coset whose offset bit 64 lies outside the span of the low bits (`code.rs:13-19`); the normalizers `W_j(beta_j)` are computed and inverted at first use with an `expect` that panics if zero (`code.rs:29-46`); `DESIGN.md:171-174` and a rank test (`code.rs:336-375`) cover level 0 at the full-size shape | ~ (shape matches INV-7; O1 is a **runtime check for `j < 26`**, not the theorem's hypothesis stated for all `j <= d_s`; the rank test is for one shape) | V |
| Randomness | uniform finite coins (SPEC 6) | OS seed + SHA-256 counter DRBG (F16) | ≠ (computational assumption) | V |
| ZK claim | joint HVZK, block PRIV, **[REV-sm] ACCEPT** per SPEC 9; exact laws SM4/SM5/SM9/SM10 [COMP] only | sketch for honest-verifier, ROM (`DESIGN.md:155-185`) | n/a | V (sketch); T from SPEC |

**SPEC 5.INV invariants against the Rust crate** (every one is a frozen part of the construction):

| INV | Statement (SPEC 5.INV) | Rust | Attr. |
|---|---|---|---|
| INV-1 Z-sigma2 | initial `sigma2` zero on fold-mask cells and `p2` | no `W2`, no `sigma2` | V (absent) |
| INV-2 mask shape | `s_1 = m_1(Y^2+Y)`, `s_j = m_{j,1}Y + m_{j,2}Y^2`; `mu_s = 0` stage has no mask | folds are plain; no mask polynomial | V (absent) |
| INV-3 ordering | `W2` before every fold challenge; `O_{s+1}` before `(Q_s, zeta_s)`; `G_a, G2, mu'` before `gamma`; `u_a, u2` before queries | `root1` is absorbed before `q0` indices (`protocol.rs:516-524`); `v2` is absorbed before `q1` indices (`555-558`); the blinder items have no counterpart; `zeta` follows the opened rows (D27) | V (partial) |
| INV-4 PAD-K | radius with the **padded** `K_s`; kernel zero on fresh pads | the rate used for `t0` and for `D0` is `m0 / D0` with `m0 = L0 + P0` (pads included) (`protocol.rs:108-109, 113, 128`); kernel zero on pads (`277-283`) | V |
| INV-5 LAST-1 | last stage binds all column bits | 4 stage-1 rounds fold 16 columns to a single vector `v2` (`protocol.rs:544-554`) | V |
| INV-6 with replacement | `Q_s`, `S2` with replacement | yes (above) | V |
| INV-7 affine offset | affine domain at every level; O1 | row above | V (shape) / U (as proved hypothesis) |

### 2.4 Codes and parameters (SPEC 2, 3, 13; E00 D7, D8, D9, D18, D21)

| Aspect | SPEC v3.2 (T) | `rust/bizook` | Match | Attr. |
|---|---|---|---|---|
| Field | `F` char 2, `|F|=2^e`; GF(2^128) instance via the corollary | GF(2^128), `x^128+x^7+x^2+x+1`, LE bytes (F3) | ~ (isomorphism or reference vectors) | V |
| Code | RS on affine domain `beta_d + span(beta_0..beta_{d-1})`, novel basis, `1 <= d <= e-1`, `K <= n` | `x_i = 2^64 XOR i`, `beta_j = x^j`, `d <= 26` (F4, F13) | ~ (a specific `beta`) | V |
| Interleaving | `m_s = 16` at every level (Q4), `mu_s = 4` | tree 0: 8 message + 8 mask columns, **3** fold bits; tree 1: 16 columns, **4** fold bits | ≠ | V |
| Rates | rate `<= 1/4` **including pads**, `n_s = 2^ceil(log2 4K_s)` | level 0: `m0/D0 = 10390/65536 = 0.1585` (pads included, `D0` sized from the maximal pad); level 1: `650/8192 = 0.0793` (`D1` sized for rate `<= 1/8`) | = at level 0 (<= 1/4 incl. pads); level 1 is stricter than Q4 (`4*650 -> 4096`, Rust uses 8192) | V (arithmetic) |
| Radius | relUDR, `delta_s = floor((n_s-K_s)/2)/n_s` with padded `K_s` (INV-4) | boundary `(1-rho)/2` in prose; code uses `(1+rate)/2` per query (`protocol.rs:42-46`) | ~ | V |
| Query rule | `t_s` from budget `Sum kappa <= 2^-100`, `lambda_q >= 101`, ArkLib route U; `kappa_s = t_s` | `t = ceil(SEC/-log2((1+rho)/2)) + 1` via `f64`, SEC = 110 per round (F12) | ≠ convention (D9, D10, BD-5) | V |
| Sampling | with replacement (INV-6) | with replacement; low bits of a hash (`protocol.rs:188-191`) | = | V |
| Size bounds | `Adm` plus admissible `N <= 2^24` under both MCA ledgers; beyond 2^24 `kappa > B` at the last level (SPEC 2.2, 19.2) | `n <= 2^24`, `P0 <= 256`, `d0 <= 26`; `BZ3_SEC` changes the layout (F13, F19) | ~ (same numeric cap 2^24 by coincidence of different reasons) | V |
| Extractor decoder | `UniqueRSDecode`, FAIL branch, `deg < K0`, common agreement; `wpart` selects bodies then overflow (LAY-DP) (SPEC 7.3) | none in the crate | ∅ | V |

### 2.5 Recursion schedule and terminal (SPEC 2.2 Q4, 6, 7, 12, 13; E00 D11, D12, D13, D15)

| Aspect | SPEC v3.2 (T) | `rust/bizook` | Match |
|---|---|---|---|
| Stages | `S` grows with `N`; stop at first `K_s <= 512`; **profile `S = 2 / 3 / 4`** at `N = 2^16 / 2^20 / 2^24` ([COMP]); `mu_s = 4` at every stage | fixed `S = 2` (stage 0: 3 folds; stage 1: 4 folds) | ≠ |
| Terminal | blinded `u_a` of `N_S = 401 / 403 / 405` (body 256 + pads + carried) plus `u2` of `K2 = 151 / 175 / 168`; `N_S <= 512` under reading (A); reading (C) `u_a+u2` fails 512 (SPEC 13.1); **Q4 terminal accounting is pending the user** | clear `v2`, **650 cells** at the credential size, unblinded (F10, F11). 650 > 512 under SPEC reading (A) (all terminal cells); reading (B) (body only) cannot be applied because Rust's `v2` has no body/pad/carried split. | ≠ |
| Fold convention | top bit first; `c1 = run + c2`; `v_lo + theta(v_lo+v_hi)` (SPEC 5) | identical, unmasked (F7) | = |
| Code-switch batching | independent `zeta`, factored kernel (SPEC 12.4) | independent `zeta_q`; kernel by `accumulate_points` (F9) | ~ |
| Verifier kernel | dense part + one scalar per earlier query point on the body; exact reshape; `V_pf` independent of `N` up to `S`; reviewer count about 167K / 244K / 320K mults at `2^16 / 2^20 / 2^24` ([COMP]) | dense `8*m0` kernel (`protocol.rs:277-283, 665, 707`), `accumulate_points` per stage; Rust is the "flat dense" shape that SPEC 12.4 says fails FC-7. E00's 272,719-mult figure for `accumulate_points` is by E00's reading; **not re-counted here (U)** | ≠ |
| Reads | `Q <= 3l + 3 + 2 Sum mu + Sum m_s t_s + 1 + N_S + K2 + t_{S-1} + 2 t2`; profile **5,171 / 7,230 / 9,325** (SPEC 0, 13.1) | 4,940 cells at one shape, `= (19+1+6+8) + L1 + 16(t0+t1)` (F18) | different formulas and conventions; no comparison |

### 2.5.1 Cost cross-check by formula (no numbers imported)
SPEC 12.2's formula counts `3l+3+...` front-end cells and `G_a`/`G2` terms Rust lacks, so no equality is claimed. The
only correct comparison is a derived formula for Rust's own reads, recorded for B02 to compare once the adapted
implementation or an agreed instance exists. The SPEC v3.2 profile numbers (5,171 / 7,230 / 9,325 reads; 561,152 /
8,949,760 / 143,167,488 oracle cells; rounds 31 / 40 / 49) are [COMP] exact rationals over an unproved ledger and are
**not** compared with any Rust number.

### 2.6 Compiled layer (SPEC 0 "Not claimed", 17; E00 D16; BD-2, BD-3)

| Aspect | SPEC v3.2 (T) | `rust/bizook` | Match | Attr. |
|---|---|---|---|---|
| Object | ideal IOP; compilation (Merkle/FS/QROM, leaf hiding) is a separate obligation | row-leaf SHA-256 Merkle, cap level 7, unsalted leaves, SHA-256 FS chain (F14, F15) | ∅ in theorem | V |
| **Leaf hiding at every oracle (SPEC 17, SMR-C9)** | every leaf of **every** oracle (`W1`, `W2`, every `O_s`, `G_a`, `G2`) must be a hiding (salted) commitment: with `kappa_s = t_s` the read rows exhaust pad entropy, so an unsalted sibling hash allows a dictionary test of the witness; cost one salt per opened leaf, `Sum_s t_s + t_{S-1} + 2 t2` (about 0.6k at 2^20) | **unsalted** leaves in both trees (`merkle.rs:5-6, 22-23`, F14). Rust compensates at tree 0 only by `P0 - t0 >= 8` spare pad coefficients per witness column (`DESIGN.md:178-181`) and states a min-entropy argument without proof. **Tree 1 has no pads at all** (D6) and its leaves are unsalted rows of `fold(u)`; the argument is that `u` is uniform. | ≠ (SPEC requirement not met; see D30) | V |
| Compiled-size formula | formula from IOP counts, check vs `proof_len` (BD-3) | `4 + 16*(explicit cells) + Sum t_i(16 w_i + 32(d_i - 7)) + 32*(roots + 128 cap nodes per tree)` reproduces 151,876 (F18, re-derived); `Layout::proof_len` at `protocol.rs:141-159`. Salts would add to the formula for an adapted implementation. | formula for the **Rust shape**; no `B^sm` instance exists | V |
| FS reduction | separate layer | state absorbs version, SEC, `n`, layout numbers, triples, members, root, `SHA256(form)`, target, context (`protocol.rs:202-231`) | ∅ | V |
| Security target | `Sum kappa <= 2^-lambda` (budget; profile `Sum kappa` 2^-100.538 / 2^-100.563 / 2^-100.947 at factor 1) | 110 bits **per round** (plain sum `2^-108.98` by DESIGN's own accounting) | ≠ (BD-5) | V (statement in `DESIGN.md:236-239`); 2^-108.98 is the author's figure, not re-derived |

### 2.7 Algorithms (extractor and simulator; FC-9, FC-10)
Rust implements the honest prover and verifier only. There is no extractor, no simulator and no decoder in the crate
(F11; `lib.rs` exports `commit, verify, security_bits, Layout, Triple`). The SPEC's `E_B` (§7.3) and `S^sm` (§7.4) have
no Rust counterpart, so there is nothing to map; knowledge soundness is explicitly "outside this accounting"
(`DESIGN.md:242-247`, E00 D24).

---

## 3. Delta list (starts from E00 §8, D1-D24, numbers preserved; new rows D25+)

**Rules for this table.**
- Numbering is E00's. The `G-` ids of SPEC v2 §17 are not repeated. Rows D25 onward are new (D25-D29 from v0.1, D30-D31 from v0.2).
- **Owner** names a role/task, not a person: **Coord** = B00/B02 coordinator/implementation reviewer; **Spec** = G03
  spec owner; **B01** = paper complexity owner; **V04** = profile/parameter owner; **H04** = GF128 specialization;
  **Impl** = whoever changes `rust/bizook` (not assigned here; implementation work needs an explicit assignee and a
  user decision).
- **Resolution** is one of: **A** adapt the implementation (record the change, re-measure); **W** withhold the matching
  number or claim; **P** prove/argue otherwise (a correspondence argument or a reference-vector check); **N** no
  action beyond recording. A row may list several; the first is the preferred route, the others are fallbacks.
- **Status** is "open" for every row (B00 resolves nothing; B02 closes). the second column marks rows whose content changed between E00
  (written for the v2 full mask) and SPEC v3.2 (small masks, LAY-DP).
- **Attr.** distinguishes verified claims from unverified ones, as the task requires.

| # | Area | Change vs E00 / v3.2 | Theorem side (SPEC v3) | Rust as implemented, with citation | Attr. | Consequence | Owner | Resolution | Status |
|---|---|---|---|---|---|---|---|---|---|
| D1 | relation | no | square R1CS `cs.Sat x w` (§2.3) | vector-opening relation over an extended witness (F1; `protocol.rs:73-133, 236-272`). **How R1CS is produced from a frontend and whether the form can be chosen after the commit root: U** (`rust/README.md:70-77` names the zkgolf frontend only). **UNVERIFIED ATTRIBUTION** carried from E00. | V for the Rust statement; **U** for R1CS reduction | no R1CS claim from Rust numbers | Coord (B02), Spec (decide whether a vector-opening adapter relation becomes a stated corollary) | **W** the R1CS reading of any Rust figure; **A**/P if an adapter reduction is specified and checked | open |
| D2 | statement and commit order | no | `Pi_1` after `x`; `cs` a model parameter | `commit(w)` before `(form,target)` (F2; `protocol.rs:328-337, 410-442`) | V | committed-witness relation vs adaptive statement; argument or adaptation needed | Spec, Coord | **P** (argue the committed-witness variant is covered) else **A** | open |
| D3 | front-end reduction | no | `tau`, suffix-masked cubic zero-check, gadget in `W2`, batch `(1,eta,eta^2)` | per-triple `z_k = rho_k + t·W[left]` (`protocol.rs:461-462`), batched squarings with `mu_j` (`454-456`), independent `eta_i` (`469`, count `273-275`) | V | different reduction, different errors | Spec, Impl | **A** (implement the SPEC front end) or **W** | open |
| D4 | challenges and sampling | no | `tau, epsilon, alpha, lambda, eta, gamma, theta, zeta` in `F`, indices with replacement | full-field SHA-256-derived challenges, 16 bytes; indices masked 8 bytes (F15; `protocol.rs:182-191`) | V | ledger shapes differ; FS/ROM is a separate layer | Spec, V04 | **P** (ledger rows per challenge) | open |
| D5 | **masks (rewritten for v3.2)** | **YES** | **small masks**: no level-0 mask column; per-level pads `kappa_s = t_s`; degree-2 sum-zero fold masks with coins in `W2` (SM1-SM3, INV-1, INV-2); blinded terminal `G_a` of size `N_S`; `gamma` round last; INV-3 ordering (SPEC 5, 5.INV, 6, 17) | **full-length** 8 mask columns in the first tree (`protocol.rs:376-377, 395, 471-491`); folds unmasked (`496-505, 544-552`); no terminal blinder (F11); no INV-1/INV-2 objects (section 2.3) | V | Rust is a full-mask construction (the v2 `B^fm` reference shape, minus its front end); SPEC 17: "larger delta". ZK argument in `DESIGN.md:155-185` is per-design, not per-SPEC. | Spec, Impl | **A** (remove `r`, LAY-DP pads, sum-zero fold masks in `W2`, blinded terminal) or **W** all ZK-overhead and size numbers; **P** only for an argument that Rust's masking is an admissible alternative (not planned) | open |
| D6 | **pads and layout (rewritten for v3.2)** | **YES** | **LAY-DP at every level including level 0**: body `B_s` a power of two, `kappa_s` pads at the aligned high block, carried region `C_s`; affine domain at every level; `W2` pad-first (SPEC 3.3, 17) | high pads at `L0 + j` (`L0` a multiple of 256, not a power of two; no carried region) at level 0 **only**; `P0 = t(L0+256, D0) + 8` (`protocol.rs:106-113`); **no pads at level 1** (`506-516`) | V | closer than to v3 (high pads at level 0, affine offset) but still a different instance: alignment, carried region, per-level pads and the exact-reshape rule are absent; level-1 rows are opened with no pad cover | Spec, Impl | **A** | open |
| D7 | domain and basis | no | `beta_d + span(beta_0..beta_{d-1})`, any `F_2`-basis `beta` | `x_i = 2^64 XOR i`, `beta_j = x^j`, `MAX_LOG = 26` (`code.rs:13-19`) | V | instantiate `beta`; isomorphism | H04, Spec | **P** (instantiate; isomorphism D18) | open |
| D8 | rates and lengths | **YES** (rule now LAY-DP/Q4) | Q4 rule: `n_s = 2^ceil(log2 4K_s)`, 16 columns, `B_0 =` largest power of two `<= ceil(N1/16)`, `K_s = B_s + kappa_s + C_s` (SPEC 2.2); FC-7 met by LAY-DP (SPEC 12.4) | `D0 = 2^ceil(log2 4(L0+256))`, `D1 = 2^ceil(log2 8 L1)`; `m0 = 10390`, `L1 = 650`, neither a power of two; flat reshape (F12, F18; `protocol.rs:106-115, 506-512`) | V | no body/carried split, so the factored kernel of SPEC 12.4 is unavailable; level-1 domain larger than Q4 requires | Spec, Impl | **A** or **W** | open |
| D9 | query rule and radius | no | relUDR, `delta_s` rational per code (Q2) | `t = ceil(SEC/-log2((1+rate)/2)) + 1` via `f64` (`protocol.rs:42-46`) | V | radius matches the relUDR boundary; `f64` is an implementation artifact (platform rounding could change a layout, `DESIGN.md:245-247`) | V04, Impl | **P** + **A** (replace with exact integer arithmetic) | open |
| D10 | security convention and bound source | no | `Σ kappa <= 2^-lambda`; audited MCA bounds with interleaving factor 1 (bridges O2 open) | per-round 110-bit target; BCIKS20 `n/q` "quoted from memory" and a row-wise interleaving argument without a column factor (`DESIGN.md:204-221`) | V (the text is there); the bound itself U | re-derive; a fallback column factor is shown in DESIGN (`DESIGN.md:226-234`) | V04, Spec | **P** (re-derive, BD-5) else **W** | open |
| D11 | **schedule (rewritten for v3.2)** | **YES** | `S` grows with `N`, stop at `K_s <= 512`, blinded terminal `N_S = 401 / 403 / 405`, `S = 2 / 3 / 4` at `2^16 / 2^20 / 2^24`, rounds 31 / 40 / 49 ([COMP], SPEC 13.1); Q4 terminal accounting pending the user | fixed `S = 2`; clear `v2` of 650 cells (`protocol.rs:15-17, 506-562`; F18) | V | non-succinct instance; 650 > 512; note the **profile `S` values changed from v3 (3 / 4 / 5)**: one fewer level | Spec, Impl, V04 | **A** (generalize schedule) or label as a *separate construction* (W) | open |
| D12 | code-switch consistency | no (reshape now exact, LAY-DP) | `zeta`-batched; factored kernel with exact body reshape and dense carried part (SPEC 12.4) | `zeta`-batched; kernel via `accumulate_points` (F9) | V | same idea; different verifier cost class (D15) | B01 | **P** (cost derivation) | open |
| D13 | fold convention | **YES** (masked folds; exact reshape) | top-bit first, `c1 = run + c2`, `v_lo + theta(v_lo+v_hi)`; **masked** degree-2 rounds with hidden constant `c_s X_1...X_mu` (SPEC 5); exact body reshape | same convention, unmasked (F7; `protocol.rs:293-300`); flat reshape | V | convention equal; message polynomial differs (no `M_s`, no hidden constant, no INV-2 shape) | Spec | **A** with D5 | open |
| D14 | rounds | no (formula unchanged; profile values updated) | `l + 5 + Sum mu_s + S`; 31 / 40 / 49 at the profile sizes | **13 FS phases = 12 ideal-IOP rounds** (section 2.2; E00 D14) | V | round map for B00; Rust has no `l` | Coord | **N** (record) | open |
| D15 | verifier work | no (statement refined) | `V_in + V_pf`; LAY-DP factored kernel; `V_pf` independent of `N` up to `S`; reviewer count about 167K / 244K / 320K mults ([COMP]) (SPEC 12.4) | dense `8*m0` kernel (`protocol.rs:277-283`), `accumulate_points` per stage (`537, 700`); E00 counts about 272,719 mults at the credential size | V for the structure; **U** for the count (not re-counted) | proof-dependent verifier work is not sublinear as implemented; Rust is the flat layout SPEC 12.4 says fails FC-7 | B01, Impl | **W** (any sublinear-verifier claim) or **A** | open |
| D16 | compiled layer (extended by SPEC 17, SMR-C9) | **YES** (leaf hiding at every oracle) | ideal IOP; **every oracle leaf must be salted/hiding** (SPEC 17) | unsalted row-leaf SHA-256, cap level 7, FS chain (F14, F15); informal min-entropy argument at tree 0 only (`DESIGN.md:178-181`) | V | separate compiler obligation; the SPEC requirement is not met by Rust (see D30) | Coord, V04 | **P** (state the compiler's hypotheses and loss, including hiding) | open |
| D17 | statement binding | no | explicit `x` | form absorbed as `SHA256(form)` (`protocol.rs:228`) | V | collision resistance | Spec | **P** | open |
| D18 | field representation | no | `GaloisField 2 128` abstract | polynomial basis, constant `0x87`, LE bytes (`field.rs:60`) | V | isomorphism or reference vectors | H04, Coord | **P** (reference vectors, BD-4; no machine-code claim) | open |
| D19 | randomness and API | no (v3 coins are uniform; DRBG not modeled) | uniform finite coins; single session | 32 B from `/dev/urandom` + SHA-256 counter DRBG; one-opening flag consumed before checks (`sha.rs:133-177`; `protocol.rs:422-425`) | V | implementation assumption; no erasure | Coord | **N** (record as external assumption) | open |
| D20 | extended-witness features | no | general R1CS | GF(2^16) membership chains (`protocol.rs:99-104`) | V | application concern | Coord | **N** | open |
| D21 | parameter bounds | no | `Adm` + admissible `N <= 2^24` (SPEC 2.2, 19.2) | `n <= 2^24`, triples/members `<= 2^20`, `P0 <= 256`, `d <= 26`; `BZ3_SEC` in 1..200 changes the layout (F13, F19) | V | pin SEC; the 173,364 B bench row is `SEC=128`, not a second 110-bit sample | Coord | **P** (pin SEC in every table) | open |
| D22 | measurements | no | none exist for `B^sm`, `B^fm` or B0 | **bizook3 standalone** (verified, F20): commit 20.3-20.9 ms, prove 4.1-4.2 ms, verify 1.84-1.85 ms, 151,876 B at `n = 80,724`, SEC 110/round, M1 Pro, one thread. DESIGN.md quotes ranges 20.3-21.6 / 4.1-4.3 / 1.8-1.9 ms including earlier runs (`DESIGN.md:255-260`). **Complete-credential 472 ms / 178 ms / 315 KB** (`rust/README.md:74-77`): the README says "these backends" (Zook and Bizook) without naming which backend or whether the figure is bizook3; `RESULTS.md` of the zkgolf integration was **not read**. **UNVERIFIED ATTRIBUTION** carried from E00. | V for the standalone bizook3 row; **U** for the 472/178/315 row | see section 5 | Coord, B01 | **W** (see section 5); **P** only for a stated instance after a correspondence argument | open |
| D23 | older kernel | no | none | `Bizook/PROTOCOL_AUDIT.txt` / `Schedule.lean` describe the pre-optimization ZK01/ZK02 with the linear ZJ01 terminal; experimental Keccak 26,824 B at `q = 4` (E00) | U (not re-read) | its numbers do not certify B0 | Coord | **W** | open |
| D24 | knowledge soundness | extractor `wpart` adapted (SPEC 7.3) | RBR KS with named `E_B` decoding `W1` only; `wpart` selects bodies then overflow (LAY-DP); explicit FAIL branch (SPEC 7.3, 8) | not proved; no extractor in the crate (F11; `DESIGN.md:242-247`) | V | none for the theorem; the Rust protocol has no knowledge-soundness proof | Spec, B01 (extractor cost) | **N** | open |
| **D25** | **terminal blinding (new)** | **YES** | `G_a`, `G2`, `mu'`, `gamma`; `u_a`, `u2`; INV-3 order (SPEC 6, 7.1) | none; `v2` sent in clear because `u` is already uniformly masked (`protocol.rs:543-562`) | V | follows from D5; separate row so the terminal count (`N_S`, reading (A)/(B)/(C)) and read formula get their own fix | Spec, Impl | **A** with D5 | open |
| **D26** | **aux oracle `W2` and fold-mask cells (new)** | **YES** | `W2` pad-first, carries `rho1, rho2, pi, sigma` and `M_0..M_{S-1}` (`K2 = kappa_2 + 4 + 2 Sum mu_s`); INV-1; queries `t2`; leaf hiding at `W2` (SPEC 3.2, 6, 17) | no `W2`; the product-gadget cells live in the extended witness inside tree 0 (`protocol.rs:368-377`) | V | different oracle structure and different queries (`t2`, `K2`) | Spec, Impl | **A** with D3, D5 | open |
| **D27** | **query/`zeta` ordering (new, refinement of D14)** | no | `(Q_s, zeta_s)` sampled together after `O_{s+1}` (§6) | indices `q0` derived after `root1`; `zeta` derived **after** the opened rows are absorbed (`protocol.rs:518-535`; verifier `685-698`) | V | harmless in the ideal IOP (E00 D14) but the compiled transcript has a different dependency graph than the ideal IOP; I make no claim that the FS reduction transfers | V04, Coord | **P** (state in the compiler layer) | open |
| **D28** | **interleaving and column structure (new)** | **YES** | `m_s = 16` message columns at every level, all carrying message cells, `mu_s = 4`; INV-5 (SPEC 2.2) | tree 0: 8 message + 8 mask columns, 3 fold bits; tree 1: 16 columns, 4 fold bits (`protocol.rs:13-17`) | V | MCA/proximity input for the interleaved word differs (two column kinds; width-1 GAMMA at the end is met, INV-5) | Spec, V04 | **A** with D5, or **P** (separate accounting) | open |
| **D29** | **explicit counting rules for reads (new)** | no | `Q` counts **distinct** cells (SPEC 7.2, 12.2); Merkle path/cap nodes are compiled layer | Rust reads 4,940 field cells at one shape, repeated indices not removed (F18, my count) | V | the D-3 read thresholds and the BD-3 byte formula need one convention | B01, V04 | **P** (state convention) | open |
| **D30** | **per-oracle leaf hiding (new; SPEC 17, SMR-C9)** | **YES** | every leaf of `W1`, `W2`, every `O_s`, `G_a`, `G2` is a salted/hiding commitment; one salt per opened leaf, `Sum_s t_s + t_{S-1} + 2 t2` salts (about 0.6k at 2^20, SPEC 17) | unsalted in both trees (`merkle.rs:5-6, 22-23`); tree 1 has neither pads nor salt (`protocol.rs:506-516`, `merkle.rs:22`) | V | dictionary-test risk if a Rust-like unsalted tree were used with `kappa_s = t_s`; for tree 1 Rust relies on `u` being uniform | Coord, V04, Impl | **A** (add salts; recompute `proof_len`) or **W** compiled-size claims; **P** (hiding of the actual commitment, BD-2) | open |
| **D31** | **exact body reshape and carried region (new)** | **YES** | `m_{s+1} B_{s+1} = B_s`; carried `C_s = ceil((K_{s-1} - B_{s-1})/m_s)`; kernel = body image + dense carried part (SPEC 2.1, 3.3, 12.4) | flat reshape of the whole folded vector into 16 chunks of `L1 = ceil(m0/16)` (`protocol.rs:114, 506-512`), pads interleaved into the chunks | V | this is exactly the layout SPEC 12.4/19.4 call the FC-7-failing default; verifier work in Rust grows with `N` (D15) | Spec, Impl, B01 | **A** with D6, D8 | open |

Counts: 31 rows (24 inherited, 7 new: D25-D31). Rows whose content changed between v0.1 (SPEC v3) and v0.2 (SPEC v3.2):
D5, D6, D8, D11, D12, D13, D14 (numbers only), D15 (statement), D16, D24, D25, D26, D28, plus new D30, D31. Rows SPEC v3.2
section 17 itself flags: D5, D6, D11, D12/D13, D16 (extended). The column heading "v3 change" below now reads
"change vs E00 / v3.2".

---

## 4. Unresolved differences recorded (B00 `accept`)

1. **The relation gap (D1, D2, D3)** is the largest and is not resolved by any Rust change inside the crate. R1CS is a
   frontend responsibility the crate does not contain, and I did not inspect that frontend.
2. **The mask and layout gap (D5, D6, D8, D25, D26, D28, D31).** Under SPEC v3.2 the Rust design is a different (full-mask,
   flat-reshape) protocol, not a parameter instance. Moving Rust to `B^sm` means rewriting commit (LAY-DP, pads at every
   level, `W2`), the sumcheck messages (masked folds), the switch (exact reshape), the terminal (blinder) and the verifier
   kernel (factored). Whether to do that is a user-level decision (adapt vs withhold), not recorded here.
3. **The schedule gap (D11).** Rust is not a member of the SPEC's recursive family; its terminal is 650 cells.
4. **Security accounting (D9, D10).** The per-round 110-bit convention, `f64` query counts and "quoted from memory"
   BCIKS20 are not the theorem's `Σ kappa` budget with ArkLib bridges.
5. **Compiled claims (D16, D27, D30).** Not covered by any theorem. SPEC v3.2 section 17 requires hiding (salted) leaves at
   every oracle; Rust has unsalted leaves and an informal min-entropy argument at tree 0 only.
6. **Open G03 items inherited (SPEC §19.1-§19.2, §19.5):** O1 (normalizers, privacy-load-bearing at every level, INV-7),
   O2 (HYP-CA bridges), O3 (FOLD/SWITCH/GAMMA/TERM lemmas), O7, O8 (LAY-DP kernel proof), O12, O14 (this task); D-4 adapter,
   G-4 fallback margin (0.176 bits at 2^24), **Q4 terminal accounting (pending the user)**, sum-zero vs per-stage
   `mu~ + epsilon`, whether the last stage folds, full-mask status, admissible `N <= 2^24`; and that v3.2's own text, SM8-SM11
   and the LAY-DP kernel statement are not independently reviewed. Every `B^sm` figure is conditional on them.
7. **Unverified attributions:** D1 (front end), D22 (credential numbers), D15 (the 272,719 count), D23 (older kernel).

---

## 5. Rule: no existing benchmark number is attached to B0 or the new construction

This is the operative rule for B00/B02 and BD-6, restated for SPEC v3.2:

> **No existing timing, byte count or read count is attached to B0, to `B^fm[Σ]`, to `B^sm[Σ]`, to the R1CS front end, or
> to any Profile-SM/E′ instance, unless a correspondence argument for that exact instance is written, checked and
> pinned (B02).** Absent such an argument the number is withheld.

**Practical form.**
1. **The only permitted use** of the existing logs is as a labeled description of the Rust crate:
   "`bizook3` standalone, linear-opening/product/membership statement at `n = 80,724`, 138 triples, 64 members, SEC=110 per
   round, M1 Pro, single thread, commit ≈ 20.3-20.9 ms, prove ≈ 4.1-4.2 ms, verify ≈ 1.84-1.85 ms, proof 151,876 B
   (pinned sha256 of the log above)." It must appear in a table column separate from ideal-IOP error, compiled claims and
   field-cell costs (BD-2).
2. **Withheld numbers (B00 stance):**
   - 20.3-20.9 / 4.1-4.2 / 1.84-1.85 ms and 151,876 B, as properties of B0 or `B^sm`.
   - 4,940 cells, 12 rounds, `t0 = 141`, `t1 = 125` as costs of B0 or `B^sm`.
   - 472 ms / 178 ms / 315 KB complete credential (unverified attribution; also a different relation).
   - 173,364 B (`SEC=128`), and any parallel (6-worker) timing from `results/parallel-20261118.txt`: scheduling variants
     of the same Rust shape.
   - "ZK overhead 1+o(1)", "S = 2 recursion" and "reads ≥ 32× below B0" as properties of Rust.
3. **No cross-comparison** of the SPEC v3.2 §0 headline table (reads 5,171 / 7,230 / 9,325 at `2^16 / 2^20 / 2^24`, oracle cells
   561,152 / 8,949,760 / 143,167,488, the "x12.8 / x145.1 / x1799.3 fewer reads than B0" ratios, verifier work 167K / 244K / 320K
   mults) with Rust's 4,940 cells or 151,876 B. The SPEC's own v3 numbers (5,638 / 8,112 / 11,340) are also not to be quoted
   as current. Different relation, different security convention (Σκ ≤ 2^-100 vs 110 per round), different masks,
   different schedule, different layout. SPEC numbers stay [COMP] exact rationals over an unproved ledger.
4. **Not a Rust-verification claim.** A reference-vector match (future) shows agreement on samples, not that the compiled
   machine code implements the Lean or paper algorithm (BD-4). Timings are empirical numbers of the **Rust crate**, never
   conclusions of the theorem.
5. **Release gate:** a number leaves "withheld" only when (a) B02 lists its row as resolved with option **A** and the
   changed implementation has been re-measured at pinned revisions, or (b) option **P** with an agreed correspondence
   argument. The checker for BD-1..BD-6 is section 7.

---

## 6. Resolution plan summary (per owner)

| Owner | Rows | Plan | Dependency |
|---|---|---|---|
| Spec (G03 owner) | D1, D2, D3, D5, D6, D7, D8, D11, D13, D17, D24, D25, D26, D28, D31 | Close v3.2 open items (SPEC 19); decide Q4 terminal accounting with the user; state whether a vector-opening adapter relation is part of the construction; keep SM1-SM3/LAY-DP/INV blocks separately replaceable | G03 closure, review of v3.2 text |
| Impl (unassigned) | D3, D5, D6, D8, D9, D11, D13, D15, D25, D26, D28, D30, D31 | Only if the user decides to adapt `rust/bizook`; the delta lists what would change. No change is made or proposed here beyond the list. | user decision (adapter scope), B02 |
| B01 | D12, D15, D24, D29, D31 | Paper complexity for the SPEC algorithms; define the read/cell counting convention; justify the extractor cost | G03 |
| V04 | D4, D9, D10, D16, D27, D28, D29, D30 | Profile table separating ideal-IOP, compiled, cells, measured; fix per-round vs total convention; exact integer `t` | C01/C03 (O2), V03 |
| H04 / Coord | D7, D18, D19, D20, D21, D22, D23, D14 | Reference vectors (field, basis, encoder); pin SEC; carry external assumptions | H04 |
| Coord (B02) | all | Close rows or mark withheld; produce the final report | H04, B01, B00 |

---

## 7. Benchmark-delivery checklist (E00 §5.2 BD-1..BD-6, as of this draft)

| ID | Criterion | State |
|---|---|---|
| BD-1 | every delta has owner and resolution | **done as plan** (section 3); no row resolved |
| BD-2 | four columns kept separate | **not yet applicable**; separation is the form of section 5.1 |
| BD-3 | compiled-size formula vs `proof_len` | formula reproduces 151,876 for the Rust shape (F18); not available for `B^sm` |
| BD-4 | pinned revisions; reference vectors; no machine-code claim | pins in section 0 (content hashes, no git); **no reference vectors exist**; no machine-code claim |
| BD-5 | security conventions matched | **mismatch recorded** (D9, D10) |
| BD-6 | no existing number attached | rule in section 5 |

---

## 8. Open questions for the integrator (not decided here)

1. Is Rust's full-mask statement ever to be presented as a corollary (e.g. the v2 reference `B^fm`), or only as a
   baseline implementation? Mapping to `B^fm` would still lack the Rust front end (D3).
2. Is the vector-opening relation (D1) an accepted interface (committed-witness relation), or must the R1CS front end be
   built before any Rust number is cited?
3. Whether a reference-vector harness (field, basis, encoder, transcript) is in scope for B02 (BD-4).
4. Whether SEC/query-count computation should move to exact integer arithmetic (D9) before any re-measurement.

## 9. Integration checklist (SPEC v3.2 done in v0.2; re-run on any later SPEC revision)

- Done in v0.2: SPEC §17 reconciled (table below); pins updated; D5, D6, D8, D11, D12, D13, D15, D16, D24-D26, D28 revised; D30, D31 added.
- Re-hash `evidence/G03/SPEC.md` and the Rust files; if any hash differs from section 0, rerun section 1.
- If a later review changes SM1-SM3, LAY-DP, INV or TERM, revisit D5, D6, D8, D13, D25, D26, D28, D31 only (the blocks are independent).
- If E00 numbering changes, keep D1-D24 and add the mapping.
- Confirm the status of D1/D22 attribution (inspect `zkgolf_ml_dsa/Application/zook_fast/integration/RESULTS.md`) before
  any credential number is cited.
- B02 final report must restate section 5 and list every number released from withheld, with its correspondence argument.

---

### 9.1 Reconciliation with SPEC v3.2 section 17

| SPEC 17 item | Where handled here |
|---|---|
| E00 D5 (masks): full mask columns vs per-level pads, sum-zero fold masks in `W2`, blinded terminal `N_S` | D5, D25, D26; section 2.3 |
| E00 D6 (pads): bizook3 high pads at `L0` (multiple of 256) on first tree only vs aligned high pads at every level incl. level 0 (at `B_0`, a power of two) on affine domains | D6, D31; section 2.3 (I additionally note Rust's level 0 is structurally close: high pads, affine coset) |
| E00 D11 (schedule): fixed 2 stages, clear terminal `~N/128` vs `S` growing with `N`, blinded terminal `<= 512` | D11; section 2.5 (SPEC 17's "<= 512 cells" is its reading (A); (C) fails, pending the user) |
| E00 D12/D13: fold and `zeta` unchanged; Rust folds unmasked; exact reshape with dense carried region | D12, D13, D31 |
| E00 D16 extended: leaf hiding at every oracle, one salt per opened leaf | D16, D30; section 2.6 |
| "No bizook3 measurement applies to B0, `B^fm` or `B^sm`" | section 5 (unchanged) |

## 10. Provenance of this draft

- Read in full: `Bizook/Scaffold/SCOPE_UPDATE.txt`, the B00, B02 and G03 cards of `Bizook/Scaffold/tasks.json`.
- Read: `evidence/E00/E00.md` sections 5.1, 5.2, 8 and 12 (delta list D1-D24 and BD-1..BD-6); `evidence/G03/SPEC.md`
  v0.1 read v3; v0.2 re-read v3.2 header, §0, §2.1-§2.3, §3.3, §5.INV, §6, §7.2-§7.4, §12, §13.1, §17, §19, §21; not
  read in full: §4, §5 (algebra), §8-§11, §13.2-§13.4, §14-§16, §18, §20. I did not open `evidence/G03_smallmask_review/`;
  review verdicts are quoted from SPEC v3.2.
- Read: `rust/bizook/DESIGN.md` in full; `src/protocol.rs` in full; `src/code.rs` lines 1-30 and 210-270;
  `src/merkle.rs` lines 1-30 and 90-100; `src/sha.rs` lines 130-177; function lists of `field.rs`, `tests.rs`, `ffi.rs`
  (not read in full); `tests.rs` 175-210; `src/work.rs`; both `results/` logs (headers and the sections cited);
  `rust/README.md` lines 1-77.
- Scratch arithmetic (Python) re-derived `t0`, `t1`, 151,876 B, 4,940 cells, and the 111.06/111.23 bit round terms.
  Nothing was built, run or tested in Rust.

---

## 11. Change log

**v0.2 (2026-11-19), against SPEC v3.2 (`425ca711...`).**
- Pins: SPEC v3.2 added; v3 and v3.1 recorded as superseded; Rust, DESIGN.md, E00 hashes re-checked and unchanged.
- Status text rewritten (G03 integrated; v3.2 still PROPOSED per its own header and section 19.5).
- Section 2.3 rewritten for LAY-DP, per-level pads, mask cells in `W2`, and a new table of INV-1..INV-7 against the crate.
  New finding: Rust's level 0 (high pads on an affine coset, kernel zero on pads, rate including pads) is structurally close
  to LAY-DP at level 0, but `L0` is not a power of two, there is no carried region, and level 1 has no pads.
- Sections 2.4-2.6: Q4 rule, profile values (`S = 2/3/4`, `N_S = 401/403/405`, rounds 31/40/49, reads 5,171/7,230/9,325),
  terminal reading (A)/(B)/(C) with Q4 accounting pending the user, flat vs exact reshape, leaf hiding at every oracle.
- Delta rows revised: D5, D6, D8, D11, D12, D13, D14, D15, D16, D21, D24, D25, D26, D28. New: D30 (per-oracle leaf hiding),
  D31 (exact body reshape and carried region). E00 numbering D1-D24 preserved.
- Section 5 (no-benchmark-number rule): unchanged in substance; the list of SPEC numbers not to compare updated to v3.2.
- Sections 4, 6, 7, 9: updated; new section 9.1 reconciles SPEC section 17 item by item.
- Unchanged: verified/unverified attributions (D1, D22 unverified), checklist BD-1..BD-6, no Rust machine-code claim.
