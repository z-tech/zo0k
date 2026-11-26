# Design Q section 4b: grinding model and coset-union PAD check

Read-only check. Nothing timed. Scratch script: `grind_pad_check.py` in this directory (the first loop in `run` is dead code; the numbers come from the direct-product code below it).

## (a) Grinding model: VERDICT, the peer's model does not match Flock's accounting; it is optimistic

What Flock does (Apple tree @13f9c4b2, `build/crates/flock-core/configs/ligerito/m*_fast.toml`, `src/pcs/ligerito.rs`; the vendored copy has the same configs):
- Fast at the benchmark size (m32, log_n 25, JohnsonOod, `target_security_bits = 100`): 6 levels, queries 218/106/71/53/43/36, `grinding_bits = 0` at every level (no query-phase grinding), `fold_grinding_bits` 19/14/11/8/6/4, `k_recursive` 6/3/3/3/3/3 (`ligerito.rs:2346-2347`). The "19 bits" is the level-0 fold-grinding value.
- Accounting is per level and per ledger term, not "target minus g". `validate` (`ligerito.rs:1100-1125`) requires separately:
  - `eps_query >= target - grinding_bits`, where `grinding_bits` is the query-phase grind and is 0 for Fast, so the 218 queries alone give 100.2 bits;
  - `eps_pg + fold_grinding_bits >= target`, where `eps_pg = 128 - log2 a` is the proximity-gap term on the fold challenges. For level 0 this is about 81 bits, so 81 + 19 = 100;
  - the OOD term must reach the target on its own, with no grinding credit.
  The source comment says that only the fold grind boosts the pg term and the query grind does not.
- Grinding is per fold challenge. `fold_grinding_bits` is "ground immediately before EACH of this level's `k_recursive` fold challenges" (`ligerito.rs:575-580`), and the proof carries one nonce per message (`fold_grinding_nonces`). The value changes per level because `eps_pg` is level-dependent.
- Cost: expected 2^g SHA-256 hashes per challenge, so Fast does about 6*2^19 + 3*(2^14+2^11+2^8+2^6+2^4) = 3.2M hashes. It does not do one 2^19 grind. Proof size effect: 8 bytes per fold message, negligible, and no query reduction, since Flock's query counts are not lowered by grinding. Flock's `bench grinding_sha256` measures the per-hash rate; I did not run it.
- Secure (UDR, 120-bit) also has small fold grinding (4/3/1/0), as STAGE1 notes.

What q_sizes.py does: `both(..., bits = 100 - grind)` searches lambda so that the whole summed ledger of the profile (`g._sm_finish`: sumcheck terms, per-fold-round terms, per-stage query terms `(1-delta)^t`, terminal) is <= 2^-81, and then reports the smaller query counts (t0 249 -> 201). Differences:
1. It credits 19 bits to the query-sampling terms (t0 and later t). Flock gives no such credit for Fast. Query-phase grinding is a legitimate technique (Flock has the `grinding_bits` field and Slim uses 16 bits), but the Fast comparison does not use it. It would need its own grind before query sampling at each level.
2. It credits the same 19 bits to every fold round of every level. Flock's fold grind is 19 only at level 0 and falls to 4. Applying 19 to every round assumes a 19-bit grind before each of the ~lm+5+sum_mu+S ledger rounds (roughly 50). That is about 50 * 2^19, i.e. 26M hashes, against Flock's 3.2M. The extra grinds are wasted on the sumcheck and zero-check terms (3/2^128 each), which already have large slack.
3. The peer's "about 0.03 s" for grinding is one 19-bit grind (2^19 hashes). Flock's own accounting is about 6x that for level 0 alone, about 3.2M hashes. Under the peer's uniform model the cost would be about 26M hashes (also needs the hash rate; not measured here).
4. Bizook's ledger terms are not labelled by type in a way that matches Flock's per-level pg/query/OOD split, so "2^-81 for the sum" is only a sound reading if every term in the sum is preceded by its own 19-bit grind.

Sound-looking restatement (not run): grind only before the fold-round challenges whose term needs it (`(fac*n+2)/|F|` terms) with a level-dependent g, keep the query terms at their ungrounded budget (or add one separate query-phase grind and cost it), and report grinding hashes as the sum over grinds. So the 19-bit rows of the 4b table (393 KB, 440 KB) are not shown to be comparable to Flock Fast. Without grinding, the like-for-like numbers are 478 KB (rate 1/2) and 532 KB (rate 0.6), and those are also unique-decoding vs Flock Fast's Johnson+OOD, which section 4b notes elsewhere. The peer's "about 0.03 s" estimate is also not a measurement.

## (b) PAD claim for coset-union domains: VERDICT, the algebra holds; the SPEC does not cover it as written

Verified numerically (`grind_pad_check.py`, GF(2^16), random F2-independent beta, ambient d = 7, 8, 8, 9, sixteenth = top 4 index bits, pad indices 3*2^(d-3)+j, j < 2^(d-3)):
- the novel-basis product property `b_{3*2^(d-3)+j} = b_{2^(d-2)} * b_{2^(d-3)} * b_j` holds;
- the zero set of the multiplier `b_{2^(d-2)} * b_{2^(d-3)}` over the whole ambient domain is exactly sixteenths 0..3 (span(beta_0..beta_{d-3}) = 2^(d-2) points) and nothing else;
- for each of the four domains (sixteenths 8..15, 7..15, 6..15, 4..15), random query sets of size kappa = 2^(d-3) have a full-rank pad map (surjective pads -> values), 6 trials per domain per run;
- negative control: a query set containing point 0 (inside sixteenths 0..3) gives rank < kappa, so the check can fail.
Hand argument (matches): Ŵ_j has exactly the roots span(beta_<j); span(beta_<d-3) is inside span(beta_<d-2), so the product vanishes exactly on span(beta_<d-2), i.e. index < 2^(d-2) = sixteenths 0..3; all four domains start at sixteenth >= 4. For d = 20 this is the Flock 2^20 domain; I did not run d = 20 (the claim is structural, small-d runs agree).

Not verified / mismatches with the SPEC (`evidence/G03/SPEC.md` §3.3 LAY-DP, PAD(s); `Bizook/Capstone/InterfacesRev2.lean` `RSLevel`):
- Body: SPEC A-layout and `RSLevel` (`IsPow2Le (Nat.log 2 l.n) l.body`) need a power-of-two body `B_s` with pads at `B_s + j`. Design Q has body 3*2^17, pads at 3*2^17+j. The proved lemma `affine_highPad_uniform` (r = log2 B_s, L = 1) does not apply; DESIGN_Q already calls this a new lemma. My check supports it numerically only; it is not a proof. It also needs the multiplier-times-`b_j` factorization, `kappa <= 2^(d-3)`, and distinct query points.
- Domain: SPEC/`RSLevel` need `n = 2^k` and the affine domain beta_d + span(beta_<d) (INV-7). Only sixteenths 8..15 is that domain (d_s = 19 in the 2^20 ambient). The union domains 7..15, 6..15, 4..15 have non-power-of-two `n` and are neither affine nor a linear subspace, so `RSLevel`, `rsFam` (`Nat.log 2 n`) and the SPEC's A-radius/domain rules do not cover them. Distance still equals n - K + 1 as an RS code on n distinct points, but that is outside the current Lean statement.
- Privacy needs pads not to vanish at evaluated points: satisfied by the above for the opened/queried points on these domains; also needed at every point the verifier can query, which is all of the domain, so fine.
- Downstream items that rely on the pow2 body (basis_block_factor / exact reshape at the 0 -> 1 fold with body 3*2^17, and the SPEC's "rate <= 1/4" later-level rule) are not checked here.
