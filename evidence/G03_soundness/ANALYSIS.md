# G03 soundness / parameter analysis (B0) — paper-level, nothing proved in Lean

Transcribed by the coordinator from the analyst's final report (the worker could not write this file). Companion files in this directory: `Audit.lean/.out` (library declarations, std axioms only), `soundness_checks.py/.out` (30/30 brute-force checks, deterministic), `params.py/.out` (10 profiles). Scope-update revisions applied: generic char-2 ledger, recursive-terminal deltas, ideal-IOP error kept apart from compiled security; unique decoding only; extractor = decode W1.

## 0. Bottom line
- No soundness flaw found in B0. Every challenge is fresh, degrees are right, zero challenges (incl. gamma = 0) are counted, and both adaptive responses (T,U after lambda; u1,u2 after gamma) reduce to a prefix-fixed polynomial (via L1/L2 resp. MCA + unique decoding).
- Message order is load-bearing; four negative controls (mu' after gamma; W2 after lambda; T,U after eta; masks after eps) each let >= |F|-2 of |F| challenges flip a false state. B0 has the right order.
- gamma and query terms dominate: total error >= ~n1/|F|; over GF(2^128) it cannot reach 2^-128 and is not negligible for huge circuits.
- B0's verifier reads ~n_w cells (u1 read in full): base case/reference, not the efficient final protocol.

## 1. Generic setting (finite char-2 F, q = |F|)
D_x = q-1 if x in F^x, q if x in F. Square R1CS, k >= 1, N = n_x+n_w <= 2^k. Codes C1 (W1,G1; dim K1 = n_w+3k+1+kappa1, length n1, dist d1), C2 (W2,G2; K2 = 4+kappa2, n2, d2); linear injective encoders; t independent query positions per code (with replacement); k+6 rounds.

Extractor (frozen): E = projW o decL1 o (.0), coins Unit; reads Pi1 only, no challenges. decL1 must be an explicit unique decoder (Berlekamp-Welch/Gao), radius in [delta1, d1/(2 n1)); its cost is an E03 obligation. Classical.choose / exhaustive search only for analysis.

State function: 1 iff the current claim holds for decoded objects; far-from-code W1/W2 makes all claims using it false. Review's `empty` law forces the state after Pi1 false for every Pi1 (valid witnesses are absorbed by the extractor conjunct). Claims: after tau r(tau)=0; after eps eps*r(tau)+s1(1)=mu~; after alpha_j sumcheck partial-sum claim; after lambda Phi(lambda)=0; after eta batched claim <m1,sigma1>+<m2,sigma2>=mu. After G1,G2,mu': Rel (pairs (G_i,W_i) jointly delta_i-close to codewords (a_i,b_i), sum<a_i,sigma_i>=mu', sum<b_i,sigma_i>=mu). After gamma: exists u GammaState. Final: decision bit. Laws: full by definition; proverMoves at T,U since Phi(lambda) != 0 means no (T,U) passes (exhaustive check); proverMoves at G,mu' since Rel + unique decoding gives b_i = m_i.

## 2. Round-by-round ledger (unique decoding; per fixed prefix; lifted by I01)
| round (challenge) | bad event | kappa | lemma / producer |
|---|---|---|---|
| 1 (tau in F^k) | MLE of nonzero residual, total degree <= k, vanishes at tau | k/q | Mathlib schwartz_zippel_totalDegree + fiber adapter into I01; R01,R02 |
| 2 (eps) | degree-1 poly eps*r(tau)+s1(1)+mu~ (lead coeff r(tau) != 0) has root | 1/D_eps | I01 fresh-poly; R06 |
| 2+j (alpha_j), j=1..k | sent h_j != true H_j (deg <= 3 for any decoded witness/masks) but agree at alpha_j | 3/q (attained) | I01 rbr_round_condProb_le_of_fresh_polynomial; R03,R05,R06 |
| k+3 (lambda) | Phi(lambda)= eps E(pi+rho1 rho2)+lambda eps E(sigma+rho1 b+rho2 a)+lambda^2(Q(alpha)+R) has root; lambda^2 coeff nonzero even if eps E = 0 | 2/D_lambda (attained) | T,U pinned by L1/L2; checked on all GF(8)^4 aux; R07,R08 |
| k+4 (eta) | e1+eta e2+eta^2 e3 = 0 for sent T,U | 2/D_eta | I01; R07,R08 |
| k+5 (gamma in F) | not Rel yet some u satisfies GammaState | eps_mca(C1,d1)+eps_mca(C2,d2)+1/q | new two-code lemma N6; C03,C05,C06 |
| k+6 (S1,S2) | not GammaState yet all t queries land in agreeing cells | max_i (1-delta_i)^t, exactly <= (A_i/n_i)^t, A_i = ceil((1-delta_i)n_i)-1 | I01 condProb_triple_queries_le + two-vector adapter; C04,C06 |

Sum kappa = 4k/q + 1/D_eps + 2/D_lambda + 2/D_eta + 1/q + eps_mca1 + eps_mca2 + max_i(1-delta_i)^t; max kappa = max(eps_mca1+eps_mca2+1/q, max_i (1-delta_i)^t). Zero challenges are ordinary counted roots; eps/lambda/eta may be drawn from F or F^x (the claim in G02 REVIEW that F^x is "needed" is an overstatement). gamma must be drawn from F (MCA seed space).

## 3. MCA / proximity (unique decoding)
Joint uniqueness needs 2 delta_i n_i < d_i (pair list size <= 1; no list-size terms). Do NOT use `certifiedGammaError` (Lambda.toNat maps top to 0). Decoder, state, MCA theorem and spot checks use the same delta_i.

Route Z: z-lean `LinearCodes.MCA_unique_decoding_bound`, radius 3 delta n < d, eps_mca = (max(n delta,1)+1)/q, type Q; generator affineLine (MDS: affineLine_IsMDS, |F|>=2), code a Submodule with MinDistAtLeast (reedSolomonSubmodule_minDist). Needs ~1.6x queries at rate 1/4 (t=241 vs 148 for 2^-100 query term). Entirely rational: instantiate l=2 with us=![G_i,W_i], identify code (C01,C02), convert seedProb to prob via I00.
Route U: ArkLib `ProximityGap.rs_mcaError_le_of_le_relUDR`, 0<delta<=(d-1)/(2n), eps_mca = n/q, ENNReal; needs SampleableType F (none exists for GaloisField 2 128; build via ofEquiv/FinEnum), I00 prEvent_le_coe_iff_prob_le, cast to rational, relUDR via ReedSolomon.dist_eq (needs Inhabited iota; truncated subtraction), not_isMCA_iff_forall_exists_codewords, and range(Enc_i) = ArkLib RS code (C01).
Excluded: z-lean rs_MCA_list_decoding_bound (dominated), ArkLib Johnson-range bound, ToyProblem.gamma_transition_prob_le (single code), ToyProblem gamma_round_game_bound (event uses chooseRelaxedWitness whose relation depends on challenges: not an admissible Review extractor), constrained-code variant (not RS).

N6 (two-code gamma lemma, for C05): for fixed G_i,W_i,sigma_i,mu,mu', 2 delta_i n_i < d_i, not Rel: #{gamma: exists u GammaState} <= #MCAbad(C1;G1,W1)+#MCAbad(C2;G2,W2)+1. Brute-forced on two RS codes over GF(64), 60 non-Rel prefixes, five adversarial families; the +1 is attained.

## 4. Queries
With replacement (recommended): pass probability exactly (A/n)^t <= (1-delta)^t; repeats only waste samples and keep ZK read-union < t. Without replacement is never worse but not covered by I01. Sizing: t >= lambda_q / (-log2(1-delta)), kappa_i >= t; K1 grows with t so params.py iterates.

## 5. Admissibility and failure regimes
A1 F finite char 2, q>=2; A2 k>=1, N<=2^k; A3 K_i<n_i, distinct domain points n_i<=q (0 not in L_i for monomial pads; affine non-linear F2-coset gives n_i<=q/2); A4 0<delta_i with 2 delta_i n_i <= d_i-1 (U) or 3 delta_i n_i < d_i (Z); A5 MCA bound is a proved theorem; A6 kappa_i >= t, pad surjectivity on any <= t distinct points, read-union over W_i ∪ G_i; A7 sum kappa <= B < 1 explicit rational.

Failure regimes (rate 1/4, route U, query term 2^-100): GF(2^32),N=2^20: 2^-10 useless; GF(2^32),N=2^40 inadmissible (needs n1>2^31); GF(2^64): 2^-42/2^-38/2^-22 at N=2^20/2^24/2^40 not negligible; GF(2^96): 2^-74/2^-54 at 2^20/2^40; GF(2^128): 2^-100.3/2^-100.0/2^-86 at 2^20/2^24/2^40. At GF(2^128) rate 1/2: 2^-77 at N=2^50, 2^-17 at 2^110, 2^-1 at 2^126; 2^127 inadmissible. No claim for arbitrary huge circuits or small fields (would need extension-field challenges = protocol change).

## 6. Recursive / code-switching terminal (structural deltas only; not yet specified)
- kappa_1..kappa_{k+4} unchanged if the terminal still consumes one batched hidden linear claim.
- kappa_{k+5}: per level eps_mca(C_l,delta_l) for that level's generator (affine line, or l-ary/affine-space; z-lean l-ary bound has (l+2) radius factor and n^2 error factor; ArkLib power/affine-space bounds unaudited) + deg/q linear or zero-evader term per level + inner-product sumcheck ~ceil(log2 K) rounds at 2/q with D=2 suffix masks (A10).
- kappa_{k+6}: (1-delta_l)^{t_l} per level or one final query phase with union.
- rounds ~ k+4+ceil(log2 K1)+(per-level rounds)+1; reads ~ sum_l t_l*(arity/width)+K_base+sumcheck messages.
- ZK: each level's oracle needs kappa_l >= its distinct reads; rerun leakage ledger. Unique decoding at every level. Total ~ sum_l n_l/q <= 2 n1/q under halving + O((log K + r)/q).

## 7. GF(2^128) profiles (ideal-IOP knowledge error and field-cell counts; paper calculations; NO benchmark numbers attached)
n_x=64; eps,lambda,eta in F^x; gamma in F; route U unless noted. Verifier reads n_w+6t+6k+9; proof 2n1+2n2+3k+4+K1+K2 cells.
| profile | n1 | t | kappa_gamma | kappa_S | sum | max | reads |
|---|---|---|---|---|---|---|---|
| N=2^20, rate 1/2, qterm 2^-100 | 2^21 | 242 | 2^-107 | 2^-100.41 | 2^-100.40 | 2^-100.41 | 1,050,093 |
| N=2^20, rate 1/4, 2^-100 | 2^22 | 148 | 2^-106 | 2^-100.35 | 2^-100.32 | 2^-100.35 | 1,049,529 |
| N=2^20, rate 1/4, 2^-128 | 2^22 | 189 | 2^-106 | 2^-128.15 | 2^-106.00 | 2^-106.00 | 1,049,775 |
| N=2^24, rate 1/2, 2^-100 | 2^25 | 241 | 2^-103 | 2^-100.02 | 2^-99.85 | 2^-100.02 | 16,778,751 |
| N=2^24, rate 1/4, 2^-128 | 2^26 | 189 | 2^-102 | 2^-128.15 | 2^-102.00 | 2^-102.00 | 16,778,439 |
| N=2^20, rate 1/4, route Z | 2^22 | 241 | 2^-108 | 2^-100.02 | 2^-100.01 | 2^-100.02 | 1,050,087 |
Exact example (N=2^20, rate 1/4, 2^-100): kappa_gamma = 4,196,353/2^128; delta1 = 3,145,583/8,388,608; kappa_S <= (2,621,512/4,194,304)^148. List decoding (frozen out): <10% fewer queries but eps_mca 2^-82..2^-90 and list-size factor 20-40 on earlier rounds.
Compiled security NOT claimed: Merkle+Fiat-Shamir add collision terms, hiding-commitment requirement and reduction loss (ROM ~ Q*max kappa; QROM worse), unchecked; with eps_mca ~ 2^-102..2^-107 compiled security over GF(2^128) is capped near 106 - log2 Q bits.

## 8. Reuse vs new obligations
Reused (audited): I01 lifts (fresh-poly, knowledgeSound_of_fiber, condProb_triple_queries_le); I00 bridges; Mathlib Schwartz-Zippel; z-lean MCA_unique_decoding_bound, affineLine_IsMDS, reedSolomonSubmodule_minDist; ArkLib rs_mcaError_le_of_le_relUDR, mcaError_le_epsCa_of_two_mul_lt_dist, lambda_interleaved_le_one_of_le_relUDR, rs_lambda_le_johnson_mds, mds_johnson_lambda_le_of_rate_distance, ToyProblem.gamma_transition_prob_le.
New: N1 SZ fiber lift + nonzero vector => nonzero MLE (R02); N2 round poly degree <= 3 for any decoded data, sum Q = eps r(tau)+s1(1) (R03); N3 compressed-message equivalence for arbitrary messages (R05); N4 lambda elimination (R07,R08); N5 batching identity + root bound (R07,R08); N6 two-code gamma lemma (C05,C06); N7 unique-decoding uniqueness, RS distance, code identification (C01,C02,C07); N8 two-vector query adapter (C04,C06); N9 MCA instantiation + Q conversion (C03,I00); N10 state/terminal laws (I05,S02-S05); N11 exact rational ledger and profiles (V02-V04).

## 9. Decisions to freeze (for G03/G05)
G-1 gamma in F. G-2 F or F^x for eps/lambda/eta. G-3 two codes feeding one aggregate: B0's terminal is not an instance of ToyProblem; embedding both on L1 ⊔ L2 with uniform queries is wrong; choose new lemma N6 or a single-domain redesign (C1 x RS[L1,K2] over F^2, one query set; a protocol change). G-4 explicit per-profile budgets; no 2^-128 expectation. G-5 route Z vs U with delta_i frozen rationals. G-6..G-8 constraints: state special-cases round 1; ToyProblem round-game bound unusable for the extractor; decoder radius = delta1. G-9 verifier reads linear in n_w (B0). G-10 keep B0 message order.

## 10. Evidence / not verified
Commands (repo root): `lake env lean evidence/G03_soundness/Audit.lean` (exit 0, std axioms only); `python3 -I evidence/G03_soundness/soundness_checks.py` (30/30, identical sha twice); `python3 -I evidence/G03_soundness/params.py` (exit 0, 10 profiles admissible).
Not verified: any Lean proof of the ledger; N6 beyond GF(64) brute force; SampleableType for GF(2^128); effect of novel-basis alignment (G02 review C2) on K_i; consistency with SPEC.md; any recursive-terminal theorem; compiled-security claims.
