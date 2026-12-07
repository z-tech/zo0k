# Worker packet S06 — partial claim reduction in the existing inner-product development client

Task S06: instantiate the accepted partial-reduction API in z-lean's existing inner-product client
(SumcheckProtocol/IP/InnerProduct.lean, `InnerProduct` namespace: InnerProductStatement over
CPoly.CMvPolynomial f g, claim Σ_{x ∈ domain^n} f(x)·g(x)). Acceptance: zero/full-round cases;
arbitrary causal prover with exact freshness hypotheses; honest residual preservation; no automatic
KS/HVZK claim; no acceptance-of-final-check premise.
Worktree: /Users/zitek/Documents/GitHub/wt/slot3/z-lean (branch rl/S06 at the integration head). z-lean
only; build only there (`lake build SumcheckProtocol.IP.InnerProductReduction` or the module you add).
Owned file: z-lean NEW SumcheckProtocol/IP/InnerProductReduction.lean (do not edit InnerProduct.lean,
IOPKnowledge.lean or SumcheckProtocol.lean umbrellas; report the import line to add).
Use IOPKnowledge.RoundDegree (`roundFn`, `prefixSum`, `cubeSum`, `honest_structure`,
`sumcheck_reduction`, `Deg` combinators) and IOPKnowledge.PartialReduction. Read both modules first.
Scope decision: the existing client sums over an arbitrary `domain : List 𝔽`; RoundDegree's cube is
{0,1}^n. State the reduction for the Boolean-hypercube domain [0, 1] (the multilinear inner-product
case used by GKR/Spartan-style clients) and say so in the first docstring line (AGENTS.md narrowed-
theorem rule). Required theorems (names indicative):
  innerProduct_partial_honest: for every k ≤ n and challenges r, the honest round functions
    (roundFn G with G x := eval f x * eval g x) pass the k-round checks and the residual equals
    prefixSum G r k;
  innerProduct_partial_soundness: if both f and g have degreeOf ≤ 1 in every variable and claim ≠ the
    hypercube inner product, then for EVERY causal prover strategy (messages as functions F → F per
    round, as in PartialReduction) the probability that the k-round checks pass and the residual claim
    is true is ≤ 2k/|F|; cover k = 0 and k = n.
  The bridge you need: per-variable degreeOf of CMvPolynomial ↦ `Deg` of every coordinate line of
  `fun x => eval x f` (via CPoly.fromCMvPolynomial / MvPolynomial lemmas) — prove it once as a
  reusable lemma (it will be useful to every CMvPolynomial client) and say so.
Also show the claim correspondence: cubeSum G equals the client's `honestClaim` over domain [0,1] (or
the client's own sum expression) so the theorem speaks about the existing client's claim.
Forbidden: weakening; sorry/admit/axiom/native_decide; other files. Report statements, axioms, LOC,
build attempts. Commit on rl/S06 WITHOUT any Claude attribution (z-lean commits are user-authored).
