import IOPKnowledge.Conditioning

/-! # I01: fiber bounds lift to exact conditional probabilities

The finite-conditioning development — counting a product event by its fibers, the polynomial-root
and independent-query fiber bounds, and the exact per-round `KnowledgeSound` conditional
expression on the coin space `T × Rand (n+1) × C` — now lives in the reusable z-lean library
`IOPKnowledge.Conditioning` (Mathlib-only, no protocol). This module re-exports it under the
original `Zook.Char2.Capstone.I01` names so the rest of the Zook development is unchanged.

The duplicated proof bodies have been removed; these are compatibility aliases.
-/

namespace Zook.Char2.Capstone.I01

export IOPKnowledge.Conditioning
  (prob_mono prob_comp_equiv prob_false prob_le_of_false
   condProb_prod_eq_condRatio condProb_comp_equiv prob_fiber_eq
   condProb_prod_le_of_fiber condProb_bound_needs_nonneg splitFresh
   condProb_triple_le_of_fiber condProb_triple_le_of_prefix_fiber
   condProb_triple_fresh_polynomial_le condProb_triple_fresh_field_polynomial_le
   condProb_triple_queries_le
   rbr_round_condProb_le_of_fiber rbr_round_condProb_le_of_fresh_polynomial
   knowledgeSound_of_fiber)

namespace FiberConditioning

export IOPKnowledge.Conditioning.FiberConditioning
  (card_filter_prod_eq_sum card_filter_prod_fst card_filter_prod_and_fst
   condRatio_le_of_fiber condRatio_le_of_fiber_card
   card_fiber_le_natDegree card_queries_le)

end FiberConditioning

end Zook.Char2.Capstone.I01
