import IOPKnowledge.RoundReduction

/-!
# Sumcheck round agreement through z-lean

The Mathlib-polynomial → z-lean sumcheck-message adapter and its agreement bound now live in the
reusable z-lean component `IOPKnowledge.RoundReduction`. This module re-exports them under the
original `Upstreaming.SumcheckAgreement` names (compatibility aliases; duplicated bodies removed).
-/
namespace Upstreaming.SumcheckAgreement

export IOPKnowledge.RoundReduction (message nextClaim_message card_agree_le)

end Upstreaming.SumcheckAgreement
