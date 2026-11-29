import SumcheckProtocol.Properties.Lemmas.AgreementBridge

/-!
# Sumcheck round agreement through z-lean

The Mathlib-polynomial → z-lean sumcheck-message adapter and its agreement bound live in z-lean's
`SumcheckProtocol.Properties.Lemmas.AgreementBridge` (over the Mathlib-only core
`IOPKnowledge.RoundAgreement`). This module re-exports them under the original
`Upstreaming.SumcheckAgreement` names (compatibility aliases; duplicated bodies removed).
-/
namespace Upstreaming.SumcheckAgreement

export IOPKnowledge.RoundReduction (message nextClaim_message card_agree_le)

end Upstreaming.SumcheckAgreement
