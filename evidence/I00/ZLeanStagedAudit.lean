import InteractiveProtocol.Properties.Probability
import LinearCodes.MCA.Definitions

/-!
# Uniform finite probability carriers: `probEvent` ↔ `seedProb`

Staged for z-lean by the Bizook proof swarm (task I00). Not yet in any `lean_lib`: upstream
placement needs a maintainer decision (it imports `InteractiveProtocol`, whose root-level
`Prover` clashes with ArkLib's `OracleReduction`, so it must NOT be imported from
`LinearCodes`).

z-lean has two exact rational uniform-probability APIs:

* `probEvent` (`InteractiveProtocol/Properties/Probability.lean`), over challenge vectors
  `Fin n → C`; `probOverChallenges` (SumcheckProtocol) is an `abbrev` for it;
* `LinearCodes.seedProb` (`LinearCodes/MCA/Definitions.lean`), over any finite seed type.

Both are the accepted count divided by the size of the whole space, with classical
decidability. This file states both count forms for an ARBITRARY decidability instance and
proves the two APIs agree. No nonemptiness is assumed: on an empty space (`C` empty and
`0 < n`) both sides are `0`. Zero challenges are part of the sample space.
-/

namespace LinearCodes

/-- `seedProb` is the accepted count over the seed-space size, for any decidability instance. -/
theorem seedProb_eq_card_div {S : Type*} [Fintype S] (P : S → Prop) [DecidablePred P] :
    seedProb P = ((Finset.univ.filter P).card : ℚ) / Fintype.card S := by
  unfold seedProb
  congr 3
  ext x
  simp only [Finset.mem_filter]

end LinearCodes

/-- `probEvent` is the accepted count over `|C|^n`, for any decidability instance. -/
theorem probEvent_eq_card_div {C : Type*} {n : ℕ} [Fintype C] (E : (Fin n → C) → Prop)
    [DecidablePred E] :
    probEvent E = ((Finset.univ.filter E).card : ℚ) / Fintype.card (Fin n → C) := by
  unfold probEvent allChallenges
  simp only [Finset.card_univ]
  congr 3
  ext x
  simp only [Finset.mem_filter]

/-- The two z-lean uniform-probability APIs agree on challenge vectors. -/
theorem probEvent_eq_seedProb {C : Type*} {n : ℕ} [Fintype C] (E : (Fin n → C) → Prop) :
    probEvent E = LinearCodes.seedProb E := by
  classical
  rw [probEvent_eq_card_div, LinearCodes.seedProb_eq_card_div]

#check @LinearCodes.seedProb_eq_card_div
#print axioms LinearCodes.seedProb_eq_card_div
#check @probEvent_eq_card_div
#print axioms probEvent_eq_card_div
#check @probEvent_eq_seedProb
#print axioms probEvent_eq_seedProb
