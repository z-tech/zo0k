import Zook.Char2.Capstone.Work.P05

/-!
# S01 — perfect completeness of the named Zook.Char2 model `B^sm[Σ]`

Task S01 ("Compose perfect completeness"), against the FROZEN `Zook.Char2/Capstone/TargetsRev2.lean`
(rev 7; namespace `G06R2`):

  `G06R2.S01.Target P idx prover verifier κ :=
     Generic.Targets.completenessFor (mkModel P idx prover verifier κ)`

i.e. `IOPContract.IOP.Complete idx.denote.Sat` of the protocol `mkIOP prover verifier` with the
model's coin/challenge instances: for every statement `x` and witness `w` with `Sat x w`,
`Pr_{(c, ρ) ← Coins × Chals}[decision x (honest x w c ρ) ρ] = 1` (completeness error exactly 0).

**Delivered.** `target P idx κ : S01.Target P idx (P00.prover P.code idx.denote)
(P01.verifier P.code idx.denote) κ` for every characteristic-two finite field, `Params` (any code
family `P.code`, its admissibility `P.adm`), sparse index and ledger `κ`; hence completeness of
the named models `P05.zookModelCA P idx ca ca2`, `P05.zookModel P idx mode` and
`P05.zookModel128` (each unfolds to `mkModel` at these slots).

**No code hypothesis.** The frozen target has no `UHyps`/`CodeHyps` premise and none is used: the
decision bit is the linear terminal check `P01.termOK` (sum check + spot checks), which the honest
transcript passes for EVERY code family. P03's `decision_honest` carries `UHyps` only because it is
derived from the whole claim chain (whose front/fold claims decode `W1`/`W2`); its terminal
ingredient `P03.termOK_H` needs only `Adm` and `Sat`. G06 §5 records S01 as "linear checks; no
code hypothesis".

**Composition (the native execution route, G04):**
* P01 `decision_eq_decisionCore` (= P04's decision conjunct, HYP-RP): for every proof sequence,
  `(mkIOP prover (P01.verifier b cs)).decision x pf ρ = P01.decisionCore b cs x pf ρ`;
* P01 `decisionCore_iff`: `decisionCore … = true ↔ termOK b cs x (R00.viewOf pf ρ) (termQ ρ) (s2Of ρ)`;
* P03 `termOK_H` (built on P02 `stage_all`/`end_eq`/`FEnd_H`/`W2w_H` and R07 `termHonest_holds`):
  on the honest view `P02.HV = R00.viewOf honest ρ`, `termOK` holds for EVERY query tuple pair
  `(Q, S2)` — so for the verifier's tuples at every challenge, zero challenges and repeated query
  positions included;
* `Adm` from `P.adm`; hence the decision is `true` for every coin `c` and every challenge sequence
  `ρ`, so the acceptance event is the whole (finite, nonempty) space and its probability is `1`.
Proved below: `completeness_of_forall` (acceptance at every coin and challenge sequence gives
perfect completeness of a model) and `decision_honest` (honest acceptance with no code hypothesis,
which recovers P03's `UHyps`-conditional statement as a special case).

No `sorry`, no `axiom`, no `native_decide`. No hypothesis is introduced; no security conclusion
is assumed.
-/


open IOPContract Zook.Char2.Bsm2 G06R2

namespace Zook.Char2.Capstone.S01

/-! ## 1. A probability fact: an event true everywhere has probability one -/

/-- a `ProofTargets.Model` is perfectly complete when the honest transcript is accepted for EVERY
coin and EVERY challenge sequence (the coin/challenge spaces are the model's finite nonempty
instances) -/
theorem completeness_of_forall {F Stmt Wit : Type} {R : Stmt → Wit → Prop}
    (m : ProofTargets.Model F Stmt Wit R)
    (h : ∀ x w, R x w → ∀ c ρ, m.protocol.decision x (m.protocol.honest x w c ρ) ρ = true) :
    m.Completeness := by
  let _ := m.coinsFinite
  let _ := m.coinsNonempty
  let _ := m.randomFinite
  let _ := m.randomNonempty
  exact fun x w hR => (IOPKnowledge.ProbBridge.prob_eq_one_iff _).mpr fun cρ => h x w hR cρ.1 cρ.2

section Honest
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}

/-! ## 2. The decision bit accepts the honest transcript, for every coin and challenge -/

/-- **honest acceptance, no code hypothesis**: for an admissible shape and `Sat x w`, the P01
verifier accepts the P00 honest transcript for EVERY coin `c` and EVERY challenge sequence `ρ`
(zero challenges and repeated query positions included), for EVERY code family `b`. -/
theorem decision_honest (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (hadm : Adm p q sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh) (ρ : Chals F p q sh)
    (hsat : cs.Sat x w) :
    (mkIOP (P00.prover b cs) (P01.verifier b cs)).decision x
      ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w c ρ) ρ = true :=
  (P01.decision_eq_decisionCore b cs (P00.prover b cs) x _ ρ).trans
    ((P01.decisionCore_iff b cs x _ ρ).2 (P03.termOK_H b cs (P01.verifier b cs) x w c ρ hadm hsat _ _))

end Honest

/-! ## 3. The frozen target -/

section Main
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **S01** (frozen `G06R2.S01.Target`, rev 7) at the named prover (P00) and verifier (P01) slots,
for EVERY ledger `κ`: the model `mkModel P idx (P00.prover …) (P01.verifier …) κ` is perfectly
complete — for every `x, w` with `idx.denote.Sat x w`, the acceptance probability over
`(c, ρ) ∈ Coins × Chals` (uniform, finite, nonempty) is exactly `1`. Premises: none beyond the
frozen data (`Adm` is `P.adm`); no code hypothesis. -/
theorem target (P : Params F p q) (idx : SparseIndex F p q) (κ : Ledger F p) :
    G06R2.S01.Target P idx (P00.prover P.code idx.denote) (P01.verifier P.code idx.denote) κ :=
  completeness_of_forall _ fun x w hsat c ρ =>
    decision_honest idx.denote P.code P.adm x w c ρ hsat

end Main

/-! ## 4. The GF(2^128) instance -/

end Zook.Char2.Capstone.S01
