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
the named models `P05.bizookModelCA P idx ca ca2`, `P05.bizookModel P idx mode` (via the
`P05.s01_iff` slot tie) and `P05.bizookModel128`.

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
Cross-checks proved below: the claim chain's last link (R00 `chain_last` via P01
`chain_last_eq_decisionCore`) is `true` on the honest transcript, the P04 conformance decision
conjunct agrees, and P03's `UHyps`-conditional `decision_honest` is recovered as a special case.

No `sorry`, no `axiom`, no `native_decide`. No hypothesis is introduced; no security conclusion
is assumed.
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2

namespace Zook.Char2.Capstone.S01

/-! ## 1. A probability fact: an event true everywhere has probability one -/

/-- `Pr[e] = 1` when `e` holds at every point of a finite NONEMPTY space -/
theorem prob_eq_one_of_forall {Ω : Type} [Fintype Ω] [Nonempty Ω] (e : Ω → Bool)
    (h : ∀ ω, e ω = true) : prob e = 1 := by
  unfold prob
  have hf : (Finset.univ.filter fun ω => e ω = true) = Finset.univ :=
    Finset.filter_true_of_mem fun ω _ => h ω
  rw [hf, Finset.card_univ]
  have hpos : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  exact div_self (ne_of_gt hpos)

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
  intro x w hR
  exact prob_eq_one_of_forall _ fun cρ => h x w hR cρ.1 cρ.2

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
      ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w c ρ) ρ = true := by
  exact (P01.decision_eq_decisionCore b cs (P00.prover b cs) x _ ρ).trans
    ((P01.decisionCore_iff b cs x _ ρ).2 (P03.termOK_H b cs (P01.verifier b cs) x w c ρ hadm hsat _ _))

/-- the decision core (`P01.decisionCore`, P04's decision conjunct) accepts the honest transcript -/
theorem decisionCore_honest (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (hadm : Adm p q sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh) (ρ : Chals F p q sh)
    (hsat : cs.Sat x w) :
    P01.decisionCore b cs x ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w c ρ) ρ = true := by
  exact (P01.decision_eq_decisionCore b cs (P00.prover b cs) x _ ρ).symm.trans
    (decision_honest cs b hadm x w c ρ hsat)

/-- the last link of the R00 claim chain (`C k = decision`, R00 `chain_last`) holds on the honest
transcript, with no code hypothesis -/
theorem chain_last_honest (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (hadm : Adm p q sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh) (ρ : Chals F p q sh)
    (hsat : cs.Sat x w) :
    R00.chain cs b (P01.verifier b cs) (roundsOf p q sh) x
      ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w c ρ) ρ = true := by
  exact (P01.chain_last_eq_decisionCore b cs (P00.prover b cs) x _ ρ).trans
    (decisionCore_honest cs b hadm x w c ρ hsat)

/-- consistency with P04: its decision conjunct (`decision = decisionCore`) at the honest
transcript, together with honest acceptance -/
theorem p04_decision_conj (P : Params F p q) (idx : SparseIndex F p q) (x : Fin p → F)
    (w : Fin q → F) (c : Coins F p q P.shape) (ρ : Chals F p q P.shape) (hsat : idx.denote.Sat x w) :
    (mkIOP (P00.prover P.code idx.denote) (P01.verifier P.code idx.denote)).decision x
        ((mkIOP (P00.prover P.code idx.denote) (P01.verifier P.code idx.denote)).honest x w c ρ) ρ =
      P01.decisionCore P.code idx.denote x
        ((mkIOP (P00.prover P.code idx.denote) (P01.verifier P.code idx.denote)).honest x w c ρ) ρ ∧
    P01.decisionCore P.code idx.denote x
        ((mkIOP (P00.prover P.code idx.denote) (P01.verifier P.code idx.denote)).honest x w c ρ) ρ =
      true :=
  ⟨(P04.target_params P idx P.adm x w c ρ hsat).2,
    decisionCore_honest idx.denote P.code P.adm x w c ρ hsat⟩

/-- P03's `UHyps`-conditional `decision_honest` is the special case of `decision_honest` -/
theorem p03_decision_honest_of (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (hadm : Adm p q sh) (_hU : UHyps b sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh)
    (ρ : Chals F p q sh) (hsat : cs.Sat x w) :
    (mkIOP (P00.prover b cs) (P01.verifier b cs)).decision x
      ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w c ρ) ρ = true :=
  decision_honest cs b hadm x w c ρ hsat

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
    G06R2.S01.Target P idx (P00.prover P.code idx.denote) (P01.verifier P.code idx.denote) κ := by
  exact completeness_of_forall _ fun x w hsat c ρ =>
    decision_honest idx.denote P.code P.adm x w c ρ hsat

/-- S01 for the named model `P05.bizookModelCA` (every CA-count parameter; the H00/V03 form) -/
theorem completeness_bizookModelCA (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts)
    (ca2 : ℕ) :
    Zook.Char2.Capstone.Generic.Targets.completenessFor (P05.bizookModelCA P idx ca ca2) :=
  target P idx _

/-- S01 for the named model `P05.bizookModel P idx mode`, through the P05 slot tie `s01_iff` -/
theorem completeness_bizookModel (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    Zook.Char2.Capstone.Generic.Targets.completenessFor (P05.bizookModel P idx mode) :=
  (P05.s01_iff P idx mode).1 (target P idx _)

/-- the frozen S01 target at the named slots `P05.bizookProver/bizookVerifier/bizookLedger` -/
theorem target_named (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    G06R2.S01.Target P idx (P05.bizookProver P idx) (P05.bizookVerifier P idx)
      (P05.bizookLedger P mode) :=
  target P idx _

/-- the unfolded contract form (`IOPContract.IOP.Complete`, completeness error `0`) for the named
model -/
theorem complete_bizookModel (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode)
    (x : Fin p → F) (w : Fin q → F) (hsat : idx.denote.Sat x w) :
    prob (fun cρ : Coins F p q P.shape × Chals F p q P.shape =>
        (P05.bizookIOP P idx).decision x ((P05.bizookIOP P idx).honest x w cρ.1 cρ.2) cρ.2) = 1 :=
  completeness_bizookModel P idx mode x w hsat

end Main

/-! ## 4. The GF(2^128) instance -/

section GF128
open Zook.Char2.Capstone

noncomputable local instance : DecidableEq Field128 := Classical.decEq _

/-- S01 for the GF(2^128) named model at RS parameters `P` -/
theorem completeness_bizookModel128 {p q : ℕ} (P : RSParams Field128 p q)
    (idx : SparseIndex Field128 p q) (mode : G4Mode) :
    Zook.Char2.Capstone.Generic.Targets.completenessFor (P05.bizookModel128 P idx mode) :=
  completeness_bizookModel P.toParams idx mode

end GF128

end Zook.Char2.Capstone.S01
