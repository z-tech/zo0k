import Zook.Char2.Capstone.Work.P04
import Zook.Char2.Capstone.Work.M05

/-!
# M07 — project simulated histories to the exact Query view (perfect HVZK, `ζ = 0`)

Frozen target: `G06R2.M07.Target cs b prover verifier Psi canon` (`Zook.Char2/Capstone/TargetsRev2.lean`,
rev 6: premise `Adm p q sh` before `PADHyps b sh`; explicit `[CharP F 2]`; free `cs`/`b`/`{sh}`).

Delivered at the integrated slots `prover := P00.prover b cs`, `verifier := P01.verifier b cs`,
`Psi := M02.psi b cs`, `canon := M02.canon`, for EVERY finite characteristic-two field, constraint
system, code family and shape:

* `target`: the frozen statement. For every satisfying `(x, w)` and EVERY Boolean test of the
  WHOLE contract `View` (statement, all challenges, full answer table), the probability under the
  real honest execution (coins `Coins × Chals`) EQUALS the probability under the witness-free
  simulator `M03.simOf` (coins `Chals × SimCoins`). It is an exact equality, error `0`, about the
  whole joint law. No marginal is used.
* `history_law`: the stronger statement on M02's FULL observable history (every read cell of every
  round, in round order, plus every challenge). Repeated reads are one cell. The real history law
  equals the simulated history law for every test.
* `real_projection` / `sim_projection`: the exact projection identities. The real `View` is
  `projectView` of the real history, and the simulator's output is `projectView` of the simulated
  history. `view_law_of_history` pulls every View test back along this projection.
* `run_law`: the complete `Query.run` output (decision bit AND answer table) has the same joint law
  under real and simulated executions. The history keeps enough information to reproduce decisions.
* `target_params` (H00/M08 instantiation `(idx.denote, P.code, P.shape)`), `law_params` (`Adm`
  discharged by `P.adm`), `law_rs` / `target_rs` (RS bundles: `Adm` from `P.adm`, `PADHyps` from
  `C08.rsParams_padHyps`, so no premise remains except `Sat`).

Proof. P04 `view_eq_simOf` (premises `Adm`, `Sat`) rewrites the real `View` at `(c, ρ)` as
`M03.simOf V Ψ canon x (ρ, obs x w c ρ)`. That is a function of `ρ` and of the canonical core vector
`canon ρ (obs x w c ρ)`. For each fixed `ρ`, M05 `unif_holds` (premises `Adm`, `PADHyps`) states
that the JOINT law of that whole core vector under uniform prover coins is the law of `canon ρ y`
under uniform `y : SimCoins`. Product averaging over `ρ` (generic lemma `Generic.prob_joint_of_fiber`,
via M00 `prob_bijective` and C04 `prob_prod_eq_sum_div`) turns the per-`ρ` equality into equality
over `Coins × Chals` versus `Chals × SimCoins`. M06's stagewise composition is NOT needed here: M05
already gives the joint law of the whole core vector, not stage by stage.

Reuse: Mathlib (`Finset.sum_congr`, `List.map_congr_left`, `Finset.mem_sort`) + integrated P04,
M05, M02, M03 (frozen `simOf`), P01 (`reads_holds`), C08 (`rsParams_padHyps`), M00/C04 (prob
lemmas). z-lean and ArkLib have no fibre-to-joint law transfer for exact rational counting laws.
The one new generic lemma is staged for z-lean as `LinearCodes.FiberLaw.seedProb_joint_of_fiber`
(`/private/tmp/bizook-swarm/z-lean-work/LinearCodes/Probability/FiberJointLaw.lean`, untracked,
over `UniformMask`). `Generic.seedProb_joint_of_fiber` below is its verbatim copy.
`Generic.prob_joint_of_fiber` is the contract (`prob`) form that the proofs use.
-/

open IOPContract
open Zook.Char2.Bsm2
open G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.M07

/-! ## 1. Generic: a fibrewise law becomes the joint law with the fibre coordinate -/

namespace Generic

section SeedProb
open Zook.Char2.Capstone.M00.Generic

/-- **Fibrewise law ⇒ joint law, `seedProb` form.** VERBATIM copy of the staged z-lean
`LinearCodes.FiberLaw.seedProb_joint_of_fiber`
(`/private/tmp/bizook-swarm/z-lean-work/LinearCodes/Probability/FiberJointLaw.lean`, untracked,
branch `z-tech/generic-probability` @ ca82f9e0). Only two edits: the namespace is renamed, and
`open LinearCodes.Uniform` becomes `open Zook.Char2.Capstone.M00.Generic`, which is M00's verbatim
copy of `UniformMask`. -/
theorem seedProb_joint_of_fiber {R C Y Z : Type*} [Fintype R] [Fintype C] [Fintype Y]
    (real : R → C → Z) (simu : R → Y → Z)
    (hfib : ∀ (ρ : R) (ev : Z → Prop),
      LinearCodes.seedProb (fun c => ev (real ρ c)) = LinearCodes.seedProb (fun y => ev (simu ρ y)))
    (test : R → Z → Prop) :
    LinearCodes.seedProb (fun cρ : C × R => test cρ.2 (real cρ.2 cρ.1)) =
      LinearCodes.seedProb (fun ρy : R × Y => test ρy.1 (simu ρy.1 ρy.2)) :=
  calc LinearCodes.seedProb (fun cρ : C × R => test cρ.2 (real cρ.2 cρ.1))
      = LinearCodes.seedProb (fun ρc : R × C => test ρc.1 (real ρc.1 ρc.2)) :=
        seedProb_comp_bijective Prod.swap Prod.swap_bijective
          (fun ρc : R × C => test ρc.1 (real ρc.1 ρc.2))
    _ = (∑ ρ, LinearCodes.seedProb (fun c => test ρ (real ρ c))) / Fintype.card R :=
        seedProb_product (fun ρ c => test ρ (real ρ c))
    _ = (∑ ρ, LinearCodes.seedProb (fun y => test ρ (simu ρ y))) / Fintype.card R := by
        congr 1
        exact Finset.sum_congr rfl fun ρ _ => hfib ρ (test ρ)
    _ = LinearCodes.seedProb (fun ρy : R × Y => test ρy.1 (simu ρy.1 ρy.2)) :=
        (seedProb_product (fun ρ y => test ρ (simu ρ y))).symm

/-- **Pullback along a projection, `seedProb` form.** VERBATIM copy of the staged
`LinearCodes.FiberLaw.seedProb_map_eq`. -/
theorem seedProb_map_eq {Ω Ω' H V : Type*} [Fintype Ω] [Fintype Ω'] (h : Ω → H) (h' : Ω' → H)
    (hlaw : ∀ T : H → Prop,
      LinearCodes.seedProb (fun ω => T (h ω)) = LinearCodes.seedProb (fun ω' => T (h' ω')))
    (proj : H → V) (test : V → Prop) :
    LinearCodes.seedProb (fun ω => test (proj (h ω))) =
      LinearCodes.seedProb (fun ω' => test (proj (h' ω'))) :=
  hlaw (fun H => test (proj H))

end SeedProb

/-- **Fibrewise law ⇒ joint law** (contract `prob` form; the same proof as
`seedProb_joint_of_fiber`, through the contract adapters M00 `prob_bijective` and C04
`prob_prod_eq_sum_div`). Suppose that for every value `ρ` of the conditioning coordinate,
the law of `real ρ c` under uniform `c : C` equals the law of `simu ρ y` under uniform `y : Y`
(all tests). Then for EVERY test of `(ρ, value)`, the law under uniform `(c, ρ) : C × R` equals the
law under uniform `(ρ, y) : R × Y`. Finite types only. Empty factors are allowed; both sides are
then `0`. -/
theorem prob_joint_of_fiber {R C Y Z : Type} [Fintype R] [Fintype C] [Fintype Y]
    (real : R → C → Z) (simu : R → Y → Z)
    (hfib : ∀ (ρ : R) (ev : Z → Bool), prob (fun c => ev (real ρ c)) = prob (fun y => ev (simu ρ y)))
    (test : R → Z → Bool) :
    prob (fun cρ : C × R => test cρ.2 (real cρ.2 cρ.1)) =
      prob (fun ρy : R × Y => test ρy.1 (simu ρy.1 ρy.2)) :=
  calc prob (fun cρ : C × R => test cρ.2 (real cρ.2 cρ.1))
      = prob (fun ρc : R × C => test ρc.1 (real ρc.1 ρc.2)) :=
        M00.prob_bijective Prod.swap Prod.swap_bijective (fun ρc : R × C => test ρc.1 (real ρc.1 ρc.2))
    _ = (∑ ρ, prob (fun c => test ρ (real ρ c))) / Fintype.card R :=
        C04.prob_prod_eq_sum_div (fun ρ c => test ρ (real ρ c))
    _ = (∑ ρ, prob (fun y => test ρ (simu ρ y))) / Fintype.card R := by
        congr 1
        exact Finset.sum_congr rfl fun ρ _ => hfib ρ (test ρ)
    _ = prob (fun ρy : R × Y => test ρy.1 (simu ρy.1 ρy.2)) :=
        (C04.prob_prod_eq_sum_div (fun ρ y => test ρ (simu ρ y))).symm

/-- **Pullback along a projection.** An all-test law equality on histories gives an all-test law
equality on any projection of them (here: the contract `View`). -/
theorem prob_map_eq {Ω Ω' H V : Type} [Fintype Ω] [Fintype Ω'] (h : Ω → H) (h' : Ω' → H)
    (hlaw : ∀ T : H → Bool, prob (fun ω => T (h ω)) = prob (fun ω' => T (h' ω')))
    (proj : H → V) (test : V → Bool) :
    prob (fun ω => test (proj (h ω))) = prob (fun ω' => test (proj (h' ω'))) :=
  hlaw (fun H => test (proj H))

end Generic

/-! ## 2. The full history sees the proof strings only through the read list -/

section HistoryCongr
variable {F : Type} {p q : ℕ} {sh : Shape}

/-- M02's full observable history depends on the proof strings only through the read-list cells
(`AgreeOn (readList ρ)`). -/
theorem history_congr (ρ : Chals F p q sh) {pf pf' : Proofs F p q sh}
    (h : AgreeOn (M02.readList ρ) pf pf') : M02.history ρ pf = M02.history ρ pf' := by
  unfold M02.history
  congr 1
  funext j
  unfold M02.roundEntries
  congr 1
  refine List.map_congr_left fun pos hpos => ?_
  rw [h j pos ((Finset.mem_sort _).1 hpos)]

end HistoryCongr

/-! ## 3. Exact projection identities (real history ↦ `view`, simulated history ↦ `simOf`) -/

section Projection
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
  (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)

omit [CharP F 2] in
/-- **Real projection** (every witness, coin and challenge; no premise). The contract's
`View(P, V, x, w)` is `projectView` of the real full history: same statement, same challenges, and
the answer table rebuilt by the verifier's own read program from the history. -/
theorem real_projection (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh) (ρ : Chals F p q sh) :
    (mkIOP (P00.prover b cs) (P01.verifier b cs)).view x w c ρ =
      M02.projectView (P01.verifier b cs) x ρ
        (M02.answersOfHistory
          (M02.history ρ ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w c ρ))) :=
  M02.view_eq_projectView _ _ (P01.reads_holds b cs) x w c ρ

/-- **Simulated projection** (every statement and coin value; no premise). The simulator's output is
`projectView` of the simulated full history, the history of the virtual proof `Ψ(canon ρ y)`. -/
theorem sim_projection (x : Fin p → F) (ρ : Chals F p q sh) (y : SimCoins F (ell p q) sh) :
    M03.simOf (P01.verifier b cs) (M02.psi b cs) M02.canon x (ρ, y) =
      M02.projectView (P01.verifier b cs) x ρ
        (M02.answersOfHistory (M02.history ρ (M02.psi b cs x ρ (M02.canon ρ y)))) :=
  M02.simOf_eq_projectView _ (P01.reads_holds b cs) _ x ρ y

/-- the real history is the history of the virtual proof built from the real canonical core vector
(P04 (★): the honest transcript agrees with `Ψ(obs)` on every read cell). Premises `Adm`, `Sat`. -/
theorem honest_history_eq (hadm : Adm p q sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh)
    (ρ : Chals F p q sh) (hsat : cs.Sat x w) :
    M02.history ρ ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w c ρ) =
      M02.history ρ (M02.psi b cs x ρ (M02.canon ρ (M02.obsOf (P00.prover b cs) x w c ρ))) := by
  have hc : M02.canon ρ (M02.obsOf (P00.prover b cs) x w c ρ) = M02.obsOf (P00.prover b cs) x w c ρ :=
    M02.canon_coreOf ρ _
  rw [hc]
  exact history_congr ρ (P04.honest_agreeOn_psi cs b hadm x w c ρ hsat)

end Projection

/-! ## 4. Exact joint laws: full history, full `Query.run` output, whole `View` -/

section Laws
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
  (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)

/-- **Joint law of the FULL observable history** (every read cell of every round and every
challenge, jointly with `ρ`). Under `Adm` and `PADHyps`, for every satisfying `(x, w)` and every
test, the real law over `Coins × Chals` EQUALS the simulated law over `Chals × SimCoins`. -/
theorem history_law (hadm : Adm p q sh) (hPAD : PADHyps b sh) (x : Fin p → F) (w : Fin q → F)
    (hsat : cs.Sat x w) (test : Chals F p q sh → List (M02.Entry F p q sh) → Bool) :
    prob (fun cρ : Coins F p q sh × Chals F p q sh =>
        test cρ.2 (M02.history cρ.2
          ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w cρ.1 cρ.2))) =
      prob (fun ρy : Chals F p q sh × SimCoins F (ell p q) sh =>
        test ρy.1 (M02.history ρy.1 (M02.psi b cs x ρy.1 (M02.canon ρy.1 ρy.2)))) := by
  have hL : (fun cρ : Coins F p q sh × Chals F p q sh =>
        test cρ.2 (M02.history cρ.2
          ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w cρ.1 cρ.2))) =
      fun cρ : Coins F p q sh × Chals F p q sh =>
        test cρ.2 (M02.history cρ.2 (M02.psi b cs x cρ.2
          (M02.canon cρ.2 (M02.obsOf (P00.prover b cs) x w cρ.1 cρ.2)))) := by
    funext cρ
    rw [honest_history_eq cs b hadm x w cρ.1 cρ.2 hsat]
  rw [hL]
  exact Generic.prob_joint_of_fiber
    (fun ρ c => M02.canon ρ (M02.obsOf (P00.prover b cs) x w c ρ)) (fun ρ y => M02.canon ρ y)
    (fun ρ ev => M05.unif_holds b cs hadm hPAD x w ρ ev)
    (fun ρ z => test ρ (M02.history ρ (M02.psi b cs x ρ z)))

/-- **Joint law of the complete `Query.run` output** (decision bit AND answer table, jointly with
`ρ`): real and simulated runs have the same law. -/
theorem run_law (hadm : Adm p q sh) (hPAD : PADHyps b sh) (x : Fin p → F) (w : Fin q → F)
    (hsat : cs.Sat x w)
    (test : Chals F p q sh → Bool × QueryAnswers (fun _ => F) (len p q sh) (roundsOf p q sh) → Bool) :
    prob (fun cρ : Coins F p q sh × Chals F p q sh =>
        test cρ.2 ((P01.verifier b cs x cρ.2).run
          ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w cρ.1 cρ.2))) =
      prob (fun ρy : Chals F p q sh × SimCoins F (ell p q) sh =>
        test ρy.1 ((P01.verifier b cs x ρy.1).run (M02.psi b cs x ρy.1 (M02.canon ρy.1 ρy.2)))) := by
  have hrun : ∀ (ρ : Chals F p q sh) (pf : Proofs F p q sh),
      (P01.verifier b cs x ρ).run pf =
        (P01.verifier b cs x ρ).run (M02.fillOf (M02.answersOfHistory (M02.history ρ pf))) :=
    fun ρ pf => M02.run_history _ (P01.reads_holds b cs) x ρ pf
  have hL : (fun cρ : Coins F p q sh × Chals F p q sh =>
        test cρ.2 ((P01.verifier b cs x cρ.2).run
          ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w cρ.1 cρ.2))) =
      fun cρ : Coins F p q sh × Chals F p q sh =>
        test cρ.2 ((P01.verifier b cs x cρ.2).run (M02.fillOf (M02.answersOfHistory
          (M02.history cρ.2 ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w cρ.1 cρ.2))))) :=
    funext fun cρ => congrArg (test cρ.2) (hrun cρ.2 _)
  have hR : (fun ρy : Chals F p q sh × SimCoins F (ell p q) sh =>
        test ρy.1 ((P01.verifier b cs x ρy.1).run (M02.psi b cs x ρy.1 (M02.canon ρy.1 ρy.2)))) =
      fun ρy : Chals F p q sh × SimCoins F (ell p q) sh =>
        test ρy.1 ((P01.verifier b cs x ρy.1).run (M02.fillOf (M02.answersOfHistory
          (M02.history ρy.1 (M02.psi b cs x ρy.1 (M02.canon ρy.1 ρy.2)))))) :=
    funext fun ρy => congrArg (test ρy.1) (hrun ρy.1 _)
  rw [hL, hR]
  exact history_law cs b hadm hPAD x w hsat
    (fun ρ H => test ρ ((P01.verifier b cs x ρ).run (M02.fillOf (M02.answersOfHistory H))))

/-- **Tests of `View` pull back along the history projection**: the frozen equality, derived
from the full-history law through `real_projection` / `sim_projection`. -/
theorem view_law_of_history (hadm : Adm p q sh) (hPAD : PADHyps b sh) (x : Fin p → F)
    (w : Fin q → F) (hsat : cs.Sat x w)
    (test : View (Fin p → F) (fun _ => F) (len p q sh) (Rand F p q sh) (roundsOf p q sh) → Bool) :
    prob (fun cρ : Coins F p q sh × Chals F p q sh =>
        test ((mkIOP (P00.prover b cs) (P01.verifier b cs)).view x w cρ.1 cρ.2)) =
      prob (fun ρy : Chals F p q sh × SimCoins F (ell p q) sh =>
        test (M03.simOf (P01.verifier b cs) (M02.psi b cs) M02.canon x ρy)) := by
  have hR : ∀ cρ : Coins F p q sh × Chals F p q sh,
      (mkIOP (P00.prover b cs) (P01.verifier b cs)).view x w cρ.1 cρ.2 =
        M02.projectView (P01.verifier b cs) x cρ.2 (M02.answersOfHistory (M02.history cρ.2
          ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w cρ.1 cρ.2))) :=
    fun cρ => real_projection cs b x w cρ.1 cρ.2
  have hS : ∀ ρy : Chals F p q sh × SimCoins F (ell p q) sh,
      M03.simOf (P01.verifier b cs) (M02.psi b cs) M02.canon x ρy =
        M02.projectView (P01.verifier b cs) x ρy.1
          (M02.answersOfHistory (M02.history ρy.1 (M02.psi b cs x ρy.1 (M02.canon ρy.1 ρy.2)))) :=
    fun ρy => sim_projection cs b x ρy.1 ρy.2
  simp only [hR, hS]
  exact history_law cs b hadm hPAD x w hsat
    (fun ρ H => test (M02.projectView (P01.verifier b cs) x ρ (M02.answersOfHistory H)))

end Laws

/-! ## 5. The frozen target at the integrated slots, and its instantiations -/

section Target
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}

/-- **M07 (frozen `G06R2.M07.Target`, rev 6)** at the integrated slots `P00.prover b cs`,
`P01.verifier b cs`, `M02.psi b cs`, `M02.canon`, for every characteristic-two finite field,
constraint system, code family and shape. Under `Adm` and `PADHyps`, for every satisfying `(x, w)`
and EVERY test of the whole `View`, the real law equals the simulator's law exactly (`ζ = 0`).
Direct route: P04 `view_eq_simOf`, then M05 `unif_holds` fibrewise in `ρ`. -/
theorem target (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) :
    G06R2.M07.Target (sh := sh) cs b (P00.prover b cs) (P01.verifier b cs) (M02.psi b cs)
      M02.canon := by
  intro hadm hPAD x w hsat test
  have hL : (fun cρ : Coins F p q sh × Chals F p q sh =>
        test ((mkIOP (P00.prover b cs) (P01.verifier b cs)).view x w cρ.1 cρ.2)) =
      fun cρ : Coins F p q sh × Chals F p q sh =>
        test (M03.simOf (P01.verifier b cs) (M02.psi b cs) M02.canon x
          (cρ.2, M02.obsOf (P00.prover b cs) x w cρ.1 cρ.2)) := by
    funext cρ
    rw [P04.view_eq_simOf cs b hadm x w cρ.1 cρ.2 hsat]
  rw [hL]
  exact Generic.prob_joint_of_fiber
    (fun ρ c => M02.canon ρ (M02.obsOf (P00.prover b cs) x w c ρ)) (fun ρ y => M02.canon ρ y)
    (fun ρ ev => M05.unif_holds b cs hadm hPAD x w ρ ev)
    (fun ρ z => test (x, ρ, ((P01.verifier b cs x ρ).run (M02.psi b cs x ρ z)).2))

/-- **M07 at the H00/M08 instantiation** `(idx.denote, P.code, P.shape)` -/
theorem target_params (P : Params F p q) (idx : SparseIndex F p q) :
    G06R2.M07.Target (sh := P.shape) idx.denote P.code (P00.prover P.code idx.denote)
      (P01.verifier P.code idx.denote) (M02.psi P.code idx.denote) M02.canon :=
  target idx.denote P.code

/-- **`Adm` discharged by `P.adm`**: the only premises left are `PADHyps` (producer C08 / RS) and
`Sat` (the HVZK quantifier) -/
theorem law_params (P : Params F p q) (idx : SparseIndex F p q) (hPAD : PADHyps P.code P.shape)
    (x : Fin p → F) (w : Fin q → F) (hsat : idx.denote.Sat x w)
    (test : View (Fin p → F) (fun _ => F) (len p q P.shape) (Rand F p q P.shape)
      (roundsOf p q P.shape) → Bool) :
    prob (fun cρ : Coins F p q P.shape × Chals F p q P.shape =>
        test ((mkIOP (P00.prover P.code idx.denote) (P01.verifier P.code idx.denote)).view
          x w cρ.1 cρ.2)) =
      prob (fun ρy : Chals F p q P.shape × SimCoins F (ell p q) P.shape =>
        test (M03.simOf (P01.verifier P.code idx.denote) (M02.psi P.code idx.denote) M02.canon
          x ρy)) :=
  target_params P idx P.adm hPAD x w hsat test

/-- **RS bundles, premise-free** (`Adm` from `P.adm`, `PADHyps` from C08 `rsParams_padHyps`): the
frozen target at the RS code `rsFam P.field.β = P.toParams.code` with both premises discharged -/
theorem law_rs (P : RSParams F p q) (idx : SparseIndex F p q) (x : Fin p → F) (w : Fin q → F)
    (hsat : idx.denote.Sat x w)
    (test : View (Fin p → F) (fun _ => F) (len p q P.shape) (Rand F p q P.shape)
      (roundsOf p q P.shape) → Bool) :
    prob (fun cρ : Coins F p q P.shape × Chals F p q P.shape =>
        test ((mkIOP (P00.prover (rsFam P.field.β) idx.denote)
          (P01.verifier (rsFam P.field.β) idx.denote)).view x w cρ.1 cρ.2)) =
      prob (fun ρy : Chals F p q P.shape × SimCoins F (ell p q) P.shape =>
        test (M03.simOf (P01.verifier (rsFam P.field.β) idx.denote)
          (M02.psi (rsFam P.field.β) idx.denote) M02.canon x ρy)) :=
  target (sh := P.shape) idx.denote (rsFam P.field.β) P.adm (C08.rsParams_padHyps P) x w hsat test

/-- the RS instance through `RSParams.toParams` (the `Params` the H00/M08 layer receives) -/
theorem law_rs_toParams (P : RSParams F p q) (idx : SparseIndex F p q) (x : Fin p → F)
    (w : Fin q → F) (hsat : idx.denote.Sat x w)
    (test : View (Fin p → F) (fun _ => F) (len p q P.toParams.shape) (Rand F p q P.toParams.shape)
      (roundsOf p q P.toParams.shape) → Bool) :
    prob (fun cρ : Coins F p q P.toParams.shape × Chals F p q P.toParams.shape =>
        test ((mkIOP (P00.prover P.toParams.code idx.denote)
          (P01.verifier P.toParams.code idx.denote)).view x w cρ.1 cρ.2)) =
      prob (fun ρy : Chals F p q P.toParams.shape × SimCoins F (ell p q) P.toParams.shape =>
        test (M03.simOf (P01.verifier P.toParams.code idx.denote)
          (M02.psi P.toParams.code idx.denote) M02.canon x ρy)) :=
  law_params P.toParams idx (C08.rsParams_padHyps P) x w hsat test

end Target

end Zook.Char2.Capstone.M07
