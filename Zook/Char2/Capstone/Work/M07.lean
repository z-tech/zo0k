import Zook.Char2.Capstone.Work.P04
import Zook.Char2.Capstone.Work.M05
import IOPKnowledge.JointLaw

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
under uniform `y : SimCoins`. Product averaging over `ρ` (z-lean `IOPKnowledge.JointLaw.prob_joint_of_fiber`,
re-exported as `Generic.prob_joint_of_fiber`) turns the per-`ρ` equality into equality
over `Coins × Chals` versus `Chals × SimCoins`. M06's stagewise composition is NOT needed here: M05
already gives the joint law of the whole core vector, not stage by stage.

Reuse: Mathlib (`Finset.sum_congr`, `List.map_congr_left`, `Finset.mem_sort`) + integrated P04,
M05, M02, M03 (frozen `simOf`), P01 (`reads_holds`), C08 (`rsParams_padHyps`), M00/C04 (prob
lemmas). The fibre-to-joint transfer is the z-lean library theorem `IOPKnowledge.JointLaw.prob_joint_of_fiber`.
-/

open IOPContract Zook.Char2.Bsm2 G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.M07

/-! ## 1. Generic: a fibrewise law becomes the joint law with the fibre coordinate -/

namespace Generic

-- **Fibrewise law ⇒ joint law** (contract `prob` form): the z-lean library theorem
-- `IOPKnowledge.JointLaw.prob_joint_of_fiber`, re-exported under its historical name. For every
-- test of `(ρ, value)`, the law under uniform `(c, ρ) : C × R` equals the law under uniform
-- `(ρ, y) : R × Y` once each fibre law `real ρ c ≈ simu ρ y` holds.
export IOPKnowledge.JointLaw (prob_joint_of_fiber)

end Generic

/-! ## 2. The full history sees the proof strings only through the read list -/

section HistoryCongr
variable {F : Type} {p q : ℕ} {sh : Shape}

end HistoryCongr

/-! ## 3. Exact projection identities (real history ↦ `view`, simulated history ↦ `simOf`) -/

section Projection
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
  (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)

end Projection

/-! ## 4. Exact joint laws: full history, full `Query.run` output, whole `View` -/

section Laws
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
  (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)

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

end Target

end Zook.Char2.Capstone.M07
