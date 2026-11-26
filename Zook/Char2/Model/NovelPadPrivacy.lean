import Zook.Char2.Model.PadPrivacy
import Upstreaming.NovelBasisPad
import Upstreaming.NovelBasisRank

/-! Distribution privacy of the actual novel-basis high pads. The rank,
factorization and affine nonvanishing hypotheses are discharged by the new
code theorems, rather than borrowing a monomial-padding claim. -/
namespace Zook.Char2.Model.NovelPadPrivacy
open LinearCodes.NovelBasis
open scoped BigOperators
variable {F : Type} [Field F]

noncomputable def highPadHom (beta : ℕ → F) (k r L p q : ℕ) (points : Fin q → F) :
    (Fin p → F) →+ (Fin q → F) where
  toFun coins x := ∑ j : Fin p, coins j * (basis beta k (2^r*L+j.val)).eval (points x)
  map_zero' := by ext x; simp
  map_add' a b := by
    ext x
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem highPad_surjective (beta : ℕ → F) (k r L p q : ℕ)
    (hqp : q ≤ p) (hp : p ≤ 2^r) (hpk : p ≤ 2^k)
    (normalizers : ∀ j < k, (Wpoly beta j).eval (beta j) ≠ 0)
    (points : Fin q → F) (hinj : Function.Injective points)
    (factor : ∀ x, (basis beta k (2^r*L)).eval (points x) ≠ 0) :
    Function.Surjective (highPadHom beta k r L p q points) := by
  intro values
  obtain ⟨coins,hcoins⟩ := prefix_evaluation_surjective beta k p q hqp hpk normalizers
    points hinj (fun x => values x / (basis beta k (2^r*L)).eval (points x))
  refine ⟨coins, ?_⟩
  funext x
  change (∑ j : Fin p, coins j * (basis beta k (2^r*L+j.val)).eval (points x)) = values x
  rw [Pad.pad_eval_factor beta k r L p hp]
  have hx := congrFun hcoins x
  change (∑ j : Fin p, coins j * (basis beta k j.val).eval (points x)) = _ at hx
  rw [hx]
  exact mul_div_cancel₀ _ (factor x)

/-- Arbitrary distinct queried points: the whole masked observation vector is
uniform, with any number of excess pad coefficients. -/
theorem highPad_uniform [Fintype F] (beta : ℕ → F) (k r L p q : ℕ)
    (hqp : q ≤ p) (hp : p ≤ 2^r) (hpk : p ≤ 2^k)
    (normalizers : ∀ j < k, (Wpoly beta j).eval (beta j) ≠ 0)
    (points : Fin q → F) (hinj : Function.Injective points)
    (factor : ∀ x, (basis beta k (2^r*L)).eval (points x) ≠ 0)
    (source : Fin q → F) (event : (Fin q → F) → Bool) :
    IOPContract.prob (fun coins => event (highPadHom beta k r L p q points coins + source)) =
      IOPContract.prob event :=
  PadPrivacy.prob_masked_surjective _
    (highPad_surjective beta k r L p q hqp hp hpk normalizers points hinj factor) source event

/-- The Rust affine domain supplies nonvanishing, rather than assuming it for
the high pad. Instantiate r=8 and N=64 for the implementation's block/offset.
Rows here enumerate distinct queried positions; repeated raw queries can be
reconstructed from the unique-position view and add no new information. -/
theorem affine_highPad_uniform [Fintype F] [CharP F 2]
    (beta : ℕ → F) (N d k r L p q : ℕ)
    (hd : d ≤ N) (hk : k ≤ N+1)
    (hqp : q ≤ p) (hp : p ≤ 2^r) (hpk : p ≤ 2^k)
    (normalizers : ∀ j ≤ N, (Wpoly beta j).eval (beta j) ≠ 0)
    (rows : Fin q → Fin (2^d)) (hrows : Function.Injective rows)
    (source : Fin q → F) (event : (Fin q → F) → Bool) :
    let points := fun x => beta N + FFT.span beta ((FFT.addressEquiv d).symm (rows x))
    IOPContract.prob (fun coins => event (highPadHom beta k r L p q points coins + source)) =
      IOPContract.prob event := by
  dsimp only
  apply highPad_uniform beta k r L p q hqp hp hpk
  · intro j hj; exact normalizers j (by omega)
  · exact (FFT.affine_domain_injective beta d
      (fun j hj => normalizers j (by omega)) (beta N)).comp hrows
  · intro x
    exact Pad.basis_eval_affine_ne_zero beta N d k (2^r*L) hd hk normalizers _

end Zook.Char2.Model.NovelPadPrivacy
