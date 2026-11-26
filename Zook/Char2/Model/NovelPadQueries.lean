import Zook.Char2.Model.NovelPadPrivacy

/-! # Novel-basis padding with repeated raw query positions

Rust samples query indices with replacement. A raw query tuple therefore need
not be injective, and its answers cannot be uniform on the full vector space:
repeated positions have repeated answers. We prove the correct statement:
adding any fixed source evaluation function leaves the joint answer-vector
distribution unchanged. Interpolation is performed on the finite set of unique
points, then the result is evaluated on the original tuple including repeats.
The query tuple here is fixed; adaptive query selection belongs to the later
complete-view simulation argument.
-/
namespace Zook.Char2.Model.NovelPadQueries
open LinearCodes.NovelBasis Polynomial
open scoped BigOperators
variable {F : Type} [Field F]

/-- Any source evaluated on a raw tuple has a high-pad preimage if the number
of raw queries is at most the number of pads. Duplicate points require no extra
rank and impose no inconsistent target values because source is a function. -/
theorem raw_source_in_range (beta : ℕ → F) (k r L p q : ℕ)
    (hqp : q ≤ p) (hp : p ≤ 2^r) (hpk : p ≤ 2^k)
    (normalizers : ∀ j < k, (Wpoly beta j).eval (beta j) ≠ 0)
    (points : Fin q → F)
    (factor : ∀ x, (basis beta k (2^r*L)).eval (points x) ≠ 0)
    (source : F → F) :
    ∃ coins : Fin p → F,
      NovelPadPrivacy.highPadHom beta k r L p q points coins = fun x => source (points x) := by
  classical
  let nodes := Finset.univ.image points
  let values := fun x => source x / (basis beta k (2^r*L)).eval x
  let polynomial := Lagrange.interpolate nodes id values
  have hinj : Set.InjOn (id : F → F) nodes := Function.injective_id.injOn
  have hcard : nodes.card ≤ p := by
    apply le_trans (Finset.card_image_le)
    simpa using hqp
  have hdegree : polynomial.degree < p :=
    lt_of_lt_of_le (Lagrange.degree_interpolate_lt values hinj) (by exact_mod_cast hcard)
  obtain ⟨coins, hcoins⟩ := exists_prefix_coefficients beta k p hpk normalizers
    polynomial hdegree
  refine ⟨coins, ?_⟩
  funext x
  change (∑ j : Fin p, coins j * (basis beta k (2^r*L+j.val)).eval (points x)) = _
  rw [Pad.pad_eval_factor beta k r L p hp]
  have hlower : (∑ j : Fin p, coins j * (basis beta k j.val).eval (points x)) =
      values (points x) := by
    calc _ = (∑ j : Fin p, C (coins j) * basis beta k j.val).eval (points x) := by
          simp [Polynomial.eval_finsetSum]
      _ = polynomial.eval (points x) := congrArg (fun f : F[X] => f.eval (points x)) hcoins
      _ = values (points x) := Lagrange.eval_interpolate_at_node values hinj
          (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
  rw [hlower]
  exact mul_div_cancel₀ _ (factor x)

/-- Correct joint distribution statement for repeated raw queries: hidden
source evaluations change neither the full answer-vector distribution nor any
Boolean event of that vector. No injectivity hypothesis occurs. -/
theorem raw_queries_source_independent [Fintype F]
    (beta : ℕ → F) (k r L p q : ℕ)
    (hqp : q ≤ p) (hp : p ≤ 2^r) (hpk : p ≤ 2^k)
    (normalizers : ∀ j < k, (Wpoly beta j).eval (beta j) ≠ 0)
    (points : Fin q → F)
    (factor : ∀ x, (basis beta k (2^r*L)).eval (points x) ≠ 0)
    (source : F → F) (event : (Fin q → F) → Bool) :
    IOPContract.prob (fun coins => event
      (NovelPadPrivacy.highPadHom beta k r L p q points coins + fun x => source (points x))) =
    IOPContract.prob (fun coins => event
      (NovelPadPrivacy.highPadHom beta k r L p q points coins)) := by
  obtain ⟨shift,hshift⟩ := raw_source_in_range beta k r L p q hqp hp hpk
    normalizers points factor source
  simpa only [map_add, hshift] using PadPrivacy.prob_bijective
    (fun coins : Fin p → F => coins + shift) (Equiv.addRight shift).bijective
    (fun coins => event (NovelPadPrivacy.highPadHom beta k r L p q points coins))

/-- Two arbitrary sources give identical distributions on the entire raw query
answer tuple, including its repeated coordinates. -/
theorem raw_queries_sources_identical [Fintype F]
    (beta : ℕ → F) (k r L p q : ℕ)
    (hqp : q ≤ p) (hp : p ≤ 2^r) (hpk : p ≤ 2^k)
    (normalizers : ∀ j < k, (Wpoly beta j).eval (beta j) ≠ 0)
    (points : Fin q → F)
    (factor : ∀ x, (basis beta k (2^r*L)).eval (points x) ≠ 0)
    (source₁ source₂ : F → F) (event : (Fin q → F) → Bool) :
    IOPContract.prob (fun coins => event
      (NovelPadPrivacy.highPadHom beta k r L p q points coins + fun x => source₁ (points x))) =
    IOPContract.prob (fun coins => event
      (NovelPadPrivacy.highPadHom beta k r L p q points coins + fun x => source₂ (points x))) := by
  rw [raw_queries_source_independent beta k r L p q hqp hp hpk normalizers points factor,
      raw_queries_source_independent beta k r L p q hqp hp hpk normalizers points factor]

/-- Native affine-domain specialization, allowing the raw sampled rows to repeat.
The affine-factor theorem discharges high-factor nonvanishing for every query. -/
theorem affine_raw_queries_source_independent [Fintype F] [CharP F 2]
    (beta : ℕ → F) (N d k r L p q : ℕ)
    (hd : d ≤ N) (hk : k ≤ N+1)
    (hqp : q ≤ p) (hp : p ≤ 2^r) (hpk : p ≤ 2^k)
    (normalizers : ∀ j ≤ N, (Wpoly beta j).eval (beta j) ≠ 0)
    (rows : Fin q → Fin (2^d)) (source : F → F) (event : (Fin q → F) → Bool) :
    let points := fun x => beta N + FFT.span beta ((FFT.addressEquiv d).symm (rows x))
    IOPContract.prob (fun coins => event
      (NovelPadPrivacy.highPadHom beta k r L p q points coins + fun x => source (points x))) =
    IOPContract.prob (fun coins => event
      (NovelPadPrivacy.highPadHom beta k r L p q points coins)) := by
  dsimp only
  apply raw_queries_source_independent beta k r L p q hqp hp hpk
  · intro j hj; exact normalizers j (by omega)
  · intro x
    exact Pad.basis_eval_affine_ne_zero beta N d k (2^r*L) hd hk normalizers _

end Zook.Char2.Model.NovelPadQueries
