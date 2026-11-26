import Zook.Char2.Capstone.TargetsRev2

/-!
# C04: the query sampling law (with replacement, INV-6)

Proves the FROZEN target `G06R2.C04.Target F = queryLaw ∧ zetaLaw F ∧ termCoord`
(`Zook.Char2/Capstone/TargetsRev2.lean`) for every finite field `F` and every block length `n : ℕ+`.

Coin space. A query phase samples `Q : QueryTuple t n = Fin t → Fin n` uniformly, i.e. `t`
INDEPENDENT uniform positions WITH replacement: ordered tuples, repeated positions allowed and
counted (`card_queryTuple : |QueryTuple t n| = n ^ t`, not `n!/(n-t)!`). Sampling without
replacement is a different coin space and is NOT used anywhere here. The switch round samples
`(Q, ζ) : QueryTuple t n × (Fin t → F)` uniformly (independent product), the terminal round
`(Q, Q₂) : QueryTuple t n × QueryTuple t₂ n₂`. All of these are finite and nonempty
(`InterfacesRev2` instances; `t = 0` gives the one-point space and probability `1 = (·)^0`).

Results (namespace `Zook.Char2.Capstone.C04`):

* `card_filter_forall_mem`, `card_filter_forall_mem_pi` — exact counts `|D|^t`, `∏ |D i|`;
* `prob_forall_mem` (= `queryLaw`): `Pr_Q[∀ i, Q i ∈ D] = (|D|/n)^t` EXACTLY, for every
  `D` (empty `D`: `0^t`, which is `1` at `t = 0`); `prob_forall_mem_le`: `|D| ≤ A ⇒ ≤ (A/n)^t`;
  `prob_forall_mem_pi`: per-coordinate sets `D i`, `∏ |D i| / n^t`;
* two-vector adapter `prob_pass_two` / `prob_pass_two_le`: ONE query tuple shared by two words;
  the joint pass event `∀ i, P₁ (Q i) ∧ P₂ (Q i)` has probability `(|{x | P₁ x ∧ P₂ x}|/n)^t`
  (exact: the correlation through the shared tuple is retained, NOT the product of the two
  marginals), hence `≤ min((|P₁|/n)^t, (|P₂|/n)^t)`;
* `card_affine_fiber`, `prob_affine_eq_inv`: for a coefficient vector with a nonzero entry,
  `Pr_ζ[a + Σ ζ_i c_i = 0] = 1/|F|` exactly (uniform `ζ`; zero challenges counted);
* `prob_zeta_eq` (exact switch value): with `Z = {x | r x = 0}`, `p = (|Z|/n)^t`,
  `Pr_{(Q,ζ)}[a + Σ ζ_i r(Q_i) = 0] = p·([a = 0] − 1/|F|) + 1/|F|`; repeated positions `Q_i = Q_j`
  are kept (they contribute `(ζ_i + ζ_j) r(Q_i)`), and `zetaLaw` follows by monotonicity;
* `prob_prod_fst`, `prob_prod_snd` (product marginals over a nonempty second/first factor),
  `termCoord`;
* contract lift `condProb_queryTuple_le`: I01's `condProb_triple_queries_le` at the query coin
  space `Fin t → Fin n` (prior coins `T`, extractor coins `E`, bad sets fixed by the prefix):
  `Pr[event | cond] ≤ (b/n)^t`;
* `target : ∀ F, G06R2.C04.Target F`.

Reuse: Mathlib (`Fintype.piFinset`, `AddMonoidHom.card_fiber_eq_of_mem_range`,
`Finset.card_eq_sum_card_fiberwise`); integrated I01 (`FiberConditioning.card_filter_prod_eq_sum`,
`condProb_triple_queries_le`) and I00 (`prob_decide`). Pinned z-lean (`d6202f1`) has no query
law over `IOPContract.prob`; the staged z-lean `seedProb_comp_surjective_addHom` (branch
`z-tech/generic-probability`, not pinned) is the `seedProb` analogue of `card_affine_fiber` and
is not importable here, so the Mathlib fiber lemma is used directly. Nothing new is staged.
-/

namespace Zook.Char2.Capstone.C04

open IOPContract Finset Zook.Char2.Bsm2
open scoped BigOperators

/-! ## 1. Generic product counting -/

section Generic

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Per-coordinate sets: `#{Q | ∀ i, Q i ∈ D i} = ∏ |D i|`. -/
theorem card_filter_forall_mem_pi (D : ι → Finset α)
    [DecidablePred fun Q : ι → α => ∀ i, Q i ∈ D i] :
    (univ.filter fun Q : ι → α => ∀ i, Q i ∈ D i).card = ∏ i, (D i).card := by
  rw [← Fintype.card_piFinset D]
  congr 1
  ext Q
  simp [Fintype.mem_piFinset]

/-- One set for every coordinate: `#{Q | ∀ i, Q i ∈ D} = |D| ^ |ι|`. -/
theorem card_filter_forall_mem (D : Finset α) [DecidablePred fun Q : ι → α => ∀ i, Q i ∈ D] :
    (univ.filter fun Q : ι → α => ∀ i, Q i ∈ D).card = D.card ^ Fintype.card ι := by
  rw [← card_univ (α := ι), ← prod_const, ← Fintype.card_piFinset (fun _ : ι => D)]
  congr 1
  ext Q
  simp [Fintype.mem_piFinset]

/-- Product averaging: `Pr_{(a,b)}[e a b] = (Σ_a Pr_b[e a b]) / |A|` (no nonemptiness needed). -/
theorem prob_prod_eq_sum_div {A B : Type} [Fintype A] [Fintype B] (e : A → B → Bool) :
    prob (fun ω : A × B => e ω.1 ω.2) = (∑ a, prob (e a)) / Fintype.card A := by
  unfold prob
  rw [I01.FiberConditioning.card_filter_prod_eq_sum (fun a b => e a b = true), Nat.cast_sum,
    ← sum_div, Fintype.card_prod, Nat.cast_mul, div_div, mul_comm]

/-- Marginal of the first factor (the second factor nonempty). -/
theorem prob_prod_fst {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (e : A → Bool) :
    prob (fun ω : A × B => e ω.1) = prob e := by
  unfold prob
  have h : (univ.filter fun ω : A × B => e ω.1 = true) =
      (univ.filter fun a => e a = true) ×ˢ (univ : Finset B) := by
    ext ω; simp
  rw [h, card_product, card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Marginal of the second factor (the first factor nonempty). -/
theorem prob_prod_snd {A B : Type} [Fintype A] [Fintype B] [Nonempty A] (e : B → Bool) :
    prob (fun ω : A × B => e ω.2) = prob e := by
  unfold prob
  have h : (univ.filter fun ω : A × B => e ω.2 = true) =
      (univ : Finset A) ×ˢ (univ.filter fun b => e b = true) := by
    ext ω; simp
  rw [h, card_product, card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- `prob` of a constant event over a nonempty space. -/
theorem prob_const {Ω : Type} [Fintype Ω] [Nonempty Ω] (b : Bool) :
    prob (fun _ : Ω => b) = if b then 1 else 0 := by
  cases b
  · exact (I00.prob_eq_zero_iff _).mpr fun _ => rfl
  · exact (I00.prob_eq_one_iff _).mpr fun _ => rfl

end Generic

/-! ## 2. Uniform affine forms in fresh field challenges -/

section Affine

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]

/-- `ζ ↦ Σ ζ_i c_i` as an additive hom. -/
def linForm (c : ι → F) : (ι → F) →+ F where
  toFun ζ := ∑ i, ζ i * c i
  map_zero' := by simp
  map_add' x y := by simp [add_mul, sum_add_distrib]

omit [DecidableEq ι] [Fintype F] [DecidableEq F] in
theorem linForm_apply (c : ι → F) (ζ : ι → F) : linForm c ζ = ∑ i, ζ i * c i := rfl

omit [Fintype F] [DecidableEq F] in
theorem linForm_surjective (c : ι → F) {i₀ : ι} (h : c i₀ ≠ 0) :
    Function.Surjective (linForm c) := fun v => by
  refine ⟨Pi.single i₀ (v / c i₀), ?_⟩
  rw [linForm_apply, sum_eq_single i₀ (fun i _ hi => by simp [hi])
    (fun h' => absurd (mem_univ _) h'), Pi.single_eq_same, div_mul_cancel₀ _ h]

/-- Exact count: a nonzero coefficient makes `a + Σ ζ_i c_i` uniform, so
`|F| · #{ζ | a + Σ ζ_i c_i = 0} = |F| ^ |ι|`. -/
theorem card_affine_fiber (a : F) (c : ι → F) {i₀ : ι} (h : c i₀ ≠ 0) :
    Fintype.card F * (univ.filter fun ζ : ι → F => a + ∑ i, ζ i * c i = 0).card =
      Fintype.card F ^ Fintype.card ι := by
  have hs := linForm_surjective c h
  have hfib : ∀ v : F, (univ.filter fun ζ : ι → F => linForm c ζ = v).card =
      (univ.filter fun ζ : ι → F => linForm c ζ = -a).card := fun v =>
    AddMonoidHom.card_fiber_eq_of_mem_range (linForm c) (hs v) (hs (-a))
  have htot : Fintype.card (ι → F) =
      ∑ v : F, (univ.filter fun ζ : ι → F => linForm c ζ = v).card :=
    card_eq_sum_card_fiberwise (s := univ) (t := univ) fun _ _ => mem_univ _
  have hev : (univ.filter fun ζ : ι → F => a + ∑ i, ζ i * c i = 0) =
      univ.filter fun ζ : ι → F => linForm c ζ = -a :=
    filter_congr fun ζ _ => by
      rw [linForm_apply]
      constructor <;> intro h' <;> linear_combination h'
  rw [hev, ← Fintype.card_fun, htot, sum_congr rfl fun v _ => hfib v, sum_const, card_univ,
    smul_eq_mul]

/-- `Pr_ζ[a + Σ ζ_i c_i = 0] = 1/|F|` whenever some coefficient is nonzero. -/
theorem prob_affine_eq_inv (a : F) (c : ι → F) {i₀ : ι} (h : c i₀ ≠ 0) :
    prob (fun ζ : ι → F => decide (a + ∑ i, ζ i * c i = 0)) = 1 / (Fintype.card F : ℚ) := by
  rw [I00.prob_decide, Fintype.card_fun]
  have hq : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_eq_div_iff (by simp [hq]) hq, one_mul, mul_comm]
  exact_mod_cast card_affine_fiber a c h

end Affine

/-! ## 3. The query law (with replacement) -/

section Queries

/-- With replacement: `n ^ t` ordered tuples, repeats included. -/
theorem card_queryTuple (t : ℕ) (n : ℕ+) : Fintype.card (QueryTuple t n) = (n : ℕ) ^ t := by
  simp [QueryTuple]

/-- **queryLaw**: `Pr_Q[∀ i, Q i ∈ D] = (|D|/n)^t` exactly. -/
theorem prob_forall_mem (t : ℕ) (n : ℕ+) (D : Finset (Fin n)) :
    prob (fun Q : QueryTuple t n => decide (∀ i, Q i ∈ D)) = ((D.card : ℚ) / (n : ℕ)) ^ t := by
  rw [I00.prob_decide, card_filter_forall_mem, card_queryTuple, Fintype.card_fin, div_pow]
  push_cast; rfl

/-- Per-coordinate bad sets: `Pr_Q[∀ i, Q i ∈ D i] = ∏ |D i| / n^t`. -/
theorem prob_forall_mem_pi (t : ℕ) (n : ℕ+) (D : Fin t → Finset (Fin n)) :
    prob (fun Q : QueryTuple t n => decide (∀ i, Q i ∈ D i)) =
      (∏ i, ((D i).card : ℚ)) / ((n : ℕ) : ℚ) ^ t := by
  rw [I00.prob_decide, card_filter_forall_mem_pi, card_queryTuple]
  push_cast; rfl

/-- A bad set of at most `A` positions: `Pr_Q[∀ i, Q i ∈ D] ≤ (A/n)^t`. -/
theorem prob_forall_mem_le (t : ℕ) (n : ℕ+) (D : Finset (Fin n)) {A : ℕ} (hD : D.card ≤ A) :
    prob (fun Q : QueryTuple t n => decide (∀ i, Q i ∈ D)) ≤ ((A : ℚ) / (n : ℕ)) ^ t := by
  rw [prob_forall_mem]
  gcongr

/-- **Two-vector adapter.** One query tuple shared by two words: the joint pass event has
probability `(|{x | P₁ x ∧ P₂ x}|/n)^t` exactly (correlation retained). -/
theorem prob_pass_two (t : ℕ) (n : ℕ+) (P₁ P₂ : Fin n → Prop) [DecidablePred P₁]
    [DecidablePred P₂] :
    prob (fun Q : QueryTuple t n => decide (∀ i, P₁ (Q i) ∧ P₂ (Q i))) =
      (((univ.filter fun x => P₁ x ∧ P₂ x).card : ℚ) / (n : ℕ)) ^ t := by
  rw [← prob_forall_mem]
  congr 1
  funext Q
  simp

/-- Two-vector adapter bound: each word's agreement count bounds the shared pass event. -/
theorem prob_pass_two_le (t : ℕ) (n : ℕ+) (P₁ P₂ : Fin n → Prop) [DecidablePred P₁]
    [DecidablePred P₂] :
    prob (fun Q : QueryTuple t n => decide (∀ i, P₁ (Q i) ∧ P₂ (Q i))) ≤
      min ((((univ.filter P₁).card : ℚ) / (n : ℕ)) ^ t)
        ((((univ.filter P₂).card : ℚ) / (n : ℕ)) ^ t) := by
  rw [prob_pass_two]
  refine le_min ?_ ?_ <;> gcongr <;> tauto

/-- The pairwise-agreement form of the two-vector adapter: words `w₁, w₂` checked against
`v₁, v₂` at the SAME positions. -/
theorem prob_pass_words {β γ : Type} [DecidableEq β] [DecidableEq γ] (t : ℕ) (n : ℕ+)
    (w₁ v₁ : Fin n → β) (w₂ v₂ : Fin n → γ) :
    prob (fun Q : QueryTuple t n => decide (∀ i, w₁ (Q i) = v₁ (Q i) ∧ w₂ (Q i) = v₂ (Q i))) =
      (((univ.filter fun x => w₁ x = v₁ x ∧ w₂ x = v₂ x).card : ℚ) / (n : ℕ)) ^ t :=
  prob_pass_two t n (fun x => w₁ x = v₁ x) (fun x => w₂ x = v₂ x)

/-- **Lift (I01).** The query coin space `Fin t → Fin n` inside the contract's
`T × R × E` (prior coins, fresh queries, extractor coins): bad sets `B` of size `≤ b` fixed by the
prefix give `Pr[event | cond] ≤ (b/n)^t`. -/
theorem condProb_queryTuple_le {T E Prefix : Type} [Fintype T] [Fintype E] (t : ℕ) (n : ℕ+)
    (history : T → Prefix) (B : Prefix → E → Fin t → Finset (Fin n)) (b : ℕ)
    (cond : T → E → Bool) (event : T → QueryTuple t n → E → Bool)
    (hB : ∀ τ e, cond τ e = true → ∀ i, (B (history τ) e i).card ≤ b)
    (hit : ∀ τ Q e, cond τ e = true → event τ Q e = true → ∀ i, Q i ∈ B (history τ) e i) :
    condProb (Ω := T × QueryTuple t n × E) (fun ω => event ω.1 ω.2.1 ω.2.2)
      (fun ω => cond ω.1 ω.2.2) ≤ ((b : ℚ) / (n : ℕ)) ^ t := by
  have h := I01.condProb_triple_queries_le (ι := Fin t) (R₀ := Fin n) history B b cond event hB hit
  simpa only [Fintype.card_fin] using h

end Queries

/-! ## 4. The switch law (queries × fresh linear challenges) -/

section Zeta

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Fixed queries, fresh `ζ`: the fiber probability. -/
theorem prob_zeta_fiber {t : ℕ} {n : ℕ+} (a : F) (r : Fin n → F) (Q : QueryTuple t n) :
    prob (fun ζ : Fin t → F => decide (a + ∑ i, ζ i * r (Q i) = 0)) =
      if ∀ i, Q i ∈ univ.filter (fun x => r x = 0) then (if a = 0 then 1 else 0)
      else 1 / (Fintype.card F : ℚ) := by
  split_ifs with hQ ha
  · have : (fun ζ : Fin t → F => decide (a + ∑ i, ζ i * r (Q i) = 0)) = fun _ => true := by
      funext ζ
      have : ∀ i, r (Q i) = 0 := fun i => by simpa using hQ i
      simp [this, ha]
    rw [this, prob_const]; rfl
  · have : (fun ζ : Fin t → F => decide (a + ∑ i, ζ i * r (Q i) = 0)) = fun _ => false := by
      funext ζ
      have : ∀ i, r (Q i) = 0 := fun i => by simpa using hQ i
      simp [this, ha]
    rw [this, prob_const]; rfl
  · push Not at hQ
    obtain ⟨i₀, hi₀⟩ := hQ
    exact prob_affine_eq_inv a (fun i => r (Q i)) (i₀ := i₀) (by simpa using hi₀)

/-- **Exact switch value.** With `Z = {x | r x = 0}` and `p = (|Z|/n)^t`:
`Pr_{(Q,ζ)}[a + Σ ζ_i r(Q_i) = 0] = p · ([a = 0] − 1/|F|) + 1/|F|`. -/
theorem prob_zeta_eq (t : ℕ) (n : ℕ+) (a : F) (r : Fin n → F) :
    prob (fun ω : QueryTuple t n × (Fin t → F) => decide (a + ∑ i, ω.2 i * r (ω.1 i) = 0)) =
      ((((univ.filter fun x => r x = 0).card : ℚ) / (n : ℕ)) ^ t) *
          ((if a = 0 then 1 else 0) - 1 / (Fintype.card F : ℚ)) + 1 / (Fintype.card F : ℚ) := by
  set Z := univ.filter fun x => r x = 0
  set d : ℚ := (if a = 0 then 1 else 0) - 1 / (Fintype.card F : ℚ)
  refine (prob_prod_eq_sum_div (A := QueryTuple t n) (B := Fin t → F)
    (fun Q ζ => decide (a + ∑ i, ζ i * r (Q i) = 0))).trans ?_
  have hfib : ∀ Q : QueryTuple t n,
      prob (fun ζ : Fin t → F => decide (a + ∑ i, ζ i * r (Q i) = 0)) =
        1 / (Fintype.card F : ℚ) + if ∀ i, Q i ∈ Z then d else 0 := fun Q => by
    rw [prob_zeta_fiber]
    split_ifs <;> simp [d, *]
  simp only [hfib]
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul,
    card_filter_forall_mem, card_queryTuple, Fintype.card_fin]
  have hn : ((n : ℕ) : ℚ) ^ t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr n.ne_zero)
  push_cast
  rw [div_pow]
  field_simp
  ring

/-- **zetaLaw** at a fixed `(t, n, a, r)`. -/
theorem prob_zeta_le (t : ℕ) (n : ℕ+) (a : F) (r : Fin n → F) (A : ℕ)
    (hA : (univ.filter fun x => r x = 0).card ≤ A) :
    prob (fun ω : QueryTuple t n × (Fin t → F) => decide (a + ∑ i, ω.2 i * r (ω.1 i) = 0)) ≤
      ((A : ℚ) / (n : ℕ)) ^ t * (1 - 1 / (Fintype.card F : ℚ)) + 1 / (Fintype.card F : ℚ) := by
  rw [prob_zeta_eq]
  have hq1 : (1 : ℚ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hinv : 1 / (Fintype.card F : ℚ) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hq1
  have hp0 : 0 ≤ (((univ.filter fun x => r x = 0).card : ℚ) / (n : ℕ)) ^ t := by positivity
  have hpA : (((univ.filter fun x => r x = 0).card : ℚ) / (n : ℕ)) ^ t ≤ ((A : ℚ) / (n : ℕ)) ^ t := by
    gcongr
  have hind : ((if a = 0 then 1 else 0 : ℚ)) ≤ 1 := by split_ifs <;> norm_num
  gcongr ?_ + _
  calc _ ≤ (((univ.filter fun x => r x = 0).card : ℚ) / (n : ℕ)) ^ t * (1 - 1 / (Fintype.card F : ℚ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hp0
    _ ≤ _ := mul_le_mul_of_nonneg_right hpA (by linarith)

end Zeta

/-! ## 5. The frozen target -/

theorem queryLaw : G06R2.C04.queryLaw := fun t n D => prob_forall_mem t n D

theorem zetaLaw (F : Type) [Field F] [Fintype F] [DecidableEq F] : G06R2.C04.zetaLaw F :=
  fun t n a r A hA => prob_zeta_le t n a r A hA

theorem termCoord : G06R2.C04.termCoord := fun t n t2 n2 D D2 =>
  ⟨(prob_prod_fst (B := QueryTuple t2 n2) (fun Q : QueryTuple t n => decide (∀ i, Q i ∈ D))).trans
      (prob_forall_mem t n D),
   (prob_prod_snd (A := QueryTuple t n) (fun Q : QueryTuple t2 n2 => decide (∀ i, Q i ∈ D2))).trans
      (prob_forall_mem t2 n2 D2)⟩

theorem target (F : Type) [Field F] [Fintype F] [DecidableEq F] : G06R2.C04.Target F :=
  ⟨queryLaw, zetaLaw F, termCoord⟩

end Zook.Char2.Capstone.C04
