import Bizook.Capstone.Work.I01
import Bizook.Model.ChallengeSoundness

/-! I01 frozen-type check: each delivered theorem against its exact stated type, plus
subsumption of the existing `Bizook.Model.ChallengeSoundness` conditional lemmas. -/

open IOPContract Finset Bizook.Capstone.I01

/-! ### Generic core (identical statements in the staged z-lean `FiberConditioning`) -/

example {P R : Type} [Fintype P] [Fintype R] (bad : P → R → Prop) [∀ p r, Decidable (bad p r)] :
    (univ.filter fun z : P × R => bad z.1 z.2).card =
      ∑ p, (univ.filter fun r => bad p r).card :=
  FiberConditioning.card_filter_prod_eq_sum bad

example {P R : Type} [Fintype P] [Fintype R] (cond : P → Prop) [DecidablePred cond] :
    (univ.filter fun z : P × R => cond z.1).card =
      (univ.filter cond).card * Fintype.card R :=
  FiberConditioning.card_filter_prod_fst cond

example {P R : Type} [Fintype P] [Fintype R] (cond : P → Prop) [DecidablePred cond]
    (bad : P → R → Prop) [∀ p r, Decidable (bad p r)] :
    (univ.filter fun z : P × R => bad z.1 z.2 ∧ cond z.1).card =
      ∑ p ∈ univ.filter cond, (univ.filter fun r => bad p r).card :=
  FiberConditioning.card_filter_prod_and_fst cond bad

example {P R : Type} [Fintype P] [Fintype R] (cond : P → Prop) [DecidablePred cond]
    (bad : P → R → Prop) [∀ p r, Decidable (bad p r)] (h : ∀ p, ¬ cond p) :
    ((univ.filter fun z : P × R => bad z.1 z.2 ∧ cond z.1).card : ℚ) /
      (univ.filter fun z : P × R => cond z.1).card = 0 :=
  FiberConditioning.condRatio_eq_zero_of_mass_zero cond bad h

example {P R : Type} [Fintype P] [Fintype R] (cond : P → Prop) [DecidablePred cond]
    (bad : P → R → Prop) [∀ p r, Decidable (bad p r)] {ε : ℚ} (hε : 0 ≤ ε)
    (h : ∀ p, cond p → ((univ.filter fun r => bad p r).card : ℚ) / Fintype.card R ≤ ε) :
    ((univ.filter fun z : P × R => bad z.1 z.2 ∧ cond z.1).card : ℚ) /
      (univ.filter fun z : P × R => cond z.1).card ≤ ε :=
  FiberConditioning.condRatio_le_of_fiber cond bad hε h

example {P R : Type} [Fintype P] [Fintype R] (cond : P → Prop) [DecidablePred cond]
    (bad : P → R → Prop) [∀ p r, Decidable (bad p r)] (d : ℕ)
    (h : ∀ p, cond p → (univ.filter fun r => bad p r).card ≤ d) :
    ((univ.filter fun z : P × R => bad z.1 z.2 ∧ cond z.1).card : ℚ) /
      (univ.filter fun z : P × R => cond z.1).card ≤ (d : ℚ) / Fintype.card R :=
  FiberConditioning.condRatio_le_of_fiber_card cond bad d h

example {R F : Type} [Fintype R] [CommRing F] [IsDomain F] (embed : R → F)
    (hinj : Function.Injective embed) (p : Polynomial F) (hp : p ≠ 0) (event : R → Prop)
    [DecidablePred event] (hroot : ∀ r, event r → p.eval (embed r) = 0) :
    (univ.filter event).card ≤ p.natDegree :=
  FiberConditioning.card_fiber_le_natDegree embed hinj p hp event hroot

example {R F P : Type} [Fintype R] [CommRing F] [IsDomain F] [Fintype P] (embed : R → F)
    (hinj : Function.Injective embed) (polynomial : P → Polynomial F)
    (cond : P → Prop) [DecidablePred cond] (bad : P → R → Prop) [∀ p r, Decidable (bad p r)]
    (d : ℕ) (hne : ∀ p, cond p → polynomial p ≠ 0)
    (hdeg : ∀ p, cond p → (polynomial p).natDegree ≤ d)
    (hroot : ∀ p r, cond p → bad p r → (polynomial p).eval (embed r) = 0) :
    ((univ.filter fun z : P × R => bad z.1 z.2 ∧ cond z.1).card : ℚ) /
      (univ.filter fun z : P × R => cond z.1).card ≤ (d : ℚ) / Fintype.card R :=
  FiberConditioning.condRatio_le_of_fresh_polynomial embed hinj polynomial cond bad d hne hdeg hroot

example {ι R₀ : Type} [Fintype ι] [DecidableEq ι] [Fintype R₀] (B : ι → Finset R₀) (b : ℕ)
    (hB : ∀ i, (B i).card ≤ b) (event : (ι → R₀) → Prop) [DecidablePred event]
    (hit : ∀ r, event r → ∀ i, r i ∈ B i) :
    (univ.filter event).card ≤ b ^ Fintype.card ι :=
  FiberConditioning.card_queries_le B b hB event hit

example {ι R₀ P : Type} [Fintype ι] [DecidableEq ι] [Fintype R₀] [Fintype P]
    (B : P → ι → Finset R₀) (b : ℕ) (cond : P → Prop) [DecidablePred cond]
    (bad : P → (ι → R₀) → Prop) [∀ p r, Decidable (bad p r)]
    (hB : ∀ p, cond p → ∀ i, (B p i).card ≤ b)
    (hit : ∀ p r, cond p → bad p r → ∀ i, r i ∈ B p i) :
    ((univ.filter fun z : P × (ι → R₀) => bad z.1 z.2 ∧ cond z.1).card : ℚ) /
      (univ.filter fun z : P × (ι → R₀) => cond z.1).card ≤
        ((b : ℚ) / Fintype.card R₀) ^ Fintype.card ι :=
  FiberConditioning.condRatio_le_of_queries B b cond bad hB hit

/-! ### Contract adapters -/

example {P R : Type} [Fintype P] [Fintype R] (cond : P → Bool) (event : P → R → Bool) :
    condProb (fun z : P × R => event z.1 z.2) (fun z => cond z.1) =
      ((univ.filter fun z : P × R => event z.1 z.2 = true ∧ cond z.1 = true).card : ℚ) /
        (univ.filter fun z : P × R => cond z.1 = true).card :=
  condProb_prod_eq_condRatio cond event

example {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (σ : Ω' ≃ Ω) (e c : Ω → Bool) :
    condProb (fun ω => e (σ ω)) (fun ω => c (σ ω)) = condProb e c :=
  condProb_comp_equiv σ e c

example {R : Type} [Fintype R] (event : R → Bool) :
    prob event = ((univ.filter fun r => event r = true).card : ℚ) / Fintype.card R :=
  prob_fiber_eq event

example {P R : Type} [Fintype P] [Fintype R] (cond : P → Bool) (event : P → R → Bool) {ε : ℚ}
    (hε : 0 ≤ ε) (h : ∀ p, cond p = true → prob (fun r => event p r) ≤ ε) :
    condProb (fun z : P × R => event z.1 z.2) (fun z => cond z.1) ≤ ε :=
  condProb_prod_le_of_fiber cond event hε h

example {P R : Type} [Fintype P] [Fintype R] (cond : P → Bool) (event : P → R → Bool) (d : ℕ)
    (h : ∀ p, cond p = true → (univ.filter fun r => event p r = true).card ≤ d) :
    condProb (fun z : P × R => event z.1 z.2) (fun z => cond z.1) ≤ (d : ℚ) / Fintype.card R :=
  condProb_prod_le_of_fiber_card cond event d h

example :
    condProb (Ω := Unit × Unit) (fun _ => true) (fun _ => false) = 0 ∧
      (∀ _p : Unit, (false : Bool) = true → prob (fun _ : Unit => true) ≤ (-1 : ℚ)) ∧
      ¬ condProb (Ω := Unit × Unit) (fun _ => true) (fun _ => false) ≤ (-1 : ℚ) :=
  condProb_bound_needs_nonneg

example {T R E : Type} [Fintype T] [Fintype R] [Fintype E] (cond : T → E → Bool)
    (event : T → R → E → Bool) {ε : ℚ} (hε : 0 ≤ ε)
    (h : ∀ t e, cond t e = true → prob (fun r => event t r e) ≤ ε) :
    condProb (Ω := T × R × E) (fun ω => event ω.1 ω.2.1 ω.2.2) (fun ω => cond ω.1 ω.2.2) ≤ ε :=
  condProb_triple_le_of_fiber cond event hε h

example {T R E : Type} [Fintype T] [Fintype R] [Fintype E] (cond : T → Bool)
    (event : T → R → E → Bool) {ε : ℚ} (hε : 0 ≤ ε)
    (h : ∀ t, cond t = true → prob (fun re : R × E => event t re.1 re.2) ≤ ε) :
    condProb (Ω := T × R × E) (fun ω => event ω.1 ω.2.1 ω.2.2) (fun ω => cond ω.1) ≤ ε :=
  condProb_triple_le_of_prefix_fiber cond event hε h

example {T R E F Prefix : Type} [Fintype T] [Fintype R] [Fintype E] [CommRing F] [IsDomain F]
    (embed : R → F) (hinj : Function.Injective embed) (history : T → Prefix)
    (polynomial : Prefix → E → Polynomial F) (cond : T → E → Bool) (event : T → R → E → Bool)
    (d : ℕ) (hne : ∀ t e, cond t e = true → polynomial (history t) e ≠ 0)
    (hdeg : ∀ t e, cond t e = true → (polynomial (history t) e).natDegree ≤ d)
    (hroot : ∀ t r e, cond t e = true → event t r e = true →
      (polynomial (history t) e).eval (embed r) = 0) :
    condProb (Ω := T × R × E) (fun ω => event ω.1 ω.2.1 ω.2.2) (fun ω => cond ω.1 ω.2.2) ≤
      (d : ℚ) / Fintype.card R :=
  condProb_triple_fresh_polynomial_le embed hinj history polynomial cond event d hne hdeg hroot

example {T E F Prefix : Type} [Fintype T] [Fintype E] [Field F] [Fintype F] [DecidableEq F]
    (history : T → Prefix) (polynomial : Prefix → E → Polynomial F) (cond : T → E → Bool)
    (event : T → Fˣ → E → Bool) (d : ℕ)
    (hne : ∀ t e, cond t e = true → polynomial (history t) e ≠ 0)
    (hdeg : ∀ t e, cond t e = true → (polynomial (history t) e).natDegree ≤ d)
    (hroot : ∀ t r e, cond t e = true → event t r e = true →
      (polynomial (history t) e).eval (r : F) = 0) :
    condProb (Ω := T × Fˣ × E) (fun ω => event ω.1 ω.2.1 ω.2.2) (fun ω => cond ω.1 ω.2.2) ≤
      (d : ℚ) / (Fintype.card F - 1 : ℕ) :=
  condProb_triple_fresh_nonzero_polynomial_le history polynomial cond event d hne hdeg hroot

example {T E F Prefix : Type} [Fintype T] [Fintype E] [Field F] [Fintype F]
    (history : T → Prefix) (polynomial : Prefix → E → Polynomial F) (cond : T → E → Bool)
    (event : T → F → E → Bool) (d : ℕ)
    (hne : ∀ t e, cond t e = true → polynomial (history t) e ≠ 0)
    (hdeg : ∀ t e, cond t e = true → (polynomial (history t) e).natDegree ≤ d)
    (hroot : ∀ t r e, cond t e = true → event t r e = true →
      (polynomial (history t) e).eval r = 0) :
    condProb (Ω := T × F × E) (fun ω => event ω.1 ω.2.1 ω.2.2) (fun ω => cond ω.1 ω.2.2) ≤
      (d : ℚ) / Fintype.card F :=
  condProb_triple_fresh_field_polynomial_le history polynomial cond event d hne hdeg hroot

example {T E ι R₀ Prefix : Type} [Fintype T] [Fintype E] [Fintype ι] [DecidableEq ι]
    [Fintype R₀] (history : T → Prefix) (B : Prefix → E → ι → Finset R₀) (b : ℕ)
    (cond : T → E → Bool) (event : T → (ι → R₀) → E → Bool)
    (hB : ∀ t e, cond t e = true → ∀ i, (B (history t) e i).card ≤ b)
    (hit : ∀ t r e, cond t e = true → event t r e = true → ∀ i, r i ∈ B (history t) e i) :
    condProb (Ω := T × (ι → R₀) × E) (fun ω => event ω.1 ω.2.1 ω.2.2)
      (fun ω => cond ω.1 ω.2.2) ≤ ((b : ℚ) / Fintype.card R₀) ^ Fintype.card ι :=
  condProb_triple_queries_le history B b cond event hB hit

/-! ### Exact `KnowledgeSound` shape -/

section RBR
variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}
  (π : IOP Stmt Wit Sym len Rand Coins) [∀ j, Fintype (Rand j)]
  (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
  {C : Type} [Fintype C] (E : Stmt → Seq (ProofString Sym len) π.rounds → C → Wit)
  (RBRState : IOP.StateFunction π) (x : Stmt) (n : ℕ)
  {T : Type} [Fintype T] {Aux : Type}
  (P₁ : T → Seq (ProofString Sym len) (n + 1) × Seq Rand n × Aux)
  (P₂ : Aux → Rand (n + 1) → (j : Fin π.rounds) → n + 1 ≤ j.val →
    ProofString Sym len (j.val + 1))

example {ε : ℚ} (hε : 0 ≤ ε)
    (h : ∀ t, RBRState.afterProver x n (P₁ t).1 (P₁ t).2.1 = false →
      prob (fun rc : Rand (n + 1) × C =>
        !decide (R x (E x ((P₁ t).1.glue (P₂ (P₁ t).2.2 rc.1)) rc.2)) &&
          RBRState.afterVerifier x (n + 1) (P₁ t).1 ((P₁ t).2.1.snoc rc.1)) ≤ ε) :
    condProb (Ω := T × Rand (n + 1) × C)
      (fun ω =>
        !decide (R x (E x ((P₁ ω.1).1.glue (P₂ (P₁ ω.1).2.2 ω.2.1)) ω.2.2)) &&
          RBRState.afterVerifier x (n + 1) (P₁ ω.1).1 ((P₁ ω.1).2.1.snoc ω.2.1))
      (fun ω => !RBRState.afterProver x n (P₁ ω.1).1 (P₁ ω.1).2.1)
      ≤ ε :=
  rbr_round_condProb_le_of_fiber π R E RBRState x n P₁ P₂ hε h

example {F : Type} [CommRing F] [IsDomain F]
    (embed : Rand (n + 1) → F) (hinj : Function.Injective embed)
    (polynomial : T → Polynomial F) (d : ℕ)
    (hne : ∀ t, RBRState.afterProver x n (P₁ t).1 (P₁ t).2.1 = false → polynomial t ≠ 0)
    (hdeg : ∀ t, RBRState.afterProver x n (P₁ t).1 (P₁ t).2.1 = false →
      (polynomial t).natDegree ≤ d)
    (hroot : ∀ t r, RBRState.afterProver x n (P₁ t).1 (P₁ t).2.1 = false →
      RBRState.afterVerifier x (n + 1) (P₁ t).1 ((P₁ t).2.1.snoc r) = true →
        (polynomial t).eval (embed r) = 0) :
    condProb (Ω := T × Rand (n + 1) × C)
      (fun ω =>
        !decide (R x (E x ((P₁ ω.1).1.glue (P₂ (P₁ ω.1).2.2 ω.2.1)) ω.2.2)) &&
          RBRState.afterVerifier x (n + 1) (P₁ ω.1).1 ((P₁ ω.1).2.1.snoc ω.2.1))
      (fun ω => !RBRState.afterProver x n (P₁ ω.1).1 (P₁ ω.1).2.1)
      ≤ (d : ℚ) / Fintype.card (Rand (n + 1)) :=
  rbr_round_condProb_le_of_fresh_polynomial π R E RBRState x n P₁ P₂ embed hinj polynomial d
    hne hdeg hroot
end RBR

example {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ}
    {Rand : ℕ → Type} (π : IOP Stmt Wit Sym len Rand Coins) [∀ j, Fintype (Rand j)]
    [∀ j, Nonempty (Rand j)] (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
    (κ : ℕ → Stmt → ℚ) (C : Type) [Fintype C] [Nonempty C]
    (E : Stmt → Seq (ProofString Sym len) π.rounds → C → Wit) (RBRState : IOP.StateFunction π)
    (hκ : ∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x)
    (h : ∀ (x : Stmt) (n : ℕ), n < π.rounds →
      ∀ (T : Type) [Fintype T] [Nonempty T] (Aux : Type)
        (P₁ : T → Seq (ProofString Sym len) (n + 1) × Seq Rand n × Aux)
        (P₂ : Aux → Rand (n + 1) → (j : Fin π.rounds) → n + 1 ≤ j.val →
          ProofString Sym len (j.val + 1)) (t : T),
        RBRState.afterProver x n (P₁ t).1 (P₁ t).2.1 = false →
        prob (fun rc : Rand (n + 1) × C =>
          !decide (R x (E x ((P₁ t).1.glue (P₂ (P₁ t).2.2 rc.1)) rc.2)) &&
            RBRState.afterVerifier x (n + 1) (P₁ t).1 ((P₁ t).2.1.snoc rc.1)) ≤ κ (n + 1) x) :
    π.KnowledgeSound R κ :=
  knowledgeSound_of_fiber π R κ C E RBRState hκ h

/-! ### Subsumption of the existing `Bizook.Model.ChallengeSoundness` conditional lemmas -/

-- `condProb_product_le_of_fiber_count` (needs `Nonempty C`) is the counting adapter.
example {Ω C : Type} [Fintype Ω] [Fintype C] [Nonempty C] (condition : Ω → Bool)
    (event : Ω → C → Bool) (d : ℕ)
    (h : ∀ ω, condition ω = true → (Finset.univ.filter (fun c : C => event ω c)).card ≤ d) :
    IOPContract.condProb (fun z : Ω × C => event z.1 z.2) (fun z : Ω × C => condition z.1) ≤
      (d : ℚ) / Fintype.card C :=
  condProb_prod_le_of_fiber_card condition event d h

-- `fresh_polynomial_conditional_bound` follows from the triple form with `E := Unit`.
example {F C Ω Prefix : Type} [Field F] [DecidableEq F] [Fintype C] [Fintype Ω] [Nonempty C]
    (embed : C → F) (hinj : Function.Injective embed) (history : Ω → Prefix)
    (polynomial : Prefix → Polynomial F) (bad : Ω → Bool) (event : Ω → C → Bool) (d : ℕ)
    (hne : ∀ ω, bad ω = true → polynomial (history ω) ≠ 0)
    (hdeg : ∀ ω, bad ω = true → (polynomial (history ω)).natDegree ≤ d)
    (hroot : ∀ ω c, bad ω = true → event ω c = true →
      (polynomial (history ω)).eval (embed c) = 0) :
    IOPContract.condProb (fun z : Ω × C => event z.1 z.2) (fun z : Ω × C => bad z.1) ≤
      (d : ℚ) / Fintype.card C := by
  have := condProb_triple_fresh_polynomial_le (E := Unit) embed hinj history
    (fun p _ => polynomial p) (fun t _ => bad t) (fun t r _ => event t r) d
    (fun t _ => hne t) (fun t _ => hdeg t) fun t r _ => hroot t r
  let σ : Ω × C ≃ Ω × C × Unit :=
    ⟨fun z => (z.1, z.2, ()), fun w => (w.1, w.2.1), fun _ => rfl, fun _ => rfl⟩
  rw [← condProb_comp_equiv σ] at this
  exact this

-- the old statements themselves still typecheck unchanged (no edit to ChallengeSoundness)
#check @Bizook.Model.ChallengeSoundness.fresh_polynomial_conditional_bound
#check @Bizook.Model.ChallengeSoundness.fresh_nonzero_polynomial_conditional_bound
