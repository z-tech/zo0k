import Bizook.Capstone.Work.M06

/-! M06 frozen check: each `example` restates an exact delivered type and closes it by the
theorem itself; the last examples discharge the premises (nonvacuity) and check that conditioning
on a zero-mass prefix is literally `0`. -/

open IOPContract Finset
open Bizook.Capstone.M06
open Bizook.Capstone.M06.Generic (Hist run Kernels seqLaw condK marg mass l1 IsDist coinK unif push)

section Contract

variable {Obs C : ℕ → Type} [∀ i, Fintype (Obs i)] [∀ i, DecidableEq (Obs i)]
  [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]

example : ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] (n : ℕ) (view : Ω → Hist Obs n)
    (f : (i : ℕ) → Hist Obs i → C i → Obs i) (ε : ℕ → ℚ),
    (∀ (i : ℕ) (hi : i < n) (h : Hist Obs i),
      prob (fun ω => decide ((view ω).restrict i hi.le = h)) ≠ 0 →
      ∀ T : Obs i → Bool,
        |condProb (fun ω => T (view ω ⟨i, hi⟩))
            (fun ω => decide ((view ω).restrict i hi.le = h)) -
          prob (fun c : C i => T (f i h c))| ≤ ε i) →
    ∀ test : Hist Obs n → Bool,
      |prob (fun ω => test (view ω)) - prob (fun c : Hist C n => test (run f n c))| ≤
        ∑ i ∈ range n, ε i :=
  fun n view f ε hstage test => prob_view_run_close n view f ε hstage test

example : ∀ {Ω V : Type} [Fintype Ω] [Nonempty Ω] (n : ℕ) (view : Ω → Hist Obs n)
    (f : (i : ℕ) → Hist Obs i → C i → Obs i) (ε : ℕ → ℚ),
    (∀ (i : ℕ) (hi : i < n) (h : Hist Obs i),
      prob (fun ω => decide ((view ω).restrict i hi.le = h)) ≠ 0 →
      ∀ T : Obs i → Bool,
        |condProb (fun ω => T (view ω ⟨i, hi⟩))
            (fun ω => decide ((view ω).restrict i hi.le = h)) -
          prob (fun c : C i => T (f i h c))| ≤ ε i) →
    ∀ (proj : Hist Obs n → V) (test : V → Bool),
      |prob (fun ω => test (proj (view ω))) -
          prob (fun c : Hist C n => test (proj (run f n c)))| ≤ ∑ i ∈ range n, ε i :=
  fun n view f ε hstage proj test => prob_view_run_close_map n view f ε hstage proj test

example : ∀ {Ω V : Type} [Fintype Ω] [Nonempty Ω] (n : ℕ) (view : Ω → Hist Obs n)
    (f : (i : ℕ) → Hist Obs i → C i → Obs i),
    (∀ (i : ℕ) (hi : i < n) (h : Hist Obs i),
      prob (fun ω => decide ((view ω).restrict i hi.le = h)) ≠ 0 →
      ∀ T : Obs i → Bool,
        condProb (fun ω => T (view ω ⟨i, hi⟩))
            (fun ω => decide ((view ω).restrict i hi.le = h)) =
          prob (fun c : C i => T (f i h c))) →
    ∀ (proj : Hist Obs n → V) (test : V → Bool),
      prob (fun ω => test (proj (view ω))) = prob (fun c : Hist C n => test (proj (run f n c))) :=
  fun n view f hstage proj test => prob_view_run_eq n view f hstage proj test

example : ∀ {Ω V : Type} [Fintype Ω] [Nonempty Ω] (n : ℕ) (view : Ω → Hist Obs n)
    (f : (i : ℕ) → Hist Obs i → C i → Obs i) (ε : ℕ → ℚ),
    (∀ (i : ℕ) (hi : i < n) (h : Hist Obs i),
      prob (fun ω => decide ((view ω).restrict i hi.le = h)) ≠ 0 →
      ∀ T : Obs i → Bool,
        |condProb (fun ω => T (view ω ⟨i, hi⟩))
            (fun ω => decide ((view ω).restrict i hi.le = h)) -
          prob (fun c : C i => T (f i h c))| ≤ ε i) →
    ∀ proj : Hist Obs n → V,
    ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (sim : S → V),
      ∀ test : V → Bool,
        |prob (fun ω => test (proj (view ω))) - prob (fun s : S => test (sim s))| ≤
          ∑ i ∈ range n, ε i :=
  fun n view f ε hstage proj => exists_simulator_of_stagewise n view f ε hstage proj

/-- Nonvacuity: the stagewise simulator's own history satisfies the exact premise, for every
`f` and `n`; the composition theorem then applies with no remaining hypothesis. -/
example (f : (i : ℕ) → Hist Obs i → C i → Obs i) (n : ℕ) {V : Type} (proj : Hist Obs n → V)
    (test : V → Bool) :
    prob (fun c : Hist C n => test (proj (run f n c))) =
      prob (fun c : Hist C n => test (proj (run f n c))) :=
  prob_view_run_eq n (run f n) f (fun i hi h h0 T => condProb_run_stage f n i hi h h0 T) proj test

end Contract

section Generic

variable {Obs : ℕ → Type} [∀ i, Fintype (Obs i)]

example : ∀ (K K' : Kernels Obs) (n : ℕ) (ε : ℕ → ℚ),
    (∀ i < n, ∀ h : Hist Obs i, seqLaw K i h ≠ 0 → IsDist (K i h)) →
    (∀ i < n, ∀ h : Hist Obs i, IsDist (K' i h)) →
    (∀ i < n, ∀ h : Hist Obs i, seqLaw K i h ≠ 0 →
      ∀ T : Obs i → Bool, |mass (K i h) T - mass (K' i h) T| ≤ ε i) →
    ∀ T : Hist Obs n → Bool,
      |mass (seqLaw K n) T - mass (seqLaw K' n) T| ≤ ∑ i ∈ range n, ε i :=
  Bizook.Capstone.M06.Generic.mass_seqLaw_close

example : ∀ (K K' : Kernels Obs) (n : ℕ) (δ : ℕ → ℚ),
    (∀ i < n, ∀ h : Hist Obs i, seqLaw K i h ≠ 0 → IsDist (K i h)) →
    (∀ i < n, ∀ h : Hist Obs i, IsDist (K' i h)) →
    (∀ i < n, ∀ h : Hist Obs i, seqLaw K i h ≠ 0 → l1 (K i h) (K' i h) ≤ δ i) →
    l1 (seqLaw K n) (seqLaw K' n) ≤ ∑ i ∈ range n, δ i :=
  Bizook.Capstone.M06.Generic.l1_seqLaw_le

variable [∀ i, DecidableEq (Obs i)]

example : ∀ {n : ℕ} (P : Hist Obs n → ℚ), IsDist P → seqLaw (condK P) n = P :=
  fun P hP => Bizook.Capstone.M06.Generic.seqLaw_condK P hP

example : ∀ {n : ℕ} (P : Hist Obs n → ℚ), IsDist P → ∀ (K' : Kernels Obs),
    (∀ i < n, ∀ h : Hist Obs i, IsDist (K' i h)) → ∀ (ε : ℕ → ℚ),
    (∀ (i : ℕ) (hi : i < n) (h : Hist Obs i), marg P i hi.le h ≠ 0 →
      ∀ T : Obs i → Bool, |mass (condK P i h) T - mass (K' i h) T| ≤ ε i) →
    ∀ T : Hist Obs n → Bool, |mass P T - mass (seqLaw K' n) T| ≤ ∑ i ∈ range n, ε i :=
  fun P hP K' hK' ε hstage T => Bizook.Capstone.M06.Generic.mass_close_of_cond P hP K' hK' ε hstage T

/-- Zero-mass conditioning is literally `0` (no hidden division by zero). -/
example {n : ℕ} (P : Hist Obs n → ℚ) (i : ℕ) (hi : i < n) (h : Hist Obs i)
    (h0 : marg P i hi.le h = 0) (o : Obs i) : condK P i h o = 0 := by
  simp [condK, hi, h0]

/-- Simulator kernels are actual finite kernels: the law of `f i h` on uniform `C i`. -/
example {C : ℕ → Type} [∀ i, Fintype (C i)] (f : (i : ℕ) → Hist Obs i → C i → Obs i) (n : ℕ) :
    push (run f n) (unif (Hist C n)) = seqLaw (coinK f) n :=
  Bizook.Capstone.M06.Generic.push_run_unif f n

end Generic
