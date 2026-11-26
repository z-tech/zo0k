import Bizook.Capstone.Work.R04

/-! R04 frozen check: each `example` restates a FROZEN `TargetsRev2` (rev 3) type (namespace
`G06R2.R04`) and closes it by the delivered R04 theorem, with the slots filled by P00's honest
message functions. Rev 3 has NO `G06R2.R04.Target` declaration (only `front` and `fold`). -/

open Bizook.Bsm2 G06R2

section CharTwo
variable {F : Type} [Field F] [CharP F 2]

/-- R04.1 front, slot = `P00.frontMsgsFn` for the chosen `Qfront` -/
example (ℓ : ℕ) (ε : F) (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) :
    G06R2.R04.front ℓ (Qfront ℓ ε τ az bz cz M) (Bizook.Capstone.P00.frontMsgsFn ℓ ε τ az bz cz M) :=
  Bizook.Capstone.R04.front ℓ ε τ az bz cz M

/-- R04.1 unfolded by hand (exact frozen body) -/
example (ℓ : ℕ) (ε : F) (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) :
    let Q := Qfront ℓ ε τ az bz cz M
    let msgs := Bizook.Capstone.P00.frontMsgsFn ℓ ε τ az bz cz M
    (∀ (α α' : Fin ℓ → F) (j : Fin ℓ), (∀ i : Fin ℓ, i < j → α i = α' i) → msgs α j = msgs α' j) ∧
    ∀ (α : Fin ℓ → F) (j : Fin ℓ) (Y : F),
      frontStep (frontSumAfter Q α j.val) (msgs α j) Y =
        frontSumAfter Q (Function.update α j Y) (j.val + 1) :=
  Bizook.Capstone.R04.front ℓ ε τ az bz cz M

/-- R04.2 fold, slot = `P00.foldMsgFn` -/
example (μ K : ℕ) (M : Fin (2 * μ) → F) (c' : F) :
    G06R2.R04.fold μ K M c' (Bizook.Capstone.P00.foldMsgFn μ K M) :=
  Bizook.Capstone.R04.fold μ K M c'

/-- R04.2 unfolded by hand (exact frozen body) -/
example (μ K : ℕ) (M : Fin (2 * μ) → F) (c' : F) :
    ∀ j r, j + 1 + r = μ → ∀ (v k : Fin (2 ^ (r + 1)) → Fin K → F) (θs : List F),
      θs.length = j → ∀ Y,
        foldStep (PS μ j (r + 1) K v k M θs c') (Bizook.Capstone.P00.foldMsgFn μ K M j r v k θs) Y =
          PS μ (j + 1) r K (foldCols Y v) (foldCols Y k) M (θs ++ [Y]) c' :=
  Bizook.Capstone.R04.fold μ K M c'

end CharTwo

/-- exact elaborated forms: `@G06R2.R04.front : {F} → [Field F] → [CharP F 2] → …` -/
example : ∀ {F : Type} [Field F] [CharP F 2] (ℓ : ℕ) (ε : F) (τ : Fin ℓ → F)
    (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F),
    G06R2.R04.front ℓ (Qfront ℓ ε τ az bz cz M) (Bizook.Capstone.P00.frontMsgsFn ℓ ε τ az bz cz M) :=
  fun {_} [_] [_] ℓ ε τ az bz cz M => Bizook.Capstone.R04.front ℓ ε τ az bz cz M

example : ∀ {F : Type} [Field F] [CharP F 2] (μ K : ℕ) (M : Fin (2 * μ) → F) (c' : F),
    G06R2.R04.fold μ K M c' (Bizook.Capstone.P00.foldMsgFn μ K M) :=
  fun {_} [_] [_] μ K M c' => Bizook.Capstone.R04.fold μ K M c'

/-- concrete instance: GF(2^128) -/
example (ℓ : ℕ) (ε : Bizook.Capstone.Field128) (τ : Fin ℓ → Bizook.Capstone.Field128)
    (az bz cz : (Fin ℓ → Fin 2) → Bizook.Capstone.Field128)
    (M : Fin (3 * ℓ + 1) → Bizook.Capstone.Field128) :
    G06R2.R04.front ℓ (Qfront ℓ ε τ az bz cz M) (Bizook.Capstone.P00.frontMsgsFn ℓ ε τ az bz cz M) :=
  Bizook.Capstone.R04.front ℓ ε τ az bz cz M

example (μ K : ℕ) (M : Fin (2 * μ) → Bizook.Capstone.Field128) (c' : Bizook.Capstone.Field128) :
    G06R2.R04.fold μ K M c' (Bizook.Capstone.P00.foldMsgFn μ K M) :=
  Bizook.Capstone.R04.fold μ K M c'

/-- non-vacuity (all rounds, zero challenges): ℓ = 2 over ZMod 2, round j = 1 (not round 0),
prefix α = 0, at the challenge Y = 0 -/
example (ε : ZMod 2) (τ : Fin 2 → ZMod 2) (az bz cz : (Fin 2 → Fin 2) → ZMod 2) (M : Fin 7 → ZMod 2) :
    frontStep (frontSumAfter (Qfront 2 ε τ az bz cz M) 0 1)
        (Bizook.Capstone.P00.frontMsgsFn 2 ε τ az bz cz M 0 1) 0 =
      frontSumAfter (Qfront 2 ε τ az bz cz M) (Function.update 0 1 0) 2 :=
  (Bizook.Capstone.R04.front 2 ε τ az bz cz M).2 0 1 0

/-- terminal claim: honest front run from µ̃ ends at `Qfront(α)` on a satisfied residual -/
example {F : Type} [Field F] [CharP F 2] (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (ε : F) (τ : Fin ℓ → F)
    (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F)
    (hres : ε * mleEval (fun b => az b * bz b + cz b) τ = 0) (α : Fin ℓ → F) :
    frontRun (frontObsMu ℓ M) (Bizook.Capstone.P00.frontMsgsFn ℓ ε τ az bz cz M α) α ℓ =
      Qfront ℓ ε τ az bz cz M α :=
  Bizook.Capstone.R04.front_terminal ℓ hℓ ε τ az bz cz M hres α

-- rev 3 has no `R04.Target`: `#check @G06R2.R04.Target` fails (see NoTarget.lean / NoTarget.out)
