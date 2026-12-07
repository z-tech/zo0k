import Zook.Char2.Capstone.Work.P04
import Lean

/-!
# O03 simulator-preservation check (not imported by any library)

`O03Check.Old` is a copy of the baseline (pre-O03, commit 23101f5) `M02` stage
recurrence and simulator definitions (`fch` .. `psiKind`, `psiOf`, `psi`), including the
duplicate stage objects `StageIn`, `runAt`, `kerAt`, `zAt`, `σ2End`, `kEnd`, `runEnd`,
`switchStep`, `start0`, `stageIn`, `muPrime`, `blindCell`, verbatim except for the per-level
mask-sum round added with spec §3.3 steps 1–2 (`epsS`, `batchStep`, the `.stageSum` cell `µ̃_s`,
and `stageIn` batching each level's input). The shared adapters that O03 did not
touch (`chalAt`, `fieldOfChal`, `tauOfChal`, `qOfChal`, `fitV`, `VCore`, `readY`) are M02's own.

Theorems (all inputs, by `funext`):
* `muPrime_eq`  : `M02.muPrime = Old.muPrime`        (for every `V` whose `mu` is confined to `s < S`);
* `blindCell_eq`: `M02.blindCell = Old.blindCell`    (for every `V` whose `inQ`, `mu` are confined to `s < S`);
* `psiKind_eq`  : `M02.psiKind = Old.psiKind`        (same hypotheses);
* `psi_eq`      : `M02.psi b cs = Old.psi b cs`      (the simulator `Ψ`: the capstone's slot).

Same coins, same types, same output as functions. Compile: `lake env lean checks/O03SimEq.lean`.
-/

open IOPContract Zook.Char2.Bsm2 G06R2
open scoped BigOperators
open Zook.Char2

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false

/-! Helpers this check needs. They were deleted from `M02` as unused by the capstone; they are
restated here, verbatim from commit f7d7d82, so the check compiles without growing the library. -/

namespace Zook.Char2.Capstone.M02

section CheckHelpers
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

theorem ell_add_six_le_roundsOf : ell p q + 6 ≤ roundsOf p q sh := by
  rw [roundsOf_eq]; omega

theorem foldIdx_pos {p q : ℕ} {sh : Shape} {s j : ℕ} (h1 : 1 ≤ j) :
    0 < foldIdx (ell p q) sh s j := by
  unfold foldIdx; omega

theorem foldIdx_lt {p q : ℕ} {sh : Shape} {s j : ℕ} (hs : s < sh.S) (h1 : 1 ≤ j)
    (h2 : j ≤ (sh.levelAt s).μ) : foldIdx (ell p q) sh s j < roundsOf p q sh := by
  have := ((I02.order_all (ell p q) sh).1 s j hs h1 h2).2
  rw [I02.blindIdx_eq] at this; rw [roundsOf_eq]; omega

variable (ρ : Chals F p q sh) (V : VCore F)

theorem cell_front {i : ℕ} (hi : i < ell p q) (e : ℕ) :
    (coreView ρ V).cell (i + 3) e = V.tsc (1 + 3 * i + e) := by
  have := ell_add_six_le_roundsOf (p := p) (q := q) (sh := sh)
  rw [coreView_cell ρ V (r := i + 3) (by omega) (by omega),
    show i + 3 = 2 + (i + 1) by omega, I02.roundKind_front _ _ (by omega) (by omega)]
  simp only [coreKind, Nat.add_sub_cancel]

theorem cell_gadget (i : ℕ) :
    (coreView ρ V).cell (ell p q + 4) i = if i = 0 then V.tu.1 else V.tu.2 := by
  have := ell_add_six_le_roundsOf (p := p) (q := q) (sh := sh)
  rw [coreView_cell ρ V (r := ell p q + 4) (by omega) (by omega), I02.roundKind_gadget]
  rfl

theorem cell_mask (i : ℕ) : (coreView ρ V).cell 2 i = V.tsc 0 := by
  have := ell_add_six_le_roundsOf (p := p) (q := q) (sh := sh)
  rw [coreView_cell ρ V (r := 2) (by omega) (by omega), I02.roundKind_two]
  rfl

theorem cell_oracle {s : ℕ} (hs : s < sh.S) (y : ℕ) {c : ℕ} (hc : c < (sh.levelAt s).m) :
    (coreView ρ V).cell (oracleRound p q sh s) (y * (sh.levelAt s).m + c) = V.row s y c := by
  have := ell_add_six_le_roundsOf (p := p) (q := q) (sh := sh)
  rcases s with _ | s
  · show (coreView ρ V).cell 1 (y * (sh.levelAt 0).m + c) = V.row 0 y c
    rw [coreView_cell ρ V (r := 1) (by omega) (by omega), roundKind_one]
    simp only [coreKind]
    rw [mul_add_div hc, mul_add_mod hc]
  · have hsw : s + 1 < sh.S := hs
    show (coreView ρ V).cell (switchIdx (ell p q) sh s) (y * (sh.levelAt (s + 1)).m + c) =
      V.row (s + 1) y c
    rw [coreView_cell ρ V (r := switchIdx (ell p q) sh s) (switchIdx_pos s) (switchIdx_lt hsw).le,
      I02.roundKind_switch _ _ hsw]
    simp only [coreKind]
    rw [mul_add_div hc, mul_add_mod hc]

/-- the mask-sum cell of the core view is `µ̃_s` (`0` off the levels) -/
theorem muS_coreView (hV : ∀ s, ¬ s < sh.S → V.mu s = 0) (s : ℕ) :
    R00.muS (coreView ρ V) s = V.mu s := by
  by_cases hS : s < sh.S
  · have := ell_add_six_le_roundsOf (p := p) (q := q) (sh := sh)
    have := I02.pre_le_back sh hS
    rw [R00.muS, if_pos hS, coreView_cell ρ V (by unfold sumIdx stageBase; omega)
      (by rw [sumIdx, I02.stageBase_eq, roundsOf_eq]; omega), I02.roundKind_stageSum _ _ hS]
    rfl
  · rw [R00.muS, if_neg hS, hV s hS]

theorem foldMsg_coreView {s j : ℕ} (hs : s < sh.S) (h1 : 1 ≤ j) (h2 : j ≤ (sh.levelAt s).μ) :
    R00.foldMsg (coreView ρ V) s j = V.fold s j := by
  have hc := coreView_cell ρ V (r := foldIdx (ell p q) sh s j) (foldIdx_pos h1)
    (foldIdx_lt hs h1 h2).le
  simp [R00.foldMsg, hc, I02.roundKind_fold _ _ hs h1 h2, coreKind]

end CheckHelpers

end Zook.Char2.Capstone.M02

namespace O03Check

namespace Old

open Zook.Char2.Capstone.M02 (chalAt fieldOfChal tauOfChal qOfChal fitV VCore readY)
open IOPKnowledge.Folding (foldN foldsN natOf2 cellD)

section Adapters
variable {F : Type}

/-- `ζ_s` of a switch challenge, fitted to length `t` -/
def zetaOfChal [Zero F] (t : ℕ) : (k : RoundKind) → k.Chal F → Fin t → F
  | .switch _ _ _ _, c => fitV t c.2
  | _, _ => fun _ => 0

end Adapters

section Psi
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

variable (ρ : Chals F p q sh)

/-- field challenge of Review round `r` (`0` for `r = 0`, out of range, or a non-field kind) -/
def fch (r : ℕ) : F :=
  if r = 0 then 0 else
    match chalAt ρ (r - 1) with
    | some kc => fieldOfChal kc.1 kc.2
    | none => 0

/-- `τ` (round 1) -/
def tauOf : Fin (ell p q) → F :=
  match chalAt ρ 0 with
  | some kc => tauOfChal _ kc.1 kc.2
  | none => fun _ => 0

/-- `(Q_s, ζ_s)` of the switch `s → s+1`, at the level-`s` shape -/
def swAt (s : ℕ) : QueryTuple (sh.levelAt s).t (sh.levelAt s).n × (Fin (sh.levelAt s).t → F) :=
  match chalAt ρ (switchIdx (ell p q) sh s - 1) with
  | some kc => (qOfChal _ _ kc.1 kc.2, zetaOfChal _ kc.1 kc.2)
  | none => (fun _ => ⟨0, (sh.levelAt s).n.pos⟩, fun _ => 0)

/-- `θ_{s,j}` -/
def theta (s j : ℕ) : F := fch ρ (foldIdx (ell p q) sh s j)

/-- `θ_{s,·}` as a vector (the `θ` of `maskCoeff`/`sigma2Next`) -/
def thetaVec (s : ℕ) : Fin (sh.levelAt s).μ → F := fun i => theta ρ s (i.val + 1)

/-- `γ` (blinder round) -/
def gammaOf : F := fch ρ (blindIdx (ell p q) sh)

variable (V : VCore F)

/-- front messages `(c0, c2, c3)` of round `i+1` from `T_sc` -/
def frontMsgs : Fin (ell p q) → FrontMsg F :=
  fun i => (V.tsc (1 + 3 * i.val), V.tsc (2 + 3 * i.val), V.tsc (3 + 3 * i.val))

/-- `α` -/
def alphaOf : Fin (ell p q) → F := fun i => fch ρ (i.val + 3)

/-- front public data after `η` (`R = run_ℓ` recomputed from `T_sc`) -/
def pubOf (x : Fin p → F) : FrontPub F p (ell p q) where
  x := x
  τ := tauOf ρ
  ε := fch ρ 2
  α := alphaOf ρ
  lam := fch ρ (ell p q + 3)
  η := fch ρ (ell p q + 4)
  T := V.tu.1
  U := V.tu.2
  R := frontRun (V.tsc 0) (frontMsgs V) (alphaOf ρ) (ell p q)

/-- stage input: kernel columns (column, coordinate), `σ2^{(s)}`, running claim. Data only. -/
structure StageIn (F : Type) (K2 : ℕ) where
  ker : ℕ → ℕ → F
  σ2 : Fin K2 → F
  run : F

variable (st : StageIn F sh.K2)

/-- running claim after `j` folds of stage `s` -/
def runAt (s : ℕ) : ℕ → F
  | 0 => st.run
  | j + 1 => foldStep (runAt s j) (V.fold s (j + 1)) (theta ρ s (j + 1))

/-- kernel after `j` folds of stage `s` -/
def kerAt (s j : ℕ) : ℕ → ℕ → F := foldsN (sh.levelAt s).μ (theta ρ s) j st.ker

/-- `z = ⟨eq(θ_s), O_s[x]⟩`: row `x` of `O_s` fully folded -/
def zAt (s x : ℕ) : F :=
  foldsN (sh.levelAt s).μ (theta ρ s) (sh.levelAt s).μ (fun c => V.row s x c) 0

/-- `σ2^{(s+1)}` -/
def σ2End (s : ℕ) : Fin sh.K2 → F :=
  sigma2Next (sh.aux.κ2 + sh.maskOffset s) (sh.levelAt s).μ st.σ2 (thetaVec ρ s)

/-- stage-end kernel `k'` -/
def kEnd (s : ℕ) : Fin (sh.levelAt s).K → F := fun i => kerAt ρ st s (sh.levelAt s).μ 0 i.val

/-- running claim at the end of stage `s` -/
def runEnd (s : ℕ) : F := runAt ρ V st s (sh.levelAt s).μ

/-- the switch `s → s+1`: LAY-DP kernel with zero pads, `σ2` after stage `s`,
`run += Σ_u ζ_u z(Q_u)` -/
def switchStep (b : CodeFam F) (s : ℕ) : StageIn F sh.K2 where
  ker := natOf2 (switchKernel b (sh.levelAt s) (sh.levelAt (s + 1)) (kEnd ρ st s) (swAt ρ s).1
    (swAt ρ s).2)
  σ2 := σ2End ρ st s
  run := runEnd ρ V st s + ∑ u, (swAt ρ s).2 u * zAt ρ V s ((swAt ρ s).1 u).val

variable (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)

/-- `ε_s`, the batching challenge of level `s`'s mask-sum round -/
def epsS (s : ℕ) : F := fch ρ (sumIdx (ell p q) sh s)

/-- the mask-sum round of level `s`: claim `µ̃_s + ε_s·run` on the kernel `ε_s·k` and `ε_s·σ2` -/
def batchStep (s : ℕ) (st : StageIn F sh.K2) : StageIn F sh.K2 where
  ker c i := epsS ρ s * st.ker c i
  σ2 i := epsS ρ s * st.σ2 i
  run := V.mu s + epsS ρ s * st.run

/-- stage 0 starts after `η`: kernel `σ1`, `σ2Init`, claim `µ` -/
def start0 : StageIn F sh.K2 where
  ker := natOf2 (sigma1 cs (pubOf ρ V x) sh.level0)
  σ2 := sigma2Init (pubOf ρ V x) sh
  run := muBatch cs (pubOf ρ V x)

/-- stage inputs (after the level's mask-sum round), by recursion over the switches -/
def stageIn : ℕ → StageIn F sh.K2
  | 0 => batchStep ρ V 0 (start0 ρ V cs x)
  | s + 1 => batchStep ρ V (s + 1) (switchStep ρ V (stageIn s) b s)

/-- `µ' = ⟨u_a, k'⟩ + ⟨u2, σ2⟩ − γ·run` at the last stage (solves `TermStmt.Check` exactly) -/
def muPrime : F :=
  (∑ i : Fin sh.NS, V.ua i.val * kerAt ρ (stageIn ρ V b cs x (sh.S - 1)) (sh.S - 1)
      (sh.levelAt (sh.S - 1)).μ 0 i.val) +
    (∑ i : Fin sh.K2, V.u2 i.val * σ2End ρ (stageIn ρ V b cs x (sh.S - 1)) (sh.S - 1) i) -
    gammaOf ρ * runEnd ρ V (stageIn ρ V b cs x (sh.S - 1)) (sh.S - 1)

/-- the blinder string `G_a ‖ G2 ‖ µ'` on the read cells (`0` elsewhere) -/
def blindCell (pos : ℕ) : F :=
  if h : pos < sh.last.n then
    (if V.inQ (sh.S - 1) pos then
      enc b sh.last.n sh.last.K (fun i => V.ua i.val) ⟨pos, h⟩ - gammaOf ρ * zAt ρ V (sh.S - 1) pos
     else 0)
  else if h2 : pos - sh.last.n < sh.aux.n2 then
    (if V.inS2 (pos - sh.last.n) then
      enc b sh.aux.n2 sh.K2 (fun i => V.u2 i.val) ⟨pos - sh.last.n, h2⟩ - gammaOf ρ * V.w2 (pos - sh.last.n)
     else 0)
  else muPrime ρ V b cs x

/-- the cell `pos` of a round of kind `k` in `Ψ` -/
def psiKind : RoundKind → ℕ → F
  | .commitW1 _ _, pos => V.row 0 (pos / (sh.levelAt 0).m) (pos % (sh.levelAt 0).m)
  | .maskSum, _ => V.tsc 0
  | .front j, pos => V.tsc (1 + 3 * (j - 1) + pos)
  | .commitW2 _, pos => V.w2 pos
  | .gadget, pos => if pos = 0 then V.tu.1 else V.tu.2
  | .stageSum s, _ => V.mu s
  | .fold s j, pos => if pos = 0 then (V.fold s j).1 else (V.fold s j).2
  | .switch s _ _ _, pos =>
      V.row (s + 1) (pos / (sh.levelAt (s + 1)).m) (pos % (sh.levelAt (s + 1)).m)
  | .blinders _, pos => blindCell ρ V b cs x pos
  | .terminal _ _ _ _ _, pos => if pos < sh.NS then V.ua pos else V.u2 (pos - sh.NS)
  | .barrier, _ => 0

/-- the virtual proof sequence of a canonical reading -/
def psiOf : Proofs F p q sh :=
  fun j pos => psiKind ρ V b cs x (roundKind (ell p q) sh (j.val + 1)) pos.val

end Psi

section PsiSlot
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- **SLOT `Psi`**: `Ψ_ρ(Y)`, witness-free by type; parameterized by the public code family and
constraint system (SPEC §9, §7.4). -/
def psi (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M02.PsiFn F p q sh :=
  fun x ρ y => psiOf ρ (readY ρ y) b cs x

end PsiSlot

end Old

/-! ## The baseline recurrence is R00's on the core view (moved here from M02, O03)

Statements about `Old.*` objects and `Capstone.R00` on `Capstone.M02.coreView`; they use the O01
cell/reader identities that stay in M02. -/

section Compare
open Zook.Char2.Capstone
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
variable (ρ : Chals F p q sh) (V : M02.VCore F)

theorem theta_coreView : Old.theta ρ = R00.theta (M02.coreView ρ V) := rfl

theorem thetaVec_coreView (s : ℕ) : Old.thetaVec ρ s = R00.thetaVec (M02.coreView ρ V) s := rfl

theorem gamma_coreView :
    Old.gammaOf ρ = (M02.coreView ρ V).fch (blindIdx (ell p q) sh) := rfl

/-- the old switch-challenge reader and R00's `fitSwitch` agree on every non-terminal kind -/
theorem swPair_fit (t : ℕ) (n : ℕ+) (k : RoundKind) (c : k.Chal F)
    (hk : ∀ cells t n t2 n2, k ≠ .terminal cells t n t2 n2) :
    (M02.qOfChal t n k c, Old.zetaOfChal t k c) = R00.fitSwitch t n (ChalView.asSwitch k c) := by
  cases k with
  | terminal cells t' n' t2 n2 => exact absurd rfl (hk cells t' n' t2 n2)
  | _ => rfl

/-- `(Q_s, ζ_s)` of the switch `s → s+1`: the old `swAt` is R00's `swChal` of the core view -/
theorem swAt_coreView {s : ℕ} (hs : s + 1 < sh.S) :
    Old.swAt ρ s = R00.swChal (M02.coreView ρ V) s := by
  have hr0 := M02.switchIdx_pos (p := p) (q := q) (sh := sh) s
  have hrk : switchIdx (ell p q) sh s < roundsOf p q sh := M02.switchIdx_lt hs
  have hne : switchIdx (ell p q) sh s ≠ 0 := by omega
  have hkind : roundKind (ell p q) sh (switchIdx (ell p q) sh s - 1 + 1) =
      .switch s ((sh.levelAt (s + 1)).n * (sh.levelAt (s + 1)).m) (sh.levelAt s).t
        (sh.levelAt s).n := by
    rw [Nat.sub_add_cancel hr0]; exact I02.roundKind_switch _ _ hs
  have hnt : ∀ cells t n t2 n2,
      roundKind (ell p q) sh (switchIdx (ell p q) sh s - 1 + 1) ≠ .terminal cells t n t2 n2 := by
    intro cells t n t2 n2 h; rw [hkind] at h; cases h
  have hlt : switchIdx (ell p q) sh s - 1 < roundsOf p q sh := by omega
  simp only [Old.swAt, M02.chalAt, dite_eq_left hlt]
  simp only [R00.swChal, M02.coreView, hne, ite_false, M02.chalAt, dite_eq_left hlt]
  exact swPair_fit _ _ _ _ hnt

/-- the old front messages read from `T_sc` are R00's front messages of the core view -/
theorem fmsg_coreView : Old.frontMsgs V = R00.fmsg (M02.coreView ρ V) := by
  funext i
  have h0 := M02.cell_front ρ V i.isLt 0
  have h1 := M02.cell_front ρ V i.isLt 1
  have h2 := M02.cell_front ρ V i.isLt 2
  show (V.tsc (1 + 3 * i.val), V.tsc (2 + 3 * i.val), V.tsc (3 + 3 * i.val)) =
    ((M02.coreView ρ V).cell (i.val + 3) 0, (M02.coreView ρ V).cell (i.val + 3) 1,
      (M02.coreView ρ V).cell (i.val + 3) 2)
  rw [h0, h1, h2]
  exact Prod.ext rfl (Prod.ext (congrArg V.tsc (by omega)) (congrArg V.tsc (by omega)))

/-- the old front public data is R00's `pub` of the core view -/
theorem pubOf_coreView (x : Fin p → F) : Old.pubOf ρ V x = R00.pub (M02.coreView ρ V) x := by
  have hT : (M02.coreView ρ V).cell (ell p q + 4) 0 = V.tu.1 := by rw [M02.cell_gadget]; simp
  have hU : (M02.coreView ρ V).cell (ell p q + 4) 1 = V.tu.2 := by rw [M02.cell_gadget]; simp
  have hmu : (M02.coreView ρ V).cell 2 0 = V.tsc 0 := M02.cell_mask ρ V 0
  have hfm : R00.fmsg (M02.coreView ρ V) = Old.frontMsgs V := (fmsg_coreView ρ V).symm
  simp only [Old.pubOf, R00.pub, R00.eps, R00.muT, hT, hU, hmu, hfm]
  rfl

/-- the oracle `O_s` that R00's stage recurrence folds, at stage `s < S`, is the observed rows -/
theorem word_stageIn_coreView (b : CodeFam F)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
    {s : ℕ} (hs : s < sh.S) (y : ℕ) {c : ℕ} (hc : c < (sh.levelAt s).m) :
    (R00.stageIn (M02.coreView ρ V) cs b x s).word y c = V.row s y c := by
  rcases s with _ | s
  · show (M02.coreView ρ V).cell 1 (y * sh.level0.m + c) = V.row 0 y c
    rw [M02.level0_eq_levelAt]
    exact M02.cell_oracle ρ V hs y hc
  · exact M02.cell_oracle ρ V hs y hc

/-- a fully folded read row of `O_s` (the old `z`) is R00's folded word `F_s` at that row, for any
stage input whose oracle agrees with the observed row -/
theorem zAt_coreView {s : ℕ} {stR : R00.StageIn F sh.K2} (l : LevelShape) (y : Fin l.n)
    (hw : ∀ c < (sh.levelAt s).m, V.row s y.val c = stR.word y.val c) :
    Old.zAt ρ V s y.val = R00.FEnd (M02.coreView ρ V) stR l s y := by
  simp only [Old.zAt, R00.FEnd, R00.wordAt, theta_coreView ρ V]
  exact R00.foldsN_congr_cols _ _ (fun c hc => hw c hc) _ le_rfl 0 (by simp)

variable (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)

theorem zAt_stageIn_coreView {s : ℕ} (hs : s < sh.S) (l : LevelShape) (y : Fin l.n) :
    Old.zAt ρ V s y.val =
      R00.FEnd (M02.coreView ρ V) (R00.stageIn (M02.coreView ρ V) cs b x s) l s y :=
  zAt_coreView ρ V l y fun c hc => (word_stageIn_coreView ρ V b cs x hs y.val hc).symm

theorem kerAt_coreView {s : ℕ} {stM : Old.StageIn F sh.K2} {stR : R00.StageIn F sh.K2}
    (hk : stM.ker = stR.ker) (j : ℕ) :
    Old.kerAt ρ stM s j = R00.kerAt (M02.coreView ρ V) stR s j := by
  unfold Old.kerAt R00.kerAt
  rw [hk, theta_coreView ρ V]

theorem kEnd_coreView {s : ℕ} {stM : Old.StageIn F sh.K2} {stR : R00.StageIn F sh.K2}
    (hk : stM.ker = stR.ker) :
    Old.kEnd ρ stM s = R00.kEnd (M02.coreView ρ V) stR (sh.levelAt s) s := by
  funext i
  simp only [Old.kEnd, R00.kEnd, kerAt_coreView ρ V hk]

theorem σ2End_coreView {s : ℕ} {stM : Old.StageIn F sh.K2} {stR : R00.StageIn F sh.K2}
    (hσ : stM.σ2 = stR.σ2) : Old.σ2End ρ stM s = R00.σ2End (M02.coreView ρ V) stR s := by
  simp only [Old.σ2End, R00.σ2End, hσ, thetaVec_coreView ρ V]

theorem runAt_coreView {s : ℕ} {stM : Old.StageIn F sh.K2} {stR : R00.StageIn F sh.K2}
    (hr : stM.run = stR.run) :
    ∀ j, j ≤ (sh.levelAt s).μ → Old.runAt ρ V stM s j = R00.runAt (M02.coreView ρ V) stR s j
  | 0, _ => hr
  | j + 1, hj => by
    simp only [Old.runAt, R00.runAt]
    rw [runAt_coreView hr j (by omega),
      M02.foldMsg_coreView ρ V (P01.lt_S_of_mu_pos (by omega)) (by omega) hj, theta_coreView ρ V]

theorem runEnd_coreView {s : ℕ} {stM : Old.StageIn F sh.K2} {stR : R00.StageIn F sh.K2}
    (hr : stM.run = stR.run) : Old.runEnd ρ V stM s = R00.runEnd (M02.coreView ρ V) stR s :=
  runAt_coreView ρ V hr _ le_rfl

/-- the mask-sum round preserves agreement of the stage inputs -/
theorem batch_coreView (hV : ∀ s, ¬ s < sh.S → V.mu s = 0) {s : ℕ}
    {stM : Old.StageIn F sh.K2} {stR : R00.StageIn F sh.K2}
    (h : stM.ker = stR.ker ∧ stM.σ2 = stR.σ2 ∧ stM.run = stR.run) :
    (Old.batchStep ρ V s stM).ker = (R00.batchStep (M02.coreView ρ V) s stR).ker ∧
      (Old.batchStep ρ V s stM).σ2 = (R00.batchStep (M02.coreView ρ V) s stR).σ2 ∧
      (Old.batchStep ρ V s stM).run = (R00.batchStep (M02.coreView ρ V) s stR).run := by
  obtain ⟨hk, hσ, hr⟩ := h
  simp only [Old.batchStep, R00.batchStep, hk, hσ, hr, M02.muS_coreView ρ V hV s]
  exact ⟨rfl, rfl, rfl⟩

/-- **the baseline stage inputs are R00's on the core view**, at every stage `s < S` (and at stage
`0` whatever `S`): kernel, `σ2`, running claim -/
theorem stageIn_coreView (hV : ∀ s, ¬ s < sh.S → V.mu s = 0) : ∀ s, (s < sh.S ∨ s = 0) →
    (Old.stageIn ρ V b cs x s).ker = (R00.stageIn (M02.coreView ρ V) cs b x s).ker ∧
      (Old.stageIn ρ V b cs x s).σ2 = (R00.stageIn (M02.coreView ρ V) cs b x s).σ2 ∧
      (Old.stageIn ρ V b cs x s).run = (R00.stageIn (M02.coreView ρ V) cs b x s).run
  | 0, h => by
    have hp := pubOf_coreView ρ V x
    refine batch_coreView ρ V hV ⟨?_, ?_, ?_⟩ <;> simp only [Old.start0, R00.start0, hp]
  | s + 1, hs => by
    have hs1 : s + 1 < sh.S := hs.resolve_right (Nat.succ_ne_zero s)
    have hs' : s < sh.S := by omega
    obtain ⟨hk, hσ, hr⟩ := stageIn_coreView hV s (Or.inl hs')
    have hsw := swAt_coreView ρ V hs1
    refine batch_coreView ρ V hV ⟨?_, σ2End_coreView ρ V hσ, ?_⟩
    · simp only [Old.switchStep, R00.switchStep]
      rw [kEnd_coreView ρ V hk, hsw]
    · simp only [Old.switchStep, R00.switchStep]
      rw [runEnd_coreView ρ V hr, hsw]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [zAt_stageIn_coreView ρ V b cs x hs' (sh.levelAt s) ((R00.swChal (M02.coreView ρ V) s).1 u)]

/-! ## Simulator equality -/

/-- **`µ'` is unchanged**, for EVERY observed core `V` -/
theorem muPrime_eq (hμ : ∀ s, ¬ s < sh.S → V.mu s = 0) :
    M02.muPrime ρ V b cs x = Old.muPrime ρ V b cs x := by
  have hs : sh.S - 1 < sh.S ∨ sh.S - 1 = 0 := by omega
  obtain ⟨hk, hσ, hr⟩ := stageIn_coreView ρ V b cs x hμ (sh.S - 1) hs
  unfold M02.muPrime Old.muPrime
  have hker : ∀ i : Fin sh.NS,
      Old.kerAt ρ (Old.stageIn ρ V b cs x (sh.S - 1)) (sh.S - 1) (sh.levelAt (sh.S - 1)).μ 0 i.val =
        R00.kEnd (M02.coreView ρ V) (R00.stageIn (M02.coreView ρ V) cs b x (sh.S - 1)) sh.last
          (sh.S - 1) i := fun i => by
    rw [kerAt_coreView ρ V hk]
    rfl
  simp only [hker, σ2End_coreView ρ V hσ, runEnd_coreView ρ V hr]
  rfl

/-- the blinder cell is unchanged, for every observed core whose `inQ` is confined to real stages
(true of `readY ρ y`: `readY_inQ`) -/
theorem blindCell_eq (hV : ∀ s y, V.inQ s y = true → s < sh.S)
    (hμ : ∀ s, ¬ s < sh.S → V.mu s = 0) (pos : ℕ) :
    M02.blindCell ρ V b cs x pos = Old.blindCell ρ V b cs x pos := by
  unfold M02.blindCell Old.blindCell
  by_cases h : pos < sh.last.n
  · simp only [dif_pos h]
    by_cases hq : V.inQ (sh.S - 1) pos = true
    · have hS := hV _ _ hq
      simp only [hq, ↓reduceIte]
      rw [zAt_stageIn_coreView ρ V b cs x hS sh.last ⟨pos, h⟩]
      rfl
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
  · simp only [dif_neg h]
    by_cases h2 : pos - sh.last.n < sh.aux.n2
    · simp only [dif_pos h2]
      rfl
    · simp only [dif_neg h2]
      exact muPrime_eq ρ V b cs x hμ

theorem psiKind_eq (hV : ∀ s y, V.inQ s y = true → s < sh.S)
    (hμ : ∀ s, ¬ s < sh.S → V.mu s = 0) (k : RoundKind) (pos : ℕ) :
    M02.psiKind ρ V b cs x k pos = Old.psiKind ρ V b cs x k pos := by
  cases k with
  | blinders c => exact blindCell_eq ρ V b cs x hV hμ pos
  | _ => rfl

theorem readY_inQ (y : SimCoins F (ell p q) sh) :
    ∀ s z, (M02.readY ρ y).inQ s z = true → s < sh.S := by
  intro s z h
  by_contra hs
  simp [M02.readY, hs] at h

theorem readY_mu (y : SimCoins F (ell p q) sh) : ∀ s, ¬ s < sh.S → (M02.readY ρ y).mu s = 0 :=
  fun s hs => by simp [M02.readY, hs]

/-- **THE SIMULATOR IS UNCHANGED**: for every constraint system, code family, shape, statement,
challenges and simulator coins, the new `M02.psi` (R00 recurrence on the core view) is the baseline
`Ψ`. -/
theorem psi_eq : M02.psi (sh := sh) b cs = Old.psi b cs := by
  funext x ρ y
  funext j pos
  exact psiKind_eq ρ (M02.readY ρ y) b cs x (readY_inQ ρ y) (readY_mu ρ y) _ _

end Compare

end O03Check

open Lean Elab Command in
run_cmd do
  for name in #[``O03Check.psi_eq, ``O03Check.psiKind_eq, ``O03Check.blindCell_eq, ``O03Check.muPrime_eq] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => #[``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axioms for {name}: {axioms}"
    logInfo m!"{name}: {axioms}"
