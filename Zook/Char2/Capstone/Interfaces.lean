import Zook.Char2.Capstone.GenericTargets
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# G05 — data interfaces for `B^sm[Σ]` (coordinator-installed; revision pinned in evidence/G05/)

Companion of `evidence/G05_draft/G05_DRAFT.md`. NOT a repo module; nothing imports it.
Target: `evidence/G03/SPEC.md` **v3.2** (sha256 425ca711…; G03 integrated per coordinator):
small-mask family `B^sm[Σ]`, layout **LAY-DP** at every level (`body | κ_s pads | carried`),
`W2` pad-first, invariants INV-1..INV-7. Proposed final home `Zook.Char2.Bsm.*`; installed by coordinator as Zook.Char2.Capstone.Interfaces.

Data only. No security statement or proof obligation is a field. The only `Prop` fields of `Params`
are numeric shape conditions (`Adm`, `TerminalOK`) and the algebraic premise `BetaIndependent`.

Kept OUT of the interface (coordinator directive): the D-4 decoder (the extractor is frozen only as
"a core applied to the first word", `extractVia`; the decoder is C07/I04's) and the G-4 MCA factor
(no error-ledger function here; the declared `κ` is P05/V02's). Q4 terminal accounting is a
PARAMETER (`TerminalAcct`, default: all `u_a` cells incl. pad images, bound 512), pending the user.

Imports: `Zook.Char2.Capstone.GenericTargets` (Review contract + Zook R1CS + Mathlib; no ArkLib, no
z-lean) and `Mathlib.FieldTheory.Finite.GaloisField` (only for the inhabited example, §11).
-/

namespace Zook.Char2
namespace Bsm

open IOPContract
open scoped BigOperators

/-! ## 0. Challenge types (defined once) -/

/-- Full-field challenge, uniform on all of `F`, zero allowed. Used for EVERY field challenge of
`B^sm[Σ]` (SPEC Q1 = G-2: `τ, ε, α, λ, η, θ, ζ, γ` all in `F`). -/
abbrev FullChal (F : Type) : Type := F

/-- Nonzero challenge `F^×`. Unused by the frozen schedule; the single switch point. -/
abbrev NonzeroChal (F : Type) [Zero F] : Type := {x : F // x ≠ 0}

/-- Trivial barrier: challenge type outside rounds `1..rounds` (`Rand := PUnit`, `len := 0`). -/
abbrev Barrier : Type := PUnit

/-- `t` query positions in a domain of size `2^d`, independent, WITH replacement (INV-6). -/
abbrev QueryTuple (t d : ℕ) : Type := Fin t → Fin (2 ^ d)

instance (t d : ℕ) : Nonempty (QueryTuple t d) := ⟨fun _ => ⟨0, Nat.two_pow_pos d⟩⟩

instance (F : Type) [Field F] : Nonempty (NonzeroChal F) := ⟨⟨1, one_ne_zero⟩⟩

theorem card_nonzeroChal (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (NonzeroChal F) = Fintype.card F - 1 := by
  simp [NonzeroChal, Fintype.card_subtype_compl]

/-! ## 1. Numeric helpers -/

/-- `n` is a power of two with exponent `≤ bound` (kernel-decidable form). -/
def IsPow2Le (bound n : ℕ) : Prop := ∃ k ∈ List.range (bound + 1), 2 ^ k = n

instance (bound n : ℕ) : Decidable (IsPow2Le bound n) := by unfold IsPow2Le; infer_instance

/-- `ℓ = clog₂(p+q)`; equals F03's `(pow2Params p q).ℓ_m` (`pow2Params_ℓ_m`, by `rfl`). -/
def ell (p q : ℕ) : ℕ := Nat.clog 2 (p + q)

/-- Level-0 message length `N1 = q + 3ℓ + 1` (witness ‖ front-mask coins ‖ tail). -/
def N1 (p q : ℕ) : ℕ := q + 3 * ell p q + 1

/-! ## 2. Field layer and circuit index -/

/-- Field facts beside `[Field F] [Fintype F] [DecidableEq F] [CharP F 2]`. `β` are the
novel-basis generators; level `s` uses the affine domain `β_{d_s} + span(β_{<d_s})` (INV-7). -/
structure FieldShape (F : Type) [Field F] [Fintype F] where
  e : ℕ
  card_eq : Fintype.card F = 2 ^ e
  β : ℕ → F

/-- `β_0..β_{e-1}` are 𝔽₂-independent: no nonempty subset sums to zero. In characteristic two
this implies the normalizers `W_j(β_j) ≠ 0` (O1); that implication is a C00/F04 proof. -/
def BetaIndependent {F : Type} [Field F] (e : ℕ) (β : ℕ → F) : Prop :=
  ∀ s : Finset (Fin e), s.Nonempty → ∑ i ∈ s, β i ≠ 0

/-- one nonzero matrix entry `(row, column, value)` over `Fin p ⊕ Fin q` -/
abbrev Entry (F : Type) (p q : ℕ) : Type := (Fin p ⊕ Fin q) × (Fin p ⊕ Fin q) × F

/-- Sparse index of the square local R1CS (D-5: model data; E00 FC-8). -/
structure SparseIndex (F : Type) (p q : ℕ) where
  A : List (Entry F p q)
  B : List (Entry F p q)
  C : List (Entry F p q)

/-- duplicate entries add -/
def denoteMat {F : Type} [Field F] {p q : ℕ} (es : List (Entry F p q)) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) F :=
  fun i j => ((es.filter fun e => decide (e.1 = i ∧ e.2.1 = j)).map fun e => e.2.2).sum

/-- `idx.denote = cs` is the link P05 carries (SPEC §2.1). -/
def SparseIndex.denote {F : Type} [Field F] {p q : ℕ} (idx : SparseIndex F p q) :
    Zook.Char2.Capstone.Generic.ConstraintSystem F p q :=
  ⟨denoteMat idx.A, denoteMat idx.B, denoteMat idx.C⟩

def SparseIndex.nnz {F : Type} {p q : ℕ} (idx : SparseIndex F p q) : ℕ :=
  idx.A.length + idx.B.length + idx.C.length

/-! ## 3. Shape (per-level column shape), terminal accounting, admissibility -/

/-- One level `s` of the back end (oracle `O_s`; `O_0 = W1`), LAY-DP column
`(body ∈ F^B ‖ κ fresh pads at [B, B+κ) ‖ carried ∈ F^C)`. All sizes are field cells. -/
structure LevelShape where
  /-- fold rounds of stage `s`; columns `m = 2^μ` (INV-5: all bits folded) -/
  μ : ℕ
  /-- body `B_s` (power of two; exact reshape `m_s·B_s = B_{s-1}`) -/
  body : ℕ
  /-- fresh pads per column `κ_s` = per-level read budget (`|set Q_s| ≤ κ_s`) -/
  κ : ℕ
  /-- carried `C_s`: level-0 overflow, or pad images + carried cells of level `s-1` -/
  carried : ℕ
  /-- domain `n = 2^d` (affine, offset `β_d`) -/
  d : ℕ
  /-- unique-decoding radius in rows, `δ = rad / n` (profiles: `rad = ⌊(n-K)/2⌋`, Q2) -/
  rad : ℕ
  /-- queries `t_s`, with replacement -/
  t : ℕ
  deriving DecidableEq, Repr, Inhabited

namespace LevelShape
variable (l : LevelShape)
/-- columns `m_s = 2^{μ_s}` -/
def m : ℕ := 2 ^ l.μ
/-- padded column dimension `K_s = B_s + κ_s + C_s` (INV-4) -/
def K : ℕ := l.body + l.κ + l.carried
/-- rows `n_s = 2^{d_s}` -/
def n : ℕ := 2 ^ l.d
/-- relative radius `δ_s`, exact rational -/
def δ : ℚ := (l.rad : ℚ) / (l.n : ℚ)
end LevelShape

/-- The aux word `W2` (pad-first): `κ2` pads, then `(ρ1, ρ2, π, σ, M_0, …, M_{S-1})`. -/
structure AuxShape where
  κ2 : ℕ
  d2 : ℕ
  rad2 : ℕ
  t2 : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- A schedule `Σ`: the level list (`S = length ≥ 1`) and the aux word. No fixed round count. -/
structure Shape where
  levels : List LevelShape
  aux : AuxShape
  deriving DecidableEq, Repr

namespace Shape
variable (sh : Shape)
/-- number of levels / stages `S` -/
def S : ℕ := sh.levels.length
def level0 : LevelShape := sh.levels.headD default
def last : LevelShape := sh.levels.getLastD default
def levelAt (s : ℕ) : LevelShape := sh.levels.getD s default
def sumMu : ℕ := (sh.levels.map LevelShape.μ).sum
/-- `K2 = κ2 + 4 + 2 Σ_s μ_s` (a `μ_s = 0` stage has no mask coins, INV-2) -/
def K2 : ℕ := sh.aux.κ2 + 4 + 2 * sh.sumMu
def n2 : ℕ := 2 ^ sh.aux.d2
def δ2 : ℚ := (sh.aux.rad2 : ℚ) / (sh.n2 : ℚ)
/-- terminal size `N_S = K_{S-1}` (length of `u_a`, `g_a`; includes pad images) -/
def NS : ℕ := sh.last.K
/-- offset of stage `s`'s `2μ_s` mask coins inside the `W2` MESSAGE (coefficient index `κ2 + ·`) -/
def maskOffset (s : ℕ) : ℕ := 4 + 2 * ((sh.levels.take s).map LevelShape.μ).sum
end Shape

/-- Code conditions (A-domain incl. INV-7 `d ≤ e-1`, A-radius with padded `K`):
`1 ≤ d`, `d + 1 ≤ e`, `0 < rad`, `2·rad + K ≤ 2^d` (⇔ `2δn ≤ n-K`, implies `K ≤ n`). -/
def CodeAdm (e d K rad : ℕ) : Prop := 1 ≤ d ∧ d + 1 ≤ e ∧ 0 < rad ∧ 2 * rad + K ≤ 2 ^ d

instance (e d K rad : ℕ) : Decidable (CodeAdm e d K rad) := by unfold CodeAdm; infer_instance

/-- LAY-DP per level (every `s`, level 0 included): body a power of two, `1 ≤ κ ≤ B`. -/
def LevelAdm (e : ℕ) (l : LevelShape) : Prop :=
  CodeAdm e l.d l.K l.rad ∧ 1 ≤ l.t ∧ l.t ≤ l.κ ∧ IsPow2Le l.d l.body ∧ 1 ≤ l.κ ∧ l.κ ≤ l.body

instance (e : ℕ) (l : LevelShape) : Decidable (LevelAdm e l) := by unfold LevelAdm; infer_instance

/-- LAY-DP level-0 clause: `m0(B0 + C0) ≥ N1`. -/
def Level0Adm (n1 : ℕ) (l : LevelShape) : Prop := n1 ≤ l.m * (l.body + l.carried)

/-- LAY-DP step `(s-1, s)`: exact body reshape `m_s B_s = B_{s-1}` and
`m_s C_s ≥ K_{s-1} - B_{s-1} = κ_{s-1} + C_{s-1}`. -/
def StepAdm (prev l : LevelShape) : Prop :=
  l.m * l.body = prev.body ∧ prev.κ + prev.carried ≤ l.m * l.carried

instance (prev l : LevelShape) : Decidable (StepAdm prev l) := by unfold StepAdm; infer_instance

/-- Numeric shape admissibility (SPEC v3.2 §2.2), kernel-decidable. NOT included: any error or
budget inequality (V03/V04), the Q4 profile rule, terminal accounting (`TerminalOK`, separate). -/
def ShapeAdm (n1 e : ℕ) (sh : Shape) : Prop :=
  sh.levels ≠ [] ∧
  (∀ l ∈ sh.levels, LevelAdm e l) ∧
  CodeAdm e sh.aux.d2 sh.K2 sh.aux.rad2 ∧ 1 ≤ sh.aux.t2 ∧ sh.aux.t2 ≤ sh.aux.κ2 ∧
  Level0Adm n1 sh.level0 ∧
  (∀ pr ∈ sh.levels.zip sh.levels.tail, StepAdm pr.1 pr.2)

instance (n1 e : ℕ) (sh : Shape) : Decidable (ShapeAdm n1 e sh) := by
  unfold ShapeAdm Level0Adm; infer_instance

/-- Full admissibility (A-shape `p + q ≥ 2` plus `ShapeAdm` at `N1 p q`). -/
def Adm (p q e : ℕ) (sh : Shape) : Prop :=
  2 ≤ p + q ∧ ShapeAdm (N1 p q) e sh

/-- Q4 terminal accounting, which cells count toward the terminal-size bound (PARAMETER, pending
the user; SPEC v3.2 §19.2). -/
inductive TerminalReading where
  /-- (A) all `u_a` cells including pad images: `N_S` — DEFAULT -/
  | ua
  /-- (B) body only: last level's `B_{S-1}` -/
  | body
  /-- (C) `u_a + u2`: `N_S + K2` -/
  | uaPlusU2
  deriving DecidableEq, Repr, Inhabited

def terminalCells : TerminalReading → Shape → ℕ
  | .ua, sh => sh.NS
  | .body, sh => sh.last.body
  | .uaPlusU2, sh => sh.NS + sh.K2

/-- Q4 as a parameter: what counts and the bound (D-3: 512). Defaults = reading (A), 512. -/
structure TerminalAcct where
  reading : TerminalReading := .ua
  bound : ℕ := 512
  deriving DecidableEq, Repr

/-- numeric terminal-size condition (shape only) -/
def TerminalOK (acct : TerminalAcct) (sh : Shape) : Prop := terminalCells acct.reading sh ≤ acct.bound

instance (acct : TerminalAcct) (sh : Shape) : Decidable (TerminalOK acct sh) := by
  unfold TerminalOK; infer_instance

/-- The parameter bundle consumed by every downstream task. Data plus NUMERIC/ALGEBRAIC shape
premises only. Privacy budget fixed to `0` (`privacyBudget`). -/
structure Params (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (p q : ℕ) where
  field : FieldShape F
  shape : Shape
  adm : Adm p q field.e shape
  basisIndep : BetaIndependent field.e field.β
  /-- Q4 parameter (default reading (A), bound 512) -/
  terminal : TerminalAcct := {}
  terminalOK : TerminalOK terminal shape
  /-- declared knowledge budget (profile data, e.g. `2^-100`); its truth is V03/V04 -/
  knowledgeBudget : ℚ

def privacyBudget : ℚ := 0

/-! ## 4. Round schedule (computed from the shape) -/

/-- One Review round: one prover string, then one challenge. Payloads make `cells`/`Chal`
functions of the kind alone. -/
inductive RoundKind where
  /-- string `W1` (`cells = n0·m0`), challenge `τ ∈ F^ℓ` -/
  | commitW1 (cells ell : ℕ)
  /-- string `µ̃`, challenge `ε` -/
  | maskSum
  /-- front sumcheck round `j ∈ 1..ℓ`: `(c0,c2,c3)`, challenge `α_j` -/
  | front (j : ℕ)
  /-- string `W2` (`cells = n2`), challenge `λ` -/
  | commitW2 (cells : ℕ)
  /-- string `(T,U)`, challenge `η` -/
  | gadget
  /-- fold round `j ∈ 1..μ_s` of stage `s`: `(c0,c2)`, challenge `θ_{s,j}` -/
  | fold (s j : ℕ)
  /-- after stage `s < S-1`: string `O_{s+1}` (`cells = n_{s+1}·m_{s+1}`),
  challenge `(Q_s ∈ Fin(2^{d_s})^{t_s}, ζ_s ∈ F^{t_s})` -/
  | switch (s cells t d : ℕ)
  /-- string `G_a ‖ G2 ‖ µ'` (`cells = n_{S-1} + n2 + 1`), challenge `γ` -/
  | blinders (cells : ℕ)
  /-- string `u_a ‖ u2` (`cells = N_S + K2`), challenge `(Q_{S-1}, S2)` -/
  | terminal (cells t d t2 d2 : ℕ)
  /-- outside `1..rounds` -/
  | barrier
  deriving DecidableEq, Repr

namespace RoundKind

/-- proof-string length in field cells -/
def cells : RoundKind → ℕ
  | commitW1 c _ => c
  | maskSum => 1
  | front _ => 3
  | commitW2 c => c
  | gadget => 2
  | fold _ _ => 2
  | switch _ c _ _ => c
  | blinders c => c
  | terminal c _ _ _ _ => c
  | barrier => 0

/-- challenge type (finite, nonempty for every kind) -/
def Chal (F : Type) : RoundKind → Type
  | commitW1 _ ℓ => Fin ℓ → FullChal F
  | maskSum => FullChal F
  | front _ => FullChal F
  | commitW2 _ => FullChal F
  | gadget => FullChal F
  | fold _ _ => FullChal F
  | switch _ _ t d => QueryTuple t d × (Fin t → FullChal F)
  | blinders _ => FullChal F
  | terminal _ t d t2 d2 => QueryTuple t d × QueryTuple t2 d2
  | barrier => Barrier

instance instFintypeChal (F : Type) [Fintype F] [DecidableEq F] (k : RoundKind) :
    Fintype (k.Chal F) := by
  cases k <;> unfold Chal <;> infer_instance

instance instNonemptyChal (F : Type) [Nonempty F] (k : RoundKind) : Nonempty (k.Chal F) := by
  cases k <;> unfold Chal <;> infer_instance

end RoundKind

def frontRounds (cellsW1 ℓ cellsW2 : ℕ) : List RoundKind :=
  [.commitW1 cellsW1 ℓ, .maskSum] ++ (List.range ℓ).map (fun j => .front (j + 1)) ++
    [.commitW2 cellsW2, .gadget]

def foldsOf (s μ : ℕ) : List RoundKind := (List.range μ).map (fun j => .fold s (j + 1))

/-- Back end: per stage its fold rounds, then (if not last) the switch round. -/
def backRounds : ℕ → List LevelShape → List RoundKind
  | _, [] => []
  | s, [l] => foldsOf s l.μ
  | s, l :: l' :: rest =>
      foldsOf s l.μ ++ [.switch s (l'.n * l'.m) l.t l.d] ++ backRounds (s + 1) (l' :: rest)

/-- The whole schedule; Review round `r ≥ 1` is entry `r - 1` (INV-3 is the list order). -/
def schedule (ℓ : ℕ) (sh : Shape) : List RoundKind :=
  frontRounds (sh.level0.n * sh.level0.m) ℓ sh.n2 ++ backRounds 0 sh.levels ++
    [.blinders (sh.last.n + sh.n2 + 1),
     .terminal (sh.NS + sh.K2) sh.last.t sh.last.d sh.aux.t2 sh.aux.d2]

def roundKind (ℓ : ℕ) (sh : Shape) : ℕ → RoundKind
  | 0 => .barrier
  | r + 1 => (schedule ℓ sh).getD r .barrier

/-- Review data: rounds, proof lengths, randomness sets (the `IOP` type parameters). -/
def roundsOf (p q : ℕ) (sh : Shape) : ℕ := (schedule (ell p q) sh).length
def len (p q : ℕ) (sh : Shape) : ℕ → ℕ := fun r => (roundKind (ell p q) sh r).cells
abbrev Rand (F : Type) (p q : ℕ) (sh : Shape) : ℕ → Type :=
  fun r => (roundKind (ell p q) sh r).Chal F

theorem length_frontRounds (a ℓ b : ℕ) : (frontRounds a ℓ b).length = ℓ + 4 := by
  simp [frontRounds]

theorem length_backRounds : ∀ (s : ℕ) (ls : List LevelShape), ls ≠ [] →
    (backRounds s ls).length = (ls.map LevelShape.μ).sum + (ls.length - 1)
  | _, [], h => absurd rfl h
  | s, [l], _ => by simp [backRounds, foldsOf]
  | s, l :: l' :: rest, _ => by
    have ih := length_backRounds (s + 1) (l' :: rest) (List.cons_ne_nil _ _)
    have e : backRounds s (l :: l' :: rest) =
        foldsOf s l.μ ++ [.switch s (l'.n * l'.m) l.t l.d] ++ backRounds (s + 1) (l' :: rest) := rfl
    rw [e, List.length_append, List.length_append, ih]
    simp [foldsOf]
    omega

/-- FC-4 / SPEC §6: `rounds = ℓ + 5 + Σ_s μ_s + S` for every nonempty schedule. -/
theorem length_schedule (ℓ : ℕ) (sh : Shape) (h : sh.levels ≠ []) :
    (schedule ℓ sh).length = ℓ + 5 + sh.sumMu + sh.S := by
  have hS : 1 ≤ sh.levels.length := by
    cases hl : sh.levels with
    | nil => exact absurd hl h
    | cons _ _ => simp
  simp only [schedule, List.length_append, length_frontRounds, length_backRounds 0 _ h,
    List.length_cons, List.length_nil, Shape.sumMu, Shape.S]
  omega

theorem roundsOf_eq (p q : ℕ) (sh : Shape) (h : sh.levels ≠ []) :
    roundsOf p q sh = ell p q + 5 + sh.sumMu + sh.S := length_schedule _ _ h

theorem roundsOf_pos (p q : ℕ) (sh : Shape) : 0 < roundsOf p q sh := by
  simp [roundsOf, schedule, frontRounds]

theorem roundKind_one (ℓ : ℕ) (sh : Shape) :
    roundKind ℓ sh 1 = .commitW1 (sh.level0.n * sh.level0.m) ℓ := by
  simp [roundKind, schedule, frontRounds]

theorem len_one (p q : ℕ) (sh : Shape) : len p q sh 1 = sh.level0.n * sh.level0.m := by
  simp [len, roundKind_one, RoundKind.cells]

/-- INV-3 (first clause): `W2` (all fold-mask coins) is Review round `ℓ + 3`. -/
theorem roundKind_W2 (ℓ : ℕ) (sh : Shape) : roundKind ℓ sh (ℓ + 3) = .commitW2 sh.n2 := by
  have hf : ℓ + 2 < (frontRounds (sh.level0.n * sh.level0.m) ℓ sh.n2).length := by
    rw [length_frontRounds]; omega
  simp only [roundKind, schedule, List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_left hf]
  simp [frontRounds]

/-! ## 5. Prover coins -/

/-- All independent honest-prover coins (SPEC §6), in the L-TRI order: front masks `F^{3ℓ+1}`,
`(ρ1,ρ2)`, pads `p_s ∈ F^{m_s×κ_s}`, fold-mask coins `M_s ∈ F^{2μ_s}`, `p2 ∈ F^{κ2}`,
`g_a ∈ F^{N_S}`, `g2 ∈ F^{K2}`. Derived cells (`π = ρ1ρ2`, `σ`) are not coins. -/
abbrev Coins (F : Type) (p q : ℕ) (sh : Shape) : Type :=
  (Fin (3 * ell p q + 1) → F) ×
  (F × F) ×
  ((s : Fin sh.levels.length) → Fin (sh.levels.get s).m → Fin (sh.levels.get s).κ → F) ×
  ((s : Fin sh.levels.length) → Fin (2 * (sh.levels.get s).μ) → F) ×
  (Fin sh.aux.κ2 → F) × (Fin sh.NS → F) × (Fin sh.K2 → F)

/-- The `IOP` type every protocol task targets (statement `Fin p → F`, witness `Fin q → F`,
alphabet `F`). P01/P05 construct an inhabitant with `rounds := roundsOf p q sh`. -/
abbrev IOPType (F : Type) (p q : ℕ) (sh : Shape) : Type :=
  IOP (Fin p → F) (Fin q → F) (fun _ => F) (len p q sh) (Rand F p q sh) (Coins F p q sh)

/-! ## 6. Codes (C00 supplies the basis evaluations) -/

/-- Extension point (C00): `basis(β,d,i)(L_d(x))`, the `i`-th novel-basis polynomial at the `x`-th
point of the affine domain of size `2^d`. -/
abbrev BasisEval (F : Type) : Type := (d i : ℕ) → Fin (2 ^ d) → F

/-- Affine evaluation domain `L_d(x) = β_d + Σ_{j<d} bit_j(x) β_j` (SPEC §3.1; INV-7). -/
def dom {F : Type} [Field F] (β : ℕ → F) (d : ℕ) (x : Fin (2 ^ d)) : F :=
  β d + ∑ j : Fin d, if x.val.testBit j then β j else 0

variable {F : Type} [Field F]

/-- `Bas_{d,K}(x)`: the evaluation vector at row `x`. -/
def Bas (b : BasisEval F) (d K : ℕ) (x : Fin (2 ^ d)) : Fin K → F := fun i => b d i x

/-- `Enc_{d,K}(c)[x] = Σ_{i<K} c_i·basis_i(L_d(x))`; linear by definition. -/
def enc (b : BasisEval F) (d K : ℕ) (c : Fin K → F) : Fin (2 ^ d) → F :=
  fun x => ∑ i : Fin K, c i * b d i x

/-- interleaved encoding of `m` columns: row `x`, column `c` -/
def encInter (b : BasisEval F) (d K m : ℕ) (cols : Fin m → Fin K → F) : Fin (2 ^ d) → Fin m → F :=
  fun x c => enc b d K (cols c) x

/-- row-major flattening (cell `x·m + c`, Mathlib `finProdFinEquiv`) -/
def flatten {n m : ℕ} (y : Fin n → Fin m → F) : Fin (n * m) → F :=
  fun i => y (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def unflatten {n m : ℕ} (z : Fin (n * m) → F) : Fin n → Fin m → F :=
  fun x c => z (finProdFinEquiv (x, c))

variable [DecidableEq F]

/-- number of rows on which two interleaved words differ -/
def disagreeRows {n m : ℕ} (y y' : Fin n → Fin m → F) : ℕ :=
  (Finset.univ.filter fun x => ∃ c, y x c ≠ y' x c).card

/-- `Close^m_δ(cols, y)` with `δ = rad/2^d`: at most `rad` rows disagree. -/
def Close (b : BasisEval F) (d K m rad : ℕ) (cols : Fin m → Fin K → F)
    (y : Fin (2 ^ d) → Fin m → F) : Prop :=
  disagreeRows (encInter b d K m cols) y ≤ rad

/-- rows on which every column of `Enc^m cols` agrees with `y` (G04_final `agreeSet`) -/
def agreeRows (b : BasisEval F) (d K m : ℕ) (cols : Fin m → Fin K → F)
    (y : Fin (2 ^ d) → Fin m → F) : Finset (Fin (2 ^ d)) :=
  Finset.univ.filter fun x => ∀ c, encInter b d K m cols x c = y x c

/-- Radius form = agreement-count form with `need = n - rad` (G04_final `Close enc need`). -/
theorem close_iff_agree (b : BasisEval F) (d K m rad : ℕ) (cols : Fin m → Fin K → F)
    (y : Fin (2 ^ d) → Fin m → F) :
    Close b d K m rad cols y ↔ 2 ^ d ≤ (agreeRows b d K m cols y).card + rad := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 ^ d))))
    (fun x => ∀ c, encInter b d K m cols x c = y x c)
  have hneg : (Finset.univ.filter fun x : Fin (2 ^ d) =>
      ¬ ∀ c, encInter b d K m cols x c = y x c) =
      Finset.univ.filter fun x => ∃ c, encInter b d K m cols x c ≠ y x c := by
    ext x; simp [not_forall]
  rw [hneg, Finset.card_univ, Fintype.card_fin] at h
  unfold Close disagreeRows agreeRows
  omega

/-- ANALYSIS decoder `dec^m_s` (states/claims only; never the extractor): the unique close
message, or `none`. Classical. (The EXPLICIT decoder is not part of this interface: D-4.) -/
noncomputable def decSpec (b : BasisEval F) (d K m rad : ℕ) (y : Fin (2 ^ d) → Fin m → F) :
    Option (Fin m → Fin K → F) := by
  classical
  exact if h : ∃! v, Close b d K m rad v y then some h.exists.choose else none

/-! ## 7. LAY-DP column layout, reshape, `wpart`, folding -/

/-- body cell `j` sits at index `j` -/
def bodyPos (l : LevelShape) (j : Fin l.body) : Fin l.K :=
  ⟨j, by have := j.isLt; unfold LevelShape.K; omega⟩

/-- pad `j` sits at the aligned high block `B + j` (kernel zero here; PAD(s) acts here) -/
def padPos (l : LevelShape) (j : Fin l.κ) : Fin l.K :=
  ⟨l.body + j, by have := j.isLt; unfold LevelShape.K; omega⟩

/-- carried cell `j` sits at `B + κ + j` -/
def carriedPos (l : LevelShape) (j : Fin l.carried) : Fin l.K :=
  ⟨l.body + l.κ + j, by have := j.isLt; unfold LevelShape.K; omega⟩

/-- `W2` coefficient layout (pad-first): pad `j` at `j`, message cell `k` at `κ2 + k` -/
def w2PadPos (sh : Shape) (j : Fin sh.aux.κ2) : Fin sh.K2 :=
  ⟨j, by have := j.isLt; unfold Shape.K2; omega⟩

/-- zero-extended read of a finite vector -/
def vecD {K : ℕ} (v : Fin K → F) (i : ℕ) : F := if h : i < K then v ⟨i, h⟩ else 0

/-- LAY-DP column `c` from a body source, a carried source and the column's pads:
`body_c = body[c·B, (c+1)·B)`, `carried_c = car[c·C, (c+1)·C)`. -/
def layoutCol (l : LevelShape) (body car : ℕ → F) (pads : Fin l.κ → F) (c : ℕ) : Fin l.K → F :=
  fun i =>
    if h : i.val < l.body then body (c * l.body + i)
    else if h' : i.val < l.body + l.κ then pads ⟨i - l.body, by omega⟩
    else car (c * l.carried + (i - l.body - l.κ))

/-- level 0 (SPEC §3.3): bodies `msg1[c·B0, …)`, overflow `msg1[m0B0 + c·C0, …)`;
`msg1` must be zero beyond `N1`. -/
def placeLevel0 (l0 : LevelShape) (msg1 : ℕ → F) (pads : Fin l0.m → Fin l0.κ → F) :
    Fin l0.m → Fin l0.K → F :=
  fun c => layoutCol l0 msg1 (fun k => msg1 (l0.m * l0.body + k)) (pads c) c

/-- level `s ≥ 1` from the folded vector `v ∈ F^{K_{s-1}}`: exact body reshape, carried =
`v[B_{s-1}, K_{s-1})` zero-filled. With `pads = 0` this is the new kernel (INV-4). -/
def placeNext (prev l : LevelShape) (v : Fin prev.K → F) (pads : Fin l.m → Fin l.κ → F) :
    Fin l.m → Fin l.K → F :=
  fun c => layoutCol l (vecD v) (fun k => vecD v (prev.body + k)) (pads c) c

omit [Field F] [DecidableEq F] in
theorem layoutCol_of_body (l : LevelShape) (body car : ℕ → F) (pads : Fin l.κ → F) (c : ℕ)
    (i : Fin l.K) (h : (i : ℕ) < l.body) : layoutCol l body car pads c i = body (c * l.body + i) := by
  simp [layoutCol, h]

omit [Field F] [DecidableEq F] in
theorem layoutCol_of_carried (l : LevelShape) (body car : ℕ → F) (pads : Fin l.κ → F) (c : ℕ)
    (i : Fin l.K) (h : l.body + l.κ ≤ (i : ℕ)) :
    layoutCol l body car pads c i = car (c * l.carried + (i - l.body - l.κ)) := by
  have h1 : ¬ (i : ℕ) < l.body := by omega
  have h2 : ¬ (i : ℕ) < l.body + l.κ := by omega
  simp [layoutCol, h1, h2]

omit [Field F] [DecidableEq F] in
/-- INV-4 shape: the pad block of a LAY-DP column holds exactly the pads (kernel: pads = 0). -/
theorem layoutCol_padPos (l : LevelShape) (body car : ℕ → F) (pads : Fin l.κ → F) (c : ℕ)
    (j : Fin l.κ) : layoutCol l body car pads c (padPos l j) = pads j := by
  have hj := j.isLt
  have h1 : ¬ ((padPos l j : ℕ) < l.body) := by simp [padPos]
  have h2 : (padPos l j : ℕ) < l.body + l.κ := by simp only [padPos]; omega
  simp only [layoutCol]
  rw [dif_neg h1, dif_pos h2]
  congr 1; apply Fin.ext; simp [padPos]

/-- level-0 message cell `msg1[i]` from decoded columns (SPEC §7.3 `wpart`, LAY-DP):
bodies column-major, then the overflow column-major. -/
def msgCell (l0 : LevelShape) (v : Fin l0.m → Fin l0.K → F) (i : ℕ) : F :=
  if hb : 0 < l0.body ∧ i < l0.m * l0.body then
    v ⟨i / l0.body, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm l0.body l0.m]; exact hb.2)⟩
      (bodyPos l0 ⟨i % l0.body, Nat.mod_lt _ hb.1⟩)
  else if hc : 0 < l0.carried ∧ i - l0.m * l0.body < l0.m * l0.carried then
    v ⟨(i - l0.m * l0.body) / l0.carried,
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm l0.carried l0.m]; exact hc.2)⟩
      (carriedPos l0 ⟨(i - l0.m * l0.body) % l0.carried, Nat.mod_lt _ hc.1⟩)
  else 0

/-- `wpart`: the witness part `msg1[0..q)` -/
def wpart (l0 : LevelShape) (q : ℕ) (v : Fin l0.m → Fin l0.K → F) : Fin q → F :=
  fun i => msgCell l0 v i

omit [DecidableEq F] in
/-- `wpart` inverts the level-0 placement on the whole message region (honest round trip). -/
theorem msgCell_placeLevel0 (l0 : LevelShape) (msg1 : ℕ → F) (pads : Fin l0.m → Fin l0.κ → F)
    (hB : 0 < l0.body) (i : ℕ) (hi : i < l0.m * (l0.body + l0.carried)) :
    msgCell l0 (placeLevel0 l0 msg1 pads) i = msg1 i := by
  unfold msgCell
  by_cases h1 : i < l0.m * l0.body
  · rw [dif_pos ⟨hB, h1⟩]
    simp only [placeLevel0]
    rw [layoutCol_of_body _ _ _ _ _ _ (by simp [bodyPos]; exact Nat.mod_lt _ hB)]
    congr 1
    simp only [bodyPos]
    exact Nat.div_add_mod' i l0.body
  · rw [dif_neg (fun h => h1 h.2)]
    have hlt : i - l0.m * l0.body < l0.m * l0.carried := by
      rw [Nat.mul_add] at hi; omega
    have hC : 0 < l0.carried := by
      rcases Nat.eq_zero_or_pos l0.carried with h | h
      · rw [h] at hlt; simp at hlt
      · exact h
    rw [dif_pos ⟨hC, hlt⟩]
    simp only [placeLevel0]
    rw [layoutCol_of_carried _ _ _ _ _ _ (by simp [carriedPos])]
    have hd := Nat.div_add_mod' (i - l0.m * l0.body) l0.carried
    congr 1
    simp only [carriedPos]
    omega

/-- one fold step, top bit first: `fold_θ(cols)[i] = cols[i] + θ(cols[i] + cols[i+m])` -/
def foldOnce {V : Type} [Add V] [SMul F V] (θ : F) {m : ℕ} (cols : Fin (2 * m) → V) : Fin m → V :=
  fun i => cols ⟨i, by have := i.isLt; omega⟩ +
    θ • (cols ⟨i, by have := i.isLt; omega⟩ + cols ⟨i + m, by have := i.isLt; omega⟩)

/-- fold all columns with `θ_1, θ_2, …` (θ_1 binds the top bit; INV-5 binds all bits) -/
def foldAll {V : Type} [Add V] [SMul F V] : (θs : List F) → (Fin (2 ^ θs.length) → V) → V
  | [], cols => cols ⟨0, by simp⟩
  | θ :: rest, cols =>
      foldAll rest (foldOnce θ (fun i => cols (Fin.cast (by rw [List.length_cons, pow_succ,
        Nat.mul_comm]) i)))

/-- column weights `eqw(θ)_c` with `foldAll θs cols = Σ_c eqw(θ)_c · cols_c` -/
def eqw (θs : List F) : Fin (2 ^ θs.length) → F :=
  fun c => foldAll θs (fun c' => if c' = c then (1 : F) else 0)

/-! ## 8. Polynomial views (SM block, INV-2) -/

/-- `i`-th coin of a finite coin vector, zero outside -/
def coin {k : ℕ} (M : Fin k → F) (i : ℕ) : F := if h : i < k then M ⟨i, h⟩ else 0

def thetaAt {μ : ℕ} (θ : Fin μ → F) (k : ℕ) : F := if h : k < μ then θ ⟨k, h⟩ else 0

/-- `∏_{l > j} X_l` (0-based indices) -/
def suffixProd {μ : ℕ} (X : Fin μ → F) (j : ℕ) : F :=
  ∏ l ∈ Finset.univ.filter (fun l : Fin μ => j < l.val), X l

/-- Front mask `M(X) = tail + Σ_j s_j(X_{j-1}) ∏_{i ≥ j} X_i`, `s_j(Y) = Σ_{e=1}^3 m_{j,e} Y^e`;
coin layout `m_{j,e}` at `3(j-1)+(e-1)`, tail at `3ℓ` (SPEC §4). -/
def frontMask (ℓ : ℕ) (M : Fin (3 * ℓ + 1) → F) (X : Fin ℓ → F) : F :=
  coin M (3 * ℓ) +
    ∑ j : Fin ℓ, (∑ e : Fin 3, coin M (3 * j.val + e.val) * X j ^ (e.val + 1)) * suffixProd X j

/-- Stage-mask univariates (INV-2): `s_1(Y) = m_1(Y²+Y)`, `s_j(Y) = m_{j,1}Y + m_{j,2}Y²`;
coin layout `(m_1, m_{2,1}, m_{2,2}, …, m_{μ,1}, m_{μ,2}, tail)`; `j` is 1-based. -/
def stageUni (μ : ℕ) (M : Fin (2 * μ) → F) (j : ℕ) (Y : F) : F :=
  if j = 1 then coin M 0 * (Y ^ 2 + Y) else coin M (2 * j - 3) * Y + coin M (2 * j - 2) * Y ^ 2

/-- tail coin; a `μ = 0` stage has no mask and no tail coin (INV-2, SMR-C5) -/
def stageTail (μ : ℕ) (M : Fin (2 * μ) → F) : F := if μ = 0 then 0 else coin M (2 * μ - 1)

/-- `M_s(X) = tail + Σ_{j=1}^{μ} s_j(X_j) ∏_{l>j} X_l` -/
def Mstage (μ : ℕ) (M : Fin (2 * μ) → F) (X : Fin μ → F) : F :=
  stageTail μ M + ∑ j : Fin μ, stageUni μ M (j.val + 1) (X j) * suffixProd X j

/-- coefficient vector of `M_s(θ)` in the coins (the `σ2` update on the `M_s` cells, SPEC §5) -/
def maskCoeff (μ : ℕ) (θ : Fin μ → F) : Fin (2 * μ) → F := fun i =>
  if i.val + 1 = 2 * μ then 1
  else if i.val = 0 then (thetaAt θ 0 ^ 2 + thetaAt θ 0) * suffixProd θ 0
  else if i.val % 2 = 1 then thetaAt θ ((i.val + 1) / 2) * suffixProd θ ((i.val + 1) / 2)
  else thetaAt θ (i.val / 2) ^ 2 * suffixProd θ (i.val / 2)

/-- compressed front message `(c0, c2, c3)`; verifier sets `c1 := run + c2 + c3` (char 2) -/
abbrev FrontMsg (F : Type) : Type := F × F × F
/-- compressed fold message `(c0, c2)`; verifier sets `c1 := run + c2` (char 2) -/
abbrev FoldMsg (F : Type) : Type := F × F

def frontStep (run : F) (msg : FrontMsg F) (α : F) : F :=
  msg.1 + (run + msg.2.1 + msg.2.2) * α + msg.2.1 * α ^ 2 + msg.2.2 * α ^ 3

def foldStep (run : F) (msg : FoldMsg F) (θ : F) : F :=
  msg.1 + (run + msg.2) * θ + msg.2 * θ ^ 2

/-! ## 9. Stage statements and witnesses (data; the claim family `D_{s,j}` is R00's) -/

/-- after `η`: hidden linear claim `⟨f1,σ1⟩ + ⟨f2,σ2⟩ = µ` -/
structure LinStmt (F : Type) (m0 K0 K2 : ℕ) where
  σ1 : Fin m0 → Fin K0 → F
  σ2 : Fin K2 → F
  μ : F

structure LinWit (F : Type) (m0 K0 K2 : ℕ) where
  f1 : Fin m0 → Fin K0 → F
  f2 : Fin K2 → F

def LinStmt.Holds {m0 K0 K2 : ℕ} (st : LinStmt F m0 K0 K2) (w : LinWit F m0 K0 K2) : Prop :=
  (∑ c, ∑ i, w.f1 c i * st.σ1 c i) + ∑ i, w.f2 i * st.σ2 i = st.μ

/-- inside stage `s` after `j` folds (`cols = m_s / 2^j`): kernel, `σ2^{(s)}`, running claim, θs -/
structure StageStmt (F : Type) (cols K K2 : ℕ) where
  s : ℕ
  j : ℕ
  kernel : Fin cols → Fin K → F
  σ2 : Fin K2 → F
  run : F
  θ : List F

structure StageWit (F : Type) (cols K K2 : ℕ) where
  v : Fin cols → Fin K → F
  f2 : Fin K2 → F

/-- stage boundary (fully folded, one column): `⟨v,k'⟩ + ⟨f2,σ2^{(s+1)}⟩ = run` -/
def StageStmt.BoundaryHolds {K K2 : ℕ} (st : StageStmt F 1 K K2) (w : StageWit F 1 K K2) : Prop :=
  (∑ i, w.v 0 i * st.kernel 0 i) + ∑ i, w.f2 i * st.σ2 i = st.run

/-- terminal blinder objects: `G_a = Enc_{S-1}(g_a)`, `G2 = Enc_2(g2)`, `µ'` (string of round `k-1`) -/
structure BlinderMsg (F : Type) (nA n2 : ℕ) where
  Ga : Fin nA → F
  G2 : Fin n2 → F
  μ' : F

/-- terminal responses `u_a = g_a + γ v^{(S)}`, `u2 = g2 + γ f2` (string of round `k`) -/
structure TerminalMsg (F : Type) (NS K2 : ℕ) where
  ua : Fin NS → F
  u2 : Fin K2 → F

/-- terminal statement (after the last folds): `k'`, `σ2`, `run`, blinder scalar `µ'`, `γ` -/
structure TermStmt (F : Type) (NS K2 : ℕ) where
  k' : Fin NS → F
  σ2 : Fin K2 → F
  run : F
  μ' : F
  γ : F

/-- terminal linear check: `⟨u_a,k'⟩ + ⟨u2,σ2⟩ = µ' + γ·run` -/
def TermStmt.Check {NS K2 : ℕ} (st : TermStmt F NS K2) (u : TerminalMsg F NS K2) : Prop :=
  (∑ i, u.ua i * st.k' i) + ∑ i, u.u2 i * st.σ2 i = st.μ' + st.γ * st.run

/-! ## 10. Extractor access (decoder-free), read bounds, simulator coins, cost counts -/

/-- The level-0 word `W1 = Π₁` as rows × columns (row-major; `len_one`). -/
def firstWord (p q : ℕ) (sh : Shape)
    (pf : Seq (ProofString (fun _ => F) (len p q sh)) (roundsOf p q sh)) :
    Fin sh.level0.n → Fin sh.level0.m → F :=
  unflatten (fun i => pf ⟨0, roundsOf_pos p q sh⟩ (Fin.cast (len_one p q sh).symm i))

/-- Review-typed extractor (`C := Unit`, G04-D2) from ANY core acting on `Π₁` only. I04 sets
`core := extractCore (C07's explicit decoder) enc (n0 - rad0) (wpart l0 q) 0` (G04_final); the
decoder choice (D-4) is not part of this interface. -/
def extractVia (p q : ℕ) (sh : Shape) (core : (Fin sh.level0.n → Fin sh.level0.m → F) → Fin q → F) :
    (Fin p → F) → Seq (ProofString (fun _ => F) (len p q sh)) (roundsOf p q sh) → Unit →
      (Fin q → F) :=
  fun _ pf _ => core (firstWord p q sh pf)

omit [Field F] [DecidableEq F] in
/-- access law: any `extractVia` depends on nothing but `Π₁` -/
theorem extractVia_reads_only_first (p q : ℕ) (sh : Shape)
    (core : (Fin sh.level0.n → Fin sh.level0.m → F) → Fin q → F)
    (x x' : Fin p → F) (pf pf' : Seq (ProofString (fun _ => F) (len p q sh)) (roundsOf p q sh))
    (h : pf ⟨0, roundsOf_pos p q sh⟩ = pf' ⟨0, roundsOf_pos p q sh⟩) (c c' : Unit) :
    extractVia p q sh core x pf c = extractVia p q sh core x' pf' c' := by
  simp only [extractVia, firstWord, h]

/-- declared per-string read bound (distinct cells; V01 proves it for every `ρ` and proof) -/
def queriesOf (sh : Shape) : RoundKind → ℕ
  | .commitW1 _ _ => sh.level0.m * sh.level0.t
  | .maskSum => 1
  | .front _ => 3
  | .commitW2 _ => sh.aux.t2
  | .gadget => 2
  | .fold _ _ => 2
  | .switch s _ _ _ => (sh.levelAt (s + 1)).m * (sh.levelAt (s + 1)).t
  | .blinders _ => sh.last.t + sh.aux.t2 + 1
  | .terminal c _ _ _ _ => c
  | .barrier => 0

def queries (p q : ℕ) (sh : Shape) : ℕ → (Fin p → F) → ℕ :=
  fun r _ => queriesOf sh (roundKind (ell p q) sh r)

/-- Fixed-size simulator coin space (superset of SPEC §9's `Y`: one row slot per query, not per
DISTINCT query; M03 decides the use). -/
abbrev SimCoins (F : Type) (ℓ : ℕ) (sh : Shape) : Type :=
  (Fin (3 * ℓ + 1) → F) × (F × F) ×
  ((s : Fin sh.levels.length) → Fin (sh.levels.get s).t → Fin (sh.levels.get s).m → F) ×
  ((s : Fin sh.levels.length) → Fin (sh.levels.get s).μ → FoldMsg F) ×
  (Fin sh.aux.t2 → F) × (Fin sh.NS → F) × (Fin sh.K2 → F)

/-- E01 cost interface: exact field-cell counts (SPEC §12.2 / E00 FC-1..FC-4, FC-12). -/
def oracleCells (sh : Shape) : ℕ :=
  sh.level0.n * sh.level0.m + sh.n2 + ((sh.levels.drop 1).map fun l => l.n * l.m).sum +
    sh.last.n + sh.n2

def messageCells (ℓ : ℕ) (sh : Shape) : ℕ := 3 * ℓ + 3 + 2 * sh.sumMu + 1 + sh.NS + sh.K2

def readBound (ℓ : ℕ) (sh : Shape) : ℕ :=
  3 * ℓ + 3 + 2 * sh.sumMu + (sh.levels.map fun l => l.m * l.t).sum + 1 + sh.NS + sh.K2 +
    sh.last.t + 2 * sh.aux.t2

def proverCoinCells (ℓ : ℕ) (sh : Shape) : ℕ :=
  3 * ℓ + 3 + (sh.levels.map fun l => l.m * l.κ + 2 * l.μ).sum + sh.aux.κ2 + sh.NS + sh.K2

def verifierFieldChallenges (ℓ : ℕ) (sh : Shape) : ℕ :=
  2 * ℓ + 3 + sh.sumMu + 1 + ((sh.levels.dropLast).map LevelShape.t).sum

def verifierIndexChallenges (sh : Shape) : ℕ := (sh.levels.map LevelShape.t).sum + sh.aux.t2

/-! ## 11. Inhabited small examples (GF(2^8)) -/

/-- `S = 1`, `μ0 = 0` (B0 base case under LAY-DP): `p = q = 1`, `ℓ = 1`, `N1 = 5`;
level `(m,B,κ,C,K,n) = (1,4,1,1,6,8)`; `W2` `(K2,n2) = (5,8)`. -/
def shapeB0 : Shape where
  levels := [{ μ := 0, body := 4, κ := 1, carried := 1, d := 3, rad := 1, t := 1 }]
  aux := { κ2 := 1, d2 := 3, rad2 := 1, t2 := 1 }

/-- Two-level LAY-DP: level 0 `(m,B,κ,C,K,n) = (2,2,1,1,4,8)` (`2·(2+1) ≥ 5`), level 1
`(2,1,1,1,3,8)` (`2·1 = 2`, `2·1 ≥ 1+1`); `W2` `(K2,n2) = (9,16)`. -/
def shapeS2 : Shape where
  levels := [{ μ := 1, body := 2, κ := 1, carried := 1, d := 3, rad := 2, t := 1 },
             { μ := 1, body := 1, κ := 1, carried := 1, d := 3, rad := 2, t := 1 }]
  aux := { κ2 := 1, d2 := 4, rad2 := 3, t2 := 1 }

/-- Archived v3-layout dimensions (level-1 message region 2 = ⌈4/2⌉, pads appended, no carried):
REJECTED by LAY-DP (`m_1·B_1 = 4 ≠ B_0 = 3`, `B_0 = 3` not a power of two). -/
def shapeV3dims : Shape where
  levels := [{ μ := 1, body := 3, κ := 1, carried := 0, d := 3, rad := 2, t := 1 },
             { μ := 1, body := 2, κ := 1, carried := 0, d := 3, rad := 2, t := 1 }]
  aux := { κ2 := 1, d2 := 4, rad2 := 3, t2 := 1 }

theorem ell_one_one : ell 1 1 = 1 := Nat.clog_pow 2 1 (by norm_num)

theorem N1_one_one : N1 1 1 = 5 := by simp [N1, ell_one_one]

theorem shapeB0_adm : ShapeAdm 5 8 shapeB0 := by decide
theorem shapeS2_adm : ShapeAdm 5 8 shapeS2 := by decide
theorem shapeV3dims_not_adm : ¬ ShapeAdm 5 8 shapeV3dims := by decide

/-- Q4 parameter: the default (A, 512) holds; reading (C) with a tiny bound is a real constraint. -/
theorem shapeS2_terminal_default : TerminalOK {} shapeS2 := by decide
theorem shapeS2_terminal_C_fails : ¬ TerminalOK { reading := .uaPlusU2, bound := 11 } shapeS2 := by
  decide

/-- round counts from the generic formula: `ℓ+6 = 7` (`S = 1`, `μ0 = 0`) and `ℓ+5+Σμ+S = 10` -/
theorem rounds_shapeB0 : roundsOf 1 1 shapeB0 = 7 := by
  rw [roundsOf_eq _ _ _ (by decide), ell_one_one]; decide
theorem rounds_shapeS2 : roundsOf 1 1 shapeS2 = 10 := by
  rw [roundsOf_eq _ _ _ (by decide), ell_one_one]; decide

/-- the whole `S = 2` schedule, kind by kind (fold(0,1)=6, switch 0=7, fold(1,1)=8, k-1, k) -/
theorem schedule_shapeS2 : schedule 1 shapeS2 =
    [.commitW1 16 1, .maskSum, .front 1, .commitW2 16, .gadget, .fold 0 1, .switch 0 16 1 3,
     .fold 1 1, .blinders 25, .terminal 12 1 3 1 4] := by decide

/-- cell bookkeeping agrees with the schedule (E01 FC-1/FC-3 form) on the example -/
theorem cells_shapeS2 :
    ((schedule 1 shapeS2).map RoundKind.cells).sum =
      oracleCells shapeS2 + messageCells 1 shapeS2 := by decide

/-- GF(2^8) as the example finite characteristic-two field. -/
abbrev GF8 := GaloisField 2 8
noncomputable instance : Fintype GF8 := Fintype.ofFinite _
noncomputable instance : DecidableEq GF8 := Classical.decEq _

theorem gf8_card : Fintype.card GF8 = 2 ^ 8 := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 8 (by decide)

noncomputable def gf8Basis : Module.Basis (Fin 8) (ZMod 2) GF8 :=
  Module.finBasisOfFinrankEq (ZMod 2) GF8 (GaloisField.finrank 2 (by decide))

noncomputable def gf8Field : FieldShape GF8 where
  e := 8
  card_eq := gf8_card
  β := fun i => if h : i < 8 then gf8Basis ⟨i, h⟩ else 0

theorem gf8_betaIndependent : BetaIndependent gf8Field.e gf8Field.β := by
  show ∀ s : Finset (Fin 8), s.Nonempty → ∑ i ∈ s, gf8Field.β i ≠ 0
  intro s hs hsum
  have hli := (linearIndependent_iff'.mp gf8Basis.linearIndependent) s (fun _ => (1 : ZMod 2))
  obtain ⟨i, hi⟩ := hs
  have hβ : ∀ j : Fin 8, gf8Field.β (j : ℕ) = gf8Basis j := fun j => by simp [gf8Field]
  have key : ∑ j ∈ s, (1 : ZMod 2) • gf8Basis j = 0 := by
    simp only [one_smul]
    rw [← hsum]
    exact Finset.sum_congr rfl (fun j _ => (hβ j).symm)
  exact one_ne_zero (hli key i hi)

/-- The proposed structures are inhabited: two admissible parameter bundles over GF(2^8),
with the default Q4 accounting. -/
noncomputable def paramsB0 : Params GF8 1 1 where
  field := gf8Field
  shape := shapeB0
  adm := ⟨by norm_num, by rw [N1_one_one]; exact shapeB0_adm⟩
  basisIndep := gf8_betaIndependent
  terminalOK := by decide
  knowledgeBudget := 1 / 2

noncomputable def paramsS2 : Params GF8 1 1 where
  field := gf8Field
  shape := shapeS2
  adm := ⟨by norm_num, by rw [N1_one_one]; exact shapeS2_adm⟩
  basisIndep := gf8_betaIndependent
  terminalOK := shapeS2_terminal_default
  knowledgeBudget := 1 / 2

/-- Every Review instance the contract asks for resolves on the example. -/
noncomputable example : Fintype (Coins GF8 1 1 shapeS2) := inferInstance
example : Nonempty (Coins GF8 1 1 shapeS2) := inferInstance
noncomputable example (j : ℕ) : Fintype (Rand GF8 1 1 shapeS2 j) := inferInstance
example (j : ℕ) : Nonempty (Rand GF8 1 1 shapeS2 j) := inferInstance
noncomputable example : Fintype (SimCoins GF8 1 shapeS2) := inferInstance
example : Type := IOPType GF8 1 1 shapeS2

end Bsm
end Zook.Char2

open Zook.Char2.Bsm in
#print axioms card_nonzeroChal
open Zook.Char2.Bsm in
#print axioms length_schedule
open Zook.Char2.Bsm in
#print axioms roundKind_W2
open Zook.Char2.Bsm in
#print axioms len_one
open Zook.Char2.Bsm in
#print axioms close_iff_agree
open Zook.Char2.Bsm in
#print axioms layoutCol_padPos
open Zook.Char2.Bsm in
#print axioms layoutCol_of_carried
open Zook.Char2.Bsm in
#print axioms msgCell_placeLevel0
open Zook.Char2.Bsm in
#print axioms extractVia_reads_only_first
open Zook.Char2.Bsm in
#print axioms shapeB0_adm
open Zook.Char2.Bsm in
#print axioms shapeS2_adm
open Zook.Char2.Bsm in
#print axioms shapeV3dims_not_adm
open Zook.Char2.Bsm in
#print axioms shapeS2_terminal_default
open Zook.Char2.Bsm in
#print axioms shapeS2_terminal_C_fails
open Zook.Char2.Bsm in
#print axioms rounds_shapeB0
open Zook.Char2.Bsm in
#print axioms rounds_shapeS2
open Zook.Char2.Bsm in
#print axioms schedule_shapeS2
open Zook.Char2.Bsm in
#print axioms cells_shapeS2
open Zook.Char2.Bsm in
#print axioms gf8_betaIndependent
open Zook.Char2.Bsm in
#print axioms paramsB0
open Zook.Char2.Bsm in
#print axioms paramsS2
