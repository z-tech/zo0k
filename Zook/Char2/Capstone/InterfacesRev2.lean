import Zook.Char2.Capstone.GenericTargets
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.PNat.Basic
import LinearCodes.NovelBasis

/-!
# Interfaces REVISION 2 (DRAFT, G06 drafter) — code-generic `B^sm[Σ]`

Scratch proposal under `the design notes/`; the coordinator installs it as
`Zook.Char2/Capstone/Interfaces.lean` rev 2 (namespace `Zook.Char2.Bsm`; here `Zook.Char2.Bsm2`) with a
consumer recheck. Checked by `lake env lean the design notes`.

What changes against rev 1 (sha `0be60aff…`):
* **Codes are abstract.** A code family is generator rows `CodeFam F := (n : ℕ+) → (K : ℕ) →
  Fin n → Fin K → F` (rev 1: `BasisEval F := (d i : ℕ) → Fin (2^d) → F`). `enc` is linear by
  definition; `Bas` is the generator row. Block lengths are arbitrary positive `ℕ+` (rev 1:
  `2^d`); every per-level object (`QueryTuple`, words, `Close`, `decSpec`) is stated over `Fin n`.
* **Per-level code record** `LevelCode` = (block length `n`, dimension `K`, generator rows, pad
  region `[padStart, padStart+padLen)`, radius `rad`), and the four CODE HYPOTHESES as `Prop`
  DEFINITIONS (never fields): `Inj`, `U` (unique decoding of every interleaving: `2·rad < dist`),
  `CA w e` (correlated agreement on an affine line at width `w`, count `e`; `ε = e/|F|` is the
  LEDGER's, not the interface's), `PAD` (per-column pad surjectivity at `≤ padLen` rows).
* **Admissibility is code-free** (`ShapeAdm`): `K ≤ n`, `rad < n`, `1 ≤ t ≤ κ`, LAY-DP steps,
  level-0 capacity. The RS-specific clauses (`n = 2^d`, `d+1 ≤ e`, `2rad+K ≤ n`, power-of-two body,
  `κ ≤ B`, `BetaIndependent`) move to the RS INSTANCE (`RSLevel`, `RSParams`).
* Unchanged: LAY-DP layout and the ONE index map `msgCell`/`wpart` (O11), fold/mask algebra,
  stage objects, coins, `extractVia`, Q4 `TerminalAcct` parameter, `privacyBudget = 0`. D-4 (decoder)
  and G-4 (ledger/CA counts) stay OUT.
-/

namespace Zook.Char2
namespace Bsm2

open IOPContract
open scoped BigOperators

/-! ## 0. Challenge types -/

abbrev FullChal (F : Type) : Type := F
abbrev NonzeroChal (F : Type) [Zero F] : Type := {x : F // x ≠ 0}
abbrev Barrier : Type := PUnit

/-- `t` query positions in a code of length `n` (any `n ≥ 1`), WITH replacement (INV-6). -/
abbrev QueryTuple (t : ℕ) (n : ℕ+) : Type := Fin t → Fin n

instance (n : ℕ+) : Nonempty (Fin (n : ℕ)) := ⟨⟨0, n.pos⟩⟩
instance (t : ℕ) (n : ℕ+) : Nonempty (QueryTuple t n) := ⟨fun _ => ⟨0, n.pos⟩⟩
/-! ## 1. Numeric helpers -/

def IsPow2Le (bound n : ℕ) : Prop := ∃ k ∈ List.range (bound + 1), 2 ^ k = n
instance (bound n : ℕ) : Decidable (IsPow2Le bound n) := by unfold IsPow2Le; infer_instance

def ell (p q : ℕ) : ℕ := Nat.clog 2 (p + q)
def N1 (p q : ℕ) : ℕ := q + 3 * ell p q + 1

/-! ## 2. Circuit index (unchanged) -/

abbrev Entry (F : Type) (p q : ℕ) : Type := (Fin p ⊕ Fin q) × (Fin p ⊕ Fin q) × F

structure SparseIndex (F : Type) (p q : ℕ) where
  A : List (Entry F p q)
  B : List (Entry F p q)
  C : List (Entry F p q)

def denoteMat {F : Type} [Field F] {p q : ℕ} (es : List (Entry F p q)) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) F :=
  fun i j => ((es.filter fun e => decide (e.1 = i ∧ e.2.1 = j)).map fun e => e.2.2).sum

def SparseIndex.denote {F : Type} [Field F] {p q : ℕ} (idx : SparseIndex F p q) :
    Zook.Char2.Capstone.Generic.ConstraintSystem F p q :=
  ⟨denoteMat idx.A, denoteMat idx.B, denoteMat idx.C⟩

/-! ## 3. Shape (code-free numeric data), terminal accounting, admissibility -/

/-- One level `s` (oracle `O_s`, `O_0 = W1`): LAY-DP column `(body ‖ κ pads ‖ carried)` of
dimension `K = B + κ + C`, encoded by THE level code of length `n` (any `n ≥ 1`). -/
structure LevelShape where
  μ : ℕ
  body : ℕ
  κ : ℕ
  carried : ℕ
  /-- block length of the level code (rev 1: `2^d`) -/
  n : ℕ+
  /-- decoding radius in rows (`δ = rad/n`) -/
  rad : ℕ
  t : ℕ
  deriving DecidableEq, Repr, Inhabited

namespace LevelShape
variable (l : LevelShape)
def m : ℕ := 2 ^ l.μ
def K : ℕ := l.body + l.κ + l.carried
def δ : ℚ := (l.rad : ℚ) / (l.n : ℚ)
end LevelShape

structure AuxShape where
  κ2 : ℕ
  n2 : ℕ+
  rad2 : ℕ
  t2 : ℕ
  deriving DecidableEq, Repr, Inhabited

structure Shape where
  levels : List LevelShape
  aux : AuxShape
  deriving DecidableEq, Repr

namespace Shape
variable (sh : Shape)
def S : ℕ := sh.levels.length
def level0 : LevelShape := sh.levels.headD default
def last : LevelShape := sh.levels.getLastD default
def levelAt (s : ℕ) : LevelShape := sh.levels.getD s default
def sumMu : ℕ := (sh.levels.map LevelShape.μ).sum
def K2 : ℕ := sh.aux.κ2 + 4 + 2 * sh.sumMu + sh.S
def n2 : ℕ+ := sh.aux.n2
def δ2 : ℚ := (sh.aux.rad2 : ℚ) / (sh.aux.n2 : ℚ)
def NS : ℕ := sh.last.K
def maskOffset (s : ℕ) : ℕ := 4 + ((sh.levels.take s).map (fun l => 2 * l.μ + 1)).sum
end Shape

/-- CODE-FREE level admissibility: `K ≤ n`, `rad < n`, `1 ≤ t ≤ κ`, `1 ≤ B` (LAY-DP body; rev 1
had it via `κ ≤ B`). Unique decoding, CA and PAD are code HYPOTHESES (`LevelCode.U/CA/PAD`),
not admissibility. -/
def LevelAdm (l : LevelShape) : Prop := l.K ≤ l.n ∧ l.rad < l.n ∧ 1 ≤ l.t ∧ l.t ≤ l.κ ∧ 1 ≤ l.body
instance (l : LevelShape) : Decidable (LevelAdm l) := by unfold LevelAdm; infer_instance

def Level0Adm (n1 : ℕ) (l : LevelShape) : Prop := n1 ≤ l.m * (l.body + l.carried)

def StepAdm (prev l : LevelShape) : Prop :=
  l.m * l.body = prev.body ∧ prev.κ + prev.carried ≤ l.m * l.carried
instance (prev l : LevelShape) : Decidable (StepAdm prev l) := by unfold StepAdm; infer_instance

def AuxAdm (sh : Shape) : Prop :=
  sh.K2 ≤ sh.aux.n2 ∧ sh.aux.rad2 < sh.aux.n2 ∧ 1 ≤ sh.aux.t2 ∧ sh.aux.t2 ≤ sh.aux.κ2

def ShapeAdm (n1 : ℕ) (sh : Shape) : Prop :=
  sh.levels ≠ [] ∧ (∀ l ∈ sh.levels, LevelAdm l) ∧ AuxAdm sh ∧ Level0Adm n1 sh.level0 ∧
    (∀ pr ∈ sh.levels.zip sh.levels.tail, StepAdm pr.1 pr.2)
instance (n1 : ℕ) (sh : Shape) : Decidable (ShapeAdm n1 sh) := by
  unfold ShapeAdm AuxAdm Level0Adm; infer_instance

def Adm (p q : ℕ) (sh : Shape) : Prop := 2 ≤ p + q ∧ ShapeAdm (N1 p q) sh

inductive TerminalReading where
  | ua
  | body
  | uaPlusU2
  deriving DecidableEq, Repr, Inhabited

def terminalCells : TerminalReading → Shape → ℕ
  | .ua, sh => sh.NS
  | .body, sh => sh.last.body
  | .uaPlusU2, sh => sh.NS + sh.K2

structure TerminalAcct where
  reading : TerminalReading := .ua
  bound : ℕ := 512
  deriving DecidableEq, Repr

def TerminalOK (acct : TerminalAcct) (sh : Shape) : Prop := terminalCells acct.reading sh ≤ acct.bound
instance (acct : TerminalAcct) (sh : Shape) : Decidable (TerminalOK acct sh) := by
  unfold TerminalOK; infer_instance

/-! ## 4. Code family and the per-level code record -/

/-- **Code family**: generator rows of the code of length `n` and dimension `K` (`gen n K x i`
is the `i`-th coefficient's contribution at row `x`). Data only. Two levels with equal `(n,K)`
share a code. RS instance: `rsFam β` (§11). -/
abbrev CodeFam (F : Type) : Type := (n : ℕ+) → (K : ℕ) → Fin n → Fin K → F

section CodeOps
variable {F : Type} [Field F]

/-- generator row `Bas_{n,K}(x)` -/
def Bas (C : CodeFam F) (n : ℕ+) (K : ℕ) (x : Fin n) : Fin K → F := C n K x

/-- `Enc(c)[x] = Σ_i c_i · gen(x,i)`; linear by definition -/
def enc (C : CodeFam F) (n : ℕ+) (K : ℕ) (c : Fin K → F) : Fin n → F :=
  fun x => ∑ i : Fin K, c i * C n K x i

def encInter (C : CodeFam F) (n : ℕ+) (K m : ℕ) (cols : Fin m → Fin K → F) : Fin n → Fin m → F :=
  fun x c => enc C n K (cols c) x

def unflatten {n m : ℕ} (z : Fin (n * m) → F) : Fin n → Fin m → F :=
  fun x c => z (finProdFinEquiv (x, c))

variable [DecidableEq F]

def disagreeRows {n m : ℕ} (y y' : Fin n → Fin m → F) : ℕ :=
  (Finset.univ.filter fun x => ∃ c, y x c ≠ y' x c).card

def Close (C : CodeFam F) (n : ℕ+) (K m rad : ℕ) (cols : Fin m → Fin K → F) (y : Fin n → Fin m → F) :
    Prop :=
  disagreeRows (encInter C n K m cols) y ≤ rad

def agreeRows (C : CodeFam F) (n : ℕ+) (K m : ℕ) (cols : Fin m → Fin K → F) (y : Fin n → Fin m → F) :
    Finset (Fin n) :=
  Finset.univ.filter fun x => ∀ c, encInter C n K m cols x c = y x c

/-- radius form = agreement-count form (`need = n − rad`), rev 1 `close_iff_agree` on `Fin n` -/
theorem close_iff_agree (C : CodeFam F) (n : ℕ+) (K m rad : ℕ) (cols : Fin m → Fin K → F)
    (y : Fin n → Fin m → F) :
    Close C n K m rad cols y ↔ (n : ℕ) ≤ (agreeRows C n K m cols y).card + rad := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n)))
    (fun x => ∀ c, encInter C n K m cols x c = y x c)
  have hneg : (Finset.univ.filter fun x : Fin n =>
      ¬ ∀ c, encInter C n K m cols x c = y x c) =
      Finset.univ.filter fun x => ∃ c, encInter C n K m cols x c ≠ y x c := by
    ext x; simp [not_forall]
  rw [hneg, Finset.card_univ, Fintype.card_fin] at h
  unfold Close disagreeRows agreeRows
  omega

/-- ANALYSIS decoder (claims only; never the extractor; D-4 is out) -/
noncomputable def decSpec (C : CodeFam F) (n : ℕ+) (K m rad : ℕ) (y : Fin n → Fin m → F) :
    Option (Fin m → Fin K → F) := by
  classical
  exact if h : ∃! v, Close C n K m rad v y then some h.exists.choose else none

end CodeOps

/-- **Per-level code record** (coordinator spec; aligned with `the design notes`
`LevelCode`): block length, dimension, generator rows, pad region, radius. -/
structure LevelCode (F : Type) where
  n : ℕ+
  K : ℕ
  gen : Fin n → Fin K → F
  padStart : ℕ
  padLen : ℕ
  rad : ℕ

/-- the code of level `l` under the family `C` (pads = the LAY-DP high block `[B, B+κ)`) -/
def levelCode {F : Type} (C : CodeFam F) (l : LevelShape) : LevelCode F :=
  ⟨l.n, l.K, C l.n l.K, l.body, l.κ, l.rad⟩

/-- the code of `W2` (pads = the pad-first block `[0, κ2)`) -/
def auxCode {F : Type} (C : CodeFam F) (sh : Shape) : LevelCode F :=
  ⟨sh.aux.n2, sh.K2, C sh.aux.n2 sh.K2, 0, sh.aux.κ2, sh.aux.rad2⟩

namespace LevelCode
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (L : LevelCode F)

def enc (c : Fin L.K → F) : Fin L.n → F := fun x => ∑ i, c i * L.gen x i
def encI (w : ℕ) (cols : Fin w → Fin L.K → F) : Fin L.n → Fin w → F := fun x c => L.enc (cols c) x
/-- generator entry at an ℕ index (zero outside `K`) -/
def genAt (x : Fin L.n) (i : ℕ) : F := if h : i < L.K then L.gen x ⟨i, h⟩ else 0

def Close (w : ℕ) (cols : Fin w → Fin L.K → F) (y : Fin L.n → Fin w → F) : Prop :=
  disagreeRows (L.encI w cols) y ≤ L.rad

def JointlyClose (w : ℕ) (u0 u1 : Fin L.n → Fin w → F) : Prop :=
  ∃ v0 v1 : Fin w → Fin L.K → F,
    (Finset.univ.filter fun x => ∃ c, L.encI w v0 x c ≠ u0 x c ∨ L.encI w v1 x c ≠ u1 x c).card ≤ L.rad

/-- **INJ** (producer RS: C01) -/
def Inj : Prop := Function.Injective L.enc

/-- **U** (unique decoding of EVERY interleaving: `2·rad < dist(L^{⋈w})`; producer RS: C02) -/
def U : Prop :=
  ∀ (w : ℕ) (v v' : Fin w → Fin L.K → F), v ≠ v' → 2 * L.rad < disagreeRows (L.encI w v) (L.encI w v')

open Classical in
/-- **CA(w, e)** correlated agreement on the affine line `u0 + θ·u1` at width `w` with count `e`
(the ledger carries `ε = e/|F|`; producer RS: C03 with `e = n` at relUDR) -/
def CA (w e : ℕ) : Prop :=
  ∀ u0 u1 : Fin L.n → Fin w → F, ¬ L.JointlyClose w u0 u1 →
    (Finset.univ.filter fun θ : F =>
      ∃ v, L.Close w v (fun x c => u0 x c + θ * u1 x c)).card ≤ e

/-- **PAD** per-column pad surjectivity at `≤ padLen` distinct rows (producer RS: C08) -/
def PAD : Prop :=
  ∀ (r : ℕ) (rows : Fin r → Fin L.n), Function.Injective rows → r ≤ L.padLen →
    Function.Surjective (fun pads : Fin L.padLen → F =>
      fun i => ∑ j : Fin L.padLen, pads j * L.genAt (rows i) (L.padStart + j))

end LevelCode

/-! ## 5. Parameters (code-generic) -/

/-- The generic parameter bundle: numeric shape + code family (DATA) + Q4 parameter + budget.
The code hypotheses are NOT fields: H00 takes them as explicit premises with producers
(RS: C01/C02/C03/C08). -/
structure Params (F : Type) [Field F] [Fintype F] [DecidableEq F] (p q : ℕ) where
  shape : Shape
  adm : Adm p q shape
  code : CodeFam F
  terminal : TerminalAcct := {}
  terminalOK : TerminalOK terminal shape
  knowledgeBudget : ℚ

def privacyBudget : ℚ := 0

/-! ## 6. Round schedule (computed from the shape; payloads carry `n : ℕ+`) -/

inductive RoundKind where
  | commitW1 (cells ell : ℕ)
  | maskSum
  | front (j : ℕ)
  | commitW2 (cells : ℕ)
  | gadget
  | stageSum (s : ℕ)
  | fold (s j : ℕ)
  | switch (s cells t : ℕ) (n : ℕ+)
  | blinders (cells : ℕ)
  | terminal (cells t : ℕ) (n : ℕ+) (t2 : ℕ) (n2 : ℕ+)
  | barrier
  deriving DecidableEq, Repr

namespace RoundKind

def cells : RoundKind → ℕ
  | commitW1 c _ => c
  | maskSum => 1
  | front _ => 3
  | commitW2 c => c
  | gadget => 2
  | stageSum _ => 1
  | fold _ _ => 2
  | switch _ c _ _ => c
  | blinders c => c
  | terminal c _ _ _ _ => c
  | barrier => 0

def Chal (F : Type) : RoundKind → Type
  | commitW1 _ ℓ => Fin ℓ → FullChal F
  | maskSum => FullChal F
  | front _ => FullChal F
  | commitW2 _ => FullChal F
  | gadget => FullChal F
  | stageSum _ => FullChal F
  | fold _ _ => FullChal F
  | switch _ _ t n => QueryTuple t n × (Fin t → FullChal F)
  | blinders _ => FullChal F
  | terminal _ t n t2 n2 => QueryTuple t n × QueryTuple t2 n2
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

/-- level `s`: the mask-sum round (`µ̃_s`, then `ε_s`), then its `μ` folds -/
def foldsOf (s μ : ℕ) : List RoundKind := .stageSum s :: (List.range μ).map (fun j => .fold s (j + 1))

def backRounds : ℕ → List LevelShape → List RoundKind
  | _, [] => []
  | s, [l] => foldsOf s l.μ
  | s, l :: l' :: rest =>
      foldsOf s l.μ ++ [.switch s (l'.n * l'.m) l.t l.n] ++ backRounds (s + 1) (l' :: rest)

def schedule (ℓ : ℕ) (sh : Shape) : List RoundKind :=
  frontRounds (sh.level0.n * sh.level0.m) ℓ sh.aux.n2 ++ backRounds 0 sh.levels ++
    [.blinders (sh.last.n + sh.aux.n2 + 1),
     .terminal (sh.NS + sh.K2) sh.last.t sh.last.n sh.aux.t2 sh.aux.n2]

def roundKind (ℓ : ℕ) (sh : Shape) : ℕ → RoundKind
  | 0 => .barrier
  | r + 1 => (schedule ℓ sh).getD r .barrier

def roundsOf (p q : ℕ) (sh : Shape) : ℕ := (schedule (ell p q) sh).length
def len (p q : ℕ) (sh : Shape) : ℕ → ℕ := fun r => (roundKind (ell p q) sh r).cells
abbrev Rand (F : Type) (p q : ℕ) (sh : Shape) : ℕ → Type :=
  fun r => (roundKind (ell p q) sh r).Chal F

theorem length_frontRounds (a ℓ b : ℕ) : (frontRounds a ℓ b).length = ℓ + 4 := by
  simp [frontRounds]

theorem length_backRounds : ∀ (s : ℕ) (ls : List LevelShape), ls ≠ [] →
    (backRounds s ls).length = (ls.map LevelShape.μ).sum + ls.length + (ls.length - 1)
  | _, [], h => absurd rfl h
  | s, [l], _ => by simp [backRounds, foldsOf]
  | s, l :: l' :: rest, _ => by
    have ih := length_backRounds (s + 1) (l' :: rest) (List.cons_ne_nil _ _)
    have e : backRounds s (l :: l' :: rest) =
        foldsOf s l.μ ++ [.switch s (l'.n * l'.m) l.t l.n] ++ backRounds (s + 1) (l' :: rest) := rfl
    rw [e, List.length_append, List.length_append, ih]
    simp [foldsOf]
    omega

/-- FC-4: `rounds = ℓ + 5 + Σ_s μ_s + 2S` (one mask-sum round per level) -/
theorem length_schedule (ℓ : ℕ) (sh : Shape) (h : sh.levels ≠ []) :
    (schedule ℓ sh).length = ℓ + 5 + sh.sumMu + 2 * sh.S := by
  have hS : 1 ≤ sh.levels.length := by
    cases hl : sh.levels with
    | nil => exact absurd hl h
    | cons _ _ => simp
  simp only [schedule, List.length_append, length_frontRounds, length_backRounds 0 _ h,
    List.length_cons, List.length_nil, Shape.sumMu, Shape.S]
  omega

theorem roundsOf_pos (p q : ℕ) (sh : Shape) : 0 < roundsOf p q sh := by
  simp [roundsOf, schedule, frontRounds]

theorem roundKind_one (ℓ : ℕ) (sh : Shape) :
    roundKind ℓ sh 1 = .commitW1 (sh.level0.n * sh.level0.m) ℓ := by
  simp [roundKind, schedule, frontRounds]

theorem len_one (p q : ℕ) (sh : Shape) : len p q sh 1 = sh.level0.n * sh.level0.m := by
  simp [len, roundKind_one, RoundKind.cells]

/-! ## 7. Prover coins, IOP type (unchanged) -/

abbrev Coins (F : Type) (p q : ℕ) (sh : Shape) : Type :=
  (Fin (3 * ell p q + 1) → F) ×
  (F × F) ×
  ((s : Fin sh.levels.length) → Fin (sh.levels.get s).m → Fin (sh.levels.get s).κ → F) ×
  ((s : Fin sh.levels.length) → Fin (2 * (sh.levels.get s).μ + 1) → F) ×
  (Fin sh.aux.κ2 → F) × (Fin sh.NS → F) × (Fin sh.K2 → F)

abbrev IOPType (F : Type) (p q : ℕ) (sh : Shape) : Type :=
  IOP (Fin p → F) (Fin q → F) (fun _ => F) (len p q sh) (Rand F p q sh) (Coins F p q sh)

/-! ## 8. LAY-DP layout and the ONE index map (unchanged; code-free) -/

section Layout
variable {F : Type} [Field F]

def bodyPos (l : LevelShape) (j : Fin l.body) : Fin l.K :=
  ⟨j, by have := j.isLt; unfold LevelShape.K; omega⟩
def padPos (l : LevelShape) (j : Fin l.κ) : Fin l.K :=
  ⟨l.body + j, by have := j.isLt; unfold LevelShape.K; omega⟩
def carriedPos (l : LevelShape) (j : Fin l.carried) : Fin l.K :=
  ⟨l.body + l.κ + j, by have := j.isLt; unfold LevelShape.K; omega⟩
def w2PadPos (sh : Shape) (j : Fin sh.aux.κ2) : Fin sh.K2 :=
  ⟨j, by have := j.isLt; unfold Shape.K2; omega⟩

def vecD {K : ℕ} (v : Fin K → F) (i : ℕ) : F := if h : i < K then v ⟨i, h⟩ else 0

def layoutCol (l : LevelShape) (body car : ℕ → F) (pads : Fin l.κ → F) (c : ℕ) : Fin l.K → F :=
  fun i =>
    if h : i.val < l.body then body (c * l.body + i)
    else if h' : i.val < l.body + l.κ then pads ⟨i - l.body, by omega⟩
    else car (c * l.carried + (i - l.body - l.κ))

def placeLevel0 (l0 : LevelShape) (msg1 : ℕ → F) (pads : Fin l0.m → Fin l0.κ → F) :
    Fin l0.m → Fin l0.K → F :=
  fun c => layoutCol l0 msg1 (fun k => msg1 (l0.m * l0.body + k)) (pads c) c

def placeNext (prev l : LevelShape) (v : Fin prev.K → F) (pads : Fin l.m → Fin l.κ → F) :
    Fin l.m → Fin l.K → F :=
  fun c => layoutCol l (vecD v) (fun k => vecD v (prev.body + k)) (pads c) c

def msgCell (l0 : LevelShape) (v : Fin l0.m → Fin l0.K → F) (i : ℕ) : F :=
  if hb : 0 < l0.body ∧ i < l0.m * l0.body then
    v ⟨i / l0.body, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm l0.body l0.m]; exact hb.2)⟩
      (bodyPos l0 ⟨i % l0.body, Nat.mod_lt _ hb.1⟩)
  else if hc : 0 < l0.carried ∧ i - l0.m * l0.body < l0.m * l0.carried then
    v ⟨(i - l0.m * l0.body) / l0.carried,
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm l0.carried l0.m]; exact hc.2)⟩
      (carriedPos l0 ⟨(i - l0.m * l0.body) % l0.carried, Nat.mod_lt _ hc.1⟩)
  else 0

def wpart (l0 : LevelShape) (q : ℕ) (v : Fin l0.m → Fin l0.K → F) : Fin q → F :=
  fun i => msgCell l0 v i

omit [Field F] in
theorem layoutCol_of_body (l : LevelShape) (body car : ℕ → F) (pads : Fin l.κ → F) (c : ℕ)
    (i : Fin l.K) (h : (i : ℕ) < l.body) : layoutCol l body car pads c i = body (c * l.body + i) := by
  simp [layoutCol, h]

omit [Field F] in
theorem layoutCol_of_carried (l : LevelShape) (body car : ℕ → F) (pads : Fin l.κ → F) (c : ℕ)
    (i : Fin l.K) (h : l.body + l.κ ≤ (i : ℕ)) :
    layoutCol l body car pads c i = car (c * l.carried + (i - l.body - l.κ)) := by
  have h1 : ¬ (i : ℕ) < l.body := by omega
  have h2 : ¬ (i : ℕ) < l.body + l.κ := by omega
  simp [layoutCol, h1, h2]

omit [Field F] in
/-- INV-4 shape: the pad block of a LAY-DP column holds exactly the pads (rev 1, verbatim) -/
theorem layoutCol_padPos (l : LevelShape) (body car : ℕ → F) (pads : Fin l.κ → F) (c : ℕ)
    (j : Fin l.κ) : layoutCol l body car pads c (padPos l j) = pads j := by
  have hj := j.isLt
  have h1 : ¬ ((padPos l j : ℕ) < l.body) := by simp [padPos]
  have h2 : (padPos l j : ℕ) < l.body + l.κ := by simp only [padPos]; omega
  simp only [layoutCol]
  rw [dif_neg h1, dif_pos h2]
  congr 1; apply Fin.ext; simp [padPos]

/-- `wpart` inverts the level-0 placement on the whole message region (rev 1, verbatim) -/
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

def foldOnce {V : Type} [Add V] [Sub V] [SMul F V] (θ : F) {m : ℕ} (cols : Fin (2 * m) → V) :
    Fin m → V :=
  fun i => cols ⟨i, by have := i.isLt; omega⟩ +
    θ • (cols ⟨i + m, by have := i.isLt; omega⟩ - cols ⟨i, by have := i.isLt; omega⟩)

def foldAll {V : Type} [Add V] [Sub V] [SMul F V] : (θs : List F) → (Fin (2 ^ θs.length) → V) → V
  | [], cols => cols ⟨0, by simp⟩
  | θ :: rest, cols =>
      foldAll rest (foldOnce θ (fun i => cols (Fin.cast (by rw [List.length_cons, pow_succ,
        Nat.mul_comm]) i)))

def eqw (θs : List F) : Fin (2 ^ θs.length) → F :=
  fun c => foldAll θs (fun c' => if c' = c then (1 : F) else 0)

end Layout

/-! ## 9. Mask algebra and messages (unchanged) -/

section Algebra
variable {F : Type} [Field F]

def coin {k : ℕ} (M : Fin k → F) (i : ℕ) : F := if h : i < k then M ⟨i, h⟩ else 0
def thetaAt {μ : ℕ} (θ : Fin μ → F) (k : ℕ) : F := if h : k < μ then θ ⟨k, h⟩ else 0
def suffixProd {μ : ℕ} (X : Fin μ → F) (j : ℕ) : F :=
  ∏ l ∈ Finset.univ.filter (fun l : Fin μ => j < l.val), X l
/-- Basis of the zero-sum round-mask polynomials (every characteristic): coefficient `e` of a
compressed mask message multiplies `1 - 2Y` (`e = 0`, the constant coefficient `c0`) or
`Y^(e+1) - Y` (`e ≥ 1`, the coefficient `c_{e+1}`). Each basis polynomial sums to zero over
`{0, 1}`, so a mask round polynomial is the codec decode of its message with running sum `0`. -/
def maskBasis (e : ℕ) (Y : F) : F := if e = 0 then 1 - 2 * Y else Y ^ (e + 1) - Y
/-- front-mask round polynomial of round `j` (0-based): coins `(c0, c2, c3)` at `3j..3j+2`;
round `0` also carries the free mask sum `µ̃ = coin (3ℓ)` as `µ̃·Y` -/
def frontUni (ℓ : ℕ) (M : Fin (3 * ℓ + 1) → F) (j : ℕ) (Y : F) : F :=
  (∑ e : Fin 3, coin M (3 * j + e.val) * maskBasis e.val Y) + if j = 0 then coin M (3 * ℓ) * Y else 0
def frontMask (ℓ : ℕ) (M : Fin (3 * ℓ + 1) → F) (X : Fin ℓ → F) : F :=
  ∑ j : Fin ℓ, frontUni ℓ M j.val (X j) * suffixProd X j
/-- stage-mask round polynomial of fold round `j` (1-based): coins `(c0, c2)` at `2j-2, 2j-1` -/
def stageUni (μ : ℕ) (M : Fin (2 * μ + 1) → F) (j : ℕ) (Y : F) : F :=
  coin M (2 * j - 2) * maskBasis 0 Y + coin M (2 * j - 1) * maskBasis 1 Y
/-- the stage mask of a level with `μ` folds (spec §3.3 step 1, §4.1): the zero-sum round
polynomials plus `µ̃·X_1⋯X_μ`, so its cube sum is the sent coin `µ̃ = coin M (2μ)` -/
def Mstage (μ : ℕ) (M : Fin (2 * μ + 1) → F) (X : Fin μ → F) : F :=
  (∑ j : Fin μ, stageUni μ M (j.val + 1) (X j) * suffixProd X j) + coin M (2 * μ) * ∏ j, X j
def maskCoeff (μ : ℕ) (θ : Fin μ → F) : Fin (2 * μ + 1) → F := fun i =>
  if i.val = 2 * μ then ∏ j, θ j
  else maskBasis (i.val % 2) (thetaAt θ (i.val / 2)) * suffixProd θ (i.val / 2)
abbrev FrontMsg (F : Type) : Type := F × F × F
abbrev FoldMsg (F : Type) : Type := F × F
/-- Compressed cubic round step, field-generic (spec/ZOOK_SPEC.md §3.3): the linear coefficient is
`run - 2 c0 - c2 - c3`. In characteristic two this is `run + c2 + c3`. -/
def frontStep (run : F) (msg : FrontMsg F) (α : F) : F :=
  msg.1 + (run - 2 * msg.1 - msg.2.1 - msg.2.2) * α + msg.2.1 * α ^ 2 + msg.2.2 * α ^ 3
/-- Compressed quadratic round step, field-generic: linear coefficient `run - 2 c0 - c2`. -/
def foldStep (run : F) (msg : FoldMsg F) (θ : F) : F :=
  msg.1 + (run - 2 * msg.1 - msg.2) * θ + msg.2 * θ ^ 2

structure TerminalMsg (F : Type) (NS K2 : ℕ) where
  ua : Fin NS → F
  u2 : Fin K2 → F
structure TermStmt (F : Type) (NS K2 : ℕ) where
  k' : Fin NS → F
  σ2 : Fin K2 → F
  run : F
  μ' : F
  γ : F
def TermStmt.Check {NS K2 : ℕ} (st : TermStmt F NS K2) (u : TerminalMsg F NS K2) : Prop :=
  (∑ i, u.ua i * st.k' i) + ∑ i, u.u2 i * st.σ2 i = st.μ' + st.γ * st.run

end Algebra

/-! ## 10. Extractor access, read bounds, simulator coins, costs -/

section Access
variable {F : Type}

def firstWord (p q : ℕ) (sh : Shape)
    (pf : Seq (ProofString (fun _ => F) (len p q sh)) (roundsOf p q sh)) :
    Fin sh.level0.n → Fin sh.level0.m → F :=
  unflatten (fun i => pf ⟨0, roundsOf_pos p q sh⟩ (Fin.cast (len_one p q sh).symm i))

def extractVia (p q : ℕ) (sh : Shape) (core : (Fin sh.level0.n → Fin sh.level0.m → F) → Fin q → F) :
    (Fin p → F) → Seq (ProofString (fun _ => F) (len p q sh)) (roundsOf p q sh) → Unit → (Fin q → F) :=
  fun _ pf _ => core (firstWord p q sh pf)

theorem extractVia_reads_only_first (p q : ℕ) (sh : Shape)
    (core : (Fin sh.level0.n → Fin sh.level0.m → F) → Fin q → F)
    (x x' : Fin p → F) (pf pf' : Seq (ProofString (fun _ => F) (len p q sh)) (roundsOf p q sh))
    (h : pf ⟨0, roundsOf_pos p q sh⟩ = pf' ⟨0, roundsOf_pos p q sh⟩) (c c' : Unit) :
    extractVia p q sh core x pf c = extractVia p q sh core x' pf' c' := by
  simp only [extractVia, firstWord, h]

end Access

def queriesOf (sh : Shape) : RoundKind → ℕ
  | .commitW1 _ _ => sh.level0.m * sh.level0.t
  | .maskSum => 1
  | .front _ => 3
  | .commitW2 _ => sh.aux.t2
  | .gadget => 2
  | .stageSum _ => 1
  | .fold _ _ => 2
  | .switch s _ _ _ => (sh.levelAt (s + 1)).m * (sh.levelAt (s + 1)).t
  | .blinders _ => sh.last.t + sh.aux.t2 + 1
  | .terminal c _ _ _ _ => c
  | .barrier => 0

def queries {F : Type} (p q : ℕ) (sh : Shape) : ℕ → (Fin p → F) → ℕ :=
  fun r _ => queriesOf sh (roundKind (ell p q) sh r)

abbrev SimCoins (F : Type) (ℓ : ℕ) (sh : Shape) : Type :=
  (Fin (3 * ℓ + 1) → F) × (F × F) ×
  ((s : Fin sh.levels.length) → Fin (sh.levels.get s).t → Fin (sh.levels.get s).m → F) ×
  ((s : Fin sh.levels.length) → F × (Fin (sh.levels.get s).μ → FoldMsg F)) ×
  (Fin sh.aux.t2 → F) × (Fin sh.NS → F) × (Fin sh.K2 → F)

def readBound (ℓ : ℕ) (sh : Shape) : ℕ :=
  3 * ℓ + 3 + 2 * sh.sumMu + sh.S + (sh.levels.map fun l => l.m * l.t).sum + 1 + sh.NS + sh.K2 +
    sh.last.t + 2 * sh.aux.t2

def oracleCells (sh : Shape) : ℕ :=
  sh.level0.n * sh.level0.m + sh.aux.n2 + ((sh.levels.drop 1).map fun l => (l.n : ℕ) * l.m).sum +
    sh.last.n + sh.aux.n2

/-! ## 11. RS INSTANCE (novel-basis Reed–Solomon on affine domains): data + RS admissibility.
Efficiency-specific RS items (LAY-DP factored kernel, affine domains/O1, explicit decoder,
profiles) are RS-instance targets, not generic interface. -/

section RS
variable {F : Type} [Field F]

/-- affine point `β_d + Σ_{j<d} bit_j(x) β_j` (ℕ-indexed form of rev-1 `dom`) -/
def domN (β : ℕ → F) (d x : ℕ) : F := β d + ∑ j : Fin d, if x.testBit j then β j else 0

/-- **RS code family**: `gen n K x i = basis(β, log₂ n, i)(L(x))` (meaningful when `n = 2^d`) -/
noncomputable def rsFam (β : ℕ → F) : CodeFam F :=
  fun n _K x i => (LinearCodes.NovelBasis.basis β (Nat.log 2 n) i).eval (domN β (Nat.log 2 n) x)

/-- RS-instance level clause (rev-1 `CodeAdm` + LAY-DP alignment, in rev-2 terms) -/
def RSLevel (e : ℕ) (l : LevelShape) : Prop :=
  (l.n : ℕ) = 2 ^ Nat.log 2 l.n ∧ 1 ≤ Nat.log 2 l.n ∧ Nat.log 2 l.n + 1 ≤ e ∧ 0 < l.rad ∧
    2 * l.rad + l.K ≤ l.n ∧ IsPow2Le (Nat.log 2 l.n) l.body ∧ 1 ≤ l.κ ∧ l.κ ≤ l.body

instance (e : ℕ) (l : LevelShape) : Decidable (RSLevel e l) := by unfold RSLevel; infer_instance

def RSAux (e : ℕ) (sh : Shape) : Prop :=
  (sh.aux.n2 : ℕ) = 2 ^ Nat.log 2 sh.aux.n2 ∧ 1 ≤ Nat.log 2 sh.aux.n2 ∧ Nat.log 2 sh.aux.n2 + 1 ≤ e ∧
    0 < sh.aux.rad2 ∧ 2 * sh.aux.rad2 + sh.K2 ≤ sh.aux.n2

instance (e : ℕ) (sh : Shape) : Decidable (RSAux e sh) := by unfold RSAux; infer_instance

/-- `β_0..β_{e−1}` 𝔽₂-independent (unchanged from rev 1) -/
def BetaIndependent (e : ℕ) (β : ℕ → F) : Prop :=
  ∀ s : Finset (Fin e), s.Nonempty → ∑ i ∈ s, β i ≠ 0

structure FieldShape (F : Type) [Field F] [Fintype F] where
  e : ℕ
  card_eq : Fintype.card F = 2 ^ e
  β : ℕ → F

end RS

/-- **RS instance parameters** (data + RS numeric/algebraic clauses); `toParams` fixes the code
family to `rsFam β`. -/
structure RSParams (F : Type) [Field F] [Fintype F] [DecidableEq F] (p q : ℕ) where
  field : FieldShape F
  shape : Shape
  adm : Adm p q shape
  rsLevels : ∀ l ∈ shape.levels, RSLevel field.e l
  rsAux : RSAux field.e shape
  basisIndep : BetaIndependent field.e field.β
  terminal : TerminalAcct := {}
  terminalOK : TerminalOK terminal shape
  knowledgeBudget : ℚ

noncomputable def RSParams.toParams {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p q : ℕ} (P : RSParams F p q) : Params F p q where
  shape := P.shape
  adm := P.adm
  code := rsFam P.field.β
  terminal := P.terminal
  terminalOK := P.terminalOK
  knowledgeBudget := P.knowledgeBudget

/-! ## 12. Examples (rev-1 shapes re-expressed; code-generic admissibility and RS clauses) -/

def shapeB0 : Shape where
  levels := [{ μ := 0, body := 4, κ := 1, carried := 1, n := 8, rad := 1, t := 1 }]
  aux := { κ2 := 1, n2 := 8, rad2 := 1, t2 := 1 }

def shapeS2 : Shape where
  levels := [{ μ := 1, body := 2, κ := 1, carried := 1, n := 8, rad := 2, t := 1 },
             { μ := 1, body := 1, κ := 1, carried := 1, n := 8, rad := 2, t := 1 }]
  aux := { κ2 := 1, n2 := 16, rad2 := 2, t2 := 1 }

/-- a NON-power-of-two code length is admissible generically (e.g. a length-12 code at level 0),
but not for the RS instance -/
def shapeN12 : Shape where
  levels := [{ μ := 1, body := 2, κ := 1, carried := 1, n := 12, rad := 2, t := 1 },
             { μ := 1, body := 1, κ := 1, carried := 1, n := 8, rad := 2, t := 1 }]
  aux := { κ2 := 1, n2 := 16, rad2 := 2, t2 := 1 }

theorem ell_one_one : ell 1 1 = 1 := Nat.clog_pow 2 1 (by norm_num)
theorem N1_one_one : N1 1 1 = 5 := by simp [N1, ell_one_one]

theorem shapeB0_adm : ShapeAdm 5 shapeB0 := by decide
theorem shapeS2_adm : ShapeAdm 5 shapeS2 := by decide
theorem shapeN12_adm : ShapeAdm 5 shapeN12 := by decide
theorem shapeS2_rs : ∀ l ∈ shapeS2.levels, RSLevel 8 l := by decide
theorem shapeS2_rsAux : RSAux 8 shapeS2 := by decide
theorem shapeN12_not_rs : ¬ ∀ l ∈ shapeN12.levels, RSLevel 8 l := by decide

theorem rounds_shapeS2 : roundsOf 1 1 shapeS2 = 12 := by
  rw [roundsOf, ell_one_one]; decide

theorem schedule_shapeS2 : schedule 1 shapeS2 =
    [.commitW1 16 1, .maskSum, .front 1, .commitW2 16, .gadget, .stageSum 0, .fold 0 1,
     .switch 0 16 1 8, .stageSum 1, .fold 1 1, .blinders 25, .terminal 14 1 8 1 16] := by decide

abbrev GF8 := GaloisField 2 8
noncomputable instance : Fintype GF8 := Fintype.ofFinite _
noncomputable instance : DecidableEq GF8 := Classical.decEq _

theorem gf8_card : Fintype.card GF8 = 2 ^ 8 := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 8 (by decide)

/-- generic parameters with an ARBITRARY code family (here: the zero code, which satisfies no
code hypothesis — admissibility alone says nothing about security) -/
noncomputable def paramsGeneric : Params GF8 1 1 where
  shape := shapeN12
  adm := ⟨by norm_num, by rw [N1_one_one]; exact shapeN12_adm⟩
  code := fun _ _ _ _ => 0
  terminalOK := by decide
  knowledgeBudget := 1 / 2

noncomputable example : Fintype (Coins GF8 1 1 shapeS2) := inferInstance
example : Nonempty (Coins GF8 1 1 shapeS2) := inferInstance
noncomputable example (j : ℕ) : Fintype (Rand GF8 1 1 shapeN12 j) := inferInstance
example (j : ℕ) : Nonempty (Rand GF8 1 1 shapeN12 j) := inferInstance
example : Type := IOPType GF8 1 1 shapeN12

end Bsm2
end Zook.Char2

open Zook.Char2.Bsm2 in
#print axioms length_schedule
open Zook.Char2.Bsm2 in
#print axioms shapeN12_adm
open Zook.Char2.Bsm2 in
#print axioms shapeN12_not_rs
open Zook.Char2.Bsm2 in
#print axioms schedule_shapeS2
open Zook.Char2.Bsm2 in
#print axioms extractVia_reads_only_first
open Zook.Char2.Bsm2 in
#print axioms paramsGeneric
open Zook.Char2.Bsm2 in
#print axioms msgCell_placeLevel0
open Zook.Char2.Bsm2 in
#print axioms layoutCol_padPos
open Zook.Char2.Bsm2 in
#print axioms close_iff_agree
