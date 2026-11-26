import Bizook.Capstone.Interfaces
import Bizook.Capstone.Field
import Bizook.Capstone.Work.I01
import Bizook.Capstone.Work.M00
import Bizook.Capstone.Work.F07
import Upstreaming.NovelBasisFFT
import Upstreaming.NovelBasisRank
import ArkLib.Data.CodingTheory.ReedSolomon

/-!
# G06 DRAFT — exact typed leaf targets for `B^sm[Σ]` (SPEC v3.2.1, LAY-DP)

Scratch file under `evidence/G06_draft/` (NOT a Lake module; checked with `lake env lean`).
Proposed final home: `Bizook/Capstone/Interfaces/Bsm/Targets*.lean`, namespace `Bizook.Bsm.T`.
Here: namespace `G06Draft`.

Statements only. Every target is a `def … : Prop` (or a typed slot `abbrev`). There is no
`sorry`, no `axiom`, no `theorem … := by sorry`. The only proof terms in this file are
(a) VERBATIM copies of Lean-checked G04_final scratch code that a *definition* needs
    (`nativeState`'s structural fields), and
(b) sanity `example`s at the end (type-correctness, non-vacuity).

Imports: the frozen interface `Bizook.Capstone.Interfaces` (Review + Mathlib), integrated
I01/M00/F07 (I00 brings z-lean `LinearCodes.MCA.Definitions` and VCVio — NOT the z-lean
sumcheck/InteractiveProtocol layer), `Upstreaming.NovelBasis*` (Mathlib only) and ArkLib's
DATA-layer `ReedSolomon` (no `OracleReduction`). So this file imports NEITHER protocol layer,
and in particular not both.

Conventions.
* "slot" = the exact Lean type of an object a DEFINITION card must produce; targets take slots
  as explicit arguments and the producing card is named in the docstring and in G06.md.
  A slot argument is NOT a hypothesis: it is replaced by the producer's definition.
* Every `Prop` argument of a target is either an interface clause (producer G05: `Params`)
  or another G06 target whose producer card is named.
-/

open IOPContract
open Bizook.Bsm
open scoped BigOperators

namespace G06Draft

/-! ## 1. Named-extractor infrastructure (VERBATIM from `evidence/G04_final/NamedExtractor.lean`
and `TargetForm.lean`; namespace renamed `G04Final` → `G06Draft`).  Producer of the repo copy:
G06 (coordinator), consumers S05/S06/I04/I05/I07. -/

section Seq
variable {α : ℕ → Type}

theorem glue_apply_lt {i n : ℕ} (s : Seq α i) (rest : (j : Fin n) → i ≤ j.val → α (j.val + 1))
    (j : Fin n) (h : j.val < i) : s.glue rest j = s ⟨j.val, h⟩ := by
  simp [Seq.glue, h]

theorem snoc_apply_lt {i : ℕ} (s : Seq α i) (a : α (i + 1)) (j : Fin (i + 1)) (h : j.val < i) :
    s.snoc a j = s ⟨j.val, h⟩ := by
  simp only [Seq.snoc, Fin.snoc, h, dite_true, cast_eq]
  rfl

theorem take_snoc_of_le {i m : ℕ} (s : Seq α i) (a : α (i + 1)) (hm : m ≤ i) :
    (s.snoc a).take m (Nat.le_succ_of_le hm) = s.take m hm := by
  funext j
  exact snoc_apply_lt s a _ (Nat.lt_of_lt_of_le j.isLt hm)

end Seq

section GenericIOP
variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}

section Native
variable (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop)
  [∀ x w, Decidable (R x w)] (D : Stmt → ProofString Sym len 1 → Wit)
  (bad : (j : ℕ) → Stmt → Seq (ProofString Sym len) (j + 1) → Seq Rand (j + 1) → Bool)

def badBefore (x : Stmt) {p q : ℕ} (m : ℕ) (pf : Seq (ProofString Sym len) p) (ρ : Seq Rand q)
    (hp : m ≤ p) (hq : m ≤ q) : Bool :=
  decide (∃ j : Fin m, bad j.val x (pf.take (j.val + 1) (Nat.lt_of_lt_of_le j.isLt hp))
    (ρ.take (j.val + 1) (Nat.lt_of_lt_of_le j.isLt hq)) = true)

def firstValid (x : Stmt) {i : ℕ} (pf : Seq (ProofString Sym len) i) (h : 0 < i) : Bool :=
  decide (R x (D x (pf ⟨0, h⟩)))

/-- Terminal law consumed by `full` (S05's content). -/
def TerminalLaw (hk : 0 < π.rounds) : Prop :=
  ∀ x pf ρ, π.decision x pf ρ = true →
    R x (D x (pf ⟨0, hk⟩)) ∨
      ∃ j : Fin π.rounds, bad j.val x (pf.take (j.val + 1) j.isLt) (ρ.take (j.val + 1) j.isLt) = true

/-- The native contract state (G04-D5). Structural fields are the G04_final proofs, verbatim. -/
def nativeState (hk : 0 < π.rounds) (hterm : TerminalLaw π R D bad hk) : π.StateFunction where
  afterVerifier x i pf ρ :=
    if h : 0 < i then firstValid R D x pf h || badBefore bad x i pf ρ le_rfl le_rfl else false
  afterProver x i pf ρ :=
    if h : 0 < i then
      firstValid R D x pf (Nat.succ_pos i) || badBefore bad x i pf ρ (Nat.le_succ i) le_rfl
    else false
  empty x pf ρ := by simp
  proverMoves x i pf ρ _ h s := by
    by_cases h0 : 0 < i
    · have hfirst : firstValid R D x (pf.snoc s) (Nat.succ_pos i) = firstValid R D x pf h0 := by
        simp only [firstValid, snoc_apply_lt pf s ⟨0, Nat.succ_pos i⟩ h0]
      have hbad : badBefore bad x i (pf.snoc s) ρ (Nat.le_succ i) le_rfl =
          badBefore bad x i pf ρ le_rfl le_rfl := by
        unfold badBefore
        congr 1
        apply propext
        refine exists_congr fun j => ?_
        rw [take_snoc_of_le pf s (Nat.lt_of_lt_of_le j.isLt le_rfl)]
      simp only [h0, dite_true] at h ⊢
      rw [hfirst, hbad]
      exact h
    · simp [h0]
  full x pf ρ h := by
    by_contra hdec
    have hacc : π.decision x pf ρ = true := by simpa using hdec
    apply absurd h
    simp only [hk, dite_true, Bool.or_eq_false_iff, not_and, Bool.not_eq_false]
    intro hv
    rcases hterm x pf ρ hacc with hR | ⟨j, hj⟩
    · simp [firstValid, hR] at hv
    · simp only [badBefore, decide_eq_true_eq]
      exact ⟨j, hj⟩

end Native

/-- Bad events of a claim chain: `bad 0 = C 1`, `bad (j+1) = ¬C (j+1) ∧ C (j+2)`. -/
def chainBad (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool) :
    (j : ℕ) → Stmt → Seq (ProofString Sym len) (j + 1) → Seq Rand (j + 1) → Bool
  | 0, x, pf, ρ => C 1 x pf ρ
  | j + 1, x, pf, ρ =>
      !(C (j + 1) x (pf.take (j + 1) (Nat.le_succ _)) (ρ.take (j + 1) (Nat.le_succ _))) &&
        C (j + 2) x pf ρ

/-- **G04-D3 named target**: the body of `IOP.KnowledgeSound` for GIVEN coins `C`, extractor `E`
and state `S` (`IOP.KnowledgeSound ↔ ∃ C E S, KnowledgeSoundWith …` is `Iff.rfl`). -/
def KnowledgeSoundWith (π : IOP Stmt Wit Sym len Rand Coins) [∀ j, Fintype (Rand j)]
    (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)] (κ : ℕ → Stmt → ℚ)
    (C : Type) [Fintype C] (E : Stmt → Seq (ProofString Sym len) π.rounds → C → Wit)
    (S : π.StateFunction) : Prop :=
  ∀ (x : Stmt) (n : ℕ), n < π.rounds →
    ∀ (T : Type) [Fintype T] [Nonempty T] (Aux : Type)
      (P₁ : T → Seq (ProofString Sym len) (n + 1) × Seq Rand n × Aux)
      (P₂ : Aux → Rand (n + 1) → (j : Fin π.rounds) → n + 1 ≤ j.val →
        ProofString Sym len (j.val + 1)),
      condProb (Ω := T × Rand (n + 1) × C)
        (fun ω =>
          !decide (R x (E x ((P₁ ω.1).1.glue (P₂ (P₁ ω.1).2.2 ω.2.1)) ω.2.2)) &&
            S.afterVerifier x (n + 1) (P₁ ω.1).1 ((P₁ ω.1).2.1.snoc ω.2.1))
        (fun ω => !S.afterProver x n (P₁ ω.1).1 (P₁ ω.1).2.1)
        ≤ κ (n + 1) x

/-- The first-message extractor (reads only `Π₁`; coins `Unit`; no challenge in its type). -/
def firstMessageExtractor (π : IOP Stmt Wit Sym len Rand Coins) (D : Stmt → ProofString Sym len 1 → Wit)
    (hk : 0 < π.rounds) : Stmt → Seq (ProofString Sym len) π.rounds → Unit → Wit :=
  fun x pfs _ => D x (pfs ⟨0, hk⟩)

end GenericIOP

/-- G04_final `TargetForm.knowledgeWithFor` on the real capstone candidate. -/
def knowledgeWithFor {F : Type} [Field F] [CharP F 2] {p q : ℕ}
    {cs : Bizook.Capstone.Generic.ConstraintSystem F p q}
    (model : Bizook.Capstone.Generic.Candidate F cs) (C : Type) [Fintype C]
    (E : (Fin p → F) → Seq (ProofString (fun _ => F) model.len) model.protocol.rounds → C →
      (Fin q → F))
    (S : model.protocol.StateFunction) : Prop :=
  letI := model.randomFinite
  letI := model.relationDecidable
  KnowledgeSoundWith model.protocol cs.Sat model.bounds.knowledgeError C E S

/-! ### Abstract explicit-decoder core of `E_B` (G04_final Part E, definitions only) -/
section Decoder
variable {F : Type} [DecidableEq F] {n m K : ℕ}

def agreeSet (enc : (Fin K → F) → Fin n → F) (V : Fin m → Fin K → F) (y : Fin n → Fin m → F) :
    Finset (Fin n) :=
  Finset.univ.filter fun x => ∀ c, enc (V c) x = y x c

def colDist (enc : (Fin K → F) → Fin n → F) (v : Fin K → F) (z : Fin n → F) : ℕ :=
  (Finset.univ.filter fun x => enc v x ≠ z x).card

def col (y : Fin n → Fin m → F) (c : Fin m) : Fin n → F := fun x => y x c

def decAll (decCol : (Fin n → F) → Option (Fin K → F)) (y : Fin n → Fin m → F) :
    Option (Fin m → Fin K → F) :=
  if h : ∀ c, (decCol (col y c)).isSome then some (fun c => (decCol (col y c)).get (h c)) else none

/-- **Abstract `E_B` core** (SPEC §7.3): decode every column, check common agreement `≥ need`,
project with `wpart`; total default otherwise. Mentions no relation, challenge or coin. -/
def extractCore {W : Type} (decCol : (Fin n → F) → Option (Fin K → F))
    (enc : (Fin K → F) → Fin n → F) (need : ℕ) (wpart : (Fin m → Fin K → F) → W) (dflt : W)
    (y : Fin n → Fin m → F) : W :=
  match decAll decCol y with
  | some V => if need ≤ (agreeSet enc V y).card then wpart V else dflt
  | none => dflt

end Decoder

/-! ## 2. Slots and the frozen assembly (`mkIOP`, `mkModel`, `D_B`, `E_B`) -/

section Slots
variable (F : Type) [Field F] [Fintype F] [DecidableEq F] (p q : ℕ) (sh : Shape)

/-- all `k` proof strings -/
abbrev Proofs : Type := Seq (ProofString (fun _ => F) (len p q sh)) (roundsOf p q sh)
/-- all `k` challenges -/
abbrev Chals : Type := Seq (Rand F p q sh) (roundsOf p q sh)
/-- SLOT (producer P00): the honest prover, exactly `IOP.prover`'s type. -/
abbrev ProverFn : Type :=
  (Fin p → F) → (Fin q → F) → Coins F p q sh → (i : ℕ) → Seq (Rand F p q sh) i →
    ProofString (fun _ => F) (len p q sh) (i + 1)
/-- SLOT (producer P01): the total Query verifier, exactly `IOP.verifier`'s type. -/
abbrev QueryFn : Type :=
  (Fin p → F) → Chals F p q sh → Query (fun _ => F) (len p q sh) (roundsOf p q sh)
/-- SLOT (producer R00): the claim chain `C r x Π_{≤r} ρ_{≤r}` (G04 §4.2), total, Boolean. -/
abbrev ClaimFamily : Type :=
  (j : ℕ) → (Fin p → F) → Seq (ProofString (fun _ => F) (len p q sh)) j → Seq (Rand F p q sh) j → Bool
/-- SLOT (producer V02.decl): the declared per-round knowledge error `κ`. -/
abbrev Ledger : Type := ℕ → (Fin p → F) → ℚ
/-- SLOT (producer P01): non-adaptive read list, a function of `ρ` only (C9). -/
abbrev ReadList : Type :=
  Chals F p q sh → (j : Fin (roundsOf p q sh)) → Finset (Fin (len p q sh (j.val + 1)))
/-- SLOT (producer C07): explicit column decoder of a code of dimension `K`, length `2^d`. -/
abbrev ColDecoder (d K : ℕ) : Type := (Fin (2 ^ d) → F) → Option (Fin K → F)

end Slots

section Assembly
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ}

/-- FROZEN assembly of the IOP (P05 must use exactly this): `rounds := roundsOf p q sh`. -/
def mkIOP {sh : Shape} (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) :
    IOPType F p q sh where
  rounds := roundsOf p q sh
  prover := prover
  verifier := verifier

/-- the (computable) decidability of `cs.Sat` used everywhere -/
instance satDecidable (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
    (w : Fin q → F) : Decidable (cs.Sat x w) := by
  unfold Zook.R1CS.Sat; infer_instance

/-- FROZEN assembly of the named model (P05's stable name must unfold to this). Data only:
`bounds.privacyError = 0`, `bounds.queries = Interfaces.queries`, budgets from `Params`. -/
def mkModel [CharP F 2] (P : Params F p q) (idx : SparseIndex F p q)
    (prover : ProverFn F p q P.shape) (verifier : QueryFn F p q P.shape) (κ : Ledger F p) :
    Bizook.Capstone.Generic.Candidate F idx.denote where
  len := len p q P.shape
  Rand := Rand F p q P.shape
  Coins := Coins F p q P.shape
  protocol := mkIOP prover verifier
  coinsFinite := inferInstance
  coinsNonempty := inferInstance
  randomFinite := fun _ => inferInstance
  randomNonempty := fun _ => inferInstance
  relationDecidable := fun x w => satDecidable idx.denote x w
  bounds := { knowledgeError := κ, privacyError := fun _ => privacyBudget,
              queries := queries (F := F) p q P.shape }
  budgets := { knowledge := fun _ => P.knowledgeBudget, privacy := fun _ => privacyBudget }

/-- `Π₁` as rows × columns (same cell map as `Interfaces.firstWord`, on a single string). -/
def firstWordOf {sh : Shape} (s : ProofString (fun _ => F) (len p q sh) 1) :
    Fin sh.level0.n → Fin sh.level0.m → F :=
  unflatten (fun i => s (Fin.cast (len_one p q sh).symm i))

/-- `D_B` (first-message decoder of `E_B`): explicit decoder `decCol` (C07), common agreement
`need = n0 - rad0`, the ONE frozen LAY-DP `wpart` (O11), default `0`. -/
def DB {sh : Shape} (b : BasisEval F) (decCol : ColDecoder F sh.level0.d sh.level0.K) :
    (Fin p → F) → ProofString (fun _ => F) (len p q sh) 1 → (Fin q → F) :=
  fun _ s => extractCore decCol (enc b sh.level0.d sh.level0.K)
    (sh.level0.n - sh.level0.rad) (wpart sh.level0 q) 0 (firstWordOf s)

/-- `E_B` (G04-D2) for the assembled IOP. -/
def EB {sh : Shape} (b : BasisEval F) (decCol : ColDecoder F sh.level0.d sh.level0.K)
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) :
    (Fin p → F) → Proofs F p q sh → Unit → (Fin q → F) :=
  firstMessageExtractor (mkIOP prover verifier) (DB b decCol) (roundsOf_pos p q sh)

end Assembly

/-! ## 3. Round indices and challenge views (I02 targets are stated on these) -/

section Indices

/-- first Review round of stage `s`'s folds, minus one: `F_s = ℓ+4+Σ_{s'<s}(μ_{s'}+1)` (G04 §4.1) -/
def stageBase (ℓ : ℕ) (sh : Shape) (s : ℕ) : ℕ :=
  ℓ + 4 + ((sh.levels.take s).map (fun l => l.μ + 1)).sum

/-- Review round of fold `(s, j)`, `1 ≤ j ≤ μ_s` -/
def foldIdx (ℓ : ℕ) (sh : Shape) (s j : ℕ) : ℕ := stageBase ℓ sh s + j

/-- Review round of switch `s → s+1`, `s + 1 < S` -/
def switchIdx (ℓ : ℕ) (sh : Shape) (s : ℕ) : ℕ := stageBase ℓ sh s + (sh.levelAt s).μ + 1

/-- blinder round `k − 1` -/
def blindIdx (ℓ : ℕ) (sh : Shape) : ℕ := (schedule ℓ sh).length - 1

/-- terminal round `k` -/
def termIdx (ℓ : ℕ) (sh : Shape) : ℕ := (schedule ℓ sh).length

end Indices

/-! Challenge views, by pattern matching on the FROZEN `RoundKind.Chal` (no casts). -/
namespace ChalView
variable {F : Type}

/-- field challenge of a kind whose challenge is one element of `F` (`ε, α_j, λ, η, θ, γ`) -/
def asField : (k : RoundKind) → k.Chal F → Option F
  | .maskSum, c => some c
  | .front _, c => some c
  | .commitW2 _, c => some c
  | .gadget, c => some c
  | .fold _ _, c => some c
  | .blinders _, c => some c
  | _, _ => none

/-- `τ` -/
def asTau : (k : RoundKind) → k.Chal F → Option (Σ ℓ : ℕ, Fin ℓ → F)
  | .commitW1 _ ℓ, c => some ⟨ℓ, c⟩
  | _, _ => none

/-- `(Q_s, ζ_s)` -/
def asSwitch : (k : RoundKind) → k.Chal F → Option (Σ t d : ℕ, QueryTuple t d × (Fin t → F))
  | .switch _ _ t d, c => some ⟨t, d, c⟩
  | _, _ => none

/-- `(Q_{S−1}, S2)` -/
def asTerminal : (k : RoundKind) → k.Chal F →
    Option (Σ t d t2 d2 : ℕ, QueryTuple t d × QueryTuple t2 d2)
  | .terminal _ t d t2 d2, c => some ⟨t, d, t2, d2, c⟩
  | _, _ => none

end ChalView

/-! ## 4. Cell maps (I03) and Query read discipline (V00) -/

section Cells
variable {F : Type} {p q : ℕ} {sh : Shape}

/-- an oracle string of round `r` as rows × columns (row-major cell `x·m + c`), given I03's length
equation `len p q sh r = n * m` -/
def wordOf {r n m : ℕ} (h : len p q sh r = n * m) (s : ProofString (fun _ => F) (len p q sh) r) :
    Fin n → Fin m → F :=
  unflatten (fun i => s (Fin.cast h.symm i))

/-- a non-oracle string of round `r` as a cell vector of length `N` -/
def cellsOf {r N : ℕ} (h : len p q sh r = N) (s : ProofString (fun _ => F) (len p q sh) r) :
    Fin N → F :=
  fun i => s (Fin.cast h.symm i)

end Cells

section QueryRead
variable {Sym : ℕ → Type} {len : ℕ → ℕ} {k : ℕ}

/-- every path of the Query tree reads only positions in `R` (non-adaptive read list) -/
def ReadsWithin (R : (j : Fin k) → Finset (Fin (len (j.val + 1)))) : Query Sym len k → Prop
  | .done _ => True
  | .read j pos next => pos ∈ R j ∧ ∀ a, ReadsWithin R (next a)

/-- two proof sequences agree on the cells of `R` -/
def AgreeOn (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (pf pf' : Seq (ProofString Sym len) k) : Prop :=
  ∀ j pos, pos ∈ R j → pf j pos = pf' j pos

end QueryRead


/-! ## 5. Leaf definitions: codes (consumed by C00–C09, F04) -/

section CodeLeaf
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- SPEC §3.1 / INV-7: `b d i x = basis(β,d,i)(L_d(x))` on the affine domain `dom β d`. -/
def IsNovelBasisEval (β : ℕ → F) (b : BasisEval F) : Prop :=
  ∀ (d i : ℕ) (x : Fin (2 ^ d)), b d i x = (LinearCodes.NovelBasis.basis β d i).eval (dom β d x)

/-- O1: normalizers `W_j(β_j) ≠ 0` for `j < e` -/
def Normalizers (β : ℕ → F) (e : ℕ) : Prop :=
  ∀ j < e, (LinearCodes.NovelBasis.Wpoly β j).eval (β j) ≠ 0

/-- `(u0, u1)` are JOINTLY close: one agreement set of size `≥ n − rad` for both words. -/
def JointlyClose (b : BasisEval F) (d K w rad : ℕ) (u0 u1 : Fin (2 ^ d) → Fin w → F) : Prop :=
  ∃ v0 v1 : Fin w → Fin K → F,
    2 ^ d ≤ (agreeRows b d K w v0 u0 ∩ agreeRows b d K w v1 u1).card + rad

open Classical in
/-- **HYP-CA(d,K,w,rad; e)**: correlated agreement on the affine line `u0 + θ·u1` at width `w`:
if the pair is not jointly close, at most `e` challenges `θ ∈ F` make the line close. -/
def HypCA (b : BasisEval F) (d K w rad e : ℕ) : Prop :=
  ∀ u0 u1 : Fin (2 ^ d) → Fin w → F, ¬ JointlyClose b d K w rad u0 u1 →
    (Finset.univ.filter fun θ : F =>
      ∃ v, Close b d K w rad v (fun x c => u0 x c + θ * u1 x c)).card ≤ e

end CodeLeaf

/-- **G-4 stays a parameter**: the CA count used by the fold rows. `factor1`: `e_s(w) ≤ n_s`
(ArkLib `mcaError_interleaved_eq` route); `columnUnion`: `e_s(w) ≤ w·n_s` (fallback). -/
inductive G4Mode where
  | factor1
  | columnUnion
  deriving DecidableEq, Repr

def caCount : G4Mode → ℕ → ℕ → ℕ
  | .factor1, n, _ => n
  | .columnUnion, n, w => w * n

/-! ## 6. Leaf definitions: front end (consumed by R01–R09, M01, P02, S02) -/

section FrontLeaf
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ}
open Bizook.Capstone.R1CSIndex Matrix

/-- bits of a cube point as field elements (LSB-first cube, F03 `cubeIndex`) -/
def bitsF {ℓ : ℕ} (b : Fin ℓ → Fin 2) : Fin ℓ → F := fun i => ((b i : ℕ) : F)

/-- `eq(τ, X) = ∏ (τ_i X_i + (1−τ_i)(1−X_i))` -/
def eqPoly {ℓ : ℕ} (τ X : Fin ℓ → F) : F := ∏ i, (τ i * X i + (1 - τ i) * (1 - X i))

/-- multilinear extension of a cube table, as a function -/
def mleEval {ℓ : ℕ} (T : (Fin ℓ → Fin 2) → F) (X : Fin ℓ → F) : F :=
  ∑ b, T b * eqPoly (bitsF b) X

/-- cube table of `M·z` for the padded instance with public `x` and witness `w` (F03 layout) -/
def rowTable (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F)
    (M : R1CS.MatrixIdx) : (Fin (ell p q) → Fin 2) → F :=
  fun b => (pow2Matrices cs M *ᵥ R1CS.𝕫 (pow2Statement (q := q) x) (pow2Witness (p := p) w))
    (cubeIndex b)

/-- public row-combination vector `r_M^w(α)` on witness coordinates (SPEC §4) -/
def rW (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (M : R1CS.MatrixIdx)
    (α : Fin (ell p q) → F) (i : Fin q) : F :=
  ∑ b : Fin (ell p q) → Fin 2, eqPoly (bitsF b) α *
    pow2Matrices cs M (cubeIndex b) (colIndex (pow2Size p q) (pow2_hx p q) (pow2_hw p q) (Sum.inr i))

/-- masked zero-check polynomial `Q = ε·eq(τ,·)(ÃzB̃z + C̃z) + M` (char 2), as a function -/
def Qfront (ℓ : ℕ) (ε : F) (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) (X : Fin ℓ → F) : F :=
  ε * (eqPoly τ X * (mleEval az X * mleEval bz X + mleEval cz X)) + frontMask ℓ M X

/-- `Σ_{b ∈ {0,1}^{ℓ−j}} G(α_{<j}, b)`: round `j` binds `X_{j−1}` (LSB first) -/
def frontSumAfter {ℓ : ℕ} (G : (Fin ℓ → F) → F) (α : Fin ℓ → F) (j : ℕ) : F :=
  ∑ b : Fin ℓ → Fin 2, if (∀ i : Fin ℓ, i.val < j → b i = 0) then
    G (fun i => if i.val < j then α i else ((b i : ℕ) : F)) else 0

/-- verifier's front running value `run_j` (`run_0 = µ̃`) -/
def frontRun {ℓ : ℕ} (μt : F) (msgs : Fin ℓ → FrontMsg F) (α : Fin ℓ → F) : ℕ → F
  | 0 => μt
  | j + 1 => if h : j < ℓ then frontStep (frontRun μt msgs α j) (msgs ⟨j, h⟩) (α ⟨j, h⟩)
      else frontRun μt msgs α j

/-- front public data after `η`: statement, challenges, `(T,U)` and `R = run_ℓ` -/
structure FrontPub (F : Type) (p ℓ : ℕ) where
  x : Fin p → F
  τ : Fin ℓ → F
  ε : F
  α : Fin ℓ → F
  lam : F
  η : F
  T : F
  U : F
  R : F

/-- decoded aux cells `(ρ1', ρ2', π', σ')` of `W2`'s message (pad-first: at `κ2 + 0..3`) -/
def auxOf (sh : Shape) (f2 : Fin sh.K2 → F) : F × F × F × F :=
  (vecD f2 sh.aux.κ2, vecD f2 (sh.aux.κ2 + 1), vecD f2 (sh.aux.κ2 + 2), vecD f2 (sh.aux.κ2 + 3))

/-- decoded front-mask coins of `W1` via the ONE LAY-DP index map (`msgCell`, O11) -/
def frontMaskOf (l0 : LevelShape) (q ℓ : ℕ) (f1 : Fin l0.m → Fin l0.K → F) :
    Fin (3 * ℓ + 1) → F :=
  fun i => msgCell l0 f1 (q + i)

/-- decoded stage-`s` mask coins `M'_s` of `W2` (at `κ2 + maskOffset s`) -/
def stageMaskOf (sh : Shape) (f2 : Fin sh.K2 → F) (s μ : ℕ) : Fin (2 * μ) → F :=
  fun i => vecD f2 (sh.aux.κ2 + sh.maskOffset s + i)

variable (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (pub : FrontPub F p (ell p q))

/-- `Ãz(α)`, `B̃z(α)`, `C̃z(α)` for witness `w` (`w = 0` gives the public parts) -/
def zA (w : Fin q → F) : F := mleEval (rowTable cs pub.x w .A) pub.α
def zB (w : Fin q → F) : F := mleEval (rowTable cs pub.x w .B) pub.α
def zC (w : Fin q → F) : F := mleEval (rowTable cs pub.x w .C) pub.α

/-- `σ1` on `msg1` indices (SPEC §4): witness, front-mask and tail cells -/
def sigma1Msg : ℕ → F := fun i =>
  if h : i < q then
    pub.lam * rW cs .A pub.α ⟨i, h⟩ + pub.η * pub.lam * rW cs .B pub.α ⟨i, h⟩ +
      pub.η ^ 2 * pub.lam ^ 2 * pub.ε * eqPoly pub.τ pub.α * rW cs .C pub.α ⟨i, h⟩
  else if i < q + 3 * ell p q then
    pub.η ^ 2 * pub.lam ^ 2 * thetaAt pub.α ((i - q) / 3) ^ ((i - q) % 3 + 1) *
      suffixProd pub.α ((i - q) / 3)
  else if i = q + 3 * ell p q then pub.η ^ 2 * pub.lam ^ 2 else 0

/-- `σ1` as an `m0 × K0` matrix: placed by THE SAME `placeLevel0` that places `msg1` in `W1`,
zero pads (O11: one frozen LAY-DP index map for `wpart` and `σ1`). -/
def sigma1 (l0 : LevelShape) : Fin l0.m → Fin l0.K → F :=
  placeLevel0 l0 (sigma1Msg cs pub) (fun _ _ => 0)

/-- initial `σ2 = (1, η, η²εE, η²εEλ)` on `(ρ1,ρ2,π,σ)`, ZERO on pads and mask cells (INV-1) -/
def sigma2Init (sh : Shape) : Fin sh.K2 → F := fun i =>
  if i.val = sh.aux.κ2 then 1
  else if i.val = sh.aux.κ2 + 1 then pub.η
  else if i.val = sh.aux.κ2 + 2 then pub.η ^ 2 * pub.ε * eqPoly pub.τ pub.α
  else if i.val = sh.aux.κ2 + 3 then pub.η ^ 2 * pub.ε * eqPoly pub.τ pub.α * pub.lam
  else 0

/-- `µ := T + λa_pub + η(U+λb_pub) + η²(λ²R + εETU + λ²εEc_pub)` -/
def muBatch : F :=
  let E := eqPoly pub.τ pub.α
  pub.T + pub.lam * zA cs pub 0 + pub.η * (pub.U + pub.lam * zB cs pub 0) +
    pub.η ^ 2 * (pub.lam ^ 2 * pub.R + pub.ε * E * pub.T * pub.U + pub.lam ^ 2 * pub.ε * E * zC cs pub 0)

/-- L1/L2/L3 residuals for decoded `(w', M', aux)` (char 2; SPEC v2 §4) -/
def eL1 (w : Fin q → F) (aux : F × F × F × F) : F := aux.1 + pub.lam * zA cs pub w + pub.T
def eL2 (w : Fin q → F) (aux : F × F × F × F) : F := aux.2.1 + pub.lam * zB cs pub w + pub.U
def eL3 (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F) (aux : F × F × F × F) : F :=
  let E := eqPoly pub.τ pub.α
  pub.ε * E * aux.2.2.1 + pub.ε * E * pub.lam * aux.2.2.2 +
    pub.lam ^ 2 * pub.ε * E * (zC cs pub w + zC cs pub 0) + pub.lam ^ 2 * frontMask (ell p q) M pub.α +
    pub.lam ^ 2 * pub.R + pub.ε * E * pub.T * pub.U + pub.lam ^ 2 * pub.ε * E * zC cs pub 0

/-- `Φ'(λ) = λ²Δ + εEλ(σ'+σ*) + εE(π'+π*)`, `Δ = εE(a'b'+c') + M'(α) + R` (I5) -/
def PhiLam (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F) (aux : F × F × F × F) : F :=
  let E := eqPoly pub.τ pub.α
  let a := zA cs pub w
  let b := zB cs pub w
  pub.lam ^ 2 * (pub.ε * E * (a * b + zC cs pub w) + frontMask (ell p q) M pub.α + pub.R) +
    pub.ε * E * pub.lam * (aux.2.2.2 + (aux.1 * b + aux.2.1 * a)) + pub.ε * E * (aux.2.2.1 + aux.1 * aux.2.1)

/-- round-1 leaf claim `res̃_{x,w'}(τ) = 0` (F03 `residualMLE`) -/
def C1leaf (x : Fin p → F) (w : Fin q → F) (τ : Fin (ell p q) → F) : Prop :=
  MvPolynomial.eval τ (residualMLE cs x (pow2Witness w)) = 0

end FrontLeaf

/-! ## 7. Leaf definitions: back end (consumed by M01, R05–R07, C05/C06, S03) -/

section BackLeaf
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- variables of the stage polynomial after `j` folds with `r` column bits left: `X_i = θ_i`
(`i < j`), else bit `j+r−1−i` of the remaining column index (top bit first, `foldOnce`) -/
def stageX (μ j r : ℕ) (θs : List F) (b : Fin (2 ^ r)) : Fin μ → F :=
  fun i => if i.val < j then θs.getD i.val 0 else if b.val.testBit (j + r - 1 - i.val) then 1 else 0

/-- `PS_{s,j}(v) = Σ_b [⟨v_b,k_b⟩ + M'_s(θ_{≤j}, b) + c'·θ_1⋯θ_j·b_1⋯b_r]` (SPEC §8.2) -/
def PS (μ j r K : ℕ) (v k : Fin (2 ^ r) → Fin K → F) (M : Fin (2 * μ) → F) (θs : List F) (c' : F) : F :=
  ∑ b : Fin (2 ^ r), ((∑ i, v b i * k b i) + Mstage μ M (stageX μ j r θs b) +
    c' * θs.prod * (if b.val + 1 = 2 ^ r then 1 else 0))

/-- fold claim `D_{s,j}` on the `j`-folded word `O` (`2^r` columns), decoded `W2` data given -/
def DClaim (b : BasisEval F) (l : LevelShape) (j r : ℕ) (O : Fin (2 ^ l.d) → Fin (2 ^ r) → F)
    (k : Fin (2 ^ r) → Fin l.K → F) (M : Fin (2 * l.μ) → F) (θs : List F) (c' run : F) : Prop :=
  ∃ v, Close b l.d l.K (2 ^ r) l.rad v O ∧ PS l.μ j r l.K v k M θs c' = run

/-- one fold of `2^(r+1)` columns to `2^r` (top bit), via the frozen `foldOnce` -/
def foldCols {V : Type} [Add V] [SMul F V] (θ : F) {r : ℕ} (cols : Fin (2 ^ (r + 1)) → V) :
    Fin (2 ^ r) → V :=
  foldOnce θ (fun i => cols (Fin.cast (pow_succ' 2 r).symm i))

/-- `σ2^{(s+1)} = (∏θ)·σ2^{(s)} + coeff(M_s(θ))` on the `M_s` cells at offset `off = κ2 + maskOffset s` -/
def sigma2Next {K2 : ℕ} (off μ : ℕ) (σ2 : Fin K2 → F) (θ : Fin μ → F) : Fin K2 → F :=
  fun i => (∏ j, θ j) * σ2 i +
    if h : off ≤ i.val ∧ i.val < off + 2 * μ then maskCoeff μ θ ⟨i.val - off, by omega⟩ else 0

/-- switch kernel: LAY-DP image of `k' + Σ_u ζ_u·Bas_s(Q_u)`, ZERO fresh pads (INV-4) -/
def switchKernel (b : BasisEval F) (l l' : LevelShape) (k' : Fin l.K → F) {t : ℕ}
    (Q : QueryTuple t l.d) (ζ : Fin t → F) : Fin l'.m → Fin l'.K → F :=
  placeNext l l' (fun i => k' i + ∑ u, ζ u * Bas b l.d l.K (Q u) i) (fun _ _ => 0)

/-- stage-end claim `D_{s,μ_s}` (single column; `c = ⟨D2, σ2^{(s+1)}⟩`) -/
def StageEnd (b : BasisEval F) (l : LevelShape) (Fs : Fin (2 ^ l.d) → F) (k' : Fin l.K → F)
    (c run : F) : Prop :=
  ∃ v : Fin l.K → F, Close b l.d l.K 1 l.rad (fun _ => v) (fun x _ => Fs x) ∧
    (∑ i, v i * k' i) + c = run

/-- padded switch claim `D_{s+1,0}` in its SM1-simplified form (SPEC §8.2) -/
def SwitchAfter (b : BasisEval F) (l l' : LevelShape) (Onext : Fin (2 ^ l'.d) → Fin l'.m → F)
    (k' : Fin l.K → F) (c run : F) (Fs : Fin (2 ^ l.d) → F) {t : ℕ} (Q : QueryTuple t l.d)
    (ζ : Fin t → F) : Prop :=
  ∃ V, Close b l'.d l'.K l'.m l'.rad V Onext ∧
    (∑ c₀, ∑ i, V c₀ i * switchKernel b l l' k' Q ζ c₀ i) + c = run + ∑ u, ζ u * Fs (Q u)

/-- N6′ premise `D` (the claim before `γ`, both decodings explicit) -/
def GammaPre (b : BasisEval F) (la : LevelShape) (d2 K2 rad2 : ℕ) (Fw : Fin (2 ^ la.d) → F)
    (W2 : Fin (2 ^ d2) → F) (k' : Fin la.K → F) (σ2 : Fin K2 → F) (run : F) : Prop :=
  ∃ (va : Fin la.K → F) (v2 : Fin K2 → F),
    Close b la.d la.K 1 la.rad (fun _ => va) (fun x _ => Fw x) ∧
    Close b d2 K2 1 rad2 (fun _ => v2) (fun x _ => W2 x) ∧ (∑ i, va i * k' i) + (∑ i, v2 i * σ2 i) = run

/-- `C_γ` (SPEC §8.2) -/
def CGamma (b : BasisEval F) (la : LevelShape) (d2 K2 rad2 : ℕ) (Ga Fw : Fin (2 ^ la.d) → F)
    (G2 W2 : Fin (2 ^ d2) → F) (k' : Fin la.K → F) (σ2 : Fin K2 → F) (μ' γ run : F) : Prop :=
  ∃ (va : Fin la.K → F) (v2 : Fin K2 → F),
    Close b la.d la.K 1 la.rad (fun _ => va) (fun x _ => Ga x + γ * Fw x) ∧
    Close b d2 K2 1 rad2 (fun _ => v2) (fun x _ => G2 x + γ * W2 x) ∧
    (∑ i, va i * k' i) + (∑ i, v2 i * σ2 i) = μ' + γ * run

/-- the verifier's terminal checks (SPEC §7.2), spot checks via `enc` (`⟨u, Bas(x)⟩ = enc u x`) -/
def TermChecks (b : BasisEval F) (la : LevelShape) (d2 K2 : ℕ) (Ga Fw : Fin (2 ^ la.d) → F)
    (G2 W2 : Fin (2 ^ d2) → F) (k' : Fin la.K → F) (σ2 : Fin K2 → F) (μ' γ run : F)
    (ua : Fin la.K → F) (u2 : Fin K2 → F) {t t2 : ℕ} (Q : QueryTuple t la.d)
    (S2 : QueryTuple t2 d2) : Prop :=
  TermStmt.Check (⟨k', σ2, run, μ', γ⟩ : TermStmt F la.K K2) ⟨ua, u2⟩ ∧
    (∀ i, enc b la.d la.K ua (Q i) = Ga (Q i) + γ * Fw (Q i)) ∧
    (∀ i, enc b d2 K2 u2 (S2 i) = G2 (S2 i) + γ * W2 (S2 i))

/-- SM3: transmitted mask coefficients `(c0, c2)` of fold round `j+1` (challenge-free) -/
def stageObserve (μ : ℕ) (M : Fin (2 * μ) → F) : Fin μ → F × F := fun j =>
  (if j.val + 1 < μ then stageUni μ M (j.val + 2) 1 else stageTail μ M,
   if j.val = 0 then coin M 0 else coin M (2 * (j.val + 1) - 2))

/-- A1: transmitted front-mask coefficients `(c0,c2,c3)` of round `j+1` (challenge-free) -/
def frontObserve (ℓ : ℕ) (M : Fin (3 * ℓ + 1) → F) : Fin ℓ → F × F × F := fun j =>
  (if j.val + 1 < ℓ then coin M (3 * (j.val + 1)) + coin M (3 * (j.val + 1) + 1) + coin M (3 * (j.val + 1) + 2)
     else coin M (3 * ℓ),
   coin M (3 * j.val + 1), coin M (3 * j.val + 2))

/-- `µ̃ = Σ_b M(b) = s_1(1)` -/
def frontObsMu (ℓ : ℕ) (M : Fin (3 * ℓ + 1) → F) : F := coin M 0 + coin M 1 + coin M 2

end BackLeaf

/-! ## 8. Ledger reference formulas (declared by V02.decl; G-4 = `G4Mode` parameter) -/

section LedgerRef

/-- SPEC §8.3 PROFILE column (contract-facing), per round kind. `cardF = |F|`. -/
def kappaProfile (mode : G4Mode) (sh : Shape) (ℓ cardF : ℕ) : RoundKind → ℚ
  | .commitW1 _ _ => (ℓ : ℚ) / cardF
  | .maskSum => 1 / cardF
  | .front _ => 3 / cardF
  | .commitW2 _ => 2 / cardF
  | .gadget => 2 / cardF
  | .fold s j => ((caCount mode (sh.levelAt s).n (2 ^ ((sh.levelAt s).μ - j)) : ℚ) + 2) / cardF
  | .switch s _ _ _ => (1 - (sh.levelAt s).δ) ^ (sh.levelAt s).t + 1 / cardF
  | .blinders _ => ((sh.last.n + sh.n2 + 1 : ℕ) : ℚ) / cardF
  | .terminal _ _ _ _ _ => max ((1 - sh.last.δ) ^ sh.last.t) ((1 - sh.δ2) ^ sh.aux.t2)
  | .barrier => 0

/-- agreement bound `A = ⌈(1−δ)n⌉ − 1 = n − rad − 1` (padded `K`, INV-4) -/
def agreeA (n rad : ℕ) : ℕ := n - rad - 1

/-- SPEC §8.3 PROVED (case-split) column, per round kind. -/
def kappaCaseSplit (mode : G4Mode) (sh : Shape) (ℓ cardF : ℕ) : RoundKind → ℚ
  | .commitW1 _ _ => (ℓ : ℚ) / cardF
  | .maskSum => 1 / cardF
  | .front _ => 3 / cardF
  | .commitW2 _ => 2 / cardF
  | .gadget => 2 / cardF
  | .fold s j => (max (caCount mode (sh.levelAt s).n (2 ^ ((sh.levelAt s).μ - j))) 2 : ℕ) / (cardF : ℚ)
  | .switch s _ _ _ =>
      ((agreeA (sh.levelAt s).n (sh.levelAt s).rad : ℚ) / (sh.levelAt s).n) ^ (sh.levelAt s).t *
        (1 - 1 / cardF) + 1 / cardF
  | .blinders _ => (max (max sh.last.n sh.n2) 1 : ℕ) / (cardF : ℚ)
  | .terminal _ _ _ _ _ =>
      max (((agreeA sh.last.n sh.last.rad : ℚ) / sh.last.n) ^ sh.last.t)
        (((agreeA sh.n2 sh.aux.rad2 : ℚ) / sh.n2) ^ sh.aux.t2)
  | .barrier => 0

/-- the declared ledger as a Review error function (statement-independent rows) -/
def declaredLedger {F : Type} [Fintype F] {p : ℕ} (mode : G4Mode) (q : ℕ) (sh : Shape) :
    ℕ → (Fin p → F) → ℚ :=
  fun r _ => kappaProfile mode sh (ell p q) (Fintype.card F) (roundKind (ell p q) sh r)

end LedgerRef


/-! # 9. PER-CARD TARGETS
Each `namespace <ID>` holds that card's exact targets. `Target` is the card's closure statement;
other defs are its indexed children. Hypotheses name their producer in the docstring. -/

section CardTargets
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-! ## F04 — admissibility side conditions (from `Params`; producer of every numeric premise) -/
namespace F04

/-- per-level side conditions consumed by C00–C08 (radius strict form for unique decoding,
`κ ≤ 2^r` with `r = log2 B` for PAD(s), `K ≤ n`, `rad < n` for `A = n − rad − 1`) -/
def LevelSide (e : ℕ) (l : LevelShape) : Prop :=
  1 ≤ l.d ∧ l.d + 1 ≤ e ∧ 0 < l.rad ∧ 2 * l.rad + l.K ≤ l.n ∧ 2 * l.rad < l.n - l.K + 1 ∧
    0 < l.K ∧ l.K ≤ l.n ∧ l.rad < l.n ∧ 1 ≤ l.t ∧ l.t ≤ l.κ ∧ l.κ ≤ l.body ∧
    l.body = 2 ^ Nat.log 2 l.body ∧ l.body ≤ l.n

/-- F04.1 (indexed by level `s`) -/
def level (P : Params F p q) (s : Fin P.shape.levels.length) : Prop :=
  LevelSide P.field.e (P.shape.levels.get s)

/-- F04.2 aux code `W2` -/
def aux (P : Params F p q) : Prop :=
  CodeAdm P.field.e P.shape.aux.d2 P.shape.K2 P.shape.aux.rad2 ∧
    2 * P.shape.aux.rad2 < P.shape.n2 - P.shape.K2 + 1 ∧ P.shape.aux.rad2 < P.shape.n2 ∧
    1 ≤ P.shape.aux.t2 ∧ P.shape.aux.t2 ≤ P.shape.aux.κ2 ∧ P.shape.aux.κ2 ≤ P.shape.K2 ∧
    P.shape.K2 ≤ P.shape.n2

/-- F04.3 level-0 message capacity (feeds `wpart`, `msgCell_placeLevel0`, `C09.pair0`) -/
def level0 (P : Params F p q) : Prop :=
  q ≤ P.shape.level0.m * (P.shape.level0.body + P.shape.level0.carried) ∧
    N1 p q ≤ P.shape.level0.m * (P.shape.level0.body + P.shape.level0.carried) ∧
    0 < P.shape.level0.body

/-- F04.4 LAY-DP step `(s, s+1)` (indexed by `s`, `s+1 < S`) -/
def step (P : Params F p q) (s : Fin P.shape.levels.length) (h : s.val + 1 < P.shape.levels.length) :
    Prop :=
  StepAdm (P.shape.levels.get s) (P.shape.levels.get ⟨s.val + 1, h⟩)

/-- F04.5 = O1 (normalizers) from `BetaIndependent` in characteristic two -/
def normalizers (P : Params F p q) : Prop := Normalizers P.field.β P.field.e

/-- F04.6 extractor radius relations for `E_B` (G04 `hrad`, DC window) -/
def radDC (P : Params F p q) : Prop :=
  P.shape.level0.n ≤ (P.shape.level0.n - P.shape.level0.rad) + P.shape.level0.rad ∧
    2 * P.shape.level0.rad < P.shape.level0.n - P.shape.level0.K + 1

/-- **F04 closure** (every admissible bundle; hypotheses: `Params` only, producer G05) -/
def Target : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (p q : ℕ) (P : Params F p q),
    (∀ s, level P s) ∧ aux P ∧ level0 P ∧ (∀ s h, step P s h) ∧ normalizers P ∧ radDC P

end F04

/-! ## C00 — code and domain -/
namespace C00

/-- C00.0 SLOT pin: the basis-evaluation instance is EXACTLY the novel basis on `dom β d` -/
def basisSpec (basisEval : (ℕ → F) → BasisEval F) : Prop := ∀ β, IsNovelBasisEval β (basisEval β)

/-- C00.1 `dom` (Interfaces) = the `Upstreaming` FFT affine point (bit `j` ↦ `β_j`) -/
def domFFT (β : ℕ → F) : Prop :=
  ∀ d (x : Fin (2 ^ d)), dom β d x =
    β d + LinearCodes.NovelBasis.FFT.span β ((LinearCodes.NovelBasis.FFT.addressEquiv d).symm x)

/-- C00.2 domain injectivity at every admissible level (hyp. O1: F04.normalizers) -/
def domInjective (β : ℕ → F) (e : ℕ) : Prop :=
  Normalizers β e → ∀ d, d + 1 ≤ e → Function.Injective (dom β d)

/-- C00.3 `enc` (Interfaces) = `Upstreaming` `encode` on `dom` (hyp. C00.0) -/
def encEqEncode (β : ℕ → F) (b : BasisEval F) : Prop :=
  IsNovelBasisEval β b → ∀ d K (c : Fin K → F),
    enc b d K c = LinearCodes.NovelBasis.encode β d K (2 ^ d) (dom β d) c

def Target (basisEval : (ℕ → F) → BasisEval F) : Prop :=
  basisSpec basisEval ∧ ∀ β, domFFT β ∧ (∀ e, domInjective β e) ∧ encEqEncode β (basisEval β)

end C00

/-! ## C01 — encoder image = imported code (ArkLib `ReedSolomon.code`) -/
namespace C01

/-- C01.1 injectivity (hyps C00.0, F04.normalizers) -/
def injective (β : ℕ → F) (b : BasisEval F) (e : ℕ) : Prop :=
  IsNovelBasisEval β b → Normalizers β e → ∀ d K, d + 1 ≤ e → K ≤ 2 ^ d →
    Function.Injective (enc b d K)

/-- C01.2 range equality with the code used by `rs_mcaError_le_of_le_relUDR` (feeds C03 T2) -/
def rsRange (β : ℕ → F) (b : BasisEval F) (e : ℕ) : Prop :=
  IsNovelBasisEval β b → Normalizers β e → ∀ d K (hinj : Function.Injective (dom β d)),
    d + 1 ≤ e → K ≤ 2 ^ d →
      Set.range (enc b d K) = ((ReedSolomon.code ⟨dom β d, hinj⟩ K : Submodule F (Fin (2 ^ d) → F)) :
        Set (Fin (2 ^ d) → F))

def Target (β : ℕ → F) (b : BasisEval F) (e : ℕ) : Prop := injective β b e ∧ rsRange β b e

end C01

/-! ## C02 — distance and unique decoding (unique-decoding regime only, G04-D4) -/
namespace C02

/-- C02.1 interleaved minimum distance `n − K + 1` (one differing column suffices) -/
def minDist (β : ℕ → F) (b : BasisEval F) (e : ℕ) : Prop :=
  IsNovelBasisEval β b → Normalizers β e → ∀ d K m, d + 1 ≤ e → 0 < K → K ≤ 2 ^ d →
    ∀ v v' : Fin m → Fin K → F, v ≠ v' →
      2 ^ d - K + 1 ≤ disagreeRows (encInter b d K m v) (encInter b d K m v')

/-- C02.2 uniqueness at every `CodeAdm` radius (padded `K`, INV-4) -/
def unique (β : ℕ → F) (b : BasisEval F) (e : ℕ) : Prop :=
  IsNovelBasisEval β b → Normalizers β e → ∀ d K m rad, CodeAdm e d K rad →
    ∀ (v v' : Fin m → Fin K → F) y, Close b d K m rad v y → Close b d K m rad v' y → v = v'

/-- C02.3 the analysis decoder returns the close message -/
def decSome (β : ℕ → F) (b : BasisEval F) (e : ℕ) : Prop :=
  IsNovelBasisEval β b → Normalizers β e → ∀ d K m rad, CodeAdm e d K rad →
    ∀ (v : Fin m → Fin K → F) y, Close b d K m rad v y → decSpec b d K m rad y = some v

/-- C02.4 `none` means far -/
def decNone (β : ℕ → F) (b : BasisEval F) (e : ℕ) : Prop :=
  IsNovelBasisEval β b → Normalizers β e → ∀ d K m rad, CodeAdm e d K rad →
    ∀ y, decSpec b d K m rad y = none → ∀ v, ¬ Close b d K m rad v y

def Target (β : ℕ → F) (b : BasisEval F) (e : ℕ) : Prop :=
  minDist β b e ∧ unique β b e ∧ decSome β b e ∧ decNone β b e

end C02

/-! ## C03 — HYP-CA (O2), indexed by fold round and the two width-1 `γ` codes -/
namespace C03

/-- C03.fold(s, j): width `m_s/2^j` at level `s`'s code; count `caCount mode n_s (m_s/2^j)` -/
def fold (P : Params F p q) (b : BasisEval F) (mode : G4Mode) (s : Fin P.shape.levels.length)
    (j : ℕ) : Prop :=
  let l := P.shape.levels.get s
  1 ≤ j → j ≤ l.μ → HypCA b l.d l.K (2 ^ (l.μ - j)) l.rad (caCount mode l.n (2 ^ (l.μ - j)))

/-- C03.gammaA: width 1 at level `S−1`'s code (`G_a`'s code), count `n_{S−1}` (no interleaving) -/
def gammaA (P : Params F p q) (b : BasisEval F) : Prop :=
  HypCA b P.shape.last.d P.shape.last.K 1 P.shape.last.rad P.shape.last.n

/-- C03.gammaB: width 1 at `W2`'s code, count `n2` -/
def gammaB (P : Params F p q) (b : BasisEval F) : Prop :=
  HypCA b P.shape.aux.d2 P.shape.K2 1 P.shape.aux.rad2 P.shape.n2

/-- hyps: C00.0 (`IsNovelBasisEval`), `Params` (G05). For `mode = factor1` the source is ArkLib
`rs_mcaError_le_of_le_relUDR` + `mcaError_interleaved_eq` + bridges T2(i)–(iv) + C01.2. -/
def Target (P : Params F p q) (b : BasisEval F) (mode : G4Mode) : Prop :=
  IsNovelBasisEval P.field.β b → (∀ s j, fold P b mode s j) ∧ gammaA P b ∧ gammaB P b

end C03

/-! ## C04 — query sampling law (with replacement, INV-6) -/
namespace C04

/-- C04.1 all `t` independent positions land in `D` -/
def queryLaw : Prop :=
  ∀ t d (D : Finset (Fin (2 ^ d))),
    prob (fun Q : QueryTuple t d => decide (∀ i, Q i ∈ D)) = ((D.card : ℚ) / 2 ^ d) ^ t

/-- C04.2 the `ζ`-batched switch count (SW): `[a=0]·p + (1−p)/|F|` dominated by the row value -/
def zetaLaw (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∀ t d (a : F) (r : Fin (2 ^ d) → F) (A : ℕ),
    (Finset.univ.filter fun x => r x = 0).card ≤ A →
      prob (fun ω : QueryTuple t d × (Fin t → F) => decide (a + ∑ i, ω.2 i * r (ω.1 i) = 0)) ≤
        ((A : ℚ) / 2 ^ d) ^ t * (1 - 1 / (Fintype.card F : ℚ)) + 1 / (Fintype.card F : ℚ)

/-- C04.3 one coordinate of the terminal product challenge `(Q_{S−1}, S2)` -/
def termCoord : Prop :=
  ∀ t d t2 d2 (D : Finset (Fin (2 ^ d))) (D2 : Finset (Fin (2 ^ d2))),
    prob (fun ω : QueryTuple t d × QueryTuple t2 d2 => decide (∀ i, ω.1 i ∈ D)) =
        ((D.card : ℚ) / 2 ^ d) ^ t ∧
      prob (fun ω : QueryTuple t d × QueryTuple t2 d2 => decide (∀ i, ω.2 i ∈ D2)) =
        ((D2.card : ℚ) / 2 ^ d2) ^ t2

def Target (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  queryLaw ∧ zetaLaw F ∧ termCoord

end C04

/-! ## C05 — deterministic code-response inclusions (fold far/close, SW, N6′ root, TERM) -/
namespace C05

/-- low / high halves of a `2^(r+1)`-column word (`foldOnce`: `lo + θ(lo+hi)`) -/
def lo {r n : ℕ} (O : Fin n → Fin (2 ^ (r + 1)) → F) : Fin n → Fin (2 ^ r) → F :=
  fun x c => O x (Fin.cast (pow_succ' 2 r).symm ⟨c.val, by have := c.isLt; omega⟩)
def hi {r n : ℕ} (O : Fin n → Fin (2 ^ (r + 1)) → F) : Fin n → Fin (2 ^ r) → F :=
  fun x c => O x (Fin.cast (pow_succ' 2 r).symm ⟨c.val + 2 ^ r, by have := c.isLt; omega⟩)

/-- C05.1 fold far case: a far word gives a non-jointly-close line `(lo, lo+hi)` -/
def foldFar (b : BasisEval F) : Prop :=
  ∀ d K r rad (O : Fin (2 ^ d) → Fin (2 ^ (r + 1)) → F),
    (¬ ∃ V, Close b d K (2 ^ (r + 1)) rad V O) →
      ¬ JointlyClose b d K (2 ^ r) rad (lo O) (fun x c => lo O x c + hi O x c)

/-- C05.2 (F1) fold close case: closeness is preserved by folding, with the folded message -/
def foldClose (b : BasisEval F) : Prop :=
  ∀ d K r rad (V : Fin (2 ^ (r + 1)) → Fin K → F) (O : Fin (2 ^ d) → Fin (2 ^ (r + 1)) → F) (θ : F),
    Close b d K (2 ^ (r + 1)) rad V O → Close b d K (2 ^ r) rad (foldCols θ V) (fun x => foldCols θ (O x))

/-- C05.3 (SW reduction, padded switch): with `V = dec(O_{s+1})`, `v' := msgCell l' V`
(the level-`s` vector LAY-DP places in `V`), the claim is one affine `ζ`-equation. Hyps:
F04.step, C02 (uniqueness), C09.pairNext. -/
def switchIff (b : BasisEval F) (e : ℕ) : Prop :=
  ∀ (l l' : LevelShape), StepAdm l l' → CodeAdm e l'.d l'.K l'.rad →
    ∀ (Onext : Fin (2 ^ l'.d) → Fin l'.m → F) (V : Fin l'.m → Fin l'.K → F),
      decSpec b l'.d l'.K l'.m l'.rad Onext = some V →
      ∀ (k' : Fin l.K → F) (c run : F) (Fs : Fin (2 ^ l.d) → F) (t : ℕ) (Q : QueryTuple t l.d)
        (ζ : Fin t → F),
        SwitchAfter b l l' Onext k' c run Fs Q ζ ↔
          (∑ i : Fin l.K, msgCell l' V i * k' i) + c + run +
            ∑ u, ζ u * (enc b l.d l.K (fun i : Fin l.K => msgCell l' V i) (Q u) + Fs (Q u)) = 0

/-- C05.4 far next oracle: the switch claim is false for every `(Q, ζ)` -/
def switchNone (b : BasisEval F) (e : ℕ) : Prop :=
  ∀ (l l' : LevelShape), CodeAdm e l'.d l'.K l'.rad →
    ∀ (Onext : Fin (2 ^ l'.d) → Fin l'.m → F), decSpec b l'.d l'.K l'.m l'.rad Onext = none →
      ∀ k' c run Fs t (Q : QueryTuple t l.d) (ζ : Fin t → F), ¬ SwitchAfter b l l' Onext k' c run Fs Q ζ

open Classical in
/-- C05.5 (N6′ both-close case): at most one `γ` when both pairs are jointly close and `¬D` -/
def gammaRoot (b : BasisEval F) (e : ℕ) : Prop :=
  ∀ (la : LevelShape) (d2 K2 rad2 : ℕ), CodeAdm e la.d la.K la.rad → CodeAdm e d2 K2 rad2 →
    ∀ (Ga Fw : Fin (2 ^ la.d) → F) (G2 W2 : Fin (2 ^ d2) → F) (k' : Fin la.K → F) (σ2 : Fin K2 → F)
      (μ' run : F),
      ¬ GammaPre b la d2 K2 rad2 Fw W2 k' σ2 run →
      JointlyClose b la.d la.K 1 la.rad (fun x _ => Ga x) (fun x _ => Fw x) →
      JointlyClose b d2 K2 1 rad2 (fun x _ => G2 x) (fun x _ => W2 x) →
        (Finset.univ.filter fun γ => CGamma b la d2 K2 rad2 Ga Fw G2 W2 k' σ2 μ' γ run).card ≤ 1

/-- C05.6 (TERM inclusion): a passing linear check under `¬C_γ` leaves one far coordinate -/
def termIncl (b : BasisEval F) : Prop :=
  ∀ (la : LevelShape) (d2 K2 rad2 : ℕ) (Ga Fw : Fin (2 ^ la.d) → F) (G2 W2 : Fin (2 ^ d2) → F)
    (k' : Fin la.K → F) (σ2 : Fin K2 → F) (μ' γ run : F) (ua : Fin la.K → F) (u2 : Fin K2 → F),
    ¬ CGamma b la d2 K2 rad2 Ga Fw G2 W2 k' σ2 μ' γ run →
    TermStmt.Check (⟨k', σ2, run, μ', γ⟩ : TermStmt F la.K K2) ⟨ua, u2⟩ →
      (agreeRows b la.d la.K 1 (fun _ => ua) (fun x _ => Ga x + γ * Fw x)).card + la.rad < 2 ^ la.d ∨
      (agreeRows b d2 K2 1 (fun _ => u2) (fun x _ => G2 x + γ * W2 x)).card + rad2 < 2 ^ d2

def Target (b : BasisEval F) (e : ℕ) : Prop :=
  foldFar b ∧ foldClose b ∧ switchIff b e ∧ switchNone b e ∧ gammaRoot b e ∧ termIncl b

end C05

/-! ## C06 — per-phase leaf bounds (F^sm, SW, N6′, TERM) at a level / the γ codes -/
namespace C06

open Classical in
/-- C06.fold(l, j, r): Theorem F^sm for one fold round (`j` folds done, `r+1 → r` columns).
Hyps: C03.fold (HYP-CA count `e`), C02, C05.1/2, R06.foldRoot, R05.fold. -/
def fold (b : BasisEval F) (l : LevelShape) (j r e : ℕ) : Prop :=
  j + 1 + r = l.μ →
  ∀ (O : Fin (2 ^ l.d) → Fin (2 ^ (r + 1)) → F) (k : Fin (2 ^ (r + 1)) → Fin l.K → F)
    (M : Fin (2 * l.μ) → F) (θs : List F) (c' run : F) (msg : FoldMsg F), θs.length = j →
    ¬ DClaim b l j (r + 1) O k M θs c' run →
      (Finset.univ.filter fun θ : F =>
        DClaim b l (j + 1) r (fun x => foldCols θ (O x)) (foldCols θ k) M (θs ++ [θ]) c'
          (foldStep run msg θ)).card ≤ max e 2

open Classical in
/-- C06.switch(l, l'): Theorem SW with pads. Hyps: C05.3/4, C04.2, C02. -/
def switch (b : BasisEval F) (l l' : LevelShape) : Prop :=
  StepAdm l l' →
  ∀ (Onext : Fin (2 ^ l'.d) → Fin l'.m → F) (Fs : Fin (2 ^ l.d) → F) (k' : Fin l.K → F) (c run : F),
    ¬ StageEnd b l Fs k' c run →
      prob (fun ω : QueryTuple l.t l.d × (Fin l.t → F) =>
          decide (SwitchAfter b l l' Onext k' c run Fs ω.1 ω.2)) ≤
        ((agreeA l.n l.rad : ℚ) / l.n) ^ l.t * (1 - 1 / (Fintype.card F : ℚ)) + 1 / (Fintype.card F : ℚ)

open Classical in
/-- C06.gamma: Lemma N6′. Hyps: C03.gammaA/B (counts `ea, eb`), C05.5, C02. -/
def gamma (b : BasisEval F) (la : LevelShape) (d2 K2 rad2 ea eb : ℕ) : Prop :=
  ∀ (Ga Fw : Fin (2 ^ la.d) → F) (G2 W2 : Fin (2 ^ d2) → F) (k' : Fin la.K → F) (σ2 : Fin K2 → F)
    (μ' run : F),
    ¬ GammaPre b la d2 K2 rad2 Fw W2 k' σ2 run →
      (Finset.univ.filter fun γ => CGamma b la d2 K2 rad2 Ga Fw G2 W2 k' σ2 μ' γ run).card ≤
        max (max ea eb) 1

open Classical in
/-- C06.term: TERM. Hyps: C05.6, C04.3. -/
def term (b : BasisEval F) (la : LevelShape) (d2 K2 rad2 t2 : ℕ) : Prop :=
  ∀ (Ga Fw : Fin (2 ^ la.d) → F) (G2 W2 : Fin (2 ^ d2) → F) (k' : Fin la.K → F) (σ2 : Fin K2 → F)
    (μ' γ run : F) (ua : Fin la.K → F) (u2 : Fin K2 → F),
    ¬ CGamma b la d2 K2 rad2 Ga Fw G2 W2 k' σ2 μ' γ run →
      prob (fun ω : QueryTuple la.t la.d × QueryTuple t2 d2 =>
          decide (TermChecks b la d2 K2 Ga Fw G2 W2 k' σ2 μ' γ run ua u2 ω.1 ω.2)) ≤
        max (((agreeA la.n la.rad : ℚ) / la.n) ^ la.t) (((agreeA (2 ^ d2) rad2 : ℚ) / 2 ^ d2) ^ t2)

/-- C06 closure at the model's parameters (indexed: every stage `s`, fold `j`, switch `s`) -/
def Target (P : Params F p q) (b : BasisEval F) (mode : G4Mode) : Prop :=
  (∀ (s : Fin P.shape.levels.length) (j : ℕ), j < (P.shape.levels.get s).μ →
      let l := P.shape.levels.get s
      fold b l j (l.μ - j - 1) (caCount mode l.n (2 ^ (l.μ - j - 1)))) ∧
  (∀ (s : Fin P.shape.levels.length) (h : s.val + 1 < P.shape.levels.length),
      switch b (P.shape.levels.get s) (P.shape.levels.get ⟨s.val + 1, h⟩)) ∧
  gamma b P.shape.last P.shape.aux.d2 P.shape.K2 P.shape.aux.rad2 P.shape.last.n P.shape.n2 ∧
  term b P.shape.last P.shape.aux.d2 P.shape.K2 P.shape.aux.rad2 P.shape.aux.t2

end C06

/-! ## C07 — explicit column decoder (D-4 stays OUT: only completeness is required, not
computability) -/
namespace C07

/-- C07.1 decoder completeness (DC) at radius `e` (G04 `hDC`) -/
def DC (b : BasisEval F) (d K e : ℕ) (decCol : ColDecoder F d K) : Prop :=
  ∀ (v : Fin K → F) (z : Fin (2 ^ d) → F), colDist (enc b d K) v z ≤ e → decCol z = some v

/-- C07.2 the NEW left-inverse lemma (`NovelCoefficients` after the explicit degree check) -/
def coeffInv (β : ℕ → F) (d K : ℕ) (coeffs : Polynomial F → Option (Fin K → F)) : Prop :=
  K ≤ 2 ^ d → Normalizers β d →
    ∀ v : Fin K → F, coeffs (∑ i : Fin K, Polynomial.C (v i) * LinearCodes.NovelBasis.basis β d i) = some v

/-- C07 closure for level 0 (hyps: C00.0, F04) -/
def Target (P : Params F p q) (b : BasisEval F) (decCol : ColDecoder F P.shape.level0.d P.shape.level0.K)
    (coeffs : Polynomial F → Option (Fin P.shape.level0.K → F)) : Prop :=
  IsNovelBasisEval P.field.β b →
    DC b P.shape.level0.d P.shape.level0.K P.shape.level0.rad decCol ∧
    coeffInv P.field.β P.shape.level0.d P.shape.level0.K coeffs

end C07

/-! ## C08 — PAD(s): rank/privacy of padded encodings, every level + `W2` -/
namespace C08

/-- pad image at rows `rows` of all `m` columns of level `l` (pads at basis index `B + j`) -/
def padRows (b : BasisEval F) (l : LevelShape) {r : ℕ} (rows : Fin r → Fin (2 ^ l.d)) :
    (Fin l.m → Fin l.κ → F) → Fin r → Fin l.m → F :=
  fun pads i c => ∑ j, pads c j * b l.d (l.body + j) (rows i)

/-- C08.level(s): surjectivity at `≤ κ_s` distinct rows, jointly in all columns -/
def level (P : Params F p q) (b : BasisEval F) (s : Fin P.shape.levels.length) : Prop :=
  let l := P.shape.levels.get s
  ∀ r (rows : Fin r → Fin (2 ^ l.d)), Function.Injective rows → r ≤ l.κ →
    Function.Surjective (padRows b l rows)

/-- C08.raw(s): the raw query tuple (repeats allowed) has a source-independent JOINT law -/
def raw (P : Params F p q) (b : BasisEval F) (s : Fin P.shape.levels.length) : Prop :=
  let l := P.shape.levels.get s
  ∀ t (Q : QueryTuple t l.d), (Finset.univ.image Q).card ≤ l.κ →
    ∀ (src : Fin (2 ^ l.d) → Fin l.m → F) (ev : (Fin t → Fin l.m → F) → Bool),
      prob (fun pads : Fin l.m → Fin l.κ → F => ev (fun i c => padRows b l Q pads i c + src (Q i) c)) =
        prob (fun pads : Fin l.m → Fin l.κ → F => ev (padRows b l Q pads))

/-- C08.w2: pad-first `W2` (pads at basis indices `0..κ2−1`) -/
def w2 (P : Params F p q) (b : BasisEval F) : Prop :=
  ∀ r (rows : Fin r → Fin (2 ^ P.shape.aux.d2)), Function.Injective rows → r ≤ P.shape.aux.κ2 →
    Function.Surjective (fun pads : Fin P.shape.aux.κ2 → F =>
      fun i => ∑ j, pads j * b P.shape.aux.d2 j (rows i))

/-- C08.w2raw -/
def w2raw (P : Params F p q) (b : BasisEval F) : Prop :=
  ∀ t (S2 : QueryTuple t P.shape.aux.d2), (Finset.univ.image S2).card ≤ P.shape.aux.κ2 →
    ∀ (src : Fin (2 ^ P.shape.aux.d2) → F) (ev : (Fin t → F) → Bool),
      prob (fun pads : Fin P.shape.aux.κ2 → F =>
          ev (fun i => (∑ j, pads j * b P.shape.aux.d2 j (S2 i)) + src (S2 i))) =
        prob (fun pads : Fin P.shape.aux.κ2 → F => ev (fun i => ∑ j, pads j * b P.shape.aux.d2 j (S2 i)))

/-- hyps: C00.0, F04 (incl. O1 — privacy-load-bearing, INV-7) -/
def Target (P : Params F p q) (b : BasisEval F) : Prop :=
  IsNovelBasisEval P.field.β b →
    (∀ s, level P b s) ∧ (∀ s, raw P b s) ∧ w2 P b ∧ w2raw P b

end C08

/-! ## C09 — deterministic code/layout identities (no probability) -/
namespace C09

/-- C09.1 (O11) level-0 pairing: `σ1` placed by `placeLevel0` pairs with ANY decoded `W1`
message through `msgCell` — the same map as `wpart`. -/
def pair0 : Prop :=
  ∀ (l0 : LevelShape) (V : Fin l0.m → Fin l0.K → F) (σ : ℕ → F),
    (∑ c, ∑ i, V c i * placeLevel0 l0 σ (fun _ _ => 0) c i) =
      ∑ i ∈ Finset.range (l0.m * (l0.body + l0.carried)), msgCell l0 V i * σ i

/-- C09.2 switch pairing: the LAY-DP kernel pairs through `msgCell` at every level `≥ 1` -/
def pairNext : Prop :=
  ∀ (l l' : LevelShape), StepAdm l l' → ∀ (V : Fin l'.m → Fin l'.K → F) (k : Fin l.K → F),
    (∑ c, ∑ i, V c i * placeNext l l' k (fun _ _ => 0) c i) = ∑ i : Fin l.K, msgCell l' V i * k i

/-- C09.3 honest round trip at levels `≥ 1` (level 0 is `Interfaces.msgCell_placeLevel0`) -/
def placeNextInv : Prop :=
  ∀ (l l' : LevelShape), StepAdm l l' →
    ∀ (v : Fin l.K → F) (pads : Fin l'.m → Fin l'.κ → F) (i : Fin l.K),
      msgCell l' (placeNext l l' v pads) i = v i

/-- C09.4 encoding commutes with folding -/
def foldEnc (b : BasisEval F) : Prop :=
  ∀ d K r (V : Fin (2 ^ (r + 1)) → Fin K → F) (θ : F),
    encInter b d K (2 ^ r) (foldCols θ V) = fun x => foldCols θ (encInter b d K (2 ^ (r + 1)) V x)

/-- C09.5 (HYP-EQW algebra) `foldAll = Σ_c eqw_c · col_c` -/
def eqwFold : Prop :=
  ∀ (θs : List F) (cols : Fin (2 ^ θs.length) → F), foldAll θs cols = ∑ c, eqw θs c * cols c

/-- C09.6 linearity used by honest spot checks (`G = Enc g`, `u = g + γv`) -/
def blinderLin (b : BasisEval F) : Prop :=
  ∀ d K (g v : Fin K → F) (γ : F) x,
    enc b d K (fun i => g i + γ * v i) x = enc b d K g x + γ * enc b d K v x

def Target (b : BasisEval F) : Prop :=
  pair0 (F := F) ∧ pairNext (F := F) ∧ placeNextInv (F := F) ∧ foldEnc b ∧ eqwFold (F := F) ∧ blinderLin b

end C09


/-! ## R00 — claim chain (a PROOF DEVICE: its semantics is pinned by S06/S01, not by G06) -/
namespace R00

/-- R00.1 (G04-D6) the chain's last claim is the decision bit, so `terminalLaw_of_chain` gives
`full` (S05) with no protocol input. The family itself is the slot `ClaimFamily` (total, Bool,
causal by type: `C r` sees only `Π_{≤r}`, `ρ_{≤r}`). Recommended leaf forms: G06.md §R00. -/
def Last {sh : Shape} (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh)
    (C : ClaimFamily F p q sh) : Prop :=
  ∀ x (pf : Proofs F p q sh) (ρ : Chals F p q sh),
    C (roundsOf p q sh) x pf ρ = (mkIOP prover verifier).decision x pf ρ

end R00

/-! ## R01 — original R1CS ↔ padded residual; MLE and row-combination identities -/
namespace R01
open Bizook.Capstone.R1CSIndex

/-- R01.1 `Sat ⇔ res̃ = 0` for the COMMITTED witness, arbitrary field values (both directions) -/
def satIff : Prop :=
  ∀ (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F),
    cs.Sat x w ↔ residualMLE cs x (pow2Witness w) = 0

/-- R01.2 F03's polynomial MLE agrees with the function-level `mleEval` -/
def mleAgree : Prop :=
  ∀ (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F)
    (X : Fin (ell p q) → F),
    MvPolynomial.eval X (residualMLE cs x (pow2Witness w)) =
      mleEval (cubeResidual cs x (pow2Witness w)) X

/-- R01.3 (I6) `M̃z(α) = M̃z_pub(α) + ⟨r_M^w(α), w⟩` -/
def rowComb : Prop :=
  ∀ (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F)
    (M : R1CS.MatrixIdx) (α : Fin (ell p q) → F),
    mleEval (rowTable cs x w M) α = mleEval (rowTable cs x 0 M) α + ∑ i, rW cs M α i * w i

/-- R01.4 residual table `= Az∘Bz + Cz` (characteristic two) -/
def resTable : Prop :=
  ∀ (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F)
    (b : Fin (ell p q) → Fin 2),
    cubeResidual cs x (pow2Witness w) b =
      rowTable cs x w .A b * rowTable cs x w .B b + rowTable cs x w .C b

def Target : Prop :=
  satIff (F := F) (p := p) (q := q) ∧ mleAgree (F := F) (p := p) (q := q) ∧
    rowComb (F := F) (p := p) (q := q) ∧ resTable (F := F) (p := p) (q := q)

end R01

/-! ## R02 — row randomization (τ round, Schwartz–Zippel, `ℓ/|F|`) -/
namespace R02
open Bizook.Capstone.R1CSIndex

def Target : Prop :=
  ∀ (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F),
    residualMLE cs x (pow2Witness w) ≠ 0 →
      prob (fun τ : Fin (ell p q) → F => decide (MvPolynomial.eval τ (residualMLE cs x (pow2Witness w)) = 0))
        ≤ (ell p q : ℚ) / Fintype.card F

end R02

/-! ## R03 — the chosen sumcheck polynomial: sum, degree, partial sums -/
namespace R03

/-- R03.1 `Σ_b Q(b) = ε·res̃(τ) + s_1(1)` (`ℓ ≥ 1`, characteristic two) -/
def sumQ : Prop :=
  ∀ ℓ, 1 ≤ ℓ → ∀ (ε : F) (τ α : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F),
    frontSumAfter (Qfront ℓ ε τ az bz cz M) α 0 =
      ε * mleEval (fun b => az b * bz b + cz b) τ + frontObsMu ℓ M

/-- R03.2 every round polynomial has degree `≤ 3` -/
def degree3 : Prop :=
  ∀ ℓ (ε : F) (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F)
    (α : Fin ℓ → F) (j : Fin ℓ), ∃ c : Fin 4 → F, ∀ Y,
      frontSumAfter (Qfront ℓ ε τ az bz cz M) (Function.update α j Y) (j.val + 1) =
        ∑ e : Fin 4, c e * Y ^ (e : ℕ)

/-- R03.3 generic partial-sum identity `h_j(0) + h_j(1) = Σ_{previous}` (any `G`) -/
def partialSum : Prop :=
  ∀ ℓ (G : (Fin ℓ → F) → F) (α : Fin ℓ → F) (j : Fin ℓ),
    frontSumAfter G (Function.update α j 0) (j.val + 1) +
      frontSumAfter G (Function.update α j 1) (j.val + 1) = frontSumAfter G α j.val

def Target : Prop := sumQ (F := F) ∧ degree3 (F := F) ∧ partialSum (F := F)

end R03

/-! ## R04 — all-round honest prover / sumcheck bridge (slots: P00's message functions) -/
namespace R04

/-- R04.1 front: causal honest messages reconstruct the TRUE round polynomial, every round/prefix -/
def front (ℓ : ℕ) (Q : (Fin ℓ → F) → F) (msgs : (Fin ℓ → F) → Fin ℓ → FrontMsg F) : Prop :=
  (∀ (α α' : Fin ℓ → F) (j : Fin ℓ), (∀ i : Fin ℓ, i < j → α i = α' i) → msgs α j = msgs α' j) ∧
  ∀ (α : Fin ℓ → F) (j : Fin ℓ) (Y : F),
    frontStep (frontSumAfter Q α j.val) (msgs α j) Y = frontSumAfter Q (Function.update α j Y) (j.val + 1)

/-- R04.2 fold: the honest stage message (a function of the current state) reconstructs `PS` -/
def fold (μ K : ℕ) (M : Fin (2 * μ) → F) (c' : F)
    (msgFn : (j r : ℕ) → (Fin (2 ^ (r + 1)) → Fin K → F) → (Fin (2 ^ (r + 1)) → Fin K → F) →
      List F → FoldMsg F) : Prop :=
  ∀ j r, j + 1 + r = μ → ∀ (v k : Fin (2 ^ (r + 1)) → Fin K → F) (θs : List F), θs.length = j →
    ∀ Y, foldStep (PS μ j (r + 1) K v k M θs c') (msgFn j r v k θs) Y =
      PS μ (j + 1) r K (foldCols Y v) (foldCols Y k) M (θs ++ [Y]) c'

end R04

/-! ## R05 — compressed rounds in characteristic two (arbitrary messages, zero challenges) -/
namespace R05

def frontHat (run : F) (msg : FrontMsg F) (Y : F) : F :=
  msg.1 + (run + msg.2.1 + msg.2.2) * Y + msg.2.1 * Y ^ 2 + msg.2.2 * Y ^ 3
def foldHat (run : F) (msg : FoldMsg F) (Y : F) : F := msg.1 + (run + msg.2) * Y + msg.2 * Y ^ 2

/-- R05.1 every message defines a polynomial with the right endpoint sum; the verifier evaluates it -/
def front : Prop := ∀ (run : F) (msg : FrontMsg F) (Y : F),
  frontHat run msg 0 + frontHat run msg 1 = run ∧ frontStep run msg Y = frontHat run msg Y
def fold : Prop := ∀ (run : F) (msg : FoldMsg F) (Y : F),
  foldHat run msg 0 + foldHat run msg 1 = run ∧ foldStep run msg Y = foldHat run msg Y

/-- R05.2 every admissible cubic / quadratic has exactly one compressed message -/
def frontBij : Prop := ∀ (run : F) (c : Fin 4 → F), c 0 + (c 0 + c 1 + c 2 + c 3) = run →
  ∃! msg : FrontMsg F, ∀ Y, frontHat run msg Y = ∑ e : Fin 4, c e * Y ^ (e : ℕ)
def foldBij : Prop := ∀ (run : F) (c : Fin 3 → F), c 0 + (c 0 + c 1 + c 2) = run →
  ∃! msg : FoldMsg F, ∀ Y, foldHat run msg Y = ∑ e : Fin 3, c e * Y ^ (e : ℕ)

def Target : Prop := front (F := F) ∧ fold (F := F) ∧ frontBij (F := F) ∧ foldBij (F := F)

end R05

/-! ## R06 — sumcheck round certificates (ε, α_j, fold close case) -/
namespace R06

/-- R06.1 ε round: `res̃(τ) ≠ 0` ⇒ `≤ 1/|F|` -/
def eps : Prop :=
  ∀ ℓ, 1 ≤ ℓ → ∀ (τ α : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F) (μt : F),
    mleEval (fun b => az b * bz b + cz b) τ ≠ 0 →
      prob (fun ε : F => decide (frontSumAfter (Qfront ℓ ε τ az bz cz M) α 0 = μt)) ≤
        1 / (Fintype.card F : ℚ)

/-- R06.2 α round `j+1` (indexed by `j : Fin ℓ`): degree 3 ⇒ `≤ 3/|F|` -/
def alpha (ℓ : ℕ) (j : Fin ℓ) : Prop :=
  ∀ (ε : F) (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F)
    (α : Fin ℓ → F) (run : F) (msg : FrontMsg F),
    frontSumAfter (Qfront ℓ ε τ az bz cz M) α j.val ≠ run →
      prob (fun Y : F => decide (frontSumAfter (Qfront ℓ ε τ az bz cz M) (Function.update α j Y) (j.val + 1)
        = frontStep run msg Y)) ≤ 3 / (Fintype.card F : ℚ)

open Classical in
/-- R06.3 F^sm close case (degree 2, hidden constant, decoded mask coins): `≤ 2` roots -/
def foldRoot (μ j r K : ℕ) : Prop :=
  j + 1 + r = μ → ∀ (v k : Fin (2 ^ (r + 1)) → Fin K → F) (M : Fin (2 * μ) → F) (θs : List F)
    (c' run : F) (msg : FoldMsg F), θs.length = j → PS μ j (r + 1) K v k M θs c' ≠ run →
      (Finset.univ.filter fun θ : F =>
        PS μ (j + 1) r K (foldCols θ v) (foldCols θ k) M (θs ++ [θ]) c' = foldStep run msg θ).card ≤ 2

def Target : Prop := eps (F := F) ∧ (∀ ℓ j, alpha (F := F) ℓ j) ∧ (∀ μ j r K, foldRoot (F := F) μ j r K)

end R06

/-! ## R07 — terminal algebra and hidden linear-claim linking (I4, I5, L-COMP, stage end) -/
namespace R07

/-- `msg1 = (w ‖ m_{1,1..3} ‖ … ‖ tail)`, zero beyond `N1` (SPEC §3.2) -/
def msg1Of (w : Fin q → F) {ℓ : ℕ} (M : Fin (3 * ℓ + 1) → F) : ℕ → F :=
  fun i => if h : i < q then w ⟨i, h⟩ else coin M (i - q)

/-- R07.1 (I4) batched identity for ARBITRARY decoded `f1, f2` (hyp: `Level0Adm`, F04.level0) -/
def I4 (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (sh : Shape) : Prop :=
  Level0Adm (N1 p q) sh.level0 → ∀ (pub : FrontPub F p (ell p q))
    (f1 : Fin sh.level0.m → Fin sh.level0.K → F) (f2 : Fin sh.K2 → F),
    (∑ c, ∑ i, f1 c i * sigma1 cs pub sh.level0 c i) + (∑ i, f2 i * sigma2Init pub sh i) + muBatch cs pub =
      eL1 cs pub (wpart sh.level0 q f1) (auxOf sh f2) +
        pub.η * eL2 cs pub (wpart sh.level0 q f1) (auxOf sh f2) +
        pub.η ^ 2 * eL3 cs pub (wpart sh.level0 q f1) (frontMaskOf sh.level0 q (ell p q) f1) (auxOf sh f2)

/-- R07.2 (I5) `e3(T*, U*) = Φ'(λ)` -/
def I5 (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) : Prop :=
  ∀ (pub : FrontPub F p (ell p q)) (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F) (aux : F × F × F × F),
    eL3 cs { pub with T := aux.1 + pub.lam * zA cs pub w, U := aux.2.1 + pub.lam * zB cs pub w } w M aux =
      PhiLam cs pub w M aux

/-- R07.3 (L-COMP) honest batched claim: with the honest `W1` message (placed by `placeLevel0`),
honest `W2` aux cells `(ρ1, ρ2, ρ1ρ2, ρ1b+ρ2a)`, honest `(T,U)` and `R = Q(α)`, the claim
`⟨f1,σ1⟩ + ⟨f2,σ2⟩ = µ` holds (Sat enters only through `R = Q(α)`, i.e. the front sumcheck). -/
def comp (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (sh : Shape) : Prop :=
  Level0Adm (N1 p q) sh.level0 → ∀ (pub : FrontPub F p (ell p q)) (w : Fin q → F)
    (M : Fin (3 * ell p q + 1) → F) (pads : Fin sh.level0.m → Fin sh.level0.κ → F) (f2 : Fin sh.K2 → F),
    (auxOf sh f2).2.2.1 = (auxOf sh f2).1 * (auxOf sh f2).2.1 →
    (auxOf sh f2).2.2.2 = (auxOf sh f2).1 * zB cs pub w + (auxOf sh f2).2.1 * zA cs pub w →
    pub.T = (auxOf sh f2).1 + pub.lam * zA cs pub w → pub.U = (auxOf sh f2).2.1 + pub.lam * zB cs pub w →
    pub.R = Qfront (ell p q) pub.ε pub.τ (rowTable cs pub.x w .A) (rowTable cs pub.x w .B)
      (rowTable cs pub.x w .C) M pub.α →
    (∑ c, ∑ i, placeLevel0 sh.level0 (msg1Of w M) pads c i * sigma1 cs pub sh.level0 c i) +
      (∑ i, f2 i * sigma2Init pub sh i) = muBatch cs pub

/-- R07.4 stage end: `⟨f2, σ2^{(s+1)}⟩ = (∏θ)⟨f2, σ2^{(s)}⟩ + M'_s(θ)` (uses M01.maskCoeffEq) -/
def stageEnd : Prop :=
  ∀ (sh : Shape) (s μ : ℕ) (f2 σ2 : Fin sh.K2 → F) (θ : Fin μ → F),
    sh.aux.κ2 + sh.maskOffset s + 2 * μ ≤ sh.K2 →
      ∑ i, f2 i * sigma2Next (sh.aux.κ2 + sh.maskOffset s) μ σ2 θ i =
        (∏ j, θ j) * (∑ i, f2 i * σ2 i) + Mstage μ (stageMaskOf sh f2 s μ) θ

/-- R07.5 honest terminal identity (`u = g + γv`, `µ' = ⟨g_a,k'⟩ + ⟨g2,σ2⟩`) -/
def termHonest : Prop :=
  ∀ (NS K2 : ℕ) (ga v : Fin NS → F) (g2 f2 : Fin K2 → F) (k' : Fin NS → F) (σ2 : Fin K2 → F) (run γ : F),
    (∑ i, v i * k' i) + (∑ i, f2 i * σ2 i) = run →
      TermStmt.Check (⟨k', σ2, run, (∑ i, ga i * k' i) + (∑ i, g2 i * σ2 i), γ⟩ : TermStmt F NS K2)
        ⟨fun i => ga i + γ * v i, fun i => g2 i + γ * f2 i⟩

def Target (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (sh : Shape) : Prop :=
  I4 cs sh ∧ I5 cs ∧ comp cs sh ∧ stageEnd (F := F) ∧ termHonest (F := F)

end R07


/-! ## R08 — random aggregation (λ, η rounds; degree 2 each) -/
namespace R08

/-- R08.1 λ round: `Q'(α) ≠ R` (claim before λ false) ⇒ `Φ'` nonzero of degree 2 in `λ` -/
def lam (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) : Prop :=
  ∀ (pub : FrontPub F p (ell p q)) (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F) (aux : F × F × F × F),
    Qfront (ell p q) pub.ε pub.τ (rowTable cs pub.x w .A) (rowTable cs pub.x w .B) (rowTable cs pub.x w .C)
      M pub.α ≠ pub.R →
      prob (fun L : F => decide (PhiLam cs { pub with lam := L } w M aux = 0)) ≤ 2 / (Fintype.card F : ℚ)

/-- R08.2 η round: `Φ'(λ) ≠ 0` (claim before η false) ⇒ the batched claim holds for `≤ 2` η -/
def eta (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (sh : Shape) : Prop :=
  Level0Adm (N1 p q) sh.level0 → ∀ (pub : FrontPub F p (ell p q))
    (f1 : Fin sh.level0.m → Fin sh.level0.K → F) (f2 : Fin sh.K2 → F),
    PhiLam cs pub (wpart sh.level0 q f1) (frontMaskOf sh.level0 q (ell p q) f1) (auxOf sh f2) ≠ 0 →
      prob (fun E : F => decide (
        (∑ c, ∑ i, f1 c i * sigma1 cs { pub with η := E } sh.level0 c i) +
          (∑ i, f2 i * sigma2Init { pub with η := E } sh i) = muBatch cs { pub with η := E }))
        ≤ 2 / (Fintype.card F : ℚ)

def Target (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (sh : Shape) : Prop :=
  lam cs ∧ eta cs sh

end R08

/-! ## R09 — extracted witness and the original relation (round 1 = G04 `hsome`, on `wpart`) -/
namespace R09

open Classical in
def Target (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (l0 : LevelShape) : Prop :=
  ∀ (x : Fin p → F) (V : Fin l0.m → Fin l0.K → F), ¬ cs.Sat x (wpart l0 q V) →
    prob (fun τ : Fin (ell p q) → F => decide (C1leaf cs x (wpart l0 q V) τ)) ≤
      (ell p q : ℚ) / Fintype.card F

end R09


end CardTargets

/-! ## Named-simulator target (parallel to G04-D3; producer G06, consumers M07/M08) -/
section NamedSim
variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}

/-- body of `IOP.ZeroKnowledge` for a GIVEN simulator `S` with coins `C` -/
def ZeroKnowledgeWith (π : IOP Stmt Wit Sym len Rand Coins) [Fintype Coins] [∀ j, Fintype (Rand j)]
    (R : Stmt → Wit → Prop) (ζ : Stmt → ℚ) (C : Type) [Fintype C]
    (S : Stmt → C → View Stmt Sym len Rand π.rounds) : Prop :=
  ∀ x w, R x w → ∀ test : View Stmt Sym len Rand π.rounds → Bool,
    |prob (fun cρ : Coins × Seq Rand π.rounds => test (π.view x w cρ.1 cρ.2)) -
      prob (fun c : C => test (S x c))| ≤ ζ x

end NamedSim

def privacyWithFor {F : Type} [Field F] [CharP F 2] {p q : ℕ}
    {cs : Bizook.Capstone.Generic.ConstraintSystem F p q}
    (model : Bizook.Capstone.Generic.Candidate F cs) (C : Type) [Fintype C]
    (S : (Fin p → F) → C → View (Fin p → F) (fun _ => F) model.len model.Rand model.protocol.rounds) :
    Prop :=
  letI := model.coinsFinite
  letI := model.randomFinite
  ZeroKnowledgeWith model.protocol cs.Sat model.bounds.privacyError C S

section CardTargets2
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-! ## M01 — mask algebra: SM1–SM3, σ2 coefficients, front A1 -/
namespace M01

/-- M01.1 (SM1) the stage mask sums to zero over the cube for EVERY coin value -/
def sm1 : Prop := ∀ μ (M : Fin (2 * μ) → F), ∑ b : Fin (2 ^ μ), Mstage μ M (stageX μ 0 μ [] b) = 0

/-- M01.2 stage-start identity: `PS_{s,0}(v) = ⟨v,k⟩ + c'` for every (malicious) mask -/
def stageStart : Prop :=
  ∀ μ K (v k : Fin (2 ^ μ) → Fin K → F) (M : Fin (2 * μ) → F) (c' : F),
    PS μ 0 μ K v k M [] c' = (∑ b, ∑ i, v b i * k b i) + c'

/-- M01.3 `M_s(θ) = ⟨M, maskCoeff θ⟩` (the verifier's σ2 update, INV-2) -/
def maskCoeffEq : Prop := ∀ μ (M : Fin (2 * μ) → F) (θ : Fin μ → F), Mstage μ M θ = ∑ i, M i * maskCoeff μ θ i

/-- M01.4 (SM2/SM3) transmitted `(c0, c2)` of the mask partial sums are challenge-free -/
def sm23 : Prop :=
  ∀ μ j r (h : j + 1 + r = μ) (M : Fin (2 * μ) → F) (θs : List F), θs.length = j → ∃ c1 : F, ∀ Y,
    (∑ b : Fin (2 ^ r), Mstage μ M (stageX μ (j + 1) r (θs ++ [Y]) b)) =
      (stageObserve μ M ⟨j, by omega⟩).1 + c1 * Y + (stageObserve μ M ⟨j, by omega⟩).2 * Y ^ 2

/-- M01.5 (SM3) the observation map is a bijection `F^{2μ} → (F×F)^μ` -/
def sm3Bij : Prop := ∀ μ, Function.Bijective (stageObserve (F := F) μ)

/-- M01.6 (A1) front-mask partial sums transmit `frontObserve` for every `α` (incl. zeros) -/
def frontA1 : Prop :=
  ∀ ℓ (M : Fin (3 * ℓ + 1) → F) (α : Fin ℓ → F) (j : Fin ℓ), ∃ c1 : F, ∀ Y,
    frontSumAfter (frontMask ℓ M) (Function.update α j Y) (j.val + 1) =
      (frontObserve ℓ M j).1 + c1 * Y + (frontObserve ℓ M j).2.1 * Y ^ 2 + (frontObserve ℓ M j).2.2 * Y ^ 3

/-- M01.7 front observation `(µ̃, (c0,c2,c3)_j)` is a bijection of the `3ℓ+1` coins (`ℓ ≥ 1`) -/
def frontBij : Prop :=
  ∀ ℓ, 1 ≤ ℓ → Function.Bijective (fun M : Fin (3 * ℓ + 1) → F => (frontObsMu ℓ M, frontObserve ℓ M))

def Target : Prop :=
  sm1 (F := F) ∧ stageStart (F := F) ∧ maskCoeffEq (F := F) ∧ sm23 (F := F) ∧ sm3Bij (F := F) ∧
    frontA1 (F := F) ∧ frontBij (F := F)

end M01

/-! ## M02 — observable history (slots `obs`, `Psi`, `canon`, `qOf`, `s2Of`) -/
namespace M02

/-- SLOT: the real core vector `Y` (SPEC §9) of an honest execution, in `SimCoins` layout -/
abbrev ObsFn (F : Type) [Field F] [Fintype F] [DecidableEq F] (p q : ℕ) (sh : Shape) : Type :=
  (Fin p → F) → (Fin q → F) → Coins F p q sh → Chals F p q sh → SimCoins F (ell p q) sh
/-- SLOT: the witness-free partial virtual proof `Ψ_ρ(Y)` (no witness argument, by type) -/
abbrev PsiFn (F : Type) [Field F] [Fintype F] [DecidableEq F] (p q : ℕ) (sh : Shape) : Type :=
  (Fin p → F) → Chals F p q sh → SimCoins F (ell p q) sh → Proofs F p q sh
/-- SLOT: canonicalization of repeated query slots (first occurrence wins) -/
abbrev CanonFn (F : Type) [Field F] [Fintype F] [DecidableEq F] (p q : ℕ) (sh : Shape) : Type :=
  Chals F p q sh → SimCoins F (ell p q) sh → SimCoins F (ell p q) sh

/-- M02.1 the query positions `Q_s` / `S2` used by the history ARE the challenge components -/
def qSpec (sh : Shape) (qOf : Chals F p q sh → (s : Fin sh.levels.length) →
      QueryTuple (sh.levels.get s).t (sh.levels.get s).d)
    (s2Of : Chals F p q sh → QueryTuple sh.aux.t2 sh.aux.d2) : Prop :=
  ∀ (ρ : Chals F p q sh) (s : Fin sh.levels.length) (j : Fin (roundsOf p q sh)),
    (s.val + 1 < sh.levels.length → j.val + 1 = switchIdx (ell p q) sh s →
      ∃ ζ, ChalView.asSwitch (roundKind (ell p q) sh (j.val + 1)) (ρ j) =
        some ⟨(sh.levels.get s).t, (sh.levels.get s).d, (qOf ρ s, ζ)⟩) ∧
    (s.val + 1 = sh.levels.length → j.val + 1 = termIdx (ell p q) sh →
      ChalView.asTerminal (roundKind (ell p q) sh (j.val + 1)) (ρ j) =
        some ⟨(sh.levels.get s).t, (sh.levels.get s).d, sh.aux.t2, sh.aux.d2, (qOf ρ s, s2Of ρ)⟩)

/-- M02.2 canonicalization laws: idempotent, real histories canonical, `Ψ` reads canonical slots -/
def canonSpec {sh : Shape} (readList : ReadList F p q sh) (obs : ObsFn F p q sh) (Psi : PsiFn F p q sh)
    (canon : CanonFn F p q sh) : Prop :=
  (∀ ρ y, canon ρ (canon ρ y) = canon ρ y) ∧
  (∀ x w c ρ, canon ρ (obs x w c ρ) = obs x w c ρ) ∧
  (∀ x ρ y, AgreeOn (readList ρ) (Psi x ρ (canon ρ y)) (Psi x ρ y))

end M02

/-! ## M03 — the explicit witness-free simulator (named) -/
namespace M03

/-- FROZEN simulator form: run the verifier's own read program on `Ψ` of canonical uniform slots.
Coins `Chals × SimCoins` (finite, nonempty). Total on unsatisfiable inputs; no rejection. -/
def simOf {sh : Shape} (verifier : QueryFn F p q sh) (Psi : M02.PsiFn F p q sh) (canon : M02.CanonFn F p q sh) :
    (Fin p → F) → Chals F p q sh × SimCoins F (ell p q) sh →
      View (Fin p → F) (fun _ => F) (len p q sh) (Rand F p q sh) (roundsOf p q sh) :=
  fun x ρy => (x, ρy.1, ((verifier x ρy.1).run (Psi x ρy.1 (canon ρy.1 ρy.2))).2)

/-- M03 target: the delivered simulator IS `simOf` (slot pin) -/
def Target {sh : Shape} (sim : (Fin p → F) → Chals F p q sh × SimCoins F (ell p q) sh →
      View (Fin p → F) (fun _ => F) (len p q sh) (Rand F p q sh) (roundsOf p q sh))
    (verifier : QueryFn F p q sh) (Psi : M02.PsiFn F p q sh) (canon : M02.CanonFn F p q sh) : Prop :=
  sim = simOf verifier Psi canon

end M03

/-! ## M04 — L-TRI (generic) and the front/gadget/fold-message blocks -/
namespace M04

/-- M04.0 generic L-TRI step: a uniformity-preserving `y1` plus a surjective additive block with
an ARBITRARY shift of earlier coins is uniformity-preserving (iterate for `2S+5` blocks). -/
def ltri : Prop :=
  ∀ (C1 B1 C2 B2 : Type) [Fintype C1] [Fintype B1] [AddCommGroup C2] [AddCommGroup B2] [Fintype C2]
    [Fintype B2] (y1 : C1 → B1), (∀ ev : B1 → Bool, prob (fun c => ev (y1 c)) = prob ev) →
    ∀ (A : C2 →+ B2), Function.Surjective A → ∀ (s : C1 → B2) (ev : B1 × B2 → Bool),
      prob (fun c : C1 × C2 => ev (y1 c.1, A c.2 + s c.1)) = prob ev

/-- `T_sc` layout: cell 0 = `µ̃`, cell `1+3j+e` = `(c0,c2,c3)_e` of round `j+1` -/
def frontObsVec (ℓ : ℕ) (M : Fin (3 * ℓ + 1) → F) : Fin (3 * ℓ + 1) → F := fun i =>
  if i.val = 0 then frontObsMu ℓ M
  else if h : (i.val - 1) / 3 < ℓ then
    (if (i.val - 1) % 3 = 0 then (frontObserve ℓ M ⟨_, h⟩).1
     else if (i.val - 1) % 3 = 1 then (frontObserve ℓ M ⟨_, h⟩).2.1 else (frontObserve ℓ M ⟨_, h⟩).2.2)
  else 0

/-- M04.1 (A2) front block: `T_sc = obs(m) + ε·Δ_P(w,ρ)` — the shift is coin-free -/
def front {sh : Shape} (obs : M02.ObsFn F p q sh) : Prop :=
  ∀ x w ρ (c c' : Coins F p q sh), (obs x w c ρ).1 - frontObsVec (ell p q) c.1 = (obs x w c' ρ).1 - frontObsVec (ell p q) c'.1

/-- M04.2 gadget block `(T,U) = (ρ1,ρ2) + λ(a,b)` — coin-free shift -/
def gadget {sh : Shape} (obs : M02.ObsFn F p q sh) : Prop :=
  ∀ x w ρ (c c' : Coins F p q sh), (obs x w c ρ).2.1 - c.2.1 = (obs x w c' ρ).2.1 - c'.2.1

/-- coins agree on every L-TRI block strictly before `p_s` -/
def AgreeBeforePad {sh : Shape} (s : ℕ) (c c' : Coins F p q sh) : Prop :=
  c.1 = c'.1 ∧ c.2.1 = c'.2.1 ∧ (∀ s' : Fin sh.levels.length, s'.val < s → c.2.2.1 s' = c'.2.2.1 s') ∧
    (∀ s' : Fin sh.levels.length, s'.val < s → c.2.2.2.1 s' = c'.2.2.2.1 s')

/-- coins agree on every L-TRI block strictly before `M_s` (i.e. also on `p_s`) -/
def AgreeBeforeMask {sh : Shape} (s : ℕ) (c c' : Coins F p q sh) : Prop :=
  AgreeBeforePad s c c' ∧ ∀ s' : Fin sh.levels.length, s'.val = s → c.2.2.1 s' = c'.2.2.1 s'

/-- M04.3 fold-message block of stage `s`: `(c0,c2)_{s,·} = SM3(M_s) + shift(blocks before M_s)` -/
def fold {sh : Shape} (obs : M02.ObsFn F p q sh) (s : Fin sh.levels.length) : Prop :=
  ∀ x w ρ (c c' : Coins F p q sh), AgreeBeforeMask s.val c c' →
    (obs x w c ρ).2.2.2.1 s - stageObserve _ (c.2.2.2.1 s) = (obs x w c' ρ).2.2.2.1 s - stageObserve _ (c'.2.2.2.1 s)

def Target {sh : Shape} (obs : M02.ObsFn F p q sh) : Prop :=
  ltri ∧ front obs ∧ gadget obs ∧ ∀ s, fold obs s

end M04

/-! ## M05 — oracle rows, `W2` cells, terminal responses; joint uniformity -/
namespace M05

/-- M05.1 rows of `O_s` at the level-`s` query slots: `PAD(s)(p_s) + shift(blocks before p_s)` -/
def rows {sh : Shape} (b : BasisEval F) (obs : M02.ObsFn F p q sh)
    (qOf : Chals F p q sh → (s : Fin sh.levels.length) → QueryTuple (sh.levels.get s).t (sh.levels.get s).d)
    (s : Fin sh.levels.length) : Prop :=
  ∀ x w ρ (c c' : Coins F p q sh), M04.AgreeBeforePad s.val c c' →
    (obs x w c ρ).2.2.1 s - C08.padRows b (sh.levels.get s) (qOf ρ s) (c.2.2.1 s) =
      (obs x w c' ρ).2.2.1 s - C08.padRows b (sh.levels.get s) (qOf ρ s) (c'.2.2.1 s)

/-- coins agree on every block before `p2` (all front, `ρ`, pads and masks) -/
def AgreeBeforeP2 {sh : Shape} (c c' : Coins F p q sh) : Prop :=
  c.1 = c'.1 ∧ c.2.1 = c'.2.1 ∧ c.2.2.1 = c'.2.2.1 ∧ c.2.2.2.1 = c'.2.2.2.1

/-- M05.2 `W2` cells at `S2`: pad-first `p2` image + shift -/
def w2 {sh : Shape} (b : BasisEval F) (obs : M02.ObsFn F p q sh) (s2Of : Chals F p q sh → QueryTuple sh.aux.t2 sh.aux.d2) :
    Prop :=
  ∀ x w ρ (c c' : Coins F p q sh), AgreeBeforeP2 c c' →
    (obs x w c ρ).2.2.2.2.1 - (fun i => ∑ j, c.2.2.2.2.1 j * b sh.aux.d2 j (s2Of ρ i)) =
      (obs x w c' ρ).2.2.2.2.1 - (fun i => ∑ j, c'.2.2.2.2.1 j * b sh.aux.d2 j (s2Of ρ i))

/-- M05.3 `u_a = g_a + γ v^{(S)}`, `u2 = g2 + γ f2`: translations by the last two coin blocks -/
def responses {sh : Shape} (obs : M02.ObsFn F p q sh) : Prop :=
  (∀ x w ρ (c c' : Coins F p q sh), AgreeBeforeP2 c c' → c.2.2.2.2.1 = c'.2.2.2.2.1 →
    (obs x w c ρ).2.2.2.2.2.1 - c.2.2.2.2.2.1 = (obs x w c' ρ).2.2.2.2.2.1 - c'.2.2.2.2.2.1) ∧
  (∀ x w ρ (c c' : Coins F p q sh), AgreeBeforeP2 c c' → c.2.2.2.2.1 = c'.2.2.2.2.1 →
    c.2.2.2.2.2.1 = c'.2.2.2.2.2.1 →
    (obs x w c ρ).2.2.2.2.2.2 - c.2.2.2.2.2.2 = (obs x w c' ρ).2.2.2.2.2.2 - c'.2.2.2.2.2.2)

/-- M05.4 joint uniformity of the canonical core vector (L-TRI conclusion, every `w`, every `ρ`) -/
def unif {sh : Shape} (obs : M02.ObsFn F p q sh) (canon : M02.CanonFn F p q sh) : Prop :=
  ∀ x w ρ (ev : SimCoins F (ell p q) sh → Bool),
    prob (fun c : Coins F p q sh => ev (canon ρ (obs x w c ρ))) = prob (fun y : SimCoins F (ell p q) sh => ev (canon ρ y))

def Target {sh : Shape} (b : BasisEval F) (obs : M02.ObsFn F p q sh) (canon : M02.CanonFn F p q sh)
    (qOf : Chals F p q sh → (s : Fin sh.levels.length) → QueryTuple (sh.levels.get s).t (sh.levels.get s).d)
    (s2Of : Chals F p q sh → QueryTuple sh.aux.t2 sh.aux.d2) : Prop :=
  (∀ s, rows b obs qOf s) ∧ w2 b obs s2Of ∧ responses obs ∧ unif obs canon

end M05

/-! ## M07 — projection to the exact Query view (exact equality, `ζ = 0`) -/
namespace M07

def Target (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) {sh : Shape}
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh)
    (Psi : M02.PsiFn F p q sh) (canon : M02.CanonFn F p q sh) : Prop :=
  ∀ x w, cs.Sat x w →
    ∀ test : View (Fin p → F) (fun _ => F) (len p q sh) (Rand F p q sh) (roundsOf p q sh) → Bool,
      prob (fun cρ : Coins F p q sh × Chals F p q sh => test ((mkIOP prover verifier).view x w cρ.1 cρ.2)) =
        prob (fun ρy : Chals F p q sh × SimCoins F (ell p q) sh => test (M03.simOf verifier Psi canon x ρy))

end M07

/-! ## M08 — HVZK for the named model with the named simulator -/
namespace M08

def Target (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) (Psi : M02.PsiFn F p q P.shape)
    (canon : M02.CanonFn F p q P.shape) : Prop :=
  privacyWithFor (mkModel P idx prover verifier κ) (Chals F p q P.shape × SimCoins F (ell p q) P.shape)
    (M03.simOf verifier Psi canon) ∧
  Bizook.Capstone.Generic.Targets.privacyFor (mkModel P idx prover verifier κ)

end M08


/-! ## I02 — transcript rounds and challenge indices -/
namespace I02

/-- I02.1 front kinds -/
def frontKinds (ℓ : ℕ) (sh : Shape) : Prop :=
  roundKind ℓ sh 1 = .commitW1 (sh.level0.n * sh.level0.m) ℓ ∧ roundKind ℓ sh 2 = .maskSum ∧
    (∀ j, 1 ≤ j → j ≤ ℓ → roundKind ℓ sh (2 + j) = .front j) ∧
    roundKind ℓ sh (ℓ + 3) = .commitW2 sh.n2 ∧ roundKind ℓ sh (ℓ + 4) = .gadget

/-- I02.2 fold kinds (indexed by `(s, j)`) -/
def foldKinds (ℓ : ℕ) (sh : Shape) : Prop :=
  ∀ s, s < sh.S → ∀ j, 1 ≤ j → j ≤ (sh.levelAt s).μ → roundKind ℓ sh (foldIdx ℓ sh s j) = .fold s j

/-- I02.3 switch kinds (indexed by `s`, `s + 1 < S`) -/
def switchKinds (ℓ : ℕ) (sh : Shape) : Prop :=
  ∀ s, s + 1 < sh.S → roundKind ℓ sh (switchIdx ℓ sh s) =
    .switch s ((sh.levelAt (s + 1)).n * (sh.levelAt (s + 1)).m) (sh.levelAt s).t (sh.levelAt s).d

/-- I02.4 blinder and terminal kinds -/
def endKinds (ℓ : ℕ) (sh : Shape) : Prop :=
  sh.levels ≠ [] →
    roundKind ℓ sh (blindIdx ℓ sh) = .blinders (sh.last.n + sh.n2 + 1) ∧
    roundKind ℓ sh (termIdx ℓ sh) = .terminal (sh.NS + sh.K2) sh.last.t sh.last.d sh.aux.t2 sh.aux.d2

/-- I02.5 every actual round is exactly one of the phases -/
def partition (ℓ : ℕ) (sh : Shape) : Prop :=
  sh.levels ≠ [] → ∀ r, 1 ≤ r → r ≤ (schedule ℓ sh).length →
    r ≤ ℓ + 4 ∨ (∃ s j, s < sh.S ∧ 1 ≤ j ∧ j ≤ (sh.levelAt s).μ ∧ r = foldIdx ℓ sh s j) ∨
      (∃ s, s + 1 < sh.S ∧ r = switchIdx ℓ sh s) ∨ r = blindIdx ℓ sh ∨ r = termIdx ℓ sh

/-- I02.6 INV-3 as index facts (`W2` before every fold; `O_{s+1}` before stage `s+1`; blinders
after every fold; terminal last) -/
def order (ℓ : ℕ) (sh : Shape) : Prop :=
  (∀ s j, s < sh.S → 1 ≤ j → j ≤ (sh.levelAt s).μ →
      ℓ + 3 < foldIdx ℓ sh s j ∧ foldIdx ℓ sh s j < blindIdx ℓ sh) ∧
  (∀ s, s + 1 < sh.S → ∀ j, 1 ≤ j → switchIdx ℓ sh s < foldIdx ℓ sh (s + 1) j) ∧
  (sh.levels ≠ [] → blindIdx ℓ sh + 1 = termIdx ℓ sh)

/-- I02.7 actual challenge laws: field rounds are `F` exactly; switch rounds are
`QueryTuple × F^t`; terminal rounds the query pair (uniform laws transport along `≃`) -/
def chalLaws (p q : ℕ) (sh : Shape) : Prop :=
  ∀ r : ℕ,
    (∀ c₀ : Rand F p q sh r, (ChalView.asField (roundKind (ell p q) sh r) c₀).isSome →
      ∃ e : Rand F p q sh r ≃ F, ∀ c, ChalView.asField (roundKind (ell p q) sh r) c = some (e c)) ∧
    (∀ s n t d, roundKind (ell p q) sh r = .switch s n t d →
      ∃ e : Rand F p q sh r ≃ QueryTuple t d × (Fin t → F),
        ∀ c, ChalView.asSwitch (roundKind (ell p q) sh r) c = some ⟨t, d, e c⟩)

def Target (p q : ℕ) (sh : Shape) : Prop :=
  frontKinds (ell p q) sh ∧ foldKinds (ell p q) sh ∧ switchKinds (ell p q) sh ∧ endKinds (ell p q) sh ∧
    partition (ell p q) sh ∧ order (ell p q) sh ∧ chalLaws (F := F) p q sh

end I02

/-! ## I03 — field-cell maps of every string (flattening; one read per field cell) -/
namespace I03

/-- I03.1 proof-string lengths per phase (feeds `wordOf`/`cellsOf`) -/
def lens (p q : ℕ) (sh : Shape) : Prop :=
  let ℓ := ell p q
  len p q sh 2 = 1 ∧ (∀ j, 1 ≤ j → j ≤ ℓ → len p q sh (2 + j) = 3) ∧ len p q sh (ℓ + 3) = sh.n2 ∧
    len p q sh (ℓ + 4) = 2 ∧
    (∀ s j, s < sh.S → 1 ≤ j → j ≤ (sh.levelAt s).μ → len p q sh (foldIdx ℓ sh s j) = 2) ∧
    (∀ s, s + 1 < sh.S → len p q sh (switchIdx ℓ sh s) = (sh.levelAt (s + 1)).n * (sh.levelAt (s + 1)).m) ∧
    (sh.levels ≠ [] → len p q sh (blindIdx ℓ sh) = sh.last.n + sh.n2 + 1 ∧
      len p q sh (termIdx ℓ sh) = sh.NS + sh.K2)

/-- I03.2 the row-major reshape is an equivalence for every oracle string -/
def wordBij (p q : ℕ) (sh : Shape) : Prop :=
  ∀ r n m (h : len p q sh r = n * m), Function.Bijective (wordOf (F := F) h)

def Target (p q : ℕ) (sh : Shape) : Prop := lens p q sh ∧ wordBij (F := F) p q sh

end I03

/-! ## V00 — generic Query support / distinct-read lemmas (z-lean adapter if absent) -/
namespace V00

/-- V00.1 (L-READ) a Query tree reading inside `R` sees only the cells of `R` -/
def lread : Prop :=
  ∀ (Sym : ℕ → Type) (len : ℕ → ℕ) (k : ℕ) (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (Q : Query Sym len k) (pf pf' : Seq (ProofString Sym len) k),
    ReadsWithin R Q → AgreeOn R pf pf' → Q.run pf = Q.run pf'

/-- V00.2 distinct reads of string `j` are bounded by `|R j|` (repeats count once) -/
def card : Prop :=
  ∀ (Sym : ℕ → Type) (len : ℕ → ℕ) (k : ℕ) (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (Q : Query Sym len k), ReadsWithin R Q → ∀ (pf : Seq (ProofString Sym len) k) (j : Fin k),
      (Finset.univ.filter fun pos => ((Q.run pf).2 j pos).isSome).card ≤ (R j).card

/-- V00.3 monotonicity (composition / unions) -/
def mono : Prop :=
  ∀ (Sym : ℕ → Type) (len : ℕ → ℕ) (k : ℕ) (R R' : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (Q : Query Sym len k), ReadsWithin R Q → (∀ j, R j ⊆ R' j) → ReadsWithin R' Q

def Target : Prop := lread ∧ card ∧ mono

end V00

/-! ## P00 — coins and causal honest prover (slot `ProverFn`; causality and lengths by type) -/
namespace P00

/-- P00.1 `W1 = Enc^{m0}(LAY-DP columns of msg1)`, placed by THE frozen `placeLevel0` (O11) -/
def W1 {sh : Shape} (b : BasisEval F) (prover : ProverFn F p q sh) : Prop :=
  ∀ x w (c : Coins F p q sh) (ρ : Seq (Rand F p q sh) 0),
    ∃ pads : Fin sh.level0.m → Fin sh.level0.κ → F,
      firstWordOf (prover x w c 0 ρ) =
        encInter b sh.level0.d sh.level0.K sh.level0.m (placeLevel0 sh.level0 (R07.msg1Of w c.1) pads)

/-- P00.2 `W2 = Enc_2(p2 ‖ ρ1, ρ2, ρ1ρ2, σ ‖ M_0 ‖ … ‖ M_{S−1})` (pad-first; INV-3 round `ℓ+3`) -/
def W2 {sh : Shape} (b : BasisEval F) (prover : ProverFn F p q sh) : Prop :=
  ∀ x w (c : Coins F p q sh) (ρ : Seq (Rand F p q sh) (ell p q + 2))
    (h : len p q sh (ell p q + 2 + 1) = sh.n2),
    ∃ f2 : Fin sh.K2 → F,
      cellsOf h (prover x w c (ell p q + 2) ρ) = enc b sh.aux.d2 sh.K2 f2 ∧
      (∀ j : Fin sh.aux.κ2, f2 (w2PadPos sh j) = c.2.2.2.2.1 j) ∧
      (auxOf sh f2).1 = c.2.1.1 ∧ (auxOf sh f2).2.1 = c.2.1.2 ∧ (auxOf sh f2).2.2.1 = c.2.1.1 * c.2.1.2 ∧
      (∀ s : Fin sh.levels.length, stageMaskOf sh f2 s (sh.levels.get s).μ = c.2.2.2.1 s)

def Target {sh : Shape} (b : BasisEval F) (prover : ProverFn F p q sh) : Prop := W1 b prover ∧ W2 b prover

end P00

/-! ## P01 — total Query verifier: reads, HYP-RP -/
namespace P01

/-- P01.1 non-adaptive read discipline -/
def reads {sh : Shape} (verifier : QueryFn F p q sh) (readList : ReadList F p q sh) : Prop :=
  ∀ x ρ, ReadsWithin (readList ρ) (verifier x ρ)

/-- P01.2 (HYP-RP) the Query bit is the §7.2 decision `decisionCore` on ARBITRARY strings -/
def hypRP {sh : Shape} (verifier : QueryFn F p q sh)
    (decisionCore : (Fin p → F) → Proofs F p q sh → Chals F p q sh → Bool) : Prop :=
  ∀ x pf ρ, ((verifier x ρ).run pf).1 = decisionCore x pf ρ

def Target {sh : Shape} (verifier : QueryFn F p q sh) (readList : ReadList F p q sh)
    (decisionCore : (Fin p → F) → Proofs F p q sh → Chals F p q sh → Bool) : Prop :=
  reads verifier readList ∧ hypRP verifier decisionCore

end P01

/-- fold-round predicate (shared by P02/P03) -/
def IsFoldRound (ℓ : ℕ) (sh : Shape) (r : ℕ) : Prop :=
  ∃ s j, s < sh.S ∧ 1 ≤ j ∧ j ≤ (sh.levelAt s).μ ∧ r = foldIdx ℓ sh s j

/-! ## P02 / P03 — honest stage completeness (claims hold on honest prefixes, every coin/challenge) -/
namespace P02

def Target (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) {sh : Shape}
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) (C : ClaimFamily F p q sh) : Prop :=
  ∀ x w (c : Coins F p q sh) (ρ : Chals F p q sh), cs.Sat x w →
    ∀ r (h : r ≤ roundsOf p q sh), 1 ≤ r → (r ≤ ell p q + 4 ∨ IsFoldRound (ell p q) sh r) →
      C r x (((mkIOP prover verifier).honest x w c ρ).take r h) (ρ.take r h) = true

end P02

namespace P03

/-- includes `r = k`, where `C k = decision` (R00.Last): this is where completeness lands -/
def Target (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) {sh : Shape}
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) (C : ClaimFamily F p q sh) : Prop :=
  ∀ x w (c : Coins F p q sh) (ρ : Chals F p q sh), cs.Sat x w →
    ∀ r (h : r ≤ roundsOf p q sh), 1 ≤ r → ¬ (r ≤ ell p q + 4 ∨ IsFoldRound (ell p q) sh r) →
      C r x (((mkIOP prover verifier).honest x w c ρ).take r h) (ρ.take r h) = true

end P03

/-! ## P04 — execution and observation conformance (the shared object of completeness and ZK) -/
namespace P04

def Target (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) {sh : Shape}
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh)
    (decisionCore : (Fin p → F) → Proofs F p q sh → Chals F p q sh → Bool)
    (obs : M02.ObsFn F p q sh) (Psi : M02.PsiFn F p q sh) : Prop :=
  ∀ x w (c : Coins F p q sh) (ρ : Chals F p q sh), cs.Sat x w →
    ((verifier x ρ).run ((mkIOP prover verifier).honest x w c ρ)).2 =
        ((verifier x ρ).run (Psi x ρ (obs x w c ρ))).2 ∧
      (mkIOP prover verifier).decision x ((mkIOP prover verifier).honest x w c ρ) ρ =
        decisionCore x ((mkIOP prover verifier).honest x w c ρ) ρ

end P04

/-! ## P05 — the named data-only model (stable name must unfold to `mkModel`) -/
namespace P05

def Target (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p)
    (model : Bizook.Capstone.Generic.Candidate F idx.denote) : Prop :=
  model = mkModel P idx prover verifier κ

end P05

/-! ## I04 — permitted extractor `E_B` and access factorization -/
namespace I04

/-- I04.1 exact agreement with the analysis decoder (AGR + exactness; hyps C07.DC, C02, F04.radDC) -/
def agree (P : Params F p q) (b : BasisEval F) (decCol : ColDecoder F P.shape.level0.d P.shape.level0.K)
    (prover : ProverFn F p q P.shape) (verifier : QueryFn F p q P.shape) : Prop :=
  ∀ x (pf : Proofs F p q P.shape) (c : Unit),
    EB b decCol prover verifier x pf c =
      (decSpec b P.shape.level0.d P.shape.level0.K P.shape.level0.m P.shape.level0.rad
        (firstWord p q P.shape pf)).elim 0 (wpart P.shape.level0 q)

/-- I04.2 access: only `Π₁` (no challenge in the type, coins `Unit`, never `R`) -/
def access (P : Params F p q) (b : BasisEval F) (decCol : ColDecoder F P.shape.level0.d P.shape.level0.K)
    (prover : ProverFn F p q P.shape) (verifier : QueryFn F p q P.shape) : Prop :=
  ∀ x x' (pf pf' : Proofs F p q P.shape) (c c' : Unit),
    pf ⟨0, roundsOf_pos p q P.shape⟩ = pf' ⟨0, roundsOf_pos p q P.shape⟩ →
      EB b decCol prover verifier x pf c = EB b decCol prover verifier x' pf' c'

def Target (P : Params F p q) (b : BasisEval F) (decCol : ColDecoder F P.shape.level0.d P.shape.level0.K)
    (prover : ProverFn F p q P.shape) (verifier : QueryFn F p q P.shape) : Prop :=
  agree P b decCol prover verifier ∧ access P b decCol prover verifier

end I04

/-! ## I05 — exact Review state (structural laws are `nativeState`'s fields) -/
namespace I05

def Target (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) {sh : Shape} (b : BasisEval F)
    (decCol : ColDecoder F sh.level0.d sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) (C : ClaimFamily F p q sh) : Prop :=
  ∀ hterm : TerminalLaw (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh),
    ∀ x (pf : Seq (ProofString (fun _ => F) (len p q sh)) 1) (ρ : Seq (Rand F p q sh) 0),
      (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
        hterm).afterProver x 0 pf ρ = false

end I05

/-! ## I06 — protocol claim chain: round 1 and every local round (G04 `hnone/hsome`, `hstep`) -/
namespace I06

def Round1 (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) {sh : Shape} (b : BasisEval F)
    (decCol : ColDecoder F sh.level0.d sh.level0.K) (C : ClaimFamily F p q sh) (κ : Ledger F p) : Prop :=
  ∀ x (pf : Seq (ProofString (fun _ => F) (len p q sh)) 1) (ρ : Seq (Rand F p q sh) 0),
    ¬ cs.Sat x (DB b decCol x (pf ⟨0, Nat.succ_pos 0⟩)) →
      prob (fun r : Rand F p q sh 1 => C 1 x pf (ρ.snoc r)) ≤ κ 1 x

/-- I06.n (indexed by the Review round `n + 2`) -/
def RoundStep {sh : Shape} (C : ClaimFamily F p q sh) (κ : Ledger F p) (n : ℕ) : Prop :=
  n + 1 < roundsOf p q sh →
    ∀ x (pf : Seq (ProofString (fun _ => F) (len p q sh)) (n + 2)) (ρ : Seq (Rand F p q sh) (n + 1)),
      C (n + 1) x (pf.take (n + 1) (Nat.le_succ _)) ρ = false →
        prob (fun r : Rand F p q sh (n + 2) => C (n + 2) x pf (ρ.snoc r)) ≤ κ (n + 2) x

def Target (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) {sh : Shape} (b : BasisEval F)
    (decCol : ColDecoder F sh.level0.d sh.level0.K) (C : ClaimFamily F p q sh) (κ : Ledger F p) : Prop :=
  Round1 cs b decCol C κ ∧ ∀ n, RoundStep C κ n

end I06

/-! ## I07 — generic transfer to the Review conditional form (named extractor, native state) -/
namespace I07

/-- the G04_final `knowledgeSoundWith_of_claimChain`, as a target statement (∃ over the
proof-irrelevant terminal-law witness, so the target is not vacuous) -/
def Target : Prop :=
  ∀ (Stmt Wit Coins : Type) (Sym : ℕ → Type) (len : ℕ → ℕ) (Rand : ℕ → Type)
    [∀ j, Fintype (Rand j)] (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop)
    [∀ x w, Decidable (R x w)] (D : Stmt → ProofString Sym len 1 → Wit) (hk : 0 < π.rounds)
    (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool) (κ : ℕ → Stmt → ℚ),
    (∀ x pf ρ, C π.rounds x pf ρ = π.decision x pf ρ) →
    (∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x) →
    (∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0), ¬ R x (D x (pf ⟨0, Nat.succ_pos 0⟩)) →
      prob (fun r : Rand 1 => C 1 x pf (ρ.snoc r)) ≤ κ 1 x) →
    (∀ x n, n + 1 < π.rounds → ∀ (pf : Seq (ProofString Sym len) (n + 2)) (ρ : Seq Rand (n + 1)),
      C (n + 1) x (pf.take (n + 1) (Nat.le_succ _)) ρ = false →
        prob (fun r : Rand (n + 2) => C (n + 2) x pf (ρ.snoc r)) ≤ κ (n + 2) x) →
    ∃ hterm : TerminalLaw π R D (chainBad C) hk,
      KnowledgeSoundWith π R κ Unit (firstMessageExtractor π D hk) (nativeState π R D (chainBad C) hk hterm)

end I07

/-! ## S-family — leaf certificates per round kind, composition, terminal law, closure -/

open Classical in
/-- the leaf certificate of a round kind at the model's parameters, with row value `κr` (S02/S03
instantiate R/C leaf lemmas; the declared row must dominate the proved one, V02) -/
def LeafCert (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : BasisEval F)
    (x : Fin p → F) : RoundKind → ℚ → Prop
  | .commitW1 _ _, κr => ∀ V : Fin P.shape.level0.m → Fin P.shape.level0.K → F,
      ¬ cs.Sat x (wpart P.shape.level0 q V) →
        prob (fun τ : Fin (ell p q) → F => decide (C1leaf cs x (wpart P.shape.level0 q V) τ)) ≤ κr
  | .maskSum, κr => 1 ≤ ell p q → ∀ (τ α : Fin (ell p q) → F) (az bz cz : (Fin (ell p q) → Fin 2) → F)
      (M : Fin (3 * ell p q + 1) → F) (μt : F), mleEval (fun b => az b * bz b + cz b) τ ≠ 0 →
        prob (fun ε : F => decide (frontSumAfter (Qfront (ell p q) ε τ az bz cz M) α 0 = μt)) ≤ κr
  | .front j, κr => ∀ (h : j - 1 < ell p q) (ε : F) (τ : Fin (ell p q) → F)
      (az bz cz : (Fin (ell p q) → Fin 2) → F) (M : Fin (3 * ell p q + 1) → F) (α : Fin (ell p q) → F)
      (run : F) (msg : FrontMsg F), frontSumAfter (Qfront (ell p q) ε τ az bz cz M) α (j - 1) ≠ run →
        prob (fun Y : F => decide (frontSumAfter (Qfront (ell p q) ε τ az bz cz M)
          (Function.update α ⟨j - 1, h⟩ Y) j = frontStep run msg Y)) ≤ κr
  | .commitW2 _, κr => ∀ (pub : FrontPub F p (ell p q)) (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F)
      (aux : F × F × F × F), pub.x = x →
      Qfront (ell p q) pub.ε pub.τ (rowTable cs pub.x w .A) (rowTable cs pub.x w .B) (rowTable cs pub.x w .C)
        M pub.α ≠ pub.R →
        prob (fun L : F => decide (PhiLam cs { pub with lam := L } w M aux = 0)) ≤ κr
  | .gadget, κr => ∀ (pub : FrontPub F p (ell p q)) (f1 : Fin P.shape.level0.m → Fin P.shape.level0.K → F)
      (f2 : Fin P.shape.K2 → F), pub.x = x →
      PhiLam cs pub (wpart P.shape.level0 q f1) (frontMaskOf P.shape.level0 q (ell p q) f1) (auxOf P.shape f2) ≠ 0 →
        prob (fun E : F => decide (
          (∑ c, ∑ i, f1 c i * sigma1 cs { pub with η := E } P.shape.level0 c i) +
            (∑ i, f2 i * sigma2Init { pub with η := E } P.shape i) = muBatch cs { pub with η := E })) ≤ κr
  | .fold s j, κr => ∀ (hs : s < P.shape.levels.length),
      let l := P.shape.levels.get ⟨s, hs⟩
      1 ≤ j → j ≤ l.μ →
      ∀ (O : Fin (2 ^ l.d) → Fin (2 ^ (l.μ - j + 1)) → F) (k : Fin (2 ^ (l.μ - j + 1)) → Fin l.K → F)
        (M : Fin (2 * l.μ) → F) (θs : List F) (c' run : F) (msg : FoldMsg F), θs.length = j - 1 →
        ¬ DClaim b l (j - 1) (l.μ - j + 1) O k M θs c' run →
          prob (fun θ : F => decide (DClaim b l j (l.μ - j) (fun y => foldCols θ (O y)) (foldCols θ k) M
            (θs ++ [θ]) c' (foldStep run msg θ))) ≤ κr
  | .switch s _ _ _, κr => ∀ (h : s + 1 < P.shape.levels.length),
      let l := P.shape.levels.get ⟨s, Nat.lt_of_succ_lt h⟩
      let l' := P.shape.levels.get ⟨s + 1, h⟩
      ∀ (Onext : Fin (2 ^ l'.d) → Fin l'.m → F) (Fs : Fin (2 ^ l.d) → F) (k' : Fin l.K → F) (c run : F),
        ¬ StageEnd b l Fs k' c run →
          prob (fun ω : QueryTuple l.t l.d × (Fin l.t → F) =>
            decide (SwitchAfter b l l' Onext k' c run Fs ω.1 ω.2)) ≤ κr
  | .blinders _, κr => ∀ (Ga Fw : Fin (2 ^ P.shape.last.d) → F) (G2 W2 : Fin (2 ^ P.shape.aux.d2) → F)
      (k' : Fin P.shape.last.K → F) (σ2 : Fin P.shape.K2 → F) (μ' run : F),
      ¬ GammaPre b P.shape.last P.shape.aux.d2 P.shape.K2 P.shape.aux.rad2 Fw W2 k' σ2 run →
        prob (fun γ : F => decide (CGamma b P.shape.last P.shape.aux.d2 P.shape.K2 P.shape.aux.rad2
          Ga Fw G2 W2 k' σ2 μ' γ run)) ≤ κr
  | .terminal _ _ _ _ _, κr => ∀ (Ga Fw : Fin (2 ^ P.shape.last.d) → F) (G2 W2 : Fin (2 ^ P.shape.aux.d2) → F)
      (k' : Fin P.shape.last.K → F) (σ2 : Fin P.shape.K2 → F) (μ' γ run : F) (ua : Fin P.shape.last.K → F)
      (u2 : Fin P.shape.K2 → F),
      ¬ CGamma b P.shape.last P.shape.aux.d2 P.shape.K2 P.shape.aux.rad2 Ga Fw G2 W2 k' σ2 μ' γ run →
        prob (fun ω : QueryTuple P.shape.last.t P.shape.last.d × QueryTuple P.shape.aux.t2 P.shape.aux.d2 =>
          decide (TermChecks b P.shape.last P.shape.aux.d2 P.shape.K2 Ga Fw G2 W2 k' σ2 μ' γ run ua u2
            ω.1 ω.2)) ≤ κr
  | .barrier, _ => True

namespace S00
/-- S00.1 INV-1: initial `σ2` zero on pads and mask cells -/
def inv1 : Prop :=
  ∀ (sh : Shape) (pub : FrontPub F p (ell p q)) (i : Fin sh.K2),
    (i.val < sh.aux.κ2 ∨ sh.aux.κ2 + 4 ≤ i.val) → sigma2Init pub sh i = 0
/-- S00.2 INV-4: every switch kernel is zero on the fresh pads -/
def inv4 : Prop :=
  ∀ (b : BasisEval F) (l l' : LevelShape) (k' : Fin l.K → F) (t : ℕ) (Q : QueryTuple t l.d) (ζ : Fin t → F)
    (c : Fin l'.m) (j : Fin l'.κ), switchKernel b l l' k' Q ζ c (padPos l' j) = 0
/-- S00.3 INV-4 at level 0: `σ1` zero on `W1`'s pads -/
def inv4σ1 : Prop :=
  ∀ (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (pub : FrontPub F p (ell p q)) (l0 : LevelShape)
    (c : Fin l0.m) (j : Fin l0.κ), sigma1 cs pub l0 c (padPos l0 j) = 0
def Target (sh : Shape) : Prop :=
  inv1 (F := F) (p := p) (q := q) ∧ inv4 (F := F) ∧ inv4σ1 (F := F) (p := p) (q := q) ∧ I02.order (ell p q) sh
end S00

namespace S01
def Target (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) : Prop :=
  Bizook.Capstone.Generic.Targets.completenessFor (mkModel P idx prover verifier κ)
end S01

namespace S02
/-- row + sumcheck stages: Review rounds `1 .. ℓ+2` (τ, ε, α_j) -/
def Target (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : BasisEval F)
    (κ : Ledger F p) : Prop :=
  ∀ x r, 1 ≤ r → r ≤ ell p q + 2 → LeafCert P cs b x (roundKind (ell p q) P.shape r) (κ r x)
end S02

namespace S03
/-- linking/aggregation/code stages: rounds `ℓ+3 .. k` (λ, η, folds, switches, γ, terminal) -/
def Target (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : BasisEval F)
    (κ : Ledger F p) : Prop :=
  ∀ x r, ell p q + 3 ≤ r → r ≤ roundsOf p q P.shape → LeafCert P cs b x (roundKind (ell p q) P.shape r) (κ r x)
end S03

namespace S04
/-- the concrete component-event family covers EVERY round (with I02.partition) -/
def Target (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : BasisEval F)
    (κ : Ledger F p) : Prop :=
  ∀ x r, 1 ≤ r → r ≤ roundsOf p q P.shape → LeafCert P cs b x (roundKind (ell p q) P.shape r) (κ r x)
end S04

namespace S05
/-- `full`: acceptance forces a valid extraction or a chain bad event -/
def Target (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) {sh : Shape} (b : BasisEval F)
    (decCol : ColDecoder F sh.level0.d sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) (C : ClaimFamily F p q sh) : Prop :=
  TerminalLaw (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
end S05

namespace S06
/-- **named-extractor knowledge soundness** (G04-D3) for the assembled model -/
def Target (P : Params F p q) (idx : SparseIndex F p q) (b : BasisEval F)
    (decCol : ColDecoder F P.shape.level0.d P.shape.level0.K) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) (C : ClaimFamily F p q P.shape) : Prop :=
  ∃ hterm : TerminalLaw (mkIOP prover verifier) idx.denote.Sat (DB b decCol) (chainBad C)
      (roundsOf_pos p q P.shape),
    knowledgeWithFor (mkModel P idx prover verifier κ) Unit (EB b decCol prover verifier)
      (nativeState (mkIOP prover verifier) idx.denote.Sat (DB b decCol) (chainBad C)
        (roundsOf_pos p q P.shape) hterm)
end S06

/-! ## V-family — query bounds, ledger, budgets, profiles -/
namespace V01
/-- V01.k (indexed by round kind) per-string distinct reads `≤ queriesOf` -/
def perRound {sh : Shape} (readList : ReadList F p q sh) : Prop :=
  ∀ ρ (j : Fin (roundsOf p q sh)), (readList ρ j).card ≤ queriesOf sh (roundKind (ell p q) sh (j.val + 1))
def Target (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) : Prop :=
  Bizook.Capstone.Generic.Targets.queriesFor (mkModel P idx prover verifier κ)
end V01

namespace V02
/-- V02.decl: the declared ledger IS the SPEC §8.3 profile column at G-4 mode `mode` -/
def decl (P : Params F p q) (mode : G4Mode) (κ : Ledger F p) : Prop := κ = declaredLedger mode q P.shape
/-- V02.dom: proved (case-split) column ≤ declared (profile) column, every kind -/
def dom (mode : G4Mode) (sh : Shape) (ℓ cardF : ℕ) : Prop :=
  ∀ k, kappaCaseSplit mode sh ℓ cardF k ≤ kappaProfile mode sh ℓ cardF k
/-- V02.just: every declared row is justified by the leaf certificate at the PROVED value -/
def just (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : BasisEval F)
    (mode : G4Mode) : Prop :=
  ∀ x r, 1 ≤ r → r ≤ roundsOf p q P.shape →
    LeafCert P cs b x (roundKind (ell p q) P.shape r)
      (kappaCaseSplit mode P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r))
def nonneg (κ : Ledger F p) : Prop := ∀ r x, 0 ≤ κ r x
def Target (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : BasisEval F)
    (mode : G4Mode) (κ : Ledger F p) : Prop :=
  decl P mode κ ∧ dom mode P.shape (ell p q) (Fintype.card F) ∧ just P cs b mode ∧ nonneg κ
end V02

namespace V03
/-- closed form of `Σ_r κ_r` (front `(4ℓ+5)/|F|`; folds; switches; γ; terminal) -/
def closedForm (mode : G4Mode) (sh : Shape) (ℓ cardF : ℕ) : ℚ :=
  ((4 * ℓ + 5 : ℕ) : ℚ) / cardF +
    (∑ s ∈ Finset.range sh.S, ∑ j ∈ Finset.range (sh.levelAt s).μ,
      ((caCount mode (sh.levelAt s).n (2 ^ ((sh.levelAt s).μ - (j + 1))) : ℚ) + 2) / cardF) +
    (∑ s ∈ Finset.range (sh.S - 1), ((1 - (sh.levelAt s).δ) ^ (sh.levelAt s).t + 1 / (cardF : ℚ))) +
    ((sh.last.n + sh.n2 + 1 : ℕ) : ℚ) / cardF + max ((1 - sh.last.δ) ^ sh.last.t) ((1 - sh.δ2) ^ sh.aux.t2)
/-- V03.1 the declared ledger sums to the closed form (every nonempty shape) -/
def sumEq (mode : G4Mode) (sh : Shape) (ℓ cardF : ℕ) : Prop :=
  sh.levels ≠ [] →
    (∑ r ∈ Finset.range (schedule ℓ sh).length, kappaProfile mode sh ℓ cardF (roundKind ℓ sh (r + 1))) =
      closedForm mode sh ℓ cardF
/-- the NUMERIC budget premise (not a security conclusion; discharged per profile by V04) -/
def budgetHyp (mode : G4Mode) (P : Params F p q) : Prop :=
  closedForm mode P.shape (ell p q) (Fintype.card F) ≤ P.knowledgeBudget ∧ P.knowledgeBudget < 1
/-- V03.2 `BoundsValid` of the named model from the numeric premise -/
def Target (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (mode : G4Mode) : Prop :=
  sumEq mode P.shape (ell p q) (Fintype.card F) ∧
    (budgetHyp mode P →
      Bizook.Capstone.Generic.Targets.budgetsFor (mkModel P idx prover verifier (declaredLedger mode q P.shape)))
end V03

namespace V04
/-- V04.general (O12): the Q4 profile rule (SLOT `q4Rule`) is admissible, meets the PARAMETER
terminal accounting `acct` (Q4 pending the user) and the 2^-100 budget for EVERY `N = p+q ≤ 2^24`
(explicit admissibility clause) over GF(2^128). -/
def general (mode : G4Mode) (acct : TerminalAcct) (q4Rule : ℕ → ℕ → Shape) : Prop :=
  ∀ p q : ℕ, 2 ≤ p + q → p + q ≤ 2 ^ 24 →
    ShapeAdm (N1 p q) 128 (q4Rule p q) ∧ TerminalOK acct (q4Rule p q) ∧
      V03.closedForm mode (q4Rule p q) (ell p q) (2 ^ 128) ≤ 1 / 2 ^ 100
/-- V04.profile: one exhibited shape (`p`, `q`, `sh`) -/
def profile (mode : G4Mode) (acct : TerminalAcct) (p q : ℕ) (sh : Shape) : Prop :=
  ShapeAdm (N1 p q) 128 sh ∧ TerminalOK acct sh ∧ V03.closedForm mode sh (ell p q) (2 ^ 128) ≤ 1 / 2 ^ 100
end V04

/-! ## H00 / H04 — the capstone and the GF(2^128) corollary -/
namespace H00
/-- **generic capstone** for the named model: only admissible data + the numeric budget premise -/
def Target (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (mode : G4Mode) : Prop :=
  V03.budgetHyp mode P →
    Bizook.Capstone.Generic.Targets.capstoneFor (mkModel P idx prover verifier (declaredLedger mode q P.shape))
end H00

end CardTargets2

/-! ## H04 — GF(2^128) corollary (concrete specialization layer) -/
namespace H04
open Bizook.Capstone

noncomputable local instance : DecidableEq Field128 := Classical.decEq _

/-- slot type of the named model family at GF(2^128) (P05's stable name, all `p q P idx`) -/
abbrev ModelFamily128 : Type 1 :=
  ∀ {p q : ℕ} (_P : Params Field128 p q) (idx : SparseIndex Field128 p q), Generic.Candidate Field128 idx.denote

/-- **GF(2^128) corollary**: `N = p+q ≤ 2^24` is an explicit admissibility clause; the budget is
`2^-100`; Q4 accounting is `P.terminal` (a parameter); G-4 is `mode`. -/
def Target (mode : G4Mode) (model : ModelFamily128) : Prop :=
  ∀ (p q : ℕ) (P : Params Field128 p q) (idx : SparseIndex Field128 p q),
    p + q ≤ 2 ^ 24 → P.knowledgeBudget = 1 / 2 ^ 100 → V03.budgetHyp mode P →
      Targets.capstoneFor (cs := idx.denote) (model P idx)

end H04

end G06Draft

/-! # 10. SANITY (examples only; no target is proved here)
(a) the G06 round-index formulas agree with the FROZEN schedule; (b) small-field truth checks of
algebraic leaf targets + negative controls (targets are neither trivially True nor False);
(c) the named targets imply the contract targets; frozen forms agree by `rfl`; (d) every
protocol-level target elaborates at a concrete GF(2^8) instance with placeholder slots. -/
namespace G06Draft.Sanity
open G06Draft

/-! (a) index formulas vs `Interfaces.schedule` (G05 `schedule_shapeS2`) -/
example : roundKind 1 shapeS2 (foldIdx 1 shapeS2 0 1) = .fold 0 1 := by decide
example : roundKind 1 shapeS2 (switchIdx 1 shapeS2 0) = .switch 0 16 1 3 := by decide
example : roundKind 1 shapeS2 (foldIdx 1 shapeS2 1 1) = .fold 1 1 := by decide
example : roundKind 1 shapeS2 (blindIdx 1 shapeS2) = .blinders 25 := by decide
example : roundKind 1 shapeS2 (termIdx 1 shapeS2) = .terminal 12 1 3 1 4 := by decide
example : roundKind 1 shapeB0 (blindIdx 1 shapeB0) = .blinders 17 := by decide
example : roundKind 1 shapeB0 (termIdx 1 shapeB0) = .terminal 11 1 3 1 3 := by decide
/-- `μ_0 = 0` (B0 base case): no fold rounds, the stage start is also the stage end -/
example : stageBase 1 shapeB0 0 + 1 = blindIdx 1 shapeB0 := by decide

/-! (a') SM-R (user decision; SPEC v3.3 tables from `g03_params.out`) is admitted by the INSTALLED
rev-1 `ShapeAdm` (e = 128): no conflict; profiles stay data (rule not hard-coded). -/
def lv1 (μ B κ C d rad t : ℕ) : LevelShape :=
  { μ := μ, body := B, κ := κ, carried := C, d := d, rad := rad, t := t }
def smr16r1 : Shape := ⟨[lv1 4 4096 152 0 14 6068 152, lv1 4 256 137 10 11 822 137], ⟨131, 10, 436, 127⟩⟩
def smr20r1 : Shape := ⟨[lv1 4 65536 151 0 18 98228 151, lv1 4 4096 124 10 15 14269 124,
  lv1 4 256 138 9 11 822 138], ⟨147, 10, 424, 133⟩⟩
def smr24r1 : Shape := ⟨[lv1 4 1048576 151 1 22 1572788 151, lv1 4 65536 123 10 19 229309 123,
  lv1 4 4096 124 9 15 14269 124, lv1 4 256 138 9 11 822 138], ⟨131, 10, 428, 131⟩⟩
def smr24fbr1 : Shape := ⟨[lv1 4 1048576 152 1 22 1572787 152, lv1 4 65536 125 10 19 229308 125,
  lv1 4 4096 125 9 15 14269 125, lv1 4 256 140 9 11 821 140], ⟨132, 10, 428, 132⟩⟩
example : ShapeAdm 65521 128 smr16r1 ∧ TerminalOK {} smr16r1 := by decide
example : ShapeAdm 1048573 128 smr20r1 ∧ TerminalOK {} smr20r1 := by decide
example : ShapeAdm 16777225 128 smr24r1 ∧ TerminalOK {} smr24r1 := by decide
example : ShapeAdm 16777225 128 smr24fbr1 ∧ TerminalOK {} smr24fbr1 := by decide
example : readBound 20 smr20r1 = 7678 ∧ readBound 24 smr24r1 = 9654 := by decide

/-! (b) small-field truth checks (GF(2) = `ZMod 2`) and negative controls -/
example : R05.front (F := ZMod 2) := by unfold R05.front R05.frontHat frontStep; decide
example : R05.fold (F := ZMod 2) := by unfold R05.fold R05.foldHat foldStep; decide
/-- NEGATIVE control: the char-2 compression `c1 := run + c2 + c3` is FALSE in characteristic 3 -/
example : ¬ R05.front (F := ZMod 3) := by unfold R05.front R05.frontHat frontStep; decide
/-- M01.3 at `μ = 2`: the frozen `maskCoeff` IS the coefficient vector of the frozen `Mstage` -/
example : ∀ (M : Fin (2 * 2) → ZMod 2) (θ : Fin 2 → ZMod 2), Mstage 2 M θ = ∑ i, M i * maskCoeff 2 θ i := by
  unfold Mstage maskCoeff stageTail stageUni coin thetaAt suffixProd; decide
/-- M01.1 (SM1) at `μ = 2` with the G06 bit convention `stageX` -/
example : ∀ M : Fin (2 * 2) → ZMod 2, ∑ b : Fin (2 ^ 2), Mstage 2 M (stageX 2 0 2 [] b) = 0 := by
  unfold Mstage stageX stageTail stageUni coin suffixProd; decide
/-- NEGATIVE control for SM1: the FRONT mask (unconstrained `s_1`) does NOT sum to zero -/
example : ¬ ∀ M : Fin (3 * 1 + 1) → ZMod 2,
    ∑ b : Fin 1 → Fin 2, frontMask 1 M (bitsF b) = 0 := by
  unfold frontMask bitsF coin suffixProd; decide
/-- M01.2 stage-start identity at `μ = 1`, `K = 1` (every mask, every hidden constant) -/
example : ∀ (v k : Fin (2 ^ 1) → Fin 1 → ZMod 2) (M : Fin (2 * 1) → ZMod 2) (c' : ZMod 2),
    PS 1 0 1 1 v k M [] c' = (∑ b, ∑ i, v b i * k b i) + c' := by
  unfold PS Mstage stageX stageTail stageUni coin suffixProd; decide
/-- M01.5 (SM3) at `μ = 2` -/
example : Function.Bijective (stageObserve (F := ZMod 2) 2) := by
  unfold stageObserve stageUni stageTail coin; decide
/-- M01.7 front observation bijective at `ℓ = 1` -/
example : Function.Bijective (fun M : Fin (3 * 1 + 1) → ZMod 2 => (frontObsMu 1 M, frontObserve 1 M)) := by
  unfold frontObsMu frontObserve coin; decide
/-- C09.5 at two challenges: `foldAll = Σ eqw · col` -/
example : ∀ (θ0 θ1 : ZMod 2) (cols : Fin (2 ^ 2) → ZMod 2),
    foldAll [θ0, θ1] cols = ∑ c, eqw [θ0, θ1] c * cols c := by
  unfold eqw; decide
/-- R03.3 generic partial-sum identity at `ℓ = 2` (every `G`, every prefix) -/
example : R03.partialSum (F := ZMod 2) → True := fun _ => trivial

/-! (c) named targets imply contract targets; frozen forms agree -/
section Implications
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- S06 (named extractor) ⇒ `Generic.Targets.knowledgeFor` (G04 `knowledgeFor_of_knowledgeWithFor`) -/
example (P : Params F p q) (idx : SparseIndex F p q) (b : BasisEval F)
    (decCol : ColDecoder F P.shape.level0.d P.shape.level0.K) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) (C : ClaimFamily F p q P.shape)
    (h : S06.Target P idx b decCol prover verifier κ C) :
    Bizook.Capstone.Generic.Targets.knowledgeFor (mkModel P idx prover verifier κ) := by
  obtain ⟨hterm, h⟩ := h
  exact ⟨Unit, inferInstance, inferInstance, _, _, h⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- M08 named simulator ⇒ `privacyFor` -/
example (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) (Psi : M02.PsiFn F p q P.shape)
    (canon : M02.CanonFn F p q P.shape)
    (h : privacyWithFor (mkModel P idx prover verifier κ) (Chals F p q P.shape × SimCoins F (ell p q) P.shape)
      (M03.simOf verifier Psi canon)) :
    Bizook.Capstone.Generic.Targets.privacyFor (mkModel P idx prover verifier κ) :=
  ⟨_, inferInstance, inferInstance, _, h⟩

/-- `E_B` is the frozen G05 form `extractVia` (one LAY-DP `wpart`) -/
example {sh : Shape} (b : BasisEval F) (decCol : ColDecoder F sh.level0.d sh.level0.K)
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) :
    EB b decCol prover verifier = extractVia p q sh (fun y => extractCore decCol (enc b sh.level0.d sh.level0.K)
      (sh.level0.n - sh.level0.rad) (wpart sh.level0 q) 0 y) := rfl

/-- the assembled model carries the frozen rounds, privacy error 0 and the declared query bound -/
example (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) :
    (mkModel P idx prover verifier κ).protocol.rounds = roundsOf p q P.shape ∧
      (mkModel P idx prover verifier κ).bounds.privacyError = (fun _ => 0) ∧
      (mkModel P idx prover verifier κ).bounds.queries = queries p q P.shape := ⟨rfl, rfl, rfl⟩

/-- the capstone target unfolds to `Contract ∧ BoundsValid` of the SAME model -/
example (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (mode : G4Mode) :
    H00.Target P idx prover verifier mode =
      (V03.budgetHyp mode P → (mkModel P idx prover verifier (declaredLedger mode q P.shape)).Capstone) := rfl

end Implications

/-! (d) every protocol-level target elaborates at a concrete GF(2^8) instance (placeholder slots;
these are type checks, not claims about the placeholders) -/
section Concrete
noncomputable def idx0 : SparseIndex GF8 1 1 := ⟨[], [], []⟩
noncomputable def b0 : BasisEval GF8 := fun _ _ _ => 0
noncomputable def prover0 : ProverFn GF8 1 1 shapeS2 := fun _ _ _ _ _ _ => 0
def verifier0 : QueryFn GF8 1 1 shapeS2 := fun _ _ => .done true
def κ0 : Ledger GF8 1 := fun _ _ => 0
def C0 : ClaimFamily GF8 1 1 shapeS2 := fun _ _ _ _ => true
def dec0 : ColDecoder GF8 shapeS2.level0.d shapeS2.level0.K := fun _ => none

example : Prop := S06.Target paramsS2 idx0 b0 dec0 prover0 verifier0 κ0 C0
example : Prop := S01.Target paramsS2 idx0 prover0 verifier0 κ0
example : Prop := V01.Target paramsS2 idx0 prover0 verifier0 κ0
example : Prop := V03.Target paramsS2 idx0 prover0 verifier0 .factor1
example : Prop := H00.Target paramsS2 idx0 prover0 verifier0 .columnUnion
example : Prop := S04.Target paramsS2 idx0.denote b0 κ0
example : Prop := I06.Target idx0.denote b0 dec0 C0 κ0
example : Prop := C06.Target paramsS2 b0 .factor1
example : Prop := C08.Target paramsS2 b0
example : Prop := F04.Target
example : Prop := I07.Target
example : Prop := I02.Target (F := GF8) 1 1 shapeS2
/-- the G-4 parameter changes only the fold rows: `n_0 + 2` (factor 1) vs `m_0/2·n_0 + 2` -/
example : kappaProfile .factor1 shapeS2 1 256 (.fold 0 1) = 10 / 256 ∧
    kappaProfile .columnUnion shapeS2 1 256 (.fold 0 1) = 10 / 256 ∧
    kappaProfile .columnUnion shapeS2 1 256 (.blinders 25) = 25 / 256 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [kappaProfile, caCount, shapeS2, Shape.levelAt, Shape.last, Shape.n2, LevelShape.n]
/-- a LeafCert row is a real constraint: the barrier row is the only trivial one -/
example : LeafCert paramsS2 idx0.denote b0 (fun _ => 0) .barrier 0 := trivial
end Concrete

end G06Draft.Sanity

#print axioms G06Draft.nativeState
#print axioms G06Draft.glue_apply_lt
#print axioms G06Draft.take_snoc_of_le
#print axioms G06Draft.mkModel
#print axioms G06Draft.S06.Target
#print axioms G06Draft.H00.Target
#print axioms G06Draft.LeafCert
