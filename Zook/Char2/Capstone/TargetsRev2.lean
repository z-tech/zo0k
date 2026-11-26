import Zook.Char2.Capstone.InterfacesRev2
import Zook.Char2.Capstone.Field
import Zook.Char2.Capstone.Work.I01
import Zook.Char2.Capstone.Work.M00
import Zook.Char2.Capstone.Work.F07
import Upstreaming.NovelBasisFFT
import Upstreaming.NovelBasisRank
import ArkLib.Data.CodingTheory.ReedSolomon

/-!
# G06 DRAFT (against Interfaces REVISION 2, code-generic) — typed leaf targets for `B^sm[Σ]`

Scratch file under `evidence/G06_draft/`; imports the rev-2 interface draft compiled to an olean
(see COMMANDS.txt: `lean -o …/G06Rev2/InterfacesRev2.olean`, then `LEAN_PATH+=…`).
GENERIC targets are stated against the abstract code record (`CodeFam`, `LevelCode`, `CodeHyps`);
the novel-basis RS code is an INSTANCE (namespace `RS`) that discharges U/INJ/CA/PAD.
Proposed final home: `Zook.Char2/Capstone/Interfaces/Bsm/Targets*.lean`, namespace `Zook.Char2.Bsm.T`.
Here: namespace `G06Draft`.

Statements only. Every target is a `def … : Prop` (or a typed slot `abbrev`). There is no
`sorry`, no `axiom`, no `theorem … := by sorry`. The only proof terms in this file are
(a) VERBATIM copies of Lean-checked G04_final scratch code that a *definition* needs
    (`nativeState`'s structural fields), and
(b) sanity `example`s at the end (type-correctness, non-vacuity), and
(c) rev 3: the one-line transport lemma `P00.get_zero_eq_level0` used by the definition `P00.pads0`.

Imports: the rev-2 interface draft (Review + Mathlib + Upstreaming.NovelBasis), integrated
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
* Characteristic two (rev 3, REVIEW D5): a section `variable [CharP F 2]` is DROPPED by Lean from
  every `def` whose body does not use it. Every char-2 target therefore carries an EXPLICIT
  `[CharP F 2]` binder (or takes `P : Params`, whose type carries it). Regression check: re-run
  `evidence/G06_review/lean/SigDump.lean`.

Revision 3 (2026-11-20; change log `evidence/G06/REV3_CHANGELOG.md`) applies
`evidence/G06_review/REVIEW.md` §4: D1 (H04 over RSParams slot families), D2 (I04 premises),
D3 (S06/I06 `C07.DC`), D4 (V04 = exhibited profiles + explicit admissible-N), D5 (explicit
`[CharP F 2]`), and the P00 pins (non-blocking). The non-blocking restatement of
I05/I06/S05/P02/P03/P04/M07 over `P : Params` is NOT applied: integrated frozen checks
(`evidence/R00/FrozenCheck.lean`, `evidence/M02/FrozenCheck.lean`) instantiate them with free
`cs`/`b`/`sh`; they carry an explicit `[CharP F 2]` instead.

Revision 5 (2026-11-20; change log `evidence/G06/REV5_CHANGELOG.md`): shape admissibility
`Adm p q sh` (the clause `P.adm` gives H00/S01) is an explicit premise of `P02.Target`,
`P03.Target`, `P04.Target` and `M05.unif` (hence `M05.Target`), which are false without it
(`Work/P03.lean` `p03_target_false`/`p02_target_false`; paper counterexamples for P04/M05 in the
change log). `M07.Target` is false for the same reasons but is NOT edited: the integrated
`evidence/M03/FrozenCheck.lean` pins its unfolding by `rfl` (coordinator decision pending).
-/

open IOPContract
open Zook.Char2.Bsm2
open scoped BigOperators

namespace G06R2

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
    {cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q}
    (model : Zook.Char2.Capstone.Generic.Candidate F cs) (C : Type) [Fintype C]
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
abbrev ColDecoder (n : ℕ+) (K : ℕ) : Type := (Fin n → F) → Option (Fin K → F)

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
instance satDecidable (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
    (w : Fin q → F) : Decidable (cs.Sat x w) := by
  unfold Zook.R1CS.Sat; infer_instance

/-- FROZEN assembly of the named model (P05's stable name must unfold to this). Data only:
`bounds.privacyError = 0`, `bounds.queries = Interfaces.queries`, budgets from `Params`. -/
def mkModel [CharP F 2] (P : Params F p q) (idx : SparseIndex F p q)
    (prover : ProverFn F p q P.shape) (verifier : QueryFn F p q P.shape) (κ : Ledger F p) :
    Zook.Char2.Capstone.Generic.Candidate F idx.denote where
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
def DB {sh : Shape} (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K) :
    (Fin p → F) → ProofString (fun _ => F) (len p q sh) 1 → (Fin q → F) :=
  fun _ s => extractCore decCol (enc b sh.level0.n sh.level0.K)
    (sh.level0.n - sh.level0.rad) (wpart sh.level0 q) 0 (firstWordOf s)

/-- `E_B` (G04-D2) for the assembled IOP. -/
def EB {sh : Shape} (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K)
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
def asSwitch : (k : RoundKind) → k.Chal F → Option (Σ (t : ℕ) (n : ℕ+), QueryTuple t n × (Fin t → F))
  | .switch _ _ t n, c => some ⟨t, n, c⟩
  | _, _ => none

/-- `(Q_{S−1}, S2)` -/
def asTerminal : (k : RoundKind) → k.Chal F →
    Option (Σ (t : ℕ) (n : ℕ+) (t2 : ℕ) (n2 : ℕ+), QueryTuple t n × QueryTuple t2 n2)
  | .terminal _ t n t2 n2, c => some ⟨t, n, t2, n2, c⟩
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


/-! ## 5. Code vocabulary (rev 2): the abstract record `LevelCode` with U/INJ/CA/PAD, and the
CA counts carried by the ledger (G-4 lives here, as a PARAMETER) -/

/-- CA counts: `ca l w` = the correlated-agreement count of level code `l` at width `w`;
the γ round also needs `ca2` for `W2` (width 1). Never interface data. -/
abbrev CACounts : Type := LevelShape → ℕ → ℕ

section CodeHypsSec
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- pad-free view of a code of length `n`, dimension `K`, radius `rad` (for U/CA statements) -/
def codeAt (cf : CodeFam F) (n : ℕ+) (K rad : ℕ) : LevelCode F := ⟨n, K, cf n K, 0, 0, rad⟩

/-- **The code hypotheses at a shape** (each one an explicit premise of the generic capstone
H00; producers in the RS instance: INJ `RS.C01`, U `RS.C02`, CA `RS.C03`, PAD `RS.C08`).
CA at every fold width `m_s/2^j` (`j = 1..μ_s`) and at width 1 for the two γ codes. -/
def CodeHyps (cf : CodeFam F) (sh : Shape) (ca : CACounts) (ca2 : ℕ) : Prop :=
  (∀ l ∈ sh.levels, (levelCode cf l).Inj ∧ (levelCode cf l).U ∧ (levelCode cf l).PAD ∧
      ∀ j, j < l.μ → (levelCode cf l).CA (2 ^ (l.μ - (j + 1))) (ca l (2 ^ (l.μ - (j + 1))))) ∧
    (levelCode cf sh.last).CA 1 (ca sh.last 1) ∧
    (auxCode cf sh).Inj ∧ (auxCode cf sh).U ∧ (auxCode cf sh).PAD ∧ (auxCode cf sh).CA 1 ca2

/-- PAD at every level code and at `W2` (the privacy premises; RS producer `RS.C08`) -/
def PADHyps (cf : CodeFam F) (sh : Shape) : Prop :=
  (∀ l ∈ sh.levels, (levelCode cf l).PAD) ∧ (auxCode cf sh).PAD

/-- U at every level code and at `W2` (claim-level completeness premises; RS producer `RS.C02`) -/
def UHyps (cf : CodeFam F) (sh : Shape) : Prop :=
  (∀ l ∈ sh.levels, (levelCode cf l).U) ∧ (auxCode cf sh).U

end CodeHypsSec

/-- O1 normalizers (RS instance only) -/
def Normalizers {F : Type} [Field F] (β : ℕ → F) (e : ℕ) : Prop :=
  ∀ j < e, (LinearCodes.NovelBasis.Wpoly β j).eval (β j) ≠ 0

/-- G-4 for the RS INSTANCE: `factor1` (ArkLib `mcaError_interleaved_eq`) or `columnUnion` -/
inductive G4Mode where
  | factor1
  | columnUnion
  deriving DecidableEq, Repr

def caCount : G4Mode → ℕ → ℕ → ℕ
  | .factor1, n, _ => n
  | .columnUnion, n, w => w * n

/-- RS-instance CA counts (`ε_s = n_s/|F|` at factor 1) -/
def caOf (mode : G4Mode) : CACounts := fun l w => caCount mode l.n w

/-! ## 6. Leaf definitions: front end (consumed by R01–R09, M01, P02, S02) -/

section FrontLeaf
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ}
open Zook.Char2.Capstone.R1CSIndex Matrix

/-- bits of a cube point as field elements (LSB-first cube, F03 `cubeIndex`) -/
def bitsF {ℓ : ℕ} (b : Fin ℓ → Fin 2) : Fin ℓ → F := fun i => ((b i : ℕ) : F)

/-- `eq(τ, X) = ∏ (τ_i X_i + (1−τ_i)(1−X_i))` -/
def eqPoly {ℓ : ℕ} (τ X : Fin ℓ → F) : F := ∏ i, (τ i * X i + (1 - τ i) * (1 - X i))

/-- multilinear extension of a cube table, as a function -/
def mleEval {ℓ : ℕ} (T : (Fin ℓ → Fin 2) → F) (X : Fin ℓ → F) : F :=
  ∑ b, T b * eqPoly (bitsF b) X

/-- cube table of `M·z` for the padded instance with public `x` and witness `w` (F03 layout) -/
def rowTable (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F)
    (M : R1CS.MatrixIdx) : (Fin (ell p q) → Fin 2) → F :=
  fun b => (pow2Matrices cs M *ᵥ R1CS.𝕫 (pow2Statement (q := q) x) (pow2Witness (p := p) w))
    (cubeIndex b)

/-- public row-combination vector `r_M^w(α)` on witness coordinates (SPEC §4) -/
def rW (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (M : R1CS.MatrixIdx)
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

variable (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (pub : FrontPub F p (ell p q))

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
def DClaim (b : CodeFam F) (l : LevelShape) (j r : ℕ) (O : Fin l.n → Fin (2 ^ r) → F)
    (k : Fin (2 ^ r) → Fin l.K → F) (M : Fin (2 * l.μ) → F) (θs : List F) (c' run : F) : Prop :=
  ∃ v, Close b l.n l.K (2 ^ r) l.rad v O ∧ PS l.μ j r l.K v k M θs c' = run

/-- one fold of `2^(r+1)` columns to `2^r` (top bit), via the frozen `foldOnce` -/
def foldCols {V : Type} [Add V] [SMul F V] (θ : F) {r : ℕ} (cols : Fin (2 ^ (r + 1)) → V) :
    Fin (2 ^ r) → V :=
  foldOnce θ (fun i => cols (Fin.cast (pow_succ' 2 r).symm i))

/-- `σ2^{(s+1)} = (∏θ)·σ2^{(s)} + coeff(M_s(θ))` on the `M_s` cells at offset `off = κ2 + maskOffset s` -/
def sigma2Next {K2 : ℕ} (off μ : ℕ) (σ2 : Fin K2 → F) (θ : Fin μ → F) : Fin K2 → F :=
  fun i => (∏ j, θ j) * σ2 i +
    if h : off ≤ i.val ∧ i.val < off + 2 * μ then maskCoeff μ θ ⟨i.val - off, by omega⟩ else 0

/-- switch kernel: LAY-DP image of `k' + Σ_u ζ_u·Bas_s(Q_u)`, ZERO fresh pads (INV-4) -/
def switchKernel (b : CodeFam F) (l l' : LevelShape) (k' : Fin l.K → F) {t : ℕ}
    (Q : QueryTuple t l.n) (ζ : Fin t → F) : Fin l'.m → Fin l'.K → F :=
  placeNext l l' (fun i => k' i + ∑ u, ζ u * Bas b l.n l.K (Q u) i) (fun _ _ => 0)

/-- stage-end claim `D_{s,μ_s}` (single column; `c = ⟨D2, σ2^{(s+1)}⟩`) -/
def StageEnd (b : CodeFam F) (l : LevelShape) (Fs : Fin l.n → F) (k' : Fin l.K → F)
    (c run : F) : Prop :=
  ∃ v : Fin l.K → F, Close b l.n l.K 1 l.rad (fun _ => v) (fun x _ => Fs x) ∧
    (∑ i, v i * k' i) + c = run

/-- padded switch claim `D_{s+1,0}` in its SM1-simplified form (SPEC §8.2) -/
def SwitchAfter (b : CodeFam F) (l l' : LevelShape) (Onext : Fin l'.n → Fin l'.m → F)
    (k' : Fin l.K → F) (c run : F) (Fs : Fin l.n → F) {t : ℕ} (Q : QueryTuple t l.n)
    (ζ : Fin t → F) : Prop :=
  ∃ V, Close b l'.n l'.K l'.m l'.rad V Onext ∧
    (∑ c₀, ∑ i, V c₀ i * switchKernel b l l' k' Q ζ c₀ i) + c = run + ∑ u, ζ u * Fs (Q u)

/-- N6′ premise `D` (the claim before `γ`, both decodings explicit) -/
def GammaPre (b : CodeFam F) (la : LevelShape) (n2 : ℕ+) (K2 rad2 : ℕ) (Fw : Fin la.n → F)
    (W2 : Fin n2 → F) (k' : Fin la.K → F) (σ2 : Fin K2 → F) (run : F) : Prop :=
  ∃ (va : Fin la.K → F) (v2 : Fin K2 → F),
    Close b la.n la.K 1 la.rad (fun _ => va) (fun x _ => Fw x) ∧
    Close b n2 K2 1 rad2 (fun _ => v2) (fun x _ => W2 x) ∧ (∑ i, va i * k' i) + (∑ i, v2 i * σ2 i) = run

/-- `C_γ` (SPEC §8.2) -/
def CGamma (b : CodeFam F) (la : LevelShape) (n2 : ℕ+) (K2 rad2 : ℕ) (Ga Fw : Fin la.n → F)
    (G2 W2 : Fin n2 → F) (k' : Fin la.K → F) (σ2 : Fin K2 → F) (μ' γ run : F) : Prop :=
  ∃ (va : Fin la.K → F) (v2 : Fin K2 → F),
    Close b la.n la.K 1 la.rad (fun _ => va) (fun x _ => Ga x + γ * Fw x) ∧
    Close b n2 K2 1 rad2 (fun _ => v2) (fun x _ => G2 x + γ * W2 x) ∧
    (∑ i, va i * k' i) + (∑ i, v2 i * σ2 i) = μ' + γ * run

/-- the verifier's terminal checks (SPEC §7.2), spot checks via `enc` (`⟨u, Bas(x)⟩ = enc u x`) -/
def TermChecks (b : CodeFam F) (la : LevelShape) (n2 : ℕ+) (K2 : ℕ) (Ga Fw : Fin la.n → F)
    (G2 W2 : Fin n2 → F) (k' : Fin la.K → F) (σ2 : Fin K2 → F) (μ' γ run : F)
    (ua : Fin la.K → F) (u2 : Fin K2 → F) {t t2 : ℕ} (Q : QueryTuple t la.n)
    (S2 : QueryTuple t2 n2) : Prop :=
  TermStmt.Check (⟨k', σ2, run, μ', γ⟩ : TermStmt F la.K K2) ⟨ua, u2⟩ ∧
    (∀ i, enc b la.n la.K ua (Q i) = Ga (Q i) + γ * Fw (Q i)) ∧
    (∀ i, enc b n2 K2 u2 (S2 i) = G2 (S2 i) + γ * W2 (S2 i))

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

/-! ## 8. Ledger reference formulas (declared by V02.decl; CA counts `ca, ca2` are a PARAMETER) -/

section LedgerRef

/-- SPEC §8.3 PROFILE column (contract-facing), per round kind, for CA counts `ca`, `ca2`. -/
def kappaProfile (ca : CACounts) (ca2 : ℕ) (sh : Shape) (ℓ cardF : ℕ) : RoundKind → ℚ
  | .commitW1 _ _ => (ℓ : ℚ) / cardF
  | .maskSum => 1 / cardF
  | .front _ => 3 / cardF
  | .commitW2 _ => 2 / cardF
  | .gadget => 2 / cardF
  | .fold s j => ((ca (sh.levelAt s) (2 ^ ((sh.levelAt s).μ - j)) : ℚ) + 2) / cardF
  | .switch s _ _ _ => (1 - (sh.levelAt s).δ) ^ (sh.levelAt s).t + 1 / cardF
  | .blinders _ => ((ca sh.last 1 + ca2 + 1 : ℕ) : ℚ) / cardF
  | .terminal _ _ _ _ _ => max ((1 - sh.last.δ) ^ sh.last.t) ((1 - sh.δ2) ^ sh.aux.t2)
  | .barrier => 0

/-- agreement bound `A = n − rad − 1` -/
def agreeA (n rad : ℕ) : ℕ := n - rad - 1

/-- SPEC §8.3 PROVED (case-split) column. -/
def kappaCaseSplit (ca : CACounts) (ca2 : ℕ) (sh : Shape) (ℓ cardF : ℕ) : RoundKind → ℚ
  | .commitW1 _ _ => (ℓ : ℚ) / cardF
  | .maskSum => 1 / cardF
  | .front _ => 3 / cardF
  | .commitW2 _ => 2 / cardF
  | .gadget => 2 / cardF
  | .fold s j => (max (ca (sh.levelAt s) (2 ^ ((sh.levelAt s).μ - j))) 2 : ℕ) / (cardF : ℚ)
  | .switch s _ _ _ =>
      ((agreeA (sh.levelAt s).n (sh.levelAt s).rad : ℚ) / ((sh.levelAt s).n : ℕ)) ^ (sh.levelAt s).t *
        (1 - 1 / cardF) + 1 / cardF
  | .blinders _ => (max (max (ca sh.last 1) ca2) 1 : ℕ) / (cardF : ℚ)
  | .terminal _ _ _ _ _ =>
      max (((agreeA sh.last.n sh.last.rad : ℚ) / (sh.last.n : ℕ)) ^ sh.last.t)
        (((agreeA sh.aux.n2 sh.aux.rad2 : ℚ) / (sh.aux.n2 : ℕ)) ^ sh.aux.t2)
  | .barrier => 0

/-- the declared ledger as a Review error function (statement-independent rows) -/
def declaredLedger {F : Type} [Fintype F] {p : ℕ} (ca : CACounts) (ca2 : ℕ) (q : ℕ) (sh : Shape) :
    ℕ → (Fin p → F) → ℚ :=
  fun r _ => kappaProfile ca ca2 sh (ell p q) (Fintype.card F) (roundKind (ell p q) sh r)

end LedgerRef

/-! # 9. PER-CARD TARGETS
Each `namespace <ID>` holds that card's exact targets. `Target` is the card's closure statement;
other defs are its indexed children. Hypotheses name their producer in the docstring. -/

section CardTargets
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-! ## F04 — code-free side conditions (from rev-2 `Params`; RS-specific ones: `RS.F04`) -/
namespace F04

/-- F04.1 (indexed by level `s`) -/
def level (P : Params F p q) (s : Fin P.shape.levels.length) : Prop :=
  let l := P.shape.levels.get s
  l.K ≤ l.n ∧ l.rad < l.n ∧ 1 ≤ l.t ∧ l.t ≤ l.κ ∧ 1 ≤ l.body ∧ agreeA l.n l.rad + l.rad + 1 = l.n

/-- F04.2 `W2` -/
def aux (P : Params F p q) : Prop :=
  P.shape.K2 ≤ P.shape.aux.n2 ∧ P.shape.aux.rad2 < P.shape.aux.n2 ∧ 1 ≤ P.shape.aux.t2 ∧
    P.shape.aux.t2 ≤ P.shape.aux.κ2 ∧ P.shape.aux.κ2 + 4 ≤ P.shape.K2

/-- F04.3 level-0 capacity (feeds `wpart`, `msgCell_placeLevel0`, `C09.pair0`) -/
def level0 (P : Params F p q) : Prop :=
  q ≤ P.shape.level0.m * (P.shape.level0.body + P.shape.level0.carried) ∧
    N1 p q ≤ P.shape.level0.m * (P.shape.level0.body + P.shape.level0.carried) ∧
    0 < P.shape.level0.body

/-- F04.4 LAY-DP step `(s, s+1)` -/
def step (P : Params F p q) (s : Fin P.shape.levels.length) (h : s.val + 1 < P.shape.levels.length) :
    Prop :=
  StepAdm (P.shape.levels.get s) (P.shape.levels.get ⟨s.val + 1, h⟩)

/-- F04.5 extractor radius relation (G04 `hrad`) -/
def radDC (P : Params F p q) : Prop :=
  (P.shape.level0.n : ℕ) ≤ (P.shape.level0.n - P.shape.level0.rad) + P.shape.level0.rad

def Target : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (p q : ℕ) (P : Params F p q),
    (∀ s, level P s) ∧ aux P ∧ level0 P ∧ (∀ s h, step P s h) ∧ radDC P

end F04

/-! ## C02 (generic part) — consequences of U for ANY code (z-lean-able) -/
namespace C02

/-- C02.g1 the record's `Close` is the interface `Close` (definitional bridge) -/
def closeBridge : Prop :=
  ∀ (cf : CodeFam F) (l : LevelShape) (w : ℕ) (v : Fin w → Fin l.K → F) (y : Fin l.n → Fin w → F),
    (levelCode cf l).Close w v y ↔ Close cf l.n l.K w l.rad v y

/-- C02.g2 U ⇒ uniqueness of the close message at every width -/
def unique : Prop :=
  ∀ (L : LevelCode F), L.U → ∀ (w : ℕ) (v v' : Fin w → Fin L.K → F) y,
    L.Close w v y → L.Close w v' y → v = v'

/-- C02.g3 U ⇒ the analysis decoder returns the close message / `none` means far -/
def decSpecOfU : Prop :=
  ∀ (cf : CodeFam F) (n : ℕ+) (K rad : ℕ), (codeAt cf n K rad).U → ∀ (m : ℕ) y,
    (∀ v, Close cf n K m rad v y → decSpec cf n K m rad y = some v) ∧
    (decSpec cf n K m rad y = none → ∀ v, ¬ Close cf n K m rad v y)

/-- C02.g4 U ⇒ INJ (so INJ is never an extra assumption when U holds) -/
def injOfU : Prop := ∀ (L : LevelCode F), L.U → L.Inj

def Target : Prop :=
  closeBridge (F := F) ∧ unique (F := F) ∧ decSpecOfU (F := F) ∧ injOfU (F := F)

end C02

/-! ## C04 — query sampling law (with replacement, INV-6), any length `n` -/
namespace C04

def queryLaw : Prop :=
  ∀ (t : ℕ) (n : ℕ+) (D : Finset (Fin n)),
    prob (fun Q : QueryTuple t n => decide (∀ i, Q i ∈ D)) = ((D.card : ℚ) / (n : ℕ)) ^ t

def zetaLaw (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∀ (t : ℕ) (n : ℕ+) (a : F) (r : Fin n → F) (A : ℕ),
    (Finset.univ.filter fun x => r x = 0).card ≤ A →
      prob (fun ω : QueryTuple t n × (Fin t → F) => decide (a + ∑ i, ω.2 i * r (ω.1 i) = 0)) ≤
        ((A : ℚ) / (n : ℕ)) ^ t * (1 - 1 / (Fintype.card F : ℚ)) + 1 / (Fintype.card F : ℚ)

def termCoord : Prop :=
  ∀ (t : ℕ) (n : ℕ+) (t2 : ℕ) (n2 : ℕ+) (D : Finset (Fin n)) (D2 : Finset (Fin n2)),
    prob (fun ω : QueryTuple t n × QueryTuple t2 n2 => decide (∀ i, ω.1 i ∈ D)) =
        ((D.card : ℚ) / (n : ℕ)) ^ t ∧
      prob (fun ω : QueryTuple t n × QueryTuple t2 n2 => decide (∀ i, ω.2 i ∈ D2)) =
        ((D2.card : ℚ) / (n2 : ℕ)) ^ t2

def Target (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop := queryLaw ∧ zetaLaw F ∧ termCoord

end C04

/-! ## C05 — deterministic code-response inclusions, ANY code (hyps: U where stated) -/
namespace C05

def lo {r n : ℕ} (O : Fin n → Fin (2 ^ (r + 1)) → F) : Fin n → Fin (2 ^ r) → F :=
  fun x c => O x (Fin.cast (pow_succ' 2 r).symm ⟨c.val, by have := c.isLt; omega⟩)
def hi {r n : ℕ} (O : Fin n → Fin (2 ^ (r + 1)) → F) : Fin n → Fin (2 ^ r) → F :=
  fun x c => O x (Fin.cast (pow_succ' 2 r).symm ⟨c.val + 2 ^ r, by have := c.isLt; omega⟩)

/-- C05.1 fold far case (no hypothesis) -/
def foldFar (b : CodeFam F) : Prop :=
  ∀ (l : LevelShape) (r : ℕ) (O : Fin l.n → Fin (2 ^ (r + 1)) → F),
    (¬ ∃ V, Close b l.n l.K (2 ^ (r + 1)) l.rad V O) →
      ¬ (levelCode b l).JointlyClose (2 ^ r) (lo O) (fun x c => lo O x c + hi O x c)

/-- C05.2 (F1) fold close case (no hypothesis) -/
def foldClose (b : CodeFam F) : Prop :=
  ∀ (l : LevelShape) (r : ℕ) (V : Fin (2 ^ (r + 1)) → Fin l.K → F) (O : Fin l.n → Fin (2 ^ (r + 1)) → F)
    (θ : F), Close b l.n l.K (2 ^ (r + 1)) l.rad V O →
      Close b l.n l.K (2 ^ r) l.rad (foldCols θ V) (fun x => foldCols θ (O x))

omit [CharP F 2] in
/-- C05.3 SW reduction (hyps: StepAdm (F04), U of the NEXT level code (CodeHyps), C09.pairNext;
characteristic two: the RHS is the char-2 rewrite of `SwitchAfter`, rev 3 D5) -/
def switchIff [CharP F 2] (b : CodeFam F) : Prop :=
  ∀ (l l' : LevelShape), StepAdm l l' → (levelCode b l').U →
    ∀ (Onext : Fin l'.n → Fin l'.m → F) (V : Fin l'.m → Fin l'.K → F),
      decSpec b l'.n l'.K l'.m l'.rad Onext = some V →
      ∀ (k' : Fin l.K → F) (c run : F) (Fs : Fin l.n → F) (t : ℕ) (Q : QueryTuple t l.n) (ζ : Fin t → F),
        SwitchAfter b l l' Onext k' c run Fs Q ζ ↔
          (∑ i : Fin l.K, msgCell l' V i * k' i) + c + run +
            ∑ u, ζ u * (enc b l.n l.K (fun i : Fin l.K => msgCell l' V i) (Q u) + Fs (Q u)) = 0

/-- C05.4 far next oracle ⇒ switch claim false (hyp: U of the next level) -/
def switchNone (b : CodeFam F) : Prop :=
  ∀ (l l' : LevelShape), (levelCode b l').U →
    ∀ (Onext : Fin l'.n → Fin l'.m → F), decSpec b l'.n l'.K l'.m l'.rad Onext = none →
      ∀ k' c run Fs t (Q : QueryTuple t l.n) (ζ : Fin t → F), ¬ SwitchAfter b l l' Onext k' c run Fs Q ζ

open Classical in
/-- C05.5 N6′ both-close root (hyps: U of both γ codes) -/
def gammaRoot (b : CodeFam F) : Prop :=
  ∀ (la : LevelShape) (n2 : ℕ+) (K2 rad2 : ℕ), (levelCode b la).U → (codeAt b n2 K2 rad2).U →
    ∀ (Ga Fw : Fin la.n → F) (G2 W2 : Fin n2 → F) (k' : Fin la.K → F) (σ2 : Fin K2 → F) (μ' run : F),
      ¬ GammaPre b la n2 K2 rad2 Fw W2 k' σ2 run →
      (levelCode b la).JointlyClose 1 (fun x _ => Ga x) (fun x _ => Fw x) →
      (codeAt b n2 K2 rad2).JointlyClose 1 (fun x _ => G2 x) (fun x _ => W2 x) →
        (Finset.univ.filter fun γ => CGamma b la n2 K2 rad2 Ga Fw G2 W2 k' σ2 μ' γ run).card ≤ 1

/-- C05.6 TERM inclusion (no hypothesis) -/
def termIncl (b : CodeFam F) : Prop :=
  ∀ (la : LevelShape) (n2 : ℕ+) (K2 rad2 : ℕ) (Ga Fw : Fin la.n → F) (G2 W2 : Fin n2 → F)
    (k' : Fin la.K → F) (σ2 : Fin K2 → F) (μ' γ run : F) (ua : Fin la.K → F) (u2 : Fin K2 → F),
    ¬ CGamma b la n2 K2 rad2 Ga Fw G2 W2 k' σ2 μ' γ run →
    TermStmt.Check (⟨k', σ2, run, μ', γ⟩ : TermStmt F la.K K2) ⟨ua, u2⟩ →
      (agreeRows b la.n la.K 1 (fun _ => ua) (fun x _ => Ga x + γ * Fw x)).card + la.rad < la.n ∨
      (agreeRows b n2 K2 1 (fun _ => u2) (fun x _ => G2 x + γ * W2 x)).card + rad2 < n2

omit [CharP F 2] in
def Target [CharP F 2] (b : CodeFam F) : Prop :=
  foldFar b ∧ foldClose b ∧ switchIff b ∧ switchNone b ∧ gammaRoot b ∧ termIncl b

end C05

/-! ## C06 — per-phase leaf bounds for ANY code; every code premise explicit -/
namespace C06

omit [CharP F 2] in
open Classical in
/-- C06.fold(l, j, r): Theorem F^sm. Hyps: `(levelCode b l).U` and `.CA (2^r) e` (CodeHyps),
C05.1/2, R06.foldRoot, R05.fold. Characteristic two (char-2 compression of `foldStep`; rev 3 D5). -/
def fold [CharP F 2] (b : CodeFam F) (l : LevelShape) (j r e : ℕ) : Prop :=
  j + 1 + r = l.μ → (levelCode b l).U → (levelCode b l).CA (2 ^ r) e →
  ∀ (O : Fin l.n → Fin (2 ^ (r + 1)) → F) (k : Fin (2 ^ (r + 1)) → Fin l.K → F)
    (M : Fin (2 * l.μ) → F) (θs : List F) (c' run : F) (msg : FoldMsg F), θs.length = j →
    ¬ DClaim b l j (r + 1) O k M θs c' run →
      (Finset.univ.filter fun θ : F =>
        DClaim b l (j + 1) r (fun x => foldCols θ (O x)) (foldCols θ k) M (θs ++ [θ]) c'
          (foldStep run msg θ)).card ≤ max e 2

open Classical in
/-- C06.switch(l, l'): Theorem SW with pads. Hyps: `(levelCode b l').U`, C05.3/4, C04.2. -/
def switch (b : CodeFam F) (l l' : LevelShape) : Prop :=
  StepAdm l l' → (levelCode b l').U →
  ∀ (Onext : Fin l'.n → Fin l'.m → F) (Fs : Fin l.n → F) (k' : Fin l.K → F) (c run : F),
    ¬ StageEnd b l Fs k' c run →
      prob (fun ω : QueryTuple l.t l.n × (Fin l.t → F) =>
          decide (SwitchAfter b l l' Onext k' c run Fs ω.1 ω.2)) ≤
        ((agreeA l.n l.rad : ℚ) / (l.n : ℕ)) ^ l.t * (1 - 1 / (Fintype.card F : ℚ)) + 1 / (Fintype.card F : ℚ)

open Classical in
/-- C06.gamma: Lemma N6′. Hyps: U and CA(width 1, counts `ea`, `eb`) of both γ codes, C05.5. -/
def gamma (b : CodeFam F) (la : LevelShape) (n2 : ℕ+) (K2 rad2 ea eb : ℕ) : Prop :=
  (levelCode b la).U → (codeAt b n2 K2 rad2).U → (levelCode b la).CA 1 ea → (codeAt b n2 K2 rad2).CA 1 eb →
  ∀ (Ga Fw : Fin la.n → F) (G2 W2 : Fin n2 → F) (k' : Fin la.K → F) (σ2 : Fin K2 → F) (μ' run : F),
    ¬ GammaPre b la n2 K2 rad2 Fw W2 k' σ2 run →
      (Finset.univ.filter fun γ => CGamma b la n2 K2 rad2 Ga Fw G2 W2 k' σ2 μ' γ run).card ≤
        max (max ea eb) 1

open Classical in
/-- C06.term: TERM (no code hypothesis; C05.6, C04.3) -/
def term (b : CodeFam F) (la : LevelShape) (n2 : ℕ+) (K2 rad2 t2 : ℕ) : Prop :=
  ∀ (Ga Fw : Fin la.n → F) (G2 W2 : Fin n2 → F) (k' : Fin la.K → F) (σ2 : Fin K2 → F)
    (μ' γ run : F) (ua : Fin la.K → F) (u2 : Fin K2 → F),
    ¬ CGamma b la n2 K2 rad2 Ga Fw G2 W2 k' σ2 μ' γ run →
      prob (fun ω : QueryTuple la.t la.n × QueryTuple t2 n2 =>
          decide (TermChecks b la n2 K2 Ga Fw G2 W2 k' σ2 μ' γ run ua u2 ω.1 ω.2)) ≤
        max (((agreeA la.n la.rad : ℚ) / (la.n : ℕ)) ^ la.t) (((agreeA n2 rad2 : ℚ) / (n2 : ℕ)) ^ t2)

omit [CharP F 2] in
/-- C06 closure at a shape, for ANY code family and CA counts -/
def Target [CharP F 2] (sh : Shape) (b : CodeFam F) (ca : CACounts) (ca2 : ℕ) : Prop :=
  (∀ (s : Fin sh.levels.length) (j : ℕ), j < (sh.levels.get s).μ →
      let l := sh.levels.get s
      fold b l j (l.μ - j - 1) (ca l (2 ^ (l.μ - j - 1)))) ∧
  (∀ (s : Fin sh.levels.length) (h : s.val + 1 < sh.levels.length),
      switch b (sh.levels.get s) (sh.levels.get ⟨s.val + 1, h⟩)) ∧
  gamma b sh.last sh.aux.n2 sh.K2 sh.aux.rad2 (ca sh.last 1) ca2 ∧
  term b sh.last sh.aux.n2 sh.K2 sh.aux.rad2 sh.aux.t2

end C06

/-! ## C07 — explicit column decoder for ANY code (D-4 OUT: completeness, not computability) -/
namespace C07

/-- C07.1 decoder completeness (DC) at radius `e` (G04 `hDC`) -/
def DC (b : CodeFam F) (n : ℕ+) (K e : ℕ) (decCol : ColDecoder F n K) : Prop :=
  ∀ (v : Fin K → F) (z : Fin n → F), colDist (enc b n K) v z ≤ e → decCol z = some v

def Target (P : Params F p q) (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) : Prop :=
  DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol

end C07

/-! ## C08 (generic part) — PAD ⇒ source-independent JOINT law (any code; M05 consumes) -/
namespace C08

/-- pad image of all `m` columns of level `l` at rows `rows` (pads at `B + j`, LAY-DP) -/
def padRows (b : CodeFam F) (l : LevelShape) {r : ℕ} (rows : Fin r → Fin l.n) :
    (Fin l.m → Fin l.κ → F) → Fin r → Fin l.m → F :=
  fun pads i c => ∑ j, pads c j * (levelCode b l).genAt (rows i) (l.body + j)

/-- C08.g1 PAD (per column, distinct rows) ⇒ the raw tuple's joint law is source-independent,
jointly in all columns, repeats allowed -/
def rawOfPAD (b : CodeFam F) : Prop :=
  ∀ (l : LevelShape), (levelCode b l).PAD →
    ∀ (t : ℕ) (Q : QueryTuple t l.n), (Finset.univ.image Q).card ≤ l.κ →
      ∀ (src : Fin l.n → Fin l.m → F) (ev : (Fin t → Fin l.m → F) → Bool),
        prob (fun pads : Fin l.m → Fin l.κ → F => ev (fun i c => padRows b l Q pads i c + src (Q i) c)) =
          prob (fun pads : Fin l.m → Fin l.κ → F => ev (padRows b l Q pads))

/-- C08.g2 same for the pad-first `W2` -/
def rawOfPADAux (b : CodeFam F) : Prop :=
  ∀ (sh : Shape), (auxCode b sh).PAD →
    ∀ (t : ℕ) (S2 : QueryTuple t sh.aux.n2), (Finset.univ.image S2).card ≤ sh.aux.κ2 →
      ∀ (src : Fin sh.aux.n2 → F) (ev : (Fin t → F) → Bool),
        prob (fun pads : Fin sh.aux.κ2 → F =>
            ev (fun i => (∑ j, pads j * (auxCode b sh).genAt (S2 i) j) + src (S2 i))) =
          prob (fun pads : Fin sh.aux.κ2 → F => ev (fun i => ∑ j, pads j * (auxCode b sh).genAt (S2 i) j))

def Target (b : CodeFam F) : Prop := rawOfPAD b ∧ rawOfPADAux b

end C08

/-! ## C09 — deterministic layout/code identities (code-free or linear-algebra only) -/
namespace C09

def pair0 : Prop :=
  ∀ (l0 : LevelShape) (V : Fin l0.m → Fin l0.K → F) (σ : ℕ → F),
    (∑ c, ∑ i, V c i * placeLevel0 l0 σ (fun _ _ => 0) c i) =
      ∑ i ∈ Finset.range (l0.m * (l0.body + l0.carried)), msgCell l0 V i * σ i

def pairNext : Prop :=
  ∀ (l l' : LevelShape), StepAdm l l' → ∀ (V : Fin l'.m → Fin l'.K → F) (k : Fin l.K → F),
    (∑ c, ∑ i, V c i * placeNext l l' k (fun _ _ => 0) c i) = ∑ i : Fin l.K, msgCell l' V i * k i

def placeNextInv : Prop :=
  ∀ (l l' : LevelShape), StepAdm l l' →
    ∀ (v : Fin l.K → F) (pads : Fin l'.m → Fin l'.κ → F) (i : Fin l.K),
      msgCell l' (placeNext l l' v pads) i = v i

def foldEnc (b : CodeFam F) : Prop :=
  ∀ (n : ℕ+) (K r : ℕ) (V : Fin (2 ^ (r + 1)) → Fin K → F) (θ : F),
    encInter b n K (2 ^ r) (foldCols θ V) = fun x => foldCols θ (encInter b n K (2 ^ (r + 1)) V x)

def eqwFold : Prop :=
  ∀ (θs : List F) (cols : Fin (2 ^ θs.length) → F), foldAll θs cols = ∑ c, eqw θs c * cols c

def blinderLin (b : CodeFam F) : Prop :=
  ∀ (n : ℕ+) (K : ℕ) (g v : Fin K → F) (γ : F) x,
    enc b n K (fun i => g i + γ * v i) x = enc b n K g x + γ * enc b n K v x

def Target (b : CodeFam F) : Prop :=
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
open Zook.Char2.Capstone.R1CSIndex

/-- R01.1 `Sat ⇔ res̃ = 0` for the COMMITTED witness, arbitrary field values (both directions) -/
def satIff : Prop :=
  ∀ (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F),
    cs.Sat x w ↔ residualMLE cs x (pow2Witness w) = 0

/-- R01.2 F03's polynomial MLE agrees with the function-level `mleEval` -/
def mleAgree : Prop :=
  ∀ (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F)
    (X : Fin (ell p q) → F),
    MvPolynomial.eval X (residualMLE cs x (pow2Witness w)) =
      mleEval (cubeResidual cs x (pow2Witness w)) X

/-- R01.3 (I6) `M̃z(α) = M̃z_pub(α) + ⟨r_M^w(α), w⟩` -/
def rowComb : Prop :=
  ∀ (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F)
    (M : R1CS.MatrixIdx) (α : Fin (ell p q) → F),
    mleEval (rowTable cs x w M) α = mleEval (rowTable cs x 0 M) α + ∑ i, rW cs M α i * w i

/-- R01.4 residual table `= Az∘Bz + Cz` (characteristic two; false otherwise). NOTE (rev 3): no
explicit `[CharP F 2]` here because the integrated `Work/R00.lean` (`C1leaf_iff_mle`, no CharP in
context) consumes it; `R01.Target` carries `[CharP F 2]`. -/
def resTable : Prop :=
  ∀ (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F)
    (b : Fin (ell p q) → Fin 2),
    cubeResidual cs x (pow2Witness w) b =
      rowTable cs x w .A b * rowTable cs x w .B b + rowTable cs x w .C b

omit [CharP F 2] in
/-- R01 closure (characteristic two: `resTable` reads `AzBz + Cz`, F03 has `AzBz − Cz`; rev 3 D5).
NOTE: the child `resTable` itself keeps NO `[CharP F 2]` binder in rev 3 because the integrated
`Work/R00.lean` (`C1leaf_iff_mle`, section `Bridges`, no CharP) takes it as a premise; see
REV3_CHANGELOG. -/
def Target [CharP F 2] : Prop :=
  satIff (F := F) (p := p) (q := q) ∧ mleAgree (F := F) (p := p) (q := q) ∧
    rowComb (F := F) (p := p) (q := q) ∧ resTable (F := F) (p := p) (q := q)

end R01

/-! ## R02 — row randomization (τ round, Schwartz–Zippel, `ℓ/|F|`) -/
namespace R02
open Zook.Char2.Capstone.R1CSIndex

def Target : Prop :=
  ∀ (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F),
    residualMLE cs x (pow2Witness w) ≠ 0 →
      prob (fun τ : Fin (ell p q) → F => decide (MvPolynomial.eval τ (residualMLE cs x (pow2Witness w)) = 0))
        ≤ (ell p q : ℚ) / Fintype.card F

end R02

/-! ## R03 — the chosen sumcheck polynomial: sum, degree, partial sums -/
namespace R03

omit [CharP F 2] in
/-- R03.1 `Σ_b Q(b) = ε·res̃(τ) + s_1(1)` (`ℓ ≥ 1`, characteristic two) -/
def sumQ [CharP F 2] : Prop :=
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

omit [CharP F 2] in
def Target [CharP F 2] : Prop := sumQ (F := F) ∧ degree3 (F := F) ∧ partialSum (F := F)

end R03

/-! ## R04 — all-round honest prover / sumcheck bridge (slots: P00's message functions) -/
namespace R04

omit [CharP F 2] in
/-- R04.1 front: causal honest messages reconstruct the TRUE round polynomial, every round/prefix -/
def front [CharP F 2] (ℓ : ℕ) (Q : (Fin ℓ → F) → F) (msgs : (Fin ℓ → F) → Fin ℓ → FrontMsg F) : Prop :=
  (∀ (α α' : Fin ℓ → F) (j : Fin ℓ), (∀ i : Fin ℓ, i < j → α i = α' i) → msgs α j = msgs α' j) ∧
  ∀ (α : Fin ℓ → F) (j : Fin ℓ) (Y : F),
    frontStep (frontSumAfter Q α j.val) (msgs α j) Y = frontSumAfter Q (Function.update α j Y) (j.val + 1)

omit [CharP F 2] in
/-- R04.2 fold: the honest stage message (a function of the current state) reconstructs `PS` -/
def fold [CharP F 2] (μ K : ℕ) (M : Fin (2 * μ) → F) (c' : F)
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

omit [CharP F 2] in
/-- R05.1 every message defines a polynomial with the right endpoint sum; the verifier evaluates it -/
def front [CharP F 2] : Prop := ∀ (run : F) (msg : FrontMsg F) (Y : F),
  frontHat run msg 0 + frontHat run msg 1 = run ∧ frontStep run msg Y = frontHat run msg Y
omit [CharP F 2] in
def fold [CharP F 2] : Prop := ∀ (run : F) (msg : FoldMsg F) (Y : F),
  foldHat run msg 0 + foldHat run msg 1 = run ∧ foldStep run msg Y = foldHat run msg Y

omit [CharP F 2] in
/-- R05.2 every admissible cubic / quadratic has exactly one compressed message -/
def frontBij [CharP F 2] : Prop := ∀ (run : F) (c : Fin 4 → F), c 0 + (c 0 + c 1 + c 2 + c 3) = run →
  ∃! msg : FrontMsg F, ∀ Y, frontHat run msg Y = ∑ e : Fin 4, c e * Y ^ (e : ℕ)
omit [CharP F 2] in
def foldBij [CharP F 2] : Prop := ∀ (run : F) (c : Fin 3 → F), c 0 + (c 0 + c 1 + c 2) = run →
  ∃! msg : FoldMsg F, ∀ Y, foldHat run msg Y = ∑ e : Fin 3, c e * Y ^ (e : ℕ)

omit [CharP F 2] in
/-- rev 4: the uniqueness parts `frontBij`/`foldBij` compare FUNCTIONS `F → F`, so they hold exactly when `F` has an
element other than `0` and `1` (they FAIL over GF(2), proved by the R05 worker: `(0,1,0)` and `(0,0,0)` both rebuild the zero
function); hence `Target` states them under that field-size premise. `front`/`fold` (what the verifier and R06 use) need none. -/
def Target [CharP F 2] : Prop := front (F := F) ∧ fold (F := F) ∧
  ((∃ a : F, a ≠ 0 ∧ a ≠ 1) → frontBij (F := F) ∧ foldBij (F := F))

end R05

/-! ## R06 — sumcheck round certificates (ε, α_j, fold close case) -/
namespace R06

/-- R06.1 ε round: `res̃(τ) ≠ 0` ⇒ `≤ 1/|F|` -/
def eps : Prop :=
  ∀ ℓ, 1 ≤ ℓ → ∀ (τ α : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F) (μt : F),
    mleEval (fun b => az b * bz b + cz b) τ ≠ 0 →
      prob (fun ε : F => decide (frontSumAfter (Qfront ℓ ε τ az bz cz M) α 0 = μt)) ≤
        1 / (Fintype.card F : ℚ)

omit [CharP F 2] in
/-- R06.2 α round `j+1` (indexed by `j : Fin ℓ`): degree 3 ⇒ `≤ 3/|F|` -/
def alpha [CharP F 2] (ℓ : ℕ) (j : Fin ℓ) : Prop :=
  ∀ (ε : F) (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F) (M : Fin (3 * ℓ + 1) → F)
    (α : Fin ℓ → F) (run : F) (msg : FrontMsg F),
    frontSumAfter (Qfront ℓ ε τ az bz cz M) α j.val ≠ run →
      prob (fun Y : F => decide (frontSumAfter (Qfront ℓ ε τ az bz cz M) (Function.update α j Y) (j.val + 1)
        = frontStep run msg Y)) ≤ 3 / (Fintype.card F : ℚ)

omit [CharP F 2] in
open Classical in
/-- R06.3 F^sm close case (degree 2, hidden constant, decoded mask coins): `≤ 2` roots -/
def foldRoot [CharP F 2] (μ j r K : ℕ) : Prop :=
  j + 1 + r = μ → ∀ (v k : Fin (2 ^ (r + 1)) → Fin K → F) (M : Fin (2 * μ) → F) (θs : List F)
    (c' run : F) (msg : FoldMsg F), θs.length = j → PS μ j (r + 1) K v k M θs c' ≠ run →
      (Finset.univ.filter fun θ : F =>
        PS μ (j + 1) r K (foldCols θ v) (foldCols θ k) M (θs ++ [θ]) c' = foldStep run msg θ).card ≤ 2

omit [CharP F 2] in
def Target [CharP F 2] : Prop :=
  eps (F := F) ∧ (∀ ℓ j, alpha (F := F) ℓ j) ∧ (∀ μ j r K, foldRoot (F := F) μ j r K)

end R06

/-! ## R07 — terminal algebra and hidden linear-claim linking (I4, I5, L-COMP, stage end) -/
namespace R07

/-- `msg1 = (w ‖ m_{1,1..3} ‖ … ‖ tail)`, zero beyond `N1` (SPEC §3.2) -/
def msg1Of (w : Fin q → F) {ℓ : ℕ} (M : Fin (3 * ℓ + 1) → F) : ℕ → F :=
  fun i => if h : i < q then w ⟨i, h⟩ else coin M (i - q)

omit [CharP F 2] in
/-- R07.1 (I4) batched identity for ARBITRARY decoded `f1, f2` (hyp: `Level0Adm`, F04.level0) -/
def I4 [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (sh : Shape) : Prop :=
  Level0Adm (N1 p q) sh.level0 → ∀ (pub : FrontPub F p (ell p q))
    (f1 : Fin sh.level0.m → Fin sh.level0.K → F) (f2 : Fin sh.K2 → F),
    (∑ c, ∑ i, f1 c i * sigma1 cs pub sh.level0 c i) + (∑ i, f2 i * sigma2Init pub sh i) + muBatch cs pub =
      eL1 cs pub (wpart sh.level0 q f1) (auxOf sh f2) +
        pub.η * eL2 cs pub (wpart sh.level0 q f1) (auxOf sh f2) +
        pub.η ^ 2 * eL3 cs pub (wpart sh.level0 q f1) (frontMaskOf sh.level0 q (ell p q) f1) (auxOf sh f2)

omit [CharP F 2] in
/-- R07.2 (I5) `e3(T*, U*) = Φ'(λ)` -/
def I5 [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) : Prop :=
  ∀ (pub : FrontPub F p (ell p q)) (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F) (aux : F × F × F × F),
    eL3 cs { pub with T := aux.1 + pub.lam * zA cs pub w, U := aux.2.1 + pub.lam * zB cs pub w } w M aux =
      PhiLam cs pub w M aux

omit [CharP F 2] in
/-- R07.3 (L-COMP) honest batched claim: with the honest `W1` message (placed by `placeLevel0`),
honest `W2` aux cells `(ρ1, ρ2, ρ1ρ2, ρ1b+ρ2a)`, honest `(T,U)` and `R = Q(α)`, the claim
`⟨f1,σ1⟩ + ⟨f2,σ2⟩ = µ` holds (Sat enters only through `R = Q(α)`, i.e. the front sumcheck). -/
def comp [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (sh : Shape) : Prop :=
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

omit [CharP F 2] in
def Target [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (sh : Shape) : Prop :=
  I4 cs sh ∧ I5 cs ∧ comp cs sh ∧ stageEnd (F := F) ∧ termHonest (F := F)

end R07


/-! ## R08 — random aggregation (λ, η rounds; degree 2 each) -/
namespace R08

omit [CharP F 2] in
/-- R08.1 λ round: `Q'(α) ≠ R` (claim before λ false) ⇒ `Φ'` nonzero of degree 2 in `λ` -/
def lam [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) : Prop :=
  ∀ (pub : FrontPub F p (ell p q)) (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F) (aux : F × F × F × F),
    Qfront (ell p q) pub.ε pub.τ (rowTable cs pub.x w .A) (rowTable cs pub.x w .B) (rowTable cs pub.x w .C)
      M pub.α ≠ pub.R →
      prob (fun L : F => decide (PhiLam cs { pub with lam := L } w M aux = 0)) ≤ 2 / (Fintype.card F : ℚ)

omit [CharP F 2] in
/-- R08.2 η round: `Φ'(λ) ≠ 0` (claim before η false) ⇒ the batched claim holds for `≤ 2` η -/
def eta [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (sh : Shape) : Prop :=
  Level0Adm (N1 p q) sh.level0 → ∀ (pub : FrontPub F p (ell p q))
    (f1 : Fin sh.level0.m → Fin sh.level0.K → F) (f2 : Fin sh.K2 → F),
    PhiLam cs pub (wpart sh.level0 q f1) (frontMaskOf sh.level0 q (ell p q) f1) (auxOf sh f2) ≠ 0 →
      prob (fun E : F => decide (
        (∑ c, ∑ i, f1 c i * sigma1 cs { pub with η := E } sh.level0 c i) +
          (∑ i, f2 i * sigma2Init { pub with η := E } sh i) = muBatch cs { pub with η := E }))
        ≤ 2 / (Fintype.card F : ℚ)

omit [CharP F 2] in
def Target [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (sh : Shape) : Prop :=
  lam cs ∧ eta cs sh

end R08

/-! ## R09 — extracted witness and the original relation (round 1 = G04 `hsome`, on `wpart`) -/
namespace R09

open Classical in
def Target (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (l0 : LevelShape) : Prop :=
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
    {cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q}
    (model : Zook.Char2.Capstone.Generic.Candidate F cs) (C : Type) [Fintype C]
    (S : (Fin p → F) → C → View (Fin p → F) (fun _ => F) model.len model.Rand model.protocol.rounds) :
    Prop :=
  letI := model.coinsFinite
  letI := model.randomFinite
  ZeroKnowledgeWith model.protocol cs.Sat model.bounds.privacyError C S

section CardTargets2
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-! ## M01 — mask algebra: SM1–SM3, σ2 coefficients, front A1 -/
namespace M01

omit [CharP F 2] in
/-- M01.1 (SM1) the stage mask sums to zero over the cube for EVERY coin value -/
def sm1 [CharP F 2] : Prop := ∀ μ (M : Fin (2 * μ) → F), ∑ b : Fin (2 ^ μ), Mstage μ M (stageX μ 0 μ [] b) = 0

/-- M01.2 stage-start identity: `PS_{s,0}(v) = ⟨v,k⟩ + c'` for every (malicious) mask.
Characteristic two is needed (SM1). NOTE (rev 3): this child keeps NO `[CharP F 2]` binder because
the integrated `Work/R00.lean` (`switchClaim_iff_start`, `eta_of_start0`, section `Bridges`, no
CharP) takes it as a premise; `M01.Target` carries `[CharP F 2]`. See REV3_CHANGELOG. -/
def stageStart : Prop :=
  ∀ μ K (v k : Fin (2 ^ μ) → Fin K → F) (M : Fin (2 * μ) → F) (c' : F),
    PS μ 0 μ K v k M [] c' = (∑ b, ∑ i, v b i * k b i) + c'

/-- M01.3 `M_s(θ) = ⟨M, maskCoeff θ⟩` (the verifier's σ2 update, INV-2) -/
def maskCoeffEq : Prop := ∀ μ (M : Fin (2 * μ) → F) (θ : Fin μ → F), Mstage μ M θ = ∑ i, M i * maskCoeff μ θ i

omit [CharP F 2] in
/-- M01.4 (SM2/SM3) transmitted `(c0, c2)` of the mask partial sums are challenge-free -/
def sm23 [CharP F 2] : Prop :=
  ∀ μ j r (h : j + 1 + r = μ) (M : Fin (2 * μ) → F) (θs : List F), θs.length = j → ∃ c1 : F, ∀ Y,
    (∑ b : Fin (2 ^ r), Mstage μ M (stageX μ (j + 1) r (θs ++ [Y]) b)) =
      (stageObserve μ M ⟨j, by omega⟩).1 + c1 * Y + (stageObserve μ M ⟨j, by omega⟩).2 * Y ^ 2

/-- M01.5 (SM3) the observation map is a bijection `F^{2μ} → (F×F)^μ` -/
def sm3Bij : Prop := ∀ μ, Function.Bijective (stageObserve (F := F) μ)

omit [CharP F 2] in
/-- M01.6 (A1) front-mask partial sums transmit `frontObserve` for every `α` (incl. zeros) -/
def frontA1 [CharP F 2] : Prop :=
  ∀ ℓ (M : Fin (3 * ℓ + 1) → F) (α : Fin ℓ → F) (j : Fin ℓ), ∃ c1 : F, ∀ Y,
    frontSumAfter (frontMask ℓ M) (Function.update α j Y) (j.val + 1) =
      (frontObserve ℓ M j).1 + c1 * Y + (frontObserve ℓ M j).2.1 * Y ^ 2 + (frontObserve ℓ M j).2.2 * Y ^ 3

/-- M01.7 front observation `(µ̃, (c0,c2,c3)_j)` is a bijection of the `3ℓ+1` coins (`ℓ ≥ 1`) -/
def frontBij : Prop :=
  ∀ ℓ, 1 ≤ ℓ → Function.Bijective (fun M : Fin (3 * ℓ + 1) → F => (frontObsMu ℓ M, frontObserve ℓ M))

omit [CharP F 2] in
/-- M01 closure; `[CharP F 2]` explicit (rev 3: false over `ZMod 3`, REVIEW D5) -/
def Target [CharP F 2] : Prop :=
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
      QueryTuple (sh.levels.get s).t (sh.levels.get s).n)
    (s2Of : Chals F p q sh → QueryTuple sh.aux.t2 sh.aux.n2) : Prop :=
  ∀ (ρ : Chals F p q sh) (s : Fin sh.levels.length) (j : Fin (roundsOf p q sh)),
    (s.val + 1 < sh.levels.length → j.val + 1 = switchIdx (ell p q) sh s →
      ∃ ζ, ChalView.asSwitch (roundKind (ell p q) sh (j.val + 1)) (ρ j) =
        some ⟨(sh.levels.get s).t, (sh.levels.get s).n, (qOf ρ s, ζ)⟩) ∧
    (s.val + 1 = sh.levels.length → j.val + 1 = termIdx (ell p q) sh →
      ChalView.asTerminal (roundKind (ell p q) sh (j.val + 1)) (ρ j) =
        some ⟨(sh.levels.get s).t, (sh.levels.get s).n, sh.aux.t2, sh.aux.n2, (qOf ρ s, s2Of ρ)⟩)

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

omit [CharP F 2] in
/-- M03 target: the delivered simulator IS `simOf` (slot pin) -/
def Target [CharP F 2] {sh : Shape} (sim : (Fin p → F) → Chals F p q sh × SimCoins F (ell p q) sh →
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

omit [CharP F 2] in
def Target [CharP F 2] {sh : Shape} (obs : M02.ObsFn F p q sh) : Prop :=
  ltri ∧ front obs ∧ gadget obs ∧ ∀ s, fold obs s

end M04

/-! ## M05 — oracle rows, `W2` cells, terminal responses; joint uniformity -/
namespace M05

/-- M05.1 rows of `O_s` at the level-`s` query slots: `PAD(s)(p_s) + shift(blocks before p_s)` -/
def rows {sh : Shape} (b : CodeFam F) (obs : M02.ObsFn F p q sh)
    (qOf : Chals F p q sh → (s : Fin sh.levels.length) → QueryTuple (sh.levels.get s).t (sh.levels.get s).n)
    (s : Fin sh.levels.length) : Prop :=
  ∀ x w ρ (c c' : Coins F p q sh), M04.AgreeBeforePad s.val c c' →
    (obs x w c ρ).2.2.1 s - C08.padRows b (sh.levels.get s) (qOf ρ s) (c.2.2.1 s) =
      (obs x w c' ρ).2.2.1 s - C08.padRows b (sh.levels.get s) (qOf ρ s) (c'.2.2.1 s)

/-- coins agree on every block before `p2` (all front, `ρ`, pads and masks) -/
def AgreeBeforeP2 {sh : Shape} (c c' : Coins F p q sh) : Prop :=
  c.1 = c'.1 ∧ c.2.1 = c'.2.1 ∧ c.2.2.1 = c'.2.2.1 ∧ c.2.2.2.1 = c'.2.2.2.1

/-- M05.2 `W2` cells at `S2`: pad-first `p2` image + shift -/
def w2 {sh : Shape} (b : CodeFam F) (obs : M02.ObsFn F p q sh) (s2Of : Chals F p q sh → QueryTuple sh.aux.t2 sh.aux.n2) :
    Prop :=
  ∀ x w ρ (c c' : Coins F p q sh), AgreeBeforeP2 c c' →
    (obs x w c ρ).2.2.2.2.1 - (fun i => ∑ j, c.2.2.2.2.1 j * (auxCode b sh).genAt (s2Of ρ i) j) =
      (obs x w c' ρ).2.2.2.2.1 - (fun i => ∑ j, c'.2.2.2.2.1 j * (auxCode b sh).genAt (s2Of ρ i) j)

/-- M05.3 `u_a = g_a + γ v^{(S)}`, `u2 = g2 + γ f2`: translations by the last two coin blocks -/
def responses {sh : Shape} (obs : M02.ObsFn F p q sh) : Prop :=
  (∀ x w ρ (c c' : Coins F p q sh), AgreeBeforeP2 c c' → c.2.2.2.2.1 = c'.2.2.2.2.1 →
    (obs x w c ρ).2.2.2.2.2.1 - c.2.2.2.2.2.1 = (obs x w c' ρ).2.2.2.2.2.1 - c'.2.2.2.2.2.1) ∧
  (∀ x w ρ (c c' : Coins F p q sh), AgreeBeforeP2 c c' → c.2.2.2.2.1 = c'.2.2.2.2.1 →
    c.2.2.2.2.2.1 = c'.2.2.2.2.2.1 →
    (obs x w c ρ).2.2.2.2.2.2 - c.2.2.2.2.2.2 = (obs x w c' ρ).2.2.2.2.2.2 - c'.2.2.2.2.2.2)

/-- M05.4 joint uniformity of the canonical core vector (L-TRI conclusion, every `w`, every `ρ`).
Rev 5: premise `Adm p q sh` added before `PADHyps`. Without it `unif` is FALSE: a level with
`κ = 0 < t = 1` (e.g. level 0 `μ = 0, B = 1, κ = C = 0, n = 1, rad = 0, t = 1`, `κ2 = t2 = 0`,
identity code) satisfies `PADHyps` vacuously, and its one read row of `W1` is `w_0` (`q ≥ 1`), so at
`w = 0` that core coordinate is constantly `0`, not uniform. `Adm` gives `t ≤ κ`, `t2 ≤ κ2`
(LevelAdm/AuxAdm), which C08.rawOfPAD needs. -/
def unif {sh : Shape} (b : CodeFam F) (obs : M02.ObsFn F p q sh) (canon : M02.CanonFn F p q sh) : Prop :=
  Adm p q sh → PADHyps b sh → ∀ x w ρ (ev : SimCoins F (ell p q) sh → Bool),
    prob (fun c : Coins F p q sh => ev (canon ρ (obs x w c ρ))) = prob (fun y : SimCoins F (ell p q) sh => ev (canon ρ y))

omit [CharP F 2] in
def Target [CharP F 2] {sh : Shape} (b : CodeFam F) (obs : M02.ObsFn F p q sh)
    (canon : M02.CanonFn F p q sh) (qOf : Chals F p q sh → (s : Fin sh.levels.length) → QueryTuple (sh.levels.get s).t (sh.levels.get s).n)
    (s2Of : Chals F p q sh → QueryTuple sh.aux.t2 sh.aux.n2) : Prop :=
  (∀ s, rows b obs qOf s) ∧ w2 b obs s2Of ∧ responses obs ∧ unif b obs canon

end M05

/-! ## M07 — projection to the exact Query view (exact equality, `ζ = 0`) -/
namespace M07

omit [CharP F 2] in
/-- M07 (rev 6: premise `Adm p q sh` added — without admissibility the target is false for the same reasons as P02/P03/M05.unif; rev 3: explicit `[CharP F 2]`). The free `cs`/`b`/`{sh}` are KEPT in rev 3 (REVIEW §4
non-blocking item NOT applied): `evidence/M02/FrozenCheck.lean` instantiates this target with
`(cs, b, sh)` arguments; H00/M08 instantiate at `cs := idx.denote`, `b := P.code`, `sh := P.shape`. -/
def Target [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) {sh : Shape} (b : CodeFam F)
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh)
    (Psi : M02.PsiFn F p q sh) (canon : M02.CanonFn F p q sh) : Prop :=
  Adm p q sh → PADHyps b sh → ∀ x w, cs.Sat x w →
    ∀ test : View (Fin p → F) (fun _ => F) (len p q sh) (Rand F p q sh) (roundsOf p q sh) → Bool,
      prob (fun cρ : Coins F p q sh × Chals F p q sh => test ((mkIOP prover verifier).view x w cρ.1 cρ.2)) =
        prob (fun ρy : Chals F p q sh × SimCoins F (ell p q) sh => test (M03.simOf verifier Psi canon x ρy))

end M07

/-! ## M08 — HVZK for the named model with the named simulator -/
namespace M08

def Target (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) (Psi : M02.PsiFn F p q P.shape)
    (canon : M02.CanonFn F p q P.shape) : Prop :=
  PADHyps P.code P.shape →
    privacyWithFor (mkModel P idx prover verifier κ) (Chals F p q P.shape × SimCoins F (ell p q) P.shape)
      (M03.simOf verifier Psi canon) ∧
    Zook.Char2.Capstone.Generic.Targets.privacyFor (mkModel P idx prover verifier κ)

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
    .switch s ((sh.levelAt (s + 1)).n * (sh.levelAt (s + 1)).m) (sh.levelAt s).t (sh.levelAt s).n

/-- I02.4 blinder and terminal kinds -/
def endKinds (ℓ : ℕ) (sh : Shape) : Prop :=
  sh.levels ≠ [] →
    roundKind ℓ sh (blindIdx ℓ sh) = .blinders (sh.last.n + sh.n2 + 1) ∧
    roundKind ℓ sh (termIdx ℓ sh) = .terminal (sh.NS + sh.K2) sh.last.t sh.last.n sh.aux.t2 sh.aux.n2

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

/-- level 0 of a nonempty level list is `sh.level0` (transport for the level-0 coin block) -/
theorem get_zero_eq_level0 (sh : Shape) (h : 0 < sh.levels.length) :
    sh.levels.get ⟨0, h⟩ = sh.level0 := by
  obtain ⟨_ | ⟨l, ls⟩, aux⟩ := sh
  · exact absurd h (by simp)
  · rfl

/-- the level-0 pad coins `p_0 = c.2.2.1 ⟨0, _⟩`, at `sh.level0`'s type (rev 3) -/
def pads0 {sh : Shape} (c : Coins F p q sh) (h : 0 < sh.levels.length) :
    Fin sh.level0.m → Fin sh.level0.κ → F :=
  get_zero_eq_level0 sh h ▸ c.2.2.1 ⟨0, h⟩

/-- the front challenges `α` (rounds `3 .. ℓ+2`, `ChalView.asField`) of a challenge prefix of
length `≥ ℓ + 2`; `α_j` binds `X_j` (LSB first, as in `frontRun`) -/
def frontAlphaOf {sh : Shape} {i : ℕ} (hi : ell p q + 2 ≤ i) (ρ : Seq (Rand F p q sh) i) :
    Fin (ell p q) → F :=
  fun j => (ChalView.asField (roundKind (ell p q) sh (j.val + 2 + 1))
    (ρ ⟨j.val + 2, by have := j.isLt; omega⟩)).getD 0

omit [CharP F 2] in
/-- P00.1 `W1 = Enc^{m0}(LAY-DP columns of msg1)`, placed by THE frozen `placeLevel0` (O11), with
the pads PINNED to the level-0 pad coins `c.2.2.1 ⟨0, _⟩` (rev 3, REVIEW §4 non-blocking) -/
def W1 [CharP F 2] {sh : Shape} (b : CodeFam F) (prover : ProverFn F p q sh) : Prop :=
  ∀ x w (c : Coins F p q sh) (ρ : Seq (Rand F p q sh) 0) (h0 : 0 < sh.levels.length),
    firstWordOf (prover x w c 0 ρ) =
      encInter b sh.level0.n sh.level0.K sh.level0.m
        (placeLevel0 sh.level0 (R07.msg1Of w c.1) (pads0 c h0))

omit [CharP F 2] in
/-- P00.2 `W2 = Enc_2(p2 ‖ ρ1, ρ2, ρ1ρ2, σ ‖ M_0 ‖ … ‖ M_{S−1})` (pad-first; INV-3 round `ℓ+3`),
with the `σ` cell PINNED to SPEC §4 `σ = ρ1·b + ρ2·a`, `a = Ãz(α)`, `b = B̃z(α)` for the
statement `x`, witness `w` and the front challenges `α` of `ρ` (rev 3; hence the `cs` argument) -/
def W2 [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) {sh : Shape} (b : CodeFam F)
    (prover : ProverFn F p q sh) : Prop :=
  ∀ x w (c : Coins F p q sh) (ρ : Seq (Rand F p q sh) (ell p q + 2))
    (h : len p q sh (ell p q + 2 + 1) = sh.n2),
    ∃ f2 : Fin sh.K2 → F,
      cellsOf h (prover x w c (ell p q + 2) ρ) = enc b sh.aux.n2 sh.K2 f2 ∧
      (∀ j : Fin sh.aux.κ2, f2 (w2PadPos sh j) = c.2.2.2.2.1 j) ∧
      (auxOf sh f2).1 = c.2.1.1 ∧ (auxOf sh f2).2.1 = c.2.1.2 ∧ (auxOf sh f2).2.2.1 = c.2.1.1 * c.2.1.2 ∧
      (auxOf sh f2).2.2.2 =
        c.2.1.1 * mleEval (rowTable cs x w .B) (frontAlphaOf le_rfl ρ) +
          c.2.1.2 * mleEval (rowTable cs x w .A) (frontAlphaOf le_rfl ρ) ∧
      (∀ s : Fin sh.levels.length, stageMaskOf sh f2 s (sh.levels.get s).μ = c.2.2.2.1 s)

omit [CharP F 2] in
def Target [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) {sh : Shape}
    (b : CodeFam F) (prover : ProverFn F p q sh) : Prop :=
  W1 b prover ∧ W2 cs b prover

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

omit [CharP F 2] in
/-- P02 (rev 3: explicit `[CharP F 2]`, REVIEW D5. The free `cs`/`b`/`{sh}` are KEPT — REVIEW §4
non-blocking restatement over `P : Params` NOT applied: `evidence/R00/FrozenCheck.lean` instantiates
this target with `(idx.denote, paramsGeneric.code, …)`; H00-level users pass `idx.denote`, `P.code`, `P.shape`.)
Rev 5: premise `Adm p q sh` (= what H00/S01 get from `P.adm`) added FIRST. Without it the target is
FALSE: `Work/P03.lean` `p02_target_false` (no-level shape `⟨[], ⟨0,4,0,1⟩⟩`, `p = q = 0`, identity
code, `UHyps` holds) fails the η round `r = ℓ+4`, since with `K0 = 0` the word `W1` cannot carry the
front-mask term of `µ`. -/
def Target [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) {sh : Shape}
    (b : CodeFam F) (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) (C : ClaimFamily F p q sh) :
    Prop :=
  Adm p q sh → UHyps b sh → ∀ x w (c : Coins F p q sh) (ρ : Chals F p q sh), cs.Sat x w →
    ∀ r (h : r ≤ roundsOf p q sh), 1 ≤ r → (r ≤ ell p q + 4 ∨ IsFoldRound (ell p q) sh r) →
      C r x (((mkIOP prover verifier).honest x w c ρ).take r h) (ρ.take r h) = true

end P02

namespace P03

omit [CharP F 2] in
/-- includes `r = k`, where `C k = decision` (R00.Last): this is where completeness lands
(rev 3: explicit `[CharP F 2]`, REVIEW D5. The free `cs`/`b`/`{sh}` are KEPT — REVIEW §4
non-blocking restatement over `P : Params` NOT applied: `evidence/R00/FrozenCheck.lean` instantiates
this target with `(idx.denote, paramsGeneric.code, …)`; H00-level users pass `idx.denote`, `P.code`, `P.shape`.)
Rev 5: premise `Adm p q sh` (= what H00/S01 get from `P.adm`) added FIRST. Without it the target is
FALSE: `Work/P03.lean` `p03_target_false` (no-level shape `⟨[], ⟨0,4,0,1⟩⟩`, `p = q = 0`, identity
code, `UHyps` holds) fails the blinder round `r = 5`. The honest argument uses `sh.levels ≠ []`,
`Level0Adm` (R07.comp) and `StepAdm` (C09.pairNext/placeNextInv), all parts of `Adm`. -/
def Target [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) {sh : Shape}
    (b : CodeFam F) (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) (C : ClaimFamily F p q sh) :
    Prop :=
  Adm p q sh → UHyps b sh → ∀ x w (c : Coins F p q sh) (ρ : Chals F p q sh), cs.Sat x w →
    ∀ r (h : r ≤ roundsOf p q sh), 1 ≤ r → ¬ (r ≤ ell p q + 4 ∨ IsFoldRound (ell p q) sh r) →
      C r x (((mkIOP prover verifier).honest x w c ρ).take r h) (ρ.take r h) = true

end P03

/-! ## P04 — execution and observation conformance (the shared object of completeness and ZK) -/
namespace P04

omit [CharP F 2] in
/-- P04 (rev 3: explicit `[CharP F 2]`; free `cs`/`{sh}` KEPT because
`evidence/M02/FrozenCheck.lean` instantiates it with `(cs, sh)`; H00 uses `idx.denote`, `P.shape`).
Rev 5: premise `Adm p q sh` added FIRST. Without it the first conjunct is FALSE at the P03
no-level instance: the verifier reads the blinder cell `µ'`; the honest one is
`⟨g_a,k'⟩ + ⟨g2,σ2⟩` (P00 `muPrimeH`, = 0 there), while `Ψ` derives
`⟨u_a,k'⟩ + ⟨u2,σ2⟩ − γ·run` (M02 `muPrime`, = 1 there). The two agree exactly when the honest
running claim holds at the blinder round, i.e. P03's (false without admissibility) claim. -/
def Target [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) {sh : Shape}
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh)
    (decisionCore : (Fin p → F) → Proofs F p q sh → Chals F p q sh → Bool)
    (obs : M02.ObsFn F p q sh) (Psi : M02.PsiFn F p q sh) : Prop :=
  Adm p q sh → ∀ x w (c : Coins F p q sh) (ρ : Chals F p q sh), cs.Sat x w →
    ((verifier x ρ).run ((mkIOP prover verifier).honest x w c ρ)).2 =
        ((verifier x ρ).run (Psi x ρ (obs x w c ρ))).2 ∧
      (mkIOP prover verifier).decision x ((mkIOP prover verifier).honest x w c ρ) ρ =
        decisionCore x ((mkIOP prover verifier).honest x w c ρ) ρ

end P04

/-! ## P05 — the named data-only model (stable name must unfold to `mkModel`) -/
namespace P05

def Target (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p)
    (model : Zook.Char2.Capstone.Generic.Candidate F idx.denote) : Prop :=
  model = mkModel P idx prover verifier κ

end P05

/-! ## I04 — permitted extractor `E_B` and access factorization -/
namespace I04

/-- I04.1 exact agreement with the analysis decoder (AGR + exactness). Rev 3 (REVIEW D2): the
premises are EXPLICIT — decoder completeness `C07.DC` at radius `rad0` and U of the level-0 code
(F04.radDC holds for every admissible `P`, F04) — and the code is `P.code` (no free `b`). -/
def agree (P : Params F p q) (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K)
    (prover : ProverFn F p q P.shape) (verifier : QueryFn F p q P.shape) : Prop :=
  C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol →
  (levelCode P.code P.shape.level0).U →
  ∀ x (pf : Proofs F p q P.shape) (c : Unit),
    EB P.code decCol prover verifier x pf c =
      (decSpec P.code P.shape.level0.n P.shape.level0.K P.shape.level0.m P.shape.level0.rad
        (firstWord p q P.shape pf)).elim 0 (wpart P.shape.level0 q)

/-- I04.2 access: only `Π₁` (no challenge in the type, coins `Unit`, never `R`) -/
def access (P : Params F p q) (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K)
    (prover : ProverFn F p q P.shape) (verifier : QueryFn F p q P.shape) : Prop :=
  ∀ x x' (pf pf' : Proofs F p q P.shape) (c c' : Unit),
    pf ⟨0, roundsOf_pos p q P.shape⟩ = pf' ⟨0, roundsOf_pos p q P.shape⟩ →
      EB P.code decCol prover verifier x pf c = EB P.code decCol prover verifier x' pf' c'

def Target (P : Params F p q) (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K)
    (prover : ProverFn F p q P.shape) (verifier : QueryFn F p q P.shape) : Prop :=
  agree P decCol prover verifier ∧ access P decCol prover verifier

end I04

/-! ## I05 — exact Review state (structural laws are `nativeState`'s fields) -/
namespace I05

omit [CharP F 2] in
/-- I05 (rev 3: explicit `[CharP F 2]`, REVIEW D5. The free `cs`/`b`/`{sh}` are KEPT — REVIEW §4
non-blocking restatement over `P : Params` NOT applied: `evidence/R00/FrozenCheck.lean` instantiates
this target with `(idx.denote, paramsGeneric.code, …)`; H00-level users pass `idx.denote`, `P.code`, `P.shape`.) -/
def Target [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) {sh : Shape} (b : CodeFam F)
    (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) (C : ClaimFamily F p q sh) : Prop :=
  ∀ hterm : TerminalLaw (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh),
    ∀ x (pf : Seq (ProofString (fun _ => F) (len p q sh)) 1) (ρ : Seq (Rand F p q sh) 0),
      (nativeState (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
        hterm).afterProver x 0 pf ρ = false

end I05

/-! ## I06 — protocol claim chain: round 1 and every local round (G04 `hnone/hsome`, `hstep`) -/
namespace I06

def Round1 (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) {sh : Shape} (b : CodeFam F)
    (decCol : ColDecoder F sh.level0.n sh.level0.K) (C : ClaimFamily F p q sh) (κ : Ledger F p) : Prop :=
  ∀ x (pf : Seq (ProofString (fun _ => F) (len p q sh)) 1) (ρ : Seq (Rand F p q sh) 0),
    ¬ cs.Sat x (DB b decCol x (pf ⟨0, Nat.succ_pos 0⟩)) →
      prob (fun r : Rand F p q sh 1 => C 1 x pf (ρ.snoc r)) ≤ κ 1 x

/-- I06.n (indexed by the Review round `n + 2`) -/
def RoundStep {sh : Shape} (C : ClaimFamily F p q sh) (κ : Ledger F p) (n : ℕ) : Prop :=
  n + 1 < roundsOf p q sh →
    ∀ x (pf : Seq (ProofString (fun _ => F) (len p q sh)) (n + 2)) (ρ : Seq (Rand F p q sh) (n + 1)),
      C (n + 1) x (pf.take (n + 1) (Nat.le_succ _)) ρ = false →
        prob (fun r : Rand F p q sh (n + 2) => C (n + 2) x pf (ρ.snoc r)) ≤ κ (n + 2) x

omit [CharP F 2] in
/-- I06 closure. Rev 3 (REVIEW D3, §4 item 3): premise `C07.DC b sh.level0.n sh.level0.K
sh.level0.rad decCol` added after `CodeHyps b sh ca ca2`; explicit `[CharP F 2]` (D5). The
"preferably over `P : Params`" restatement is NOT applied: `evidence/R00/FrozenCheck.lean`
instantiates this target with `(idx.denote, paramsGeneric.code, …)`. -/
def Target [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) {sh : Shape} (b : CodeFam F)
    (decCol : ColDecoder F sh.level0.n sh.level0.K) (C : ClaimFamily F p q sh) (κ : Ledger F p)
    (ca : CACounts) (ca2 : ℕ) : Prop :=
  CodeHyps b sh ca ca2 → C07.DC b sh.level0.n sh.level0.K sh.level0.rad decCol →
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
def LeafCert (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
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
      ∀ (O : Fin l.n → Fin (2 ^ (l.μ - j + 1)) → F) (k : Fin (2 ^ (l.μ - j + 1)) → Fin l.K → F)
        (M : Fin (2 * l.μ) → F) (θs : List F) (c' run : F) (msg : FoldMsg F), θs.length = j - 1 →
        ¬ DClaim b l (j - 1) (l.μ - j + 1) O k M θs c' run →
          prob (fun θ : F => decide (DClaim b l j (l.μ - j) (fun y => foldCols θ (O y)) (foldCols θ k) M
            (θs ++ [θ]) c' (foldStep run msg θ))) ≤ κr
  | .switch s _ _ _, κr => ∀ (h : s + 1 < P.shape.levels.length),
      let l := P.shape.levels.get ⟨s, Nat.lt_of_succ_lt h⟩
      let l' := P.shape.levels.get ⟨s + 1, h⟩
      ∀ (Onext : Fin l'.n → Fin l'.m → F) (Fs : Fin l.n → F) (k' : Fin l.K → F) (c run : F),
        ¬ StageEnd b l Fs k' c run →
          prob (fun ω : QueryTuple l.t l.n × (Fin l.t → F) =>
            decide (SwitchAfter b l l' Onext k' c run Fs ω.1 ω.2)) ≤ κr
  | .blinders _, κr => ∀ (Ga Fw : Fin P.shape.last.n → F) (G2 W2 : Fin P.shape.aux.n2 → F)
      (k' : Fin P.shape.last.K → F) (σ2 : Fin P.shape.K2 → F) (μ' run : F),
      ¬ GammaPre b P.shape.last P.shape.aux.n2 P.shape.K2 P.shape.aux.rad2 Fw W2 k' σ2 run →
        prob (fun γ : F => decide (CGamma b P.shape.last P.shape.aux.n2 P.shape.K2 P.shape.aux.rad2
          Ga Fw G2 W2 k' σ2 μ' γ run)) ≤ κr
  | .terminal _ _ _ _ _, κr => ∀ (Ga Fw : Fin P.shape.last.n → F) (G2 W2 : Fin P.shape.aux.n2 → F)
      (k' : Fin P.shape.last.K → F) (σ2 : Fin P.shape.K2 → F) (μ' γ run : F) (ua : Fin P.shape.last.K → F)
      (u2 : Fin P.shape.K2 → F),
      ¬ CGamma b P.shape.last P.shape.aux.n2 P.shape.K2 P.shape.aux.rad2 Ga Fw G2 W2 k' σ2 μ' γ run →
        prob (fun ω : QueryTuple P.shape.last.t P.shape.last.n × QueryTuple P.shape.aux.t2 P.shape.aux.n2 =>
          decide (TermChecks b P.shape.last P.shape.aux.n2 P.shape.K2 Ga Fw G2 W2 k' σ2 μ' γ run ua u2
            ω.1 ω.2)) ≤ κr
  | .barrier, _ => True

namespace S00
/-- S00.1 INV-1: initial `σ2` zero on pads and mask cells -/
def inv1 : Prop :=
  ∀ (sh : Shape) (pub : FrontPub F p (ell p q)) (i : Fin sh.K2),
    (i.val < sh.aux.κ2 ∨ sh.aux.κ2 + 4 ≤ i.val) → sigma2Init pub sh i = 0
/-- S00.2 INV-4: every switch kernel is zero on the fresh pads -/
def inv4 : Prop :=
  ∀ (b : CodeFam F) (l l' : LevelShape) (k' : Fin l.K → F) (t : ℕ) (Q : QueryTuple t l.n) (ζ : Fin t → F)
    (c : Fin l'.m) (j : Fin l'.κ), switchKernel b l l' k' Q ζ c (padPos l' j) = 0
/-- S00.3 INV-4 at level 0: `σ1` zero on `W1`'s pads -/
def inv4σ1 : Prop :=
  ∀ (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (pub : FrontPub F p (ell p q)) (l0 : LevelShape)
    (c : Fin l0.m) (j : Fin l0.κ), sigma1 cs pub l0 c (padPos l0 j) = 0
def Target (sh : Shape) : Prop :=
  inv1 (F := F) (p := p) (q := q) ∧ inv4 (F := F) ∧ inv4σ1 (F := F) (p := p) (q := q) ∧ I02.order (ell p q) sh
end S00

namespace S01
def Target (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) : Prop :=
  Zook.Char2.Capstone.Generic.Targets.completenessFor (mkModel P idx prover verifier κ)
end S01

namespace S02
/-- row + sumcheck stages: Review rounds `1 .. ℓ+2` (τ, ε, α_j) -/
def Target (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (κ : Ledger F p) : Prop :=
  ∀ x r, 1 ≤ r → r ≤ ell p q + 2 → LeafCert P cs b x (roundKind (ell p q) P.shape r) (κ r x)
end S02

namespace S03
/-- linking/aggregation/code stages: rounds `ℓ+3 .. k` (λ, η, folds, switches, γ, terminal) -/
def Target (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (κ : Ledger F p) (ca : CACounts) (ca2 : ℕ) : Prop :=
  CodeHyps b P.shape ca ca2 →
    ∀ x r, ell p q + 3 ≤ r → r ≤ roundsOf p q P.shape → LeafCert P cs b x (roundKind (ell p q) P.shape r) (κ r x)
end S03

namespace S04
/-- the concrete component-event family covers EVERY round (with I02.partition) -/
def Target (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (κ : Ledger F p) (ca : CACounts) (ca2 : ℕ) : Prop :=
  CodeHyps b P.shape ca ca2 →
    ∀ x r, 1 ≤ r → r ≤ roundsOf p q P.shape → LeafCert P cs b x (roundKind (ell p q) P.shape r) (κ r x)
end S04

namespace S05
omit [CharP F 2] in
/-- `full`: acceptance forces a valid extraction or a chain bad event
(rev 3: explicit `[CharP F 2]`, REVIEW D5. The free `cs`/`b`/`{sh}` are KEPT — REVIEW §4
non-blocking restatement over `P : Params` NOT applied: `evidence/R00/FrozenCheck.lean` instantiates
this target with `(idx.denote, paramsGeneric.code, …)`; H00-level users pass `idx.denote`, `P.code`, `P.shape`.) -/
def Target [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) {sh : Shape} (b : CodeFam F)
    (decCol : ColDecoder F sh.level0.n sh.level0.K) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh) (C : ClaimFamily F p q sh) : Prop :=
  TerminalLaw (mkIOP prover verifier) cs.Sat (DB b decCol) (chainBad C) (roundsOf_pos p q sh)
end S05

namespace S06
/-- **named-extractor knowledge soundness** (G04-D3) for the assembled model. Rev 3 (REVIEW D3,
§4 item 1 verbatim): premise `C07.DC` added (G04 `knowledgeSoundWith_EB_of_claimChain` needs
`hDC`); the free code `b` is dropped — `E_B` and `D_B` use `P.code`. -/
def Target (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) (C : ClaimFamily F p q P.shape)
    (ca : CACounts) (ca2 : ℕ) : Prop :=
  CodeHyps P.code P.shape ca ca2 →
  C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol →
  ∃ hterm : TerminalLaw (mkIOP prover verifier) idx.denote.Sat (DB P.code decCol) (chainBad C)
      (roundsOf_pos p q P.shape),
    knowledgeWithFor (mkModel P idx prover verifier κ) Unit (EB P.code decCol prover verifier)
      (nativeState (mkIOP prover verifier) idx.denote.Sat (DB P.code decCol) (chainBad C)
        (roundsOf_pos p q P.shape) hterm)
end S06

/-! ## V-family — query bounds, ledger, budgets, profiles -/
namespace V01
/-- V01.k (indexed by round kind) per-string distinct reads `≤ queriesOf` -/
def perRound {sh : Shape} (readList : ReadList F p q sh) : Prop :=
  ∀ ρ (j : Fin (roundsOf p q sh)), (readList ρ j).card ≤ queriesOf sh (roundKind (ell p q) sh (j.val + 1))
def Target (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) : Prop :=
  Zook.Char2.Capstone.Generic.Targets.queriesFor (mkModel P idx prover verifier κ)
end V01

namespace V02
/-- V02.decl: the declared ledger IS the SPEC §8.3 profile column for CA counts `ca, ca2` -/
def decl (P : Params F p q) (ca : CACounts) (ca2 : ℕ) (κ : Ledger F p) : Prop :=
  κ = declaredLedger ca ca2 q P.shape
/-- V02.dom: proved (case-split) column ≤ declared (profile) column, every kind -/
def dom (ca : CACounts) (ca2 : ℕ) (sh : Shape) (ℓ cardF : ℕ) : Prop :=
  ∀ k, kappaCaseSplit ca ca2 sh ℓ cardF k ≤ kappaProfile ca ca2 sh ℓ cardF k
/-- V02.just: under the code hypotheses every row is justified at the PROVED value -/
def just (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (ca : CACounts)
    (ca2 : ℕ) : Prop :=
  CodeHyps P.code P.shape ca ca2 → ∀ x r, 1 ≤ r → r ≤ roundsOf p q P.shape →
    LeafCert P cs P.code x (roundKind (ell p q) P.shape r)
      (kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r))
def nonneg (κ : Ledger F p) : Prop := ∀ r x, 0 ≤ κ r x
def Target (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (ca : CACounts)
    (ca2 : ℕ) (κ : Ledger F p) : Prop :=
  decl P ca ca2 κ ∧ dom ca ca2 P.shape (ell p q) (Fintype.card F) ∧ just P cs ca ca2 ∧ nonneg κ
end V02

namespace V03
/-- closed form of `Σ_r κ_r` (front `(4ℓ+5)/|F|`; folds; switches; γ; terminal) -/
def closedForm (ca : CACounts) (ca2 : ℕ) (sh : Shape) (ℓ cardF : ℕ) : ℚ :=
  ((4 * ℓ + 5 : ℕ) : ℚ) / cardF +
    (∑ s ∈ Finset.range sh.S, ∑ j ∈ Finset.range (sh.levelAt s).μ,
      ((ca (sh.levelAt s) (2 ^ ((sh.levelAt s).μ - (j + 1))) : ℚ) + 2) / cardF) +
    (∑ s ∈ Finset.range (sh.S - 1), ((1 - (sh.levelAt s).δ) ^ (sh.levelAt s).t + 1 / (cardF : ℚ))) +
    ((ca sh.last 1 + ca2 + 1 : ℕ) : ℚ) / cardF + max ((1 - sh.last.δ) ^ sh.last.t) ((1 - sh.δ2) ^ sh.aux.t2)
def sumEq (ca : CACounts) (ca2 : ℕ) (sh : Shape) (ℓ cardF : ℕ) : Prop :=
  sh.levels ≠ [] →
    (∑ r ∈ Finset.range (schedule ℓ sh).length, kappaProfile ca ca2 sh ℓ cardF (roundKind ℓ sh (r + 1))) =
      closedForm ca ca2 sh ℓ cardF
/-- the NUMERIC budget premise (not a security conclusion; discharged per profile by V04) -/
def budgetHyp (ca : CACounts) (ca2 : ℕ) (P : Params F p q) : Prop :=
  closedForm ca ca2 P.shape (ell p q) (Fintype.card F) ≤ P.knowledgeBudget ∧ P.knowledgeBudget < 1
def Target (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (ca : CACounts) (ca2 : ℕ) : Prop :=
  sumEq ca ca2 P.shape (ell p q) (Fintype.card F) ∧
    (budgetHyp ca ca2 P →
      Zook.Char2.Capstone.Generic.Targets.budgetsFor (mkModel P idx prover verifier (declaredLedger ca ca2 q P.shape)))
end V03

/-! ## H00 — the GENERIC capstone: any code family satisfying the explicit code hypotheses -/
namespace H00
/-- **Generic capstone.** Hypotheses: admissible `Params` (G05); the code hypotheses
U/INJ/CA/PAD (`CodeHyps`, RS producer `RS.discharge`); explicit-decoder completeness DC for the
named extractor's column decoder (RS producer: C07 BW; D-4 scope OUT); the numeric budget premise
(V04 per profile). Conclusion: the contract capstone for the named model AND the named-extractor
target (`E_B`, policy G04-D2) AND the named-simulator target (`simOf`). Slots: `prover` P00,
`verifier` P01, `decCol` C07, `C` R00, `Psi`/`canon` M02. -/
def Target (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (C : ClaimFamily F p q P.shape) (Psi : M02.PsiFn F p q P.shape)
    (canon : M02.CanonFn F p q P.shape) (ca : CACounts) (ca2 : ℕ) : Prop :=
  CodeHyps P.code P.shape ca ca2 →
  C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol →
  V03.budgetHyp ca ca2 P →
    Zook.Char2.Capstone.Generic.Targets.capstoneFor (mkModel P idx prover verifier (declaredLedger ca ca2 q P.shape)) ∧
    S06.Target P idx decCol prover verifier (declaredLedger ca ca2 q P.shape) C ca ca2 ∧
    privacyWithFor (mkModel P idx prover verifier (declaredLedger ca ca2 q P.shape))
      (Chals F p q P.shape × SimCoins F (ell p q) P.shape) (M03.simOf verifier Psi canon)
end H00

end CardTargets2

/-! # 9-RS. THE NOVEL-BASIS RS INSTANCE: discharges U/INJ/CA/PAD with `ε_s = n_s/|F|` at relUDR,
plus the RS-only efficiency/profile targets -/
namespace RS
open Zook.Char2.Bsm2
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- `ℕ+` length `2^d` -/
def pow2 (d : ℕ) : ℕ+ := ⟨2 ^ d, Nat.two_pow_pos d⟩

/-- RS.C00.1 the family is the novel basis on the affine domain at `n = 2^d` -/
def C00spec (β : ℕ → F) : Prop :=
  ∀ (d K : ℕ) (x : Fin (2 ^ d)) (i : Fin K),
    rsFam β (pow2 d) K x i = (LinearCodes.NovelBasis.basis β d i).eval (domN β d x)
/-- RS.C00.2 `domN` = the `Upstreaming` FFT affine point -/
def C00dom (β : ℕ → F) : Prop :=
  ∀ d (x : Fin (2 ^ d)), domN β d x =
    β d + LinearCodes.NovelBasis.FFT.span β ((LinearCodes.NovelBasis.FFT.addressEquiv d).symm x)
/-- RS.C00.3 `enc` = `Upstreaming.encode` on the affine domain -/
def C00enc (β : ℕ → F) : Prop :=
  ∀ (d K : ℕ) (c : Fin K → F),
    enc (rsFam β) (pow2 d) K c = LinearCodes.NovelBasis.encode β d K (2 ^ d) (fun x => domN β d x) c

/-- RS.F04 O1 normalizers from `BetaIndependent` (characteristic two) -/
def F04normalizers (P : RSParams F p q) : Prop := Normalizers P.field.β P.field.e

/-- RS.C01 INJ at every RS level / `W2`; and range = ArkLib `ReedSolomon.code` (feeds C03 T2) -/
def C01 [CharP F 2] (β : ℕ → F) (e : ℕ) : Prop :=
  Normalizers β e →
    (∀ l, RSLevel e l → (levelCode (rsFam β) l).Inj) ∧
    (∀ d K (hinj : Function.Injective (fun x : Fin (2 ^ d) => domN β d x)), d + 1 ≤ e → K ≤ 2 ^ d →
      Set.range (enc (rsFam β) (pow2 d) K) =
        ((ReedSolomon.code ⟨fun x : Fin (2 ^ d) => domN β d x, hinj⟩ K : Submodule F (Fin (2 ^ d) → F)) :
          Set (Fin (2 ^ d) → F)))

/-- RS.C02 U at every RS level and `W2` (MDS distance `n − K + 1 > 2·rad`) -/
def C02 [CharP F 2] (β : ℕ → F) (e : ℕ) : Prop :=
  Normalizers β e → (∀ l, RSLevel e l → (levelCode (rsFam β) l).U) ∧
    (∀ sh : Shape, RSAux e sh → (auxCode (rsFam β) sh).U)

/-- RS.C03 CA at every width with count `caCount mode n` (factor 1: ArkLib
`rs_mcaError_le_of_le_relUDR` + `mcaError_interleaved_eq` + T2 bridges + RS.C01; fallback: union) -/
def C03 [CharP F 2] (β : ℕ → F) (e : ℕ) (mode : G4Mode) : Prop :=
  Normalizers β e →
    (∀ l, RSLevel e l → ∀ w, 1 ≤ w → (levelCode (rsFam β) l).CA w (caCount mode l.n w)) ∧
    (∀ sh : Shape, RSAux e sh → (auxCode (rsFam β) sh).CA 1 sh.aux.n2)

/-- RS.C08 PAD at every RS level (aligned high block, AFFINE domain — INV-7) and pad-first `W2` -/
def C08 [CharP F 2] (β : ℕ → F) (e : ℕ) : Prop :=
  Normalizers β e → (∀ l, RSLevel e l → (levelCode (rsFam β) l).PAD) ∧
    (∀ sh : Shape, RSAux e sh → (auxCode (rsFam β) sh).PAD)

/-- RS.C07 the explicit decoder (BW + degree check + `NovelCoefficients`; D-4 adapter scope OUT) -/
def C07 (P : RSParams F p q) (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) : Prop :=
  C07.DC (rsFam P.field.β) P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol

/-- **RS.discharge**: the RS instance satisfies EVERY generic code hypothesis, `ca = caOf mode`,
`ca2 = n2` (so `ε_s = n_s/|F|` at factor 1). Producer: RS.C01/C02/C03/C08 + RS.F04. -/
def discharge (mode : G4Mode) : Prop :=
  ∀ (P : RSParams F p q), Normalizers P.field.β P.field.e →
    CodeHyps (rsFam P.field.β) P.shape (caOf mode) P.shape.aux.n2

/-- RS.V04.general (O12): the Q4 profile rule (SLOT `rule`: a DOMAIN-SIZE RULE is profile data —
SM-R or "rate ≤ 1/4 incl. pads"; neither is hard-coded) is RS-admissible, meets the PARAMETER
terminal accounting `acct` and `2^-100` for EVERY `N = p+q ≤ 2^24` (explicit admissibility
clause) over GF(2^128).

**NOT A RELEASED CARD (rev 3, REVIEW D4).** With `rule :=` the SPEC v3.3 Q4/SM-R rule this
statement is FALSE: the SPEC's own generator yields no LAY-DP/RS-admissible shape (`κ_s > B_s` at
some level) at `p = 64`, `N = 2^5 … 2^15, 2^17, 2^18, 2^21, 2^22`, and at small `q`
(`evidence/G06_review/scripts/smr_rule_sweep.out`, `smr_rule_confirm.out`). The SPEC §2.2 / §13.4
claim of coverage for every `N ≤ 2^24` is refuted. The amended rule (or the restriction to the
exact admissible-`N` set) is a SPEC-owner / user decision; until then the V04 card is
`RS.V04profile` (exhibited sizes) together with `RS.admissibleN`. The statement is kept, with its
free `rule`, for an amended rule. -/
def V04general (mode : G4Mode) (acct : TerminalAcct) (rule : ℕ → ℕ → Shape) : Prop :=
  ∀ p q : ℕ, 2 ≤ p + q → p + q ≤ 2 ^ 24 →
    ShapeAdm (N1 p q) (rule p q) ∧ (∀ l ∈ (rule p q).levels, RSLevel 128 l) ∧ RSAux 128 (rule p q) ∧
      TerminalOK acct (rule p q) ∧
      V03.closedForm (caOf mode) (rule p q).aux.n2 (rule p q) (ell p q) (2 ^ 128) ≤ 1 / 2 ^ 100

/-- RS.V04.shape: one exhibited shape at `(p, q)` meets V04general's conclusion (profile = data).
(Rev 3: this per-shape clause was named `V04profile` in rev 2/2.1.) -/
def V04shape (mode : G4Mode) (acct : TerminalAcct) (p q : ℕ) (sh : Shape) : Prop :=
  ShapeAdm (N1 p q) sh ∧ (∀ l ∈ sh.levels, RSLevel 128 l) ∧ RSAux 128 sh ∧ TerminalOK acct sh ∧
    V03.closedForm (caOf mode) sh.aux.n2 sh (ell p q) (2 ^ 128) ≤ 1 / 2 ^ 100

/-- the EXHIBITED SM-R sizes at `p = 64`: exponents `k` with `N = 2^k` for which the SPEC v3.3
SM-R/LAY-DP rule yields an admissible shape (`smr_rule_sweep.out`, `5 ≤ k ≤ 24`) -/
def smrExps : List ℕ := [16, 19, 20, 23, 24]

/-- RS-admissibility of one shape at `(p, q)` over GF(2^128) (LAY-DP + RS clauses) -/
def RSAdmissible (p q : ℕ) (sh : Shape) : Prop :=
  ShapeAdm (N1 p q) sh ∧ (∀ l ∈ sh.levels, RSLevel 128 l) ∧ RSAux 128 sh

/-- **RS.admissibleN** (rev 3, REVIEW D4 option (b), explicit admissible-`N` set): at `p = 64`,
`N = 2^k`, `6 ≤ k ≤ 24`, the shape produced by the domain-size rule `rule` (SLOT: the Lean
encoding of the SPEC Q4/SM-R rule, producer V04) is RS-admissible EXACTLY for `k ∈ exps`. With
`rule := SM-R` the claimed set is `exps := smrExps` (REVIEW D4 sweep). -/
def admissibleN (rule : ℕ → ℕ → Shape) (exps : List ℕ) : Prop :=
  ∀ k, 6 ≤ k → k ≤ 24 → (RSAdmissible 64 (2 ^ k - 64) (rule 64 (2 ^ k - 64)) ↔ k ∈ exps)

/-- **RS.V04profile — the V04 card (rev 3, REVIEW D4 option (b)).** V04general's conclusion at
the EXHIBITED sizes `N = 2^k`, `k ∈ smrExps`, `p = 64`, for the exhibited profile table `prof`
(DATA, indexed by `k`; `TargetsProfiles.smrProfile` at factor 1, `smrProfileFb` under the
column-union fallback, which differs at `2^24`). The SPEC's claim of coverage for every
`N ≤ 2^24` was REFUTED (REVIEW D4, see `V04general`); the amended rule is a SPEC-owner / user
decision, and the exact admissible-`N` set of the rule is the separate statement
`admissibleN rule smrExps`. -/
def V04profile (mode : G4Mode) (acct : TerminalAcct) (prof : ℕ → Shape) : Prop :=
  ∀ k ∈ smrExps, V04shape mode acct 64 (2 ^ k - 64) (prof k)

end RS

/-! ## H04 — GF(2^128) corollary (concrete specialization layer, RS instance) -/
namespace H04
open Zook.Char2.Capstone

noncomputable local instance : DecidableEq Field128 := Classical.decEq _

/-- **GF(2^128) corollary** (rev 3, REVIEW D1, §4 item 4 verbatim). RS parameters;
`N = p+q ≤ 2^24` explicit admissibility clause; budget `2^-100`; Q4 accounting `P.terminal`
(parameter); G-4 `mode`; profile = data.

rev 7: the slot families now take `idx` as well (P05 worker, Lean lemma `h04_protocol_indep_idx` + paper argument: without it the protocol is the same for every index, so completeness at a satisfiable index contradicts round-by-round knowledge soundness at an unsatisfiable one, making H04 false for every slot choice).

No free model (rev 2's `ModelFamily128` slot made the target satisfiable by a non-Zook.Char2
sat-oracle model, `evidence/G06_review/lean/H04Vacuous.lean`): the model is the FROZEN
`mkModel P.toParams idx (prover P) (verifier P) κ` with the declared ledger, built from SLOT
families over `RSParams` (`prover` P00, `verifier` P01, `decCol` C07/RS.C07, `C` R00,
`Psi`/`canon` M02). Conclusion = H00's: the contract capstone, the named extractor `E_B` and the
named simulator `simOf`. `CodeHyps` (via `RS.discharge` + `RS.F04normalizers`) and `C07.DC` (via
`RS.C07` for the slot `decCol`) are discharged INSIDE the proof, not premises. The numeric
premise `V03.budgetHyp` remains; it is discharged per exhibited profile by `RS.V04profile`
(REVIEW §4 non-blocking: the accept text "discharging every … numeric hypothesis" holds only at
those profiles). -/
def Target (mode : G4Mode)
    (prover : ∀ {p q} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q), ProverFn Field128 p q P.shape)
    (verifier : ∀ {p q} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q), QueryFn Field128 p q P.shape)
    (decCol : ∀ {p q} (P : RSParams Field128 p q),
      ColDecoder Field128 P.shape.level0.n P.shape.level0.K)
    (C : ∀ {p q} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q), ClaimFamily Field128 p q P.shape)
    (Psi : ∀ {p q} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q), M02.PsiFn Field128 p q P.shape)
    (canon : ∀ {p q} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q), M02.CanonFn Field128 p q P.shape) : Prop :=
  ∀ (p q : ℕ) (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q),
    p + q ≤ 2 ^ 24 → P.knowledgeBudget = 1 / 2 ^ 100 →
    V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams →
    let κ := declaredLedger (caOf mode) P.shape.aux.n2 q P.shape
    Targets.capstoneFor (cs := idx.denote) (mkModel P.toParams idx (prover P idx) (verifier P idx) κ) ∧
    (∃ hterm, knowledgeWithFor (mkModel P.toParams idx (prover P idx) (verifier P idx) κ) Unit
       (EB (rsFam P.field.β) (decCol P) (prover P idx) (verifier P idx))
       (nativeState (mkIOP (prover P idx) (verifier P idx)) idx.denote.Sat (DB (rsFam P.field.β) (decCol P))
         (chainBad (C P idx)) (roundsOf_pos p q P.shape) hterm)) ∧
    privacyWithFor (mkModel P.toParams idx (prover P idx) (verifier P idx) κ)
      (Chals Field128 p q P.shape × SimCoins Field128 (ell p q) P.shape)
      (M03.simOf (verifier P idx) (Psi P idx) (canon P idx))

end H04

end G06R2

/-! # 10. SANITY (examples only; no target is proved here)
(a) G06 round-index formulas agree with the rev-2 schedule (incl. a length-12 code);
(b) small-field truth checks of algebraic leaf targets + negative controls;
(c) admissibility does NOT imply the code hypotheses (the zero code fails U);
(d) named targets imply contract targets; frozen forms agree by `rfl`;
(e) every protocol-level target elaborates at a concrete GF(2^8) instance. -/
namespace G06R2.Sanity
open G06R2

/-! (a) index formulas vs the rev-2 `schedule` -/
example : roundKind 1 shapeS2 (foldIdx 1 shapeS2 0 1) = .fold 0 1 := by decide
example : roundKind 1 shapeS2 (switchIdx 1 shapeS2 0) = .switch 0 16 1 8 := by decide
example : roundKind 1 shapeS2 (foldIdx 1 shapeS2 1 1) = .fold 1 1 := by decide
example : roundKind 1 shapeS2 (blindIdx 1 shapeS2) = .blinders 25 := by decide
example : roundKind 1 shapeS2 (termIdx 1 shapeS2) = .terminal 12 1 8 1 16 := by decide
example : roundKind 1 shapeB0 (blindIdx 1 shapeB0) = .blinders 17 := by decide
example : roundKind 1 shapeB0 (termIdx 1 shapeB0) = .terminal 11 1 8 1 8 := by decide
/-- a generic (non-RS) length: the switch challenge is `QueryTuple 1 12` -/
example : roundKind 1 shapeN12 (switchIdx 1 shapeN12 0) = .switch 0 16 1 12 := by decide
example : stageBase 1 shapeB0 0 + 1 = blindIdx 1 shapeB0 := by decide

/-! (b) small-field truth checks (GF(2) = `ZMod 2`) and negative controls -/
example : R05.front (F := ZMod 2) := by unfold R05.front R05.frontHat frontStep; decide
example : R05.fold (F := ZMod 2) := by unfold R05.fold R05.foldHat foldStep; decide
/-- NEGATIVE control: the char-2 compression `c1 := run + c2 + c3` is FALSE in characteristic 3 -/
example : ¬ (∀ (run : ZMod 3) (msg : FrontMsg (ZMod 3)) (Y : ZMod 3),
    R05.frontHat run msg 0 + R05.frontHat run msg 1 = run ∧
      frontStep run msg Y = R05.frontHat run msg Y) := by
  unfold R05.frontHat frontStep; decide
/-- rev 3 (D5): `R05.front` now REQUIRES `[CharP F 2]`, so it no longer elaborates at `ZMod 3` -/
example : R05.front (F := ZMod 2) → True := fun _ => trivial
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

/-! (c) the code hypotheses are real premises: the zero code (admissible shape) fails U -/
example : ¬ (levelCode (fun _ _ _ _ => (0 : GF8)) (shapeN12.levelAt 0)).U := by
  intro h
  have h1 := h 1 (fun _ _ => 1) (fun _ _ => 0)
    (fun hc => one_ne_zero (congrFun (congrFun hc 0) ⟨0, by decide⟩))
  simp [LevelCode.encI, LevelCode.enc, disagreeRows, levelCode] at h1
  exact absurd h1 (by decide)

/-! (d) named targets imply contract targets; frozen forms agree -/
section Implications
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) (C : ClaimFamily F p q P.shape)
    (ca : CACounts) (ca2 : ℕ) (h : S06.Target P idx decCol prover verifier κ C ca ca2)
    (hc : CodeHyps P.code P.shape ca ca2)
    (hd : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    Zook.Char2.Capstone.Generic.Targets.knowledgeFor (mkModel P idx prover verifier κ) := by
  obtain ⟨hterm, h⟩ := h hc hd
  exact ⟨Unit, inferInstance, inferInstance, _, _, h⟩

set_option synthInstance.maxHeartbeats 400000 in
example (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) (Psi : M02.PsiFn F p q P.shape)
    (canon : M02.CanonFn F p q P.shape)
    (h : privacyWithFor (mkModel P idx prover verifier κ) (Chals F p q P.shape × SimCoins F (ell p q) P.shape)
      (M03.simOf verifier Psi canon)) :
    Zook.Char2.Capstone.Generic.Targets.privacyFor (mkModel P idx prover verifier κ) :=
  ⟨_, inferInstance, inferInstance, _, h⟩

example {sh : Shape} (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K)
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) :
    EB b decCol prover verifier = extractVia p q sh (fun y => extractCore decCol (enc b sh.level0.n sh.level0.K)
      (sh.level0.n - sh.level0.rad) (wpart sh.level0 q) 0 y) := rfl

example (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) :
    (mkModel P idx prover verifier κ).protocol.rounds = roundsOf p q P.shape ∧
      (mkModel P idx prover verifier κ).bounds.privacyError = (fun _ => 0) ∧
      (mkModel P idx prover verifier κ).bounds.queries = queries p q P.shape := ⟨rfl, rfl, rfl⟩

/-- the generic capstone target unfolds to `Contract ∧ BoundsValid` of the SAME model (+ named targets) -/
example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (C : ClaimFamily F p q P.shape) (Psi : M02.PsiFn F p q P.shape)
    (canon : M02.CanonFn F p q P.shape) (ca : CACounts) (ca2 : ℕ)
    (h : H00.Target P idx decCol prover verifier C Psi canon ca ca2)
    (hc : CodeHyps P.code P.shape ca ca2)
    (hd : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol)
    (hb : V03.budgetHyp ca ca2 P) :
    (mkModel P idx prover verifier (declaredLedger ca ca2 q P.shape)).Capstone := (h hc hd hb).1

end Implications

/-! (e) every protocol-level target elaborates at a concrete GF(2^8) instance (placeholder slots) -/
section Concrete
noncomputable local instance : DecidableEq Zook.Char2.Capstone.Field128 := Classical.decEq _
noncomputable def idx0 : SparseIndex GF8 1 1 := ⟨[], [], []⟩
noncomputable def prover0 : ProverFn GF8 1 1 shapeN12 := fun _ _ _ _ _ _ => 0
def verifier0 : QueryFn GF8 1 1 shapeN12 := fun _ _ => .done true
def κ0 : Ledger GF8 1 := fun _ _ => 0
def C0 : ClaimFamily GF8 1 1 shapeN12 := fun _ _ _ _ => true
def dec0 : ColDecoder GF8 shapeN12.level0.n shapeN12.level0.K := fun _ => none

example : Prop := S06.Target paramsGeneric idx0 dec0 prover0 verifier0 κ0 C0 (caOf .factor1) 16
example : Prop := I04.Target paramsGeneric dec0 prover0 verifier0
example : Prop := I05.Target idx0.denote paramsGeneric.code dec0 prover0 verifier0 C0
example : Prop := S05.Target idx0.denote paramsGeneric.code dec0 prover0 verifier0 C0
example : Prop := P02.Target idx0.denote paramsGeneric.code prover0 verifier0 C0
example : Prop := P03.Target idx0.denote paramsGeneric.code prover0 verifier0 C0
example : Prop := P00.Target idx0.denote paramsGeneric.code prover0
example : Prop := S01.Target paramsGeneric idx0 prover0 verifier0 κ0
example : Prop := V01.Target paramsGeneric idx0 prover0 verifier0 κ0
example : Prop := V03.Target paramsGeneric idx0 prover0 verifier0 (caOf .factor1) 16
example : Prop := H00.Target paramsGeneric idx0 dec0 prover0 verifier0 C0 (fun _ _ _ => fun _ _ => 0) (fun _ y => y)
  (caOf .columnUnion) 16
example : Prop := S04.Target paramsGeneric idx0.denote paramsGeneric.code κ0 (caOf .factor1) 16
example : Prop := I06.Target idx0.denote paramsGeneric.code dec0 C0 κ0 (caOf .factor1) 16
example : Prop := C06.Target shapeN12 paramsGeneric.code (caOf .factor1) 16
example : Prop := F04.Target
example : Prop := I07.Target
example : Prop := I02.Target (F := GF8) 1 1 shapeN12
example : Prop := RS.discharge (F := GF8) (p := 1) (q := 1) .factor1
example : Prop := H04.Target .factor1 (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ => .done true)
  (fun _ _ => none) (fun _ _ _ _ _ _ => true) (fun _ _ _ _ _ => fun _ _ => 0) (fun _ _ _ y => y)
/-- G-4 changes only the fold rows; the γ row is `(ca_{S−1}(1) + ca2 + 1)/|F|` -/
example : kappaProfile (caOf .factor1) 16 shapeS2 1 256 (.fold 0 1) = 10 / 256 ∧
    kappaProfile (caOf .columnUnion) 16 shapeS2 1 256 (.fold 0 1) = 10 / 256 ∧
    kappaProfile (caOf .columnUnion) 16 shapeS2 1 256 (.blinders 25) = 25 / 256 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [kappaProfile, caOf, caCount, shapeS2, Shape.levelAt, Shape.last]
/-- rev 5 regression: the P03 counterexample shape (no levels) is NOT admissible, so the new
`Adm` premise of P02/P03/P04/M05.unif excludes it; the generic profile shape is admissible. -/
example : ¬ ShapeAdm (N1 0 0) ⟨[], ⟨0, 4, 0, 1⟩⟩ := by decide
example : ¬ Adm 0 0 ⟨[], ⟨0, 4, 0, 1⟩⟩ := fun h => absurd h.1 (by decide)
example : Adm 1 1 paramsGeneric.shape := paramsGeneric.adm
end Concrete

end G06R2.Sanity

#print axioms G06R2.nativeState
#print axioms G06R2.mkModel
#print axioms G06R2.CodeHyps
#print axioms G06R2.S06.Target
#print axioms G06R2.H00.Target
#print axioms G06R2.RS.discharge
#print axioms G06R2.H04.Target
#print axioms G06R2.LeafCert
