import Zook.Char2.Capstone.Work.V04

/-!
# V04All — the SPEC v3.4 profiles at ALL nine sizes `N = 2^16 … 2^24` (`p = 64`) over GF(2^128)

Extension of V04 (`Zook.Char2/Capstone/Work/V04.lean`, five exhibited sizes, SPEC v3.3.1 rule `μ_s = 4`)
to the SPEC v3.4 profile table (`evidence/G03/SPEC.md` v3.4, sha `35819ee0…`, §2.2 and §13.1;
user decisions §29.2/§29.4/§29.5: Q4 reading (A), every `N = 2^k`, `16 ≤ k ≤ 24`, `p = 64`, one
profile meeting `2^-100` under BOTH G-4 ledgers, `λ_q = 103` at 2^24).

The frozen statements of `Zook.Char2/Capstone/TargetsRev2.lean` rev 7 (`RS.V04shape`, `RS.RSAdmissible`,
`RS.admissibleN`, `RS.V04profile`, `RS.smrExps`) are used UNCHANGED; `RS.V04profile` quantifies over
the frozen five-element list `RS.smrExps`, so the nine-size card is the NEW statement
`V04profileAll` defined here (§5), together with `admissibleNAll` (§4; equal to the frozen
`RS.admissibleN rule allExps`, `admissibleNAll_iff`).

Delivered (namespace `Zook.Char2.Capstone.V04All`):

1. **Data** (§1): the four new SPEC v3.4 §13.1 shapes `smr17`, `smr18`, `smr21`, `smr22` (copied
   from the SPEC table, per level `(μ, B, κ, C, n = 2^d, rad, t)` and `W2 (κ2, n2, rad2, t2)`), and
   the unified nine-size table `allTable` / `allProfile mode` (ONE shape per size for both G-4 modes:
   `smr16, smr17, smr18, smr19, smr20, smr21, smr22, smr23, smr24fb`).
2. **The SPEC v3.4 rule as a Lean function** (§2–§3): a line-by-line transcription of
   `g03_params.sm_profile(p, q, 4, 512, λ, rule="dpmu")` (`μ_0 = 4`, SM-R level 0; at every switch
   the largest `μ_s ∈ {4, 3, 2, 1}` with `2^{μ_s} ∣ B_{s−1}` and `κ_s ≤ B_s`; `κ = t` fixed points;
   stop at `K_s ≤ 512`; `W2` fixed point) as `genAt λ p q : Out Shape` (`.ok`, the generator's
   `None` = `.no`, and `.abort` = left the generator's domain: fuel exhausted, never reached), and
   `sm_budgeted_both` (least `λ_q ∈ [101, 129]` with a shape and `Σκ ≤ 2^-100` under BOTH ledgers)
   as `lamAll`; `allRule p q` is the selected shape (`noShape`, the empty shape, when there is none).
   Every query count it outputs is the SPEC's least `t` (`genAt_t_spec`, for ALL inputs).
3. **The grid** `6 ≤ k ≤ 24` × `λ_q ∈ [101, 129]` (§4, `gridAll`, kernel): never `.abort`; a shape
   exists iff `16 ≤ k`, except `λ_q ≥ 118` at 2^17 and `λ_q ≥ 119` at 2^21; every shape produced is
   RS-admissible. In particular NO shape at `6 ≤ k ≤ 15` for any `λ_q` (`noShapeBelow`), and
   `admissibleNAll allRule` / `RS.admissibleN allRule allExps`.
4. **The rule's output IS the data table** (`rule_eq_allTable`, `rule_eq_allProfile`), with
   `λ_q = 101, 102, 102, 102, 102, 102, 102, 102, 103` (`lamAll_table`).
5. **The nine-size card** (§5): `V04profileAll mode {} (allProfile mode)` for BOTH modes (default Q4
   reading (A), bound 512), the frozen `RS.V04profile` at the unified table, readings (B) pass, (C)
   fails (at 2^16/17/20/21/24; passes at 2^18/19/22/23), per-size terminal cells.
6. **No numeric premise left open** (§6): `rsParamsAll mode k h16 h24 : RSParams Field128 64 (2^k−64)`
   and `h04_premisesAll` (`p + q ≤ 2^24`, budget `2^-100`, `V03.budgetHyp`).
7. **Cost table** (§7) from the interface counters and the exact ledger brackets to `10^-6`, equal
   to SPEC v3.4 §0/§13.1.

NOT claimed: any `N` other than `2^k`, `16 ≤ k ≤ 24`; any `p ≠ 64`; non-powers of two; other
rules (the v3.3.1 `μ_s = 4` rule is V04's); Q4 reading (C); compiled security; bytes/time.

No `sorry`, no `axiom`, no `native_decide` (`decide +kernel` over exact naturals/rationals only).
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.V04All
open Zook.Char2.Capstone

/-! ## 1. Data: the SPEC v3.4 §13.1 shapes and the unified nine-size table -/

section Data
open G06R2.Profiles

/-- SPEC v3.4 §13.1, `N = 2^17`, `λ_q = 102`, `μ = 4, 4, 1`: levels `(μ, B, κ, C, n, rad, t)`
`(4,8192,152,0,2^15,12212,152)`, `(4,512,130,10,2^12,1722,130)`, `(1,256,146,70,2^11,788,146)`;
`W2 (κ2, K2, d2, rad2, t2) = (136,158,10,433,129)` -/
def smr17 : Shape where
  levels := [lv 4 8192 152 0 32768 12212 152, lv 4 512 130 10 4096 1722 130,
             lv 1 256 146 70 2048 788 146]
  aux := { κ2 := 136, n2 := 1024, rad2 := 433, t2 := 129 }

/-- SPEC v3.4 §13.1, `N = 2^18`, `λ_q = 102`, `μ = 4, 4, 3`: `(4,16384,152,0,2^16,24500,152)`,
`(4,1024,127,10,2^13,3515,127)`, `(3,128,127,18,2^11,887,125)`; `W2 = (143,169,10,427,132)` -/
def smr18 : Shape where
  levels := [lv 4 16384 152 0 65536 24500 152, lv 4 1024 127 10 8192 3515 127,
             lv 3 128 127 18 2048 887 125]
  aux := { κ2 := 143, n2 := 1024, rad2 := 427, t2 := 132 }

/-- SPEC v3.4 §13.1, `N = 2^21`, `λ_q = 102`, `μ = 4, 4, 4, 1`: `(4,131072,151,0,2^19,196532,151)`,
`(4,8192,124,10,2^16,28605,124)`, `(4,512,130,9,2^12,1722,130)`, `(1,256,146,70,2^11,788,146)`;
`W2 = (151,181,10,421,134)` -/
def smr21 : Shape where
  levels := [lv 4 131072 151 0 524288 196532 151, lv 4 8192 124 10 65536 28605 124,
             lv 4 512 130 9 4096 1722 130, lv 1 256 146 70 2048 788 146]
  aux := { κ2 := 151, n2 := 1024, rad2 := 421, t2 := 134 }

/-- SPEC v3.4 §13.1, `N = 2^22`, `λ_q = 102`, `μ = 4, 4, 4, 3`: `(4,262144,151,1,2^20,393140,151)`,
`(4,16384,124,10,2^17,57277,124)`, `(4,1024,127,9,2^13,3516,127)`, `(3,128,127,17,2^11,888,125)`;
`W2 = (130,164,10,430,130)` -/
def smr22 : Shape where
  levels := [lv 4 262144 151 1 1048576 393140 151, lv 4 16384 124 10 131072 57277 124,
             lv 4 1024 127 9 8192 3516 127, lv 3 128 127 17 2048 888 125]
  aux := { κ2 := 130, n2 := 1024, rad2 := 430, t2 := 130 }

/-- **the unified SPEC v3.4 table** (`N = 2^k`, `16 ≤ k ≤ 24`, `p = 64`): one shape per size meeting
`2^-100` under BOTH G-4 ledgers; 2^24 is `smr24fb` (`λ_q = 103`); `smr16` elsewhere as filler -/
def allTable : ℕ → Shape
  | 17 => smr17
  | 18 => smr18
  | 19 => smr19
  | 20 => smr20
  | 21 => smr21
  | 22 => smr22
  | 23 => smr23
  | 24 => smr24fb
  | _ => smr16

/-- the unified table as a per-mode profile (the SAME shape in both G-4 modes) -/
def allProfile (_mode : G4Mode) : ℕ → Shape := allTable

theorem allProfile_eq (mode : G4Mode) : allProfile mode = allTable := rfl

/-- the nine exponents `16, …, 24` -/
def allExps : List ℕ := [16, 17, 18, 19, 20, 21, 22, 23, 24]

theorem mem_allExps {k : ℕ} : k ∈ allExps ↔ 16 ≤ k ∧ k ≤ 24 := by
  simp only [allExps, List.mem_cons, List.not_mem_nil, or_false]
  constructor <;> intro h <;> omega

theorem smrExps_subset : ∀ k ∈ RS.smrExps, k ∈ allExps := by decide

/-- at the five v3.3.1 sizes the unified table IS V04's column-union table `smrProfileFb` -/
theorem allTable_eq_smrProfileFb : ∀ k ∈ RS.smrExps, allTable k = smrProfileFb k := by
  intro k hk
  rcases V04.mem_smrExps.mp hk with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem allTable_eq_v04table : ∀ k ∈ RS.smrExps, allTable k = V04.table .columnUnion k :=
  allTable_eq_smrProfileFb

/-- … and V04's factor-1 table except at 2^24 (`smr24` there, which fails the column-union ledger) -/
theorem allTable_eq_smrProfile : ∀ k ∈ ([16, 19, 20, 23] : List ℕ), allTable k = smrProfile k := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> rfl

theorem allTable_24_ne_smr24 : allTable 24 ≠ smrProfile 24 := by decide

end Data

/-! ## 2. The SPEC v3.4 rule (option (a): per-level `μ_s`) as a Lean function

Transcription of `evidence/G03/checks/g03_params.py` (sha `377b7d82…`) `sm_profile(p, q, mu=4,
Tmax=512, lam, rule="dpmu")` + `_sm_finish` and `sm_budgeted_both` (SPEC v3.4 §2.2 items 1–6):
* `level(msg, mu_s, nsize)` ↦ `fixLevel λ msg nsize`: `κ = 1`; loop: `K = msg + κ`,
  `n = 2^⌈log₂ 4·(nsize or K)⌉`; `n ≤ K` → `None`; `rad = ⌊(n − K)/2⌋`; `rad = 0` (`δ = 0`) → `None`;
  `t = min_t(δ, λ)`; `t ≤ κ` → return; else `κ := t`;
* level 0: `B_0` = largest power of two `≤ ⌈N1/16⌉`, `C_0 = ⌈(N1 − 16B_0)⁺/16⌉`, `n_0` sized by `B_0`
  (SM-R); `None` or `κ_0 > B_0` → no shape;
* while `K_{s−1} > 512`: for `μ_s = 4, 3, 2, 1`: skip if `2^{μ_s} ∤ B_{s−1}`; `B = B_{s−1}/2^{μ_s}`,
  `C = ⌈(K_{s−1} − B_{s−1})/2^{μ_s}⌉`; take the first with a fixed point and `κ ≤ B`; none → no shape;
* `W2`: `K2 = κ2 + 4 + 2Σμ`, `n2 = 2^⌈log₂ 4K2⌉`, same fixed point;
* `λ_q`: the least `λ ∈ [101, 129]` with a shape whose ledger is `≤ 2^-100` under factor 1 AND
  column union (`sm_budgeted_both` tests column union, which dominates, and asserts factor 1).
Every Python loop becomes a fuelled structural recursion (fixed points 1024, stages 64, `min_t` the
V04 exponential + binary search, proved exact in `V04.minT_spec`); running out of fuel, `min_t`
not found below `2^64`, or the `W2` radius-0 branch (where the SPEC generator would raise) yields
`.abort`, which `gridAll` shows is never reached on the evaluated range. -/

section Rule
open Zook.Char2.Capstone.V04 (dom4 minT smrB0 smrC0 lamGrid TOK)

/-- outcome of a generator step: a value, the SPEC generator's `None` (`no`), or `abort` (left the
generator's domain: fuel exhausted or an unreachable branch; never reached, `gridAll`) -/
inductive Out (α : Type) where
  | ok : α → Out α
  | no : Out α
  | abort : Out α
  deriving DecidableEq, Repr

/-- sequencing (`no`/`abort` propagate) -/
def Out.bind {α β : Type} : Out α → (α → Out β) → Out β
  | .ok a, f => f a
  | .no, _ => .no
  | .abort, _ => .abort

/-- the value of an `ok`, else the default -/
def Out.getD {α : Type} : Out α → α → α
  | .ok a, _ => a
  | .no, d => d
  | .abort, d => d

theorem Out.bind_ok {α β : Type} {x : Out α} {f : α → Out β} {b : β} :
    x.bind f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [Out.bind]

/-- Python `level(msg, mu_s, nsize)`: the `κ = t` fixed point from `κ = 1`; returns
`(κ, n, rad, t)` -/
def fixLevel (lam msg : ℕ) (nsize : Option ℕ) : ℕ → ℕ → Out (ℕ × ℕ+ × ℕ × ℕ)
  | 0, _ => .abort
  | f + 1, kap =>
    let K := msg + kap
    let n := dom4 (nsize.getD K)
    if (n : ℕ) ≤ K then .no
    else
      let rad := ((n : ℕ) - K) / 2
      if rad = 0 then .no
      else
        let t := minT n rad lam
        if t = 0 then .abort
        else if t ≤ kap then .ok (kap, n, rad, t)
        else fixLevel lam msg nsize f t

/-- one level `(μ, body B, κ, carried C, n, rad, t)` from the fixed point with `msg = B + C` -/
def mkLevelOut (lam μ B C : ℕ) (nsize : Option ℕ) : Out LevelShape :=
  (fixLevel lam (B + C) nsize 1024 1).bind fun r =>
    .ok { μ := μ, body := B, κ := r.1, carried := C, n := r.2.1, rad := r.2.2.1, t := r.2.2.2 }

/-- accept a candidate level if it exists and `κ ≤ B`; otherwise fall back to the next candidate -/
def pick (r fallback : Out LevelShape) : Out LevelShape :=
  match r with
  | .ok L => if L.κ ≤ L.body then .ok L else fallback
  | .no => fallback
  | .abort => .abort

/-- one switch from `prev`: the first `μ_s` in the candidate list (`[4, 3, 2, 1]`) with
`2^{μ_s} ∣ B_{s−1}`, a fixed point and `κ_s ≤ B_s` -/
def switchLevel (lam : ℕ) (prev : LevelShape) : List ℕ → Out LevelShape
  | [] => .no
  | μ :: rest =>
    if prev.body % 2 ^ μ = 0 then
      pick (mkLevelOut lam μ (prev.body / 2 ^ μ) ((prev.K - prev.body + (2 ^ μ - 1)) / 2 ^ μ) none)
        (switchLevel lam prev rest)
    else switchLevel lam prev rest

/-- the switch levels `s ≥ 1`, while `K_{s−1} > 512` (Q4 reading (A) stop rule) -/
def stagesAll (lam : ℕ) : ℕ → LevelShape → Out (List LevelShape)
  | 0, _ => .abort
  | f + 1, prev =>
    if prev.K ≤ 512 then .ok []
    else (switchLevel lam prev [4, 3, 2, 1]).bind fun L =>
      (stagesAll lam f L).bind fun Ls => .ok (L :: Ls)

/-- level 0 (SM-R): `μ_0 = 4`, body `B_0`, overflow `C_0`, domain sized by `B_0`; needs `κ_0 ≤ B_0` -/
def level0All (lam p q : ℕ) : Out LevelShape :=
  (mkLevelOut lam 4 (smrB0 p q) (smrC0 p q) (some (smrB0 p q))).bind fun L =>
    if L.κ ≤ L.body then .ok L else .no

/-- the `W2` fixed point `K2 = κ2 + 4 + 2Σμ`, rate ≤ 1/4 including pads -/
def fixAux (lam sumMu : ℕ) : ℕ → ℕ → Out AuxShape
  | 0, _ => .abort
  | f + 1, kap =>
    let K2 := kap + 4 + 2 * sumMu
    let n2 := dom4 K2
    let rad2 := ((n2 : ℕ) - K2) / 2
    if rad2 = 0 then .abort
    else
      let t2 := minT n2 rad2 lam
      if t2 = 0 then .abort
      else if t2 ≤ kap then .ok { κ2 := kap, n2 := n2, rad2 := rad2, t2 := t2 }
      else fixAux lam sumMu f t2

/-- **the SPEC v3.4 generator at a fixed `λ_q`** (`g03_params.sm_profile(…, rule="dpmu")`) -/
def genAt (lam p q : ℕ) : Out Shape :=
  (level0All lam p q).bind fun L0 =>
    (stagesAll lam 64 L0).bind fun Ls =>
      (fixAux lam ((L0 :: Ls).map LevelShape.μ).sum 1024 1).bind fun aux =>
        .ok { levels := L0 :: Ls, aux := aux }

/-- `λ_q` acceptable: a shape exists and its ledger over GF(2^128) is `≤ 2^-100` under BOTH G-4
ledgers (factor 1 and column union) -/
def lamOKAll (p q lam : ℕ) : Bool :=
  match genAt lam p q with
  | .ok sh =>
    decide (V03.closedForm (caOf .factor1) sh.aux.n2 sh (ell p q) (2 ^ 128) ≤ 1 / 2 ^ 100) &&
      decide (V03.closedForm (caOf .columnUnion) sh.aux.n2 sh (ell p q) (2 ^ 128) ≤ 1 / 2 ^ 100)
  | _ => false

/-- `λ_q`: the least acceptable value in `[101, 129]` (`sm_budgeted_both`); `none` if there is none -/
def lamAll (p q : ℕ) : Option ℕ := lamGrid.find? (lamOKAll p q)

/-- the empty shape (no levels): the rule's "no shape" output, never admissible -/
def noShape : Shape := { levels := [], aux := default }

/-- **the SPEC v3.4 profile rule** (`rule` slot of `RS.admissibleN` / `admissibleNAll`): the
generator's shape at the selected `λ_q`; `noShape` when no `λ_q ∈ [101, 129]` works -/
def allRule (p q : ℕ) : Shape :=
  match lamAll p q with
  | some lam => (genAt lam p q).getD noShape
  | none => noShape

theorem not_rsAdmissible_noShape (p q : ℕ) : ¬ RS.RSAdmissible p q noShape :=
  fun h => h.1.1 rfl

/-! ### Faithfulness: every level the generator outputs is a genuine stop of the SPEC fixed point
(`K < n`, `rad = ⌊(n − K)/2⌋ > 0`, `t = min_t ≥ 1`, `t ≤ κ`), for ALL inputs -/

/-- the stop facts of an accepted level -/
def StopFacts (lam : ℕ) (l : LevelShape) : Prop :=
  l.K < (l.n : ℕ) ∧ l.rad = ((l.n : ℕ) - l.K) / 2 ∧ 0 < l.rad ∧ l.t = minT l.n l.rad lam ∧ l.t ≠ 0 ∧
    l.t ≤ l.κ

/-- the stop facts of the accepted `W2` -/
def AuxStopFacts (lam : ℕ) (sh : Shape) : Prop :=
  sh.K2 < (sh.aux.n2 : ℕ) ∧ sh.aux.rad2 = ((sh.aux.n2 : ℕ) - sh.K2) / 2 ∧ 0 < sh.aux.rad2 ∧
    sh.aux.t2 = minT sh.aux.n2 sh.aux.rad2 lam ∧ sh.aux.t2 ≠ 0 ∧ sh.aux.t2 ≤ sh.aux.κ2

theorem fixLevel_ok (lam msg : ℕ) (nsize : Option ℕ) :
    ∀ (f kap κ : ℕ) (n : ℕ+) (rad t : ℕ), fixLevel lam msg nsize f kap = .ok (κ, n, rad, t) →
      n = dom4 (nsize.getD (msg + κ)) ∧ msg + κ < (n : ℕ) ∧ rad = ((n : ℕ) - (msg + κ)) / 2 ∧
        0 < rad ∧ t = minT n rad lam ∧ t ≠ 0 ∧ t ≤ κ
  | 0, _, _, _, _, _, h => by simp [fixLevel] at h
  | f + 1, kap, κ, n, rad, t, h => by
    simp only [fixLevel] at h
    split_ifs at h with h1 h2 h3 h4
    -- (the `no`/`abort` branches are closed by `split_ifs` itself: `Out.no = Out.ok _` is `False`)
    · cases h
      exact ⟨rfl, by omega, rfl, by omega, rfl, h3, h4⟩
    · exact fixLevel_ok lam msg nsize f _ κ n rad t h

theorem mkLevelOut_ok {lam μ B C : ℕ} {nsize : Option ℕ} {L : LevelShape}
    (h : mkLevelOut lam μ B C nsize = .ok L) :
    L.μ = μ ∧ L.body = B ∧ L.carried = C ∧ L.n = dom4 (nsize.getD L.K) ∧ StopFacts lam L := by
  obtain ⟨r, hr, hL⟩ := Out.bind_ok.mp h
  cases hL
  obtain ⟨κ, n, rad, t⟩ := r
  obtain ⟨hn, hlt, hrad, hpos, ht, ht0, hk⟩ := fixLevel_ok lam (B + C) nsize 1024 1 κ n rad t hr
  have hK : B + C + κ = B + κ + C := by omega
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, hpos, ht, ht0, hk⟩
  · show n = dom4 (nsize.getD (B + κ + C)); rw [← hK]; exact hn
  · show B + κ + C < (n : ℕ); omega
  · show rad = ((n : ℕ) - (B + κ + C)) / 2; rw [← hK]; exact hrad

theorem pick_ok {r fb : Out LevelShape} {L : LevelShape} (h : pick r fb = .ok L) :
    (r = .ok L ∧ L.κ ≤ L.body) ∨ fb = .ok L := by
  cases r with
  | ok L' =>
    simp only [pick] at h
    split_ifs at h with hk
    · cases h; exact Or.inl ⟨rfl, hk⟩
    · exact Or.inr h
  | no => exact Or.inr h
  | abort => simp [pick] at h

/-- an accepted switch level: a candidate `μ_s`, exact body reshape `m_s B_s = B_{s−1}`, carried
`C_s = ⌈(K_{s−1} − B_{s−1})/m_s⌉`, `κ_s ≤ B_s`, rate ≤ 1/4 domain, and the stop facts -/
theorem switchLevel_ok (lam : ℕ) (prev : LevelShape) : ∀ (mus : List ℕ) (L : LevelShape),
    switchLevel lam prev mus = .ok L →
      L.μ ∈ mus ∧ L.m * L.body = prev.body ∧ L.carried = (prev.K - prev.body + (L.m - 1)) / L.m ∧
        L.κ ≤ L.body ∧ L.n = dom4 L.K ∧ StopFacts lam L
  | [], L, h => by simp [switchLevel] at h
  | μ :: rest, L, h => by
    simp only [switchLevel] at h
    have ih := switchLevel_ok lam prev rest L
    split_ifs at h with hd
    · rcases pick_ok h with ⟨hm, hk⟩ | hr
      · obtain ⟨hμ, hB, hC, hn, hs⟩ := mkLevelOut_ok hm
        have hm' : L.m = 2 ^ μ := by rw [LevelShape.m, hμ]
        refine ⟨by simp [hμ], ?_, ?_, hk, hn, hs⟩
        · rw [hm', hB]; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
        · rw [hm', hC]
      · obtain ⟨a, b, c, d, e, g⟩ := ih hr
        exact ⟨List.mem_cons_of_mem _ a, b, c, d, e, g⟩
    · obtain ⟨a, b, c, d, e, g⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ a, b, c, d, e, g⟩

/-- the switch levels: consecutive LAY-DP steps, each accepted by `switchLevel`, the last with
`K ≤ 512` -/
theorem stagesAll_ok (lam : ℕ) : ∀ (f : ℕ) (prev : LevelShape) (Ls : List LevelShape),
    stagesAll lam f prev = .ok Ls → ∀ l ∈ Ls, l.μ ∈ [4, 3, 2, 1] ∧ l.κ ≤ l.body ∧ StopFacts lam l
  | 0, _, _, h => by simp [stagesAll] at h
  | f + 1, prev, Ls, h => by
    simp only [stagesAll] at h
    split_ifs at h
    · cases h; intro l hl; simp at hl
    · obtain ⟨L, hL, h'⟩ := Out.bind_ok.mp h
      obtain ⟨Ls', hLs', h''⟩ := Out.bind_ok.mp h'
      cases h''
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · obtain ⟨a, -, -, d, -, g⟩ := switchLevel_ok lam prev _ _ hL
        exact ⟨a, d, g⟩
      · exact stagesAll_ok lam f L Ls' hLs' l hl

theorem level0All_ok {lam p q : ℕ} {L : LevelShape} (h : level0All lam p q = .ok L) :
    L.μ = 4 ∧ L.body = smrB0 p q ∧ L.carried = smrC0 p q ∧ L.n = dom4 (smrB0 p q) ∧ L.κ ≤ L.body ∧
      StopFacts lam L := by
  obtain ⟨L', hL', h'⟩ := Out.bind_ok.mp h
  split_ifs at h' with hk
  -- (the `no` branch is closed by `split_ifs` itself)
  cases h'
  obtain ⟨a, b, c, d, e⟩ := mkLevelOut_ok hL'
  exact ⟨a, b, c, by rw [d]; rfl, hk, e⟩

theorem fixAux_ok (lam sumMu : ℕ) : ∀ (f kap : ℕ) (a : AuxShape), fixAux lam sumMu f kap = .ok a →
    a.κ2 + 4 + 2 * sumMu < (a.n2 : ℕ) ∧ a.rad2 = ((a.n2 : ℕ) - (a.κ2 + 4 + 2 * sumMu)) / 2 ∧ 0 < a.rad2 ∧
      a.t2 = minT a.n2 a.rad2 lam ∧ a.t2 ≠ 0 ∧ a.t2 ≤ a.κ2
  | 0, _, _, h => by simp [fixAux] at h
  | f + 1, kap, a, h => by
    simp only [fixAux] at h
    split_ifs at h with h1 h2 h3
    -- (the `abort` branches are closed by `split_ifs` itself)
    · cases h
      exact ⟨by dsimp only; omega, rfl, by dsimp only; omega, rfl, h2, h3⟩
    · exact fixAux_ok lam sumMu f _ a h

/-- **faithfulness of the generator** (every `λ`, `p`, `q`): an output shape has level 0 per SM-R
(`μ_0 = 4`, `B_0`, `C_0`, `n_0 = 2^⌈log₂ 4B_0⌉`), every level `μ_s ∈ {4,3,2,1}`, `κ_s ≤ B_s` and the
stop facts of its fixed point, and so does `W2` -/
theorem genAt_ok {lam p q : ℕ} {sh : Shape} (h : genAt lam p q = .ok sh) :
    sh.level0.μ = 4 ∧ sh.level0.body = smrB0 p q ∧ sh.level0.carried = smrC0 p q ∧
      sh.level0.n = dom4 (smrB0 p q) ∧
      (∀ l ∈ sh.levels, l.μ ∈ [4, 3, 2, 1] ∧ l.κ ≤ l.body ∧ StopFacts lam l) ∧ AuxStopFacts lam sh := by
  obtain ⟨L0, h0, h1⟩ := Out.bind_ok.mp h
  obtain ⟨Ls, hs, h2⟩ := Out.bind_ok.mp h1
  obtain ⟨a, ha, h3⟩ := Out.bind_ok.mp h2
  cases h3
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := level0All_ok h0
  refine ⟨b1, b2, b3, b4, ?_, fixAux_ok lam _ 1024 1 a ha⟩
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hl
  · exact ⟨by simp [b1], b5, b6⟩
  · exact stagesAll_ok lam 64 L0 Ls hs l hl

/-- **every query count of the generator is the SPEC's least `t`** (all inputs): at every level and
at `W2`, `t ≥ 1`, `(1 − rad/n)^t ≤ 2^-λ` (`V04.TOK`, `V04.TOK_iff`), and no smaller `t ≥ 1` works -/
theorem genAt_t_spec {lam p q : ℕ} {sh : Shape} (h : genAt lam p q = .ok sh) :
    (∀ l ∈ sh.levels, 1 ≤ l.t ∧ TOK l.n l.rad lam l.t ∧ ∀ t, 1 ≤ t → t < l.t → ¬ TOK l.n l.rad lam t) ∧
      (1 ≤ sh.aux.t2 ∧ TOK sh.aux.n2 sh.aux.rad2 lam sh.aux.t2 ∧
        ∀ t, 1 ≤ t → t < sh.aux.t2 → ¬ TOK sh.aux.n2 sh.aux.rad2 lam t) := by
  obtain ⟨-, -, -, -, hl, ha⟩ := genAt_ok h
  refine ⟨fun l hlm => ?_, ?_⟩
  · obtain ⟨-, -, -, ht, ht0, -⟩ := (hl l hlm).2.2
    rw [ht] at ht0 ⊢
    exact V04.minT_spec ht0
  · obtain ⟨-, -, -, ht, ht0, -⟩ := ha
    rw [ht] at ht0 ⊢
    exact V04.minT_spec ht0

/-- the rule's `λ_q` is one of the searched values `101 + i`, `i < 29`, when it exists -/
theorem lamAll_mem {p q lam : ℕ} (h : lamAll p q = some lam) : ∃ i < 29, lam = 101 + i := by
  have hx := List.mem_of_find?_eq_some h
  simp only [lamGrid, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact ⟨i, hi, Nat.add_comm _ _⟩

/-- if the generator has no shape at any `λ_q ∈ [101, 129]`, the rule outputs `noShape` -/
theorem allRule_of_noShape {p q : ℕ} (h : ∀ i < 29, genAt (101 + i) p q = .no) :
    allRule p q = noShape := by
  have hn : lamAll p q = none := by
    unfold lamAll
    rw [List.find?_eq_none]
    intro x hx
    simp only [lamGrid, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [Nat.add_comm i 101]
    simp [lamOKAll, h i hi]
  simp only [allRule, hn]

end Rule

/-! ## 3. The grid `6 ≤ k ≤ 24` × `λ_q ∈ [101, 129]` and the admissible-`N` statement -/

section Grid

/-- grid verdict: `some true` = a shape, RS-admissible; `some false` = the generator's `None`;
`none` = `abort`, or a shape that is not RS-admissible (never, `gridAll`) -/
def verdict (lam p q : ℕ) : Option Bool :=
  match genAt lam p q with
  | .ok sh => if RS.RSAdmissible p q sh then some true else none
  | .no => some false
  | .abort => none

/-- the pattern of `gridAll`: a shape iff `k ≥ 16`, except `λ_q ≥ 118` at 2^17 and `λ_q ≥ 119` at
2^21 (the last `κ` exceeds `B = 256` for every `μ_s`) -/
def expectedAll (k lam : ℕ) : Bool :=
  decide (16 ≤ k) && (k != 17 || decide (lam ≤ 117)) && (k != 21 || decide (lam ≤ 118))

/-- **the whole grid** (kernel): at `p = 64`, `N = 2^k`, `6 ≤ k ≤ 24`, every `λ_q ∈ [101, 129]`: the
generator never aborts, every shape it produces is RS-admissible, and it produces one exactly on
`expectedAll` -/
theorem gridAll : ∀ k, 6 ≤ k → k ≤ 24 → ∀ i < 29,
    verdict (101 + i) 64 (2 ^ k - 64) = some (expectedAll k (101 + i)) := by
  intro k h6 h24
  interval_cases k <;> decide +kernel

theorem verdict_false {lam p q : ℕ} (h : verdict lam p q = some false) : genAt lam p q = .no := by
  unfold verdict at h
  rcases hg : genAt lam p q with sh | _ | _
  · rw [hg] at h
    by_cases hA : RS.RSAdmissible p q sh <;> simp [hA] at h
  · rfl
  · rw [hg] at h
    simp at h

theorem verdict_true {lam p q : ℕ} (h : verdict lam p q = some true) :
    ∃ sh, genAt lam p q = .ok sh ∧ RS.RSAdmissible p q sh := by
  unfold verdict at h
  rcases hg : genAt lam p q with sh | _ | _
  · rw [hg] at h
    by_cases hA : RS.RSAdmissible p q sh
    · exact ⟨sh, rfl, hA⟩
    · simp [hA] at h
  · rw [hg] at h
    simp at h
  · rw [hg] at h
    simp at h

theorem verdict_ne_abort {lam p q : ℕ} {b : Bool} (h : verdict lam p q = some b) :
    genAt lam p q ≠ .abort := by
  intro hg
  unfold verdict at h
  rw [hg] at h
  simp at h

/-- the generator never aborts on the grid (no fuel artefact anywhere) -/
theorem noAbort {k : ℕ} (h6 : 6 ≤ k) (h24 : k ≤ 24) :
    ∀ i < 29, genAt (101 + i) 64 (2 ^ k - 64) ≠ .abort :=
  fun i hi => verdict_ne_abort (gridAll k h6 h24 i hi)

/-- every shape the generator produces on the grid is RS-admissible -/
theorem rsAdmissible_genAt {k : ℕ} (h6 : 6 ≤ k) (h24 : k ≤ 24) {i : ℕ} (hi : i < 29) {sh : Shape}
    (h : genAt (101 + i) 64 (2 ^ k - 64) = .ok sh) : RS.RSAdmissible 64 (2 ^ k - 64) sh := by
  have hv := gridAll k h6 h24 i hi
  cases hb : expectedAll k (101 + i)
  · rw [hb] at hv; rw [verdict_false hv] at h; cases h
  · rw [hb] at hv
    obtain ⟨sh', h', hA⟩ := verdict_true hv
    rw [h] at h'; cases h'; exact hA

/-- **no shape below 2^16** (SPEC v3.4 §2.2): at `N = 2^k`, `6 ≤ k ≤ 15`, `p = 64`, the generator
returns `None` at EVERY `λ_q ∈ [101, 129]` -/
theorem noShapeBelow {k : ℕ} (h6 : 6 ≤ k) (h15 : k ≤ 15) :
    ∀ i < 29, genAt (101 + i) 64 (2 ^ k - 64) = .no := by
  intro i hi
  apply verdict_false
  rw [gridAll k h6 (by omega) i hi]
  have hk : ¬ 16 ≤ k := by omega
  simp [expectedAll, hk]

/-- a shape exists at EVERY `N = 2^k`, `16 ≤ k ≤ 24`, at `λ_q ∈ [101, 117]` -/
theorem shape_of_ge16 {k : ℕ} (h16 : 16 ≤ k) (h24 : k ≤ 24) :
    ∀ i < 17, ∃ sh, genAt (101 + i) 64 (2 ^ k - 64) = .ok sh ∧ RS.RSAdmissible 64 (2 ^ k - 64) sh := by
  intro i hi
  apply verdict_true
  rw [gridAll k (by omega) h24 i (by omega)]
  simp only [expectedAll, Option.some.injEq, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq]
  omega

theorem allRule_below {k : ℕ} (h6 : 6 ≤ k) (h15 : k ≤ 15) : allRule 64 (2 ^ k - 64) = noShape :=
  allRule_of_noShape (noShapeBelow h6 h15)

/-- **the rule's output IS the unified table** at the nine sizes (kernel) -/
theorem rule_eq_allTable : ∀ k, 16 ≤ k → k ≤ 24 → allRule 64 (2 ^ k - 64) = allTable k := by
  intro k h16 h24
  interval_cases k <;> decide +kernel

theorem rule_eq_allProfile (mode : G4Mode) :
    ∀ k, 16 ≤ k → k ≤ 24 → allRule 64 (2 ^ k - 64) = allProfile mode k :=
  rule_eq_allTable

/-- the selected `λ_q` (SPEC v3.4 §13.1): 101, 102 × 7, 103 -/
theorem lamAll_table :
    allExps.map (fun k => lamAll 64 (2 ^ k - 64)) =
      [some 101, some 102, some 102, some 102, some 102, some 102, some 102, some 102, some 103] := by
  decide +kernel

theorem rsAdmissible_allTable : ∀ k, 16 ≤ k → k ≤ 24 → RS.RSAdmissible 64 (2 ^ k - 64) (allTable k) := by
  intro k h16 h24
  interval_cases k <;> decide +kernel

/-- **the admissible-`N` statement for the nine sizes**: at `p = 64`, `N = 2^k`, `6 ≤ k ≤ 24`, the
rule's shape is RS-admissible EXACTLY for `16 ≤ k` -/
def admissibleNAll (rule : ℕ → ℕ → Shape) : Prop :=
  ∀ k, 6 ≤ k → k ≤ 24 → (RS.RSAdmissible 64 (2 ^ k - 64) (rule 64 (2 ^ k - 64)) ↔ 16 ≤ k)

/-- `admissibleNAll` is the FROZEN `RS.admissibleN` with `exps := allExps` -/
theorem admissibleNAll_iff (rule : ℕ → ℕ → Shape) :
    admissibleNAll rule ↔ RS.admissibleN rule allExps := by
  unfold admissibleNAll RS.admissibleN
  refine forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun h24 => ?_
  rw [mem_allExps]
  exact iff_congr Iff.rfl ⟨fun h => ⟨h, h24⟩, fun h => h.1⟩

/-- **`admissibleNAll` for the SPEC v3.4 rule** -/
theorem admissibleNAll_allRule : admissibleNAll allRule := by
  intro k h6 h24
  by_cases hk : 16 ≤ k
  · simp only [hk, iff_true]
    rw [rule_eq_allTable k hk h24]
    exact rsAdmissible_allTable k hk h24
  · simp only [hk, iff_false]
    rw [allRule_below h6 (by omega)]
    exact not_rsAdmissible_noShape _ _

/-- the same in the frozen form `RS.admissibleN allRule allExps` -/
theorem admissibleN_allRule : RS.admissibleN allRule allExps :=
  (admissibleNAll_iff allRule).mp admissibleNAll_allRule

/-- at the five v3.3.1 sizes the v3.4 rule agrees with V04's column-union rule `smrRule .columnUnion` -/
theorem allRule_eq_smrRule : ∀ k ∈ RS.smrExps,
    allRule 64 (2 ^ k - 64) = V04.smrRule .columnUnion 64 (2 ^ k - 64) := by
  intro k hk
  obtain ⟨h16, h24⟩ := mem_allExps.mp (smrExps_subset k hk)
  rw [rule_eq_allTable k h16 h24, V04.rule_eq_table .columnUnion k hk, allTable_eq_v04table k hk]

end Grid

/-! ## 4. The nine-size card `V04profileAll`, both G-4 modes; Q4 readings -/

section Profile

/-- **the nine-size V04 card**: the frozen per-shape clause `RS.V04shape` at every `N = 2^k`,
`16 ≤ k ≤ 24`, `p = 64` (the frozen `RS.V04profile` quantifies over `RS.smrExps` only) -/
def V04profileAll (mode : G4Mode) (acct : TerminalAcct) (prof : ℕ → Shape) : Prop :=
  ∀ k, 16 ≤ k → k ≤ 24 → RS.V04shape mode acct 64 (2 ^ k - 64) (prof k)

/-- **`RS.V04shape` at every size of the unified table under BOTH ledgers** (kernel; default Q4
reading (A), bound 512) -/
theorem v04shape_allTable : ∀ k, 16 ≤ k → k ≤ 24 →
    RS.V04shape .factor1 {} 64 (2 ^ k - 64) (allTable k) ∧
      RS.V04shape .columnUnion {} 64 (2 ^ k - 64) (allTable k) := by
  intro k h16 h24
  interval_cases k <;> (unfold RS.V04shape; decide +kernel)

theorem v04shape_allProfile (mode : G4Mode) :
    ∀ k, 16 ≤ k → k ≤ 24 → RS.V04shape mode {} 64 (2 ^ k - 64) (allProfile mode k) := by
  intro k h16 h24
  cases mode
  · exact (v04shape_allTable k h16 h24).1
  · exact (v04shape_allTable k h16 h24).2

/-- **THE NINE-SIZE CARD**, both G-4 modes, at the unified table -/
theorem v04profileAll (mode : G4Mode) : V04profileAll mode {} (allProfile mode) :=
  v04shape_allProfile mode

theorem v04profileAll_factor1 : V04profileAll .factor1 {} (allProfile .factor1) := v04profileAll _
theorem v04profileAll_columnUnion : V04profileAll .columnUnion {} (allProfile .columnUnion) :=
  v04profileAll _

/-- one table for both ledgers: the same shapes satisfy the card in both modes -/
theorem v04profileAll_both : V04profileAll .factor1 {} allTable ∧ V04profileAll .columnUnion {} allTable :=
  ⟨fun k h16 h24 => (v04shape_allTable k h16 h24).1, fun k h16 h24 => (v04shape_allTable k h16 h24).2⟩

/-- the card for the rule's own output -/
theorem v04profileAll_rule (mode : G4Mode) : V04profileAll mode {} (fun k => allRule 64 (2 ^ k - 64)) := by
  intro k h16 h24
  show RS.V04shape mode {} 64 (2 ^ k - 64) (allRule 64 (2 ^ k - 64))
  rw [rule_eq_allProfile mode k h16 h24]
  exact v04shape_allProfile mode k h16 h24

/-- the nine-size card implies the FROZEN five-size card -/
theorem v04profile_of_all {mode : G4Mode} {acct : TerminalAcct} {prof : ℕ → Shape}
    (h : V04profileAll mode acct prof) : RS.V04profile mode acct prof := by
  intro k hk
  obtain ⟨h16, h24⟩ := mem_allExps.mp (smrExps_subset k hk)
  exact h k h16 h24

/-- the frozen `RS.V04profile` at the unified table, both modes -/
theorem v04profile_allProfile (mode : G4Mode) : RS.V04profile mode {} (allProfile mode) :=
  v04profile_of_all (v04profileAll mode)

/-- **Q4 is a parameter**: for EVERY accounting, the nine-size card holds iff the terminal clause does -/
theorem v04profileAll_iff_terminal (mode : G4Mode) (acct : TerminalAcct) :
    V04profileAll mode acct (allProfile mode) ↔
      ∀ k, 16 ≤ k → k ≤ 24 → TerminalOK acct (allTable k) := by
  constructor
  · intro h k h16 h24; exact (h k h16 h24).2.2.2.1
  · intro h k h16 h24
    obtain ⟨a, b, c, -, e⟩ := v04shape_allProfile mode k h16 h24
    exact ⟨a, b, c, h k h16 h24, e⟩

/-- terminal cells per size `k = 16 … 24`: (A) `u_a = N_S`, (B) body, (C) `N_S + K2` (SPEC §13.1) -/
theorem terminal_allTable :
    allExps.map (fun k => (terminalCells .ua (allTable k), terminalCells .body (allTable k),
      terminalCells .uaPlusU2 (allTable k))) =
    [(403, 256, 554), (472, 256, 630), (273, 128, 442), (262, 128, 437), (403, 256, 578),
      (472, 256, 653), (272, 128, 436), (262, 128, 429), (405, 256, 573)] := by
  decide +kernel

/-- reading (A) (`u_a` incl. pad images), bound 512 — the default `{}`, explicit form -/
theorem v04profileAll_readingA (mode : G4Mode) :
    V04profileAll mode { reading := .ua, bound := 512 } (allProfile mode) := v04profileAll mode

/-- **reading (B)** (body only), bound 512: PASSES at all nine sizes -/
theorem v04profileAll_readingB (mode : G4Mode) :
    V04profileAll mode { reading := .body, bound := 512 } (allProfile mode) := by
  rw [v04profileAll_iff_terminal]
  intro k h16 h24
  interval_cases k <;> decide +kernel

/-- **reading (C)** (`u_a + u2`), bound 512: FAILS (554 at 2^16) -/
theorem not_v04profileAll_readingC (mode : G4Mode) :
    ¬ V04profileAll mode { reading := .uaPlusU2, bound := 512 } (allProfile mode) := by
  rw [v04profileAll_iff_terminal]
  intro h
  have h16 := h 16 le_rfl (by norm_num)
  revert h16
  decide +kernel

/-- reading (C) per size: passes at 2^18, 2^19, 2^22, 2^23 (442/437/436/429), fails at 2^16, 2^17,
2^20, 2^21, 2^24 (554/630/578/653/573) -/
theorem readingC_allTable :
    allExps.map (fun k => decide (TerminalOK { reading := .uaPlusU2, bound := 512 } (allTable k))) =
      [false, false, true, true, false, false, true, true, false] := by
  decide +kernel

end Profile

/-! ## 5. No unresolved numeric premise at the nine profiles (`Adm`, `RSParams`, `budgetHyp`) -/

section Premises

theorem adm_allProfile (mode : G4Mode) {k : ℕ} (h16 : 16 ≤ k) (h24 : k ≤ 24) :
    Adm 64 (2 ^ k - 64) (allProfile mode k) :=
  ⟨by omega, (v04shape_allProfile mode k h16 h24).1⟩

/-- the numeric premise of H00/H04 (`V03.budgetHyp`) for EVERY RS bundle over a field with
`|F| ≥ 2^128` whose shape is the unified profile, with budget `2^-100` (both modes) -/
theorem budgetHyp_of_allProfile {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (mode : G4Mode) {k : ℕ} (h16 : 16 ≤ k) (h24 : k ≤ 24) (P : RSParams F 64 (2 ^ k - 64))
    (hsh : P.shape = allProfile mode k) (hcard : 2 ^ 128 ≤ Fintype.card F)
    (hB : P.knowledgeBudget = 1 / 2 ^ 100) :
    V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams := by
  have h := v04shape_allProfile mode k h16 h24
  rw [← hsh] at h
  exact V03.budgetHyp_of_V04shape P mode {} hcard h hB

noncomputable local instance : DecidableEq Field128 := Classical.decEq _

/-- H04's numeric premise over GF(2^128) at every nine-size profile -/
theorem budgetHyp128All (mode : G4Mode) {k : ℕ} (h16 : 16 ≤ k) (h24 : k ≤ 24)
    (P : RSParams Field128 64 (2 ^ k - 64)) (hsh : P.shape = allProfile mode k)
    (hB : P.knowledgeBudget = 1 / 2 ^ 100) :
    V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams :=
  budgetHyp_of_allProfile mode h16 h24 P hsh field128_fintype_card.ge hB

/-- **the GF(2^128) RS parameter bundle at a nine-size profile** (shape = the unified table,
normalised GF(2^128) basis, default Q4 reading (A), budget `2^-100`) -/
noncomputable def rsParamsAll (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24) :
    RSParams Field128 64 (2 ^ k - 64) where
  field := Profiles.gf128Field
  shape := allProfile mode k
  adm := adm_allProfile mode h16 h24
  rsLevels := (v04shape_allProfile mode k h16 h24).2.1
  rsAux := (v04shape_allProfile mode k h16 h24).2.2.1
  basisIndep := Profiles.gf128_betaIndependent
  terminalOK := (v04shape_allProfile mode k h16 h24).2.2.2.1
  knowledgeBudget := 1 / 2 ^ 100

theorem rsParamsAll_shape (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24) :
    (rsParamsAll mode k h16 h24).shape = allTable k := rfl

/-- one bundle for both ledgers: the two modes' bundles are equal -/
theorem rsParamsAll_mode_indep (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24) :
    rsParamsAll .factor1 k h16 h24 = rsParamsAll .columnUnion k h16 h24 := rfl

theorem le_two_pow_24 {k : ℕ} (h24 : k ≤ 24) : 64 + (2 ^ k - 64) ≤ 2 ^ 24 := by
  have h1 : 2 ^ k ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) h24
  have h2 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
  omega

/-- **H04's premises hold at every nine-size profile, both modes**: `N ≤ 2^24`, budget `2^-100`
and the numeric `V03.budgetHyp` -/
theorem h04_premisesAll (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24) :
    64 + (2 ^ k - 64) ≤ 2 ^ 24 ∧ (rsParamsAll mode k h16 h24).knowledgeBudget = 1 / 2 ^ 100 ∧
      V03.budgetHyp (caOf mode) (rsParamsAll mode k h16 h24).shape.aux.n2
        (rsParamsAll mode k h16 h24).toParams :=
  ⟨le_two_pow_24 h24, rfl, budgetHyp128All mode h16 h24 _ rfl rfl⟩

/-- the frozen V03 budget conclusion (`budgetsFor`) at the GF(2^128) named model, nine sizes -/
theorem budgets_rsParamsAll (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    Zook.Char2.Capstone.Generic.Targets.budgetsFor
      (mkModel (rsParamsAll mode k h16 h24).toParams idx
        (P05.bizookProver (rsParamsAll mode k h16 h24).toParams idx)
        (P05.bizookVerifier (rsParamsAll mode k h16 h24).toParams idx)
        (declaredLedger (caOf mode) (rsParamsAll mode k h16 h24).shape.aux.n2 (2 ^ k - 64)
          (rsParamsAll mode k h16 h24).shape)) :=
  V03.budgets128 (rsParamsAll mode k h16 h24) idx mode {} (v04shape_allProfile mode k h16 h24) rfl

end Premises

/-! ## 6. Cost table from the interface counters (SPEC v3.4 §0/§13.1) -/

section Costs

/-- **the cost table** (kernel): `[S, rounds, reads, oracle cells, proof cells (oracle + explicit),
N_S, K2]` at `k = 16 … 24` (`V04.costRow`: `roundsOf`, `readBound`, `oracleCells`,
`Σ RoundKind.cells` over the schedule, `Shape.NS`, `Shape.K2`) -/
theorem cost_tableAll :
    allExps.map (fun k => V04.costRow k (allTable k)) =
      [[2, 31, 5637, 299008, 299630, 403, 151],
       [3, 34, 5911, 598016, 598719, 472, 158],
       [3, 37, 6375, 1200128, 1200650, 273, 169],
       [3, 39, 7312, 2396160, 2396682, 262, 175],
       [3, 40, 7678, 4755456, 4756122, 403, 175],
       [4, 43, 7932, 9510912, 9511658, 472, 181],
       [4, 46, 8353, 19025920, 19026456, 272, 164],
       [4, 48, 9288, 38047744, 38048278, 262, 167],
       [4, 49, 9757, 76058624, 76059305, 405, 168]] := by
  decide +kernel

/-- per-level fold widths `μ_s` (SPEC §0): 4,4 / 4,4,1 / 4,4,3 / 4,4,4 / 4,4,4 / 4,4,4,1 /
4,4,4,3 / 4,4,4,4 / 4,4,4,4 -/
theorem mus_allTable :
    allExps.map (fun k => (allTable k).levels.map LevelShape.μ) =
      [[4, 4], [4, 4, 1], [4, 4, 3], [4, 4, 4], [4, 4, 4], [4, 4, 4, 1], [4, 4, 4, 3], [4, 4, 4, 4],
        [4, 4, 4, 4]] := by
  decide +kernel

/-- fresh-pad domain growth at the levels `s ≥ 1` (SPEC v3.4 §0 "overhead"):
`Σ_{s ≥ 1} m_s · (n_s − 2^⌈log₂ 4(B_s + C_s)⌉)`, the oracle cells added because the `κ_s` pads push
`K_s` past the rate-1/4 domain of the body plus carried cells -/
def padGrowth (sh : Shape) : ℕ :=
  ((sh.levels.drop 1).map fun l => l.m * ((l.n : ℕ) - (V04.dom4 (l.body + l.carried) : ℕ))).sum

/-- the pads DOUBLE the last level's domain (`2^10 → 2^11`) exactly at 2^18, 2^19, 2^22, 2^23
(8,192 / 16,384 / 8,192 / 16,384 cells); zero growth at the other five sizes -/
theorem padGrowth_allTable :
    allExps.map (fun k => padGrowth (allTable k)) = [0, 0, 8192, 16384, 0, 0, 8192, 16384, 0] := by
  decide +kernel

/-- `lo/10^6 ≤ x ≤ (lo + 1)/10^6` -/
abbrev InBracket6 (x : ℚ) (lo : ℕ) : Prop := (lo : ℚ) / 10 ^ 6 ≤ x ∧ x ≤ ((lo : ℚ) + 1) / 10 ^ 6

/-- the SPEC v3.4 §13.1 exact `10^-6` brackets of `Σκ · 2^100`: `(k, factor-1 lo, column-union lo)` -/
def bracketTable : List (ℕ × ℕ × ℕ) :=
  [(16, 742441, 743197), (17, 617423, 618934), (18, 508931, 511982), (19, 588206, 594332),
   (20, 639555, 651724), (21, 775475, 799813), (22, 736238, 784944), (23, 862099, 959534),
   (24, 502035, 696822)]

/-- **the ledger, bracketed to 10^-6** (kernel, exact ℚ, `V04.ledger mode sh k = Σκ · 2^100` over
GF(2^128)): at every size and under BOTH ledgers, `Σκ · 2^100 ∈ [lo, lo + 1]/10^6` as in SPEC v3.4
§13.1 (all `< 1`, i.e. `Σκ ≤ 2^-100`) -/
theorem ledger_bracketsAll : ∀ r ∈ bracketTable,
    InBracket6 (V04.ledger .factor1 (allTable r.1) r.1) r.2.1 ∧
      InBracket6 (V04.ledger .columnUnion (allTable r.1) r.1) r.2.2 := by
  decide +kernel

/-- the table's read bound is the actual named verifier's total distinct-reads bound (V01), every
path, at every nine-size profile -/
theorem named_readsAll {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {k : ℕ}
    (h16 : 16 ≤ k) (P : Params F 64 (2 ^ k - 64)) (hP : P.shape = allTable k)
    (idx : SparseIndex F 64 (2 ^ k - 64)) (x : Fin 64 → F) (ρ : Chals F 64 (2 ^ k - 64) P.shape)
    (pf : Proofs F 64 (2 ^ k - 64) P.shape) :
    ∑ j, (V00.readSet pf (P05.bizookVerifier P idx x ρ) j).card ≤ readBound k (allTable k) := by
  calc _ ≤ readBound (ell 64 (2 ^ k - 64)) P.shape := V01.total_reads_named P idx x ρ pf
    _ = readBound k (allTable k) := by rw [hP, V03.ell_two_pow k (by omega)]

end Costs

end Zook.Char2.Capstone.V04All
