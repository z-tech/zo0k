import Upstreaming.Folding
import Zook.Char2.Capstone.TargetsRev2

/-!
# R00 — stage relations, retained oracles and the claim chain `C` of `B^sm[Σ]`

Task R00 ("Specify stage relations and retained-oracle invariants"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` (namespace `G06R2`, slot `ClaimFamily`, target `R00.Last`).

Contents.

1. **Total deterministic adapters** (§1): cell readers, the field/τ/switch challenge views fitted to
   statically known shapes (`fitTau`, `fitSwitch`), and ℕ-indexed folds (`foldN`, `foldsN`,
   `natOf2`). They never cast; every agreement with a frozen typed object is a lemma (§5).
2. **Transcript view** `TView` and `viewOf pf ρ` (§2): everything a claim may read, as total
   functions of a prefix `(Π_{≤j}, ρ_{≤j})`. Out-of-prefix rounds read as defaults, so causality is
   by type AND by construction (`viewOf_take`).
3. **Verifier state recomputed from the view** (§3): front public data (`pub`), the decodings
   `D1 = decSpec(W1)` and `D2 = decSpec(W2)` (the ONE pair of analysis decodings every claim uses,
   SPEC §8.5), the stage inputs `stageIn s` (kernel, oracle `O_s`, `σ2^{(s)}`, running claim), the
   per-fold objects and the switch step (SPEC §5, §7.2).
4. **The typed relation chain** `claimAt` and the claim family `chain cs b verifier` (§4), with the
   G06-recommended leaf forms:
   round 1 `C1leaf`; 2..ℓ+2 `frontSumAfter`; λ `PhiLam = 0`; η the batched claim;
   fold `DClaim`; switch `SwitchAfter`; k−1 `CGamma`; k the decision bit.
   **`chain_last`** proves the frozen `G06R2.R00.Last prover verifier (chain cs b verifier)` for
   EVERY prover and verifier (so in particular for the P00/P01 slots once they exist).
5. **Adjacent-interface agreement lemmas** (§5), for each arrow of the chain (I06 consumes them
   with `LeafCert`):
   * view ↔ frozen objects: `W1w_viewOf`, `D1_viewOf_full` (`W1` of the claims = the word `E_B`
     decodes), `fch_viewOf`, `tau_viewOf`, `sw_viewOf` (≡ `ChalView`), `viewOf_take`,
     `viewOf_take_snoc` (the I06 prefix shape), `claimAt_of_kind`, `chain_of_ne`;
   * τ→ε: `C1leaf_iff_mle` (premises `R01.mleAgree`, `R01.resTable`);
   * front rounds and λ: `frontSumAfter_congr`, `frontRun_succ`, `frontSumAfter_full` (code-free);
   * η→first fold: `eta_of_start0` (premises `M01.stageStart`, `C02.decSpecOfU`, level-0 U);
   * fold→fold: `foldClaim_succ` (code-free; `foldN` = frozen `foldCols`);
   * fold end→switch/γ: `foldClaim_end_iff` (premise `M01.maskCoeffEq`), `stageEnd_of_gammaPre`
     (premises `C02.decSpecOfU`, `W2` U);
   * switch→next stage: `switchClaim_iff_start` (premise `M01.stageStart`);
   * `μ_s = 0` stages: `foldClaim_start_end`; level-shape transport: `levelAt_eq_get`,
     `levelAt_zero`, `levelAt_last`;
   * non-degeneracy: `chain_zero`, `chain_one_of_D1_none`.
   Every premise is a frozen G06 target with a named producer; none is a security conclusion.
6. **Stage-certificate inventory** (§6): `Stage`, `Oracle`, `Access`, `retained`, `oracleRound`,
   `stageRound`, and the retained-oracle ordering invariant (INV-3): `retained_fold_before`,
   `retained_switch_before` (premise `G06R2.I02.order`, producer I02), `retained_gamma_before`
   (premise `levels ≠ []`).
7. γ→decision is NOT bridged here: it is HYP-RP (`P01.hypRP`) plus TERM (P01/P03/S05).

No `sorry`, no `axiom`, no `native_decide`. No `Prop` field anywhere: every structure is data.
-/


open IOPContract Zook.Char2.Bsm2 G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.R00

/-! ## 1. Total deterministic adapters -/

section Adapters
variable {F : Type}

/- total cell reader on a string of statically unknown length (`0` outside) -/
export Upstreaming.Folding (cellD)

/-- `τ` fitted to the statically known `ℓ` (zero-extended; identity when the lengths agree) -/
def fitTau [Zero F] (ℓ : ℕ) : Option (Σ ℓ' : ℕ, Fin ℓ' → F) → Fin ℓ → F
  | some ⟨ℓ', c⟩ => fun i => if h : i.val < ℓ' then c ⟨i.val, h⟩ else 0
  | none => fun _ => 0

/-- `(Q, ζ)` fitted to the statically known `(t, n)` (identity when they agree; no cast) -/
def fitSwitch [Zero F] (t : ℕ) (n : ℕ+) :
    Option (Σ (t' : ℕ) (n' : ℕ+), QueryTuple t' n' × (Fin t' → F)) → QueryTuple t n × (Fin t → F)
  | some ⟨t', _, Q, ζ⟩ =>
      (fun u => if h1 : u.val < t' then
          (if h2 : (Q ⟨u.val, h1⟩ : ℕ) < n then ⟨Q ⟨u.val, h1⟩, h2⟩ else ⟨0, n.pos⟩) else ⟨0, n.pos⟩,
       fun u => if h : u.val < t' then ζ ⟨u.val, h⟩ else 0)
  | none => (fun _ => ⟨0, n.pos⟩, fun _ => 0)

theorem fitTau_self [Zero F] (ℓ : ℕ) (c : Fin ℓ → F) : fitTau ℓ (some ⟨ℓ, c⟩) = c := by
  funext i; simp [fitTau, i.isLt]

theorem fitSwitch_self [Zero F] (t : ℕ) (n : ℕ+) (Q : QueryTuple t n) (ζ : Fin t → F) :
    fitSwitch t n (some ⟨t, n, Q, ζ⟩) = (Q, ζ) := by
  aesop (add simp [fitSwitch, Prod.mk.injEq, Zook.Char2.Bsm2.QueryTuple])

variable [Field F]

export Upstreaming.Folding (foldN foldsN natOf2)

omit [Field F] in
/-- `foldN` restricted to `2^r` columns is the frozen `foldCols` (top-bit fold via `foldOnce`) -/
theorem foldN_eq_foldCols {W : Type} [Add W] [SMul F W] (θ : F) (r : ℕ) (g : ℕ → W) :
    (fun c : Fin (2 ^ r) => foldN θ (2 ^ r) g c.val) =
      foldCols θ (fun c : Fin (2 ^ (r + 1)) => g c.val) := by
  funext c
  rfl

end Adapters

/-! ## 2. The transcript view of a prefix -/

/-- Everything a claim may read: cells of round `r` (1-based), the field challenge of round `r`,
`τ`, and the switch challenge of round `r` fitted to `(t, n)`. Data only. -/
structure TView (F : Type) (p q : ℕ) (sh : Shape) where
  cell : ℕ → ℕ → F
  fch : ℕ → F
  tau : Fin (ell p q) → F
  sw : ℕ → (t : ℕ) → (n : ℕ+) → QueryTuple t n × (Fin t → F)

section View
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- the view of a prefix `(Π_1..Π_j, ρ_1..ρ_j)`; rounds outside `1..j` read as defaults -/
def viewOf {j : ℕ} (pf : Seq (ProofString (fun _ => F) (len p q sh)) j)
    (ρ : Seq (Rand F p q sh) j) : TView F p q sh where
  cell r i := if h : 0 < r ∧ r ≤ j then cellD (pf ⟨r - 1, by omega⟩) i else 0
  fch r := if h : 0 < r ∧ r ≤ j then
      (ChalView.asField (roundKind (ell p q) sh (r - 1 + 1)) (ρ ⟨r - 1, by omega⟩)).getD 0 else 0
  tau := if h : 0 < j then fitTau (ell p q) (ChalView.asTau (roundKind (ell p q) sh (0 + 1)) (ρ ⟨0, h⟩))
      else fun _ => 0
  sw r t n := if h : 0 < r ∧ r ≤ j then
      fitSwitch t n (ChalView.asSwitch (roundKind (ell p q) sh (r - 1 + 1)) (ρ ⟨r - 1, by omega⟩))
    else fitSwitch t n none

/-- truncation of a view to rounds `≤ m` -/
def TView.trunc (V : TView F p q sh) (m : ℕ) : TView F p q sh where
  cell r i := if 0 < r ∧ r ≤ m then V.cell r i else 0
  fch r := if 0 < r ∧ r ≤ m then V.fch r else 0
  tau := if 0 < m then V.tau else fun _ => 0
  sw r t n := if 0 < r ∧ r ≤ m then V.sw r t n else fitSwitch t n none

/-- **prefix stability**: the view of a truncated prefix is the truncated view -/
theorem viewOf_take {j : ℕ} (pf : Seq (ProofString (fun _ => F) (len p q sh)) j)
    (ρ : Seq (Rand F p q sh) j) (m : ℕ) (hm : m ≤ j) :
    viewOf (pf.take m hm) (ρ.take m hm) = (viewOf pf ρ).trunc m := by
  simp only [viewOf, TView.trunc, Seq.take]
  congr 1
  · funext r i
    by_cases h : 0 < r ∧ r ≤ m
    · rw [dif_pos h, if_pos h, dif_pos ⟨h.1, h.2.trans hm⟩]
    · rw [dif_neg h, if_neg h]
  · funext r
    by_cases h : 0 < r ∧ r ≤ m
    · rw [dif_pos h, if_pos h, dif_pos ⟨h.1, h.2.trans hm⟩]
    · rw [dif_neg h, if_neg h]
  · by_cases h : 0 < m
    · rw [dif_pos h, if_pos h, dif_pos (lt_of_lt_of_le h hm)]
    · rw [dif_neg h, if_neg h]
  · funext r t n
    by_cases h : 0 < r ∧ r ≤ m
    · rw [dif_pos h, if_pos h, dif_pos ⟨h.1, h.2.trans hm⟩]
    · rw [dif_neg h, if_neg h]

/-- the I06 shape: `C (n+1)` sees the truncation of `C (n+2)`'s view -/
theorem viewOf_take_snoc {n : ℕ} (pf : Seq (ProofString (fun _ => F) (len p q sh)) (n + 2))
    (ρ : Seq (Rand F p q sh) (n + 1)) (c : Rand F p q sh (n + 2)) :
    viewOf (pf.take (n + 1) (Nat.le_succ _)) ρ = (viewOf pf (ρ.snoc c)).trunc (n + 1) := by
  rw [← viewOf_take pf (ρ.snoc c) (n + 1) (Nat.le_succ _)]
  congr 1
  funext j
  exact (snoc_apply_lt ρ c ⟨j.val, by omega⟩ j.isLt).symm

end View

/-! ## 3. Verifier state recomputed from the view (SPEC §4, §5, §7.2; G04 §4.2) -/

/-- stage input: kernel columns `k^{(s,0)}` (column, coordinate), oracle `O_s` (row, column),
`σ2^{(s)}` and the running claim at the stage start. Data only. -/
structure StageIn (F : Type) (K2 : ℕ) where
  ker : ℕ → ℕ → F
  word : ℕ → ℕ → F
  σ2 : Fin K2 → F
  run : F

section Derived
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (V : TView F p q sh)

/-! ### Oracles and the two analysis decodings -/

/-- `W1 = O_0` (round 1) as `n0 × m0` (row-major, the `unflatten` order) -/
def W1w : Fin sh.level0.n → Fin sh.level0.m → F :=
  fun y c => V.cell 1 (y.val * sh.level0.m + c.val)

/-- `W2` (round `ℓ+3`) -/
def W2w : Fin sh.aux.n2 → F := fun y => V.cell (ell p q + 3) y.val

/-- `D1 := dec^{m0}_{δ0}(W1)` (analysis decoder; the same `D1` in every claim) -/
noncomputable def D1 (b : CodeFam F) : Option (Fin sh.level0.m → Fin sh.level0.K → F) :=
  decSpec b sh.level0.n sh.level0.K sh.level0.m sh.level0.rad (W1w V)

/-- `D2 := dec_2(W2)` (analysis decoder; the same `D2` in every claim) -/
noncomputable def D2 (b : CodeFam F) : Option (Fin sh.K2 → F) :=
  (decSpec b sh.aux.n2 sh.K2 1 sh.aux.rad2 (fun y _ => W2w V y)).map (fun v => v 0)

/-! ### Front end -/

/-- `ε` (round 2) -/
def eps : F := V.fch 2
/-- `α_j` (round `2+j`), 0-based index `j−1` -/
def alpha : Fin (ell p q) → F := fun i => V.fch (i.val + 3)
/-- `µ̃` (round 2) -/
def muT : F := V.cell 2 0
/-- `(c_{j,0}, c_{j,2}, c_{j,3})` (round `2+j`) -/
def fmsg : Fin (ell p q) → FrontMsg F :=
  fun i => (V.cell (i.val + 3) 0, V.cell (i.val + 3) 1, V.cell (i.val + 3) 2)

/-- front public data: `λ` (round `ℓ+3`), `η` and `(T, U)` (round `ℓ+4`), `R = run_ℓ` -/
def pub (x : Fin p → F) : FrontPub F p (ell p q) where
  x := x
  τ := V.tau
  ε := eps V
  α := alpha V
  lam := V.fch (ell p q + 3)
  η := V.fch (ell p q + 4)
  T := V.cell (ell p q + 4) 0
  U := V.cell (ell p q + 4) 1
  R := frontRun (muT V) (fmsg V) (alpha V) (ell p q)

/-- the masked front polynomial `Q'` for decoded `W1` data (`w' = wpart D1`, `M' = frontMaskOf D1`) -/
def Qp (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
    (V1 : Fin sh.level0.m → Fin sh.level0.K → F) : (Fin (ell p q) → F) → F :=
  Qfront (ell p q) (eps V) V.tau (rowTable cs x (wpart sh.level0 q V1) .A)
    (rowTable cs x (wpart sh.level0 q V1) .B) (rowTable cs x (wpart sh.level0 q V1) .C)
    (frontMaskOf sh.level0 q (ell p q) V1)

/-! ### Back end -/

/-- `θ_{s,j}` (round `foldIdx s j`) -/
def theta (s j : ℕ) : F := V.fch (foldIdx (ell p q) sh s j)
/-- `(c0, c2)` of fold `(s, j)` -/
def foldMsg (s j : ℕ) : FoldMsg F :=
  (V.cell (foldIdx (ell p q) sh s j) 0, V.cell (foldIdx (ell p q) sh s j) 1)

/-- `θ_{s,1..j}` as a list (the `θs` of `PS`/`stageX`) -/
def thetaList (s j : ℕ) : List F := List.ofFn (fun i : Fin j => theta V s (i.val + 1))
/-- `θ_{s,·}` as a vector (the `θ` of `maskCoeff`/`sigma2Next`) -/
def thetaVec (s : ℕ) : Fin (sh.levelAt s).μ → F := fun i => theta V s (i.val + 1)

variable (st : StageIn F sh.K2)

/-- kernel after `j` folds of stage `s` -/
def kerAt (s j : ℕ) : ℕ → ℕ → F := foldsN (sh.levelAt s).μ (theta V s) j st.ker
/-- oracle `O_s^{(j)}` (rows unchanged, columns folded) -/
def wordAt (s j : ℕ) : ℕ → ℕ → F := fun y => foldsN (sh.levelAt s).μ (theta V s) j (st.word y)
/-- running claim after `j` folds of stage `s` (`c1 := run + c2`) -/
def runAt (s : ℕ) : ℕ → F
  | 0 => st.run
  | j + 1 => foldStep (runAt s j) (foldMsg V s (j + 1)) (theta V s (j + 1))

/-- `σ2^{(s+1)} = (∏θ)σ2^{(s)} + coeff(M_s(θ))` (INV-2) -/
def σ2End (s : ℕ) : Fin sh.K2 → F :=
  sigma2Next (sh.aux.κ2 + sh.maskOffset s) (sh.levelAt s).μ st.σ2 (thetaVec V s)
/-- stage-end kernel `k'` typed at a level shape `l` -/
def kEnd (l : LevelShape) (s : ℕ) : Fin l.K → F := fun i => kerAt V st s (sh.levelAt s).μ 0 i.val
/-- fully folded single-column word `F_s` typed at `l` -/
def FEnd (l : LevelShape) (s : ℕ) : Fin l.n → F := fun y => wordAt V st s (sh.levelAt s).μ y.val 0
/-- running claim at the stage end -/
def runEnd (s : ℕ) : F := runAt V st s (sh.levelAt s).μ

/-- `(Q_s, ζ_s)` at the level-`s` shape -/
def swChal (s : ℕ) : QueryTuple (sh.levelAt s).t (sh.levelAt s).n × (Fin (sh.levelAt s).t → F) :=
  V.sw (switchIdx (ell p q) sh s) (sh.levelAt s).t (sh.levelAt s).n

/-- the switch `s → s+1` (SPEC §5 Switch, §7.2): new oracle `O_{s+1}`, LAY-DP kernel with zero
pads, `run += Σ ζ_q F_s[Q_q]`, `σ2` after stage `s` -/
def switchStep (b : CodeFam F) (s : ℕ) : StageIn F sh.K2 where
  ker := natOf2 (switchKernel b (sh.levelAt s) (sh.levelAt (s + 1)) (kEnd V st (sh.levelAt s) s)
    (swChal V s).1 (swChal V s).2)
  word := fun y c => V.cell (switchIdx (ell p q) sh s) (y * (sh.levelAt (s + 1)).m + c)
  σ2 := σ2End V st s
  run := runEnd V st s + ∑ u, (swChal V s).2 u * FEnd V st (sh.levelAt s) s ((swChal V s).1 u)

variable (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) (x : Fin p → F)

/-- stage 0 starts after `η`: kernel `σ1`, oracle `W1`, `σ2 = σ2Init`, claim `µ` -/
def start0 : StageIn F sh.K2 where
  ker := natOf2 (sigma1 cs (pub V x) sh.level0)
  word := fun y c => V.cell 1 (y * sh.level0.m + c)
  σ2 := sigma2Init (pub V x) sh
  run := muBatch cs (pub V x)

/-- stage inputs, by recursion over the switches -/
def stageIn : ℕ → StageIn F sh.K2
  | 0 => start0 V cs x
  | s + 1 => switchStep V (stageIn s) b s

end Derived

/-! ## 4. The typed relation chain and the claim family -/

section Chain
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (V : TView F p q sh) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
  (x : Fin p → F)

/-- fold claim `D_{s,j}` at level shape `l` (SPEC §8.2; leaf form `DClaim`) -/
def foldClaim (l : LevelShape) (s j : ℕ) (st : StageIn F sh.K2) (f2 : Fin sh.K2 → F) : Prop :=
  DClaim b l j (l.μ - j) (fun y c => wordAt V st s j y.val c.val) (fun c i => kerAt V st s j c.val i.val)
    (stageMaskOf sh f2 s l.μ) (thetaList V s j) (∑ i, f2 i * st.σ2 i) (runAt V st s j)

/-- padded switch claim `D_{s+1,0}` at level shapes `l, l'` (leaf form `SwitchAfter`) -/
def switchClaim (l l' : LevelShape) (s : ℕ) (st : StageIn F sh.K2) (f2 : Fin sh.K2 → F) : Prop :=
  SwitchAfter b l l' (fun y c => V.cell (switchIdx (ell p q) sh s) (y.val * l'.m + c.val))
    (kEnd V st l s) (∑ i, f2 i * σ2End V st s i) (runEnd V st s) (FEnd V st l s)
    (V.sw (switchIdx (ell p q) sh s) l.t l.n).1 (V.sw (switchIdx (ell p q) sh s) l.t l.n).2

/-- `C_γ` at the last level shape `la` (leaf form `CGamma`; blinder string `G_a ‖ G2 ‖ µ'`) -/
def gammaClaim (la : LevelShape) (st : StageIn F sh.K2) : Prop :=
  CGamma b la sh.aux.n2 sh.K2 sh.aux.rad2
    (fun y => V.cell (blindIdx (ell p q) sh) y.val) (FEnd V st la (sh.S - 1))
    (fun y => V.cell (blindIdx (ell p q) sh) (la.n + y.val)) (W2w V)
    (kEnd V st la (sh.S - 1)) (σ2End V st (sh.S - 1))
    (V.cell (blindIdx (ell p q) sh) (la.n + sh.aux.n2)) (V.fch (blindIdx (ell p q) sh))
    (runEnd V st (sh.S - 1))

/-- **The typed relation chain, per round kind**: the claim after a round of kind `k`. The
terminal round's claim is the decision bit (handled in `chain`), so here it is `False`. -/
def claimOfKind : RoundKind → Prop
  | .commitW1 _ _ => ∃ V1, D1 V b = some V1 ∧ C1leaf cs x (wpart sh.level0 q V1) V.tau
  | .maskSum => ∃ V1, D1 V b = some V1 ∧
      frontSumAfter (Qp V cs x V1) (alpha V) 0 = frontRun (muT V) (fmsg V) (alpha V) 0
  | .front j => ∃ V1, D1 V b = some V1 ∧
      frontSumAfter (Qp V cs x V1) (alpha V) j = frontRun (muT V) (fmsg V) (alpha V) j
  | .commitW2 _ => ∃ V1 f2, D1 V b = some V1 ∧ D2 V b = some f2 ∧
      PhiLam cs (pub V x) (wpart sh.level0 q V1) (frontMaskOf sh.level0 q (ell p q) V1) (auxOf sh f2) = 0
  | .gadget => ∃ V1 f2, D1 V b = some V1 ∧ D2 V b = some f2 ∧
      (∑ c, ∑ i, V1 c i * sigma1 cs (pub V x) sh.level0 c i) + (∑ i, f2 i * sigma2Init (pub V x) sh i) =
        muBatch cs (pub V x)
  | .fold s j => ∃ f2, D2 V b = some f2 ∧ foldClaim V b (sh.levelAt s) s j (stageIn V cs b x s) f2
  | .switch s _ _ _ => ∃ f2, D2 V b = some f2 ∧
      switchClaim V b (sh.levelAt s) (sh.levelAt (s + 1)) s (stageIn V cs b x s) f2
  | .blinders _ => gammaClaim V b sh.last (stageIn V cs b x (sh.S - 1))
  | .terminal _ _ _ _ _ => False
  | .barrier => False

/-- the claim after round `r`, dispatched on the FROZEN `roundKind` -/
def claimAt (r : ℕ) : Prop := claimOfKind V cs b x (roundKind (ell p q) sh r)

/-- per-kind unfolding: with an I02 kind equation the claim is the kind's leaf-form claim -/
theorem claimAt_of_kind {r : ℕ} {k : RoundKind} (h : roundKind (ell p q) sh r = k) :
    claimAt V cs b x r ↔ claimOfKind V cs b x k := by
  rw [claimAt, h]

end Chain

section Family
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

open Classical in
/-- **The R00 claim family** (slot `ClaimFamily`): total, Boolean, causal by type and by
construction (`C j` reads `viewOf` of its own prefix). `C k` is the decision bit of the verifier;
every other `C r` is `claimAt r`. It depends on the constraint system `cs`, the code family `b`
and the verifier, never on the prover. -/
noncomputable def chain (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (verifier : QueryFn F p q sh) : ClaimFamily F p q sh :=
  fun j x pf ρ =>
    if h : j = roundsOf p q sh then
      ((verifier x (cast (congrArg (Seq (Rand F p q sh)) h) ρ)).run
        (cast (congrArg (Seq (ProofString (fun _ => F) (len p q sh))) h) pf)).1
    else decide (claimAt (viewOf pf ρ) cs b x j)

/-- **R00.Last** (frozen `G06R2.R00.Last`) for EVERY prover and verifier slot: the chain's last
claim is the decision bit of `mkIOP prover verifier`. -/
theorem chain_last (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) [CharP F 2] :
    G06R2.R00.Last prover verifier (chain cs b verifier) := by
  intro x pf ρ
  show (if h : roundsOf p q sh = roundsOf p q sh then _ else _) = _
  rw [dif_pos rfl]
  rfl

open Classical in
/-- every non-terminal claim is `claimAt` of the prefix's view -/
theorem chain_of_ne (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (verifier : QueryFn F p q sh) {j : ℕ} (hj : j ≠ roundsOf p q sh) (x : Fin p → F)
    (pf : Seq (ProofString (fun _ => F) (len p q sh)) j) (ρ : Seq (Rand F p q sh) j) :
    chain cs b verifier j x pf ρ = true ↔ claimAt (viewOf pf ρ) cs b x j := by
  simp only [chain, dif_neg hj, decide_eq_true_eq]

theorem one_lt_roundsOf (p q : ℕ) (sh : Shape) : 1 < roundsOf p q sh := by
  simp [roundsOf, schedule, frontRounds]

/-- **non-degeneracy**: if `W1` does not decode, the round-1 claim is `false` (so `chainBad`'s
round-1 event and the `C1leaf` row are genuinely constrained; `C` is not constant) -/
theorem chain_one_of_D1_none (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (verifier : QueryFn F p q sh) (x : Fin p → F)
    (pf : Seq (ProofString (fun _ => F) (len p q sh)) 1) (ρ : Seq (Rand F p q sh) 1)
    (h : D1 (viewOf pf ρ) b = none) : chain cs b verifier 1 x pf ρ = false := by
  have hk : (1 : ℕ) ≠ roundsOf p q sh := Nat.ne_of_lt (one_lt_roundsOf p q sh)
  simp only [chain, dif_neg hk, decide_eq_false_iff_not]
  rw [claimAt, roundKind_one]
  simp [claimOfKind, h]

end Family

/-! ## 5. Adjacent-interface agreement lemmas and deterministic adapters -/

section Bridges
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-! ### View adapters against the frozen typed objects -/

theorem W1w_viewOf {j : ℕ} (pf : Seq (ProofString (fun _ => F) (len p q sh)) j)
    (ρ : Seq (Rand F p q sh) j) (hj : 0 < j) :
    W1w (viewOf pf ρ) = firstWordOf (pf ⟨0, hj⟩) := by
  funext y c
  have hlt : y.val * sh.level0.m + c.val < len p q sh 1 := by
    rw [len_one]; nlinarith [y.isLt, c.isLt]
  have h1 : (0 < 1 ∧ 1 ≤ j) := ⟨Nat.one_pos, hj⟩
  simp only [W1w, viewOf, dif_pos h1, firstWordOf, unflatten, cellD]
  rw [dif_pos hlt]
  congr 1
  apply Fin.ext
  simp [finProdFinEquiv]
  ring

theorem fch_viewOf {j : ℕ} (pf : Seq (ProofString (fun _ => F) (len p q sh)) j)
    (ρ : Seq (Rand F p q sh) j) (r : ℕ) (hr : r < j) :
    (viewOf pf ρ).fch (r + 1) = (ChalView.asField (roundKind (ell p q) sh (r + 1)) (ρ ⟨r, hr⟩)).getD 0 := by
  have h1 : 0 < r + 1 ∧ r + 1 ≤ j := ⟨Nat.succ_pos r, hr⟩
  simp only [viewOf, dif_pos h1]
  rfl

theorem tau_viewOf {j : ℕ} (pf : Seq (ProofString (fun _ => F) (len p q sh)) j)
    (ρ : Seq (Rand F p q sh) j) (hj : 0 < j) (τ : Fin (ell p q) → F)
    (h : ChalView.asTau (roundKind (ell p q) sh 1) (ρ ⟨0, hj⟩) = some ⟨ell p q, τ⟩) :
    (viewOf pf ρ).tau = τ := by
  simp only [viewOf, dif_pos hj]
  erw [h]
  exact fitTau_self _ τ

theorem sw_viewOf {j : ℕ} (pf : Seq (ProofString (fun _ => F) (len p q sh)) j)
    (ρ : Seq (Rand F p q sh) j) (r : ℕ) (hr : r < j) (t : ℕ) (n : ℕ+)
    (e : QueryTuple t n × (Fin t → F))
    (h : ChalView.asSwitch (roundKind (ell p q) sh (r + 1)) (ρ ⟨r, hr⟩) = some ⟨t, n, e⟩) :
    (viewOf pf ρ).sw (r + 1) t n = e := by
  have h1 : 0 < r + 1 ∧ r + 1 ≤ j := ⟨Nat.succ_pos r, hr⟩
  simp only [viewOf, dif_pos h1]
  show fitSwitch t n (ChalView.asSwitch (roundKind (ell p q) sh (r + 1)) (ρ ⟨r, hr⟩)) = e
  rw [h]
  exact fitSwitch_self t n e.1 e.2


/-! ### Fold interfaces (code-free; M01 facts as premises where needed) -/

theorem thetaList_zero (V : TView F p q sh) (s : ℕ) : thetaList V s 0 = [] := rfl

theorem thetaList_succ (V : TView F p q sh) (s j : ℕ) :
    thetaList V s (j + 1) = thetaList V s j ++ [theta V s (j + 1)] := by
  rw [thetaList, thetaList, List.ofFn_succ', List.concat_eq_append]
  rfl

omit [Fintype F] [DecidableEq F] in
theorem foldN_eq_foldCols' {W : Type} [Add W] [SMul F W] (θ : F) (μ j r : ℕ) (hr : r = μ - (j + 1))
    (g : ℕ → W) :
    (fun c : Fin (2 ^ r) => foldN θ (2 ^ (μ - (j + 1))) g c.val) =
      foldCols θ (fun c : Fin (2 ^ (r + 1)) => g c.val) := by
  subst hr; exact foldN_eq_foldCols θ _ g

/-- **fold → fold** (leaf form of `LeafCert .fold`): the claim after fold `(s, j+1)` is
`DClaim` on `foldCols θ` of the `j`-fold objects, `θs ++ [θ]` and `foldStep` -/
theorem foldClaim_succ (b : CodeFam F) (V : TView F p q sh) (l : LevelShape) (s j : ℕ)
    (st : StageIn F sh.K2) (f2 : Fin sh.K2 → F) (hl : l.μ = (sh.levelAt s).μ) :
    foldClaim V b l s (j + 1) st f2 ↔
      DClaim b l (j + 1) (l.μ - (j + 1))
        (fun y => foldCols (theta V s (j + 1))
          (fun c : Fin (2 ^ (l.μ - (j + 1) + 1)) => wordAt V st s j y.val c.val))
        (foldCols (theta V s (j + 1))
          (fun (c : Fin (2 ^ (l.μ - (j + 1) + 1))) (i : Fin l.K) => kerAt V st s j c.val i.val))
        (stageMaskOf sh f2 s l.μ) (thetaList V s j ++ [theta V s (j + 1)]) (∑ i, f2 i * st.σ2 i)
        (foldStep (runAt V st s j) (foldMsg V s (j + 1)) (theta V s (j + 1))) := by
  have hr : l.μ - (j + 1) = (sh.levelAt s).μ - (j + 1) := by rw [hl]
  have hw : (fun (y : Fin l.n) (c : Fin (2 ^ (l.μ - (j + 1)))) => wordAt V st s (j + 1) y.val c.val) =
      fun y => foldCols (theta V s (j + 1))
        (fun c : Fin (2 ^ (l.μ - (j + 1) + 1)) => wordAt V st s j y.val c.val) := by
    funext y
    exact foldN_eq_foldCols' (theta V s (j + 1)) (sh.levelAt s).μ j _ hr (wordAt V st s j y.val)
  have hk : (fun (c : Fin (2 ^ (l.μ - (j + 1)))) (i : Fin l.K) => kerAt V st s (j + 1) c.val i.val) =
      foldCols (theta V s (j + 1))
        (fun (c : Fin (2 ^ (l.μ - (j + 1) + 1))) (i : Fin l.K) => kerAt V st s j c.val i.val) := by
    have := foldN_eq_foldCols' (theta V s (j + 1)) (sh.levelAt s).μ j _ hr (kerAt V st s j)
    funext c i
    have h2 := congrFun (congrFun this c) i.val
    simp only [foldCols, foldOnce] at h2 ⊢
    simp only [Pi.add_apply, Pi.smul_apply] at h2 ⊢
    exact h2
  rw [foldClaim, hw, hk, thetaList_succ]
  rfl

/-- **switch → next stage start** (SM1 form, premise `M01.stageStart`, producer M01): the padded
switch claim is the stage-`(s+1)` start claim `D_{s+1,0}` in fold form at `j = 0` -/
theorem switchClaim_iff_start (hst : M01.stageStart (F := F)) (b : CodeFam F) (V : TView F p q sh)
    (s : ℕ) (st : StageIn F sh.K2) (f2 : Fin sh.K2 → F) :
    foldClaim V b (sh.levelAt (s + 1)) (s + 1) 0 (switchStep V st b s) f2 ↔
      switchClaim V b (sh.levelAt s) (sh.levelAt (s + 1)) s st f2 := by
  have hker : ∀ (v : Fin (sh.levelAt (s + 1)).m → Fin (sh.levelAt (s + 1)).K → F),
      (∑ c : Fin (sh.levelAt (s + 1)).m, ∑ i : Fin (sh.levelAt (s + 1)).K,
          v c i * kerAt V (switchStep V st b s) (s + 1) 0 c.val i.val) =
        ∑ c, ∑ i, v c i * switchKernel b (sh.levelAt s) (sh.levelAt (s + 1)) (kEnd V st (sh.levelAt s) s)
          (V.sw (switchIdx (ell p q) sh s) (sh.levelAt s).t (sh.levelAt s).n).1
          (V.sw (switchIdx (ell p q) sh s) (sh.levelAt s).t (sh.levelAt s).n).2 c i := by
    intro v
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    simp [kerAt, foldsN, switchStep, swChal, natOf2, c.isLt, i.isLt]
  simp only [foldClaim, DClaim, switchClaim, SwitchAfter, thetaList_zero]
  constructor
  · rintro ⟨v, hc, hps⟩
    refine ⟨v, hc, ?_⟩
    have e := hst (sh.levelAt (s + 1)).μ (sh.levelAt (s + 1)).K v
      (fun c i => kerAt V (switchStep V st b s) (s + 1) 0 c.val i.val)
      (stageMaskOf sh f2 (s + 1) (sh.levelAt (s + 1)).μ) (∑ i, f2 i * (switchStep V st b s).σ2 i)
    rw [← hker v]
    exact e.symm.trans hps
  · rintro ⟨v, hc, hps⟩
    refine ⟨v, hc, ?_⟩
    have e := hst (sh.levelAt (s + 1)).μ (sh.levelAt (s + 1)).K v
      (fun c i => kerAt V (switchStep V st b s) (s + 1) 0 c.val i.val)
      (stageMaskOf sh f2 (s + 1) (sh.levelAt (s + 1)).μ) (∑ i, f2 i * (switchStep V st b s).σ2 i)
    refine e.trans (Eq.trans ?_ hps)
    congr 1
    exact hker v


omit [Fintype F] [DecidableEq F] in
/-- reindexing of the `M_s` block of `σ2` (the cells `[off, off+2μ)`) -/
theorem sum_block_reindex {K : ℕ} (f : Fin K → F) (off μ : ℕ) (g : Fin (2 * μ) → F) :
    (∑ i : Fin K, f i * (if h : off ≤ i.val ∧ i.val < off + 2 * μ then g ⟨i.val - off, by omega⟩ else 0)) =
      ∑ i' : Fin (2 * μ), vecD f (off + i'.val) * g i' := by
  have hL : ∀ i : Fin K, f i * (if h : off ≤ i.val ∧ i.val < off + 2 * μ then g ⟨i.val - off, by omega⟩ else 0) =
      ∑ i' : Fin (2 * μ), if i.val = off + i'.val then f i * g i' else 0 := by
    intro i
    by_cases h : off ≤ i.val ∧ i.val < off + 2 * μ
    · rw [dif_pos h, Finset.sum_eq_single ⟨i.val - off, by omega⟩]
      · rw [if_pos (by simp; omega)]
      · intro i' _ hne
        rw [if_neg]
        intro he; apply hne; ext; simp; omega
      · simp
    · rw [dif_neg h, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro i' _
      rw [if_neg]
      intro he; apply h; constructor <;> omega
  have hR : ∀ i' : Fin (2 * μ), vecD f (off + i'.val) * g i' =
      ∑ i : Fin K, if i.val = off + i'.val then f i * g i' else 0 := by
    intro i'
    by_cases h : off + i'.val < K
    · rw [Finset.sum_eq_single ⟨off + i'.val, h⟩]
      · simp [vecD, h]
      · intro i _ hne
        rw [if_neg]
        intro he; apply hne; ext; simp; omega
      · simp
    · simp only [vecD, dif_neg h, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg]
      omega
  rw [Finset.sum_congr rfl (fun i _ => hL i), Finset.sum_congr rfl (fun i' _ => hR i'), Finset.sum_comm]

omit [Fintype F] [DecidableEq F] in
theorem sigma2Next_inner {K2 : ℕ} (f2 σ2 : Fin K2 → F) (off μ : ℕ) (θ : Fin μ → F) :
    (∑ i, f2 i * sigma2Next off μ σ2 θ i) =
      (∏ j, θ j) * (∑ i, f2 i * σ2 i) + ∑ i' : Fin (2 * μ), vecD f2 (off + i'.val) * maskCoeff μ θ i' := by
  rw [← sum_block_reindex f2 off μ (maskCoeff μ θ), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sigma2Next]
  ring

theorem thetaList_getD (V : TView F p q sh) (s μ : ℕ) (i : Fin μ) :
    (thetaList V s μ).getD i.val 0 = theta V s (i.val + 1) := by
  simp [thetaList, List.getD_eq_getElem?_getD, i.isLt]

theorem thetaList_prod (V : TView F p q sh) (s μ : ℕ) :
    (thetaList V s μ).prod = ∏ i : Fin μ, theta V s (i.val + 1) := by
  simp [thetaList, List.prod_ofFn]

/-- PS at a fully folded stage (`j = μ`, `r = 0`): one column -/
theorem PS_end (μ K : ℕ) (v k : Fin (2 ^ 0) → Fin K → F) (M : Fin (2 * μ) → F) (θs : List F) (c' : F) :
    PS μ μ 0 K v k M θs c' = (∑ i, v 0 i * k 0 i) + Mstage μ M (stageX μ μ 0 θs 0) + c' * θs.prod := by
  simp only [PS]
  rw [Fintype.sum_eq_single (0 : Fin (2 ^ 0))]
  · simp
  · intro b hb
    exact absurd (Fin.ext (by have h1 : (b : ℕ) < 1 := b.isLt; simp only [Fin.val_zero]; omega)) hb

theorem stageX_end (V : TView F p q sh) (s μ : ℕ) (b : Fin (2 ^ 0)) :
    stageX μ μ 0 (thetaList V s μ) b = fun i : Fin μ => theta V s (i.val + 1) := by
  funext i
  simp only [stageX, if_pos i.isLt]
  exact thetaList_getD V s μ i

omit [Fintype F] in
/-- a one-column `DClaim` (`r = 0`, any proof of `r = 0`) in single-vector form -/
theorem DClaim_r0 (b : CodeFam F) (l : LevelShape) (j r : ℕ) (hr : r = 0) (O : ℕ → ℕ → F)
    (k : ℕ → ℕ → F) (M : Fin (2 * l.μ) → F) (θs : List F) (c' run : F) :
    DClaim b l j r (fun y (c : Fin (2 ^ r)) => O y.val c.val) (fun c i => k c.val i.val) M θs c' run ↔
      ∃ v : Fin l.K → F, Close b l.n l.K 1 l.rad (fun _ => v) (fun y _ => O y.val 0) ∧
        PS l.μ j 0 l.K (fun _ => v) (fun _ i => k 0 i.val) M θs c' = run := by
  subst hr
  have h0 : ∀ c : Fin (2 ^ 0), c.val = 0 := fun c => by have h1 : (c : ℕ) < 1 := c.isLt; omega
  have hO : (fun (y : Fin l.n) (c : Fin (2 ^ 0)) => O y.val c.val) = fun y _ => O y.val 0 := by
    funext y c; rw [h0 c]
  have hk : (fun (c : Fin (2 ^ 0)) (i : Fin l.K) => k c.val i.val) = fun _ i => k 0 i.val := by
    funext c i; rw [h0 c]
  simp only [DClaim]
  rw [hO, hk]
  constructor
  · rintro ⟨v, hc, hps⟩
    have hv : v = fun _ => v 0 := by funext c; congr 1; exact Fin.ext (h0 c)
    rw [hv] at hc hps
    exact ⟨v 0, hc, hps⟩
  · rintro ⟨v, hc, hps⟩
    exact ⟨fun _ => v, hc, hps⟩

/-- **fold end → stage end** (premise `M01.maskCoeffEq`, producer M01): the claim after the last
fold of stage `s` (`D_{s,μ_s}`, `DClaim` at `r = 0`) is `StageEnd` with the updated
`σ2^{(s+1)}` (the form consumed by `LeafCert .switch` and, via U, by `GammaPre`). -/
theorem foldClaim_end_iff (hmc : M01.maskCoeffEq (F := F)) (b : CodeFam F) (V : TView F p q sh)
    (s : ℕ) (st : StageIn F sh.K2) (f2 : Fin sh.K2 → F) :
    foldClaim V b (sh.levelAt s) s (sh.levelAt s).μ st f2 ↔
      StageEnd b (sh.levelAt s) (FEnd V st (sh.levelAt s) s) (kEnd V st (sh.levelAt s) s)
        (∑ i, f2 i * σ2End V st s i) (runEnd V st s) := by
  rw [foldClaim, DClaim_r0 b _ _ _ (Nat.sub_self _) (wordAt V st s (sh.levelAt s).μ)
    (kerAt V st s (sh.levelAt s).μ)]
  have key : ∀ v : Fin (sh.levelAt s).K → F,
      PS (sh.levelAt s).μ (sh.levelAt s).μ 0 (sh.levelAt s).K (fun _ => v)
          (fun _ i => kerAt V st s (sh.levelAt s).μ 0 i.val) (stageMaskOf sh f2 s (sh.levelAt s).μ)
          (thetaList V s (sh.levelAt s).μ) (∑ i, f2 i * st.σ2 i) =
        (∑ i, v i * kEnd V st (sh.levelAt s) s i) + ∑ i, f2 i * σ2End V st s i := by
    intro v
    rw [PS_end, stageX_end, thetaList_prod, hmc, σ2End, sigma2Next_inner]
    simp only [kEnd, stageMaskOf]
    rw [show thetaVec V s = fun i => theta V s (i.val + 1) from rfl]
    ring
  simp only [StageEnd, key]
  rfl


/-- `levelAt s` is the frozen `levels.get ⟨s, _⟩` used by `LeafCert` (the claims take the level
shape as an argument, so this equation rewrites them) -/
theorem levelAt_eq_get (sh : Shape) (s : ℕ) (h : s < sh.levels.length) :
    sh.levelAt s = sh.levels.get ⟨s, h⟩ := by
  simp [Shape.levelAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-! ### Uniqueness bridges (premises `C02.decSpecOfU` and U; producers C02, RS: C02.rs) -/

/-- **stage end → γ premise**: `GammaPre` (both vectors explicit) gives the `D2`-form stage-end
claim. Used for `¬C_{k−2} → ¬GammaPre` (I06, blinder row). -/
theorem stageEnd_of_gammaPre (hdec : C02.decSpecOfU (F := F)) (b : CodeFam F)
    (hU2 : (auxCode b sh).U) (V : TView F p q sh) (la : LevelShape) (Fw : Fin la.n → F)
    (k' : Fin la.K → F) (σ2 : Fin sh.K2 → F) (run : F)
    (h : GammaPre b la sh.aux.n2 sh.K2 sh.aux.rad2 Fw (W2w V) k' σ2 run) :
    ∃ f2, D2 V b = some f2 ∧ StageEnd b la Fw k' (∑ i, f2 i * σ2 i) run := by
  obtain ⟨va, v2, hca, hc2, hsum⟩ := h
  have hd := (hdec b sh.aux.n2 sh.K2 sh.aux.rad2 hU2 1 (fun y _ => W2w V y)).1 (fun _ => v2) hc2
  refine ⟨v2, ?_, va, hca, hsum⟩
  simp only [D2, hd, Option.map_some]

/-- **stage 0 start → η claim** (premises `M01.stageStart`, `C02.decSpecOfU`, U at level 0): the
fold-form start claim `D_{0,0}` implies the batched η claim (SPEC §8.2 `C_η ≡ D_{0,0}`). Used for
`¬C_η → ¬D_{0,0}` (I06, first fold or first switch/γ row). -/
theorem eta_of_start0 (hst : M01.stageStart (F := F)) (hdec : C02.decSpecOfU (F := F))
    (b : CodeFam F) (hU0 : (levelCode b sh.level0).U) (V : TView F p q sh)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (f2 : Fin sh.K2 → F)
    (h : foldClaim V b sh.level0 0 0 (start0 V cs x) f2) :
    ∃ V1, D1 V b = some V1 ∧
      (∑ c, ∑ i, V1 c i * sigma1 cs (pub V x) sh.level0 c i) + (∑ i, f2 i * sigma2Init (pub V x) sh i) =
        muBatch cs (pub V x) := by
  obtain ⟨v, hc, hps⟩ := h
  have hd := (hdec b sh.level0.n sh.level0.K sh.level0.rad hU0 sh.level0.m (W1w V)).1 v hc
  refine ⟨v, hd, ?_⟩
  have e := hst sh.level0.μ sh.level0.K v (fun c i => kerAt V (start0 V cs x) 0 0 c.val i.val)
    (stageMaskOf sh f2 0 sh.level0.μ) (∑ i, f2 i * (start0 V cs x).σ2 i)
  have hker : (∑ c : Fin sh.level0.m, ∑ i : Fin sh.level0.K,
      v c i * kerAt V (start0 V cs x) 0 0 c.val i.val) =
        ∑ c, ∑ i, v c i * sigma1 cs (pub V x) sh.level0 c i := by
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    simp [kerAt, foldsN, start0, natOf2, c.isLt, i.isLt]
  refine Eq.trans ?_ (e.symm.trans hps)
  congr 1
  exact hker.symm

/-! ### Front-end interfaces (code-free; R01 facts as premises where needed) -/

omit [Fintype F] [DecidableEq F] in
/-- `frontSumAfter G α j` reads only `α_{<j}` (the round-`j` claim is prefix-fixed) -/
theorem frontSumAfter_congr {ℓ : ℕ} (G : (Fin ℓ → F) → F) (α α' : Fin ℓ → F) (j : ℕ)
    (h : ∀ i : Fin ℓ, i.val < j → α i = α' i) : frontSumAfter G α j = frontSumAfter G α' j := by
  aesop (add simp [frontSumAfter])

omit [Fintype F] [DecidableEq F] in
/-- the `j = ℓ` endpoint: `Σ_{b ∈ {0,1}^0} G(α, b) = G(α)` (the λ row's premise form) -/
theorem frontSumAfter_full {ℓ : ℕ} (G : (Fin ℓ → F) → F) (α : Fin ℓ → F) :
    frontSumAfter G α ℓ = G α := by
  unfold frontSumAfter
  rw [Finset.sum_eq_single (fun _ => 0)]
  · rw [if_pos (fun _ _ => rfl)]
    congr 1; funext i; rw [if_pos i.isLt]
  · intro b' _ hne
    rw [if_neg]
    intro hall; apply hne; funext i; exact hall i i.isLt
  · simp

omit [Fintype F] [DecidableEq F] in
/-- the front running claim steps by `frontStep` (`c_{j,1} := run + c_{j,2} + c_{j,3}`) -/
theorem frontRun_succ {ℓ : ℕ} (μt : F) (msgs : Fin ℓ → FrontMsg F) (α : Fin ℓ → F) (j : ℕ)
    (h : j < ℓ) : frontRun μt msgs α (j + 1) = frontStep (frontRun μt msgs α j) (msgs ⟨j, h⟩) (α ⟨j, h⟩) := by
  simp [frontRun, h]

/-- round 1 → round 2 (premises `R01.mleAgree`, `R01.resTable`, producer R01): `C1leaf` is the
vanishing of the cube MLE `mleEval (Az∘Bz + Cz)` consumed by `LeafCert .maskSum` -/
theorem C1leaf_iff_mle (hmle : R01.mleAgree (F := F) (p := p) (q := q))
    (hres : R01.resTable (F := F) (p := p) (q := q))
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F)
    (τ : Fin (ell p q) → F) :
    C1leaf cs x w τ ↔
      mleEval (fun b => rowTable cs x w .A b * rowTable cs x w .B b + rowTable cs x w .C b) τ = 0 := by
  unfold C1leaf
  rw [hmle cs x w τ]
  have : Zook.Char2.Capstone.R1CSIndex.cubeResidual cs x (Zook.Char2.Capstone.R1CSIndex.pow2Witness w) =
      fun b => rowTable cs x w .A b * rowTable cs x w .B b + rowTable cs x w .C b :=
    funext (hres cs x w)
  rw [this]
  exact Iff.rfl

/-- `levelAt 0` is `level0` (stage 0 objects are typed at either) -/
theorem levelAt_zero (sh : Shape) : sh.levelAt 0 = sh.level0 := by
  unfold Shape.levelAt Shape.level0
  cases sh.levels <;> rfl

/-- `levelAt (S−1)` is `last` (the γ objects are typed at either) -/
theorem levelAt_last (sh : Shape) : sh.levelAt (sh.S - 1) = sh.last := by
  unfold Shape.levelAt Shape.last Shape.S
  induction sh.levels with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons a' t' =>
      simp only [List.length_cons, Nat.add_sub_cancel, List.getD_cons_succ, List.getLastD_cons] at ih ⊢
      simpa using ih

end Bridges

/-! ## 6. Stage-certificate inventory and retained-oracle invariants -/

/-- the retained oracle strings of the construction (`level 0 = W1`, `level s = O_s`) -/
inductive Oracle where
  | level (s : ℕ)
  | aux
  | blindA
  | blind2
  deriving DecidableEq, Repr

/-- how a stage claim uses a retained oracle -/
inductive Access where
  /-- through the ONE analysis decoding (`D1 = decSpec(W1)`, `D2 = decSpec(W2)`) -/
  | decoded
  /-- through an existential closeness `Close` (of the folded / combined word) -/
  | close
  /-- through the folded word at the challenge rows only (`F_s[Q_q]`) -/
  | spot
  /-- through the verifier's `Query` reads (decision bit) -/
  | read
  deriving DecidableEq, Repr

/-- the stages of the relation chain, one per non-barrier round kind -/
inductive Stage where
  | row
  | maskSum
  | front (j : ℕ)
  | lam
  | eta
  | fold (s j : ℕ)
  | switch (s : ℕ)
  | gamma
  | decision
  deriving DecidableEq, Repr

theorem take_sum_le_sum (L : List ℕ) (i : ℕ) : (L.take i).sum ≤ L.sum := by
  have e := List.take_append_drop i L
  conv_rhs => rw [← e]
  rw [List.sum_append]
  exact Nat.le_add_right _ _

theorem stageBase_succ (ℓ : ℕ) (sh : Shape) (s : ℕ) (hs : s < sh.S) :
    stageBase ℓ sh (s + 1) = stageBase ℓ sh s + (sh.levelAt s).μ + 1 := by
  unfold stageBase Shape.levelAt
  have hs' : s < sh.levels.length := hs
  rw [List.take_succ, List.map_append, List.sum_append, List.getElem?_eq_getElem hs']
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs']
  omega

/-- every switch precedes the blinder round -/
theorem switchIdx_lt_blindIdx (ℓ : ℕ) (sh : Shape) (s : ℕ) (hs : s + 1 < sh.S) :
    switchIdx ℓ sh s < blindIdx ℓ sh := by
  have hne : sh.levels ≠ [] := by
    intro h; simp [Shape.S, h] at hs
  have h1 := stageBase_succ ℓ sh s (by omega)
  have h2 := stageBase_succ ℓ sh (s + 1) hs
  have h3 : ((sh.levels.take (s + 1 + 1)).map (fun l => l.μ + 1)).sum ≤ sh.sumMu + sh.S := by
    rw [List.map_take]
    refine (take_sum_le_sum _ _).trans (le_of_eq ?_)
    simp [Shape.sumMu, Shape.S, List.sum_map_add]
  have hb : blindIdx ℓ sh = ℓ + 4 + sh.sumMu + sh.S := by
    unfold blindIdx; rw [length_schedule ℓ sh hne]; omega
  unfold switchIdx
  unfold stageBase at h1 h2 ⊢
  omega

/-! ## 7. The stage congruence law (O02)

`stageIn V cs b x s` reads the view `V` only through

* the challenges `fch`, `tau` and the switch challenges `sw`;
* the front message cells (`fmsg`, `muT` = round 2 cell 0), the `(T, U)` cells (round `ℓ+4`
  cells 0, 1) and the fold message cells `foldMsg V s j` (`1 ≤ j ≤ μ_s`): `ObsAgree`;
* the rows of the stage oracle `O_s` that the recurrence folds, i.e. the rows `Q_s[u]` of
  `swChal V s`, in columns `< m_s` (`RowsAgree`).

The `word` field of `StageIn` is a total function of the view, so whole-structure equality of
`stageIn` would force whole-oracle equality. The law is therefore stated for `StageAgree`, which
compares `ker`, `σ2`, `run` and `word` only on a row predicate `Y s` that contains the queried rows.
The blind round, the terminal round and the unqueried rows are never read. -/

section FoldCols
variable {F : Type} [Field F]

/-- `j ≤ μ` top-bit folds read only the first `2^μ` input columns -/
theorem foldsN_congr_cols (μ : ℕ) (θ : ℕ → F) {g g' : ℕ → F} (hg : ∀ c < 2 ^ μ, g c = g' c) :
    ∀ j, j ≤ μ → ∀ c, c < 2 ^ (μ - j) → foldsN μ θ j g c = foldsN μ θ j g' c
  | 0, _, c, hc => hg c (by simpa using hc)
  | j + 1, hj, c, hc => by
    have h2 : 2 ^ (μ - j) = 2 * 2 ^ (μ - (j + 1)) := by
      rw [show μ - j = (μ - (j + 1)) + 1 by omega, pow_succ]; ring
    simp only [foldsN, foldN]
    rw [foldsN_congr_cols μ θ hg j (by omega) c (by omega),
      foldsN_congr_cols μ θ hg j (by omega) (c + 2 ^ (μ - (j + 1))) (by omega)]

end FoldCols

section Congruence
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- what the front end and the fold recurrence read of two views: challenges, switch challenges,
`µ̃` and the front message cells, `(T, U)` and the fold messages `(c0, c2)` of every fold `(s, j)`,
`1 ≤ j ≤ μ_s`. Nothing about any oracle (see `RowsAgree`) and nothing about the blind or terminal
rounds. -/
structure ObsAgree (V V' : TView F p q sh) : Prop where
  fch : ∀ r, V.fch r = V'.fch r
  tau : V.tau = V'.tau
  sw : ∀ r t n, V.sw r t n = V'.sw r t n
  muT : V.cell 2 0 = V'.cell 2 0
  front : ∀ i : Fin (ell p q), fmsg V i = fmsg V' i
  tu0 : V.cell (ell p q + 4) 0 = V'.cell (ell p q + 4) 0
  tu1 : V.cell (ell p q + 4) 1 = V'.cell (ell p q + 4) 1
  fold : ∀ s j, 1 ≤ j → j ≤ (sh.levelAt s).μ → foldMsg V s j = foldMsg V' s j

/-- the two views carry the same cells of the oracle `O_s` on the rows `y` with `Y s y`, in every
column `< m_s`, in the round that holds `O_s` (`W1` in round 1 for `s = 0`; the switch round
`switchIdx (s-1)` for `s ≥ 1`) -/
def RowsAgree (V V' : TView F p q sh) (Y : ℕ → ℕ → Prop) : Prop :=
  (∀ y, Y 0 y → ∀ c < (sh.levelAt 0).m,
      V.cell 1 (y * (sh.levelAt 0).m + c) = V'.cell 1 (y * (sh.levelAt 0).m + c)) ∧
    ∀ s y, Y (s + 1) y → ∀ c < (sh.levelAt (s + 1)).m,
      V.cell (switchIdx (ell p q) sh s) (y * (sh.levelAt (s + 1)).m + c) =
        V'.cell (switchIdx (ell p q) sh s) (y * (sh.levelAt (s + 1)).m + c)

/-- stage-`s` inputs agree: kernel, `σ2`, running claim, and the oracle `O_s` on the rows `Y s`
(columns `< m_s`) -/
def StageAgree (Y : ℕ → ℕ → Prop) (s : ℕ) (st st' : StageIn F sh.K2) : Prop :=
  st.ker = st'.ker ∧ st.σ2 = st'.σ2 ∧ st.run = st'.run ∧
    ∀ y, Y s y → ∀ c < (sh.levelAt s).m, st.word y c = st'.word y c

variable {V V' : TView F p q sh}

theorem ObsAgree.theta (h : ObsAgree V V') : R00.theta V = R00.theta V' := by
  funext s j; exact h.fch _

theorem ObsAgree.thetaVec (h : ObsAgree V V') (s : ℕ) : R00.thetaVec V s = R00.thetaVec V' s := by
  funext i; exact h.fch _

theorem ObsAgree.swChal (h : ObsAgree V V') (s : ℕ) : R00.swChal V s = R00.swChal V' s := by
  simp only [R00.swChal, h.sw]

theorem ObsAgree.pub (h : ObsAgree V V') (x : Fin p → F) : R00.pub V x = R00.pub V' x := by
  have hα : R00.alpha V = R00.alpha V' := funext fun i => h.fch _
  have hmu : R00.muT V = R00.muT V' := h.muT
  have hfm : R00.fmsg V = R00.fmsg V' := funext h.front
  have he : R00.eps V = R00.eps V' := h.fch 2
  unfold R00.pub
  rw [hα, hmu, hfm, he, h.tau, h.fch (ell p q + 3), h.fch (ell p q + 4), h.tu0, h.tu1]

theorem ObsAgree.runAt (h : ObsAgree V V') {s : ℕ} {st st' : StageIn F sh.K2}
    (hrun : st.run = st'.run) :
    ∀ j, j ≤ (sh.levelAt s).μ → R00.runAt V st s j = R00.runAt V' st' s j
  | 0, _ => hrun
  | j + 1, hj => by
    simp only [R00.runAt]
    rw [ObsAgree.runAt h hrun j (by omega), h.fold s (j + 1) (by omega) hj, h.theta]

theorem ObsAgree.kerAt (h : ObsAgree V V') {s : ℕ} {st st' : StageIn F sh.K2}
    (hk : st.ker = st'.ker) (j : ℕ) : R00.kerAt V st s j = R00.kerAt V' st' s j := by
  simp only [R00.kerAt, hk, h.theta]

theorem ObsAgree.kEnd (h : ObsAgree V V') {s : ℕ} {st st' : StageIn F sh.K2}
    (hk : st.ker = st'.ker) (l : LevelShape) : R00.kEnd V st l s = R00.kEnd V' st' l s := by
  funext i; simp only [R00.kEnd, h.kerAt hk]

theorem ObsAgree.σ2End (h : ObsAgree V V') {s : ℕ} {st st' : StageIn F sh.K2}
    (hσ : st.σ2 = st'.σ2) : R00.σ2End V st s = R00.σ2End V' st' s := by
  simp only [R00.σ2End, hσ, h.thetaVec]

theorem ObsAgree.runEnd (h : ObsAgree V V') {s : ℕ} {st st' : StageIn F sh.K2}
    (hrun : st.run = st'.run) : R00.runEnd V st s = R00.runEnd V' st' s :=
  h.runAt hrun _ le_rfl

/-- the folded word `F_s` agrees at a row on which the unfolded words agree in the first `m_s`
columns -/
theorem ObsAgree.FEnd (h : ObsAgree V V') {s : ℕ} {st st' : StageIn F sh.K2} (l : LevelShape)
    (y : Fin l.n) (hw : ∀ c < (sh.levelAt s).m, st.word y.val c = st'.word y.val c) :
    R00.FEnd V st l s y = R00.FEnd V' st' l s y := by
  simp only [R00.FEnd, R00.wordAt, h.theta]
  exact foldsN_congr_cols _ _ (fun c hc => hw c hc) _ le_rfl 0 (by simp)

variable (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) (x : Fin p → F)

theorem start0_agree (h : ObsAgree V V') {Y : ℕ → ℕ → Prop} (hY : RowsAgree V V' Y) :
    StageAgree Y 0 (R00.start0 V cs x) (R00.start0 V' cs x) := by
  have hp := h.pub x
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [R00.start0, hp]
  · simp only [R00.start0, hp]
  · simp only [R00.start0, hp]
  · intro y hy c hc
    have := hY.1 y hy c hc
    rw [levelAt_zero] at this
    simpa only [R00.start0] using this

theorem switchStep_agree (h : ObsAgree V V') {Y : ℕ → ℕ → Prop} (hY : RowsAgree V V' Y) {s : ℕ}
    (hQ : ∀ u, Y s ((R00.swChal V s).1 u).val) {st st' : StageIn F sh.K2}
    (hst : StageAgree Y s st st') :
    StageAgree Y (s + 1) (R00.switchStep V st b s) (R00.switchStep V' st' b s) := by
  obtain ⟨hk, hσ, hr, hw⟩ := hst
  have hsw := h.swChal s
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [R00.switchStep, h.kEnd hk, hsw]
  · simp only [R00.switchStep, h.σ2End hσ]
  · simp only [R00.switchStep]
    rw [← hsw, h.runEnd hr]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [h.FEnd (sh.levelAt s) ((R00.swChal V s).1 u) (hw _ (hQ u))]
  · intro y hy c hc
    exact hY.2 s y hy c hc

/-- **The stage congruence law.** If `V` and `V'` agree on the challenges, switch challenges and
front/fold message cells (`ObsAgree`) and on the oracle rows `Y s` (`RowsAgree`), and every queried
row `Q_s[u]` of `swChal V s` with `s < n` lies in `Y s`, then the stage inputs of the two views agree
at stage `n`: kernel, `σ2`, running claim, and the stage oracle `O_n` on the rows `Y n` (columns
`< m_n`). Stage `n` is built by the switches `s < n` only, so no condition is placed on later
switches. No whole-oracle equality is assumed or implied; nothing about the blind or terminal round
is read. -/
theorem stageIn_congr (h : ObsAgree V V') {Y : ℕ → ℕ → Prop} (hY : RowsAgree V V' Y) :
    ∀ n, (∀ s, s < n → ∀ u, Y s ((R00.swChal V s).1 u).val) →
      StageAgree Y n (R00.stageIn V cs b x n) (R00.stageIn V' cs b x n)
  | 0, _ => start0_agree cs x h hY
  | s + 1, hQ => switchStep_agree b h hY (hQ s (Nat.lt_succ_self s))
      (stageIn_congr h hY s fun s' hs' => hQ s' (Nat.lt_succ_of_lt hs'))

/-- queried-rows form: `Y s y` is "`y` is a row `Q_s[u]` of `V`'s switch challenge `s`" -/
theorem stageIn_congr_queried (h : ObsAgree V V')
    (hY : RowsAgree V V' fun s y => ∃ u, ((R00.swChal V s).1 u).val = y) :
    ∀ s, StageAgree (fun s y => ∃ u, ((R00.swChal V s).1 u).val = y) s (R00.stageIn V cs b x s)
      (R00.stageIn V' cs b x s) :=
  fun s => stageIn_congr cs b x h hY s fun _ _ u => ⟨u, rfl⟩

/-- stage-end objects: running claim, `σ2` update and kernel agree at stage `s` -/
theorem stageEnd_congr (h : ObsAgree V V') {Y : ℕ → ℕ → Prop} (hY : RowsAgree V V' Y) (s : ℕ)
    (hQ : ∀ s', s' < s → ∀ u, Y s' ((R00.swChal V s').1 u).val) :
    R00.runEnd V (R00.stageIn V cs b x s) s = R00.runEnd V' (R00.stageIn V' cs b x s) s ∧
      R00.σ2End V (R00.stageIn V cs b x s) s = R00.σ2End V' (R00.stageIn V' cs b x s) s ∧
      ∀ l, R00.kEnd V (R00.stageIn V cs b x s) l s = R00.kEnd V' (R00.stageIn V' cs b x s) l s := by
  obtain ⟨hk, hσ, hr, -⟩ := stageIn_congr cs b x h hY s hQ
  exact ⟨h.runEnd hr, h.σ2End hσ, fun l => h.kEnd hk l⟩

/-- the folded stage word `F_s` agrees on every row of `Y s` -/
theorem FEnd_stageIn_congr (h : ObsAgree V V') {Y : ℕ → ℕ → Prop} (hY : RowsAgree V V' Y)
    (s : ℕ) (hQ : ∀ s', s' < s → ∀ u, Y s' ((R00.swChal V s').1 u).val) (l : LevelShape)
    (y : Fin l.n) (hy : Y s y.val) :
    R00.FEnd V (R00.stageIn V cs b x s) l s y = R00.FEnd V' (R00.stageIn V' cs b x s) l s y :=
  h.FEnd l y ((stageIn_congr cs b x h hY s hQ).2.2.2 y.val hy)

end Congruence

end Zook.Char2.Capstone.R00
