import IOPKnowledge.AffineOpening
import Zook.Char2.Capstone.Work.C09
import Zook.Char2.Capstone.Work.C02

/-!
# C05 — deterministic code-response bad-event inclusions (any code family)

Task C05, against the FROZEN `Zook.Char2/Capstone/TargetsRev2.lean` rev 4 (namespace `G06R2.C05`):

the children `foldFar`, `foldClose`, `switchIff`, `switchNone`, `gammaRoot`, `termIncl` (the frozen
file no longer declares a `C05.Target` conjunction). `switchIff` is the characteristic-two rewrite
of `SwitchAfter` and is not proved here; the field-generic `switchAfter_iff_pair` replaces it.

Every statement is DETERMINISTIC (no probability) and quantifies over ARBITRARY (malformed)
words / oracles / claimed messages / challenges, any code family `b`, any `LevelShape`s (padded
`K = B + κ + C`). The only hypotheses are the frozen statement-internal ones:
`StepAdm l l'` and `U` of the next level code (switchIff), `U` of the next level (switchNone),
`U` of both γ codes (gammaRoot); foldFar / foldClose / termIncl have none.

Delivered (namespace `Zook.Char2.Capstone.C05`):

* `close_of_rows`         — closeness from a row set of size `≤ rad` outside which the codeword
                            matches the word (the one counting step used everywhere below).
* `enc_sub`, `enc_add`    — linearity of the generator-row encoding.
* `foldFar_holds`         — C05.1: if `O` (width `2^(r+1)`) is far from every interleaved
                            codeword, the pair `(lo O, hi O − lo O)` is NOT jointly close
                            (`V = (v0 ‖ v1 + v0)` witnesses the contrapositive).
* `foldClose_holds`       — C05.2 (F1): one column fold preserves closeness with the folded message
                            (C09 `foldEnc`: `Enc` commutes with `foldCols`).
* `decSpec_some`          — `decSpec = some V` ⇒ `V` is close and is the ONLY close message
                            (no code hypothesis needed).
* `switchAfter_iff_pair`  — any characteristic: with `decSpec = some V` and `StepAdm`, the padded
                            switch claim `D_{s+1,0}` holds iff the `msgCell` pairing equation holds
                            (C09 `pair_switchKernel`).
* `switchNone_holds`      — C05.4: `decSpec = none` under U ⇒ the switch claim is false
                            (C02 `decSpecOfU`).
* `termIncl_holds`        — C05.6: `¬ C_γ` and an accepted terminal pairing check ⇒ the transmitted
                            `ua` or `u2` agrees with its combined word on fewer than `n − rad` rows.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

open Zook.Char2.Bsm2 G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.C05

section Generic
variable {F : Type} [Field F] [DecidableEq F]

/-! ## 0. Counting and linearity helpers -/

/-- **closeness from a small exceptional row set**: if the interleaved codeword of `v` agrees with
`y` on every row outside `S`, and `|S| ≤ rad`, then `v` is close to `y`. -/
theorem close_of_rows {cf : CodeFam F} {n : ℕ+} {K w rad : ℕ} {v : Fin w → Fin K → F}
    {y : Fin n → Fin w → F} (S : Finset (Fin n)) (hS : S.card ≤ rad)
    (hout : ∀ x, x ∉ S → ∀ c, encInter cf n K w v x c = y x c) : Close cf n K w rad v y := by
  rw [Close, C02.disagreeRows_eq_errors]
  exact (LinearCodes.RowAgreement.bound (p := fun x => x ∈ S) fun x hx => funext (hout x hx)).trans
    (by simpa using hS)

omit [DecidableEq F] in
theorem enc_sub (cf : CodeFam F) (n : ℕ+) (K : ℕ) (a a' : Fin K → F) (x : Fin n) :
    enc cf n K (a - a') x = enc cf n K a x - enc cf n K a' x := by
  simp only [enc, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq F] in
theorem enc_add (cf : CodeFam F) (n : ℕ+) (K : ℕ) (a a' : Fin K → F) (x : Fin n) :
    enc cf n K (a + a') x = enc cf n K a x + enc cf n K a' x := by
  simp only [enc, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-! ## 1. Fold rounds (C05.1, C05.2) -/

/-- **C05.1 fold far case** (no hypothesis): a word far from every `2^(r+1)`-interleaved codeword
has `(lo, hi − lo)` NOT jointly close at width `2^r`. Contrapositive witness `V = (v0 ‖ v1 + v0)`. -/
theorem foldFar_holds (b : CodeFam F) : C05.foldFar b := by
  intro l r O hfar hJC
  apply hfar
  -- the record's exceptional row set, restated over the interface encoder (definitional)
  suffices key : ∀ v0 v1 : Fin (2 ^ r) → Fin l.K → F,
      (Finset.univ.filter fun x : Fin l.n => ∃ c : Fin (2 ^ r),
        encInter b l.n l.K (2 ^ r) v0 x c ≠ C05.lo O x c ∨
          encInter b l.n l.K (2 ^ r) v1 x c ≠ C05.hi O x c - C05.lo O x c).card ≤ l.rad →
      ∃ V, Close b l.n l.K (2 ^ (r + 1)) l.rad V O by
    obtain ⟨v0, v1, hcard⟩ := hJC
    exact key v0 v1 hcard
  intro v0 v1 hcard
  have hlt (col : Fin (2 ^ (r + 1))) (h : ¬ col.val < 2 ^ r) : col.val - 2 ^ r < 2 ^ r :=
    Nat.sub_lt_left_of_lt_add (not_lt.mp h) (by rw [← two_mul, ← pow_succ']; exact col.isLt)
  refine ⟨fun col => if h : col.val < 2 ^ r then v0 ⟨col.val, h⟩
      else v1 ⟨col.val - 2 ^ r, hlt col h⟩ + v0 ⟨col.val - 2 ^ r, hlt col h⟩, ?_⟩
  refine close_of_rows _ hcard fun x hx col => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_or, not_not] at hx
  by_cases h : col.val < 2 ^ r
  · have h0 := (hx ⟨col.val, h⟩).1
    simp only [encInter, h, ↓reduceDIte] at h0 ⊢
    rw [h0]
    rfl
  · have h0 := (hx ⟨col.val - 2 ^ r, hlt col h⟩).1
    have h1 := (hx ⟨col.val - 2 ^ r, hlt col h⟩).2
    simp only [encInter, h, ↓reduceDIte] at h0 h1 ⊢
    rw [enc_add, h0, h1, sub_add_cancel]
    simp only [C05.hi]
    congr 1
    exact Fin.ext (by simp only [Fin.val_cast]; omega)

/-- **C05.2 fold close case (F1)** (no hypothesis): folding the columns of a close word and of its
close message by the same `θ` keeps them close (the disagreement rows can only shrink). -/
theorem foldClose_holds (b : CodeFam F) : C05.foldClose b := by
  intro l r V O θ hV
  simp only [Close, C02.disagreeRows_eq_errors] at hV ⊢
  rw [C09.foldEnc_holds b l.n l.K r V θ]
  exact (LinearCodes.RowAgreement.map_le (fun _ => foldCols θ) _ _).trans hV

/-! ## 2. Switch round (C05.3, C05.4) -/

/-- `decSpec = some V` ⇒ `V` is close and every close message equals `V` (no code hypothesis) -/
theorem decSpec_some {cf : CodeFam F} {n : ℕ+} {K m rad : ℕ} {y : Fin n → Fin m → F}
    {V : Fin m → Fin K → F} (h : decSpec cf n K m rad y = some V) :
    Close cf n K m rad V y ∧ ∀ v, Close cf n K m rad v y → v = V :=
  LinearCodes.RowAgreement.decode_some (near := fun v => Close cf n K m rad v y) h

/-- **switch claim = pairing equation** (ANY characteristic): if the next oracle decodes to `V`
(`decSpec = some V`) and `StepAdm l l'`, the padded switch claim `D_{s+1,0}` holds iff
`Σ_i msgCell l' V i · (k' i + Σ_u ζ_u Bas(Q_u) i) + c = run + Σ_u ζ_u Fs(Q_u)`. -/
theorem switchAfter_iff_pair (b : CodeFam F) (l l' : LevelShape) (hstep : StepAdm l l')
    (Onext : Fin l'.n → Fin l'.m → F) (V : Fin l'.m → Fin l'.K → F)
    (hdec : decSpec b l'.n l'.K l'.m l'.rad Onext = some V) (k' : Fin l.K → F) (c run : F)
    (Fs : Fin l.n → F) {t : ℕ} (Q : QueryTuple t l.n) (ζ : Fin t → F) :
    SwitchAfter b l l' Onext k' c run Fs Q ζ ↔
      (∑ i : Fin l.K, msgCell l' V i * (k' i + ∑ u, ζ u * Bas b l.n l.K (Q u) i)) + c =
        run + ∑ u, ζ u * Fs (Q u) := by
  obtain ⟨hV, huniq⟩ := decSpec_some hdec
  rw [← Zook.Char2.Capstone.C09.pair_switchKernel b l l' hstep V k' Q ζ]
  exact ⟨fun ⟨V', hV', heq⟩ => by rwa [huniq V' hV'] at heq, fun heq => ⟨V, hV, heq⟩⟩

omit [DecidableEq F] in
/-- the kernel pairing splits into the `k'` part and the encoded spot values at `Q` -/
theorem pair_kernel_split (b : CodeFam F) (l : LevelShape) (mv : Fin l.K → F) (k' : Fin l.K → F)
    {t : ℕ} (Q : QueryTuple t l.n) (ζ : Fin t → F) :
    (∑ i : Fin l.K, mv i * (k' i + ∑ u, ζ u * Bas b l.n l.K (Q u) i)) =
      (∑ i : Fin l.K, mv i * k' i) + ∑ u, ζ u * enc b l.n l.K mv (Q u) := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, enc, Bas]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => by ring

/-- **C05.4 far next oracle** (hyp: `U` of the next level): `decSpec = none` ⇒ no close message,
so the padded switch claim (which asserts one) is false, for every query tuple and `ζ`. -/
theorem switchNone_holds (b : CodeFam F) : C05.switchNone b := by
  rintro l l' hU Onext hnone k' c run Fs t Q ζ ⟨V, hV, _⟩
  exact (Zook.Char2.Capstone.C02.decSpecOfU b l'.n l'.K l'.rad hU l'.m Onext).2 hnone V hV

/-! ## 3. γ round (C05.5) and terminal (C05.6) -/

/-- width-1 jointly-close data: both the base word and every `γ`-combination are close to the
corresponding message combination (shared exceptional row set) -/
theorem close_of_jointly1 {cf : CodeFam F} {n : ℕ+} {K rad : ℕ} {g w : Fin 1 → Fin K → F}
    {G W : Fin n → F}
    (h : (Finset.univ.filter fun x => ∃ c : Fin 1,
        encInter cf n K 1 g x c ≠ G x ∨ encInter cf n K 1 w x c ≠ W x).card ≤ rad) :
    Close cf n K 1 rad (fun _ => w 0) (fun x _ => W x) ∧
      ∀ γ : F, Close cf n K 1 rad (fun _ i => g 0 i + γ * w 0 i) (fun x _ => G x + γ * W x) := by
  have hx : ∀ x, x ∉ (Finset.univ.filter fun x => ∃ c : Fin 1,
      encInter cf n K 1 g x c ≠ G x ∨ encInter cf n K 1 w x c ≠ W x) →
      enc cf n K (g 0) x = G x ∧ enc cf n K (w 0) x = W x := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_or, not_not] at hx
    exact hx 0
  refine ⟨close_of_rows _ h fun x hxS c => (hx x hxS).2, fun γ => close_of_rows _ h fun x hxS c => ?_⟩
  rw [← (hx x hxS).1, ← (hx x hxS).2]
  simp only [encInter, enc, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

omit [DecidableEq F] in
theorem pair_lin {K : ℕ} (a b k : Fin K → F) (γ : F) :
    (∑ i, (a i + γ * b i) * k i) = (∑ i, a i * k i) + γ * ∑ i, b i * k i := by
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

open IOPKnowledge.AffineOpening

def measurement (b : CodeFam F) (n : ℕ+) (K rad : ℕ) (G W : Fin n → F)
    (k : Fin K → F) : Observation F where
  base y := ∃ v, Close b n K 1 rad (fun _ => v) (fun x _ => W x) ∧ (∑ i, v i*k i) = y
  read t y := ∃ v, Close b n K 1 rad (fun _ => v) (fun x _ => G x+t*W x) ∧ (∑ i, v i*k i) = y

theorem measurement_good [Fintype F] (b : CodeFam F) (n : ℕ+) (K rad : ℕ) (G W : Fin n → F)
    (k : Fin K → F) (hu : (codeAt b n K rad).U)
    (joint : (codeAt b n K rad).JointlyClose 1 (fun x _ => G x) (fun x _ => W x)) (e : ℕ) :
    Certificate (measurement b n K rad G W k) e := by
  obtain ⟨g,w,h⟩ := joint
  obtain ⟨base,line⟩ := close_of_jointly1 (cf := b) (G := G) (W := W) h
  refine ⟨Or.inl ⟨∑ i, g 0 i*k i, ∑ i, w 0 i*k i, ⟨w 0,base,rfl⟩, ?_⟩⟩
  rintro t _ ⟨v,hv,rfl⟩
  rw [show v = _ from congrFun (C02.unique (codeAt b n K rad) hu 1 _ _ _ hv (line t)) 0]
  exact pair_lin (g 0) (w 0) k t

open Classical in
theorem measurement_cert [Fintype F] (b : CodeFam F) (n : ℕ+) (K rad : ℕ) (G W : Fin n → F)
    (k : Fin K → F) (e : ℕ) (hu : (codeAt b n K rad).U) (ca : (codeAt b n K rad).CA 1 e) :
    Certificate (measurement b n K rad G W k) e := by
  by_cases h : (codeAt b n K rad).JointlyClose 1 (fun x _ => G x) (fun x _ => W x)
  · exact measurement_good b n K rad G W k hu h e
  · refine ⟨Or.inr ((Finset.card_le_card fun t ht => ?_).trans (ca _ _ h))⟩
    obtain ⟨_,v,near,_⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => v, near⟩

open Classical in
theorem gamma_count [Fintype F] (b : CodeFam F) (la : LevelShape) (n2 : ℕ+) (K2 rad2 ea eb : ℕ)
    (Ga Fw : Fin la.n → F) (G2 W2 : Fin n2 → F) (k : Fin la.K → F) (σ : Fin K2 → F) (μ run : F)
    (a : Certificate (measurement b la.n la.K la.rad Ga Fw k) ea)
    (b' : Certificate (measurement b n2 K2 rad2 G2 W2 σ) eb)
    (invalid : ¬ GammaPre b la n2 K2 rad2 Fw W2 k σ run) :
    (Finset.univ.filter fun t => CGamma b la n2 K2 rad2 Ga Fw G2 W2 k σ μ t run).card ≤ max (max ea eb) 1 := by
  apply le_trans (Finset.card_le_card _) ((a.add b').count μ run _)
  · intro t ht
    obtain ⟨v,w,hv,hw,eq⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, _, ⟨v,hv,rfl⟩, ⟨w,hw,rfl⟩, eq⟩
  · rintro ⟨_,_,⟨v,hv,rfl⟩,⟨w,hw,rfl⟩,eq⟩
    exact invalid ⟨v,w,hv,hw,eq⟩

/-- **C05.6 TERM inclusion** (no hypothesis): if `C_γ` is false but the terminal pairing check on
the transmitted `(ua, u2)` passes, then `ua` or `u2` agrees with its combined word on fewer than
`n − rad` rows (so a uniform spot check passes only on that agreement set). -/
theorem termIncl_holds (b : CodeFam F) : C05.termIncl b := by
  intro la n2 K2 rad2 Ga Fw G2 W2 k' σ2 μ' γ run ua u2 hnot hcheck
  by_contra! h
  exact hnot ⟨ua, u2, (close_iff_agree _ _ _ _ _ _ _).2 h.1,
    (close_iff_agree _ _ _ _ _ _ _).2 h.2, hcheck⟩

end Generic

end Zook.Char2.Capstone.C05
