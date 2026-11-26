import Zook.Char2.Capstone.Work.C09
import Zook.Char2.Capstone.Work.C02

/-!
# C05 — deterministic code-response bad-event inclusions (any code family)

Task C05, against the FROZEN `Zook.Char2/Capstone/TargetsRev2.lean` rev 4 (namespace `G06R2.C05`):

`C05.Target b := foldFar b ∧ foldClose b ∧ switchIff b ∧ switchNone b ∧ gammaRoot b ∧ termIncl b`
(`@G06R2.C05.Target : {F} → [Field F] → [Fintype F] → [DecidableEq F] → [CharP F 2] →
CodeFam F → Prop`).

Every statement is DETERMINISTIC (no probability) and quantifies over ARBITRARY (malformed)
words / oracles / claimed messages / challenges, any code family `b`, any `LevelShape`s (padded
`K = B + κ + C`). The only hypotheses are the frozen statement-internal ones:
`StepAdm l l'` and `U` of the next level code (switchIff), `U` of the next level (switchNone),
`U` of both γ codes (gammaRoot); foldFar / foldClose / termIncl have none.

Delivered (namespace `Zook.Char2.Capstone.C05`):

* `close_of_rows`         — closeness from a row set of size `≤ rad` outside which the codeword
                            matches the word (the one counting step used everywhere below).
* `enc_sub`, `encInter_lin` — linearity of the generator-row encoding.
* `foldFar_holds`         — C05.1: if `O` (width `2^(r+1)`) is far from every interleaved
                            codeword, the pair `(lo O, lo O + hi O)` is NOT jointly close
                            (`V = (v0 ‖ v1 − v0)` witnesses the contrapositive).
* `foldClose_holds`       — C05.2 (F1): one column fold preserves closeness with the folded message
                            (C09 `foldEnc`: `Enc` commutes with `foldCols`).
* `decSpec_some`          — `decSpec = some V` ⇒ `V` is close and is the ONLY close message
                            (no code hypothesis needed).
* `switchAfter_iff_pair`  — any characteristic: with `decSpec = some V` and `StepAdm`, the padded
                            switch claim `D_{s+1,0}` holds iff the `msgCell` pairing equation holds
                            (C09 `pair_switchKernel`).
* `switchIff_holds`       — C05.3: the char-2 rewrite of the above.
* `switchNone_holds`      — C05.4: `decSpec = none` under U ⇒ the switch claim is false
                            (C02 `decSpecOfU`).
* `gammaRoot_holds`       — C05.5 (N6′): both-close premises + `¬ D` ⇒ at most one `γ` satisfies
                            `C_γ` (unique decoding pins `va = ga + γ wa`, `v2 = g2 + γ w2`; the
                            residual is a degree-1 polynomial in `γ` with nonzero leading
                            coefficient `⟨wa,k'⟩ + ⟨w2,σ2⟩ − run`).
* `termIncl_holds`        — C05.6: `¬ C_γ` and an accepted terminal pairing check ⇒ the transmitted
                            `ua` or `u2` agrees with its combined word on fewer than `n − rad` rows.
* `target : G06R2.C05.Target b`.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

open Zook.Char2.Bsm2
open G06R2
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
  unfold Close disagreeRows
  refine le_trans (Finset.card_le_card fun x hx => ?_) hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨c, hc⟩ := hx
  by_contra hxS
  exact hc (hout x hxS c)

omit [DecidableEq F] in
theorem enc_sub (cf : CodeFam F) (n : ℕ+) (K : ℕ) (a a' : Fin K → F) (x : Fin n) :
    enc cf n K (a - a') x = enc cf n K a x - enc cf n K a' x := by
  simp only [enc, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq F] in
theorem encInter_lin (cf : CodeFam F) (n : ℕ+) (K w : ℕ) (v0 v1 : Fin w → Fin K → F) (α β : F)
    (x : Fin n) (c : Fin w) :
    encInter cf n K w (fun c i => α * v0 c i + β * v1 c i) x c =
      α * encInter cf n K w v0 x c + β * encInter cf n K w v1 x c := by
  simp only [encInter, enc, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

omit [DecidableEq F] in
/-- the record's interleaved encoder is the interface `encInter` (definitional) -/
theorem levelCode_encI (cf : CodeFam F) (l : LevelShape) (w : ℕ) (v : Fin w → Fin l.K → F)
    (x : Fin l.n) (c : Fin w) : (levelCode cf l).encI w v x c = encInter cf l.n l.K w v x c := rfl

omit [DecidableEq F] in
theorem codeAt_encI (cf : CodeFam F) (n : ℕ+) (K rad w : ℕ) (v : Fin w → Fin K → F) (x : Fin n)
    (c : Fin w) : (codeAt cf n K rad).encI w v x c = encInter cf n K w v x c := rfl

/-! ## 1. Fold rounds (C05.1, C05.2) -/

theorem two_pow_succ_eq (r : ℕ) : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
  rw [pow_succ]; omega

/-- **C05.1 fold far case** (no hypothesis): a word far from every `2^(r+1)`-interleaved codeword
has `(lo, lo + hi)` NOT jointly close at width `2^r`. Contrapositive witness `V = (v0 ‖ v1 − v0)`. -/
theorem foldFar_holds (b : CodeFam F) : C05.foldFar b := by
  intro l r O hfar hJC
  apply hfar
  -- the record's exceptional row set, restated over the interface encoder (definitional)
  suffices key : ∀ v0 v1 : Fin (2 ^ r) → Fin l.K → F,
      (Finset.univ.filter fun x : Fin l.n => ∃ c : Fin (2 ^ r),
        encInter b l.n l.K (2 ^ r) v0 x c ≠ C05.lo O x c ∨
          encInter b l.n l.K (2 ^ r) v1 x c ≠ C05.lo O x c + C05.hi O x c).card ≤ l.rad →
      ∃ V, Close b l.n l.K (2 ^ (r + 1)) l.rad V O by
    obtain ⟨v0, v1, hcard⟩ := hJC
    exact key v0 v1 hcard
  intro v0 v1 hcard
  have hlt : ∀ col : Fin (2 ^ (r + 1)), ¬ col.val < 2 ^ r → col.val - 2 ^ r < 2 ^ r := by
    intro col h
    have h1 := col.isLt
    have h2 := two_pow_succ_eq r
    omega
  refine ⟨fun col => if h : col.val < 2 ^ r then v0 ⟨col.val, h⟩
      else v1 ⟨col.val - 2 ^ r, hlt col h⟩ - v0 ⟨col.val - 2 ^ r, hlt col h⟩, ?_⟩
  refine close_of_rows _ hcard fun x hx col => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_or, not_not] at hx
  by_cases h : col.val < 2 ^ r
  · have h0 := (hx ⟨col.val, h⟩).1
    simp only [encInter] at h0 ⊢
    simp only [h, ↓reduceDIte]
    rw [h0]
    rfl
  · have h0 := (hx ⟨col.val - 2 ^ r, hlt col h⟩).1
    have h1 := (hx ⟨col.val - 2 ^ r, hlt col h⟩).2
    simp only [encInter] at h0 h1 ⊢
    simp only [h, ↓reduceDIte]
    rw [enc_sub, h0, h1, add_sub_cancel_left]
    simp only [C05.hi]
    congr 1
    apply Fin.ext
    simp only [Fin.val_cast]
    omega

/-- **C05.2 fold close case (F1)** (no hypothesis): folding the columns of a close word and of its
close message by the same `θ` keeps them close (the disagreement rows can only shrink). -/
theorem foldClose_holds (b : CodeFam F) : C05.foldClose b := by
  intro l r V O θ hV
  unfold Close disagreeRows at hV
  refine close_of_rows _ hV fun x hx c => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hx
  have hrow : encInter b l.n l.K (2 ^ (r + 1)) V x = O x := funext hx
  rw [Zook.Char2.Capstone.C09.foldEnc_holds b l.n l.K r V θ]
  show foldCols θ (encInter b l.n l.K (2 ^ (r + 1)) V x) c = foldCols θ (O x) c
  rw [hrow]

/-! ## 2. Switch round (C05.3, C05.4) -/

/-- `decSpec = some V` ⇒ `V` is close and every close message equals `V` (no code hypothesis) -/
theorem decSpec_some {cf : CodeFam F} {n : ℕ+} {K m rad : ℕ} {y : Fin n → Fin m → F}
    {V : Fin m → Fin K → F} (h : decSpec cf n K m rad y = some V) :
    Close cf n K m rad V y ∧ ∀ v, Close cf n K m rad v y → v = V := by
  unfold decSpec at h
  split at h
  · rename_i hex
    have hV : hex.exists.choose = V := Option.some.inj h
    subst hV
    exact ⟨hex.exists.choose_spec, fun v hv => hex.unique hv hex.exists.choose_spec⟩
  · cases h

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
  constructor
  · rintro ⟨V', hV', heq⟩
    rw [huniq V' hV'] at heq
    exact heq
  · intro heq
    exact ⟨V, hV, heq⟩

omit [DecidableEq F] in
/-- the kernel pairing splits into the `k'` part and the encoded spot values at `Q` -/
theorem pair_kernel_split (b : CodeFam F) (l : LevelShape) (mv : Fin l.K → F) (k' : Fin l.K → F)
    {t : ℕ} (Q : QueryTuple t l.n) (ζ : Fin t → F) :
    (∑ i : Fin l.K, mv i * (k' i + ∑ u, ζ u * Bas b l.n l.K (Q u) i)) =
      (∑ i : Fin l.K, mv i * k' i) + ∑ u, ζ u * enc b l.n l.K mv (Q u) := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, enc, Bas]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **C05.3 SW reduction** (hyps: `StepAdm`; characteristic two for the frozen rewrite). The
frozen premise `U` of the next level is NOT needed: `decSpec = some V` already carries existence
and uniqueness of the close message (`decSpec_some`). The padded switch claim holds iff
`⟨msgCell V, k'⟩ + c + run + Σ_u ζ_u (Enc(msgCell V)(Q_u) + Fs(Q_u)) = 0`. -/
theorem switchIff_holds [CharP F 2] (b : CodeFam F) : C05.switchIff b := by
  intro l l' hstep _hU Onext V hdec k' c run Fs t Q ζ
  rw [switchAfter_iff_pair b l l' hstep Onext V hdec k' c run Fs Q ζ,
    pair_kernel_split b l (fun i : Fin l.K => msgCell l' V i) k' Q ζ]
  have hsplit : (∑ u, ζ u * (enc b l.n l.K (fun i : Fin l.K => msgCell l' V i) (Q u) + Fs (Q u))) =
      (∑ u, ζ u * enc b l.n l.K (fun i : Fin l.K => msgCell l' V i) (Q u)) + ∑ u, ζ u * Fs (Q u) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsplit]
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  constructor
  · intro h
    linear_combination h + (run + ∑ u, ζ u * Fs (Q u)) * h2
  · intro h
    linear_combination h - (run + ∑ u, ζ u * Fs (Q u)) * h2

/-- **C05.4 far next oracle** (hyp: `U` of the next level): `decSpec = none` ⇒ no close message,
so the padded switch claim (which asserts one) is false, for every query tuple and `ζ`. -/
theorem switchNone_holds (b : CodeFam F) : C05.switchNone b := by
  intro l l' hU Onext hnone k' c run Fs t Q ζ hsw
  obtain ⟨V, hV, _⟩ := hsw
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
  have h1 := encInter_lin cf n K 1 (fun _ => g 0) (fun _ => w 0) 1 γ x c
  simp only [one_mul] at h1
  rw [h1]
  simp only [encInter, (hx x hxS).1, (hx x hxS).2]

omit [DecidableEq F] in
theorem pair_lin {K : ℕ} (a b k : Fin K → F) (γ : F) :
    (∑ i, (a i + γ * b i) * k i) = (∑ i, a i * k i) + γ * ∑ i, b i * k i := by
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

open Classical in
/-- **C05.5 N6′ both-close root** (hyps: `U` of both γ codes): if `(Ga, Fw)` and `(G2, W2)` are
jointly close and the pre-γ claim `D` is false, at most ONE `γ` makes `C_γ` true. -/
theorem gammaRoot_holds [Fintype F] (b : CodeFam F) : C05.gammaRoot b := by
  intro la n2 K2 rad2 hUa hU2 Ga Fw G2 W2 k' σ2 μ' run hpre hJa hJ2
  -- the records' jointly-close witnesses, restated over the interface encoder (definitional)
  obtain ⟨ga, wa, hca⟩ : ∃ ga wa : Fin 1 → Fin la.K → F,
      (Finset.univ.filter fun x : Fin la.n => ∃ c : Fin 1,
        encInter b la.n la.K 1 ga x c ≠ Ga x ∨ encInter b la.n la.K 1 wa x c ≠ Fw x).card ≤
          la.rad := hJa
  obtain ⟨g2, w2, hc2⟩ : ∃ g2 w2 : Fin 1 → Fin K2 → F,
      (Finset.univ.filter fun x : Fin n2 => ∃ c : Fin 1,
        encInter b n2 K2 1 g2 x c ≠ G2 x ∨ encInter b n2 K2 1 w2 x c ≠ W2 x).card ≤ rad2 := hJ2
  obtain ⟨hFw, hGa⟩ := close_of_jointly1 hca
  obtain ⟨hW2, hG2⟩ := close_of_jointly1 hc2
  -- the pre-γ residual is nonzero
  have hd : (∑ i, wa 0 i * k' i) + (∑ i, w2 0 i * σ2 i) - run ≠ 0 := by
    intro h0
    exact hpre ⟨wa 0, w2 0, hFw, hW2, sub_eq_zero.mp h0⟩
  -- every γ in the set satisfies the degree-1 residual equation
  have hroot : ∀ γ, CGamma b la n2 K2 rad2 Ga Fw G2 W2 k' σ2 μ' γ run →
      ((∑ i, ga 0 i * k' i) + (∑ i, g2 0 i * σ2 i) - μ') +
        γ * ((∑ i, wa 0 i * k' i) + (∑ i, w2 0 i * σ2 i) - run) = 0 := by
    rintro γ ⟨va, v2, hva, hv2, heq⟩
    have ea : (fun _ : Fin 1 => va) = fun _ i => ga 0 i + γ * wa 0 i :=
      Zook.Char2.Capstone.C02.unique (levelCode b la) hUa 1 _ _ _ hva (hGa γ)
    have e2 : (fun _ : Fin 1 => v2) = fun _ i => g2 0 i + γ * w2 0 i :=
      Zook.Char2.Capstone.C02.unique (codeAt b n2 K2 rad2) hU2 1 _ _ _ hv2 (hG2 γ)
    have ea' : va = fun i => ga 0 i + γ * wa 0 i := congrFun ea 0
    have e2' : v2 = fun i => g2 0 i + γ * w2 0 i := congrFun e2 0
    subst ea' e2'
    simp only [pair_lin] at heq
    linear_combination heq
  rw [Finset.card_le_one]
  intro γ1 h1 γ2 h2
  rw [Finset.mem_filter] at h1 h2
  have r1 := hroot γ1 h1.2
  have r2 := hroot γ2 h2.2
  have hmul : (γ1 - γ2) * ((∑ i, wa 0 i * k' i) + (∑ i, w2 0 i * σ2 i) - run) = 0 := by
    linear_combination r1 - r2
  rcases mul_eq_zero.mp hmul with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hd

/-- **C05.6 TERM inclusion** (no hypothesis): if `C_γ` is false but the terminal pairing check on
the transmitted `(ua, u2)` passes, then `ua` or `u2` agrees with its combined word on fewer than
`n − rad` rows (so a uniform spot check passes only on that agreement set). -/
theorem termIncl_holds (b : CodeFam F) : C05.termIncl b := by
  intro la n2 K2 rad2 Ga Fw G2 W2 k' σ2 μ' γ run ua u2 hnot hcheck
  by_contra h
  rw [not_or, not_lt, not_lt] at h
  exact hnot ⟨ua, u2, (close_iff_agree _ _ _ _ _ _ _).2 h.1,
    (close_iff_agree _ _ _ _ _ _ _).2 h.2, hcheck⟩

end Generic

/-- **the frozen target** `G06R2.C05.Target b` (any characteristic-two field, any code family) -/
theorem target {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (b : CodeFam F) :
    C05.Target b :=
  ⟨foldFar_holds b, foldClose_holds b, switchIff_holds b, switchNone_holds b, gammaRoot_holds b,
    termIncl_holds b⟩

end Zook.Char2.Capstone.C05
