import Zook.Char2.Capstone.Work.M04
import Zook.Char2.Capstone.Work.C08

/-!
# M05 — joint oracle-row / `W2` / terminal simulation (the WHOLE core vector)

Task M05 ("Prove joint oracle and terminal simulation"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` (M05 block of rev 5, unchanged in rev 6), namespace `G06R2.M05`:

  `G06R2.M05.Target b obs canon qOf s2Of := (∀ s, rows b obs qOf s) ∧ w2 b obs s2Of ∧
      responses obs ∧ unif b obs canon`                                   (`[CharP F 2]`)

  `unif b obs canon := Adm p q sh → PADHyps b sh → ∀ x w ρ ev,
      prob (fun c => ev (canon ρ (obs x w c ρ))) = prob (fun y => ev (canon ρ y))`

instantiated at the integrated slots `obs := M02.obsOf (P00.prover b cs)`, `canon := M02.canon`,
`qOf := M02.qOf`, `s2Of := M02.s2Of`.

Contents.

1. **Split law** (`law_of_split`): an injective map `Ψ : C → S × T` together with an injective
   map `Θ : S × T → C` back is a bijection (cardinality by two injections, no arithmetic); hence the
   `S`-marginal of the uniform law of `C` is uniform.
2. **Canonical core vectors** `CanonSim ρ = {y // canon ρ y = y}`; `canon` is additive, and
   `canon_law`: the law of `canon ρ y` (uniform `y`) is uniform on `CanonSim ρ`.
3. **Pad maps** (`padMap`, `w2Map`): additive; their images are canonical (repeated query positions
   give equal rows); PAD + a read set of `≤ κ` DISTINCT positions makes them surjective onto the
   canonical row blocks (`C08.exists_shift`, per column, repeats included).
4. **`unif_at` / `unif_of`** (generic in the obs slot): for EVERY obs slot with the frozen
   block-triangular structure (M04 `front`, `gadget`, `fold`; M05 `rows`, `w2`, `responses`), every
   statement, witness and challenge sequence whose read sets respect the pad budgets, the JOINT law
   of the whole canonical core vector (`T_sc`, `(T,U)`, rows of every `O_s` at `Q_s`, every fold
   message, `W2` at `S2`, `u_a`, `u2`) is exactly the simulator's. Proof: the coin map
   `c ↦ (canon ρ (obs c), kernel coordinates of p_s and p2)` is injective — strong induction over the
   coin order `m, (ρ1,ρ2), p_0, M_0, p_1, M_1, …, p2, g_a, g2`: each frozen conjunct pins the
   diagonal image of the next block once the earlier blocks agree, and the kernel coordinate pins
   the rest of a pad block — and the reverse map `(z, k) ↦ (z.1, z.2.1, σ_s(rows_s)+k_s, SM3⁻¹,
   σ2(W2)+k2, u_a, u2)` is injective, so it is a bijection. `unif_of` reads the budgets
   `t_s ≤ κ_s`, `t2 ≤ κ2` off `Adm` (LevelAdm/AuxAdm).
5. **The honest blocks** (`rows_holds`, `w2_holds`, `responses_holds`): every read row of `O_s` is
   `Σ_k cols_s(c,k)·gen(Q_i,k)`; its pad part `k ∈ [B, B+κ)` is exactly `C08.padRows(p_s)`, and its
   non-pad part depends only on the front masks and `p_{<s}` (the LAY-DP column of `O_s` outside the
   pad block is the fold of stage `s−1`). `W2[S2_i] = Σ_{j<κ2} p2_j·gen + (ρ1,ρ2,σ,M_s part)`;
   `u_a = g_a + γ v^{(S)}`, `u2 = g2 + γ f2`.
6. **`target`** : `G06R2.M05.Target b (M02.obsOf (P00.prover b cs)) M02.canon M02.qOf M02.s2Of`
   for every finite field of characteristic two, code family, constraint system and shape;
   **`core_joint_law`**: (challenges, real honest core cells) and (challenges, core cells of the
   simulated transcript `Ψ_ρ(canon ρ y)`) have the same joint law (no `Sat` premise);
   `unif_params` (coordinator instantiation, `Adm := P.adm`) and `unif_rs` (RS bundles: no premise).
7. **Controls**: `extra_row_leaks` — with the constant code (which satisfies PAD at `κ ≤ 1`) a read
   set with TWO distinct rows at a level of pad budget `κ = 1` (one row more than the budget) leaks
   jointly: the real law gives the two rows equal with probability 1, the simulator does not.
   `unif_needs_budget`: at every shape with pad budgets `≤ 1` whose last level reads `t ≥ 2` slots
   of a length-`≥ 2` code (so `Adm` fails), `PADHyps` holds and the budget-free conclusion of `unif`
   is FALSE (`exists_chal_last` realizes the two distinct read rows by a terminal challenge). So the
   budget premise (`Adm`) is load-bearing even when `PADHyps` holds non-vacuously.

No `sorry`, no `axiom`, no `native_decide`. No frozen file is edited.
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.M05

/-! ## 1. Split law -/

section Law

/-- two injections between finite types give equal cardinalities -/
theorem card_eq_of_injective_pair {A B : Type} [Fintype A] [Fintype B] (f : A → B)
    (hf : Function.Injective f) (g : B → A) (hg : Function.Injective g) :
    Fintype.card A = Fintype.card B :=
  le_antisymm (Fintype.card_le_of_injective f hf) (Fintype.card_le_of_injective g hg)

/-- **Split law**: an injective `Ψ : C → S × T` with an injective map back is a bijection, so the
`S`-marginal of the uniform law of `C` is the uniform law of `S` (`T` nonempty). -/
theorem law_of_split {C S T : Type} [Fintype C] [Fintype S] [Fintype T] [Nonempty T]
    (Ψ : C → S × T) (hΨ : Function.Injective Ψ) (Θ : S × T → C) (hΘ : Function.Injective Θ)
    (ev : S → Bool) : prob (fun c => ev (Ψ c).1) = prob ev := by
  have hbij : Function.Bijective Ψ :=
    (Fintype.bijective_iff_injective_and_card Ψ).mpr ⟨hΨ, card_eq_of_injective_pair Ψ hΨ Θ hΘ⟩
  exact (M00.prob_bijective Ψ hbij (fun z => ev z.1)).trans (C04.prob_prod_fst ev)

end Law

/-! ## 2. Canonical core vectors -/

section Canon
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- the canonical core vectors under `ρ`: a repeated query slot carries its first occurrence -/
abbrev CanonSim (ρ : Chals F p q sh) : Type :=
  {y : SimCoins F (ell p q) sh // M02.canon ρ y = y}

noncomputable instance instFintypeCanonSim (ρ : Chals F p q sh) : Fintype (CanonSim ρ) :=
  Fintype.ofFinite _

/-- the kernel of `canon ρ` -/
abbrev CanonKer (ρ : Chals F p q sh) : Type :=
  {d : SimCoins F (ell p q) sh // M02.canon ρ d = 0}

noncomputable instance instFintypeCanonKer (ρ : Chals F p q sh) : Fintype (CanonKer ρ) :=
  Fintype.ofFinite _

theorem canon_add (ρ : Chals F p q sh) (y z : SimCoins F (ell p q) sh) :
    M02.canon ρ (y + z) = M02.canon ρ y + M02.canon ρ z := rfl

theorem canon_sub (ρ : Chals F p q sh) (y z : SimCoins F (ell p q) sh) :
    M02.canon ρ (y - z) = M02.canon ρ y - M02.canon ρ z := rfl

theorem canon_zero (ρ : Chals F p q sh) : M02.canon ρ (0 : SimCoins F (ell p q) sh) = 0 := rfl

/-- **Simulator side**: `canon ρ` of a uniform core vector is uniform on `CanonSim ρ`
(`y ↦ (canon y, y − canon y)` is a bijection onto `CanonSim ρ × ker canon`). -/
theorem canon_law (ρ : Chals F p q sh) (ev : CanonSim ρ → Bool) :
    prob (fun y : SimCoins F (ell p q) sh => ev ⟨M02.canon ρ y, M02.canon_idem ρ y⟩) = prob ev := by
  have hT : ∀ y : SimCoins F (ell p q) sh, M02.canon ρ (y - M02.canon ρ y) = 0 := fun y => by
    rw [canon_sub, M02.canon_idem, sub_self]
  have : Nonempty (CanonKer ρ) := ⟨⟨0, canon_zero ρ⟩⟩
  let Ψ : SimCoins F (ell p q) sh → CanonSim ρ × CanonKer ρ :=
    fun y => (⟨M02.canon ρ y, M02.canon_idem ρ y⟩, ⟨y - M02.canon ρ y, hT y⟩)
  let Θ : CanonSim ρ × CanonKer ρ → SimCoins F (ell p q) sh :=
    fun z => z.1.1 + z.2.1
  have hΨ : Function.Injective Ψ := by
    intro y y' h
    simp only [Ψ, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact sub_left_inj.mp h2
  have hΘ : Function.Injective Θ := by
    rintro ⟨⟨z, hz⟩, ⟨d, hd⟩⟩ ⟨⟨z', hz'⟩, ⟨d', hd'⟩⟩ h
    simp only [Θ] at h
    have hc := congrArg (M02.canon ρ) h
    rw [canon_add, canon_add, hz, hz', hd, hd', add_zero, add_zero] at hc
    subst hc
    have hdd : d = d' := add_left_cancel h
    subst hdd
    rfl
  exact law_of_split Ψ hΨ Θ hΘ ev

end Canon

/-! ## 3. Pad maps at the query slots -/

section Pad
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem padRows_sub (b : CodeFam F) (l : LevelShape) {r : ℕ} (Q : Fin r → Fin l.n)
    (P P' : Fin l.m → Fin l.κ → F) :
    C08.padRows b l Q (P - P') = C08.padRows b l Q P - C08.padRows b l Q P' := by
  funext i c
  simp only [C08.padRows, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem padRows_add (b : CodeFam F) (l : LevelShape) {r : ℕ} (Q : Fin r → Fin l.n)
    (P P' : Fin l.m → Fin l.κ → F) :
    C08.padRows b l Q (P + P') = C08.padRows b l Q P + C08.padRows b l Q P' := by
  funext i c
  simp only [C08.padRows, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem padRows_zero (b : CodeFam F) (l : LevelShape) {r : ℕ} (Q : Fin r → Fin l.n) :
    C08.padRows b l Q 0 = 0 := by
  funext i c
  simp [C08.padRows]

/-- the pad image at a slot depends only on the slot's position -/
theorem padRows_congr (b : CodeFam F) (l : LevelShape) {r : ℕ} (Q : Fin r → Fin l.n)
    (P : Fin l.m → Fin l.κ → F) {i i' : Fin r} (h : Q i = Q i') :
    C08.padRows b l Q P i = C08.padRows b l Q P i' := by
  funext c
  simp only [C08.padRows, h]

/-- **PAD ⇒ surjectivity onto the canonical row blocks**: at a read set with `≤ κ` distinct
positions (repeats allowed), every position-respecting row block is a pad image. -/
theorem padRows_surj (b : CodeFam F) (l : LevelShape) (hPAD : (levelCode b l).PAD) {t : ℕ}
    (Q : QueryTuple t l.n) (hQ : (Finset.univ.image Q).card ≤ l.κ) (Y : Fin t → Fin l.m → F)
    (hY : ∀ i i', Q i = Q i' → Y i = Y i') : ∃ P, C08.padRows b l Q P = Y := by
  classical
  have hsurj : ∀ (r : ℕ) (rows : Fin r → Fin l.n), Function.Injective rows → r ≤ l.κ →
      Function.Surjective (fun pads : Fin l.κ → F =>
        fun i => ∑ j, pads j * (levelCode b l).genAt (rows i) (l.body + j)) :=
    fun r rows hinj hr => hPAD r rows hinj hr
  have hex := fun c : Fin l.m =>
    C08.exists_shift (fun x (j : Fin l.κ) => (levelCode b l).genAt x (l.body + j)) hsurj Q hQ
      (fun x => if h : ∃ i, Q i = x then Y h.choose c else 0)
  choose δ hδ using hex
  refine ⟨δ, funext fun i => funext fun c => ?_⟩
  have h : ∃ i', Q i' = Q i := ⟨i, rfl⟩
  have e := hδ c i
  simp only [h, ↓reduceDIte] at e
  simp only [C08.padRows]
  rw [e]
  exact congrFun (hY _ _ h.choose_spec) c

/-- the `W2` pad map at a read tuple (pads first, `[0, κ2)`) -/
def w2Pad (b : CodeFam F) (sh : Shape) {t : ℕ} (S : QueryTuple t sh.aux.n2)
    (p2 : Fin sh.aux.κ2 → F) : Fin t → F :=
  fun i => ∑ j, p2 j * (auxCode b sh).genAt (S i) j

theorem w2Pad_sub (b : CodeFam F) (sh : Shape) {t : ℕ} (S : QueryTuple t sh.aux.n2)
    (P P' : Fin sh.aux.κ2 → F) : w2Pad b sh S (P - P') = w2Pad b sh S P - w2Pad b sh S P' := by
  funext i
  simp only [w2Pad, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem w2Pad_add (b : CodeFam F) (sh : Shape) {t : ℕ} (S : QueryTuple t sh.aux.n2)
    (P P' : Fin sh.aux.κ2 → F) : w2Pad b sh S (P + P') = w2Pad b sh S P + w2Pad b sh S P' := by
  funext i
  simp only [w2Pad, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem w2Pad_zero (b : CodeFam F) (sh : Shape) {t : ℕ} (S : QueryTuple t sh.aux.n2) :
    w2Pad b sh S 0 = 0 := by
  funext i
  simp [w2Pad]

theorem w2Pad_congr (b : CodeFam F) (sh : Shape) {t : ℕ} (S : QueryTuple t sh.aux.n2)
    (P : Fin sh.aux.κ2 → F) {i i' : Fin t} (h : S i = S i') : w2Pad b sh S P i = w2Pad b sh S P i' := by
  simp only [w2Pad, h]

theorem w2Pad_surj (b : CodeFam F) (sh : Shape) (hPAD : (auxCode b sh).PAD) {t : ℕ}
    (S : QueryTuple t sh.aux.n2) (hS : (Finset.univ.image S).card ≤ sh.aux.κ2) (Y : Fin t → F)
    (hY : ∀ i i', S i = S i' → Y i = Y i') : ∃ P, w2Pad b sh S P = Y := by
  classical
  have hsurj : ∀ (r : ℕ) (rows : Fin r → Fin sh.aux.n2), Function.Injective rows →
      r ≤ sh.aux.κ2 →
      Function.Surjective (fun pads : Fin sh.aux.κ2 → F =>
        fun i => ∑ j, pads j * (auxCode b sh).genAt (rows i) j) := by
    intro r rows hinj hr
    have h : Function.Surjective (fun pads : Fin sh.aux.κ2 → F =>
        fun i => ∑ j : Fin sh.aux.κ2, pads j * (auxCode b sh).genAt (rows i) (0 + j)) :=
      hPAD r rows hinj hr
    simpa only [zero_add] using h
  obtain ⟨δ, hδ⟩ := C08.exists_shift (fun x (j : Fin sh.aux.κ2) => (auxCode b sh).genAt x j)
    hsurj S hS (fun x => if h : ∃ i, S i = x then Y h.choose else 0)
  refine ⟨δ, funext fun i => ?_⟩
  have h : ∃ i', S i' = S i := ⟨i, rfl⟩
  have e := hδ i
  simp only [h, ↓reduceDIte] at e
  simp only [w2Pad]
  rw [e]
  exact hY _ _ h.choose_spec

end Pad

/-! ## 4. The joint law of the whole canonical core vector (generic in the obs slot) -/

section Unif
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- the level-`s` pad map at the query slots `Q_s` of `ρ` -/
def padMap (b : CodeFam F) (ρ : Chals F p q sh) (s : Fin sh.levels.length) :
    (Fin (sh.levels.get s).m → Fin (sh.levels.get s).κ → F) →
      Fin (sh.levels.get s).t → Fin (sh.levels.get s).m → F :=
  C08.padRows b (sh.levels.get s) (M02.qOf ρ s)

/-- the `W2` pad map at the slots `S2` of `ρ` -/
def w2Map (b : CodeFam F) (ρ : Chals F p q sh) : (Fin sh.aux.κ2 → F) → Fin sh.aux.t2 → F :=
  w2Pad b sh (M02.s2Of ρ)

/-- the kernel coordinates of the pad blocks (the part of `p_s`, `p2` no read cell sees) -/
abbrev KerCoins (b : CodeFam F) (ρ : Chals F p q sh) : Type :=
  ((s : Fin sh.levels.length) →
      {P : Fin (sh.levels.get s).m → Fin (sh.levels.get s).κ → F // padMap b ρ s P = 0}) ×
    {p2 : Fin sh.aux.κ2 → F // w2Map b ρ p2 = 0}

noncomputable instance instFintypeKerCoins (b : CodeFam F) (ρ : Chals F p q sh) :
    Fintype (KerCoins b ρ) :=
  Fintype.ofFinite _

instance instNonemptyKerCoins (b : CodeFam F) (ρ : Chals F p q sh) : Nonempty (KerCoins b ρ) :=
  ⟨(fun _ => ⟨0, padRows_zero b _ _⟩, ⟨0, w2Pad_zero b sh _⟩)⟩

theorem padMap_sub (b : CodeFam F) (ρ : Chals F p q sh) (s : Fin sh.levels.length)
    (P P' : Fin (sh.levels.get s).m → Fin (sh.levels.get s).κ → F) :
    padMap b ρ s (P - P') = padMap b ρ s P - padMap b ρ s P' := padRows_sub b _ _ P P'

theorem padMap_add (b : CodeFam F) (ρ : Chals F p q sh) (s : Fin sh.levels.length)
    (P P' : Fin (sh.levels.get s).m → Fin (sh.levels.get s).κ → F) :
    padMap b ρ s (P + P') = padMap b ρ s P + padMap b ρ s P' := padRows_add b _ _ P P'

theorem w2Map_sub (b : CodeFam F) (ρ : Chals F p q sh) (P P' : Fin sh.aux.κ2 → F) :
    w2Map b ρ (P - P') = w2Map b ρ P - w2Map b ρ P' := w2Pad_sub b sh _ P P'

theorem w2Map_add (b : CodeFam F) (ρ : Chals F p q sh) (P P' : Fin sh.aux.κ2 → F) :
    w2Map b ρ (P + P') = w2Map b ρ P + w2Map b ρ P' := w2Pad_add b sh _ P P'

theorem qOf_firstOcc (ρ : Chals F p q sh) (s : Fin sh.levels.length) (i : Fin (sh.levels.get s).t) :
    M02.qOf ρ s (M02.firstOcc (M02.qv ρ s) i) = M02.qOf ρ s i :=
  Fin.ext (M02.firstOcc_spec (M02.qv ρ s) i)

theorem s2Of_firstOcc (ρ : Chals F p q sh) (i : Fin sh.aux.t2) :
    M02.s2Of ρ (M02.firstOcc (M02.s2v ρ) i) = M02.s2Of ρ i :=
  Fin.ext (M02.firstOcc_spec (M02.s2v ρ) i)

/-- canonical row blocks respect positions -/
theorem rows_resp (ρ : Chals F p q sh) (s : Fin sh.levels.length)
    (Y : Fin (sh.levels.get s).t → Fin (sh.levels.get s).m → F)
    (hY : ∀ i, Y (M02.firstOcc (M02.qv ρ s) i) = Y i) :
    ∀ i i', M02.qOf ρ s i = M02.qOf ρ s i' → Y i = Y i' := by
  intro i i' h
  have h' : M02.qv ρ s i = M02.qv ρ s i' := congrArg Fin.val h
  rw [← hY i, ← hY i', M02.firstOcc_congr _ h']

theorem w2_resp (ρ : Chals F p q sh) (Y : Fin sh.aux.t2 → F)
    (hY : ∀ i, Y (M02.firstOcc (M02.s2v ρ) i) = Y i) :
    ∀ i i', M02.s2Of ρ i = M02.s2Of ρ i' → Y i = Y i' := by
  intro i i' h
  have h' : M02.s2v ρ i = M02.s2v ρ i' := congrArg Fin.val h
  rw [← hY i, ← hY i', M02.firstOcc_congr _ h']

theorem padMap_fo (b : CodeFam F) (ρ : Chals F p q sh) (s : Fin sh.levels.length)
    (P : Fin (sh.levels.get s).m → Fin (sh.levels.get s).κ → F) (i : Fin (sh.levels.get s).t) :
    padMap b ρ s P (M02.firstOcc (M02.qv ρ s) i) = padMap b ρ s P i :=
  padRows_congr b _ _ P (qOf_firstOcc ρ s i)

theorem w2Map_fo (b : CodeFam F) (ρ : Chals F p q sh) (P : Fin sh.aux.κ2 → F) (i : Fin sh.aux.t2) :
    w2Map b ρ P (M02.firstOcc (M02.s2v ρ) i) = w2Map b ρ P i :=
  w2Pad_congr b sh _ P (s2Of_firstOcc ρ i)

/-- the row block of a canonical core vector is canonical -/
theorem canon_rows (ρ : Chals F p q sh) (z : CanonSim ρ) (s : Fin sh.levels.length)
    (i : Fin (sh.levels.get s).t) :
    z.1.2.2.1 s (M02.firstOcc (M02.qv ρ s) i) = z.1.2.2.1 s i :=
  congrArg (fun y : SimCoins F (ell p q) sh => y.2.2.1 s i) z.2

theorem canon_w2 (ρ : Chals F p q sh) (z : CanonSim ρ) (i : Fin sh.aux.t2) :
    z.1.2.2.2.2.1 (M02.firstOcc (M02.s2v ρ) i) = z.1.2.2.2.2.1 i :=
  congrArg (fun y : SimCoins F (ell p q) sh => y.2.2.2.2.1 i) z.2

/-- sections of the level pad maps on canonical row blocks (PAD + read budget) -/
theorem padMap_section (b : CodeFam F) (ρ : Chals F p q sh) (hPAD : PADHyps b sh)
    (s : Fin sh.levels.length)
    (hQ : (Finset.univ.image (M02.qOf ρ s)).card ≤ (sh.levels.get s).κ) :
    ∃ σ : (Fin (sh.levels.get s).t → Fin (sh.levels.get s).m → F) →
        (Fin (sh.levels.get s).m → Fin (sh.levels.get s).κ → F),
      ∀ Y, (∀ i, Y (M02.firstOcc (M02.qv ρ s) i) = Y i) → padMap b ρ s (σ Y) = Y := by
  classical
  have hP : (levelCode b (sh.levels.get s)).PAD := hPAD.1 _ (List.get_mem _ _)
  have : ∀ Y : Fin (sh.levels.get s).t → Fin (sh.levels.get s).m → F, ∃ P,
      (∀ i, Y (M02.firstOcc (M02.qv ρ s) i) = Y i) → padMap b ρ s P = Y := by
    intro Y
    by_cases hY : ∀ i, Y (M02.firstOcc (M02.qv ρ s) i) = Y i
    · obtain ⟨P, hP'⟩ := padRows_surj b _ hP (M02.qOf ρ s) hQ Y (rows_resp ρ s Y hY)
      exact ⟨P, fun _ => hP'⟩
    · exact ⟨0, fun h => absurd h hY⟩
  choose σ hσ using this
  exact ⟨σ, hσ⟩

theorem w2Map_section (b : CodeFam F) (ρ : Chals F p q sh) (hPAD : PADHyps b sh)
    (hS : (Finset.univ.image (M02.s2Of ρ)).card ≤ sh.aux.κ2) :
    ∃ σ : (Fin sh.aux.t2 → F) → (Fin sh.aux.κ2 → F),
      ∀ Y, (∀ i, Y (M02.firstOcc (M02.s2v ρ) i) = Y i) → w2Map b ρ (σ Y) = Y := by
  classical
  have : ∀ Y : Fin sh.aux.t2 → F, ∃ P,
      (∀ i, Y (M02.firstOcc (M02.s2v ρ) i) = Y i) → w2Map b ρ P = Y := by
    intro Y
    by_cases hY : ∀ i, Y (M02.firstOcc (M02.s2v ρ) i) = Y i
    · obtain ⟨P, hP'⟩ := w2Pad_surj b sh hPAD.2 (M02.s2Of ρ) hS Y (w2_resp ρ Y hY)
      exact ⟨P, fun _ => hP'⟩
    · exact ⟨0, fun h => absurd h hY⟩
  choose σ hσ using this
  exact ⟨σ, hσ⟩

/-- **Joint law of the whole canonical core vector at a read set within the pad budgets**, for
EVERY obs slot with the frozen block-triangular structure, every statement `x`, every witness `w`
(satisfying or not) and every challenge sequence `ρ` (zero and repeated positions included). -/
theorem unif_at (b : CodeFam F) (obs : G06R2.M02.ObsFn F p q sh)
    (hfr : G06R2.M04.front obs) (hga : G06R2.M04.gadget obs) (hfo : ∀ s, G06R2.M04.fold obs s)
    (hrows : ∀ s, G06R2.M05.rows b obs M02.qOf s) (hw2 : G06R2.M05.w2 b obs M02.s2Of)
    (hresp : G06R2.M05.responses obs) (hPAD : PADHyps b sh) (x : Fin p → F) (w : Fin q → F)
    (ρ : Chals F p q sh)
    (hQ : ∀ s, (Finset.univ.image (M02.qOf ρ s)).card ≤ (sh.levels.get s).κ)
    (hS : (Finset.univ.image (M02.s2Of ρ)).card ≤ sh.aux.κ2)
    (ev : SimCoins F (ell p q) sh → Bool) :
    prob (fun c : Coins F p q sh => ev (M02.canon ρ (obs x w c ρ))) =
      prob (fun y : SimCoins F (ell p q) sh => ev (M02.canon ρ y)) := by
  classical
  choose σ hσ using fun s => padMap_section b ρ hPAD s (hQ s)
  obtain ⟨σ2, hσ2⟩ := w2Map_section b ρ hPAD hS
  have hker : ∀ s P, padMap b ρ s (P - σ s (padMap b ρ s P)) = 0 := fun s P => by
    rw [padMap_sub, hσ s _ (padMap_fo b ρ s P), sub_self]
  have hker2 : ∀ P, w2Map b ρ (P - σ2 (w2Map b ρ P)) = 0 := fun P => by
    rw [w2Map_sub, hσ2 _ (w2Map_fo b ρ P), sub_self]
  let Ψ : Coins F p q sh → CanonSim ρ × KerCoins b ρ := fun c =>
    (⟨M02.canon ρ (obs x w c ρ), M02.canon_idem ρ _⟩,
      (fun s => ⟨c.2.2.1 s - σ s (padMap b ρ s (c.2.2.1 s)), hker s _⟩,
        ⟨c.2.2.2.2.1 - σ2 (w2Map b ρ c.2.2.2.2.1), hker2 _⟩))
  let Θ : CanonSim ρ × KerCoins b ρ → Coins F p q sh := fun z =>
    (z.1.1.1, z.1.1.2.1, fun s => σ s (z.1.1.2.2.1 s) + (z.2.1 s).1,
      fun s => (M01.stageObsEquiv _).symm (z.1.1.2.2.2.1 s), σ2 z.1.1.2.2.2.2.1 + z.2.2.1,
      z.1.1.2.2.2.2.2.1, z.1.1.2.2.2.2.2.2)
  -- the reverse map is injective (apply the pad maps to recover the canonical rows)
  have hΘ : Function.Injective Θ := by
    rintro ⟨z, k⟩ ⟨z', k'⟩ h
    simp only [Θ, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    have hrow : ∀ s, z.1.2.2.1 s = z'.1.2.2.1 s ∧ k.1 s = k'.1 s := by
      intro s
      have e := congrFun h3 s
      have ez := congrArg (padMap b ρ s) e
      rw [padMap_add, padMap_add, hσ s _ (canon_rows ρ z s), hσ s _ (canon_rows ρ z' s), (k.1 s).2, (k'.1 s).2,
        add_zero, add_zero] at ez
      refine ⟨ez, Subtype.ext ?_⟩
      rw [ez] at e
      exact add_left_cancel e
    have hw : z.1.2.2.2.2.1 = z'.1.2.2.2.2.1 ∧ k.2 = k'.2 := by
      have ez := congrArg (w2Map b ρ) h5
      rw [w2Map_add, w2Map_add, hσ2 _ (canon_w2 ρ z), hσ2 _ (canon_w2 ρ z'), k.2.2, k'.2.2, add_zero, add_zero] at ez
      refine ⟨ez, Subtype.ext ?_⟩
      rw [ez] at h5
      exact add_left_cancel h5
    have hfold : z.1.2.2.2.1 = z'.1.2.2.2.1 :=
      funext fun s => (M01.stageObsEquiv _).symm.injective (congrFun h4 s)
    have hz : z = z' := Subtype.ext (Prod.ext h1 (Prod.ext h2 (Prod.ext
      (funext fun s => (hrow s).1) (Prod.ext hfold (Prod.ext hw.1 (Prod.ext h6 h7))))))
    have hk : k = k' := Prod.ext (funext fun s => (hrow s).2) hw.2
    rw [hz, hk]
  -- the coin map is injective: strong induction over the frozen coin order
  have hΨ : Function.Injective Ψ := by
    intro c c' h
    simp only [Ψ, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨hz, hk, hk2⟩ := h
    have hks : ∀ s, c.2.2.1 s - σ s (padMap b ρ s (c.2.2.1 s)) =
        c'.2.2.1 s - σ s (padMap b ρ s (c'.2.2.1 s)) := fun s =>
      congrArg Subtype.val (congrFun hk s)
    have hk2' : c.2.2.2.2.1 - σ2 (w2Map b ρ c.2.2.2.2.1) =
        c'.2.2.2.2.1 - σ2 (w2Map b ρ c'.2.2.2.2.1) := hk2
    have hT : (obs x w c ρ).1 = (obs x w c' ρ).1 := congrArg (fun y => y.1) hz
    have hTU : (obs x w c ρ).2.1 = (obs x w c' ρ).2.1 := congrArg (fun y => y.2.1) hz
    have hRow : ∀ s i, (obs x w c ρ).2.2.1 s (M02.firstOcc (M02.qv ρ s) i) =
        (obs x w c' ρ).2.2.1 s (M02.firstOcc (M02.qv ρ s) i) := fun s i =>
      congrArg (fun y : SimCoins F (ell p q) sh => y.2.2.1 s i) hz
    have hFold : (obs x w c ρ).2.2.2.1 = (obs x w c' ρ).2.2.2.1 :=
      by
      have h := congrArg (fun y : SimCoins F (ell p q) sh => y.2.2.2.1) hz
      exact h
    have hW : ∀ i, (obs x w c ρ).2.2.2.2.1 (M02.firstOcc (M02.s2v ρ) i) =
        (obs x w c' ρ).2.2.2.2.1 (M02.firstOcc (M02.s2v ρ) i) := fun i =>
      congrArg (fun y : SimCoins F (ell p q) sh => y.2.2.2.2.1 i) hz
    have hUa : (obs x w c ρ).2.2.2.2.2.1 = (obs x w c' ρ).2.2.2.2.2.1 :=
      by
      have h := congrArg (fun y : SimCoins F (ell p q) sh => y.2.2.2.2.2.1) hz
      exact h
    have hU2 : (obs x w c ρ).2.2.2.2.2.2 = (obs x w c' ρ).2.2.2.2.2.2 :=
      by
      have h := congrArg (fun y : SimCoins F (ell p q) sh => y.2.2.2.2.2.2) hz
      exact h
    -- front masks
    have h1 : c.1 = c'.1 := by
      apply M04.frontObsVec_injective (ell p q)
      have e := hfr x w ρ c c'
      rw [hT] at e
      exact sub_right_inj.mp e
    -- (ρ1, ρ2)
    have h2 : c.2.1 = c'.2.1 := by
      have e := hga x w ρ c c'
      rw [hTU] at e
      exact sub_right_inj.mp e
    -- a pad block, once every block before it agrees
    have hpad : ∀ s : Fin sh.levels.length, G06R2.M04.AgreeBeforePad s.val c c' →
        c.2.2.1 s = c'.2.2.1 s := by
      intro s hag
      have e := hrows s x w ρ c c' hag
      have hPR : padMap b ρ s (c.2.2.1 s) = padMap b ρ s (c'.2.2.1 s) := by
        funext i col
        have e1 := congrFun (congrFun e (M02.firstOcc (M02.qv ρ s) i)) col
        simp only [Pi.sub_apply] at e1
        rw [congrFun (hRow s i) col] at e1
        have e2 := sub_right_inj.mp e1
        rw [← padMap_fo b ρ s (c.2.2.1 s) i, ← padMap_fo b ρ s (c'.2.2.1 s) i]
        exact e2
      have e3 := hks s
      rw [hPR] at e3
      exact sub_left_inj.mp e3
    -- a fold-mask block, once every block before it agrees
    have hmask : ∀ s : Fin sh.levels.length, G06R2.M04.AgreeBeforeMask s.val c c' →
        c.2.2.2.1 s = c'.2.2.2.1 s := by
      intro s hag
      have e := hfo s x w ρ c c' hag
      rw [hFold] at e
      exact M01.stageObserve_injective _ (sub_right_inj.mp e)
    have hlev : ∀ n, ∀ s : Fin sh.levels.length, s.val < n →
        c.2.2.1 s = c'.2.2.1 s ∧ c.2.2.2.1 s = c'.2.2.2.1 s := by
      intro n
      induction n with
      | zero => intro s hs; omega
      | succ n ih =>
        intro s hs
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
        · exact ih s hlt
        · have hag : G06R2.M04.AgreeBeforePad s.val c c' :=
            ⟨h1, h2, fun s' hs' => (ih s' (by omega)).1, fun s' hs' => (ih s' (by omega)).2⟩
          have hp := hpad s hag
          have hagm : G06R2.M04.AgreeBeforeMask s.val c c' :=
            ⟨hag, fun s' hs' => by rw [show s' = s from Fin.ext hs']; exact hp⟩
          exact ⟨hp, hmask s hagm⟩
    have hP : c.2.2.1 = c'.2.2.1 := funext fun s => (hlev (s.val + 1) s (by omega)).1
    have hM : c.2.2.2.1 = c'.2.2.2.1 := funext fun s => (hlev (s.val + 1) s (by omega)).2
    have hag2 : G06R2.M05.AgreeBeforeP2 c c' := ⟨h1, h2, hP, hM⟩
    -- the `W2` pad block
    have hp2 : c.2.2.2.2.1 = c'.2.2.2.2.1 := by
      have e := hw2 x w ρ c c' hag2
      have hPW : w2Map b ρ c.2.2.2.2.1 = w2Map b ρ c'.2.2.2.2.1 := by
        funext i
        have e1 := congrFun e (M02.firstOcc (M02.s2v ρ) i)
        simp only [Pi.sub_apply] at e1
        rw [hW i] at e1
        have e2 := sub_right_inj.mp e1
        rw [← w2Map_fo b ρ c.2.2.2.2.1 i, ← w2Map_fo b ρ c'.2.2.2.2.1 i]
        exact e2
      have e3 := hk2'
      rw [hPW] at e3
      exact sub_left_inj.mp e3
    -- the blinders
    have hga' : c.2.2.2.2.2.1 = c'.2.2.2.2.2.1 := by
      have e := hresp.1 x w ρ c c' hag2 hp2
      rw [hUa] at e
      exact sub_right_inj.mp e
    have hg2 : c.2.2.2.2.2.2 = c'.2.2.2.2.2.2 := by
      have e := hresp.2 x w ρ c c' hag2 hp2 hga'
      rw [hU2] at e
      exact sub_right_inj.mp e
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext hP (Prod.ext hM (Prod.ext hp2 (Prod.ext hga' hg2)))))
  have hL := law_of_split Ψ hΨ Θ hΘ (fun z : CanonSim ρ => ev z.1)
  have hR := canon_law ρ (fun z : CanonSim ρ => ev z.1)
  exact hL.trans hR.symm

/-- the read budgets of `Adm` (LevelAdm `t ≤ κ`, AuxAdm `t2 ≤ κ2`) bound the DISTINCT read
positions of every challenge sequence -/
theorem readBudget_of_adm (hadm : Adm p q sh) (ρ : Chals F p q sh) :
    (∀ s, (Finset.univ.image (M02.qOf ρ s)).card ≤ (sh.levels.get s).κ) ∧
      (Finset.univ.image (M02.s2Of ρ)).card ≤ sh.aux.κ2 := by
  refine ⟨fun s => ?_, ?_⟩
  · have hl := hadm.2.2.1 _ (List.get_mem sh.levels s)
    calc (Finset.univ.image (M02.qOf ρ s)).card ≤ (Finset.univ : Finset (Fin _)).card :=
          Finset.card_image_le
      _ = (sh.levels.get s).t := by simp
      _ ≤ _ := hl.2.2.2.1
  · calc (Finset.univ.image (M02.s2Of ρ)).card ≤ (Finset.univ : Finset (Fin _)).card :=
          Finset.card_image_le
      _ = sh.aux.t2 := by simp
      _ ≤ _ := hadm.2.2.2.1.2.2.2

/-- **`unif` from the frozen block structure** (generic in the obs slot) -/
theorem unif_of (b : CodeFam F) (obs : G06R2.M02.ObsFn F p q sh)
    (hfr : G06R2.M04.front obs) (hga : G06R2.M04.gadget obs) (hfo : ∀ s, G06R2.M04.fold obs s)
    (hrows : ∀ s, G06R2.M05.rows b obs M02.qOf s) (hw2 : G06R2.M05.w2 b obs M02.s2Of)
    (hresp : G06R2.M05.responses obs) : G06R2.M05.unif b obs M02.canon := by
  intro hadm hPAD x w ρ ev
  obtain ⟨hQ, hS⟩ := readBudget_of_adm hadm ρ
  exact unif_at b obs hfr hga hfo hrows hw2 hresp hPAD x w ρ hQ hS ev

end Unif

/-! ## 5. The honest oracle rows, `W2` cells and terminal responses -/

section HonestCells
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- generator entry of the length-`n`, dimension-`K` code at ℕ indices (`0` off range) -/
def genN (b : CodeFam F) (n : ℕ+) (K : ℕ) (x k : ℕ) : F :=
  if h : x < n ∧ k < K then b n K ⟨x, h.1⟩ ⟨k, h.2⟩ else 0

/-- row `x`, column `col` of the level-`l` encoding of ℕ-indexed coefficient columns -/
def rowN (b : CodeFam F) (l : LevelShape) (cols : ℕ → ℕ → F) (x col : ℕ) : F :=
  ∑ k ∈ Finset.range l.K, cols col k * genN b l.n l.K x k

/-- the non-pad part of `rowN` (coordinates outside the LAY-DP pad block `[B, B+κ)`) -/
def restN (b : CodeFam F) (l : LevelShape) (cols : ℕ → ℕ → F) (x col : ℕ) : F :=
  ∑ k ∈ Finset.range l.K,
    if l.body ≤ k ∧ k < l.body + l.κ then 0 else cols col k * genN b l.n l.K x k

/-- split a range sum at the block `[a, a+κ)` -/
theorem sum_range_split {M : Type} [AddCommMonoid M] (K a κ : ℕ) (h : a + κ ≤ K) (f : ℕ → M) :
    ∑ k ∈ Finset.range K, f k =
      (∑ k ∈ Finset.range K, if a ≤ k ∧ k < a + κ then 0 else f k) +
        ∑ j ∈ Finset.range κ, f (a + j) := by
  have e1 : ∑ k ∈ Finset.range K, f k =
      (∑ k ∈ Finset.range K, if a ≤ k ∧ k < a + κ then 0 else f k) +
        ∑ k ∈ Finset.range K, if a ≤ k ∧ k < a + κ then f k else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have e2 : (∑ k ∈ Finset.range K, if a ≤ k ∧ k < a + κ then f k else 0) =
      ∑ k ∈ Finset.Ico a (a + κ), f k := by
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [e1, e2, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

theorem natOf2_apply {m K : ℕ} (k : Fin m → Fin K → F) {C i : ℕ} (hC : C < m) (hi : i < K) :
    R00.natOf2 k C i = k ⟨C, hC⟩ ⟨i, hi⟩ := by
  simp [R00.natOf2, hC, hi]

/-- a cell `x·m + col` of an encoded word is the ℕ-indexed row sum -/
theorem wordCell_encInter (b : CodeFam F) (n : ℕ+) (K m : ℕ) (cols : Fin m → Fin K → F)
    {X C : ℕ} (hX : X < n) (hC : C < m) :
    P00.wordCell (encInter b n K m cols) (X * m + C) =
      ∑ k ∈ Finset.range K, R00.natOf2 cols C k * genN b n K X k := by
  have hpos : X * m + C = (⟨C, hC⟩ : Fin m).val + m * (⟨X, hX⟩ : Fin n).val := by
    simp only; ring
  rw [hpos, P00.wordCell_flat, Finset.sum_range]
  simp only [encInter, enc]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [R00.natOf2, genN, hC, hX, k.isLt]

/-- the read cells of oracle `O_s` in the honest transcript: row sums of the stage columns
`colsAt s` at a challenge view `V` that no coin enters -/
theorem cell_oracle (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (w : Fin q → F) (ρ : Chals F p q sh) (s : ℕ) (hs : s < sh.S) :
    ∃ V : R00.TView F p q sh, ∀ (c : Coins F p q sh) (X C : ℕ), X < (sh.levelAt s).n →
      C < (sh.levelAt s).m →
      M02.cellAt (M02.honestOf (P00.prover b cs) x w c ρ) (M02.oracleRound p q sh s)
          (X * (sh.levelAt s).m + C) =
        rowN b (sh.levelAt s) (P00.colsAt w c V s) X C := by
  have hk := M02.roundsOf_eq p q sh
  rcases Nat.eq_zero_or_pos s with h0 | h0
  · subst h0
    refine ⟨P00.chv (ρ.take 0 (Nat.zero_le _)), fun c X C hX hC => ?_⟩
    rw [← M02.level0_eq_levelAt] at hX hC ⊢
    have hpos : X * sh.level0.m + C < len p q sh 1 := by
      rw [len_one]; exact M02.mul_add_lt hX hC
    simp only [M02.oracleRound, ↓reduceIte]
    rw [M04.cellAt_honest b cs x w ρ c 1 _ (by omega) (by omega) hpos, roundKind_one]
    simp only [P00.proverKind]
    rw [wordCell_encInter b _ _ _ _ hX hC]
    rfl
  · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have hs1 : s' + 1 < sh.S := hs
    have hsw := M02.switchIdx_lt (p := p) (q := q) hs1
    have hsw0 : 0 < switchIdx (ell p q) sh s' := by unfold switchIdx; omega
    refine ⟨P00.chv (ρ.take (switchIdx (ell p q) sh s' - 1) (by omega)), fun c X C hX hC => ?_⟩
    have hpos : X * (sh.levelAt (s' + 1)).m + C < len p q sh (switchIdx (ell p q) sh s') := by
      rw [I03.len_switch _ _ _ hs1]; exact M02.mul_add_lt hX hC
    simp only [M02.oracleRound, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [M04.cellAt_honest b cs x w ρ c _ _ hsw0 hsw.le hpos, I02.roundKind_switch _ _ hs1]
    simp only [P00.proverKind]
    rw [wordCell_encInter b _ _ _ _ hX hC]
    unfold rowN
    refine Finset.sum_congr rfl fun k hk' => ?_
    rw [Finset.mem_range] at hk'
    rw [natOf2_apply _ hC hk']
    rfl

/-- every read row of `O_s` (the core-vector row block) is a row sum of the stage columns -/
theorem row_honest (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (w : Fin q → F) (ρ : Chals F p q sh) (s : Fin sh.levels.length) :
    ∃ V : R00.TView F p q sh, ∀ (c : Coins F p q sh) (i : Fin (sh.levels.get s).t)
      (col : Fin (sh.levels.get s).m),
      (M02.obsOf (P00.prover b cs) x w c ρ).2.2.1 s i col =
        rowN b (sh.levels.get s) (P00.colsAt w c V s.val) (M02.qOf ρ s i).val col.val := by
  obtain ⟨V, hV⟩ := cell_oracle b cs x w ρ s.val s.isLt
  rw [M02.levelAt_get] at hV
  exact ⟨V, fun c i col => hV c _ _ (M02.qOf ρ s i).isLt col.isLt⟩

theorem natOf2_cast {L L' : LevelShape} (e : L = L') (X : Fin L.m → Fin L.κ → F) :
    R00.natOf2 (e ▸ X : Fin L'.m → Fin L'.κ → F) = R00.natOf2 X := by
  subst e; rfl

/-- the frozen level-0 pad transport is invisible at ℕ indices -/
theorem natOf2_pads0 (c : Coins F p q sh) (h : 0 < sh.levels.length) :
    R00.natOf2 (G06R2.P00.pads0 c h) = R00.natOf2 (c.2.2.1 ⟨0, h⟩) :=
  natOf2_cast (G06R2.P00.get_zero_eq_level0 sh h) _

/-- the pad block `[B, B+κ)` of the stage-`s` columns holds exactly the pad coins `p_s` -/
theorem colsAt_pad (w : Fin q → F) (c : Coins F p q sh) (V : R00.TView F p q sh) (s : ℕ)
    (hs : s < sh.levels.length) (C J : ℕ) (hC : C < (sh.levelAt s).m) (hJ : J < (sh.levelAt s).κ) :
    P00.colsAt w c V s C ((sh.levelAt s).body + J) = R00.natOf2 (c.2.2.1 ⟨s, hs⟩) C J := by
  cases s with
  | zero =>
    rw [← M02.level0_eq_levelAt] at hC hJ ⊢
    have hK : sh.level0.body + J < sh.level0.K := by unfold LevelShape.K; omega
    rw [P00.colsAt, natOf2_apply _ hC hK]
    simp only [P00.w1Cols, placeLevel0]
    rw [show (⟨sh.level0.body + J, hK⟩ : Fin sh.level0.K) = padPos sh.level0 ⟨J, hJ⟩ from rfl,
      layoutCol_padPos]
    simp only [P00.padsL0, hs, ↓reduceDIte]
    rw [← natOf2_pads0 c hs, natOf2_apply _ hC hJ]
  | succ s' =>
    have hK : (sh.levelAt (s' + 1)).body + J < (sh.levelAt (s' + 1)).K := by
      unfold LevelShape.K; omega
    rw [P00.colsAt, natOf2_apply _ hC hK]
    simp only [placeNext]
    rw [show (⟨(sh.levelAt (s' + 1)).body + J, hK⟩ : Fin (sh.levelAt (s' + 1)).K) =
      padPos (sh.levelAt (s' + 1)) ⟨J, hJ⟩ from rfl, layoutCol_padPos]
    simp only [P00.padsN, hs, ↓reduceDIte]

/-- outside the pad block a LAY-DP column does not see its pads -/
theorem layoutCol_nonpad (l : LevelShape) (body car : ℕ → F) (pads pads' : Fin l.κ → F) (col : ℕ)
    (i : Fin l.K) (h : ¬ (l.body ≤ i.val ∧ i.val < l.body + l.κ)) :
    layoutCol l body car pads col i = layoutCol l body car pads' col i := by
  unfold layoutCol
  by_cases h1 : i.val < l.body
  · simp only [h1, ↓reduceDIte]
  · have h2 : ¬ i.val < l.body + l.κ := fun h2 => h ⟨by omega, h2⟩
    simp only [h1, h2, ↓reduceDIte]

/-- the stage-`s` columns outside the pad block depend only on the front masks and `p_{<s}` -/
theorem colsAt_nonpad (w : Fin q → F) (V : R00.TView F p q sh) {c c' : Coins F p q sh}
    (h1 : c.1 = c'.1) (s : ℕ)
    (hp : ∀ s' : Fin sh.levels.length, s'.val < s → c.2.2.1 s' = c'.2.2.1 s') (C k : ℕ)
    (hk : ¬ ((sh.levelAt s).body ≤ k ∧ k < (sh.levelAt s).body + (sh.levelAt s).κ)) :
    P00.colsAt w c V s C k = P00.colsAt w c' V s C k := by
  cases s with
  | zero =>
    rw [← M02.level0_eq_levelAt] at hk
    rw [P00.colsAt, P00.colsAt]
    unfold R00.natOf2
    split_ifs with hCK
    · simp only [P00.w1Cols, placeLevel0]
      rw [h1]
      exact layoutCol_nonpad _ _ _ _ _ _ _ hk
    · rfl
  | succ s' =>
    have hv := M04.colsAt_congr w V h1 s' (fun s'' hs'' => hp s'' (by omega))
    rw [P00.colsAt, P00.colsAt, hv]
    unfold R00.natOf2
    split_ifs with hCK
    · simp only [placeNext]
      exact layoutCol_nonpad _ _ _ _ _ _ _ hk
    · rfl

theorem genAt_eq_genN (b : CodeFam F) (l : LevelShape) (x : Fin l.n) (k : ℕ) :
    (levelCode b l).genAt x k = genN b l.n l.K x.val k := by
  unfold LevelCode.genAt genN
  by_cases hk : k < l.K
  · simp only [levelCode, hk, x.isLt, and_self, ↓reduceDIte]
  · simp only [levelCode, hk, and_false, ↓reduceDIte]

theorem auxGenAt_eq_genN (b : CodeFam F) (sh : Shape) (x : Fin sh.aux.n2) (k : ℕ) :
    (auxCode b sh).genAt x k = genN b sh.aux.n2 sh.K2 x.val k := by
  unfold LevelCode.genAt genN
  by_cases hk : k < sh.K2
  · simp only [auxCode, hk, x.isLt, and_self, ↓reduceDIte]
  · simp only [auxCode, hk, and_false, ↓reduceDIte]

theorem rowN_split (b : CodeFam F) (l : LevelShape) (cols : ℕ → ℕ → F) (X C : ℕ) :
    rowN b l cols X C = restN b l cols X C +
      ∑ j : Fin l.κ, cols C (l.body + j.val) * genN b l.n l.K X (l.body + j.val) := by
  unfold rowN restN
  rw [sum_range_split l.K l.body l.κ (by unfold LevelShape.K; omega)
    (fun k => cols C k * genN b l.n l.K X k)]
  congr 1
  rw [Finset.sum_range]

/-- a read row minus the pad image of `p_s` is the non-pad row sum -/
theorem rowN_sub_padRows (b : CodeFam F) (l : LevelShape) {t : ℕ} (Q : QueryTuple t l.n)
    (P : Fin l.m → Fin l.κ → F) (cols : ℕ → ℕ → F)
    (hF1 : ∀ (col : Fin l.m) (j : Fin l.κ), cols col.val (l.body + j.val) = P col j)
    (i : Fin t) (col : Fin l.m) :
    rowN b l cols (Q i).val col.val - C08.padRows b l Q P i col = restN b l cols (Q i).val col.val := by
  rw [rowN_split]
  have e : ∑ j : Fin l.κ, cols col.val (l.body + j.val) * genN b l.n l.K (Q i).val (l.body + j.val) =
      C08.padRows b l Q P i col := by
    unfold C08.padRows
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hF1, genAt_eq_genN]
  rw [e, add_sub_cancel_right]

/-- **M05.1 (frozen `G06R2.M05.rows`)** for the honest core vector: the read rows of `O_s` are
`padRows(p_s)` plus a shift of the front masks and `p_{<s}` only -/
theorem rows_holds (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (s : Fin sh.levels.length) :
    G06R2.M05.rows b (M02.obsOf (P00.prover b cs)) M02.qOf s := by
  intro x w ρ c c' hag
  obtain ⟨h1, -, hpre, -⟩ := hag
  obtain ⟨V, hV⟩ := row_honest b cs x w ρ s
  have hF1 : ∀ (d : Coins F p q sh) (col : Fin (sh.levels.get s).m) (j : Fin (sh.levels.get s).κ),
      P00.colsAt w d V s.val col.val ((sh.levels.get s).body + j.val) = d.2.2.1 s col j := by
    intro d col j
    have h := colsAt_pad w d V s.val s.isLt
    rw [M02.levelAt_get] at h
    rw [h col.val j.val col.isLt j.isLt, natOf2_apply _ col.isLt j.isLt]
  have hF2 : ∀ C k : ℕ,
      ¬ ((sh.levels.get s).body ≤ k ∧ k < (sh.levels.get s).body + (sh.levels.get s).κ) →
      P00.colsAt w c V s.val C k = P00.colsAt w c' V s.val C k := by
    have h := colsAt_nonpad w V h1 s.val hpre
    rw [M02.levelAt_get] at h
    exact h
  funext i col
  simp only [Pi.sub_apply]
  rw [hV c i col, hV c' i col, rowN_sub_padRows b _ _ _ _ (hF1 c) i col,
    rowN_sub_padRows b _ _ _ _ (hF1 c') i col]
  unfold restN
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rfl
  · rw [hF2 _ _ hk]

/-- the read cells of `W2` in the honest transcript (`W2 = Enc_2(f2)`, round `ℓ+3`) -/
theorem w2_cell (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (w : Fin q → F) (ρ : Chals F p q sh) :
    ∃ V : R00.TView F p q sh, ∀ (c : Coins F p q sh) (i : Fin sh.aux.t2),
      (M02.obsOf (P00.prover b cs) x w c ρ).2.2.2.2.1 i =
        ∑ k ∈ Finset.range sh.K2,
          vecD (P00.f2H w c V cs x) k * genN b sh.aux.n2 sh.K2 (M02.s2Of ρ i).val k := by
  have hk := M02.roundsOf_eq p q sh
  refine ⟨P00.chv (ρ.take (ell p q + 3 - 1) (by omega)), fun c i => ?_⟩
  have hi : M02.s2v ρ i < len p q sh (ell p q + 3) := by
    rw [I03.len_commitW2]; exact (M02.s2Of ρ i).isLt
  show M02.cellAt (M02.honestOf (P00.prover b cs) x w c ρ) (ell p q + 3) (M02.s2v ρ i) = _
  rw [M04.cellAt_honest b cs x w ρ c _ _ (by omega) (by omega) hi, I02.roundKind_commitW2]
  simp only [P00.proverKind, M02.s2v, (M02.s2Of ρ i).isLt, ↓reduceDIte, enc]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [vecD, genN, k.isLt, (M02.s2Of ρ i).isLt]

theorem w2Sum_sub (b : CodeFam F) (sh : Shape) (f2 : Fin sh.K2 → F) (p2 : Fin sh.aux.κ2 → F)
    (hpad : ∀ j : Fin sh.aux.κ2, vecD f2 j.val = p2 j) (S : Fin sh.aux.n2) :
    (∑ k ∈ Finset.range sh.K2, vecD f2 k * genN b sh.aux.n2 sh.K2 S.val k) -
        ∑ j : Fin sh.aux.κ2, p2 j * (auxCode b sh).genAt S j =
      ∑ k ∈ Finset.range sh.K2,
        if 0 ≤ k ∧ k < 0 + sh.aux.κ2 then 0 else vecD f2 k * genN b sh.aux.n2 sh.K2 S.val k := by
  have e : ∑ j ∈ Finset.range sh.aux.κ2, vecD f2 (0 + j) * genN b sh.aux.n2 sh.K2 S.val (0 + j) =
      ∑ j : Fin sh.aux.κ2, p2 j * (auxCode b sh).genAt S j := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.zero_add, hpad, auxGenAt_eq_genN]
  rw [sum_range_split sh.K2 0 sh.aux.κ2 (by unfold Shape.K2; omega)
    (fun k => vecD f2 k * genN b sh.aux.n2 sh.K2 S.val k), e, add_sub_cancel_right]

theorem f2H_pad (w : Fin q → F) (c : Coins F p q sh) (V : R00.TView F p q sh)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (j : Fin sh.aux.κ2) :
    vecD (P00.f2H w c V cs x) j.val = c.2.2.2.2.1 j := by
  have hj : j.val < sh.K2 := by have := j.isLt; unfold Shape.K2; omega
  simp only [vecD, hj, ↓reduceDIte, P00.f2H, P00.f2Of, j.isLt]

theorem f2H_nonpad (w : Fin q → F) {c c' : Coins F p q sh} (V : R00.TView F p q sh)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (h2 : c.2.1 = c'.2.1)
    (hM : c.2.2.2.1 = c'.2.2.2.1) (k : ℕ) (hk : ¬ k < sh.aux.κ2) :
    vecD (P00.f2H w c V cs x) k = vecD (P00.f2H w c' V cs x) k := by
  unfold P00.f2H
  rw [h2, hM]
  unfold vecD
  split_ifs with hK
  · simp only [P00.f2Of, hk, ↓reduceDIte]
  · rfl

/-- **M05.2 (frozen `G06R2.M05.w2`)** for the honest core vector -/
theorem w2_holds (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M05.w2 b (M02.obsOf (P00.prover (sh := sh) b cs)) M02.s2Of := by
  intro x w ρ c c' hag
  obtain ⟨-, h2, -, hM⟩ := hag
  obtain ⟨V, hV⟩ := w2_cell b cs x w ρ
  funext i
  simp only [Pi.sub_apply]
  rw [hV c i, hV c' i, w2Sum_sub b sh _ _ (f2H_pad w c V cs x),
    w2Sum_sub b sh _ _ (f2H_pad w c' V cs x)]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rfl
  · rw [f2H_nonpad w V cs x h2 hM k (by omega)]

/-- the terminal cells of the honest transcript: `u_a = g_a + γ v^{(S)}`, `u2 = g2 + γ f2` -/
theorem term_cells (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (w : Fin q → F) (ρ : Chals F p q sh) :
    ∃ (γ : F) (V : R00.TView F p q sh), ∀ c : Coins F p q sh,
      (∀ i : Fin sh.NS, (M02.obsOf (P00.prover b cs) x w c ρ).2.2.2.2.2.1 i =
        c.2.2.2.2.2.1 i + γ * P00.vLast w c V i) ∧
      (∀ i : Fin sh.K2, (M02.obsOf (P00.prover b cs) x w c ρ).2.2.2.2.2.2 i =
        c.2.2.2.2.2.2 i + γ * P00.f2H w c V cs x i) := by
  have hr0 : 0 < termIdx (ell p q) sh := by
    rw [M02.termIdx_eq_rounds]; exact roundsOf_pos p q sh
  have hr : termIdx (ell p q) sh ≤ roundsOf p q sh := le_of_eq (M02.termIdx_eq_rounds p q sh)
  refine ⟨(P00.chv (ρ.take (termIdx (ell p q) sh - 1) (by omega))).fch (blindIdx (ell p q) sh),
    P00.chv (ρ.take (termIdx (ell p q) sh - 1) (by omega)), fun c => ⟨fun i => ?_, fun i => ?_⟩⟩
  · have hi : i.val < len p q sh (termIdx (ell p q) sh) := by rw [I03.len_term]; omega
    show M02.cellAt (M02.honestOf (P00.prover b cs) x w c ρ) (termIdx (ell p q) sh) i.val = _
    rw [M04.cellAt_honest b cs x w ρ c _ _ hr0 hr hi, I02.roundKind_term]
    simp only [P00.proverKind, P00.termCell, i.isLt, ↓reduceDIte]
  · have hi : sh.NS + i.val < len p q sh (termIdx (ell p q) sh) := by rw [I03.len_term]; omega
    show M02.cellAt (M02.honestOf (P00.prover b cs) x w c ρ) (termIdx (ell p q) sh)
      (sh.NS + i.val) = _
    rw [M04.cellAt_honest b cs x w ρ c _ _ hr0 hr hi, I02.roundKind_term]
    simp only [P00.proverKind, P00.termCell, show ¬ (sh.NS + i.val < sh.NS) by omega,
      ↓reduceDIte, Nat.add_sub_cancel_left, i.isLt]

/-- **M05.3 (frozen `G06R2.M05.responses`)** for the honest core vector -/
theorem responses_holds (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M05.responses (M02.obsOf (P00.prover (sh := sh) b cs)) := by
  refine ⟨fun x w ρ c c' hag _ => ?_, fun x w ρ c c' hag hp2 _ => ?_⟩
  · obtain ⟨γ, V, hV⟩ := term_cells b cs x w ρ
    obtain ⟨h1, -, hP, -⟩ := hag
    have hcols := M04.colsAt_congr w V h1 (sh.S - 1) (fun s' _ => congrFun hP s')
    funext i
    simp only [Pi.sub_apply]
    rw [(hV c).1 i, (hV c').1 i, add_sub_cancel_left, add_sub_cancel_left]
    simp only [P00.vLast, P00.vEnd, hcols]
  · obtain ⟨γ, V, hV⟩ := term_cells b cs x w ρ
    obtain ⟨-, h2, -, hM⟩ := hag
    funext i
    simp only [Pi.sub_apply]
    rw [(hV c).2 i, (hV c').2 i, add_sub_cancel_left, add_sub_cancel_left]
    simp only [P00.f2H, h2, hM, hp2]

end HonestCells

/-! ## 6. The frozen M05 target for the honest core vector; joint simulation of the core -/

section Target
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- **M05.4 (frozen `G06R2.M05.unif`, rev 5)** for the honest core vector: under `Adm` and
`PADHyps`, the JOINT law of the whole canonical core vector is the simulator's, for every `x`,
every `w` (satisfying or not) and every `ρ`. -/
theorem unif_holds (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M05.unif b (M02.obsOf (P00.prover (sh := sh) b cs)) M02.canon :=
  unif_of b _ (M04.front_holds b cs) (M04.gadget_holds b cs) (M04.fold_holds b cs)
    (rows_holds b cs) (w2_holds b cs) (responses_holds b cs)

/-- **M05 (frozen `G06R2.M05.Target`, rev 5)** at the integrated slots
`obs := M02.obsOf (P00.prover b cs)`, `canon := M02.canon`, `qOf := M02.qOf`,
`s2Of := M02.s2Of`, for every characteristic-two finite field, code family, constraint system and
shape (the `Adm`/`PADHyps` premises are inside the frozen `unif`). -/
theorem target [CharP F 2] (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M05.Target (sh := sh) b (M02.obsOf (P00.prover b cs)) M02.canon M02.qOf M02.s2Of :=
  ⟨rows_holds b cs, w2_holds b cs, responses_holds b cs, unif_holds b cs⟩

/-- **Joint core simulation (acceptance)**: under `Adm` and `PADHyps`, the joint law of the
challenges together with EVERY core cell of the REAL honest transcript (coins `Coins × Chals`)
equals the joint law of the challenges together with the same cells of the SIMULATED transcript
`Ψ_ρ(canon ρ y)` (coins `Chals × SimCoins`, the M03 simulator's), for every event, statement,
witness (no `Sat` premise) and verifier slot. -/
theorem core_joint_law (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (verifier : QueryFn F p q sh) (hadm : Adm p q sh) (hPAD : PADHyps b sh) (x : Fin p → F)
    (w : Fin q → F) (ev : Chals F p q sh → SimCoins F (ell p q) sh → Bool) :
    prob (fun cρ : Coins F p q sh × Chals F p q sh =>
        ev cρ.2 (M02.coreOf cρ.2 ((mkIOP (P00.prover b cs) verifier).honest x w cρ.1 cρ.2))) =
      prob (fun ρy : Chals F p q sh × SimCoins F (ell p q) sh =>
        ev ρy.1 (M02.coreOf ρy.1 (M02.psi b cs x ρy.1 (M02.canon ρy.1 ρy.2)))) := by
  have hL : prob (fun cρ : Coins F p q sh × Chals F p q sh =>
        ev cρ.2 (M02.coreOf cρ.2 ((mkIOP (P00.prover b cs) verifier).honest x w cρ.1 cρ.2))) =
      prob (fun ρc : Chals F p q sh × Coins F p q sh =>
        ev ρc.1 (M02.obsOf (P00.prover b cs) x w ρc.2 ρc.1)) :=
    M00.prob_bijective Prod.swap Prod.swap_bijective
      (fun ρc : Chals F p q sh × Coins F p q sh =>
        ev ρc.1 (M02.obsOf (P00.prover b cs) x w ρc.2 ρc.1))
  rw [hL, C04.prob_prod_eq_sum_div (fun ρ c => ev ρ (M02.obsOf (P00.prover b cs) x w c ρ)),
    C04.prob_prod_eq_sum_div
      (fun ρ y => ev ρ (M02.coreOf ρ (M02.psi b cs x ρ (M02.canon ρ y))))]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have h := unif_holds b cs hadm hPAD x w ρ (ev ρ)
  simp only [M02.obsOf, M02.canon_coreOf] at h
  simp only [M02.obsOf, M02.coreOf_psi, M02.canon_idem]
  exact h

/-- **Coordinator instantiation** (H00/M08: `b := P.code`, `cs := idx.denote`, `sh := P.shape`):
the `Adm` premise is `P.adm`; only `PADHyps` remains (producer C08 / RS.discharge). -/
theorem unif_params [CharP F 2] (P : Params F p q)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (hPAD : PADHyps P.code P.shape)
    (x : Fin p → F) (w : Fin q → F) (ρ : Chals F p q P.shape)
    (ev : SimCoins F (ell p q) P.shape → Bool) :
    prob (fun c : Coins F p q P.shape =>
        ev (M02.canon ρ (M02.obsOf (P00.prover P.code cs) x w c ρ))) =
      prob (fun y : SimCoins F (ell p q) P.shape => ev (M02.canon ρ y)) :=
  unif_holds P.code cs P.adm hPAD x w ρ ev

/-- **RS instance, premise-free**: for every RS bundle (`Adm` from `P.adm`, `PADHyps` from
`C08.rsParams_padHyps`), the joint law of the whole canonical core vector is the simulator's. -/
theorem unif_rs [CharP F 2] (P : RSParams F p q)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F)
    (ρ : Chals F p q P.shape) (ev : SimCoins F (ell p q) P.shape → Bool) :
    prob (fun c : Coins F p q P.shape =>
        ev (M02.canon ρ (M02.obsOf (P00.prover (rsFam P.field.β) cs) x w c ρ))) =
      prob (fun y : SimCoins F (ell p q) P.shape => ev (M02.canon ρ y)) :=
  unif_holds _ cs P.adm (C08.rsParams_padHyps P) x w ρ ev

end Target

/-! ## 7. Control: one read row more than the pad budget leaks jointly -/

section Control
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- the constant code family: every generator entry is `1` (all rows of every codeword equal) -/
def constCode (F : Type) [One F] : CodeFam F := fun _ _ _ _ => 1

/-- PAD for a one-or-zero-dimensional pad block whose generator entries are all nonzero units -/
theorem pad_le_one (L : LevelCode F) (hκ : L.padLen ≤ 1)
    (hgen : ∀ x (j : Fin L.padLen), L.genAt x (L.padStart + j) = 1) : L.PAD := by
  intro r rows _ hr v
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0
    exact ⟨0, funext fun i => i.elim0⟩
  · have hr1 : r = 1 := by omega
    have hp1 : L.padLen = 1 := by omega
    subst hr1
    refine ⟨fun _ => v 0, funext fun i => ?_⟩
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    beta_reduce
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin L.padLen)]
    · rw [hgen, mul_one]
    · intro j _ hj
      exact absurd (Fin.ext (by omega)) hj
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **the constant code satisfies `PADHyps`** at every shape whose pad budgets are `≤ 1` -/
theorem constCode_padHyps (hκ : ∀ l ∈ sh.levels, l.κ ≤ 1) (hκ2 : sh.aux.κ2 ≤ 1) :
    PADHyps (constCode F) sh := by
  refine ⟨fun l hl => pad_le_one _ (hκ l hl) fun x j => ?_, pad_le_one _ hκ2 fun x j => ?_⟩
  · have hj : l.body + j.val < l.K := by
      have := j.isLt; simp only [levelCode] at this; unfold LevelShape.K; omega
    simp [LevelCode.genAt, levelCode, constCode, hj]
  · have hj : j.val < sh.K2 := by
      have := j.isLt; simp only [auxCode] at this; unfold Shape.K2; omega
    simp [LevelCode.genAt, auxCode, constCode, hj]

/-- with the constant code every two read rows of `O_s` coincide, for every coin vector -/
theorem const_rows_eq (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
    (w : Fin q → F) (ρ : Chals F p q sh) (s : Fin sh.levels.length)
    (i i' : Fin (sh.levels.get s).t) (col : Fin (sh.levels.get s).m) (c : Coins F p q sh) :
    (M02.obsOf (P00.prover (constCode F) cs) x w c ρ).2.2.1 s i col =
      (M02.obsOf (P00.prover (constCode F) cs) x w c ρ).2.2.1 s i' col := by
  obtain ⟨V, hV⟩ := row_honest (constCode F) cs x w ρ s
  rw [hV c i col, hV c i' col]
  unfold rowN
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [genN, constCode]

/-- **Extra-row control**: at a read set with TWO distinct rows at a level `s` (with the constant
code, which satisfies `PADHyps` whenever every pad budget is `≤ 1`; then `t_s ≥ 2 > κ_s`, one row
more than the budget, so `Adm` fails), the joint law of the canonical core vector is NOT the
simulator's: the event "the two read rows agree in column 0" has real probability `1` and simulated
probability `< 1`. The budget premise of `unif` is load-bearing; `unif_at`'s read-set hypotheses
cannot be dropped. -/
theorem extra_row_leaks (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
    (w : Fin q → F) (ρ : Chals F p q sh) (s : Fin sh.levels.length)
    (i i' : Fin (sh.levels.get s).t) (hii : M02.qOf ρ s i ≠ M02.qOf ρ s i') :
    ∃ ev : SimCoins F (ell p q) sh → Bool,
      prob (fun c : Coins F p q sh =>
          ev (M02.canon ρ (M02.obsOf (P00.prover (constCode F) cs) x w c ρ))) = 1 ∧
        prob (fun y : SimCoins F (ell p q) sh => ev (M02.canon ρ y)) ≠ 1 := by
  classical
  have hm : 0 < (sh.levels.get s).m := by unfold LevelShape.m; exact Nat.two_pow_pos _
  let col0 : Fin (sh.levels.get s).m := ⟨0, hm⟩
  refine ⟨fun y => decide (y.2.2.1 s i col0 = y.2.2.1 s i' col0), ?_, ?_⟩
  · rw [I00.prob_eq_one_iff]
    intro c
    simp only [M02.obsOf, M02.canon_coreOf, decide_eq_true_eq]
    exact const_rows_eq cs x w ρ s i i' col0 c
  · intro h
    rw [I00.prob_eq_one_iff] at h
    have hfo : M02.firstOcc (M02.qv ρ s) i' ≠ M02.firstOcc (M02.qv ρ s) i := by
      intro he
      apply hii
      rw [← qOf_firstOcc ρ s i, ← qOf_firstOcc ρ s i', he]
    let R : (s' : Fin sh.levels.length) → Fin (sh.levels.get s').t → Fin (sh.levels.get s').m → F :=
      Function.update 0 s (fun a _ => if a = M02.firstOcc (M02.qv ρ s) i then 1 else 0)
    have hy := h (0, 0, R, 0, 0, 0, 0)
    simp only [M02.canon, decide_eq_true_eq, R, Function.update_self, hfo, ↓reduceIte] at hy
    exact one_ne_zero hy

theorem asTerminal_cast {K : RoundKind} {cl t : ℕ} {n : ℕ+} {t2 : ℕ} {n2 : ℕ+}
    (hK : K = .terminal cl t n t2 n2) (z : QueryTuple t n × QueryTuple t2 n2) :
    ChalView.asTerminal (F := F) K (cast (congrArg (fun k : RoundKind => k.Chal F) hK.symm) z) =
      some ⟨t, n, t2, n2, z⟩ := by
  subst hK; rfl

/-- every query tuple of the LAST level is the `Q_{S−1}` of some challenge sequence (the terminal
challenge ranges over all of `QueryTuple t n × QueryTuple t2 n2`) -/
theorem exists_chal_last (s : Fin sh.levels.length) (hs : s.val + 1 = sh.levels.length)
    (Q0 : QueryTuple (sh.levels.get s).t (sh.levels.get s).n) :
    ∃ ρ : Chals F p q sh, M02.qOf ρ s = Q0 := by
  classical
  have hk0 := roundsOf_pos p q sh
  have hj : (roundsOf p q sh - 1) + 1 = termIdx (ell p q) sh := by
    rw [M02.termIdx_eq_rounds]; omega
  have hK : roundKind (ell p q) sh ((roundsOf p q sh - 1) + 1) =
      .terminal (sh.NS + sh.K2) (sh.levels.get s).t (sh.levels.get s).n sh.aux.t2 sh.aux.n2 := by
    rw [hj, I02.roundKind_term, M02.last_get sh s hs]
  let S0 : QueryTuple sh.aux.t2 sh.aux.n2 := fun _ => ⟨0, sh.aux.n2.pos⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Chals F p q sh, ρ ⟨roundsOf p q sh - 1, by omega⟩ =
      cast (congrArg (fun k : RoundKind => k.Chal F) hK.symm) (Q0, S0) :=
    ⟨Function.update (fun _ => Classical.arbitrary _) ⟨roundsOf p q sh - 1, by omega⟩
      (cast (congrArg (fun k : RoundKind => k.Chal F) hK.symm) (Q0, S0)),
      Function.update_self _ _ _⟩
  refine ⟨ρ, ?_⟩
  have h := ((M02.qSpec_holds (F := F) p q sh) ρ s ⟨roundsOf p q sh - 1, by omega⟩).2 hs hj
  rw [hρ, asTerminal_cast hK (Q0, S0)] at h
  simp only [Option.some.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq] at h
  exact h.1.symm

/-- **The budget premise cannot be dropped from `unif`**: at every shape whose pad budgets are
`≤ 1` and whose last level reads `t ≥ 2` slots of a code of length `n ≥ 2` (so `t > κ`, `Adm`
fails), the constant code satisfies `PADHyps`, yet the budget-free conclusion of `unif` is FALSE
for the honest prover, over every finite field. -/
theorem unif_needs_budget (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (hκ : ∀ l ∈ sh.levels, l.κ ≤ 1) (hκ2 : sh.aux.κ2 ≤ 1) (s : Fin sh.levels.length)
    (hs : s.val + 1 = sh.levels.length) (ht : 2 ≤ (sh.levels.get s).t)
    (hn : 2 ≤ ((sh.levels.get s).n : ℕ)) :
    PADHyps (constCode F) sh ∧
      ¬ ∀ (x : Fin p → F) (w : Fin q → F) (ρ : Chals F p q sh)
          (ev : SimCoins F (ell p q) sh → Bool),
        prob (fun c : Coins F p q sh =>
            ev (M02.canon ρ (M02.obsOf (P00.prover (constCode F) cs) x w c ρ))) =
          prob (fun y : SimCoins F (ell p q) sh => ev (M02.canon ρ y)) := by
  refine ⟨constCode_padHyps hκ hκ2, fun hall => ?_⟩
  let Q0 : QueryTuple (sh.levels.get s).t (sh.levels.get s).n := fun u =>
    if u.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  obtain ⟨ρ, hρ⟩ := exists_chal_last (F := F) (p := p) (q := q) s hs Q0
  have hii : M02.qOf ρ s ⟨0, by omega⟩ ≠ M02.qOf ρ s ⟨1, by omega⟩ := by
    rw [hρ]
    simp [Q0]
  obtain ⟨ev, h1, h2⟩ := extra_row_leaks cs 0 0 ρ s _ _ hii
  have h := hall 0 0 ρ ev
  rw [h1] at h
  exact h2 h.symm

end Control

end Zook.Char2.Capstone.M05
