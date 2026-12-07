import ProductLaw2

/-! W56 for `foreach`: rows with independent coin blocks. Coins, answers and simulator draws of the
first `n` rows are nested pairs (`Nest`, matching `loop (n+1) = seq (loop n) (row n)`); per-row laws
compose by induction through `prob_pair_law`. -/
open IOPContract IOPKnowledge

namespace LoopLaw

/-- nested product of the first `n` row types -/
def Nest (T : ℕ → Type) : ℕ → Type
  | 0 => Unit
  | n+1 => Nest T n × T n

instance instNestFintype (T : ℕ → Type) [∀ i, Fintype (T i)] : ∀ n, Fintype (Nest T n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd _ _ (instNestFintype T n) inferInstance

/-- apply a per-row map to every row -/
def nmap {S T : ℕ → Type} (g : ∀ i, S i → T i) : ∀ n, Nest S n → Nest T n
  | 0 => fun _ => ()
  | n+1 => fun c => (nmap g n c.1, g n c.2)

/-- **Per-row laws compose through the loop.** -/
theorem prob_loop_law {C Y A : ℕ → Type} [∀ i, Fintype (C i)] [∀ i, Fintype (Y i)]
    (f : ∀ i, C i → A i) (s : ∀ i, Y i → A i)
    (h : ∀ i (ev : A i → Bool), prob (fun c => ev (f i c)) = prob (fun y => ev (s i y))) :
    ∀ n (ev : Nest A n → Bool),
      prob (fun c : Nest C n => ev (nmap f n c)) = prob (fun y : Nest Y n => ev (nmap s n y))
  | 0, ev => by
      show prob (fun _ : Unit => ev ()) = prob (fun _ : Unit => ev ())
      rfl
  | n+1, ev => ProductLaw2.prob_pair_law (nmap f n) (nmap s n) (f n) (s n)
      (prob_loop_law f s h n) (h n) ev

-- a non-trivial check: one-time pads on `n` independent rows are jointly uniform, for every test
example {F : Type} [Field F] [Fintype F] (w : ℕ → F) (n : ℕ) (ev : Nest (fun _ => F) n → Bool) :
    prob (fun c : Nest (fun _ => F) n => ev (nmap (fun i c => w i + c) n c)) =
      prob (fun y : Nest (fun _ => F) n => ev (nmap (fun _ y => y) n y)) :=
  prob_loop_law (C := fun _ => F) (Y := fun _ => F) (fun i c => w i + c) (fun _ y => y)
    (fun i ev => Conditioning.prob_comp_equiv (Equiv.addLeft (w i)) ev) n ev

end LoopLaw
#print axioms LoopLaw.prob_loop_law
