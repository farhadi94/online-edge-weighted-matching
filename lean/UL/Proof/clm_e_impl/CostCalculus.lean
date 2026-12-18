import UL.Def.def_cost_model
set_option autoImplicit false

/-! Cost calculus: worst-case cost bounds with postconditions for the cost language, and their
consequence for the expected total cost of an online program. -/

namespace UL.Proof_clm_e_impl

open UL.CostModel
open scoped ENNReal

/-- Every possible outcome costs at most `K` and satisfies `Q`. -/
def Bnd {α : Type} (p : CostDist α) (K : ℕ) (Q : α → Prop) : Prop :=
  ∀ x ∈ p.support, x.2 ≤ K ∧ Q x.1

lemma Bnd.mono {α : Type} {p : CostDist α} {K K' : ℕ} {Q Q' : α → Prop} (h : Bnd p K Q)
    (hK : K ≤ K') (hQ : ∀ a, Q a → Q' a) : Bnd p K' Q' :=
  fun x hx => ⟨(h x hx).1.trans hK, hQ _ (h x hx).2⟩

lemma Bnd.ret {α : Type} {a : α} {c K : ℕ} {Q : α → Prop} (hc : c ≤ K) (hQ : Q a) :
    Bnd (CostDist.ret a c) K Q := by
  intro x hx
  simp only [CostDist.ret, PMF.support_pure, Set.mem_singleton_iff] at hx
  subst hx; exact ⟨hc, hQ⟩

lemma Bnd.bind {α β : Type} {p : CostDist α} {f : α → CostDist β} {K L : ℕ}
    {Q : α → Prop} {R : β → Prop} (hp : Bnd p K Q) (hf : ∀ a, Q a → Bnd (f a) L R) :
    Bnd (CostDist.bind p f) (K + L) R := by
  intro x hx
  simp only [CostDist.bind, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  have h1 := hp y hy
  have h2 := hf y.1 h1.2 z hz
  exact ⟨Nat.add_le_add h1.1 h2.1, h2.2⟩

lemma Bnd.charge {α β : Type} {p : CostDist α} {c K : ℕ} {g : α → β} {Q : β → Prop}
    (hp : Bnd p K fun a => Q (g a)) : Bnd (CostDist.charge c p g) (c + K) Q := by
  intro x hx
  simp only [CostDist.charge, PMF.mem_support_map_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨Nat.add_le_add_left (hp y hy).1 c, (hp y hy).2⟩

lemma Bnd.of_computes {a b : Ty} {p : Prog a b} {f : a.denote → b.denote} {T : ℕ → ℕ}
    (h : p.Computes f T) (x : a.denote) :
    Bnd (p.run x) (T (a.size x)) fun y => y = f x ∧ b.size y ≤ T (a.size x) := by
  obtain ⟨c, hrun, hc, hs⟩ := h x
  rw [hrun]
  exact Bnd.ret (a := f x) hc ⟨rfl, hs⟩

/-- A loop whose body preserves an indexed invariant at cost at most `K` per round. -/
lemma Bnd.iter {s : Type} {g : s → CostDist s} {K : ℕ} (Inv : ℕ → s → Prop) :
    ∀ (k i : ℕ) (st : s), Inv i st →
      (∀ j, i ≤ j → j < i + k → ∀ st, Inv j st → Bnd (g st) K (Inv (j + 1))) →
      Bnd (runIter g st k) (k * (K + 1) + 1) (Inv (i + k))
  | 0, i, st, h, _ => Bnd.ret (by simp) h
  | k + 1, i, st, h, hg => by
      have h1 := hg i le_rfl (by omega) st h
      have h2 := Bnd.bind (f := fun st' => CostDist.charge 1 (runIter g st' k) id) h1
        fun st' hst' => Bnd.charge (c := 1) (g := id) (Q := Inv (i + 1 + k))
          (Bnd.iter Inv k (i + 1) st' hst' fun j hj hj' => hg j (by omega) (by omega))
      refine Bnd.mono h2 (by ring_nf; omega) fun a ha => ?_
      rwa [show i + (k + 1) = i + 1 + k by omega]

/-- A fold whose step preserves an invariant indexed by the remaining list. -/
lemma Bnd.foldl {s e : Type} {g : s × e → CostDist s} {K : ℕ} (Inv : List e → s → Prop)
    (hg : ∀ x xs st, Inv (x :: xs) st → Bnd (g (st, x)) K (Inv xs)) :
    ∀ (xs : List e) (st : s), Inv xs st →
      Bnd (runFoldl g st xs) (xs.length * (K + 1) + 1) (Inv [])
  | [], st, h => Bnd.ret (by simp) h
  | x :: xs, st, h => by
      have h2 := Bnd.bind (f := fun st' => CostDist.charge 1 (runFoldl g st' xs) id)
        (hg x xs st h) fun st' hst' =>
          Bnd.charge (c := 1) (g := id) (Q := Inv []) (Bnd.foldl Inv hg xs st' hst')
      refine Bnd.mono h2 ?_ fun a ha => ha
      simp only [List.length_cons]; ring_nf; omega

/-- A worst-case bound is a bound on the expected cost. -/
lemma Bnd.expCost_le {α : Type} {p : CostDist α} {K : ℕ} {Q : α → Prop} (h : Bnd p K Q) :
    p.expCost ≤ (K : ℝ≥0∞) := by
  unfold CostDist.expCost
  calc ∑' x : α × ℕ, p x * (x.2 : ℝ≥0∞) ≤ ∑' x : α × ℕ, p x * (K : ℝ≥0∞) := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hx : p x = 0
        · simp [hx]
        · exact mul_le_mul_right (by exact_mod_cast (h x ((PMF.mem_support_iff _ _).2 hx)).1) _
    _ = (K : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Expected total cost of an online program from a memory invariant (indexed by the arrivals
still to come) and a uniform bound on the cost of one step along the input. -/
theorem expectedCost_le (P : OnlineProg) (n : ℕ) (input : List (RatArrival n)) (K₀ K : ℕ)
    (Inv : List (RatArrival n) → P.Mem.denote → Prop)
    (hinit : Bnd (P.init.run n) K₀ (Inv input))
    (hstep : ∀ a rest mem, Inv (a :: rest) mem →
      Bnd (P.step.run (mem, a.weights)) K fun out => Inv rest out.2) :
    P.expectedCost n input ≤ ((K₀ + (input.length * (K + 1) + 1) : ℕ) : ℝ≥0∞) := by
  unfold OnlineProg.expectedCost OnlineProg.runInput
  refine Bnd.expCost_le (Q := fun _ => True) (Bnd.bind hinit fun mem0 h0 => ?_)
  have h := Bnd.foldl
    (g := fun x : (P.Mem.denote × List (Option (Fin n))) × RatArrival n =>
      CostDist.bind (P.step.run (x.1.1, x.2.weights)) fun out =>
        CostDist.ret (out.2, x.1.2 ++ [decodeDecision n out.1]) 0)
    (K := K) (fun l st => Inv l st.1)
    (fun a rest st hst => by
      have := Bnd.bind (f := fun out =>
          CostDist.ret (out.2, st.2 ++ [decodeDecision n out.1]) 0) (L := 0)
        (R := fun st' : P.Mem.denote × List (Option (Fin n)) => Inv rest st'.1)
        (hstep a rest st.1 hst) fun out hout => Bnd.ret le_rfl hout
      simpa using this)
    input (mem0, []) h0
  have h2 := Bnd.charge (c := 0) (g := Prod.snd) (Q := fun _ => True)
    (Bnd.mono h le_rfl fun _ _ => trivial)
  simpa using h2

end UL.Proof_clm_e_impl
