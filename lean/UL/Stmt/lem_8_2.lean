import Mathlib
import UL.Def.def_prices_allowances
set_option autoImplicit false

namespace UL

/-- Lemma 8.2 (paper p.27). Exactly the paper's statement, as a Prop. -/
def S_lem_8_2 : Prop :=
  ∀ (T : CostTable) (hT : T.Valid)
    (t : ℝ) (ht_pos : 0 < t) (ht_le : t ≤ sec7M)
    (η : ℝ) (hη : ValidSmoothingParam t η)
    {K : Type*} (s : Finset K) (hs_card : s.card ≤ 3)
    (r : K → List ℝ) (rStar : List ℝ)
    (lam p f : K → ℝ)
    (hr_nonneg : ∀ k ∈ s, ∀ w ∈ r k, 0 ≤ w)
    (hr_sum : ∀ k ∈ s, (r k).sum = 1 - t)
    (hlam_nonneg : ∀ k ∈ s, 0 ≤ lam k)
    (hlam_sum : ∑ k ∈ s, lam k = 1)
    (hrStar : ∀ l : ℕ, ∑ k ∈ s, lam k * (r k).getD l 0 = rStar.getD l 0)
    (hp : ∀ k ∈ s, ValidAuxPrice t (p k))
    (hf : ∀ k ∈ s, ValidAuxAllowance (f k))
    (htest : ∀ k ∈ s, AuxListTestPassesWithEta T η t (p k) (f k) (r k))
    (hfee : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → FeeIneq t (r i) (r k) (p i) (p k) (f i) (f k)),
    ∃ pStar : ℝ,
      avgPrice s lam p ≤ pStar ∧
      ValidAuxPrice t pStar ∧
      ∀ m : ℕ, rStar.length ≤ m → (∀ k ∈ s, (r k).length ≤ m) →
        let d := rivalProfile t rStar m
        meshTestPasses T (none : Option (Fin m)) d
          (fun π => smoothedControl t (alg1PredMass d π none) η)
          pStar (1 - pStar) 1

end UL
