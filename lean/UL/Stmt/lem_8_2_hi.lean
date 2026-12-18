import Mathlib
import UL.Def.def_e_q_game
import UL.Def.def_prices_allowances
set_option autoImplicit false

namespace UL

/-- The marked continuation test with allowance (23) of `AuxListTestPassesWithEta`, at
`γ = appEGamma = 0.60001`. -/
def AuxListTestPassesWithEtaHi (T : CostTable) (η t p f : ℝ) (r : List ℝ) : Prop :=
  ∀ m : ℕ, r.length ≤ m →
    let d := rivalProfile t r m
    meshTestPassesWithSurplusWithGamma appEGamma T (none : Option (Fin m)) d
      (fun π => smoothedControl t (alg1PredMass d π none) η)
      p (1 - p) 1 (fun X => f * t * (1 - X))

/-- Lemma 8.2 at `γ = appEGamma = 0.60001`: `S_lem_8_2` with every mesh test taken at `appEGamma`
instead of `targetGamma = 0.6`. -/
def S_lem_8_2_hi : Prop :=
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
    (htest : ∀ k ∈ s, AuxListTestPassesWithEtaHi T η t (p k) (f k) (r k))
    (hfee : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → FeeIneq t (r i) (r k) (p i) (p k) (f i) (f k)),
    ∃ pStar : ℝ,
      avgPrice s lam p ≤ pStar ∧
      ValidAuxPrice t pStar ∧
      ∀ m : ℕ, rStar.length ≤ m → (∀ k ∈ s, (r k).length ≤ m) →
        let d := rivalProfile t rStar m
        meshTestPassesWithGamma appEGamma T (none : Option (Fin m)) d
          (fun π => smoothedControl t (alg1PredMass d π none) η)
          pStar (1 - pStar) 1

end UL
