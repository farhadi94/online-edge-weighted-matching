import Mathlib
import UL.Def.def_c_int_widths
import UL.Def.def_4_1
set_option autoImplicit false

namespace UL

namespace ClmCGridCompression

/-- Common divisor `d = gcd(u₀, u₁, (u₀ - u₁) / (T₁ - T₀))` of Appendix C (p. 40). -/
def commonDivisor (T₀ T₁ u₀ u₁ : ℕ) : ℕ :=
  Int.gcd (u₀ : ℤ) (Int.gcd (u₁ : ℤ) (((u₀ : ℤ) - (u₁ : ℤ)) / ((T₁ : ℤ) - (T₀ : ℤ))))

/-- Segment interpolation coordinate `λ = (t - t₀) / (t₁ - t₀)` for `t₀ = T₀ / E`, `t₁ = T₁ / E`. -/
noncomputable def segLambda (T₀ T₁ : ℕ) (t : ℝ) : ℝ :=
  (t - (T₀ : ℝ) / (encE : ℝ)) / ((T₁ : ℝ) / (encE : ℝ) - (T₀ : ℝ) / (encE : ℝ))

/-- Endpoint predecessor mass in integer units of `1 / (E * K)` for grid index `g`, keeping
the first rival's contribution unchanged (`wFirst` if `firstPred`, `0` otherwise). -/
def endpointIntPos (wFirst u d : ℕ) (firstPred : Bool) (g : ℕ) : ℕ :=
  (if firstPred then wFirst else 0) + (u / d) * g

/-- Real predecessor mass along the segment `[T₀ / E, T₁ / E]` at `t` for grid index `g`. -/
noncomputable def pathMass (K T₀ T₁ wFirst₀ wFirst₁ u₀ u₁ d : ℕ)
    (firstPred : Bool) (g : ℕ) (t : ℝ) : ℝ :=
  let lam := segLambda T₀ T₁ t
  let x₀ : ℝ := (endpointIntPos wFirst₀ u₀ d firstPred g : ℝ)
  let x₁ : ℝ := (endpointIntPos wFirst₁ u₁ d firstPred g : ℝ)
  ((1 - lam) * x₀ + lam * x₁) / ((encE * K : ℕ) : ℝ)

/-- The score term `Y_{ijr}(v)` of eq. (30) (with tilted old rival eq. (29) and marked
posterior eq. (6)) as a function of selection probability `t` and predecessor mass `x`,
at fixed smoothing parameter `η`, tilting coefficient `c`, future weight `sᵣ`,
old cost rows `(F₀, F₁)`, new cost row `G`, new rival bit `bit`, and mesh point `v`. -/
noncomputable def termY (η c sᵣ : ℝ) (F₀ F₁ G : ℝ → ℝ) (bit : Bool) (v t x : ℝ) : ℝ :=
  let z := smoothedControlBreakpoint t x η v
  let ib : ℝ := if bit then 1 else 0
  let oldF := (if bit then F₁ v else F₀ v) + c * t * (x - (1 - t) * ib) * (F₁ v - F₀ v)
  let postG :=
    (if x = 0 then 0 else x * G (1 - ((x + t) * (1 - v) - z) / x)) +
    (if x = 1 then 0 else (1 - x) * G (1 - (1 - x - t) * (1 - v) / (1 - x)))
  z + oldF - sᵣ * postG

end ClmCGridCompression

/-- Claim C.5 (paper p.40). Exactly the paper's statement, as a Prop. -/
def S_clm_c_grid_compression : Prop :=
  ∀ (K T₀ T₁ : ℕ) (hK : 0 < K) (hT₀₁ : T₀ < T₁) (hT₁ : T₁ ≤ encE)
    (wFirst₀ wFirst₁ u₀ u₁ : ℕ)
    (htot₀ : wFirst₀ + u₀ = K * (encE - T₀))
    (htot₁ : wFirst₁ + u₁ = K * (encE - T₁))
    (hdvd : ((T₁ : ℤ) - (T₀ : ℤ)) ∣ ((u₀ : ℤ) - (u₁ : ℤ)))
    (hd : 0 < ClmCGridCompression.commonDivisor T₀ T₁ u₀ u₁)
    (firstPred : Bool)
    (s s₀ s₁ : ℕ)
    (hs : s ≤ ClmCGridCompression.commonDivisor T₀ T₁ u₀ u₁)
    (hs₀ : s₀ ≤ s) (hs₁ : s ≤ s₁)
    (hs₁_le : s₁ ≤ ClmCGridCompression.commonDivisor T₀ T₁ u₀ u₁)
    (hs₀₁ : s₀ < s₁)
    (η c : ℝ) (hη₀ : 0 ≤ η)
    (hη_adm : 0 < η → η * ((T₁ : ℝ) / (encE : ℝ)) ≤ 1 - (T₁ : ℝ) / (encE : ℝ))
    (hc₀ : 0 ≤ c) (hc₄ : c ≤ 4)
    (sᵣ : Fin 2 → ℝ) (hsᵣ : ∀ r : Fin 2, 0 ≤ sᵣ r ∧ sᵣ r ≤ 1)
    (F G : Fin 2 → Fin 4 → Bool → ℝ → ℝ)
    (hF : ∀ j : Fin 2, ∀ τ' : Fin 4, ∀ e : Bool, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ F j τ' e u ∧ F j τ' e u ≤ 1)
    (hG_conv : ∀ j : Fin 2, ∀ τ' : Fin 4, ∀ e : Bool,
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (G j τ' e))
    (hG_slope : ∀ j : Fin 2, ∀ τ' : Fin 4, ∀ e : Bool, ∀ z₁ z₂ : ℝ,
      0 ≤ z₁ → z₁ ≤ z₂ → z₂ ≤ 1 →
      0 ≤ G j τ' e z₂ - G j τ' e z₁ ∧ G j τ' e z₂ - G j τ' e z₁ ≤ z₂ - z₁)
    (hG_range : ∀ j : Fin 2, ∀ τ' : Fin 4, ∀ e : Bool, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ G j τ' e u ∧ G j τ' e u ≤ 1)
    (τ : Fin 4) (bit : Bool) (m : ℕ) (hm : m ≤ meshN),
    let d : ℕ := ClmCGridCompression.commonDivisor T₀ T₁ u₀ u₁
    let S : ℕ := encE * K
    let t₀ : ℝ := (T₀ : ℝ) / (encE : ℝ)
    let t₁ : ℝ := (T₁ : ℝ) / (encE : ℝ)
    let α₀ : ℝ := ((s₁ : ℝ) - (s : ℝ)) / ((s₁ : ℝ) - (s₀ : ℝ))
    let α₁ : ℝ := ((s : ℝ) - (s₀ : ℝ)) / ((s₁ : ℝ) - (s₀ : ℝ))
    let xPath : ℕ → ℝ → ℝ :=
      ClmCGridCompression.pathMass K T₀ T₁ wFirst₀ wFirst₁ u₀ u₁ d firstPred
    let xEnd₀ : ℕ → ℕ := ClmCGridCompression.endpointIntPos wFirst₀ u₀ d firstPred
    let xEnd₁ : ℕ → ℕ := ClmCGridCompression.endpointIntPos wFirst₁ u₁ d firstPred
    let tEnd : Fin 2 → ℝ := fun i => if i = 0 then t₀ else t₁
    let termY_ijr : Fin 2 → Fin 2 → Fin 2 → ℝ → ℝ := fun i j r x =>
      ClmCGridCompression.termY η c (sᵣ r) (F j τ false) (F j τ true) (G j τ bit)
        bit (meshPoint m) (tEnd i) x
    let termY_at : Fin 2 → Fin 2 → ℝ → ℝ → ℝ := fun j r t x =>
      ClmCGridCompression.termY η c (sᵣ r) (F j τ false) (F j τ true) (G j τ bit)
        bit (meshPoint m) t x
    (0 ≤ α₀ ∧ 0 ≤ α₁ ∧ α₀ + α₁ = 1) ∧
    (∀ t ∈ Set.Icc t₀ t₁,
      0 ≤ xPath s₀ t ∧ xPath s₀ t ≤ 1 - t ∧
      0 ≤ xPath s₁ t ∧ xPath s₁ t ≤ 1 - t ∧
      0 ≤ xPath s t ∧ xPath s t ≤ 1 - t ∧
      α₀ * xPath s₀ t + α₁ * xPath s₁ t = xPath s t) ∧
    (((T₁ : ℤ) - (T₀ : ℤ)) ∣ ((xEnd₁ s₀ : ℤ) - (xEnd₀ s₀ : ℤ)) ∧
     ((T₁ : ℤ) - (T₀ : ℤ)) ∣ ((xEnd₁ s₁ : ℤ) - (xEnd₀ s₁ : ℤ)) ∧
     ∀ T : ℕ, T₀ ≤ T → T ≤ T₁ →
      (∃ p₀ : ℕ, p₀ ≤ K * (encE - T) ∧ (p₀ : ℝ) / (S : ℝ) = xPath s₀ ((T : ℝ) / (encE : ℝ))) ∧
      (∃ p₁ : ℕ, p₁ ≤ K * (encE - T) ∧ (p₁ : ℝ) / (S : ℝ) = xPath s₁ ((T : ℝ) / (encE : ℝ)))) ∧
    (∀ j r : Fin 2, ∀ t ∈ Set.Icc t₀ t₁, ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 - t)) (termY_at j r t)) ∧
    (∀ i j r : Fin 2,
      α₀ * termY_ijr i j r (xPath s₀ (tEnd i)) + α₁ * termY_ijr i j r (xPath s₁ (tEnd i)) ≤
        termY_ijr i j r (xPath s (tEnd i))) ∧
    (∀ j r : Fin 2, ∀ t ∈ Set.Icc t₀ t₁,
      α₀ * termY_at j r t (xPath s₀ t) + α₁ * termY_at j r t (xPath s₁ t) ≤
        termY_at j r t (xPath s t)) ∧
    (∀ i j r : Fin 2, ∀ w₀' w₁' : ℝ, 0 ≤ w₀' → w₀' ≤ α₀ → 0 ≤ w₁' → w₁' ≤ α₁ →
      w₀' * termY_ijr i j r (xPath s₀ (tEnd i)) + w₁' * termY_ijr i j r (xPath s₁ (tEnd i)) -
        (1 - w₀' - w₁') ≤ termY_ijr i j r (xPath s (tEnd i)))

end UL
