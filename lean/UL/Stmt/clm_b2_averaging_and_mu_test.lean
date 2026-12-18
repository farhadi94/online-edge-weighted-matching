import Mathlib
import UL.Def.def_4_1
import UL.Def.def_4_1_order
import UL.Def.def_5_2
set_option autoImplicit false

namespace UL

namespace ClmB2AveragingAndMuTest

/-- Left tail hinge `L(z) = (a_hat - z)_+` (Appendix B.2, eq. (35), p.37). -/
noncomputable def tailL (a_hat z : ℝ) : ℝ :=
  max (a_hat - z) 0

/-- Right tail hinge `D(z) = (z - 1 + a_hat)_+` (Appendix B.2, eq. (35), p.37). -/
noncomputable def tailD (a_hat z : ℝ) : ℝ :=
  max (z - 1 + a_hat) 0

/-- Conditional upper bound on `𝔼[L(z) | θ, e]` from (35) (paper p.37). -/
noncomputable def tailBoundL (a_hat μ θ : ℝ) (e : Bool) : ℝ :=
  let r := min a_hat μ
  (a_hat - r) * (1 - θ) ^ 2 + r * (if e then 0 else 1) * (1 - θ)

/-- Conditional upper bound on `𝔼[D(z) | θ, e]` from (35) (paper p.37). -/
noncomputable def tailBoundD (a_hat μ θ : ℝ) (e : Bool) : ℝ :=
  let r := min a_hat μ
  (a_hat - r) * θ ^ 2 + r * (if e then 1 else 0) * θ

/-- Lower convex hull on `[0, 1]` of finite grid values `{(z k, Y k) | k : Fin (m + 1)}`. -/
noncomputable def lowerHullOnGrid {m : ℕ} (z Y : Fin (m + 1) → ℝ) (x : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ g : ℝ → ℝ,
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g ∧
    (∀ k : Fin (m + 1), g (z k) ≤ Y k) ∧
    g x = y }

/-- An affine map `L : ℝ →ᵃ[ℝ] ℝ` is a supporting line of `h` on `[0, 1]` if `L ≤ h` on `[0, 1]`
and `L x₀ = h x₀` at some `x₀ ∈ [0, 1]`. -/
def IsSupportingLineOnUnit (h : ℝ → ℝ) (L : ℝ →ᵃ[ℝ] ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1, L x ≤ h x) ∧
    (∃ x₀ ∈ Set.Icc (0 : ℝ) 1, L x₀ = h x₀)

/-- Exact key-class and rival-bit polynomial integral
`∫_{a_c}^{b_c} θ^{k + e} (1 - θ)^{1 - e} dθ` over key class interval `c` (Section 4.1). -/
noncomputable def classBitIntegral (k : ℕ) (c : Fin 4) (e : Bool) : ℝ :=
  let a : ℝ := keyCutPoint c.castSucc
  let b : ℝ := keyCutPoint c.succ
  ∫ θ in a..b, θ ^ (k + if e then 1 else 0) * (1 - θ) ^ (if e then 0 else 1)

/-- Joint probability `w_{c, e} = ℙ(τ = c, e)` of key class `c` and rival bit `e`. -/
noncomputable def classBitProb (c : Fin 4) (e : Bool) : ℝ :=
  classBitIntegral 0 c e

/-- Conditional first moment `𝔼[θ | τ = c, e]`. -/
noncomputable def condThetaMean (c : Fin 4) (e : Bool) : ℝ :=
  classBitIntegral 1 c e / classBitProb c e

/-- Conditional second moment `𝔼[θ^2 | τ = c, e]`. -/
noncomputable def condThetaSqMean (c : Fin 4) (e : Bool) : ℝ :=
  classBitIntegral 2 c e / classBitProb c e

/-- Right-hand side of (35) for `L(z)` averaged conditionally within `(c, e)`. -/
noncomputable def avgTailBoundL (a_hat μ : ℝ) (c : Fin 4) (e : Bool) : ℝ :=
  let r := min a_hat μ
  (a_hat - r) * (1 - 2 * condThetaMean c e + condThetaSqMean c e) +
    r * (if e then 0 else 1) * (1 - condThetaMean c e)

/-- Right-hand side of (35) for `D(z)` averaged conditionally within `(c, e)`. -/
noncomputable def avgTailBoundD (a_hat μ : ℝ) (c : Fin 4) (e : Bool) : ℝ :=
  let r := min a_hat μ
  (a_hat - r) * condThetaSqMean c e +
    r * (if e then 1 else 0) * condThetaMean c e

/-- Weighted class-and-bit objective as a function of `μ` (Claim B.2.4, p. 38):
`∑_{c, e} w_{c, e} (h_{c, e}((1 - μ) 𝔼[θ | c, e] + μ e) - α_{c, e} 𝔼[U_L | c, e] - β_{c, e} 𝔼[U_D | c, e])`. -/
noncomputable def muObjective (h : Fin 4 → Bool → ℝ → ℝ) (α β : Fin 4 → Bool → ℝ)
    (a_hat μ : ℝ) : ℝ :=
  ∑ c : Fin 4,
    (classBitProb c false *
      (h c false ((1 - μ) * condThetaMean c false) -
        α c false * avgTailBoundL a_hat μ c false -
        β c false * avgTailBoundD a_hat μ c false) +
     classBitProb c true *
      (h c true ((1 - μ) * condThetaMean c true + μ) -
        α c true * avgTailBoundL a_hat μ c true -
        β c true * avgTailBoundD a_hat μ c true))

/-- Continuous piecewise linearity on an interval `[A, B]`. -/
def IsPiecewiseLinearOn (A B : ℝ) (G : ℝ → ℝ) : Prop :=
  ContinuousOn G (Set.Icc A B) ∧
    ∃ (n : ℕ) (pts : Fin (n + 1) → ℝ),
      Monotone pts ∧ pts 0 = A ∧ pts ⟨n, Nat.lt_succ_self n⟩ = B ∧
      ∀ j : Fin n, ∃ a b : ℝ, ∀ μ ∈ Set.Icc (pts j.castSucc) (pts j.succ), G μ = a * μ + b

end ClmB2AveragingAndMuTest

/-- Claim B.2.4 (paper p.38). Exactly the paper's statement, as a Prop. -/
def S_clm_b2_averaging_and_mu_test : Prop :=
  ∀ (M t₁ a_hat : ℝ)
    (hM0 : 0 ≤ M) (hM1 : M < 1)
    (ht1_0 : 0 ≤ t₁) (ht1_M : t₁ ≤ M)
    (ha0 : 0 ≤ a_hat)
    (ha_pos : 0 < a_hat → a_hat ≤ 1 - M / (1 - t₁) ∧ a_hat ≤ 1 / 2),
    -- (1) Exposure-knot interpolation, supporting lines in `v`, outward mean bounds,
    -- and quadratic Bernstein lower bound
    (∀ (T : CostTable) (j : Fin 11) (q₀ q₁ l₀ l₁ u₀ u₁ : ℝ),
      exposureKnot j.castSucc ≤ q₀ → q₀ ≤ q₁ → q₁ ≤ exposureKnot j.succ →
      l₀ ≤ 1 - Real.exp (-q₀) → l₁ ≤ 1 - Real.exp (-q₁) →
      min 1 q₀ ≤ u₀ → min 1 q₁ ≤ u₁ →
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        let q : ℝ := (1 - ξ) * q₀ + ξ * q₁
        let s : ℝ → ℝ := fun r => (10 : ℝ)⁻¹ ^ 4 * min r (18 / 100)
        (∀ (τ : Fin 4) (e : Fin 2) (v : ℝ),
          T.eval τ e q v = (1 - ξ) * T.eval τ e q₀ v + ξ * T.eval τ e q₁ v) ∧
        T.evalBaseline q = (1 - ξ) * T.evalBaseline q₀ + ξ * T.evalBaseline q₁ ∧
        s q = (1 - ξ) * s q₀ + ξ * s q₁ ∧
        s q = (1 - ξ) ^ 2 * s q₀ + ξ * (1 - ξ) * (s q₀ + s q₁) + ξ ^ 2 * s q₁ ∧
        (1 - ξ) * l₀ + ξ * l₁ ≤ 1 - Real.exp (-q) ∧
        min 1 q ≤ (1 - ξ) * u₀ + ξ * u₁) ∧
      (∀ (Y₀ Y₁ : Fin (meshN + 1) → ℝ),
        let meshGrid : Fin (meshN + 1) → ℝ := fun k => meshPoint k.val
        let hull₀ : ℝ → ℝ := ClmB2AveragingAndMuTest.lowerHullOnGrid meshGrid Y₀
        let hull₁ : ℝ → ℝ := ClmB2AveragingAndMuTest.lowerHullOnGrid meshGrid Y₁
        (∀ v₀ ∈ Set.Icc (0 : ℝ) 1,
          (∃ L₀ : ℝ →ᵃ[ℝ] ℝ,
            ClmB2AveragingAndMuTest.IsSupportingLineOnUnit hull₀ L₀ ∧ L₀ v₀ = hull₀ v₀) ∧
          (∃ L₁ : ℝ →ᵃ[ℝ] ℝ,
            ClmB2AveragingAndMuTest.IsSupportingLineOnUnit hull₁ L₁ ∧ L₁ v₀ = hull₁ v₀)) ∧
        (∀ (L₀ L₁ : ℝ →ᵃ[ℝ] ℝ),
          ClmB2AveragingAndMuTest.IsSupportingLineOnUnit hull₀ L₀ →
          ClmB2AveragingAndMuTest.IsSupportingLineOnUnit hull₁ L₁ →
          let p₀₀ : ℝ := if 0 ≤ L₀ 1 - L₀ 0 then l₀ else u₀
          let p₀₁ : ℝ := if 0 ≤ L₀ 1 - L₀ 0 then l₁ else u₁
          let p₁₀ : ℝ := if 0 ≤ L₁ 1 - L₁ 0 then l₀ else u₀
          let p₁₁ : ℝ := if 0 ≤ L₁ 1 - L₁ 0 then l₁ else u₁
          let C₀ : ℝ := L₀ p₀₀
          let C₁ : ℝ := L₀ p₀₁ + L₁ p₁₀
          let C₂ : ℝ := L₁ p₁₁
          ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
            let q : ℝ := (1 - ξ) * q₀ + ξ * q₁
            (∀ m : ℝ, 1 - Real.exp (-q) ≤ m → m ≤ min 1 q →
              (1 - ξ) ^ 2 * C₀ + ξ * (1 - ξ) * C₁ + ξ ^ 2 * C₂ ≤
                (1 - ξ) * L₀ m + ξ * L₁ m) ∧
            (∀ (f₀ f₁ : ℝ → ℝ),
              ContinuousOn f₀ (Set.Icc (0 : ℝ) 1) →
              ContinuousOn f₁ (Set.Icc (0 : ℝ) 1) →
              (∀ k : Fin (meshN + 1), Y₀ k ≤ f₀ (meshPoint k.val)) →
              (∀ k : Fin (meshN + 1), Y₁ k ≤ f₁ (meshPoint k.val)) →
              (∀ k : Fin meshN,
                ConcaveOn ℝ (Set.Icc (meshPoint k.val) (meshPoint (k.val + 1))) f₀) →
              (∀ k : Fin meshN,
                ConcaveOn ℝ (Set.Icc (meshPoint k.val) (meshPoint (k.val + 1))) f₁) →
              ∀ (P_v : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P_v],
                (∀ᵐ v ∂P_v, v ∈ Set.Icc (0 : ℝ) 1) →
                1 - Real.exp (-q) ≤ (∫ v, v ∂P_v) →
                (∫ v, v ∂P_v) ≤ min 1 q →
                (1 - ξ) ^ 2 * C₀ + ξ * (1 - ξ) * C₁ + ξ ^ 2 * C₂ ≤
                  ∫ v, ((1 - ξ) * f₀ v + ξ * f₁ v) ∂P_v)))) ∧
    -- (2) Exact polynomial integrals, lower hull in `z` with tails as minorant between positions,
    -- and conditional Jensen at `(1 - μ) 𝔼[θ | τ, e] + μ e`
    ((∀ (c : Fin 4) (e : Bool),
        0 < ClmB2AveragingAndMuTest.classBitProb c e ∧
        (∀ k : ℕ, ClmB2AveragingAndMuTest.classBitIntegral k c true =
          ((keyCutPoint c.succ) ^ (k + 2) - (keyCutPoint c.castSucc) ^ (k + 2)) /
            ((k : ℝ) + 2)) ∧
        (∀ k : ℕ, ClmB2AveragingAndMuTest.classBitIntegral k c false =
          ((keyCutPoint c.succ) ^ (k + 1) - (keyCutPoint c.castSucc) ^ (k + 1)) /
            ((k : ℝ) + 1) -
          ((keyCutPoint c.succ) ^ (k + 2) - (keyCutPoint c.castSucc) ^ (k + 2)) /
            ((k : ℝ) + 2))) ∧
     (∑ c : Fin 4,
        (ClmB2AveragingAndMuTest.classBitProb c false +
         ClmB2AveragingAndMuTest.classBitProb c true) = 1) ∧
     (∀ (mPos : ℕ), 0 < mPos →
       ∀ (z Y_coeff : Fin (mPos + 1) → ℝ) (α β : ℝ),
         StrictMono z → z 0 = 0 → z ⟨mPos, Nat.lt_succ_self mPos⟩ = 1 →
         0 ≤ α → 0 ≤ β →
         let Y_tail : Fin (mPos + 1) → ℝ := fun r =>
           Y_coeff r + α * ClmB2AveragingAndMuTest.tailL a_hat (z r) +
             β * ClmB2AveragingAndMuTest.tailD a_hat (z r)
         let h : ℝ → ℝ := ClmB2AveragingAndMuTest.lowerHullOnGrid z Y_tail
         ConvexOn ℝ (Set.Icc (0 : ℝ) 1) h ∧
         ContinuousOn h (Set.Icc (0 : ℝ) 1) ∧
         (∀ r : Fin (mPos + 1), h (z r) ≤ Y_tail r) ∧
         (∀ u₀ ∈ Set.Icc (0 : ℝ) 1, ∃ ℓ : ℝ →ᵃ[ℝ] ℝ,
           ClmB2AveragingAndMuTest.IsSupportingLineOnUnit h ℓ ∧ ℓ u₀ = h u₀) ∧
         (∀ f : ℝ → ℝ,
           (∀ r : Fin (mPos + 1), Y_tail r ≤ f (z r)) →
           (∀ r : Fin mPos, ConcaveOn ℝ (Set.Icc (z r.castSucc) (z r.succ)) f) →
           ∀ u ∈ Set.Icc (0 : ℝ) 1, h u ≤ f u)) ∧
     (∀ (t : ℝ), 0 ≤ t → t ≤ t₁ →
       ∀ (m : ℕ) (d : Fin m → ℝ),
         (∀ j : Fin m, 0 ≤ d j) →
         (∀ j : Fin m, d j ≤ M) →
         (∑ j : Fin m, d j = 1 - t) →
         ∀ (B : Option (Fin m)),
           let W : ℝ := 1 - t
           let d_B : ℝ := match B with | some j => d j | none => 0
           let μ : ℝ := d_B / W
           let P_base : MeasureTheory.Measure (ℝ × (Option (Fin m) → ℝ)) :=
             (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).prod
               (MeasureTheory.Measure.pi (fun _ : Option (Fin m) =>
                 MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
           let x : (ℝ × (Option (Fin m) → ℝ)) → ℝ := fun ω =>
             ∑ j : Fin m, if ω.2 (some j) < ω.1 then d j else 0
           let z_rv : (ℝ × (Option (Fin m) → ℝ)) → ℝ := fun ω => x ω / W
           let τ_rv : (ℝ × (Option (Fin m) → ℝ)) → Fin 4 := fun ω => keyClassOfKey ω.1
           let bit_rv : (ℝ × (Option (Fin m) → ℝ)) → Bool := fun ω =>
             match B with
             | some j => decide (ω.2 (some j) < ω.1)
             | none => decide (ω.2 none < ω.1)
           μ ∈ Set.Icc (0 : ℝ) (min 1 (M / (1 - t₁))) ∧
           (∀ (c : Fin 4) (e : Bool),
             let P_ce := ProbabilityTheory.cond P_base {ω | τ_rv ω = c ∧ bit_rv ω = e}
             let eb : ℝ := if e then 1 else 0
             P_base.real {ω | τ_rv ω = c ∧ bit_rv ω = e} =
               ClmB2AveragingAndMuTest.classBitProb c e ∧
             (∫ ω, ω.1 ∂P_ce) = ClmB2AveragingAndMuTest.condThetaMean c e ∧
             (∫ ω, (ω.1) ^ 2 ∂P_ce) = ClmB2AveragingAndMuTest.condThetaSqMean c e ∧
             (∫ ω, z_rv ω ∂P_ce) =
               (1 - μ) * ClmB2AveragingAndMuTest.condThetaMean c e + μ * eb ∧
             (∫ ω, ClmB2AveragingAndMuTest.tailBoundL a_hat μ ω.1 e ∂P_ce) =
               ClmB2AveragingAndMuTest.avgTailBoundL a_hat μ c e ∧
             (∫ ω, ClmB2AveragingAndMuTest.tailBoundD a_hat μ ω.1 e ∂P_ce) =
               ClmB2AveragingAndMuTest.avgTailBoundD a_hat μ c e ∧
             (∀ h : ℝ → ℝ, ConvexOn ℝ (Set.Icc (0 : ℝ) 1) h → ContinuousOn h (Set.Icc (0 : ℝ) 1) →
               h ((1 - μ) * ClmB2AveragingAndMuTest.condThetaMean c e + μ * eb) ≤
                 ∫ ω, h (z_rv ω) ∂P_ce)) ∧
           (∀ (h : Fin 4 → Bool → ℝ → ℝ) (α β : Fin 4 → Bool → ℝ),
             (∀ c e, ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (h c e) ∧
               ContinuousOn (h c e) (Set.Icc (0 : ℝ) 1) ∧
               0 ≤ α c e ∧ 0 ≤ β c e) →
             ClmB2AveragingAndMuTest.muObjective h α β a_hat μ ≤
               ∫ ω, (h (τ_rv ω) (bit_rv ω) (z_rv ω) -
                 α (τ_rv ω) (bit_rv ω) * ClmB2AveragingAndMuTest.tailL a_hat (z_rv ω) -
                 β (τ_rv ω) (bit_rv ω) * ClmB2AveragingAndMuTest.tailD a_hat (z_rv ω)) ∂P_base))) ∧
    -- (3) & (4) Convex piecewise linearity in `μ` on each side of `a_hat` up to `min(1, M/(1 - t₁))`,
    -- supporting-line endpoint test, and overlapping affine lower-bound test (`bc ≥ ad`)
    (∀ (mPos : ℕ), 0 < mPos →
      ∀ (z : Fin (mPos + 1) → ℝ) (Y_tail : Fin 4 → Bool → Fin (mPos + 1) → ℝ)
        (α β : Fin 4 → Bool → ℝ),
        StrictMono z → z 0 = 0 → z ⟨mPos, Nat.lt_succ_self mPos⟩ = 1 →
        (∀ c e, 0 ≤ α c e ∧ 0 ≤ β c e) →
        let h : Fin 4 → Bool → ℝ → ℝ := fun c e =>
          ClmB2AveragingAndMuTest.lowerHullOnGrid z (Y_tail c e)
        let G : ℝ → ℝ := ClmB2AveragingAndMuTest.muObjective h α β a_hat
        let μ_max : ℝ := min 1 (M / (1 - t₁))
        ConvexOn ℝ (Set.Icc 0 (min a_hat μ_max)) G ∧
        ClmB2AveragingAndMuTest.IsPiecewiseLinearOn 0 (min a_hat μ_max) G ∧
        ConvexOn ℝ (Set.Icc (min a_hat μ_max) μ_max) G ∧
        ClmB2AveragingAndMuTest.IsPiecewiseLinearOn (min a_hat μ_max) μ_max G ∧
        (∀ (μ₀ μ₁ : ℝ), 0 ≤ μ₀ → μ₀ ≤ μ₁ → μ₁ ≤ μ_max →
          (μ₁ ≤ a_hat ∨ a_hat ≤ μ₀) →
          (∀ (ℓ : Fin 4 → Bool → (ℝ →ᵃ[ℝ] ℝ)),
            (∀ c e, ∀ u ∈ Set.Icc (0 : ℝ) 1, ℓ c e u ≤ h c e u) →
            let Λ : ℝ → ℝ := ClmB2AveragingAndMuTest.muObjective
              (fun c e u => ℓ c e u) α β a_hat
            (∃ L_aff : ℝ →ᵃ[ℝ] ℝ, ∀ μ ∈ Set.Icc μ₀ μ₁, L_aff μ = Λ μ) ∧
            (∀ μ ∈ Set.Icc μ₀ μ₁, Λ μ ≤ G μ) ∧
            (0 ≤ Λ μ₀ → 0 ≤ Λ μ₁ → ∀ μ ∈ Set.Icc μ₀ μ₁, 0 ≤ G μ)) ∧
          (∀ (Λ₁ Λ₂ : ℝ →ᵃ[ℝ] ℝ) (a b c d : ℝ),
            Λ₁ μ₀ = a → Λ₁ μ₁ = b → Λ₂ μ₀ = c → Λ₂ μ₁ = d →
            (∀ μ ∈ Set.Icc μ₀ μ₁, Λ₁ μ ≤ G μ) →
            (∀ μ ∈ Set.Icc μ₀ μ₁, Λ₂ μ ≤ G μ) →
            a < 0 → 0 ≤ b → d < 0 → 0 ≤ c → b * c ≥ a * d →
            ∀ μ ∈ Set.Icc μ₀ μ₁, 0 ≤ G μ)))

end UL
