import Mathlib
import UL.Def.def_5_2
import UL.Def.def_5_4
import UL.Def.def_c_int_widths
set_option autoImplicit false

namespace UL

namespace ClmCScoreRounding

/-- Score denominator `D = 2 ^ 44` (Appendix C, p. 40). -/
def scoreD : ℕ := 2 ^ 44

/-- Exposure coordinate denominator `1024 * E` with `E = 10 ^ 8` (Appendix C, p. 40). -/
def exposureDenom : ℕ := 1024 * encE

/-- Round `x` down in units of `1 / D`. -/
noncomputable def roundDownD (x : ℝ) : ℝ :=
  (⌊(scoreD : ℝ) * x⌋ : ℝ) / (scoreD : ℝ)

/-- Round `x` up in units of `1 / D`. -/
noncomputable def roundUpD (x : ℝ) : ℝ :=
  (⌈(scoreD : ℝ) * x⌉ : ℝ) / (scoreD : ℝ)

/-- Exact exposure value `q(t) = (base - rate * E * t) / (1024 * E)` represented by an
integer affine exposure coordinate `(base, rate)` (Appendix A.2 / C). -/
noncomputable def evalExposureCoord (base rate : ℤ) (t : ℝ) : ℝ :=
  ((base : ℝ) - (rate : ℝ) * (encE : ℝ) * t) / (exposureDenom : ℝ)

/-- Exact price chord between `(t₀, p₀)` and `(t₁, p₁)` evaluated at `t` (Appendix A.1 / C). -/
noncomputable def priceChord (t₀ t₁ p₀ p₁ t : ℝ) : ℝ :=
  ((t₁ - t) * p₀ + (t - t₀) * p₁) / (t₁ - t₀)

/-- Bit-flip probability in the tilted old-rival mixture (Appendix A.1 eq. (29) / C, p. 40):
`c * t * x` at bit `0` and `c * t * (1 - t - x)` at bit `1`. -/
noncomputable def tiltedFlipProb (c t x : ℝ) (bit : Fin 2) : ℝ :=
  if bit = 0 then c * t * x else c * t * (1 - t - x)

/-- Exact tilted old-rival cost `(1 - p) * F_unf + p * F_flp` (equivalently
`F_unf + c * t * (x - (1 - t) * I_B) * (F₁ - F₀)` from Appendix A.1 eq. (29)). -/
noncomputable def tiltedOldCost (c t x F₀ F₁ : ℝ) (bit : Fin 2) : ℝ :=
  let F_unf := if bit = 0 then F₀ else F₁
  let F_flp := if bit = 0 then F₁ else F₀
  let p := tiltedFlipProb c t x bit
  (1 - p) * F_unf + p * F_flp

/-- Rounded tilted old-rival cost lower bound (Appendix C, p. 40): round old costs down to
`1 / D`, round `p` down to `1 / D`, add `1 / D` back when the rounded cost change `Δ` is
negative, and round `p_adj * Δ` down to `1 / D`. -/
noncomputable def tiltedOldCostRounded (c t x F₀ F₁ : ℝ) (bit : Fin 2) : ℝ :=
  let F_unf_lo := roundDownD (if bit = 0 then F₀ else F₁)
  let F_flp_lo := roundDownD (if bit = 0 then F₁ else F₀)
  let Δ := F_flp_lo - F_unf_lo
  let p_down := roundDownD (tiltedFlipProb c t x bit)
  let p_adj := if Δ < 0 then p_down + 1 / (scoreD : ℝ) else p_down
  F_unf_lo + roundDownD (p_adj * Δ)

/-- Exact score term `Y_{ijr}(v)` of Appendix A.2 eq. (30) (p. 34) at segment endpoint `i`,
exposure endpoint `j`, and price endpoint `r`:
`Z_i(1 - v) + oldCost_{ij} - (1 - b_r) * P_i G_{B, j}(v)`. -/
noncomputable def termY (x t : ℝ) (Z : ℝ → ℝ) (oldCost : ℝ) (G : ℝ → ℝ) (b v : ℝ) : ℝ :=
  Z (1 - v) + oldCost - (1 - b) * posteriorOp x t Z 1 G v

/-- Lower-bounded score term `Y_{ijr}(v)` using rounded-down gain, lower-bounded old cost
`old_lo`, upward-rounded mesh-interpolated new cost `G_hi`, upward-rounded posterior
expectation `P_hi`, downward-rounded price `b_lo`, and upward-rounded product
`(1 - b_lo) * P_hi`. -/
noncomputable def termYRounded (x t : ℝ) (Z : ℝ → ℝ) (old_lo : ℝ) (G : ℝ → ℝ) (b v : ℝ) : ℝ :=
  let Z_lo := roundDownD (Z (1 - v))
  let G_hi := meshInterp (fun m => roundUpD (G (meshPoint m)))
  let P_hi := roundUpD (posteriorOp x t Z 1 G_hi v)
  let b_lo := roundDownD b
  let prod_hi := roundUpD ((1 - b_lo) * P_hi)
  Z_lo + old_lo - prod_hi

/-- Exact affine part `A_{ijr}(X)` of Appendix A.2 eq. (30) (p. 34):
`-γ * b_r - a_j * X + (1 - b_r) * a'_j * (t_i + (1 - t_i) * X) - f * t_i * (1 - X)`. -/
noncomputable def termA (γ f t a a' b X : ℝ) : ℝ :=
  -γ * b - a * X + (1 - b) * a' * (t + (1 - t) * X) - f * t * (1 - X)

/-- Adversely rounded affine term `A_{ijr}(0)` at `X = 0` in units of `1 / D`
(old baseline `a` vanishes at `X = 0`; new baseline `a'` rounded down; price `b` rounded up). -/
noncomputable def termARoundedAtZero (γ f t a' b : ℝ) : ℝ :=
  let b_hi := roundUpD b
  let a'_lo := roundDownD a'
  let s_lo := roundDownD ((1 - b_hi) * a'_lo)
  let pos_lo := roundDownD (s_lo * t)
  let tax_hi := roundUpD (γ * b_hi)
  let fee_hi := roundUpD (f * t)
  pos_lo - tax_hi - fee_hi

/-- Adversely rounded affine term `A_{ijr}(1)` at `X = 1` in units of `1 / D`
(old baseline `a` rounded up; new baseline `a'` rounded down; price `b` rounded up). -/
noncomputable def termARoundedAtOne (γ t a a' b : ℝ) : ℝ :=
  let b_hi := roundUpD b
  let a_hi := roundUpD a
  let a'_lo := roundDownD a'
  let s_lo := roundDownD ((1 - b_hi) * a'_lo)
  let tax_hi := roundUpD (γ * b_hi)
  s_lo - a_hi - tax_hi

/-- Sum over triples `(i, j, r) ∈ Fin 2 × Fin 2 × Fin 2` with `i + j + r = k` (`k : Fin 4`),
as in `Y_k` and `A_k` of Appendix A.2 eq. (30) (p. 34). -/
noncomputable def sumOverTriple (k : Fin 4) (f : Fin 2 → Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2,
    if (i : ℕ) + (j : ℕ) + (r : ℕ) = (k : ℕ) then f i j r else 0

end ClmCScoreRounding

/-- Claim C.9 (paper p.40). Exactly the paper's statement, as a Prop. -/
def S_clm_c_score_rounding : Prop :=
  -- (1) Exposure coordinate denominator `1024 * E`: knots on `1024`-subgrid, 10 exact dyadic
  -- bisections without rounding, and exact integer `T`-subdivisions
  ((∀ (j : Fin 12), ∃ b₀ : ℤ, (2 ^ 10 : ℤ) ∣ b₀ ∧
      ∀ (t : ℝ),
        ClmCScoreRounding.evalExposureCoord b₀ 0 t = exposureKnot j ∧
        ClmCScoreRounding.evalExposureCoord b₀ (2 ^ 10 : ℤ) t = exposureKnot j - t) ∧
   (∀ (d : ℕ), d < 10 → ∀ (b₀ r₀ b₁ r₁ : ℤ),
      (2 ^ (10 - d) : ℤ) ∣ b₀ → (2 ^ (10 - d) : ℤ) ∣ r₀ →
      (2 ^ (10 - d) : ℤ) ∣ b₁ → (2 ^ (10 - d) : ℤ) ∣ r₁ →
      (2 : ℤ) ∣ b₀ + b₁ ∧ (2 : ℤ) ∣ r₀ + r₁ ∧
      (2 ^ (10 - (d + 1)) : ℤ) ∣ (b₀ + b₁) / 2 ∧
      (2 ^ (10 - (d + 1)) : ℤ) ∣ (r₀ + r₁) / 2 ∧
      (∀ t : ℝ,
        ClmCScoreRounding.evalExposureCoord ((b₀ + b₁) / 2) ((r₀ + r₁) / 2) t =
          (ClmCScoreRounding.evalExposureCoord b₀ r₀ t +
            ClmCScoreRounding.evalExposureCoord b₁ r₁ t) / 2)) ∧
   (∀ (d : ℕ), d ≤ 10 → ∀ (m : ℕ), m ≤ 2 ^ d → ∀ (b₀ r₀ b₁ r₁ : ℤ),
      (2 ^ 10 : ℤ) ∣ b₀ → (2 ^ 10 : ℤ) ∣ r₀ →
      (2 ^ 10 : ℤ) ∣ b₁ → (2 ^ 10 : ℤ) ∣ r₁ →
      let bₘ : ℤ := (((2 ^ d - m : ℕ) : ℤ) * b₀ + (m : ℤ) * b₁) / (2 ^ d : ℤ)
      let rₘ : ℤ := (((2 ^ d - m : ℕ) : ℤ) * r₀ + (m : ℤ) * r₁) / (2 ^ d : ℤ)
      (2 ^ (10 - d) : ℤ) ∣ bₘ ∧
      (2 ^ (10 - d) : ℤ) ∣ rₘ ∧
      ∀ t : ℝ,
        ClmCScoreRounding.evalExposureCoord bₘ rₘ t =
          (1 - (m : ℝ) / (2 ^ d : ℝ)) * ClmCScoreRounding.evalExposureCoord b₀ r₀ t +
            ((m : ℝ) / (2 ^ d : ℝ)) * ClmCScoreRounding.evalExposureCoord b₁ r₁ t) ∧
   (∀ (T₀ T₁ : ℤ), T₀ + 1 < T₁ →
      T₀ < (T₀ + T₁) / 2 ∧ (T₀ + T₁) / 2 < T₁) ∧
   (∀ (T : ℤ) (d : ℕ) (base rate : ℤ), d ≤ 10 →
      (2 ^ (10 - d) : ℤ) ∣ base → (2 ^ (10 - d) : ℤ) ∣ rate →
      ClmCScoreRounding.evalExposureCoord base rate ((T : ℝ) / (encE : ℝ)) =
        ((base - rate * T : ℤ) : ℝ) / (ClmCScoreRounding.exposureDenom : ℝ) ∧
      (2 ^ (10 - d) : ℤ) ∣ (base - rate * T))) ∧
  -- (2) Rounding `u` up and support-line / `Γ₂` lower bounds
  ((∀ (q : ℝ), 0 ≤ q →
      exposureUpper q ≤ min (1 : ℝ) (ClmCScoreRounding.roundUpD q) ∧
      min (1 : ℝ) (ClmCScoreRounding.roundUpD q) = ClmCScoreRounding.roundUpD (exposureUpper q) ∧
      ClmCScoreRounding.roundUpD (exposureUpper q) ≤ 1) ∧
   (∀ (a b c l l_lo u u_hi : ℝ),
      0 ≤ b → c ≤ 0 → l_lo ≤ l → u ≤ u_hi →
      a + b * l_lo + c * u_hi ≤ a + b * l + c * u ∧
      a + ClmCScoreRounding.roundDownD (b * l_lo) + ClmCScoreRounding.roundDownD (c * u_hi) ≤
        a + b * l + c * u) ∧
   (∀ (Γ₂ : ℝ → ℝ), AntitoneOn Γ₂ (Set.Icc (0 : ℝ) 1) →
      ∀ (q : ℝ), 0 ≤ q →
        Γ₂ (ClmCScoreRounding.roundUpD (exposureUpper q)) ≤ Γ₂ (exposureUpper q))) ∧
  -- (3) Outward roundings of the price chord in units of `1 / D`
  (∀ (t₀ t₁ t p₀ p₁ : ℝ),
      t₀ < t₁ → t ∈ Set.Icc t₀ t₁ → p₀ ∈ Set.Icc (0 : ℝ) 1 → p₁ ∈ Set.Icc (0 : ℝ) 1 →
      let b := ClmCScoreRounding.priceChord t₀ t₁ p₀ p₁ t
      let b_lo := ClmCScoreRounding.roundDownD b
      let b_hi := ClmCScoreRounding.roundUpD b
      0 ≤ b_lo ∧ b_lo ≤ b ∧ b ≤ b_hi ∧ b_hi ≤ 1 ∧
      0 ≤ 1 - b_hi ∧ 1 - b_hi ≤ 1 - b ∧ 1 - b ≤ 1 - b_lo ∧ 1 - b_lo ≤ 1) ∧
  -- (4) Rounding old costs and gains down, new costs and weighted expectations up in `Y_{ijr}` / `Y_k`
  (∀ (T : CostTable), T.Valid →
      ∀ (τ : Fin 4) (eB : Fin 2)
        (x t : Fin 2 → ℝ) (Z : Fin 2 → ℝ → ℝ)
        (q q' : Fin 2 → ℝ) (b : Fin 2 → ℝ) (v : ℝ),
        (∀ i, 0 ≤ x i ∧ 0 ≤ t i ∧ x i + t i ≤ 1 ∧ IsControl (t i) (x i) (Z i)) →
        (∀ j, q j ∈ Set.Icc (0 : ℝ) maxExposure ∧ q' j ∈ Set.Icc (0 : ℝ) maxExposure) →
        (∀ r, b r ∈ Set.Icc (0 : ℝ) 1) →
        v ∈ Set.Icc (0 : ℝ) 1 →
        (∀ i, 0 ≤ ClmCScoreRounding.roundDownD (Z i (1 - v)) ∧
          ClmCScoreRounding.roundDownD (Z i (1 - v)) ≤ Z i (1 - v)) ∧
        (∀ j e, 0 ≤ ClmCScoreRounding.roundDownD (T.eval τ e (q j) v) ∧
          ClmCScoreRounding.roundDownD (T.eval τ e (q j) v) ≤ T.eval τ e (q j) v) ∧
        (∀ j u, u ∈ Set.Icc (0 : ℝ) 1 →
          T.eval τ eB (q' j) u ≤
            meshInterp (fun m' => ClmCScoreRounding.roundUpD (T.eval τ eB (q' j) (meshPoint m'))) u) ∧
        (∀ i j,
          posteriorOp (x i) (t i) (Z i) 1 (T.eval τ eB (q' j)) v ≤
            ClmCScoreRounding.roundUpD
              (posteriorOp (x i) (t i) (Z i) 1
                (meshInterp (fun m' =>
                  ClmCScoreRounding.roundUpD (T.eval τ eB (q' j) (meshPoint m')))) v)) ∧
        (∀ (oldCost old_lo : Fin 2 → Fin 2 → ℝ),
          (∀ i j, old_lo i j ≤ oldCost i j) →
          (∀ i j r,
            ClmCScoreRounding.termYRounded (x i) (t i) (Z i) (old_lo i j)
              (T.eval τ eB (q' j)) (b r) v ≤
            ClmCScoreRounding.termY (x i) (t i) (Z i) (oldCost i j)
              (T.eval τ eB (q' j)) (b r) v) ∧
          (∀ k : Fin 4,
            ClmCScoreRounding.sumOverTriple k
              (fun i j r =>
                ClmCScoreRounding.termYRounded (x i) (t i) (Z i) (old_lo i j)
                  (T.eval τ eB (q' j)) (b r) v) ≤
            ClmCScoreRounding.sumOverTriple k
              (fun i j r =>
                ClmCScoreRounding.termY (x i) (t i) (Z i) (oldCost i j)
                  (T.eval τ eB (q' j)) (b r) v))) ∧
        (∀ (pA : Fin 2 → Fin 2 → ℝ), (∀ i e, 0 ≤ pA i e) →
          ∀ i j,
            (∑ e : Fin 2, pA i e * ClmCScoreRounding.roundDownD (T.eval τ e (q j) v)) ≤
              (∑ e : Fin 2, pA i e * T.eval τ e (q j) v))) ∧
  -- (5) Rounding old baseline up, new baseline down, adverse rounding of `A_k` at `X = 0, 1`,
  -- and interpolating on `[0, 1]` (and flooring at mesh points)
  (∀ (T : CostTable), T.Valid →
      ∀ (γ f : ℝ), 0 ≤ γ → 0 ≤ f →
        ∀ (t q q' b : Fin 2 → ℝ),
          (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
          (∀ j, q j ∈ Set.Icc (0 : ℝ) maxExposure ∧ q' j ∈ Set.Icc (0 : ℝ) maxExposure) →
          (∀ r, b r ∈ Set.Icc (0 : ℝ) 1) →
          let a : Fin 2 → ℝ := fun j => T.evalBaseline (q j)
          let a' : Fin 2 → ℝ := fun j => T.evalBaseline (q' j)
          (∀ j, a j ≤ ClmCScoreRounding.roundUpD (a j) ∧
            ClmCScoreRounding.roundUpD (a j) ≤ 1) ∧
          (∀ j, 0 ≤ ClmCScoreRounding.roundDownD (a' j) ∧
            ClmCScoreRounding.roundDownD (a' j) ≤ a' j) ∧
          (∀ i j r,
            ClmCScoreRounding.termARoundedAtZero γ f (t i) (a' j) (b r) ≤
              ClmCScoreRounding.termA γ f (t i) (a j) (a' j) (b r) 0 ∧
            ClmCScoreRounding.termARoundedAtOne γ (t i) (a j) (a' j) (b r) ≤
              ClmCScoreRounding.termA γ f (t i) (a j) (a' j) (b r) 1) ∧
          (∀ k : Fin 4,
            let r0 : ℝ := ClmCScoreRounding.sumOverTriple k
              (fun i j r => ClmCScoreRounding.termARoundedAtZero γ f (t i) (a' j) (b r))
            let r1 : ℝ := ClmCScoreRounding.sumOverTriple k
              (fun i j r => ClmCScoreRounding.termARoundedAtOne γ (t i) (a j) (a' j) (b r))
            let Ak : ℝ → ℝ := fun X => ClmCScoreRounding.sumOverTriple k
              (fun i j r => ClmCScoreRounding.termA γ f (t i) (a j) (a' j) (b r) X)
            r0 ≤ Ak 0 ∧ r1 ≤ Ak 1 ∧
            (∀ X ∈ Set.Icc (0 : ℝ) 1, (1 - X) * r0 + X * r1 ≤ Ak X) ∧
            (∀ m : ℕ, m ≤ meshN →
              ClmCScoreRounding.roundDownD ((1 - meshPoint m) * r0 + meshPoint m * r1) ≤
                Ak (meshPoint m)))) ∧
  -- (6) Tilted old-rival mixture bit-flip probability rounding
  (∀ (c t x : ℝ), 0 ≤ c → c ≤ 4 → 0 ≤ t → t ≤ 1 → 0 ≤ x → x + t ≤ 1 →
      ∀ (bit : Fin 2) (F₀ F₁ : ℝ),
        let p := ClmCScoreRounding.tiltedFlipProb c t x bit
        let F_unf := if bit = 0 then F₀ else F₁
        let F_flp := if bit = 0 then F₁ else F₀
        let F_unf_lo := ClmCScoreRounding.roundDownD F_unf
        let F_flp_lo := ClmCScoreRounding.roundDownD F_flp
        let Δ := F_flp_lo - F_unf_lo
        let p_down := ClmCScoreRounding.roundDownD p
        let p_adj := if Δ < 0 then p_down + 1 / (ClmCScoreRounding.scoreD : ℝ) else p_down
        0 ≤ p ∧ p ≤ 1 ∧
        ClmCScoreRounding.tiltedOldCost c t x F₀ F₁ bit =
          F_unf + c * t * (x - (1 - t) * (if bit = 0 then (0 : ℝ) else 1)) * (F₁ - F₀) ∧
        ClmCScoreRounding.tiltedOldCostRounded c t x F₀ F₁ bit ≤
          ClmCScoreRounding.tiltedOldCost c t x F₀ F₁ bit ∧
        F_unf_lo + p_adj * Δ ≤ ClmCScoreRounding.tiltedOldCost c t x F₀ F₁ bit) ∧
  -- (7) Combined score polynomial lower bounds (including tilted mixture and `localScoreWithGamma`)
  (∀ (T : CostTable), T.Valid →
      ∀ (τ : Fin 4) (eB : Fin 2) (γ f : ℝ), 0 ≤ γ → 0 ≤ f →
        ∀ (x t : Fin 2 → ℝ) (Z : Fin 2 → ℝ → ℝ)
          (q q' : Fin 2 → ℝ) (b : Fin 2 → ℝ)
          (v X lam : ℝ),
          (∀ i, 0 ≤ x i ∧ 0 ≤ t i ∧ x i + t i ≤ 1 ∧ IsControl (t i) (x i) (Z i)) →
          (∀ j, q j ∈ Set.Icc (0 : ℝ) maxExposure ∧ q' j ∈ Set.Icc (0 : ℝ) maxExposure) →
          (∀ r, b r ∈ Set.Icc (0 : ℝ) 1) →
          v ∈ Set.Icc (0 : ℝ) 1 →
          X ∈ Set.Icc (0 : ℝ) 1 →
          lam ∈ Set.Icc (0 : ℝ) 1 →
          let a : Fin 2 → ℝ := fun j => T.evalBaseline (q j)
          let a' : Fin 2 → ℝ := fun j => T.evalBaseline (q' j)
          let A_lo : Fin 4 → ℝ := fun k =>
            (1 - X) * ClmCScoreRounding.sumOverTriple k
              (fun i j r => ClmCScoreRounding.termARoundedAtZero γ f (t i) (a' j) (b r)) +
            X * ClmCScoreRounding.sumOverTriple k
              (fun i j r => ClmCScoreRounding.termARoundedAtOne γ (t i) (a j) (a' j) (b r))
          let A_ex : Fin 4 → ℝ := fun k => ClmCScoreRounding.sumOverTriple k
            (fun i j r => ClmCScoreRounding.termA γ f (t i) (a j) (a' j) (b r) X)
          (∀ (oldCost old_lo : Fin 2 → Fin 2 → ℝ),
            (∀ i j, old_lo i j ≤ oldCost i j) →
            let Y_lo : Fin 4 → ℝ := fun k => ClmCScoreRounding.sumOverTriple k
              (fun i j r => ClmCScoreRounding.termYRounded (x i) (t i) (Z i) (old_lo i j)
                (T.eval τ eB (q' j)) (b r) v)
            let Y_ex : Fin 4 → ℝ := fun k => ClmCScoreRounding.sumOverTriple k
              (fun i j r => ClmCScoreRounding.termY (x i) (t i) (Z i) (oldCost i j)
                (T.eval τ eB (q' j)) (b r) v)
            (∀ k : Fin 4, Y_lo k + A_lo k ≤ Y_ex k + A_ex k) ∧
            (∑ k : Fin 4, lam ^ (k : ℕ) * (1 - lam) ^ (3 - (k : ℕ)) * (Y_lo k + A_lo k)) ≤
              (∑ k : Fin 4, lam ^ (k : ℕ) * (1 - lam) ^ (3 - (k : ℕ)) * (Y_ex k + A_ex k))) ∧
          (∀ (c : Fin 2 → ℝ), (∀ i, 0 ≤ c i ∧ c i ≤ 4) →
            let oldTilt_lo : Fin 2 → Fin 2 → ℝ := fun i j =>
              ClmCScoreRounding.tiltedOldCostRounded (c i) (t i) (x i)
                (T.eval τ 0 (q j) v) (T.eval τ 1 (q j) v) eB
            let oldTilt_ex : Fin 2 → Fin 2 → ℝ := fun i j =>
              ClmCScoreRounding.tiltedOldCost (c i) (t i) (x i)
                (T.eval τ 0 (q j) v) (T.eval τ 1 (q j) v) eB
            (∑ k : Fin 4, lam ^ (k : ℕ) * (1 - lam) ^ (3 - (k : ℕ)) *
              (ClmCScoreRounding.sumOverTriple k
                (fun i j r => ClmCScoreRounding.termYRounded (x i) (t i) (Z i) (oldTilt_lo i j)
                  (T.eval τ eB (q' j)) (b r) v) + A_lo k)) ≤
            (∑ k : Fin 4, lam ^ (k : ℕ) * (1 - lam) ^ (3 - (k : ℕ)) *
              (ClmCScoreRounding.sumOverTriple k
                (fun i j r => ClmCScoreRounding.termY (x i) (t i) (Z i) (oldTilt_ex i j)
                  (T.eval τ eB (q' j)) (b r) v) + A_ex k))) ∧
          (∀ (eA : Fin 2) (i : Fin 2),
            ClmCScoreRounding.termY (x i) (t i) (Z i) (T.eval τ eA (q i) v)
              (T.eval τ eB (exposureUpdate (q i) (t i) 1)) (b i) v +
            ClmCScoreRounding.termA γ f (t i) (T.evalBaseline (q i))
              (T.evalBaseline (exposureUpdate (q i) (t i) 1)) (b i) X =
              localScoreWithGamma γ T τ eA eB (x i) (t i) (Z i) (q i) X (b i) (1 - b i) 1 v -
                f * t i * (1 - X)))

end UL
