import Mathlib
import UL.Def.def_5_2
set_option autoImplicit false

namespace UL

namespace ClmA2ExposureStrips

/-- An affine exposure edge on a `t`-segment: either a constant exposure knot `κ_m`
(`exposureKnot m`) or a left-shifted exposure knot `κ_m - t` (`exposureKnot m - t`)
(Appendix A.2, p. 34). -/
inductive ExposureEdge where
  | knot (m : Fin 12) : ExposureEdge
  | shifted (m : Fin 12) : ExposureEdge
  deriving DecidableEq

/-- Value of an exposure edge at selection probability `t`. -/
noncomputable def ExposureEdge.eval : ExposureEdge → ℝ → ℝ
  | .knot m, _ => exposureKnot m
  | .shifted m, t => exposureKnot m - t

/-- An exposure edge remains in range `[0, Q]` on `[t₀, t₁] ⊆ [0, Q]` (up to
endpoint coincidence `κ_m - t₀ = 0 = κ_0` when `κ_m = t₀`): constant knots are always
in range, and shifted knots `κ_m - t` remain in range iff `t₁ ≤ κ_m`. -/
def ExposureEdge.inRange (t₁ : ℝ) : ExposureEdge → Prop
  | .knot _ => True
  | .shifted m => t₁ ≤ exposureKnot m

/-- Interior cut points in `(0, Q)` where an exposure knot and a `t`-shifted exposure
knot coincide: `κ_j - κ_i` for `0 ≤ i < j ≤ 11` (Appendix A.2, p. 34). -/
def exposureCuts : Set ℝ :=
  { x ∈ Set.Ioo (0 : ℝ) maxExposure |
    ∃ i j : Fin 12, i < j ∧ x = exposureKnot j - exposureKnot i }

/-- A function `f : ℝ → ℝ → ℝ` is bilinear (biaffine) in `(λ, ξ)` on `[0, 1]²`:
`f(λ, ξ) = c₀₀ + c₁₀ λ + c₀₁ ξ + c₁₁ λ ξ` for all `λ, ξ ∈ [0, 1]`. -/
def IsBilinearOnUnitSquare (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ c₀₀ c₁₀ c₀₁ c₁₁ : ℝ,
    ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
      f lam xi = c₀₀ + c₁₀ * lam + c₀₁ * xi + c₁₁ * lam * xi

end ClmA2ExposureStrips

/-- Claim A.2.1 (paper p.34). Exactly the paper's statement, as a Prop. -/
def S_clm_a2_exposure_strips : Prop :=
  -- Splitting `[0, Q]` at the knot-difference cuts yields finitely many segments of `t`
  (∃ (M : ℕ) (tPts : Fin (M + 1) → ℝ),
    StrictMono tPts ∧
    tPts 0 = 0 ∧
    tPts (Fin.last M) = maxExposure ∧
    (∀ x : ℝ, x ∈ ClmA2ExposureStrips.exposureCuts ↔
      ∃ k : Fin (M + 1), 0 < (k : ℕ) ∧ (k : ℕ) < M ∧ tPts k = x) ∧
    (∀ k : Fin M,
      Disjoint (Set.Ioo (tPts k.castSucc) (tPts k.succ)) ClmA2ExposureStrips.exposureCuts)) ∧
  -- Inside any cut-free segment `[t₀, t₁] ⊆ [0, Q]`
  (∀ t₀ t₁ : ℝ, 0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ maxExposure →
    Disjoint (Set.Ioo t₀ t₁) ClmA2ExposureStrips.exposureCuts →
    -- (1) In-range edges coincide with `[0, Q]` knots and shifted knots and have fixed order on `[t₀, t₁]`
    (∀ t ∈ Set.Icc t₀ t₁,
      { q : ℝ | ∃ e : ClmA2ExposureStrips.ExposureEdge, e.inRange t₁ ∧ e.eval t = q } =
      { q ∈ Set.Icc (0 : ℝ) maxExposure |
        (∃ m : Fin 12, q = exposureKnot m) ∨ (∃ m : Fin 12, q = exposureKnot m - t) }) ∧
    (∀ e₁ e₂ : ClmA2ExposureStrips.ExposureEdge, e₁.inRange t₁ → e₂.inRange t₁ →
      (∀ t ∈ Set.Icc t₀ t₁, e₁.eval t ≤ e₂.eval t) ∨
      (∀ t ∈ Set.Icc t₀ t₁, e₂.eval t ≤ e₁.eval t)) ∧
    -- (2) Ordered exposure strips partitioning `[0, Q]`, including a strip with `q' = Q` when `0 < t₁`
    (∃ (K : ℕ) (edges : Fin (K + 1) → ClmA2ExposureStrips.ExposureEdge),
      0 < K ∧
      (∀ k : Fin (K + 1), (edges k).inRange t₁) ∧
      (∀ t ∈ Set.Icc t₀ t₁, (edges 0).eval t = 0) ∧
      (∀ t ∈ Set.Icc t₀ t₁, (edges (Fin.last K)).eval t = maxExposure) ∧
      (∀ k : Fin K,
        (∀ t ∈ Set.Icc t₀ t₁, (edges k.castSucc).eval t ≤ (edges k.succ).eval t) ∧
        ((edges k.castSucc).eval ((t₀ + t₁) / 2) < (edges k.succ).eval ((t₀ + t₁) / 2))) ∧
      (∀ e : ClmA2ExposureStrips.ExposureEdge, e.inRange t₁ →
        ∃ k : Fin (K + 1), ∀ t ∈ Set.Icc t₀ t₁, e.eval t = (edges k).eval t) ∧
      (∀ t ∈ Set.Icc t₀ t₁, ∀ q ∈ Set.Icc (0 : ℝ) maxExposure,
        ∃ k : Fin K, q ∈ Set.Icc ((edges k.castSucc).eval t) ((edges k.succ).eval t)) ∧
      (0 < t₁ → ∃ k : Fin K,
        ∀ t ∈ Set.Icc t₀ t₁, maxExposure - t ≤ (edges k.castSucc).eval t)) ∧
    -- (3) On every exposure strip (any unsplit pair of ordered in-range affine edges),
    -- `q`, `q' = min(Q, q + t)`, and all table entries and baselines are bilinear in `(λ, ξ)`
    (∀ q₀ q₁ : ClmA2ExposureStrips.ExposureEdge,
      q₀.inRange t₁ → q₁.inRange t₁ →
      (∀ t ∈ Set.Icc t₀ t₁, q₀.eval t ≤ q₁.eval t) →
      (∀ e : ClmA2ExposureStrips.ExposureEdge, e.inRange t₁ →
        (∀ t ∈ Set.Icc t₀ t₁, e.eval t ≤ q₀.eval t) ∨
        (∀ t ∈ Set.Icc t₀ t₁, q₁.eval t ≤ e.eval t)) →
      let t : ℝ → ℝ := fun lam => (1 - lam) * t₀ + lam * t₁
      let q : ℝ → ℝ → ℝ := fun lam xi =>
        (1 - xi) * q₀.eval (t lam) + xi * q₁.eval (t lam)
      let q' : ℝ → ℝ → ℝ := fun lam xi => min maxExposure (q lam xi + t lam)
      (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
        q lam xi ∈ Set.Icc (0 : ℝ) maxExposure ∧
        q' lam xi ∈ Set.Icc (0 : ℝ) maxExposure) ∧
      ClmA2ExposureStrips.IsBilinearOnUnitSquare q ∧
      ClmA2ExposureStrips.IsBilinearOnUnitSquare q' ∧
      ((∀ t_val ∈ Set.Icc t₀ t₁, maxExposure - t_val ≤ q₀.eval t_val) →
        ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, q' lam xi = maxExposure) ∧
      (∀ (T : CostTable) (τ : Fin 4) (e : Fin 2) (v : ℝ),
        ClmA2ExposureStrips.IsBilinearOnUnitSquare (fun lam xi => T.eval τ e (q lam xi) v) ∧
        ClmA2ExposureStrips.IsBilinearOnUnitSquare (fun lam xi => T.eval τ e (q' lam xi) v) ∧
        ClmA2ExposureStrips.IsBilinearOnUnitSquare (fun lam xi => T.evalBaseline (q lam xi)) ∧
        ClmA2ExposureStrips.IsBilinearOnUnitSquare (fun lam xi => T.evalBaseline (q' lam xi)))))

end UL
