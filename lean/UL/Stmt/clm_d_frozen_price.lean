import Mathlib
import UL.Def.def_d_frozen_price
set_option autoImplicit false

namespace UL

namespace ClmDFrozenPrice

/-- Total excess `A_c(d) = ∑ j, (d j - c)_+` of a profile `d` above threshold `c`. -/
noncomputable def excess {ι : Type*} [Fintype ι] (d : ι → ℝ) (c : ℝ) : ℝ :=
  ∑ j : ι, max (d j - c) 0

/-- Euclidean inner product on `ℝ × ℝ`. -/
def dot (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- Upper selection probability cap `M = 0.66` (Section 7.1, Appendix D). -/
noncomputable def capM : ℝ := 66 / 100

/-- Rational specification `(h, H_minus, l, m, α, β)` of a fixed-box price curve (eq. (16)). -/
structure FixedBoxCurveSpec where
  h : ℚ
  H_minus : ℚ
  l : ℚ
  m : ℚ
  α : ℚ
  β : ℚ

/-- Nonnegativity requirements on the thresholds and multipliers of a fixed-box price curve. -/
def FixedBoxCurveSpec.Valid (fb : FixedBoxCurveSpec) : Prop :=
  0 ≤ fb.h ∧ 0 ≤ fb.H_minus ∧ 0 ≤ fb.α ∧ 0 ≤ fb.β

/-- Real evaluation of a fixed-box price curve
`B(t) = max { δt, t + α((t - h)_+ - lt) + β((t - H_-)_+ - mt) }`. -/
noncomputable def FixedBoxCurveSpec.eval (fb : FixedBoxCurveSpec) (t : ℝ) : ℝ :=
  movingPriceEval ((fb.α : ℝ), (fb.β : ℝ))
    (movingPriceD (fb.h : ℝ) (fb.H_minus : ℝ) (fb.l : ℝ) (fb.m : ℝ) t) t

/-- Rational piecewise linearity on `[0, ∞)`: continuous on `[0, ∞)` and equal to rational affine
functions on finitely many intervals determined by increasing rational breakpoints starting at `0`. -/
def IsRatPiecewiseLinearOnIci (B : ℝ → ℝ) : Prop :=
  ContinuousOn B (Set.Ici 0) ∧
  ∃ (m : ℕ) (pts : Fin (m + 1) → ℚ) (slopes intercepts : Fin (m + 1) → ℚ),
    pts 0 = 0 ∧ StrictMono pts ∧
    (∀ k : Fin m, ∀ t ∈ Set.Icc (pts k.castSucc : ℝ) (pts k.succ : ℝ),
      B t = (slopes k.castSucc : ℝ) * t + (intercepts k.castSucc : ℝ)) ∧
    (∀ t ∈ Set.Ici (pts (Fin.last m) : ℝ),
      B t = (slopes (Fin.last m) : ℝ) * t + (intercepts (Fin.last m) : ℝ))

end ClmDFrozenPrice

/-- Claim D.1 (paper p.41). Exactly the paper's statement, as a Prop. -/
def S_clm_d_frozen_price : Prop :=
  -- 1. For any profile in a frozen box, the frozen price curve satisfies `∑ j, B̃(d_j) ≥ 1`.
  (∀ {ι : Type*} [Fintype ι] (tr : FrozenLayerTriple) (b : FrozenGridBox)
      (L : ℝ × ℝ → ℝ × ℝ) (d : ι → ℝ) (H U V : ℝ),
    0 ≤ tr.g → 0 ≤ tr.ν →
    d ∈ stdSimplex ℝ ι →
    U = ClmDFrozenPrice.excess d ((tr.g : ℝ) * H) →
    V = ClmDFrozenPrice.excess d H →
    V = (tr.wbar : ℝ) - (tr.ν : ℝ) * U →
    b.mem H U →
    1 ≤ ∑ j : ι, frozenPriceCurve tr b L (d j)) ∧
  -- 2. Numerical bound `40 * (2 + 1 / 0.09) * ζ < 10⁻⁶`.
  (40 * (2 + 1 / (frozenMinH : ℝ)) * (frozenGridSpacing : ℝ) < (1 : ℝ) / 10 ^ 6) ∧
  -- 3. Approximation of `B(t) / t` by `B̃(t) / t`, margin absorption in (25) from (24) with
  --    extra margin `2 * 10⁻⁶ * t`, full affordable benchmark interval, and terminal bound.
  (∀ (tr : FrozenLayerTriple) (b : FrozenGridBox) (L : FrozenAffineL ℝ) (H U : ℝ),
    0 ≤ tr.g → 0 ≤ tr.ν → tr.ν ≤ 1 → tr.ν ≤ tr.wbar → tr.wbar ≤ 1 →
    b.mem H U →
    L.l1Norm ≤ 40 →
    0 ≤ (L.eval (H, U)).1 → 0 ≤ (L.eval (H, U)).2 →
    ∀ t : ℝ, 0 < t →
      let B := fun x => unfrozenPriceCurve tr L.eval H U x
      let Btilde := fun x => frozenPriceCurve tr b L.eval x
      let Ltilde := frozenLPlus L.eval b
      let D := unfrozenD tr H U t
      let Dtilde := frozenD tr b t
      |Btilde t / t - B t / t| ≤ 40 * (2 + 1 / (frozenMinH : ℝ)) * (frozenGridSpacing : ℝ) ∧
      |(t + ClmDFrozenPrice.dot Ltilde Dtilde) / t -
        (t + ClmDFrozenPrice.dot (L.eval (H, U)) D) / t| ≤
        40 * (2 + 1 / (frozenMinH : ℝ)) * (frozenGridSpacing : ℝ) ∧
      (∀ {K : Type*} (s : Finset K) (lam : K → ℝ) (z : K → ℝ × ℝ) (Dk : K → ℝ × ℝ) (p : K → ℝ),
        (∀ k ∈ s, 0 ≤ lam k) →
        ∑ k ∈ s, lam k = 1 →
        (∑ k ∈ s, lam k * (z k).1 = H) →
        (∑ k ∈ s, lam k * (z k).2 = U) →
        (∑ k ∈ s, lam k * (Dk k).1 = D.1) →
        (∑ k ∈ s, lam k * (Dk k).2 = D.2) →
        (∀ k ∈ s, p k ≤ t / ClmDFrozenPrice.capM) →
        (∀ i ∈ s, ∀ k ∈ s,
          2 * t + ClmDFrozenPrice.dot (L.eval (z i)) (Dk k) +
            ClmDFrozenPrice.dot (L.eval (z k)) (Dk i) ≤
          p i + p k - (2 : ℝ) / 10 ^ 6 * t) →
        let pbar := ∑ k ∈ s, lam k * p k
        t + ClmDFrozenPrice.dot (L.eval (H, U)) D + (1 : ℝ) / 10 ^ 6 * t ≤ pbar ∧
        pbar ≤ t / ClmDFrozenPrice.capM ∧
        t + ClmDFrozenPrice.dot Ltilde Dtilde < pbar ∧
        (frozenDelta : ℝ) * t ≤ Btilde t ∧
        Btilde t ≤ t / ClmDFrozenPrice.capM ∧
        ((frozenDelta : ℝ) * t < Btilde t → Btilde t ≤ pbar) ∧
        (∀ pStar κ : ℝ, pbar ≤ pStar → (frozenDelta : ℝ) ≤ κ →
          ∀ b' ∈ Set.Icc ((frozenDelta : ℝ) * t) (Btilde t),
            b' ∈ Set.Icc ((frozenDelta : ℝ) * t) (κ * t) ∨ b' ∈ Set.Icc (κ * t) pStar))) ∧
  -- 4. Resulting finite collection of frozen and fixed-box curves: rational piecewise linear,
  --    convex, vanishing at 0, at least `δ * t`, strictly increasing with slopes at least `δ`.
  (∀ (regionSpecs : Finset (FrozenFamily × FrozenAffineL ℚ))
      (fixedSpecs : Finset ClmDFrozenPrice.FixedBoxCurveSpec),
    (∀ fb ∈ fixedSpecs, fb.Valid) →
    let frozenCurves : Set (ℝ → ℝ) :=
      { B | ∃ fam L b, (fam, L) ∈ regionSpecs ∧
        B = fun t => frozenPriceCurve fam.triple b L.toReal.eval t }
    let fixedCurves : Set (ℝ → ℝ) :=
      { B | ∃ fb ∈ fixedSpecs, B = fb.eval }
    let allCurves : Set (ℝ → ℝ) := frozenCurves ∪ fixedCurves
    allCurves.Finite ∧
    ∀ B ∈ allCurves,
      ClmDFrozenPrice.IsRatPiecewiseLinearOnIci B ∧
      ConvexOn ℝ (Set.Ici 0) B ∧
      B 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t → (frozenDelta : ℝ) * t ≤ B t) ∧
      StrictMonoOn B (Set.Ici 0) ∧
      (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ →
        (frozenDelta : ℝ) ≤ (B t₂ - B t₁) / (t₂ - t₁)))

end UL
