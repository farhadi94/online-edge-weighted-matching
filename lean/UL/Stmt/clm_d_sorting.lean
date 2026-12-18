import Mathlib
import UL.Def.def_d_frozen_price
set_option autoImplicit false

namespace UL

namespace ClmDSorting

/-- Lower benchmark ratio `δ = 0.49` (Section 7.1, Appendix D). -/
noncomputable def delta : ℝ := (frozenDelta : ℝ)

/-- Upper selection probability cap `M = 0.66` (Section 7.1, Appendix D). -/
noncomputable def capM : ℝ := 66 / 100

/-- Total excess `A_c(d) = ∑ j, (d j - c)_+` above threshold `c`. -/
noncomputable def excess {ι : Type*} [Fintype ι] (d : ι → ℝ) (c : ℝ) : ℝ :=
  ∑ j : ι, max (d j - c) 0

/-- Dominant-vertex rule upper end: `1` for any vertex `i` with `d i ≥ M`, and `δ * d i`
otherwise (Section 7.4, p. 21). -/
noncomputable def dominantUpperEnd {n : ℕ} (d : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  if capM ≤ d i then 1 else delta * d i

/-- Fixed-box region specification `(h, H_minus, H, l, m, U, V, α, β)` (Section 8.2, p. 23). -/
structure FixedBoxRegion where
  h : ℚ
  H_minus : ℚ
  H : ℚ
  l : ℚ
  m : ℚ
  U : ℚ
  V : ℚ
  α : ℚ
  β : ℚ

/-- Validity of a fixed-box region specification (Section 8.2, p. 23). -/
def FixedBoxRegion.Valid (fb : FixedBoxRegion) : Prop :=
  0 < fb.h ∧ fb.h ≤ fb.H_minus ∧ fb.H_minus ≤ fb.H ∧
  0 ≤ fb.l ∧ fb.l ≤ fb.U ∧ fb.U ≤ 1 ∧
  0 ≤ fb.m ∧ fb.m ≤ fb.V ∧ fb.V ≤ 1 ∧
  0 ≤ fb.α ∧ 0 ≤ fb.β

/-- Membership of a small-probability profile `d` (`∀ i, d i ≤ M`) in fixed-box region `fb`
(eq. (15), p. 23). -/
def FixedBoxRegion.applies {n : ℕ} (fb : FixedBoxRegion) (d : Fin (n + 1) → ℝ) : Prop :=
  (∀ i, d i ≤ capM) ∧
  (fb.l : ℝ) ≤ excess d (fb.h : ℝ) ∧
  excess d (fb.h : ℝ) ≤ (fb.U : ℝ) ∧
  excess d (fb.H : ℝ) ≤ (fb.V : ℝ) ∧
  (0 < fb.β → (fb.m : ℝ) ≤ excess d (fb.H_minus : ℝ))

/-- Fixed-box price curve `B(t)` (eq. (16), p. 23). -/
noncomputable def FixedBoxRegion.curve (fb : FixedBoxRegion) (t : ℝ) : ℝ :=
  movingPriceEval ((fb.α : ℝ), (fb.β : ℝ))
    (movingPriceD (fb.h : ℝ) (fb.H_minus : ℝ) (fb.l : ℝ) (fb.m : ℝ) t) t

/-- Moving-threshold count region paired with a frozen grid box and rational affine `L`
(Section 8.3–8.4 and Appendix D, p. 41). -/
structure MovingBoxRegion where
  fam : FrozenFamily
  a0 : ℚ
  a1 : ℚ
  b0 : ℚ
  b1 : ℚ
  box : FrozenGridBox
  L : FrozenAffineL ℚ

/-- Validity of a moving-threshold box region (nonempty rectangle with positive affine
denominator in eq. (20)). -/
def MovingBoxRegion.Valid (mb : MovingBoxRegion) : Prop :=
  let tr := mb.fam.triple
  0 ≤ mb.a0 ∧ mb.a0 ≤ mb.a1 ∧ 0 ≤ mb.b0 ∧ mb.b0 ≤ mb.b1 ∧
  0 < (1 + tr.ν) * tr.g * mb.a0 + (1 - tr.g) * mb.b0

/-- Membership of a small-probability profile `d` (`∀ i, d i ≤ M`) in moving-threshold box
region `mb` (eqs. (18)–(19), Section 8.4 second-largest constraint, and frozen box `mb.box`). -/
def MovingBoxRegion.applies {n : ℕ} (mb : MovingBoxRegion) (d : Fin (n + 1) → ℝ) : Prop :=
  let tr := mb.fam.triple
  (∀ i, d i ≤ capM) ∧
  ∃ H U V : ℝ,
    0 < H ∧
    U = excess d ((tr.g : ℝ) * H) ∧
    V = excess d H ∧
    V + (tr.ν : ℝ) * U = (tr.wbar : ℝ) ∧
    mb.box.mem H U ∧
    (mb.a0 : ℝ) * ((tr.g : ℝ) * H) ≤ 1 - U ∧
    1 - U ≤ (mb.a1 : ℝ) * ((tr.g : ℝ) * H) ∧
    (mb.b0 : ℝ) * ((1 - (tr.g : ℝ)) * H) ≤ U - V ∧
    U - V ≤ (mb.b1 : ℝ) * ((1 - (tr.g : ℝ)) * H) ∧
    (mb.b0 < 2 → ∀ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ → H < d j₁ → d j₂ ≤ H)

/-- Frozen price curve `B̃(t)` for moving-threshold box region `mb` (Definition D.1, p. 41). -/
noncomputable def MovingBoxRegion.curve (mb : MovingBoxRegion) (t : ℝ) : ℝ :=
  frozenPriceCurve mb.fam.triple mb.box mb.L.toReal.eval t

/-- A region rule for profiles with `∀ i, d i ≤ M`: either a fixed box or a frozen moving-threshold
box. -/
inductive RegionRule
  | fixed (fb : FixedBoxRegion)
  | moving (mb : MovingBoxRegion)

def RegionRule.Valid : RegionRule → Prop
  | .fixed fb => fb.Valid
  | .moving mb => mb.Valid

def RegionRule.applies {n : ℕ} : RegionRule → (Fin (n + 1) → ℝ) → Prop
  | .fixed fb, d => fb.applies d
  | .moving mb, d => mb.applies d

noncomputable def RegionRule.curve : RegionRule → ℝ → ℝ
  | .fixed fb, t => fb.curve t
  | .moving mb, t => mb.curve t

/-- A finite collection of region rules covering `{d ∈ Δ | ∀ i, d i ≤ M}` and supplying valid
upper offers on each region. -/
def ValidRegionCollection (rules : List RegionRule) : Prop :=
  (∀ r ∈ rules, r.Valid) ∧
  (∀ (n : ℕ) (d : Fin (n + 1) → ℝ), d ∈ stdSimplex ℝ (Fin (n + 1)) →
    (∀ i, d i ≤ capM) → ∃ r ∈ rules, r.applies d) ∧
  (∀ (n : ℕ) (d : Fin (n + 1) → ℝ), d ∈ stdSimplex ℝ (Fin (n + 1)) →
    ∀ r ∈ rules, r.applies d →
      (∀ i, delta * d i ≤ r.curve (d i) ∧ r.curve (d i) ≤ d i / capM) ∧
      1 ≤ ∑ i, r.curve (d i))

/-- All upper ends offered to vertex `i` at profile `d` by applicable rules (the dominant-vertex
rule if `∃ j, M ≤ d j`, and any region rule in `rules` that applies to `d`). -/
noncomputable def offeredUpperEnds {n : ℕ} (rules : List RegionRule)
    (d : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : Set ℝ :=
  { y : ℝ | ((∃ j, capM ≤ d j) ∧ y = dominantUpperEnd d i) ∨
            (∃ r ∈ rules, r.applies d ∧ y = r.curve (d i)) }

/-- The upper endpoint `u_i(d)` of the affordable interval `[δ d_i, u_i(d)]` (Section 7.5, p. 22;
Appendix D, p. 42). -/
noncomputable def upperEnd {n : ℕ} (rules : List RegionRule)
    (d : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  sSup (offeredUpperEnds rules d i)

end ClmDSorting

/-- Claim D.2 (paper p.42). Exactly the paper's statement, as a Prop. -/
def S_clm_d_sorting : Prop :=
  -- 1. General sorting principle for any Lemma-7.2 upper-end system whose endpoints are ordered
  --    like `d_i` and invariant under vertex relabeling.
  (∀ (n : ℕ) (δ M : ℝ),
    0 ≤ δ → δ ≤ 1 → 0 < M →
    ∀ (u : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
      (∀ d ∈ stdSimplex ℝ (Fin (n + 1)), ∀ i, δ * d i ≤ u d i) →
      (∀ d ∈ stdSimplex ℝ (Fin (n + 1)), ∀ i, M * u d i ≤ d i) →
      (∀ d ∈ stdSimplex ℝ (Fin (n + 1)), 1 ≤ ∑ i, u d i) →
      IsClosed {r : stdSimplex ℝ (Fin (n + 1)) × stdSimplex ℝ (Fin (n + 1)) |
        ∀ i, δ * (r.1 : Fin (n + 1) → ℝ) i ≤ (r.2 : Fin (n + 1) → ℝ) i ∧
          (r.2 : Fin (n + 1) → ℝ) i ≤ u (r.1 : Fin (n + 1) → ℝ) i} →
      (∀ d ∈ stdSimplex ℝ (Fin (n + 1)), ∀ a b : Fin (n + 1), d a ≤ d b → u d a ≤ u d b) →
      (∀ d ∈ stdSimplex ℝ (Fin (n + 1)), ∀ σ : Equiv.Perm (Fin (n + 1)), ∀ i : Fin (n + 1),
        u (d ∘ σ) i = u d (σ i)) →
      ∀ p ∈ stdSimplex ℝ (Fin (n + 1)), Antitone p →
        ∃ d ∈ stdSimplex ℝ (Fin (n + 1)), Antitone d ∧
          ∀ i : Fin (n + 1), δ * d i ≤ p i ∧ p i ≤ u d i) ∧
  -- 2. Application to the intervals `[δ d_i, u_i(d)]` built from the dominant-vertex rule and any
  --    valid finite collection of frozen moving-threshold and fixed-box region rules.
  (∀ (rules : List ClmDSorting.RegionRule),
    ClmDSorting.ValidRegionCollection rules →
    ∀ (n : ℕ) (p : Fin (n + 1) → ℝ),
      p ∈ stdSimplex ℝ (Fin (n + 1)) →
      Antitone p →
      ∃ d ∈ stdSimplex ℝ (Fin (n + 1)), Antitone d ∧
        ∀ i : Fin (n + 1),
          ClmDSorting.delta * d i ≤ p i ∧ p i ≤ ClmDSorting.upperEnd rules d i)

end UL
