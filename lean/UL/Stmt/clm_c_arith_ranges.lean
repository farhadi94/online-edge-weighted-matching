import Mathlib
import UL.Def.def_c_int_widths
import UL.Def.def_c_pos_mass
set_option autoImplicit false

namespace UL

namespace ClmCArithRanges

/-- Mesh size `N = 20` (Definition 4.1, p. 13). -/
def meshN : ℕ := 20

/-- Score denominator `D = 2 ^ 44` (Appendix C, p. 40). -/
def scoreD : ℤ := 2 ^ 44

/-- Scaled selection cap `M_E = 66 * 10 ^ 6` (`M = 0.66` in units of `1 / E`). -/
def scaledM : ℕ := 66 * 10 ^ 6

/-- Scaled lower ratio `low_E = 49 * 10 ^ 6` (`δ = 0.49` in units of `1 / E`). -/
def scaledLow : ℕ := 49 * 10 ^ 6

/-- Signed 64-bit integer range `[-(2 ^ 63), 2 ^ 63 - 1]`. -/
def fitsInt64 (z : ℤ) : Prop :=
  -(2 ^ 63 : ℤ) ≤ z ∧ z ≤ 2 ^ 63 - 1

/-- Signed 128-bit integer range `[-(2 ^ 127), 2 ^ 127 - 1]`. -/
def fitsInt128 (z : ℤ) : Prop :=
  -(2 ^ 127 : ℤ) ≤ z ∧ z ≤ 2 ^ 127 - 1

/-- Numerator for rounding the bit-flip probability in units of `1 / D`
(`tilt * D * T * mass` in `marked.cpp`, where `tilt = 100 * c ≤ 400`, `T = E * t ≤ E`,
and `mass ≤ K * (E - T)`). -/
def flipProbNumerator (tilt T mass : ℕ) : ℕ :=
  tilt * 2 ^ 44 * T * mass

/-- Fixed-box unscaled price value `b` in units of `1 / E^3` before multiplying by `P`
(`Box::p` in `marked.cpp`). -/
def fixedBoxPriceB (t h Hlo l m al be : ℕ) : ℤ :=
  let E : ℤ := (encE : ℤ)
  max
    ((t : ℤ) * E ^ 2 +
      (al : ℤ) * (max 0 ((t : ℤ) - (h : ℤ)) * E - (l : ℤ) * (t : ℤ)) +
      (be : ℤ) * (max 0 ((t : ℤ) - (Hlo : ℤ)) * E - (m : ℤ) * (t : ℤ)))
    ((t : ℤ) * (scaledLow : ℤ) * E)

/-- First weighted marked branch index `9 * (xHat * j + A)` (Claim C.8, pp. 40–41). -/
def markedBranchIndex1 (xHat tHat j eta9 : ℕ) : ℕ :=
  let base := 9 * min (tHat * j) (xHat * (meshN - j))
  let a9 := if eta9 = 0 then base else min base (eta9 * xHat * j)
  9 * xHat * j + a9

/-- Second weighted marked branch index `9 * ((E * K - xHat) * j + tHat * (N - j))`
(Claim C.8, pp. 40–41). -/
def markedBranchIndex0 (K xHat tHat j : ℕ) : ℕ :=
  9 * ((encE * K - xHat) * j + tHat * (meshN - j))

/-- A single `Dual::support` update `(aInc, bInc, cInc)` on a hull value array
`v : Fin (meshN + 1) → ℤ`: either an interior minimizer `m`, or a supporting segment `(i, p)`
with `i < p ≤ meshN` placed on `b` (`right = true`) or `c` (`right = false`). -/
inductive SupportStep (v : Fin (meshN + 1) → ℤ) where
  | interior (m : Fin (meshN + 1)) : SupportStep v
  | segment (right : Bool) (i p : ℕ) (hi : i < p) (hp : p ≤ meshN) : SupportStep v

/-- Increment `(aInc, bInc, cInc)` produced by a `SupportStep` (`marked.cpp` lines 320–355). -/
def supportStepInc {v : Fin (meshN + 1) → ℤ} : SupportStep v → ℤ × ℤ × ℤ
  | .interior m => (v m, 0, 0)
  | .segment right i p hi hp =>
    let aInc : ℤ :=
      ((p : ℤ) * v ⟨i, by omega⟩ - (i : ℤ) * v ⟨p, by omega⟩) / ((p : ℤ) - (i : ℤ))
    let slopeInc : ℤ :=
      ((meshN : ℤ) * (v ⟨p, by omega⟩ - v ⟨i, by omega⟩)) / ((p : ℤ) - (i : ℤ))
    if right then (aInc, slopeInc, 0) else (aInc, 0, slopeInc)

/-- Evaluate `Dual::value(l, u) = a + ⌊b * l / D⌋ + ⌊c * u / D⌋` (`marked.cpp` line 356). -/
def dualEval (d : ℤ × ℤ × ℤ) (l u : ℤ) : ℤ :=
  d.1 + (d.2.1 * l) / scoreD + (d.2.2 * u) / scoreD

end ClmCArithRanges

/-- Claim C.11 (paper p.41). Exactly the paper's statement, as a Prop. -/
def S_clm_c_arith_ranges : Prop :=
  ∀ (K n' : ℕ), K ≤ 6 * 10 ^ 6 → n' < 370 →
    -- (1) Bit-flip probability rounding numerator
    (∀ (tilt T mass : ℕ), tilt ≤ 400 → T ≤ encE → mass ≤ K * (encE - T) →
      ClmCArithRanges.flipProbNumerator tilt T mass ≤ 400 * 2 ^ 44 * K * encE ^ 2 / 4 ∧
      ((400 * 2 ^ 44 * K * encE ^ 2 / 4 : ℕ) : ℝ) < (106 / 100 : ℝ) * (10 : ℝ) ^ 38 ∧
      ((106 / 100 : ℝ) * (10 : ℝ) ^ 38) < ((2 ^ 127 - 1 : ℕ) : ℝ) ∧
      ClmCArithRanges.fitsInt128 (ClmCArithRanges.flipProbNumerator tilt T mass : ℤ)) ∧
    -- (2) Fixed-box price numerator
    (∀ (t h Hlo l m al be : ℕ),
      t ≤ ClmCArithRanges.scaledM → l ≤ encE → m ≤ encE →
      al ≤ 3 * encE → be ≤ 3 * encE →
      let b := ClmCArithRanges.fixedBoxPriceB t h Hlo l m al be
      b * (ClmCArithRanges.scaledM : ℤ) ≤ (t : ℤ) * (encE : ℤ) ^ 3 →
      0 ≤ b * (encP : ℤ) ∧
      b * (encP : ℤ) ≤ (encP : ℤ) * (encE : ℤ) ^ 3 ∧
      (encP : ℤ) * (encE : ℤ) ^ 3 = 10 ^ 36 ∧
      ClmCArithRanges.fitsInt128 (b * (encP : ℤ))) ∧
    -- (3) Weighted marked branch indices
    (∀ (xHat tHat j eta9 : ℕ),
      xHat + tHat ≤ encE * K → j ≤ ClmCArithRanges.meshN →
      ClmCArithRanges.markedBranchIndex1 xHat tHat j eta9 ≤ 9 * ClmCArithRanges.meshN * encE * K ∧
      ClmCArithRanges.markedBranchIndex0 K xHat tHat j ≤ 9 * ClmCArithRanges.meshN * encE * K ∧
      ((9 * ClmCArithRanges.meshN * encE * K : ℕ) : ℝ) ≤ (108 / 100 : ℝ) * (10 : ℝ) ^ 17 ∧
      ClmCArithRanges.fitsInt64 (ClmCArithRanges.markedBranchIndex1 xHat tHat j eta9 : ℤ) ∧
      ClmCArithRanges.fitsInt64 (ClmCArithRanges.markedBranchIndex0 K xHat tHat j : ℤ)) ∧
    -- (4) Probability products, exposure interpolation products, and order-weighted sums
    ((∀ (p₁ p₂ : ℕ), p₁ ≤ W0 → p₂ ≤ W0 →
        p₁ * p₂ ≤ W0 ^ 2 ∧ ClmCArithRanges.fitsInt128 (p₁ * p₂ : ℤ)) ∧
     (∀ (p₁ j : ℕ), p₁ ≤ W0 → j ≤ n' + 1 → p₁ * j ≤ W0 ^ 2) ∧
     (∀ (x y r s : ℕ), x ≤ 10 ^ 9 → y ≤ 10 ^ 9 →
        r ≤ 5 * 1024 * encE → s ≤ 5 * 1024 * encE →
        (x * r + y * s) * 2 ^ 44 ≤ 2 * 10 ^ 34 ∧
        ClmCArithRanges.fitsInt128 (((x * r + y * s) * 2 ^ 44 : ℕ) : ℤ)) ∧
     (∀ (m : ℕ) (wt : Fin m → ℕ) (val : Fin m → ℤ),
        (∑ a : Fin m, wt a) ≤ W0 →
        (∀ a : Fin m, |val a| ≤ 32 * ClmCArithRanges.scoreD) →
        |∑ a : Fin m, (wt a : ℤ) * val a| ≤ 100 * ClmCArithRanges.scoreD * (W0 : ℤ) ∧
        ClmCArithRanges.fitsInt128 (∑ a : Fin m, (wt a : ℤ) * val a))) ∧
    -- (5) Score-unit bounds and 64-bit signed integer fit for hull operations
    ((∀ (Z₁ Z₂ Z₃ old₁ old₂ old₃ new₁ new₂ new₃ : ℤ),
        0 ≤ Z₁ → Z₁ ≤ ClmCArithRanges.scoreD →
        0 ≤ Z₂ → Z₂ ≤ ClmCArithRanges.scoreD →
        0 ≤ Z₃ → Z₃ ≤ ClmCArithRanges.scoreD →
        -1 ≤ old₁ → old₁ ≤ ClmCArithRanges.scoreD + 1 →
        -1 ≤ old₂ → old₂ ≤ ClmCArithRanges.scoreD + 1 →
        -1 ≤ old₃ → old₃ ≤ ClmCArithRanges.scoreD + 1 →
        0 ≤ new₁ → new₁ ≤ ClmCArithRanges.scoreD + 1 →
        0 ≤ new₂ → new₂ ≤ ClmCArithRanges.scoreD + 1 →
        0 ≤ new₃ → new₃ ≤ ClmCArithRanges.scoreD + 1 →
        |(Z₁ + old₁ - new₁) + (Z₂ + old₂ - new₂) + (Z₃ + old₃ - new₃)| ≤
          6 * ClmCArithRanges.scoreD + 6) ∧
     (∀ (s₁ s₂ s₃ t₁ t₂ t₃ tax₁ tax₂ tax₃ fee₁ fee₂ fee₃ F₁ F₂ F₃ : ℤ),
        0 ≤ s₁ → s₁ ≤ ClmCArithRanges.scoreD →
        0 ≤ s₂ → s₂ ≤ ClmCArithRanges.scoreD →
        0 ≤ s₃ → s₃ ≤ ClmCArithRanges.scoreD →
        0 ≤ t₁ → t₁ ≤ (encE : ℤ) →
        0 ≤ t₂ → t₂ ≤ (encE : ℤ) →
        0 ≤ t₃ → t₃ ≤ (encE : ℤ) →
        0 ≤ tax₁ → tax₁ ≤ ClmCArithRanges.scoreD →
        0 ≤ tax₂ → tax₂ ≤ ClmCArithRanges.scoreD →
        0 ≤ tax₃ → tax₃ ≤ ClmCArithRanges.scoreD →
        0 ≤ fee₁ → fee₁ ≤ ClmCArithRanges.scoreD →
        0 ≤ fee₂ → fee₂ ≤ ClmCArithRanges.scoreD →
        0 ≤ fee₃ → fee₃ ≤ ClmCArithRanges.scoreD →
        0 ≤ F₁ → F₁ ≤ ClmCArithRanges.scoreD →
        0 ≤ F₂ → F₂ ≤ ClmCArithRanges.scoreD →
        0 ≤ F₃ → F₃ ≤ ClmCArithRanges.scoreD →
        |((s₁ * t₁) / (encE : ℤ) - tax₁ - fee₁) +
          ((s₂ * t₂) / (encE : ℤ) - tax₂ - fee₂) +
          ((s₃ * t₃) / (encE : ℤ) - tax₃ - fee₃)| ≤ 7 * ClmCArithRanges.scoreD ∧
        |(s₁ - F₁ - tax₁) + (s₂ - F₂ - tax₂) + (s₃ - F₃ - tax₃)| ≤ 7 * ClmCArithRanges.scoreD) ∧
     (∀ (hh gg : Fin (ClmCArithRanges.meshN + 1) → ℤ),
        (∀ k, |hh k| ≤ 32 * ClmCArithRanges.scoreD) →
        (∀ k, |gg k| ≤ 32 * ClmCArithRanges.scoreD) →
        (∀ (i p k : ℕ) (hi : i < p) (hp : p < k) (hk : k ≤ ClmCArithRanges.meshN),
          ClmCArithRanges.fitsInt64
            ((hh ⟨p, by omega⟩ - hh ⟨i, by omega⟩) * ((k : ℤ) - (p : ℤ))) ∧
          ClmCArithRanges.fitsInt64
            ((hh ⟨k, by omega⟩ - hh ⟨p, by omega⟩) * ((p : ℤ) - (i : ℤ)))) ∧
        (∀ (i p : ℕ) (hi : i < p) (hp : p ≤ ClmCArithRanges.meshN),
          ClmCArithRanges.fitsInt64
            ((p : ℤ) * hh ⟨i, by omega⟩ - (i : ℤ) * hh ⟨p, by omega⟩) ∧
          ClmCArithRanges.fitsInt64
            ((ClmCArithRanges.meshN : ℤ) * (hh ⟨p, by omega⟩ - hh ⟨i, by omega⟩))) ∧
        (∀ (sh : Fin 4 → ClmCArithRanges.SupportStep hh)
           (sg : Fin 4 → ClmCArithRanges.SupportStep gg)
           (l u : Fin 4 → ℤ),
          (∀ m, 0 ≤ l m ∧ l m ≤ ClmCArithRanges.scoreD) →
          (∀ m, 0 ≤ u m ∧ u m ≤ ClmCArithRanges.scoreD) →
          let dual : Fin 4 → ℤ × ℤ × ℤ := fun m =>
            let d1 := ClmCArithRanges.supportStepInc (sh m)
            let d2 := ClmCArithRanges.supportStepInc (sg m)
            (d1.1 + d2.1, d1.2.1 + d2.2.1, d1.2.2 + d2.2.2)
          (∀ m, ClmCArithRanges.fitsInt64 (dual m).1 ∧
            ClmCArithRanges.fitsInt64 (dual m).2.1 ∧
            ClmCArithRanges.fitsInt64 (dual m).2.2 ∧
            ClmCArithRanges.fitsInt64 (ClmCArithRanges.dualEval (dual m) (l m) (u m))) ∧
          ClmCArithRanges.fitsInt64
            (∑ m : Fin 4, ClmCArithRanges.dualEval (dual m) (l m) (u m)))))

end UL
