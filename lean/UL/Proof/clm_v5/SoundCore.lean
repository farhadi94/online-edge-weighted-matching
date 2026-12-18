import UL.Proof.clm_v5.SoundSpec
set_option autoImplicit false

/-!
# The per-law conclusion of the (V5) soundness proof

`CoreConclusion γ L` is what `LawCert γ paperCostTable L` (plus `L.WellFormed`) yields
(theorem `coreConclusion_of_lawCert` in `SoundCell.lean`): for every selection probability
`t ∈ [lo, hi]`, `t > 0`, every number `m` of rival vertices and every injective placement
`ι : Fin L.n → Fin m` of the law's listed rivals (all other vertices have width zero), the marked
continuation test with allowance `f t (1 - X)` passes on the mesh at target `γ`, with price the
law's chord `p(t)` and control `Z_η`.

`SoundAux.lean` and `SoundBox.lean` turn `CoreConclusion` into `auxSegPasses` and
`fixedBoxPasses`.
-/

namespace UL.Proof_clm_v5

open UL

/-- The selection profile on `Option (Fin m)` (tested vertex `none` with weight `t`) obtained
by placing the law's `j`-th rival (width `L.widthAt j t`) at vertex `some (ι j)`; every other
vertex has width `0`.  (For injective `ι` the sum has at most one nonzero term.) -/
noncomputable def lawProfile (L : LawQ) (m : ℕ) (ι : Fin L.n → Fin m) (t : ℝ) :
    Option (Fin m) → ℝ
  | none => t
  | some v => ∑ j : Fin L.n, if ι j = v then L.widthAt j t else 0

/-- The conclusion of the soundness of one law at target `γ`: the marked continuation test with
allowance `f t (1 - X)` (eq. (23); `f = 0` for fixed boxes) passes on the mesh for every
`t ∈ [lo, hi]` with `t > 0` and every injective placement of the listed rivals. -/
def CoreConclusion (γ : ℝ) (L : LawQ) : Prop :=
  ∀ t : ℝ, (L.lo : ℝ) ≤ t → t ≤ (L.hi : ℝ) → 0 < t →
    ∀ (m : ℕ) (ι : Fin L.n → Fin m), Function.Injective ι →
      meshTestPassesWithSurplusWithGamma γ paperCostTable (none : Option (Fin m))
        (lawProfile L m ι t)
        (fun π => smoothedControl t (alg1PredMass (lawProfile L m ι t) π none) (L.eta : ℝ))
        (L.price t) (1 - L.price t) 1 (fun X => (L.fee : ℝ) * t * (1 - X))

end UL.Proof_clm_v5

namespace UL.Proof_clm_v5

open UL MeasureTheory

/-- The test value is antitone in the target `γ` when `σ b ≥ 0`. -/
theorem lawTestValueWithGamma_anti {V : Type*} [Fintype V] [DecidableEq V]
    {γ γ' : ℝ} (hγ : γ ≤ γ') (T : CostTable) (i : V) (d : V → ℝ)
    (Z : PermanentOrder V → ℝ → ℝ) (q X : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ)
    {b s σ : ℝ} (hσ : 0 ≤ σ) (hb : 0 ≤ b) (B : WithPhantom V) :
    lawTestValueWithGamma γ' T i d Z q X ν b s σ B ≤
      lawTestValueWithGamma γ T i d Z q X ν b s σ B := by
  unfold lawTestValueWithGamma testValueFromExpWithGamma
  have : σ * (γ * b) ≤ σ * (γ' * b) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ hb) hσ
  simp only
  nlinarith

/-- Passing on the mesh with surplus at a larger target implies passing at a smaller target. -/
theorem meshTestPassesWithSurplusWithGamma_anti {V : Type*} [Fintype V] [DecidableEq V]
    {γ γ' : ℝ} (hγ : γ ≤ γ') (T : CostTable) (i : V) (d : V → ℝ)
    (Z : PermanentOrder V → ℝ → ℝ) {b s σ : ℝ} (hσ : 0 ≤ σ) (hb : 0 ≤ b)
    (surplus : ℝ → ℝ)
    (h : meshTestPassesWithSurplusWithGamma γ' T i d Z b s σ surplus) :
    meshTestPassesWithSurplusWithGamma γ T i d Z b s σ surplus := by
  intro q hq X hX ν hν B hB
  exact (h q hq X hX ν hν B hB).trans
    (lawTestValueWithGamma_anti hγ T i d Z q X ν hσ hb B)

/-- Passing with surplus `0` is passing (Definition 5.7). -/
theorem meshTestPassesWithGamma_of_surplus_zero {V : Type*} [Fintype V] [DecidableEq V]
    {γ : ℝ} (T : CostTable) (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ) {b s σ : ℝ}
    (h : meshTestPassesWithSurplusWithGamma γ T i d Z b s σ (fun _ => 0)) :
    meshTestPassesWithGamma γ T i d Z b s σ := by
  intro q hq X hX ν hν B hB
  exact h q hq X hX ν hν B hB

/-- `targetGamma ≤ γ₀`. -/
theorem targetGamma_le_gammaChk : targetGamma ≤ gammaChk := by
  unfold targetGamma gammaChk targetGammaQ gammaChkQ
  norm_num

end UL.Proof_clm_v5
