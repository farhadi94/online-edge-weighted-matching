import UL.Stmt.rem_5_5
set_option autoImplicit false

namespace UL

namespace Proof_rem_5_5_Race2

/-- The affine map `(b, s) ↦ c₀ + c₁ * b + c₂ * s` on `ℝ × ℝ`. -/
noncomputable def affinePair (c₀ c₁ c₂ : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] ℝ where
  toFun p := c₀ + c₁ * p.1 + c₂ * p.2
  linear := c₁ • LinearMap.fst ℝ ℝ ℝ + c₂ • LinearMap.snd ℝ ℝ ℝ
  map_vadd' p v := by
    simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
    ring

@[simp]
lemma affinePair_apply (c₀ c₁ c₂ b s : ℝ) :
    affinePair c₀ c₁ c₂ (b, s) = c₀ + c₁ * b + c₂ * s := rfl

/-- For fixed control, exposure, old-cost and posterior-cost expectations, and rival `B`,
`testValueFromExpWithGamma` is affine in `(b, s)`. -/
lemma testValueFromExpWithGamma_isAffine (γ : ℝ) (T : CostTable) {Rival : Type*}
    (rivals : Finset Rival) (hr : rivals.Nonempty)
    (q X t σ expGain : ℝ) (expOldCost expNewCost : Rival → ℝ) (B : Rival) :
    ∃ f : (ℝ × ℝ) →ᵃ[ℝ] ℝ,
      ∀ b s : ℝ,
        testValueFromExpWithGamma γ T rivals hr q X t b s σ expGain expOldCost expNewCost B =
          f (b, s) := by
  let old := rivals.sup' hr expOldCost - T.evalBaseline q * X
  let newB := expNewCost B - T.evalBaseline (exposureUpdate q t σ) * indepCoverageUpdate X t σ
  refine ⟨affinePair (σ * expGain) (old - σ * γ) (old - newB), fun b s => ?_⟩
  unfold testValueFromExpWithGamma
  dsimp only [affinePair_apply, old, newB]
  ring

/-- The valid benchmark domain `{(b, s) | 0 ≤ b ≤ 1 ∧ 0 ≤ s ≤ 1 - b}` is convex. -/
lemma convex_validBenchmarkCoeffs :
    Convex ℝ { p : ℝ × ℝ | ValidBenchmarkCoeffs p.1 p.2 } := by
  intro p hp q hq a c ha hc hac
  rcases hp with ⟨hp1, hp2, hp3, hp4⟩
  rcases hq with ⟨hq1, hq2, hq3, hq4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 0 ≤ a * p.1 + c * q.1
    nlinarith
  · change a * p.1 + c * q.1 ≤ 1
    nlinarith
  · change 0 ≤ a * p.2 + c * q.2
    nlinarith
  · change a * p.2 + c * q.2 ≤ 1 - (a * p.1 + c * q.1)
    nlinarith

/-- Any superlevel set `{p : ℝ × ℝ | 0 ≤ f p}` of an affine map `f : (ℝ × ℝ) →ᵃ[ℝ] ℝ` is convex. -/
lemma convex_affine_nonneg (f : (ℝ × ℝ) →ᵃ[ℝ] ℝ) :
    Convex ℝ { p : ℝ × ℝ | 0 ≤ f p } := by
  simpa [Set.preimage, Set.mem_Ici] using (convex_Ici (0 : ℝ)).affine_preimage f

/-- If a predicate `P : ℝ × ℝ → Prop` is `∀ B ∈ rivals, 0 ≤ val B p.1 p.2` where each `val B` is
affine in `(b, s)`, then `{p | P p}` is convex. -/
lemma convex_forall_nonneg_of_affine {Rival : Type*} (rivals : Finset Rival)
    (val : ℝ → ℝ → Rival → ℝ)
    (haff : ∀ B ∈ rivals, ∃ f : (ℝ × ℝ) →ᵃ[ℝ] ℝ, ∀ b s : ℝ, val b s B = f (b, s)) :
    Convex ℝ { p : ℝ × ℝ | ∀ B ∈ rivals, 0 ≤ val p.1 p.2 B } := by
  intro p hp q hq a c ha hc hac B hB
  rcases haff B hB with ⟨f, hf⟩
  have hconv := convex_affine_nonneg f
  have hp' : 0 ≤ f p := by
    have := hf p.1 p.2
    rw [← this]
    exact hp B hB
  have hq' : 0 ≤ f q := by
    have := hf q.1 q.2
    rw [← this]
    exact hq B hB
  have hmem : 0 ≤ f (a • p + c • q) := hconv hp' hq' ha hc hac
  change 0 ≤ val (a • p + c • q).1 (a • p + c • q).2 B
  rw [hf (a • p + c • q).1 (a • p + c • q).2]
  exact hmem

/-- Standard convexity consequences for a passing set `P : ℝ → ℝ → Prop`:
convex intersection with `ValidBenchmarkCoeffs`, segment closure, and endpoint reduction
to `s ∈ {0, 1 - b}` for every `b ∈ [0, 1]`. -/
lemma convex_passing_bundle (P : ℝ → ℝ → Prop)
    (hconv : Convex ℝ { p : ℝ × ℝ | P p.1 p.2 }) :
    Convex ℝ { p : ℝ × ℝ | ValidBenchmarkCoeffs p.1 p.2 ∧ P p.1 p.2 } ∧
    (∀ b₀ s₀ b₁ s₁ : ℝ, P b₀ s₀ → P b₁ s₁ →
      ∀ p ∈ segment ℝ (b₀, s₀) (b₁, s₁), P p.1 p.2) ∧
    (∀ b s : ℝ, ValidBenchmarkCoeffs b s →
      (∀ u ∈ ({0, 1 - b} : Set ℝ), P b u) → P b s) := by
  refine ⟨convex_validBenchmarkCoeffs.inter hconv, ?_, ?_⟩
  · intro b₀ s₀ b₁ s₁ h₀ h₁ p hp
    exact hconv.segment_subset h₀ h₁ hp
  · intro b s hbs hu
    have h0 : (b, (0 : ℝ)) ∈ { p : ℝ × ℝ | P p.1 p.2 } := hu 0 (by simp)
    have h1 : (b, 1 - b) ∈ { p : ℝ × ℝ | P p.1 p.2 } := hu (1 - b) (by simp)
    rcases hbs with ⟨_, hb1, hs0, hs1⟩
    by_cases hbeq : b = 1
    · have hs : s = 0 := by linarith
      simpa [hs] using h0
    · have hpos : 0 < 1 - b := by
        have hlt : b < 1 := lt_of_le_of_ne hb1 hbeq
        linarith
      let θ : ℝ := s / (1 - b)
      have hθ0 : 0 ≤ θ := div_nonneg hs0 hpos.le
      have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr hs1
      have hcomb : (1 - θ) • (b, (0 : ℝ)) + θ • (b, 1 - b) = (b, s) := by
        ext
        · change (1 - θ) * b + θ * b = b
          ring
        · change (1 - θ) * 0 + θ * (1 - b) = s
          simp only [mul_zero, zero_add, θ]
          exact div_mul_cancel₀ s hpos.ne'
      have hmem : (1 - θ) • (b, (0 : ℝ)) + θ • (b, 1 - b) ∈ { p : ℝ × ℝ | P p.1 p.2 } :=
        hconv h0 h1 (sub_nonneg.mpr hθ1) hθ0 (by ring)
      rw [hcomb] at hmem
      exact hmem

end Proof_rem_5_5_Race2

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_rem_5_5 : S_rem_5_5 := by
  intro γ T
  refine ⟨?_, ?_⟩
  · -- Actual test at a fixed level `w` (used in Lemma 6.2)
    intro n st q X i w d Z σ
    have haff : ∀ B ∈ rivalsOf i, ∃ f : (ℝ × ℝ) →ᵃ[ℝ] ℝ,
        ∀ b s : ℝ, stateTestValueWithGamma γ T st q X i w d Z b s σ B = f (b, s) := by
      intro B _
      exact Proof_rem_5_5_Race2.testValueFromExpWithGamma_isAffine γ T (rivalsOf i)
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
        q X (d i) σ
        (stateExpectedGain st i w Z)
        (fun A => rivalExpectedCost T st q i w A)
        (fun rival => statePosteriorExpectedCost T st q i w d Z σ rival)
        B
    have hconv : Convex ℝ { p : ℝ × ℝ | stateTestPassesWithGamma γ T st q X i w d Z p.1 p.2 σ } :=
      Proof_rem_5_5_Race2.convex_forall_nonneg_of_affine (rivalsOf i)
        (fun b s B => stateTestValueWithGamma γ T st q X i w d Z b s σ B) haff
    have hbundle := Proof_rem_5_5_Race2.convex_passing_bundle
      (fun b s => stateTestPassesWithGamma γ T st q X i w d Z b s σ) hconv
    exact ⟨haff, hconv, hbundle.1, hbundle.2.1, hbundle.2.2⟩
  · -- Fixed old laws and mesh tests allowed in Definition 5.7 (used in Sections 7 and 8)
    intro V _ _ i d Z σ
    have hlaw : ∀ (q X : ℝ) (ν : PermanentOrder (WithPhantom V) → MeasureTheory.Measure ℝ),
        (∀ B ∈ rivalsOf i, ∃ f : (ℝ × ℝ) →ᵃ[ℝ] ℝ,
          ∀ b s : ℝ, lawTestValueWithGamma γ T i d Z q X ν b s σ B = f (b, s)) ∧
        Convex ℝ { p : ℝ × ℝ | lawTestPassesWithGamma γ T i d Z q X ν p.1 p.2 σ } ∧
        Convex ℝ { p : ℝ × ℝ |
          ValidBenchmarkCoeffs p.1 p.2 ∧
          lawTestPassesWithGamma γ T i d Z q X ν p.1 p.2 σ } ∧
        (∀ b₀ s₀ b₁ s₁ : ℝ,
          lawTestPassesWithGamma γ T i d Z q X ν b₀ s₀ σ →
          lawTestPassesWithGamma γ T i d Z q X ν b₁ s₁ σ →
          ∀ p ∈ segment ℝ (b₀, s₀) (b₁, s₁),
            lawTestPassesWithGamma γ T i d Z q X ν p.1 p.2 σ) ∧
        (∀ b s : ℝ, ValidBenchmarkCoeffs b s →
          (∀ u ∈ ({0, 1 - b} : Set ℝ),
            lawTestPassesWithGamma γ T i d Z q X ν b u σ) →
          lawTestPassesWithGamma γ T i d Z q X ν b s σ) := by
      intro q X ν
      have haff : ∀ B ∈ rivalsOf i, ∃ f : (ℝ × ℝ) →ᵃ[ℝ] ℝ,
          ∀ b s : ℝ, lawTestValueWithGamma γ T i d Z q X ν b s σ B = f (b, s) := by
        intro B _
        exact Proof_rem_5_5_Race2.testValueFromExpWithGamma_isAffine γ T (rivalsOf i)
          ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
          q X (d i) σ
          (lawExpectedGain Z ν)
          (fun A => lawRivalExpectedCost T q i ν A)
          (fun rival => lawPosteriorExpectedCost T q i d Z ν σ rival)
          B
      have hconv : Convex ℝ { p : ℝ × ℝ | lawTestPassesWithGamma γ T i d Z q X ν p.1 p.2 σ } :=
        Proof_rem_5_5_Race2.convex_forall_nonneg_of_affine (rivalsOf i)
          (fun b s B => lawTestValueWithGamma γ T i d Z q X ν b s σ B) haff
      have hbundle := Proof_rem_5_5_Race2.convex_passing_bundle
        (fun b s => lawTestPassesWithGamma γ T i d Z q X ν b s σ) hconv
      exact ⟨haff, hconv, hbundle.1, hbundle.2.1, hbundle.2.2⟩
    have hmeshConv : Convex ℝ { p : ℝ × ℝ | meshTestPassesWithGamma γ T i d Z p.1 p.2 σ } := by
      intro p hp q' hq' a c ha hc hac q hq X hX ν hν
      exact (hlaw q X ν).2.1 (hp q hq X hX ν hν) (hq' q hq X hX ν hν) ha hc hac
    have hmeshBundle := Proof_rem_5_5_Race2.convex_passing_bundle
      (fun b s => meshTestPassesWithGamma γ T i d Z b s σ) hmeshConv
    exact ⟨hlaw, hmeshConv, hmeshBundle.1, hmeshBundle.2.1, hmeshBundle.2.2⟩

end UL
