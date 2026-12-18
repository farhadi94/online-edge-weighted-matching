import Mathlib
import UL.Def.def_5_2
import UL.Def.def_5_4
import UL.Def.def_5_7
set_option autoImplicit false

namespace UL

open MeasureTheory

namespace ClmA1TiltedOldRival

/-- Fixed-box tilting constant `c = 3.3` (Appendix A.1, p. 34). -/
noncomputable def fixedBoxTilt : ℝ := 33 / 10

/-- Convex interpolation `(1 - lam) * w₀ a + lam * w₁ a` of two real-valued weight functions. -/
def interpWeight {α : Type*} (w₀ w₁ : α → ℝ) (lam : ℝ) (a : α) : ℝ :=
  (1 - lam) * w₀ a + lam * w₁ a

/-- Probability weight of old rival `a` under the tilted choice at selection probability `t`,
tilting constant `c`, rival list `rivals` with widths `d` (summing to `1 - t`), and new rival `B`:
draws `a ∈ rivals` with weight `c * t * d a` (equaling `c * t * (1 - t) * (d a / (1 - t))`
when `t < 1` and `0` when `t = 1` or `t = 0`) and adds the remaining probability
`1 - c * t * (1 - t)` on `a = B` (Appendix A.1, p. 34). -/
noncomputable def tiltedWeight {Rival : Type*} [DecidableEq Rival]
    (rivals : Finset Rival) (d : Rival → ℝ) (t c : ℝ) (B a : Rival) : ℝ :=
  (if a ∈ rivals then c * t * d a else 0) + (if a = B then 1 - c * t * (1 - t) else 0)

/-- Proportional distribution on `rivals` with widths `d` summing to `1 - t > 0` (when `t < 1`)
(Appendix A.1, p. 34). -/
noncomputable def propRivalPMF {Rival : Type*} [Fintype Rival] [DecidableEq Rival]
    (rivals : Finset Rival) (d : Rival → ℝ) (t : ℝ)
    (ht1 : t < 1) (hd_nonneg : ∀ r ∈ rivals, 0 ≤ d r)
    (hd_sum : ∑ r ∈ rivals, d r = 1 - t) : PMF Rival :=
  PMF.ofFintype (fun a => ENNReal.ofReal (if a ∈ rivals then d a / (1 - t) else 0)) (by
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    have hnn : ∀ a : Rival, 0 ≤ (if a ∈ rivals then d a / (1 - t) else 0) := fun a => by
      split_ifs with ha
      · exact div_nonneg (hd_nonneg a ha) h1mt.le
      · exact le_rfl
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hnn a), ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun a => a ∈ rivals) = rivals := by ext a; simp
    rw [hfilt, ← Finset.sum_div, hd_sum, div_self h1mt.ne', ENNReal.ofReal_one])

/-- The tilted old-rival distribution as a `PMF Rival` (Appendix A.1, p. 34). -/
noncomputable def tiltedOldRivalPMF {Rival : Type*} [Fintype Rival] [DecidableEq Rival]
    (rivals : Finset Rival) (d : Rival → ℝ) (t c : ℝ) (B : Rival)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc4 : c ≤ 4)
    (hd_nonneg : ∀ r ∈ rivals, 0 ≤ d r)
    (hd_sum : ∑ r ∈ rivals, d r = 1 - t) : PMF Rival :=
  PMF.ofFintype (fun a => ENNReal.ofReal (tiltedWeight rivals d t c B a)) (by
    have hprob : c * t * (1 - t) ≤ 1 := by
      have hprod_le : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * t - 1)]
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
    have hnn : ∀ a : Rival, 0 ≤ tiltedWeight rivals d t c B a := fun a => by
      unfold tiltedWeight
      refine add_nonneg ?_ ?_
      · split_ifs with ha
        · exact mul_nonneg (mul_nonneg hc0 ht0) (hd_nonneg a ha)
        · exact le_rfl
      · split_ifs <;> linarith
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hnn a)]
    have hsum : ∑ a : Rival, tiltedWeight rivals d t c B a = 1 := by
      unfold tiltedWeight
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun a => a ∈ rivals) = rivals := by ext a; simp
      rw [hfilt, ← Finset.mul_sum, hd_sum]
      simp
    rw [hsum, ENNReal.ofReal_one])

/-- Convex interpolation `(1 - lam) * A₀ + lam * A₁` of two `PMF Rival` distributions
(Appendix A.1, p. 34). -/
noncomputable def interpPMF {Rival : Type*} (A₀ A₁ : PMF Rival) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : PMF Rival :=
  ⟨fun a => ENNReal.ofReal (1 - lam) * A₀ a + ENNReal.ofReal lam * A₁ a, by
    rw [ENNReal.summable.hasSum_iff, ENNReal.tsum_add, ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_left, A₀.tsum_coe, A₁.tsum_coe, mul_one, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0]
    simp⟩

end ClmA1TiltedOldRival

/-- Claim A.1.3 (paper p.34, eq. (29)). Exactly the paper's statement, as a Prop.

Conventions:
- Selection probabilities are stated for `t ∈ [0, 1]`, covering all `t ∈ (0, 1]` as well as the
  left segment endpoint `t = 0` (where `c * t * (1 - t) = 0` and the distribution reduces to `B`).
- The rival list is modeled by a `Finset Rival` of rival identities with nonnegative widths
  `d : Rival → ℝ` summing to `1 - t` (allowing duplicate widths and either `B ∈ rivals` or
  `B ∉ rivals`), and specialized to `rivalsOf i : Finset (WithPhantom V)` with
  `extendSelectionWithPhantom d` (Definition 5.2 / 5.4).
- Old-rival distributions are represented via `PMF` (and `tiltedWeight` / `interpWeight` in
  `stdSimplex`), and the cost table `F_{τ, e, q}(v)` is `CostTable.eval T τ e q v` (Definition 5.2).
- Exposure-dependent segment subdivision is stated both via general `(q, X, B)`-dependent
  (order- and law-independent) `PMF` certification of `meshTestPassesWithGamma` (Definition 5.7),
  via affine re-interpolation consistency of `interpPMF`, and directly for `(q, X, B)`-dependent
  subsegments `[lamA, lamB] ⊆ [0, 1]` using the interpolated endpoint-tilted distributions. -/
def S_clm_a1_tilted_old_rival : Prop :=
  -- (1) Fixed-box tilting constant `c = 3.3 ∈ [0, 4]` and valid mixing probability `c t (1 - t) ∈ [0, 1]`.
  ClmA1TiltedOldRival.fixedBoxTilt ∈ Set.Icc (0 : ℝ) 4 ∧
  (∀ c t : ℝ, 0 ≤ c → c ≤ 4 → 0 ≤ t → t ≤ 1 →
    c * t * (1 - t) ∈ Set.Icc (0 : ℝ) 1) ∧
  -- (2) Endpoint tilted old-rival distribution and its representation as a mixture of `propRivalPMF` and `PMF.pure B`.
  (∀ {Rival : Type*} [Fintype Rival] [DecidableEq Rival]
    (rivals : Finset Rival) (d : Rival → ℝ) (t c : ℝ) (B : Rival)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc4 : c ≤ 4)
    (hd_nonneg : ∀ r ∈ rivals, 0 ≤ d r)
    (hd_sum : ∑ r ∈ rivals, d r = 1 - t),
    let A := ClmA1TiltedOldRival.tiltedOldRivalPMF rivals d t c B ht0 ht1 hc0 hc4 hd_nonneg hd_sum
    (∀ a : Rival, (A a).toReal = ClmA1TiltedOldRival.tiltedWeight rivals d t c B a) ∧
    ClmA1TiltedOldRival.tiltedWeight rivals d t c B ∈ stdSimplex ℝ Rival ∧
    (∀ a : Rival, a ∉ insert B rivals → A a = 0) ∧
    (∀ ht1Lt : t < 1,
      ∃ (hp0 : 0 ≤ c * t * (1 - t)) (hp1 : c * t * (1 - t) ≤ 1),
        A = ClmA1TiltedOldRival.interpPMF (PMF.pure B)
          (ClmA1TiltedOldRival.propRivalPMF rivals d t ht1Lt hd_nonneg hd_sum)
          (c * t * (1 - t)) hp0 hp1) ∧
    (t = 1 → A = PMF.pure B) ∧
    (t = 0 → A = PMF.pure B)) ∧
  -- (3) Eq. (29) old cost change, affinity in predecessor mass `x`, and specialization to `WithPhantom V` / `def_5_4`.
  (∀ {Rival : Type*} [Fintype Rival] [DecidableEq Rival]
    [MeasurableSpace Rival] [MeasurableSingletonClass Rival]
    (rivals : Finset Rival) (d : Rival → ℝ) (t c : ℝ) (B : Rival)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc0 : 0 ≤ c) (hc4 : c ≤ 4)
    (hd_nonneg : ∀ r ∈ rivals, 0 ≤ d r)
    (hd_sum : ∑ r ∈ rivals, d r = 1 - t)
    (T : CostTable) (τ : Fin 4) (q v : ℝ) (eBit : Rival → Fin 2),
    let A := ClmA1TiltedOldRival.tiltedOldRivalPMF rivals d t c B ht0 ht1 hc0 hc4 hd_nonneg hd_sum
    let ind : Rival → ℝ := fun r => if eBit r = 1 then 1 else 0
    let x : ℝ := ∑ r ∈ rivals, ind r * d r
    (∫ a, T.eval τ (eBit a) q v ∂A.toMeasure) - T.eval τ (eBit B) q v =
      c * t * (x - (1 - t) * ind B) * (T.eval τ 1 q v - T.eval τ 0 q v)) ∧
  (∀ (T : CostTable) (τ : Fin 4) (q v c t indB : ℝ),
    ∃ L : ℝ →ᵃ[ℝ] ℝ, ∀ x : ℝ,
      L x = c * t * (x - (1 - t) * indB) * (T.eval τ 1 q v - T.eval τ 0 q v)) ∧
  (∀ {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (d : V → ℝ) (hd_simplex : d ∈ stdSimplex ℝ V)
    (B : WithPhantom V) (hB : B ∈ rivalsOf i)
    (c : ℝ) (hc0 : 0 ≤ c) (hc4 : c ≤ 4),
    let t : ℝ := d i
    let dExt : WithPhantom V → ℝ := extendSelectionWithPhantom d
    ∃ (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
      (hd_ext_nn : ∀ r ∈ rivalsOf i, 0 ≤ dExt r)
      (hd_ext_sum : ∑ r ∈ rivalsOf i, dExt r = 1 - t),
      let A := ClmA1TiltedOldRival.tiltedOldRivalPMF (rivalsOf i) dExt t c B
        ht0 ht1 hc0 hc4 hd_ext_nn hd_ext_sum
      (∀ r : WithPhantom V, r ∉ rivalsOf i → A r = 0) ∧
      (∀ (T : CostTable) (q v : ℝ) (π : PermanentOrder V) (θ : V → ℝ) (θPh : ℝ),
        (∫ a, T.eval (π.keyClass i) (rivalIndicatorWithPhantom π θ θPh a i) q v ∂A.toMeasure) -
          T.eval (π.keyClass i) (rivalIndicatorWithPhantom π θ θPh B i) q v =
          c * t * (alg1PredMass d π i -
              (1 - t) * (if rivalIndicatorWithPhantom π θ θPh B i = 1 then (1 : ℝ) else 0)) *
            (T.eval (π.keyClass i) 1 q v - T.eval (π.keyClass i) 0 q v)) ∧
      (∀ (T : CostTable) (q : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ),
        (∀ πExt : PermanentOrder (WithPhantom V), IsProbabilityMeasure (ν πExt)) →
        (∫ a, lawRivalExpectedCost T q i ν a ∂A.toMeasure) - lawRivalExpectedCost T q i ν B =
          ∫ p : (V → ℝ) × ℝ,
            (let π := permanentOrderOfKeys p.1
             let πExt := extendedPermanentOrder p.1 p.2
             ∫ v : ℝ,
               c * t * (alg1PredMass d π i -
                   (1 - t) * (if rivalIndicatorWithPhantom π p.1 p.2 B i = 1 then (1 : ℝ) else 0)) *
                 (T.eval (π.keyClass i) 1 q v - T.eval (π.keyClass i) 0 q v)
               ∂(ν πExt))
            ∂(keyMeasureWithPhantom V))) ∧
  -- (4) Interior interpolation on a segment, subdivision consistency and subsegment tilting,
  -- and validity for Definitions 5.4 and 5.7 (including exposure-dependent subdivisions).
  (∀ {Rival : Type*} [Fintype Rival] [DecidableEq Rival]
    [MeasurableSpace Rival] [MeasurableSingletonClass Rival]
    (rivals : Finset Rival) (d₀ d₁ : Rival → ℝ) (t₀ t₁ c : ℝ) (B : Rival)
    (ht₀0 : 0 ≤ t₀) (ht₀1 : t₀ ≤ 1) (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1)
    (hc0 : 0 ≤ c) (hc4 : c ≤ 4)
    (hd₀_nn : ∀ r ∈ rivals, 0 ≤ d₀ r) (hd₁_nn : ∀ r ∈ rivals, 0 ≤ d₁ r)
    (hd₀_sum : ∑ r ∈ rivals, d₀ r = 1 - t₀) (hd₁_sum : ∑ r ∈ rivals, d₁ r = 1 - t₁),
    let A₀ := ClmA1TiltedOldRival.tiltedOldRivalPMF rivals d₀ t₀ c B ht₀0 ht₀1 hc0 hc4 hd₀_nn hd₀_sum
    let A₁ := ClmA1TiltedOldRival.tiltedOldRivalPMF rivals d₁ t₁ c B ht₁0 ht₁1 hc0 hc4 hd₁_nn hd₁_sum
    (∀ (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1),
      let ALam := ClmA1TiltedOldRival.interpPMF A₀ A₁ lam h0 h1
      (∀ a : Rival, (ALam a).toReal =
        ClmA1TiltedOldRival.interpWeight
          (ClmA1TiltedOldRival.tiltedWeight rivals d₀ t₀ c B)
          (ClmA1TiltedOldRival.tiltedWeight rivals d₁ t₁ c B) lam a) ∧
      (∀ r : Rival, r ∉ insert B rivals → ALam r = 0) ∧
      (lam = 0 → ALam = A₀) ∧
      (lam = 1 → ALam = A₁) ∧
      (∀ f : Rival → ℝ,
        ∫ a, f a ∂ALam.toMeasure =
          (1 - lam) * (∫ a, f a ∂A₀.toMeasure) + lam * (∫ a, f a ∂A₁.toMeasure))) ∧
    (∀ (lamA lamB mu : ℝ)
      (ha0 : 0 ≤ lamA) (ha1 : lamA ≤ 1)
      (hb0 : 0 ≤ lamB) (hb1 : lamB ≤ 1)
      (hm0 : 0 ≤ mu) (hm1 : mu ≤ 1),
      let lam : ℝ := (1 - mu) * lamA + mu * lamB
      ∃ (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1),
        ClmA1TiltedOldRival.interpPMF
          (ClmA1TiltedOldRival.interpPMF A₀ A₁ lamA ha0 ha1)
          (ClmA1TiltedOldRival.interpPMF A₀ A₁ lamB hb0 hb1) mu hm0 hm1 =
          ClmA1TiltedOldRival.interpPMF A₀ A₁ lam hlam0 hlam1) ∧
    (∀ (lamA lamB mu : ℝ),
      0 ≤ lamA → lamA ≤ 1 → 0 ≤ lamB → lamB ≤ 1 → 0 ≤ mu → mu ≤ 1 →
      let tA : ℝ := (1 - lamA) * t₀ + lamA * t₁
      let tB : ℝ := (1 - lamB) * t₀ + lamB * t₁
      let dA : Rival → ℝ := ClmA1TiltedOldRival.interpWeight d₀ d₁ lamA
      let dB : Rival → ℝ := ClmA1TiltedOldRival.interpWeight d₀ d₁ lamB
      ∃ (htA0 : 0 ≤ tA) (htA1 : tA ≤ 1) (htB0 : 0 ≤ tB) (htB1 : tB ≤ 1)
        (hdA_nn : ∀ r ∈ rivals, 0 ≤ dA r) (hdB_nn : ∀ r ∈ rivals, 0 ≤ dB r)
        (hdA_sum : ∑ r ∈ rivals, dA r = 1 - tA) (hdB_sum : ∑ r ∈ rivals, dB r = 1 - tB)
        (hm0 : 0 ≤ mu) (hm1 : mu ≤ 1),
        let AA := ClmA1TiltedOldRival.tiltedOldRivalPMF rivals dA tA c B
          htA0 htA1 hc0 hc4 hdA_nn hdA_sum
        let AB := ClmA1TiltedOldRival.tiltedOldRivalPMF rivals dB tB c B
          htB0 htB1 hc0 hc4 hdB_nn hdB_sum
        let ASub := ClmA1TiltedOldRival.interpPMF AA AB mu hm0 hm1
        (∀ r : Rival, r ∉ insert B rivals → ASub r = 0) ∧
        (∀ f : Rival → ℝ,
          ∫ a, f a ∂ASub.toMeasure =
            (1 - mu) * (∫ a, f a ∂AA.toMeasure) + mu * (∫ a, f a ∂AB.toMeasure)))) ∧
  (∀ (γ : ℝ) (T : CostTable) {Rival : Type*} [Fintype Rival]
    [MeasurableSpace Rival] [MeasurableSingletonClass Rival]
    (rivals : Finset Rival) (hr : rivals.Nonempty)
    (q X t b s σ : ℝ) (hbs : 0 ≤ b + s)
    (expGain : ℝ) (expOldCost expNewCost : Rival → ℝ) (B : Rival)
    (ADist : PMF Rival) (hA_supp : ∀ r : Rival, r ∉ rivals → ADist r = 0),
    σ * (expGain - γ * b) +
      (b + s) * ((∫ a, expOldCost a ∂ADist.toMeasure) - T.evalBaseline q * X) -
      s * (expNewCost B - T.evalBaseline (exposureUpdate q t σ) * indepCoverageUpdate X t σ) ≤
      testValueFromExpWithGamma γ T rivals hr q X t b s σ expGain expOldCost expNewCost B) ∧
  (∀ {V : Type*} [Fintype V] [DecidableEq V]
    (γ : ℝ) (T : CostTable) (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (q X : ℝ) (ν : PermanentOrder (WithPhantom V) → Measure ℝ)
    (b s σ : ℝ) (B : WithPhantom V)
    (hν : ∀ πExt : PermanentOrder (WithPhantom V), IsMeshLaw (ν πExt))
    (ADist : PMF (WithPhantom V)),
    ∫ a, lawExpectedLocalScoreWithGamma γ T i d Z q X ν b s σ a B ∂ADist.toMeasure =
      σ * (lawExpectedGain Z ν - γ * b) +
        (b + s) * ((∫ a, lawRivalExpectedCost T q i ν a ∂ADist.toMeasure) -
          T.evalBaseline q * X) -
        s * (lawPosteriorExpectedCost T q i d Z ν σ B -
          T.evalBaseline (exposureUpdate q (d i) σ) *
            indepCoverageUpdate X (d i) σ)) ∧
  (∀ {V : Type*} [Fintype V] [DecidableEq V]
    (γ : ℝ) (T : CostTable) (i : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    (b s σ : ℝ) (hbs : 0 ≤ b + s),
    (∀ q ∈ Set.Icc (0 : ℝ) exposureCap,
      ∀ X ∈ Set.Icc (exposureLower q) (exposureUpper q),
        ∀ B ∈ rivalsOf i,
          ∃ ADist : PMF (WithPhantom V),
            (∀ r : WithPhantom V, r ∉ rivalsOf i → ADist r = 0) ∧
            (∀ ν : PermanentOrder (WithPhantom V) → Measure ℝ,
              (∀ πExt : PermanentOrder (WithPhantom V), IsMeshLawFor q X (ν πExt)) →
              0 ≤ σ * (lawExpectedGain Z ν - γ * b) +
                (b + s) * ((∫ a, lawRivalExpectedCost T q i ν a ∂ADist.toMeasure) -
                  T.evalBaseline q * X) -
                s * (lawPosteriorExpectedCost T q i d Z ν σ B -
                  T.evalBaseline (exposureUpdate q (d i) σ) *
                    indepCoverageUpdate X (d i) σ))) →
    meshTestPassesWithGamma γ T i d Z b s σ) ∧
  (∀ {V : Type*} [Fintype V] [DecidableEq V]
    (γ : ℝ) (T : CostTable) (i : V) (d₀ d₁ : V → ℝ)
    (hd₀ : d₀ ∈ stdSimplex ℝ V) (hd₁ : d₁ ∈ stdSimplex ℝ V)
    (c : ℝ) (hc0 : 0 ≤ c) (hc4 : c ≤ 4)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (Z : PermanentOrder V → ℝ → ℝ)
    (b s σ : ℝ) (hbs : 0 ≤ b + s),
    let dLam : V → ℝ := ClmA1TiltedOldRival.interpWeight d₀ d₁ lam
    (∀ q ∈ Set.Icc (0 : ℝ) exposureCap,
      ∀ X ∈ Set.Icc (exposureLower q) (exposureUpper q),
        ∀ B ∈ rivalsOf i,
          ∃ (lamA lamB mu : ℝ),
            0 ≤ lamA ∧ lamA ≤ lamB ∧ lamB ≤ 1 ∧ 0 ≤ mu ∧ mu ≤ 1 ∧
            lam = (1 - mu) * lamA + mu * lamB ∧
            let dA : V → ℝ := ClmA1TiltedOldRival.interpWeight d₀ d₁ lamA
            let dB : V → ℝ := ClmA1TiltedOldRival.interpWeight d₀ d₁ lamB
            let wSub : WithPhantom V → ℝ :=
              ClmA1TiltedOldRival.interpWeight
                (ClmA1TiltedOldRival.tiltedWeight (rivalsOf i) (extendSelectionWithPhantom dA)
                  (dA i) c B)
                (ClmA1TiltedOldRival.tiltedWeight (rivalsOf i) (extendSelectionWithPhantom dB)
                  (dB i) c B)
                mu
            ∀ ν : PermanentOrder (WithPhantom V) → Measure ℝ,
              (∀ πExt : PermanentOrder (WithPhantom V), IsMeshLawFor q X (ν πExt)) →
              0 ≤ σ * (lawExpectedGain Z ν - γ * b) +
                (b + s) * ((∑ a : WithPhantom V, wSub a * lawRivalExpectedCost T q i ν a) -
                  T.evalBaseline q * X) -
                s * (lawPosteriorExpectedCost T q i dLam Z ν σ B -
                  T.evalBaseline (exposureUpdate q (dLam i) σ) *
                    indepCoverageUpdate X (dLam i) σ)) →
    meshTestPassesWithGamma γ T i dLam Z b s σ)

end UL
