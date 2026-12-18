import Mathlib
import UL.Stmt.clm_a4_locating_rounded_lists
import UL.Stmt.lem_8_2
import UL.Proof.clm_a4_locating_rounded_lists.RaceT.OrderMeasure
set_option autoImplicit false

namespace UL.Proof_clm_a4_locating_rounded_lists.RaceT

open MeasureTheory ClmA4LocatingRoundedLists

/-! ### Mesh law integration -/

private lemma meshPoint_fin_injective :
    Function.Injective (fun j : Fin (meshN + 1) => meshPoint j.val) := by
  intro a b hab
  simp only [meshPoint, meshN] at hab
  push_cast at hab
  have h20 : (20 : ℝ) ≠ 0 := by norm_num
  have h : (a.val : ℝ) = (b.val : ℝ) := (div_left_inj' h20).mp hab
  exact Fin.ext (Nat.cast_injective h)

private lemma meshPoints_eq_finset :
    meshPoints =
      ((Finset.univ.image (fun j : Fin (meshN + 1) => meshPoint j.val) : Finset ℝ) : Set ℝ) := by
  ext v
  simp only [meshPoints, Set.mem_setOf_eq, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Set.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j.val, Nat.le_of_lt_succ j.isLt, rfl⟩

private lemma integral_of_isMeshLaw {μ : Measure ℝ} (hμ : IsMeshLaw μ) (f : ℝ → ℝ) :
    ∫ v : ℝ, f v ∂μ =
      ∑ j : Fin (meshN + 1), (μ {meshPoint j.val}).toReal * f (meshPoint j.val) := by
  haveI : IsProbabilityMeasure μ := hμ.1
  have hae : f =ᵐ[μ] fun v => ∑ j : Fin (meshN + 1),
      ({meshPoint j.val} : Set ℝ).indicator (fun _ => f (meshPoint j.val)) v := by
    filter_upwards [hμ.2] with v hv
    rcases hv with ⟨k, hk, rfl⟩
    rw [Finset.sum_eq_single (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (meshN + 1))]
    · simp
    · intro j _ hne
      have hne' : meshPoint k ≠ meshPoint j.val := fun h =>
        hne (meshPoint_fin_injective
          (show meshPoint j.val = meshPoint (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (meshN + 1)).val
            from h.symm))
      simp [Set.indicator_of_notMem, hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [integral_congr_ae hae, integral_finset_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, Measure.real]
  · intro j _
    exact (integrable_const _).indicator (measurableSet_singleton _)

private noncomputable def diracMeshLaw (w : Fin (meshN + 1) → ℝ) : Measure ℝ :=
  Measure.sum fun j : Fin (meshN + 1) => ENNReal.ofReal (w j) • Measure.dirac (meshPoint j.val)

private lemma diracMeshLaw_isMeshLaw {w : Fin (meshN + 1) → ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) :
    IsMeshLaw (diracMeshLaw w) := by
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [diracMeshLaw, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw0 j), hw1, ENNReal.ofReal_one]
  · rw [ae_iff]
    have hmc : MeasurableSet meshPointsᶜ := by
      rw [meshPoints_eq_finset]
      exact (Finset.measurableSet _).compl
    change diracMeshLaw w meshPointsᶜ = 0
    simp only [diracMeshLaw, Measure.sum_apply _ hmc, Measure.smul_apply,
      Measure.dirac_apply' _ hmc, smul_eq_mul, tsum_fintype]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hmem : meshPoint j.val ∈ meshPoints := ⟨j.val, Nat.le_of_lt_succ j.isLt, rfl⟩
    simp [Set.indicator_of_notMem, hmem]

private lemma diracMeshLaw_singleton {w : Fin (meshN + 1) → ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (j₀ : Fin (meshN + 1)) :
    (diracMeshLaw w {meshPoint j₀.val}).toReal = w j₀ := by
  simp only [diracMeshLaw, Measure.sum_apply _ (measurableSet_singleton _), Measure.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul, tsum_fintype]
  rw [Finset.sum_eq_single j₀]
  · simp [Set.indicator_of_mem, ENNReal.toReal_ofReal (hw0 j₀)]
  · intro j _ hne
    have hne' : meshPoint j.val ≠ meshPoint j₀.val := fun h => hne (meshPoint_fin_injective h)
    simp [Set.indicator_of_notMem, hne']
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Constants and `predecessorMass` -/

private lemma maxExposure_eq_exposureCap : maxExposure = exposureCap := by
  simp only [maxExposure, maxExposureQ, exposureKnotsQ, exposureCap]
  norm_num

private lemma gamma_const_eq_targetGamma : gamma_const = targetGamma := by
  simp only [gamma_const, targetGamma, targetGammaQ]
  norm_num

private lemma predecessorMass_eq_sum_univ {K : Type*} [Fintype K] [DecidableEq K]
    (prob : K → ℝ) (π : PermanentOrder K) (self : K) :
    predecessorMass prob π.precedes self =
      ∑ j : K, if π.rank j < π.rank self then prob j else 0 := by
  unfold predecessorMass PermanentOrder.precedes
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ self)]
  rw [if_neg (lt_irrefl _), sub_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : π.rank j < π.rank self
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

private lemma posteriorOp_eq_testValue (x t : ℝ) (Z : ℝ → ℝ) (σ : Fin 2) (G : ℝ → ℝ) (v : ℝ) :
    posteriorOp x t Z (σ : ℝ) G v =
      x * G (if x = 0 then 1 else 1 - ((x + t) * (1 - v) - Z (1 - v)) / x) +
      (1 - x) * G (if 1 - x = 0 then 1
        else 1 - ((1 - x - t) * (1 - v) + (1 - (σ : ℝ)) * Z (1 - v)) / (1 - x)) := by
  unfold posteriorOp branchCoverage1 branchCoverage0
  congr 1
  · by_cases hx : x = 0 <;> simp [hx]
  · by_cases hx : 1 - x = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      exact congrArg (fun u => (1 - x) * G u) (by ring)

/-! ### Compact wrappers for `testValueTB` and `Finset.sup'` -/

private lemma sup'_le_sup'_of_map {α β : Type*} (s : Finset α) (t : Finset β)
    (hs : s.Nonempty) (ht : t.Nonempty) (f : α → ℝ) (g : β → ℝ)
    (h : ∀ a ∈ s, ∃ b ∈ t, f a ≤ g b) :
    s.sup' hs f ≤ t.sup' ht g := by
  refine Finset.sup'_le hs f fun a ha => ?_
  obtain ⟨b, hb, hle⟩ := h a ha
  exact le_trans hle (Finset.le_sup' g hb)

private lemma score_congr {σ g₁ g₂ γ₁ γ₂ b s o₁ o₂ aX n₁ n₂ aX'₁ aX'₂ : ℝ}
    (hg : g₁ = g₂) (hγ : γ₁ = γ₂) (ho : o₁ = o₂) (hn : n₁ = n₂) (ha : aX'₁ = aX'₂) :
    σ * (g₁ - γ₁ * b) + (b + s) * (o₁ - aX) - s * (n₁ - aX'₁) =
      σ * (g₂ - γ₂ * b) + (b + s) * (o₂ - aX) - s * (n₂ - aX'₂) := by
  rw [hg, hγ, ho, hn, ha]

private lemma score_mono {σ g₁ g₂ γ b s o₁ o₂ aX n₁ n₂ aX' : ℝ}
    (hbs : 0 ≤ b + s) (hg : g₁ = g₂) (ho : o₁ ≤ o₂) (hn : n₁ = n₂) :
    σ * (g₁ - γ * b) + (b + s) * (o₁ - aX) - s * (n₁ - aX') ≤
      σ * (g₂ - γ * b) + (b + s) * (o₂ - aX) - s * (n₂ - aX') := by
  rw [hg, hn]
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right ho aX) hbs
  linarith

private noncomputable def discExpect {K : Type} [Fintype K] [DecidableEq K]
    (ν : PermanentOrder K → Fin (meshN + 1) → ℝ)
    (fn : PermanentOrder K → Fin (meshN + 1) → ℝ) : ℝ :=
  ∑ π : PermanentOrder K, (permanentOrderPMF K π).toReal *
    ∑ j : Fin (meshN + 1), ν π j * fn π j

private noncomputable def discGain {K : Type} [Fintype K] [DecidableEq K]
    (Z : PermanentOrder K → ℝ → ℝ)
    (ν : PermanentOrder K → Fin (meshN + 1) → ℝ) : ℝ :=
  discExpect ν (fun π j => Z π (1 - meshPoint j.val))

private noncomputable def discOldCost (ct : CostTable) {K : Type} [Fintype K] [DecidableEq K]
    (self : K) (q : ℝ) (ν : PermanentOrder K → Fin (meshN + 1) → ℝ) (A : K) : ℝ :=
  discExpect ν (fun π j =>
    ct.eval (π.keyClass self) (if π.rank A < π.rank self then 1 else 0) q (meshPoint j.val))

private noncomputable def discNewCost (ct : CostTable) {K : Type} [Fintype K] [DecidableEq K]
    (prob : K → ℝ) (self : K) (Z : PermanentOrder K → ℝ → ℝ)
    (q : ℝ) (ν : PermanentOrder K → Fin (meshN + 1) → ℝ) (σ : Fin 2) (B : K) : ℝ :=
  let t : ℝ := prob self
  let q' : ℝ := min maxExposure (q + (σ : ℝ) * t)
  discExpect ν (fun π j =>
    let x : ℝ := predecessorMass prob π.precedes self
    let v : ℝ := meshPoint j.val
    let r : ℝ := 1 - v
    let v₁ : ℝ := if x = 0 then 1 else 1 - ((x + t) * r - Z π r) / x
    let v₀ : ℝ := if 1 - x = 0 then 1 else 1 - ((1 - x - t) * r + (1 - (σ : ℝ)) * Z π r) / (1 - x)
    let eB : Fin 2 := if π.rank B < π.rank self then 1 else 0
    x * ct.eval (π.keyClass self) eB q' v₁ +
      (1 - x) * ct.eval (π.keyClass self) eB q' v₀)

private lemma testValueTB_eq_disc (ct : CostTable) {K : Type} [Fintype K] [DecidableEq K]
    (prob : K → ℝ) (self : K) (Z : PermanentOrder K → ℝ → ℝ)
    (q X : ℝ) (ν : PermanentOrder K → Fin (meshN + 1) → ℝ)
    (b s : ℝ) (σ : Fin 2) (B : {B : K // B ≠ self}) :
    testValueTB ct prob self Z q X ν b s σ B =
      (σ : ℝ) * (discGain Z ν - gamma_const * b) +
        (b + s) * ((Finset.univ : Finset {A : K // A ≠ self}).sup' ⟨B, Finset.mem_univ B⟩
            (fun A => discOldCost ct self q ν A.1) - ct.evalBaseline q * X) -
        s * (discNewCost ct prob self Z q ν σ B.1 -
          ct.evalBaseline (min maxExposure (q + (σ : ℝ) * prob self)) *
            (X + (σ : ℝ) * prob self * (1 - X))) := rfl

/-! ### Equivalence between `def_5_4`/`def_5_7` and `ClmA4LocatingRoundedLists.MeshTestWithSurplus` -/

set_option maxHeartbeats 800000 in
private lemma lawTestValue_eq_testValueTB
    (ct : CostTable) {V : Type} [Fintype V] [DecidableEq V]
    (i : V) (d : V → ℝ) (η q X b s : ℝ) (σ : Fin 2)
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ)
    (hν : ∀ πExt, IsMeshLaw (ν πExt))
    (B : WithPhantom V) (hB : B ∈ rivalsOf i) :
    lawTestValueWithGamma targetGamma ct i d
        (fun π => smoothedControl (d i) (alg1PredMass d π i) η) q X ν b s (σ : ℝ) B =
      testValueTB ct (extendSelectionWithPhantom d) (.base i)
        (fun πExt => smoothedControl (d i)
          (predecessorMass (extendSelectionWithPhantom d) πExt.precedes (.base i)) η)
        q X (fun πExt j => (ν πExt {meshPoint j.val}).toReal) b s σ
        ⟨B, (Finset.mem_erase.mp hB).1⟩ := by
  have hpred_inj : ∀ p : (V → ℝ) × ℝ, Function.Injective (extendKeysWithPhantom p.1 p.2) →
      alg1PredMass d (permanentOrderOfKeys p.1) i =
        predecessorMass (extendSelectionWithPhantom d)
          (extendedPermanentOrder p.1 p.2).precedes (.base i) := by
    intro ⟨θ, θp⟩ hinj
    have hinj_base : Function.Injective θ := fun a b hab => by
      have := hinj (show extendKeysWithPhantom θ θp (.base a) =
        extendKeysWithPhantom θ θp (.base b) from hab)
      exact WithPhantom.base.inj this
    have h1 := hasPermanentOrder_of_injective hinj_base
    have h2 := hasPermanentOrder_of_injective hinj
    rw [predecessorMass_eq_sum_univ, alg1PredMass]
    symm
    rw [Fintype.sum_equiv (WithPhantom.equivOption V)
      (fun w => if (extendedPermanentOrder θ θp).rank w <
          (extendedPermanentOrder θ θp).rank (.base i)
        then extendSelectionWithPhantom d w else 0)
      (fun o => match o with
        | none => 0
        | some j => if (permanentOrderOfKeys θ).rank j < (permanentOrderOfKeys θ).rank i
            then d j else 0)]
    · simp [Fintype.sum_option]
    · intro w
      cases w with
      | phantom => simp [WithPhantom.equivOption, extendSelectionWithPhantom]
      | base j =>
        simp only [WithPhantom.equivOption, Equiv.coe_fn_mk, extendSelectionWithPhantom]
        have hiff : (extendedPermanentOrder θ θp).rank (.base j) <
            (extendedPermanentOrder θ θp).rank (.base i) ↔
            (permanentOrderOfKeys θ).rank j < (permanentOrderOfKeys θ).rank i := by
          exact (h2.1 (.base j) (.base i)).trans (h1.1 j i).symm
        simp only [hiff]
  have hind_inj : ∀ (p : (V → ℝ) × ℝ), Function.Injective (extendKeysWithPhantom p.1 p.2) →
      ∀ A : WithPhantom V,
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 A i =
          if (extendedPermanentOrder p.1 p.2).rank A <
              (extendedPermanentOrder p.1 p.2).rank (.base i) then 1 else 0 := by
    intro ⟨θ, θp⟩ hinj A
    have hinj_base : Function.Injective θ := fun a b hab =>
      WithPhantom.base.inj (hinj (show extendKeysWithPhantom θ θp (.base a) =
        extendKeysWithPhantom θ θp (.base b) from hab))
    have h1 := hasPermanentOrder_of_injective hinj_base
    have h2 := hasPermanentOrder_of_injective hinj
    unfold rivalIndicatorWithPhantom
    have hiff : rivalPrecedes (permanentOrderOfKeys θ) θ θp A i ↔
        (extendedPermanentOrder θ θp).rank A <
          (extendedPermanentOrder θ θp).rank (.base i) := by
      cases A with
      | base j => exact (h1.1 j i).trans (h2.1 (.base j) (.base i)).symm
      | phantom => exact (h2.1 .phantom (.base i)).symm
    by_cases h : (extendedPermanentOrder θ θp).rank A <
        (extendedPermanentOrder θ θp).rank (.base i)
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  have hgain :
      lawExpectedGain (fun π => smoothedControl (d i) (alg1PredMass d π i) η) ν =
        ∑ πExt : PermanentOrder (WithPhantom V),
          (permanentOrderPMF (WithPhantom V) πExt).toReal *
            ∑ j : Fin (meshN + 1), (ν πExt {meshPoint j.val}).toReal *
              smoothedControl (d i)
                (predecessorMass (extendSelectionWithPhantom d) πExt.precedes (.base i)) η
                (1 - meshPoint j.val) := by
    unfold lawExpectedGain
    rw [← integral_keyMeasureWithPhantom_extended]
    refine integral_congr_ae ?_
    filter_upwards [keyMeasureWithPhantom_ae_injective V] with p hp
    dsimp only
    rw [hpred_inj p hp, integral_of_isMeshLaw (hν _)]
  have hold : ∀ A : WithPhantom V,
      lawRivalExpectedCost ct q i ν A =
        ∑ πExt : PermanentOrder (WithPhantom V),
          (permanentOrderPMF (WithPhantom V) πExt).toReal *
            ∑ j : Fin (meshN + 1), (ν πExt {meshPoint j.val}).toReal *
              ct.eval (πExt.keyClass (.base i))
                (if πExt.rank A < πExt.rank (.base i) then 1 else 0) q (meshPoint j.val) := by
    intro A
    unfold lawRivalExpectedCost
    rw [← integral_keyMeasureWithPhantom_extended]
    refine integral_congr_ae ?_
    filter_upwards [keyMeasureWithPhantom_ae_injective V] with p hp
    dsimp only
    rw [hind_inj p hp A, integral_of_isMeshLaw (hν _)]
    rfl
  have hq' : exposureUpdate q (d i) (σ : ℝ) = min maxExposure (q + (σ : ℝ) * d i) := by
    simp [exposureUpdate, maxExposure_eq_exposureCap]
  have hX' : indepCoverageUpdate X (d i) (σ : ℝ) = X + (σ : ℝ) * d i * (1 - X) := rfl
  have hnew :
      lawPosteriorExpectedCost ct q i d
          (fun π => smoothedControl (d i) (alg1PredMass d π i) η) ν (σ : ℝ) B =
        ∑ πExt : PermanentOrder (WithPhantom V),
          (permanentOrderPMF (WithPhantom V) πExt).toReal *
            ∑ j : Fin (meshN + 1), (ν πExt {meshPoint j.val}).toReal *
              (let x := predecessorMass (extendSelectionWithPhantom d) πExt.precedes (.base i)
               let v := meshPoint j.val
               let r := 1 - v
               let Z := smoothedControl (d i) x η
               let q' := min maxExposure (q + (σ : ℝ) * d i)
               let eB : Fin 2 := if πExt.rank B < πExt.rank (.base i) then 1 else 0
               x * ct.eval (πExt.keyClass (.base i)) eB q'
                   (if x = 0 then 1 else 1 - ((x + d i) * r - Z r) / x) +
                 (1 - x) * ct.eval (πExt.keyClass (.base i)) eB q'
                   (if 1 - x = 0 then 1
                    else 1 - ((1 - x - d i) * r + (1 - (σ : ℝ)) * Z r) / (1 - x))) := by
    unfold lawPosteriorExpectedCost
    rw [← integral_keyMeasureWithPhantom_extended]
    refine integral_congr_ae ?_
    filter_upwards [keyMeasureWithPhantom_ae_injective V] with p hp
    dsimp only
    rw [hpred_inj p hp, hind_inj p hp B, hq', integral_of_isMeshLaw (hν _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact posteriorOp_eq_testValue _ _ _ _ _ _
  let w : PermanentOrder (WithPhantom V) → Fin (meshN + 1) → ℝ :=
    fun πExt j => (ν πExt {meshPoint j.val}).toReal
  have hold' : ∀ A : WithPhantom V,
      lawRivalExpectedCost ct q i ν A = discOldCost ct (.base i) q w A := hold
  have hgain' :
      lawExpectedGain (fun π => smoothedControl (d i) (alg1PredMass d π i) η) ν =
        discGain (fun πExt => smoothedControl (d i)
          (predecessorMass (extendSelectionWithPhantom d) πExt.precedes (.base i)) η) w := hgain
  have hnew' :
      lawPosteriorExpectedCost ct q i d
          (fun π => smoothedControl (d i) (alg1PredMass d π i) η) ν (σ : ℝ) B =
        discNewCost ct (extendSelectionWithPhantom d) (.base i)
          (fun πExt => smoothedControl (d i)
            (predecessorMass (extendSelectionWithPhantom d) πExt.precedes (.base i)) η)
          q w σ B := hnew
  have hsup :
      (rivalsOf i).sup'
          ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
          (fun A => lawRivalExpectedCost ct q i ν A) =
        (Finset.univ : Finset {A : WithPhantom V // A ≠ .base i}).sup'
          ⟨⟨B, (Finset.mem_erase.mp hB).1⟩, Finset.mem_univ _⟩
          (fun A => discOldCost ct (.base i) q w A.1) := by
    apply le_antisymm
    · exact sup'_le_sup'_of_map _ _ _ _ _ _ fun A hA =>
        ⟨⟨A, (Finset.mem_erase.mp hA).1⟩, Finset.mem_univ _, (hold' A).le⟩
    · exact sup'_le_sup'_of_map _ _ _ _ _ _ fun A _ =>
        ⟨A.1, Finset.mem_erase.mpr ⟨A.2, Finset.mem_univ _⟩, (hold' A.1).symm.le⟩
  rw [testValueTB_eq_disc]
  unfold lawTestValueWithGamma testValueFromExpWithGamma
  dsimp only
  refine score_congr hgain' gamma_const_eq_targetGamma.symm hsup hnew' ?_
  change ct.evalBaseline (exposureUpdate q (d i) (σ : ℝ)) * indepCoverageUpdate X (d i) (σ : ℝ) =
    ct.evalBaseline (min maxExposure (q + (σ : ℝ) * d i)) * (X + (σ : ℝ) * d i * (1 - X))
  rw [hq', hX']

private lemma meshTestPassesWithSurplus_iff
    (ct : CostTable) {V : Type} [Fintype V] [DecidableEq V]
    (i : V) (d : V → ℝ) (η b s : ℝ) (σ : Fin 2) (surplus : ℝ → ℝ) :
    meshTestPassesWithSurplus ct i d
        (fun π => smoothedControl (d i) (alg1PredMass d π i) η) b s (σ : ℝ) surplus ↔
      MeshTestWithSurplus ct (extendSelectionWithPhantom d) (.base i)
        (fun πExt => smoothedControl (d i)
          (predecessorMass (extendSelectionWithPhantom d) πExt.precedes (.base i)) η)
        b s σ surplus := by
  constructor
  · intro h q hq X hX ν hν0 hν1 hνm B
    let μ : PermanentOrder (WithPhantom V) → Measure ℝ := fun π => diracMeshLaw (ν π)
    have hμ_law : ∀ π, IsMeshLaw (μ π) := fun π => diracMeshLaw_isMeshLaw (hν0 π) (hν1 π)
    have hμ_for : ∀ π, IsMeshLawFor q X (μ π) := by
      intro π
      refine ⟨hμ_law π, ?_⟩
      rw [integral_of_isMeshLaw (hμ_law π) (fun v => v)]
      have hmean : ∑ j : Fin (meshN + 1), (μ π {meshPoint j.val}).toReal * meshPoint j.val =
          ∑ j : Fin (meshN + 1), ν π j * meshPoint j.val :=
        Finset.sum_congr rfl fun j _ => by simp [μ, diracMeshLaw_singleton (hν0 π) j]
      rw [hmean, exposureUpper]
      exact hνm π
    have hq' : q ∈ Set.Icc (0 : ℝ) exposureCap := by rwa [← maxExposure_eq_exposureCap]
    have hB : B.1 ∈ rivalsOf i := Finset.mem_erase.mpr ⟨B.2, Finset.mem_univ _⟩
    have hval := h q hq' X hX μ hμ_for B.1 hB
    rw [lawTestValue_eq_testValueTB ct i d η q X b s σ μ hμ_law B.1 hB] at hval
    have hν_eq : (fun πExt j => (μ πExt {meshPoint (j : Fin (meshN + 1)).val}).toReal) = ν := by
      funext π j
      exact diracMeshLaw_singleton (hν0 π) j
    rwa [hν_eq] at hval
  · intro h q hq X hX μ hμ B hB
    have hq' : q ∈ Set.Icc (0 : ℝ) maxExposure := by rwa [maxExposure_eq_exposureCap]
    let ν : PermanentOrder (WithPhantom V) → Fin (meshN + 1) → ℝ :=
      fun π j => (μ π {meshPoint j.val}).toReal
    have hν0 : ∀ π j, 0 ≤ ν π j := fun _ _ => ENNReal.toReal_nonneg
    have hν1 : ∀ π, ∑ j, ν π j = 1 := by
      intro π
      haveI := (hμ π).1.1
      have := integral_of_isMeshLaw (hμ π).1 (fun _ => (1 : ℝ))
      simpa [ν] using this.symm
    have hνm : ∀ π, (∑ j, ν π j * meshPoint j.val) ∈ Set.Icc X (min 1 q) := by
      intro π
      have := integral_of_isMeshLaw (hμ π).1 (fun v => v)
      change (∑ j, ν π j * meshPoint j.val) ∈ Set.Icc X (exposureUpper q)
      rw [show (∑ j, ν π j * meshPoint j.val) = ∫ v, v ∂(μ π) from this.symm]
      exact (hμ π).2
    rw [lawTestValue_eq_testValueTB ct i d η q X b s σ μ (fun π => (hμ π).1) B hB]
    exact h q hq' X hX ν hν0 hν1 hνm ⟨B, (Finset.mem_erase.mp hB).1⟩

/-! ### Discrete transfer of `MeshTestWithSurplus` along zero-preserving embeddings -/

set_option maxHeartbeats 800000 in
private lemma meshTestWithSurplus_of_embed
    (ct : CostTable)
    {K₁ K₂ : Type} [Fintype K₁] [DecidableEq K₁] [Fintype K₂] [DecidableEq K₂]
    (prob₁ : K₁ → ℝ) (prob₂ : K₂ → ℝ) (self₁ : K₁) (self₂ : K₂)
    (t η b s : ℝ) (σ : Fin 2) (surplus : ℝ → ℝ)
    (hbs : 0 ≤ b + s)
    (ht₁ : prob₁ self₁ = t) (ht₂ : prob₂ self₂ = t)
    (hemb : ∀ B₂ : {B : K₂ // B ≠ self₂},
      ∃ (ι : K₁ → K₂) (B₁ : {B : K₁ // B ≠ self₁}),
        Function.Injective ι ∧
        ι self₁ = self₂ ∧
        ι B₁.1 = B₂.1 ∧
        (∀ u : K₁, prob₂ (ι u) = prob₁ u) ∧
        (∀ w : K₂, (∀ u : K₁, ι u ≠ w) → prob₂ w = 0))
    (h1 : MeshTestWithSurplus ct prob₁ self₁
      (fun π => smoothedControl t (predecessorMass prob₁ π.precedes self₁) η)
      b s σ surplus) :
    MeshTestWithSurplus ct prob₂ self₂
      (fun π => smoothedControl t (predecessorMass prob₂ π.precedes self₂) η)
      b s σ surplus := by
  intro q hq X hX ν₂ hν₂0 hν₂1 hν₂m B₂
  obtain ⟨ι, B₁, hι, hself, hB, hpin, hpout⟩ := hemb B₂
  let res : PermanentOrder K₂ → PermanentOrder K₁ := restrictOrder ι hι
  let P₁ : PermanentOrder K₁ → ℝ := fun π₁ => (permanentOrderPMF K₁ π₁).toReal
  let P₂ : PermanentOrder K₂ → ℝ := fun π₂ => (permanentOrderPMF K₂ π₂).toReal
  let fib : PermanentOrder K₁ → Finset (PermanentOrder K₂) :=
    fun π₁ => Finset.univ.filter (fun π₂ => res π₂ = π₁)
  have hP₁_pos : ∀ π₁, 0 < P₁ π₁ := fun π₁ => permanentOrderPMF_toReal_pos π₁
  have hP₂_nn : ∀ π₂, 0 ≤ P₂ π₂ := fun _ => ENNReal.toReal_nonneg
  have hfib : ∀ π₁, ∑ π₂ ∈ fib π₁, P₂ π₂ = P₁ π₁ :=
    fun π₁ => sum_pmf_fiber_restrictOrder ι hι π₁
  let ν₁ : PermanentOrder K₁ → Fin (meshN + 1) → ℝ :=
    fun π₁ j => (∑ π₂ ∈ fib π₁, P₂ π₂ * ν₂ π₂ j) / P₁ π₁
  have hν₁0 : ∀ π₁ j, 0 ≤ ν₁ π₁ j := fun π₁ j =>
    div_nonneg (Finset.sum_nonneg fun π₂ _ => mul_nonneg (hP₂_nn π₂) (hν₂0 π₂ j)) (hP₁_pos π₁).le
  have hν₁1 : ∀ π₁, ∑ j, ν₁ π₁ j = 1 := by
    intro π₁
    dsimp only [ν₁]
    rw [← Finset.sum_div, Finset.sum_comm]
    have : ∑ π₂ ∈ fib π₁, ∑ j, P₂ π₂ * ν₂ π₂ j = ∑ π₂ ∈ fib π₁, P₂ π₂ := by
      refine Finset.sum_congr rfl fun π₂ _ => ?_
      rw [← Finset.mul_sum, hν₂1 π₂, mul_one]
    rw [this, hfib π₁, div_self (hP₁_pos π₁).ne']
  have hν₁m : ∀ π₁, (∑ j, ν₁ π₁ j * meshPoint j.val) ∈ Set.Icc X (min 1 q) := by
    intro π₁
    have hrew : ∑ j, ν₁ π₁ j * meshPoint j.val =
        (∑ π₂ ∈ fib π₁, P₂ π₂ * ∑ j, ν₂ π₂ j * meshPoint j.val) / P₁ π₁ := by
      dsimp only [ν₁]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun π₂ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, Set.mem_Icc, le_div_iff₀ (hP₁_pos π₁), div_le_iff₀ (hP₁_pos π₁)]
    constructor
    · calc X * P₁ π₁ = ∑ π₂ ∈ fib π₁, P₂ π₂ * X := by
            rw [← Finset.sum_mul, hfib π₁, mul_comm]
        _ ≤ ∑ π₂ ∈ fib π₁, P₂ π₂ * ∑ j, ν₂ π₂ j * meshPoint j.val :=
            Finset.sum_le_sum fun π₂ _ => mul_le_mul_of_nonneg_left (hν₂m π₂).1 (hP₂_nn π₂)
    · calc ∑ π₂ ∈ fib π₁, P₂ π₂ * ∑ j, ν₂ π₂ j * meshPoint j.val
          ≤ ∑ π₂ ∈ fib π₁, P₂ π₂ * min 1 q :=
            Finset.sum_le_sum fun π₂ _ => mul_le_mul_of_nonneg_left (hν₂m π₂).2 (hP₂_nn π₂)
        _ = min 1 q * P₁ π₁ := by rw [← Finset.sum_mul, hfib π₁, mul_comm]
  have hexp : ∀ fn : PermanentOrder K₁ → Fin (meshN + 1) → ℝ,
      ∑ π₁ : PermanentOrder K₁, P₁ π₁ * ∑ j, ν₁ π₁ j * fn π₁ j =
        ∑ π₂ : PermanentOrder K₂, P₂ π₂ * ∑ j, ν₂ π₂ j * fn (res π₂) j := by
    intro fn
    have hstep : ∀ π₁ : PermanentOrder K₁,
        P₁ π₁ * ∑ j, ν₁ π₁ j * fn π₁ j =
          ∑ π₂ ∈ fib π₁, P₂ π₂ * ∑ j, ν₂ π₂ j * fn (res π₂) j := by
      intro π₁
      dsimp only [ν₁]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [mul_div_cancel₀ _ (hP₁_pos π₁).ne']
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π₂ hπ₂ => ?_
      have hres : res π₂ = π₁ := (Finset.mem_filter.mp hπ₂).2
      rw [hres, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hstep, fib, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π₂ _ => ?_
    simp
  have hpred : ∀ π₂ : PermanentOrder K₂,
      predecessorMass prob₁ (res π₂).precedes self₁ =
        predecessorMass prob₂ π₂.precedes self₂ := by
    intro π₂
    rw [predecessorMass_eq_sum_univ, predecessorMass_eq_sum_univ]
    symm
    have hsub : Finset.univ.image ι ⊆ (Finset.univ : Finset K₂) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ hab => hι hab)]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hlt : (res π₂).rank u < (res π₂).rank self₁ ↔
          π₂.rank (ι u) < π₂.rank self₂ := by
        rw [← hself]; exact restrictOrder_rank_lt_iff ι hι π₂ u self₁
      rw [hpin u]
      simp only [hlt]
    · intro w _ hw
      have h0 : prob₂ w = 0 := hpout w fun u hu =>
        hw (hu ▸ Finset.mem_image_of_mem ι (Finset.mem_univ u))
      simp [h0]
  have hkey : ∀ π₂ : PermanentOrder K₂, (res π₂).keyClass self₁ = π₂.keyClass self₂ := by
    intro π₂; rw [← hself]; rfl
  have hrank : ∀ (π₂ : PermanentOrder K₂) (u : K₁),
      ((res π₂).rank u < (res π₂).rank self₁) ↔ (π₂.rank (ι u) < π₂.rank self₂) := by
    intro π₂ u; rw [← hself]; exact restrictOrder_rank_lt_iff ι hι π₂ u self₁
  have hbase := h1 q hq X hX ν₁ hν₁0 hν₁1 hν₁m B₁
  refine le_trans hbase ?_
  rw [testValueTB_eq_disc, testValueTB_eq_disc, ht₁, ht₂]
  have hgain_eq :
      ∑ π₁, P₁ π₁ * ∑ j, ν₁ π₁ j *
          smoothedControl t (predecessorMass prob₁ π₁.precedes self₁) η (1 - meshPoint j.val) =
        ∑ π₂, P₂ π₂ * ∑ j, ν₂ π₂ j *
          smoothedControl t (predecessorMass prob₂ π₂.precedes self₂) η (1 - meshPoint j.val) := by
    rw [hexp]
    refine Finset.sum_congr rfl fun π₂ _ => ?_
    rw [hpred π₂]
  have hnew_eq :
      ∑ π₁, P₁ π₁ * ∑ j, ν₁ π₁ j *
          (predecessorMass prob₁ π₁.precedes self₁ *
              ct.eval (π₁.keyClass self₁) (if π₁.rank B₁.1 < π₁.rank self₁ then 1 else 0)
                (min maxExposure (q + (σ : ℝ) * t))
                (if predecessorMass prob₁ π₁.precedes self₁ = 0 then 1
                 else 1 - ((predecessorMass prob₁ π₁.precedes self₁ + t) * (1 - meshPoint j.val) -
                   smoothedControl t (predecessorMass prob₁ π₁.precedes self₁) η
                     (1 - meshPoint j.val)) / predecessorMass prob₁ π₁.precedes self₁) +
            (1 - predecessorMass prob₁ π₁.precedes self₁) *
              ct.eval (π₁.keyClass self₁) (if π₁.rank B₁.1 < π₁.rank self₁ then 1 else 0)
                (min maxExposure (q + (σ : ℝ) * t))
                (if 1 - predecessorMass prob₁ π₁.precedes self₁ = 0 then 1
                 else 1 - ((1 - predecessorMass prob₁ π₁.precedes self₁ - t) *
                     (1 - meshPoint j.val) +
                   (1 - (σ : ℝ)) * smoothedControl t (predecessorMass prob₁ π₁.precedes self₁) η
                     (1 - meshPoint j.val)) / (1 - predecessorMass prob₁ π₁.precedes self₁))) =
        ∑ π₂, P₂ π₂ * ∑ j, ν₂ π₂ j *
          (predecessorMass prob₂ π₂.precedes self₂ *
              ct.eval (π₂.keyClass self₂) (if π₂.rank B₂.1 < π₂.rank self₂ then 1 else 0)
                (min maxExposure (q + (σ : ℝ) * t))
                (if predecessorMass prob₂ π₂.precedes self₂ = 0 then 1
                 else 1 - ((predecessorMass prob₂ π₂.precedes self₂ + t) * (1 - meshPoint j.val) -
                   smoothedControl t (predecessorMass prob₂ π₂.precedes self₂) η
                     (1 - meshPoint j.val)) / predecessorMass prob₂ π₂.precedes self₂) +
            (1 - predecessorMass prob₂ π₂.precedes self₂) *
              ct.eval (π₂.keyClass self₂) (if π₂.rank B₂.1 < π₂.rank self₂ then 1 else 0)
                (min maxExposure (q + (σ : ℝ) * t))
                (if 1 - predecessorMass prob₂ π₂.precedes self₂ = 0 then 1
                 else 1 - ((1 - predecessorMass prob₂ π₂.precedes self₂ - t) *
                     (1 - meshPoint j.val) +
                   (1 - (σ : ℝ)) * smoothedControl t (predecessorMass prob₂ π₂.precedes self₂) η
                     (1 - meshPoint j.val)) / (1 - predecessorMass prob₂ π₂.precedes self₂))) := by
    rw [hexp]
    refine Finset.sum_congr rfl fun π₂ _ => ?_
    simp only [hpred π₂, hkey π₂, hrank π₂ B₁.1, hB]
  have hgain_eq' :
      discGain (fun π => smoothedControl t (predecessorMass prob₁ π.precedes self₁) η) ν₁ =
        discGain (fun π => smoothedControl t (predecessorMass prob₂ π.precedes self₂) η) ν₂ :=
    hgain_eq
  have hnew_eq' :
      discNewCost ct prob₁ self₁
          (fun π => smoothedControl t (predecessorMass prob₁ π.precedes self₁) η) q ν₁ σ B₁.1 =
        discNewCost ct prob₂ self₂
          (fun π => smoothedControl t (predecessorMass prob₂ π.precedes self₂) η) q ν₂ σ B₂.1 := by
    unfold discNewCost discExpect
    dsimp only
    rw [ht₁, ht₂]
    exact hnew_eq
  have hold_le :
      (Finset.univ : Finset {A : K₁ // A ≠ self₁}).sup' ⟨B₁, Finset.mem_univ B₁⟩
          (fun A => discOldCost ct self₁ q ν₁ A.1) ≤
        (Finset.univ : Finset {A : K₂ // A ≠ self₂}).sup' ⟨B₂, Finset.mem_univ B₂⟩
          (fun A => discOldCost ct self₂ q ν₂ A.1) := by
    refine sup'_le_sup'_of_map _ _ _ _ _ _ fun A₁ _ => ?_
    have hA₂_ne : ι A₁.1 ≠ self₂ := by
      rw [← hself]; exact fun h => A₁.2 (hι h)
    have hA_eq :
        ∑ π₁, P₁ π₁ * ∑ j, ν₁ π₁ j *
            ct.eval (π₁.keyClass self₁) (if π₁.rank A₁.1 < π₁.rank self₁ then 1 else 0)
              q (meshPoint j.val) =
          ∑ π₂, P₂ π₂ * ∑ j, ν₂ π₂ j *
            ct.eval (π₂.keyClass self₂) (if π₂.rank (ι A₁.1) < π₂.rank self₂ then 1 else 0)
              q (meshPoint j.val) := by
      rw [hexp]
      refine Finset.sum_congr rfl fun π₂ _ => ?_
      simp only [hkey π₂, hrank π₂ A₁.1]
    exact ⟨⟨ι A₁.1, hA₂_ne⟩, Finset.mem_univ _, le_of_eq hA_eq⟩
  exact score_mono hbs hgain_eq' hold_le hnew_eq'

/-! ### The two exported bridge theorems -/

theorem meshTest_to_auxListTest
    (ct : CostTable) (η t p f : ℝ) (r : List ℝ)
    (h : MeshTestWithSurplus ct (rivalListProb t r) none
      (fun π => smoothedControl t (predecessorMass (rivalListProb t r) π.precedes none) η)
      p (1 - p) 1 (fun X => f * t * (1 - X))) :
    AuxListTestPassesWithEta ct η t p f r := by
  intro M hM
  have hiff := meshTestPassesWithSurplus_iff ct (none : Option (Fin M)) (rivalProfile t r M)
    η p (1 - p) 1 (fun X => f * t * (1 - X))
  have h1 : ((1 : Fin 2) : ℝ) = (1 : ℝ) := by norm_num
  rw [h1] at hiff
  refine hiff.mpr ?_
  refine meshTestWithSurplus_of_embed ct
    (rivalListProb t r) (extendSelectionWithPhantom (rivalProfile t r M))
    none (.base none) t η p (1 - p) 1 (fun X => f * t * (1 - X))
    (by linarith) rfl rfl ?_ h
  intro ⟨B₂, hB₂⟩
  -- Choose the image of the phantom `some none`: either `B₂` (if it's a padded zero rival) or `.phantom`.
  have mk_emb : ∀ (ph : WithPhantom (Option (Fin M))),
      (ph = .phantom ∨ ∃ j : Fin M, r.length ≤ j.val ∧ ph = .base (some j)) →
      let ι : Option (Option (Fin r.length)) → WithPhantom (Option (Fin M)) := fun u =>
        match u with
        | none => .base none
        | some none => ph
        | some (some j) => .base (some ⟨j.val, lt_of_lt_of_le j.isLt hM⟩)
      Function.Injective ι ∧
      ι none = .base none ∧
      (∀ u, extendSelectionWithPhantom (rivalProfile t r M) (ι u) = rivalListProb t r u) ∧
      (∀ w, (∀ u, ι u ≠ w) → extendSelectionWithPhantom (rivalProfile t r M) w = 0) := by
    intro ph hph
    dsimp only
    refine ⟨?_, rfl, ?_, ?_⟩
    · intro u₁ u₂ hu
      rcases u₁ with _ | (_ | j₁) <;> rcases u₂ with _ | (_ | j₂) <;>
        rcases hph with rfl | ⟨jp, hjp, rfl⟩ <;> simp_all [Fin.ext_iff] <;> omega
    · intro u
      rcases u with _ | (_ | j)
      · rfl
      · rcases hph with rfl | ⟨jp, hjp, rfl⟩
        · rfl
        · simp only [extendSelectionWithPhantom, rivalProfile, rivalListProb]
          exact List.getD_eq_default r 0 hjp
      · simp [extendSelectionWithPhantom, rivalProfile, rivalListProb]
    · intro w hw
      cases w with
      | phantom => rfl
      | base o =>
        cases o with
        | none => exact absurd rfl (hw none)
        | some j =>
          by_cases hj : j.val < r.length
          · exact absurd (by simp) (hw (some (some ⟨j.val, hj⟩)))
          · simp only [extendSelectionWithPhantom, rivalProfile]
            exact List.getD_eq_default r 0 (le_of_not_gt hj)
  cases B₂ with
  | phantom =>
    obtain ⟨hinj, hs, hpin, hpout⟩ := mk_emb .phantom (Or.inl rfl)
    exact ⟨_, ⟨some none, by simp⟩, hinj, hs, rfl, hpin, hpout⟩
  | base o =>
    cases o with
    | none => exact absurd rfl hB₂
    | some j =>
      by_cases hj : j.val < r.length
      · obtain ⟨hinj, hs, hpin, hpout⟩ := mk_emb .phantom (Or.inl rfl)
        exact ⟨_, ⟨some (some ⟨j.val, hj⟩), by simp⟩, hinj, hs, rfl, hpin, hpout⟩
      · obtain ⟨hinj, hs, hpin, hpout⟩ := mk_emb (.base (some j)) (Or.inr ⟨j, le_of_not_gt hj, rfl⟩)
        exact ⟨_, ⟨some none, by simp⟩, hinj, hs, rfl, hpin, hpout⟩

theorem meshTestPasses_of_def57
    (ct : CostTable) (η t p : ℝ) (r : List ℝ)
    (h : meshTestPasses ct (none : Option (Fin r.length)) (rivalProfile t r r.length)
      (fun π => smoothedControl t (alg1PredMass (rivalProfile t r r.length) π none) η)
      p (1 - p) 1) :
    MeshTestPasses ct (rivalListProb t r) none
      (fun π => smoothedControl t (predecessorMass (rivalListProb t r) π.precedes none) η)
      p (1 - p) 1 := by
  have h' : meshTestPassesWithSurplus ct (none : Option (Fin r.length)) (rivalProfile t r r.length)
      (fun π => smoothedControl (rivalProfile t r r.length none)
        (alg1PredMass (rivalProfile t r r.length) π none) η)
      p (1 - p) ((1 : Fin 2) : ℝ) (fun _ => 0) := by
    simpa [meshTestPasses, meshTestPassesWithGamma, lawTestPassesWithGamma,
      meshTestPassesWithSurplus, meshTestPassesWithSurplusWithGamma, lawTestPassesWithSurplus,
      rivalProfile] using h
  rw [meshTestPassesWithSurplus_iff] at h'
  unfold MeshTestPasses
  let ι : WithPhantom (Option (Fin r.length)) → Option (Option (Fin r.length))
    | .base none => none
    | .phantom => some none
    | .base (some j) => some (some j)
  refine meshTestWithSurplus_of_embed ct
    (extendSelectionWithPhantom (rivalProfile t r r.length)) (rivalListProb t r)
    (.base none) none t η p (1 - p) 1 (fun _ => 0)
    (by linarith) rfl rfl ?_ h'
  intro ⟨B₂, hB₂⟩
  have hinj : Function.Injective ι := by
    intro u₁ u₂ hu
    rcases u₁ with (_ | j₁) | _ <;> rcases u₂ with (_ | j₂) | _ <;> simp_all [ι]
  have hpin : ∀ u, rivalListProb t r (ι u) =
      extendSelectionWithPhantom (rivalProfile t r r.length) u := by
    intro u
    rcases u with (_ | j) | _
    · rfl
    · simp [ι, rivalListProb, extendSelectionWithPhantom, rivalProfile]
    · rfl
  have hpout : ∀ w, (∀ u, ι u ≠ w) → rivalListProb t r w = 0 := by
    intro w hw
    rcases w with _ | (_ | j)
    · exact absurd rfl (hw (.base none))
    · exact absurd rfl (hw .phantom)
    · exact absurd rfl (hw (.base (some j)))
  rcases B₂ with _ | (_ | j)
  · exact absurd rfl hB₂
  · exact ⟨ι, ⟨.phantom, by simp⟩, hinj, rfl, rfl, hpin, hpout⟩
  · exact ⟨ι, ⟨.base (some j), by simp⟩, hinj, rfl, rfl, hpin, hpout⟩

end UL.Proof_clm_a4_locating_rounded_lists.RaceT
