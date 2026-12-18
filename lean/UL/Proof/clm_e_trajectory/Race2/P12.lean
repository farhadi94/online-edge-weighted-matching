import Mathlib
import UL.Stmt.clm_e_trajectory
import UL.Proof.lem_4_2.Race2.History
import UL.Proof.lem_4_2.Race2.Measure

set_option autoImplicit false

namespace UL.Proof_clm_e_trajectory_Race2.P12

open MeasureTheory ProbabilityTheory Set Finset
open scoped Topology ENNReal NNReal ProbabilityTheory
open UL.Proof_lem_4_2_Race2

/-! ### Part 1: Piecewise-linear FTC and exact atom entry probability -/

lemma isPiecewiseLinearOnMesh_deriv_eq_sub
    {Z : ℝ → ℝ} (hZ : IsPiecewiseLinearOnMesh Z) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (deriv Z) volume a b ∧
      ∫ u in a..b, deriv Z u = Z b - Z a := by
  classical
  have hcont_all : ContinuousOn Z (Icc 0 1) := hZ.1
  have hpieces := hZ.2
  have hN_pos : (0 : ℝ) < (meshN : ℝ) := by norm_num [meshN]
  let idx (u : ℝ) : ℕ := min (meshN - 1) (Nat.floor (u * (meshN : ℝ)))
  have hidx_lt : ∀ u : ℝ, idx u < meshN := by
    intro u
    exact lt_of_le_of_lt (min_le_left _ _) (by decide : meshN - 1 < meshN)
  let α_of (k : ℕ) : ℝ :=
    if hk : k < meshN then Classical.choose (hpieces k hk) else 0
  let β_of (k : ℕ) : ℝ :=
    if hk : k < meshN then Classical.choose (Classical.choose_spec (hpieces k hk)) else 0
  have h_eq_on_mesh : ∀ (k : ℕ) (hk : k < meshN) {r : ℝ},
      r ∈ Icc (meshPoint k) (meshPoint (k + 1)) →
      Z r = α_of k * r + β_of k := by
    intro k hk r hr
    simp only [α_of, β_of, dif_pos hk]
    exact Classical.choose_spec (Classical.choose_spec (hpieces k hk)) r hr
  have h_mem_Ico : ∀ {u : ℝ}, 0 ≤ u → u < 1 →
      meshPoint (idx u) ≤ u ∧ u < meshPoint (idx u + 1) := by
    intro u hu0 hu1
    have huN_nonneg : 0 ≤ u * (meshN : ℝ) := mul_nonneg hu0 hN_pos.le
    have huN_lt : u * (meshN : ℝ) < (meshN : ℝ) := by
      simpa using mul_lt_mul_of_pos_right hu1 hN_pos
    have hfl_lt : Nat.floor (u * (meshN : ℝ)) < meshN :=
      (Nat.floor_lt huN_nonneg).mpr (by exact_mod_cast huN_lt)
    have hidx_eq : idx u = Nat.floor (u * (meshN : ℝ)) :=
      min_eq_right (Nat.le_pred_of_lt hfl_lt)
    rw [hidx_eq]
    constructor
    · rw [meshPoint, div_le_iff₀ hN_pos]
      exact Nat.floor_le huN_nonneg
    · rw [meshPoint, lt_div_iff₀ hN_pos]
      exact_mod_cast Nat.lt_floor_add_one (u * (meshN : ℝ))
  let Z' (u : ℝ) : ℝ := α_of (idx u)
  have h_right : ∀ u ∈ Ioo a b, HasDerivWithinAt Z (Z' u) (Ioi u) u := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans ha hu.1.le
    have hu1 : u < 1 := lt_of_lt_of_le hu.2 hb
    obtain ⟨h_le, h_lt⟩ := h_mem_Ico hu0 hu1
    have h_aff_win : HasDerivWithinAt (fun r => α_of (idx u) * r + β_of (idx u))
        (Z' u) (Ici u) u := by
      have hd : HasDerivAt (fun r => α_of (idx u) * r + β_of (idx u)) (Z' u) u := by
        simpa [Z'] using ((hasDerivAt_id u).const_mul (α_of (idx u))).add_const (β_of (idx u))
      exact hd.hasDerivWithinAt
    have h_eq_nhds : ∀ᶠ r in 𝓝[Ici u] u,
        Z r = α_of (idx u) * r + β_of (idx u) := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds h_lt] with r hr hru
      exact h_eq_on_mesh (idx u) (hidx_lt u) ⟨le_trans h_le hru, le_of_lt hr⟩
    have hu_eq : Z u = α_of (idx u) * u + β_of (idx u) :=
      h_eq_on_mesh (idx u) (hidx_lt u) ⟨h_le, h_lt.le⟩
    exact (h_aff_win.congr_of_eventuallyEq h_eq_nhds hu_eq).mono Ioi_subset_Ici_self
  have hidx_meas : Measurable idx :=
    Measurable.min measurable_const (Nat.measurable_floor.comp (measurable_id.mul_const _))
  have hZ'_meas : Measurable Z' := (measurable_from_top : Measurable α_of).comp hidx_meas
  let M : ℝ := (Finset.range meshN).sup' (by norm_num [meshN]) (fun k => |α_of k|)
  have hZ'_le : ∀ u, ‖Z' u‖ ≤ M := by
    intro u
    rw [Real.norm_eq_abs]
    exact Finset.le_sup' (fun k => |α_of k|) (Finset.mem_range.mpr (hidx_lt u))
  have hZ'_int : IntervalIntegrable Z' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (IntegrableOn.of_bound isCompact_Icc.measure_lt_top hZ'_meas.aestronglyMeasurable M
      (ae_of_all _ hZ'_le)).mono_set Ioc_subset_Icc_self
  let breaks : Finset ℝ := (Finset.range (meshN + 1)).image meshPoint
  have h_ae_notMem : ∀ᵐ u ∂volume, u ∉ (↑breaks : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (breaks.finite_toSet.measure_zero volume)
  have h_ae_eq : ∀ᵐ u ∂volume, u ∈ uIoc a b → Z' u = deriv Z u := by
    rw [uIoc_of_le hab]
    filter_upwards [h_ae_notMem] with u hu hIoc
    by_cases hu1 : u < 1
    · have hu0 : 0 ≤ u := le_trans ha hIoc.1.le
      obtain ⟨h_le, h_lt⟩ := h_mem_Ico hu0 hu1
      have hne : u ≠ meshPoint (idx u) := by
        intro heq
        exact hu (Finset.mem_coe.mpr (heq ▸ Finset.mem_image_of_mem _
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt (hidx_lt u)))))
      have h_gt : meshPoint (idx u) < u := lt_of_le_of_ne h_le (Ne.symm hne)
      have hd : HasDerivAt Z (Z' u) u := by
        have h_aff : HasDerivAt (fun r => α_of (idx u) * r + β_of (idx u)) (Z' u) u := by
          simpa [Z'] using ((hasDerivAt_id u).const_mul (α_of (idx u))).add_const (β_of (idx u))
        refine h_aff.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds h_gt h_lt] with r hr
        exact h_eq_on_mesh (idx u) (hidx_lt u) ⟨hr.1.le, hr.2.le⟩
      exact hd.deriv.symm
    · have hu_eq1 : u = 1 := le_antisymm (le_trans hIoc.2 hb) (not_lt.mp hu1)
      have h1_mem : (1 : ℝ) ∈ (↑breaks : Set ℝ) := by
        refine Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨meshN, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩)
        simp [meshPoint, meshN]
      exact False.elim (hu (hu_eq1 ▸ h1_mem))
  have h_deriv_int : IntervalIntegrable (deriv Z) volume a b :=
    hZ'_int.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr h_ae_eq)
  have h_ftc : ∫ u in a..b, Z' u = Z b - Z a :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
      (hcont_all.mono (Icc_subset_Icc ha hb)) h_right hZ'_int
  have h_congr : ∫ u in a..b, deriv Z u = ∫ u in a..b, Z' u :=
    (intervalIntegral.integral_congr_ae h_ae_eq).symm
  exact ⟨h_deriv_int, h_congr.trans h_ftc⟩

private lemma deriv_bounds_of_not_break
    {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hnot : u ∉ ((Finset.range (meshN + 1)).image meshPoint : Finset ℝ)) :
    0 ≤ deriv Z u ∧ deriv Z u ≤ x + t := by
  have hN_pos : (0 : ℝ) < (meshN : ℝ) := by norm_num [meshN]
  by_cases hlt1 : u < 1
  · let k := Nat.floor (u * (meshN : ℝ))
    have hk_lt : k < meshN :=
      (Nat.floor_lt (mul_nonneg hu0 hN_pos.le)).mpr (by
        exact_mod_cast (by simpa using mul_lt_mul_of_pos_right hlt1 hN_pos))
    have h_le : meshPoint k ≤ u := by
      rw [meshPoint, div_le_iff₀ hN_pos]
      exact Nat.floor_le (mul_nonneg hu0 hN_pos.le)
    have h_lt : u < meshPoint (k + 1) := by
      rw [meshPoint, lt_div_iff₀ hN_pos]
      exact_mod_cast Nat.lt_floor_add_one (u * (meshN : ℝ))
    have hne : u ≠ meshPoint k := fun heq =>
      hnot (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk_lt)))
    exact hZ.2.2.2.1 k hk_lt u ⟨lt_of_le_of_ne h_le (Ne.symm hne), h_lt⟩
  · have hu_eq1 : u = 1 := le_antisymm hu1 (not_lt.mp hlt1)
    exfalso
    apply hnot
    refine Finset.mem_image.mpr ⟨meshN, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
    simp [hu_eq1, meshPoint, meshN]

lemma atom_entry_prob_eq
    {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hy : 0 < x + t) :
    let y := x + t
    0 ≤ (Z b - Z a) / (y * (b - a)) ∧
    (Z b - Z a) / (y * (b - a)) ≤ 1 ∧
    (∫ ξ in (0 : ℝ)..1, deriv Z (a + ξ * (b - a)) / y) = (Z b - Z a) / (y * (b - a)) ∧
    (1 / (b - a)) * (∫ u in a..b, deriv Z u / y) = (Z b - Z a) / (y * (b - a)) := by
  intro y
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have h_ftc := isPiecewiseLinearOnMesh_deriv_eq_sub hZ.1 ha hab.le hb
  have h_int_eq :
      (∫ ξ in (0 : ℝ)..1, deriv Z (a + ξ * (b - a)) / y) = (Z b - Z a) / (y * (b - a)) := by
    have hcomm : (fun ξ : ℝ => deriv Z (a + ξ * (b - a)) / y) =
        (fun ξ : ℝ => y⁻¹ * deriv Z (a + (b - a) * ξ)) := by
      ext ξ; rw [mul_comm ξ (b - a), div_eq_inv_mul]
    rw [hcomm, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_mul (fun u => deriv Z u) hba_pos.ne' a]
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul, h_ftc.2]
    field_simp [hy.ne', hba_pos.ne']
  have h_int_u :
      (1 / (b - a)) * (∫ u in a..b, deriv Z u / y) = (Z b - Z a) / (y * (b - a)) := by
    rw [intervalIntegral.integral_div, h_ftc.2]
    field_simp [hy.ne', hba_pos.ne']
  let breaks : Finset ℝ := (Finset.range (meshN + 1)).image meshPoint
  have h_ae_notMem : ∀ᵐ u ∂volume, u ∉ (↑breaks : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (breaks.finite_toSet.measure_zero volume)
  have h_ae_mem : ∀ᵐ u ∂(volume.restrict (Ioc a b)), 0 ≤ deriv Z u ∧ deriv Z u ≤ y := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h_ae_notMem] with u hu hIoc
    exact deriv_bounds_of_not_break hZ (le_trans ha hIoc.1.le) (le_trans hIoc.2 hb)
      (fun hm => hu (Finset.mem_coe.mpr hm))
  have h_deriv_on : IntegrableOn (deriv Z) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp h_ftc.1
  have h_const_on : IntegrableOn (fun _ => y) (Ioc a b) volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).mono_set Ioc_subset_Icc_self
  have h_low : 0 ≤ ∫ u in a..b, deriv Z u := by
    rw [intervalIntegral.integral_of_le hab.le]
    have h_zero_on : Integrable (fun _ : ℝ => (0 : ℝ)) (volume.restrict (Ioc a b)) :=
      integrable_zero ℝ ℝ _
    simpa using integral_mono_ae h_zero_on h_deriv_on (h_ae_mem.mono fun _ h => h.1)
  have h_high : ∫ u in a..b, deriv Z u ≤ y * (b - a) := by
    rw [intervalIntegral.integral_of_le hab.le]
    have h_le := integral_mono_ae h_deriv_on h_const_on (h_ae_mem.mono fun _ h => h.2)
    have h_rhs : ∫ _u in Ioc a b, y = y * (b - a) := by
      simp [Real.volume_real_Ioc_of_le hab.le, smul_eq_mul, mul_comm]
    exact h_le.trans_eq h_rhs
  rw [h_ftc.2] at h_low h_high
  have h_denom : 0 < y * (b - a) := mul_pos hy hba_pos
  exact ⟨div_nonneg h_low h_denom.le, (div_le_one h_denom).mpr h_high, h_int_eq, h_int_u⟩

theorem part1 :
    ∀ (t x : ℝ) (Z : ℝ → ℝ) (a b : ℝ),
      0 < t → 0 ≤ x → x + t ≤ 1 →
      IsControl t x Z →
      0 ≤ a → a < b → b ≤ 1 →
      let y := x + t
      0 ≤ (Z b - Z a) / (y * (b - a)) ∧
      (Z b - Z a) / (y * (b - a)) ≤ 1 ∧
      (∫ ξ in (0 : ℝ)..1, deriv Z (a + ξ * (b - a)) / y) = (Z b - Z a) / (y * (b - a)) ∧
      (1 / (b - a)) * (∫ u in a..b, deriv Z u / y) = (Z b - Z a) / (y * (b - a)) := by
  intro t x Z a b ht hx _ hZ ha hab hb
  exact atom_entry_prob_eq hZ ha hab hb (by linarith)

/-! ### Pair-coin measure and `keyMeasure` product rearrangement -/

lemma atom_entry_pair_measure
    {t x y : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hy_pos : 0 < y) (hy_eq : y = x + t) :
    (uniformUnitMeasure.prod uniformUnitMeasure)
      {uz : ℝ × ℝ | uz.2 < deriv Z (a + uz.1 * (b - a)) / y} =
      ENNReal.ofReal ((Z b - Z a) / (y * (b - a))) := by
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let S : Set (ℝ × ℝ) := {uz | uz.2 < deriv Z (a + uz.1 * (b - a)) / y}
  have hS : MeasurableSet S := by
    refine measurableSet_lt measurable_snd ?_
    refine ((measurable_deriv Z).comp ?_).div_const y
    exact measurable_const.add (measurable_fst.mul_const (b - a))
  let f : ℝ × ℝ → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator hS
  have hf_int : Integrable f (uniformUnitMeasure.prod uniformUnitMeasure) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun uz => ?_)
    dsimp [f, Set.indicator]; split_ifs <;> norm_num
  have hreal : ((uniformUnitMeasure.prod uniformUnitMeasure) S).toReal =
      (Z b - Z a) / (y * (b - a)) := by
    have h1 : ((uniformUnitMeasure.prod uniformUnitMeasure) S).toReal =
        ∫ uz, f uz ∂(uniformUnitMeasure.prod uniformUnitMeasure) := by
      dsimp [f]
      rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    rw [h1, integral_prod f hf_int]
    let breaks : Finset ℝ := (Finset.range (meshN + 1)).image meshPoint
    let invBreaks : Finset ℝ := breaks.image (fun u => (u - a) / (b - a))
    have h_ae_ξ_vol : ∀ᵐ ξ ∂volume, a + ξ * (b - a) ∉ (↑breaks : Set ℝ) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp
        (invBreaks.finite_toSet.measure_zero volume)] with ξ hξ hmem
      apply hξ
      refine Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨a + ξ * (b - a), Finset.mem_coe.mp hmem, ?_⟩)
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hba_pos.ne']
    have h_ae_inner : ∀ᵐ ξ ∂uniformUnitMeasure,
        (∫ ζ, f (ξ, ζ) ∂uniformUnitMeasure) = deriv Z (a + ξ * (b - a)) / y := by
      rw [uniformUnitMeasure_eq_restrict, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [h_ae_ξ_vol] with ξ hξ hIcc
      have hu0 : 0 ≤ a + ξ * (b - a) := by nlinarith [hIcc.1]
      have hu1 : a + ξ * (b - a) ≤ 1 := by nlinarith [hIcc.2]
      have hbd := deriv_bounds_of_not_break hZ hu0 hu1 (fun hm => hξ (Finset.mem_coe.mpr hm))
      have hp0 : 0 ≤ deriv Z (a + ξ * (b - a)) / y := div_nonneg hbd.1 hy_pos.le
      have hp1 : deriv Z (a + ξ * (b - a)) / y ≤ 1 :=
        (div_le_one hy_pos).mpr (hy_eq ▸ hbd.2)
      have hind : (fun ζ : ℝ => f (ξ, ζ)) =
          (Set.Iio (deriv Z (a + ξ * (b - a)) / y)).indicator (fun _ => (1 : ℝ)) := by
        ext ζ; simp [f, S, Set.indicator]
      rw [hind, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one,
        ← uniformUnitMeasure_eq_restrict, uniformUnitMeasure_real_Iio hp0 hp1]
    rw [integral_congr_ae h_ae_inner, uniformUnitMeasure_eq_restrict,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    subst hy_eq
    exact (atom_entry_prob_eq hZ ha hab hb hy_pos).2.2.1
  rw [← hreal, ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma keyMeasure_prod_measurePreserving_pair (V : Type*) [Fintype V] :
    MeasurePreserving
      (fun q : (V → ℝ) × (V → ℝ) => fun j => (q.1 j, q.2 j))
      ((keyMeasure V).prod (keyMeasure V))
      (Measure.pi fun _ : V => uniformUnitMeasure.prod uniformUnitMeasure) := by
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  exact (measurePreserving_arrowProdEquivProdArrow ℝ ℝ V
    (fun _ => uniformUnitMeasure) (fun _ => uniformUnitMeasure)).symm _

lemma keyMeasure_prod_forall_pair {V : Type*} [Fintype V]
    (s : V → Set (ℝ × ℝ)) (hs : ∀ j, MeasurableSet (s j)) :
    ((keyMeasure V).prod (keyMeasure V)) {q | ∀ j, (q.1 j, q.2 j) ∈ s j} =
      ∏ j : V, (uniformUnitMeasure.prod uniformUnitMeasure) (s j) := by
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  have hmp := keyMeasure_prod_measurePreserving_pair V
  have hpi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have heq : {q : (V → ℝ) × (V → ℝ) | ∀ j, (q.1 j, q.2 j) ∈ s j} =
      (fun q : (V → ℝ) × (V → ℝ) => fun j => (q.1 j, q.2 j)) ⁻¹' Set.univ.pi s := by
    ext q; simp
  rw [heq, ← Measure.map_apply hmp.measurable hpi, hmp.map_eq, Measure.pi_pi]

/-! ### Simplex / predecessor mass helpers -/

lemma alg1PredMass_nonneg {n : ℕ} (act : SelectionAction n)
    (π : PermanentOrder (Option (Fin n))) (i : Option (Fin n)) :
    0 ≤ alg1PredMass act.d π i := by
  unfold alg1PredMass
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact act.d_mem_simplex.1 j
  · exact le_rfl

lemma alg1PredMass_add_d_le_one {n : ℕ} (act : SelectionAction n)
    (π : PermanentOrder (Option (Fin n))) (i : Option (Fin n)) :
    alg1PredMass act.d π i + act.d i ≤ 1 := by
  have hsum : ∑ j : Option (Fin n), act.d j = 1 := act.d_mem_simplex.2
  rw [← hsum]
  have hle : alg1PredMass act.d π i + act.d i =
      ∑ j : Option (Fin n), if π.rank j < π.rank i ∨ j = i then act.d j else 0 := by
    unfold alg1PredMass
    have hi : act.d i = ∑ j : Option (Fin n), if j = i then act.d j else 0 := by simp
    rw [hi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp
    · by_cases hlt : π.rank j < π.rank i <;> simp [hji, hlt]
  rw [hle]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · exact le_rfl
  · exact act.d_mem_simplex.1 j

/-! ### Single-vertex entry bit as a function of `(ξ i, ζ i)` -/

noncomputable def entryBitPair {n : ℕ} (st : SelectionState n) (act : SelectionAction n)
    (ω : st.Ω) (i : Option (Fin n)) (uz : ℝ × ℝ) : Bool :=
  open Classical in
  if 0 < act.d i then
    let x := alg1PredMass act.d (st.order ω) i
    let y := x + act.d i
    let U := st.condQuantile i ω uz.1
    if uz.2 < deriv (act.Z i (st.order ω)) U / y then true else false
  else false

lemma alg1EntryBit_eq_entryBitPair {n : ℕ} (st : SelectionState n) (act : SelectionAction n)
    (ω : st.Ω) (ξ ζ : Option (Fin n) → ℝ) (i : Option (Fin n)) :
    alg1EntryBit st act ω ξ ζ i = entryBitPair st act ω i (ξ i, ζ i) := by
  rfl

lemma measurable_entryBitPair {n : ℕ} (st : SelectionState n) (act : SelectionAction n)
    (ω : st.Ω) (i : Option (Fin n)) :
    Measurable (entryBitPair st act ω i) := by
  classical
  unfold entryBitPair
  by_cases hd : 0 < act.d i
  · simp only [hd, ↓reduceIte]
    have hU : Measurable (fun uz : ℝ × ℝ => st.condQuantile i ω uz.1) := by
      unfold SelectionState.condQuantile UL.condQuantile
      exact measurable_const.add (measurable_fst.mul_const _)
    have hs : MeasurableSet {uz : ℝ × ℝ |
        uz.2 < deriv (act.Z i (st.order ω)) (st.condQuantile i ω uz.1) /
          (alg1PredMass act.d (st.order ω) i + act.d i)} :=
      measurableSet_lt measurable_snd (((measurable_deriv _).comp hU).div_const _)
    exact Measurable.ite hs measurable_const measurable_const
  · simp only [hd, ↓reduceIte]
    exact measurable_const

/-! ### Part 2: Conditional entry probability in Algorithm 1 -/

theorem part2 :
    ∀ (n : ℕ) (history : List (Arrival n × SelectionAction n))
        (arr : Arrival n) (act : SelectionAction n)
        (i : Option (Fin n)) (h : VertexRecord n) (val : ℝ),
      let st := alg1Run n history
      let stNext := alg1Step st arr act
      letI := stNext.instMeasurableSpace
      0 < act.d i →
      0 < st.μ {ω | st.record ω i = h} →
      0 < condProb st.μ (fun ω => st.record ω i) h {ω | st.value ω i = val} →
      let a := condProb st.μ (fun ω => st.record ω i) h {ω | st.value ω i < val}
      let b := condProb st.μ (fun ω => st.record ω i) h {ω | st.value ω i ≤ val}
      let y := alg1PredMass act.d h.order i + act.d i
      let Z := act.Z i h.order
      0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      b - a = condProb st.μ (fun ω => st.record ω i) h {ω | st.value ω i = val} ∧
      (ProbabilityTheory.cond stNext.μ {p | st.record p.1 i = h ∧ st.value p.1 i = val}
          {p | alg1EntryBit st act p.1 p.2.1 p.2.2 i = true}).toReal =
        (Z b - Z a) / (y * (b - a)) ∧
      ∀ (bits : Option (Fin n) → Option Bool),
        0 < stNext.μ {p | st.record p.1 i = h ∧ st.value p.1 i = val ∧
          alg1EntryBefore h.order (alg1EntryBit st act p.1 p.2.1 p.2.2) i = bits} →
        (ProbabilityTheory.cond stNext.μ
            {p | st.record p.1 i = h ∧ st.value p.1 i = val ∧
              alg1EntryBefore h.order (alg1EntryBit st act p.1 p.2.1 p.2.2) i = bits}
            {p | alg1EntryBit st act p.1 p.2.1 p.2.2 i = true}).toReal =
          (Z b - Z a) / (y * (b - a)) := by
  classical
  intro n history arr act i h val
  intro st stNext hd hh_pos hval_pos a b y Z
  letI := stNext.instMeasurableSpace
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  letI := stNext.isProbabilityMeasure
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  haveI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) :=
    keyMeasure_isProbability (Option (Fin n))
  have hinv : StateInvariant st := stateInvariant_run n history
  let Hset : Set st.Ω := {ω | st.record ω i = h}
  have hHset_meas : MeasurableSet Hset := (hinv.meas_record i) (measurableSet_singleton h)
  let ν : Measure st.Ω := ProbabilityTheory.cond st.μ Hset
  haveI : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure hh_pos.ne'
  have hba_eq : b - a = condProb st.μ (fun ω => st.record ω i) h {ω | st.value ω i = val} := by
    have hdisj : Disjoint {ω : st.Ω | st.value ω i < val} {ω : st.Ω | st.value ω i = val} := by
      rw [Set.disjoint_left]; intro ω h1 h2; exact ne_of_lt h1 h2
    have hunion : {ω : st.Ω | st.value ω i ≤ val} =
        {ω : st.Ω | st.value ω i < val} ∪ {ω : st.Ω | st.value ω i = val} := by
      ext ω; simp [le_iff_lt_or_eq]
    have hm_eq : MeasurableSet {ω : st.Ω | st.value ω i = val} :=
      (hinv.meas_value i) (measurableSet_singleton val)
    have hadd := measureReal_union (μ := ν) hdisj hm_eq (measure_ne_top _ _) (measure_ne_top _ _)
    rw [← hunion] at hadd
    change ν.real {ω | st.value ω i ≤ val} - ν.real {ω | st.value ω i < val} =
      ν.real {ω | st.value ω i = val}
    linarith
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hab : a < b := by linarith
  have hb1 : b ≤ 1 := by
    change ν.real {ω | st.value ω i ≤ val} ≤ 1
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hx0 : 0 ≤ alg1PredMass act.d h.order i := alg1PredMass_nonneg act h.order i
  have hy_pos : 0 < y := by dsimp [y]; linarith
  have hZ : IsControl (act.d i) (alg1PredMass act.d h.order i) Z := act.isControl i h.order hd
  have hprob_bounds := atom_entry_prob_eq hZ ha0 hab hb1 hy_pos
  let q_real : ℝ := (Z b - Z a) / (y * (b - a))
  let q_enn : ℝ≥0∞ := ENNReal.ofReal q_real
  let E_i : Set (ℝ × ℝ) := {uz | uz.2 < deriv Z (a + uz.1 * (b - a)) / y}
  have hEi_meas : MeasurableSet E_i := by
    refine measurableSet_lt measurable_snd ?_
    exact ((measurable_deriv Z).comp
      (measurable_const.add (measurable_fst.mul_const (b - a)))).div_const y
  have hEi_prob : (uniformUnitMeasure.prod uniformUnitMeasure) E_i = q_enn :=
    atom_entry_pair_measure hZ ha0 hab hb1 hy_pos rfl
  let μ_coins : Measure ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) :=
    (keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))
  let C₀ : Set st.Ω := {ω | st.record ω i = h ∧ st.value ω i = val}
  have hC₀_meas : MeasurableSet C₀ :=
    hHset_meas.inter ((hinv.meas_value i) (measurableSet_singleton val))
  have hC₀_pos : 0 < st.μ C₀ := by
    by_contra hnot
    have h0 : st.μ C₀ = 0 := le_antisymm (not_lt.mp hnot) (zero_le _)
    have hc : condProb st.μ (fun ω => st.record ω i) h {ω | st.value ω i = val} = 0 := by
      unfold condProb
      rw [ProbabilityTheory.cond_apply hHset_meas]
      change ((st.μ Hset)⁻¹ * st.μ C₀).toReal = 0
      simp [h0]
    linarith
  have hslice_factor : ∀ (ω : st.Ω), ω ∈ C₀ →
      ∀ (S : Option (Fin n) → Set (ℝ × ℝ)),
        (∀ j, MeasurableSet (S j)) → S i = Set.univ →
        μ_coins {c | (∀ j, (c.1 j, c.2 j) ∈ S j) ∧ alg1EntryBit st act ω c.1 c.2 i = true} =
          μ_coins {c | ∀ j, (c.1 j, c.2 j) ∈ S j} * q_enn := by
    intro ω hω S hS hSi
    have hord : st.order ω = h.order := by
      rw [← hinv.order_eq ω i, hω.1]
    have hbit_iff : ∀ c : (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ),
        alg1EntryBit st act ω c.1 c.2 i = true ↔ (c.1 i, c.2 i) ∈ E_i := by
      intro c
      have hq : st.condQuantile i ω (c.1 i) = a + c.1 i * (b - a) := by
        unfold SelectionState.condQuantile UL.condQuantile
        dsimp only
        rw [hω.1, hω.2, hba_eq]
      simp only [alg1EntryBit, hd, ↓reduceIte, hord, hq, E_i, Set.mem_setOf_eq,
        ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
      rfl
    let S' : Option (Fin n) → Set (ℝ × ℝ) := Function.update S i E_i
    have hS'_meas : ∀ j, MeasurableSet (S' j) := by
      intro j
      by_cases hji : j = i
      · subst hji; simpa [S'] using hEi_meas
      · simpa [S', hji] using hS j
    have hset_eq : {c : (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ) |
        (∀ j, (c.1 j, c.2 j) ∈ S j) ∧ alg1EntryBit st act ω c.1 c.2 i = true} =
        {c | ∀ j, (c.1 j, c.2 j) ∈ S' j} := by
      ext c
      simp only [Set.mem_setOf_eq, hbit_iff]
      constructor
      · rintro ⟨hall, hi⟩ j
        by_cases hji : j = i
        · subst hji; simpa [S'] using hi
        · simpa [S', hji] using hall j
      · intro hall
        refine ⟨fun j => ?_, by simpa [S'] using hall i⟩
        by_cases hji : j = i
        · subst hji; simp [hSi]
        · simpa [S', hji] using hall j
    rw [hset_eq, keyMeasure_prod_forall_pair S' hS'_meas, keyMeasure_prod_forall_pair S hS]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (uniformUnitMeasure.prod uniformUnitMeasure) (S' j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => (uniformUnitMeasure.prod uniformUnitMeasure) (S j)) (Finset.mem_univ i)]
    have herase : ∏ j ∈ Finset.univ.erase i, (uniformUnitMeasure.prod uniformUnitMeasure) (S' j) =
        ∏ j ∈ Finset.univ.erase i, (uniformUnitMeasure.prod uniformUnitMeasure) (S j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [S', (Finset.mem_erase.mp hj).1]
    rw [herase]
    simp only [S', Function.update_self, hEi_prob, hSi, measure_univ, one_mul, mul_comm]
  have hcond_of_factor : ∀ (A : Set stNext.Ω),
      MeasurableSet A → 0 < stNext.μ A →
      stNext.μ (A ∩ {p | alg1EntryBit st act p.1 p.2.1 p.2.2 i = true}) =
        stNext.μ A * q_enn →
      (ProbabilityTheory.cond stNext.μ A
        {p | alg1EntryBit st act p.1 p.2.1 p.2.2 i = true}).toReal = q_real := by
    intro A hA hA_pos hfac
    rw [ProbabilityTheory.cond_apply hA, hfac, ← mul_assoc,
      ENNReal.inv_mul_cancel hA_pos.ne' (measure_ne_top _ _), one_mul]
    exact ENNReal.toReal_ofReal hprob_bounds.1
  let B : Set (st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ))) :=
    {p | alg1EntryBit st act p.1 p.2.1 p.2.2 i = true}
  have hB_meas : MeasurableSet B :=
    (measurable_alg1EntryBit st hinv act i) (measurableSet_singleton true)
  refine ⟨ha0, hab, hb1, hba_eq, ?_, ?_⟩
  · let A : Set (st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ))) :=
      {p | st.record p.1 i = h ∧ st.value p.1 i = val}
    have hA_eq : A = C₀ ×ˢ Set.univ := by ext ⟨ω, c⟩; simp [A, C₀]
    have hA_meas : MeasurableSet A := hA_eq ▸ hC₀_meas.prod MeasurableSet.univ
    have hA_pos : 0 < stNext.μ A := by
      change (st.μ.prod μ_coins) A > 0
      rw [hA_eq, Measure.prod_prod, measure_univ, mul_one]
      exact hC₀_pos
    refine hcond_of_factor A hA_meas hA_pos ?_
    change (st.μ.prod μ_coins) (A ∩ B) = (st.μ.prod μ_coins) A * q_enn
    rw [Measure.prod_apply (hA_meas.inter hB_meas), Measure.prod_apply hA_meas]
    have hcongr : ∀ ω : st.Ω,
        μ_coins (Prod.mk ω ⁻¹' (A ∩ B)) =
          μ_coins (Prod.mk ω ⁻¹' A) * q_enn := by
      intro ω
      by_cases hω : ω ∈ C₀
      · have h1 : Prod.mk ω ⁻¹' (A ∩ B) =
            {c | (∀ _j : Option (Fin n), (c.1 _j, c.2 _j) ∈ (Set.univ : Set (ℝ × ℝ))) ∧
              alg1EntryBit st act ω c.1 c.2 i = true} := by
          ext c; simp [A, B, hω.1, hω.2]
        have h2 : Prod.mk ω ⁻¹' A =
            {c | ∀ _j : Option (Fin n), (c.1 _j, c.2 _j) ∈ (Set.univ : Set (ℝ × ℝ))} := by
          ext c; simp [A, hω.1, hω.2]
        rw [h1, h2]
        exact hslice_factor ω hω (fun _ => Set.univ) (fun _ => MeasurableSet.univ) rfl
      · have h1 : Prod.mk ω ⁻¹' (A ∩ B) = ∅ := by
          ext c; simp [A, B, show ¬ (st.record ω i = h ∧ st.value ω i = val) from hω]
        have h2 : Prod.mk ω ⁻¹' A = ∅ := by
          ext c; simp [A, show ¬ (st.record ω i = h ∧ st.value ω i = val) from hω]
        simp [h1, h2]
    simp_rw [hcongr]
    exact lintegral_mul_const q_enn (measurable_measure_prodMk_left hA_meas)
  · intro bits hA_pos
    let A : Set (st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ))) :=
      {p | st.record p.1 i = h ∧ st.value p.1 i = val ∧
        alg1EntryBefore h.order (alg1EntryBit st act p.1 p.2.1 p.2.2) i = bits}
    have hbits_meas : MeasurableSet
        {p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
          alg1EntryBefore h.order (alg1EntryBit st act p.1 p.2.1 p.2.2) i = bits} := by
      have heq : {p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
          alg1EntryBefore h.order (alg1EntryBit st act p.1 p.2.1 p.2.2) i = bits} =
          ⋂ j : Option (Fin n),
            {p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
              (if h.order.rank j < h.order.rank i then
                some (alg1EntryBit st act p.1 p.2.1 p.2.2 j) else none) = bits j} := by
        ext p; simp [alg1EntryBefore, funext_iff]
      rw [heq]
      refine MeasurableSet.iInter fun j => ?_
      by_cases hlt : h.order.rank j < h.order.rank i
      · simp only [hlt, ↓reduceIte]
        cases hbj : bits j with
        | none => simp
        | some bv =>
          simp only [Option.some.injEq]
          exact (measurable_alg1EntryBit st hinv act j) (measurableSet_singleton bv)
      · simp only [hlt, ↓reduceIte]
        by_cases hbj : (none : Option Bool) = bits j <;> simp [hbj]
    have hA_meas : MeasurableSet A := by
      have heq : A = (C₀ ×ˢ Set.univ) ∩
          {p : st.Ω × ((Option (Fin n) → ℝ) × (Option (Fin n) → ℝ)) |
            alg1EntryBefore h.order (alg1EntryBit st act p.1 p.2.1 p.2.2) i = bits} := by
        ext ⟨ω, c⟩; simp [A, C₀, and_assoc]
      rw [heq]
      exact (hC₀_meas.prod MeasurableSet.univ).inter hbits_meas
    have hbits_i : bits i = none := by
      by_contra hne
      have hempty : A = ∅ := by
        ext p
        simp only [A, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ _ hbeq
        have := congrFun hbeq i
        simp [alg1EntryBefore] at this
        exact hne this.symm
      rw [show {p : stNext.Ω | st.record p.1 i = h ∧ st.value p.1 i = val ∧
          alg1EntryBefore h.order (alg1EntryBit st act p.1 p.2.1 p.2.2) i = bits} = ∅ from hempty,
        measure_empty] at hA_pos
      exact lt_irrefl 0 hA_pos
    refine hcond_of_factor A hA_meas hA_pos ?_
    change (st.μ.prod μ_coins) (A ∩ B) = (st.μ.prod μ_coins) A * q_enn
    rw [Measure.prod_apply (hA_meas.inter hB_meas), Measure.prod_apply hA_meas]
    have hcongr : ∀ ω : st.Ω,
        μ_coins (Prod.mk ω ⁻¹' (A ∩ B)) =
          μ_coins (Prod.mk ω ⁻¹' A) * q_enn := by
      intro ω
      by_cases hω : ω ∈ C₀
      · let S : Option (Fin n) → Set (ℝ × ℝ) := fun j =>
          if h.order.rank j < h.order.rank i then
            {uz | some (entryBitPair st act ω j uz) = bits j}
          else if bits j = none then Set.univ else ∅
        have hS_meas : ∀ j, MeasurableSet (S j) := by
          intro j
          dsimp [S]
          split_ifs with hlt
          · cases hbj : bits j with
            | none => simp
            | some bv =>
              simp only [Option.some.injEq]
              exact (measurable_entryBitPair st act ω j) (measurableSet_singleton bv)
          · exact MeasurableSet.univ
          · exact MeasurableSet.empty
        have hSi : S i = Set.univ := by simp [S, hbits_i]
        have hS_iff : ∀ c : (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ),
            alg1EntryBefore h.order (alg1EntryBit st act ω c.1 c.2) i = bits ↔
              ∀ j, (c.1 j, c.2 j) ∈ S j := by
          intro c
          rw [funext_iff]
          refine forall_congr' fun j => ?_
          dsimp [alg1EntryBefore, S]
          by_cases hlt : h.order.rank j < h.order.rank i
          · simp [hlt, alg1EntryBit_eq_entryBitPair]
          · by_cases hbj : bits j = none <;> simp [hlt, hbj, eq_comm]
        have h1 : Prod.mk ω ⁻¹' (A ∩ B) =
            {c | (∀ j, (c.1 j, c.2 j) ∈ S j) ∧ alg1EntryBit st act ω c.1 c.2 i = true} := by
          ext c; simp [A, B, hω.1, hω.2, hS_iff]
        have h2 : Prod.mk ω ⁻¹' A = {c | ∀ j, (c.1 j, c.2 j) ∈ S j} := by
          ext c; simp [A, hω.1, hω.2, hS_iff]
        rw [h1, h2]
        exact hslice_factor ω hω S hS_meas hSi
      · have h1 : Prod.mk ω ⁻¹' (A ∩ B) = ∅ := by
          ext c
          simp only [A, Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨hr, hv, _⟩, _⟩
          exact hω ⟨hr, hv⟩
        have h2 : Prod.mk ω ⁻¹' A = ∅ := by
          ext c
          simp only [A, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hr, hv, _⟩
          exact hω ⟨hr, hv⟩
        simp [h1, h2]
    simp_rw [hcongr]
    exact lintegral_mul_const q_enn (measurable_measure_prodMk_left hA_meas)

/-! ### Shared scan-foldl distribution lemma (for `P4`) -/

lemma bernoulliOfReal_true (p : ℝ) :
    ClmETrajectory.bernoulliOfReal p true = ENNReal.ofReal (max 0 (min 1 p)) := by
  unfold ClmETrajectory.bernoulliOfReal
  rw [PMF.bernoulli_apply]
  simp [ENNReal.ofReal_eq_coe_nnreal (le_max_left 0 (min 1 p))]

lemma bernoulliOfReal_true_of_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ClmETrajectory.bernoulliOfReal p true = ENNReal.ofReal p := by
  rw [bernoulliOfReal_true, min_eq_right hp1, max_eq_right hp0]

lemma bernoulliOfReal_false_eq_one_sub (p : ℝ) :
    ClmETrajectory.bernoulliOfReal p false = 1 - ClmETrajectory.bernoulliOfReal p true := by
  unfold ClmETrajectory.bernoulliOfReal
  simp [PMF.bernoulli_apply]

private def detScan {V : Type*} (χ : V → Bool) (l : List V) (init : Option V) : Option V :=
  l.foldl (fun cur i => if χ i then some i else cur) init

private lemma detScan_append {V : Type*} (χ : V → Bool) (l₁ l₂ : List V) (init : Option V) :
    detScan χ (l₁ ++ l₂) init = detScan χ l₂ (detScan χ l₁ init) :=
  List.foldl_append

private lemma detScan_eq_none_iff {V : Type*} (χ : V → Bool) (l : List V) :
    detScan χ l none = none ↔ ∀ j ∈ l, χ j = false := by
  induction l using List.reverseRecOn with
  | nil => simp [detScan]
  | append_singleton l i ih =>
    rw [detScan_append]
    simp only [detScan, List.foldl_cons, List.foldl_nil, List.mem_append, List.mem_singleton]
    cases hχ : χ i
    · simp [show l.foldl (fun cur i => if χ i then some i else cur) none = detScan χ l none from rfl,
        ih, or_imp, forall_and, hχ]
    · simp only [↓reduceIte, reduceCtorEq, false_iff]
      intro hall
      have := hall i (Or.inr rfl)
      simp [hχ] at this

private lemma detScan_eq_some_imp_mem_and_true {V : Type*} (χ : V → Bool) (l : List V) {v : V} :
    detScan χ l none = some v → v ∈ l ∧ χ v = true := by
  induction l using List.reverseRecOn with
  | nil => simp [detScan]
  | append_singleton l i ih =>
    rw [detScan_append]
    simp only [detScan, List.foldl_cons, List.foldl_nil]
    cases hχ : χ i
    · intro h
      obtain ⟨hm, ht⟩ := ih h
      exact ⟨List.mem_append_left _ hm, ht⟩
    · simp only [↓reduceIte, Option.some.injEq]
      rintro rfl
      exact ⟨by simp, hχ⟩

private lemma detScan_eq_some_of_not_mem {V : Type*} (χ : V → Bool) (l : List V)
    (init : Option V) {v : V} (hv : v ∉ l) :
    detScan χ l init = some v ↔ init = some v ∧ ∀ j ∈ l, χ j = false := by
  induction l using List.reverseRecOn with
  | nil => simp [detScan]
  | append_singleton l i ih =>
    have hvl : v ∉ l := fun h => hv (List.mem_append_left _ h)
    have hvi : v ≠ i := fun h => hv (by simp [h])
    rw [detScan_append]
    simp only [detScan, List.foldl_cons, List.foldl_nil, List.mem_append, List.mem_singleton]
    cases hχ : χ i
    · change detScan χ l init = some v ↔ _
      rw [ih hvl]
      simp [or_imp, forall_and, and_assoc, hχ]
    · simp only [↓reduceIte, Option.some.injEq, hvi.symm, false_iff, not_and]
      intro _ hall
      have := hall i (Or.inr rfl)
      simp [hχ] at this

private lemma detScan_append_cons_eq_some {V : Type*} (χ : V → Bool) (l₁ l₂ : List V) (v : V)
    (hv1 : v ∉ l₁) (hv2 : v ∉ l₂) :
    detScan χ (l₁ ++ v :: l₂) none = some v ↔ χ v = true ∧ ∀ j ∈ l₂, χ j = false := by
  rw [detScan_append]
  change detScan χ l₂ (if χ v then some v else detScan χ l₁ none) = some v ↔ _
  rw [detScan_eq_some_of_not_mem χ l₂ _ hv2]
  cases hχ : χ v
  · simp only [Bool.false_eq_true, ↓reduceIte, false_and, iff_false, not_and]
    intro h _
    exact hv1 (detScan_eq_some_imp_mem_and_true χ l₁ h).1
  · simp

lemma alg1Winner_eq_some_imp_entryBit {n : ℕ} (st : SelectionState n) (act : SelectionAction n)
    (ω : st.Ω) (ξ ζ : Option (Fin n) → ℝ) {j : Option (Fin n)}
    (h : alg1Winner st act ω ξ ζ = some j) :
    alg1EntryBit st act ω ξ ζ j = true :=
  (detScan_eq_some_imp_mem_and_true (alg1EntryBit st act ω ξ ζ) (st.order ω).scanOrder h).2

private noncomputable def pmfScan {V : Type*} (q : V → PMF Bool) (l : List V)
    (init : PMF (Option V)) : PMF (Option V) :=
  l.foldl (fun m_cur i => m_cur.bind fun cur => (q i).map fun b => if b then some i else cur) init

private lemma pmfScan_step_ne {V : Type*} [DecidableEq V] (q : V → PMF Bool)
    (m : PMF (Option V)) (i : V) {J : Option V} (hJ : J ≠ some i) :
    (m.bind fun cur => (q i).map fun b => if b then some i else cur) J = m J * q i false := by
  rw [PMF.bind_apply]
  have hterm : ∀ cur : Option V,
      m cur * ((q i).map fun b => if b then some i else cur) J =
        if cur = J then m J * q i false else 0 := by
    intro cur
    rw [PMF.map_apply, tsum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, hJ, zero_add]
    by_cases hc : cur = J
    · subst hc; simp
    · simp [hc, Ne.symm hc]
  simp_rw [hterm, tsum_ite_eq]

private lemma pmfScan_step_eq {V : Type*} [DecidableEq V] (q : V → PMF Bool)
    (m : PMF (Option V)) (i : V) (hm : m (some i) = 0) :
    (m.bind fun cur => (q i).map fun b => if b then some i else cur) (some i) = q i true := by
  rw [PMF.bind_apply]
  have hterm : ∀ cur : Option V,
      m cur * ((q i).map fun b => if b then some i else cur) (some i) = m cur * q i true := by
    intro cur
    by_cases hc : cur = some i
    · subst hc; simp [hm]
    · rw [PMF.map_apply, tsum_bool]
      simp [Ne.symm hc]
  simp_rw [hterm, ENNReal.tsum_mul_right, m.tsum_coe, one_mul]

private lemma pmfScan_eq_zero_of_not_mem {V : Type*} [DecidableEq V] (q : V → PMF Bool)
    (l : List V) {v : V} (hv : v ∉ l) :
    pmfScan q l (PMF.pure none) (some v) = 0 := by
  induction l using List.reverseRecOn with
  | nil => simp [pmfScan]
  | append_singleton l i ih =>
    have hvl : v ∉ l := fun h => hv (List.mem_append_left _ h)
    have hvi : (some v : Option V) ≠ some i := fun h => hv (by cases h; simp)
    unfold pmfScan
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [pmfScan_step_ne q _ i hvi]
    change pmfScan q l (PMF.pure none) (some v) * q i false = 0
    rw [ih hvl, zero_mul]

private lemma pmfScan_tail_mul {V : Type*} [DecidableEq V] (q : V → PMF Bool)
    (l : List V) (hl : l.Nodup) (init : PMF (Option V)) {J : Option V}
    (hJ : ∀ i ∈ l, J ≠ some i) :
    pmfScan q l init J = init J * ∏ j ∈ l.toFinset, q j false := by
  induction l using List.reverseRecOn with
  | nil => simp [pmfScan]
  | append_singleton l i ih =>
    have hnod := List.nodup_append.mp hl
    have hil : i ∉ l := fun h => hnod.2.2 i h i (by simp) rfl
    have hJl : ∀ j ∈ l, J ≠ some j := fun j hj => hJ j (List.mem_append_left _ hj)
    have hJi : J ≠ some i := hJ i (by simp)
    unfold pmfScan
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, pmfScan_step_ne q _ i hJi]
    change pmfScan q l init J * q i false = _
    rw [ih hnod.1 hJl, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      Finset.union_comm, Finset.insert_union, Finset.empty_union,
      Finset.prod_insert (by simpa using hil)]
    ring

theorem scan_foldl_pi_eq_pmf {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ i, MeasurableSpace (α i)]
    (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    (f : ∀ i, α i → Bool) (hf : ∀ i, Measurable (f i))
    (p : V → ℝ)
    (hp : ∀ i, ν i {x | f i x = true} = ClmETrajectory.bernoulliOfReal (p i) true)
    (l : List V) (hl : l.Nodup) (J : Option V) :
    Measure.pi ν {ω | l.foldl (fun cur i => if f i (ω i) then some i else cur) none = J} =
      (l.foldl (fun m_cur i =>
        m_cur.bind fun cur =>
          (ClmETrajectory.bernoulliOfReal (p i)).map fun b => if b then some i else cur)
        (PMF.pure none)) J := by
  let q : V → PMF Bool := fun i => ClmETrajectory.bernoulliOfReal (p i)
  have hpf : ∀ i, ν i {x | f i x = false} = q i false := by
    intro i
    have hcompl : {x | f i x = false} = {x | f i x = true}ᶜ := by
      ext x; cases f i x <;> simp
    have hmt : MeasurableSet {x | f i x = true} := (hf i) (measurableSet_singleton true)
    rw [hcompl, prob_compl_eq_one_sub hmt, hp i,
      bernoulliOfReal_false_eq_one_sub]
  change Measure.pi ν {ω | detScan (fun i => f i (ω i)) l none = J} =
    pmfScan q l (PMF.pure none) J
  cases J with
  | none =>
    have hset : {ω : ∀ i, α i | detScan (fun i => f i (ω i)) l none = none} =
        Set.univ.pi (fun i => if i ∈ l then {x | f i x = false} else Set.univ) := by
      ext ω
      simp only [Set.mem_setOf_eq, detScan_eq_none_iff, Set.mem_univ_pi]
      refine forall_congr' fun i => ?_
      by_cases hi : i ∈ l <;> simp [hi]
    rw [hset, Measure.pi_pi, pmfScan_tail_mul q l hl (PMF.pure none) (fun _ _ => by simp)]
    simp only [PMF.pure_apply, ↓reduceIte, one_mul]
    rw [← Finset.prod_subset (Finset.subset_univ l.toFinset)]
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [List.mem_toFinset.mp hi, hpf i]
    · intro i _ hi
      simp [show i ∉ l from fun h => hi (List.mem_toFinset.mpr h)]
  | some v =>
    by_cases hv : v ∈ l
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hv
      have hnod := List.nodup_append.mp hl
      have hnod_cons := List.nodup_cons.mp hnod.2.1
      have hv1 : v ∉ l₁ := fun h => hnod.2.2 v h v (by simp) rfl
      have hv2 : v ∉ l₂ := hnod_cons.1
      have hset : {ω : ∀ i, α i | detScan (fun i => f i (ω i)) (l₁ ++ v :: l₂) none = some v} =
          Set.univ.pi (fun i =>
            if i = v then {x | f i x = true}
            else if i ∈ l₂ then {x | f i x = false}
            else Set.univ) := by
        ext ω
        simp only [Set.mem_setOf_eq, detScan_append_cons_eq_some _ l₁ l₂ v hv1 hv2,
          Set.mem_univ_pi]
        constructor
        · rintro ⟨ht, hfl⟩ i
          by_cases hiv : i = v
          · subst hiv; simpa using ht
          · by_cases hi2 : i ∈ l₂ <;> simp [hiv, hi2, hfl]
        · intro hall
          refine ⟨by simpa using hall v, fun j hj => ?_⟩
          have hjv : j ≠ v := fun h => hv2 (h ▸ hj)
          simpa [hjv, hj] using hall j
      rw [hset, Measure.pi_pi]
      have hrhs : pmfScan q (l₁ ++ v :: l₂) (PMF.pure none) (some v) =
          q v true * ∏ j ∈ l₂.toFinset, q j false := by
        have happ : pmfScan q (l₁ ++ v :: l₂) (PMF.pure none) =
            pmfScan q l₂ ((pmfScan q l₁ (PMF.pure none)).bind fun cur =>
              (q v).map fun b => if b then some v else cur) := by
          simp [pmfScan, List.foldl_append]
        rw [happ, pmfScan_tail_mul q l₂ hnod_cons.2 _
          (fun j hj heq => hv2 (by cases heq; exact hj)),
          pmfScan_step_eq q _ v (pmfScan_eq_zero_of_not_mem q l₁ hv1)]
      rw [hrhs]
      rw [← Finset.prod_subset (Finset.subset_univ (insert v l₂.toFinset))]
      · rw [Finset.prod_insert (by simpa using hv2)]
        simp only [↓reduceIte, hp v]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hj2 : j ∈ l₂ := List.mem_toFinset.mp hj
        have hjv : j ≠ v := fun h => hv2 (h ▸ hj2)
        simp [hjv, hj2, hpf j]
      · intro i _ hi
        have hiv : i ≠ v := fun h => hi (by simp [h])
        have hi2 : i ∉ l₂ := fun h => hi (by simp [h])
        simp [hiv, hi2]
    · have hset : {ω : ∀ i, α i | detScan (fun i => f i (ω i)) l none = some v} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hv (detScan_eq_some_imp_mem_and_true _ l h).1
      rw [hset, measure_empty, pmfScan_eq_zero_of_not_mem q l hv]

lemma alg1Winner_coins_eq_simSampleWinner {n : ℕ}
    (st : SelectionState n) (s : ClmETrajectory.SimState n)
    (act : ClmETrajectory.RatAction n) (ω : st.Ω)
    (hord : ClmETrajectory.restrictOrder s.order = st.order ω)
    (hprob : ∀ i : Option (Fin n),
      (uniformUnitMeasure.prod uniformUnitMeasure)
        {uz | entryBitPair st act.toSelectionAction ω i uz = true} =
        ClmETrajectory.bernoulliOfReal (ClmETrajectory.simEntryProb s act i : ℝ) true)
    (J : Option (Option (Fin n))) :
    ((keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n))))
      {c | alg1Winner st act.toSelectionAction ω c.1 c.2 = J} =
      (ClmETrajectory.simSampleWinner s act) J := by
  haveI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  have hmp := keyMeasure_prod_measurePreserving_pair (Option (Fin n))
  let π := ClmETrajectory.restrictOrder s.order
  have hnodup : π.scanOrder.Nodup :=
    List.nodup_ofFn.mpr π.rank.symm.injective
  let f : Option (Fin n) → ℝ × ℝ → Bool := entryBitPair st act.toSelectionAction ω
  have hf : ∀ i, Measurable (f i) := measurable_entryBitPair st act.toSelectionAction ω
  let T : Set (Option (Fin n) → ℝ × ℝ) :=
    {u | π.scanOrder.foldl (fun cur i => if f i (u i) then some i else cur) none = J}
  have hT_meas : MeasurableSet T := by
    letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
    have hm : ∀ (l : List (Option (Fin n)))
        (init : (Option (Fin n) → ℝ × ℝ) → Option (Option (Fin n))),
        Measurable init →
        Measurable (fun u => l.foldl (fun cur i => if f i (u i) then some i else cur) (init u)) := by
      intro l
      induction l with
      | nil => intro init hi; exact hi
      | cons i rest ih =>
        intro init hi
        refine ih _ ?_
        refine Measurable.ite ?_ measurable_const hi
        exact ((hf i).comp (measurable_pi_apply i)) (measurableSet_singleton true)
    exact (hm π.scanOrder (fun _ => none) measurable_const) (t := {J}) trivial
  have hpre : {c : (Option (Fin n) → ℝ) × (Option (Fin n) → ℝ) |
      alg1Winner st act.toSelectionAction ω c.1 c.2 = J} =
      (fun q => fun j => (q.1 j, q.2 j)) ⁻¹' T := by
    ext c
    simp only [Set.mem_setOf_eq, Set.mem_preimage, T, alg1Winner, ← hord, π, f,
      alg1EntryBit_eq_entryBitPair]
  rw [hpre, ← Measure.map_apply hmp.measurable hT_meas, hmp.map_eq]
  exact scan_foldl_pi_eq_pmf (fun _ => uniformUnitMeasure.prod uniformUnitMeasure)
    f hf (fun i => (ClmETrajectory.simEntryProb s act i : ℝ)) hprob π.scanOrder hnodup J

end UL.Proof_clm_e_trajectory_Race2.P12
