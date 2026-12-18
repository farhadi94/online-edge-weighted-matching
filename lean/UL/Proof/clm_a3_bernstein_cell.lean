import UL.Stmt.clm_a3_bernstein_cell
import UL.Stmt.lem_5_1
import UL.Stmt.clm_a2_exposure_strips
import UL.Stmt.clm_a2_lower_poly
import UL.Stmt.clm_a3_envelope_split
set_option autoImplicit false

namespace UL

namespace Proof_clm_a3_bernstein_cell

open MeasureTheory Set

/-! ### Section 1: Mesh, piecewise-linear, and convex-envelope helpers -/

private lemma meshN_pos : 0 < meshN := by
  norm_num [meshN]

private lemma meshN_real_pos : (0 : ℝ) < (meshN : ℝ) :=
  Nat.cast_pos.mpr meshN_pos

private lemma meshPoint_injective : Function.Injective meshPoint := by
  intro a b hab
  unfold meshPoint at hab
  have h : (a : ℝ) = (b : ℝ) :=
    (div_left_inj' meshN_real_pos.ne').mp hab
  exact_mod_cast h

private lemma meshPoint_lt_succ (k : ℕ) : meshPoint k < meshPoint (k + 1) := by
  unfold meshPoint
  rw [div_lt_div_iff_of_pos_right meshN_real_pos]
  push_cast
  linarith

private lemma meshPoint_mem_Icc {k : ℕ} (hk : k ≤ meshN) :
    meshPoint k ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg k) meshN_real_pos.le, ?_⟩
  rw [meshPoint, div_le_one meshN_real_pos]
  exact_mod_cast hk

private lemma exists_mesh_interval {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k < meshN, x ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) := by
  have hNpos : (0 : ℝ) < (meshN : ℝ) := meshN_real_pos
  have hN0 : (meshN : ℝ) ≠ 0 := hNpos.ne'
  by_cases hx1 : x = 1
  · refine ⟨meshN - 1, Nat.sub_lt meshN_pos zero_lt_one, ?_⟩
    subst hx1
    refine ⟨?_, ?_⟩
    · rw [meshPoint, div_le_one hNpos]
      exact_mod_cast Nat.sub_le meshN 1
    · rw [meshPoint, Nat.sub_add_cancel (show 1 ≤ meshN from meshN_pos), div_self hN0]
  · have hx_lt : x < 1 := lt_of_le_of_ne hx.2 hx1
    let k := Nat.floor (x * (meshN : ℝ))
    have hk_nn : 0 ≤ x * (meshN : ℝ) := mul_nonneg hx.1 hNpos.le
    have hk_lt : k < meshN := by
      rw [Nat.floor_lt hk_nn]
      nlinarith
    refine ⟨k, hk_lt, ?_, ?_⟩
    · rw [meshPoint, div_le_iff₀ hNpos]
      exact Nat.floor_le hk_nn
    · rw [meshPoint, le_div_iff₀ hNpos]
      push_cast
      exact (Nat.lt_floor_add_one (x * (meshN : ℝ))).le

private lemma pwl_affine (a b : ℝ) : IsPiecewiseLinearOnMesh (fun x => a * x + b) := by
  refine ⟨(continuous_const.mul continuous_id |>.add continuous_const).continuousOn, ?_⟩
  intro k _
  exact ⟨a, b, fun _ _ => rfl⟩

private lemma pwl_add {f g : ℝ → ℝ} (hf : IsPiecewiseLinearOnMesh f)
    (hg : IsPiecewiseLinearOnMesh g) : IsPiecewiseLinearOnMesh (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun k hk => ?_⟩
  obtain ⟨a₁, b₁, h₁⟩ := hf.2 k hk
  obtain ⟨a₂, b₂, h₂⟩ := hg.2 k hk
  refine ⟨a₁ + a₂, b₁ + b₂, fun r hr => ?_⟩
  dsimp only
  rw [h₁ r hr, h₂ r hr]
  ring

private lemma pwl_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : IsPiecewiseLinearOnMesh f) :
    IsPiecewiseLinearOnMesh (fun x => c * f x) := by
  refine ⟨continuousOn_const.mul hf.1, fun k hk => ?_⟩
  obtain ⟨a, b, h⟩ := hf.2 k hk
  refine ⟨c * a, c * b, fun r hr => ?_⟩
  dsimp only
  rw [h r hr]
  ring

private lemma pwl_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IsPiecewiseLinearOnMesh (f i)) :
    IsPiecewiseLinearOnMesh (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using pwl_affine 0 0
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using pwl_add h1 h2

private lemma convexOn_affine (a b : ℝ) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => a * x + b) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ p q _ _ hpq => ?_⟩
  simp only [smul_eq_mul]
  have : a * (p * x + q * y) + b = p * (a * x + b) + q * (a * y + b) := by
    calc a * (p * x + q * y) + b
        = a * (p * x + q * y) + (p + q) * b := by rw [hpq, one_mul]
      _ = p * (a * x + b) + q * (a * y + b) := by ring
  exact this.le

private lemma convexOn_weighted_sum {ι : Type*} (s : Finset ι) {c : ι → ℝ} {f : ι → ℝ → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) (hf : ∀ i ∈ s, ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (f i)) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => ∑ i ∈ s, c i * f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using convexOn_const (0 : ℝ) (convex_Icc (0 : ℝ) 1)
  | @insert a s ha ih =>
    have h1 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => c a * f a x) := by
      simpa only [smul_eq_mul] using
        (hf a (Finset.mem_insert_self a s)).smul (hc a (Finset.mem_insert_self a s))
    have h2 := ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => c a * f a x + ∑ i ∈ s, c i * f i x) :=
      h1.add h2
    simpa only [Finset.sum_insert ha] using hadd

private lemma antitoneOn_weighted_sum {ι : Type*} (s : Finset ι) {c : ι → ℝ} {f : ι → ℝ → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) (hf : ∀ i ∈ s, AntitoneOn (f i) (Set.Icc (0 : ℝ) 1)) :
    AntitoneOn (fun x => ∑ i ∈ s, c i * f i x) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i hi hx hy hxy) (hc i hi)

private lemma polyA_eq_affine {V : Type*} (γ f : ℝ) (T : CostTable) (vtx : V)
    (d₀ d₁ : V → ℝ) (b₀ b₁ : ℝ) (qCorner : Fin 2 → Fin 2 → ℝ) (k : Fin 4) (j : Fin 2) :
    ∃ a b : ℝ, ClmA3BernsteinCell.polyA γ f T vtx d₀ d₁ b₀ b₁ qCorner k j =
      fun X => a * X + b := by
  let P := ClmA3BernsteinCell.polyA γ f T vtx d₀ d₁ b₀ b₁ qCorner k j
  refine ⟨P 1 - P 0, P 0, ?_⟩
  funext X
  dsimp only [P, ClmA3BernsteinCell.polyA]
  simp only [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun sEnd _ =>
    Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · dsimp only [ClmA3BernsteinCell.polyTermA]
    ring
  · ring

private lemma convex_le_pwl_of_mesh {h g : ℝ → ℝ}
    (hh : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) h) (hg : IsPiecewiseLinearOnMesh g)
    (hle : ∀ idx : Fin (meshN + 1), h (meshPoint idx.val) ≤ g (meshPoint idx.val))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : h x ≤ g x := by
  obtain ⟨k, hk, hxk⟩ := exists_mesh_interval hx
  obtain ⟨m, c, hmc⟩ := hg.2 k hk
  set a := meshPoint k
  set b := meshPoint (k + 1)
  have hab : a < b := meshPoint_lt_succ k
  have hba : 0 < b - a := sub_pos.mpr hab
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := meshPoint_mem_Icc hk.le
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := meshPoint_mem_Icc hk
  let t := (x - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxk.1) hba.le
  have ht1 : t ≤ 1 := (div_le_one hba).mpr (by linarith [hxk.2])
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hx_eq : (1 - t) * a + t * b = x := by
    dsimp only [t]
    field_simp [hba.ne']
    ring
  have hconv := hh.2 ha_mem hb_mem h1t ht0 (by ring)
  simp only [smul_eq_mul, hx_eq] at hconv
  have ha_le : h a ≤ g a := hle ⟨k, Nat.lt_succ_of_lt hk⟩
  have hb_le : h b ≤ g b := hle ⟨k + 1, Nat.succ_lt_succ hk⟩
  have hga : g a = m * a + c := hmc a ⟨le_rfl, hab.le⟩
  have hgb : g b = m * b + c := hmc b ⟨hab.le, le_rfl⟩
  have hgx : g x = m * x + c := hmc x hxk
  have hg_lin : (1 - t) * g a + t * g b = g x := by
    rw [hga, hgb, hgx, ← hx_eq]
    ring
  calc h x ≤ (1 - t) * h a + t * h b := hconv
    _ ≤ (1 - t) * g a + t * g b :=
        add_le_add (mul_le_mul_of_nonneg_left ha_le h1t) (mul_le_mul_of_nonneg_left hb_le ht0)
    _ = g x := hg_lin

private lemma lowerEnvOnMesh_le_of_pwl {y : Fin (meshN + 1) → ℝ} {g : ℝ → ℝ}
    (hg : IsPiecewiseLinearOnMesh g)
    (hy : ∀ idx : Fin (meshN + 1), y idx ≤ g (meshPoint idx.val))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ClmA3BernsteinCell.lowerEnvOnMesh y x ≤ g x := by
  unfold ClmA3BernsteinCell.lowerEnvOnMesh
  refine csSup_le ?_ ?_
  · let M := Finset.univ.inf' Finset.univ_nonempty y
    exact ⟨M, fun _ => M, convexOn_const M (convex_Icc 0 1),
      fun idx => Finset.inf'_le y (Finset.mem_univ idx), rfl⟩
  · rintro _ ⟨h, hh, hhy, rfl⟩
    exact convex_le_pwl_of_mesh hh hg (fun idx => (hhy idx).trans (hy idx)) hx

private lemma lowerEnvOnMesh_eq_self {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g) (hpwl : IsPiecewiseLinearOnMesh g)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ClmA3BernsteinCell.lowerEnvOnMesh (fun idx => g (meshPoint idx.val)) x = g x := by
  refine le_antisymm (lowerEnvOnMesh_le_of_pwl hpwl (fun _ => le_rfl) hx) ?_
  unfold ClmA3BernsteinCell.lowerEnvOnMesh
  refine le_csSup ?_ ⟨g, hconv, fun _ => le_rfl, rfl⟩
  refine ⟨g x, ?_⟩
  rintro _ ⟨h, hh, hhg, rfl⟩
  exact convex_le_pwl_of_mesh hh hpwl hhg hx

private lemma support_line_of_convex_pwl {Γ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) Γ)
    (hpwl : IsPiecewiseLinearOnMesh Γ)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ α β : ℝ, α + β * x₀ = Γ x₀ ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, α + β * x ≤ Γ x) ∧
      (AntitoneOn Γ (Set.Icc (0 : ℝ) 1) → β ≤ 0) := by
  obtain ⟨k, hk, hxk⟩ := exists_mesh_interval hx₀
  obtain ⟨m, c, hmc⟩ := hpwl.2 k hk
  set a := meshPoint k
  set b := meshPoint (k + 1)
  have hab : a < b := meshPoint_lt_succ k
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := meshPoint_mem_Icc hk.le
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := meshPoint_mem_Icc hk
  have hΓa : Γ a = m * a + c := hmc a ⟨le_rfl, hab.le⟩
  have hΓb : Γ b = m * b + c := hmc b ⟨hab.le, le_rfl⟩
  have hm_eq : m = (Γ b - Γ a) / (b - a) := by
    rw [hΓa, hΓb]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  refine ⟨c, m, ?_, ?_, ?_⟩
  · rw [hmc x₀ hxk]; ring
  · intro x hx
    rcases lt_trichotomy x a with hxa | rfl | hax
    · have hslope := hconv.slope_mono_adjacent hx hb_mem hxa hab
      have hxa' : 0 < a - x := sub_pos.mpr hxa
      rw [← hm_eq, div_le_iff₀ hxa'] at hslope
      linarith [hΓa]
    · linarith [hΓa]
    · rcases le_or_gt x b with hxb | hbx
      · rw [hmc x ⟨hax.le, hxb⟩]; linarith
      · have hslope := hconv.secant_mono ha_mem hb_mem hx hab.ne' hax.ne' hbx.le
        have hxa' : 0 < x - a := sub_pos.mpr hax
        rw [← hm_eq, le_div_iff₀ hxa'] at hslope
        linarith [hΓa]
  · intro hanti
    rw [hm_eq]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti ha_mem hb_mem hab.le))
      (sub_nonneg.mpr hab.le)

/-! ### Section 2: Mesh laws and finite-sum integration -/

private lemma meshPoints_measurableSet : MeasurableSet meshPoints := by
  have h : meshPoints = Set.range (fun idx : Fin (meshN + 1) => meshPoint idx.val) := by
    ext v
    simp only [meshPoints, mem_setOf_eq, mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
    · rintro ⟨idx, rfl⟩
      exact ⟨idx.val, Nat.le_of_lt_succ idx.isLt, rfl⟩
  rw [h]
  exact (Set.finite_range _).measurableSet

private lemma meshLaw_integral_eq {μ : Measure ℝ} (hμ : IsMeshLaw μ) (h : ℝ → ℝ) :
    ∫ v, h v ∂μ = ∑ idx : Fin (meshN + 1), μ.real {meshPoint idx.val} * h (meshPoint idx.val) := by
  haveI : IsProbabilityMeasure μ := hμ.1
  have hae : h =ᵐ[μ] fun v =>
      ∑ idx : Fin (meshN + 1),
        Set.indicator {meshPoint idx.val} (fun _ => h (meshPoint idx.val)) v := by
    filter_upwards [hμ.2] with v hv
    rcases hv with ⟨k, hk, rfl⟩
    symm
    rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩]
    · simp
    · intro idx _ hne
      have hne' : meshPoint k ≠ meshPoint idx.val := fun heq =>
        hne (Fin.ext (meshPoint_injective heq).symm)
      simp [Set.indicator_of_notMem, hne']
    · simp
  rw [integral_congr_ae hae, integral_finset_sum]
  · refine Finset.sum_congr rfl fun idx _ => ?_
    rw [integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul]
  · intro idx _
    exact (integrable_const _).indicator (measurableSet_singleton _)

private lemma meshLaw_weights_sum {μ : Measure ℝ} (hμ : IsMeshLaw μ) :
    ∑ idx : Fin (meshN + 1), μ.real {meshPoint idx.val} = 1 := by
  haveI : IsProbabilityMeasure μ := hμ.1
  have h := meshLaw_integral_eq hμ (fun _ => (1 : ℝ))
  simpa using h.symm

private lemma meshLaw_of_weights (p : Fin (meshN + 1) → ℝ)
    (hp0 : ∀ idx, 0 ≤ p idx) (hp1 : ∑ idx, p idx = 1) :
    ∃ μ : Measure ℝ, IsMeshLaw μ ∧
      ∀ h : ℝ → ℝ, ∫ v, h v ∂μ = ∑ idx : Fin (meshN + 1), p idx * h (meshPoint idx.val) := by
  let μ : Measure ℝ :=
    ∑ idx : Fin (meshN + 1), ENNReal.ofReal (p idx) • Measure.dirac (meshPoint idx.val)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun idx _ => hp0 idx), hp1, ENNReal.ofReal_one]
  have hsupp : ∀ᵐ v ∂μ, v ∈ meshPoints := by
    rw [ae_iff]
    change μ meshPointsᶜ = 0
    simp only [μ, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
      Measure.dirac_apply' _ meshPoints_measurableSet.compl, smul_eq_mul]
    refine Finset.sum_eq_zero fun idx _ => ?_
    have hmem : meshPoint idx.val ∈ meshPoints :=
      ⟨idx.val, Nat.le_of_lt_succ idx.isLt, rfl⟩
    simp [Set.indicator_of_notMem, hmem]
  have hμ : IsMeshLaw μ := ⟨hprob, hsupp⟩
  have hreal : ∀ idx : Fin (meshN + 1), μ.real {meshPoint idx.val} = p idx := by
    intro idx
    rw [Measure.real_def]
    have happ : μ {meshPoint idx.val} = ENNReal.ofReal (p idx) := by
      simp only [μ, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul]
      rw [Finset.sum_eq_single idx]
      · simp
      · intro j _ hji
        have hne : meshPoint j.val ≠ meshPoint idx.val := fun heq =>
          hji (Fin.ext (meshPoint_injective heq))
        simp [Set.indicator_of_notMem, hne]
      · simp
    rw [happ, ENNReal.toReal_ofReal (hp0 idx)]
  refine ⟨μ, hμ, fun h => ?_⟩
  rw [meshLaw_integral_eq hμ h]
  exact Finset.sum_congr rfl fun idx _ => by rw [hreal idx]

/-! ### Section 3: Permanent orders and `keyMeasureWithPhantom` -/

private lemma isProbabilityMeasure_uniformUnit : IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · simp [Real.volume_Icc]
  · simp [Real.volume_Icc]

private lemma uniformUnitMeasure_singleton (x : ℝ) : uniformUnitMeasure {x} = 0 := by
  unfold uniformUnitMeasure
  rw [ProbabilityTheory.cond_apply measurableSet_Icc]
  have h0 : volume (Set.Icc (0 : ℝ) 1 ∩ {x}) = 0 :=
    measure_mono_null Set.inter_subset_right (measure_singleton x)
  simp [h0]

private lemma isProbabilityMeasure_key (W : Type*) [Fintype W] :
    IsProbabilityMeasure (keyMeasure W) := by
  haveI := isProbabilityMeasure_uniformUnit
  dsimp [keyMeasure]
  infer_instance

private lemma isProbabilityMeasure_keyWithPhantom (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasureWithPhantom V) := by
  haveI := isProbabilityMeasure_uniformUnit
  haveI := isProbabilityMeasure_key V
  dsimp [keyMeasureWithPhantom]
  infer_instance

private def splitCoordEquiv {W : Type*} [DecidableEq W] (i : W) :
    (W → ℝ) ≃ᵐ ℝ × ({j : W // j ≠ i} → ℝ) where
  toFun θ := (θ i, fun j => θ j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv θ := by
    funext j
    by_cases h : j = i <;> simp [h]
  right_inv p := by
    rcases p with ⟨x, f⟩
    exact Prod.ext (by simp) (funext fun j => by simp [j.2])
  measurable_toFun :=
    (measurable_pi_apply i).prodMk (measurable_pi_lambda _ fun j => measurable_pi_apply j.1)
  measurable_invFun :=
    measurable_pi_lambda _ fun j => by
      by_cases h : j = i
      · simpa [h] using measurable_fst
      · simpa [h] using (measurable_pi_apply (⟨j, h⟩ : {j : W // j ≠ i})).comp measurable_snd

private lemma measurePreserving_splitCoord {W : Type*} [Fintype W] [DecidableEq W] (i : W) :
    MeasurePreserving (splitCoordEquiv i) (keyMeasure W)
      (uniformUnitMeasure.prod (keyMeasure {j : W // j ≠ i})) := by
  haveI := isProbabilityMeasure_uniformUnit
  haveI := isProbabilityMeasure_key W
  haveI := isProbabilityMeasure_key {j : W // j ≠ i}
  have hsymm : MeasurePreserving (splitCoordEquiv i).symm
      (uniformUnitMeasure.prod (keyMeasure {j : W // j ≠ i})) (keyMeasure W) := by
    refine ⟨(splitCoordEquiv i).symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (splitCoordEquiv i).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (splitCoordEquiv i).symm ⁻¹' Set.univ.pi s =
        s i ×ˢ Set.univ.pi (fun j : {j : W // j ≠ i} => s j.1) := by
      ext ⟨x, f⟩
      simp only [mem_preimage, mem_univ_pi, mem_prod, splitCoordEquiv,
        MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk]
      constructor
      · intro h
        refine ⟨by simpa using h i, fun j => ?_⟩
        simpa [dif_neg j.2] using h j.1
      · rintro ⟨hi, hf⟩ j
        by_cases hji : j = i
        · subst hji; simpa using hi
        · simpa [dif_neg hji] using hf ⟨j, hji⟩
    rw [hpre, Measure.prod_prod,
      show keyMeasure {j : W // j ≠ i} = Measure.pi (fun _ => uniformUnitMeasure) from rfl,
      Measure.pi_pi]
    symm
    let e : Option {j : W // j ≠ i} ≃ W :=
      { toFun := fun o => o.elim i Subtype.val
        invFun := fun j => if h : j = i then none else some ⟨j, h⟩
        left_inv := fun o => by cases o with | none => simp | some x => simp [x.2]
        right_inv := fun j => by by_cases h : j = i <;> simp [h] }
    rw [← Fintype.prod_equiv e (fun o => uniformUnitMeasure (s (e o)))
      (fun j => uniformUnitMeasure (s j)) (fun _ => rfl), Fintype.prod_option]
    rfl
  exact hsymm.symm (splitCoordEquiv i).symm

private lemma keyMeasure_eq_zero_of_ne {W : Type*} [Fintype W] {u v : W} (huv : u ≠ v) :
    keyMeasure W {θ : W → ℝ | θ u = θ v} = 0 := by
  classical
  haveI := isProbabilityMeasure_uniformUnit
  haveI := isProbabilityMeasure_key {j : W // j ≠ u}
  have hmp := measurePreserving_splitCoord u
  have hpre : {θ : W → ℝ | θ u = θ v} =
      (splitCoordEquiv u) ⁻¹' {p : ℝ × ({j : W // j ≠ u} → ℝ) | p.1 = p.2 ⟨v, huv.symm⟩} := rfl
  rw [hpre]
  have hmset : MeasurableSet {p : ℝ × ({j : W // j ≠ u} → ℝ) | p.1 = p.2 ⟨v, huv.symm⟩} :=
    measurableSet_eq_fun measurable_fst
      ((measurable_pi_apply (⟨v, huv.symm⟩ : {j : W // j ≠ u})).comp measurable_snd)
  rw [hmp.measure_preimage hmset.nullMeasurableSet, Measure.prod_apply_symm hmset]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hmset)).mpr ?_
  filter_upwards with f
  exact uniformUnitMeasure_singleton (f ⟨v, huv.symm⟩)

private lemma keyMeasure_ae_injective (W : Type*) [Fintype W] :
    ∀ᵐ θ ∂keyMeasure W, Function.Injective θ := by
  classical
  have h_all : ∀ᵐ θ ∂keyMeasure W, ∀ u v : W, u ≠ v → θ u ≠ θ v := by
    rw [ae_all_iff]; intro u; rw [ae_all_iff]; intro v
    by_cases huv : u = v
    · exact ae_of_all _ fun _ h => absurd huv h
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (keyMeasure_eq_zero_of_ne huv)] with θ hθ _
      exact hθ
  filter_upwards [h_all] with θ hθ u v heq
  by_contra hne
  exact hθ u v hne heq

private lemma measurable_extendKeysWithPhantom {V : Type*} :
    Measurable (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) :=
  measurable_pi_lambda _ fun w => match w with
    | .base v => (measurable_pi_apply v).comp measurable_fst
    | .phantom => measurable_snd

private lemma measurePreserving_extendKeysWithPhantom {V : Type*} [Fintype V] :
    MeasurePreserving (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2)
      (keyMeasureWithPhantom V) (keyMeasure (WithPhantom V)) := by
  classical
  haveI := isProbabilityMeasure_uniformUnit
  haveI := isProbabilityMeasure_key V
  haveI := isProbabilityMeasure_key (WithPhantom V)
  have hmeas := measurable_extendKeysWithPhantom (V := V)
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (fun v : V => s (.base v))) ×ˢ s .phantom := by
    ext ⟨θ, θp⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h; exact ⟨fun v => h (.base v), h .phantom⟩
    · rintro ⟨hb, hp⟩ w; cases w with | base v => exact hb v | phantom => exact hp
  rw [keyMeasureWithPhantom, hpre, Measure.prod_prod,
    show keyMeasure V = Measure.pi (fun _ => uniformUnitMeasure) from rfl,
    Measure.pi_pi]
  symm
  rw [Fintype.prod_equiv (WithPhantom.equivOption V)
    (fun w => uniformUnitMeasure (s w))
    (fun o => uniformUnitMeasure (s ((WithPhantom.equivOption V).symm o)))
    (fun w => by simp),
    Fintype.prod_option, mul_comm]
  rfl

private lemma ae_injective_extendKeysWithPhantom (V : Type*) [Fintype V] :
    ∀ᵐ p ∂keyMeasureWithPhantom V, Function.Injective (extendKeysWithPhantom p.1 p.2) :=
  (measurePreserving_extendKeysWithPhantom (V := V)).quasiMeasurePreserving.ae
    (keyMeasure_ae_injective (WithPhantom V))

private lemma order_equiv_fin_unique {W : Type*} [Fintype W]
    (r₁ r₂ : W ≃ Fin (Fintype.card W))
    (h : ∀ u v : W, r₁ u < r₁ v ↔ r₂ u < r₂ v) : r₁ = r₂ := by
  let e : Fin (Fintype.card W) ≃o Fin (Fintype.card W) :=
    { toEquiv := r₁.symm.trans r₂
      map_rel_iff' := fun {a b} => by
        simp only [Equiv.trans_apply, ← not_lt]
        exact not_congr ((h _ _).symm.trans (by simp)) }
  have hid : e = OrderIso.refl _ := Subsingleton.elim _ _
  apply Equiv.ext
  intro x
  have hx := congrArg (fun f : Fin (Fintype.card W) ≃o Fin (Fintype.card W) => f (r₁ x)) hid
  simpa [e] using hx.symm

private lemma permanentOrderOfKeys_lt_iff {W : Type*} [Fintype W] (θ : W → ℝ) (u v : W) :
    (permanentOrderOfKeys θ).rank u < (permanentOrderOfKeys θ).rank v ↔
      θ u < θ v ∨ (θ u = θ v ∧ Fintype.equivFin W u < Fintype.equivFin W v) := by
  let e₀ : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let f : W → Lex (ℝ × Fin (Fintype.card W)) := fun w => toLex (θ w, e₀ w)
  have h_inj : Function.Injective f := fun a b hab =>
    e₀.injective (Prod.ext_iff.mp (ofLex.injective hab)).2
  letI : LinearOrder W := LinearOrder.lift' f h_inj
  have hiff : (permanentOrderOfKeys θ).rank u < (permanentOrderOfKeys θ).rank v ↔ f u < f v :=
    (monoEquivOfFin W rfl).symm.lt_iff_lt
  rw [hiff, Prod.Lex.lt_iff]
  rfl

private lemma permanentOrderOfKeys_lt_iff_of_inj {W : Type*} [Fintype W] {θ : W → ℝ}
    (hθ : Function.Injective θ) (u v : W) :
    (permanentOrderOfKeys θ).rank u < (permanentOrderOfKeys θ).rank v ↔ θ u < θ v := by
  rw [permanentOrderOfKeys_lt_iff]
  constructor
  · rintro (hlt | ⟨heq, hlt'⟩)
    · exact hlt
    · have : u = v := hθ heq; subst this; exact (lt_irrefl _ hlt').elim
  · exact Or.inl

private lemma baseOrderOfExt_lt_iff {V : Type*} [Fintype V]
    (πExt : PermanentOrder (WithPhantom V)) (u v : V) :
    (ClmA3BernsteinCell.baseOrderOfExt πExt).rank u <
      (ClmA3BernsteinCell.baseOrderOfExt πExt).rank v ↔
      πExt.rank (.base u) < πExt.rank (.base v) := by
  let f : V → Fin (Fintype.card (WithPhantom V)) := fun w => πExt.rank (.base w)
  have hInj : Function.Injective f := fun _ _ hab => by
    have := πExt.rank.injective hab
    cases this
    rfl
  letI : LinearOrder V := LinearOrder.lift' f hInj
  exact (monoEquivOfFin V rfl).symm.lt_iff_lt

private lemma baseOrderOfExt_extended_of_inj {V : Type*} [Fintype V]
    {θ : V → ℝ} {θ_ph : ℝ}
    (hinj : Function.Injective (extendKeysWithPhantom θ θ_ph)) :
    ClmA3BernsteinCell.baseOrderOfExt (extendedPermanentOrder θ θ_ph) =
      permanentOrderOfKeys θ := by
  have hθ : Function.Injective θ := fun a b hab => by
    have := hinj (a₁ := .base a) (a₂ := .base b) hab
    cases this
    rfl
  have hr : (ClmA3BernsteinCell.baseOrderOfExt (extendedPermanentOrder θ θ_ph)).rank =
      (permanentOrderOfKeys θ).rank := by
    refine order_equiv_fin_unique _ _ fun u v => ?_
    rw [baseOrderOfExt_lt_iff, extendedPermanentOrder,
      permanentOrderOfKeys_lt_iff_of_inj hinj, permanentOrderOfKeys_lt_iff_of_inj hθ]
    rfl
  have hk : (ClmA3BernsteinCell.baseOrderOfExt (extendedPermanentOrder θ θ_ph)).keyClass =
      (permanentOrderOfKeys θ).keyClass := rfl
  cases h1 : ClmA3BernsteinCell.baseOrderOfExt (extendedPermanentOrder θ θ_ph)
  cases h2 : permanentOrderOfKeys θ
  simp_all

private lemma extRivalBit_extended_of_inj {V : Type*} [Fintype V] (vtx : V)
    {θ : V → ℝ} {θ_ph : ℝ}
    (hinj : Function.Injective (extendKeysWithPhantom θ θ_ph)) (A : WithPhantom V) :
    ClmA3BernsteinCell.extRivalBit vtx (extendedPermanentOrder θ θ_ph) A =
      rivalIndicatorWithPhantom (permanentOrderOfKeys θ) θ θ_ph A vtx := by
  have hθ : Function.Injective θ := fun a b hab => by
    have := hinj (a₁ := .base a) (a₂ := .base b) hab
    cases this
    rfl
  have hiff : (extendedPermanentOrder θ θ_ph).precedes A (.base vtx) ↔
      rivalPrecedes (permanentOrderOfKeys θ) θ θ_ph A vtx := by
    cases A with
    | base u =>
      change (permanentOrderOfKeys (extendKeysWithPhantom θ θ_ph)).rank (.base u) <
          (permanentOrderOfKeys (extendKeysWithPhantom θ θ_ph)).rank (.base vtx) ↔
        (permanentOrderOfKeys θ).rank u < (permanentOrderOfKeys θ).rank vtx
      rw [permanentOrderOfKeys_lt_iff_of_inj hinj, permanentOrderOfKeys_lt_iff_of_inj hθ]
      rfl
    | phantom =>
      change (permanentOrderOfKeys (extendKeysWithPhantom θ θ_ph)).rank .phantom <
          (permanentOrderOfKeys (extendKeysWithPhantom θ θ_ph)).rank (.base vtx) ↔
        θ_ph < θ vtx
      rw [permanentOrderOfKeys_lt_iff_of_inj hinj]
      rfl
  unfold ClmA3BernsteinCell.extRivalBit rivalIndicatorWithPhantom
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · rfl

private lemma measurableSet_permanentOrderOfKeys_eq {W : Type*} [Fintype W]
    (π : PermanentOrder W) :
    MeasurableSet {θ : W → ℝ | permanentOrderOfKeys θ = π} := by
  classical
  have hcls : ∀ c : KeyClass, MeasurableSet {x : ℝ | keyClassOfKey x = c} := by
    letI : MeasurableSpace KeyClass := ⊤
    have hm : Measurable keyClassOfKey := by
      unfold keyClassOfKey
      refine Measurable.ite measurableSet_Iio measurable_const ?_
      refine Measurable.ite measurableSet_Iio measurable_const ?_
      exact Measurable.ite measurableSet_Iio measurable_const measurable_const
    intro c
    change MeasurableSet (keyClassOfKey ⁻¹' {c})
    exact hm trivial
  let e₀ : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  have heq : {θ : W → ℝ | permanentOrderOfKeys θ = π} =
      (⋂ v : W, {θ : W → ℝ | keyClassOfKey (θ v) = π.keyClass v}) ∩
      (⋂ u : W, ⋂ v : W, {θ : W → ℝ |
        π.rank u < π.rank v ↔ θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)}) := by
    ext θ
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro rfl
      exact ⟨fun _ => rfl, fun u v => permanentOrderOfKeys_lt_iff θ u v⟩
    · rintro ⟨hk, hord⟩
      have hr : (permanentOrderOfKeys θ).rank = π.rank :=
        order_equiv_fin_unique _ _ fun u v =>
          (permanentOrderOfKeys_lt_iff θ u v).trans (hord u v).symm
      have hkc : (permanentOrderOfKeys θ).keyClass = π.keyClass := funext hk
      cases h1 : permanentOrderOfKeys θ
      cases π
      simp_all
  rw [heq]
  refine MeasurableSet.inter
    (MeasurableSet.iInter fun v => by
      change MeasurableSet ((fun θ : W → ℝ => θ v) ⁻¹' {x : ℝ | keyClassOfKey x = π.keyClass v})
      exact measurable_pi_apply v (hcls (π.keyClass v)))
    (MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_)
  have hrel : MeasurableSet {θ : W → ℝ | θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)} := by
    by_cases h : e₀ u < e₀ v
    · have hs : {θ : W → ℝ | θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)} =
          {θ : W → ℝ | θ u < θ v} ∪ {θ : W → ℝ | θ u = θ v} := by
        ext θ; simp [h]
      rw [hs]
      exact (measurableSet_lt (measurable_pi_apply u) (measurable_pi_apply v)).union
        (measurableSet_eq_fun (measurable_pi_apply u) (measurable_pi_apply v))
    · have hs : {θ : W → ℝ | θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)} =
          {θ : W → ℝ | θ u < θ v} := by
        ext θ; simp [h]
      rw [hs]
      exact measurableSet_lt (measurable_pi_apply u) (measurable_pi_apply v)
  by_cases huv : π.rank u < π.rank v
  · simpa only [huv, true_iff] using hrel
  · have hs : {θ : W → ℝ | π.rank u < π.rank v ↔ θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)} =
        {θ : W → ℝ | θ u < θ v ∨ (θ u = θ v ∧ e₀ u < e₀ v)}ᶜ := by
      ext θ; simp [huv]
    rw [hs]
    exact hrel.compl

private lemma measurableSet_extendedPermanentOrder_eq {V : Type*} [Fintype V]
    (πExt : PermanentOrder (WithPhantom V)) :
    MeasurableSet {p : (V → ℝ) × ℝ | extendedPermanentOrder p.1 p.2 = πExt} := by
  change MeasurableSet ((fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) ⁻¹'
    {θ : WithPhantom V → ℝ | permanentOrderOfKeys θ = πExt})
  exact measurable_extendKeysWithPhantom (measurableSet_permanentOrderOfKeys_eq πExt)

private lemma integral_keyWithPhantom_extOrder {V : Type*} [Fintype V] [DecidableEq V]
    (F : PermanentOrder (WithPhantom V) → ℝ) :
    ∫ p : (V → ℝ) × ℝ, F (extendedPermanentOrder p.1 p.2) ∂(keyMeasureWithPhantom V) =
      ∑ πExt : PermanentOrder (WithPhantom V),
        ClmA3BernsteinCell.extOrderProb πExt * F πExt := by
  haveI := isProbabilityMeasure_keyWithPhantom V
  have hfun : (fun p : (V → ℝ) × ℝ => F (extendedPermanentOrder p.1 p.2)) =
      fun p => ∑ πExt : PermanentOrder (WithPhantom V),
        Set.indicator {q : (V → ℝ) × ℝ | extendedPermanentOrder q.1 q.2 = πExt}
          (fun _ => F πExt) p := by
    funext p
    symm
    rw [Finset.sum_eq_single (extendedPermanentOrder p.1 p.2)]
    · simp
    · intro πExt _ hne
      simp [Set.indicator_of_notMem, hne.symm]
    · simp
  rw [hfun, integral_finset_sum]
  · refine Finset.sum_congr rfl fun πExt _ => ?_
    rw [integral_indicator_const _ (measurableSet_extendedPermanentOrder_eq πExt), smul_eq_mul]
    rfl
  · intro πExt _
    exact (integrable_const _).indicator (measurableSet_extendedPermanentOrder_eq πExt)

private lemma sum_extOrderProb {V : Type*} [Fintype V] [DecidableEq V] :
    ∑ πExt : PermanentOrder (WithPhantom V), ClmA3BernsteinCell.extOrderProb πExt = 1 := by
  haveI := isProbabilityMeasure_keyWithPhantom V
  have h := integral_keyWithPhantom_extOrder (V := V) (fun _ => (1 : ℝ))
  simpa using h.symm

/-! ### Section 4: Exposure bounds, Bernstein basis, and affine dual bounds -/

private lemma psi_nonneg {m k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ ClmA3BernsteinCell.psi m k t := by
  unfold ClmA3BernsteinCell.psi
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  positivity

private lemma psi_mul {m n k i : ℕ} (hkm : k ≤ m) (hin : i ≤ n) (t : ℝ) :
    ClmA3BernsteinCell.psi m k t * ClmA3BernsteinCell.psi n i t =
      ClmA3BernsteinCell.psi (m + n) (k + i) t := by
  unfold ClmA3BernsteinCell.psi
  have hexp : m - k + (n - i) = m + n - (k + i) := by omega
  calc t ^ k * (1 - t) ^ (m - k) * (t ^ i * (1 - t) ^ (n - i))
      = (t ^ k * t ^ i) * ((1 - t) ^ (m - k) * (1 - t) ^ (n - i)) := by ring
    _ = t ^ (k + i) * (1 - t) ^ (m - k + (n - i)) := by rw [← pow_add, ← pow_add]
    _ = t ^ (k + i) * (1 - t) ^ (m + n - (k + i)) := by rw [hexp]

private lemma psi1_prod_sum (lam xi : ℝ) :
    (∑ i : Fin 2, ∑ r : Fin 2,
      ClmA3BernsteinCell.psi 1 i.val lam * ClmA3BernsteinCell.psi 1 r.val xi) = 1 := by
  simp [ClmA3BernsteinCell.psi, Fin.sum_univ_two]
  ring

private lemma exposureLower_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ exposureLower q := by
  unfold exposureLower
  have : Real.exp (-q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

private lemma exposureUpper_le_one (q : ℝ) : exposureUpper q ≤ 1 :=
  min_le_left 1 q

private lemma exposureLower_concaveOn : ConcaveOn ℝ Set.univ exposureLower := by
  have h1 : ConvexOn ℝ Set.univ (fun q : ℝ => Real.exp (-q)) := by
    simpa [Function.comp_def] using convexOn_exp.comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have h2 : ConcaveOn ℝ Set.univ (fun q : ℝ => -Real.exp (-q)) := h1.neg
  have h3 : ConcaveOn ℝ Set.univ (fun q : ℝ => 1 - Real.exp (-q)) := by
    simpa [sub_eq_add_neg, add_comm] using h2.add_const (1 : ℝ)
  exact h3

private lemma exposureKnot_interval_bounds (m : Fin 11) :
    0 ≤ exposureKnot m.castSucc ∧ exposureKnot m.succ ≤ exposureCap ∧
      (exposureKnot m.succ ≤ 1 ∨ 1 ≤ exposureKnot m.castSucc) := by
  fin_cases m <;> norm_num [exposureKnot, exposureKnotsQ, exposureCap]

private lemma cellInterp_mem_Icc {c : Fin 2 → Fin 2 → ℝ} {lo hi lam xi : ℝ}
    (hc : ∀ i r, c i r ∈ Set.Icc lo hi)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hxi : xi ∈ Set.Icc (0 : ℝ) 1) :
    ClmA3BernsteinCell.cellInterp c lam xi ∈ Set.Icc lo hi := by
  have hw : ∀ i r : Fin 2,
      0 ≤ ClmA3BernsteinCell.psi 1 i.val lam * ClmA3BernsteinCell.psi 1 r.val xi :=
    fun _ _ => mul_nonneg (psi_nonneg hlam.1 hlam.2) (psi_nonneg hxi.1 hxi.2)
  have hsum := psi1_prod_sum lam xi
  unfold ClmA3BernsteinCell.cellInterp
  constructor
  · calc lo = (∑ i : Fin 2, ∑ r : Fin 2,
          ClmA3BernsteinCell.psi 1 i.val lam * ClmA3BernsteinCell.psi 1 r.val xi) * lo := by
          rw [hsum, one_mul]
      _ = ∑ i : Fin 2, ∑ r : Fin 2,
          ClmA3BernsteinCell.psi 1 i.val lam * ClmA3BernsteinCell.psi 1 r.val xi * lo := by
          simp only [Finset.sum_mul]
      _ ≤ ∑ i : Fin 2, ∑ r : Fin 2,
          ClmA3BernsteinCell.psi 1 i.val lam * ClmA3BernsteinCell.psi 1 r.val xi * c i r :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (hc i r).1 (hw i r)
  · calc (∑ i : Fin 2, ∑ r : Fin 2,
          ClmA3BernsteinCell.psi 1 i.val lam * ClmA3BernsteinCell.psi 1 r.val xi * c i r)
      _ ≤ ∑ i : Fin 2, ∑ r : Fin 2,
          ClmA3BernsteinCell.psi 1 i.val lam * ClmA3BernsteinCell.psi 1 r.val xi * hi :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (hc i r).2 (hw i r)
      _ = (∑ i : Fin 2, ∑ r : Fin 2,
          ClmA3BernsteinCell.psi 1 i.val lam * ClmA3BernsteinCell.psi 1 r.val xi) * hi := by
          simp only [Finset.sum_mul]
      _ = hi := by rw [hsum, one_mul]

private lemma cellInterp_exposureLower_le (q l : Fin 2 → Fin 2 → ℝ)
    (hl : ∀ i r, l i r ≤ exposureLower (q i r))
    {lam xi : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hxi : xi ∈ Set.Icc (0 : ℝ) 1) :
    ClmA3BernsteinCell.cellInterp l lam xi ≤
      exposureLower (ClmA3BernsteinCell.cellInterp q lam xi) := by
  let w : Fin 2 × Fin 2 → ℝ := fun p =>
    ClmA3BernsteinCell.psi 1 p.1.val lam * ClmA3BernsteinCell.psi 1 p.2.val xi
  have hw_nn : ∀ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)), 0 ≤ w p := fun _ _ =>
    mul_nonneg (psi_nonneg hlam.1 hlam.2) (psi_nonneg hxi.1 hxi.2)
  have hw_sum : ∑ p : Fin 2 × Fin 2, w p = 1 := by
    rw [Fintype.sum_prod_type]
    exact psi1_prod_sum lam xi
  have hle : ClmA3BernsteinCell.cellInterp l lam xi ≤
      ∑ p : Fin 2 × Fin 2, w p • exposureLower (q p.1 p.2) := by
    unfold ClmA3BernsteinCell.cellInterp
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (hl i r) (hw_nn (i, r) (Finset.mem_univ _))
  have hj := exposureLower_concaveOn.le_map_sum hw_nn hw_sum (fun _ _ => Set.mem_univ _)
    (p := fun p : Fin 2 × Fin 2 => q p.1 p.2)
  have hj' : (∑ p : Fin 2 × Fin 2, w p • exposureLower (q p.1 p.2)) ≤
      exposureLower (ClmA3BernsteinCell.cellInterp q lam xi) := by
    simpa only [ClmA3BernsteinCell.cellInterp, smul_eq_mul, Fintype.sum_prod_type, w] using hj
  exact hle.trans hj'

private lemma exposureUpper_le_cellInterp (q u : Fin 2 → Fin 2 → ℝ)
    (hu : ∀ i r, exposureUpper (q i r) ≤ u i r)
    (hside : (∀ i r, q i r ≤ 1) ∨ (∀ i r, 1 ≤ q i r))
    {lam xi : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hxi : xi ∈ Set.Icc (0 : ℝ) 1) :
    exposureUpper (ClmA3BernsteinCell.cellInterp q lam xi) ≤
      ClmA3BernsteinCell.cellInterp u lam xi := by
  have hw : ∀ i r : Fin 2,
      0 ≤ ClmA3BernsteinCell.psi 1 i.val lam * ClmA3BernsteinCell.psi 1 r.val xi :=
    fun _ _ => mul_nonneg (psi_nonneg hlam.1 hlam.2) (psi_nonneg hxi.1 hxi.2)
  have hsum := psi1_prod_sum lam xi
  have hmono : ClmA3BernsteinCell.cellInterp (fun i r => exposureUpper (q i r)) lam xi ≤
      ClmA3BernsteinCell.cellInterp u lam xi :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (hu i r) (hw i r)
  refine le_trans ?_ hmono
  unfold exposureUpper ClmA3BernsteinCell.cellInterp
  rcases hside with hle1 | hge1
  · have hqle : (∑ i : Fin 2, ∑ r : Fin 2,
        ClmA3BernsteinCell.psi 1 i.val lam * ClmA3BernsteinCell.psi 1 r.val xi * q i r) ≤ 1 := by
      calc _ ≤ ∑ i : Fin 2, ∑ r : Fin 2,
            ClmA3BernsteinCell.psi 1 i.val lam * ClmA3BernsteinCell.psi 1 r.val xi * 1 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (hle1 i r) (hw i r)
        _ = 1 := by simpa only [mul_one] using hsum
    rw [min_eq_right hqle]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
      dsimp only
      rw [min_eq_right (hle1 i r)])
  · have hsum1 : (1 : ℝ) = ∑ i : Fin 2, ∑ r : Fin 2,
        ClmA3BernsteinCell.psi 1 i.val lam * ClmA3BernsteinCell.psi 1 r.val xi * 1 := by
      simpa only [mul_one] using hsum.symm
    have hqge : 1 ≤ ∑ i : Fin 2, ∑ r : Fin 2,
        ClmA3BernsteinCell.psi 1 i.val lam * ClmA3BernsteinCell.psi 1 r.val xi * q i r :=
      hsum1.le.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (hge1 i r) (hw i r))
    rw [min_eq_left hqge]
    refine le_of_eq (hsum1.trans ?_)
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
      dsimp only
      rw [min_eq_left (hge1 i r)]

private lemma dualCoeffs_le {g₁ g₂ α₁ β₁ α₂ β₂ l X uq u : ℝ}
    (hL₁ : α₁ + β₁ * X ≤ g₁) (hL₂ : α₂ + β₂ * uq ≤ g₂)
    (hlX : l ≤ X) (hXu : X ≤ u) (hluq : l ≤ uq) (huqu : uq ≤ u) :
    let c := ClmA3BernsteinCell.dualCoeffsOfSupport α₁ β₁ α₂ β₂
    c.1 + c.2.1 * l + c.2.2 * u ≤ g₁ + g₂ := by
  dsimp only [ClmA3BernsteinCell.dualCoeffsOfSupport]
  have h1 : α₁ + (if 0 ≤ β₁ then β₁ else 0) * l + (if 0 ≤ β₁ then 0 else β₁) * u ≤ g₁ := by
    split_ifs <;> nlinarith
  have h2 : α₂ + (if 0 < β₂ then β₂ else 0) * l + (if 0 < β₂ then 0 else β₂) * u ≤ g₂ := by
    split_ifs <;> nlinarith
  linarith

private lemma bernstein_cell_nonneg (a b c : Fin 4 → Fin 2 → ℝ) (l u : Fin 2 → Fin 2 → ℝ)
    (hcond : ∀ kSum : Fin 5, ∀ jSum : Fin 3,
      0 ≤ ClmA3BernsteinCell.cellBernsteinSum
        (fun k j lv uv => a k j + b k j * lv + c k j * uv) l u kSum jSum)
    {lam xi : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hxi : xi ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ∑ k : Fin 4, ∑ j : Fin 2,
      ClmA3BernsteinCell.psi 3 k.val lam * ClmA3BernsteinCell.psi 1 j.val xi *
        (a k j + b k j * ClmA3BernsteinCell.cellInterp l lam xi +
          c k j * ClmA3BernsteinCell.cellInterp u lam xi) := by
  let D : Fin 4 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
    fun k j i r => a k j + b k j * l i r + c k j * u i r
  have hsum_w := psi1_prod_sum lam xi
  have hD_lin : ∀ k j,
      a k j + b k j * ClmA3BernsteinCell.cellInterp l lam xi +
        c k j * ClmA3BernsteinCell.cellInterp u lam xi =
      ∑ i : Fin 2, ∑ r : Fin 2,
        ClmA3BernsteinCell.psi 1 i.val lam * ClmA3BernsteinCell.psi 1 r.val xi * D k j i r := by
    intro k j
    unfold ClmA3BernsteinCell.cellInterp
    calc a k j + b k j * _ + c k j * _
        = a k j * (∑ i : Fin 2, ∑ r : Fin 2,
            ClmA3BernsteinCell.psi 1 i.val lam * ClmA3BernsteinCell.psi 1 r.val xi) +
          b k j * (∑ i : Fin 2, ∑ r : Fin 2,
            ClmA3BernsteinCell.psi 1 i.val lam * ClmA3BernsteinCell.psi 1 r.val xi * l i r) +
          c k j * (∑ i : Fin 2, ∑ r : Fin 2,
            ClmA3BernsteinCell.psi 1 i.val lam * ClmA3BernsteinCell.psi 1 r.val xi * u i r) := by
          rw [hsum_w, mul_one]
      _ = _ := by
          simp only [D, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
  have hterm : ∀ (k : Fin 4) (j i r : Fin 2),
      ClmA3BernsteinCell.psi 3 k.val lam * ClmA3BernsteinCell.psi 1 j.val xi *
        (ClmA3BernsteinCell.psi 1 i.val lam * ClmA3BernsteinCell.psi 1 r.val xi * D k j i r) =
      ∑ q : Fin 5 × Fin 3,
        if k.val + i.val = q.1.val ∧ j.val + r.val = q.2.val then
          ClmA3BernsteinCell.psi 4 q.1.val lam * ClmA3BernsteinCell.psi 2 q.2.val xi * D k j i r
        else 0 := by
    intro k j i r
    have hk' : k.val + i.val < 5 := by omega
    have hj' : j.val + r.val < 3 := by omega
    rw [Finset.sum_eq_single (⟨k.val + i.val, hk'⟩, ⟨j.val + r.val, hj'⟩)]
    · simp only [and_self, ↓reduceIte]
      rw [← psi_mul (Nat.le_of_lt_succ k.isLt) (Nat.le_of_lt_succ i.isLt) lam,
          ← psi_mul (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ r.isLt) xi]
      ring
    · intro q _ hq
      have hne : ¬ (k.val + i.val = q.1.val ∧ j.val + r.val = q.2.val) := by
        rintro ⟨h1, h2⟩
        exact hq (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
      simp [hne]
    · simp
  have h4 : ∀ F : Fin 4 → Fin 2 → Fin 2 → Fin 2 → ℝ,
      (∑ k : Fin 4, ∑ j : Fin 2, ∑ i : Fin 2, ∑ r : Fin 2, F k j i r) =
        ∑ p : (Fin 4 × Fin 2) × (Fin 2 × Fin 2), F p.1.1 p.1.2 p.2.1 p.2.2 := fun _ => by
    simp [Fintype.sum_prod_type]
  have h4' : ∀ F : Fin 4 → Fin 2 → Fin 2 → Fin 2 → ℝ,
      (∑ k : Fin 4, ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2, F k j i r) =
        ∑ p : (Fin 4 × Fin 2) × (Fin 2 × Fin 2), F p.1.1 p.1.2 p.2.1 p.2.2 := by
    intro F
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hid :
      (∑ k : Fin 4, ∑ j : Fin 2,
        ClmA3BernsteinCell.psi 3 k.val lam * ClmA3BernsteinCell.psi 1 j.val xi *
          (a k j + b k j * ClmA3BernsteinCell.cellInterp l lam xi +
            c k j * ClmA3BernsteinCell.cellInterp u lam xi)) =
      ∑ kSum : Fin 5, ∑ jSum : Fin 3,
        ClmA3BernsteinCell.psi 4 kSum.val lam * ClmA3BernsteinCell.psi 2 jSum.val xi *
          ClmA3BernsteinCell.cellBernsteinSum
            (fun k j lv uv => a k j + b k j * lv + c k j * uv) l u kSum jSum := by
    conv_lhs => simp only [hD_lin, Finset.mul_sum, hterm]
    rw [h4, Finset.sum_comm]
    calc _ = ∑ q : Fin 5 × Fin 3,
          ClmA3BernsteinCell.psi 4 q.1.val lam * ClmA3BernsteinCell.psi 2 q.2.val xi *
            (∑ p : (Fin 4 × Fin 2) × (Fin 2 × Fin 2),
              if p.1.1.val + p.2.1.val = q.1.val ∧ p.1.2.val + p.2.2.val = q.2.val then
                D p.1.1 p.1.2 p.2.1 p.2.2
              else 0) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs <;> ring
      _ = _ := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun kSum _ => Finset.sum_congr rfl fun jSum _ => ?_
          unfold ClmA3BernsteinCell.cellBernsteinSum
          exact congrArg _ (h4' (fun k j i r =>
            if k.val + i.val = kSum.val ∧ j.val + r.val = jSum.val then D k j i r else 0)).symm
  rw [hid]
  exact Finset.sum_nonneg fun kSum _ => Finset.sum_nonneg fun jSum _ =>
    mul_nonneg (mul_nonneg (psi_nonneg hlam.1 hlam.2) (psi_nonneg hxi.1 hxi.2)) (hcond kSum jSum)

/-! ### Section 5: Universe-independent pointwise strip lower bound from Claim A.2.2 -/

private def liftRivalWeight.{u, v} {R : Type v} (rivals : Finset R)
    (eA : R → Fin 2) (w : R → ℝ) (x : ULift.{u} (Fin 2)) : ℝ :=
  ∑ A ∈ rivals, if eA A = x.down then w A else 0

private lemma sum_liftRivalWeight.{u, v} {R : Type v} (rivals : Finset R)
    (eA : R → Fin 2) (w : R → ℝ) (g : Fin 2 → ℝ) :
    (∑ x : ULift.{u} (Fin 2), liftRivalWeight.{u, v} rivals eA w x * g x.down) =
      ∑ A ∈ rivals, w A * g (eA A) := by
  rw [Fintype.sum_equiv Equiv.ulift
    (fun x : ULift.{u} (Fin 2) => liftRivalWeight.{u, v} rivals eA w x * g x.down)
    (fun e : Fin 2 => (∑ A ∈ rivals, if eA A = e then w A else 0) * g e) (fun _ => rfl)]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_eq_single (eA A)]
  · simp
  · intro e _ he; simp [he.symm]
  · simp

private lemma isRivalDist_liftRivalWeight.{u, v} {R : Type v} {rivals : Finset R}
    (eA : R → Fin 2) {w : R → ℝ} (hw : ClmA2LowerPoly.IsRivalDist rivals w) :
    ClmA2LowerPoly.IsRivalDist (Finset.univ : Finset (ULift.{u} (Fin 2)))
      (liftRivalWeight.{u, v} rivals eA w) := by
  constructor
  · intro x _
    refine Finset.sum_nonneg fun A hA => ?_
    split_ifs
    · exact hw.1 A hA
    · exact le_rfl
  · have h := sum_liftRivalWeight.{u, v} rivals eA w (fun _ => (1 : ℝ))
    simpa [hw.2] using h

private lemma liftRivalWeight_interp.{u, v} {R : Type v} (rivals : Finset R)
    (eA : R → Fin 2) (w₀ w₁ : R → ℝ) (lam : ℝ) :
    (fun x : ULift.{u} (Fin 2) =>
      (1 - lam) * liftRivalWeight.{u, v} rivals eA w₀ x +
        lam * liftRivalWeight.{u, v} rivals eA w₁ x) =
    liftRivalWeight.{u, v} rivals eA (fun A => (1 - lam) * w₀ A + lam * w₁ A) := by
  funext x
  unfold liftRivalWeight
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  split_ifs <;> ring

private lemma Y_k_liftRivalWeight.{u, v} (T : CostTable) (η : ℝ) (τ : Fin 4) (eB : Fin 2)
    {R : Type v} (rivals : Finset R) (eA : R → Fin 2) (wA : Fin 2 → R → ℝ)
    (t x b q : Fin 2 → ℝ) (k : Fin 4) (val : ℝ) :
    ClmA2LowerPoly.Y_k T η τ eB (Finset.univ : Finset (ULift.{u} (Fin 2))) ULift.down
      (fun i => liftRivalWeight.{u, v} rivals eA (wA i)) t x b q k val =
    ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b q k val := by
  unfold ClmA2LowerPoly.Y_k ClmA2LowerPoly.Y_ijr
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · dsimp only
    rw [sum_liftRivalWeight.{u, v} rivals eA (wA i) (fun e => T.eval τ e (q j) val)]
  · rfl

private lemma sum_psi3_A_k_shift (γ f : ℝ) (T : CostTable) (t b q : Fin 2 → ℝ) (X lam : ℝ) :
    (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam * ClmA2LowerPoly.A_k γ f T t b q k X) =
    (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam * ClmA2LowerPoly.A_k γ 0 T t b q k X) -
      f * ((1 - lam) * t 0 + lam * t 1) * (1 - X) := by
  simp only [ClmA2LowerPoly.A_k, ClmA2LowerPoly.A_ijr, ClmA2LowerPoly.psi,
    Fin.sum_univ_four, Fin.sum_univ_two]
  norm_num
  ring

private def fin2Swap (i : Fin 2) : Fin 2 :=
  if i = 0 then 1 else 0

private lemma sum_psi3_swap (F : Fin 2 → Fin 2 → Fin 2 → ℝ) (lam : ℝ) :
    (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 (1 - lam) *
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2,
        if (i : ℕ) + (j : ℕ) + (r : ℕ) = (k : ℕ) then
          F (fin2Swap i) (fin2Swap j) (fin2Swap r)
        else 0) =
    ∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2,
        if (i : ℕ) + (j : ℕ) + (r : ℕ) = (k : ℕ) then F i j r else 0 := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, ClmA2LowerPoly.psi, fin2Swap]
  norm_num
  ring

private lemma a2_strip_pointwise_ordered
    (h_a2 : S_clm_a2_lower_poly)
    (T : CostTable) (hT : T.Valid) (γ f η : ℝ) (hη : 0 ≤ η)
    (t x b q₀ q₁ : Fin 2 → ℝ)
    (ht0 : ∀ i, 0 ≤ t i) (ht01 : t 0 ≤ t 1) (ht1 : t 1 ≤ 1)
    (hx : ∀ i, 0 ≤ x i ∧ x i + t i ≤ 1)
    (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1)
    (hstrip : ClmA2LowerPoly.IsExposureStrip t q₀ q₁)
    (τ : Fin 4) (eB : Fin 2)
    {R : Type*} (rivals : Finset R) (eA : R → Fin 2) (wA : Fin 2 → R → ℝ)
    (hwA : ∀ i, ClmA2LowerPoly.IsRivalDist rivals (wA i))
    (X lam xi val : ℝ) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hxi : xi ∈ Set.Icc (0 : ℝ) 1) (hval : val ∈ Set.Icc (0 : ℝ) 1) :
    let t_lam := (1 - lam) * t 0 + lam * t 1
    let x_lam := (1 - lam) * x 0 + lam * x 1
    let b_lam := (1 - lam) * b 0 + lam * b 1
    let q_lam := (1 - lam) * ((1 - xi) * q₀ 0 + xi * q₁ 0) +
      lam * ((1 - xi) * q₀ 1 + xi * q₁ 1)
    let wA_lam : R → ℝ := fun A => (1 - lam) * wA 0 A + lam * wA 1 A
    (1 - xi) * (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
        (ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b q₀ k val +
         ClmA2LowerPoly.A_k γ f T t b q₀ k X)) +
      xi * (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
        (ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b q₁ k val +
         ClmA2LowerPoly.A_k γ f T t b q₁ k X)) ≤
      (∑ A ∈ rivals, wA_lam A *
        localScoreWithGamma γ T τ (eA A) eB x_lam t_lam
          (smoothedControl t_lam x_lam η) q_lam X b_lam (1 - b_lam) 1 val) -
        f * t_lam * (1 - X) := by
  dsimp only
  obtain ⟨h1, _, h3⟩ := h_a2 T hT γ 0 η le_rfl hη t ht0 ht01 ht1 b hb X lam hlam
  let q_xi : Fin 2 → ℝ := fun j => (1 - xi) * q₀ j + xi * q₁ j
  obtain ⟨hq_xi, haff, _⟩ := h3 q₀ q₁ hstrip xi hxi
  have haff' := haff τ eB x (Finset.univ : Finset (ULift (Fin 2))) ULift.down
    (fun i => liftRivalWeight rivals eA (wA i)) val
  simp only [Y_k_liftRivalWeight] at haff'
  have hpt := h1 q_xi hq_xi τ eB x hx
    (Finset.univ : Finset (ULift (Fin 2))) ⟨⟨0⟩, Finset.mem_univ _⟩ ULift.down
    (fun i => liftRivalWeight rivals eA (wA i))
    (fun i => isRivalDist_liftRivalWeight eA (hwA i)) val hval
  simp only [Y_k_liftRivalWeight, zero_mul, sub_zero] at hpt
  have hrhs :
      (∑ z : ULift (Fin 2),
        ((1 - lam) * liftRivalWeight rivals eA (wA 0) z +
          lam * liftRivalWeight rivals eA (wA 1) z) *
        localScoreWithGamma γ T τ z.down eB
          ((1 - lam) * x 0 + lam * x 1) ((1 - lam) * t 0 + lam * t 1)
          (smoothedControl ((1 - lam) * t 0 + lam * t 1) ((1 - lam) * x 0 + lam * x 1) η)
          ((1 - lam) * q_xi 0 + lam * q_xi 1) X
          ((1 - lam) * b 0 + lam * b 1) (1 - ((1 - lam) * b 0 + lam * b 1)) 1 val) =
      ∑ A ∈ rivals, ((1 - lam) * wA 0 A + lam * wA 1 A) *
        localScoreWithGamma γ T τ (eA A) eB
          ((1 - lam) * x 0 + lam * x 1) ((1 - lam) * t 0 + lam * t 1)
          (smoothedControl ((1 - lam) * t 0 + lam * t 1) ((1 - lam) * x 0 + lam * x 1) η)
          ((1 - lam) * q_xi 0 + lam * q_xi 1) X
          ((1 - lam) * b 0 + lam * b 1) (1 - ((1 - lam) * b 0 + lam * b 1)) 1 val := by
    have hli := liftRivalWeight_interp rivals eA (wA 0) (wA 1) lam
    have hsum := sum_liftRivalWeight rivals eA (fun A => (1 - lam) * wA 0 A + lam * wA 1 A)
      (fun e => localScoreWithGamma γ T τ e eB
        ((1 - lam) * x 0 + lam * x 1) ((1 - lam) * t 0 + lam * t 1)
        (smoothedControl ((1 - lam) * t 0 + lam * t 1) ((1 - lam) * x 0 + lam * x 1) η)
        ((1 - lam) * q_xi 0 + lam * q_xi 1) X
        ((1 - lam) * b 0 + lam * b 1) (1 - ((1 - lam) * b 0 + lam * b 1)) 1 val)
    rw [← hsum]
    exact Finset.sum_congr rfl fun z _ => by rw [congrFun hli z]
  have hshift : ∀ q : Fin 2 → ℝ,
      (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
        (ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b q k val +
         ClmA2LowerPoly.A_k γ f T t b q k X)) =
      (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
        (ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b q k val +
         ClmA2LowerPoly.A_k γ 0 T t b q k X)) -
        f * ((1 - lam) * t 0 + lam * t 1) * (1 - X) := by
    intro q
    simp only [mul_add, Finset.sum_add_distrib]
    rw [sum_psi3_A_k_shift γ f]
    ring
  rw [hshift q₀, hshift q₁]
  have h0 : (1 - xi) * (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
        (ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b q₀ k val +
         ClmA2LowerPoly.A_k γ 0 T t b q₀ k X)) +
      xi * (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
        (ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b q₁ k val +
         ClmA2LowerPoly.A_k γ 0 T t b q₁ k X)) ≤
      ∑ A ∈ rivals, ((1 - lam) * wA 0 A + lam * wA 1 A) *
        localScoreWithGamma γ T τ (eA A) eB
          ((1 - lam) * x 0 + lam * x 1) ((1 - lam) * t 0 + lam * t 1)
          (smoothedControl ((1 - lam) * t 0 + lam * t 1) ((1 - lam) * x 0 + lam * x 1) η)
          ((1 - lam) * q_xi 0 + lam * q_xi 1) X
          ((1 - lam) * b 0 + lam * b 1) (1 - ((1 - lam) * b 0 + lam * b 1)) 1 val := by
    rw [← haff']
    exact hpt.trans_eq hrhs
  dsimp only [q_xi] at h0
  linarith only [h0]

private lemma a2_strip_pointwise
    (h_a2 : S_clm_a2_lower_poly)
    (T : CostTable) (hT : T.Valid) (γ f η : ℝ) (hη : 0 ≤ η)
    (t x b q₀ q₁ : Fin 2 → ℝ)
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (hx : ∀ i, 0 ≤ x i ∧ x i + t i ≤ 1)
    (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1)
    (hstrip : ClmA2LowerPoly.IsExposureStrip t q₀ q₁)
    (τ : Fin 4) (eB : Fin 2)
    {R : Type*} (rivals : Finset R) (eA : R → Fin 2) (wA : Fin 2 → R → ℝ)
    (hwA : ∀ i, ClmA2LowerPoly.IsRivalDist rivals (wA i))
    (X lam xi val : ℝ) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hxi : xi ∈ Set.Icc (0 : ℝ) 1) (hval : val ∈ Set.Icc (0 : ℝ) 1) :
    let t_lam := (1 - lam) * t 0 + lam * t 1
    let x_lam := (1 - lam) * x 0 + lam * x 1
    let b_lam := (1 - lam) * b 0 + lam * b 1
    let q_lam := (1 - lam) * ((1 - xi) * q₀ 0 + xi * q₁ 0) +
      lam * ((1 - xi) * q₀ 1 + xi * q₁ 1)
    let wA_lam : R → ℝ := fun A => (1 - lam) * wA 0 A + lam * wA 1 A
    (1 - xi) * (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
        (ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b q₀ k val +
         ClmA2LowerPoly.A_k γ f T t b q₀ k X)) +
      xi * (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
        (ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b q₁ k val +
         ClmA2LowerPoly.A_k γ f T t b q₁ k X)) ≤
      (∑ A ∈ rivals, wA_lam A *
        localScoreWithGamma γ T τ (eA A) eB x_lam t_lam
          (smoothedControl t_lam x_lam η) q_lam X b_lam (1 - b_lam) 1 val) -
        f * t_lam * (1 - X) := by
  rcases le_total (t 0) (t 1) with hle | hge
  · exact a2_strip_pointwise_ordered h_a2 T hT γ f η hη t x b q₀ q₁ ht0 hle (ht1 1)
      hx hb hstrip τ eB rivals eA wA hwA X lam xi val hlam hxi hval
  · have hstrip' : ClmA2LowerPoly.IsExposureStrip (t ∘ fin2Swap) (q₀ ∘ fin2Swap) (q₁ ∘ fin2Swap) := by
      rcases hstrip with ⟨⟨m, hm0, hm1⟩, ⟨mN, hmN0, hmN1⟩, hcap⟩
      refine ⟨⟨m, fun j => hm0 _, fun j => hm1 _⟩,
        ⟨mN, fun j => hmN0 _, fun j => hmN1 _⟩, ?_⟩
      rcases hcap with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
      · exact Or.inl ⟨fun j => hc0 _, fun j => hc1 _⟩
      · exact Or.inr ⟨fun j => hc0 _, fun j => hc1 _⟩
    have hlam' : 1 - lam ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hlam.2], by linarith [hlam.1]⟩
    have hres := a2_strip_pointwise_ordered h_a2 T hT γ f η hη
      (t ∘ fin2Swap) (x ∘ fin2Swap) (b ∘ fin2Swap) (q₀ ∘ fin2Swap) (q₁ ∘ fin2Swap)
      (fun i => ht0 _) hge (ht1 0) (fun i => hx _) (fun i => hb _) hstrip'
      τ eB rivals eA (wA ∘ fin2Swap) (fun i => hwA _) X (1 - lam) xi val hlam' hxi hval
    have hswap_sum : ∀ q : Fin 2 → ℝ,
        (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 (1 - lam) *
          (ClmA2LowerPoly.Y_k T η τ eB rivals eA (wA ∘ fin2Swap)
            (t ∘ fin2Swap) (x ∘ fin2Swap) (b ∘ fin2Swap) (q ∘ fin2Swap) k val +
           ClmA2LowerPoly.A_k γ f T (t ∘ fin2Swap) (b ∘ fin2Swap) (q ∘ fin2Swap) k X)) =
        ∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
          (ClmA2LowerPoly.Y_k T η τ eB rivals eA wA t x b q k val +
           ClmA2LowerPoly.A_k γ f T t b q k X) := by
      intro q
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · exact sum_psi3_swap
          (fun i j r => ClmA2LowerPoly.Y_ijr T η τ eB rivals eA wA t x b q i j r val) lam
      · exact sum_psi3_swap
          (fun i j r => ClmA2LowerPoly.A_ijr γ f T t b q i j r X) lam
    have hlin : ∀ (u₀ u₁ : ℝ), (1 - (1 - lam)) * u₁ + (1 - lam) * u₀ = (1 - lam) * u₀ + lam * u₁ :=
      fun _ _ => by ring
    dsimp only at hres ⊢
    rw [hswap_sum q₀, hswap_sum q₁] at hres
    simpa only [Function.comp_apply, fin2Swap, ↓reduceIte, one_ne_zero, hlin] using hres

private lemma alg1PredMass_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) (π : PermanentOrder V) (vtx : V) :
    0 ≤ alg1PredMass d π vtx ∧ alg1PredMass d π vtx + d vtx ≤ 1 := by
  constructor
  · refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact hd.1 j
    · exact le_rfl
  · have hdv : d vtx = ∑ j : V, if j = vtx then d j else 0 := by simp
    calc alg1PredMass d π vtx + d vtx
        = (∑ j : V, if π.rank j < π.rank vtx then d j else 0) +
          (∑ j : V, if j = vtx then d j else 0) := by rw [← hdv]; rfl
      _ = ∑ j : V, ((if π.rank j < π.rank vtx then d j else 0) +
            (if j = vtx then d j else 0)) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ j : V, d j := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj : j = vtx
          · subst hj; simp
          · simp only [hj, ↓reduceIte, add_zero]
            split_ifs
            · exact le_rfl
            · exact hd.1 j
      _ = 1 := hd.2

private lemma alg1PredMass_segInterp {V : Type*} [Fintype V]
    (d₀ d₁ : V → ℝ) (lam : ℝ) (π : PermanentOrder V) (vtx : V) :
    alg1PredMass (fun v => ClmA3BernsteinCell.segInterp (d₀ v) (d₁ v) lam) π vtx =
      (1 - lam) * alg1PredMass d₀ π vtx + lam * alg1PredMass d₁ π vtx := by
  unfold alg1PredMass ClmA3BernsteinCell.segInterp
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private lemma polyY_eq_Y_k {V : Type*} [Fintype V] [DecidableEq V]
    (T : CostTable) (vtx : V) (η : ℝ) (d₀ d₁ : V → ℝ) (b₀ b₁ : ℝ)
    (qCorner : Fin 2 → Fin 2 → ℝ) (B : WithPhantom V)
    (wOld : Fin 2 → WithPhantom V → ℝ)
    (k : Fin 4) (j : Fin 2) (πExt : PermanentOrder (WithPhantom V)) (val : ℝ) :
    ClmA3BernsteinCell.polyY T vtx η d₀ d₁ b₀ b₁ qCorner B wOld k j πExt val =
      ClmA2LowerPoly.Y_k T η (πExt.keyClass (.base vtx))
        (ClmA3BernsteinCell.extRivalBit vtx πExt B) (rivalsOf vtx)
        (ClmA3BernsteinCell.extRivalBit vtx πExt) wOld
        (ClmA3BernsteinCell.endpt (d₀ vtx) (d₁ vtx))
        (fun i => alg1PredMass (ClmA3BernsteinCell.endpt d₀ d₁ i)
          (ClmA3BernsteinCell.baseOrderOfExt πExt) vtx)
        (ClmA3BernsteinCell.endpt b₀ b₁) (fun sEnd => qCorner sEnd j) k val := by
  unfold ClmA3BernsteinCell.polyY ClmA3BernsteinCell.polyTermY
    ClmA2LowerPoly.Y_k ClmA2LowerPoly.Y_ijr ClmA3BernsteinCell.qPostCorner
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun sEnd _ =>
    Finset.sum_congr rfl fun r _ => ?_
  have ht : ClmA3BernsteinCell.endpt d₀ d₁ i vtx =
      ClmA3BernsteinCell.endpt (d₀ vtx) (d₁ vtx) i := by
    fin_cases i <;> rfl
  simp only [ht]

private lemma polyA_eq_A_k {V : Type*}
    (γ f : ℝ) (T : CostTable) (vtx : V) (d₀ d₁ : V → ℝ) (b₀ b₁ : ℝ)
    (qCorner : Fin 2 → Fin 2 → ℝ) (k : Fin 4) (j : Fin 2) (X : ℝ) :
    ClmA3BernsteinCell.polyA γ f T vtx d₀ d₁ b₀ b₁ qCorner k j X =
      ClmA2LowerPoly.A_k γ f T (ClmA3BernsteinCell.endpt (d₀ vtx) (d₁ vtx))
        (ClmA3BernsteinCell.endpt b₀ b₁) (fun sEnd => qCorner sEnd j) k X := rfl

private noncomputable def meshAvg {V : Type*} [Fintype V] [DecidableEq V]
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ)
    (F : PermanentOrder (WithPhantom V) → Fin (meshN + 1) → ℝ) : ℝ :=
  ∑ πExt : PermanentOrder (WithPhantom V),
    ClmA3BernsteinCell.extOrderProb πExt *
      ∑ idx : Fin (meshN + 1), (ν πExt).real {meshPoint idx.val} * F πExt idx

private lemma meshAvg_const {V : Type*} [Fintype V] [DecidableEq V]
    {ν : PermanentOrder (WithPhantom V) → Measure ℝ}
    (hν : ∀ πExt, IsMeshLaw (ν πExt)) (c : ℝ) :
    meshAvg ν (fun _ _ => c) = c := by
  unfold meshAvg
  simp only [← Finset.sum_mul, fun πExt => meshLaw_weights_sum (hν πExt), one_mul,
    sum_extOrderProb]

private lemma meshAvg_add {V : Type*} [Fintype V] [DecidableEq V]
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ)
    (F G : PermanentOrder (WithPhantom V) → Fin (meshN + 1) → ℝ) :
    meshAvg ν (fun π idx => F π idx + G π idx) = meshAvg ν F + meshAvg ν G := by
  simp only [meshAvg, mul_add, Finset.sum_add_distrib]

private lemma meshAvg_sub {V : Type*} [Fintype V] [DecidableEq V]
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ)
    (F G : PermanentOrder (WithPhantom V) → Fin (meshN + 1) → ℝ) :
    meshAvg ν (fun π idx => F π idx - G π idx) = meshAvg ν F - meshAvg ν G := by
  simp only [meshAvg, mul_sub, Finset.sum_sub_distrib]

private lemma meshAvg_mul {V : Type*} [Fintype V] [DecidableEq V]
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ) (c : ℝ)
    (F : PermanentOrder (WithPhantom V) → Fin (meshN + 1) → ℝ) :
    meshAvg ν (fun π idx => c * F π idx) = c * meshAvg ν F := by
  simp only [meshAvg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma meshAvg_sum {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} (ν : PermanentOrder (WithPhantom V) → Measure ℝ) (s : Finset ι)
    (F : ι → PermanentOrder (WithPhantom V) → Fin (meshN + 1) → ℝ) :
    meshAvg ν (fun π idx => ∑ a ∈ s, F a π idx) = ∑ a ∈ s, meshAvg ν (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [meshAvg]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [meshAvg_add ν (F a) (fun π idx => ∑ b ∈ s, F b π idx), ih]

private lemma meshAvg_mono {V : Type*} [Fintype V] [DecidableEq V]
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ)
    {F G : PermanentOrder (WithPhantom V) → Fin (meshN + 1) → ℝ}
    (hFG : ∀ π idx, F π idx ≤ G π idx) :
    meshAvg ν F ≤ meshAvg ν G :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (hFG _ _) measureReal_nonneg)
    measureReal_nonneg

private lemma meshAvg_eq_sum_integral {V : Type*} [Fintype V] [DecidableEq V]
    {ν : PermanentOrder (WithPhantom V) → Measure ℝ}
    (hν : ∀ πExt, IsMeshLaw (ν πExt))
    (H : PermanentOrder (WithPhantom V) → ℝ → ℝ) :
    meshAvg ν (fun πExt idx => H πExt (meshPoint idx.val)) =
      ∑ πExt : PermanentOrder (WithPhantom V),
        ClmA3BernsteinCell.extOrderProb πExt * ∫ v : ℝ, H πExt v ∂(ν πExt) := by
  unfold meshAvg
  exact Finset.sum_congr rfl fun πExt _ => by rw [meshLaw_integral_eq (hν πExt) (H πExt)]

private lemma meshAvg_score_comb {V : Type*} [Fintype V] [DecidableEq V]
    {ν : PermanentOrder (WithPhantom V) → Measure ℝ}
    (hν : ∀ πExt, IsMeshLaw (ν πExt))
    (G O P : PermanentOrder (WithPhantom V) → Fin (meshN + 1) → ℝ)
    (c1 c2 c3 c4 s : ℝ) :
    meshAvg ν (fun π idx => (G π idx - c1) + (O π idx - c2) - s * (P π idx - c3) - c4) =
      (meshAvg ν G - c1) + (meshAvg ν O - c2) - s * (meshAvg ν P - c3) - c4 := by
  rw [meshAvg_sub ν _ (fun _ _ => c4), meshAvg_const hν c4,
      meshAvg_sub ν _ (fun π idx => s * (P π idx - c3)),
      meshAvg_mul ν s (fun π idx => P π idx - c3),
      meshAvg_sub ν P (fun _ _ => c3), meshAvg_const hν c3,
      meshAvg_add ν (fun π idx => G π idx - c1) (fun π idx => O π idx - c2),
      meshAvg_sub ν G (fun _ _ => c1), meshAvg_const hν c1,
      meshAvg_sub ν O (fun _ _ => c2), meshAvg_const hν c2]

private lemma weighted_localScore_eq {R : Type*} (s : Finset R) (w : R → ℝ)
    (hw : ∑ A ∈ s, w A = 1) (F : R → ℝ) (g c1 c2 p c3 b : ℝ) :
    (∑ A ∈ s, w A * (1 * (g - c1) + (b + (1 - b)) * (F A - c2) - (1 - b) * (p - c3))) =
      (g - c1) + ((∑ A ∈ s, w A * F A) - c2) - (1 - b) * (p - c3) := by
  have hterm : ∀ A, w A * (1 * (g - c1) + (b + (1 - b)) * (F A - c2) - (1 - b) * (p - c3)) =
      w A * F A + w A * ((g - c1) - c2 - (1 - b) * (p - c3)) := fun _ => by ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
  ring

private lemma lawExpectedGain_eq_meshAvg {V : Type*} [Fintype V] [DecidableEq V]
    (Z : PermanentOrder V → ℝ → ℝ)
    {ν : PermanentOrder (WithPhantom V) → Measure ℝ}
    (hν : ∀ πExt, IsMeshLaw (ν πExt)) :
    lawExpectedGain Z ν =
      meshAvg ν (fun πExt idx =>
        Z (ClmA3BernsteinCell.baseOrderOfExt πExt) (1 - meshPoint idx.val)) := by
  unfold lawExpectedGain
  have hcongr : (fun p : (V → ℝ) × ℝ =>
        ∫ v : ℝ, Z (permanentOrderOfKeys p.1) (1 - v)
          ∂(ν (extendedPermanentOrder p.1 p.2))) =ᵐ[keyMeasureWithPhantom V]
      (fun p => ∫ v : ℝ,
        Z (ClmA3BernsteinCell.baseOrderOfExt (extendedPermanentOrder p.1 p.2)) (1 - v)
          ∂(ν (extendedPermanentOrder p.1 p.2))) := by
    filter_upwards [ae_injective_extendKeysWithPhantom V] with p hp
    rw [baseOrderOfExt_extended_of_inj hp]
  rw [integral_congr_ae hcongr,
    integral_keyWithPhantom_extOrder (fun πExt =>
      ∫ v : ℝ, Z (ClmA3BernsteinCell.baseOrderOfExt πExt) (1 - v) ∂(ν πExt)),
    ← meshAvg_eq_sum_integral hν (fun πExt v => Z (ClmA3BernsteinCell.baseOrderOfExt πExt) (1 - v))]

private lemma lawRivalExpectedCost_eq_meshAvg {V : Type*} [Fintype V] [DecidableEq V]
    (T : CostTable) (q : ℝ) (vtx : V)
    {ν : PermanentOrder (WithPhantom V) → Measure ℝ}
    (hν : ∀ πExt, IsMeshLaw (ν πExt)) (A : WithPhantom V) :
    lawRivalExpectedCost T q vtx ν A =
      meshAvg ν (fun πExt idx =>
        T.eval (πExt.keyClass (.base vtx))
          (ClmA3BernsteinCell.extRivalBit vtx πExt A) q (meshPoint idx.val)) := by
  unfold lawRivalExpectedCost
  have hcongr : (fun p : (V → ℝ) × ℝ =>
        ∫ v : ℝ, T.eval ((permanentOrderOfKeys p.1).keyClass vtx)
          (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 A vtx) q v
          ∂(ν (extendedPermanentOrder p.1 p.2))) =ᵐ[keyMeasureWithPhantom V]
      (fun p => ∫ v : ℝ, T.eval ((extendedPermanentOrder p.1 p.2).keyClass (.base vtx))
          (ClmA3BernsteinCell.extRivalBit vtx (extendedPermanentOrder p.1 p.2) A) q v
          ∂(ν (extendedPermanentOrder p.1 p.2))) := by
    filter_upwards [ae_injective_extendKeysWithPhantom V] with p hp
    rw [extRivalBit_extended_of_inj vtx hp A]
    rfl
  rw [integral_congr_ae hcongr,
    integral_keyWithPhantom_extOrder (fun πExt =>
      ∫ v : ℝ, T.eval (πExt.keyClass (.base vtx))
        (ClmA3BernsteinCell.extRivalBit vtx πExt A) q v ∂(ν πExt)),
    ← meshAvg_eq_sum_integral hν (fun πExt v =>
      T.eval (πExt.keyClass (.base vtx)) (ClmA3BernsteinCell.extRivalBit vtx πExt A) q v)]

private lemma lawPosteriorExpectedCost_eq_meshAvg {V : Type*} [Fintype V] [DecidableEq V]
    (T : CostTable) (q : ℝ) (vtx : V) (d : V → ℝ) (Z : PermanentOrder V → ℝ → ℝ)
    {ν : PermanentOrder (WithPhantom V) → Measure ℝ}
    (hν : ∀ πExt, IsMeshLaw (ν πExt)) (B : WithPhantom V) :
    lawPosteriorExpectedCost T q vtx d Z ν 1 B =
      meshAvg ν (fun πExt idx =>
        posteriorOp (alg1PredMass d (ClmA3BernsteinCell.baseOrderOfExt πExt) vtx) (d vtx)
          (Z (ClmA3BernsteinCell.baseOrderOfExt πExt)) 1
          (fun u => T.eval (πExt.keyClass (.base vtx))
            (ClmA3BernsteinCell.extRivalBit vtx πExt B)
            (exposureUpdate q (d vtx) 1) u)
          (meshPoint idx.val)) := by
  unfold lawPosteriorExpectedCost
  have hcongr : (fun p : (V → ℝ) × ℝ =>
        ∫ v : ℝ, posteriorOp (alg1PredMass d (permanentOrderOfKeys p.1) vtx) (d vtx)
          (Z (permanentOrderOfKeys p.1)) 1
          (fun u => T.eval ((permanentOrderOfKeys p.1).keyClass vtx)
            (rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B vtx)
            (exposureUpdate q (d vtx) 1) u) v
          ∂(ν (extendedPermanentOrder p.1 p.2))) =ᵐ[keyMeasureWithPhantom V]
      (fun p => ∫ v : ℝ,
        posteriorOp (alg1PredMass d
            (ClmA3BernsteinCell.baseOrderOfExt (extendedPermanentOrder p.1 p.2)) vtx) (d vtx)
          (Z (ClmA3BernsteinCell.baseOrderOfExt (extendedPermanentOrder p.1 p.2))) 1
          (fun u => T.eval ((extendedPermanentOrder p.1 p.2).keyClass (.base vtx))
            (ClmA3BernsteinCell.extRivalBit vtx (extendedPermanentOrder p.1 p.2) B)
            (exposureUpdate q (d vtx) 1) u) v
          ∂(ν (extendedPermanentOrder p.1 p.2))) := by
    filter_upwards [ae_injective_extendKeysWithPhantom V] with p hp
    rw [baseOrderOfExt_extended_of_inj hp, extRivalBit_extended_of_inj vtx hp B]
    rfl
  rw [integral_congr_ae hcongr,
    integral_keyWithPhantom_extOrder (fun πExt =>
      ∫ v : ℝ, posteriorOp (alg1PredMass d (ClmA3BernsteinCell.baseOrderOfExt πExt) vtx) (d vtx)
        (Z (ClmA3BernsteinCell.baseOrderOfExt πExt)) 1
        (fun u => T.eval (πExt.keyClass (.base vtx))
          (ClmA3BernsteinCell.extRivalBit vtx πExt B)
          (exposureUpdate q (d vtx) 1) u) v ∂(ν πExt)),
    ← meshAvg_eq_sum_integral hν (fun πExt v =>
      posteriorOp (alg1PredMass d (ClmA3BernsteinCell.baseOrderOfExt πExt) vtx) (d vtx)
        (Z (ClmA3BernsteinCell.baseOrderOfExt πExt)) 1
        (fun u => T.eval (πExt.keyClass (.base vtx))
          (ClmA3BernsteinCell.extRivalBit vtx πExt B)
          (exposureUpdate q (d vtx) 1) u) v)]

private lemma strip_law_lower_bound
    (h_a2 : S_clm_a2_lower_poly)
    {V : Type*} [Fintype V] [DecidableEq V] (vtx : V)
    (T : CostTable) (hT : T.Valid) (γ f η : ℝ) (hη : 0 ≤ η)
    (d₀ d₁ : V → ℝ) (hd₀ : d₀ ∈ stdSimplex ℝ V) (hd₁ : d₁ ∈ stdSimplex ℝ V)
    (b₀ b₁ : ℝ) (hb₀ : b₀ ∈ Set.Icc (0 : ℝ) 1) (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1)
    (qCorner : Fin 2 → Fin 2 → ℝ)
    (hstrip : ClmA2LowerPoly.IsExposureStrip (ClmA3BernsteinCell.endpt (d₀ vtx) (d₁ vtx))
      (fun sEnd => qCorner sEnd 0) (fun sEnd => qCorner sEnd 1))
    (B : WithPhantom V) (wOld : Fin 2 → WithPhantom V → ℝ)
    (hwOld : ∀ i : Fin 2, ClmA2LowerPoly.IsRivalDist (rivalsOf vtx) (wOld i))
    (lam xi X : ℝ) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hxi : xi ∈ Set.Icc (0 : ℝ) 1)
    (ν : PermanentOrder (WithPhantom V) → Measure ℝ)
    (hν : ∀ πExt, IsMeshLaw (ν πExt)) :
    let qCellVal := ClmA3BernsteinCell.cellInterp qCorner lam xi
    let dLam : V → ℝ := fun v => ClmA3BernsteinCell.segInterp (d₀ v) (d₁ v) lam
    let tLam : ℝ := dLam vtx
    let bLam : ℝ := ClmA3BernsteinCell.segInterp b₀ b₁ lam
    let ZLam : PermanentOrder V → ℝ → ℝ :=
      fun π => smoothedControl tLam (alg1PredMass dLam π vtx) η
    (∑ k : Fin 4, ∑ j : Fin 2,
      ClmA3BernsteinCell.psi 3 k.val lam * ClmA3BernsteinCell.psi 1 j.val xi *
        ((∑ πExt : PermanentOrder (WithPhantom V),
          ClmA3BernsteinCell.extOrderProb πExt *
            ∫ v : ℝ,
              ClmA3BernsteinCell.polyY T vtx η d₀ d₁ b₀ b₁ qCorner B wOld k j πExt v
              ∂(ν πExt)) +
          ClmA3BernsteinCell.polyA γ f T vtx d₀ d₁ b₀ b₁ qCorner k j X)) ≤
      lawTestValueWithGamma γ T vtx dLam ZLam qCellVal X ν bLam (1 - bLam) 1 B -
        f * tLam * (1 - X) := by
  intro qCellVal dLam tLam bLam ZLam
  let tEnd : Fin 2 → ℝ := ClmA3BernsteinCell.endpt (d₀ vtx) (d₁ vtx)
  let bEnd : Fin 2 → ℝ := ClmA3BernsteinCell.endpt b₀ b₁
  let wLam : WithPhantom V → ℝ := fun A => (1 - lam) * wOld 0 A + lam * wOld 1 A
  have hdEnd : ∀ i : Fin 2, ClmA3BernsteinCell.endpt d₀ d₁ i ∈ stdSimplex ℝ V := by
    intro i; fin_cases i <;> assumption
  have ht0 : ∀ i : Fin 2, 0 ≤ tEnd i := by
    intro i; fin_cases i
    · exact hd₀.1 vtx
    · exact hd₁.1 vtx
  have ht1 : ∀ i : Fin 2, tEnd i ≤ 1 := by
    intro i
    have hb' := alg1PredMass_bounds (hdEnd i) (Classical.arbitrary (PermanentOrder V)) vtx
    fin_cases i
    · change d₀ vtx ≤ 1
      change 0 ≤ _ ∧ _ + d₀ vtx ≤ 1 at hb'
      linarith only [hb'.1, hb'.2]
    · change d₁ vtx ≤ 1
      change 0 ≤ _ ∧ _ + d₁ vtx ≤ 1 at hb'
      linarith only [hb'.1, hb'.2]
  have hbEnd : ∀ i : Fin 2, bEnd i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i; fin_cases i <;> assumption
  have hqCell_eq : qCellVal =
      (1 - lam) * ((1 - xi) * qCorner 0 0 + xi * qCorner 0 1) +
        lam * ((1 - xi) * qCorner 1 0 + xi * qCorner 1 1) := by
    simp only [qCellVal, ClmA3BernsteinCell.cellInterp, ClmA3BernsteinCell.psi, Fin.sum_univ_two]
    norm_num
    ring
  have hwLam_nn : ∀ A ∈ rivalsOf vtx, 0 ≤ wLam A := fun A hA =>
    add_nonneg (mul_nonneg (sub_nonneg.mpr hlam.2) ((hwOld 0).1 A hA))
      (mul_nonneg hlam.1 ((hwOld 1).1 A hA))
  have hwLam_sum : ∑ A ∈ rivalsOf vtx, wLam A = 1 := by
    simp only [wLam, Finset.sum_add_distrib, ← Finset.mul_sum, (hwOld 0).2, (hwOld 1).2]
    ring
  let lhsTerm : Fin 4 → Fin 2 → PermanentOrder (WithPhantom V) → Fin (meshN + 1) → ℝ :=
    fun k j πExt idx =>
      ClmA3BernsteinCell.psi 3 k.val lam * ClmA3BernsteinCell.psi 1 j.val xi *
        (ClmA3BernsteinCell.polyY T vtx η d₀ d₁ b₀ b₁ qCorner B wOld k j πExt
            (meshPoint idx.val) +
          ClmA3BernsteinCell.polyA γ f T vtx d₀ d₁ b₀ b₁ qCorner k j X)
  let lhsPt : PermanentOrder (WithPhantom V) → Fin (meshN + 1) → ℝ :=
    fun πExt idx => ∑ k : Fin 4, ∑ j : Fin 2, lhsTerm k j πExt idx
  have hlhs_avg :
      (∑ k : Fin 4, ∑ j : Fin 2,
        ClmA3BernsteinCell.psi 3 k.val lam * ClmA3BernsteinCell.psi 1 j.val xi *
          ((∑ πExt : PermanentOrder (WithPhantom V),
            ClmA3BernsteinCell.extOrderProb πExt *
              ∫ v : ℝ,
                ClmA3BernsteinCell.polyY T vtx η d₀ d₁ b₀ b₁ qCorner B wOld k j πExt v
                ∂(ν πExt)) +
            ClmA3BernsteinCell.polyA γ f T vtx d₀ d₁ b₀ b₁ qCorner k j X)) =
      meshAvg ν lhsPt := by
    symm
    change meshAvg ν (fun π idx => ∑ k : Fin 4, ∑ j : Fin 2, lhsTerm k j π idx) = _
    rw [meshAvg_sum ν Finset.univ (fun k π idx => ∑ j : Fin 2, lhsTerm k j π idx)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [meshAvg_sum ν Finset.univ (fun j => lhsTerm k j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [lhsTerm]
    rw [meshAvg_mul ν _ _,
        meshAvg_add ν _ (fun _ _ => ClmA3BernsteinCell.polyA γ f T vtx d₀ d₁ b₀ b₁ qCorner k j X),
        meshAvg_const hν _,
        meshAvg_eq_sum_integral hν
          (fun πExt v => ClmA3BernsteinCell.polyY T vtx η d₀ d₁ b₀ b₁ qCorner B wOld k j πExt v)]
  let Gfn : PermanentOrder (WithPhantom V) → Fin (meshN + 1) → ℝ := fun πExt idx =>
    ZLam (ClmA3BernsteinCell.baseOrderOfExt πExt) (1 - meshPoint idx.val)
  let Ofn : PermanentOrder (WithPhantom V) → Fin (meshN + 1) → ℝ := fun πExt idx =>
    ∑ A ∈ rivalsOf vtx, wLam A *
      T.eval (πExt.keyClass (.base vtx))
        (ClmA3BernsteinCell.extRivalBit vtx πExt A) qCellVal (meshPoint idx.val)
  let Pfn : PermanentOrder (WithPhantom V) → Fin (meshN + 1) → ℝ := fun πExt idx =>
    posteriorOp (alg1PredMass dLam (ClmA3BernsteinCell.baseOrderOfExt πExt) vtx) tLam
      (ZLam (ClmA3BernsteinCell.baseOrderOfExt πExt)) 1
      (fun u => T.eval (πExt.keyClass (.base vtx))
        (ClmA3BernsteinCell.extRivalBit vtx πExt B)
        (exposureUpdate qCellVal tLam 1) u)
      (meshPoint idx.val)
  let c1 := γ * bLam
  let c2 := T.evalBaseline qCellVal * X
  let c3 := T.evalBaseline (exposureUpdate qCellVal tLam 1) * indepCoverageUpdate X tLam 1
  let c4 := f * tLam * (1 - X)
  let rhsPt : PermanentOrder (WithPhantom V) → Fin (meshN + 1) → ℝ := fun πExt idx =>
    (Gfn πExt idx - c1) + (Ofn πExt idx - c2) - (1 - bLam) * (Pfn πExt idx - c3) - c4
  have hpt_le : ∀ πExt idx, lhsPt πExt idx ≤ rhsPt πExt idx := by
    intro πExt idx
    let πBase := ClmA3BernsteinCell.baseOrderOfExt πExt
    let xEnd : Fin 2 → ℝ := fun i => alg1PredMass (ClmA3BernsteinCell.endpt d₀ d₁ i) πBase vtx
    have hxEnd : ∀ i, 0 ≤ xEnd i ∧ xEnd i + tEnd i ≤ 1 := by
      intro i
      have h := alg1PredMass_bounds (hdEnd i) πBase vtx
      fin_cases i <;> exact h
    have hval : meshPoint idx.val ∈ Set.Icc (0 : ℝ) 1 :=
      meshPoint_mem_Icc (Nat.le_of_lt_succ idx.isLt)
    have ha2 := a2_strip_pointwise h_a2 T hT γ f η hη
      tEnd xEnd bEnd (fun sEnd => qCorner sEnd 0) (fun sEnd => qCorner sEnd 1)
      ht0 ht1 hxEnd hbEnd hstrip
      (πExt.keyClass (.base vtx)) (ClmA3BernsteinCell.extRivalBit vtx πExt B)
      (rivalsOf vtx) (ClmA3BernsteinCell.extRivalBit vtx πExt) wOld hwOld
      X lam xi (meshPoint idx.val) hlam hxi hval
    have hpsi0 : ClmA3BernsteinCell.psi 1 (0 : Fin 2).val xi = 1 - xi := by
      simp [ClmA3BernsteinCell.psi]
    have hpsi1 : ClmA3BernsteinCell.psi 1 (1 : Fin 2).val xi = xi := by
      simp [ClmA3BernsteinCell.psi]
    have hpsi3 : ∀ k : ℕ, ClmA3BernsteinCell.psi 3 k lam = ClmA2LowerPoly.psi 3 k lam :=
      fun _ => rfl
    have hlhs_eq : lhsPt πExt idx =
        (1 - xi) * (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
          (ClmA2LowerPoly.Y_k T η (πExt.keyClass (.base vtx))
            (ClmA3BernsteinCell.extRivalBit vtx πExt B) (rivalsOf vtx)
            (ClmA3BernsteinCell.extRivalBit vtx πExt) wOld tEnd xEnd bEnd
            (fun sEnd => qCorner sEnd 0) k (meshPoint idx.val) +
           ClmA2LowerPoly.A_k γ f T tEnd bEnd (fun sEnd => qCorner sEnd 0) k X)) +
        xi * (∑ k : Fin 4, ClmA2LowerPoly.psi 3 k.1 lam *
          (ClmA2LowerPoly.Y_k T η (πExt.keyClass (.base vtx))
            (ClmA3BernsteinCell.extRivalBit vtx πExt B) (rivalsOf vtx)
            (ClmA3BernsteinCell.extRivalBit vtx πExt) wOld tEnd xEnd bEnd
            (fun sEnd => qCorner sEnd 1) k (meshPoint idx.val) +
           ClmA2LowerPoly.A_k γ f T tEnd bEnd (fun sEnd => qCorner sEnd 1) k X)) := by
      dsimp only [lhsPt, lhsTerm]
      simp only [Fin.sum_univ_two, hpsi0, hpsi1, hpsi3, polyY_eq_Y_k, polyA_eq_A_k,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [tEnd, xEnd, bEnd, πBase]
      ring
    have hxLam : (1 - lam) * xEnd 0 + lam * xEnd 1 = alg1PredMass dLam πBase vtx :=
      (alg1PredMass_segInterp d₀ d₁ lam πBase vtx).symm
    have htLam : (1 - lam) * tEnd 0 + lam * tEnd 1 = tLam := rfl
    have hbLam : (1 - lam) * bEnd 0 + lam * bEnd 1 = bLam := rfl
    dsimp only at ha2
    rw [hxLam, htLam, hbLam, ← hqCell_eq] at ha2
    have hrhs_eq :
        (∑ A ∈ rivalsOf vtx, wLam A *
          localScoreWithGamma γ T (πExt.keyClass (.base vtx))
            (ClmA3BernsteinCell.extRivalBit vtx πExt A)
            (ClmA3BernsteinCell.extRivalBit vtx πExt B)
            (alg1PredMass dLam πBase vtx) tLam
            (smoothedControl tLam (alg1PredMass dLam πBase vtx) η)
            qCellVal X bLam (1 - bLam) 1 (meshPoint idx.val)) -
          f * tLam * (1 - X) = rhsPt πExt idx := by
      have hw := weighted_localScore_eq (rivalsOf vtx) wLam hwLam_sum
        (fun A => T.eval (πExt.keyClass (.base vtx))
          (ClmA3BernsteinCell.extRivalBit vtx πExt A) qCellVal (meshPoint idx.val))
        (Gfn πExt idx) c1 c2 (Pfn πExt idx) c3 bLam
      exact congrArg (· - c4) hw
    exact hlhs_eq.le.trans (ha2.trans_eq hrhs_eq)
  have hO_avg : meshAvg ν Ofn =
      ∑ A ∈ rivalsOf vtx, wLam A * lawRivalExpectedCost T qCellVal vtx ν A := by
    change meshAvg ν (fun πExt idx => ∑ A ∈ rivalsOf vtx, wLam A *
      T.eval (πExt.keyClass (.base vtx))
        (ClmA3BernsteinCell.extRivalBit vtx πExt A) qCellVal (meshPoint idx.val)) = _
    rw [meshAvg_sum ν (rivalsOf vtx) (fun A πExt idx => wLam A *
      T.eval (πExt.keyClass (.base vtx))
        (ClmA3BernsteinCell.extRivalBit vtx πExt A) qCellVal (meshPoint idx.val))]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [meshAvg_mul ν (wLam A), ← lawRivalExpectedCost_eq_meshAvg T qCellVal vtx hν A]
  have hrhs_avg : meshAvg ν rhsPt =
      (lawExpectedGain ZLam ν - c1) +
        ((∑ A ∈ rivalsOf vtx, wLam A * lawRivalExpectedCost T qCellVal vtx ν A) - c2) -
        (1 - bLam) * (lawPosteriorExpectedCost T qCellVal vtx dLam ZLam ν 1 B - c3) - c4 := by
    change meshAvg ν (fun π idx =>
      (Gfn π idx - c1) + (Ofn π idx - c2) - (1 - bLam) * (Pfn π idx - c3) - c4) = _
    rw [meshAvg_score_comb hν Gfn Ofn Pfn c1 c2 c3 c4 (1 - bLam), hO_avg,
      lawExpectedGain_eq_meshAvg ZLam hν,
      lawPosteriorExpectedCost_eq_meshAvg T qCellVal vtx dLam ZLam hν B]
  let hne : (rivalsOf vtx).Nonempty :=
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
  set S := (rivalsOf vtx).sup' hne (fun A => lawRivalExpectedCost T qCellVal vtx ν A)
  have hsup : (∑ A ∈ rivalsOf vtx, wLam A * lawRivalExpectedCost T qCellVal vtx ν A) ≤ S := by
    calc (∑ A ∈ rivalsOf vtx, wLam A * lawRivalExpectedCost T qCellVal vtx ν A)
        ≤ ∑ A ∈ rivalsOf vtx, wLam A * S :=
          Finset.sum_le_sum fun A hA =>
            mul_le_mul_of_nonneg_left (Finset.le_sup' _ hA) (hwLam_nn A hA)
      _ = (∑ A ∈ rivalsOf vtx, wLam A) * S := (Finset.sum_mul _ _ _).symm
      _ = S := by rw [hwLam_sum, one_mul]
  have hle_rhs : meshAvg ν lhsPt ≤ meshAvg ν rhsPt := meshAvg_mono ν hpt_le
  rw [hlhs_avg]
  refine hle_rhs.trans ?_
  rw [hrhs_avg]
  have htv : lawTestValueWithGamma γ T vtx dLam ZLam qCellVal X ν bLam (1 - bLam) 1 B =
      (lawExpectedGain ZLam ν - c1) + (S - c2) -
        (1 - bLam) * (lawPosteriorExpectedCost T qCellVal vtx dLam ZLam ν 1 B - c3) := by
    unfold lawTestValueWithGamma testValueFromExpWithGamma
    have hbs : bLam + (1 - bLam) = 1 := by ring
    change 1 * (lawExpectedGain ZLam ν - c1) + (bLam + (1 - bLam)) * (S - c2) -
      (1 - bLam) * (lawPosteriorExpectedCost T qCellVal vtx dLam ZLam ν 1 B - c3) = _
    rw [hbs, one_mul, one_mul]
  rw [htv]
  change _ ≤ _ - c4
  linarith only [hsup]

end Proof_clm_a3_bernstein_cell

open Proof_clm_a3_bernstein_cell

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_a3_bernstein_cell (h_lem_5_1 : S_lem_5_1) (h_clm_a2_exposure_strips : S_clm_a2_exposure_strips) (h_clm_a2_lower_poly : S_clm_a2_lower_poly) (h_clm_a3_envelope_split : S_clm_a3_envelope_split) : S_clm_a3_bernstein_cell := by
  clear h_lem_5_1 h_clm_a2_exposure_strips
  intro V _ _ vtx T γ f η d₀ d₁ b₀ b₁ qCorner B wOld
    hT hη hd₀ hd₁ hb₀ hb₁ hq0 hq1 hcap _hB hwOld
  dsimp only
  let Yfn : Fin 4 → Fin 2 → PermanentOrder (WithPhantom V) → Fin (meshN + 1) → ℝ :=
    fun k j πExt idx =>
      ClmA3BernsteinCell.polyY T vtx η d₀ d₁ b₀ b₁ qCorner B wOld k j πExt (meshPoint idx.val)
  -- Minimizer existence on the mesh for each `(k, j, πExt)`
  refine ⟨fun k j πExt => (h_clm_a3_envelope_split (Yfn k j πExt)).2.2.2.2.1, ?_⟩
  intro jstar hjstar
  set Gamma1 := ClmA3BernsteinCell.gamma1 γ f T vtx η d₀ d₁ b₀ b₁ qCorner B wOld jstar
  set Gamma2 := ClmA3BernsteinCell.gamma2 T vtx η d₀ d₁ b₀ b₁ qCorner B wOld jstar
  have hprob_nn : ∀ πExt : PermanentOrder (WithPhantom V),
      0 ≤ ClmA3BernsteinCell.extOrderProb πExt :=
    fun _ => MeasureTheory.measureReal_nonneg
  -- Part (1): properties of `Gamma1`, `Gamma2`, and `IsLeast`
  have hpart1 : ∀ (k : Fin 4) (j : Fin 2),
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (Gamma1 k j) ∧
      IsPiecewiseLinearOnMesh (Gamma1 k j) ∧
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (Gamma2 k j) ∧
      AntitoneOn (Gamma2 k j) (Set.Icc (0 : ℝ) 1) ∧
      IsPiecewiseLinearOnMesh (Gamma2 k j) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        ClmA3BernsteinCell.lowerEnvOnMesh
          (fun idx => Gamma1 k j (meshPoint idx.val)) x = Gamma1 k j x) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        ClmA3BernsteinCell.lowerEnvOnMesh
          (fun idx => Gamma2 k j (meshPoint idx.val)) u = Gamma2 k j u) ∧
      (∀ X u : ℝ, 0 ≤ X → X ≤ u → u ≤ 1 →
        IsLeast
          { e : ℝ | ∃ ν : PermanentOrder (WithPhantom V) → MeasureTheory.Measure ℝ,
            (∀ πExt : PermanentOrder (WithPhantom V),
              IsMeshLaw (ν πExt) ∧ (∫ v : ℝ, v ∂(ν πExt)) ∈ Set.Icc X u) ∧
            e = (∑ πExt : PermanentOrder (WithPhantom V),
              ClmA3BernsteinCell.extOrderProb πExt *
                ∫ v : ℝ,
                  ClmA3BernsteinCell.polyY T vtx η d₀ d₁ b₀ b₁ qCorner B wOld k j πExt v
                  ∂(ν πExt)) +
              ClmA3BernsteinCell.polyA γ f T vtx d₀ d₁ b₀ b₁ qCorner k j X }
          (Gamma1 k j X + Gamma2 k j u)) := by
    intro k j
    let p1 : PermanentOrder (WithPhantom V) → ℝ → ℝ := fun πExt X =>
      ClmA3BernsteinCell.lowerEnvOnMesh (Yfn k j πExt) (max X (meshPoint (jstar k j πExt).val))
    let p2 : PermanentOrder (WithPhantom V) → ℝ → ℝ := fun πExt u =>
      ClmA3BernsteinCell.lowerEnvOnMesh (Yfn k j πExt) (min u (meshPoint (jstar k j πExt).val)) -
        ClmA3BernsteinCell.lowerEnvOnMesh (Yfn k j πExt) (meshPoint (jstar k j πExt).val)
    have hsp : ∀ πExt,
        (∀ X u : ℝ, 0 ≤ X → X ≤ u → u ≤ 1 →
          IsLeast (ClmA3BernsteinCell.lowerEnvOnMesh (Yfn k j πExt) '' Set.Icc X u)
            (p1 πExt X + p2 πExt u)) ∧
        IsPiecewiseLinearOnMesh (p1 πExt) ∧
        MonotoneOn (p1 πExt) (Set.Icc (0 : ℝ) 1) ∧
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (p1 πExt) ∧
        IsPiecewiseLinearOnMesh (p2 πExt) ∧
        AntitoneOn (p2 πExt) (Set.Icc (0 : ℝ) 1) ∧
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (p2 πExt) :=
      fun πExt => (h_clm_a3_envelope_split (Yfn k j πExt)).2.2.2.2.2 (jstar k j πExt)
        (hjstar k j πExt)
    obtain ⟨aA, bA, hA_eq⟩ := polyA_eq_affine γ f T vtx d₀ d₁ b₀ b₁ qCorner k j
    have hA_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
        (ClmA3BernsteinCell.polyA γ f T vtx d₀ d₁ b₀ b₁ qCorner k j) := by
      rw [hA_eq]; exact convexOn_affine aA bA
    have hA_pwl : IsPiecewiseLinearOnMesh
        (ClmA3BernsteinCell.polyA γ f T vtx d₀ d₁ b₀ b₁ qCorner k j) := by
      rw [hA_eq]; exact pwl_affine aA bA
    have hG1_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (Gamma1 k j) :=
      (convexOn_weighted_sum Finset.univ (fun π _ => hprob_nn π)
        (fun π _ => (hsp π).2.2.2.1)).add hA_conv
    have hG1_pwl : IsPiecewiseLinearOnMesh (Gamma1 k j) :=
      pwl_add (pwl_sum Finset.univ fun π _ => pwl_const_mul _ (hsp π).2.1) hA_pwl
    have hG2_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (Gamma2 k j) :=
      convexOn_weighted_sum Finset.univ (fun π _ => hprob_nn π)
        (fun π _ => (hsp π).2.2.2.2.2.2)
    have hG2_anti : AntitoneOn (Gamma2 k j) (Set.Icc (0 : ℝ) 1) :=
      antitoneOn_weighted_sum Finset.univ (fun π _ => hprob_nn π)
        (fun π _ => (hsp π).2.2.2.2.2.1)
    have hG2_pwl : IsPiecewiseLinearOnMesh (Gamma2 k j) :=
      pwl_sum Finset.univ fun π _ => pwl_const_mul _ (hsp π).2.2.2.2.1
    refine ⟨hG1_conv, hG1_pwl, hG2_conv, hG2_anti, hG2_pwl,
      fun x hx => lowerEnvOnMesh_eq_self hG1_conv hG1_pwl hx,
      fun u hu => lowerEnvOnMesh_eq_self hG2_conv hG2_pwl hu, ?_⟩
    intro X u hX0 hXu hu1
    have hGsum : Gamma1 k j X + Gamma2 k j u =
        (∑ πExt : PermanentOrder (WithPhantom V),
          ClmA3BernsteinCell.extOrderProb πExt * (p1 πExt X + p2 πExt u)) +
        ClmA3BernsteinCell.polyA γ f T vtx d₀ d₁ b₀ b₁ qCorner k j X := by
      change ((∑ πExt, ClmA3BernsteinCell.extOrderProb πExt * p1 πExt X) +
          ClmA3BernsteinCell.polyA γ f T vtx d₀ d₁ b₀ b₁ qCorner k j X) +
        (∑ πExt, ClmA3BernsteinCell.extOrderProb πExt * p2 πExt u) = _
      simp only [mul_add, Finset.sum_add_distrib]
      ring
    constructor
    · -- Attainment
      have hex : ∀ πExt : PermanentOrder (WithPhantom V),
          ∃ μ : MeasureTheory.Measure ℝ,
            IsMeshLaw μ ∧ (∫ v : ℝ, v ∂μ) ∈ Set.Icc X u ∧
            (∫ v : ℝ, ClmA3BernsteinCell.polyY T vtx η d₀ d₁ b₀ b₁ qCorner B wOld k j πExt v ∂μ) =
              p1 πExt X + p2 πExt u := by
        intro πExt
        obtain ⟨m, hm_mem, hgm⟩ := ((hsp πExt).1 X u hX0 hXu hu1).1
        have hm01 : m ∈ Set.Icc (0 : ℝ) 1 := ⟨hX0.trans hm_mem.1, hm_mem.2.trans hu1⟩
        obtain ⟨p, hp0, hp1, hpm, hpe⟩ :=
          ((h_clm_a3_envelope_split (Yfn k j πExt)).2.2.2.1 m hm01).1
        obtain ⟨μ, hμ, hμ_int⟩ := meshLaw_of_weights p hp0 hp1
        refine ⟨μ, hμ, ?_, ?_⟩
        · rw [hμ_int (fun v => v)]; simpa only [hpm] using hm_mem
        · rw [hμ_int]
          exact hpe.symm.trans hgm
      choose ν hν_law hν_mean hν_int using hex
      refine ⟨ν, fun πExt => ⟨hν_law πExt, hν_mean πExt⟩, ?_⟩
      rw [hGsum]
      congr 1
      exact Finset.sum_congr rfl fun πExt _ => by rw [hν_int πExt]
    · -- Lower bound
      rintro _ ⟨ν, hν, rfl⟩
      rw [hGsum]
      refine add_le_add (Finset.sum_le_sum fun πExt _ => ?_) le_rfl
      refine mul_le_mul_of_nonneg_left ?_ (hprob_nn πExt)
      obtain ⟨hμ, hmean⟩ := hν πExt
      let p : Fin (meshN + 1) → ℝ := fun idx => (ν πExt).real {meshPoint idx.val}
      have hp0 : ∀ idx, 0 ≤ p idx := fun _ => MeasureTheory.measureReal_nonneg
      have hp1 : ∑ idx, p idx = 1 := meshLaw_weights_sum hμ
      let m : ℝ := ∫ v : ℝ, v ∂(ν πExt)
      have hpm : ∑ idx, p idx * meshPoint idx.val = m := (meshLaw_integral_eq hμ (fun v => v)).symm
      have hm01 : m ∈ Set.Icc (0 : ℝ) 1 := ⟨hX0.trans hmean.1, hmean.2.trans hu1⟩
      have hle1 : p1 πExt X + p2 πExt u ≤
          ClmA3BernsteinCell.lowerEnvOnMesh (Yfn k j πExt) m :=
        ((hsp πExt).1 X u hX0 hXu hu1).2 ⟨m, hmean, rfl⟩
      have hle2 : ClmA3BernsteinCell.lowerEnvOnMesh (Yfn k j πExt) m ≤
          ∑ idx, p idx * Yfn k j πExt idx :=
        ((h_clm_a3_envelope_split (Yfn k j πExt)).2.2.2.1 m hm01).2 ⟨p, hp0, hp1, hpm, rfl⟩
      rw [meshLaw_integral_eq hμ]
      exact hle1.trans hle2
  refine ⟨hpart1, ?_, ?_⟩
  · -- Part (2): support lines and eq. (32) affine lower bound
    intro k j
    obtain ⟨hG1_conv, hG1_pwl, hG2_conv, hG2_anti, hG2_pwl, _, _, _⟩ := hpart1 k j
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x₀ hx₀
      obtain ⟨α₁, β₁, heq, hle, _⟩ := support_line_of_convex_pwl hG1_conv hG1_pwl hx₀
      exact ⟨α₁, β₁, heq, hle⟩
    · intro u₀ hu₀
      obtain ⟨α₂, β₂, heq, hle, hβ⟩ := support_line_of_convex_pwl hG2_conv hG2_pwl hu₀
      exact ⟨α₂, β₂, heq, hβ hG2_anti, hle⟩
    · intro y₁ y₂ hy₁ hy₂
      have hs1 := h_clm_a3_envelope_split y₁
      have hs2 := h_clm_a3_envelope_split y₂
      refine ⟨fun x hx => lowerEnvOnMesh_le_of_pwl hG1_pwl hy₁ hx,
        fun u hu => lowerEnvOnMesh_le_of_pwl hG2_pwl hy₂ hu,
        fun x₀ hx₀ => ?_, fun u₀ hu₀ => ?_⟩
      · obtain ⟨α₁, β₁, heq, hle, _⟩ := support_line_of_convex_pwl hs1.1 hs1.2.1 hx₀
        exact ⟨α₁, β₁, heq, hle⟩
      · obtain ⟨α₂, β₂, heq, hle, _⟩ := support_line_of_convex_pwl hs2.1 hs2.2.1 hu₀
        exact ⟨α₂, β₂, heq, hle⟩
    · intro α₁ β₁ α₂ β₂ hL₁ hL₂
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [ClmA3BernsteinCell.dualCoeffsOfSupport]
        split_ifs <;> linarith
      · dsimp only [ClmA3BernsteinCell.dualCoeffsOfSupport]
        split_ifs <;> linarith
      · intro X uq hX0 hXuq huq1
        exact dualCoeffs_le (hL₁ X ⟨hX0, hXuq.trans huq1⟩) (hL₂ uq ⟨hX0.trans hXuq, huq1⟩)
          le_rfl hXuq hXuq le_rfl
      · intro l q X u hq hl hXlo hXhi hu
        have hX0 : 0 ≤ X := (exposureLower_nonneg hq).trans hXlo
        have huq1 : exposureUpper q ≤ 1 := exposureUpper_le_one q
        exact dualCoeffs_le (hL₁ X ⟨hX0, hXhi.trans huq1⟩)
          (hL₂ (exposureUpper q) ⟨hX0.trans hXhi, huq1⟩)
          (hl.trans hXlo) (hXhi.trans hu) ((hl.trans hXlo).trans hXhi) hu
  · -- Part (3): outward corner bounds and eq. (33) Bernstein cell certificate
    obtain ⟨m₀, hm₀⟩ := hq0
    obtain ⟨hm₀_lo, hm₀_hi, hm₀_side⟩ := exposureKnot_interval_bounds m₀
    have hq_side : (∀ i r, qCorner i r ≤ 1) ∨ (∀ i r, 1 ≤ qCorner i r) := by
      rcases hm₀_side with hle | hge
      · exact Or.inl fun i r => (hm₀ i r).2.trans hle
      · exact Or.inr fun i r => hge.trans (hm₀ i r).1
    have hq_cap : ∀ i r, qCorner i r ∈ Set.Icc (0 : ℝ) exposureCap :=
      fun i r => ⟨hm₀_lo.trans (hm₀ i r).1, (hm₀ i r).2.trans hm₀_hi⟩
    intro lCorner uCorner hlu
    have hout : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
        ClmA3BernsteinCell.cellInterp lCorner lam xi ≤
          exposureLower (ClmA3BernsteinCell.cellInterp qCorner lam xi) ∧
        exposureUpper (ClmA3BernsteinCell.cellInterp qCorner lam xi) ≤
          ClmA3BernsteinCell.cellInterp uCorner lam xi :=
      fun lam hlam xi hxi =>
        ⟨cellInterp_exposureLower_le qCorner lCorner (fun i r => (hlu i r).1) hlam hxi,
         exposureUpper_le_cellInterp qCorner uCorner (fun i r => (hlu i r).2) hq_side hlam hxi⟩
    refine ⟨hout, ?_⟩
    intro aD bD cD hD hcert lam hlam xi hxi
    set qCellVal := ClmA3BernsteinCell.cellInterp qCorner lam xi
    set dLam : V → ℝ := fun v => ClmA3BernsteinCell.segInterp (d₀ v) (d₁ v) lam
    set tLam : ℝ := dLam vtx
    set bLam : ℝ := ClmA3BernsteinCell.segInterp b₀ b₁ lam
    set ZLam : PermanentOrder V → ℝ → ℝ :=
      fun π => smoothedControl tLam (alg1PredMass dLam π vtx) η
    have hqCell : qCellVal ∈ Set.Icc (0 : ℝ) exposureCap := cellInterp_mem_Icc hq_cap hlam hxi
    refine ⟨hqCell, ?_⟩
    intro X hX ν hν
    obtain ⟨hl_le, hu_ge⟩ := hout lam hlam xi hxi
    have hX0 : 0 ≤ X := (exposureLower_nonneg hqCell.1).trans hX.1
    have huq1 : exposureUpper qCellVal ≤ 1 := exposureUpper_le_one qCellVal
    -- Step 1: Bernstein positivity of `D_{kj}(l_int, u_int)`
    have hstep1 := bernstein_cell_nonneg aD bD cD lCorner uCorner hcert hlam hxi
    -- Step 2: `D_{kj}(l_int, u_int) ≤ Gamma1 k j X + Gamma2 k j (u(q)) ≤ E[polyY] + polyA`
    have hstep2 :
        (∑ k : Fin 4, ∑ j : Fin 2,
          ClmA3BernsteinCell.psi 3 k.val lam * ClmA3BernsteinCell.psi 1 j.val xi *
            (aD k j + bD k j * ClmA3BernsteinCell.cellInterp lCorner lam xi +
              cD k j * ClmA3BernsteinCell.cellInterp uCorner lam xi)) ≤
        ∑ k : Fin 4, ∑ j : Fin 2,
          ClmA3BernsteinCell.psi 3 k.val lam * ClmA3BernsteinCell.psi 1 j.val xi *
            ((∑ πExt : PermanentOrder (WithPhantom V),
              ClmA3BernsteinCell.extOrderProb πExt *
                ∫ v : ℝ,
                  ClmA3BernsteinCell.polyY T vtx η d₀ d₁ b₀ b₁ qCorner B wOld k j πExt v
                  ∂(ν πExt)) +
              ClmA3BernsteinCell.polyA γ f T vtx d₀ d₁ b₀ b₁ qCorner k j X) := by
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (psi_nonneg hlam.1 hlam.2) (psi_nonneg hxi.1 hxi.2))
      obtain ⟨hb_nn, hc_np, hD_le⟩ := hD k j
      have hmono : aD k j + bD k j * ClmA3BernsteinCell.cellInterp lCorner lam xi +
            cD k j * ClmA3BernsteinCell.cellInterp uCorner lam xi ≤
          aD k j + bD k j * X + cD k j * exposureUpper qCellVal := by
        have h1 : bD k j * ClmA3BernsteinCell.cellInterp lCorner lam xi ≤ bD k j * X :=
          mul_le_mul_of_nonneg_left (hl_le.trans hX.1) hb_nn
        have h2 : cD k j * ClmA3BernsteinCell.cellInterp uCorner lam xi ≤
            cD k j * exposureUpper qCellVal :=
          mul_le_mul_of_nonpos_left hu_ge hc_np
        linarith only [h1, h2]
      have hG_le := hD_le X (exposureUpper qCellVal) hX0 hX.2 huq1
      have hleast := ((hpart1 k j).2.2.2.2.2.2.2 X (exposureUpper qCellVal) hX0 hX.2 huq1).2
        ⟨ν, hν, rfl⟩
      exact (hmono.trans hG_le).trans hleast
    -- Step 3: Apply strip lower bound from Claim A.2.2
    have hstrip : ClmA2LowerPoly.IsExposureStrip (ClmA3BernsteinCell.endpt (d₀ vtx) (d₁ vtx))
        (fun sEnd => qCorner sEnd 0) (fun sEnd => qCorner sEnd 1) := by
      obtain ⟨m₁, hm₁⟩ := hq1
      refine ⟨⟨m₀, fun i => hm₀ i 0, fun i => hm₀ i 1⟩,
        ⟨m₁, fun i => hm₁ i 0, fun i => hm₁ i 1⟩, ?_⟩
      rcases hcap with hle | hge
      · exact Or.inl ⟨fun i => hle i 0, fun i => hle i 1⟩
      · exact Or.inr ⟨fun i => hge i 0, fun i => hge i 1⟩
    have hstep3 := strip_law_lower_bound h_clm_a2_lower_poly vtx T hT γ f η hη
      d₀ d₁ hd₀ hd₁ b₀ b₁ hb₀ hb₁ qCorner hstrip B wOld hwOld lam xi X hlam hxi
      ν (fun πExt => (hν πExt).1)
    have h0 : 0 ≤ lawTestValueWithGamma γ T vtx dLam ZLam qCellVal X ν bLam (1 - bLam) 1 B -
        f * tLam * (1 - X) := (hstep1.trans hstep2).trans hstep3
    linarith only [h0]

end UL
