import UL.Proof.clm_e_impl.Replay
import UL.Proof.clm_e_grad_est.H1
set_option autoImplicit false

/-! Lemma 2, first half: a uniform real level may be replaced by the right endpoint of its offer
interval, drawn with a single uniform integer. -/

namespace UL.Proof_clm_e_impl

open MeasureTheory UL.ClmETrajectory
open scoped ENNReal

section Offers

variable {n : ℕ} (h : CHist n) (a : RatArrival n)

lemma foldr_max_spec (l : List ℚ) : 0 ≤ l.foldr max 0 ∧ (∀ u ∈ l, u ≤ l.foldr max 0) ∧
    (l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    simp only [List.foldr_cons]
    refine ⟨h0.trans (le_max_right _ _), ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact le_max_left _ _
      · exact (h1 u hu).trans (le_max_right _ _)
    · rcases max_choice x (l.foldr max 0) with h | h <;> rw [h]
      · right; simp
      · rcases h2 with h2 | h2
        · left; exact h2
        · right; simp [h2]

lemma foldr_min_spec (V : ℚ) (l : List ℚ) : (∀ u ∈ l, l.foldr min V ≤ u) ∧ l.foldr min V ≤ V ∧
    (l.foldr min V = V ∨ l.foldr min V ∈ l) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨h1, h0, h2⟩ := ih
    simp only [List.foldr_cons]
    refine ⟨?_, (min_le_right _ _).trans h0, ?_⟩
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (h1 u hu)
    · rcases min_choice x (l.foldr min V) with h | h <;> rw [h]
      · right; simp
      · rcases h2 with h2 | h2
        · left; exact h2
        · right; simp [h2]

lemma VQ_nonneg : 0 ≤ VQ h a := (foldr_max_spec _).1

lemma VQ_mem (hV : 0 < VQ h a) : VQ h a ∈ offers h a :=
  ((foldr_max_spec (offers h a)).2.2).resolve_left hV.ne'

lemma offerDen_pos : 0 < offerDen h a :=
  List.prod_pos fun d hd => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hd; exact q.den_pos

/-- `offerDen` clears every offer. -/
lemma offerDen_clears {u : ℚ} (hu : u ∈ offers h a) (h0 : 0 ≤ u) :
    ∃ k : ℕ, (offerDen h a : ℚ) * u = k := by
  have hdvd : u.den ∣ offerDen h a := List.dvd_prod (List.mem_map_of_mem hu)
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨c * u.num.toNat, ?_⟩
  have h1 : ((u.num.toNat : ℕ) : ℚ) = u.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 h0)
  rw [hc]; push_cast; rw [h1]
  have h2 : (u.den : ℚ) * u = u.num := Rat.den_mul_eq_num u
  calc (u.den : ℚ) * c * u = c * (u.den * u) := by ring
    _ = c * u.num := by rw [h2]

lemma offers_nonneg {u : ℚ} (hu : u ∈ offers h a) : 0 ≤ u := by
  simp only [offers, List.mem_flatMap, List.mem_ofFn] at hu
  obtain ⟨b, -, i, rfl⟩ := hu; exact b.weight_nonneg i

/-- Number of unit steps of size `1/D` in `[0, V]`. -/
def levelN : ℕ := ((offerDen h a : ℚ) * VQ h a).num.toNat

lemma levelN_eq (hV : 0 < VQ h a) : ((levelN h a : ℕ) : ℚ) = offerDen h a * VQ h a := by
  obtain ⟨k, hk⟩ := offerDen_clears h a (VQ_mem h a hV) hV.le
  unfold levelN; rw [hk]; simp

lemma levelN_pos (hV : 0 < VQ h a) : 0 < levelN h a := by
  have h1 := levelN_eq h a hV
  have h2 : (0 : ℚ) < offerDen h a := by exact_mod_cast offerDen_pos h a
  have : (0 : ℚ) < (levelN h a : ℕ) := by rw [h1]; positivity
  exact_mod_cast this

/-- The discrete level of a real level `w`. -/
noncomputable def up (w : ℝ) : ℚ := levelOf h a (Nat.floor ((offerDen h a : ℝ) * w))

/-- `up w` separates the offers exactly as `w` does, outside the grid `ℤ / D`. -/
lemma up_spec (hV : 0 < VQ h a) {w : ℝ} (hw0 : 0 < w) (hwV : w ≤ VQ h a)
    (hgrid : ∀ k : ℕ, (offerDen h a : ℝ) * w ≠ k) :
    up h a w ∈ offers h a ∧ 0 < up h a w ∧
      ∀ u ∈ offers h a, (w ≤ (u : ℝ) ↔ up h a w ≤ u) := by
  have hD : (0 : ℝ) < offerDen h a := by exact_mod_cast offerDen_pos h a
  set r := Nat.floor ((offerDen h a : ℝ) * w) with hr
  have key : ∀ u ∈ offers h a, (w ≤ (u : ℝ) ↔ (r : ℚ) < offerDen h a * u) := by
    intro u hu
    obtain ⟨k, hk⟩ := offerDen_clears h a hu (offers_nonneg h a hu)
    have hkR : (offerDen h a : ℝ) * (u : ℝ) = k := by exact_mod_cast hk
    rw [hk]
    have h1 : ((r : ℚ) < k) ↔ r < k := by exact_mod_cast Iff.rfl
    rw [h1, hr, Nat.floor_lt (by positivity), ← hkR]
    constructor
    · intro hle
      refine lt_of_le_of_ne (mul_le_mul_of_nonneg_left hle hD.le) ?_
      rw [hkR]; exact hgrid k
    · intro hlt; exact (lt_of_mul_lt_mul_left hlt hD.le).le
  set l := (offers h a).filter fun u => decide ((r : ℚ) < offerDen h a * u) with hl
  obtain ⟨h1, h2, h3⟩ := foldr_min_spec (VQ h a) l
  have hVl : VQ h a ∈ l := List.mem_filter.2 ⟨VQ_mem h a hV, by
    simpa using (key _ (VQ_mem h a hV)).1 hwV⟩
  have hmem : up h a w ∈ l := by
    change l.foldr min (VQ h a) ∈ l
    rcases h3 with h3 | h3
    · rw [h3]; exact hVl
    · exact h3
  have hmem' := List.mem_filter.1 hmem
  have hwu : w ≤ ((up h a w : ℚ) : ℝ) := (key _ hmem'.1).2 (by simpa using hmem'.2)
  refine ⟨hmem'.1, by exact_mod_cast hw0.trans_le hwu, fun u hu => ⟨fun hle => ?_, fun hle => ?_⟩⟩
  · exact h1 u (List.mem_filter.2 ⟨hu, by simpa using (key u hu).1 hle⟩)
  · exact hwu.trans (by exact_mod_cast hle)

end Offers

lemma uniformNat_apply {N : ℕ} (hN : 0 < N) (r : ℕ) :
    CostModel.uniformNat N r = if r < N then (N : ℝ≥0∞)⁻¹ else 0 := by
  classical
  unfold CostModel.uniformNat
  rw [dif_pos hN]
  letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [PMF.map_apply]
  split_ifs with hr
  · rw [tsum_eq_single ⟨r, hr⟩]
    · simp
    · intro b hb; rw [if_neg]; rintro rfl; exact hb rfl
  · rw [ENNReal.tsum_eq_zero.2]
    intro b; rw [if_neg]; rintro rfl; exact hr b.isLt

section Law

variable (selFn : SelFn) (ctrlFn : CtrlFn) {n : ℕ} (h : CHist n) (a : RatArrival n)

lemma mem_offered_iff (x : ℝ) : x ∈ offeredWeightsFinset (selH selFn ctrlFn h) a.toArrival ↔
    x = 0 ∨ ∃ u ∈ offers h a, (u : ℝ) = x := by
  classical
  have hmap : (selH selFn ctrlFn h).map Prod.fst ++ [a.toArrival] =
      (h.map Prod.fst ++ [a]).map RatArrival.toArrival := by simp [selH]
  unfold offeredWeightsFinset
  rw [hmap]
  simp only [Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image,
    Finset.mem_univ, true_and, offers, List.mem_flatMap, List.mem_ofFn]
  constructor
  · rintro (h0 | ⟨b', hb', v, rfl⟩)
    · exact Or.inl h0
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
      cases v with
      | none => exact Or.inl rfl
      | some i => exact Or.inr ⟨_, ⟨b, hb, i, rfl⟩, rfl⟩
  · rintro (h0 | ⟨u, ⟨b, hb, i, rfl⟩, rfl⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨_, List.mem_map_of_mem hb, some i, rfl⟩

lemma maxOffered_eq : maxOfferedWeight (selH selFn ctrlFn h) a.toArrival = (VQ h a : ℝ) := by
  refine le_antisymm (Finset.max'_le _ _ _ fun x hx => ?_) (Finset.le_max' _ _ ?_)
  · rcases (mem_offered_iff selFn ctrlFn h a x).1 hx with rfl | ⟨u, hu, rfl⟩
    · exact_mod_cast VQ_nonneg h a
    · exact_mod_cast (foldr_max_spec (offers h a)).2.1 u hu
  · rw [mem_offered_iff]
    rcases (foldr_max_spec (offers h a)).2.2 with h0 | h0
    · left; unfold VQ; rw [h0]; simp
    · right; exact ⟨_, h0, rfl⟩

/-- The discrete level has the law of the uniform real level, and separates offers like it. -/
theorem level_law (hV : 0 < VQ h a) :
    Measurable (up h a) ∧
    Measure.map (up h a) (levelMeasure (selH selFn ctrlFn h) a.toArrival) =
      (levelPMF h a).toMeasure ∧
    ∀ᵐ w ∂levelMeasure (selH selFn ctrlFn h) a.toArrival,
      up h a w ∈ offers h a ∧ 0 < up h a w ∧ ∀ u ∈ offers h a, (w ≤ (u : ℝ) ↔ up h a w ≤ u) := by
  have hmax := maxOffered_eq selFn ctrlFn h a
  have hVR : (0 : ℝ) < VQ h a := by exact_mod_cast hV
  have hlev := Proof_clm_e_grad_est.levelMeasure_eq_smul_restrict
    (selH selFn ctrlFn h) a.toArrival (by rw [hmax]; exact hVR)
  rw [hmax] at hlev
  set D := offerDen h a with hDdef
  have hD : (0 : ℝ) < D := by exact_mod_cast offerDen_pos h a
  set N := levelN h a with hNdef
  have hN : 0 < N := levelN_pos h a hV
  have hNV : (N : ℝ) = D * VQ h a := by exact_mod_cast levelN_eq h a hV
  have hfl : Measurable fun w : ℝ => Nat.floor ((D : ℝ) * w) :=
    Nat.measurable_floor.comp (measurable_const.mul measurable_id)
  have hup : Measurable (up h a) :=
    (Measurable.of_discrete (f := levelOf h a)).comp hfl
  -- law of the integer part
  have hflaw : Measure.map (fun w : ℝ => Nat.floor ((D : ℝ) * w))
      (levelMeasure (selH selFn ctrlFn h) a.toArrival) = (CostModel.uniformNat N).toMeasure := by
    refine Proof_clm_e_trajectory_Race2.P4Aux.measure_eq_pmf_toMeasure_of_singleton _ _ fun r => ?_
    rw [Measure.map_apply hfl (measurableSet_singleton r), hlev, Measure.smul_apply,
      ← Measure.restrict_congr_set (Ico_ae_eq_Ioc (a := (0 : ℝ)) (b := (VQ h a : ℝ))),
      Measure.restrict_apply (hfl (measurableSet_singleton r)), uniformNat_apply hN, smul_eq_mul]
    by_cases hr : r < N
    · rw [if_pos hr]
      have hset : (fun w : ℝ => Nat.floor ((D : ℝ) * w)) ⁻¹' {r} ∩ Set.Ico (0 : ℝ) (VQ h a) =
          Set.Ico ((r : ℝ) / D) (((r : ℝ) + 1) / D) := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
        have hrN : (r : ℝ) + 1 ≤ N := by exact_mod_cast hr
        constructor
        · rintro ⟨h1, h2, -⟩
          have h3 := (Nat.floor_eq_iff (by positivity : 0 ≤ (D : ℝ) * w)).1 h1
          exact ⟨by rw [div_le_iff₀ hD]; linarith [h3.1], by rw [lt_div_iff₀ hD]; linarith [h3.2]⟩
        · rintro ⟨h1, h2⟩
          have h0 : 0 ≤ w := le_trans (by positivity) h1
          rw [div_le_iff₀ hD] at h1; rw [lt_div_iff₀ hD] at h2
          refine ⟨(Nat.floor_eq_iff (by positivity)).2 ⟨by linarith, by linarith⟩, h0, ?_⟩
          have : (D : ℝ) * w < D * VQ h a := by rw [← hNV]; linarith
          exact lt_of_mul_lt_mul_left this hD.le
      rw [hset, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
      have : 1 / (VQ h a : ℝ) * (((r : ℝ) + 1) / D - r / D) = (N : ℝ)⁻¹ := by
        rw [hNV]; field_simp; ring
      rw [this, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hN), ENNReal.ofReal_natCast]
    · rw [if_neg hr]
      have hset : (fun w : ℝ => Nat.floor ((D : ℝ) * w)) ⁻¹' {r} ∩ Set.Ico (0 : ℝ) (VQ h a) = ∅ := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico,
          Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        intro h1 h0
        by_contra hlt; push_neg at hlt
        have h3 := (Nat.floor_eq_iff (by positivity : 0 ≤ (D : ℝ) * w)).1 h1
        have h4 : (D : ℝ) * w < N := by rw [hNV]; exact mul_lt_mul_of_pos_left hlt hD
        have h5 : (N : ℝ) ≤ r := by exact_mod_cast not_lt.1 hr
        linarith [h3.1]
      rw [hset, measure_empty, mul_zero]
  refine ⟨hup, ?_, ?_⟩
  · have h1 : up h a = levelOf h a ∘ fun w : ℝ => Nat.floor ((D : ℝ) * w) := rfl
    rw [h1, ← Measure.map_map Measurable.of_discrete hfl, hflaw,
      PMF.toMeasure_map (f := levelOf h a) (hf := Measurable.of_discrete)]
    rfl
  · rw [hlev]
    refine Measure.ae_smul_measure ?_ _
    have hgrid : ∀ᵐ w ∂(volume.restrict (Set.Ioc (0 : ℝ) (VQ h a))), ∀ k : ℕ, (D : ℝ) * w ≠ k := by
      refine ae_all_iff.2 fun k => ae_restrict_of_ae ?_
      have : ∀ᵐ w ∂(volume : Measure ℝ), w ≠ (k : ℝ) / D :=
        Measure.ae_ne volume _
      filter_upwards [this] with w hw he
      exact hw (by rw [eq_div_iff hD.ne']; linarith)
    filter_upwards [hgrid, ae_restrict_mem measurableSet_Ioc] with w hg hw
    exact up_spec h a hV hw.1 hw.2 hg

end Law

end UL.Proof_clm_e_impl
