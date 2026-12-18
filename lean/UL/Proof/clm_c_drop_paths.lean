import UL.Stmt.clm_c_drop_paths
set_option autoImplicit false

namespace UL

open MeasureTheory

section ClmCDropPathsRace3

private lemma r3_meshPoint_zero : meshPoint 0 = 0 := by
  simp [meshPoint, meshN]

private lemma r3_meshPoint_N : meshPoint meshN = 1 := by
  simp [meshPoint, meshN]

private lemma r3_meshPoint_lt_succ (k : ℕ) : meshPoint k < meshPoint (k + 1) := by
  have hN : (0 : ℝ) < (meshN : ℝ) := by norm_num [meshN]
  exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) hN

private lemma r3_isControl_step {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {k : ℕ} (hk : k < meshN) {r : ℝ}
    (hr : r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1))) :
    Z r - Z (meshPoint k) ≤ (x + t) * (r - meshPoint k) := by
  obtain ⟨a, b, hab⟩ := hZ.1.2 k hk
  have hlt := r3_meshPoint_lt_succ k
  set mid : ℝ := (meshPoint k + meshPoint (k + 1)) / 2 with hmid_def
  have hmid : mid ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)) :=
    ⟨by rw [hmid_def]; linarith, by rw [hmid_def]; linarith⟩
  have hloc : Z =ᶠ[nhds mid] fun u => a * u + b := by
    filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with u hu
    exact hab u ⟨hu.1.le, hu.2.le⟩
  have ha : deriv Z mid = a := by
    rw [hloc.deriv_eq]
    simpa using (((hasDerivAt_id mid).const_mul a).add_const b).deriv
  have ha_le : a ≤ x + t := ha ▸ (hZ.2.2.2.1 k hk mid hmid).2
  rw [hab r hr, hab (meshPoint k) ⟨le_rfl, hlt.le⟩]
  nlinarith [hr.1]

private lemma r3_isControl_mesh {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {k : ℕ} (hk : k ≤ meshN) : Z (meshPoint k) ≤ (x + t) * meshPoint k := by
  induction k with
  | zero => simp [r3_meshPoint_zero, hZ.2.1]
  | succ k ih =>
    have hkl : k < meshN := Nat.lt_of_succ_le hk
    linarith [ih hkl.le, r3_isControl_step hZ hkl ⟨(r3_meshPoint_lt_succ k).le, le_rfl⟩]

private lemma r3_isControl_le {t x : ℝ} {Z : ℝ → ℝ} (hZ : IsControl t x Z)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : Z r ≤ (x + t) * r := by
  rcases hr.2.eq_or_lt with rfl | hlt
  · simpa [r3_meshPoint_N] using r3_isControl_mesh hZ le_rfl
  · have hN : (0 : ℝ) < (meshN : ℝ) := by norm_num [meshN]
    set k := Nat.floor ((meshN : ℝ) * r)
    have hk0 : (k : ℝ) ≤ (meshN : ℝ) * r := Nat.floor_le (mul_nonneg hN.le hr.1)
    have hk1 : (meshN : ℝ) * r < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hkN : k < meshN := by
      have : (k : ℝ) < (meshN : ℝ) := lt_of_le_of_lt hk0 (by nlinarith)
      exact_mod_cast this
    have hlo : meshPoint k ≤ r := by
      rw [meshPoint, div_le_iff₀ hN]; linarith
    have hhi : r ≤ meshPoint (k + 1) := by
      rw [meshPoint, le_div_iff₀ hN]; push_cast; linarith
    linarith [r3_isControl_mesh hZ hkN.le, r3_isControl_step hZ hkN ⟨hlo, hhi⟩]

private lemma r3_posteriorOp_le_one {t x : ℝ} {Z G : ℝ → ℝ}
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hxt : x + t ≤ 1) (hZ : IsControl t x Z)
    (hG : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ G u ∧ G u ≤ 1)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    posteriorOp x t Z 1 G v ≤ 1 := by
  have hr : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have h1 : x * G (branchCoverage1 x t Z v) ≤ x := by
    rcases hx.eq_or_lt with rfl | hxp
    · simp
    · have hlo := hZ.2.2.2.2 (1 - v) hr
      have hhi := r3_isControl_le hZ hr
      have hu : branchCoverage1 x t Z v ∈ Set.Icc (0 : ℝ) 1 := by
        unfold branchCoverage1
        constructor
        · have : ((x + t) * (1 - v) - Z (1 - v)) / x ≤ 1 :=
            (div_le_one hxp).mpr (by nlinarith [hr.1, hr.2])
          linarith
        · have : 0 ≤ ((x + t) * (1 - v) - Z (1 - v)) / x :=
            div_nonneg (by linarith) hxp.le
          linarith
      nlinarith [(hG _ hu).2]
  have h0 : (1 - x) * G (branchCoverage0 x t Z 1 v) ≤ 1 - x := by
    rcases (show x ≤ 1 by linarith).eq_or_lt with rfl | hxl
    · simp
    · have hden : 0 < 1 - x := by linarith
      have hu : branchCoverage0 x t Z 1 v ∈ Set.Icc (0 : ℝ) 1 := by
        change 0 ≤ 1 - ((1 - (x + t)) * (1 - v) + (1 - 1) * Z (1 - v)) / (1 - x) ∧
          1 - ((1 - (x + t)) * (1 - v) + (1 - 1) * Z (1 - v)) / (1 - x) ≤ 1
        rw [sub_self, zero_mul, add_zero]
        constructor
        · have : (1 - (x + t)) * (1 - v) / (1 - x) ≤ 1 :=
            (div_le_one hden).mpr (by nlinarith [hr.1, hr.2, ht, hxt])
          linarith
        · have : 0 ≤ (1 - (x + t)) * (1 - v) / (1 - x) :=
            div_nonneg (mul_nonneg (by linarith) hr.1) hden.le
          linarith
      nlinarith [(hG _ hu).2]
  unfold posteriorOp
  linarith

private lemma r3_continuous_eval (T : CostTable) (τ : Fin 4) (e : Fin 2) (q : ℝ) :
    Continuous (fun v => T.eval τ e q v) := by
  have hm : ∀ f : ℕ → ℝ, Continuous (meshInterp f) := fun f => by
    unfold meshInterp; fun_prop
  unfold CostTable.eval CostTable.evalAtKnot exposureInterp
  split_ifs
  · exact hm _
  · exact hm _
  · refine continuous_finset_sum _ fun j _ => ?_
    split_ifs
    · exact (continuous_const.mul (hm _)).add (continuous_const.mul (hm _))
    · exact continuous_const

private lemma r3_continuousOn_sumY (T : CostTable) (t q q' b : Fin 2 → ℝ)
    (Z : ClmCDropPaths.PathClassBit → Fin 2 → ℝ → ℝ)
    (wA : ClmCDropPaths.PathClassBit → Fin 2 → Fin 2 → ℝ)
    (c : ClmCDropPaths.PathClassBit) (k : Fin 4)
    (hZc : ∀ i : Fin 2, ContinuousOn (Z c i) (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (ClmCDropPaths.sumY T t q q' b Z wA c k) (Set.Icc (0 : ℝ) 1) := by
  have hmaps : Set.MapsTo (fun v : ℝ => 1 - v) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
    fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩
  unfold ClmCDropPaths.sumY
  refine continuousOn_finset_sum _ fun i _ =>
    continuousOn_finset_sum _ fun j _ =>
      continuousOn_finset_sum _ fun r _ => ?_
  split_ifs
  · have hZf : ContinuousOn (fun v : ℝ => Z c i (1 - v)) (Set.Icc (0 : ℝ) 1) :=
      (hZc i).comp (continuous_const.sub continuous_id).continuousOn hmaps
    have hF : ContinuousOn (fun v => ∑ eA : Fin 2, wA c i eA * T.eval c.cls eA (q j) v)
        (Set.Icc (0 : ℝ) 1) :=
      (continuous_finset_sum _ fun eA _ =>
        continuous_const.mul (r3_continuous_eval T c.cls eA (q j))).continuousOn
    have hG := r3_continuous_eval T c.cls c.bit (q' j)
    have hb1 : ContinuousOn (branchCoverage1 (c.mass i) (t i) (Z c i)) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.sub
        (((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).sub hZf).div_const _)
    have hb0 : ContinuousOn (branchCoverage0 (c.mass i) (t i) (Z c i) 1) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.sub
        (((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).add
          (continuousOn_const.mul hZf)).div_const _)
    unfold ClmCDropPaths.termY posteriorOp
    exact (hZf.add hF).sub (continuousOn_const.mul
      ((continuousOn_const.mul (hG.comp_continuousOn hb1)).add
        (continuousOn_const.mul (hG.comp_continuousOn hb0))))
  · exact continuousOn_const

private lemma r3_integrable_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hμ : ∀ᵐ v ∂μ, v ∈ Set.Icc (0 : ℝ) 1) : Integrable g μ := by
  have h := hg.integrableOn_compact (μ := μ) isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h

private lemma r3_sig_mass {Path : Type*} (x : Path → Fin 2 → ℝ) (τ : Path → Fin 4)
    (bit : Path → Fin 2) (π : Path) (i : Fin 2) :
    (ClmCDropPaths.signature x τ bit π).mass i = x π i := by
  fin_cases i <;> rfl

end ClmCDropPathsRace3

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_c_drop_paths : S_clm_c_drop_paths := by
  intro T hT t q q' b ht hq hq' hb γ f X Z hZ wA hwA Path Rival _ _ x τ bit hx p hp0 hp1
    wKept hwKept
  classical
  set sig := ClmCDropPaths.signature x τ bit
  set C := ClmCDropPaths.combinedSet x τ bit
  set pComb := ClmCDropPaths.combinedProb x τ bit p
  set K := ClmCDropPaths.keptSet x τ bit wKept
  set δ_miss := ClmCDropPaths.missingMass x τ bit wKept
  set Y_term := ClmCDropPaths.termY T t q q' b Z wA
  set Y := ClmCDropPaths.sumY T t q q' b Z wA
  set A := ClmCDropPaths.sumA γ T t q q' b f X
  have h_term : ∀ c : ClmCDropPaths.PathClassBit,
      (∀ i : Fin 2, 0 ≤ c.mass i ∧ c.mass i + t i ≤ 1) →
      ∀ (i j r : Fin 2) (v : ℝ), v ∈ Set.Icc (0 : ℝ) 1 → -1 ≤ Y_term c i j r v := by
    intro c hc i j r v hv
    have hci := hc i
    have hZci := hZ c i hci.1 hci.2
    have hr : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hZ0 : 0 ≤ Z c i (1 - v) :=
      le_trans (mul_nonneg (ht i).1 hr.1) (hZci.2.2.2.2 (1 - v) hr)
    have hF0 : 0 ≤ ∑ eA : Fin 2, wA c i eA * T.eval c.cls eA (q j) v :=
      Finset.sum_nonneg fun eA _ => mul_nonneg ((hwA c i hci.1 hci.2).1 eA) (by
        have hTv := (hT.2.2 c.cls eA (q j) (hq j)).1 v hv; linarith)
    have hG : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ T.eval c.cls c.bit (q' j) u ∧ T.eval c.cls c.bit (q' j) u ≤ 1 := fun u hu => by
      have hTu := (hT.2.2 c.cls c.bit (q' j) (hq' j)).1 u hu
      exact ⟨by linarith, hTu.2.2⟩
    have hP1 := r3_posteriorOp_le_one (ht i).1 hci.1 hci.2 hZci hG hv
    have hprod : (1 - b r) * posteriorOp (c.mass i) (t i) (Z c i) 1
        (fun u => T.eval c.cls c.bit (q' j) u) v ≤ 1 := by
      have hbr0 : 0 ≤ 1 - b r := by linarith [(hb r).2]
      have hbr1 : 1 - b r ≤ 1 := by linarith [(hb r).1]
      exact (mul_le_of_le_one_right hbr0 hP1).trans hbr1
    dsimp [Y_term, ClmCDropPaths.termY]
    linarith
  have h_card : ∀ k : Fin 4,
      (Finset.univ.filter (fun q3 : Fin 2 × Fin 2 × Fin 2 =>
        (q3.1 : ℕ) + (q3.2.1 : ℕ) + (q3.2.2 : ℕ) = (k : ℕ))).card ≤ 3 := by
    decide
  have h_sum : ∀ c : ClmCDropPaths.PathClassBit,
      (∀ i : Fin 2, 0 ≤ c.mass i ∧ c.mass i + t i ≤ 1) →
      ∀ (k : Fin 4) (v : ℝ), v ∈ Set.Icc (0 : ℝ) 1 → -3 ≤ Y c k v := by
    intro c hc k v hv
    have ht000 := h_term c hc 0 0 0 v hv
    have ht001 := h_term c hc 0 0 1 v hv
    have ht010 := h_term c hc 0 1 0 v hv
    have ht011 := h_term c hc 0 1 1 v hv
    have ht100 := h_term c hc 1 0 0 v hv
    have ht101 := h_term c hc 1 0 1 v hv
    have ht110 := h_term c hc 1 1 0 v hv
    have ht111 := h_term c hc 1 1 1 v hv
    dsimp [Y, ClmCDropPaths.sumY]
    fin_cases k <;> simp [Fin.sum_univ_two] at * <;> linarith
  have h_fiber : ∀ g : Path → ℝ,
      (∑ π : Path, g π) =
        ∑ c ∈ C, ∑ π ∈ Finset.univ.filter (fun π => sig π = c), g π := by
    intro g
    have hmap : ∀ π ∈ (Finset.univ : Finset Path), sig π ∈ C := fun π _ =>
      Finset.mem_image_of_mem sig (Finset.mem_univ π)
    refine (Finset.sum_fiberwise_of_maps_to hmap g).symm.trans ?_
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext π; simp [sig]
  have h_pComb : ∀ ν c,
      pComb ν c = ∑ π ∈ Finset.univ.filter (fun π => sig π = c), p ν π := by
    intro ν c
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext π; simp [sig]
  have h_pComb0 : ∀ ν c, 0 ≤ pComb ν c := fun ν c => by
    rw [h_pComb]; exact Finset.sum_nonneg fun π _ => hp0 ν π
  have h_pComb1 : ∀ ν, ∑ c ∈ C, pComb ν c = 1 := fun ν => by
    calc ∑ c ∈ C, pComb ν c
        = ∑ c ∈ C, ∑ π ∈ Finset.univ.filter (fun π => sig π = c), p ν π :=
          Finset.sum_congr rfl fun c _ => h_pComb ν c
      _ = ∑ π : Path, p ν π := (h_fiber (p ν)).symm
      _ = 1 := hp1 ν
  have h_addA : ∀ (ν : Rival) (I : Path → ℝ) (k : Fin 4),
      (∑ π : Path, p ν π * (I π + A k)) = (∑ π : Path, p ν π * I π) + A k := by
    intro ν I k
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp1 ν, one_mul]
  have h_comb : ∀ (ν₀ : Rival) (k : Fin 4) (v : ℝ),
      (∑ π : Path, p ν₀ π * (Y (sig π) k v + A k)) =
        (∑ c ∈ C, pComb ν₀ c * Y c k v) + A k := by
    intro ν₀ k v
    rw [h_addA ν₀ (fun π => Y (sig π) k v) k, h_fiber]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [h_pComb, Finset.sum_mul]
    refine Finset.sum_congr rfl fun π hπ => ?_
    rw [(Finset.mem_filter.mp hπ).2]
  have hKC : K ⊆ C := fun c hc => (Finset.mem_filter.mp hc).1
  have hCval : ∀ c ∈ C, ∀ i : Fin 2, 0 ≤ c.mass i ∧ c.mass i + t i ≤ 1 := by
    intro c hc i
    obtain ⟨π, _, rfl⟩ := Finset.mem_image.mp hc
    simpa [r3_sig_mass] using hx π i
  refine ⟨h_term, h_card, h_sum, h_comb, fun ν₀ => ?_⟩
  have hδ : δ_miss ν₀ =
      (∑ c ∈ K, (pComb ν₀ c - wKept c ν₀)) + (∑ c ∈ C \ K, pComb ν₀ c) := by
    have hs := Finset.sum_sdiff hKC (f := pComb ν₀)
    have h1 := h_pComb1 ν₀
    have hd := Finset.sum_sub_distrib (s := K) (f := pComb ν₀) (g := fun c => wKept c ν₀)
    dsimp [δ_miss, ClmCDropPaths.missingMass]
    linarith
  have hδ0 : 0 ≤ δ_miss ν₀ := by
    rw [hδ]
    exact add_nonneg
      (Finset.sum_nonneg fun c hc => sub_nonneg.mpr (hwKept c (hKC hc) ν₀).2)
      (Finset.sum_nonneg fun c _ => h_pComb0 ν₀ c)
  have h_master : ∀ (L : ClmCDropPaths.PathClassBit → ℝ) (I : Path → ℝ),
      (∀ π : Path, -3 ≤ I π) →
      (∀ π : Path, sig π ∈ K → L (sig π) ≤ I π) →
      ∑ c ∈ K, wKept c ν₀ * L c - 3 * δ_miss ν₀ ≤ ∑ π : Path, p ν₀ π * I π := by
    intro L I hI3 hIL
    rw [h_fiber (fun π => p ν₀ π * I π)]
    have hK_le : ∑ c ∈ K, (wKept c ν₀ * L c - 3 * (pComb ν₀ c - wKept c ν₀)) ≤
        ∑ c ∈ K, ∑ π ∈ Finset.univ.filter (fun π => sig π = c), p ν₀ π * I π := by
      refine Finset.sum_le_sum fun c hc => ?_
      have hw := hwKept c (hKC hc) ν₀
      set m := max (L c) (-3)
      have hl : wKept c ν₀ * L c - 3 * (pComb ν₀ c - wKept c ν₀) ≤ pComb ν₀ c * m := by
        have := mul_le_mul_of_nonneg_left (le_max_left (L c) (-3)) hw.1
        have := mul_le_mul_of_nonneg_left (le_max_right (L c) (-3)) (sub_nonneg.mpr hw.2)
        linarith
      have hr : pComb ν₀ c * m ≤
          ∑ π ∈ Finset.univ.filter (fun π => sig π = c), p ν₀ π * I π := by
        rw [h_pComb, Finset.sum_mul]
        refine Finset.sum_le_sum fun π hπ => mul_le_mul_of_nonneg_left ?_ (hp0 ν₀ π)
        have hsc := (Finset.mem_filter.mp hπ).2
        exact max_le (hsc ▸ hIL π (hsc.symm ▸ hc)) (hI3 π)
      exact hl.trans hr
    have hCK_le : ∑ c ∈ C \ K, (-3 * pComb ν₀ c) ≤
        ∑ c ∈ C \ K, ∑ π ∈ Finset.univ.filter (fun π => sig π = c), p ν₀ π * I π := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [h_pComb, Finset.mul_sum]
      exact Finset.sum_le_sum fun π _ => by
        have := mul_le_mul_of_nonneg_left (hI3 π) (hp0 ν₀ π); linarith
    have hs := Finset.sum_sdiff hKC (f := fun c =>
      ∑ π ∈ Finset.univ.filter (fun π => sig π = c), p ν₀ π * I π)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hK_le
    rw [← Finset.mul_sum] at hCK_le
    rw [hδ]
    linarith
  refine ⟨hδ0, ?_, ?_⟩
  · intro k v hv
    rw [h_addA ν₀ (fun π => Y (sig π) k v) k]
    linarith [h_master (fun c => Y c k v) (fun π => Y (sig π) k v)
      (fun π => h_sum (sig π) (hCval _ (Finset.mem_image_of_mem sig (Finset.mem_univ π))) k v hv)
      (fun _ _ => le_rfl)]
  · intro k μ_v hprob hsupp L hL
    have hint : ∀ π, Integrable (fun v => Y (sig π) k v) (μ_v π) := fun π => by
      haveI := hprob π
      exact r3_integrable_Icc
        (r3_continuousOn_sumY T t q q' b Z wA (sig π) k fun i =>
          (hZ (sig π) i (by rw [r3_sig_mass]; exact (hx π i).1)
            (by rw [r3_sig_mass]; exact (hx π i).2)).1.1)
        (hsupp π)
    have hIeq : ∀ π, (∫ v, (Y (sig π) k v + A k) ∂(μ_v π)) =
        (∫ v, Y (sig π) k v ∂(μ_v π)) + A k := fun π => by
      haveI := hprob π
      rw [integral_add (hint π) (integrable_const _)]
      simp
    simp_rw [hIeq]
    rw [h_addA ν₀ (fun π => ∫ v, Y (sig π) k v ∂(μ_v π)) k]
    have hlow : ∀ π : Path, -3 ≤ ∫ v : ℝ, Y (sig π) k v ∂(μ_v π) := fun π => by
      haveI := hprob π
      have hle : (fun _ : ℝ => (-3 : ℝ)) ≤ᵐ[μ_v π] fun v => Y (sig π) k v :=
        (hsupp π).mono fun v hv =>
          h_sum (sig π) (hCval _ (Finset.mem_image_of_mem sig (Finset.mem_univ π))) k v hv
      simpa using integral_mono_ae (integrable_const (-3 : ℝ)) (hint π) hle
    exact add_le_add (h_master L (fun π => ∫ v : ℝ, Y (sig π) k v ∂(μ_v π)) hlow hL) le_rfl

end UL
