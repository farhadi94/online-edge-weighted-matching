import UL.Stmt.clm_excess_ac_props
set_option autoImplicit false

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_excess_ac_props : S_clm_excess_ac_props := by
  unfold S_clm_excess_ac_props
  intro ι _ d c hd hc
  have hcont_c : Continuous (fun c' : ℝ => totalExcess d c') := by
    unfold totalExcess
    exact continuous_finset_sum Finset.univ fun j _ =>
      (continuous_const.sub continuous_id).max continuous_const
  have hconvex_sum :
      ∀ {s : Set ℝ} (_hs : Convex ℝ s) (t : Finset ι)
        (f : ι → ℝ → ℝ) (_hf : ∀ k ∈ t, ConvexOn ℝ s (f k)),
        ConvexOn ℝ s (fun x => ∑ k ∈ t, f k x) := by
    intro s hs t f hf
    classical
    induction t using Finset.induction_on with
    | empty =>
      simpa using convexOn_const (0 : ℝ) hs
    | @insert k t hk ih =>
      have hsum : (fun x => ∑ j ∈ insert k t, f j x) =
          f k + (fun x => ∑ j ∈ t, f j x) := by
        ext x
        exact Finset.sum_insert hk
      rw [hsum]
      exact (hf k (Finset.mem_insert_self k t)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
  have hconvex_c : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun c' : ℝ => totalExcess d c') := by
    refine hconvex_sum (convex_Ici 0) Finset.univ _ fun j _ => ?_
    have hlin : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun c' : ℝ => d j - c') :=
      (convexOn_const (d j) (convex_Ici 0)).sub (concaveOn_id (convex_Ici 0))
    have h0 : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) :=
      convexOn_const 0 (convex_Ici 0)
    simpa [Pi.sup_def] using hlin.sup h0
  have hanti_c : Antitone (fun c' : ℝ => totalExcess d c') := by
    intro c₁ c₂ hle
    unfold totalExcess
    refine Finset.sum_le_sum fun j _ => max_le_max ?_ le_rfl
    linarith
  have hat0 : totalExcess d 0 = 1 := by
    unfold totalExcess
    calc
      ∑ j : ι, max (d j - 0) 0 = ∑ j : ι, d j :=
        Finset.sum_congr rfl fun j _ => by
          rw [sub_zero, max_eq_left (hd.1 j)]
      _ = 1 := hd.2
  have hcont_d : Continuous (fun d' : ι → ℝ => totalExcess d' c) := by
    unfold totalExcess
    exact continuous_finset_sum Finset.univ fun j _ =>
      ((continuous_apply j).sub continuous_const).max continuous_const
  have hpos_gt : 0 < totalExcess d c → ∃ j : ι, c < d j := by
    intro hpos
    unfold totalExcess at hpos
    rw [Finset.sum_pos_iff_of_nonneg (fun j _ => le_max_right (d j - c) 0)] at hpos
    rcases hpos with ⟨j, _, hj⟩
    refine ⟨j, ?_⟩
    rcases lt_max_iff.mp hj with hj | hj
    · linarith
    · exact (lt_irrefl 0 hj).elim
  have hsub_lb :
      (∃ j : ι, c < d j) → ∀ h : ℝ, 0 ≤ h → h ≤ c →
        totalExcess d h ≥ totalExcess d c + c - h := by
    rintro ⟨j, hj⟩ h _hh hhc
    classical
    unfold totalExcess
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hjc : max (d j - c) 0 = d j - c := max_eq_left (by linarith)
    have hjh : max (d j - h) 0 = d j - h := max_eq_left (by linarith)
    have hrest : ∑ i ∈ Finset.univ.erase j, max (d i - c) 0 ≤
        ∑ i ∈ Finset.univ.erase j, max (d i - h) 0 := by
      refine Finset.sum_le_sum fun i _ => max_le_max ?_ le_rfl
      linarith
    linarith
  have hsub_min : ∀ x : ℝ, 1 - totalExcess d x = ∑ j : ι, min (d j) x := by
    intro x
    unfold totalExcess
    calc
      1 - ∑ j : ι, max (d j - x) 0
        = ∑ j : ι, d j - ∑ j : ι, max (d j - x) 0 := by rw [hd.2]
      _ = ∑ j : ι, (d j - max (d j - x) 0) := by rw [Finset.sum_sub_distrib]
      _ = ∑ j : ι, min (d j) x := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases le_total (d j) x with hle | hle
        · rw [max_eq_right (sub_nonpos.mpr hle), sub_zero, min_eq_left hle]
        · rw [max_eq_left (sub_nonneg.mpr hle), min_eq_right hle]
          ring
  have hratio :
      ∀ h : ℝ, 0 ≤ h → h ≤ c → 0 < c →
        1 - totalExcess d h ≥ (h / c) * (1 - totalExcess d c) := by
    intro h hh hhc hcpos
    rw [hsub_min c, hsub_min h, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hmin_nn : 0 ≤ min (d j) c := le_min (hd.1 j) hcpos.le
    refine le_min ?_ ?_
    · calc
        (h / c) * min (d j) c ≤ 1 * min (d j) c :=
          mul_le_mul_of_nonneg_right ((div_le_one hcpos).mpr hhc) hmin_nn
        _ = min (d j) c := one_mul _
        _ ≤ d j := min_le_left _ _
    · calc
        (h / c) * min (d j) c ≤ (h / c) * c :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (div_nonneg hh hcpos.le)
        _ = h := div_mul_cancel₀ h hcpos.ne'
  refine ⟨hcont_c.continuousOn, hconvex_c, hanti_c.antitoneOn (Set.Ici 0),
    hat0, hcont_d.continuousOn, hpos_gt, hsub_lb, hratio⟩

end UL
