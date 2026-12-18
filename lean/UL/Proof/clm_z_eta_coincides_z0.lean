import UL.Stmt.clm_z_eta_coincides_z0
set_option autoImplicit false

namespace UL

private lemma smoothedControlBreakpoint_eq_zero_of (t x η v : ℝ)
    (hη : 0 ≤ η) (hv : 0 ≤ v) (hx0 : 0 ≤ x) (hx : ¬ (0 < x ∧ x < η * t)) :
    smoothedControlBreakpoint t x η v = smoothedControlBreakpoint t x 0 v := by
  unfold smoothedControlBreakpoint
  by_cases hη0 : η = 0
  · simp [hη0]
  · have hη_pos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
    rw [if_neg hη0, if_pos rfl]
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · simp
    · have hle : η * t ≤ x := not_lt.mp (fun hlt => hx ⟨hx_pos, hlt⟩)
      have hdiv : t * v ≤ x * v / η := by
        rw [le_div_iff₀ hη_pos]
        calc (t * v) * η = (η * t) * v := by ring
          _ ≤ x * v := mul_le_mul_of_nonneg_right hle hv
      rw [min_left_comm (t * v) (x * (1 - v)) (x * v / η), min_eq_left hdiv, min_comm]

private lemma smoothedControl_eq_basicControl_of (t x η : ℝ)
    (hη : 0 ≤ η) (hx0 : 0 ≤ x) (hx : ¬ (0 < x ∧ x < η * t)) :
    smoothedControl t x η = basicControl t x := by
  funext r
  unfold basicControl smoothedControl meshInterp
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ meshN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hmp_le : meshPoint k ≤ 1 := by
    unfold meshPoint meshN
    have hk_real : (k : ℝ) ≤ (20 : ℝ) := by exact_mod_cast hk_le
    linarith
  have hv : 0 ≤ 1 - meshPoint k := sub_nonneg.mpr hmp_le
  dsimp only
  rw [smoothedControlBreakpoint_eq_zero_of t x η (1 - meshPoint k) hη hv hx0 hx]

private lemma sec7Eta_cases (t : ℝ) :
    sec7Eta t = 0 ∨ (0 < sec7Eta t ∧ t ≤ 8 / 100 ∧ sec7Eta t * t ≤ 24 / 1000) := by
  unfold sec7Eta sec7BandOf
  split_ifs with h0 h1 h2 h3 h4 h5 h6
  · right
    simp only [sec7Table] at h0 ⊢
    push_cast at h0 ⊢
    refine ⟨by norm_num, by linarith, by linarith⟩
  · right
    simp only [sec7Table] at h1 ⊢
    push_cast at h1 ⊢
    refine ⟨by norm_num, by linarith, by linarith⟩
  · right
    simp only [sec7Table] at h2 ⊢
    push_cast at h2 ⊢
    refine ⟨by norm_num, by linarith, by linarith⟩
  · left; simp [sec7Table]
  · left; simp [sec7Table]
  · left; simp [sec7Table]
  · left; simp [sec7Table]
  · left; simp [sec7Table]

private lemma sec7Eta_nonneg (t : ℝ) : 0 ≤ sec7Eta t := by
  rcases sec7Eta_cases t with h0 | ⟨hpos, _, _⟩
  · exact le_of_eq h0.symm
  · exact le_of_lt hpos

private lemma sum_filter_ne_zero (m : Multiset ℝ) :
    (open Classical in m.filter (· ≠ 0)).sum = m.sum := by
  classical
  have h := Multiset.filter_add_not (· ≠ (0 : ℝ)) m
  have hz : (m.filter (fun x => ¬ x ≠ (0 : ℝ))).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro x hx
    simp only [Multiset.mem_filter, not_not] at hx
    exact hx.2
  conv_rhs => rw [← h]
  rw [Multiset.sum_add, hz, add_zero]

private lemma predecessorMass_submultiset_filter {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (i : V) (prec : V → V → Prop) :
    ∃ s : Multiset ℝ,
      (open Classical in s ≤ (rivalList d i).filter (· ≠ 0)) ∧
      s.sum = predecessorMass d prec i := by
  classical
  let S : Finset V := (Finset.univ : Finset V).erase i
  let S' : Finset V := S.filter (fun j => prec j i)
  let m : Multiset ℝ := S'.val.map d
  refine ⟨m.filter (· ≠ 0), ?_, ?_⟩
  · apply Multiset.filter_le_filter
    apply Multiset.map_le_map
    exact Finset.val_le_iff.mpr (Finset.filter_subset _ _)
  · rw [sum_filter_ne_zero]
    unfold predecessorMass
    rw [← Finset.sum_filter]
    rfl

private lemma mem_single_of_le_filter {W x : ℝ} {s : Multiset ℝ}
    (hs : s ≤ (open Classical in (singleRivalMultiset W).filter (· ≠ 0)))
    (hx : s.sum = x) :
    x = 0 ∨ x = W := by
  have hs' : s ≤ singleRivalMultiset W := le_trans hs (Multiset.filter_le _ _)
  have hp : s ∈ (W ::ₘ (0 : Multiset ℝ)).powerset := Multiset.mem_powerset.mpr hs'
  simp only [Multiset.powerset_cons, Multiset.powerset_zero, Multiset.mem_add,
    Multiset.mem_map, Multiset.mem_singleton] at hp
  rcases hp with rfl | ⟨t, rfl, rfl⟩
  · left; exact hx.symm.trans Multiset.sum_zero
  · right; rw [← hx, Multiset.sum_cons, Multiset.sum_zero, add_zero]

private lemma mem_rZero_of_le_filter {W x : ℝ} {s : Multiset ℝ}
    (hs : s ≤ (open Classical in (rZeroMultiset W).filter (· ≠ 0)))
    (hx : s.sum = x) :
    x ∈ ({0, min sec7M W, max (W - sec7M) 0, min sec7M W + max (W - sec7M) 0} : Set ℝ) := by
  have hs' : s ≤ rZeroMultiset W := le_trans hs (Multiset.filter_le _ _)
  have hp : s ∈ (min sec7M W ::ₘ (max (W - sec7M) 0 ::ₘ (0 : Multiset ℝ))).powerset :=
    Multiset.mem_powerset.mpr hs'
  simp only [Multiset.powerset_cons, Multiset.powerset_zero, Multiset.mem_add,
    Multiset.mem_map, Multiset.mem_singleton] at hp
  rw [← hx]
  rcases hp with (rfl | ⟨t, rfl, rfl⟩) | ⟨t, (rfl | ⟨u, rfl, rfl⟩), rfl⟩ <;> simp

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_z_eta_coincides_z0 : S_clm_z_eta_coincides_z0 := by
  unfold S_clm_z_eta_coincides_z0
  intro t ht0 htM
  dsimp only
  have hM_val : sec7M = (66 / 100 : ℝ) := by unfold sec7M sec7MQ; norm_num
  have hη_nn : 0 ≤ sec7Eta t := sec7Eta_nonneg t
  refine ⟨?_, ?_, ?_⟩
  · intro x hx0 hx
    exact smoothedControl_eq_basicControl_of t x (sec7Eta t) hη_nn hx0 hx
  · intro V _ _ d i prec hd
    rcases predecessorMass_submultiset_filter d i prec with ⟨s, hs, hsum⟩
    rw [hd] at hs
    have hx_cases := mem_single_of_le_filter hs hsum
    have hx0 : 0 ≤ predecessorMass d prec i := by
      rcases hx_cases with h | h <;> rw [h] <;> linarith
    rcases sec7Eta_cases t with hη0 | ⟨hη_pos, ht8, hprod⟩
    · refine ⟨?_, ?_⟩
      · exact smoothedControl_eq_basicControl_of t (predecessorMass d prec i) (sec7Eta t)
          hη_nn hx0 (by rw [hη0, zero_mul]; intro h; linarith)
      · intro hpos; linarith
    · rcases hx_cases with hx_eq | hx_eq
      · refine ⟨?_, ?_⟩
        · exact smoothedControl_eq_basicControl_of t (predecessorMass d prec i) (sec7Eta t)
            hη_nn hx0 (by rw [hx_eq]; intro h; linarith)
        · intro _ hpos; linarith
      · refine ⟨?_, ?_⟩
        · exact smoothedControl_eq_basicControl_of t (predecessorMass d prec i) (sec7Eta t)
            hη_nn hx0 (by rw [hx_eq]; intro ⟨_, hlt⟩; linarith)
        · intro _ _
          rw [hx_eq]
          refine ⟨by linarith, by linarith⟩
  · intro V _ _ d i prec hd
    rcases predecessorMass_submultiset_filter d i prec with ⟨s, hs, hsum⟩
    rw [hd] at hs
    have hx_cases := mem_rZero_of_le_filter hs hsum
    rcases sec7Eta_cases t with hη0 | ⟨hη_pos, ht8, hprod⟩
    · have hx0 : 0 ≤ predecessorMass d prec i := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_cases
        have ha : 0 ≤ min sec7M (1 - t) := le_min (by linarith) (by linarith)
        have hb : 0 ≤ max (1 - t - sec7M) 0 := le_max_right _ _
        rcases hx_cases with h | h | h | h <;> rw [h] <;> linarith
      refine ⟨?_, ?_⟩
      · exact smoothedControl_eq_basicControl_of t (predecessorMass d prec i) (sec7Eta t)
          hη_nn hx0 (by rw [hη0, zero_mul]; intro h; linarith)
      · intro hpos; linarith
    · have hmin : min sec7M (1 - t) = sec7M := min_eq_left (by linarith)
      have hmax : max (1 - t - sec7M) 0 = 1 - t - sec7M := max_eq_left (by linarith)
      rw [hmin, hmax] at hx_cases
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_cases
      rcases hx_cases with hx_eq | hx_eq | hx_eq | hx_eq
      · refine ⟨?_, ?_⟩
        · exact smoothedControl_eq_basicControl_of t (predecessorMass d prec i) (sec7Eta t)
            hη_nn (by rw [hx_eq]) (by rw [hx_eq]; intro h; linarith)
        · intro _ hpos; linarith
      · refine ⟨?_, ?_⟩
        · exact smoothedControl_eq_basicControl_of t (predecessorMass d prec i) (sec7Eta t)
            hη_nn (by rw [hx_eq]; linarith) (by rw [hx_eq]; intro ⟨_, hlt⟩; linarith)
        · intro _ _
          rw [hx_eq]
          exact ⟨by linarith, by linarith⟩
      · refine ⟨?_, ?_⟩
        · exact smoothedControl_eq_basicControl_of t (predecessorMass d prec i) (sec7Eta t)
            hη_nn (by rw [hx_eq]; linarith) (by rw [hx_eq]; intro ⟨_, hlt⟩; linarith)
        · intro _ _
          rw [hx_eq]
          exact ⟨by linarith, by linarith⟩
      · refine ⟨?_, ?_⟩
        · exact smoothedControl_eq_basicControl_of t (predecessorMass d prec i) (sec7Eta t)
            hη_nn (by rw [hx_eq]; linarith) (by rw [hx_eq]; intro ⟨_, hlt⟩; linarith)
        · intro _ _
          rw [hx_eq]
          exact ⟨by linarith, by linarith⟩

end UL
