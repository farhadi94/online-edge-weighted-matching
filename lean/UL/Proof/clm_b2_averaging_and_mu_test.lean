import UL.Stmt.clm_b2_averaging_and_mu_test
import UL.Stmt.lem_5_1
import UL.Stmt.clm_a3_bernstein_cell
import UL.Stmt.clm_b2_score_reduction
import UL.Stmt.clm_b2_tail_bounds
import UL.Stmt.clm_b2_predecessor_paths
set_option autoImplicit false

namespace UL

namespace Proof_clm_b2_averaging_and_mu_test

open MeasureTheory Set ClmB2AveragingAndMuTest

/-! ### 1. Affine map helpers -/

private def mkAffine (a b : ℝ) : ℝ →ᵃ[ℝ] ℝ where
  toFun x := a * x + b
  linear := a • LinearMap.id
  map_vadd' p v := by
    change a * (v + p) + b = a * v + (a * p + b)
    ring

@[simp]
private lemma mkAffine_apply (a b x : ℝ) : mkAffine a b x = a * x + b := rfl

private lemma affine_apply_eq (L : ℝ →ᵃ[ℝ] ℝ) (x : ℝ) :
    L x = L 0 + (L 1 - L 0) * x := by
  have h1 : L 1 = L.linear 1 + L 0 := by
    have := L.map_vadd 0 (1 : ℝ)
    simpa [vadd_eq_add] using this
  have hx : L x = L.linear x + L 0 := by
    have := L.map_vadd 0 x
    simpa [vadd_eq_add] using this
  have hlin : L.linear x = x * L.linear 1 := by
    have := L.linear.map_smul x (1 : ℝ)
    simpa [smul_eq_mul] using this
  rw [hx, hlin, h1]
  ring

private lemma affine_convex_comb (L : ℝ →ᵃ[ℝ] ℝ) (x y α : ℝ) :
    L ((1 - α) * x + α * y) = (1 - α) * L x + α * L y := by
  rw [affine_apply_eq L ((1 - α) * x + α * y), affine_apply_eq L x, affine_apply_eq L y]
  ring

private lemma convexOn_affine (s : Set ℝ) (hs : Convex ℝ s) (a b : ℝ) :
    ConvexOn ℝ s (fun x => a * x + b) := by
  refine ⟨hs, fun x _ y _ p q _ _ hpq => ?_⟩
  simp only [smul_eq_mul]
  have hq : q = 1 - p := eq_sub_of_add_eq' hpq
  rw [hq]
  linarith

private lemma continuous_sup' {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t _ ih =>
    by_cases ht : t.Nonempty
    · have hfun : (fun x => (insert a t).sup' hs (fun i => f i x)) =
          fun x => max (f a x) (t.sup' ht (fun i => f i x)) := by
        ext x
        rw [Finset.sup'_insert ht]
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst hte
      simpa using hf a (Finset.mem_insert_self a ∅)

/-! ### 2. Lower convex hull on a finite strictly increasing grid -/

private noncomputable def chordLine {m : ℕ} (z Y : Fin (m + 1) → ℝ)
    (i j : Fin (m + 1)) (x : ℝ) : ℝ :=
  Y i + ((Y j - Y i) / (z j - z i)) * (x - z i)

private noncomputable def validChords {m : ℕ} (z Y : Fin (m + 1) → ℝ) :
    Finset (Fin (m + 1) × Fin (m + 1)) :=
  open Classical in
  Finset.univ.filter fun p => p.1 < p.2 ∧ ∀ k : Fin (m + 1), chordLine z Y p.1 p.2 (z k) ≤ Y k

private lemma mem_validChords {m : ℕ} {z Y : Fin (m + 1) → ℝ}
    {p : Fin (m + 1) × Fin (m + 1)} :
    p ∈ validChords z Y ↔ p.1 < p.2 ∧ ∀ k : Fin (m + 1), chordLine z Y p.1 p.2 (z k) ≤ Y k := by
  classical
  simp [validChords]

private lemma exists_next_validChord {m : ℕ} (z Y : Fin (m + 1) → ℝ) (hz : StrictMono z)
    (i : Fin (m + 1)) (hi : i.val < m)
    (hsupp : i = 0 ∨ ∃ s₀ : ℝ, ∀ k : Fin (m + 1), Y i + s₀ * (z k - z i) ≤ Y k) :
    ∃ j : Fin (m + 1), i < j ∧ (i, j) ∈ validChords z Y := by
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun j => i < j
  have hS : S.Nonempty :=
    ⟨⟨m, Nat.lt_succ_self m⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hjS, hj_min⟩ :=
    S.exists_min_image (fun j => (Y j - Y i) / (z j - z i)) hS
  have hij : i < j := (Finset.mem_filter.mp hjS).2
  refine ⟨j, hij, mem_validChords.mpr ⟨hij, fun k => ?_⟩⟩
  rcases lt_trichotomy k i with hki | rfl | hik
  · rcases hsupp with rfl | ⟨s₀, hs₀⟩
    · exact (Nat.not_lt_zero k.val hki).elim
    · have hzj : 0 < z j - z i := sub_pos.mpr (hz hij)
      have hzk : z k - z i < 0 := sub_neg.mpr (hz hki)
      have hs₀_le : s₀ ≤ (Y j - Y i) / (z j - z i) := by
        rw [le_div_iff₀ hzj]
        linarith [hs₀ j]
      have hmul : (Y j - Y i) / (z j - z i) * (z k - z i) ≤ s₀ * (z k - z i) :=
        mul_le_mul_of_nonpos_right hs₀_le hzk.le
      dsimp [chordLine]
      linarith [hs₀ k]
  · simp [chordLine]
  · have hzk : 0 < z k - z i := sub_pos.mpr (hz hik)
    have hle := hj_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩)
    have hmul : (Y j - Y i) / (z j - z i) * (z k - z i) ≤ Y k - Y i :=
      (le_div_iff₀ hzk).mp hle
    dsimp [chordLine]
    linarith

private lemma exists_validChord_covering_aux {m : ℕ} (z Y : Fin (m + 1) → ℝ)
    (hz : StrictMono z) (hzm : z ⟨m, Nat.lt_succ_self m⟩ = 1)
    {x : ℝ} (hx1 : x ≤ 1) :
    ∀ (n : ℕ) (i : Fin (m + 1)), m - i.val ≤ n → i.val < m → z i ≤ x →
      (i = 0 ∨ ∃ s₀ : ℝ, ∀ k : Fin (m + 1), Y i + s₀ * (z k - z i) ≤ Y k) →
      ∃ p ∈ validChords z Y, z p.1 ≤ x ∧ x ≤ z p.2 := by
  intro n
  induction n with
  | zero =>
    intro i hn hi
    omega
  | succ n ih =>
    intro i hn hi hzi hsupp
    obtain ⟨j, hij, hp⟩ := exists_next_validChord z Y hz i hi hsupp
    by_cases hxj : x ≤ z j
    · exact ⟨(i, j), hp, hzi, hxj⟩
    · have hzj_lt : z j < x := lt_of_not_ge hxj
      have hzj_lt_m : z j < z ⟨m, Nat.lt_succ_self m⟩ := hzm ▸ hzj_lt.trans_le hx1
      have hj_lt : j.val < m := hz.lt_iff_lt.mp hzj_lt_m
      have hij_val : i.val < j.val := hij
      have hdiff : z j - z i ≠ 0 := (sub_pos.mpr (hz hij)).ne'
      have hsupp' : ∃ s₀ : ℝ, ∀ k : Fin (m + 1), Y j + s₀ * (z k - z j) ≤ Y k := by
        refine ⟨(Y j - Y i) / (z j - z i), fun k => ?_⟩
        have hk := (mem_validChords.mp hp).2 k
        have heq : Y j + (Y j - Y i) / (z j - z i) * (z k - z j) =
            chordLine z Y i j (z k) := by
          dsimp [chordLine]
          field_simp [hdiff]
          ring
        linarith
      exact ih j (by omega) hj_lt hzj_lt.le (Or.inr hsupp')

private lemma exists_validChord_covering {m : ℕ} (hm : 0 < m) (z Y : Fin (m + 1) → ℝ)
    (hz : StrictMono z) (hz0 : z 0 = 0) (hzm : z ⟨m, Nat.lt_succ_self m⟩ = 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ p ∈ validChords z Y, z p.1 ≤ x ∧ x ≤ z p.2 :=
  exists_validChord_covering_aux z Y hz hzm hx.2 m 0 (by simp) hm (hz0 ▸ hx.1) (Or.inl rfl)

private lemma validChords_nonempty {m : ℕ} (hm : 0 < m) (z Y : Fin (m + 1) → ℝ)
    (hz : StrictMono z) : (validChords z Y).Nonempty := by
  obtain ⟨j, _, hp⟩ := exists_next_validChord z Y hz 0 hm (Or.inl rfl)
  exact ⟨(0, j), hp⟩

private noncomputable def chordHull {m : ℕ} (hm : 0 < m) (z Y : Fin (m + 1) → ℝ)
    (hz : StrictMono z) (x : ℝ) : ℝ :=
  (validChords z Y).sup' (validChords_nonempty hm z Y hz) (fun p => chordLine z Y p.1 p.2 x)

private lemma chordLine_eq_affine {m : ℕ} (z Y : Fin (m + 1) → ℝ)
    (i j : Fin (m + 1)) (x : ℝ) :
    chordLine z Y i j x =
      ((Y j - Y i) / (z j - z i)) * x + (Y i - ((Y j - Y i) / (z j - z i)) * z i) := by
  dsimp [chordLine]
  ring

private lemma chordHull_convexOn {m : ℕ} (hm : 0 < m) (z Y : Fin (m + 1) → ℝ)
    (hz : StrictMono z) : ConvexOn ℝ Set.univ (chordHull hm z Y hz) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  refine Finset.sup'_le _ _ fun p hp => ?_
  have hconv : ConvexOn ℝ Set.univ (chordLine z Y p.1 p.2) := by
    have heq : chordLine z Y p.1 p.2 = fun t =>
        ((Y p.2 - Y p.1) / (z p.2 - z p.1)) * t +
          (Y p.1 - ((Y p.2 - Y p.1) / (z p.2 - z p.1)) * z p.1) :=
      funext (chordLine_eq_affine z Y p.1 p.2)
    rw [heq]
    exact convexOn_affine _ convex_univ _ _
  calc chordLine z Y p.1 p.2 (a • x + b • y)
      ≤ a • chordLine z Y p.1 p.2 x + b • chordLine z Y p.1 p.2 y :=
        hconv.2 (mem_univ x) (mem_univ y) ha hb hab
    _ ≤ a • chordHull hm z Y hz x + b • chordHull hm z Y hz y := by
        simp only [smul_eq_mul]
        gcongr <;> exact Finset.le_sup' (fun q => chordLine z Y q.1 q.2 _) hp

private lemma chordHull_continuous {m : ℕ} (hm : 0 < m) (z Y : Fin (m + 1) → ℝ)
    (hz : StrictMono z) : Continuous (chordHull hm z Y hz) := by
  refine continuous_sup' _ _ _ fun p _ => ?_
  change Continuous (fun x => Y p.1 + ((Y p.2 - Y p.1) / (z p.2 - z p.1)) * (x - z p.1))
  fun_prop

private lemma chordHull_le_grid {m : ℕ} (hm : 0 < m) (z Y : Fin (m + 1) → ℝ)
    (hz : StrictMono z) (k : Fin (m + 1)) :
    chordHull hm z Y hz (z k) ≤ Y k :=
  Finset.sup'_le _ _ fun _ hp => (mem_validChords.mp hp).2 k

private lemma grid_mem_Icc {m : ℕ} (z : Fin (m + 1) → ℝ)
    (hz : StrictMono z) (hz0 : z 0 = 0) (hzm : z ⟨m, Nat.lt_succ_self m⟩ = 1)
    (k : Fin (m + 1)) : z k ∈ Icc (0 : ℝ) 1 :=
  ⟨hz0 ▸ hz.monotone (Fin.zero_le k),
   hzm ▸ hz.monotone (show k ≤ ⟨m, Nat.lt_succ_self m⟩ from Nat.lt_succ_iff.mp k.isLt)⟩

private lemma lowerHullOnGrid_eq_chordHull {m : ℕ} (hm : 0 < m) (z Y : Fin (m + 1) → ℝ)
    (hz : StrictMono z) (hz0 : z 0 = 0) (hzm : z ⟨m, Nat.lt_succ_self m⟩ = 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    lowerHullOnGrid z Y x = chordHull hm z Y hz x := by
  let H := chordHull hm z Y hz
  let S : Set ℝ := { y : ℝ | ∃ g : ℝ → ℝ,
    ConvexOn ℝ (Icc (0 : ℝ) 1) g ∧ (∀ k : Fin (m + 1), g (z k) ≤ Y k) ∧ g x = y }
  have hH_mem : H x ∈ S :=
    ⟨H, (chordHull_convexOn hm z Y hz).subset (subset_univ _) (convex_Icc 0 1),
      chordHull_le_grid hm z Y hz, rfl⟩
  have hS_le : ∀ y ∈ S, y ≤ H x := by
    rintro y ⟨g, hg_conv, hg_le, rfl⟩
    obtain ⟨p, hpV, hp1, hp2⟩ := exists_validChord_covering hm z Y hz hz0 hzm hx
    have hplt : z p.1 < z p.2 := hz (mem_validChords.mp hpV).1
    have hdiff : 0 < z p.2 - z p.1 := sub_pos.mpr hplt
    let α : ℝ := (x - z p.1) / (z p.2 - z p.1)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hp1) hdiff.le
    have hα1 : α ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hp2 _) hdiff.le
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have hx_eq : (1 - α) * z p.1 + α * z p.2 = x := by
      dsimp [α]; field_simp [hdiff.ne']; ring
    have hgx := hg_conv.2 (grid_mem_Icc z hz hz0 hzm p.1) (grid_mem_Icc z hz hz0 hzm p.2)
      h1α hα0 (sub_add_cancel 1 α)
    simp only [smul_eq_mul, hx_eq] at hgx
    have hchord : (1 - α) * Y p.1 + α * Y p.2 = chordLine z Y p.1 p.2 x := by
      dsimp [α, chordLine]; field_simp [hdiff.ne']; ring
    calc g x ≤ (1 - α) * g (z p.1) + α * g (z p.2) := hgx
      _ ≤ (1 - α) * Y p.1 + α * Y p.2 := by
          gcongr
          · exact hg_le p.1
          · exact hg_le p.2
      _ = chordLine z Y p.1 p.2 x := hchord
      _ ≤ H x := Finset.le_sup' (fun q => chordLine z Y q.1 q.2 x) hpV
  exact le_antisymm (csSup_le ⟨H x, hH_mem⟩ hS_le) (le_csSup ⟨H x, hS_le⟩ hH_mem)

private lemma lowerHullOnGrid_props {m : ℕ} (hm : 0 < m) (z Y : Fin (m + 1) → ℝ)
    (hz : StrictMono z) (hz0 : z 0 = 0) (hzm : z ⟨m, Nat.lt_succ_self m⟩ = 1) :
    let h := lowerHullOnGrid z Y
    ConvexOn ℝ (Icc (0 : ℝ) 1) h ∧
    ContinuousOn h (Icc (0 : ℝ) 1) ∧
    (∀ r : Fin (m + 1), h (z r) ≤ Y r) ∧
    (∀ u₀ ∈ Icc (0 : ℝ) 1, ∃ ℓ : ℝ →ᵃ[ℝ] ℝ,
      IsSupportingLineOnUnit h ℓ ∧ ℓ u₀ = h u₀) ∧
    (∀ f : ℝ → ℝ,
      (∀ r : Fin (m + 1), Y r ≤ f (z r)) →
      (∀ r : Fin m, ConcaveOn ℝ (Icc (z r.castSucc) (z r.succ)) f) →
      ∀ u ∈ Icc (0 : ℝ) 1, h u ≤ f u) := by
  intro h
  have heq : EqOn (chordHull hm z Y hz) h (Icc (0 : ℝ) 1) :=
    fun x hx => (lowerHullOnGrid_eq_chordHull hm z Y hz hz0 hzm hx).symm
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) h :=
    ((chordHull_convexOn hm z Y hz).subset (subset_univ _) (convex_Icc 0 1)).congr heq
  have hcont : ContinuousOn h (Icc (0 : ℝ) 1) :=
    (chordHull_continuous hm z Y hz).continuousOn.congr heq.symm
  have hgrid : ∀ r : Fin (m + 1), h (z r) ≤ Y r := fun r => by
    rw [← heq (grid_mem_Icc z hz hz0 hzm r)]
    exact chordHull_le_grid hm z Y hz r
  have hsupp : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∃ ℓ : ℝ →ᵃ[ℝ] ℝ,
      IsSupportingLineOnUnit h ℓ ∧ ℓ u₀ = h u₀ := by
    intro u₀ hu₀
    have hV := validChords_nonempty hm z Y hz
    obtain ⟨p, hpV, hp_max⟩ :=
      Finset.exists_max_image (validChords z Y) (fun p => chordLine z Y p.1 p.2 u₀) hV
    let sl := (Y p.2 - Y p.1) / (z p.2 - z p.1)
    let ℓ := mkAffine sl (Y p.1 - sl * z p.1)
    have hℓ_eq : ∀ x, ℓ x = chordLine z Y p.1 p.2 x := fun x =>
      (chordLine_eq_affine z Y p.1 p.2 x).symm
    have hℓ_le : ∀ x ∈ Icc (0 : ℝ) 1, ℓ x ≤ h x := fun x hx => by
      rw [hℓ_eq, ← heq hx]
      exact Finset.le_sup' (fun q => chordLine z Y q.1 q.2 x) hpV
    have hℓ_u₀ : ℓ u₀ = h u₀ := by
      rw [hℓ_eq, ← heq hu₀]
      exact le_antisymm (Finset.le_sup' (fun q => chordLine z Y q.1 q.2 u₀) hpV)
        (Finset.sup'_le hV _ fun q hq => hp_max q hq)
    exact ⟨ℓ, ⟨hℓ_le, u₀, hu₀, hℓ_u₀⟩, hℓ_u₀⟩
  have hminor : ∀ f : ℝ → ℝ,
      (∀ r : Fin (m + 1), Y r ≤ f (z r)) →
      (∀ r : Fin m, ConcaveOn ℝ (Icc (z r.castSucc) (z r.succ)) f) →
      ∀ u ∈ Icc (0 : ℝ) 1, h u ≤ f u := by
    intro f hf_val hf_conc u hu
    have hu_bound : ∃ k : Fin m, z k.castSucc ≤ u ∧ u ≤ z k.succ := by
      have h0u : z 0 ≤ u := hz0 ▸ hu.1
      have hum : u ≤ z ⟨m, Nat.lt_succ_self m⟩ := hzm ▸ hu.2
      let S : Finset (Fin (m + 1)) := Finset.univ.filter fun k => z k ≤ u
      have h0S : (0 : Fin (m + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0u⟩
      let k0 : Fin (m + 1) := S.max' ⟨0, h0S⟩
      have hk0_le : z k0 ≤ u := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
      by_cases hk0_top : k0.val = m
      · have hk0_eq : k0 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hk0_top
        have hueq : u = z ⟨m, Nat.lt_succ_self m⟩ := le_antisymm hum (hk0_eq ▸ hk0_le)
        let k : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
        refine ⟨k, ?_, ?_⟩
        · have hle : k.castSucc ≤ (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) := by
            change m - 1 ≤ m; omega
          exact (hz.monotone hle).trans hueq.ge
        · have hksucc : k.succ = ⟨m, Nat.lt_succ_self m⟩ := by
            ext; dsimp [k]; omega
          rw [hksucc, hueq]
      · have hk0_lt : k0.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k0.isLt) hk0_top
        let k : Fin m := ⟨k0.val, hk0_lt⟩
        have hk_cast : k.castSucc = k0 := by ext; rfl
        have hnot : ¬ z k.succ ≤ u := by
          intro hle
          have hle2 := S.le_max' k.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
          have hlt2 : k0 < k.succ := by change k0.val < k0.val + 1; omega
          exact lt_irrefl _ (hlt2.trans_le hle2)
        exact ⟨k, hk_cast ▸ hk0_le, (lt_of_not_ge hnot).le⟩
    obtain ⟨k, hk0, hk1⟩ := hu_bound
    have hzk : z k.castSucc < z k.succ := hz k.castSucc_lt_succ
    have hdiff : 0 < z k.succ - z k.castSucc := sub_pos.mpr hzk
    let α : ℝ := (u - z k.castSucc) / (z k.succ - z k.castSucc)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hk0) hdiff.le
    have hα1 : α ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hk1 _) hdiff.le
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have hu_comb : (1 - α) * z k.castSucc + α * z k.succ = u := by
      dsimp [α]; field_simp [hdiff.ne']; ring
    have hle := hconv.2 (grid_mem_Icc z hz hz0 hzm k.castSucc)
      (grid_mem_Icc z hz hz0 hzm k.succ) h1α hα0 (sub_add_cancel 1 α)
    have hfge := (hf_conc k).2 (left_mem_Icc.mpr hzk.le) (right_mem_Icc.mpr hzk.le)
      h1α hα0 (sub_add_cancel 1 α)
    simp only [smul_eq_mul, hu_comb] at hle hfge
    calc h u ≤ (1 - α) * h (z k.castSucc) + α * h (z k.succ) := hle
      _ ≤ (1 - α) * Y k.castSucc + α * Y k.succ := by
          gcongr
          · exact hgrid k.castSucc
          · exact hgrid k.succ
      _ ≤ (1 - α) * f (z k.castSucc) + α * f (z k.succ) := by
          gcongr
          · exact hf_val k.castSucc
          · exact hf_val k.succ
      _ ≤ f u := hfge
  exact ⟨hconv, hcont, hgrid, hsupp, hminor⟩

/-! ### 3. Part (1): Exposure-knot interpolation & quadratic Bernstein bound -/

private lemma exposureKnot_strictMono : StrictMono exposureKnot := by
  refine Fin.strictMono_iff_lt_succ.mpr fun j => ?_
  fin_cases j <;> norm_num [exposureKnot, exposureKnotsQ]

private lemma exposureInterp_eq_on_Icc (g : Fin 12 → ℝ) (j : Fin 11) {r : ℝ}
    (hr0 : exposureKnot j.castSucc ≤ r) (hr1 : r ≤ exposureKnot j.succ) :
    exposureInterp g r =
      (1 - (r - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)) *
        g j.castSucc +
      ((r - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)) *
        g j.succ := by
  have hsm := exposureKnot_strictMono
  have hdiff : 0 < exposureKnot j.succ - exposureKnot j.castSucc :=
    sub_pos.mpr (hsm j.castSucc_lt_succ)
  have huniq : ∀ (a b : Fin 11),
      exposureKnot a.castSucc ≤ r → r < exposureKnot a.succ →
      exposureKnot b.castSucc ≤ r → r < exposureKnot b.succ → a = b := by
    intro a b ha0 ha1 hb0 hb1
    rcases lt_trichotomy a b with hab | hab | hba
    · have hle : a.succ ≤ b.castSucc := by
        change a.val + 1 ≤ b.val; exact hab
      linarith [hsm.monotone hle]
    · exact hab
    · have hle : b.succ ≤ a.castSucc := by
        change b.val + 1 ≤ a.val; exact hba
      linarith [hsm.monotone hle]
  unfold exposureInterp
  by_cases h0 : r ≤ exposureKnot 0
  · rw [if_pos h0]
    have hj0_le : j.castSucc ≤ (0 : Fin 12) := hsm.le_iff_le.mp (hr0.trans h0)
    have hj0 : j.castSucc = 0 := le_antisymm hj0_le (Fin.zero_le _)
    have hreq : r = exposureKnot 0 := le_antisymm h0 (hj0 ▸ hr0)
    rw [hj0, hreq]
    simp
  · rw [if_neg h0]
    by_cases h11 : exposureKnot 11 ≤ r
    · rw [if_pos h11]
      have hj11_ge : (11 : Fin 12) ≤ j.succ := hsm.le_iff_le.mp (h11.trans hr1)
      have hj11_le : j.succ ≤ (11 : Fin 12) := by
        change j.val + 1 ≤ 11; omega
      have hj11 : j.succ = 11 := le_antisymm hj11_le hj11_ge
      have hreq : r = exposureKnot 11 := le_antisymm (hj11 ▸ hr1) h11
      have hne : exposureKnot 11 - exposureKnot j.castSucc ≠ 0 := hj11 ▸ hdiff.ne'
      rw [hj11, hreq, div_self hne]
      ring
    · rw [if_neg h11]
      rcases lt_or_eq_of_le hr1 with hlt | heq
      · rw [Finset.sum_eq_single j]
        · rw [if_pos ⟨hr0, hlt⟩]
        · intro i _ hij
          rw [if_neg]
          rintro ⟨hi0, hi1⟩
          exact hij (huniq i j hi0 hi1 hr0 hlt)
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · have hj_lt : j.val + 1 < 11 := by
          by_contra hge
          have hjeq : j.succ = (11 : Fin 12) := by
            ext; change j.val + 1 = 11; omega
          exact h11 (by rw [heq, hjeq])
        let j' : Fin 11 := ⟨j.val + 1, hj_lt⟩
        have hj'_cast : j'.castSucc = j.succ := by ext; rfl
        have hj'0 : exposureKnot j'.castSucc ≤ r := by rw [hj'_cast, heq]
        have hj'1 : r < exposureKnot j'.succ := by
          rw [heq, ← hj'_cast]; exact hsm j'.castSucc_lt_succ
        rw [Finset.sum_eq_single j']
        · rw [if_pos ⟨hj'0, hj'1⟩, hj'_cast, heq, sub_self, zero_div, div_self hdiff.ne']
          ring
        · intro i _ hij
          rw [if_neg]
          rintro ⟨hi0, hi1⟩
          exact hij (huniq i j' hi0 hi1 hj'0 hj'1)
        · intro hj; exact (hj (Finset.mem_univ j')).elim

private lemma exposureInterp_affine_on_Icc (g : Fin 12 → ℝ) (j : Fin 11)
    {q₀ q₁ ξ : ℝ} (hq₀ : exposureKnot j.castSucc ≤ q₀) (hq01 : q₀ ≤ q₁)
    (hq₁ : q₁ ≤ exposureKnot j.succ) (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    exposureInterp g ((1 - ξ) * q₀ + ξ * q₁) =
      (1 - ξ) * exposureInterp g q₀ + ξ * exposureInterp g q₁ := by
  have hq_lo : exposureKnot j.castSucc ≤ (1 - ξ) * q₀ + ξ * q₁ := by nlinarith [hξ.1, hξ.2]
  have hq_hi : (1 - ξ) * q₀ + ξ * q₁ ≤ exposureKnot j.succ := by nlinarith [hξ.1, hξ.2]
  have hdiff : exposureKnot j.succ - exposureKnot j.castSucc ≠ 0 :=
    (sub_pos.mpr (exposureKnot_strictMono j.castSucc_lt_succ)).ne'
  rw [exposureInterp_eq_on_Icc g j hq_lo hq_hi,
      exposureInterp_eq_on_Icc g j hq₀ (hq01.trans hq₁),
      exposureInterp_eq_on_Icc g j (hq₀.trans hq01) hq₁]
  field_simp [hdiff]
  ring

private lemma min_affine_of_side {q₀ q₁ c ξ : ℝ} (hq01 : q₀ ≤ q₁)
    (hside : q₁ ≤ c ∨ c ≤ q₀) (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    min ((1 - ξ) * q₀ + ξ * q₁) c = (1 - ξ) * min q₀ c + ξ * min q₁ c := by
  rcases hside with h1 | h0
  · have hm : (1 - ξ) * q₀ + ξ * q₁ ≤ c := by nlinarith [hξ.1, hξ.2]
    rw [min_eq_left hm, min_eq_left (hq01.trans h1), min_eq_left h1]
  · have hm : c ≤ (1 - ξ) * q₀ + ξ * q₁ := by nlinarith [hξ.1, hξ.2]
    rw [min_eq_right hm, min_eq_right h0, min_eq_right (h0.trans hq01)]
    ring

private lemma knot_side (j : Fin 11) (k : Fin 12) :
    exposureKnot j.succ ≤ exposureKnot k ∨ exposureKnot k ≤ exposureKnot j.castSucc := by
  by_cases h : j.val < k.val
  · left
    exact exposureKnot_strictMono.monotone (show j.succ ≤ k from h)
  · right
    exact exposureKnot_strictMono.monotone (show k ≤ j.castSucc by change k.val ≤ j.val; omega)

private lemma integrable_of_continuousOn_Icc {P : Measure ℝ} [IsFiniteMeasure P]
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hP : ∀ᵐ v ∂P, v ∈ Icc (0 : ℝ) 1) : Integrable f P := by
  let clamp : ℝ → ℝ := fun v => max 0 (min 1 v)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ v, clamp v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hg_cont : Continuous (f ∘ clamp) := hf.comp_continuous hclamp_cont hclamp_mem
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hf).isBounded.exists_norm_le
  have hg_int : Integrable (f ∘ clamp) P :=
    Integrable.of_bound hg_cont.aestronglyMeasurable C
      (ae_of_all _ fun v => hC _ ⟨clamp v, hclamp_mem v, rfl⟩)
  refine hg_int.congr ?_
  filter_upwards [hP] with v hv
  change f (max 0 (min 1 v)) = f v
  rw [min_eq_right hv.2, max_eq_right hv.1]

private lemma meshGrid_strictMono :
    StrictMono (fun k : Fin (meshN + 1) => meshPoint k.val) := by
  intro i j hij
  simp only [meshPoint, meshN]
  have h : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
  linarith

private lemma prove_part1 :
    ∀ (T : CostTable) (j : Fin 11) (q₀ q₁ l₀ l₁ u₀ u₁ : ℝ),
      exposureKnot j.castSucc ≤ q₀ → q₀ ≤ q₁ → q₁ ≤ exposureKnot j.succ →
      l₀ ≤ 1 - Real.exp (-q₀) → l₁ ≤ 1 - Real.exp (-q₁) →
      min 1 q₀ ≤ u₀ → min 1 q₁ ≤ u₁ →
      (∀ ξ ∈ Icc (0 : ℝ) 1,
        let q : ℝ := (1 - ξ) * q₀ + ξ * q₁
        let s : ℝ → ℝ := fun r => (10 : ℝ)⁻¹ ^ 4 * min r (18 / 100)
        (∀ (τ : Fin 4) (e : Fin 2) (v : ℝ),
          T.eval τ e q v = (1 - ξ) * T.eval τ e q₀ v + ξ * T.eval τ e q₁ v) ∧
        T.evalBaseline q = (1 - ξ) * T.evalBaseline q₀ + ξ * T.evalBaseline q₁ ∧
        s q = (1 - ξ) * s q₀ + ξ * s q₁ ∧
        s q = (1 - ξ) ^ 2 * s q₀ + ξ * (1 - ξ) * (s q₀ + s q₁) + ξ ^ 2 * s q₁ ∧
        (1 - ξ) * l₀ + ξ * l₁ ≤ 1 - Real.exp (-q) ∧
        min 1 q ≤ (1 - ξ) * u₀ + ξ * u₁) ∧
      (∀ (Y₀ Y₁ : Fin (meshN + 1) → ℝ),
        let meshGrid : Fin (meshN + 1) → ℝ := fun k => meshPoint k.val
        let hull₀ : ℝ → ℝ := lowerHullOnGrid meshGrid Y₀
        let hull₁ : ℝ → ℝ := lowerHullOnGrid meshGrid Y₁
        (∀ v₀ ∈ Icc (0 : ℝ) 1,
          (∃ L₀ : ℝ →ᵃ[ℝ] ℝ, IsSupportingLineOnUnit hull₀ L₀ ∧ L₀ v₀ = hull₀ v₀) ∧
          (∃ L₁ : ℝ →ᵃ[ℝ] ℝ, IsSupportingLineOnUnit hull₁ L₁ ∧ L₁ v₀ = hull₁ v₀)) ∧
        (∀ (L₀ L₁ : ℝ →ᵃ[ℝ] ℝ),
          IsSupportingLineOnUnit hull₀ L₀ →
          IsSupportingLineOnUnit hull₁ L₁ →
          let p₀₀ : ℝ := if 0 ≤ L₀ 1 - L₀ 0 then l₀ else u₀
          let p₀₁ : ℝ := if 0 ≤ L₀ 1 - L₀ 0 then l₁ else u₁
          let p₁₀ : ℝ := if 0 ≤ L₁ 1 - L₁ 0 then l₀ else u₀
          let p₁₁ : ℝ := if 0 ≤ L₁ 1 - L₁ 0 then l₁ else u₁
          let C₀ : ℝ := L₀ p₀₀
          let C₁ : ℝ := L₀ p₀₁ + L₁ p₁₀
          let C₂ : ℝ := L₁ p₁₁
          ∀ ξ ∈ Icc (0 : ℝ) 1,
            let q : ℝ := (1 - ξ) * q₀ + ξ * q₁
            (∀ m : ℝ, 1 - Real.exp (-q) ≤ m → m ≤ min 1 q →
              (1 - ξ) ^ 2 * C₀ + ξ * (1 - ξ) * C₁ + ξ ^ 2 * C₂ ≤
                (1 - ξ) * L₀ m + ξ * L₁ m) ∧
            (∀ (f₀ f₁ : ℝ → ℝ),
              ContinuousOn f₀ (Icc (0 : ℝ) 1) →
              ContinuousOn f₁ (Icc (0 : ℝ) 1) →
              (∀ k : Fin (meshN + 1), Y₀ k ≤ f₀ (meshPoint k.val)) →
              (∀ k : Fin (meshN + 1), Y₁ k ≤ f₁ (meshPoint k.val)) →
              (∀ k : Fin meshN,
                ConcaveOn ℝ (Icc (meshPoint k.val) (meshPoint (k.val + 1))) f₀) →
              (∀ k : Fin meshN,
                ConcaveOn ℝ (Icc (meshPoint k.val) (meshPoint (k.val + 1))) f₁) →
              ∀ (P_v : Measure ℝ) [IsProbabilityMeasure P_v],
                (∀ᵐ v ∂P_v, v ∈ Icc (0 : ℝ) 1) →
                1 - Real.exp (-q) ≤ (∫ v, v ∂P_v) →
                (∫ v, v ∂P_v) ≤ min 1 q →
                (1 - ξ) ^ 2 * C₀ + ξ * (1 - ξ) * C₁ + ξ ^ 2 * C₂ ≤
                  ∫ v, ((1 - ξ) * f₀ v + ξ * f₁ v) ∂P_v))) := by
  intro T j q₀ q₁ l₀ l₁ u₀ u₁ hq₀ hq01 hq₁ hl₀ hl₁ hu₀ hu₁
  have hk2 : exposureKnot 2 = (18 : ℝ) / 100 := by norm_num [exposureKnot, exposureKnotsQ]
  have hk7 : exposureKnot 7 = (1 : ℝ) := by norm_num [exposureKnot, exposureKnotsQ]
  have hside18 : q₁ ≤ (18 : ℝ) / 100 ∨ (18 : ℝ) / 100 ≤ q₀ := by
    rcases knot_side j 2 with h | h
    · exact Or.inl (hq₁.trans (hk2 ▸ h))
    · exact Or.inr ((hk2 ▸ h).trans hq₀)
  have hside1 : q₁ ≤ (1 : ℝ) ∨ (1 : ℝ) ≤ q₀ := by
    rcases knot_side j 7 with h | h
    · exact Or.inl (hq₁.trans (hk7 ▸ h))
    · exact Or.inr ((hk7 ▸ h).trans hq₀)
  have hbounds : ∀ ξ ∈ Icc (0 : ℝ) 1,
      (1 - ξ) * l₀ + ξ * l₁ ≤ 1 - Real.exp (-((1 - ξ) * q₀ + ξ * q₁)) ∧
      min 1 ((1 - ξ) * q₀ + ξ * q₁) ≤ (1 - ξ) * u₀ + ξ * u₁ := by
    intro ξ hξ
    have h1ξ : 0 ≤ 1 - ξ := sub_nonneg.mpr hξ.2
    constructor
    · have hexp := convexOn_exp.2 (mem_univ (-q₀)) (mem_univ (-q₁))
        h1ξ hξ.1 (sub_add_cancel 1 ξ)
      simp only [smul_eq_mul] at hexp
      have harg : (1 - ξ) * -q₀ + ξ * -q₁ = -((1 - ξ) * q₀ + ξ * q₁) := by ring
      rw [harg] at hexp
      nlinarith [hξ.1]
    · have hmin := min_affine_of_side hq01 hside1 hξ
      rw [min_comm (1 : ℝ), hmin, min_comm q₀ 1, min_comm q₁ 1]
      nlinarith [hξ.1]
  constructor
  · intro ξ hξ
    dsimp only
    have hs_aff : (10 : ℝ)⁻¹ ^ 4 * min ((1 - ξ) * q₀ + ξ * q₁) (18 / 100) =
        (1 - ξ) * ((10 : ℝ)⁻¹ ^ 4 * min q₀ (18 / 100)) +
        ξ * ((10 : ℝ)⁻¹ ^ 4 * min q₁ (18 / 100)) := by
      rw [min_affine_of_side hq01 hside18 hξ]; ring
    refine ⟨fun τ e v => exposureInterp_affine_on_Icc _ j hq₀ hq01 hq₁ hξ,
      exposureInterp_affine_on_Icc T.a j hq₀ hq01 hq₁ hξ,
      hs_aff, ?_, (hbounds ξ hξ).1, (hbounds ξ hξ).2⟩
    rw [hs_aff]; ring
  · intro Y₀ Y₁
    dsimp only
    have hN : 0 < meshN := by norm_num [meshN]
    have hz0 : meshPoint (0 : Fin (meshN + 1)).val = 0 := by simp [meshPoint]
    have hzm : meshPoint (⟨meshN, Nat.lt_succ_self meshN⟩ : Fin (meshN + 1)).val = 1 := by
      norm_num [meshPoint, meshN]
    have hp0 := lowerHullOnGrid_props hN (fun k => meshPoint k.val) Y₀ meshGrid_strictMono hz0 hzm
    have hp1 := lowerHullOnGrid_props hN (fun k => meshPoint k.val) Y₁ meshGrid_strictMono hz0 hzm
    refine ⟨fun v₀ hv₀ => ⟨hp0.2.2.2.1 v₀ hv₀, hp1.2.2.2.1 v₀ hv₀⟩, ?_⟩
    intro L₀ L₁ hL₀ hL₁ ξ hξ
    try dsimp only
    set q : ℝ := (1 - ξ) * q₀ + ξ * q₁
    set p₀₀ : ℝ := if 0 ≤ L₀ 1 - L₀ 0 then l₀ else u₀
    set p₀₁ : ℝ := if 0 ≤ L₀ 1 - L₀ 0 then l₁ else u₁
    set p₁₀ : ℝ := if 0 ≤ L₁ 1 - L₁ 0 then l₀ else u₀
    set p₁₁ : ℝ := if 0 ≤ L₁ 1 - L₁ 0 then l₁ else u₁
    have h1ξ : 0 ≤ 1 - ξ := sub_nonneg.mpr hξ.2
    have hbern : ∀ m : ℝ, 1 - Real.exp (-q) ≤ m → m ≤ min 1 q →
        (1 - ξ) ^ 2 * L₀ p₀₀ + ξ * (1 - ξ) * (L₀ p₀₁ + L₁ p₁₀) + ξ ^ 2 * L₁ p₁₁ ≤
          (1 - ξ) * L₀ m + ξ * L₁ m := by
      intro m hm_lo hm_hi
      have hml : (1 - ξ) * l₀ + ξ * l₁ ≤ m := (hbounds ξ hξ).1.trans hm_lo
      have hmu : m ≤ (1 - ξ) * u₀ + ξ * u₁ := hm_hi.trans (hbounds ξ hξ).2
      have h0 : (1 - ξ) * L₀ p₀₀ + ξ * L₀ p₀₁ ≤ L₀ m := by
        rw [affine_apply_eq L₀ p₀₀, affine_apply_eq L₀ p₀₁, affine_apply_eq L₀ m]
        dsimp [p₀₀, p₀₁]
        split_ifs with hs <;> nlinarith
      have h1 : (1 - ξ) * L₁ p₁₀ + ξ * L₁ p₁₁ ≤ L₁ m := by
        rw [affine_apply_eq L₁ p₁₀, affine_apply_eq L₁ p₁₁, affine_apply_eq L₁ m]
        dsimp [p₁₀, p₁₁]
        split_ifs with hs <;> nlinarith
      nlinarith [hξ.1]
    refine ⟨hbern, ?_⟩
    intro f₀ f₁ hf₀_cont hf₁_cont hf₀_val hf₁_val hf₀_conc hf₁_conc P_v _ hPv hm_lo hm_hi
    have hmin0 := hp0.2.2.2.2 f₀ hf₀_val (fun k => hf₀_conc k)
    have hmin1 := hp1.2.2.2.2 f₁ hf₁_val (fun k => hf₁_conc k)
    have hid_int : Integrable (fun v : ℝ => v) P_v :=
      integrable_of_continuousOn_Icc continuousOn_id hPv
    have hf0_int : Integrable f₀ P_v := integrable_of_continuousOn_Icc hf₀_cont hPv
    have hf1_int : Integrable f₁ P_v := integrable_of_continuousOn_Icc hf₁_cont hPv
    have hL_int : ∀ L : ℝ →ᵃ[ℝ] ℝ, Integrable (fun v => L v) P_v ∧
        (∫ v, L v ∂P_v) = L (∫ v, v ∂P_v) := by
      intro L
      have heq : (fun v => L v) = fun v => L 0 + (L 1 - L 0) * v :=
        funext (affine_apply_eq L)
      rw [heq]
      refine ⟨(integrable_const _).add (hid_int.const_mul _), ?_⟩
      rw [integral_add (integrable_const _) (hid_int.const_mul _),
          integral_const, integral_const_mul, probReal_univ, one_smul,
          affine_apply_eq L (∫ v, v ∂P_v)]
    have hL0_int := (hL_int L₀).1
    have hL1_int := (hL_int L₁).1
    have hlhs_int : Integrable (fun v => (1 - ξ) * L₀ v + ξ * L₁ v) P_v :=
      (hL0_int.const_mul _).add (hL1_int.const_mul _)
    have hrhs_int : Integrable (fun v => (1 - ξ) * f₀ v + ξ * f₁ v) P_v :=
      (hf0_int.const_mul _).add (hf1_int.const_mul _)
    have hae : (fun v => (1 - ξ) * L₀ v + ξ * L₁ v) ≤ᵐ[P_v]
        (fun v => (1 - ξ) * f₀ v + ξ * f₁ v) := by
      filter_upwards [hPv] with v hv
      have hv0 : L₀ v ≤ f₀ v := (hL₀.1 v hv).trans (hmin0 v hv)
      have hv1 : L₁ v ≤ f₁ v := (hL₁.1 v hv).trans (hmin1 v hv)
      exact add_le_add (mul_le_mul_of_nonneg_left hv0 h1ξ) (mul_le_mul_of_nonneg_left hv1 hξ.1)
    have hint_eq : (∫ v, ((1 - ξ) * L₀ v + ξ * L₁ v) ∂P_v) =
        (1 - ξ) * L₀ (∫ v, v ∂P_v) + ξ * L₁ (∫ v, v ∂P_v) := by
      rw [integral_add (hL0_int.const_mul _) (hL1_int.const_mul _),
          integral_const_mul, integral_const_mul, (hL_int L₀).2, (hL_int L₁).2]
    exact (hbern (∫ v, v ∂P_v) hm_lo hm_hi).trans
      (hint_eq.symm.trans_le (integral_mono_ae hlhs_int hrhs_int hae))

/-! ### 4. Part (2): Exact polynomial integrals, Fubini, Jensen, and tail bounds -/

private lemma classBitIntegral_true (k : ℕ) (c : Fin 4) :
    classBitIntegral k c true =
      ((keyCutPoint c.succ) ^ (k + 2) - (keyCutPoint c.castSucc) ^ (k + 2)) /
        ((k : ℝ) + 2) := by
  unfold classBitIntegral
  simp only [↓reduceIte, pow_zero, mul_one, integral_pow]
  push_cast
  ring

private lemma classBitIntegral_false (k : ℕ) (c : Fin 4) :
    classBitIntegral k c false =
      ((keyCutPoint c.succ) ^ (k + 1) - (keyCutPoint c.castSucc) ^ (k + 1)) /
        ((k : ℝ) + 1) -
      ((keyCutPoint c.succ) ^ (k + 2) - (keyCutPoint c.castSucc) ^ (k + 2)) /
        ((k : ℝ) + 2) := by
  unfold classBitIntegral
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, pow_one]
  have hsub : (fun θ : ℝ => θ ^ k * (1 - θ)) = fun θ : ℝ => θ ^ k - θ ^ (k + 1) := by
    ext θ; rw [pow_succ]; ring
  rw [hsub, intervalIntegral.integral_sub
    ((continuous_pow k).intervalIntegrable _ _)
    ((continuous_pow (k + 1)).intervalIntegrable _ _),
    integral_pow, integral_pow]
  push_cast
  ring

private lemma classBitProb_pos (c : Fin 4) (e : Bool) : 0 < classBitProb c e := by
  unfold classBitProb
  cases e
  · rw [classBitIntegral_false]
    fin_cases c <;> norm_num [keyCutPoint]
  · rw [classBitIntegral_true]
    fin_cases c <;> norm_num [keyCutPoint]

private lemma classBitProb_sum :
    ∑ c : Fin 4, (classBitProb c false + classBitProb c true) = 1 := by
  have h : ∀ c : Fin 4, classBitProb c false + classBitProb c true =
      keyCutPoint c.succ - keyCutPoint c.castSucc := by
    intro c
    simp only [classBitProb, classBitIntegral_false, classBitIntegral_true,
      Nat.cast_zero, zero_add, pow_one, div_one]
    ring
  simp only [h, Fin.sum_univ_four]
  change (keyCutPoint 1 - keyCutPoint 0) + (keyCutPoint 2 - keyCutPoint 1) +
    (keyCutPoint 3 - keyCutPoint 2) + (keyCutPoint 4 - keyCutPoint 3) = 1
  norm_num [keyCutPoint]

private lemma condThetaMean_mem_Icc (c : Fin 4) (e : Bool) :
    condThetaMean c e ∈ Icc (0 : ℝ) 1 := by
  unfold condThetaMean classBitProb
  cases e
  · rw [classBitIntegral_false, classBitIntegral_false]
    fin_cases c <;> norm_num [keyCutPoint]
  · rw [classBitIntegral_true, classBitIntegral_true]
    fin_cases c <;> norm_num [keyCutPoint]

private lemma keyCutPoint_le (c : Fin 4) :
    keyCutPoint c.castSucc ≤ keyCutPoint c.succ := by
  fin_cases c <;> norm_num [keyCutPoint]

private lemma keyBin_subset_Icc (c : Fin 4) : keyBin c ⊆ Icc (0 : ℝ) 1 := by
  fin_cases c <;> intro θ hθ <;> simp only [keyBin, mem_Ico, mem_Icc] at hθ ⊢ <;>
    constructor <;> linarith

private lemma keyBin_measurableSet (c : Fin 4) : MeasurableSet (keyBin c) := by
  fin_cases c <;> simp [keyBin, measurableSet_Ico, measurableSet_Icc]

private lemma Icc_inter_keyClass_eq (c : Fin 4) :
    Icc (0 : ℝ) 1 ∩ {θ : ℝ | keyClassOfKey θ = c} = keyBin c := by
  ext θ
  constructor
  · rintro ⟨⟨h0, h1⟩, hc⟩
    simp only [mem_setOf_eq, keyClassOfKey] at hc
    fin_cases c <;> simp only [keyBin, mem_Ico, mem_Icc] <;> split_ifs at hc <;>
      first | (exfalso; exact absurd hc (by decide)) | (constructor <;> linarith)
  · intro h
    fin_cases c <;> simp only [keyBin, mem_Ico, mem_Icc] at h <;>
      refine ⟨⟨by linarith [h.1], by linarith [h.2]⟩, ?_⟩ <;>
      simp only [mem_setOf_eq, keyClassOfKey] <;> split_ifs <;>
      first | rfl | (exfalso; linarith [h.1, h.2])

private lemma measurable_keyClassOfKey : Measurable keyClassOfKey := by
  unfold keyClassOfKey
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

private lemma setIntegral_keyBin_eq (c : Fin 4) (φ : ℝ → ℝ) :
    (∫ θ in keyBin c, φ θ) = ∫ θ in keyCutPoint c.castSucc..keyCutPoint c.succ, φ θ := by
  rw [intervalIntegral.integral_of_le (keyCutPoint_le c)]
  fin_cases c
  · exact setIntegral_congr_set Ico_ae_eq_Ioc
  · exact setIntegral_congr_set Ico_ae_eq_Ioc
  · exact setIntegral_congr_set Ico_ae_eq_Ioc
  · exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

private noncomputable def unitMeas : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

private lemma isProb_unitMeas : IsProbabilityMeasure unitMeas :=
  ⟨by simp [unitMeas, Real.volume_Icc]⟩

private def pBit (θ : ℝ) (e : Bool) : ℝ :=
  if e then θ else 1 - θ

private lemma pBit_nonneg {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (e : Bool) : 0 ≤ pBit θ e := by
  cases e <;> simp [pBit] <;> linarith [hθ.1, hθ.2]

private lemma pBit_continuous (e : Bool) : Continuous (fun θ => pBit θ e) := by
  cases e <;> simp only [pBit, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

private lemma pow_mul_pBit (k : ℕ) (θ : ℝ) (e : Bool) :
    θ ^ k * pBit θ e =
      θ ^ (k + if e then 1 else 0) * (1 - θ) ^ (if e then 0 else 1) := by
  cases e <;> simp [pBit, pow_succ]

private lemma unitMeas_decide_lt {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (b : Bool) :
    unitMeas {r : ℝ | decide (r < θ) = b} = ENNReal.ofReal (pBit θ b) := by
  cases b
  · have hs : {r : ℝ | decide (r < θ) = false} = Ici θ := by
      ext r; simp [not_lt]
    rw [hs, unitMeas, Measure.restrict_apply measurableSet_Ici]
    have hi : Ici θ ∩ Icc (0 : ℝ) 1 = Icc θ 1 := by
      ext r; simp only [mem_inter_iff, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, hθ.1.trans h1, h2⟩
    rw [hi, Real.volume_Icc, pBit]
    rfl
  · have hs : {r : ℝ | decide (r < θ) = true} = Iio θ := by
      ext r; simp
    rw [hs, unitMeas, Measure.restrict_apply measurableSet_Iio]
    have hi : Iio θ ∩ Icc (0 : ℝ) 1 = Ico 0 θ := by
      ext r; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans hθ.2⟩
    rw [hi, Real.volume_Ico, sub_zero, pBit]
    rfl

private noncomputable def condFactor {m : ℕ} (B : Option (Fin m)) (θ : ℝ) (e : Bool)
    (j : Fin m) : Measure Bool :=
  if B = some j then Measure.dirac e
  else ENNReal.ofReal θ • Measure.dirac true +
       ENNReal.ofReal (1 - θ) • Measure.dirac false

private def condFactorReal {m : ℕ} (B : Option (Fin m)) (θ : ℝ) (e : Bool)
    (j : Fin m) (b : Bool) : ℝ :=
  if B = some j then (if b = e then 1 else 0) else pBit θ b

private lemma condFactorReal_nonneg {m : ℕ} (B : Option (Fin m)) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (e : Bool) (j : Fin m) (b : Bool) :
    0 ≤ condFactorReal B θ e j b := by
  unfold condFactorReal
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact pBit_nonneg hθ b

private lemma condFactorReal_continuous {m : ℕ} (B : Option (Fin m)) (e : Bool)
    (j : Fin m) (b : Bool) : Continuous (fun θ => condFactorReal B θ e j b) := by
  unfold condFactorReal
  split_ifs
  · exact continuous_const
  · exact continuous_const
  · exact pBit_continuous b

private lemma isProb_condFactor {m : ℕ} (B : Option (Fin m)) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (e : Bool) (j : Fin m) :
    IsProbabilityMeasure (condFactor B θ e j) := by
  unfold condFactor
  split_ifs
  · infer_instance
  · refine ⟨?_⟩
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hθ.1 (sub_nonneg.mpr hθ.2), add_sub_cancel, ENNReal.ofReal_one]

private lemma condFactor_singleton {m : ℕ} (B : Option (Fin m)) (θ : ℝ) (e : Bool)
    (j : Fin m) (b : Bool) :
    condFactor B θ e j {b} = ENNReal.ofReal (condFactorReal B θ e j b) := by
  unfold condFactor condFactorReal
  split_ifs with hB hbe
  · subst hbe
    simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton _), Ne.symm hbe]
  · cases b <;> simp [pBit, Measure.dirac_apply' _ (measurableSet_singleton _)]

private noncomputable def condMeas {m : ℕ} (B : Option (Fin m)) (θ : ℝ) (e : Bool) :
    Measure (Fin m → Bool) :=
  Measure.pi (condFactor B θ e)

private lemma condMeas_singleton {m : ℕ} (B : Option (Fin m)) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (e : Bool) (b₀ : Fin m → Bool) :
    condMeas B θ e {b₀} =
      ENNReal.ofReal (∏ j : Fin m, condFactorReal B θ e j (b₀ j)) := by
  haveI : ∀ j, IsProbabilityMeasure (condFactor B θ e j) := isProb_condFactor B hθ e
  have hs : ({b₀} : Set (Fin m → Bool)) = Set.univ.pi (fun j => {b₀ j}) := by
    ext b; simp [funext_iff]
  rw [condMeas, hs, Measure.pi_pi]
  simp_rw [condFactor_singleton]
  exact (ENNReal.ofReal_prod_of_nonneg fun j _ => condFactorReal_nonneg B hθ e j (b₀ j)).symm

private lemma condMeas_real_singleton {m : ℕ} (B : Option (Fin m)) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (e : Bool) (b₀ : Fin m → Bool) :
    (condMeas B θ e).real {b₀} = ∏ j : Fin m, condFactorReal B θ e j (b₀ j) := by
  rw [measureReal_def, condMeas_singleton B hθ e b₀, ENNReal.toReal_ofReal]
  exact Finset.prod_nonneg fun j _ => condFactorReal_nonneg B hθ e j (b₀ j)

private lemma integral_condMeas_eq {m : ℕ} (B : Option (Fin m)) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (e : Bool) (g : (Fin m → Bool) → ℝ) :
    (∫ b, g b ∂condMeas B θ e) =
      ∑ b₀ : Fin m → Bool, (∏ j : Fin m, condFactorReal B θ e j (b₀ j)) * g b₀ := by
  haveI : ∀ j, IsProbabilityMeasure (condFactor B θ e j) := isProb_condFactor B hθ e
  haveI : IsProbabilityMeasure (condMeas B θ e) := by unfold condMeas; infer_instance
  rw [integral_fintype _ Integrable.of_finite]
  refine Finset.sum_congr rfl fun b₀ _ => ?_
  rw [smul_eq_mul, condMeas_real_singleton B hθ e b₀]

private noncomputable def bitVec {m : ℕ} (θ : ℝ) (u : Option (Fin m) → ℝ) : Fin m → Bool :=
  fun j => decide (u (some j) < θ)

private lemma pi_unitMeas_event {m : ℕ} (B : Option (Fin m)) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (e : Bool) (b₀ : Fin m → Bool) :
    let P_pi := Measure.pi (fun _ : Option (Fin m) => unitMeas)
    let E := {u : Option (Fin m) → ℝ | decide (u B < θ) = e ∧ bitVec θ u = b₀}
    MeasurableSet E ∧
      P_pi.real E = pBit θ e * ∏ j : Fin m, condFactorReal B θ e j (b₀ j) := by
  haveI : IsProbabilityMeasure unitMeas := isProb_unitMeas
  intro P_pi E
  have hmeas_dec : ∀ b : Bool, MeasurableSet {r : ℝ | decide (r < θ) = b} := by
    intro b; cases b
    · convert measurableSet_Ici (a := θ) using 1; ext r; simp [not_lt]
    · convert measurableSet_Iio (a := θ) using 1; ext r; simp
  cases B with
  | none =>
    let S : Option (Fin m) → Set ℝ := fun idx =>
      match idx with
      | none => {r | decide (r < θ) = e}
      | some j => {r | decide (r < θ) = b₀ j}
    have hE : E = Set.univ.pi S := by
      ext u
      simp only [E, mem_setOf_eq, mem_univ_pi, bitVec, funext_iff]
      constructor
      · rintro ⟨he, hb⟩ ( _ | j )
        · exact he
        · exact hb j
      · intro h; exact ⟨h none, fun j => h (some j)⟩
    have hSm : ∀ idx, MeasurableSet (S idx) := by
      rintro (_ | j) <;> exact hmeas_dec _
    refine ⟨hE ▸ MeasurableSet.univ_pi hSm, ?_⟩
    rw [measureReal_def, hE, show P_pi (Set.univ.pi S) = ∏ idx, unitMeas (S idx) from
      Measure.pi_pi _ _, Fintype.prod_option]
    dsimp [S]
    rw [unitMeas_decide_lt hθ e]
    simp_rw [unitMeas_decide_lt hθ]
    have hprod_eq : (∏ j : Fin m, ENNReal.ofReal (pBit θ (b₀ j))) =
        ENNReal.ofReal (∏ j : Fin m, condFactorReal none θ e j (b₀ j)) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun j _ => condFactorReal_nonneg none hθ e j (b₀ j)]
      simp [condFactorReal]
    rw [hprod_eq, ← ENNReal.ofReal_mul (pBit_nonneg hθ e), ENNReal.toReal_ofReal]
    exact mul_nonneg (pBit_nonneg hθ e)
      (Finset.prod_nonneg fun j _ => condFactorReal_nonneg none hθ e j (b₀ j))
  | some j₀ =>
    let S : Option (Fin m) → Set ℝ := fun idx =>
      match idx with
      | none => Set.univ
      | some j =>
          if j = j₀ then {r | decide (r < θ) = e} ∩ {r | decide (r < θ) = b₀ j}
          else {r | decide (r < θ) = b₀ j}
    have hE : E = Set.univ.pi S := by
      ext u
      simp only [E, mem_setOf_eq, mem_univ_pi, bitVec, funext_iff]
      constructor
      · rintro ⟨he, hb⟩ (_ | j)
        · trivial
        · dsimp [S]; split_ifs with hj
          · subst hj; exact ⟨he, hb _⟩
          · exact hb j
      · intro h
        have hj₀ := h (some j₀)
        simp only [S, ↓reduceIte, mem_inter_iff, mem_setOf_eq] at hj₀
        refine ⟨hj₀.1, fun j => ?_⟩
        have hj := h (some j)
        dsimp [S] at hj
        split_ifs at hj with hjj
        · exact hj.2
        · exact hj
    have hSm : ∀ idx, MeasurableSet (S idx) := by
      rintro (_ | j)
      · exact MeasurableSet.univ
      · dsimp [S]; split_ifs
        · exact (hmeas_dec _).inter (hmeas_dec _)
        · exact hmeas_dec _
    refine ⟨hE ▸ MeasurableSet.univ_pi hSm, ?_⟩
    rw [measureReal_def, hE, show P_pi (Set.univ.pi S) = ∏ idx, unitMeas (S idx) from
      Measure.pi_pi _ _, Fintype.prod_option]
    have hnone : unitMeas (S none) = 1 := measure_univ
    rw [hnone, one_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hj₀_val : unitMeas (S (some j₀)) =
        ENNReal.ofReal (pBit θ e) * ENNReal.ofReal (condFactorReal (some j₀) θ e j₀ (b₀ j₀)) := by
      simp only [S, ↓reduceIte, condFactorReal]
      by_cases hbe : b₀ j₀ = e
      · rw [if_pos hbe, hbe, inter_self, unitMeas_decide_lt hθ e, ENNReal.ofReal_one, mul_one]
      · rw [if_neg hbe, ENNReal.ofReal_zero, mul_zero]
        have hempty : {r : ℝ | decide (r < θ) = e} ∩ {r : ℝ | decide (r < θ) = b₀ j₀} = ∅ := by
          ext r; simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro h1 h2; exact hbe (h2.symm.trans h1)
        rw [hempty, measure_empty]
    have hrest : (∏ j ∈ Finset.univ.erase j₀, unitMeas (S (some j))) =
        ∏ j ∈ Finset.univ.erase j₀, ENNReal.ofReal (condFactorReal (some j₀) θ e j (b₀ j)) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
      have hne' : (some j₀ : Option (Fin m)) ≠ some j := fun h => hne (Option.some.inj h).symm
      simp only [S, if_neg hne, condFactorReal, if_neg hne', unitMeas_decide_lt hθ]
    rw [hj₀_val, hrest, mul_assoc,
        Finset.mul_prod_erase Finset.univ
          (fun j => ENNReal.ofReal (condFactorReal (some j₀) θ e j (b₀ j))) (Finset.mem_univ j₀),
        ← ENNReal.ofReal_prod_of_nonneg fun j _ => condFactorReal_nonneg _ hθ e j (b₀ j),
        ← ENNReal.ofReal_mul (pBit_nonneg hθ e), ENNReal.toReal_ofReal]
    exact mul_nonneg (pBit_nonneg hθ e)
      (Finset.prod_nonneg fun j _ => condFactorReal_nonneg _ hθ e j (b₀ j))

private lemma integral_pi_indicator_bitVec {m : ℕ} (B : Option (Fin m)) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (e : Bool) (g : (Fin m → Bool) → ℝ) :
    (∫ u, {u : Option (Fin m) → ℝ | decide (u B < θ) = e}.indicator
        (fun u => g (bitVec θ u)) u ∂Measure.pi (fun _ : Option (Fin m) => unitMeas)) =
      pBit θ e * ∫ b, g b ∂condMeas B θ e := by
  haveI : IsProbabilityMeasure unitMeas := isProb_unitMeas
  let P_pi := Measure.pi (fun _ : Option (Fin m) => unitMeas)
  let E : (Fin m → Bool) → Set (Option (Fin m) → ℝ) :=
    fun b₀ => {u | decide (u B < θ) = e ∧ bitVec θ u = b₀}
  have hfun : {u : Option (Fin m) → ℝ | decide (u B < θ) = e}.indicator (fun u => g (bitVec θ u)) =
      fun u => ∑ b₀ : Fin m → Bool, (E b₀).indicator (fun _ => g b₀) u := by
    ext u
    by_cases hu : u ∈ {u : Option (Fin m) → ℝ | decide (u B < θ) = e}
    · rw [indicator_of_mem hu, Finset.sum_eq_single (bitVec θ u)]
      · rw [indicator_of_mem (show u ∈ E (bitVec θ u) from ⟨hu, rfl⟩)]
      · intro b₀ _ hne
        exact indicator_of_notMem (fun h => hne h.2.symm) _
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [indicator_of_notMem hu]
      symm
      exact Finset.sum_eq_zero fun b₀ _ => indicator_of_notMem (fun h => hu h.1) _
  rw [hfun, integral_finset_sum]
  · rw [integral_condMeas_eq B hθ e g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₀ _ => ?_
    obtain ⟨hmE, hval⟩ := pi_unitMeas_event B hθ e b₀
    rw [integral_indicator_const _ hmE, smul_eq_mul, hval, mul_assoc]
  · intro b₀ _
    exact (integrable_const (g b₀)).indicator (pi_unitMeas_event B hθ e b₀).1

private lemma measurable_decide_lt_prod {m : ℕ} (idx : Option (Fin m)) :
    Measurable (fun ω : ℝ × (Option (Fin m) → ℝ) => decide (ω.2 idx < ω.1)) := by
  have heq : (fun ω : ℝ × (Option (Fin m) → ℝ) => decide (ω.2 idx < ω.1)) =
      fun ω => if ω.2 idx < ω.1 then true else false := by
    ext ω; by_cases h : ω.2 idx < ω.1 <;> simp [h]
  rw [heq]
  exact Measurable.ite
    (measurableSet_lt ((measurable_pi_apply idx).comp measurable_snd) measurable_fst)
    measurable_const measurable_const

private lemma measurable_bitVec_prod {m : ℕ} :
    Measurable (fun ω : ℝ × (Option (Fin m) → ℝ) => bitVec ω.1 ω.2) :=
  measurable_pi_lambda _ fun j => measurable_decide_lt_prod (some j)

private lemma measurable_of_fin_bool {m : ℕ} (g : (Fin m → Bool) → ℝ) : Measurable g :=
  fun _ _ => (Set.toFinite _).countable.measurableSet

private lemma exists_bound_fin_bool {m : ℕ} (g : (Fin m → Bool) → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b, ‖g b‖ ≤ C := by
  obtain ⟨b₀, _, hb₀⟩ :=
    Finset.exists_max_image Finset.univ (fun b : Fin m → Bool => ‖g b‖) Finset.univ_nonempty
  exact ⟨‖g b₀‖, norm_nonneg _, fun b => hb₀ b (Finset.mem_univ b)⟩

private lemma ae_fst_mem_Icc {m : ℕ} :
    let P_base := unitMeas.prod (Measure.pi (fun _ : Option (Fin m) => unitMeas))
    ∀ᵐ ω ∂P_base, ω.1 ∈ Icc (0 : ℝ) 1 := by
  haveI : IsProbabilityMeasure unitMeas := isProb_unitMeas
  intro P_base
  rw [ae_iff]
  have hs : {ω : ℝ × (Option (Fin m) → ℝ) | ¬ ω.1 ∈ Icc (0 : ℝ) 1} =
      (Icc (0 : ℝ) 1)ᶜ ×ˢ Set.univ := by
    ext ω; simp
  rw [hs, Measure.prod_prod, unitMeas,
      Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty, zero_mul]

private lemma setIntegral_base_eq {m : ℕ} (B : Option (Fin m)) (c : Fin 4) (e : Bool)
    (f : ℝ → ℝ) (hf : Continuous f) (g : (Fin m → Bool) → ℝ) :
    let P_base := unitMeas.prod (Measure.pi (fun _ : Option (Fin m) => unitMeas))
    let A := {ω : ℝ × (Option (Fin m) → ℝ) |
      keyClassOfKey ω.1 = c ∧ decide (ω.2 B < ω.1) = e}
    (∫ ω in A, f ω.1 * g (bitVec ω.1 ω.2) ∂P_base) =
      ∫ θ in keyBin c, f θ * pBit θ e * (∫ b, g b ∂condMeas B θ e) := by
  haveI : IsProbabilityMeasure unitMeas := isProb_unitMeas
  intro P_base A
  let P_pi := Measure.pi (fun _ : Option (Fin m) => unitMeas)
  have hA_meas : MeasurableSet A :=
    ((measurable_keyClassOfKey.comp measurable_fst) (measurableSet_singleton c)).inter
      ((measurable_decide_lt_prod B) (measurableSet_singleton e))
  have hfg_meas : Measurable (fun ω : ℝ × (Option (Fin m) → ℝ) =>
      f ω.1 * g (bitVec ω.1 ω.2)) :=
    (hf.measurable.comp measurable_fst).mul
      ((measurable_of_fin_bool g).comp measurable_bitVec_prod)
  obtain ⟨Cf, hCf⟩ :=
    (isCompact_Icc.image_of_continuousOn (s := Icc (0 : ℝ) 1) hf.continuousOn).isBounded.exists_norm_le
  obtain ⟨Cg, hCg0, hCg⟩ := exists_bound_fin_bool g
  have hCf0 : 0 ≤ max Cf 0 := le_max_right _ _
  have hind_int : Integrable (A.indicator fun ω => f ω.1 * g (bitVec ω.1 ω.2)) P_base := by
    refine Integrable.of_bound (hfg_meas.indicator hA_meas).aestronglyMeasurable
      (max Cf 0 * Cg) ?_
    filter_upwards [ae_fst_mem_Icc (m := m)] with ω hω
    by_cases hmem : ω ∈ A
    · rw [indicator_of_mem hmem, norm_mul]
      have hfω : ‖f ω.1‖ ≤ max Cf 0 := (hCf _ ⟨ω.1, hω, rfl⟩).trans (le_max_left _ _)
      exact mul_le_mul hfω (hCg _) (norm_nonneg _) hCf0
    · rw [indicator_of_notMem hmem, norm_zero]
      exact mul_nonneg hCf0 hCg0
  rw [← integral_indicator hA_meas, integral_prod _ hind_int]
  have hinner : ∀ θ ∈ Icc (0 : ℝ) 1,
      (∫ u, A.indicator (fun ω => f ω.1 * g (bitVec ω.1 ω.2)) (θ, u) ∂P_pi) =
        {θ : ℝ | keyClassOfKey θ = c}.indicator
          (fun θ => f θ * pBit θ e * (∫ b, g b ∂condMeas B θ e)) θ := by
    intro θ hθ
    by_cases hc : θ ∈ {θ : ℝ | keyClassOfKey θ = c}
    · rw [indicator_of_mem hc]
      have hslice : (fun u => A.indicator (fun ω => f ω.1 * g (bitVec ω.1 ω.2)) (θ, u)) =
          fun u => f θ * {u : Option (Fin m) → ℝ | decide (u B < θ) = e}.indicator
            (fun u => g (bitVec θ u)) u := by
        ext u
        by_cases he : u ∈ {u : Option (Fin m) → ℝ | decide (u B < θ) = e}
        · rw [indicator_of_mem (show (θ, u) ∈ A from ⟨hc, he⟩), indicator_of_mem he]
        · rw [indicator_of_notMem (show (θ, u) ∉ A from fun h => he h.2),
              indicator_of_notMem he, mul_zero]
      rw [hslice, integral_const_mul, integral_pi_indicator_bitVec B hθ e g, mul_assoc]
    · rw [indicator_of_notMem hc]
      have hslice : (fun u => A.indicator (fun ω => f ω.1 * g (bitVec ω.1 ω.2)) (θ, u)) =
          fun _ => 0 := by
        ext u; exact indicator_of_notMem (fun h : (θ, u) ∈ A => hc h.1) _
      rw [hslice, integral_zero]
  change (∫ θ in Icc (0 : ℝ) 1,
      (∫ u, A.indicator (fun ω => f ω.1 * g (bitVec ω.1 ω.2)) (θ, u) ∂P_pi)) = _
  rw [setIntegral_congr_fun measurableSet_Icc hinner,
      setIntegral_indicator (show MeasurableSet {θ : ℝ | keyClassOfKey θ = c} from
        measurable_keyClassOfKey (measurableSet_singleton c)),
      Icc_inter_keyClass_eq c]

private lemma integral_cond_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Set Ω) (F : Ω → ℝ) :
    (∫ ω, F ω ∂ProbabilityTheory.cond P s) = (∫ ω in s, F ω ∂P) / P.real s := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← measureReal_def, div_eq_inv_mul]

private lemma prove_part2d
    (h_tail : S_clm_b2_tail_bounds)
    (M t₁ a_hat : ℝ) (hM0 : 0 ≤ M) (hM1 : M < 1)
    (ht1_M : t₁ ≤ M) (ha0 : 0 ≤ a_hat)
    (ha_pos : 0 < a_hat → a_hat ≤ 1 - M / (1 - t₁) ∧ a_hat ≤ 1 / 2) :
    ∀ (t : ℝ), 0 ≤ t → t ≤ t₁ →
      ∀ (m : ℕ) (d : Fin m → ℝ),
        (∀ j : Fin m, 0 ≤ d j) →
        (∀ j : Fin m, d j ≤ M) →
        (∑ j : Fin m, d j = 1 - t) →
        ∀ (B : Option (Fin m)),
          let W : ℝ := 1 - t
          let d_B : ℝ := match B with | some j => d j | none => 0
          let μ : ℝ := d_B / W
          let P_base : Measure (ℝ × (Option (Fin m) → ℝ)) :=
            (volume.restrict (Icc (0 : ℝ) 1)).prod
              (Measure.pi (fun _ : Option (Fin m) => volume.restrict (Icc (0 : ℝ) 1)))
          let x : (ℝ × (Option (Fin m) → ℝ)) → ℝ := fun ω =>
            ∑ j : Fin m, if ω.2 (some j) < ω.1 then d j else 0
          let z_rv : (ℝ × (Option (Fin m) → ℝ)) → ℝ := fun ω => x ω / W
          let τ_rv : (ℝ × (Option (Fin m) → ℝ)) → Fin 4 := fun ω => keyClassOfKey ω.1
          let bit_rv : (ℝ × (Option (Fin m) → ℝ)) → Bool := fun ω =>
            match B with
            | some j => decide (ω.2 (some j) < ω.1)
            | none => decide (ω.2 none < ω.1)
          μ ∈ Icc (0 : ℝ) (min 1 (M / (1 - t₁))) ∧
          (∀ (c : Fin 4) (e : Bool),
            let P_ce := ProbabilityTheory.cond P_base {ω | τ_rv ω = c ∧ bit_rv ω = e}
            let eb : ℝ := if e then 1 else 0
            P_base.real {ω | τ_rv ω = c ∧ bit_rv ω = e} = classBitProb c e ∧
            (∫ ω, ω.1 ∂P_ce) = condThetaMean c e ∧
            (∫ ω, (ω.1) ^ 2 ∂P_ce) = condThetaSqMean c e ∧
            (∫ ω, z_rv ω ∂P_ce) = (1 - μ) * condThetaMean c e + μ * eb ∧
            (∫ ω, tailBoundL a_hat μ ω.1 e ∂P_ce) = avgTailBoundL a_hat μ c e ∧
            (∫ ω, tailBoundD a_hat μ ω.1 e ∂P_ce) = avgTailBoundD a_hat μ c e ∧
            (∀ h : ℝ → ℝ, ConvexOn ℝ (Icc (0 : ℝ) 1) h → ContinuousOn h (Icc (0 : ℝ) 1) →
              h ((1 - μ) * condThetaMean c e + μ * eb) ≤ ∫ ω, h (z_rv ω) ∂P_ce)) ∧
          (∀ (h : Fin 4 → Bool → ℝ → ℝ) (α β : Fin 4 → Bool → ℝ),
            (∀ c e, ConvexOn ℝ (Icc (0 : ℝ) 1) (h c e) ∧
              ContinuousOn (h c e) (Icc (0 : ℝ) 1) ∧
              0 ≤ α c e ∧ 0 ≤ β c e) →
            muObjective h α β a_hat μ ≤
              ∫ ω, (h (τ_rv ω) (bit_rv ω) (z_rv ω) -
                α (τ_rv ω) (bit_rv ω) * tailL a_hat (z_rv ω) -
                β (τ_rv ω) (bit_rv ω) * tailD a_hat (z_rv ω)) ∂P_base) := by
  haveI : IsProbabilityMeasure unitMeas := isProb_unitMeas
  intro t ht0 htt1 m d hd0 hdM hdsum B
  intro W d_B μ P_base x z_rv τ_rv bit_rv
  have h1t1 : 0 < 1 - t₁ := by linarith
  have ht1 : t < 1 := by linarith
  have hW : 0 < W := sub_pos.mpr ht1
  have hW_ge : 1 - t₁ ≤ W := by dsimp [W]; linarith
  have hM_div : M / (1 - t) ≤ M / (1 - t₁) :=
    div_le_div_of_nonneg_left hM0 h1t1 hW_ge
  have ha_pos_t : 0 < a_hat → a_hat ≤ 1 - M / (1 - t) ∧ a_hat ≤ 1 / 2 := fun ha =>
    ⟨(ha_pos ha).1.trans (by linarith), (ha_pos ha).2⟩
  have hμ_mem : μ ∈ Icc (0 : ℝ) (min 1 (M / (1 - t₁))) := by
    have hdB0 : 0 ≤ d_B := by cases B with | none => exact le_rfl | some j => exact hd0 j
    have hdBW : d_B ≤ W := by
      cases B with
      | none => exact hW.le
      | some j =>
        dsimp [d_B, W]
        rw [← hdsum]
        exact Finset.single_le_sum (fun k _ => hd0 k) (Finset.mem_univ j)
    have hdBM : d_B ≤ M := by cases B with | none => exact hM0 | some j => exact hdM j
    refine ⟨div_nonneg hdB0 hW.le, le_min (div_le_one_of_le₀ hdBW hW.le) ?_⟩
    exact (div_le_div_of_nonneg_right hdBM hW.le).trans hM_div
  have hbit_eq : ∀ ω, bit_rv ω = decide (ω.2 B < ω.1) := by
    intro ω; cases B <;> rfl
  let A : Fin 4 → Bool → Set (ℝ × (Option (Fin m) → ℝ)) :=
    fun c e => {ω | keyClassOfKey ω.1 = c ∧ decide (ω.2 B < ω.1) = e}
  have hA_eq : ∀ c e, {ω | τ_rv ω = c ∧ bit_rv ω = e} = A c e := by
    intro c e; ext ω; simp [A, τ_rv, hbit_eq]
  have hA_meas : ∀ c e, MeasurableSet (A c e) := fun c e =>
    ((measurable_keyClassOfKey.comp measurable_fst) (measurableSet_singleton c)).inter
      ((measurable_decide_lt_prod B) (measurableSet_singleton e))
  have hP_eq : P_base = unitMeas.prod (Measure.pi (fun _ : Option (Fin m) => unitMeas)) := rfl
  haveI : IsProbabilityMeasure P_base := by rw [hP_eq]; infer_instance
  let zBool : (Fin m → Bool) → ℝ := fun b => (∑ j : Fin m, if b j then d j else 0) / W
  have hz_eq : ∀ ω, z_rv ω = zBool (bitVec ω.1 ω.2) := by
    intro ω
    simp only [z_rv, x, zBool, bitVec, decide_eq_true_eq]
  have hz_mem : ∀ ω, z_rv ω ∈ Icc (0 : ℝ) 1 := by
    intro ω
    refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hd0 j; exact le_rfl])
      hW.le, div_le_one_of_le₀ ?_ hW.le⟩
    calc x ω ≤ ∑ j : Fin m, d j := Finset.sum_le_sum fun j _ => by
          split_ifs <;> [exact le_rfl; exact hd0 j]
      _ = W := hdsum
  have hz_meas : Measurable z_rv := by
    rw [show z_rv = zBool ∘ (fun ω => bitVec ω.1 ω.2) from funext hz_eq]
    exact (measurable_of_fin_bool zBool).comp measurable_bitVec_prod
  have hpow_int : ∀ (k : ℕ) (c : Fin 4) (e : Bool),
      (∫ ω in A c e, ω.1 ^ k ∂P_base) = classBitIntegral k c e := by
    intro k c e
    have h := setIntegral_base_eq B c e (fun θ => θ ^ k) (continuous_pow k) (fun _ => 1)
    dsimp only at h
    simp only [mul_one] at h
    rw [hP_eq, h]
    have hcongr : EqOn (fun θ => θ ^ k * pBit θ e * ∫ _, (1 : ℝ) ∂condMeas B θ e)
        (fun θ => θ ^ (k + if e then 1 else 0) * (1 - θ) ^ (if e then 0 else 1)) (keyBin c) := by
      intro θ hθ
      have hθI := keyBin_subset_Icc c hθ
      haveI : ∀ j, IsProbabilityMeasure (condFactor B θ e j) := isProb_condFactor B hθI e
      haveI : IsProbabilityMeasure (condMeas B θ e) := by unfold condMeas; infer_instance
      simp only [integral_const, probReal_univ, one_smul, mul_one, pow_mul_pBit]
    rw [setIntegral_congr_fun (keyBin_measurableSet c) hcongr, setIntegral_keyBin_eq]
    rfl
  have hA_prob : ∀ c e, P_base.real (A c e) = classBitProb c e := by
    intro c e
    have h0 := hpow_int 0 c e
    simpa [classBitProb, setIntegral_const, smul_eq_mul] using h0
  have hA_ne : ∀ c e, P_base (A c e) ≠ 0 := by
    intro c e hzero
    have hp := hA_prob c e
    rw [measureReal_def, hzero, ENNReal.toReal_zero] at hp
    linarith [classBitProb_pos c e]
  have hcond_pow_int : ∀ (k : ℕ) (c : Fin 4) (e : Bool),
      Integrable (fun ω : ℝ × (Option (Fin m) → ℝ) => ω.1 ^ k)
        (ProbabilityTheory.cond P_base (A c e)) := by
    intro k c e
    haveI : IsProbabilityMeasure (ProbabilityTheory.cond P_base (A c e)) :=
      ProbabilityTheory.cond_isProbabilityMeasure (hA_ne c e)
    have hae : ∀ᵐ ω ∂ProbabilityTheory.cond P_base (A c e), ω.1 ∈ Icc (0 : ℝ) 1 :=
      (ProbabilityTheory.cond_absolutelyContinuous (μ := P_base) (s := A c e))
        (ae_fst_mem_Icc (m := m))
    refine Integrable.of_bound ((continuous_pow k).measurable.comp measurable_fst).aestronglyMeasurable
      1 ?_
    filter_upwards [hae] with ω hω
    rw [Real.norm_of_nonneg (pow_nonneg hω.1 k)]
    exact pow_le_one₀ hω.1 hω.2
  have hce_all : ∀ (c : Fin 4) (e : Bool),
      let P_ce := ProbabilityTheory.cond P_base (A c e)
      let eb : ℝ := if e then 1 else 0
      P_base.real (A c e) = classBitProb c e ∧
      (∫ ω, ω.1 ∂P_ce) = condThetaMean c e ∧
      (∫ ω, (ω.1) ^ 2 ∂P_ce) = condThetaSqMean c e ∧
      (∫ ω, z_rv ω ∂P_ce) = (1 - μ) * condThetaMean c e + μ * eb ∧
      (∫ ω, tailBoundL a_hat μ ω.1 e ∂P_ce) = avgTailBoundL a_hat μ c e ∧
      (∫ ω, tailBoundD a_hat μ ω.1 e ∂P_ce) = avgTailBoundD a_hat μ c e ∧
      (∀ h : ℝ → ℝ, ConvexOn ℝ (Icc (0 : ℝ) 1) h → ContinuousOn h (Icc (0 : ℝ) 1) →
        h ((1 - μ) * condThetaMean c e + μ * eb) ≤ ∫ ω, h (z_rv ω) ∂P_ce) := by
    intro c e
    intro P_ce eb
    haveI : IsProbabilityMeasure P_ce := ProbabilityTheory.cond_isProbabilityMeasure (hA_ne c e)
    have hp_pos : 0 < classBitProb c e := classBitProb_pos c e
    have hm1 : (∫ ω, ω.1 ∂P_ce) = condThetaMean c e := by
      rw [integral_cond_eq, hA_prob]
      have h1 := hpow_int 1 c e
      simpa [condThetaMean] using congrArg (· / classBitProb c e) h1
    have hm2 : (∫ ω, ω.1 ^ 2 ∂P_ce) = condThetaSqMean c e := by
      rw [integral_cond_eq, hA_prob, hpow_int 2 c e, condThetaSqMean]
    have hmz : (∫ ω, z_rv ω ∂P_ce) = (1 - μ) * condThetaMean c e + μ * eb := by
      rw [integral_cond_eq, hA_prob]
      have h := setIntegral_base_eq B c e (fun _ => 1) continuous_const zBool
      dsimp only at h
      simp only [one_mul] at h
      have hset : (∫ ω in A c e, z_rv ω ∂P_base) =
          ∫ θ in keyBin c, pBit θ e * ((1 - μ) * θ + μ * eb) := by
        rw [show (fun ω => z_rv ω) = fun ω => zBool (bitVec ω.1 ω.2) from funext hz_eq,
            hP_eq, h]
        refine setIntegral_congr_fun (keyBin_measurableSet c) fun θ hθ => ?_
        have hθI := keyBin_subset_Icc c hθ
        have htb := (h_tail M t a_hat m d B θ e ht0 ht1 hd0 hdM hdsum ha0 ha_pos_t hθI.1 hθI.2).1
        exact congrArg (pBit θ e * ·) htb
      rw [hset, setIntegral_keyBin_eq]
      have hsplit : (fun θ : ℝ => pBit θ e * ((1 - μ) * θ + μ * eb)) =
          fun θ => (1 - μ) * (θ ^ 1 * pBit θ e) + (μ * eb) * (θ ^ 0 * pBit θ e) := by
        ext θ; ring
      have hi1 : IntervalIntegrable (fun θ => (1 - μ) * (θ ^ 1 * pBit θ e)) volume
          (keyCutPoint c.castSucc) (keyCutPoint c.succ) :=
        (continuous_const.mul ((continuous_pow 1).mul (pBit_continuous e))).intervalIntegrable _ _
      have hi0 : IntervalIntegrable (fun θ => (μ * eb) * (θ ^ 0 * pBit θ e)) volume
          (keyCutPoint c.castSucc) (keyCutPoint c.succ) :=
        (continuous_const.mul ((continuous_pow 0).mul (pBit_continuous e))).intervalIntegrable _ _
      rw [hsplit, intervalIntegral.integral_add hi1 hi0,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp_rw [pow_mul_pBit]
      change ((1 - μ) * classBitIntegral 1 c e + μ * eb * classBitIntegral 0 c e) /
          classBitProb c e = _
      unfold condThetaMean classBitProb at *
      field_simp [hp_pos.ne']
    have hi1 : Integrable (fun ω : ℝ × (Option (Fin m) → ℝ) => ω.1) P_ce := by
      simpa using hcond_pow_int 1 c e
    have hi2 : Integrable (fun ω : ℝ × (Option (Fin m) → ℝ) => ω.1 ^ 2) P_ce :=
      hcond_pow_int 2 c e
    have hL : (∫ ω, tailBoundL a_hat μ ω.1 e ∂P_ce) = avgTailBoundL a_hat μ c e := by
      set r := min a_hat μ
      set ce : ℝ := if e then 0 else 1
      have hexp : (fun ω : ℝ × (Option (Fin m) → ℝ) => tailBoundL a_hat μ ω.1 e) =
          fun ω => ((a_hat - r) + r * ce) +
            ((-2 * (a_hat - r) - r * ce) * ω.1 + (a_hat - r) * ω.1 ^ 2) := by
        ext ω; dsimp [tailBoundL, r, ce]; ring
      have hi12 : Integrable (fun ω : ℝ × (Option (Fin m) → ℝ) =>
          (-2 * (a_hat - r) - r * ce) * ω.1 + (a_hat - r) * ω.1 ^ 2) P_ce :=
        (hi1.const_mul _).add (hi2.const_mul _)
      rw [hexp,
          integral_add (integrable_const _) hi12,
          integral_add (hi1.const_mul _) (hi2.const_mul _),
          integral_const, probReal_univ, one_smul,
          integral_const_mul, integral_const_mul, hm1, hm2]
      dsimp [avgTailBoundL, r, ce]
      ring
    have hD : (∫ ω, tailBoundD a_hat μ ω.1 e ∂P_ce) = avgTailBoundD a_hat μ c e := by
      set r := min a_hat μ
      set ce : ℝ := if e then 1 else 0
      have hexp : (fun ω : ℝ × (Option (Fin m) → ℝ) => tailBoundD a_hat μ ω.1 e) =
          fun ω => (a_hat - r) * ω.1 ^ 2 + (r * ce) * ω.1 := by
        ext ω; dsimp [tailBoundD, r, ce]
      rw [hexp, integral_add (hi2.const_mul _) (hi1.const_mul _),
          integral_const_mul, integral_const_mul, hm1, hm2]
      dsimp [avgTailBoundD, r, ce]
    have hjen : ∀ h : ℝ → ℝ, ConvexOn ℝ (Icc (0 : ℝ) 1) h → ContinuousOn h (Icc (0 : ℝ) 1) →
        h ((1 - μ) * condThetaMean c e + μ * eb) ≤ ∫ ω, h (z_rv ω) ∂P_ce := by
      intro h hh_conv hh_cont
      rw [← hmz]
      have hz_int : Integrable z_rv P_ce :=
        Integrable.of_bound hz_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (hz_mem ω).1]; exact (hz_mem ω).2)
      have hcomp_meas : Measurable (h ∘ z_rv) :=
        (continuousOn_iff_continuous_restrict.mp hh_cont).measurable.comp
          (hz_meas.subtype_mk (h := hz_mem))
      obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hh_cont).isBounded.exists_norm_le
      have hhz_int : Integrable (h ∘ z_rv) P_ce :=
        Integrable.of_bound hcomp_meas.aestronglyMeasurable C
          (ae_of_all _ fun ω => hC _ ⟨z_rv ω, hz_mem ω, rfl⟩)
      exact hh_conv.map_integral_le hh_cont isClosed_Icc (ae_of_all _ hz_mem) hz_int hhz_int
    exact ⟨hA_prob c e, hm1, hm2, hmz, hL, hD, hjen⟩
  refine ⟨hμ_mem, fun c e => by simpa only [hA_eq c e] using hce_all c e, ?_⟩
  intro h α β hh
  have htail_le : ∀ (c : Fin 4) (e : Bool) (g : (Fin m → Bool) → ℝ) (U : ℝ → ℝ),
      Continuous U →
      (∀ θ ∈ Icc (0 : ℝ) 1, (∫ b, g b ∂condMeas B θ e) ≤ U θ) →
      (∫ ω in A c e, g (bitVec ω.1 ω.2) ∂P_base) ≤
        classBitProb c e * ∫ ω, U ω.1 ∂ProbabilityTheory.cond P_base (A c e) := by
    intro c e g U hU_cont hU_le
    have hg_eq := setIntegral_base_eq B c e (fun _ => 1) continuous_const g
    have hU_eq := setIntegral_base_eq B c e U hU_cont (fun _ => 1)
    dsimp only at hg_eq hU_eq
    simp only [one_mul, mul_one] at hg_eq hU_eq
    have hU_rhs : (∫ ω in A c e, U ω.1 ∂P_base) = ∫ θ in keyBin c, U θ * pBit θ e := by
      rw [hP_eq, hU_eq]
      refine setIntegral_congr_fun (keyBin_measurableSet c) fun θ hθ => ?_
      have hθI := keyBin_subset_Icc c hθ
      haveI : ∀ j, IsProbabilityMeasure (condFactor B θ e j) := isProb_condFactor B hθI e
      haveI : IsProbabilityMeasure (condMeas B θ e) := by unfold condMeas; infer_instance
      simp [integral_const, probReal_univ]
    let gPoly : ℝ → ℝ := fun θ =>
      pBit θ e * ∑ b₀ : Fin m → Bool, (∏ j : Fin m, condFactorReal B θ e j (b₀ j)) * g b₀
    have hgPoly_cont : Continuous gPoly :=
      (pBit_continuous e).mul (continuous_finset_sum _ fun b₀ _ =>
        (continuous_finset_prod _ fun j _ => condFactorReal_continuous B e j (b₀ j)).mul
          continuous_const)
    have hIcc_cpt : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
    have hgPoly_int : IntegrableOn gPoly (keyBin c) volume :=
      (hgPoly_cont.continuousOn.integrableOn_compact hIcc_cpt).mono_set
        (keyBin_subset_Icc c)
    have hUp_int : IntegrableOn (fun θ => U θ * pBit θ e) (keyBin c) volume :=
      ((hU_cont.mul (pBit_continuous e)).continuousOn.integrableOn_compact
        hIcc_cpt).mono_set (keyBin_subset_Icc c)
    have hg_lhs : (∫ ω in A c e, g (bitVec ω.1 ω.2) ∂P_base) = ∫ θ in keyBin c, gPoly θ := by
      rw [hP_eq, hg_eq]
      refine setIntegral_congr_fun (keyBin_measurableSet c) fun θ hθ => ?_
      dsimp [gPoly]
      rw [integral_condMeas_eq B (keyBin_subset_Icc c hθ) e g]
    have hmono : (∫ θ in keyBin c, gPoly θ) ≤ ∫ θ in keyBin c, U θ * pBit θ e := by
      refine setIntegral_mono_on hgPoly_int hUp_int (keyBin_measurableSet c) fun θ hθ => ?_
      have hθI := keyBin_subset_Icc c hθ
      dsimp [gPoly]
      rw [← integral_condMeas_eq B hθI e g, mul_comm (U θ)]
      exact mul_le_mul_of_nonneg_left (hU_le θ hθI) (pBit_nonneg hθI e)
    rw [hg_lhs, integral_cond_eq, hA_prob, mul_div_cancel₀ _ (classBitProb_pos c e).ne', hU_rhs]
    exact hmono
  let Fce : Fin 4 → Bool → (ℝ × (Option (Fin m) → ℝ)) → ℝ := fun c e ω =>
    h c e (z_rv ω) - α c e * tailL a_hat (z_rv ω) - β c e * tailD a_hat (z_rv ω)
  have hint_comp : ∀ (φ : ℝ → ℝ), ContinuousOn φ (Icc (0 : ℝ) 1) →
      Integrable (fun ω => φ (z_rv ω)) P_base := by
    intro φ hφ
    have hcm : Measurable (φ ∘ z_rv) :=
      (continuousOn_iff_continuous_restrict.mp hφ).measurable.comp
        (hz_meas.subtype_mk (h := hz_mem))
    obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hφ).isBounded.exists_norm_le
    exact Integrable.of_bound hcm.aestronglyMeasurable C
      (ae_of_all _ fun ω => hC _ ⟨z_rv ω, hz_mem ω, rfl⟩)
  have htailL_cont : Continuous (tailL a_hat) := by unfold tailL; fun_prop
  have htailD_cont : Continuous (tailD a_hat) := by unfold tailD; fun_prop
  have hL_int : Integrable (fun ω => tailL a_hat (z_rv ω)) P_base :=
    hint_comp _ htailL_cont.continuousOn
  have hD_int : Integrable (fun ω => tailD a_hat (z_rv ω)) P_base :=
    hint_comp _ htailD_cont.continuousOn
  have hFce_int : ∀ c e, Integrable (Fce c e) P_base := fun c e =>
    ((hint_comp _ (hh c e).2.1).sub (hL_int.const_mul _)).sub (hD_int.const_mul _)
  have hpart : (fun ω => h (τ_rv ω) (bit_rv ω) (z_rv ω) -
        α (τ_rv ω) (bit_rv ω) * tailL a_hat (z_rv ω) -
        β (τ_rv ω) (bit_rv ω) * tailD a_hat (z_rv ω)) =
      fun ω => ∑ c : Fin 4,
        ((A c false).indicator (Fce c false) ω + (A c true).indicator (Fce c true) ω) := by
    ext ω
    rw [Finset.sum_eq_single (τ_rv ω)]
    · cases hb : bit_rv ω
      · have hmem : ω ∈ A (τ_rv ω) false := ⟨rfl, (hbit_eq ω).symm.trans hb⟩
        have hnmem : ω ∉ A (τ_rv ω) true := fun hm => by
          have := hm.2; rw [← hbit_eq ω, hb] at this; cases this
        rw [indicator_of_mem hmem, indicator_of_notMem hnmem, add_zero]
      · have hmem : ω ∈ A (τ_rv ω) true := ⟨rfl, (hbit_eq ω).symm.trans hb⟩
        have hnmem : ω ∉ A (τ_rv ω) false := fun hm => by
          have := hm.2; rw [← hbit_eq ω, hb] at this; cases this
        rw [indicator_of_notMem hnmem, indicator_of_mem hmem, zero_add]
    · intro c _ hne
      rw [indicator_of_notMem (fun hm => hne hm.1.symm),
          indicator_of_notMem (fun hm => hne hm.1.symm), add_zero]
    · intro hc; exact (hc (Finset.mem_univ _)).elim
  have hterm : ∀ (c : Fin 4) (e : Bool),
      classBitProb c e *
        (h c e ((1 - μ) * condThetaMean c e + μ * (if e then 1 else 0)) -
          α c e * avgTailBoundL a_hat μ c e -
          β c e * avgTailBoundD a_hat μ c e) ≤
        ∫ ω in A c e, Fce c e ω ∂P_base := by
    intro c e
    obtain ⟨hh_conv, hh_cont, hα, hβ⟩ := hh c e
    obtain ⟨_, _, _, _, hL_avg, hD_avg, hjen⟩ := hce_all c e
    have hp_pos := classBitProb_pos c e
    have hh_on : IntegrableOn (fun ω => h c e (z_rv ω)) (A c e) P_base :=
      (hint_comp _ hh_cont).integrableOn
    have hL_on : IntegrableOn (fun ω => α c e * tailL a_hat (z_rv ω)) (A c e) P_base :=
      (hL_int.const_mul _).integrableOn
    have hD_on : IntegrableOn (fun ω => β c e * tailD a_hat (z_rv ω)) (A c e) P_base :=
      (hD_int.const_mul _).integrableOn
    have hsplit : (∫ ω in A c e, Fce c e ω ∂P_base) =
        (∫ ω in A c e, h c e (z_rv ω) ∂P_base) -
        α c e * (∫ ω in A c e, tailL a_hat (z_rv ω) ∂P_base) -
        β c e * (∫ ω in A c e, tailD a_hat (z_rv ω) ∂P_base) := by
      have hhL_on : IntegrableOn
          (fun ω => h c e (z_rv ω) - α c e * tailL a_hat (z_rv ω)) (A c e) P_base :=
        hh_on.sub hL_on
      dsimp [Fce]
      rw [integral_sub hhL_on hD_on, integral_sub hh_on hL_on,
          integral_const_mul, integral_const_mul]
    have hh_ge : classBitProb c e *
          h c e ((1 - μ) * condThetaMean c e + μ * (if e then 1 else 0)) ≤
        ∫ ω in A c e, h c e (z_rv ω) ∂P_base := by
      have hj := hjen (h c e) hh_conv hh_cont
      rw [integral_cond_eq, hA_prob, le_div_iff₀ hp_pos, mul_comm] at hj
      exact hj
    have hL_le : (∫ ω in A c e, tailL a_hat (z_rv ω) ∂P_base) ≤
        classBitProb c e * avgTailBoundL a_hat μ c e := by
      have hU_cont : Continuous (fun θ => tailBoundL a_hat μ θ e) := by
        unfold tailBoundL; fun_prop
      have hle := htail_le c e (fun b => tailL a_hat (zBool b))
        (fun θ => tailBoundL a_hat μ θ e) hU_cont fun θ hθ => by
          have htb := (h_tail M t a_hat m d B θ e ht0 ht1 hd0 hdM hdsum ha0 ha_pos_t hθ.1 hθ.2).2.1
          refine htb.trans_eq ?_
          have hB_cases : B = none ∨ ∃ j, B = some j :=
            Option.rec (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) B
          dsimp only [tailBoundL, μ, d_B, W]
          cases e <;> rcases hB_cases with hB | ⟨j, hB⟩ <;> simp [hB]
      rw [hL_avg] at hle
      simpa only [hz_eq] using hle
    have hD_le : (∫ ω in A c e, tailD a_hat (z_rv ω) ∂P_base) ≤
        classBitProb c e * avgTailBoundD a_hat μ c e := by
      have hU_cont : Continuous (fun θ => tailBoundD a_hat μ θ e) := by
        unfold tailBoundD; fun_prop
      have hle := htail_le c e (fun b => tailD a_hat (zBool b))
        (fun θ => tailBoundD a_hat μ θ e) hU_cont fun θ hθ => by
          have htb := (h_tail M t a_hat m d B θ e ht0 ht1 hd0 hdM hdsum ha0 ha_pos_t hθ.1 hθ.2).2.2
          refine htb.trans_eq ?_
          have hB_cases : B = none ∨ ∃ j, B = some j :=
            Option.rec (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) B
          dsimp only [tailBoundD, μ, d_B, W]
          cases e <;> rcases hB_cases with hB | ⟨j, hB⟩ <;> simp [hB]
      rw [hD_avg] at hle
      simpa only [hz_eq] using hle
    rw [hsplit]
    nlinarith
  rw [hpart, integral_finset_sum]
  · unfold muObjective
    refine Finset.sum_le_sum fun c _ => ?_
    rw [integral_add ((hFce_int c false).indicator (hA_meas c false))
          ((hFce_int c true).indicator (hA_meas c true)),
        integral_indicator (hA_meas c false), integral_indicator (hA_meas c true)]
    have hf := hterm c false
    have ht := hterm c true
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, mul_one] at hf ht
    linarith
  · intro c _
    exact ((hFce_int c false).indicator (hA_meas c false)).add
      ((hFce_int c true).indicator (hA_meas c true))

/-! ### 5. Part (3) & (4): Piecewise linearity, convexity, and affine tests -/

private def IsPWLWith (S : Finset ℝ) (A B : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc A B) ∧
    ∀ u v : ℝ, A ≤ u → u ≤ v → v ≤ B → (∀ s ∈ S, s ∉ Ioo u v) →
      ∃ a b : ℝ, ∀ x ∈ Icc u v, f x = a * x + b

private lemma isPWLWith_affine (A B a b : ℝ) :
    IsPWLWith ∅ A B (fun x => a * x + b) :=
  ⟨(by fun_prop : Continuous (fun x => a * x + b)).continuousOn,
    fun _ _ _ _ _ _ => ⟨a, b, fun _ _ => rfl⟩⟩

private lemma IsPWLWith.const_mul {S : Finset ℝ} {A B : ℝ} {f : ℝ → ℝ}
    (hf : IsPWLWith S A B f) (c : ℝ) : IsPWLWith S A B (fun x => c * f x) := by
  refine ⟨continuousOn_const.mul hf.1, fun u v hu huv hv hS => ?_⟩
  obtain ⟨a, b, hab⟩ := hf.2 u v hu huv hv hS
  exact ⟨c * a, c * b, fun x hx => by dsimp only; rw [hab x hx]; ring⟩

private lemma IsPWLWith.add {S₁ S₂ : Finset ℝ} {A B : ℝ} {f g : ℝ → ℝ}
    (hf : IsPWLWith S₁ A B f) (hg : IsPWLWith S₂ A B g) :
    IsPWLWith (S₁ ∪ S₂) A B (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun u v hu huv hv hS => ?_⟩
  obtain ⟨a₁, b₁, h1⟩ := hf.2 u v hu huv hv fun s hs => hS s (Finset.mem_union_left _ hs)
  obtain ⟨a₂, b₂, h2⟩ := hg.2 u v hu huv hv fun s hs => hS s (Finset.mem_union_right _ hs)
  exact ⟨a₁ + a₂, b₁ + b₂, fun x hx => by dsimp only; rw [h1 x hx, h2 x hx]; ring⟩

private lemma IsPWLWith.sub {S₁ S₂ : Finset ℝ} {A B : ℝ} {f g : ℝ → ℝ}
    (hf : IsPWLWith S₁ A B f) (hg : IsPWLWith S₂ A B g) :
    IsPWLWith (S₁ ∪ S₂) A B (fun x => f x - g x) := by
  refine ⟨hf.1.sub hg.1, fun u v hu huv hv hS => ?_⟩
  obtain ⟨a₁, b₁, h1⟩ := hf.2 u v hu huv hv fun s hs => hS s (Finset.mem_union_left _ hs)
  obtain ⟨a₂, b₂, h2⟩ := hg.2 u v hu huv hv fun s hs => hS s (Finset.mem_union_right _ hs)
  exact ⟨a₁ - a₂, b₁ - b₂, fun x hx => by dsimp only; rw [h1 x hx, h2 x hx]; ring⟩

private lemma IsPWLWith.congr {S : Finset ℝ} {A B : ℝ} {f g : ℝ → ℝ}
    (hf : IsPWLWith S A B f) (heq : EqOn f g (Icc A B)) : IsPWLWith S A B g := by
  refine ⟨hf.1.congr heq.symm, fun u v hu huv hv hS => ?_⟩
  obtain ⟨a, b, hab⟩ := hf.2 u v hu huv hv hS
  exact ⟨a, b, fun x hx => (heq ⟨hu.trans hx.1, hx.2.trans hv⟩).symm.trans (hab x hx)⟩

private lemma exists_isPWLWith_sup'_affine {ι : Type*} [DecidableEq ι]
    (V : Finset ι) (hV : V.Nonempty) (a b : ι → ℝ) (A B : ℝ) :
    ∃ S : Finset ℝ, IsPWLWith S A B (fun x => V.sup' hV (fun p => a p * x + b p)) := by
  classical
  let S : Finset ℝ :=
    ((V ×ˢ V).filter fun pq => a pq.1 ≠ a pq.2).image
      (fun pq => (b pq.2 - b pq.1) / (a pq.1 - a pq.2))
  refine ⟨S, (continuous_sup' V hV _ fun p _ => by fun_prop).continuousOn, ?_⟩
  intro u v _ huv _ hS
  rcases eq_or_lt_of_le huv with rfl | hlt
  · refine ⟨0, V.sup' hV (fun p => a p * u + b p), fun x hx => ?_⟩
    have hxu : x = u := le_antisymm hx.2 hx.1
    simp [hxu]
  · let mid : ℝ := (u + v) / 2
    have hmid_u : u < mid := by dsimp [mid]; linarith
    have hmid_v : mid < v := by dsimp [mid]; linarith
    obtain ⟨p₀, hp₀V, hp₀_max⟩ :=
      Finset.exists_max_image V (fun p => a p * mid + b p) hV
    refine ⟨a p₀, b p₀, fun x hx => ?_⟩
    refine le_antisymm (Finset.sup'_le hV _ fun q hqV => ?_)
      (Finset.le_sup' (fun p => a p * x + b p) hp₀V)
    have hqm : a q * mid + b q ≤ a p₀ * mid + b p₀ := hp₀_max q hqV
    by_cases ha : a p₀ = a q
    · rw [ha] at hqm ⊢; linarith
    · let xs : ℝ := (b q - b p₀) / (a p₀ - a q)
      have hxs_mem : xs ∈ S :=
        Finset.mem_image.mpr ⟨(p₀, q),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₀V, hqV⟩, ha⟩, rfl⟩
      have hxs_not : xs ∉ Ioo u v := hS xs hxs_mem
      have hda : a p₀ - a q ≠ 0 := sub_ne_zero.mpr ha
      have hfac : ∀ t : ℝ, (a p₀ * t + b p₀) - (a q * t + b q) = (a p₀ - a q) * (t - xs) := by
        intro t; dsimp [xs]; field_simp [hda]; ring
      have hfm : 0 ≤ (a p₀ - a q) * (mid - xs) := by linarith [hfac mid]
      have hfx : 0 ≤ (a p₀ - a q) * (x - xs) := by
        by_cases hle : xs ≤ u
        · have h1 : 0 < mid - xs := by linarith
          have h2 : 0 ≤ a p₀ - a q := nonneg_of_mul_nonneg_left hfm h1
          exact mul_nonneg h2 (by linarith [hx.1])
        · have hge : v ≤ xs := by
            by_contra hlt'
            exact hxs_not ⟨lt_of_not_ge hle, lt_of_not_ge hlt'⟩
          have h1 : mid - xs < 0 := by linarith
          have h2 : a p₀ - a q ≤ 0 := nonpos_of_mul_nonneg_left hfm h1
          exact mul_nonneg_of_nonpos_of_nonpos h2 (by linarith [hx.2])
      linarith [hfac x]

private lemma IsPWLWith.to_isPiecewiseLinearOn {S : Finset ℝ} {A B : ℝ} {f : ℝ → ℝ}
    (hf : IsPWLWith S A B f) (hAB : A ≤ B) : IsPiecewiseLinearOn A B f := by
  classical
  let T : Finset ℝ := insert A (insert B (S.filter fun s => A ≤ s ∧ s ≤ B))
  have hAT : A ∈ T := Finset.mem_insert_self A _
  have hBT : B ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self B _)
  have hT_sub : ∀ t ∈ T, A ≤ t ∧ t ≤ B := by
    intro t ht
    simp only [T, Finset.mem_insert, Finset.mem_filter] at ht
    rcases ht with rfl | rfl | ⟨_, h1, h2⟩
    · exact ⟨le_rfl, hAB⟩
    · exact ⟨hAB, le_rfl⟩
    · exact ⟨h1, h2⟩
  have hT_pos : 0 < T.card := Finset.card_pos.mpr ⟨A, hAT⟩
  let n : ℕ := T.card - 1
  have hcard : T.card = n + 1 := by omega
  let e : Fin (n + 1) ↪o ℝ := T.orderEmbOfFin hcard
  have hrange : Set.range e = (T : Set ℝ) := Finset.range_orderEmbOfFin T hcard
  have he0 : e 0 = A := by
    obtain ⟨k, hk⟩ : A ∈ Set.range e := hrange ▸ hAT
    exact le_antisymm (hk ▸ e.monotone (Fin.zero_le k))
      (hT_sub (e 0) (Finset.orderEmbOfFin_mem T hcard 0)).1
  have hen : e ⟨n, Nat.lt_succ_self n⟩ = B := by
    obtain ⟨k, hk⟩ : B ∈ Set.range e := hrange ▸ hBT
    have hkle : k ≤ ⟨n, Nat.lt_succ_self n⟩ := Nat.lt_succ_iff.mp k.isLt
    exact le_antisymm (hT_sub _ (Finset.orderEmbOfFin_mem T hcard _)).2
      (hk ▸ e.monotone hkle)
  refine ⟨hf.1, n, e, e.monotone, he0, hen, fun j => ?_⟩
  have hj0 : A ≤ e j.castSucc := (hT_sub _ (Finset.orderEmbOfFin_mem T hcard _)).1
  have hj1 : e j.succ ≤ B := (hT_sub _ (Finset.orderEmbOfFin_mem T hcard _)).2
  refine hf.2 (e j.castSucc) (e j.succ) hj0 (e.monotone j.castSucc_lt_succ.le) hj1 ?_
  intro s hsS hsIoo
  have hsT : s ∈ T :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨hsS, hj0.trans hsIoo.1.le, hsIoo.2.le.trans hj1⟩))
  obtain ⟨k, hk⟩ : s ∈ Set.range e := hrange ▸ hsT
  have h1 : j.castSucc < k := e.lt_iff_lt.mp (hk.symm ▸ hsIoo.1)
  have h2 : k < j.succ := e.lt_iff_lt.mp (hk.symm ▸ hsIoo.2)
  change j.val < k.val at h1
  change k.val < j.val + 1 at h2
  omega

private lemma mu_arg_mem_Icc (c : Fin 4) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    (1 - μ) * condThetaMean c false ∈ Icc (0 : ℝ) 1 ∧
    (1 - μ) * condThetaMean c true + μ ∈ Icc (0 : ℝ) 1 := by
  have hf := condThetaMean_mem_Icc c false
  have ht := condThetaMean_mem_Icc c true
  exact ⟨⟨by nlinarith [hμ.1, hμ.2, hf.1], by nlinarith [hμ.1, hμ.2, hf.2]⟩,
         ⟨by nlinarith [hμ.1, hμ.2, ht.1], by nlinarith [hμ.1, hμ.2, ht.2]⟩⟩

private lemma prove_part3
    (M t₁ a_hat : ℝ) (hM0 : 0 ≤ M) (hM1 : M < 1)
    (ht1_M : t₁ ≤ M) (ha0 : 0 ≤ a_hat) :
    ∀ (mPos : ℕ), 0 < mPos →
      ∀ (z : Fin (mPos + 1) → ℝ) (Y_tail : Fin 4 → Bool → Fin (mPos + 1) → ℝ)
        (α β : Fin 4 → Bool → ℝ),
        StrictMono z → z 0 = 0 → z ⟨mPos, Nat.lt_succ_self mPos⟩ = 1 →
        (∀ c e, 0 ≤ α c e ∧ 0 ≤ β c e) →
        let h : Fin 4 → Bool → ℝ → ℝ := fun c e => lowerHullOnGrid z (Y_tail c e)
        let G : ℝ → ℝ := muObjective h α β a_hat
        let μ_max : ℝ := min 1 (M / (1 - t₁))
        ConvexOn ℝ (Icc 0 (min a_hat μ_max)) G ∧
        IsPiecewiseLinearOn 0 (min a_hat μ_max) G ∧
        ConvexOn ℝ (Icc (min a_hat μ_max) μ_max) G ∧
        IsPiecewiseLinearOn (min a_hat μ_max) μ_max G ∧
        (∀ (μ₀ μ₁ : ℝ), 0 ≤ μ₀ → μ₀ ≤ μ₁ → μ₁ ≤ μ_max →
          (μ₁ ≤ a_hat ∨ a_hat ≤ μ₀) →
          (∀ (ℓ : Fin 4 → Bool → (ℝ →ᵃ[ℝ] ℝ)),
            (∀ c e, ∀ u ∈ Icc (0 : ℝ) 1, ℓ c e u ≤ h c e u) →
            let Λ : ℝ → ℝ := muObjective (fun c e u => ℓ c e u) α β a_hat
            (∃ L_aff : ℝ →ᵃ[ℝ] ℝ, ∀ μ ∈ Icc μ₀ μ₁, L_aff μ = Λ μ) ∧
            (∀ μ ∈ Icc μ₀ μ₁, Λ μ ≤ G μ) ∧
            (0 ≤ Λ μ₀ → 0 ≤ Λ μ₁ → ∀ μ ∈ Icc μ₀ μ₁, 0 ≤ G μ)) ∧
          (∀ (Λ₁ Λ₂ : ℝ →ᵃ[ℝ] ℝ) (a b c d : ℝ),
            Λ₁ μ₀ = a → Λ₁ μ₁ = b → Λ₂ μ₀ = c → Λ₂ μ₁ = d →
            (∀ μ ∈ Icc μ₀ μ₁, Λ₁ μ ≤ G μ) →
            (∀ μ ∈ Icc μ₀ μ₁, Λ₂ μ ≤ G μ) →
            a < 0 → 0 ≤ b → d < 0 → 0 ≤ c → b * c ≥ a * d →
            ∀ μ ∈ Icc μ₀ μ₁, 0 ≤ G μ)) := by
  intro mPos hmPos z Y_tail α β hz hz0 hzm _ h G μ_max
  have h1t1 : 0 < 1 - t₁ := by linarith
  have hμ_max0 : 0 ≤ μ_max := le_min zero_le_one (div_nonneg hM0 h1t1.le)
  have hμ_max1 : μ_max ≤ 1 := min_le_left _ _
  have hpiece : ∀ (A B r₀ r₁ : ℝ), 0 ≤ A → A ≤ B → B ≤ 1 →
      (∀ μ ∈ Icc A B, min a_hat μ = r₀ * μ + r₁) →
      ConvexOn ℝ (Icc A B) G ∧ IsPiecewiseLinearOn A B G := by
    intro A B r₀ r₁ hA0 hAB hB1 hr
    let H : Fin 4 → Bool → ℝ → ℝ := fun c e => chordHull hmPos z (Y_tail c e) hz
    let tailLin : Fin 4 → Bool → ℝ → ℝ := fun c e μ =>
      let r := r₀ * μ + r₁
      α c e * ((a_hat - r) * (1 - 2 * condThetaMean c e + condThetaSqMean c e) +
        r * (if e then 0 else 1) * (1 - condThetaMean c e)) +
      β c e * ((a_hat - r) * condThetaSqMean c e +
        r * (if e then 1 else 0) * condThetaMean c e)
    let term : Fin 4 → Bool → ℝ → ℝ := fun c e μ =>
      classBitProb c e *
        (H c e ((1 - μ) * condThetaMean c e + μ * (if e then 1 else 0)) - tailLin c e μ)
    let G' : ℝ → ℝ := fun μ => ∑ c : Fin 4, (term c false μ + term c true μ)
    have heq : EqOn G' G (Icc A B) := by
      intro μ hμ
      have hμI : μ ∈ Icc (0 : ℝ) 1 := ⟨hA0.trans hμ.1, hμ.2.trans hB1⟩
      have haf := fun c => (mu_arg_mem_Icc c hμI).1
      have hat := fun c => (mu_arg_mem_Icc c hμI).2
      dsimp [G', G, muObjective, term, tailLin, avgTailBoundL, avgTailBoundD, h, H]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hr μ hμ,
          lowerHullOnGrid_eq_chordHull hmPos z (Y_tail c false) hz hz0 hzm (haf c),
          lowerHullOnGrid_eq_chordHull hmPos z (Y_tail c true) hz hz0 hzm (hat c)]
      simp only [mul_zero, add_zero, mul_one]
      ring
    have htail_aff : ∀ c e, ∃ a b : ℝ, ∀ μ, tailLin c e μ = a * μ + b := by
      intro c e
      let cL1 := 1 - 2 * condThetaMean c e + condThetaSqMean c e
      let cL2 := (if e then (0 : ℝ) else 1) * (1 - condThetaMean c e)
      let cD1 := condThetaSqMean c e
      let cD2 := (if e then (1 : ℝ) else 0) * condThetaMean c e
      refine ⟨(α c e * (cL2 - cL1) + β c e * (cD2 - cD1)) * r₀,
              α c e * ((a_hat - r₁) * cL1 + r₁ * cL2) +
                β c e * ((a_hat - r₁) * cD1 + r₁ * cD2), fun μ => ?_⟩
      dsimp [tailLin, cL1, cL2, cD1, cD2]; ring
    have hterm_conv : ∀ c e, ConvexOn ℝ (Icc A B) (term c e) := by
      intro c e
      obtain ⟨at_, bt_, hta⟩ := htail_aff c e
      let eb : ℝ := if e then 1 else 0
      let θb := condThetaMean c e
      have hH_comp : ConvexOn ℝ (Icc A B) (fun μ => H c e ((1 - μ) * θb + μ * eb)) := by
        refine ⟨convex_Icc A B, fun x _ y _ p q hp hq hpq => ?_⟩
        have hq' : q = 1 - p := eq_sub_of_add_eq' hpq
        have harg : (1 - (p * x + q * y)) * θb + (p * x + q * y) * eb =
            p * ((1 - x) * θb + x * eb) + q * ((1 - y) * θb + y * eb) := by
          rw [hq']; ring
        have hc := (chordHull_convexOn hmPos z (Y_tail c e) hz).2
          (mem_univ ((1 - x) * θb + x * eb)) (mem_univ ((1 - y) * θb + y * eb)) hp hq hpq
        simp only [smul_eq_mul] at hc ⊢
        rwa [harg]
      have hneg_tail : ConvexOn ℝ (Icc A B) (fun μ => -tailLin c e μ) := by
        have hfn : (fun μ => -tailLin c e μ) = fun μ => (-at_) * μ + (-bt_) := by
          ext μ; rw [hta μ]; ring
        rw [hfn]; exact convexOn_affine _ (convex_Icc A B) _ _
      have hsub : ConvexOn ℝ (Icc A B)
          (fun μ => H c e ((1 - μ) * θb + μ * eb) - tailLin c e μ) := by
        simpa [sub_eq_add_neg] using hH_comp.add hneg_tail
      refine (hsub.smul (classBitProb_pos c e).le).congr fun μ _ => ?_
      simp only [smul_eq_mul, term, eb, θb]
    have hG'_conv : ConvexOn ℝ (Icc A B) G' := by
      have hsum : G' = fun μ =>
          (term 0 false μ + term 0 true μ) + (term 1 false μ + term 1 true μ) +
          (term 2 false μ + term 2 true μ) + (term 3 false μ + term 3 true μ) := by
        ext μ; dsimp [G']; rw [Fin.sum_univ_four]
      rw [hsum]
      exact (((hterm_conv 0 false).add (hterm_conv 0 true)).add
        ((hterm_conv 1 false).add (hterm_conv 1 true))).add
        ((hterm_conv 2 false).add (hterm_conv 2 true)) |>.add
        ((hterm_conv 3 false).add (hterm_conv 3 true))
    have hterm_pwl : ∀ c e, ∃ S : Finset ℝ, IsPWLWith S A B (term c e) := by
      intro c e
      let eb : ℝ := if e then 1 else 0
      let θb := condThetaMean c e
      let V := validChords z (Y_tail c e)
      have hV := validChords_nonempty hmPos z (Y_tail c e) hz
      let aP : Fin (mPos + 1) × Fin (mPos + 1) → ℝ := fun p =>
        ((Y_tail c e p.2 - Y_tail c e p.1) / (z p.2 - z p.1)) * (eb - θb)
      let bP : Fin (mPos + 1) × Fin (mPos + 1) → ℝ := fun p =>
        Y_tail c e p.1 + ((Y_tail c e p.2 - Y_tail c e p.1) / (z p.2 - z p.1)) * (θb - z p.1)
      obtain ⟨S, hS⟩ := exists_isPWLWith_sup'_affine V hV aP bP A B
      have hH_eq : EqOn (fun μ => V.sup' hV (fun p => aP p * μ + bP p))
          (fun μ => H c e ((1 - μ) * θb + μ * eb)) (Icc A B) := by
        intro μ _
        dsimp [H, chordHull, V]
        refine Finset.sup'_congr hV rfl fun p _ => ?_
        dsimp [aP, bP, chordLine]; ring
      obtain ⟨at_, bt_, hta⟩ := htail_aff c e
      have htail_pwl : IsPWLWith ∅ A B (tailLin c e) :=
        (isPWLWith_affine A B at_ bt_).congr fun μ _ => (hta μ).symm
      exact ⟨S ∪ ∅, ((hS.congr hH_eq).sub htail_pwl).const_mul (classBitProb c e)⟩
    have hG'_pwl : ∃ S : Finset ℝ, IsPWLWith S A B G' := by
      obtain ⟨S0f, h0f⟩ := hterm_pwl 0 false
      obtain ⟨S0t, h0t⟩ := hterm_pwl 0 true
      obtain ⟨S1f, h1f⟩ := hterm_pwl 1 false
      obtain ⟨S1t, h1t⟩ := hterm_pwl 1 true
      obtain ⟨S2f, h2f⟩ := hterm_pwl 2 false
      obtain ⟨S2t, h2t⟩ := hterm_pwl 2 true
      obtain ⟨S3f, h3f⟩ := hterm_pwl 3 false
      obtain ⟨S3t, h3t⟩ := hterm_pwl 3 true
      refine ⟨_, ((((h0f.add h0t).add (h1f.add h1t)).add (h2f.add h2t)).add
        (h3f.add h3t)).congr fun μ _ => ?_⟩
      dsimp [G']; rw [Fin.sum_univ_four]
    obtain ⟨S, hS⟩ := hG'_pwl
    exact ⟨hG'_conv.congr heq, (hS.congr heq).to_isPiecewiseLinearOn hAB⟩
  have hleft := hpiece 0 (min a_hat μ_max) 1 0 le_rfl (le_min ha0 hμ_max0)
    ((min_le_right _ _).trans hμ_max1) fun μ hμ => by
      rw [min_eq_right (hμ.2.trans (min_le_left _ _))]; ring
  have hright : ConvexOn ℝ (Icc (min a_hat μ_max) μ_max) G ∧
      IsPiecewiseLinearOn (min a_hat μ_max) μ_max G := by
    by_cases hle : a_hat ≤ μ_max
    · exact hpiece (min a_hat μ_max) μ_max 0 a_hat (le_min ha0 hμ_max0)
        (min_le_right _ _) hμ_max1 fun μ hμ => by
          rw [min_eq_left hle] at hμ
          rw [min_eq_left hμ.1]; ring
    · have hlt : μ_max < a_hat := lt_of_not_ge hle
      exact hpiece (min a_hat μ_max) μ_max 0 μ_max (le_min ha0 hμ_max0)
        (min_le_right _ _) hμ_max1 fun μ hμ => by
          rw [min_eq_right hlt.le] at hμ
          have hμeq : μ = μ_max := le_antisymm hμ.2 hμ.1
          rw [hμeq, min_eq_right hlt.le]; ring
  refine ⟨hleft.1, hleft.2, hright.1, hright.2, ?_⟩
  intro μ₀ μ₁ hμ₀ hμ01 hμ₁ hside
  have hμ₁_1 : μ₁ ≤ 1 := hμ₁.trans hμ_max1
  constructor
  · intro ℓ hℓ Λ
    have hr_ex : ∃ r₀ r₁ : ℝ, ∀ μ ∈ Icc μ₀ μ₁, min a_hat μ = r₀ * μ + r₁ := by
      rcases hside with h1 | h2
      · exact ⟨1, 0, fun μ hμ => by rw [min_eq_right (hμ.2.trans h1)]; ring⟩
      · exact ⟨0, a_hat, fun μ hμ => by rw [min_eq_left (h2.trans hμ.1)]; ring⟩
    obtain ⟨r₀, r₁, hr⟩ := hr_ex
    let slopeOf : Fin 4 → Bool → ℝ := fun c e =>
      let eb : ℝ := if e then 1 else 0
      let θb := condThetaMean c e
      let cL1 := 1 - 2 * θb + condThetaSqMean c e
      let cL2 := (if e then (0 : ℝ) else 1) * (1 - θb)
      let cD1 := condThetaSqMean c e
      let cD2 := (if e then (1 : ℝ) else 0) * θb
      classBitProb c e * ((ℓ c e 1 - ℓ c e 0) * (eb - θb) -
        α c e * (cL2 - cL1) * r₀ - β c e * (cD2 - cD1) * r₀)
    let intOf : Fin 4 → Bool → ℝ := fun c e =>
      let θb := condThetaMean c e
      let cL1 := 1 - 2 * θb + condThetaSqMean c e
      let cL2 := (if e then (0 : ℝ) else 1) * (1 - θb)
      let cD1 := condThetaSqMean c e
      let cD2 := (if e then (1 : ℝ) else 0) * θb
      classBitProb c e * (ℓ c e 0 + (ℓ c e 1 - ℓ c e 0) * θb -
        α c e * ((a_hat - r₁) * cL1 + r₁ * cL2) -
        β c e * ((a_hat - r₁) * cD1 + r₁ * cD2))
    let L_aff : ℝ →ᵃ[ℝ] ℝ := mkAffine
      (∑ c : Fin 4, (slopeOf c false + slopeOf c true))
      (∑ c : Fin 4, (intOf c false + intOf c true))
    have hL_eq : ∀ μ ∈ Icc μ₀ μ₁, L_aff μ = Λ μ := by
      intro μ hμ
      dsimp [L_aff, Λ, muObjective, avgTailBoundL, avgTailBoundD]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hr μ hμ, affine_apply_eq (ℓ c false), affine_apply_eq (ℓ c true)]
      dsimp [slopeOf, intOf]
      ring
    have hΛ_le : ∀ μ ∈ Icc μ₀ μ₁, Λ μ ≤ G μ := by
      intro μ hμ
      have hμI : μ ∈ Icc (0 : ℝ) 1 := ⟨hμ₀.trans hμ.1, hμ.2.trans hμ₁_1⟩
      dsimp [Λ, G, muObjective]
      refine Finset.sum_le_sum fun c _ => ?_
      obtain ⟨haf, hat⟩ := mu_arg_mem_Icc c hμI
      have hpf := (classBitProb_pos c false).le
      have hpt := (classBitProb_pos c true).le
      have hlf := hℓ c false _ haf
      have hlt := hℓ c true _ hat
      nlinarith
    refine ⟨⟨L_aff, hL_eq⟩, hΛ_le, fun h0 h1 μ hμ => ?_⟩
    refine le_trans ?_ (hΛ_le μ hμ)
    rw [← hL_eq μ hμ]
    rw [← hL_eq μ₀ ⟨le_rfl, hμ01⟩] at h0
    rw [← hL_eq μ₁ ⟨hμ01, le_rfl⟩] at h1
    rcases eq_or_lt_of_le hμ01 with heq | hlt
    · have hμeq : μ = μ₀ := le_antisymm (heq ▸ hμ.2) hμ.1
      rwa [hμeq]
    · let s : ℝ := (μ - μ₀) / (μ₁ - μ₀)
      have hdiff : 0 < μ₁ - μ₀ := sub_pos.mpr hlt
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hμ.1) hdiff.le
      have hs1 : s ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hμ.2 _) hdiff.le
      have hmix : (1 - s) * μ₀ + s * μ₁ = μ := by
        dsimp [s]; field_simp [hdiff.ne']; ring
      rw [← hmix, affine_convex_comb]
      nlinarith
  · intro Λ₁ Λ₂ a b c d ha_eq hb_eq hc_eq hd_eq hΛ₁ hΛ₂ ha hb hd hc hbc μ hμ
    have hlt : μ₀ < μ₁ := by
      refine lt_of_le_of_ne hμ01 fun heq => ?_
      rw [heq, hb_eq] at ha_eq
      linarith
    have hdiff : 0 < μ₁ - μ₀ := sub_pos.mpr hlt
    let s : ℝ := (μ - μ₀) / (μ₁ - μ₀)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hμ.1) hdiff.le
    have hs1 : s ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hμ.2 _) hdiff.le
    have hmix : (1 - s) * μ₀ + s * μ₁ = μ := by
      dsimp [s]; field_simp [hdiff.ne']; ring
    have h1 : Λ₁ μ = (1 - s) * a + s * b := by
      rw [← hmix, affine_convex_comb, ha_eq, hb_eq]
    have h2 : Λ₂ μ = (1 - s) * c + s * d := by
      rw [← hmix, affine_convex_comb, hc_eq, hd_eq]
    by_cases hG1 : 0 ≤ Λ₁ μ
    · exact hG1.trans (hΛ₁ μ hμ)
    · refine le_trans ?_ (hΛ₂ μ hμ)
      by_contra hG2
      have h1n : (1 - s) * a + s * b < 0 := h1 ▸ lt_of_not_ge hG1
      have h2n : (1 - s) * c + s * d < 0 := h2 ▸ lt_of_not_ge hG2
      rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
      · rw [← hs_zero] at h2n; linarith
      rcases eq_or_lt_of_le hs1 with hs_one | hs_lt1
      · rw [hs_one] at h1n; linarith
      have h1' : s * b < (1 - s) * (-a) := by linarith
      have h2' : (1 - s) * c < s * (-d) := by linarith
      have hprod : (s * b) * ((1 - s) * c) < ((1 - s) * (-a)) * (s * (-d)) :=
        mul_lt_mul' h1'.le h2' (mul_nonneg (sub_nonneg.mpr hs1) hc)
          (mul_pos (sub_pos.mpr hs_lt1) (neg_pos.mpr ha))
      have hfac : 0 < s * (1 - s) := mul_pos hs_pos (sub_pos.mpr hs_lt1)
      nlinarith

end Proof_clm_b2_averaging_and_mu_test

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_b2_averaging_and_mu_test (h_lem_5_1 : S_lem_5_1) (h_clm_a3_bernstein_cell : S_clm_a3_bernstein_cell) (h_clm_b2_score_reduction : S_clm_b2_score_reduction) (h_clm_b2_tail_bounds : S_clm_b2_tail_bounds) (h_clm_b2_predecessor_paths : S_clm_b2_predecessor_paths) : S_clm_b2_averaging_and_mu_test := by
  intro M t₁ a_hat hM0 hM1 _ ht1_M ha0 ha_pos
  refine ⟨Proof_clm_b2_averaging_and_mu_test.prove_part1, ?_,
    Proof_clm_b2_averaging_and_mu_test.prove_part3 M t₁ a_hat hM0 hM1 ht1_M ha0⟩
  refine ⟨fun c e => ⟨Proof_clm_b2_averaging_and_mu_test.classBitProb_pos c e,
      fun k => Proof_clm_b2_averaging_and_mu_test.classBitIntegral_true k c,
      fun k => Proof_clm_b2_averaging_and_mu_test.classBitIntegral_false k c⟩,
    Proof_clm_b2_averaging_and_mu_test.classBitProb_sum, ?_,
    Proof_clm_b2_averaging_and_mu_test.prove_part2d h_clm_b2_tail_bounds
      M t₁ a_hat hM0 hM1 ht1_M ha0 ha_pos⟩
  intro mPos hmPos z Y_coeff α β hz hz0 hzm _ _
  exact Proof_clm_b2_averaging_and_mu_test.lowerHullOnGrid_props hmPos z _ hz hz0 hzm

end UL
