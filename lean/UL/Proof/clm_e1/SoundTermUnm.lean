import UL.Proof.clm_e1.Base
set_option autoImplicit false

namespace UL.Proof_clm_e1

/-! ### Helper: 1D knot-interval decomposition for `checkAllKnots` -/

lemma knot_seg_quad {lineAt : Nat → Line3} {S : Fin 12 → ℝ} {q : ℝ}
    (hchk : checkAllKnots lineAt = true)
    (j : Fin 11)
    (hq : q ∈ Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ))
    (hS : ∀ i : Fin 12,
      0 ≤ (lineAt i.val).Sl ∧ (lineAt i.val).Su ≤ 0 ∧
      ((lineAt i.val).A : ℝ) + ((lineAt i.val).Sl : ℝ) * (20 * UL.exposureLower q) +
        ((lineAt i.val).Su : ℝ) * (20 * UL.exposureUpper q) ≤ S i) :
    let xi := (q - UL.exposureKnot j.castSucc) /
      (UL.exposureKnot j.succ - UL.exposureKnot j.castSucc)
    0 ≤ (1 - xi) * S j.castSucc + xi * S j.succ := by
  have hlt := UL.Proof_clm_v1.exposureKnot_strictMono (Fin.castSucc_lt_succ (i := j))
  have hden : 0 < UL.exposureKnot j.succ - UL.exposureKnot j.castSucc := sub_pos.mpr hlt
  set xi := (q - UL.exposureKnot j.castSucc) /
    (UL.exposureKnot j.succ - UL.exposureKnot j.castSucc)
  have hxi : xi ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hq.1) hden.le,
     (div_le_one hden).mpr (sub_le_sub_right hq.2 _)⟩
  have hqeq : q = (1 - xi) * UL.exposureKnot j.castSucc + xi * UL.exposureKnot j.succ := by
    simp only [xi]; field_simp; ring
  have hk0 : UL.exposureKnot j.castSucc = (knotNum j.val : ℝ) / 1000 :=
    knotNum_eq_exposureKnot j.castSucc
  have hk1 : UL.exposureKnot j.succ = (knotNum (j.val + 1) : ℝ) / 1000 :=
    knotNum_eq_exposureKnot j.succ
  have hl0 : (meanLo (knotNum j.val) 1000 : ℝ) / COORD ≤ 20 * UL.exposureLower (UL.exposureKnot j.castSucc) := by
    rw [hk0]; simpa using meanLo_le (knotNum j.val) (pd := 1000) (by norm_num)
  have hl1 : (meanLo (knotNum (j.val + 1)) 1000 : ℝ) / COORD ≤ 20 * UL.exposureLower (UL.exposureKnot j.succ) := by
    rw [hk1]; simpa using meanLo_le (knotNum (j.val + 1)) (pd := 1000) (by norm_num)
  have hu0 : 20 * UL.exposureUpper (UL.exposureKnot j.castSucc) ≤ (meanHi (knotNum j.val) 1000 : ℝ) / COORD := by
    rw [hk0]; simpa using le_meanHi (knotNum j.val) (pd := 1000) (by norm_num)
  have hu1 : 20 * UL.exposureUpper (UL.exposureKnot j.succ) ≤ (meanHi (knotNum (j.val + 1)) 1000 : ℝ) / COORD := by
    rw [hk1]; simpa using le_meanHi (knotNum (j.val + 1)) (pd := 1000) (by norm_num)
  have hlc := exposureLower_ge_affine (q0 := UL.exposureKnot j.castSucc)
    (q1 := UL.exposureKnot j.succ) hxi
  rw [← hqeq] at hlc
  have huc := exposureUpper_affine_on_seg j (q0 := UL.exposureKnot j.castSucc)
    (q1 := UL.exposureKnot j.succ) ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hxi
  rw [← hqeq] at huc
  obtain ⟨h0a, h0b, h0c⟩ := hS j.castSucc
  obtain ⟨h1a, h1b, h1c⟩ := hS j.succ
  exact checkQuad_sound (checkAllKnots_get hchk j) hxi ⟨h0a, h0b⟩ ⟨h1a, h1b⟩ h0c h1c
    (by nlinarith [hxi.1, hxi.2]) (by nlinarith [hxi.1, hxi.2])

private lemma mem_arcs0_bounds {a : Nat × Nat × Nat} (ha : a ∈ arcs0) :
    ∃ (τ : Fin 4) (e : Fin 2), a.1 = τ.val * 2 + e.val ∧ a.2.1 = e.val := by
  simp only [arcs0, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 0, rfl, rfl⟩
  · exact ⟨0, 1, rfl, rfl⟩
  · exact ⟨1, 0, rfl, rfl⟩
  · exact ⟨1, 1, rfl, rfl⟩
  · exact ⟨2, 0, rfl, rfl⟩
  · exact ⟨2, 1, rfl, rfl⟩
  · exact ⟨3, 0, rfl, rfl⟩
  · exact ⟨3, 1, rfl, rfl⟩

private lemma mem_arcs1_bounds {a : Nat × Nat × Nat} (ha : a ∈ arcs1) :
    ∃ (τ : Fin 4) (eB pos : Fin 2), a.1 = τ.val * 2 + eB.val ∧ a.2.1 = pos.val := by
  simp only [arcs1, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 0, 0, rfl, rfl⟩
  · exact ⟨0, 1, 0, rfl, rfl⟩
  · exact ⟨0, 0, 1, rfl, rfl⟩
  · exact ⟨0, 1, 1, rfl, rfl⟩
  · exact ⟨1, 0, 0, rfl, rfl⟩
  · exact ⟨1, 1, 0, rfl, rfl⟩
  · exact ⟨1, 0, 1, rfl, rfl⟩
  · exact ⟨1, 1, 1, rfl, rfl⟩
  · exact ⟨2, 0, 0, rfl, rfl⟩
  · exact ⟨2, 1, 0, rfl, rfl⟩
  · exact ⟨2, 0, 1, rfl, rfl⟩
  · exact ⟨2, 1, 1, rfl, rfl⟩
  · exact ⟨3, 0, 0, rfl, rfl⟩
  · exact ⟨3, 1, 0, rfl, rfl⟩
  · exact ⟨3, 0, 1, rfl, rfl⟩
  · exact ⟨3, 1, 1, rfl, rfl⟩

/-! ### 1. Soundness of `checkTerm` -/

private lemma termValZ_eq (j : Fin 12) (τ : Fin 4) (e : Fin 2) (k : Fin 21) :
    (termValZ ((getPhase j.val).get (τ.val * 2 + e.val)) e.val k.val : ℝ) =
      1000000000 * (z0Val (33 / 50) e (UL.meshPoint k.val) - 3 / 5 +
        UL.paperCostTable.evalAtKnot τ e j (UL.meshPoint k.val)) := by
  rw [evalAtKnot_at_meshPoint]
  have hk20 : k.val ≤ 20 := by omega
  have hsub : ((20 - k.val : Nat) : ℝ) = 20 - (k.val : ℝ) := Nat.cast_sub hk20
  unfold termValZ z0Val
  fin_cases e
  · simp only [Fin.zero_eta, show Nat.beq 0 0 = true from rfl, cond_true, ↓reduceIte,
      Int.ofNat_eq_natCast, UL.meshPoint, UL.meshN]
    push_cast [hsub]; ring
  · simp only [Fin.mk_one, show Nat.beq 1 0 = false from rfl, cond_false,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Int.ofNat_eq_natCast, UL.meshPoint, UL.meshN]
    have hmin : ((Nat.min 660 (50 * (20 - k.val)) : Nat) : ℝ) =
        1000 * min (33 / 50 : ℝ) (1 - (k.val : ℝ) / 20) := by
      unfold Nat.min; rw [Nat.min_def]
      split_ifs with h
      · have hR : (660 : ℝ) ≤ 50 * (20 - (k.val : ℝ)) := by
          have : (660 : ℝ) ≤ ((50 * (20 - k.val) : Nat) : ℝ) := by exact_mod_cast h
          push_cast [hsub] at this; exact this
        rw [min_eq_left (by linarith)]; norm_num
      · have hR : 50 * (20 - (k.val : ℝ)) ≤ 660 := by
          have : ((50 * (20 - k.val) : Nat) : ℝ) ≤ 660 := by exact_mod_cast (by omega : 50 * (20 - k.val) ≤ 660)
          push_cast [hsub] at this; exact this
        rw [min_eq_right (by linarith)]; push_cast [hsub]; ring
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, hmin, Nat.cast_ofNat]
    ring

lemma termKnotLine_sound (j : Fin 12) (bs : List Int) {l X u : ℝ}
    (hl0 : 0 ≤ l) (hlX : l ≤ X) (hXu : X ≤ u)
    (p : Fin 4 → Fin 2 → Fin 21 → ℝ) (hp : ∀ τ e, IsMeshVec X u (p τ e)) :
    let L := termKnotLine j.val bs
    0 ≤ L.Sl ∧ L.Su ≤ 0 ∧
    (L.A : ℝ) + (L.Sl : ℝ) * (20 * l) + (L.Su : ℝ) * (20 * u) ≤
      1000000000 * ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
        ∑ k : Fin 21, p τ e k *
          (z0Val (33 / 50) e (UL.meshPoint k.val) - 3 / 5 +
            UL.paperCostTable.evalAtKnot τ e j (UL.meshPoint k.val) -
            UL.paperCostTable.a j * X) := by
  set ph := getPhase j.val
  set c1 : Int := (-(Int.ofNat ph.base)) / 20
  have hX0 : 0 ≤ X := hl0.trans hlX
  have hc1 : (c1 : ℝ) ≤ -(ph.base : ℝ) / 20 := by
    have := int_ediv_le_real (-(Int.ofNat ph.base)) (b := 20) (by norm_num)
    simpa [c1, Int.ofNat_eq_natCast] using this
  have hS0 : (0 : ℝ) + ((20000 * c1 : Int) : ℝ) * (20 * X) + (0 : ℝ) * (20 * u) ≤
      -20000 * (1000000000 * UL.paperCostTable.a j * X) := by
    rw [paperCostTable_a_eq j]
    push_cast
    change 0 + 20000 * (c1 : ℝ) * (20 * X) + 0 * (20 * u) ≤
      -20000 * (1000000000 * ((ph.base : ℝ) / 1000000000) * X)
    nlinarith
  let pFun : Nat → Nat → Fin 21 → ℝ := fun tag _ =>
    p ⟨(tag / 2) % 4, Nat.mod_lt _ (by norm_num)⟩ ⟨tag % 2, Nat.mod_lt _ (by norm_num)⟩
  let valFun : Nat → Nat → ℝ := fun tag pos =>
    ∑ k : Fin 21, pFun tag pos k * (termValZ (ph.get tag) pos k.val : ℝ)
  let fFun : Nat → Nat → Int → Int := fun tag pos b =>
    min21 (fun k => termValZ (ph.get tag) pos k - b * Int.ofNat k)
  obtain ⟨hSu, hfold⟩ := foldArcs_sound fFun valFun pFun arcs0 bs ⟨0, 20000 * c1, 0⟩
    (-20000 * (1000000000 * UL.paperCostTable.a j * X)) le_rfl (by simpa using hS0)
    (fun a _ => by
      refine ⟨hp _ _, fun b => ?_⟩
      refine meshVec_line_le (hp _ _) fun k => ?_
      have hm := min21_le (fun m => termValZ (ph.get a.1) a.2.1 m - b * Int.ofNat m) k
      have hmR : (fFun a.1 a.2.1 b : ℝ) ≤
          (termValZ (ph.get a.1) a.2.1 k.val : ℝ) - (b : ℝ) * (k.val : ℝ) := by
        have : (fFun a.1 a.2.1 b : ℝ) ≤
            ((termValZ (ph.get a.1) a.2.1 k.val - b * Int.ofNat k.val : Int) : ℝ) := by
          exact_mod_cast hm
        simpa [Int.ofNat_eq_natCast] using this
      linarith)
  rw [arcs0_sum_eq] at hfold
  have hrhs : -20000 * (1000000000 * UL.paperCostTable.a j * X) +
      ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) * valFun (τ.val * 2 + e.val) e.val =
      1000000000 * ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
        ∑ k : Fin 21, p τ e k *
          (z0Val (33 / 50) e (UL.meshPoint k.val) - 3 / 5 +
            UL.paperCostTable.evalAtKnot τ e j (UL.meshPoint k.val) -
            UL.paperCostTable.a j * X) := by
    have hval : ∀ (τ : Fin 4) (e : Fin 2),
        valFun (τ.val * 2 + e.val) e.val =
          1000000000 * ∑ k : Fin 21, p τ e k *
            (z0Val (33 / 50) e (UL.meshPoint k.val) - 3 / 5 +
              UL.paperCostTable.evalAtKnot τ e j (UL.meshPoint k.val)) := by
      intro τ e
      have hτ : (⟨((τ.val * 2 + e.val) / 2) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = τ := by
        ext; dsimp; omega
      have he : (⟨(τ.val * 2 + e.val) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = e := by
        ext; dsimp; omega
      simp only [valFun, pFun, hτ, he, ph, termValZ_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hval]
    have hsplit : ∀ (τ : Fin 4) (e : Fin 2),
        ∑ k : Fin 21, p τ e k *
          (z0Val (33 / 50) e (UL.meshPoint k.val) - 3 / 5 +
            UL.paperCostTable.evalAtKnot τ e j (UL.meshPoint k.val) -
            UL.paperCostTable.a j * X) =
        (∑ k : Fin 21, p τ e k *
          (z0Val (33 / 50) e (UL.meshPoint k.val) - 3 / 5 +
            UL.paperCostTable.evalAtKnot τ e j (UL.meshPoint k.val))) -
          UL.paperCostTable.a j * X := by
      intro τ e
      have h1 : ∀ k : Fin 21, p τ e k *
          (z0Val (33 / 50) e (UL.meshPoint k.val) - 3 / 5 +
            UL.paperCostTable.evalAtKnot τ e j (UL.meshPoint k.val) -
            UL.paperCostTable.a j * X) =
          p τ e k * (z0Val (33 / 50) e (UL.meshPoint k.val) - 3 / 5 +
            UL.paperCostTable.evalAtKnot τ e j (UL.meshPoint k.val)) -
          p τ e k * (UL.paperCostTable.a j * X) := fun k => by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, (hp τ e).2.1, one_mul]
    simp_rw [hsplit, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, arcW0_sum]
    rw [mul_sub, Finset.mul_sum]
    have h2 : ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
        (1000000000 * ∑ k : Fin 21, p τ e k *
          (z0Val (33 / 50) e (UL.meshPoint k.val) - 3 / 5 +
            UL.paperCostTable.evalAtKnot τ e j (UL.meshPoint k.val))) =
      ∑ τ : Fin 4, 1000000000 * ∑ e : Fin 2, (arcW0 τ e : ℝ) *
        ∑ k : Fin 21, p τ e k *
          (z0Val (33 / 50) e (UL.meshPoint k.val) - 3 / 5 +
            UL.paperCostTable.evalAtKnot τ e j (UL.meshPoint k.val)) := by
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [h2]; ring
  rw [hrhs] at hfold
  exact Line3.fromAcc_sound hSu hlX hXu hfold

theorem discTerminal_of_check {bs : List (List Int)} (hchk : checkTerm bs = true) :
    DiscTerminal := by
  intro q hq X hX p hp
  obtain ⟨j, hj⟩ := exposureKnot_cover hq
  have hl0 : 0 ≤ UL.exposureLower q := exposureLower_nonneg hq.1
  let S : Fin 12 → ℝ := fun i =>
    1000000000 * ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
      ∑ k : Fin 21, p τ e k *
        (z0Val (33 / 50) e (UL.meshPoint k.val) - 3 / 5 +
          UL.paperCostTable.evalAtKnot τ e i (UL.meshPoint k.val) -
          UL.paperCostTable.a i * X)
  have hq0 := knot_seg_quad (lineAt := fun i => termKnotLine i (bs.getD i []))
    (S := S) hchk j hj (fun i => termKnotLine_sound i _ hl0 hX.1 hX.2 p hp)
  dsimp only at hq0
  set xi := (q - UL.exposureKnot j.castSucc) /
    (UL.exposureKnot j.succ - UL.exposureKnot j.castSucc)
  have hlin : (1 - xi) * S j.castSucc + xi * S j.succ =
      1000000000 * ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
        ∑ k : Fin 21, p τ e k * termScoreG (3 / 5) τ e q X (UL.meshPoint k.val) := by
    simp only [S, termScoreG]
    have hb : UL.paperCostTable.evalBaseline q =
        (1 - xi) * UL.paperCostTable.a j.castSucc + xi * UL.paperCostTable.a j.succ :=
      exposureInterp_eq_on_seg _ j hj.1 hj.2
    have he : ∀ τ e k, UL.paperCostTable.eval τ e q (UL.meshPoint k) =
        (1 - xi) * UL.paperCostTable.evalAtKnot τ e j.castSucc (UL.meshPoint k) +
          xi * UL.paperCostTable.evalAtKnot τ e j.succ (UL.meshPoint k) :=
      fun τ e k => exposureInterp_eq_on_seg _ j hj.1 hj.2
    simp_rw [hb, he, ← mul_assoc, mul_comm (1 - xi) 1000000000, mul_comm xi 1000000000,
      mul_assoc, ← mul_add]
    congr 1
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun k _ => by ring
  linarith

/-! ### 2. Soundness of `checkUnmSeg` (B.2 reduction) -/

private lemma post0_ge_self {G : ℝ → ℝ} (hG : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) G)
    {t v : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (pos : Fin 2) :
    G v ≤ post0 t pos G v := by
  unfold post0
  fin_cases pos
  · simp
  · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [min_eq_left hv.2]
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp [max_eq_right hv.1]
      · have h1t : 0 < 1 - t := sub_pos.mpr ht1
        have hu1 : min v (1 - t) / (1 - t) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (le_min hv.1 h1t.le) h1t.le, (div_le_one h1t).mpr (min_le_right _ _)⟩
        have hu0 : max 0 (t + v - 1) / t ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (le_max_left _ _) ht0.le,
           (div_le_one ht0).mpr (max_le ht0.le (by linarith [hv.2]))⟩
        have hc := hG.2 hu1 hu0 h1t.le ht0.le (by ring)
        simp only [smul_eq_mul] at hc
        have harg : (1 - t) * (min v (1 - t) / (1 - t)) + t * (max 0 (t + v - 1) / t) = v := by
          rw [mul_div_cancel₀ _ h1t.ne', mul_div_cancel₀ _ ht0.ne']
          rcases le_total v (1 - t) with h | h
          · rw [min_eq_left h, max_eq_left (by linarith)]; ring
          · rw [min_eq_right h, max_eq_right (by linarith)]; ring
        rwa [harg] at hc

private lemma post0_gap_div_le {G : ℝ → ℝ} (hG : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) G)
    (m : Fin 20) (k : Fin 21) {t : ℝ}
    (htpos : 0 < t)
    (htlo : (m.val : ℝ) / 20 ≤ t) (hthi : t ≤ ((m.val + 1 : Nat) : ℝ) / 20) :
    let v := UL.meshPoint k.val
    let gap := fun s : ℝ => post0 s 1 G v - G v
    (m.val = 0 → gap t / t ≤ gap (1 / 20) / (1 / 20)) ∧
    (0 < m.val → gap t / t ≤
      max (gap ((m.val : ℝ) / 20) / ((m.val : ℝ) / 20))
          (gap (((m.val + 1 : Nat) : ℝ) / 20) / (((m.val + 1 : Nat) : ℝ) / 20))) := by
  set v := UL.meshPoint k.val
  set t0 : ℝ := (m.val : ℝ) / 20
  set t1 : ℝ := ((m.val + 1 : Nat) : ℝ) / 20
  have hv : v ∈ Set.Icc (0 : ℝ) 1 := meshPoint_mem_Icc k
  have ht0_0 : 0 ≤ t0 := by positivity
  have ht1_1 : t1 ≤ 1 := by
    have : ((m.val + 1 : Nat) : ℝ) ≤ 20 := by exact_mod_cast (by omega : m.val + 1 ≤ 20)
    simp only [t1]; linarith
  have hdiff : t1 - t0 = 1 / 20 := by simp only [t0, t1]; push_cast; ring
  set lam : ℝ := (t - t0) / (t1 - t0)
  have hlam : lam ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [lam, hdiff, Set.mem_Icc]
    constructor <;> linarith
  have hteq : t = (1 - lam) * t0 + lam * t1 := by
    have ht1eq : t1 = t0 + 1 / 20 := by linarith
    simp only [lam, hdiff, ht1eq]; ring
  have h1teq : 1 - t = (1 - lam) * (1 - t0) + lam * (1 - t1) := by linarith
  -- On [t0, t1], both min v (1 - s) and max 0 (s + v - 1) are affine in s!
  have haff : min v (1 - t) = (1 - lam) * min v (1 - t0) + lam * min v (1 - t1) ∧
      max 0 (t + v - 1) = (1 - lam) * max 0 (t0 + v - 1) + lam * max 0 (t1 + v - 1) := by
    have hveq : v = (k.val : ℝ) / 20 := by simp [v, UL.meshPoint, UL.meshN]
    by_cases hkm : k.val + (m.val + 1) ≤ 20
    · have hR : (k.val : ℝ) + ((m.val + 1 : Nat) : ℝ) ≤ 20 := by exact_mod_cast hkm
      have hv1 : v ≤ 1 - t1 := by simp only [hveq, t1]; linarith
      have hvt : v ≤ 1 - t := by linarith
      have hv0 : v ≤ 1 - t0 := by linarith
      rw [min_eq_left hvt, min_eq_left hv0, min_eq_left hv1,
          max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      constructor <;> ring
    · have hR : (20 : ℝ) ≤ (k.val : ℝ) + (m.val : ℝ) := by
        exact_mod_cast (by omega : 20 ≤ k.val + m.val)
      have hv0 : 1 - t0 ≤ v := by simp only [hveq, t0]; linarith
      have hvt : 1 - t ≤ v := by linarith
      have hv1 : 1 - t1 ≤ v := by linarith
      rw [min_eq_right hvt, min_eq_right hv0, min_eq_right hv1,
          max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      constructor <;> linarith
  have hp1 := persp_convex hG (a0 := 1 - t0) (a1 := 1 - t1)
    (u0 := min v (1 - t0)) (u1 := min v (1 - t1))
    (le_min hv.1 (by linarith)) (min_le_right _ _)
    (le_min hv.1 (by linarith)) (min_le_right _ _) hlam
  have hp2 := persp_convex hG (a0 := t0) (a1 := t1)
    (u0 := max 0 (t0 + v - 1)) (u1 := max 0 (t1 + v - 1))
    (le_max_left _ _) (max_le ht0_0 (by linarith [hv.2]))
    (le_max_left _ _) (max_le (by linarith) (by linarith [hv.2])) hlam
  rw [← h1teq, ← haff.1] at hp1
  rw [← hteq, ← haff.2] at hp2
  have hconv : post0 t 1 G v - G v ≤
      (1 - lam) * (post0 t0 1 G v - G v) + lam * (post0 t1 1 G v - G v) := by
    simp only [post0, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    linarith
  constructor
  · intro hm0
    have ht0z : t0 = 0 := by simp [t0, hm0]
    have ht1z : t1 = 1 / 20 := by simp [t1, hm0]
    have hg0 : post0 0 1 G v - G v = 0 := by
      simp [post0, min_eq_left hv.2]
    rw [ht0z, ht1z, hg0, mul_zero, zero_add] at hconv
    have htl : t = lam * (1 / 20) := by rw [hteq, ht0z, ht1z]; ring
    dsimp only
    rw [div_le_iff₀ htpos]
    calc post0 t 1 G v - G v ≤ lam * (post0 (1 / 20) 1 G v - G v) := hconv
      _ = (post0 (1 / 20) 1 G v - G v) / (1 / 20) * t := by rw [htl]; ring
  · intro hmpos
    have ht0p : 0 < t0 := by
      simp only [t0]; exact div_pos (Nat.cast_pos.mpr hmpos) (by norm_num)
    have ht1p : 0 < t1 := by linarith
    dsimp only
    set M := max ((post0 t0 1 G v - G v) / t0) ((post0 t1 1 G v - G v) / t1)
    have h0M : post0 t0 1 G v - G v ≤ t0 * M := by
      have := le_max_left ((post0 t0 1 G v - G v) / t0) ((post0 t1 1 G v - G v) / t1)
      rw [div_le_iff₀ ht0p] at this; linarith
    have h1M : post0 t1 1 G v - G v ≤ t1 * M := by
      have := le_max_right ((post0 t0 1 G v - G v) / t0) ((post0 t1 1 G v - G v) / t1)
      rw [div_le_iff₀ ht1p] at this; linarith
    rw [div_le_iff₀ htpos]
    calc post0 t 1 G v - G v
        ≤ (1 - lam) * (post0 t0 1 G v - G v) + lam * (post0 t1 1 G v - G v) := hconv
      _ ≤ (1 - lam) * (t0 * M) + lam * (t1 * M) :=
          add_le_add (mul_le_mul_of_nonneg_left h0M (sub_nonneg.mpr hlam.2))
            (mul_le_mul_of_nonneg_left h1M hlam.1)
      _ = M * ((1 - lam) * t0 + lam * t1) := by ring
      _ = M * t := by rw [← hteq]

private lemma unmInc_eq (j : Fin 12) (τ : Fin 4) (e : Fin 2) {T : Nat} (hT : T ≤ 20) (k : Fin 21) :
    (unmInc ((getPhase j.val).get (τ.val * 2 + e.val)) T k.val : ℝ) =
      20 * 1000000000 *
        (post0 ((T : ℝ) / 20) 1 (UL.paperCostTable.evalAtKnot τ e j) (UL.meshPoint k.val) -
          UL.paperCostTable.evalAtKnot τ e j (UL.meshPoint k.val)) := by
  set r := (getPhase j.val).get (τ.val * 2 + e.val)
  let f : ℕ → ℝ := fun i => if hi : i < 21 then UL.paperCostTable.F τ e j ⟨i, hi⟩ else 0
  have hf : ∀ i : Fin 21, (1000000000 : ℝ) * f i.val = (r.get i.val : ℝ) := by
    intro i
    simp only [f, i.isLt, ↓reduceDIte, paperCostTable_F_eq, r]
    ring
  set X := 20 - T
  have hb1 := blendNat_eq f r 1000000000 hf X (20 * Nat.min k.val X)
    (Nat.mul_le_mul_left 20 (Nat.min_le_right _ _))
  have hb2 := blendNat_eq f r 1000000000 hf T (20 * (T + k.val - 20))
    (Nat.mul_le_mul_left 20 (by omega))
  have hX : (X : ℝ) = 20 - (T : ℝ) := Nat.cast_sub hT
  have hmin : ((Nat.min k.val X : Nat) : ℝ) = 20 * min (UL.meshPoint k.val) (1 - (T : ℝ) / 20) := by
    simp only [UL.meshPoint, UL.meshN, Nat.min_def]
    split_ifs with h
    · have hR : (k.val : ℝ) ≤ 20 - (T : ℝ) := by
        have : (k.val : ℝ) ≤ (X : ℝ) := by exact_mod_cast h
        linarith
      push_cast; rw [min_eq_left (by linarith)]; ring
    · have hR : 20 - (T : ℝ) ≤ (k.val : ℝ) := by
        have : (X : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast (by omega : X ≤ k.val)
        linarith
      push_cast [hX]; rw [min_eq_right (by linarith)]; ring
  have hmax : ((T + k.val - 20 : Nat) : ℝ) =
      20 * max 0 ((T : ℝ) / 20 + UL.meshPoint k.val - 1) := by
    simp only [UL.meshPoint, UL.meshN]
    by_cases h : 20 ≤ T + k.val
    · rw [Nat.cast_sub h]; push_cast
      have hR : (20 : ℝ) ≤ (T : ℝ) + (k.val : ℝ) := by exact_mod_cast h
      rw [max_eq_right (by linarith)]; ring
    · rw [Nat.sub_eq_zero_of_le (by omega)]; push_cast
      have hR : (T : ℝ) + (k.val : ℝ) ≤ 20 := by exact_mod_cast (by omega : T + k.val ≤ 20)
      rw [max_eq_left (by linarith)]; ring
  have harg1 : ((20 * Nat.min k.val X : Nat) : ℝ) / (20 * (X : ℝ)) =
      min (UL.meshPoint k.val) (1 - (T : ℝ) / 20) / (1 - (T : ℝ) / 20) := by
    by_cases hX0 : X = 0
    · have hT20 : (T : ℝ) = 20 := by
        have : T = 20 := by omega
        exact_mod_cast this
      simp [hX0, hT20]
    · have hXR : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hX0
      have h1t : 1 - (T : ℝ) / 20 = (X : ℝ) / 20 := by linarith
      push_cast [hmin]; rw [h1t]; field_simp
  have harg2 : ((20 * (T + k.val - 20) : Nat) : ℝ) / (20 * (T : ℝ)) =
      max 0 ((T : ℝ) / 20 + UL.meshPoint k.val - 1) / ((T : ℝ) / 20) := by
    by_cases hT0 : T = 0
    · simp [hT0]
    · have hTR : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT0
      push_cast [hmax]; field_simp
  rw [harg1] at hb1
  rw [harg2] at hb2
  have hfk : (r.get k.val : ℝ) = 1000000000 * UL.paperCostTable.evalAtKnot τ e j (UL.meshPoint k.val) := by
    rw [evalAtKnot_at_meshPoint]; ring
  unfold unmInc
  simp only [Int.ofNat_eq_natCast, post0, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  push_cast
  change (blendNat r X (20 * Nat.min k.val X) : ℝ) +
      (blendNat r T (20 * (T + k.val - 20)) : ℝ) - 20 * (r.get k.val : ℝ) = _
  rw [← hb1, ← hb2, hfk, hX]
  change (20 - (T : ℝ)) * (1000000000 * UL.paperCostTable.evalAtKnot τ e j _) +
      (T : ℝ) * (1000000000 * UL.paperCostTable.evalAtKnot τ e j _) - _ = _
  ring

private lemma unmValAt_le (j : Fin 12) (τ : Fin 4) (e : Fin 2) (m : Fin 20)
    {T : Nat} (hT0 : 0 < T) (hT : T ≤ 20) (k : Fin 21) :
    (unmValAt ((getPhase j.val).get (τ.val * 2 + e.val)) (getPhase j.val).base m.val T k.val : ℝ) ≤
      1000000000 *
        (49 / 100 * (UL.paperCostTable.evalAtKnot τ e j (UL.meshPoint k.val) -
            UL.paperCostTable.a j * UL.meshPoint k.val) -
          (1 - 49 / 100 * ((m.val : ℝ) / 20)) *
            ((post0 ((T : ℝ) / 20) 1 (UL.paperCostTable.evalAtKnot τ e j) (UL.meshPoint k.val) -
              UL.paperCostTable.evalAtKnot τ e j (UL.meshPoint k.val)) / ((T : ℝ) / 20))) := by
  unfold unmValAt
  refine (int_ediv_le_real _ (b := 2000 * T) (by omega)).trans_eq ?_
  have hm_le : 49 * m.val ≤ 2000 := by omega
  have hmsub : ((2000 - 49 * m.val : Nat) : ℝ) = 2000 - 49 * (m.val : ℝ) := by
    rw [Nat.cast_sub hm_le]; push_cast; rfl
  have hTR : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT0.ne'
  simp only [Int.ofNat_eq_natCast]
  push_cast [hmsub]
  rw [unmInc_eq j τ e hT k, evalAtKnot_at_meshPoint, paperCostTable_a_eq]
  simp only [UL.meshPoint, UL.meshN]
  push_cast
  field_simp
  ring

private lemma unmScoreZ_le (j : Fin 12) (τ : Fin 4) (eB pos : Fin 2) (m : Fin 20)
    {t : ℝ} (htpos : 0 < t)
    (htlo : (m.val : ℝ) / 20 ≤ t) (hthi : t ≤ ((m.val + 1 : Nat) : ℝ) / 20)
    (k : Fin 21) :
    (unmScoreZ ((getPhase j.val).get (τ.val * 2 + eB.val)) (getPhase j.val).base
        m.val pos.val k.val : ℝ) ≤
      1000000000 *
        (49 / 100 * (UL.paperCostTable.evalAtKnot τ eB j (UL.meshPoint k.val) -
            UL.paperCostTable.a j * UL.meshPoint k.val) -
          (1 - 49 / 100 * t) *
            ((post0 t pos (UL.paperCostTable.evalAtKnot τ eB j) (UL.meshPoint k.val) -
              UL.paperCostTable.evalAtKnot τ eB j (UL.meshPoint k.val)) / t)) := by
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (UL.paperCostTable.evalAtKnot τ eB j) := by
    have hk : UL.exposureKnot j ∈ Set.Icc (0 : ℝ) UL.maxExposure :=
      ⟨by rw [← UL.Proof_clm_v1.exposureKnot_zero]
          exact UL.Proof_clm_v1.exposureKnot_strictMono.monotone (Fin.zero_le j),
       by rw [← UL.Proof_clm_v1.exposureKnot_last]
          exact UL.Proof_clm_v1.exposureKnot_strictMono.monotone (by change j.val ≤ 11; omega)⟩
    have hc := (paperCostTable_valid.2.2 τ eB (UL.exposureKnot j) hk).2.1
    refine hc.congr fun v _ => exposureInterp_at_knot _ j
  have ht1 : t ≤ 1 := by
    have : ((m.val + 1 : Nat) : ℝ) ≤ 20 := by exact_mod_cast (by omega : m.val + 1 ≤ 20)
    linarith
  unfold unmScoreZ
  fin_cases pos
  · simp only [Fin.zero_eta, show Nat.beq 0 0 = true from rfl, cond_true,
      post0, ↓reduceIte, sub_self, zero_div, mul_zero, sub_zero]
    refine (int_ediv_le_real _ (b := 2000) (by norm_num)).trans_eq ?_
    simp only [Int.ofNat_eq_natCast]
    push_cast
    rw [evalAtKnot_at_meshPoint, paperCostTable_a_eq]
    simp only [UL.meshPoint, UL.meshN]
    push_cast; ring
  · simp only [Fin.mk_one, Fin.val_one, show Nat.beq 1 0 = false from rfl, cond_false]
    have hgap_nn : 0 ≤ (post0 t 1 (UL.paperCostTable.evalAtKnot τ eB j) (UL.meshPoint k.val) -
        UL.paperCostTable.evalAtKnot τ eB j (UL.meshPoint k.val)) / t :=
      div_nonneg (sub_nonneg.mpr (post0_ge_self hconv ⟨htpos.le, ht1⟩ (meshPoint_mem_Icc k) 1)) htpos.le
    have hcoef : 0 ≤ 1 - 49 / 100 * ((m.val : ℝ) / 20) := by
      have : (m.val : ℝ) ≤ 20 := by exact_mod_cast (by omega : m.val ≤ 20)
      linarith
    have hcoef_le : 1 - 49 / 100 * t ≤ 1 - 49 / 100 * ((m.val : ℝ) / 20) := by linarith
    obtain ⟨hcase0, hcase1⟩ := post0_gap_div_le hconv m k htpos htlo hthi
    cases hm0 : Nat.beq m.val 0 with
    | true =>
      have hmz : m.val = 0 := Nat.beq_eq.mp hm0
      simp only [cond_true]
      have hv := unmValAt_le j τ eB m (T := 1) (by omega) (by omega) k
      rw [hmz] at hv
      have hg := hcase0 hmz
      dsimp only at hg
      simp only [Nat.cast_one] at hv
      have hstep : (1 - 49 / 100 * t) *
          ((post0 t 1 (UL.paperCostTable.evalAtKnot τ eB j) (UL.meshPoint k.val) -
            UL.paperCostTable.evalAtKnot τ eB j (UL.meshPoint k.val)) / t) ≤
          (1 - 49 / 100 * ((0 : Nat) : ℝ) / 20) *
          ((post0 (1 / 20) 1 (UL.paperCostTable.evalAtKnot τ eB j) (UL.meshPoint k.val) -
            UL.paperCostTable.evalAtKnot τ eB j (UL.meshPoint k.val)) / (1 / 20)) := by
        simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero, one_mul]
        nlinarith
      simp only [Nat.cast_zero, zero_div, mul_zero, sub_zero, one_mul] at hv hstep
      linarith
    | false =>
      have hmpos : 0 < m.val := by
        have : m.val ≠ 0 := fun h => by rw [Nat.beq_eq.mpr h] at hm0; cases hm0
        omega
      simp only [cond_false, intMin_eq, Int.cast_min]
      have hv0 := unmValAt_le j τ eB m (T := m.val) hmpos (by omega) k
      have hv1 := unmValAt_le j τ eB m (T := m.val + 1) (by omega) (by omega) k
      have hg := hcase1 hmpos
      dsimp only at hg
      rcases le_max_iff.mp hg with h0 | h1
      · refine (min_le_left _ _).trans (hv0.trans ?_)
        nlinarith
      · refine (min_le_right _ _).trans (hv1.trans ?_)
        nlinarith

private lemma t_seg_cover {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ m : Fin 20, (m.val : ℝ) / 20 ≤ t ∧ t ≤ ((m.val + 1 : Nat) : ℝ) / 20 := by
  obtain ⟨m, hm, h1, h2⟩ := UL.Proof_clm_v1.meshInterp_cover t ht.1.le ht.2
  refine ⟨⟨m, by simpa [UL.meshN] using hm⟩, ?_, ?_⟩
  · simpa [UL.meshPoint, UL.meshN] using h1
  · simpa [UL.meshPoint, UL.meshN] using h2

private lemma unmKnotLine_sound0 (m : Fin 20) (j : Fin 12) (bs : List Int)
    {t l X u : ℝ} (htpos : 0 < t)
    (htlo : (m.val : ℝ) / 20 ≤ t) (hthi : t ≤ ((m.val + 1 : Nat) : ℝ) / 20)
    (hlX : l ≤ X) (hXu : X ≤ u)
    (p : Fin 4 → Fin 2 → Fin 21 → ℝ) (hp : ∀ τ e, IsMeshVec X u (p τ e)) :
    let L := unmKnotLine false m.val j.val bs
    0 ≤ L.Sl ∧ L.Su ≤ 0 ∧
    (L.A : ℝ) + (L.Sl : ℝ) * (20 * l) + (L.Su : ℝ) * (20 * u) ≤
      1000000000 * ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
        ∑ k : Fin 21, p τ e k *
          (49 / 100 * (UL.paperCostTable.evalAtKnot τ e j (UL.meshPoint k.val) -
              UL.paperCostTable.a j * UL.meshPoint k.val) -
            (1 - 49 / 100 * t) *
              ((post0 t e (UL.paperCostTable.evalAtKnot τ e j) (UL.meshPoint k.val) -
                UL.paperCostTable.evalAtKnot τ e j (UL.meshPoint k.val)) / t)) := by
  set ph := getPhase j.val
  let pFun : Nat → Nat → Fin 21 → ℝ := fun tag _ =>
    p ⟨(tag / 2) % 4, Nat.mod_lt _ (by norm_num)⟩ ⟨tag % 2, Nat.mod_lt _ (by norm_num)⟩
  let valFun : Nat → Nat → ℝ := fun tag pos =>
    ∑ k : Fin 21, pFun tag pos k * (unmScoreZ (ph.get tag) ph.base m.val pos k.val : ℝ)
  let fFun : Nat → Nat → Int → Int := fun tag pos b =>
    min21 (fun k => unmScoreZ (ph.get tag) ph.base m.val pos k - b * Int.ofNat k)
  obtain ⟨hSu, hfold⟩ := foldArcs_sound fFun valFun pFun arcs0 bs ⟨0, 0, 0⟩ 0 le_rfl (by simp)
    (fun a _ => by
      refine ⟨hp _ _, fun b => meshVec_line_le (hp _ _) fun k => ?_⟩
      have hm := min21_le (fun i => unmScoreZ (ph.get a.1) ph.base m.val a.2.1 i - b * Int.ofNat i) k
      have hmR : (fFun a.1 a.2.1 b : ℝ) ≤
          (unmScoreZ (ph.get a.1) ph.base m.val a.2.1 k.val : ℝ) - (b : ℝ) * (k.val : ℝ) := by
        have : (fFun a.1 a.2.1 b : ℝ) ≤
            ((unmScoreZ (ph.get a.1) ph.base m.val a.2.1 k.val - b * Int.ofNat k.val : Int) : ℝ) := by
          exact_mod_cast hm
        simpa [Int.ofNat_eq_natCast] using this
      linarith)
  rw [zero_add, arcs0_sum_eq] at hfold
  refine Line3.fromAcc_sound hSu hlX hXu (hfold.trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have hτ : (⟨((τ.val * 2 + e.val) / 2) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = τ := by
    ext; dsimp; omega
  have he : (⟨(τ.val * 2 + e.val) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = e := by
    ext; dsimp; omega
  rw [mul_left_comm (1000000000 : ℝ) (arcW0 τ e : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [valFun, pFun, hτ, he, ph, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_left_comm (1000000000 : ℝ) (p τ e k)]
  exact mul_le_mul_of_nonneg_left (unmScoreZ_le j τ e e m htpos htlo hthi k) ((hp τ e).1 k)

private lemma unmKnotLine_sound1 (m : Fin 20) (j : Fin 12) (bs : List Int)
    {t l X u : ℝ} (htpos : 0 < t)
    (htlo : (m.val : ℝ) / 20 ≤ t) (hthi : t ≤ ((m.val + 1 : Nat) : ℝ) / 20)
    (hlX : l ≤ X) (hXu : X ≤ u)
    (p : Fin 4 → Fin 2 → Fin 2 → Fin 21 → ℝ) (hp : ∀ τ eB pos, IsMeshVec X u (p τ eB pos)) :
    let L := unmKnotLine true m.val j.val bs
    0 ≤ L.Sl ∧ L.Su ≤ 0 ∧
    (L.A : ℝ) + (L.Sl : ℝ) * (20 * l) + (L.Su : ℝ) * (20 * u) ≤
      1000000000 * ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, (arcW1 τ eB pos : ℝ) *
        ∑ k : Fin 21, p τ eB pos k *
          (49 / 100 * (UL.paperCostTable.evalAtKnot τ eB j (UL.meshPoint k.val) -
              UL.paperCostTable.a j * UL.meshPoint k.val) -
            (1 - 49 / 100 * t) *
              ((post0 t pos (UL.paperCostTable.evalAtKnot τ eB j) (UL.meshPoint k.val) -
                UL.paperCostTable.evalAtKnot τ eB j (UL.meshPoint k.val)) / t)) := by
  set ph := getPhase j.val
  let pFun : Nat → Nat → Fin 21 → ℝ := fun tag pos =>
    p ⟨(tag / 2) % 4, Nat.mod_lt _ (by norm_num)⟩ ⟨tag % 2, Nat.mod_lt _ (by norm_num)⟩
      ⟨pos % 2, Nat.mod_lt _ (by norm_num)⟩
  let valFun : Nat → Nat → ℝ := fun tag pos =>
    ∑ k : Fin 21, pFun tag pos k * (unmScoreZ (ph.get tag) ph.base m.val pos k.val : ℝ)
  let fFun : Nat → Nat → Int → Int := fun tag pos b =>
    min21 (fun k => unmScoreZ (ph.get tag) ph.base m.val pos k - b * Int.ofNat k)
  obtain ⟨hSu, hfold⟩ := foldArcs_sound fFun valFun pFun arcs1 bs ⟨0, 0, 0⟩ 0 le_rfl (by simp)
    (fun a _ => by
      refine ⟨hp _ _ _, fun b => meshVec_line_le (hp _ _ _) fun k => ?_⟩
      have hm := min21_le (fun i => unmScoreZ (ph.get a.1) ph.base m.val a.2.1 i - b * Int.ofNat i) k
      have hmR : (fFun a.1 a.2.1 b : ℝ) ≤
          (unmScoreZ (ph.get a.1) ph.base m.val a.2.1 k.val : ℝ) - (b : ℝ) * (k.val : ℝ) := by
        have : (fFun a.1 a.2.1 b : ℝ) ≤
            ((unmScoreZ (ph.get a.1) ph.base m.val a.2.1 k.val - b * Int.ofNat k.val : Int) : ℝ) := by
          exact_mod_cast hm
        simpa [Int.ofNat_eq_natCast] using this
      linarith)
  rw [zero_add, arcs1_sum_eq] at hfold
  refine Line3.fromAcc_sound hSu hlX hXu (hfold.trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun eB _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun pos _ => ?_
  have hτ : (⟨((τ.val * 2 + eB.val) / 2) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = τ := by
    ext; dsimp; omega
  have he : (⟨(τ.val * 2 + eB.val) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = eB := by
    ext; dsimp; omega
  have hpos : (⟨pos.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = pos := by
    ext; dsimp; omega
  rw [mul_left_comm (1000000000 : ℝ) (arcW1 τ eB pos : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [valFun, pFun, hτ, he, hpos, ph, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_left_comm (1000000000 : ℝ) (p τ eB pos k)]
  exact mul_le_mul_of_nonneg_left (unmScoreZ_le j τ eB pos m htpos htlo hthi k) ((hp τ eB pos).1 k)

private lemma post0_affine_G (t : ℝ) (pos : Fin 2) (G0 G1 : ℝ → ℝ) (xi v : ℝ) :
    post0 t pos (fun u => (1 - xi) * G0 u + xi * G1 u) v =
      (1 - xi) * post0 t pos G0 v + xi * post0 t pos G1 v := by
  unfold post0; split_ifs <;> ring

private lemma unm_arc_interp_le (τ : Fin 4) (eB pos : Fin 2) (j : Fin 11)
    {t q X u : ℝ} (htpos : 0 < t)
    (hq : q ∈ Set.Icc (0 : ℝ) (7 / 2))
    (hj : q ∈ Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ))
    {p : Fin 21 → ℝ} (hp : IsMeshVec X u p) :
    let xi := (q - UL.exposureKnot j.castSucc) /
      (UL.exposureKnot j.succ - UL.exposureKnot j.castSucc)
    let knotTerm := fun i : Fin 12 =>
      ∑ k : Fin 21, p k *
        (49 / 100 * (UL.paperCostTable.evalAtKnot τ eB i (UL.meshPoint k.val) -
            UL.paperCostTable.a i * UL.meshPoint k.val) -
          (1 - 49 / 100 * t) *
            ((post0 t pos (UL.paperCostTable.evalAtKnot τ eB i) (UL.meshPoint k.val) -
              UL.paperCostTable.evalAtKnot τ eB i (UL.meshPoint k.val)) / t))
    t * ((1 - xi) * knotTerm j.castSucc + xi * knotTerm j.succ) ≤
      ∑ k : Fin 21, p k * unmScore τ eB pos t q X (UL.meshPoint k.val) := by
  set xi := (q - UL.exposureKnot j.castSucc) /
    (UL.exposureKnot j.succ - UL.exposureKnot j.castSucc)
  have hb : UL.paperCostTable.evalBaseline q =
      (1 - xi) * UL.paperCostTable.a j.castSucc + xi * UL.paperCostTable.a j.succ :=
    exposureInterp_eq_on_seg _ j hj.1 hj.2
  have he : UL.paperCostTable.eval τ eB q =
      fun v => (1 - xi) * UL.paperCostTable.evalAtKnot τ eB j.castSucc v +
        xi * UL.paperCostTable.evalAtKnot τ eB j.succ v := by
    ext v; exact exposureInterp_eq_on_seg _ j hj.1 hj.2
  have ha_nn : 0 ≤ UL.paperCostTable.evalBaseline q :=
    (paperCostTable_valid.2.1 q (by rwa [maxExposure_eq])).1
  have hcomb : t * ((1 - xi) *
      (∑ k : Fin 21, p k *
        (49 / 100 * (UL.paperCostTable.evalAtKnot τ eB j.castSucc (UL.meshPoint k.val) -
            UL.paperCostTable.a j.castSucc * UL.meshPoint k.val) -
          (1 - 49 / 100 * t) *
            ((post0 t pos (UL.paperCostTable.evalAtKnot τ eB j.castSucc) (UL.meshPoint k.val) -
              UL.paperCostTable.evalAtKnot τ eB j.castSucc (UL.meshPoint k.val)) / t))) +
      xi *
      (∑ k : Fin 21, p k *
        (49 / 100 * (UL.paperCostTable.evalAtKnot τ eB j.succ (UL.meshPoint k.val) -
            UL.paperCostTable.a j.succ * UL.meshPoint k.val) -
          (1 - 49 / 100 * t) *
            ((post0 t pos (UL.paperCostTable.evalAtKnot τ eB j.succ) (UL.meshPoint k.val) -
              UL.paperCostTable.evalAtKnot τ eB j.succ (UL.meshPoint k.val)) / t)))) =
      (∑ k : Fin 21, p k * unmScore τ eB pos t q X (UL.meshPoint k.val)) -
        (49 / 100 * t) * UL.paperCostTable.evalBaseline q *
          ((∑ k : Fin 21, p k * UL.meshPoint k.val) - X) := by
    have hXsum : (∑ k : Fin 21, p k * UL.meshPoint k.val) - X =
        ∑ k : Fin 21, p k * (UL.meshPoint k.val - X) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2.1, one_mul]
    rw [hXsum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [unmScore, he, hb, post0_affine_G]
    field_simp
    ring
  dsimp only
  rw [hcomb]
  have hdiff_nn : 0 ≤ (∑ k : Fin 21, p k * UL.meshPoint k.val) - X := sub_nonneg.mpr hp.2.2.1
  have : 0 ≤ (49 / 100 * t) * UL.paperCostTable.evalBaseline q *
      ((∑ k : Fin 21, p k * UL.meshPoint k.val) - X) := by positivity
  linarith

theorem discUnmarked0_of_check
    (hall : ∀ m : Fin 20, ∃ bs, checkUnmSeg false m.val bs = true) :
    DiscUnmarked0 := by
  intro t ht q hq X hX p hp
  obtain ⟨m, htlo, hthi⟩ := t_seg_cover ht
  obtain ⟨bs, hchk⟩ := hall m
  obtain ⟨j, hj⟩ := exposureKnot_cover hq
  let S : Fin 12 → ℝ := fun i =>
    1000000000 * ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
      ∑ k : Fin 21, p τ e k *
        (49 / 100 * (UL.paperCostTable.evalAtKnot τ e i (UL.meshPoint k.val) -
            UL.paperCostTable.a i * UL.meshPoint k.val) -
          (1 - 49 / 100 * t) *
            ((post0 t e (UL.paperCostTable.evalAtKnot τ e i) (UL.meshPoint k.val) -
              UL.paperCostTable.evalAtKnot τ e i (UL.meshPoint k.val)) / t))
  have hq0 := knot_seg_quad (lineAt := fun i => unmKnotLine false m.val i (bs.getD i []))
    (S := S) hchk j hj (fun i => unmKnotLine_sound0 m i _ ht.1 htlo hthi hX.1 hX.2 p hp)
  dsimp only at hq0
  set xi := (q - UL.exposureKnot j.castSucc) /
    (UL.exposureKnot j.succ - UL.exposureKnot j.castSucc)
  have hle : t * ((1 - xi) * S j.castSucc + xi * S j.succ) ≤
      1000000000 * ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
        ∑ k : Fin 21, p τ e k * unmScore τ e e t q X (UL.meshPoint k.val) := by
    have hsum_le : ∀ (f0 f1 g : Fin 4 → Fin 2 → ℝ),
        (∀ τ e, t * ((1 - xi) * f0 τ e + xi * f1 τ e) ≤ g τ e) →
        t * ((1 - xi) * (1000000000 * ∑ τ, ∑ e, (arcW0 τ e : ℝ) * f0 τ e) +
          xi * (1000000000 * ∑ τ, ∑ e, (arcW0 τ e : ℝ) * f1 τ e)) ≤
        1000000000 * ∑ τ, ∑ e, (arcW0 τ e : ℝ) * g τ e := by
      intro f0 f1 g hfg
      have hl : t * ((1 - xi) * (1000000000 * ∑ τ, ∑ e, (arcW0 τ e : ℝ) * f0 τ e) +
          xi * (1000000000 * ∑ τ, ∑ e, (arcW0 τ e : ℝ) * f1 τ e)) =
          1000000000 * ∑ τ, ∑ e, (arcW0 τ e : ℝ) * (t * ((1 - xi) * f0 τ e + xi * f1 τ e)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun e _ => by ring
      rw [hl]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (hfg τ e) (Nat.cast_nonneg _)
    exact hsum_le _ _ _ fun τ e => unm_arc_interp_le τ e e j ht.1 hq hj (hp τ e)
  have hnn : 0 ≤ t * ((1 - xi) * S j.castSucc + xi * S j.succ) := mul_nonneg ht.1.le hq0
  linarith

theorem discUnmarked1_of_check
    (hall : ∀ m : Fin 20, ∃ bs, checkUnmSeg true m.val bs = true) :
    DiscUnmarked1 := by
  intro t ht q hq X hX p hp
  obtain ⟨m, htlo, hthi⟩ := t_seg_cover ht
  obtain ⟨bs, hchk⟩ := hall m
  obtain ⟨j, hj⟩ := exposureKnot_cover hq
  let S : Fin 12 → ℝ := fun i =>
    1000000000 * ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, (arcW1 τ eB pos : ℝ) *
      ∑ k : Fin 21, p τ eB pos k *
        (49 / 100 * (UL.paperCostTable.evalAtKnot τ eB i (UL.meshPoint k.val) -
            UL.paperCostTable.a i * UL.meshPoint k.val) -
          (1 - 49 / 100 * t) *
            ((post0 t pos (UL.paperCostTable.evalAtKnot τ eB i) (UL.meshPoint k.val) -
              UL.paperCostTable.evalAtKnot τ eB i (UL.meshPoint k.val)) / t))
  have hq0 := knot_seg_quad (lineAt := fun i => unmKnotLine true m.val i (bs.getD i []))
    (S := S) hchk j hj (fun i => unmKnotLine_sound1 m i _ ht.1 htlo hthi hX.1 hX.2 p hp)
  dsimp only at hq0
  set xi := (q - UL.exposureKnot j.castSucc) /
    (UL.exposureKnot j.succ - UL.exposureKnot j.castSucc)
  have hle : t * ((1 - xi) * S j.castSucc + xi * S j.succ) ≤
      1000000000 * ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, (arcW1 τ eB pos : ℝ) *
        ∑ k : Fin 21, p τ eB pos k * unmScore τ eB pos t q X (UL.meshPoint k.val) := by
    have hsum_le : ∀ (f0 f1 g : Fin 4 → Fin 2 → Fin 2 → ℝ),
        (∀ τ eB pos, t * ((1 - xi) * f0 τ eB pos + xi * f1 τ eB pos) ≤ g τ eB pos) →
        t * ((1 - xi) * (1000000000 * ∑ τ, ∑ eB, ∑ pos, (arcW1 τ eB pos : ℝ) * f0 τ eB pos) +
          xi * (1000000000 * ∑ τ, ∑ eB, ∑ pos, (arcW1 τ eB pos : ℝ) * f1 τ eB pos)) ≤
        1000000000 * ∑ τ, ∑ eB, ∑ pos, (arcW1 τ eB pos : ℝ) * g τ eB pos := by
      intro f0 f1 g hfg
      have hl : t * ((1 - xi) * (1000000000 * ∑ τ, ∑ eB, ∑ pos, (arcW1 τ eB pos : ℝ) * f0 τ eB pos) +
          xi * (1000000000 * ∑ τ, ∑ eB, ∑ pos, (arcW1 τ eB pos : ℝ) * f1 τ eB pos)) =
          1000000000 * ∑ τ, ∑ eB, ∑ pos,
            (arcW1 τ eB pos : ℝ) * (t * ((1 - xi) * f0 τ eB pos + xi * f1 τ eB pos)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun eB _ =>
          Finset.sum_congr rfl fun pos _ => by ring
      rw [hl]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun eB _ =>
        Finset.sum_le_sum fun pos _ =>
          mul_le_mul_of_nonneg_left (hfg τ eB pos) (Nat.cast_nonneg _)
    exact hsum_le _ _ _ fun τ eB pos => unm_arc_interp_le τ eB pos j ht.1 hq hj (hp τ eB pos)
  have hnn : 0 ≤ t * ((1 - xi) * S j.castSucc + xi * S j.succ) := mul_nonneg ht.1.le hq0
  linarith

end UL.Proof_clm_e1
