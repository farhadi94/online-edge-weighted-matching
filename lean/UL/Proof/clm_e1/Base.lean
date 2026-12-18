import UL.Proof.clm_e1.Spec
import UL.Proof.clm_e1.Checker
import UL.Proof.clm_e1.TableBridge
import UL.Proof.clm_v1.H1
import UL.Proof.clm_v1.H2
set_option autoImplicit false

namespace UL.Proof_clm_e1

/-! ### 1. Validity of `paperCostTable` (from `UL.Proof.clm_v1.H1`, `H2`) -/

private lemma evalAtKnot_valid (τ : Fin 4) (e : Fin 2) (j : Fin 12) :
    (0 ≤ UL.paperCostTable.a j ∧ UL.paperCostTable.a j ≤ 1) ∧
    (∀ v ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ UL.paperCostTable.a j * v ∧
      UL.paperCostTable.a j * v ≤ UL.paperCostTable.evalAtKnot τ e j v ∧
      UL.paperCostTable.evalAtKnot τ e j v ≤ 1) ∧
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun v => UL.paperCostTable.evalAtKnot τ e j v) ∧
    (∀ ⦃v v' : ℝ⦄, 0 ≤ v → v ≤ v' → v' ≤ 1 →
      0 ≤ UL.paperCostTable.evalAtKnot τ e j v' - UL.paperCostTable.evalAtKnot τ e j v ∧
        UL.paperCostTable.evalAtKnot τ e j v' - UL.paperCostTable.evalAtKnot τ e j v ≤ v' - v) := by
  have ha := UL.Proof_clm_v1.paperCostTable_a_bounds j
  refine ⟨ha, fun v hv => ?_, ?_, fun v v' hv0 hvv' hv'1 => ?_⟩
  · exact UL.Proof_clm_v1.meshInterp_bounds_of_discrete (UL.Proof_clm_v1.knotFn τ e j)
      (UL.paperCostTable.a j) ha.1 (UL.Proof_clm_v1.knotFn_low τ e j)
      (UL.Proof_clm_v1.knotFn_up τ e j) hv.1 hv.2
  · exact UL.Proof_clm_v1.meshInterp_convexOn_of_convex (UL.Proof_clm_v1.knotFn τ e j)
      (UL.Proof_clm_v1.knotFn_convex τ e j)
  · exact UL.Proof_clm_v1.meshInterp_slopes_of_convex (UL.Proof_clm_v1.knotFn τ e j)
      (UL.Proof_clm_v1.knotFn_slope_nonneg τ e j) (UL.Proof_clm_v1.knotFn_slope_le_one τ e j)
      (UL.Proof_clm_v1.knotFn_convex τ e j) hv0 hvv' hv'1

private lemma eval_valid_at_q (τ : Fin 4) (e : Fin 2) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) UL.maxExposure) :
    (0 ≤ UL.paperCostTable.evalBaseline q ∧ UL.paperCostTable.evalBaseline q ≤ 1) ∧
    (∀ v ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ UL.paperCostTable.evalBaseline q * v ∧
      UL.paperCostTable.evalBaseline q * v ≤ UL.paperCostTable.eval τ e q v ∧
      UL.paperCostTable.eval τ e q v ≤ 1) ∧
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun v => UL.paperCostTable.eval τ e q v) ∧
    (∀ v v' : ℝ, 0 ≤ v → v ≤ v' → v' ≤ 1 →
      0 ≤ UL.paperCostTable.eval τ e q v' - UL.paperCostTable.eval τ e q v ∧
        UL.paperCostTable.eval τ e q v' - UL.paperCostTable.eval τ e q v ≤ v' - v) := by
  rcases UL.Proof_clm_v1.exposureInterp_cases UL.Proof_clm_v1.exposureKnot_strictMono
      UL.Proof_clm_v1.exposureKnot_zero UL.Proof_clm_v1.exposureKnot_last hq with
    ⟨_, hfun⟩ | ⟨_, hfun⟩ | ⟨j, t, ht0, ht1, hfun⟩
  · have hb0 : UL.paperCostTable.evalBaseline q = UL.paperCostTable.a 0 := hfun _
    have he0 : ∀ v, UL.paperCostTable.eval τ e q v = UL.paperCostTable.evalAtKnot τ e 0 v :=
      fun _ => hfun _
    simp only [hb0, he0]
    obtain ⟨ha, hb, hc, hs⟩ := evalAtKnot_valid τ e 0
    exact ⟨ha, hb, hc, fun v v' => @hs v v'⟩
  · have hb0 : UL.paperCostTable.evalBaseline q = UL.paperCostTable.a 11 := hfun _
    have he0 : ∀ v, UL.paperCostTable.eval τ e q v = UL.paperCostTable.evalAtKnot τ e 11 v :=
      fun _ => hfun _
    simp only [hb0, he0]
    obtain ⟨ha, hb, hc, hs⟩ := evalAtKnot_valid τ e 11
    exact ⟨ha, hb, hc, fun v v' => @hs v v'⟩
  · have hb0 : UL.paperCostTable.evalBaseline q =
        (1 - t) * UL.paperCostTable.a j.castSucc + t * UL.paperCostTable.a j.succ := hfun _
    have he0 : ∀ v, UL.paperCostTable.eval τ e q v =
        (1 - t) * UL.paperCostTable.evalAtKnot τ e j.castSucc v +
          t * UL.paperCostTable.evalAtKnot τ e j.succ v := fun _ => hfun _
    simp only [hb0, he0]
    obtain ⟨ha0, hb0', hc0, hs0⟩ := evalAtKnot_valid τ e j.castSucc
    obtain ⟨ha1, hb1', hc1, hs1⟩ := evalAtKnot_valid τ e j.succ
    obtain ⟨ha, hb, hc, hs⟩ := UL.Proof_clm_v1.qInterp_preserves_def52 ht0 ht1
      ha0 ha1 hb0' hb1' hc0 hc1 hs0 hs1
    exact ⟨ha, hb, hc, fun v v' => @hs v v'⟩

theorem paperCostTable_valid : UL.paperCostTable.Valid := by
  refine ⟨fun τ e => UL.Proof_clm_v1.paperCostTable_F_zero τ e,
    fun q hq => (eval_valid_at_q 0 0 hq).1,
    fun τ e q hq => (eval_valid_at_q τ e hq).2⟩

theorem maxExposure_eq : UL.maxExposure = 7 / 2 := by
  simp [UL.maxExposure, UL.maxExposureQ, UL.exposureKnotsQ]
  norm_num

/-! ### 2. `Int` / `Bool` helper lemmas -/

theorem intNonneg_eq_true {x : Int} : intNonneg x = true ↔ 0 ≤ x := by
  cases x with
  | ofNat n => simp [intNonneg]
  | negSucc n => simp [intNonneg]

theorem intMin_eq (a b : Int) : intMin a b = min a b := by
  unfold intMin
  cases h : intNonneg (b - a) with
  | true =>
    have := intNonneg_eq_true.mp h
    simp [min_eq_left (by omega : a ≤ b)]
  | false =>
    have : ¬ (0 ≤ b - a) := fun hc => by rw [intNonneg_eq_true.mpr hc] at h; cases h
    simp [min_eq_right (by omega : b ≤ a)]

theorem intEq_eq_true {a b : Int} : intEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [intEq, Nat.beq_eq]

theorem Line3.beq_eq_true {x y : Line3} : x.beq y = true ↔ x = y := by
  cases x; cases y
  simp [Line3.beq, Bool.and_eq_true, intEq_eq_true, and_assoc]

theorem EdgeLines.beq_eq_true {x y : EdgeLines} : x.beq y = true ↔ x = y := by
  cases x; cases y
  simp [EdgeLines.beq, Bool.and_eq_true, Line3.beq_eq_true, and_assoc]

theorem int_ediv_le_real (a : Int) {b : Nat} (hb : 0 < b) :
    ((a / Int.ofNat b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbZ : (0 : Int) < (b : Int) := by omega
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  have h : (a / (b : Int)) * (b : Int) ≤ a := Int.ediv_mul_le a hbZ.ne'
  have hR : ((a / (b : Int) : Int) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
  simpa [Int.ofNat_eq_natCast] using hR

theorem nat_div_le_real (a : Nat) {b : Nat} (hb : 0 < b) :
    ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

theorem real_lt_nat_div_add_one (a : Nat) {b : Nat} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b : Nat) : ℝ) + 1 := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h : a < (a / b + 1) * b := by
    have h1 := Nat.div_add_mod a b
    have h2 := Nat.mod_lt a hb
    have h3 : (a / b + 1) * b = b * (a / b) + b := by ring
    omega
  have hR : (a : ℝ) ≤ (((a / b + 1) * b : Nat) : ℝ) := by exact_mod_cast h.le
  push_cast at hR
  linarith

theorem minLoop_le (f : Nat → Int) :
    ∀ (n : Nat) (acc : Int),
      minLoop f n acc ≤ acc ∧ ∀ k, 1 ≤ k → k ≤ n → minLoop f n acc ≤ f k
  | 0, acc => ⟨le_rfl, fun k hk1 hk2 => by omega⟩
  | n + 1, acc => by
    simp only [minLoop, intMin_eq]
    obtain ⟨h1, h2⟩ := minLoop_le f n (min acc (f (n + 1)))
    refine ⟨h1.trans (min_le_left _ _), fun k hk1 hk2 => ?_⟩
    rcases eq_or_lt_of_le hk2 with rfl | hlt
    · exact h1.trans (min_le_right _ _)
    · exact h2 k hk1 (by omega)

theorem min21_le (f : Nat → Int) (k : Fin 21) : min21 f ≤ f k.val := by
  obtain ⟨h0, h1⟩ := minLoop_le f 20 (f 0)
  rcases Nat.eq_zero_or_pos k.val with hk | hk
  · simpa [min21, hk] using h0
  · exact h1 k.val hk (by omega)

theorem minLoop4_le (f : Nat → Int4) :
    ∀ (n : Nat) (acc : Int4),
      ((minLoop4 f n acc).x0 ≤ acc.x0 ∧ (minLoop4 f n acc).x1 ≤ acc.x1 ∧
       (minLoop4 f n acc).x2 ≤ acc.x2 ∧ (minLoop4 f n acc).x3 ≤ acc.x3) ∧
      ∀ k, 1 ≤ k → k ≤ n →
        (minLoop4 f n acc).x0 ≤ (f k).x0 ∧ (minLoop4 f n acc).x1 ≤ (f k).x1 ∧
        (minLoop4 f n acc).x2 ≤ (f k).x2 ∧ (minLoop4 f n acc).x3 ≤ (f k).x3
  | 0, acc => ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, fun k hk1 hk2 => by omega⟩
  | n + 1, acc => by
    simp only [minLoop4]
    obtain ⟨⟨a0, a1, a2, a3⟩, h2⟩ := minLoop4_le f n (Int4.min acc (f (n + 1)))
    simp only [Int4.min, intMin_eq] at a0 a1 a2 a3 h2 ⊢
    refine ⟨⟨a0.trans (min_le_left _ _), a1.trans (min_le_left _ _),
             a2.trans (min_le_left _ _), a3.trans (min_le_left _ _)⟩,
            fun k hk1 hk2 => ?_⟩
    rcases eq_or_lt_of_le hk2 with rfl | hlt
    · exact ⟨a0.trans (min_le_right _ _), a1.trans (min_le_right _ _),
             a2.trans (min_le_right _ _), a3.trans (min_le_right _ _)⟩
    · exact h2 k hk1 (by omega)

theorem min21_4_le (f : Nat → Int4) (k : Fin 21) :
    (min21_4 f).x0 ≤ (f k.val).x0 ∧ (min21_4 f).x1 ≤ (f k.val).x1 ∧
    (min21_4 f).x2 ≤ (f k.val).x2 ∧ (min21_4 f).x3 ≤ (f k.val).x3 := by
  obtain ⟨h0, h1⟩ := minLoop4_le f 20 (f 0)
  rcases Nat.eq_zero_or_pos k.val with hk | hk
  · simpa [min21_4, hk] using h0
  · exact h1 k.val hk (by omega)

/-! ### 3. `exposureInterp`, `exposureLower`, `exposureUpper`, `meanLo`, `meanHi` -/

theorem exposureInterp_eq_on_seg (g : Fin 12 → ℝ) (j : Fin 11) {q : ℝ}
    (hlo : UL.exposureKnot j.castSucc ≤ q) (hhi : q ≤ UL.exposureKnot j.succ) :
    let w := (q - UL.exposureKnot j.castSucc) /
      (UL.exposureKnot j.succ - UL.exposureKnot j.castSucc)
    UL.exposureInterp g q = (1 - w) * g j.castSucc + w * g j.succ := by
  have hmono := UL.Proof_clm_v1.exposureKnot_strictMono
  have hlt : UL.exposureKnot j.castSucc < UL.exposureKnot j.succ := hmono Fin.castSucc_lt_succ
  have hden : UL.exposureKnot j.succ - UL.exposureKnot j.castSucc ≠ 0 := (sub_pos.mpr hlt).ne'
  dsimp only
  rcases eq_or_lt_of_le hhi with rfl | hqlt
  · -- q = exposureKnot j.succ
    rw [div_self hden, sub_self, zero_mul, one_mul, zero_add]
    have hnot0 : ¬ UL.exposureKnot j.succ ≤ UL.exposureKnot 0 := by
      have : (0 : Fin 12) < j.succ := Fin.succ_pos j
      exact not_le.mpr (hmono this)
    by_cases hj10 : j.val = 10
    · have hjs : j.succ = 11 := by ext; simp [hj10]
      rw [hjs] at hnot0
      simp [UL.exposureInterp, hnot0, hjs]
    · have hjs_lt : j.succ < 11 := by
        change j.val + 1 < 11; omega
      have hnot11 : ¬ UL.exposureKnot 11 ≤ UL.exposureKnot j.succ :=
        not_le.mpr (hmono hjs_lt)
      let j1 : Fin 11 := ⟨j.val + 1, by omega⟩
      have hj1c : j1.castSucc = j.succ := by ext; rfl
      simp only [UL.exposureInterp, hnot0, hnot11, ↓reduceIte]
      rw [Finset.sum_eq_single j1]
      · have h1 : UL.exposureKnot j1.castSucc ≤ UL.exposureKnot j.succ := by rw [hj1c]
        have h2 : UL.exposureKnot j.succ < UL.exposureKnot j1.succ := by
          rw [← hj1c]; exact hmono Fin.castSucc_lt_succ
        simp [h1, h2, hj1c]
      · intro i _ hine
        have hc : ¬ (UL.exposureKnot i.castSucc ≤ UL.exposureKnot j.succ ∧
            UL.exposureKnot j.succ < UL.exposureKnot i.succ) := by
          rintro ⟨ha, hb⟩
          rcases lt_or_gt_of_ne hine with h | h
          · have : i.succ ≤ j1.castSucc := Fin.succ_le_castSucc_iff.mpr h
            rw [hj1c] at this
            exact not_le.mpr hb (hmono.monotone this)
          · have : j1.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr h
            have h3 : UL.exposureKnot j.succ < UL.exposureKnot j1.succ := by
              rw [← hj1c]; exact hmono Fin.castSucc_lt_succ
            linarith [hmono.monotone this]
        simp [hc]
      · intro h; exact absurd (Finset.mem_univ j1) h
  · by_cases hq0 : q ≤ UL.exposureKnot 0
    · have hj0 : j = 0 := by
        by_contra hne
        have : (0 : Fin 12) < j.castSucc := by
          change 0 < j.val; omega
        linarith [hmono this]
      subst hj0
      have hqe : q = UL.exposureKnot (0 : Fin 11).castSucc := le_antisymm hq0 hlo
      simp [UL.exposureInterp, hqe]
    · have hnot11 : ¬ UL.exposureKnot 11 ≤ q := by
        have : j.succ ≤ 11 := by change j.val + 1 ≤ 11; omega
        linarith [hmono.monotone this]
      simp only [UL.exposureInterp, hq0, hnot11, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp [hlo, hqlt]
      · intro i _ hine
        have hc : ¬ (UL.exposureKnot i.castSucc ≤ q ∧ q < UL.exposureKnot i.succ) := by
          rintro ⟨ha, hb⟩
          rcases lt_or_gt_of_ne hine with h | h
          · linarith [hmono.monotone (Fin.succ_le_castSucc_iff.mpr h)]
          · linarith [hmono.monotone (Fin.succ_le_castSucc_iff.mpr h)]
        simp [hc]
      · intro h; exact absurd (Finset.mem_univ j) h

theorem exposureInterp_at_knot (g : Fin 12 → ℝ) (j : Fin 12) :
    UL.exposureInterp g (UL.exposureKnot j) = g j := by
  by_cases h : j.val < 11
  · let j' : Fin 11 := ⟨j.val, h⟩
    have hc : j'.castSucc = j := by ext; rfl
    have hlt := UL.Proof_clm_v1.exposureKnot_strictMono (Fin.castSucc_lt_succ (i := j'))
    have he := exposureInterp_eq_on_seg g j' (q := UL.exposureKnot j) (by rw [hc]) (by rw [← hc]; exact hlt.le)
    simpa [hc] using he
  · have hj11 : j = 11 := by ext; have := j.isLt; omega
    subst hj11
    have hnot0 : ¬ UL.exposureKnot 11 ≤ UL.exposureKnot 0 :=
      not_le.mpr (UL.Proof_clm_v1.exposureKnot_strictMono (by decide))
    simp [UL.exposureInterp, hnot0]

theorem exposureInterp_affine_on_seg (g : Fin 12 → ℝ) (j : Fin 11) {q0 q1 lam : ℝ}
    (h0 : q0 ∈ Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ))
    (h1 : q1 ∈ Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ))
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    UL.exposureInterp g ((1 - lam) * q0 + lam * q1) =
      (1 - lam) * UL.exposureInterp g q0 + lam * UL.exposureInterp g q1 := by
  have hq : (1 - lam) * q0 + lam * q1 ∈
      Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ) :=
    ⟨by nlinarith [h0.1, h1.1, hlam.1, hlam.2], by nlinarith [h0.2, h1.2, hlam.1, hlam.2]⟩
  rw [exposureInterp_eq_on_seg g j hq.1 hq.2,
      exposureInterp_eq_on_seg g j h0.1 h0.2,
      exposureInterp_eq_on_seg g j h1.1 h1.2]
  have hlt := UL.Proof_clm_v1.exposureKnot_strictMono (Fin.castSucc_lt_succ (i := j))
  have hden : UL.exposureKnot j.succ - UL.exposureKnot j.castSucc ≠ 0 := (sub_pos.mpr hlt).ne'
  field_simp
  ring

theorem exposureKnot_cover {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (7 / 2)) :
    ∃ j : Fin 11, q ∈ Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ) := by
  have h0 : UL.exposureKnot 0 = 0 := UL.Proof_clm_v1.exposureKnot_zero
  have h11 : UL.exposureKnot 11 = 7 / 2 := by
    rw [UL.Proof_clm_v1.exposureKnot_last, maxExposure_eq]
  have aux : ∀ n : Nat, (hn : n ≤ 11) → UL.exposureKnot 0 ≤ q →
      q ≤ UL.exposureKnot ⟨n, by omega⟩ → 0 < n →
      ∃ j : Fin 11, q ∈ Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ) := by
    intro n
    induction n with
    | zero => intro _ _ _ h; omega
    | succ k ih =>
      intro hk hlo hhi _
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact ⟨0, hlo, hhi⟩
      · by_cases hmid : q ≤ UL.exposureKnot ⟨k, by omega⟩
        · exact ih (by omega) hlo hmid hkpos
        · exact ⟨⟨k, by omega⟩, le_of_not_ge hmid, hhi⟩
  exact aux 11 le_rfl (by linarith [hq.1]) (by change q ≤ UL.exposureKnot 11; linarith [hq.2]) (by omega)

theorem exposureLower_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ UL.exposureLower q := by
  unfold UL.exposureLower
  have : Real.exp (-q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

theorem exposureLower_concave : ConcaveOn ℝ Set.univ UL.exposureLower := by
  have h1 : ConvexOn ℝ Set.univ (fun q : ℝ => Real.exp (-q)) := by
    simpa [Function.comp_def] using convexOn_exp.comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  exact (h1.neg.add_const 1).congr fun q _ => by simp [UL.exposureLower]; ring

theorem exposureLower_ge_affine {q0 q1 lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (1 - lam) * UL.exposureLower q0 + lam * UL.exposureLower q1 ≤
      UL.exposureLower ((1 - lam) * q0 + lam * q1) := by
  have h := exposureLower_concave.2 (Set.mem_univ q0) (Set.mem_univ q1)
    (sub_nonneg.mpr hlam.2) hlam.1 (by ring)
  simpa [smul_eq_mul] using h

theorem exposureUpper_affine_on_seg (j : Fin 11) {q0 q1 lam : ℝ}
    (h0 : q0 ∈ Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ))
    (h1 : q1 ∈ Set.Icc (UL.exposureKnot j.castSucc) (UL.exposureKnot j.succ))
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    UL.exposureUpper ((1 - lam) * q0 + lam * q1) =
      (1 - lam) * UL.exposureUpper q0 + lam * UL.exposureUpper q1 := by
  have hmono := UL.Proof_clm_v1.exposureKnot_strictMono.monotone
  have hk7 : UL.exposureKnot 7 = 1 := by simp [UL.exposureKnot, UL.exposureKnotsQ]
  unfold UL.exposureUpper
  by_cases hj : j.val < 7
  · have hs : UL.exposureKnot j.succ ≤ 1 := by
      rw [← hk7]; exact hmono (by change j.val + 1 ≤ 7; omega)
    have hq0 : q0 ≤ 1 := h0.2.trans hs
    have hq1 : q1 ≤ 1 := h1.2.trans hs
    have hq : (1 - lam) * q0 + lam * q1 ≤ 1 := by nlinarith [hlam.1, hlam.2]
    rw [min_eq_right hq, min_eq_right hq0, min_eq_right hq1]
  · have hc : 1 ≤ UL.exposureKnot j.castSucc := by
      rw [← hk7]; exact hmono (by change 7 ≤ j.val; omega)
    have hq0 : 1 ≤ q0 := hc.trans h0.1
    have hq1 : 1 ≤ q1 := hc.trans h1.1
    have hq : 1 ≤ (1 - lam) * q0 + lam * q1 := by nlinarith [hlam.1, hlam.2]
    rw [min_eq_left hq, min_eq_left hq0, min_eq_left hq1]
    ring

private lemma hornerExp_ge (pn pd : Nat) :
    ∀ n acc, KEXP ≤ acc → KEXP ≤ hornerExp pn pd n acc
  | 0, acc, h => h
  | k + 1, acc, _ => hornerExp_ge pn pd k _ (Nat.le_add_right _ _)

private lemma hornerExp_le (pn : Nat) {pd : Nat} (hpd : 0 < pd) :
    ∀ (n acc : Nat),
      (hornerExp pn pd n acc : ℝ) / (KEXP : ℝ) ≤
        (∑ j ∈ Finset.range n, ((pn : ℝ) / (pd : ℝ)) ^ j / (j.factorial : ℝ)) +
          ((pn : ℝ) / (pd : ℝ)) ^ n / (n.factorial : ℝ) * ((acc : ℝ) / (KEXP : ℝ))
  | 0, acc => by simp [hornerExp]
  | k + 1, acc => by
    simp only [hornerExp]
    set q : ℝ := (pn : ℝ) / (pd : ℝ)
    set acc' : Nat := KEXP + acc * pn / (pd * (k + 1))
    have hK : (0 : ℝ) < (KEXP : ℝ) := by norm_num [KEXP]
    have hden : 0 < pd * (k + 1) := Nat.mul_pos hpd (Nat.succ_pos k)
    have hacc' : (acc' : ℝ) / (KEXP : ℝ) ≤ 1 + ((acc : ℝ) / (KEXP : ℝ)) * q / ((k + 1 : Nat) : ℝ) := by
      have hd := nat_div_le_real (acc * pn) hden
      have h1 : (acc' : ℝ) = (KEXP : ℝ) + ((acc * pn / (pd * (k + 1)) : Nat) : ℝ) := by
        simp [acc']
      rw [h1, add_div, div_self hK.ne']
      have h2 : ((acc * pn / (pd * (k + 1)) : Nat) : ℝ) / (KEXP : ℝ) ≤
          ((acc * pn : Nat) : ℝ) / ((pd * (k + 1) : Nat) : ℝ) / (KEXP : ℝ) :=
        div_le_div_of_nonneg_right hd hK.le
      refine add_le_add le_rfl (h2.trans_eq ?_)
      have hpdR : (pd : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpd.ne'
      have hk1R : ((k : ℝ) + 1) ≠ 0 := by positivity
      simp only [q]; push_cast; field_simp
    have ih := hornerExp_le pn hpd k acc'
    have hq0 : 0 ≤ q := by positivity
    have hcoef : 0 ≤ q ^ k / (k.factorial : ℝ) := by positivity
    calc (hornerExp pn pd k acc' : ℝ) / (KEXP : ℝ)
        ≤ (∑ j ∈ Finset.range k, q ^ j / (j.factorial : ℝ)) +
            q ^ k / (k.factorial : ℝ) * ((acc' : ℝ) / (KEXP : ℝ)) := ih
      _ ≤ (∑ j ∈ Finset.range k, q ^ j / (j.factorial : ℝ)) +
            q ^ k / (k.factorial : ℝ) * (1 + ((acc : ℝ) / (KEXP : ℝ)) * q / ((k + 1 : Nat) : ℝ)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hacc' hcoef)
      _ = (∑ j ∈ Finset.range (k + 1), q ^ j / (j.factorial : ℝ)) +
            q ^ (k + 1) / ((k + 1).factorial : ℝ) * ((acc : ℝ) / (KEXP : ℝ)) := by
          rw [Finset.sum_range_succ, Nat.factorial_succ, pow_succ]
          have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hk1R : ((k : ℝ) + 1) ≠ 0 := by positivity
          push_cast
          rw [add_assoc]
          congr 1
          field_simp

theorem meanLo_le (pn : Nat) {pd : Nat} (hpd : 0 < pd) :
    (meanLo pn pd : ℝ) / (COORD : ℝ) ≤ 20 * UL.exposureLower ((pn : ℝ) / (pd : ℝ)) := by
  set acc := hornerExp pn pd 16 KEXP
  have hK : (0 : ℝ) < (KEXP : ℝ) := by norm_num [KEXP]
  have hC : (0 : ℝ) < (COORD : ℝ) := by norm_num [COORD]
  have hacc_ge : KEXP ≤ acc := hornerExp_ge pn pd 16 KEXP le_rfl
  have hacc_pos : 0 < acc := lt_of_lt_of_le (by decide : 0 < KEXP) hacc_ge
  have haccR : (0 : ℝ) < (acc : ℝ) := Nat.cast_pos.mpr hacc_pos
  have hq0 : (0 : ℝ) ≤ (pn : ℝ) / (pd : ℝ) := by positivity
  have hexp : (acc : ℝ) / (KEXP : ℝ) ≤ Real.exp ((pn : ℝ) / (pd : ℝ)) := by
    have h1 := hornerExp_le pn hpd 16 KEXP
    rw [div_self hK.ne', mul_one, ← Finset.sum_range_succ] at h1
    exact h1.trans (Real.sum_le_exp_of_nonneg hq0 17)
  have hinv : Real.exp (-((pn : ℝ) / (pd : ℝ))) ≤ (KEXP : ℝ) / (acc : ℝ) := by
    rw [Real.exp_neg, ← inv_div (acc : ℝ) (KEXP : ℝ)]
    exact inv_anti₀ (div_pos haccR hK) hexp
  have hd := nat_div_le_real (20 * COORD * (acc - KEXP)) hacc_pos
  have hsub : ((acc - KEXP : Nat) : ℝ) = (acc : ℝ) - (KEXP : ℝ) := Nat.cast_sub hacc_ge
  calc (meanLo pn pd : ℝ) / (COORD : ℝ)
      ≤ ((20 * COORD * (acc - KEXP) : Nat) : ℝ) / (acc : ℝ) / (COORD : ℝ) :=
        div_le_div_of_nonneg_right hd hC.le
    _ = 20 * (1 - (KEXP : ℝ) / (acc : ℝ)) := by
        push_cast [hsub]; field_simp
    _ ≤ 20 * UL.exposureLower ((pn : ℝ) / (pd : ℝ)) := by
        unfold UL.exposureLower; linarith

private lemma le_meanHi_aux (C pn pd : Nat) (hC0 : 0 < C) (hpd : 0 < pd) :
    20 * UL.exposureUpper ((pn : ℝ) / (pd : ℝ)) ≤
      ((cond (Nat.ble pd pn) (20 * C) ((20 * C * pn + pd - 1) / pd) : Nat) : ℝ) / (C : ℝ) := by
  have hC : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC0
  have hpdR : (0 : ℝ) < (pd : ℝ) := Nat.cast_pos.mpr hpd
  unfold UL.exposureUpper
  cases h : Nat.ble pd pn with
  | true =>
    have hle : pd ≤ pn := Nat.ble_eq.mp h
    have h1 : (1 : ℝ) ≤ (pn : ℝ) / (pd : ℝ) := (one_le_div hpdR).mpr (Nat.cast_le.mpr hle)
    rw [cond_true, min_eq_left h1, Nat.cast_mul, Nat.cast_ofNat, mul_one,
      mul_div_cancel_right₀ _ hC.ne']
  | false =>
    have hlt : pn ≤ pd := by
      have : ¬ pd ≤ pn := fun hc => by rw [Nat.ble_eq.mpr hc] at h; cases h
      exact Nat.le_of_lt (Nat.lt_of_not_ge this)
    have h1 : (pn : ℝ) / (pd : ℝ) ≤ 1 := (div_le_one hpdR).mpr (Nat.cast_le.mpr hlt)
    rw [cond_false, min_eq_right h1, le_div_iff₀ hC]
    have hceil_gen : ∀ a : Nat, a ≤ ((a + pd - 1) / pd) * pd := by
      intro a
      have hm := Nat.div_add_mod (a + pd - 1) pd
      have hml := Nat.mod_lt (a + pd - 1) hpd
      rw [Nat.mul_comm]
      omega
    have hR : ((20 * C * pn : Nat) : ℝ) ≤
        ((((20 * C * pn + pd - 1) / pd) * pd : Nat) : ℝ) :=
      Nat.cast_le.mpr (hceil_gen (20 * C * pn))
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul] at hR
    have heq : 20 * ((pn : ℝ) / (pd : ℝ)) * (C : ℝ) = 20 * (C : ℝ) * (pn : ℝ) / (pd : ℝ) := by
      ring
    rw [heq, div_le_iff₀ hpdR]
    exact hR

theorem le_meanHi (pn : Nat) {pd : Nat} (hpd : 0 < pd) :
    20 * UL.exposureUpper ((pn : ℝ) / (pd : ℝ)) ≤ (meanHi pn pd : ℝ) / (COORD : ℝ) :=
  le_meanHi_aux COORD pn pd (by decide) hpd

/-! ### 4. `meshInterp`, `blendNat`, `interpPhase`, `interpPost` -/

theorem meshPoint_mem_Icc (k : Fin 21) : UL.meshPoint k.val ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [UL.meshPoint, UL.meshN, Set.mem_Icc]
  have hk : (k.val : ℝ) ≤ 20 := by exact_mod_cast (by omega : k.val ≤ 20)
  exact ⟨by positivity, by norm_num; linarith⟩

theorem meshInterp_at_knot (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ 20) :
    UL.meshInterp f (UL.meshPoint k) = f k := by
  by_cases hlt : k < 20
  · have h := UL.Proof_clm_v1.meshInterp_eq_segLine f (m := k) (by simpa [UL.meshN] using hlt)
      le_rfl (by simp [UL.meshPoint, UL.meshN]; linarith)
    simpa [UL.Proof_clm_v1.segLine] using h
  · have hk20 : k = 20 := by omega
    subst hk20
    have h := UL.Proof_clm_v1.meshInterp_eq_segLine f (m := 19) (by norm_num [UL.meshN])
      (r := UL.meshPoint 20) (by norm_num [UL.meshPoint, UL.meshN]) le_rfl
    rw [h]
    simp [UL.Proof_clm_v1.segLine, UL.meshPoint, UL.meshN]
    ring

theorem evalAtKnot_at_meshPoint (τ : Fin 4) (e : Fin 2) (j : Fin 12) (k : Fin 21) :
    UL.paperCostTable.evalAtKnot τ e j (UL.meshPoint k.val) =
      (((getPhase j.val).get (τ.val * 2 + e.val)).get k.val : ℝ) / 1000000000 := by
  unfold UL.CostTable.evalAtKnot
  rw [meshInterp_at_knot _ (by omega : k.val ≤ 20)]
  simp only [k.isLt, ↓reduceDIte]
  exact paperCostTable_F_eq τ e j k

theorem eval_eq_meshInterp (τ : Fin 4) (e : Fin 2) (q : ℝ) (v : ℝ) :
    UL.paperCostTable.eval τ e q v =
      UL.meshInterp (fun k => if hk : k < 21 then
        UL.paperCostTable.eval τ e q (UL.meshPoint k) else 0) v := by
  -- Use linearity of exposureInterp and meshInterp!
  have hlin : ∀ (g : Fin 12 → ℕ → ℝ) (v : ℝ),
      UL.exposureInterp (fun j => UL.meshInterp (g j) v) q =
        UL.meshInterp (fun k => UL.exposureInterp (fun j => g j k) q) v := by
    intro g v
    unfold UL.exposureInterp UL.meshInterp
    split_ifs with h0 h1
    · rfl
    · rfl
    · symm
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      · simp
  change UL.exposureInterp (fun j => UL.meshInterp _ v) q = _
  rw [hlin]
  congr 1
  ext k
  by_cases hk : k < 21
  · simp only [hk, ↓reduceDIte, UL.CostTable.eval, UL.CostTable.evalAtKnot]
    congr 1; ext j
    rw [meshInterp_at_knot _ (by omega : k ≤ 20)]
    simp [hk]
  · simp only [hk, ↓reduceDIte, UL.exposureInterp]
    split_ifs <;> simp

theorem blendNat_eq (f : ℕ → ℝ) (r : Row21) (S : ℝ)
    (hf : ∀ k : Fin 21, S * f k.val = (r.get k.val : ℝ))
    (mass idx : Nat) (hidx : idx ≤ 20 * mass) :
    (mass : ℝ) * (S * UL.meshInterp f ((idx : ℝ) / (20 * (mass : ℝ)))) =
      (blendNat r mass idx : ℝ) := by
  unfold blendNat
  cases hm : Nat.beq mass 0 with
  | true =>
    have hm0 : mass = 0 := Nat.beq_eq.mp hm
    simp [hm0]
  | false =>
    have hmpos : 0 < mass := by
      have : mass ≠ 0 := fun h => by rw [Nat.beq_eq.mpr h] at hm; cases hm
      omega
    have hmR : (0 : ℝ) < (mass : ℝ) := Nat.cast_pos.mpr hmpos
    set q := idx / mass
    set rem := idx % mass
    have hdm : mass * q + rem = idx := Nat.div_add_mod idx mass
    have hrem_lt : rem < mass := Nat.mod_lt idx hmpos
    simp only [cond_false]
    cases hr : Nat.beq rem 0 with
    | true =>
      have hr0 : rem = 0 := Nat.beq_eq.mp hr
      have hq20 : q ≤ 20 := by
        have : mass * q ≤ mass * 20 := by linarith [Nat.mul_comm 20 mass]
        exact Nat.le_of_mul_le_mul_left this hmpos
      have harg : (idx : ℝ) / (20 * (mass : ℝ)) = UL.meshPoint q := by
        have hidx' : (idx : ℝ) = (mass : ℝ) * (q : ℝ) := by
          have : idx = mass * q := by omega
          exact_mod_cast this
        simp only [UL.meshPoint, UL.meshN, hidx']
        push_cast; field_simp
      simp only [cond_true, harg, meshInterp_at_knot f hq20]
      rw [hf ⟨q, by omega⟩]
      push_cast; rfl
    | false =>
      have hrpos : 0 < rem := by
        have : rem ≠ 0 := fun h => by rw [Nat.beq_eq.mpr h] at hr; cases hr
        omega
      have hq_lt : q < 20 := by
        by_contra hge
        have : 20 * mass ≤ mass * q := by
          rw [Nat.mul_comm 20 mass]; exact Nat.mul_le_mul_left mass (by omega)
        omega
      have hidxR : (idx : ℝ) = (mass : ℝ) * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hdm.symm
      have hremR : (rem : ℝ) < (mass : ℝ) := by exact_mod_cast hrem_lt
      have hlo : UL.meshPoint q ≤ (idx : ℝ) / (20 * (mass : ℝ)) := by
        simp only [UL.meshPoint, UL.meshN]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) rem]
      have hhi : (idx : ℝ) / (20 * (mass : ℝ)) ≤ UL.meshPoint (q + 1) := by
        simp only [UL.meshPoint, UL.meshN]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        push_cast; nlinarith
      rw [UL.Proof_clm_v1.meshInterp_eq_segLine f (by simpa [UL.meshN] using hq_lt) hlo hhi]
      simp only [cond_false, UL.Proof_clm_v1.segLine, UL.meshPoint, UL.meshN]
      have hfq := hf ⟨q, by omega⟩
      have hfq1 := hf ⟨q + 1, by omega⟩
      have hsub : ((mass - rem : Nat) : ℝ) = (mass : ℝ) - (rem : ℝ) := Nat.cast_sub hrem_lt.le
      push_cast [hsub]
      have hcalc : (mass : ℝ) * (S * (f q + 20 * (f (q + 1) - f q) *
          ((idx : ℝ) / (20 * (mass : ℝ)) - (q : ℝ) / 20))) =
          ((mass : ℝ) - (rem : ℝ)) * (S * f q) + (rem : ℝ) * (S * f (q + 1)) := by
        rw [hidxR]; field_simp; ring
      rw [hcalc, hfq, hfq1]

theorem blendNat_ge_of_le (f : ℕ → ℝ) (r : Row21) (S : ℝ)
    (hf : ∀ k : Fin 21, S * f k.val ≤ (r.get k.val : ℝ) + 1)
    (mass idx : Nat) (hidx : idx ≤ 20 * mass) :
    (mass : ℝ) * (S * UL.meshInterp f ((idx : ℝ) / (20 * (mass : ℝ)))) ≤
      (blendNat r mass idx : ℝ) + (mass : ℝ) := by
  unfold blendNat
  cases hm : Nat.beq mass 0 with
  | true =>
    have hm0 : mass = 0 := Nat.beq_eq.mp hm
    simp [hm0]
  | false =>
    have hmpos : 0 < mass := by
      have : mass ≠ 0 := fun h => by rw [Nat.beq_eq.mpr h] at hm; cases hm
      omega
    have hmR : (0 : ℝ) < (mass : ℝ) := Nat.cast_pos.mpr hmpos
    set q := idx / mass
    set rem := idx % mass
    have hdm : mass * q + rem = idx := Nat.div_add_mod idx mass
    have hrem_lt : rem < mass := Nat.mod_lt idx hmpos
    simp only [cond_false]
    cases hr : Nat.beq rem 0 with
    | true =>
      have hr0 : rem = 0 := Nat.beq_eq.mp hr
      have hq20 : q ≤ 20 := by
        have : mass * q ≤ mass * 20 := by linarith [Nat.mul_comm 20 mass]
        exact Nat.le_of_mul_le_mul_left this hmpos
      have harg : (idx : ℝ) / (20 * (mass : ℝ)) = UL.meshPoint q := by
        have hidx' : (idx : ℝ) = (mass : ℝ) * (q : ℝ) := by
          have : idx = mass * q := by omega
          exact_mod_cast this
        simp only [UL.meshPoint, UL.meshN, hidx']
        push_cast; field_simp
      simp only [cond_true, harg, meshInterp_at_knot f hq20]
      have hfq := hf ⟨q, by omega⟩
      push_cast; nlinarith
    | false =>
      have hrpos : 0 < rem := by
        have : rem ≠ 0 := fun h => by rw [Nat.beq_eq.mpr h] at hr; cases hr
        omega
      have hq_lt : q < 20 := by
        by_contra hge
        have : 20 * mass ≤ mass * q := by
          rw [Nat.mul_comm 20 mass]; exact Nat.mul_le_mul_left mass (by omega)
        omega
      have hidxR : (idx : ℝ) = (mass : ℝ) * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hdm.symm
      have hremR : (rem : ℝ) < (mass : ℝ) := by exact_mod_cast hrem_lt
      have hlo : UL.meshPoint q ≤ (idx : ℝ) / (20 * (mass : ℝ)) := by
        simp only [UL.meshPoint, UL.meshN]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) rem]
      have hhi : (idx : ℝ) / (20 * (mass : ℝ)) ≤ UL.meshPoint (q + 1) := by
        simp only [UL.meshPoint, UL.meshN]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        push_cast; nlinarith
      rw [UL.Proof_clm_v1.meshInterp_eq_segLine f (by simpa [UL.meshN] using hq_lt) hlo hhi]
      simp only [cond_false, UL.Proof_clm_v1.segLine, UL.meshPoint, UL.meshN]
      have hfq := hf ⟨q, by omega⟩
      have hfq1 := hf ⟨q + 1, by omega⟩
      have hsub : ((mass - rem : Nat) : ℝ) = (mass : ℝ) - (rem : ℝ) := Nat.cast_sub hrem_lt.le
      push_cast [hsub]
      have hcalc : (mass : ℝ) * (S * (f q + 20 * (f (q + 1) - f q) *
          ((idx : ℝ) / (20 * (mass : ℝ)) - (q : ℝ) / 20))) =
          ((mass : ℝ) - (rem : ℝ)) * (S * f q) + (rem : ℝ) * (S * f (q + 1)) := by
        rw [hidxR]; field_simp; ring
      rw [hcalc]
      have hr0 : (0 : ℝ) ≤ (rem : ℝ) := Nat.cast_nonneg _
      nlinarith

theorem inKnotSeg_iff {j qn qd : Nat} (hqd : 0 < qd) :
    inKnotSeg j qn qd = true →
      ∃ hj : j < 11,
        (qn : ℝ) / (qd : ℝ) ∈
          Set.Icc (UL.exposureKnot (Fin.mk j hj).castSucc) (UL.exposureKnot (Fin.mk j hj).succ) := by
  intro h
  simp only [inKnotSeg, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨hj1, hlo⟩, hhi⟩ := h
  have hj : j < 11 := by omega
  refine ⟨hj, ?_, ?_⟩
  · rw [knotNum_eq_exposureKnot]
    change (knotNum j : ℝ) / 1000 ≤ (qn : ℝ) / (qd : ℝ)
    rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hqd)]
    have hR : (knotNum j : ℝ) * (qd : ℝ) ≤ 1000 * (qn : ℝ) := by exact_mod_cast hlo
    linarith
  · rw [knotNum_eq_exposureKnot]
    change (qn : ℝ) / (qd : ℝ) ≤ (knotNum (j + 1) : ℝ) / 1000
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hqd) (by norm_num)]
    have : 1000 * qn ≤ knotNum (j + 1) * qd := hhi
    have hR : (1000 : ℝ) * (qn : ℝ) ≤ (knotNum (j + 1) : ℝ) * (qd : ℝ) := by exact_mod_cast this
    linarith

def PhaseBounds (ph : Phase8) (q : ℝ) : Prop :=
  ((ph.base : ℝ) ≤ 1000000000 * UL.paperCostTable.evalBaseline q ∧
   1000000000 * UL.paperCostTable.evalBaseline q ≤ (ph.base : ℝ) + 1) ∧
  ∀ (τ : Fin 4) (e : Fin 2) (k : Fin 21),
    ((ph.get (τ.val * 2 + e.val)).get k.val : ℝ) ≤
      1000000000 * UL.paperCostTable.eval τ e q (UL.meshPoint k.val) ∧
    1000000000 * UL.paperCostTable.eval τ e q (UL.meshPoint k.val) ≤
      ((ph.get (τ.val * 2 + e.val)).get k.val : ℝ) + 1

theorem getPhase_bounds (j : Fin 12) : PhaseBounds (getPhase j.val) (UL.exposureKnot j) := by
  constructor
  · have hb : UL.paperCostTable.evalBaseline (UL.exposureKnot j) = UL.paperCostTable.a j :=
      exposureInterp_at_knot _ j
    rw [hb, paperCostTable_a_eq]
    constructor <;> linarith
  · intro τ e k
    have he : UL.paperCostTable.eval τ e (UL.exposureKnot j) (UL.meshPoint k.val) =
        UL.paperCostTable.evalAtKnot τ e j (UL.meshPoint k.val) :=
      exposureInterp_at_knot _ j
    rw [he, evalAtKnot_at_meshPoint]
    constructor <;> linarith

theorem interpPhase_bounds {j qn qd : Nat} (hqd : 0 < qd)
    (hin : inKnotSeg j qn qd = true) :
    PhaseBounds (interpPhase j qn qd) ((qn : ℝ) / (qd : ℝ)) := by
  obtain ⟨hj, hmem⟩ := inKnotSeg_iff hqd hin
  simp only [inKnotSeg, Bool.and_eq_true, Nat.ble_eq] at hin
  obtain ⟨⟨_, hlo⟩, hhi⟩ := hin
  have hklt : knotNum j < knotNum (j + 1) := knotNum_strictMono hj
  set k0 := knotNum j
  set k1 := knotNum (j + 1)
  set wp := 1000 * qn - k0 * qd
  set wr := (k1 - k0) * qd
  have hwr_pos : 0 < wr := Nat.mul_pos (by omega) hqd
  have hwp_le : wp ≤ wr := by
    have : (k1 - k0) * qd = k1 * qd - k0 * qd := Nat.sub_mul k1 k0 qd
    omega
  have hqdR : (0 : ℝ) < (qd : ℝ) := Nat.cast_pos.mpr hqd
  have hwrR : (0 : ℝ) < (wr : ℝ) := Nat.cast_pos.mpr hwr_pos
  unfold interpPhase
  change PhaseBounds (cond (Nat.beq wp 0) (getPhase j)
    (cond (Nat.beq wp wr) (getPhase (j + 1))
      (Phase8.mix (wr - wp) wp wr (getPhase j) (getPhase (j + 1))))) _
  cases h0 : Nat.beq wp 0 with
  | true =>
    have hwp0 : wp = 0 := Nat.beq_eq.mp h0
    have hqe : (qn : ℝ) / (qd : ℝ) = UL.exposureKnot ⟨j, by omega⟩ := by
      rw [knotNum_eq_exposureKnot]
      change (qn : ℝ) / (qd : ℝ) = (k0 : ℝ) / 1000
      rw [div_eq_div_iff hqdR.ne' (by norm_num)]
      have : 1000 * qn = k0 * qd := by omega
      have hR : (1000 : ℝ) * (qn : ℝ) = (k0 : ℝ) * (qd : ℝ) := by exact_mod_cast this
      linarith
    simp only [cond_true, hqe]
    exact getPhase_bounds ⟨j, by omega⟩
  | false =>
    cases h1 : Nat.beq wp wr with
    | true =>
      have hwp1 : wp = wr := Nat.beq_eq.mp h1
      have hqe : (qn : ℝ) / (qd : ℝ) = UL.exposureKnot ⟨j + 1, by omega⟩ := by
        rw [knotNum_eq_exposureKnot]
        change (qn : ℝ) / (qd : ℝ) = (k1 : ℝ) / 1000
        rw [div_eq_div_iff hqdR.ne' (by norm_num)]
        have hsm : (k1 - k0) * qd = k1 * qd - k0 * qd := Nat.sub_mul k1 k0 qd
        have hle0 : k0 * qd ≤ k1 * qd := Nat.mul_le_mul_right qd hklt.le
        have : 1000 * qn = k1 * qd := by omega
        have hR : (1000 : ℝ) * (qn : ℝ) = (k1 : ℝ) * (qd : ℝ) := by exact_mod_cast this
        linarith
      simp only [cond_false, cond_true, hqe]
      exact getPhase_bounds ⟨j + 1, by omega⟩
    | false =>
      simp only [cond_false]
      have hw : ((qn : ℝ) / (qd : ℝ) - UL.exposureKnot (Fin.mk j hj).castSucc) /
          (UL.exposureKnot (Fin.mk j hj).succ - UL.exposureKnot (Fin.mk j hj).castSucc) =
          (wp : ℝ) / (wr : ℝ) := by
        rw [knotNum_eq_exposureKnot, knotNum_eq_exposureKnot]
        change ((qn : ℝ) / (qd : ℝ) - (k0 : ℝ) / 1000) / ((k1 : ℝ) / 1000 - (k0 : ℝ) / 1000) = _
        have hwpR : (wp : ℝ) = 1000 * (qn : ℝ) - (k0 : ℝ) * (qd : ℝ) := by
          simp only [wp, Nat.cast_sub hlo]; push_cast; rfl
        have hwrR' : (wr : ℝ) = ((k1 : ℝ) - (k0 : ℝ)) * (qd : ℝ) := by
          simp only [wr, Nat.cast_mul, Nat.cast_sub hklt.le]
        have hkdiff : (k1 : ℝ) - (k0 : ℝ) ≠ 0 := by
          have : (k0 : ℝ) < (k1 : ℝ) := by exact_mod_cast hklt
          linarith
        rw [hwpR, hwrR']
        field_simp
      have hsub : ((wr - wp : Nat) : ℝ) = (wr : ℝ) - (wp : ℝ) := Nat.cast_sub hwp_le
      have hmix : ∀ (a b : Nat),
          ((((wr - wp) * a + wp * b) / wr : Nat) : ℝ) ≤
            (1 - (wp : ℝ) / (wr : ℝ)) * (a : ℝ) + ((wp : ℝ) / (wr : ℝ)) * (b : ℝ) ∧
          (1 - (wp : ℝ) / (wr : ℝ)) * (a : ℝ) + ((wp : ℝ) / (wr : ℝ)) * (b : ℝ) ≤
            ((((wr - wp) * a + wp * b) / wr : Nat) : ℝ) + 1 := by
        intro a b
        have heq : (((wr - wp) * a + wp * b : Nat) : ℝ) / (wr : ℝ) =
            (1 - (wp : ℝ) / (wr : ℝ)) * (a : ℝ) + ((wp : ℝ) / (wr : ℝ)) * (b : ℝ) := by
          push_cast [hsub]; field_simp
        rw [← heq]
        exact ⟨nat_div_le_real _ hwr_pos, real_lt_nat_div_add_one _ hwr_pos⟩
      constructor
      · have hb := exposureInterp_eq_on_seg UL.paperCostTable.a ⟨j, hj⟩ hmem.1 hmem.2
        dsimp only at hb
        rw [hw] at hb
        change _ ∧ _
        have hval : 1000000000 * UL.paperCostTable.evalBaseline ((qn : ℝ) / (qd : ℝ)) =
            (1 - (wp : ℝ) / (wr : ℝ)) * ((getPhase j).base : ℝ) +
              ((wp : ℝ) / (wr : ℝ)) * ((getPhase (j + 1)).base : ℝ) := by
          change 1000000000 * UL.exposureInterp UL.paperCostTable.a _ = _
          rw [hb, paperCostTable_a_eq, paperCostTable_a_eq]
          change 1000000000 * ((1 - (wp : ℝ) / (wr : ℝ)) * (((getPhase j).base : ℝ) / 1000000000) +
            (wp : ℝ) / (wr : ℝ) * (((getPhase (j + 1)).base : ℝ) / 1000000000)) = _
          ring
        rw [hval]
        exact hmix _ _
      · intro τ e k
        rw [Phase8.get_mix, Row21.get_mix]
        have he := exposureInterp_eq_on_seg
          (fun i => UL.paperCostTable.evalAtKnot τ e i (UL.meshPoint k.val)) ⟨j, hj⟩ hmem.1 hmem.2
        dsimp only at he
        rw [hw] at he
        have hval : 1000000000 * UL.paperCostTable.eval τ e ((qn : ℝ) / (qd : ℝ)) (UL.meshPoint k.val) =
            (1 - (wp : ℝ) / (wr : ℝ)) * (((getPhase j).get (τ.val * 2 + e.val)).get k.val : ℝ) +
              ((wp : ℝ) / (wr : ℝ)) * (((getPhase (j + 1)).get (τ.val * 2 + e.val)).get k.val : ℝ) := by
          change 1000000000 * UL.exposureInterp _ _ = _
          rw [he, evalAtKnot_at_meshPoint, evalAtKnot_at_meshPoint]
          change 1000000000 * ((1 - (wp : ℝ) / (wr : ℝ)) *
              ((((getPhase j).get (τ.val * 2 + e.val)).get k.val : ℝ) / 1000000000) +
            (wp : ℝ) / (wr : ℝ) *
              ((((getPhase (j + 1)).get (τ.val * 2 + e.val)).get k.val : ℝ) / 1000000000)) = _
          ring
        rw [hval]
        exact hmix _ _

theorem interpPost_bounds {jp qn qd : Nat} (hqd : 0 < qd)
    (hin : inPostSeg jp qn qd = true) :
    PhaseBounds (interpPost jp qn qd) (min (7 / 2 : ℝ) ((qn : ℝ) / (qd : ℝ))) := by
  unfold inPostSeg interpPost at *
  cases h : Nat.beq jp 11 with
  | true =>
    simp only [h, cond_true, Nat.ble_eq] at hin ⊢
    have hge : (7 / 2 : ℝ) ≤ (qn : ℝ) / (qd : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hqd)]
      have hR : (3500 : ℝ) * (qd : ℝ) ≤ 1000 * (qn : ℝ) := by exact_mod_cast hin
      linarith
    rw [min_eq_left hge]
    have hk11 : UL.exposureKnot 11 = 7 / 2 := by
      rw [UL.Proof_clm_v1.exposureKnot_last, maxExposure_eq]
    rw [← hk11]
    have hp11 : getPhase (11 : Fin 12).val = phase11 := rfl
    rw [← hp11]
    exact getPhase_bounds 11
  | false =>
    simp only [h, cond_false] at hin ⊢
    obtain ⟨hjp, hmem⟩ := inKnotSeg_iff hqd hin
    have hle : (qn : ℝ) / (qd : ℝ) ≤ 7 / 2 := by
      have hs : UL.exposureKnot (Fin.mk jp hjp).succ ≤ UL.exposureKnot 11 :=
        UL.Proof_clm_v1.exposureKnot_strictMono.monotone (by change jp + 1 ≤ 11; omega)
      rw [UL.Proof_clm_v1.exposureKnot_last, maxExposure_eq] at hs
      exact hmem.2.trans hs
    rw [min_eq_right hle]
    exact interpPhase_bounds hqd hin

/-! ### 5. Perspective convexity and supporting-line / Bernstein lemmas -/

theorem persp_convex {G : ℝ → ℝ} (hG : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) G)
    {a0 a1 u0 u1 lam : ℝ}
    (hu0 : 0 ≤ u0) (hua0 : u0 ≤ a0) (hu1 : 0 ≤ u1) (hua1 : u1 ≤ a1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - lam) * a0 + lam * a1) *
        G (((1 - lam) * u0 + lam * u1) / ((1 - lam) * a0 + lam * a1)) ≤
      (1 - lam) * (a0 * G (u0 / a0)) + lam * (a1 * G (u1 / a1)) := by
  have ha0 : 0 ≤ a0 := hu0.trans hua0
  have ha1 : 0 ≤ a1 := hu1.trans hua1
  set c0 := (1 - lam) * a0
  set c1 := lam * a1
  have hc0 : 0 ≤ c0 := mul_nonneg (sub_nonneg.mpr hlam.2) ha0
  have hc1 : 0 ≤ c1 := mul_nonneg hlam.1 ha1
  by_cases h0 : c0 = 0
  · have hlu0 : (1 - lam) * u0 = 0 := by
      rcases mul_eq_zero.mp h0 with hl | ha
      · simp [hl]
      · have : u0 = 0 := le_antisymm (by linarith) hu0; simp [this]
    have hfirst : (1 - lam) * (a0 * G (u0 / a0)) = 0 := by
      rw [← mul_assoc]; change c0 * _ = 0; simp [h0]
    rw [h0, zero_add, hlu0, zero_add, hfirst, zero_add]
    by_cases h1 : c1 = 0
    · have : lam * (a1 * G (u1 / a1)) = 0 := by
        rw [← mul_assoc]; change c1 * _ = 0; simp [h1]
      simp [h1, this]
    · have hlam_ne : lam ≠ 0 := fun hl => h1 (by simp [c1, hl])
      have ha1_ne : a1 ≠ 0 := fun ha => h1 (by simp [c1, ha])
      have hdiv : lam * u1 / c1 = u1 / a1 := by
        simp only [c1]; field_simp
      rw [hdiv]; simp only [c1, mul_assoc]; exact le_rfl
  · by_cases h1 : c1 = 0
    · have hlu1 : lam * u1 = 0 := by
        rcases mul_eq_zero.mp h1 with hl | ha
        · simp [hl]
        · have : u1 = 0 := le_antisymm (by linarith) hu1; simp [this]
      have hsec : lam * (a1 * G (u1 / a1)) = 0 := by
        rw [← mul_assoc]; change c1 * _ = 0; simp [h1]
      rw [h1, add_zero, hlu1, add_zero, hsec, add_zero]
      have hlam_ne : 1 - lam ≠ 0 := fun hl => h0 (by simp [c0, hl])
      have ha0_ne : a0 ≠ 0 := fun ha => h0 (by simp [c0, ha])
      have hdiv : (1 - lam) * u0 / c0 = u0 / a0 := by
        simp only [c0]; field_simp
      rw [hdiv]; simp only [c0, mul_assoc]; exact le_rfl
    · have hc0p : 0 < c0 := lt_of_le_of_ne hc0 (Ne.symm h0)
      have hc1p : 0 < c1 := lt_of_le_of_ne hc1 (Ne.symm h1)
      have hcs : 0 < c0 + c1 := add_pos hc0p hc1p
      have ha0p : 0 < a0 := by
        rcases eq_or_lt_of_le ha0 with rfl | h
        · exact absurd (by simp [c0]) h0
        · exact h
      have ha1p : 0 < a1 := by
        rcases eq_or_lt_of_le ha1 with rfl | h
        · exact absurd (by simp [c1]) h1
        · exact h
      have hm0 : u0 / a0 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hu0 ha0, (div_le_one ha0p).mpr hua0⟩
      have hm1 : u1 / a1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hu1 ha1, (div_le_one ha1p).mpr hua1⟩
      have hconv := hG.2 hm0 hm1
        (div_nonneg hc0 hcs.le) (div_nonneg hc1 hcs.le)
        (by field_simp)
      simp only [smul_eq_mul] at hconv
      have harg : c0 / (c0 + c1) * (u0 / a0) + c1 / (c0 + c1) * (u1 / a1) =
          ((1 - lam) * u0 + lam * u1) / (c0 + c1) := by
        simp only [c0, c1]; field_simp
      rw [harg] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv hcs.le
      refine hmul.trans_eq ?_
      have hcs_ne : c0 + c1 ≠ 0 := hcs.ne'
      calc (c0 + c1) * (c0 / (c0 + c1) * G (u0 / a0) + c1 / (c0 + c1) * G (u1 / a1))
          = c0 * G (u0 / a0) + c1 * G (u1 / a1) := by field_simp
        _ = (1 - lam) * (a0 * G (u0 / a0)) + lam * (a1 * G (u1 / a1)) := by
            simp only [c0, c1]; ring

/-- Single-arc supporting-line lower bound. -/
theorem meshVec_line_le {X u : ℝ} {p : Fin 21 → ℝ} (hp : IsMeshVec X u p)
    {y : Fin 21 → ℝ} {al b : ℝ} (h : ∀ k : Fin 21, al + b * (k.val : ℝ) ≤ y k) :
    al + b * (20 * ∑ k : Fin 21, p k * UL.meshPoint k.val) ≤ ∑ k : Fin 21, p k * y k := by
  obtain ⟨hp0, hpsum, _, _⟩ := hp
  have hmean : 20 * ∑ k : Fin 21, p k * UL.meshPoint k.val = ∑ k : Fin 21, p k * (k.val : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [UL.meshPoint, UL.meshN]; ring
  rw [hmean]
  calc al + b * ∑ k : Fin 21, p k * (k.val : ℝ)
      = al * (∑ k : Fin 21, p k) + b * ∑ k : Fin 21, p k * (k.val : ℝ) := by rw [hpsum, mul_one]
    _ = ∑ k : Fin 21, p k * (al + b * (k.val : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ k : Fin 21, p k * y k :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hp0 k)

theorem addArc_sound {acc : Line3} {w : Nat} {al b : Int} {X u S_prev val : ℝ}
    {p : Fin 21 → ℝ} (hp : IsMeshVec X u p)
    (hSu : acc.Su ≤ 0)
    (hprev : (acc.A : ℝ) + (acc.Sl : ℝ) * (20 * X) + (acc.Su : ℝ) * (20 * u) ≤ S_prev)
    (harc : (al : ℝ) + (b : ℝ) * (20 * ∑ k : Fin 21, p k * UL.meshPoint k.val) ≤ val) :
    (addArc acc w al b).Su ≤ 0 ∧
    ((addArc acc w al b).A : ℝ) + ((addArc acc w al b).Sl : ℝ) * (20 * X) +
        ((addArc acc w al b).Su : ℝ) * (20 * u) ≤ S_prev + (w : ℝ) * val := by
  have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
  have hmX : 20 * X ≤ 20 * ∑ k : Fin 21, p k * UL.meshPoint k.val := by linarith [hp.2.2.1]
  have hmu : 20 * ∑ k : Fin 21, p k * UL.meshPoint k.val ≤ 20 * u := by linarith [hp.2.2.2]
  unfold addArc
  cases hb : intNonneg b with
  | true =>
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast intNonneg_eq_true.mp hb
    simp only [cond_true, Int.ofNat_eq_natCast]
    refine ⟨hSu, ?_⟩
    push_cast
    have h1 : (al : ℝ) + (b : ℝ) * (20 * X) ≤ val := by nlinarith
    nlinarith
  | false =>
    have hbZ : b ≤ 0 := by
      have : ¬ 0 ≤ b := fun hc => by rw [intNonneg_eq_true.mpr hc] at hb; cases hb
      omega
    have hb0 : (b : ℝ) ≤ 0 := by exact_mod_cast hbZ
    simp only [cond_false, Int.ofNat_eq_natCast]
    refine ⟨by nlinarith [Int.natCast_nonneg w], ?_⟩
    push_cast
    have h1 : (al : ℝ) + (b : ℝ) * (20 * u) ≤ val := by nlinarith
    nlinarith

/-- Soundness of `Line3.fromAcc`: turns `(A, SX, Su)` (with `Su ≤ 0`) into `(A, Sl, Su')`
with `Sl ≥ 0`, `Su' ≤ 0`, bounding below at `(20 * l, 20 * u)` whenever `l ≤ X ≤ u`. -/
theorem Line3.fromAcc_sound {acc : Line3} {l X u S : ℝ}
    (hSu : acc.Su ≤ 0) (hlX : l ≤ X) (hXu : X ≤ u)
    (h : (acc.A : ℝ) + (acc.Sl : ℝ) * (20 * X) + (acc.Su : ℝ) * (20 * u) ≤ S) :
    0 ≤ acc.fromAcc.Sl ∧ acc.fromAcc.Su ≤ 0 ∧
    (acc.fromAcc.A : ℝ) + (acc.fromAcc.Sl : ℝ) * (20 * l) +
        (acc.fromAcc.Su : ℝ) * (20 * u) ≤ S := by
  unfold Line3.fromAcc
  cases hs : intNonneg acc.Sl with
  | true =>
    have hsZ : 0 ≤ acc.Sl := intNonneg_eq_true.mp hs
    have hsR : (0 : ℝ) ≤ (acc.Sl : ℝ) := by exact_mod_cast hsZ
    simp only [cond_true]
    exact ⟨hsZ, hSu, by nlinarith⟩
  | false =>
    have hsZ : acc.Sl ≤ 0 := by
      have : ¬ 0 ≤ acc.Sl := fun hc => by rw [intNonneg_eq_true.mpr hc] at hs; cases hs
      omega
    have hsR : (acc.Sl : ℝ) ≤ 0 := by exact_mod_cast hsZ
    simp only [cond_false]
    refine ⟨le_rfl, by omega, ?_⟩
    push_cast; nlinarith

theorem Line3.eval_cast (L : Line3) (l u : Nat) :
    (L.eval l u : ℝ) / (COORD : ℝ) =
      (L.A : ℝ) + (L.Sl : ℝ) * ((l : ℝ) / (COORD : ℝ)) +
        (L.Su : ℝ) * ((u : ℝ) / (COORD : ℝ)) := by
  simp only [Line3.eval, COORD, Int.ofNat_eq_natCast]
  push_cast
  ring

theorem foldArcs_sound (f : Nat → Nat → Int → Int)
    (val : Nat → Nat → ℝ) (p : Nat → Nat → Fin 21 → ℝ) {X u : ℝ} :
    ∀ (as : List (Nat × Nat × Nat)) (bs : List Int) (acc : Line3) (S0 : ℝ),
      acc.Su ≤ 0 →
      (acc.A : ℝ) + (acc.Sl : ℝ) * (20 * X) + (acc.Su : ℝ) * (20 * u) ≤ S0 →
      (∀ a ∈ as, IsMeshVec X u (p a.1 a.2.1) ∧
        ∀ b : Int, (f a.1 a.2.1 b : ℝ) +
          (b : ℝ) * (20 * ∑ k : Fin 21, p a.1 a.2.1 k * UL.meshPoint k.val) ≤ val a.1 a.2.1) →
      (foldArcs f as bs acc).Su ≤ 0 ∧
      ((foldArcs f as bs acc).A : ℝ) + ((foldArcs f as bs acc).Sl : ℝ) * (20 * X) +
          ((foldArcs f as bs acc).Su : ℝ) * (20 * u) ≤
        S0 + (as.map fun a => (a.2.2 : ℝ) * val a.1 a.2.1).sum
  | [], _, acc, S0, hSu, h0, _ => by simpa [foldArcs] using ⟨hSu, h0⟩
  | (tag, pos, w) :: as, bs, acc, S0, hSu, h0, hall => by
    simp only [foldArcs, List.map_cons, List.sum_cons]
    have hhead := hall (tag, pos, w) (List.mem_cons_self ..)
    set b : Int := match bs with | [] => 0 | b :: _ => b
    set bs' : List Int := match bs with | [] => [] | _ :: t => t
    obtain ⟨hSu', h1⟩ := addArc_sound hhead.1 hSu h0 (hhead.2 b)
    obtain ⟨hSu'', h2⟩ := foldArcs_sound f val p as bs' _ (S0 + (w : ℝ) * val tag pos) hSu' h1
      (fun a ha => hall a (List.mem_cons_of_mem _ ha))
    exact ⟨hSu'', h2.trans_eq (by ring)⟩

theorem arcs0_sum_eq (g : Nat → Nat → ℝ) :
    (arcs0.map fun a => (a.2.2 : ℝ) * g a.1 a.2.1).sum =
      ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) * g (τ.val * 2 + e.val) e.val := by
  simp [arcs0, arcW0, Fin.sum_univ_four, Fin.sum_univ_two]
  ring

theorem arcs1_sum_eq (g : Nat → Nat → ℝ) :
    (arcs1.map fun a => (a.2.2 : ℝ) * g a.1 a.2.1).sum =
      ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2,
        (arcW1 τ eB pos : ℝ) * g (τ.val * 2 + eB.val) pos.val := by
  simp [arcs1, arcW1, Fin.sum_univ_four, Fin.sum_univ_two]
  ring

theorem arcW0_sum : ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) = 20000 := by
  simp [arcW0, Fin.sum_univ_four, Fin.sum_univ_two]; norm_num

theorem arcW1_sum : ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, (arcW1 τ eB pos : ℝ) = 3000000 := by
  simp [arcW1, Fin.sum_univ_four, Fin.sum_univ_two]; norm_num

theorem checkQuad_sound {L0 L1 : Line3} {l0 u0 l1 u1 : Nat} {l u xi S0 S1 : ℝ}
    (hchk : checkQuad L0 L1 l0 u0 l1 u1 = true)
    (hxi : xi ∈ Set.Icc (0 : ℝ) 1)
    (h0s : 0 ≤ L0.Sl ∧ L0.Su ≤ 0) (h1s : 0 ≤ L1.Sl ∧ L1.Su ≤ 0)
    (hS0 : (L0.A : ℝ) + (L0.Sl : ℝ) * (20 * l) + (L0.Su : ℝ) * (20 * u) ≤ S0)
    (hS1 : (L1.A : ℝ) + (L1.Sl : ℝ) * (20 * l) + (L1.Su : ℝ) * (20 * u) ≤ S1)
    (hl : (1 - xi) * ((l0 : ℝ) / (COORD : ℝ)) + xi * ((l1 : ℝ) / (COORD : ℝ)) ≤ 20 * l)
    (hu : 20 * u ≤ (1 - xi) * ((u0 : ℝ) / (COORD : ℝ)) + xi * ((u1 : ℝ) / (COORD : ℝ))) :
    0 ≤ (1 - xi) * S0 + xi * S1 := by
  simp only [checkQuad, Bool.and_eq_true, intNonneg_eq_true] at hchk
  obtain ⟨⟨hv0, hv1⟩, hv2⟩ := hchk
  have hC : (0 : ℝ) < (COORD : ℝ) := by norm_num [COORD]
  have h0Sl : (0 : ℝ) ≤ L0.Sl := by exact_mod_cast h0s.1
  have h0Su : (L0.Su : ℝ) ≤ 0 := by exact_mod_cast h0s.2
  have h1Sl : (0 : ℝ) ≤ L1.Sl := by exact_mod_cast h1s.1
  have h1Su : (L1.Su : ℝ) ≤ 0 := by exact_mod_cast h1s.2
  have hB0 : (1 - xi) * ((L0.eval l0 u0 : ℝ) / COORD) + xi * ((L0.eval l1 u1 : ℝ) / COORD) ≤ S0 := by
    rw [Line3.eval_cast, Line3.eval_cast]; nlinarith
  have hB1 : (1 - xi) * ((L1.eval l0 u0 : ℝ) / COORD) + xi * ((L1.eval l1 u1 : ℝ) / COORD) ≤ S1 := by
    rw [Line3.eval_cast, Line3.eval_cast]; nlinarith
  have hr0 : (0 : ℝ) ≤ (L0.eval l0 u0 : ℝ) / COORD := div_nonneg (by exact_mod_cast hv0) hC.le
  have hr1 : (0 : ℝ) ≤ ((L0.eval l1 u1 : ℝ) + (L1.eval l0 u0 : ℝ)) / COORD := by
    have : (0 : ℝ) ≤ ((L0.eval l1 u1 + L1.eval l0 u0 : Int) : ℝ) := by exact_mod_cast hv1
    push_cast at this; exact div_nonneg this hC.le
  have hr2 : (0 : ℝ) ≤ (L1.eval l1 u1 : ℝ) / COORD := div_nonneg (by exact_mod_cast hv2) hC.le
  have hpoly : 0 ≤ (1 - xi) ^ 2 * ((L0.eval l0 u0 : ℝ) / COORD) +
      (1 - xi) * xi * (((L0.eval l1 u1 : ℝ) + (L1.eval l0 u0 : ℝ)) / COORD) +
      xi ^ 2 * ((L1.eval l1 u1 : ℝ) / COORD) := by
    have hx0 : 0 ≤ xi := hxi.1
    have hx1 : 0 ≤ 1 - xi := sub_nonneg.mpr hxi.2
    positivity
  have hcomb : (1 - xi) * ((1 - xi) * ((L0.eval l0 u0 : ℝ) / COORD) +
        xi * ((L0.eval l1 u1 : ℝ) / COORD)) +
      xi * ((1 - xi) * ((L1.eval l0 u0 : ℝ) / COORD) +
        xi * ((L1.eval l1 u1 : ℝ) / COORD)) =
      (1 - xi) ^ 2 * ((L0.eval l0 u0 : ℝ) / COORD) +
      (1 - xi) * xi * (((L0.eval l1 u1 : ℝ) + (L1.eval l0 u0 : ℝ)) / COORD) +
      xi ^ 2 * ((L1.eval l1 u1 : ℝ) / COORD) := by ring
  nlinarith [hxi.1, hxi.2]

theorem checkKnotChain_get (lineAt : Nat → Line3) :
    ∀ (rem j : Nat) (L0 : Line3) (l0 u0 : Nat),
      L0 = lineAt j → l0 = meanLo (knotNum j) 1000 → u0 = meanHi (knotNum j) 1000 →
      checkKnotChain lineAt rem j L0 l0 u0 = true →
      ∀ i, j ≤ i → i < j + rem →
        checkQuad (lineAt i) (lineAt (i + 1))
          (meanLo (knotNum i) 1000) (meanHi (knotNum i) 1000)
          (meanLo (knotNum (i + 1)) 1000) (meanHi (knotNum (i + 1)) 1000) = true
  | 0, _, _, _, _, _, _, _, _, i, h1, h2 => by omega
  | rem + 1, j, L0, l0, u0, hL, hl, hu, hchk, i, h1, h2 => by
    simp only [checkKnotChain, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · simpa [hL, hl, hu] using hchk.1
    · exact checkKnotChain_get lineAt rem (j + 1) _ _ _ rfl rfl rfl hchk.2 i (by omega) (by omega)

theorem checkAllKnots_get {lineAt : Nat → Line3} (h : checkAllKnots lineAt = true)
    (j : Fin 11) :
    checkQuad (lineAt j.val) (lineAt (j.val + 1))
      (meanLo (knotNum j.val) 1000) (meanHi (knotNum j.val) 1000)
      (meanLo (knotNum (j.val + 1)) 1000) (meanHi (knotNum (j.val + 1)) 1000) = true :=
  checkKnotChain_get lineAt 11 0 _ _ _ rfl rfl rfl h j.val (Nat.zero_le _) (by omega)

end UL.Proof_clm_e1
