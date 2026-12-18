import UL.Stmt.clm_d_controls
import UL.Proof.clm_4_1
import UL.Proof.clm_v1.H1
import UL.Proof.clm_v1.H2

set_option autoImplicit false

namespace UL.Proof_clm_d_controls.RaceP

/-! ### Cost-table convexity and perspective convexity -/

private lemma paperCostTable_evalAtKnot_convexOn (τ : Fin 4) (e : Fin 2) (j : Fin 12) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun v => paperCostTable.evalAtKnot τ e j v) :=
  Proof_clm_v1.meshInterp_convexOn_of_convex (Proof_clm_v1.knotFn τ e j)
    (Proof_clm_v1.knotFn_convex τ e j)

private lemma paperCostTable_eval_convexOn (τ : Fin 4) (e : Fin 2) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) maxExposure) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun v => paperCostTable.eval τ e q v) := by
  rcases Proof_clm_v1.exposureInterp_cases Proof_clm_v1.exposureKnot_strictMono
      Proof_clm_v1.exposureKnot_zero Proof_clm_v1.exposureKnot_last hq with
    ⟨_, hfun⟩ | ⟨_, hfun⟩ | ⟨j, t, ht0, ht1, hfun⟩
  · have heval : (fun v => paperCostTable.eval τ e q v) =
        fun v => paperCostTable.evalAtKnot τ e 0 v := funext fun _ => hfun _
    rw [heval]
    exact paperCostTable_evalAtKnot_convexOn τ e 0
  · have heval : (fun v => paperCostTable.eval τ e q v) =
        fun v => paperCostTable.evalAtKnot τ e 11 v := funext fun _ => hfun _
    rw [heval]
    exact paperCostTable_evalAtKnot_convexOn τ e 11
  · have heval : (fun v => paperCostTable.eval τ e q v) =
        (1 - t) • (fun v => paperCostTable.evalAtKnot τ e j.castSucc v) +
          t • (fun v => paperCostTable.evalAtKnot τ e j.succ v) := by
      funext v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact hfun _
    rw [heval]
    exact ((paperCostTable_evalAtKnot_convexOn τ e j.castSucc).smul (sub_nonneg.mpr ht1)).add
      ((paperCostTable_evalAtKnot_convexOn τ e j.succ).smul ht0)

private lemma exposureCap_eq_maxExposure : exposureCap = maxExposure := by
  unfold exposureCap maxExposure maxExposureQ exposureKnotsQ
  norm_num

private lemma exposureUpdate_mem_Icc {q t σr : ℝ}
    (hq0 : 0 ≤ q) (ht0 : 0 ≤ t) (hσ0 : 0 ≤ σr) :
    exposureUpdate q t σr ∈ Set.Icc (0 : ℝ) maxExposure := by
  rw [← exposureCap_eq_maxExposure]
  unfold exposureUpdate
  exact ⟨le_min (by norm_num [exposureCap]) (by nlinarith), min_le_left _ _⟩

private noncomputable def persp (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 = 0 then 0 else p.1 * F (p.2 / p.1)

private def perspDom : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1}

private lemma persp_convexOn {F : ℝ → ℝ} (hF : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) F) :
    ConvexOn ℝ perspDom (persp F) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq a b ha hb _
    dsimp only [perspDom, Set.mem_setOf_eq] at hp hq ⊢
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    exact ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2.1, hq.2.1],
      by nlinarith [hp.2.2, hq.2.2]⟩
  · rintro ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq a b ha hb hab
    dsimp only [perspDom, Set.mem_setOf_eq] at hp hq
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp
    rcases eq_or_lt_of_le hp.1 with hp0 | hp_pos
    · have hp1 : p1 = 0 := hp0.symm
      subst hp1
      have hp2 : p2 = 0 := le_antisymm hp.2.2 hp.2.1
      subst hp2
      rcases eq_or_lt_of_le hq.1 with hq0 | hq_pos
      · have hq1 : q1 = 0 := hq0.symm
        subst hq1
        simp [persp]
      · have hbq : b * q1 ≠ 0 := (mul_pos hb_pos hq_pos).ne'
        simp only [persp, mul_zero, zero_add, ↓reduceIte, hq_pos.ne', hbq]
        apply le_of_eq
        rw [mul_div_mul_left _ _ hb_pos.ne', mul_assoc]
    · rcases eq_or_lt_of_le hq.1 with hq0 | hq_pos
      · have hq1 : q1 = 0 := hq0.symm
        subst hq1
        have hq2 : q2 = 0 := le_antisymm hq.2.2 hq.2.1
        subst hq2
        have hap : a * p1 ≠ 0 := (mul_pos ha_pos hp_pos).ne'
        simp only [persp, mul_zero, add_zero, ↓reduceIte, hp_pos.ne', hap]
        apply le_of_eq
        rw [mul_div_mul_left _ _ ha_pos.ne', mul_assoc]
      · let s : ℝ := a * p1 + b * q1
        have hs_pos : 0 < s := by dsimp [s]; nlinarith
        have hs_ne : s ≠ 0 := hs_pos.ne'
        have hdp : p2 / p1 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hp.2.1 hp_pos.le, (div_le_one hp_pos).mpr hp.2.2⟩
        have hdq : q2 / q1 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hq.2.1 hq_pos.le, (div_le_one hq_pos).mpr hq.2.2⟩
        let l1 : ℝ := a * p1 / s
        let l2 : ℝ := b * q1 / s
        have hl1 : 0 ≤ l1 := div_nonneg (mul_nonneg ha hp.1) hs_pos.le
        have hl2 : 0 ≤ l2 := div_nonneg (mul_nonneg hb hq.1) hs_pos.le
        have hl12 : l1 + l2 = 1 := by
          dsimp [l1, l2]
          rw [← add_div]
          exact div_self hs_ne
        have harg : (a * p2 + b * q2) / s = l1 * (p2 / p1) + l2 * (q2 / q1) := by
          dsimp [l1, l2]
          field_simp [hs_ne, hp_pos.ne', hq_pos.ne']
        have hconv : F (l1 * (p2 / p1) + l2 * (q2 / q1)) ≤
            l1 * F (p2 / p1) + l2 * F (q2 / q1) := by
          simpa [smul_eq_mul] using hF.2 hdp hdq hl1 hl2 hl12
        have hs_ne' : a * p1 + b * q1 ≠ 0 := hs_ne
        simp only [persp, hs_ne', hp_pos.ne', hq_pos.ne', ↓reduceIte]
        change s * F ((a * p2 + b * q2) / s) ≤
          a * (p1 * F (p2 / p1)) + b * (q1 * F (q2 / q1))
        rw [harg]
        calc s * F (l1 * (p2 / p1) + l2 * (q2 / q1))
            ≤ s * (l1 * F (p2 / p1) + l2 * F (q2 / q1)) :=
              mul_le_mul_of_nonneg_left hconv hs_pos.le
          _ = a * (p1 * F (p2 / p1)) + b * (q1 * F (q2 / q1)) := by
              dsimp [l1, l2]
              field_simp [hs_ne]

private lemma mul_eval_eq_persp (F : ℝ → ℝ) (x c : ℝ) :
    x * F (if x = 0 then 0 else 1 - c / x) = persp F (x, x - c) := by
  unfold persp
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    rw [sub_div, div_self hx]

private noncomputable def newCost (F : ℝ → ℝ) (t : ℝ) (σ : Bool) (r x z : ℝ) : ℝ :=
  x * F (if x = 0 then 0 else 1 - ((x + t) * r - z) / x) +
    (1 - x) * F (if 1 - x = 0 then 0
      else 1 - ((1 - (x + t)) * r + (if σ then 0 else z)) / (1 - x))

private lemma newCost_sum_le {I : Type*} [Fintype I]
    {F : ℝ → ℝ} (hF : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) F)
    {t r : ℝ} (ht0 : 0 ≤ t) (hr : r ∈ Set.Icc (0 : ℝ) 1) (σ : Bool)
    (w x z : I → ℝ) (hw0 : ∀ α, 0 ≤ w α) (hw1 : ∑ α, w α = 1)
    (hx0 : ∀ α, 0 ≤ x α) (hxt : ∀ α, x α + t ≤ 1)
    (hz_lo : ∀ α, t * r ≤ z α) (hz_hi : ∀ α, z α ≤ min t ((x α + t) * r)) :
    newCost F t σ r (∑ α, w α * x α) (∑ α, w α * z α) ≤
      ∑ α, w α * newCost F t σ r (x α) (z α) := by
  have hp := persp_convexOn hF
  let p1 : I → ℝ × ℝ := fun α => (x α, x α - ((x α + t) * r - z α))
  let p2 : I → ℝ × ℝ := fun α =>
    (1 - x α, (1 - x α) - ((1 - (x α + t)) * r + (if σ then 0 else z α)))
  have hp1_mem : ∀ α ∈ (Finset.univ : Finset I), p1 α ∈ perspDom := by
    intro α _
    have hz1 : z α ≤ (x α + t) * r := (hz_hi α).trans (min_le_right _ _)
    have hz0 : t * r ≤ z α := hz_lo α
    refine ⟨hx0 α, ?_, ?_⟩
    · dsimp [p1]; nlinarith [hx0 α, hr.2]
    · dsimp [p1]; linarith
  have hp2_mem : ∀ α ∈ (Finset.univ : Finset I), p2 α ∈ perspDom := by
    intro α _
    have hzt : z α ≤ t := (hz_hi α).trans (min_le_left _ _)
    have hz0 : 0 ≤ z α := (mul_nonneg ht0 hr.1).trans (hz_lo α)
    have hσz0 : 0 ≤ (if σ then (0 : ℝ) else z α) := by cases σ <;> simp [hz0]
    have hσzt : (if σ then (0 : ℝ) else z α) ≤ t := by cases σ <;> simp [ht0, hzt]
    refine ⟨by dsimp [p2]; linarith [hxt α], ?_, ?_⟩
    · dsimp [p2]; nlinarith [hxt α, hr.2]
    · dsimp [p2]; nlinarith [hxt α, hr.1]
  have hsum1 : (∑ α : I, w α • p1 α) =
      (∑ α, w α * x α,
        (∑ α, w α * x α) - (((∑ α, w α * x α) + t) * r - ∑ α, w α * z α)) := by
    apply Prod.ext
    · simp [p1, Prod.fst_sum]
    · simp only [p1, Prod.snd_sum, Prod.smul_mk, smul_eq_mul]
      have h1 : ∀ α, w α * (x α - ((x α + t) * r - z α)) =
          w α * x α - (w α * x α) * r - w α * (t * r) + w α * z α := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1]
      ring
  have hsum2 : (∑ α : I, w α • p2 α) =
      (1 - ∑ α, w α * x α,
        (1 - ∑ α, w α * x α) -
          ((1 - ((∑ α, w α * x α) + t)) * r +
            (if σ then 0 else ∑ α, w α * z α))) := by
    apply Prod.ext
    · simp only [p2, Prod.fst_sum, Prod.smul_mk, smul_eq_mul, mul_sub, mul_one,
        Finset.sum_sub_distrib, hw1]
    · simp only [p2, Prod.snd_sum, Prod.smul_mk, smul_eq_mul]
      by_cases hσ : σ = true
      · simp only [if_pos hσ, add_zero]
        have h1 : ∀ α, w α * (1 - x α - (1 - (x α + t)) * r) =
            w α * (1 - (1 - t) * r) - w α * x α + (w α * x α) * r :=
          fun _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1]
        ring
      · simp only [if_neg hσ]
        have h1 : ∀ α, w α * (1 - x α - ((1 - (x α + t)) * r + z α)) =
            w α * (1 - (1 - t) * r) - w α * x α + (w α * x α) * r - w α * z α :=
          fun _ => by ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hw1]
        ring
  have hle1 : persp F (∑ α : I, w α • p1 α) ≤ ∑ α : I, w α * persp F (p1 α) := by
    simpa [smul_eq_mul] using
      hp.map_sum_le (fun α (_ : α ∈ Finset.univ) => hw0 α) hw1 hp1_mem
  have hle2 : persp F (∑ α : I, w α • p2 α) ≤ ∑ α : I, w α * persp F (p2 α) := by
    simpa [smul_eq_mul] using
      hp.map_sum_le (fun α (_ : α ∈ Finset.univ) => hw0 α) hw1 hp2_mem
  rw [hsum1] at hle1
  rw [hsum2] at hle2
  unfold newCost
  simp_rw [mul_eval_eq_persp, mul_add, Finset.sum_add_distrib]
  exact add_le_add hle1 hle2

/-! ### Permanent orders, pullbacks, and distribution invariance -/

private lemma rank_val_eq_card_lt {V : Type*} [Fintype V]
    (ρ : V ≃ Fin (Fintype.card V)) (v : V) :
    (ρ v).1 = (Finset.univ.filter fun u : V => ρ u < ρ v).card := by
  rw [← Finset.card_range (ρ v).1]
  symm
  refine Finset.card_bij (fun u _ => (ρ u).1) ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
  · intro u1 _ u2 _ h
    exact ρ.injective (Fin.ext h)
  · intro m hm
    have hmlt : m < (ρ v).1 := Finset.mem_range.mp hm
    refine ⟨ρ.symm ⟨m, lt_trans hmlt (ρ v).2⟩, ?_, by simp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [Fin.lt_def] using hmlt

private lemma equiv_fin_ext_of_lt {V : Type*} [Fintype V]
    {ρ1 ρ2 : V ≃ Fin (Fintype.card V)}
    (h : ∀ u v, ρ1 u < ρ1 v ↔ ρ2 u < ρ2 v) : ρ1 = ρ2 := by
  apply Equiv.ext
  intro v
  apply Fin.ext
  rw [rank_val_eq_card_lt ρ1 v, rank_val_eq_card_lt ρ2 v]
  congr 1
  ext u
  simp [h u v]

private lemma permanentOrder_ext_of_lt {V : Type*} [Fintype V]
    {π1 π2 : PermanentOrder V}
    (hr : ∀ u v, π1.rank u < π1.rank v ↔ π2.rank u < π2.rank v)
    (hk : π1.keyClass = π2.keyClass) : π1 = π2 := by
  cases π1
  cases π2
  dsimp at hr hk
  have hreq := equiv_fin_ext_of_lt hr
  subst hreq
  subst hk
  rfl

private lemma orderOfInj_rank_lt_iff {V : Type*} [Fintype V] [DecidableEq V]
    (key : V → ℕ) (hkey : Function.Injective key)
    (τ : V → KeyClass) (hmono : ∀ {u v : V}, key u < key v → τ u ≤ τ v)
    (u v : V) :
    (ClmDControls.orderOfInj key hkey τ hmono).rank u <
      (ClmDControls.orderOfInj key hkey τ hmono).rank v ↔ key u < key v := by
  have hfwd : ∀ {a b : V}, key a < key b →
      (ClmDControls.orderOfInj key hkey τ hmono).rank a <
        (ClmDControls.orderOfInj key hkey τ hmono).rank b := by
    intro a b hab
    change (Finset.univ.filter fun w : V => key w < key a).card <
      (Finset.univ.filter fun w : V => key w < key b).card
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩, by simp⟩
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, lt_trans hw.2 hab⟩
  refine ⟨fun h => ?_, hfwd⟩
  rcases lt_trichotomy (key u) (key v) with hlt | heq | hgt
  · exact hlt
  · rw [hkey heq] at h
    exact absurd h (lt_irrefl _)
  · exact absurd (hfwd hgt) (lt_asymm h)

private lemma orderOfClassPerm_rank_lt_iff {V : Type*} [Fintype V] [DecidableEq V]
    (τ : V → KeyClass) (σ : Equiv.Perm V) (u v : V) :
    (ClmDControls.orderOfClassPerm τ σ).rank u <
      (ClmDControls.orderOfClassPerm τ σ).rank v ↔
      τ u < τ v ∨
        (τ u = τ v ∧ Fintype.equivFin V (σ u) < Fintype.equivFin V (σ v)) := by
  unfold ClmDControls.orderOfClassPerm
  dsimp only
  rw [orderOfInj_rank_lt_iff]
  have hu : (Fintype.equivFin V (σ u)).1 < Fintype.card V := (Fintype.equivFin V (σ u)).2
  have hv : (Fintype.equivFin V (σ v)).1 < Fintype.card V := (Fintype.equivFin V (σ v)).2
  simp only [Fin.lt_def, Fin.ext_iff]
  rcases lt_trichotomy (τ u).1 (τ v).1 with hlt | heq | hgt
  · have hmul : ((τ u).1 + 1) * Fintype.card V ≤ (τ v).1 * Fintype.card V :=
      Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, one_mul] at hmul
    omega
  · rw [heq]
    omega
  · have hmul : ((τ v).1 + 1) * Fintype.card V ≤ (τ u).1 * Fintype.card V :=
      Nat.mul_le_mul_right _ hgt
    rw [Nat.add_mul, one_mul] at hmul
    omega

private noncomputable def pullbackOrder {V₁ V : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V]
    (ι : V₁ ↪ V) (π : PermanentOrder V) : PermanentOrder V₁ :=
  ClmDControls.orderOfInj
    (fun u => (π.rank (ι u)).1)
    (fun _ _ h => ι.injective (π.rank.injective (Fin.ext h)))
    (fun u => π.keyClass (ι u))
    (fun h => π.mono h)

private lemma pullbackOrder_rank_lt_iff {V₁ V : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V]
    (ι : V₁ ↪ V) (π : PermanentOrder V) (u v : V₁) :
    (pullbackOrder ι π).rank u < (pullbackOrder ι π).rank v ↔
      π.rank (ι u) < π.rank (ι v) :=
  orderOfInj_rank_lt_iff
    (fun w => (π.rank (ι w)).1)
    (fun _ _ h => ι.injective (π.rank.injective (Fin.ext h)))
    (fun w => π.keyClass (ι w))
    (fun h => π.mono h) u v

private lemma pullbackOrder_keyClass {V₁ V : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V]
    (ι : V₁ ↪ V) (π : PermanentOrder V) (u : V₁) :
    (pullbackOrder ι π).keyClass u = π.keyClass (ι u) := rfl

private lemma restrictOrder_rank_lt_iff {K : Type*} [Fintype K] [DecidableEq K]
    (π : PermanentOrder (WithPhantom K)) (u v : K) :
    (ClmDControls.restrictOrder π).rank u < (ClmDControls.restrictOrder π).rank v ↔
      π.rank (.base u) < π.rank (.base v) :=
  orderOfInj_rank_lt_iff
    (fun w => (π.rank (.base w)).1)
    (fun _ _ h => WithPhantom.base.inj (π.rank.injective (Fin.ext h)))
    (fun w => π.keyClass (.base w))
    (fun h => π.mono h) u v

private lemma restrictOrder_pullbackOrder {K₁ K : Type*}
    [Fintype K₁] [DecidableEq K₁] [Fintype K] [DecidableEq K]
    (e : K₁ ↪ K) (ι : WithPhantom K₁ ↪ WithPhantom K)
    (hι : ∀ u : K₁, ι (.base u) = .base (e u))
    (π : PermanentOrder (WithPhantom K)) :
    ClmDControls.restrictOrder (pullbackOrder ι π) =
      pullbackOrder e (ClmDControls.restrictOrder π) := by
  refine permanentOrder_ext_of_lt (fun u v => ?_) (funext fun u => ?_)
  · rw [restrictOrder_rank_lt_iff, pullbackOrder_rank_lt_iff,
      pullbackOrder_rank_lt_iff, restrictOrder_rank_lt_iff, hι u, hι v]
  · change π.keyClass (ι (.base u)) = π.keyClass (.base (e u))
    rw [hι u]

private noncomputable def extendPerm {V₁ V : Type*}
    [Fintype V₁] [DecidableEq V] (ι : V₁ ↪ V) (π₁ : Equiv.Perm V₁) : Equiv.Perm V where
  toFun v := if h : ∃ u, ι u = v then ι (π₁ h.choose) else v
  invFun v := if h : ∃ u, ι u = v then ι (π₁.symm h.choose) else v
  left_inv v := by
    by_cases h : ∃ u, ι u = v
    · simp only [dif_pos h]
      have h' : ∃ u, ι u = ι (π₁ h.choose) := ⟨π₁ h.choose, rfl⟩
      simp only [dif_pos h']
      have hc : h'.choose = π₁ h.choose := ι.injective h'.choose_spec
      rw [hc, Equiv.symm_apply_apply, h.choose_spec]
    · simp only [dif_neg h]
  right_inv v := by
    by_cases h : ∃ u, ι u = v
    · simp only [dif_pos h]
      have h' : ∃ u, ι u = ι (π₁.symm h.choose) := ⟨π₁.symm h.choose, rfl⟩
      simp only [dif_pos h']
      have hc : h'.choose = π₁.symm h.choose := ι.injective h'.choose_spec
      rw [hc, Equiv.apply_symm_apply, h.choose_spec]
    · simp only [dif_neg h]

private lemma extendPerm_apply_image {V₁ V : Type*}
    [Fintype V₁] [DecidableEq V] (ι : V₁ ↪ V) (π₁ : Equiv.Perm V₁) (u : V₁) :
    extendPerm ι π₁ (ι u) = ι (π₁ u) := by
  have h : ∃ w, ι w = ι u := ⟨u, rfl⟩
  change (if h' : ∃ w, ι w = ι u then ι (π₁ h'.choose) else ι u) = ι (π₁ u)
  rw [dif_pos h, ι.injective h.choose_spec]

private noncomputable def relRank {V₁ V : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V]
    (ι : V₁ ↪ V) (ρ : V ≃ Fin (Fintype.card V)) : V₁ ≃ Fin (Fintype.card V₁) :=
  (ClmDControls.orderOfInj
    (fun u => (ρ (ι u)).1)
    (fun _ _ h => ι.injective (ρ.injective (Fin.ext h)))
    (fun _ => 0)
    (fun _ => le_rfl)).rank

private lemma relRank_lt_iff {V₁ V : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V]
    (ι : V₁ ↪ V) (ρ : V ≃ Fin (Fintype.card V)) (u v : V₁) :
    relRank ι ρ u < relRank ι ρ v ↔ ρ (ι u) < ρ (ι v) :=
  orderOfInj_rank_lt_iff
    (fun w => (ρ (ι w)).1)
    (fun _ _ h => ι.injective (ρ.injective (Fin.ext h)))
    (fun _ => 0)
    (fun _ => le_rfl) u v

private lemma relRank_extendPerm {V₁ V : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V] [DecidableEq V]
    (ι : V₁ ↪ V) (π₁ : Equiv.Perm V₁) (ρ : V ≃ Fin (Fintype.card V)) :
    relRank ι ((extendPerm ι π₁).trans ρ) = π₁.trans (relRank ι ρ) := by
  refine equiv_fin_ext_of_lt fun u v => ?_
  simp only [relRank_lt_iff, Equiv.trans_apply, extendPerm_apply_image]

private lemma sum_relRank {V₁ V : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V] [DecidableEq V]
    (ι : V₁ ↪ V) (h : (V₁ ≃ Fin (Fintype.card V₁)) → ℝ) :
    ((Nat.factorial (Fintype.card V₁) : ℕ) : ℝ) *
        ∑ ρ : V ≃ Fin (Fintype.card V), h (relRank ι ρ) =
      ((Nat.factorial (Fintype.card V) : ℕ) : ℝ) *
        ∑ ρ₁ : V₁ ≃ Fin (Fintype.card V₁), h ρ₁ := by
  have hshift : ∀ π₁ : Equiv.Perm V₁,
      ∑ ρ : V ≃ Fin (Fintype.card V), h (π₁.trans (relRank ι ρ)) =
        ∑ ρ : V ≃ Fin (Fintype.card V), h (relRank ι ρ) := by
    intro π₁
    let eL : (V ≃ Fin (Fintype.card V)) ≃ (V ≃ Fin (Fintype.card V)) :=
      { toFun := fun ρ => (extendPerm ι π₁).trans ρ
        invFun := fun ρ => (extendPerm ι π₁).symm.trans ρ
        left_inv := fun ρ => by ext x; simp
        right_inv := fun ρ => by ext x; simp }
    have := Equiv.sum_comp eL (fun ρ => h (relRank ι ρ))
    simpa only [eL, Equiv.coe_fn_mk, relRank_extendPerm] using this
  have hcardV : Fintype.card (V ≃ Fin (Fintype.card V)) = Nat.factorial (Fintype.card V) := by
    let eV : Equiv.Perm V ≃ (V ≃ Fin (Fintype.card V)) :=
      { toFun := fun σ => σ.trans (Fintype.equivFin V)
        invFun := fun ρ => ρ.trans (Fintype.equivFin V).symm
        left_inv := fun σ => by ext x; simp
        right_inv := fun ρ => by ext x; simp }
    rw [← Fintype.card_congr eV, Fintype.card_perm]
  calc ((Nat.factorial (Fintype.card V₁) : ℕ) : ℝ) *
          ∑ ρ : V ≃ Fin (Fintype.card V), h (relRank ι ρ)
      = ∑ _π₁ : Equiv.Perm V₁, ∑ ρ : V ≃ Fin (Fintype.card V), h (relRank ι ρ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
    _ = ∑ π₁ : Equiv.Perm V₁, ∑ ρ : V ≃ Fin (Fintype.card V), h (π₁.trans (relRank ι ρ)) :=
          Finset.sum_congr rfl fun π₁ _ => (hshift π₁).symm
    _ = ∑ ρ : V ≃ Fin (Fintype.card V), ∑ π₁ : Equiv.Perm V₁, h (π₁.trans (relRank ι ρ)) :=
          Finset.sum_comm
    _ = ∑ _ρ : V ≃ Fin (Fintype.card V), ∑ ρ₁ : V₁ ≃ Fin (Fintype.card V₁), h ρ₁ := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          let eR : Equiv.Perm V₁ ≃ (V₁ ≃ Fin (Fintype.card V₁)) :=
            { toFun := fun π₁ => π₁.trans (relRank ι ρ)
              invFun := fun ρ₁ => ρ₁.trans (relRank ι ρ).symm
              left_inv := fun π₁ => by ext x; simp
              right_inv := fun ρ₁ => by ext x; simp }
          exact Equiv.sum_comp eR h
    _ = ((Nat.factorial (Fintype.card V) : ℕ) : ℝ) *
          ∑ ρ₁ : V₁ ≃ Fin (Fintype.card V₁), h ρ₁ := by
          rw [Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul]

private lemma pullback_orderOfClassPerm {V₁ V : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V] [DecidableEq V]
    (ι : V₁ ↪ V) (τ : V → KeyClass) (σ : Equiv.Perm V) :
    pullbackOrder ι (ClmDControls.orderOfClassPerm τ σ) =
      ClmDControls.orderOfClassPerm (fun u => τ (ι u))
        ((relRank ι (σ.trans (Fintype.equivFin V))).trans (Fintype.equivFin V₁).symm) := by
  refine permanentOrder_ext_of_lt (fun u v => ?_) rfl
  rw [pullbackOrder_rank_lt_iff, orderOfClassPerm_rank_lt_iff, orderOfClassPerm_rank_lt_iff]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, relRank_lt_iff]

private lemma avg_perm_pullback {V₁ V : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V] [DecidableEq V]
    (ι : V₁ ↪ V) (τ : V → KeyClass) (g : PermanentOrder V₁ → ℝ) :
    (∑ σ : Equiv.Perm V, g (pullbackOrder ι (ClmDControls.orderOfClassPerm τ σ))) /
        ((Nat.factorial (Fintype.card V) : ℕ) : ℝ) =
      (∑ σ₁ : Equiv.Perm V₁, g (ClmDControls.orderOfClassPerm (fun u => τ (ι u)) σ₁)) /
        ((Nat.factorial (Fintype.card V₁) : ℕ) : ℝ) := by
  let h : (V₁ ≃ Fin (Fintype.card V₁)) → ℝ := fun ρ₁ =>
    g (ClmDControls.orderOfClassPerm (fun u => τ (ι u))
      (ρ₁.trans (Fintype.equivFin V₁).symm))
  let eV : Equiv.Perm V ≃ (V ≃ Fin (Fintype.card V)) :=
    { toFun := fun σ => σ.trans (Fintype.equivFin V)
      invFun := fun ρ => ρ.trans (Fintype.equivFin V).symm
      left_inv := fun σ => by ext x; simp
      right_inv := fun ρ => by ext x; simp }
  let eV1 : (V₁ ≃ Fin (Fintype.card V₁)) ≃ Equiv.Perm V₁ :=
    { toFun := fun ρ₁ => ρ₁.trans (Fintype.equivFin V₁).symm
      invFun := fun σ₁ => σ₁.trans (Fintype.equivFin V₁)
      left_inv := fun ρ₁ => by ext x; simp
      right_inv := fun σ₁ => by ext x; simp }
  have hL : ∑ σ : Equiv.Perm V, g (pullbackOrder ι (ClmDControls.orderOfClassPerm τ σ)) =
      ∑ ρ : V ≃ Fin (Fintype.card V), h (relRank ι ρ) := by
    simp_rw [pullback_orderOfClassPerm]
    exact Equiv.sum_comp eV (fun ρ => h (relRank ι ρ))
  have hR : ∑ ρ₁ : V₁ ≃ Fin (Fintype.card V₁), h ρ₁ =
      ∑ σ₁ : Equiv.Perm V₁, g (ClmDControls.orderOfClassPerm (fun u => τ (ι u)) σ₁) :=
    Equiv.sum_comp eV1 (fun σ₁ => g (ClmDControls.orderOfClassPerm (fun u => τ (ι u)) σ₁))
  have hfV : ((Nat.factorial (Fintype.card V) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfV1 : ((Nat.factorial (Fintype.card V₁) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hL, ← hR, div_eq_div_iff hfV hfV1,
    mul_comm _ ((Nat.factorial (Fintype.card V₁) : ℕ) : ℝ),
    mul_comm _ ((Nat.factorial (Fintype.card V) : ℕ) : ℝ)]
  exact sum_relRank ι h

private lemma keyClassProb_pos (c : KeyClass) : 0 < keyClassProb c := by
  fin_cases c <;> norm_num [keyClassProb]

private lemma keyClassProb_sum : ∑ c : KeyClass, keyClassProb c = 1 := by
  rw [Fin.sum_univ_four]
  norm_num [keyClassProb]

private noncomputable def orderWt (V : Type*) [Fintype V] (τ : V → KeyClass) : ℝ :=
  (∏ u : V, keyClassProb (τ u)) / ((Nat.factorial (Fintype.card V) : ℕ) : ℝ)

private lemma orderWt_pos {V : Type*} [Fintype V] (τ : V → KeyClass) : 0 < orderWt V τ :=
  div_pos (Finset.prod_pos fun u _ => keyClassProb_pos (τ u))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

private lemma sum_orderWt_pullback {V₁ V : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V] [DecidableEq V]
    (ι : V₁ ↪ V) (g : PermanentOrder V₁ → ℝ) :
    ∑ τ : V → KeyClass, ∑ σ : Equiv.Perm V,
        orderWt V τ * g (pullbackOrder ι (ClmDControls.orderOfClassPerm τ σ)) =
      ∑ τ₁ : V₁ → KeyClass, ∑ σ₁ : Equiv.Perm V₁,
        orderWt V₁ τ₁ * g (ClmDControls.orderOfClassPerm τ₁ σ₁) := by
  let C := {v : V // ¬ ∃ u : V₁, ι u = v}
  let splitE : V₁ ⊕ C ≃ V :=
    { toFun := Sum.elim ι Subtype.val
      invFun := fun v => if h : ∃ u : V₁, ι u = v then Sum.inl h.choose else Sum.inr ⟨v, h⟩
      left_inv := fun s => by
        cases s with
        | inl u =>
          have h : ∃ w, ι w = ι u := ⟨u, rfl⟩
          dsimp only [Sum.elim_inl]
          rw [dif_pos h, ι.injective h.choose_spec]
        | inr c =>
          dsimp only [Sum.elim_inr]
          rw [dif_neg c.2]
      right_inv := fun v => by
        dsimp only
        by_cases h : ∃ u : V₁, ι u = v
        · rw [dif_pos h]; exact h.choose_spec
        · rw [dif_neg h]; rfl }
  let tauE : (V₁ → KeyClass) × (C → KeyClass) ≃ (V → KeyClass) :=
    { toFun := fun p v => Sum.elim p.1 p.2 (splitE.symm v)
      invFun := fun τ => (fun u => τ (ι u), fun c => τ c.1)
      left_inv := fun p => by
        apply Prod.ext <;> funext x
        · change Sum.elim p.1 p.2 (splitE.symm (splitE (Sum.inl x))) = p.1 x
          simp
        · change Sum.elim p.1 p.2 (splitE.symm (splitE (Sum.inr x))) = p.2 x
          simp
      right_inv := fun τ => by
        funext v
        dsimp only
        have : ∀ s : V₁ ⊕ C, Sum.elim (fun u => τ (ι u)) (fun c : C => τ c.1) s = τ (splitE s) := by
          intro s; cases s <;> rfl
        rw [this, splitE.apply_symm_apply] }
  have hinner : ∀ τ : V → KeyClass,
      ∑ σ : Equiv.Perm V,
          orderWt V τ * g (pullbackOrder ι (ClmDControls.orderOfClassPerm τ σ)) =
        (∏ u : V, keyClassProb (τ u)) *
          ((∑ σ₁ : Equiv.Perm V₁, g (ClmDControls.orderOfClassPerm (fun u => τ (ι u)) σ₁)) /
            ((Nat.factorial (Fintype.card V₁) : ℕ) : ℝ)) := by
    intro τ
    rw [← Finset.mul_sum, orderWt, div_mul_eq_mul_div, mul_div_assoc, avg_perm_pullback]
  simp_rw [hinner]
  rw [← Equiv.sum_comp tauE (fun τ : V → KeyClass =>
    (∏ u : V, keyClassProb (τ u)) *
      ((∑ σ₁ : Equiv.Perm V₁, g (ClmDControls.orderOfClassPerm (fun u => τ (ι u)) σ₁)) /
        ((Nat.factorial (Fintype.card V₁) : ℕ) : ℝ)))]
  rw [Fintype.sum_prod_type]
  have hprod : ∀ (τ₁ : V₁ → KeyClass) (τ₂ : C → KeyClass),
      (∏ v : V, keyClassProb (tauE (τ₁, τ₂) v)) =
        (∏ u : V₁, keyClassProb (τ₁ u)) * (∏ c : C, keyClassProb (τ₂ c)) := by
    intro τ₁ τ₂
    rw [← Equiv.prod_comp splitE (fun v => keyClassProb (tauE (τ₁, τ₂) v)), Fintype.prod_sum_type]
    congr 1 <;> refine Finset.prod_congr rfl fun x _ => ?_
    · simp [tauE]
    · simp [tauE]
  have hres : ∀ (τ₁ : V₁ → KeyClass) (τ₂ : C → KeyClass),
      (fun u => tauE (τ₁, τ₂) (ι u)) = τ₁ := by
    intro τ₁ τ₂
    funext u
    change Sum.elim τ₁ τ₂ (splitE.symm (splitE (Sum.inl u))) = τ₁ u
    simp
  have hsumC : ∑ τ₂ : C → KeyClass, ∏ c : C, keyClassProb (τ₂ c) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : C) (k : KeyClass) => keyClassProb k)]
    simp [keyClassProb_sum]
  refine Finset.sum_congr rfl fun τ₁ _ => ?_
  simp_rw [hprod, hres]
  let A : ℝ := (∑ σ₁ : Equiv.Perm V₁, g (ClmDControls.orderOfClassPerm τ₁ σ₁)) /
    ((Nat.factorial (Fintype.card V₁) : ℕ) : ℝ)
  calc ∑ τ₂ : C → KeyClass,
          (∏ u : V₁, keyClassProb (τ₁ u)) * (∏ c : C, keyClassProb (τ₂ c)) * A
      = (∏ u : V₁, keyClassProb (τ₁ u)) * A *
          ∑ τ₂ : C → KeyClass, ∏ c : C, keyClassProb (τ₂ c) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
    _ = (∏ u : V₁, keyClassProb (τ₁ u)) * A := by rw [hsumC, mul_one]
    _ = ∑ σ₁ : Equiv.Perm V₁, orderWt V₁ τ₁ * g (ClmDControls.orderOfClassPerm τ₁ σ₁) := by
          dsimp [A, orderWt]
          rw [← Finset.mul_sum, div_mul_eq_mul_div, mul_div_assoc]

private noncomputable def orderProb {V : Type*} [Fintype V] [DecidableEq V]
    (π : PermanentOrder V) : ℝ :=
  ∑ τ : V → KeyClass, ∑ σ : Equiv.Perm V,
    if ClmDControls.orderOfClassPerm τ σ = π then orderWt V τ else 0

private lemma orderOfClassPerm_self {V : Type*} [Fintype V] [DecidableEq V]
    (π : PermanentOrder V) :
    ClmDControls.orderOfClassPerm π.keyClass
      (π.rank.trans (Fintype.equivFin V).symm) = π := by
  refine permanentOrder_ext_of_lt (fun u v => ?_) rfl
  rw [orderOfClassPerm_rank_lt_iff]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  constructor
  · rintro (hlt | ⟨_, hr⟩)
    · rcases lt_trichotomy (π.rank u) (π.rank v) with h | h | h
      · exact h
      · rw [π.rank.injective h] at hlt; exact absurd hlt (lt_irrefl _)
      · exact absurd (π.mono h) (not_le_of_gt hlt)
    · exact hr
  · intro hr
    rcases lt_or_eq_of_le (π.mono hr) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hr⟩

private lemma orderProb_pos {V : Type*} [Fintype V] [DecidableEq V]
    (π : PermanentOrder V) : 0 < orderProb π := by
  unfold orderProb
  let σ₀ : Equiv.Perm V := π.rank.trans (Fintype.equivFin V).symm
  have h1 : orderWt V π.keyClass ≤
      ∑ σ : Equiv.Perm V,
        if ClmDControls.orderOfClassPerm π.keyClass σ = π then orderWt V π.keyClass else 0 := by
    have hle := Finset.single_le_sum
      (f := fun σ : Equiv.Perm V =>
        if ClmDControls.orderOfClassPerm π.keyClass σ = π then orderWt V π.keyClass else 0)
      (fun σ _ => by dsimp only; split_ifs <;> [exact (orderWt_pos _).le; exact le_rfl])
      (Finset.mem_univ σ₀)
    simpa only [σ₀, orderOfClassPerm_self π, ↓reduceIte] using hle
  have h2 : (∑ σ : Equiv.Perm V,
        if ClmDControls.orderOfClassPerm π.keyClass σ = π then orderWt V π.keyClass else 0) ≤
      ∑ τ : V → KeyClass, ∑ σ : Equiv.Perm V,
        if ClmDControls.orderOfClassPerm τ σ = π then orderWt V τ else 0 :=
    Finset.single_le_sum
      (f := fun τ : V → KeyClass => ∑ σ : Equiv.Perm V,
        if ClmDControls.orderOfClassPerm τ σ = π then orderWt V τ else 0)
      (fun τ _ => Finset.sum_nonneg fun σ _ => by
        split_ifs <;> [exact (orderWt_pos _).le; exact le_rfl])
      (Finset.mem_univ π.keyClass)
  exact lt_of_lt_of_le (orderWt_pos π.keyClass) (h1.trans h2)

private lemma sum_pullback_eq_orderProb {V₁ V : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V] [DecidableEq V]
    (ι : V₁ ↪ V) (π₁ : PermanentOrder V₁) :
    (∑ τ : V → KeyClass, ∑ σ : Equiv.Perm V,
      if pullbackOrder ι (ClmDControls.orderOfClassPerm τ σ) = π₁ then orderWt V τ else 0) =
      orderProb π₁ := by
  have h := sum_orderWt_pullback ι (fun π' => if π' = π₁ then (1 : ℝ) else 0)
  simpa [orderProb, mul_ite] using h

private lemma sum_orderWt_eq_sum_orderProb {V : Type*} [Fintype V] [DecidableEq V]
    (g : PermanentOrder V → ℝ) :
    ∑ τ : V → KeyClass, ∑ σ : Equiv.Perm V,
        orderWt V τ * g (ClmDControls.orderOfClassPerm τ σ) =
      ∑ π : PermanentOrder V, orderProb π * g π := by
  symm
  unfold orderProb
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp

/-! ### Conditional averaging of mesh laws -/

private noncomputable def condLaw {V₁ V : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V] [DecidableEq V]
    (ι : V₁ ↪ V) (ν : PermanentOrder V → Fin (meshN + 1) → ℝ)
    (π₁ : PermanentOrder V₁) (k : Fin (meshN + 1)) : ℝ :=
  (∑ τ : V → KeyClass, ∑ σ : Equiv.Perm V,
    if pullbackOrder ι (ClmDControls.orderOfClassPerm τ σ) = π₁ then
      orderWt V τ * ν (ClmDControls.orderOfClassPerm τ σ) k
    else 0) / orderProb π₁

private lemma condLaw_nonneg {V₁ V : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V] [DecidableEq V]
    (ι : V₁ ↪ V) {ν : PermanentOrder V → Fin (meshN + 1) → ℝ}
    (hν0 : ∀ π k, 0 ≤ ν π k) (π₁ : PermanentOrder V₁) (k : Fin (meshN + 1)) :
    0 ≤ condLaw ι ν π₁ k := by
  refine div_nonneg (Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun σ _ => ?_)
    (orderProb_pos π₁).le
  split_ifs
  · exact mul_nonneg (orderWt_pos τ).le (hν0 _ k)
  · exact le_rfl

private lemma condLaw_sum_mul {V₁ V : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V] [DecidableEq V]
    (ι : V₁ ↪ V) (ν : PermanentOrder V → Fin (meshN + 1) → ℝ)
    (π₁ : PermanentOrder V₁) (f : Fin (meshN + 1) → ℝ) :
    ∑ k : Fin (meshN + 1), condLaw ι ν π₁ k * f k =
      (∑ τ : V → KeyClass, ∑ σ : Equiv.Perm V,
        if pullbackOrder ι (ClmDControls.orderOfClassPerm τ σ) = π₁ then
          orderWt V τ * ∑ k : Fin (meshN + 1), ν (ClmDControls.orderOfClassPerm τ σ) k * f k
        else 0) / orderProb π₁ := by
  unfold condLaw
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : pullbackOrder ι (ClmDControls.orderOfClassPerm τ σ) = π₁
  · simp only [h, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  · simp [h]

private lemma condLaw_sum_one {V₁ V : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V] [DecidableEq V]
    (ι : V₁ ↪ V) {ν : PermanentOrder V → Fin (meshN + 1) → ℝ}
    (hν1 : ∀ π, ∑ k : Fin (meshN + 1), ν π k = 1) (π₁ : PermanentOrder V₁) :
    ∑ k : Fin (meshN + 1), condLaw ι ν π₁ k = 1 := by
  have h := condLaw_sum_mul ι ν π₁ (fun _ => 1)
  simp only [mul_one, hν1] at h
  rw [h, sum_pullback_eq_orderProb, div_self (orderProb_pos π₁).ne']

private lemma condLaw_mean_bounds {V₁ V : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V] [DecidableEq V]
    (ι : V₁ ↪ V) {ν : PermanentOrder V → Fin (meshN + 1) → ℝ} {lo hi : ℝ}
    (hνm : ∀ π, lo ≤ ∑ k : Fin (meshN + 1), ν π k * meshPoint k.1 ∧
      ∑ k : Fin (meshN + 1), ν π k * meshPoint k.1 ≤ hi)
    (π₁ : PermanentOrder V₁) :
    lo ≤ ∑ k : Fin (meshN + 1), condLaw ι ν π₁ k * meshPoint k.1 ∧
      ∑ k : Fin (meshN + 1), condLaw ι ν π₁ k * meshPoint k.1 ≤ hi := by
  have hp : 0 < orderProb π₁ := orderProb_pos π₁
  rw [condLaw_sum_mul, le_div_iff₀ hp, div_le_iff₀ hp]
  have hscale : ∀ c : ℝ, c * orderProb π₁ =
      ∑ τ : V → KeyClass, ∑ σ : Equiv.Perm V,
        if pullbackOrder ι (ClmDControls.orderOfClassPerm τ σ) = π₁ then
          orderWt V τ * c
        else 0 := by
    intro c
    rw [← sum_pullback_eq_orderProb ι π₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
  constructor
  · rw [hscale lo]
    refine Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun σ _ => ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hνm _).1 (orderWt_pos τ).le
    · exact le_rfl
  · rw [hscale hi]
    refine Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun σ _ => ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hνm _).2 (orderWt_pos τ).le
    · exact le_rfl

private lemma sum_orderWt_condLaw {V₁ V : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V] [DecidableEq V]
    (ι : V₁ ↪ V) (ν : PermanentOrder V → Fin (meshN + 1) → ℝ)
    (φ : PermanentOrder V₁ → Fin (meshN + 1) → ℝ) :
    ∑ τ₁ : V₁ → KeyClass, ∑ σ₁ : Equiv.Perm V₁,
        orderWt V₁ τ₁ * ∑ k : Fin (meshN + 1),
          condLaw ι ν (ClmDControls.orderOfClassPerm τ₁ σ₁) k *
            φ (ClmDControls.orderOfClassPerm τ₁ σ₁) k =
      ∑ τ : V → KeyClass, ∑ σ : Equiv.Perm V,
        orderWt V τ * ∑ k : Fin (meshN + 1),
          ν (ClmDControls.orderOfClassPerm τ σ) k *
            φ (pullbackOrder ι (ClmDControls.orderOfClassPerm τ σ)) k := by
  rw [sum_orderWt_eq_sum_orderProb (fun π₁ => ∑ k, condLaw ι ν π₁ k * φ π₁ k)]
  have hterm : ∀ π₁ : PermanentOrder V₁,
      orderProb π₁ * (∑ k : Fin (meshN + 1), condLaw ι ν π₁ k * φ π₁ k) =
        ∑ τ : V → KeyClass, ∑ σ : Equiv.Perm V,
          if pullbackOrder ι (ClmDControls.orderOfClassPerm τ σ) = π₁ then
            orderWt V τ * ∑ k : Fin (meshN + 1),
              ν (ClmDControls.orderOfClassPerm τ σ) k * φ π₁ k
          else 0 := by
    intro π₁
    rw [condLaw_sum_mul, mul_div_cancel₀ _ (orderProb_pos π₁).ne']
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp

/-! ### General mesh-test transfer under mixtures of embeddings -/

private lemma exists_extend_withPhantom {K₁ K : Type*}
    (e : K₁ ↪ K) (self₁ : K₁) (self : K) (he : e self₁ = self)
    (B : WithPhantom K) (hB : B ≠ .base self) :
    ∃ (ι : WithPhantom K₁ ↪ WithPhantom K) (B₁ : WithPhantom K₁),
      (∀ u : K₁, ι (.base u) = .base (e u)) ∧ B₁ ≠ .base self₁ ∧ ι B₁ = B := by
  by_cases h : ∃ u : K₁, WithPhantom.base (e u) = B
  · rcases h with ⟨u, hu⟩
    let ι : WithPhantom K₁ ↪ WithPhantom K :=
      { toFun := fun | .base x => .base (e x) | .phantom => .phantom
        inj' := by
          intro a b hab
          cases a <;> cases b
          · exact congrArg WithPhantom.base (e.injective (WithPhantom.base.inj hab))
          · cases hab
          · cases hab
          · rfl }
    refine ⟨ι, .base u, fun _ => rfl, ?_, hu⟩
    intro hEq
    have hu_eq : u = self₁ := WithPhantom.base.inj hEq
    exact hB (by rw [← hu, hu_eq, he])
  · let ι : WithPhantom K₁ ↪ WithPhantom K :=
      { toFun := fun | .base x => .base (e x) | .phantom => B
        inj' := by
          intro a b hab
          cases a with
          | base x =>
            cases b with
            | base y => exact congrArg WithPhantom.base (e.injective (WithPhantom.base.inj hab))
            | phantom => exact absurd ⟨x, hab⟩ h
          | phantom =>
            cases b with
            | base y => exact absurd ⟨y, hab.symm⟩ h
            | phantom => rfl }
    exact ⟨ι, .phantom, fun _ => rfl, (fun hEq => nomatch hEq), rfl⟩

private lemma orderPredecessorMass_eq_sum {K : Type*} [Fintype K]
    (π : PermanentOrder K) (prob : K → ℝ) (self : K) :
    orderPredecessorMass π prob self =
      ∑ u : K, if π.rank u < π.rank self then prob u else 0 := by
  unfold orderPredecessorMass PermanentOrder.precedes
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : π.rank u < π.rank self <;> simp [h]

private lemma orderPredecessorMass_bounds {K : Type*} [Fintype K] [DecidableEq K]
    (π : PermanentOrder K) (prob : K → ℝ) (self : K)
    (h0 : ∀ u, 0 ≤ prob u) (h1 : ∑ u, prob u = 1) :
    0 ≤ orderPredecessorMass π prob self ∧
      orderPredecessorMass π prob self + prob self ≤ 1 := by
  rw [orderPredecessorMass_eq_sum]
  refine ⟨Finset.sum_nonneg fun u _ => by split_ifs <;> [exact h0 u; exact le_rfl], ?_⟩
  have hle : (∑ u : K, if π.rank u < π.rank self then prob u else 0) ≤
      ∑ u ∈ Finset.univ.erase self, prob u := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun u => if π.rank u < π.rank self then prob u else 0) (Finset.mem_univ self)]
    simp only [lt_irrefl, ↓reduceIte, zero_add]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs <;> [exact le_rfl; exact h0 u]
  have her : ∑ u ∈ Finset.univ.erase self, prob u = 1 - prob self := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ self), h1]
  linarith

private noncomputable def meshGain {K : Type*} [Fintype K] [DecidableEq K]
    (Z : PermanentOrder K → ℝ → ℝ)
    (ν : PermanentOrder (WithPhantom K) → Fin (meshN + 1) → ℝ) (σ : Bool) : ℝ :=
  if σ then
    ∑ τ : WithPhantom K → KeyClass, ∑ σ_ord : Equiv.Perm (WithPhantom K),
      orderWt (WithPhantom K) τ * ∑ k : Fin (meshN + 1),
        ν (ClmDControls.orderOfClassPerm τ σ_ord) k *
          Z (ClmDControls.restrictOrder (ClmDControls.orderOfClassPerm τ σ_ord))
            (1 - meshPoint k.1)
  else 0

private noncomputable def meshOld {K : Type*} [Fintype K] [DecidableEq K]
    (ev : KeyClass → Fin 2 → ℝ → ℝ → ℝ) (self : K) (q : ℝ)
    (ν : PermanentOrder (WithPhantom K) → Fin (meshN + 1) → ℝ)
    (A : WithPhantom K) : ℝ :=
  ∑ τ : WithPhantom K → KeyClass, ∑ σ_ord : Equiv.Perm (WithPhantom K),
    orderWt (WithPhantom K) τ * ∑ k : Fin (meshN + 1),
      ν (ClmDControls.orderOfClassPerm τ σ_ord) k *
        ev ((ClmDControls.orderOfClassPerm τ σ_ord).keyClass (.base self))
          (if (ClmDControls.orderOfClassPerm τ σ_ord).rank A <
              (ClmDControls.orderOfClassPerm τ σ_ord).rank (.base self) then 1 else 0)
          q (meshPoint k.1)

private noncomputable def meshNew {K : Type*} [Fintype K] [DecidableEq K]
    (ev : KeyClass → Fin 2 → ℝ → ℝ → ℝ) (self : K) (t q1 : ℝ) (σ : Bool)
    (xFn : PermanentOrder K → ℝ) (Z : PermanentOrder K → ℝ → ℝ)
    (ν : PermanentOrder (WithPhantom K) → Fin (meshN + 1) → ℝ)
    (B : WithPhantom K) : ℝ :=
  ∑ τ : WithPhantom K → KeyClass, ∑ σ_ord : Equiv.Perm (WithPhantom K),
    orderWt (WithPhantom K) τ * ∑ k : Fin (meshN + 1),
      ν (ClmDControls.orderOfClassPerm τ σ_ord) k *
        newCost
          (ev ((ClmDControls.orderOfClassPerm τ σ_ord).keyClass (.base self))
            (if (ClmDControls.orderOfClassPerm τ σ_ord).rank B <
                (ClmDControls.orderOfClassPerm τ σ_ord).rank (.base self) then 1 else 0)
            q1)
          t σ (1 - meshPoint k.1)
          (xFn (ClmDControls.restrictOrder (ClmDControls.orderOfClassPerm τ σ_ord)))
          (Z (ClmDControls.restrictOrder (ClmDControls.orderOfClassPerm τ σ_ord))
            (1 - meshPoint k.1))

private lemma passesMeshTestsOn_iff {K : Type*} [Fintype K] [DecidableEq K]
    (γ : ℝ) (prob : K → ℝ) (self : K) (Z : PermanentOrder K → ℝ → ℝ)
    (b s : ℝ) (σ : Bool) :
    ClmDControls.passesMeshTestsOn γ prob self Z b s σ ↔
      ∀ (q : ℝ), 0 ≤ q → q ≤ exposureCap →
      ∀ (X : ℝ), exposureLower q ≤ X → X ≤ exposureUpper q →
      ∀ (ν : PermanentOrder (WithPhantom K) → Fin (meshN + 1) → ℝ),
        (∀ π k, 0 ≤ ν π k) →
        (∀ π, ∑ k : Fin (meshN + 1), ν π k = 1) →
        (∀ π, X ≤ (∑ k : Fin (meshN + 1), ν π k * meshPoint k.1) ∧
              (∑ k : Fin (meshN + 1), ν π k * meshPoint k.1) ≤ exposureUpper q) →
        ∀ B ∈ rivalsOf self,
          (0 : ℝ) ≤ (if σ then meshGain Z ν σ - γ * b else (0 : ℝ)) +
            (b + s) * ((rivalsOf self).sup'
              ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
              (meshOld paperCostTable.eval self q ν) -
              paperCostTable.evalBaseline q * X) -
            s * (meshNew paperCostTable.eval self (prob self)
              (exposureUpdate q (prob self) (if σ then 1 else 0)) σ
              (fun π => orderPredecessorMass π prob self) Z ν B -
              paperCostTable.evalBaseline
                (exposureUpdate q (prob self) (if σ then 1 else 0)) *
                indepCoverageUpdate X (prob self) (if σ then 1 else 0)) := by
  unfold ClmDControls.passesMeshTestsOn meshGain meshOld meshNew orderWt newCost
  dsimp only
  first
  | exact Iff.rfl
  | (refine forall_congr' fun q => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun X => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun ν => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => forall_congr' fun B => forall_congr' fun _ => ?_
     apply Iff.of_eq
     congr!)

private lemma sum_orderWt_mix {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (w : I → ℝ) (ν : PermanentOrder V → Fin (meshN + 1) → ℝ)
    (φ : I → PermanentOrder V → Fin (meshN + 1) → ℝ) :
    (∑ α : I, w α * ∑ τ : V → KeyClass, ∑ σ_ord : Equiv.Perm V,
      orderWt V τ * ∑ k : Fin (meshN + 1),
        ν (ClmDControls.orderOfClassPerm τ σ_ord) k *
          φ α (ClmDControls.orderOfClassPerm τ σ_ord) k) =
    ∑ τ : V → KeyClass, ∑ σ_ord : Equiv.Perm V,
      orderWt V τ * ∑ k : Fin (meshN + 1),
        ν (ClmDControls.orderOfClassPerm τ σ_ord) k *
          ∑ α : I, w α * φ α (ClmDControls.orderOfClassPerm τ σ_ord) k := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ_ord _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun α _ => by ring

private lemma meshGain_condLaw {K₁ K : Type*}
    [Fintype K₁] [DecidableEq K₁] [Fintype K] [DecidableEq K]
    (e : K₁ ↪ K) (ι : WithPhantom K₁ ↪ WithPhantom K)
    (hι : ∀ u : K₁, ι (.base u) = .base (e u))
    (Z₁ : PermanentOrder K₁ → ℝ → ℝ)
    (ν : PermanentOrder (WithPhantom K) → Fin (meshN + 1) → ℝ) (σ : Bool) :
    meshGain Z₁ (condLaw ι ν) σ =
      meshGain (fun π => Z₁ (pullbackOrder e π)) ν σ := by
  unfold meshGain
  by_cases hσ : σ = true
  · simp only [if_pos hσ]
    rw [sum_orderWt_condLaw ι ν
      (fun π₁ k => Z₁ (ClmDControls.restrictOrder π₁) (1 - meshPoint k.1))]
    try dsimp only
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ_ord _ => ?_
    refine congrArg (orderWt (WithPhantom K) τ * ·) ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [restrictOrder_pullbackOrder e ι hι]
  · simp only [if_neg hσ]

private lemma meshOld_condLaw {K₁ K : Type*}
    [Fintype K₁] [DecidableEq K₁] [Fintype K] [DecidableEq K]
    (ev : KeyClass → Fin 2 → ℝ → ℝ → ℝ)
    (ι : WithPhantom K₁ ↪ WithPhantom K)
    (self₁ : K₁) (self : K) (hι_self : ι (.base self₁) = .base self)
    (q : ℝ) (ν : PermanentOrder (WithPhantom K) → Fin (meshN + 1) → ℝ)
    (A₁ : WithPhantom K₁) :
    meshOld ev self₁ q (condLaw ι ν) A₁ = meshOld ev self q ν (ι A₁) := by
  unfold meshOld
  rw [sum_orderWt_condLaw ι ν
    (fun π₁ k => ev (π₁.keyClass (.base self₁))
      (if π₁.rank A₁ < π₁.rank (.base self₁) then 1 else 0) q (meshPoint k.1))]
  try dsimp only
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ_ord _ => ?_
  refine congrArg (orderWt (WithPhantom K) τ * ·) ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  have heA :
      (if (pullbackOrder ι (ClmDControls.orderOfClassPerm τ σ_ord)).rank A₁ <
          (pullbackOrder ι (ClmDControls.orderOfClassPerm τ σ_ord)).rank (.base self₁)
        then (1 : Fin 2) else 0) =
      (if (ClmDControls.orderOfClassPerm τ σ_ord).rank (ι A₁) <
          (ClmDControls.orderOfClassPerm τ σ_ord).rank (.base self)
        then (1 : Fin 2) else 0) :=
    if_congr (by rw [pullbackOrder_rank_lt_iff, hι_self]) rfl rfl
  rw [pullbackOrder_keyClass, hι_self, heA]

private lemma meshNew_condLaw {K₁ K : Type*}
    [Fintype K₁] [DecidableEq K₁] [Fintype K] [DecidableEq K]
    (ev : KeyClass → Fin 2 → ℝ → ℝ → ℝ)
    (e : K₁ ↪ K) (ι : WithPhantom K₁ ↪ WithPhantom K)
    (hι : ∀ u : K₁, ι (.base u) = .base (e u))
    (self₁ : K₁) (self : K) (hι_self : ι (.base self₁) = .base self)
    (B₁ : WithPhantom K₁) (B : WithPhantom K) (hι_B : ι B₁ = B)
    (t q1 : ℝ) (σ : Bool)
    (xFn₁ : PermanentOrder K₁ → ℝ) (Z₁ : PermanentOrder K₁ → ℝ → ℝ)
    (ν : PermanentOrder (WithPhantom K) → Fin (meshN + 1) → ℝ) :
    meshNew ev self₁ t q1 σ xFn₁ Z₁ (condLaw ι ν) B₁ =
      meshNew ev self t q1 σ
        (fun π => xFn₁ (pullbackOrder e π))
        (fun π => Z₁ (pullbackOrder e π)) ν B := by
  unfold meshNew
  rw [sum_orderWt_condLaw ι ν
    (fun π₁ k => newCost
      (ev (π₁.keyClass (.base self₁))
        (if π₁.rank B₁ < π₁.rank (.base self₁) then 1 else 0) q1)
      t σ (1 - meshPoint k.1)
      (xFn₁ (ClmDControls.restrictOrder π₁))
      (Z₁ (ClmDControls.restrictOrder π₁) (1 - meshPoint k.1)))]
  try dsimp only
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ_ord _ => ?_
  refine congrArg (orderWt (WithPhantom K) τ * ·) ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  have heB :
      (if (pullbackOrder ι (ClmDControls.orderOfClassPerm τ σ_ord)).rank B₁ <
          (pullbackOrder ι (ClmDControls.orderOfClassPerm τ σ_ord)).rank (.base self₁)
        then (1 : Fin 2) else 0) =
      (if (ClmDControls.orderOfClassPerm τ σ_ord).rank B <
          (ClmDControls.orderOfClassPerm τ σ_ord).rank (.base self)
        then (1 : Fin 2) else 0) :=
    if_congr (by rw [pullbackOrder_rank_lt_iff, hι_B, hι_self]) rfl rfl
  rw [restrictOrder_pullbackOrder e ι hι, pullbackOrder_keyClass, hι_self, heB]

private lemma meshGain_mix {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    (w : I → ℝ) (Zα : I → PermanentOrder K → ℝ → ℝ) (Z : PermanentOrder K → ℝ → ℝ)
    (hZ : ∀ π r, Z π r = ∑ α, w α * Zα α π r)
    (ν : PermanentOrder (WithPhantom K) → Fin (meshN + 1) → ℝ) (σ : Bool) :
    ∑ α : I, w α * meshGain (Zα α) ν σ = meshGain Z ν σ := by
  unfold meshGain
  by_cases hσ : σ = true
  · simp only [if_pos hσ]
    rw [sum_orderWt_mix w ν
      (fun α π k => Zα α (ClmDControls.restrictOrder π) (1 - meshPoint k.1))]
    try dsimp only
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ_ord _ => ?_
    refine congrArg (orderWt (WithPhantom K) τ * ·) ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hZ]
  · simp only [if_neg hσ, mul_zero, Finset.sum_const_zero]

private lemma meshNew_mix_le {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    (ev : KeyClass → Fin 2 → ℝ → ℝ → ℝ) (self : K) (t q1 : ℝ) (σ : Bool)
    (hev : ∀ c e, ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (ev c e q1))
    (ht0 : 0 ≤ t)
    (w : I → ℝ) (hw0 : ∀ α, 0 ≤ w α) (hw1 : ∑ α, w α = 1)
    (xα : I → PermanentOrder K → ℝ) (xFn : PermanentOrder K → ℝ)
    (Zα : I → PermanentOrder K → ℝ → ℝ) (Z : PermanentOrder K → ℝ → ℝ)
    (hx : ∀ π, xFn π = ∑ α, w α * xα α π)
    (hZ : ∀ π r, Z π r = ∑ α, w α * Zα α π r)
    (hx0 : ∀ α π, 0 ≤ xα α π) (hxt : ∀ α π, xα α π + t ≤ 1)
    (hz_lo : ∀ α π r, r ∈ Set.Icc (0 : ℝ) 1 → t * r ≤ Zα α π r)
    (hz_hi : ∀ α π r, r ∈ Set.Icc (0 : ℝ) 1 → Zα α π r ≤ min t ((xα α π + t) * r))
    (ν : PermanentOrder (WithPhantom K) → Fin (meshN + 1) → ℝ)
    (hν0 : ∀ π k, 0 ≤ ν π k) (B : WithPhantom K) :
    meshNew ev self t q1 σ xFn Z ν B ≤
      ∑ α : I, w α * meshNew ev self t q1 σ (xα α) (Zα α) ν B := by
  unfold meshNew
  rw [sum_orderWt_mix w ν (fun α π k =>
    newCost
      (ev (π.keyClass (.base self))
        (if π.rank B < π.rank (.base self) then 1 else 0) q1)
      t σ (1 - meshPoint k.1)
      (xα α (ClmDControls.restrictOrder π))
      (Zα α (ClmDControls.restrictOrder π) (1 - meshPoint k.1)))]
  try dsimp only
  refine Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun σ_ord _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (orderWt_pos τ).le
  refine Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hν0 _ k)
  have hr : 1 - meshPoint k.1 ∈ Set.Icc (0 : ℝ) 1 :=
    Proof_clm_4_1_Race2.one_sub_meshPoint_mem_Icc (Nat.lt_succ_iff.mp k.2)
  rw [hx, hZ]
  exact newCost_sum_le (hev _ _) ht0 hr σ w _ _ hw0 hw1
    (fun α => hx0 α _) (fun α => hxt α _)
    (fun α => hz_lo α _ _ hr) (fun α => hz_hi α _ _ hr)

private lemma step_mono_old {G bs O1 O2 S : ℝ}
    (hbs : 0 ≤ bs) (hO : O1 ≤ O2) (h : 0 ≤ G + bs * O1 - S) :
    0 ≤ G + bs * O2 - S := by
  nlinarith

private lemma weighted_step_ineq {I : Type*} [Fintype I]
    (w g n : I → ℝ) (G N O B1 γb bs s : ℝ) (σ : Bool)
    (hw0 : ∀ α, 0 ≤ w α) (hw1 : ∑ α, w α = 1) (hs0 : 0 ≤ s)
    (hG : ∑ α, w α * g α = G) (hN : N ≤ ∑ α, w α * n α)
    (hstep : ∀ α, 0 ≤ (if σ then g α - γb else 0) + bs * O - s * (n α - B1)) :
    0 ≤ (if σ then G - γb else 0) + bs * O - s * (N - B1) := by
  have havg : 0 ≤ ∑ α : I, w α *
      ((if σ then g α - γb else 0) + bs * O - s * (n α - B1)) :=
    Finset.sum_nonneg fun α _ => mul_nonneg (hw0 α) (hstep α)
  have hg_eq : ∑ α : I, w α * (if σ then g α - γb else 0) =
      if σ then G - γb else 0 := by
    by_cases hσ : σ = true
    · simp only [if_pos hσ, mul_sub, Finset.sum_sub_distrib, hG,
        ← Finset.sum_mul, hw1, one_mul]
    · simp only [if_neg hσ, mul_zero, Finset.sum_const_zero]
  have havg_eq : (∑ α : I, w α *
      ((if σ then g α - γb else 0) + bs * O - s * (n α - B1))) =
      (if σ then G - γb else 0) + bs * O - s * (∑ α : I, w α * n α) + s * B1 := by
    calc (∑ α : I, w α * ((if σ then g α - γb else 0) + bs * O - s * (n α - B1)))
        = ∑ α : I, (w α * (if σ then g α - γb else 0) + w α * (bs * O) -
            s * (w α * n α) + w α * (s * B1)) :=
          Finset.sum_congr rfl fun α _ => by ring
      _ = (∑ α : I, w α * (if σ then g α - γb else 0)) +
            (∑ α : I, w α * (bs * O)) -
            (∑ α : I, s * (w α * n α)) +
            (∑ α : I, w α * (s * B1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (if σ then G - γb else 0) + bs * O - s * (∑ α : I, w α * n α) + s * B1 := by
          rw [hg_eq, ← Finset.sum_mul Finset.univ w (bs * O), ← Finset.mul_sum,
            ← Finset.sum_mul Finset.univ w (s * B1), hw1, one_mul, one_mul]
  rw [havg_eq] at havg
  have hsN : s * N ≤ s * ∑ α : I, w α * n α := mul_le_mul_of_nonneg_left hN hs0
  rw [mul_sub]
  linarith

private lemma passesMeshTestsOn_of_mixture
    {I K₁ K : Type*} [Fintype I] [Fintype K₁] [DecidableEq K₁] [Fintype K] [DecidableEq K]
    (w : I → ℝ) (hw0 : ∀ α, 0 ≤ w α) (hw1 : ∑ α, w α = 1)
    (e : I → K₁ ↪ K) (self₁ : K₁) (self : K) (he_self : ∀ α, e α self₁ = self)
    (prob₁ : K₁ → ℝ) (prob : K → ℝ)
    (ht_eq : prob₁ self₁ = prob self)
    (hprob₁_nonneg : ∀ u, 0 ≤ prob₁ u)
    (hprob₁_sum : ∑ u, prob₁ u = 1)
    (Z₁ : PermanentOrder K₁ → ℝ → ℝ) (Z : PermanentOrder K → ℝ → ℝ)
    (hZ₁ : ∀ π₁, IsControl (prob₁ self₁) (orderPredecessorMass π₁ prob₁ self₁) (Z₁ π₁))
    (hZ_mix : ∀ (π : PermanentOrder K) (r : ℝ),
      Z π r = ∑ α, w α * Z₁ (pullbackOrder (e α) π) r)
    (hx_mix : ∀ π : PermanentOrder K,
      orderPredecessorMass π prob self =
        ∑ α, w α * orderPredecessorMass (pullbackOrder (e α) π) prob₁ self₁)
    {γ b s : ℝ} (hb0 : 0 ≤ b) (hs0 : 0 ≤ s) (σ : Bool)
    (hpass : ClmDControls.passesMeshTestsOn γ prob₁ self₁ Z₁ b s σ) :
    ClmDControls.passesMeshTestsOn γ prob self Z b s σ := by
  rw [passesMeshTestsOn_iff] at hpass ⊢
  intro q hq0 hqQ X hXlo hXhi ν hν0 hν1 hνm B hB
  let t : ℝ := prob self
  let σr : ℝ := if σ then 1 else 0
  let q1 : ℝ := exposureUpdate q t σr
  let X1 : ℝ := indepCoverageUpdate X t σr
  have ht0 : 0 ≤ t := by dsimp only [t]; rw [← ht_eq]; exact hprob₁_nonneg self₁
  have hσr0 : 0 ≤ σr := by dsimp only [σr]; split_ifs <;> norm_num
  have hq1_mem : q1 ∈ Set.Icc (0 : ℝ) maxExposure := exposureUpdate_mem_Icc hq0 ht0 hσr0
  let hne_riv : (rivalsOf self).Nonempty :=
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
  let hne_riv₁ : (rivalsOf self₁).Nonempty :=
    ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
  let Zα : I → PermanentOrder K → ℝ → ℝ := fun α π => Z₁ (pullbackOrder (e α) π)
  let xα : I → PermanentOrder K → ℝ :=
    fun α π => orderPredecessorMass (pullbackOrder (e α) π) prob₁ self₁
  refine weighted_step_ineq w
    (fun α => meshGain (Zα α) ν σ)
    (fun α => meshNew paperCostTable.eval self t q1 σ (xα α) (Zα α) ν B)
    (meshGain Z ν σ)
    (meshNew paperCostTable.eval self t q1 σ (fun π => orderPredecessorMass π prob self) Z ν B)
    ((rivalsOf self).sup' hne_riv (meshOld paperCostTable.eval self q ν) -
      paperCostTable.evalBaseline q * X)
    (paperCostTable.evalBaseline q1 * X1)
    (γ * b) (b + s) s σ hw0 hw1 hs0
    (meshGain_mix w Zα Z hZ_mix ν σ)
    (meshNew_mix_le paperCostTable.eval self t q1 σ
      (fun c eB => paperCostTable_eval_convexOn c eB hq1_mem)
      ht0 w hw0 hw1 xα (fun π => orderPredecessorMass π prob self) Zα Z hx_mix hZ_mix
      (fun α π => (orderPredecessorMass_bounds _ prob₁ self₁ hprob₁_nonneg hprob₁_sum).1)
      (fun α π => by
        have hb := (orderPredecessorMass_bounds (pullbackOrder (e α) π) prob₁ self₁
          hprob₁_nonneg hprob₁_sum).2
        dsimp only [xα, t]; rw [← ht_eq]; exact hb)
      (fun α π r hr => by
        have henv := (Proof_clm_4_1_Race2.control_envelope
          (hZ₁ (pullbackOrder (e α) π)) hr).1
        dsimp only [Zα, t]; rw [← ht_eq]; exact henv)
      (fun α π r hr => by
        have henv := (Proof_clm_4_1_Race2.control_envelope
          (hZ₁ (pullbackOrder (e α) π)) hr).2
        dsimp only [Zα, xα, t]; rw [← ht_eq]; exact henv)
      ν hν0 B)
    (fun α => ?_)
  obtain ⟨ι, B₁, hι_base, hB₁_ne, hι_B⟩ :=
    exists_extend_withPhantom (e α) self₁ self (he_self α) B (Finset.ne_of_mem_erase hB)
  have hι_self : ι (.base self₁) = .base self := by rw [hι_base, he_self α]
  have hB₁_mem : B₁ ∈ rivalsOf self₁ := Finset.mem_erase.mpr ⟨hB₁_ne, Finset.mem_univ _⟩
  have hpα := hpass q hq0 hqQ X hXlo hXhi (condLaw ι ν)
    (condLaw_nonneg ι hν0) (condLaw_sum_one ι hν1) (condLaw_mean_bounds ι hνm) B₁ hB₁_mem
  rw [ht_eq,
    meshGain_condLaw (e α) ι hι_base Z₁ ν σ,
    meshNew_condLaw paperCostTable.eval (e α) ι hι_base self₁ self hι_self B₁ B hι_B
      (prob self) (exposureUpdate q (prob self) (if σ then 1 else 0)) σ
      (fun π₁ => orderPredecessorMass π₁ prob₁ self₁) Z₁ ν] at hpα
  have hsup_le :
      (rivalsOf self₁).sup' hne_riv₁ (meshOld paperCostTable.eval self₁ q (condLaw ι ν)) ≤
        (rivalsOf self).sup' hne_riv (meshOld paperCostTable.eval self q ν) := by
    refine Finset.sup'_le hne_riv₁ _ fun A₁ hA₁ => ?_
    rw [meshOld_condLaw paperCostTable.eval ι self₁ self hι_self q ν A₁]
    refine Finset.le_sup' (meshOld paperCostTable.eval self q ν) ?_
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hEq
    exact Finset.ne_of_mem_erase hA₁ (ι.injective (hEq.trans hι_self.symm))
  exact step_mono_old (add_nonneg hb0 hs0)
    (sub_le_sub_right hsup_le (paperCostTable.evalBaseline q * X)) hpα

/-! ### Control linearity, convex combinations, and rational casts -/

private lemma controlOfRatBreakpoints_sum {I : Type*} (s : Finset I)
    (w : I → ℚ) (vals : I → Fin (meshN + 1) → ℚ) (r : ℝ) :
    ClmDControls.controlOfRatBreakpoints (fun k => ∑ α ∈ s, w α * vals α k) r =
      ∑ α ∈ s, (w α : ℝ) * ClmDControls.controlOfRatBreakpoints (vals α) r := by
  unfold ClmDControls.controlOfRatBreakpoints meshInterp
  have hL :
      (∑ k ∈ Finset.range (meshN + 1),
        (if h : k < meshN + 1 then ((∑ α ∈ s, w α * vals α ⟨k, h⟩ : ℚ) : ℝ) else 0) *
          max 0 (1 - |(meshN : ℝ) * r - (k : ℝ)|)) =
      ∑ k ∈ Finset.range (meshN + 1), ∑ α ∈ s,
        (w α : ℝ) * ((if h : k < meshN + 1 then (vals α ⟨k, h⟩ : ℝ) else 0) *
          max 0 (1 - |(meshN : ℝ) * r - (k : ℝ)|)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < meshN + 1 := Finset.mem_range.mp hk
    simp only [dif_pos hk', Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, mul_assoc]
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]

private lemma isControl_convex_comb {I : Type*} (s : Finset I)
    (w x : I → ℝ) (Z : I → ℝ → ℝ) (t : ℝ)
    (hw0 : ∀ α ∈ s, 0 ≤ w α) (hw1 : ∑ α ∈ s, w α = 1)
    (hZ : ∀ α ∈ s, IsControl t (x α) (Z α)) :
    IsControl t (∑ α ∈ s, w α * x α) (fun r => ∑ α ∈ s, w α * Z α r) := by
  have haff_piece : ∀ k < meshN,
      let m : ℝ := (meshPoint k + meshPoint (k + 1)) / 2
      let a : I → ℝ := fun α => deriv (Z α) m
      let b : I → ℝ := fun α => Z α (meshPoint k) - a α * meshPoint k
      m ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)) ∧
        ∀ r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)),
          (∑ α ∈ s, w α * Z α r) = (∑ α ∈ s, w α * a α) * r + ∑ α ∈ s, w α * b α := by
    intro k hk m a b
    have hlt := Proof_clm_4_1_Race2.meshPoint_lt (Nat.lt_succ_self k)
    have hm : m ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)) := by
      dsimp [m]; exact ⟨by linarith, by linarith⟩
    refine ⟨hm, fun r hr => ?_⟩
    have hterm : ∀ α ∈ s, Z α r = a α * r + b α := by
      intro α hα
      rcases (hZ α hα).1.2 k hk with ⟨aα, bα, haff⟩
      have haα : a α = aα := Proof_clm_4_1_Race2.deriv_eq_of_eq_affine_on_Icc haff hm
      have hbα : b α = bα := by
        dsimp [b]
        rw [haff (meshPoint k) ⟨le_rfl, hlt.le⟩, haα]
        ring
      rw [haα, hbα]
      exact haff r hr
    calc ∑ α ∈ s, w α * Z α r
        = ∑ α ∈ s, w α * (a α * r + b α) :=
          Finset.sum_congr rfl fun α hα => by rw [hterm α hα]
      _ = (∑ α ∈ s, w α * a α) * r + ∑ α ∈ s, w α * b α := by
          simp_rw [mul_add, ← mul_assoc]
          rw [Finset.sum_add_distrib, Finset.sum_mul]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_finset_sum s fun α hα => continuousOn_const.mul (hZ α hα).1.1
  · intro k hk
    exact ⟨_, _, (haff_piece k hk).2⟩
  · exact Finset.sum_eq_zero fun α hα => by rw [(hZ α hα).2.1, mul_zero]
  · calc ∑ α ∈ s, w α * Z α 1
        = ∑ α ∈ s, w α * t := Finset.sum_congr rfl fun α hα => by rw [(hZ α hα).2.2.1]
      _ = (∑ α ∈ s, w α) * t := (Finset.sum_mul s w t).symm
      _ = t := by rw [hw1, one_mul]
  · intro k hk r hr
    obtain ⟨hm, haff⟩ := haff_piece k hk
    rw [Proof_clm_4_1_Race2.deriv_eq_of_eq_affine_on_Icc haff hr]
    refine ⟨Finset.sum_nonneg fun α hα =>
      mul_nonneg (hw0 α hα) ((hZ α hα).2.2.2.1 k hk _ hm).1, ?_⟩
    calc ∑ α ∈ s, w α * deriv (Z α) ((meshPoint k + meshPoint (k + 1)) / 2)
        ≤ ∑ α ∈ s, w α * (x α + t) := Finset.sum_le_sum fun α hα =>
          mul_le_mul_of_nonneg_left ((hZ α hα).2.2.2.1 k hk _ hm).2 (hw0 α hα)
      _ = (∑ α ∈ s, w α * x α) + t := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  · intro r hr
    calc t * r = (∑ α ∈ s, w α) * (t * r) := by rw [hw1, one_mul]
      _ = ∑ α ∈ s, w α * (t * r) := Finset.sum_mul s w (t * r)
      _ ≤ ∑ α ∈ s, w α * Z α r := Finset.sum_le_sum fun α hα =>
          mul_le_mul_of_nonneg_left ((hZ α hα).2.2.2.2 r hr) (hw0 α hα)

private lemma predecessorMassRat_cast {n : ℕ} (d : Option (Fin n) → ℚ)
    (π : PermanentOrder (Option (Fin n))) (v : Option (Fin n)) :
    (ClmDControls.predecessorMassRat d π v : ℝ) =
      orderPredecessorMass π (fun u => (d u : ℝ)) v := by
  unfold ClmDControls.predecessorMassRat orderPredecessorMass PermanentOrder.precedes
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : π.rank u < π.rank v <;> simp [h]

private lemma smoothedControl_eq_controlOfRatBreakpoints (t x η : ℚ) :
    smoothedControl (t : ℝ) (x : ℝ) (η : ℝ) =
      ClmDControls.controlOfRatBreakpoints (ClmDControls.smoothedBreakpointsQ t x η) := by
  unfold smoothedControl ClmDControls.controlOfRatBreakpoints
  refine Proof_clm_4_1_Race2.meshInterp_congr fun k hk => ?_
  have hk' : k < meshN + 1 := Nat.lt_succ_of_le hk
  rw [dif_pos hk']
  unfold ClmDControls.smoothedBreakpointsQ ClmDControls.smoothedControlBreakpointQ
    smoothedControlBreakpoint meshPoint
  by_cases hη : η = 0
  · subst hη; simp
  · simp [hη]

private lemma simplex_sum_erase (base : ClmDControls.SimplexVertexInput) :
    ∑ j ∈ Finset.univ.erase base.i, base.d j = 1 - base.d base.i := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ base.i), base.d_sum]

private lemma allVertices_nodup (n : ℕ) : (ClmDControls.allVertices n).Nodup := by
  unfold ClmDControls.allVertices
  rw [List.nodup_cons]
  exact ⟨by simp, (List.nodup_finRange n).map (Option.some_injective (Fin n))⟩

private lemma mem_allVertices_aux {n : ℕ} (v : Option (Fin n)) :
    v ∈ ClmDControls.allVertices n := by
  cases v <;> simp [ClmDControls.allVertices]

private lemma rivalVertices_nodup (n : ℕ) (i : Option (Fin n)) :
    (ClmDControls.rivalVertices n i).Nodup :=
  (allVertices_nodup n).filter _

private lemma rivalVertices_toFinset (n : ℕ) (i : Option (Fin n)) :
    (ClmDControls.rivalVertices n i).toFinset = Finset.univ.erase i := by
  ext j
  simp [ClmDControls.rivalVertices, mem_allVertices_aux]

private lemma list_sum_eq_sum_getD :
    ∀ l : List ℚ, ∑ k : Fin l.length, l.getD k.1 0 = l.sum
  | [] => by simp
  | a :: t => by
    change ∑ k : Fin (t.length + 1), (a :: t).getD k.1 0 = a + t.sum
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
    rw [list_sum_eq_sum_getD t]

private lemma list_getD_eq_getElem {α : Type*} (d : α) :
    ∀ (l : List α) (k : ℕ) (hk : k < l.length), l.getD k d = l[k]
  | [], _, hk => by simp at hk
  | _ :: _, 0, _ => rfl
  | _ :: t, k + 1, hk => list_getD_eq_getElem d t k (Nat.lt_of_succ_lt_succ hk)

/-! ### Embeddings for `restrictOrder1` and `restrictOrder2` -/

private def emb1 {n : ℕ} (i j : Option (Fin n)) (hij : j ≠ i) :
    Option Unit ↪ Option (Fin n) where
  toFun
    | none => i
    | some () => j
  inj' := by
    rintro (_ | ⟨⟩) (_ | ⟨⟩) h
    · rfl
    · exact absurd h.symm hij
    · exact absurd h hij
    · rfl

private lemma restrictOrder1_eq_pullbackOrder {n : ℕ}
    (π : PermanentOrder (Option (Fin n))) (i j : Option (Fin n)) (hij : j ≠ i) :
    ClmDControls.restrictOrder1 π i j hij = pullbackOrder (emb1 i j hij) π := by
  refine permanentOrder_ext_of_lt (fun u v => ?_) (funext fun u => ?_)
  · rw [pullbackOrder_rank_lt_iff]
    have hne : π.rank i ≠ π.rank j := fun h => hij (π.rank.injective h).symm
    unfold ClmDControls.restrictOrder1 ClmDControls.mkOrder1
    dsimp only
    simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_lt_cast]
    by_cases hlt : π.rank i < π.rank j
    · simp only [decide_eq_true hlt, ↓reduceIte]
      rcases u with _ | ⟨⟩ <;> rcases v with _ | ⟨⟩ <;>
        simp [emb1, hlt, not_lt.mpr hlt.le]
    · have hgt : π.rank j < π.rank i := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      rcases u with _ | ⟨⟩ <;> rcases v with _ | ⟨⟩ <;>
        simp [emb1, hlt, hgt]
  · rcases u with _ | ⟨⟩ <;> rfl

private def emb2 {n : ℕ} (i j1 j2 : Option (Fin n))
    (h1 : j1 ≠ i) (h2 : j2 ≠ i) (h12 : j1 ≠ j2) :
    Option (Fin 2) ↪ Option (Fin n) where
  toFun
    | none => i
    | some k => if k.1 = 0 then j1 else j2
  inj' := by
    rintro (_ | a) (_ | b) h
    · rfl
    · fin_cases b <;> dsimp at h
      · exact absurd h.symm h1
      · exact absurd h.symm h2
    · fin_cases a <;> dsimp at h
      · exact absurd h h1
      · exact absurd h h2
    · fin_cases a <;> fin_cases b <;> dsimp at h
      · rfl
      · exact absurd h h12
      · exact absurd h.symm h12
      · rfl

private lemma restrictOrder2_eq_pullbackOrder {n : ℕ}
    (π : PermanentOrder (Option (Fin n))) (i j1 j2 : Option (Fin n))
    (h1 : j1 ≠ i) (h2 : j2 ≠ i) (h12 : j1 ≠ j2) :
    ClmDControls.restrictOrder2 π i j1 j2 h1 h2 h12 =
      pullbackOrder (emb2 i j1 j2 h1 h2 h12) π := by
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  refine permanentOrder_ext_of_lt (fun u v => ?_) (funext fun u => ?_)
  · rw [pullbackOrder_rank_lt_iff, Fin.lt_def, Fin.lt_def]
    let r := ClmDControls.restrictOrder2 π i j1 j2 h1 h2 h12
    let e := emb2 i j1 j2 h1 h2 h12
    have hr0 : (r.rank none).1 =
        (if (π.rank i).1 < (π.rank i).1 then 1 else 0) +
        (if (π.rank j1).1 < (π.rank i).1 then 1 else 0) +
        (if (π.rank j2).1 < (π.rank i).1 then 1 else 0) := rfl
    have hr1 : (r.rank (some 0)).1 =
        (if (π.rank i).1 < (π.rank j1).1 then 1 else 0) +
        (if (π.rank j1).1 < (π.rank j1).1 then 1 else 0) +
        (if (π.rank j2).1 < (π.rank j1).1 then 1 else 0) := rfl
    have hr2 : (r.rank (some 1)).1 =
        (if (π.rank i).1 < (π.rank j2).1 then 1 else 0) +
        (if (π.rank j1).1 < (π.rank j2).1 then 1 else 0) +
        (if (π.rank j2).1 < (π.rank j2).1 then 1 else 0) := rfl
    have he0 : e none = i := rfl
    have he1 : e (some 0) = j1 := rfl
    have he2 : e (some 1) = j2 := rfl
    change (r.rank u).1 < (r.rank v).1 ↔ (π.rank (e u)).1 < (π.rank (e v)).1
    rcases u with _ | a <;> rcases v with _ | b
    · rw [hr0, he0]; omega
    · rcases hfin2 b with rfl | rfl
      · rw [hr0, hr1, he0, he1]; simp only [lt_irrefl, ↓reduceIte, zero_add, add_zero]; split_ifs <;> omega
      · rw [hr0, hr2, he0, he2]; simp only [lt_irrefl, ↓reduceIte, zero_add, add_zero]; split_ifs <;> omega
    · rcases hfin2 a with rfl | rfl
      · rw [hr1, hr0, he1, he0]; simp only [lt_irrefl, ↓reduceIte, zero_add, add_zero]; split_ifs <;> omega
      · rw [hr2, hr0, he2, he0]; simp only [lt_irrefl, ↓reduceIte, zero_add, add_zero]; split_ifs <;> omega
    · rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
      · rw [hr1, he1]; omega
      · rw [hr1, hr2, he1, he2]; simp only [lt_irrefl, ↓reduceIte, add_zero]; split_ifs <;> omega
      · rw [hr2, hr1, he2, he1]; simp only [lt_irrefl, ↓reduceIte, add_zero]; split_ifs <;> omega
      · rw [hr2, he2]; omega
  · rcases u with _ | k
    · rfl
    · rcases hfin2 k with rfl | rfl <;> rfl

private lemma mem_orderedRivalPairs_valid {n : ℕ} {i : Option (Fin n)}
    {p : Option (Fin n) × Option (Fin n)}
    (hp : p ∈ ClmDControls.orderedRivalPairs n i) :
    p.1 ≠ i ∧ p.2 ≠ i ∧ p.1 ≠ p.2 := by
  simp only [ClmDControls.orderedRivalPairs, List.mem_flatMap, List.mem_filterMap] at hp
  rcases hp with ⟨j1, _, j2, _, h⟩
  split_ifs at h with hv
  cases h
  exact hv

/-! ### Public theorems for `S_clm_d_controls` -/

theorem singleRivalWeights_spec (inp : ClmDControls.SingleRivalWeightsInput) :
    let ws := ClmDControls.singleRivalWeights inp.1.n inp.1.d inp.1.i
    ws.length = inp.1.n ∧ (∀ w ∈ ws, 0 ≤ w) ∧ ws.sum = 1 := by
  intro ws
  have hW : 0 < 1 - inp.1.d inp.1.i := inp.2
  have hnd := rivalVertices_nodup inp.1.n inp.1.i
  have htf := rivalVertices_toFinset inp.1.n inp.1.i
  refine ⟨?_, ?_, ?_⟩
  · dsimp [ws, ClmDControls.singleRivalWeights]
    rw [List.length_map, ← List.toFinset_card_of_nodup hnd, htf,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_option, Fintype.card_fin]
    omega
  · intro w hw
    dsimp [ws, ClmDControls.singleRivalWeights] at hw
    rcases List.mem_map.mp hw with ⟨j, _, rfl⟩
    exact div_nonneg (inp.1.d_nonneg j) hW.le
  · dsimp [ws, ClmDControls.singleRivalWeights]
    rw [← List.sum_toFinset (fun j => inp.1.d j / (1 - inp.1.d inp.1.i)) hnd,
      htf, ← Finset.sum_div, simplex_sum_erase, div_self hW.ne']

theorem singleRival_controls_and_tests
    (base : ClmDControls.SimplexVertexInput)
    (Z1 : PermanentOrder (Option Unit) → Fin (meshN + 1) → ℚ)
    (hW : 0 < 1 - base.d base.i)
    (hZ1 : ∀ π1 : PermanentOrder (Option Unit),
      IsControl (base.d base.i : ℝ)
        (orderPredecessorMass π1
          (ClmDControls.singleRivalProb (base.d base.i : ℝ) (1 - base.d base.i : ℝ)) none)
        (ClmDControls.controlOfRatBreakpoints (Z1 π1))) :
    (∀ π : PermanentOrder (Option (Fin base.n)),
      IsControl (base.d base.i : ℝ)
        (ClmDControls.predecessorMassRat base.d π base.i : ℝ)
        (ClmDControls.controlOfRatBreakpoints
          (ClmDControls.avgSingleRivalBreakpoints base.n base.d base.i Z1 π))) ∧
    (∀ γ b s : ℝ, 0 ≤ b → b ≤ 1 → 0 ≤ s → s ≤ 1 - b → ∀ σ : Bool,
      ClmDControls.passesMeshTestsOn γ
        (ClmDControls.singleRivalProb (base.d base.i : ℝ) (1 - base.d base.i : ℝ)) none
        (fun π1 => ClmDControls.controlOfRatBreakpoints (Z1 π1))
        b s σ →
      ClmDControls.passesMeshTestsOn γ
        (fun v => (base.d v : ℝ)) base.i
        (fun π => ClmDControls.controlOfRatBreakpoints
          (ClmDControls.avgSingleRivalBreakpoints base.n base.d base.i Z1 π))
        b s σ) := by
  let I := {j : Option (Fin base.n) // j ∈ Finset.univ.erase base.i}
  let W : ℚ := 1 - base.d base.i
  let wQ : I → ℚ := fun j => base.d j.1 / W
  let w : I → ℝ := fun j => (wQ j : ℝ)
  let e : I → Option Unit ↪ Option (Fin base.n) :=
    fun j => emb1 base.i j.1 (Finset.ne_of_mem_erase j.2)
  let prob₁ : Option Unit → ℝ :=
    ClmDControls.singleRivalProb (base.d base.i : ℝ) (1 - base.d base.i : ℝ)
  have hWR : (0 : ℝ) < 1 - (base.d base.i : ℝ) := by exact_mod_cast hW
  have huniv : (Finset.univ : Finset I) = (Finset.univ.erase base.i).attach := by
    ext j
    exact iff_of_true (Finset.mem_univ j) (Finset.mem_attach _ j)
  have hw0 : ∀ j : I, 0 ≤ w j := fun j =>
    Rat.cast_nonneg.mpr (div_nonneg (base.d_nonneg j.1) hW.le)
  have hw1 : ∑ j : I, w j = 1 := by
    have hq : ∑ j : I, wQ j = 1 := by
      rw [huniv, Finset.sum_attach (Finset.univ.erase base.i) (fun j => base.d j / W),
        ← Finset.sum_div, simplex_sum_erase, div_self hW.ne']
    rw [show (∑ j : I, w j) = ((∑ j : I, wQ j : ℚ) : ℝ) by simp [w], hq, Rat.cast_one]
  have hZ_mix : ∀ (π : PermanentOrder (Option (Fin base.n))) (r : ℝ),
      ClmDControls.controlOfRatBreakpoints
          (ClmDControls.avgSingleRivalBreakpoints base.n base.d base.i Z1 π) r =
        ∑ j : I, w j * ClmDControls.controlOfRatBreakpoints
          (Z1 (pullbackOrder (e j) π)) r := by
    intro π r
    have hbp : ClmDControls.avgSingleRivalBreakpoints base.n base.d base.i Z1 π =
        fun k => ∑ j ∈ (Finset.univ.erase base.i).attach,
          wQ j * Z1 (pullbackOrder (e j) π) k := by
      funext k
      unfold ClmDControls.avgSingleRivalBreakpoints
      dsimp only
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [restrictOrder1_eq_pullbackOrder]
    rw [hbp, controlOfRatBreakpoints_sum, ← huniv]
  have hx_mix : ∀ π : PermanentOrder (Option (Fin base.n)),
      orderPredecessorMass π (fun v => (base.d v : ℝ)) base.i =
        ∑ j : I, w j * orderPredecessorMass (pullbackOrder (e j) π) prob₁ none := by
    intro π
    have hterm : ∀ j : I,
        w j * orderPredecessorMass (pullbackOrder (e j) π) prob₁ none =
          if π.rank j.1 < π.rank base.i then (base.d j.1 : ℝ) else 0 := by
      intro j
      rw [orderPredecessorMass_eq_sum, Fintype.sum_option, Fintype.sum_unique]
      have hlt : (pullbackOrder (e j) π).rank (some ()) <
          (pullbackOrder (e j) π).rank none ↔ π.rank j.1 < π.rank base.i :=
        pullbackOrder_rank_lt_iff (e j) π (some ()) none
      simp only [lt_irrefl, ↓reduceIte, zero_add, PUnit.default_eq_unit, prob₁,
        ClmDControls.singleRivalProb]
      by_cases h : π.rank j.1 < π.rank base.i
      · rw [if_pos (hlt.mpr h), if_pos h]
        dsimp [w, wQ, W]
        push_cast
        exact div_mul_cancel₀ _ hWR.ne'
      · rw [if_neg (fun h' => h (hlt.mp h')), if_neg h, mul_zero]
    simp_rw [hterm]
    rw [huniv, Finset.sum_attach (Finset.univ.erase base.i)
      (fun j => if π.rank j < π.rank base.i then (base.d j : ℝ) else 0)]
    rw [orderPredecessorMass_eq_sum, ← Finset.add_sum_erase Finset.univ
      (fun j => if π.rank j < π.rank base.i then (base.d j : ℝ) else 0)
      (Finset.mem_univ base.i)]
    simp only [lt_irrefl, ↓reduceIte, zero_add]
  refine ⟨fun π => ?_, fun γ b s hb0 _ hs0 _ σ hpass => ?_⟩
  · rw [predecessorMassRat_cast, hx_mix π,
      show ClmDControls.controlOfRatBreakpoints
          (ClmDControls.avgSingleRivalBreakpoints base.n base.d base.i Z1 π) =
        fun r => ∑ j : I, w j * ClmDControls.controlOfRatBreakpoints
          (Z1 (pullbackOrder (e j) π)) r from funext (hZ_mix π)]
    exact isControl_convex_comb Finset.univ w _ _ _
      (fun j _ => hw0 j) hw1 (fun j _ => hZ1 _)
  · refine passesMeshTestsOn_of_mixture w hw0 hw1 e none base.i (fun _ => rfl)
      prob₁ (fun v => (base.d v : ℝ)) rfl ?_ ?_
      (fun π1 => ClmDControls.controlOfRatBreakpoints (Z1 π1)) _
      hZ1 hZ_mix hx_mix hb0 hs0 σ hpass
    · rintro (_ | ⟨⟩)
      · exact Rat.cast_nonneg.mpr base.hi_pos.le
      · exact hWR.le
    · rw [Fintype.sum_option, Fintype.sum_unique]
      simp [prob₁, ClmDControls.singleRivalProb]

theorem r0_controls_and_tests
    (lpIn : ClmDControls.R0LPInput) (weights : List ℚ)
    (Z2 : PermanentOrder (Option (Fin 2)) → Fin (meshN + 1) → ℚ)
    (hZ2 : ∀ π2 : PermanentOrder (Option (Fin 2)),
      IsControl (lpIn.1.d lpIn.1.i : ℝ)
        (orderPredecessorMass π2
          (ClmDControls.r0Prob (lpIn.1.d lpIn.1.i : ℝ) (1 - lpIn.1.d lpIn.1.i : ℝ)) none)
        (ClmDControls.controlOfRatBreakpoints (Z2 π2)))
    (hw : ClmDControls.IsR0LPFeasibleSolution lpIn.1.n lpIn.1.d lpIn.1.i weights) :
    (∀ π : PermanentOrder (Option (Fin lpIn.1.n)),
      IsControl (lpIn.1.d lpIn.1.i : ℝ)
        (ClmDControls.predecessorMassRat lpIn.1.d π lpIn.1.i : ℝ)
        (ClmDControls.controlOfRatBreakpoints
          (ClmDControls.avgR0Breakpoints lpIn.1.n lpIn.1.i weights Z2 π))) ∧
    (∀ γ b s : ℝ, 0 ≤ b → b ≤ 1 → 0 ≤ s → s ≤ 1 - b → ∀ σ : Bool,
      ClmDControls.passesMeshTestsOn γ
        (ClmDControls.r0Prob (lpIn.1.d lpIn.1.i : ℝ) (1 - lpIn.1.d lpIn.1.i : ℝ)) none
        (fun π2 => ClmDControls.controlOfRatBreakpoints (Z2 π2))
        b s σ →
      ClmDControls.passesMeshTestsOn γ
        (fun v => (lpIn.1.d v : ℝ)) lpIn.1.i
        (fun π => ClmDControls.controlOfRatBreakpoints
          (ClmDControls.avgR0Breakpoints lpIn.1.n lpIn.1.i weights Z2 π))
        b s σ) := by
  let base := lpIn.1
  let pairs := ClmDControls.orderedRivalPairs base.n base.i
  let W : ℚ := 1 - base.d base.i
  rcases hw with ⟨hlen, hw_nn, hw_sum, hw_marg⟩
  have hp : ∀ idx : Fin pairs.length,
      pairs[idx].1 ≠ base.i ∧ pairs[idx].2 ≠ base.i ∧ pairs[idx].1 ≠ pairs[idx].2 :=
    fun idx => mem_orderedRivalPairs_valid (List.getElem_mem idx.2)
  let wQ : Fin pairs.length → ℚ := fun idx => weights.getD idx.1 0
  let w : Fin pairs.length → ℝ := fun idx => (wQ idx : ℝ)
  let e : Fin pairs.length → Option (Fin 2) ↪ Option (Fin base.n) :=
    fun idx => emb2 base.i pairs[idx].1 pairs[idx].2 (hp idx).1 (hp idx).2.1 (hp idx).2.2
  let prob₁ : Option (Fin 2) → ℝ :=
    ClmDControls.r0Prob (base.d base.i : ℝ) (1 - base.d base.i : ℝ)
  have hw0 : ∀ idx : Fin pairs.length, 0 ≤ w idx := by
    intro idx
    refine Rat.cast_nonneg.mpr ?_
    have hlt : idx.1 < weights.length := hlen.symm ▸ idx.2
    dsimp [wQ]
    rw [list_getD_eq_getElem 0 weights idx.1 hlt]
    exact hw_nn _ (List.getElem_mem hlt)
  have hw1 : ∑ idx : Fin pairs.length, w idx = 1 := by
    have hq : ∑ idx : Fin pairs.length, wQ idx = 1 := by
      rw [← Equiv.sum_comp (finCongr hlen) wQ]
      simpa [wQ, list_sum_eq_sum_getD] using hw_sum
    rw [show (∑ idx : Fin pairs.length, w idx) =
      ((∑ idx : Fin pairs.length, wQ idx : ℚ) : ℝ) by simp [w], hq, Rat.cast_one]
  have hZ_mix : ∀ (π : PermanentOrder (Option (Fin base.n))) (r : ℝ),
      ClmDControls.controlOfRatBreakpoints
          (ClmDControls.avgR0Breakpoints base.n base.i weights Z2 π) r =
        ∑ idx : Fin pairs.length, w idx * ClmDControls.controlOfRatBreakpoints
          (Z2 (pullbackOrder (e idx) π)) r := by
    intro π r
    have hbp : ClmDControls.avgR0Breakpoints base.n base.i weights Z2 π =
        fun k => ∑ idx : Fin pairs.length, wQ idx * Z2 (pullbackOrder (e idx) π) k := by
      funext k
      unfold ClmDControls.avgR0Breakpoints
      dsimp only
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [dif_pos (hp idx), restrictOrder2_eq_pullbackOrder]
    rw [hbp, controlOfRatBreakpoints_sum]
  have hx_mix : ∀ π : PermanentOrder (Option (Fin base.n)),
      orderPredecessorMass π (fun v => (base.d v : ℝ)) base.i =
        ∑ idx : Fin pairs.length,
          w idx * orderPredecessorMass (pullbackOrder (e idx) π) prob₁ none := by
    intro π
    have hq : ClmDControls.predecessorMassRat base.d π base.i =
        ∑ idx : Fin pairs.length, wQ idx *
          ((if π.rank pairs[idx].1 < π.rank base.i then sec7MQ else 0) +
            (if π.rank pairs[idx].2 < π.rank base.i then W - sec7MQ else 0)) := by
      have hL : ClmDControls.predecessorMassRat base.d π base.i =
          ∑ j : Option (Fin base.n), ∑ idx : Fin pairs.length,
            if π.rank j < π.rank base.i then
              (if pairs[idx].1 = j then sec7MQ
                else if pairs[idx].2 = j then W - sec7MQ else 0) * wQ idx
            else 0 := by
        unfold ClmDControls.predecessorMassRat
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hlt : π.rank j < π.rank base.i
        · have hji : j ≠ base.i := fun h => by subst h; exact lt_irrefl _ hlt
          simp only [if_pos hlt]
          exact (hw_marg j hji).symm
        · simp [if_neg hlt]
      rw [hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hne12 : pairs[idx].1 ≠ pairs[idx].2 := (hp idx).2.2
      have hsplit : ∀ j : Option (Fin base.n),
          (if π.rank j < π.rank base.i then
            (if pairs[idx].1 = j then sec7MQ
              else if pairs[idx].2 = j then W - sec7MQ else 0) * wQ idx
          else 0) =
          (if pairs[idx].1 = j then
            (if π.rank j < π.rank base.i then sec7MQ * wQ idx else 0) else 0) +
          (if pairs[idx].2 = j then
            (if π.rank j < π.rank base.i then (W - sec7MQ) * wQ idx else 0) else 0) := by
        intro j
        by_cases h1 : pairs[idx].1 = j
        · have h2 : pairs[idx].2 ≠ j := fun h => hne12 (h1.trans h.symm)
          by_cases hlt : π.rank j < π.rank base.i <;>
            simp only [h1, h2, hlt, ↓reduceIte, add_zero]
        · by_cases h2 : pairs[idx].2 = j <;>
            by_cases hlt : π.rank j < π.rank base.i <;>
            simp only [h1, h2, hlt, ↓reduceIte, add_zero, zero_add, zero_mul]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      by_cases h1 : π.rank pairs[idx].1 < π.rank base.i
      · by_cases h2 : π.rank pairs[idx].2 < π.rank base.i
        · simp only [if_pos h1, if_pos h2]; ring
        · simp only [if_pos h1, if_neg h2]; ring
      · by_cases h2 : π.rank pairs[idx].2 < π.rank base.i
        · simp only [if_neg h1, if_pos h2]; ring
        · simp only [if_neg h1, if_neg h2]; ring
    rw [← predecessorMassRat_cast, hq, Rat.cast_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Rat.cast_mul]
    refine congrArg (w idx * ·) ?_
    rw [orderPredecessorMass_eq_sum, Fintype.sum_option, Fin.sum_univ_two]
    have hlt0 : (pullbackOrder (e idx) π).rank (some 0) <
        (pullbackOrder (e idx) π).rank none ↔ π.rank pairs[idx].1 < π.rank base.i :=
      pullbackOrder_rank_lt_iff (e idx) π (some 0) none
    have hlt1 : (pullbackOrder (e idx) π).rank (some 1) <
        (pullbackOrder (e idx) π).rank none ↔ π.rank pairs[idx].2 < π.rank base.i :=
      pullbackOrder_rank_lt_iff (e idx) π (some 1) none
    simp only [lt_irrefl, ↓reduceIte, zero_add]
    have hp0 : prob₁ (some 0) = (sec7MQ : ℝ) := rfl
    have hp1 : prob₁ (some 1) = 1 - (base.d base.i : ℝ) - (sec7MQ : ℝ) := rfl
    rw [hp0, hp1]
    by_cases h0 : π.rank pairs[idx].1 < π.rank base.i
    · by_cases h1 : π.rank pairs[idx].2 < π.rank base.i
      · rw [if_pos h0, if_pos h1, if_pos (hlt0.mpr h0), if_pos (hlt1.mpr h1)]
        simp only [W, Rat.cast_add, Rat.cast_sub, Rat.cast_one]
      · rw [if_pos h0, if_neg h1, if_pos (hlt0.mpr h0), if_neg (fun h => h1 (hlt1.mp h))]
        simp only [Rat.cast_add, Rat.cast_zero]
    · by_cases h1 : π.rank pairs[idx].2 < π.rank base.i
      · rw [if_neg h0, if_pos h1, if_neg (fun h => h0 (hlt0.mp h)), if_pos (hlt1.mpr h1)]
        simp only [W, Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_zero]
      · rw [if_neg h0, if_neg h1, if_neg (fun h => h0 (hlt0.mp h)),
          if_neg (fun h => h1 (hlt1.mp h))]
        simp only [Rat.cast_add, Rat.cast_zero]
  refine ⟨fun π => ?_, fun γ b s hb0 _ hs0 _ σ hpass => ?_⟩
  · change IsControl (base.d base.i : ℝ)
      (ClmDControls.predecessorMassRat base.d π base.i : ℝ)
      (ClmDControls.controlOfRatBreakpoints
        (ClmDControls.avgR0Breakpoints base.n base.i weights Z2 π))
    rw [predecessorMassRat_cast, hx_mix π,
      show ClmDControls.controlOfRatBreakpoints
          (ClmDControls.avgR0Breakpoints base.n base.i weights Z2 π) =
        fun r => ∑ idx : Fin pairs.length, w idx * ClmDControls.controlOfRatBreakpoints
          (Z2 (pullbackOrder (e idx) π)) r from funext (hZ_mix π)]
    exact isControl_convex_comb Finset.univ w _ _ _
      (fun idx _ => hw0 idx) hw1 (fun idx _ => hZ2 _)
  · refine passesMeshTestsOn_of_mixture w hw0 hw1 e none base.i (fun _ => rfl)
      prob₁ (fun v => (base.d v : ℝ)) rfl ?_ ?_
      (fun π2 => ClmDControls.controlOfRatBreakpoints (Z2 π2)) _
      hZ2 hZ_mix hx_mix hb0 hs0 σ hpass
    · rintro (_ | k)
      · exact Rat.cast_nonneg.mpr base.hi_pos.le
      · fin_cases k
        · change (0 : ℝ) ≤ (sec7MQ : ℝ)
          norm_num [sec7MQ]
        · change (0 : ℝ) ≤ 1 - (lpIn.1.d lpIn.1.i : ℝ) - (sec7MQ : ℝ)
          have hMW : (sec7MQ : ℝ) < 1 - (lpIn.1.d lpIn.1.i : ℝ) := by exact_mod_cast lpIn.2.1
          linarith
    · rw [Fintype.sum_option, Fin.sum_univ_two]
      change (base.d base.i : ℝ) + ((sec7MQ : ℝ) + (1 - (base.d base.i : ℝ) - (sec7MQ : ℝ))) = 1
      ring

theorem zero_W_spec (base : ClmDControls.SimplexVertexInput)
    (hW : 1 - base.d base.i = 0) :
    base.d base.i = 1 ∧
    (∀ j : Option (Fin base.n), j ≠ base.i → base.d j = 0) ∧
    (∀ π : PermanentOrder (Option (Fin base.n)),
      ClmDControls.predecessorMassRat base.d π base.i = 0) ∧
    IsControl (base.d base.i : ℝ) 0 (basicControl (base.d base.i : ℝ) 0) ∧
    basicControl (base.d base.i : ℝ) 0 =
      ClmDControls.controlOfRatBreakpoints (ClmDControls.smoothedBreakpointsQ (base.d base.i) 0 0) ∧
    (∀ γ b s : ℝ, 0 ≤ b → b ≤ 1 → 0 ≤ s → s ≤ 1 - b → ∀ σ : Bool,
      ClmDControls.passesMeshTestsOn γ (fun _ : Unit => (base.d base.i : ℝ)) ()
        (fun _ => basicControl (base.d base.i : ℝ) 0) b s σ →
      ClmDControls.passesMeshTestsOn γ (fun v => (base.d v : ℝ)) base.i
        (fun _ => basicControl (base.d base.i : ℝ) 0) b s σ) := by
  have hdi : base.d base.i = 1 := by linarith
  have hdj : ∀ j : Option (Fin base.n), j ≠ base.i → base.d j = 0 := by
    have hsum : ∑ j ∈ Finset.univ.erase base.i, base.d j = 0 := by
      rw [simplex_sum_erase, hW]
    intro j hj
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => base.d_nonneg k).mp hsum j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  have hx0 : ∀ π : PermanentOrder (Option (Fin base.n)),
      ClmDControls.predecessorMassRat base.d π base.i = 0 := by
    intro π
    unfold ClmDControls.predecessorMassRat
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : u = base.i
    · subst hu; simp
    · simp [hdj u hu]
  have hctrl : IsControl (base.d base.i : ℝ) 0 (basicControl (base.d base.i : ℝ) 0) :=
    Proof_clm_4_1_Race2.smoothedControl_isControl
      (by exact_mod_cast base.hi_pos) le_rfl ⟨le_rfl, fun h => absurd h (lt_irrefl 0)⟩
  have hbp : basicControl (base.d base.i : ℝ) 0 =
      ClmDControls.controlOfRatBreakpoints
        (ClmDControls.smoothedBreakpointsQ (base.d base.i) 0 0) := by
    simpa [basicControl] using smoothedControl_eq_controlOfRatBreakpoints (base.d base.i) 0 0
  have hunit_x : ∀ π₁ : PermanentOrder Unit,
      orderPredecessorMass π₁ (fun _ : Unit => (base.d base.i : ℝ)) () = 0 := by
    intro π₁
    rw [orderPredecessorMass_eq_sum]
    simp
  refine ⟨hdi, hdj, hx0, hctrl, hbp, fun γ b s hb0 _ hs0 _ σ hpass => ?_⟩
  refine passesMeshTestsOn_of_mixture (I := Unit) (fun _ => (1 : ℝ))
    (fun _ => zero_le_one) (by simp)
    (fun _ => ⟨fun _ => base.i, fun a b _ => Subsingleton.elim a b⟩)
    () base.i (fun _ => rfl)
    (fun _ : Unit => (base.d base.i : ℝ)) (fun v => (base.d v : ℝ)) rfl
    (fun _ => Rat.cast_nonneg.mpr base.hi_pos.le)
    (by simp [hdi])
    (fun _ => basicControl (base.d base.i : ℝ) 0)
    (fun _ => basicControl (base.d base.i : ℝ) 0)
    (fun π₁ => by rw [hunit_x π₁]; exact hctrl)
    (fun _ _ => by simp)
    (fun π => by rw [← predecessorMassRat_cast, hx0 π]; simp [hunit_x])
    hb0 hs0 σ hpass

theorem zEta_spec (inp : ClmDControls.ZEtaInput) :
    let x : ℚ := ClmDControls.predecessorMassRat inp.base.d inp.π inp.base.i
    (ClmDControls.zEtaList inp).length = meshN + 1 ∧
    smoothedControl (inp.base.d inp.base.i : ℝ) (x : ℝ) (inp.η : ℝ) =
      ClmDControls.controlOfRatBreakpoints (ClmDControls.ctrlOfList (ClmDControls.zEtaList inp)) ∧
    IsControl (inp.base.d inp.base.i : ℝ) (x : ℝ)
      (smoothedControl (inp.base.d inp.base.i : ℝ) (x : ℝ) (inp.η : ℝ)) := by
  intro x
  have hlen : (ClmDControls.zEtaList inp).length = meshN + 1 := by
    simp [ClmDControls.zEtaList]
  have hctrl_eq : ClmDControls.ctrlOfList (ClmDControls.zEtaList inp) =
      ClmDControls.smoothedBreakpointsQ (inp.base.d inp.base.i) x inp.η := by
    funext k
    unfold ClmDControls.ctrlOfList
    have hk : k.1 < (ClmDControls.zEtaList inp).length := by rw [hlen]; exact k.2
    rw [list_getD_eq_getElem 0 (ClmDControls.zEtaList inp) k.1 hk]
    simp [ClmDControls.zEtaList, x]
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := by
    refine Rat.cast_nonneg.mpr (Finset.sum_nonneg fun u _ => ?_)
    split_ifs
    · exact inp.base.d_nonneg u
    · exact le_rfl
  have hη : ValidSmoothingParam (inp.base.d inp.base.i : ℝ) (inp.η : ℝ) := by
    refine ⟨by exact_mod_cast inp.hη0, fun hpos => ?_⟩
    have hq := inp.hη_valid (by exact_mod_cast hpos)
    exact_mod_cast hq
  refine ⟨hlen, ?_, ?_⟩
  · rw [hctrl_eq]
    exact smoothedControl_eq_controlOfRatBreakpoints (inp.base.d inp.base.i) x inp.η
  · exact Proof_clm_4_1_Race2.smoothedControl_isControl
      (by exact_mod_cast inp.base.hi_pos) hx0 hη

end UL.Proof_clm_d_controls.RaceP
