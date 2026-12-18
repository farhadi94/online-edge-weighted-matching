import Mathlib
import UL.Proof.clm_d_main.H2_MeshBridge
import UL.Proof.clm_d_main.H3_AlgoSpec
import UL.Stmt.clm_v1
import UL.Stmt.clm_e1
import UL.Stmt.clm_e2
import UL.Stmt.clm_e3
import UL.Stmt.clm_dominant_vertex
import UL.Stmt.clm_terminal_comparison
import UL.Stmt.clm_5_3_automatic
import UL.Stmt.clm_z_eta_coincides_z0
import UL.Stmt.clm_special_lists_majorize
import UL.Stmt.lem_7_1

set_option autoImplicit false

namespace UL.Proof_clm_d_main

/-! ## 1. Basic constants and `upperEnd` properties -/

private lemma finLP_delta_eq_sec7Delta : ClmDFiniteLP.delta = sec7Delta := by
  simp [ClmDFiniteLP.delta, ClmDFiniteLP.deltaQ, frozenDelta, sec7Delta, sec7DeltaQ]

private lemma finLP_capM_eq_sec7M : ClmDFiniteLP.capM = sec7M := by
  simp [ClmDFiniteLP.capM, ClmDFiniteLP.capMQ, sec7M, sec7MQ]

private lemma sec7M_pos : 0 < sec7M := by
  norm_num [sec7M, sec7MQ]

private lemma sec7M_lt_one : sec7M < 1 := by
  norm_num [sec7M, sec7MQ]

private lemma sec7Delta_pos : 0 < sec7Delta := by
  norm_num [sec7Delta, sec7DeltaQ]

private lemma validSmoothingParam_zero (t : ℝ) : ValidSmoothingParam t 0 :=
  ⟨le_rfl, fun h => absurd h (lt_irrefl 0)⟩

private lemma regionRule_applies_le_capM {n : ℕ} {r : ClmDFiniteLP.RegionRule}
    {d : Fin (n + 1) → ℝ} (h : r.applies d) : ∀ j, d j ≤ ClmDFiniteLP.capM := by
  cases r with
  | fixed fb => exact h.1
  | moving mb => exact h.1

lemma upperEnd_eq_dominant_of_exists_gt {n : ℕ}
    (rules : List ClmDFiniteLP.RegionRule) (d : Fin (n + 1) → ℝ)
    (hgt : ∃ j, ClmDFiniteLP.capM < d j) (i : Fin (n + 1)) :
    ClmDFiniteLP.upperEnd rules d i = ClmDFiniteLP.dominantUpperEnd d i := by
  have hset : ClmDFiniteLP.offeredUpperEnds rules d i = {ClmDFiniteLP.dominantUpperEnd d i} := by
    ext y
    simp only [ClmDFiniteLP.offeredUpperEnds, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro (⟨_, hy⟩ | ⟨r, _, happ, _⟩)
      · exact hy
      · rcases hgt with ⟨j, hj⟩
        exact absurd (regionRule_applies_le_capM happ j) (not_le_of_gt hj)
    · intro hy
      rcases hgt with ⟨j, hj⟩
      exact Or.inl ⟨⟨j, hj.le⟩, hy⟩
  rw [ClmDFiniteLP.upperEnd, hset, csSup_singleton]

lemma exists_rule_of_upperEnd {n : ℕ}
    {rules : List ClmDFiniteLP.RegionRule}
    (hv : ClmDFiniteLP.ValidRegionCollection rules)
    {d : Fin (n + 1) → ℝ} (hd : d ∈ stdSimplex ℝ (Fin (n + 1)))
    (hle : ∀ j, d j ≤ ClmDFiniteLP.capM)
    (i : Fin (n + 1)) (hi : d i < ClmDFiniteLP.capM) :
    ∃ r ∈ rules, r.applies d ∧ ClmDFiniteLP.upperEnd rules d i ≤ r.curve (d i) := by
  classical
  let S : Finset ClmDFiniteLP.RegionRule := rules.toFinset.filter fun r => r.applies d
  have hSne : S.Nonempty := by
    obtain ⟨r, hr, happ⟩ := hv.2.1 n d hd hle
    exact ⟨r, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr, happ⟩⟩
  obtain ⟨r₀, hr₀S, hr₀max⟩ := Finset.exists_max_image S (fun r => r.curve (d i)) hSne
  have hr₀_mem : r₀ ∈ rules := List.mem_toFinset.mp (Finset.mem_filter.mp hr₀S).1
  have hr₀_app : r₀.applies d := (Finset.mem_filter.mp hr₀S).2
  refine ⟨r₀, hr₀_mem, hr₀_app, ?_⟩
  apply csSup_le
  · exact ⟨r₀.curve (d i), Or.inr ⟨r₀, hr₀_mem, hr₀_app, rfl⟩⟩
  · rintro y (⟨_, rfl⟩ | ⟨r, hr, happ, rfl⟩)
    · simp only [ClmDFiniteLP.dominantUpperEnd, not_le_of_gt hi, ↓reduceIte]
      exact ((hv.2.2 n d hd r₀ hr₀_mem hr₀_app).1 i).1
    · exact hr₀max r (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr, happ⟩)

lemma upperEnd_le_zero_of_eq_zero {n : ℕ}
    {rules : List ClmDFiniteLP.RegionRule}
    (hv : ClmDFiniteLP.ValidRegionCollection rules)
    {d : Fin (n + 1) → ℝ} (hd : d ∈ stdSimplex ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) (hi : d i = 0) :
    ClmDFiniteLP.upperEnd rules d i ≤ 0 := by
  have hcap : 0 < ClmDFiniteLP.capM := by rw [finLP_capM_eq_sec7M]; exact sec7M_pos
  have hilt : d i < ClmDFiniteLP.capM := by linarith
  by_cases hgt : ∃ j, ClmDFiniteLP.capM < d j
  · rw [upperEnd_eq_dominant_of_exists_gt rules d hgt i]
    simp [ClmDFiniteLP.dominantUpperEnd, hi, not_le_of_gt hcap]
  · have hle : ∀ j, d j ≤ ClmDFiniteLP.capM := fun j => le_of_not_gt fun hj => hgt ⟨j, hj⟩
    obtain ⟨r, hr, happ, hsup⟩ := exists_rule_of_upperEnd hv hd hle i hilt
    have hrc := ((hv.2.2 n d hd r hr happ).1 i).2
    rw [hi, zero_div] at hrc
    rw [hi] at hsup
    exact hsup.trans hrc

/-! ## 2. Rival-list and `predecessorMass` helpers -/

lemma isRivalList_of_simplex {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) (i : V) :
    IsRivalList (1 - d i) (rivalList d i) := by
  constructor
  · intro x hx
    simp only [rivalList, Multiset.mem_map] at hx
    rcases hx with ⟨j, _, rfl⟩
    exact hd.1 j
  · simp only [rivalList]
    change ∑ j ∈ Finset.univ.erase i, d j = 1 - d i
    have h := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)
    linarith [hd.2]

private lemma singleRivalProb_simplex {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ClmDControls.singleRivalProb t (1 - t) ∈ stdSimplex ℝ (Option Unit) := by
  constructor
  · rintro (_ | ⟨⟩)
    · exact ht0
    · dsimp [ClmDControls.singleRivalProb]; linarith
  · rw [Fintype.sum_option, Fintype.sum_unique]
    simp [ClmDControls.singleRivalProb]

private lemma rivalList_singleRivalProb (t W : ℝ) :
    rivalList (ClmDControls.singleRivalProb t W) none = singleRivalMultiset W := by
  have he : (Finset.univ : Finset (Option Unit)).erase none = {some ()} := by
    ext x; rcases x with _ | ⟨⟩ <;> simp
  simp [rivalList, he, ClmDControls.singleRivalProb, singleRivalMultiset, singleRivalList]

private lemma r0Prob_simplex {t : ℝ} (ht0 : 0 ≤ t) (hW : sec7M ≤ 1 - t) :
    ClmDControls.r0Prob t (1 - t) ∈ stdSimplex ℝ (Option (Fin 2)) := by
  have hM : 0 ≤ (sec7MQ : ℝ) := sec7M_pos.le
  have hW' : (sec7MQ : ℝ) ≤ 1 - t := hW
  constructor
  · rintro (_ | k)
    · exact ht0
    · fin_cases k
      · exact hM
      · dsimp [ClmDControls.r0Prob]; linarith
  · rw [Fintype.sum_option, Fin.sum_univ_two]
    change t + ((sec7MQ : ℝ) + (1 - t - (sec7MQ : ℝ))) = 1
    ring

private lemma rivalList_r0Prob {t W : ℝ} (hW : sec7M ≤ W) :
    rivalList (ClmDControls.r0Prob t W) none = rZeroMultiset W := by
  have he : (Finset.univ : Finset (Option (Fin 2))).erase none = {some 0, some 1} := by
    ext x
    rcases x with _ | k
    · simp
    · fin_cases k <;> simp
  have hne : (some (0 : Fin 2) : Option (Fin 2)) ∉ ({some 1} : Finset (Option (Fin 2))) := by
    simp
  rw [rivalList, he, Finset.insert_val_of_notMem hne, Finset.singleton_val,
    Multiset.map_cons, Multiset.map_singleton]
  simp only [rZeroMultiset, rZeroList, min_eq_left hW,
    max_eq_left (sub_nonneg.mpr hW)]
  rfl

lemma isRivalList_singleRivalList {W : ℝ} (hW : 0 ≤ W) :
    IsRivalList W (singleRivalList W : Multiset ℝ) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [singleRivalList, Multiset.mem_coe, List.mem_singleton] at hx
    exact hx ▸ hW
  · simp [singleRivalList]

private lemma isRivalList_rZeroList {W : ℝ} (hW : 0 ≤ W) :
    IsRivalList W (rZeroList W : Multiset ℝ) := by
  have hM : 0 ≤ sec7M := sec7M_pos.le
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [rZeroList, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact le_min hM hW
    · exact le_max_right _ _
  · simp only [rZeroList, Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero]
    rcases le_total sec7M W with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring

private lemma rZeroMultiset_filter_eq_singleRival_of_le {W : ℝ} (hW : W ≤ sec7M) :
    (open Classical in (rZeroMultiset W).filter (· ≠ 0)) =
      (open Classical in (singleRivalMultiset W).filter (· ≠ 0)) := by
  classical
  simp only [rZeroMultiset, rZeroList, singleRivalMultiset, singleRivalList,
    min_eq_right hW, max_eq_right (sub_nonpos.mpr hW), Multiset.filter_coe,
    List.filter_cons, List.filter_nil, ne_eq, not_true_eq_false, decide_false,
    Bool.false_eq_true, ↓reduceIte]

private lemma list_filter_pos_sum {r : List ℝ} (hnn : ∀ x ∈ r, 0 ≤ x)
    (p : ℝ → Bool) (hp : ∀ x, p x = true ↔ 0 < x) :
    (r.filter p).sum = r.sum := by
  induction r with
  | nil => simp
  | cons a t ih =>
    have ha : 0 ≤ a := hnn a List.mem_cons_self
    have ht : ∀ x ∈ t, 0 ≤ x := fun x hx => hnn x (List.mem_cons_of_mem _ hx)
    rw [List.filter_cons, List.sum_cons]
    cases hpa : p a with
    | true =>
      simp [ih ht]
    | false =>
      have hnot : ¬ 0 < a := fun h => by have := (hp a).mpr h; rw [hpa] at this; cases this
      have ha0 : a = 0 := le_antisymm (not_lt.mp hnot) ha
      simp [ha0, ih ht]

private lemma rivalList_option_fin {m : ℕ} (t : ℝ) (f : Fin m → ℝ) :
    rivalList (fun u : Option (Fin m) => match u with | none => t | some k => f k) none =
      (List.ofFn f : Multiset ℝ) := by
  have he : (Finset.univ : Finset (Option (Fin m))).erase none =
      Finset.univ.map ⟨some, Option.some_injective _⟩ := by
    ext u; cases u <;> simp
  rw [rivalList, he, Finset.map_val, Multiset.map_map]
  change (Finset.univ : Finset (Fin m)).val.map f = (List.ofFn f : Multiset ℝ)
  rw [List.ofFn_eq_map, ← Multiset.map_coe]
  congr 1

lemma dStar_pos_props {t : ℝ} (ht0 : 0 ≤ t) (r : List ℝ)
    (hr : IsRivalList (1 - t) (r : Multiset ℝ)) :
    let rPos : List ℝ := open Classical in r.filter (fun x => decide (0 < x))
    let dStar : Option (Fin rPos.length) → ℝ := fun
      | none => t
      | some k => rPos[k]
    dStar ∈ stdSimplex ℝ (Option (Fin rPos.length)) ∧
    (open Classical in (rivalList dStar none).filter (· ≠ 0)) =
      (open Classical in (r : Multiset ℝ).filter (· ≠ 0)) := by
  classical
  intro rPos dStar
  have hnn : ∀ x ∈ r, 0 ≤ x := fun x hx => hr.1 x (Multiset.mem_coe.mpr hx)
  have hsum_r : r.sum = 1 - t := by simpa using hr.2
  have hsum_pos : rPos.sum = 1 - t := by
    have := list_filter_pos_sum hnn (fun x => decide (0 < x)) (fun x => decide_eq_true_iff)
    convert this.trans hsum_r
  constructor
  · constructor
    · rintro (_ | k)
      · exact ht0
      · have hk : rPos[k] ∈ rPos := List.getElem_mem k.2
        have hmem := (List.mem_filter.mp hk).2
        exact (of_decide_eq_true hmem).le
    · rw [Fintype.sum_option]
      dsimp only [dStar]
      have hfs : ∑ k : Fin rPos.length, rPos[k] = rPos.sum := by
        rw [← List.sum_ofFn]
        congr 1
        exact List.ofFn_getElem rPos
      rw [hfs, hsum_pos]
      ring
  · have hrl : rivalList dStar none = (rPos : Multiset ℝ) := by
      have h0 := rivalList_option_fin t (fun k : Fin rPos.length => rPos[k])
      have h1 : (List.ofFn fun k : Fin rPos.length => rPos[k]) = rPos := List.ofFn_getElem rPos
      rw [h1] at h0
      refine Eq.trans ?_ h0
      unfold rivalList
      have hs : ∀ (ft1 ft2 : Fintype (Option (Fin rPos.length)))
          (inst1 inst2 : DecidableEq (Option (Fin rPos.length))),
          (@Finset.erase _ inst1 (@Finset.univ _ ft1) none).val =
            (@Finset.erase _ inst2 (@Finset.univ _ ft2) none).val := by
        intro ft1 ft2 inst1 inst2
        rw [Subsingleton.elim ft1 ft2, Subsingleton.elim inst1 inst2]
      exact congrArg₂ Multiset.map (by funext u; cases u <;> rfl) (hs _ _ _ _)
    rw [hrl]
    have h1 : (rPos : Multiset ℝ).filter (· ≠ 0) = (rPos : Multiset ℝ) := by
      apply Multiset.filter_eq_self.mpr
      intro x hx
      have hmem := (List.mem_filter.mp (Multiset.mem_coe.mp hx)).2
      exact (of_decide_eq_true hmem).ne'
    rw [h1, Multiset.filter_coe]
    congr 1
    apply List.filter_congr
    intro x hx
    have hx0 := hnn x hx
    simp only [decide_eq_decide, ne_eq]
    exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne hx0 (Ne.symm h)⟩

private lemma predecessorMass_equiv {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (e : V₁ ≃ V₂)
    {d₁ : V₁ → ℝ} {d₂ : V₂ → ℝ} (hd : ∀ v, d₂ (e v) = d₁ v)
    {π₁ : UL.PermanentOrder V₁} {π₂ : UL.PermanentOrder V₂}
    (hr : ∀ u v, π₂.rank (e u) < π₂.rank (e v) ↔ π₁.rank u < π₁.rank v)
    (i : V₁) :
    predecessorMass d₂ π₂.precedes (e i) = predecessorMass d₁ π₁.precedes i := by
  classical
  simp only [predecessorMass, PermanentOrder.precedes]
  refine (Finset.sum_bij (fun u _ => e u) ?_ ?_ ?_ ?_).symm
  · intro u hu
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hu).1 (e.injective h),
      Finset.mem_univ _⟩
  · intro u _ v _ h; exact e.injective h
  · intro w hw
    refine ⟨e.symm w, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hw).1 ?_,
      Finset.mem_univ _⟩, e.apply_symm_apply w⟩
    rw [← h, e.apply_symm_apply]
  · intro u _
    by_cases h : π₁.rank u < π₁.rank i <;> simp [h, hr u i, hd u]

/-! ## 2b. Universe-lowering helpers via `ULift` and `meshTestPasses_equiv` -/

private lemma stdSimplex_ulift'.{u} {V : Type} [Fintype V] {d : V → ℝ}
    (hd : d ∈ stdSimplex ℝ V) :
    (fun x : ULift.{u} V => d x.down) ∈ stdSimplex ℝ (ULift.{u} V) :=
  ⟨fun x => hd.1 x.down, (Equiv.sum_comp Equiv.ulift d).trans hd.2⟩

private lemma rivalList_ulift.{u} {V : Type} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (i : V) :
    rivalList (fun x : ULift.{u} V => d x.down) (ULift.up i) = rivalList d i := by
  unfold rivalList
  have he : (Finset.univ : Finset (ULift.{u} V)).erase (ULift.up i) =
      (Finset.univ.erase i).map Equiv.ulift.symm.toEmbedding := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Equiv.coe_toEmbedding, Equiv.ulift_symm_apply]
    exact ⟨fun h => ⟨x.down, fun heq => h (ULift.ext _ _ heq), rfl⟩,
      fun ⟨j, hj, hx⟩ heq => hj (by rw [← hx] at heq; exact congrArg ULift.down heq)⟩
  rw [he, Finset.map_val, Multiset.map_map]
  rfl

private lemma meshTestPasses_of_ulift_pred.{u} {V : Type} [Fintype V] [DecidableEq V]
    {T : CostTable} {i : V} {d : V → ℝ} (F : ℝ → ℝ → ℝ) {b s σ : ℝ}
    (h : meshTestPasses T (ULift.up.{u} i) (fun x : ULift.{u} V => d x.down)
      (fun π => F (predecessorMass (fun x : ULift.{u} V => d x.down) π.precedes (ULift.up i)))
      b s σ) :
    meshTestPasses T i d (fun π => F (predecessorMass d π.precedes i)) b s σ := by
  exact meshTestPasses_equiv (Equiv.ulift : ULift.{u} V ≃ V)
    (i := ULift.up i)
    (d₁ := fun x : ULift.{u} V => d x.down) (d₂ := d)
    (fun _ => rfl)
    (fun π₁ π₂ hr _ r _ => by
      have hpm := predecessorMass_equiv (Equiv.ulift : ULift.{u} V ≃ V)
        (d₁ := fun x : ULift.{u} V => d x.down) (d₂ := d) (fun _ => rfl) hr (ULift.up i)
      change predecessorMass d π₂.precedes i = _ at hpm
      change F (predecessorMass d π₂.precedes i) r = _
      rw [hpm])
    h

private lemma meshTestPasses_to_ulift_pred.{u} {V : Type} [Fintype V] [DecidableEq V]
    {T : CostTable} {i : V} {d : V → ℝ} (F : ℝ → ℝ → ℝ) {b s σ : ℝ}
    (h : meshTestPasses T i d (fun π => F (predecessorMass d π.precedes i)) b s σ) :
    meshTestPasses T (ULift.up.{u} i) (fun x : ULift.{u} V => d x.down)
      (fun π => F (predecessorMass (fun x : ULift.{u} V => d x.down) π.precedes (ULift.up i)))
      b s σ := by
  exact meshTestPasses_equiv (Equiv.ulift.symm : V ≃ ULift.{u} V)
    (i := i) (d₁ := d) (d₂ := fun x : ULift.{u} V => d x.down)
    (fun _ => rfl)
    (fun π₁ π₂ hr _ r _ => by
      have hpm := predecessorMass_equiv (Equiv.ulift.symm : V ≃ ULift.{u} V)
        (d₁ := d) (d₂ := fun x : ULift.{u} V => d x.down) (fun _ => rfl) hr i
      change predecessorMass (fun x : ULift.{u} V => d x.down) π₂.precedes (ULift.up i) = _ at hpm
      change F (predecessorMass (fun x : ULift.{u} V => d x.down) π₂.precedes (ULift.up i)) r = _
      rw [hpm])
    h

private def orderUp.{u} {V : Type} [Fintype V] (π : UL.PermanentOrder V) :
    UL.PermanentOrder (ULift.{u} V) where
  rank := (Equiv.ulift.trans π.rank).trans (finCongr (by simp))
  keyClass := fun x => π.keyClass x.down
  mono := fun {_ _} h => by
    simp only [Equiv.trans_apply, Equiv.ulift_apply, finCongr_apply, Fin.cast_lt_cast] at h
    exact π.mono h

private def orderDown.{u} {V : Type} [Fintype V] (π : UL.PermanentOrder (ULift.{u} V)) :
    UL.PermanentOrder V where
  rank := (Equiv.ulift.symm.trans π.rank).trans (finCongr (by simp))
  keyClass := fun v => π.keyClass (ULift.up v)
  mono := fun {_ _} h => by
    simp only [Equiv.trans_apply, Equiv.ulift_symm_apply, finCongr_apply, Fin.cast_lt_cast] at h
    exact π.mono h

/-- Universe-0 specialization of Lemma 7.1(a) from universe-polymorphic `S_lem_7_1`. -/
lemma lem71_marked_down.{u} (h : S_lem_7_1.{u}) :
    ∀ (T : CostTable), T.Valid →
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (d : V → ℝ), d ∈ stdSimplex ℝ V →
      ∀ (i : V), 0 < d i →
      ∀ (rStar : List ℝ),
        IsRivalList (1 - d i) (rStar : Multiset ℝ) →
        (∀ {m : ℕ} (a : Fin m → ℝ), (List.ofFn a : Multiset ℝ) = rivalList d i →
          Majorizes (fun k : Fin rStar.length => rStar[k]) a) →
        let rStarPos : List ℝ := open Classical in rStar.filter (fun x => decide (0 < x))
        let dStar : Option (Fin rStarPos.length) → ℝ := fun
          | none => d i
          | some k => rStarPos[k]
        ∀ (η : ℝ), ValidSmoothingParam (d i) η →
          ∀ (b s : ℝ), ValidBenchmarkCoeffs b s →
            meshTestPasses T none dStar
              (fun πStar => smoothedControl (d i) (predecessorMass dStar πStar.precedes none) η)
              b s 1 →
            meshTestPasses T i d
              (fun π => smoothedControl (d i) (predecessorMass d π.precedes i) η)
              b s 1 := by
  intro T hT V _ _ d hd i hi rStar hr hmaj
  dsimp only
  intro η hη b s hbs hpass
  have hres := (h T hT (fun x : ULift.{u} V => d x.down) (stdSimplex_ulift'.{u} hd)
    (ULift.up i) hi rStar hr (fun a ha => hmaj a (by rwa [rivalList_ulift] at ha))).1
    η hη b s hbs hpass
  exact meshTestPasses_of_ulift_pred.{u} (fun x => smoothedControl (d i) x η) hres

private lemma e1_down.{u₁, u₂} (h : S_clm_e1.{u₁, u₂}) : S_clm_e1.{0, 0} := by
  constructor
  · intro t ht0 ht1
    dsimp only
    intro V _ _ d i hd hdi hfilt s hs σ hσ
    have hres := h.1 t ht0 ht1 (fun x : ULift.{u₁} V => d x.down) (ULift.up i)
      (stdSimplex_ulift'.{u₁} hd) hdi (by rwa [rivalList_ulift]) s hs σ hσ
    exact meshTestPasses_of_ulift_pred.{u₁} (basicControl t) hres
  · intro V _ _ d i hd hdi hfilt
    have hres := h.2 (fun x : ULift.{u₂} V => d x.down) (ULift.up i)
      (stdSimplex_ulift'.{u₂} hd) hdi (by rwa [rivalList_ulift])
    exact meshTestPasses_of_ulift_pred.{u₂} (basicControl sec7M) hres

private lemma e2_down.{u} (h : S_clm_e2.{u}) : S_clm_e2.{0} := by
  intro t ht0 htM V _ _ d i hd hdi hfilt
  have hres := h t ht0 htM (fun x : ULift.{u} V => d x.down) (ULift.up i)
    (stdSimplex_ulift'.{u} hd) hdi (by rwa [rivalList_ulift])
  exact ⟨meshTestPasses_of_ulift_pred.{u} (basicControl t) hres.1,
    fun j hj => meshTestPasses_of_ulift_pred.{u} (basicControl t) (hres.2 j hj)⟩

private lemma e3_down.{u} (h : S_clm_e3.{u}) : S_clm_e3.{0} := by
  intro V _ _ d hd hdM i hi
  have hres := h (fun x : ULift.{u} V => d x.down) (stdSimplex_ulift'.{u} hd)
    (fun x => hdM x.down) (ULift.up i) hi
  exact meshTestPasses_of_ulift_pred.{u} (sec7Control (d i)) hres

private lemma dom_down.{u} (h : S_clm_dominant_vertex.{u}) : S_clm_dominant_vertex.{0} := by
  intro V _ _ d hd i hi
  have hres := h (fun x : ULift.{u} V => d x.down) (stdSimplex_ulift'.{u} hd) (ULift.up i) hi
  let F : V → ℝ → ℝ → ℝ := fun k x =>
    if 1 - d k = 0 then basicControl (d k) 0
    else fun r => (1 - x / (1 - d k)) * basicControl (d k) 0 r +
      (x / (1 - d k)) * basicControl (d k) (1 - d k) r
  refine ⟨fun j hj => congrArg ULift.down (hres.1 (ULift.up j) hj),
    hres.2.1, ?_, ?_, ?_, ?_⟩
  · intro k hk π
    have hc := hres.2.2.1 (ULift.up k) hk (orderUp.{u} π)
    have hpm : predecessorMass (fun x : ULift.{u} V => d x.down)
        (orderUp.{u} π).precedes (ULift.up k) = predecessorMass d π.precedes k :=
      predecessorMass_equiv (Equiv.ulift.symm : V ≃ ULift.{u} V) (fun _ => rfl)
        (fun a b => by simp [orderUp]) k
    dsimp only at hc ⊢
    rw [hpm] at hc
    exact hc
  · intro b hb s hs σ hσ
    exact meshTestPasses_of_ulift_pred.{u} (F i) (hres.2.2.2.1 b hb s hs σ hσ)
  · intro j hji hj s hs σ hσ
    exact meshTestPasses_of_ulift_pred.{u} (F j)
      (hres.2.2.2.2.1 (ULift.up j) (fun he => hji (congrArg ULift.down he)) hj s hs σ hσ)
  · have hs := hres.2.2.2.2.2
    have heq : (∑ x : ULift.{u} V, if x = ULift.up i then (1 : ℝ) else sec7Delta * d x.down) =
        ∑ k : V, if k = i then (1 : ℝ) else sec7Delta * d k := by
      rw [← Equiv.sum_comp (Equiv.ulift : ULift.{u} V ≃ V)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have : (x = ULift.up i) ↔ (x.down = i) :=
        ⟨fun he => congrArg ULift.down he, fun he => ULift.ext _ _ he⟩
      simp [this]
    exact heq ▸ hs

private lemma term_smoothed_down.{u₁, u₂} (h : S_clm_terminal_comparison.{u₁, u₂})
    (T : CostTable) (hT : T.Valid)
    (hM : let dM : Option Unit → ℝ := fun | none => sec7M | some () => 1 - sec7M
          meshTestPasses T none dM
            (fun pi => basicControl sec7M (predecessorMass dM pi.precedes none)) 1 0 1)
    {V : Type} [Fintype V] [DecidableEq V]
    (t b : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (hb0 : 0 ≤ b) (hbM : b ≤ min 1 (t / sec7M))
    (d : V → ℝ) (i : V) (hd : d ∈ stdSimplex ℝ V) (hdi : d i = t)
    (η : ℝ) (hη : ValidSmoothingParam t η) :
    (∀ π : UL.PermanentOrder V,
      IsControl t (predecessorMass d π.precedes i)
        (smoothedControl t (predecessorMass d π.precedes i) η)) ∧
    meshTestPasses T i d
      (fun π => smoothedControl t (predecessorMass d π.precedes i) η) b 0 1 := by
  have hres := (h T hT hM t b ht0 ht1 hb0 hbM (fun x : ULift.{u₁} V => d x.down)
    (ULift.up i) (stdSimplex_ulift'.{u₁} hd) hdi).2.1 η hη
  refine ⟨fun π => ?_,
    meshTestPasses_of_ulift_pred.{u₁} (fun x => smoothedControl t x η) hres.2.2⟩
  have hc := hres.1 (orderUp.{u₁} π)
  have hpm : predecessorMass (fun x : ULift.{u₁} V => d x.down)
      (orderUp.{u₁} π).precedes (ULift.up i) = predecessorMass d π.precedes i :=
    predecessorMass_equiv (Equiv.ulift.symm : V ≃ ULift.{u₁} V) (fun _ => rfl)
      (fun a b => by simp [orderUp]) i
  dsimp only at hc
  rw [hpm] at hc
  exact hc

private lemma auto_mesh_down.{u} (h : S_clm_5_3_automatic.{u})
    (T : CostTable) (hT : T.Valid)
    {V : Type} [Fintype V] [DecidableEq V]
    (i : V) (d : V → ℝ) (F : ℝ → ℝ → ℝ) :
    (∀ b : ℝ, 0 ≤ b →
      meshTestPasses T i d (fun π => F (predecessorMass d π.precedes i)) b 0 0) ∧
    (d ∈ stdSimplex ℝ V → 0 < d i →
      (∀ π : UL.PermanentOrder V,
        IsControl (d i) (predecessorMass d π.precedes i) (F (predecessorMass d π.precedes i))) →
      ∀ b0 b1 : ℝ, b0 ≤ b1 →
        meshTestPasses T i d (fun π => F (predecessorMass d π.precedes i)) b0 (1 - b0) 0 →
        meshTestPasses T i d (fun π => F (predecessorMass d π.precedes i)) b1 (1 - b1) 0) := by
  let d' : ULift.{u} V → ℝ := fun x => d x.down
  let Z' : UL.PermanentOrder (ULift.{u} V) → ℝ → ℝ :=
    fun π => F (predecessorMass d' π.precedes (ULift.up i))
  have ha := (h T hT targetGamma).2.2.2.2.2.2 (ULift.up i) d' Z'
  constructor
  · intro b hb
    exact meshTestPasses_of_ulift_pred.{u} F (ha.2.2.2.2.1 b hb)
  · intro hd hi hZ b0 b1 hle hp0
    have hZ' : ∀ π : UL.PermanentOrder (ULift.{u} V),
        IsControl (d' (ULift.up i)) (alg1PredMass d' π (ULift.up i)) (Z' π) := by
      intro π
      rw [alg1PredMass_eq_predecessorMass]
      have hpm : predecessorMass d (orderDown.{u} π).precedes i =
          predecessorMass d' π.precedes (ULift.up i) :=
        predecessorMass_equiv (Equiv.ulift : ULift.{u} V ≃ V) (fun _ => rfl)
          (fun a b => by simp [orderDown]) (ULift.up i)
      dsimp only [Z', d'] at hpm ⊢
      rw [← hpm]
      exact hZ (orderDown.{u} π)
    exact meshTestPasses_of_ulift_pred.{u} F
      ((ha.2.2.2.2.2 (stdSimplex_ulift'.{u} hd) hi hZ').2.1 b0 b1 hle
        (meshTestPasses_to_ulift_pred.{u} F hp0))

private lemma zeta_r0_down.{u₁, u₂} (h : S_clm_z_eta_coincides_z0.{u₁, u₂})
    {t : ℝ} (ht0 : 0 < t) (htM : t ≤ sec7M)
    {V : Type} [Fintype V] [DecidableEq V] (d : V → ℝ) (i : V)
    (π : UL.PermanentOrder V)
    (hfilt : (open Classical in (rivalList d i).filter (· ≠ 0)) =
      (open Classical in (rZeroMultiset (1 - t)).filter (· ≠ 0))) :
    sec7Control t (predecessorMass d π.precedes i) =
      basicControl t (predecessorMass d π.precedes i) := by
  have hres := ((h t ht0 htM).2.2 (fun x : ULift.{u₂} V => d x.down) (ULift.up i)
    (orderUp.{u₂} π).precedes (by rwa [rivalList_ulift])).1
  have hpm : predecessorMass (fun x : ULift.{u₂} V => d x.down)
      (orderUp.{u₂} π).precedes (ULift.up i) = predecessorMass d π.precedes i :=
    predecessorMass_equiv (Equiv.ulift.symm : V ≃ ULift.{u₂} V) (fun _ => rfl)
      (fun a b => by simp [orderUp]) i
  rwa [hpm] at hres

/-- `Z_{η(t)} = Z_0` on the single-rival list `[1 - t]`. -/
lemma zeta_single_down.{u₁, u₂} (h : S_clm_z_eta_coincides_z0.{u₁, u₂})
    {t : ℝ} (ht0 : 0 < t) (htM : t ≤ sec7M)
    {V : Type} [Fintype V] [DecidableEq V] (d : V → ℝ) (i : V)
    (π : UL.PermanentOrder V)
    (hfilt : (open Classical in (rivalList d i).filter (· ≠ 0)) =
      (open Classical in (singleRivalMultiset (1 - t)).filter (· ≠ 0))) :
    sec7Control t (predecessorMass d π.precedes i) =
      basicControl t (predecessorMass d π.precedes i) := by
  have hres := ((h t ht0 htM).2.1 (fun x : ULift.{u₁} V => d x.down) (ULift.up i)
    (orderUp.{u₁} π).precedes (by rwa [rivalList_ulift])).1
  have hpm : predecessorMass (fun x : ULift.{u₁} V => d x.down)
      (orderUp.{u₁} π).precedes (ULift.up i) = predecessorMass d π.precedes i :=
    predecessorMass_equiv (Equiv.ulift.symm : V ≃ ULift.{u₁} V) (fun _ => rfl)
      (fun a b => by simp [orderUp]) i
  rwa [hpm] at hres

/-! ## 3. Terminal-test anchor, `BasicControlValid`, and `avgSingleRivalBreakpoints` identity -/

lemma e1_anchor_M (h_e1 : S_clm_e1) :
    let dM : Option Unit → ℝ := fun
      | none => sec7M
      | some () => 1 - sec7M
    let ZM : UL.PermanentOrder (Option Unit) → ℝ → ℝ := fun pi =>
      basicControl sec7M (predecessorMass dM pi.precedes none)
    meshTestPasses paperCostTable none dM ZM 1 0 1 := by
  have hdM : ClmDControls.singleRivalProb sec7M (1 - sec7M) ∈ stdSimplex ℝ (Option Unit) :=
    singleRivalProb_simplex sec7M_pos.le sec7M_lt_one.le
  have hrl : (open Classical in
      (rivalList (ClmDControls.singleRivalProb sec7M (1 - sec7M)) none).filter (· ≠ 0)) =
      (open Classical in (singleRivalMultiset (1 - sec7M)).filter (· ≠ 0)) := by
    rw [rivalList_singleRivalProb]
  exact (e1_down h_e1).2 (ClmDControls.singleRivalProb sec7M (1 - sec7M)) none hdM rfl hrl

lemma basicControlValid_of_term
    (h_v1 : S_clm_v1) (h_e1 : S_clm_e1) (h_term : S_clm_terminal_comparison) :
    BasicControlValid := by
  intro t x ht hx hxt
  rw [controlOfRatBreakpoints_smoothed, Rat.cast_zero]
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hxR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxtR : (x : ℝ) + (t : ℝ) ≤ 1 := by exact_mod_cast hxt
  let d : Fin 3 → ℝ := fun k =>
    if k = 0 then (x : ℝ) else if k = 1 then (t : ℝ) else 1 - (t : ℝ) - (x : ℝ)
  have hd : d ∈ stdSimplex ℝ (Fin 3) := by
    constructor
    · intro k; fin_cases k <;> dsimp [d] <;> norm_num <;> linarith
    · rw [Fin.sum_univ_three]; dsimp [d]; ring
  have hmin : (0 : ℝ) ≤ min 1 ((t : ℝ) / sec7M) :=
    le_min zero_le_one (div_nonneg htR.le sec7M_pos.le)
  have htc := term_smoothed_down h_term paperCostTable h_v1 (e1_anchor_M h_e1) (t : ℝ) 0
    htR (by linarith) le_rfl hmin d 1 hd (by simp [d]) 0 (validSmoothingParam_zero _)
  let π : UL.PermanentOrder (Fin 3) :=
    { rank := finCongr (by simp)
      keyClass := fun _ => 0
      mono := fun _ => le_rfl }
  have hpm : predecessorMass d π.precedes 1 = (x : ℝ) := by
    classical
    simp only [predecessorMass, PermanentOrder.precedes, π, finCongr_apply, Fin.cast_lt_cast]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (1 : Fin 3)), Fin.sum_univ_three]
    simp [d]
  have hctrl := htc.1 π
  rwa [hpm] at hctrl

private lemma ctrlOfList_map_finRange (f : Fin (meshN + 1) → ℚ) :
    ClmDMain.ctrlOfList ((List.finRange (meshN + 1)).map f) = f := by
  funext k
  change ((List.finRange (meshN + 1)).map f).getD k.1 0 = f k
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp only [List.length_finRange]; exact k.2), List.getElem_finRange]
  rfl

private lemma controlOfRatBreakpoints_lin (a b : ℚ) (f g : Fin (meshN + 1) → ℚ) (r : ℝ) :
    ClmDControls.controlOfRatBreakpoints (fun k => a * f k + b * g k) r =
      (a : ℝ) * ClmDControls.controlOfRatBreakpoints f r +
        (b : ℝ) * ClmDControls.controlOfRatBreakpoints g r := by
  simp only [ClmDControls.controlOfRatBreakpoints, meshInterp, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k < meshN + 1
  · simp only [hk, ↓reduceDIte, Rat.cast_add, Rat.cast_mul]
    ring
  · simp [hk]

private lemma predMass1Q_restrictOrder1 {n : ℕ} (t : ℚ)
    (π : UL.PermanentOrder (Option (Fin n))) (i j : Option (Fin n)) (hij : j ≠ i) :
    predMass1Q t (ClmDControls.restrictOrder1 π i j hij) =
      if π.rank j < π.rank i then 1 - t else 0 := by
  unfold predMass1Q ClmDControls.restrictOrder1 ClmDControls.mkOrder1
  have hne : π.rank i ≠ π.rank j := fun h => hij (π.rank.injective h).symm
  by_cases hlt : π.rank i < π.rank j
  · have hnot : ¬ π.rank j < π.rank i := not_lt_of_gt hlt
    simp [hlt, hnot]
    intro h; exact absurd h (by decide)
  · have hgt : π.rank j < π.rank i := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    simp [hlt, hgt]
    intro h; exact absurd h (by decide)

private lemma avgSingleRival_z1Basic_eq {n : ℕ} (d : Option (Fin n) → ℚ)
    (hd_sum : ∑ v, d v = 1) (i : Option (Fin n)) (hW : 0 < 1 - d i)
    (π : UL.PermanentOrder (Option (Fin n))) :
    let t : ℝ := (d i : ℝ)
    let W : ℝ := 1 - t
    let x : ℝ := predecessorMass (fun u => (d u : ℝ)) π.precedes i
    ClmDControls.controlOfRatBreakpoints
      (ClmDControls.avgSingleRivalBreakpoints n d i (z1Basic (d i)) π) =
      fun r => (1 - x / W) * basicControl t 0 r + (x / W) * basicControl t W r := by
  intro t W x
  set tQ : ℚ := d i
  set WQ : ℚ := 1 - tQ
  set xQ : ℚ := ClmDControls.predecessorMassRat d π i
  have hWQ_ne : WQ ≠ 0 := hW.ne'
  have hsum_er : ∑ j ∈ Finset.univ.erase i, d j = WQ := by
    have h := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)
    dsimp [WQ, tQ]; linarith
  have hxQ_er : ∑ j ∈ Finset.univ.erase i, (if π.rank j < π.rank i then d j else 0) = xQ := by
    dsimp [xQ, ClmDControls.predecessorMassRat]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    simp
  have hbp : ClmDControls.avgSingleRivalBreakpoints n d i (z1Basic tQ) π =
      fun k => (1 - xQ / WQ) * ClmDControls.smoothedBreakpointsQ tQ 0 0 k +
        (xQ / WQ) * ClmDControls.smoothedBreakpointsQ tQ WQ 0 k := by
    funext k
    simp only [ClmDControls.avgSingleRivalBreakpoints, z1Basic]
    have hterm : ∀ j ∈ (Finset.univ.erase i).attach,
        d j.1 / WQ * ClmDControls.smoothedBreakpointsQ tQ
          (predMass1Q tQ (ClmDControls.restrictOrder1 π i j.1 (Finset.ne_of_mem_erase j.2))) 0 k =
        (d j.1 / WQ) * ClmDControls.smoothedBreakpointsQ tQ 0 0 k +
        ((if π.rank j.1 < π.rank i then d j.1 else 0) / WQ) *
          (ClmDControls.smoothedBreakpointsQ tQ WQ 0 k -
            ClmDControls.smoothedBreakpointsQ tQ 0 0 k) := by
      intro j _
      rw [predMass1Q_restrictOrder1]
      by_cases h : π.rank j.1 < π.rank i
      · simp only [h, ↓reduceIte]; dsimp [WQ]; ring
      · simp only [h, ↓reduceIte, zero_div, zero_mul, add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_attach (Finset.univ.erase i)
      (fun j => (d j / WQ) * ClmDControls.smoothedBreakpointsQ tQ 0 0 k +
        ((if π.rank j < π.rank i then d j else 0) / WQ) *
          (ClmDControls.smoothedBreakpointsQ tQ WQ 0 k -
            ClmDControls.smoothedBreakpointsQ tQ 0 0 k))]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.sum_div, ← Finset.sum_div, hsum_er, hxQ_er, div_self hWQ_ne]
    ring
  rw [hbp]
  funext r
  rw [controlOfRatBreakpoints_lin, controlOfRatBreakpoints_smoothed,
    controlOfRatBreakpoints_smoothed]
  have hx_eq : (xQ : ℝ) = x := by
    dsimp [x, xQ]
    rw [controls_predMass_cast, orderPredecessorMass_eq_predecessorMass]
  have hW_eq : (WQ : ℝ) = W := by simp [WQ, W, t, tQ]
  simp only [Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_zero, hx_eq, hW_eq, basicControl]
  rfl

/-! ## 4. Main correctness theorem for `selFnOf` and `ctrlFnOf` -/

/-- All four mesh tests pass on a `r⁰`-profile `prob` with `basicControl` for `b ∈ [δ t, κ(t) t]`,
provided the marked continuation test at `δ t` passes on `prob`. -/
private lemma r0_four_tests {V : Type} [Fintype V] [DecidableEq V]
    (h_v1 : S_clm_v1) (h_e1 : S_clm_e1) (h_e2 : S_clm_e2)
    (h_term : S_clm_terminal_comparison) (h_auto : S_clm_5_3_automatic)
    {t b : ℝ} (ht0 : 0 < t) (htM : t ≤ sec7M)
    (hb_lo : sec7Delta * t ≤ b) (hb_hi : b ≤ sec7Kappa t * t)
    (hκ_le : sec7Kappa t ≤ 1 / sec7M)
    (prob : V → ℝ) (i : V) (hprob : prob ∈ stdSimplex ℝ V) (hpi : prob i = t)
    (hfilt : (open Classical in (rivalList prob i).filter (· ≠ 0)) =
      (open Classical in (rZeroMultiset (1 - t)).filter (· ≠ 0)))
    (h_delta_marked : meshTestPasses paperCostTable i prob
      (fun π => basicControl t (predecessorMass prob π.precedes i))
      (sec7Delta * t) (1 - sec7Delta * t) 1) :
    ∀ s : ℝ, (s = 0 ∨ s = 1 - b) → ∀ σ : Bool,
      meshTestPasses paperCostTable i prob
        (fun π => basicControl t (predecessorMass prob π.precedes i))
        b s (if σ then 1 else 0) := by
  let Z : UL.PermanentOrder V → ℝ → ℝ :=
    fun π => basicControl t (predecessorMass prob π.precedes i)
  have hb0 : 0 ≤ b := le_trans (mul_nonneg sec7Delta_pos.le ht0.le) hb_lo
  have hb_div : b ≤ t / sec7M := by
    calc b ≤ sec7Kappa t * t := hb_hi
      _ ≤ (1 / sec7M) * t := mul_le_mul_of_nonneg_right hκ_le ht0.le
      _ = t / sec7M := by ring
  have hb1 : b ≤ 1 := hb_div.trans ((div_le_one sec7M_pos).mpr htM)
  have htc := term_smoothed_down h_term paperCostTable h_v1 (e1_anchor_M h_e1) t b
    ht0 (htM.trans sec7M_lt_one.le) hb0 (le_min hb1 hb_div) prob i hprob hpi
    0 (validSmoothingParam_zero t)
  have hZ_ctrl : ∀ π : UL.PermanentOrder V,
      IsControl (prob i) (predecessorMass prob π.precedes i) (Z π) := by
    intro π; rw [hpi]; exact htc.1 π
  have ha := auto_mesh_down h_auto paperCostTable h_v1 i prob (basicControl t)
  have he2 := e2_down h_e2 t ht0 htM prob i hprob hpi hfilt
  intro s hs σ
  rcases hs with rfl | rfl <;> cases σ
  · exact ha.1 b hb0
  · exact htc.2
  · exact ha.2 hprob (hpi.symm ▸ ht0) hZ_ctrl (sec7Delta * t) b hb_lo he2.1
  · have hκ_pass : meshTestPasses paperCostTable i prob Z
        (sec7Kappa t * t) (1 - sec7Kappa t * t) 1 :=
      he2.2 (sec7BandOf t) (sec7BandClosed_bandOf ht0 htM)
    exact meshTestPasses_segment_cont hb_lo hb_hi h_delta_marked hκ_pass

/-- Full correctness of `selFnOf` and `ctrlFnOf` for any valid region-rule collection whose
applicable curves above `κ(t) t` are certified by a marked continuation test at some
`bUpper ∈ [r.curve t, 1]`; mesh tests in the form `ClmDControls.passesMeshTestsOn`. -/
theorem selFnOf_ctrlFnOf_on
    (rules : List ClmDFiniteLP.RegionRule)
    (hrules_valid : ClmDFiniteLP.ValidRegionCollection rules)
    (hrules_marked :
      ∀ {n : ℕ} {d : Fin (n + 1) → ℝ}, d ∈ stdSimplex ℝ (Fin (n + 1)) →
      ∀ {r : ClmDFiniteLP.RegionRule}, r ∈ rules → r.applies d →
      ∀ i : Fin (n + 1), 0 < d i → sec7Kappa (d i) * d i < r.curve (d i) →
        ∃ bUpper ∈ Set.Icc (r.curve (d i)) 1,
          meshTestPasses paperCostTable i d
            (fun π => sec7Control (d i) (predecessorMass d π.precedes i))
            bUpper (1 - bUpper) 1)
    (h_v1 : S_clm_v1)
    (h_e1 : S_clm_e1)
    (h_e2 : S_clm_e2)
    (h_e3 : S_clm_e3)
    (h_dom : S_clm_dominant_vertex)
    (h_term : S_clm_terminal_comparison)
    (h_auto : S_clm_5_3_automatic)
    (h_zeta : S_clm_z_eta_coincides_z0)
    (h_spec : S_clm_special_lists_majorize)
    (h_lem71 : S_lem_7_1)
    (h_ctrl : S_clm_d_controls)
    (hbc : BasicControlValid)
    (solveFn : ClmDFiniteLP.SortedSimplexInput → List ℚ)
    (hsolve_simp : ∀ s : ClmDFiniteLP.SortedSimplexInput,
      (fun k : Fin (s.n + 1) => (solveFn s).getD k.1 0) ∈ stdSimplex ℚ (Fin (s.n + 1)))
    (hsolve_bounds : ∀ s : ClmDFiniteLP.SortedSimplexInput,
      ∀ k : Fin (s.n + 1),
        ClmDFiniteLP.delta * ((solveFn s).getD k.1 0 : ℝ) ≤ (s.p k : ℝ) ∧
        (s.p k : ℝ) ≤ ClmDFiniteLP.upperEnd rules
          (fun j => ((solveFn s).getD j.1 0 : ℝ)) k)
    (lpSolve : ClmDControls.R0LPInput → List ℚ)
    (r0CtrlEval : ClmDControls.R0EvalInput → List ℚ)
    (hlp_feas : ∀ inp : ClmDControls.R0LPInput,
      ClmDControls.IsR0LPFeasibleSolution inp.1.n inp.1.d inp.1.i (lpSolve inp))
    (hr0_eq : ∀ inp : ClmDControls.R0EvalInput,
      r0CtrlEval inp =
        (List.finRange (meshN + 1)).map
          (ClmDControls.avgR0Breakpoints inp.lpIn.1.n inp.lpIn.1.i
            (lpSolve inp.lpIn) inp.Z2 inp.π))
    (hr0_sound : ∀ (lpIn : ClmDControls.R0LPInput) (weights : List ℚ)
        (Z2 : UL.PermanentOrder (Option (Fin 2)) → Fin (meshN + 1) → ℚ),
      (∀ π2 : UL.PermanentOrder (Option (Fin 2)),
        IsControl (lpIn.1.d lpIn.1.i : ℝ)
          (orderPredecessorMass π2
            (ClmDControls.r0Prob (lpIn.1.d lpIn.1.i : ℝ) (1 - lpIn.1.d lpIn.1.i : ℝ)) none)
          (ClmDControls.controlOfRatBreakpoints (Z2 π2))) →
      ClmDControls.IsR0LPFeasibleSolution lpIn.1.n lpIn.1.d lpIn.1.i weights →
      (∀ π : UL.PermanentOrder (Option (Fin lpIn.1.n)),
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
          b s σ))
    (n : ℕ) (p : Option (Fin n) → ℚ)
    (hp_nn : ∀ v, 0 ≤ p v) (hp_sum : ∑ v, p v = 1) :
    let inp : ClmDMain.SimplexInput := ⟨n, p, hp_nn, hp_sum⟩
    let dList := selFnOf solveFn inp
    let d := ClmDMain.vecOfList n dList
    let ctrlFn := ctrlFnOf hbc solveFn hsolve_simp r0CtrlEval
    dList.length = n + 1 ∧
    (∀ v, 0 ≤ d v) ∧
    (∑ v, d v = 1) ∧
    (∀ v : Option (Fin n), ∀ π₀ : ClmDMain.PermanentOrder (Option (Fin n)),
      let zList := ctrlFn ⟨inp, v, π₀⟩
      zList.length = 21 ∧
      (0 < d v →
        ClmDMain.IsRationalControl (d v) (ClmDMain.predecessorMassRat d π₀ v)
          (ClmDMain.ctrlOfList zList))) ∧
    (∀ i : Fin n,
      (d (some i) = 0 → p (some i) = 0) ∧
      (0 < d (some i) →
        ∀ s : ℝ, (s = 0 ∨ s = 1 - (p (some i) : ℝ)) → ∀ σb : Bool,
          ClmDControls.passesMeshTestsOn targetGamma (fun v => (d v : ℝ)) (some i)
            (fun π : UL.PermanentOrder (Option (Fin n)) =>
              ClmDControls.controlOfRatBreakpoints
                (ClmDMain.ctrlOfList (ctrlFn ⟨inp, some i, ofULOrder π⟩)))
            (p (some i) : ℝ) s σb)) := by
  intro inp dList d ctrlFn
  have hd_len : dList.length = n + 1 := selFnOf_length solveFn inp
  have hsp := selFnOf_simplex_props solveFn inp (hsolve_simp (sortSimplex inp))
  have hd_nn : ∀ v, 0 ≤ d v := hsp.1
  have hd_sum : ∑ v, d v = 1 := hsp.2
  let dR : Option (Fin n) → ℝ := fun v => (d v : ℝ)
  have hdR : dR ∈ stdSimplex ℝ (Option (Fin n)) := by
    refine ⟨fun v => by dsimp only [dR]; exact_mod_cast hd_nn v, ?_⟩
    dsimp [dR]; exact_mod_cast hd_sum
  let sInp := sortSimplex inp
  let dSQ : Fin (n + 1) → ℚ := fun k => (solveFn sInp).getD k.1 0
  let dS : Fin (n + 1) → ℝ := fun k => (dSQ k : ℝ)
  have hdSQ : dSQ ∈ stdSimplex ℚ (Fin (n + 1)) := hsolve_simp sInp
  have hdS : dS ∈ stdSimplex ℝ (Fin (n + 1)) := by
    refine ⟨fun k => by dsimp only [dS]; exact_mod_cast hdSQ.1 k, ?_⟩
    dsimp [dS]; exact_mod_cast hdSQ.2
  let σ : Option (Fin n) ≃ Fin (n + 1) := sortOptEquiv inp
  have hd_σ : ∀ v, d v = dSQ (σ v) := fun v => vecOfList_selFnOf solveFn inp v
  have hdR_σ : ∀ v, dR v = dS (σ v) := fun v => congrArg Rat.cast (hd_σ v)
  have hp_σ : ∀ v, sInp.p (σ v) = p v := fun v => sortSimplex_p_apply inp v
  have hpb : ∀ v, sec7Delta * dR v ≤ (p v : ℝ) ∧
      (p v : ℝ) ≤ ClmDFiniteLP.upperEnd rules dS (σ v) := by
    intro v
    have hb := hsolve_bounds sInp (σ v)
    rw [hp_σ v, finLP_delta_eq_sec7Delta] at hb
    simpa [dR, dS, dSQ, hd_σ v] using hb
  have hctrl_valid : ∀ v : Option (Fin n), ∀ π₀ : ClmDMain.PermanentOrder (Option (Fin n)),
      (ctrlFn ⟨inp, v, π₀⟩).length = 21 ∧
      (0 < d v →
        ClmDMain.IsRationalControl (d v) (ClmDMain.predecessorMassRat d π₀ v)
          (ClmDMain.ctrlOfList (ctrlFn ⟨inp, v, π₀⟩))) := by
    intro v π₀
    have hZ_eta_ok : ∀ (ht_pos : 0 < d v) (η : ℚ) (hη0 : 0 ≤ η)
        (hηv : 0 < η → η * d v ≤ 1 - d v),
        let zIn : ClmDControls.ZEtaInput :=
          ⟨⟨n, d, hd_nn, hd_sum, v, ht_pos⟩, η, hη0, hηv, liftOrder π₀⟩
        (ClmDControls.zEtaList zIn).length = 21 ∧
        ClmDMain.IsRationalControl (d v) (ClmDMain.predecessorMassRat d π₀ v)
          (ClmDMain.ctrlOfList (ClmDControls.zEtaList zIn)) := by
      intro ht_pos η hη0 hηv zIn
      obtain ⟨hlen, heq, hic⟩ := h_ctrl.2.2.2.2 zIn
      refine ⟨hlen, ?_⟩
      rw [clmDMain_predMass_eq_controls]
      apply isRationalControl_of_isControl
      change IsControl (d v : ℝ) (ClmDControls.predecessorMassRat d (liftOrder π₀) v : ℝ)
        (ClmDControls.controlOfRatBreakpoints (ClmDControls.ctrlOfList (ClmDControls.zEtaList zIn)))
      rw [← heq]
      exact hic
    have hSR_ok : ∀ (ht_pos : 0 < d v) (hW : 0 < 1 - d v)
        (hZ1 : ∀ π1 : UL.PermanentOrder (Option Unit),
          IsControl (d v : ℝ)
            (orderPredecessorMass π1
              (ClmDControls.singleRivalProb (d v : ℝ) (1 - (d v : ℝ))) none)
            (ClmDControls.controlOfRatBreakpoints (z1Basic (d v) π1))),
        let sIn : ClmDControls.SingleRivalInput :=
          ⟨⟨n, d, hd_nn, hd_sum, v, ht_pos⟩, hW, z1Basic (d v), hZ1, liftOrder π₀⟩
        (ClmDControls.avgSingleRivalList sIn).length = 21 ∧
        ClmDMain.IsRationalControl (d v) (ClmDMain.predecessorMassRat d π₀ v)
          (ClmDMain.ctrlOfList (ClmDControls.avgSingleRivalList sIn)) := by
      intro ht_pos hW hZ1 sIn
      refine ⟨by simp [ClmDControls.avgSingleRivalList, meshN], ?_⟩
      rw [clmDMain_predMass_eq_controls]
      apply isRationalControl_of_isControl
      have hcl : ClmDMain.ctrlOfList (ClmDControls.avgSingleRivalList sIn) =
          ClmDControls.avgSingleRivalBreakpoints n d v (z1Basic (d v)) (liftOrder π₀) :=
        ctrlOfList_map_finRange _
      rw [hcl]
      exact (h_ctrl.1.2.2.2 ⟨n, d, hd_nn, hd_sum, v, ht_pos⟩ (z1Basic (d v)) hW hZ1).1
        (liftOrder π₀)
    dsimp only [ctrlFn, ctrlFnOf, prepareCtrl, evalCtrlDispatch, d, dList, inp]
    by_cases ht0 : d v = 0
    · simp only [show ClmDMain.vecOfList n (selFnOf solveFn ⟨n, p, hp_nn, hp_sum⟩) v = d v from rfl,
        ht0, ↓reduceDIte, Sum.elim_inl, List.length_replicate, lt_self_iff_false,
        IsEmpty.forall_iff, and_self]
    · have ht_pos : 0 < d v := lt_of_le_of_ne (hd_nn v) (Ne.symm ht0)
      change (evalCtrlDispatch r0CtrlEval
        (prepareCtrl hbc ⟨(dList, ⟨inp, v, π₀⟩), hd_len, hd_nn, hd_sum⟩)).length = 21 ∧
        (0 < d v → ClmDMain.IsRationalControl (d v) (ClmDMain.predecessorMassRat d π₀ v)
          (ClmDMain.ctrlOfList (evalCtrlDispatch r0CtrlEval
            (prepareCtrl hbc ⟨(dList, ⟨inp, v, π₀⟩), hd_len, hd_nn, hd_sum⟩))))
      unfold prepareCtrl
      dsimp only
      rw [dif_neg (show ClmDMain.vecOfList inp.n dList v ≠ 0 from ht0)]
      split_ifs with htriv hdom hlo hWle
      · have h := hZ_eta_ok ht_pos 0 le_rfl (fun h => absurd h (lt_irrefl 0))
        exact ⟨h.1, fun _ => h.2⟩
      · have ht_le1 : d v ≤ 1 := by
          have := Finset.single_le_sum (f := d) (fun u _ => hd_nn u) (Finset.mem_univ v)
          linarith
        have hW : 0 < 1 - d v := by
          have : d v ≠ 1 := fun h => htriv (Or.inr h)
          linarith [lt_of_le_of_ne ht_le1 this]
        have hZ1 : ∀ π1, IsControl (d v : ℝ)
            (orderPredecessorMass π1
              (ClmDControls.singleRivalProb (d v : ℝ) (1 - (d v : ℝ))) none)
            (ClmDControls.controlOfRatBreakpoints (z1Basic (d v) π1)) := fun π1 => by
          rw [← predMass1Q_cast]
          exact hbc _ _ ht_pos (predMass1Q_bounds hW π1).1 (predMass1Q_bounds hW π1).2
        have h := hSR_ok ht_pos hW hZ1
        exact ⟨h.1, fun _ => h.2⟩
      · have ht_le1 : d v ≤ 1 := by
          have := Finset.single_le_sum (f := d) (fun u _ => hd_nn u) (Finset.mem_univ v)
          linarith
        have hW : 0 < 1 - d v := by
          have : d v ≠ 1 := fun h => htriv (Or.inr h)
          linarith [lt_of_le_of_ne ht_le1 this]
        have hZ1 : ∀ π1, IsControl (d v : ℝ)
            (orderPredecessorMass π1
              (ClmDControls.singleRivalProb (d v : ℝ) (1 - (d v : ℝ))) none)
            (ClmDControls.controlOfRatBreakpoints (z1Basic (d v) π1)) := fun π1 => by
          rw [← predMass1Q_cast]
          exact hbc _ _ ht_pos (predMass1Q_bounds hW π1).1 (predMass1Q_bounds hW π1).2
        have h := hSR_ok ht_pos hW hZ1
        exact ⟨h.1, fun _ => h.2⟩
      · dsimp only [evalCtrlDispatch, Sum.elim_inr, Sum.elim_inl]
        rw [hr0_eq]
        refine ⟨by simp [meshN], fun _ => ?_⟩
        rw [clmDMain_predMass_eq_controls]
        apply isRationalControl_of_isControl
        rw [ctrlOfList_map_finRange]
        have hWgt : sec7MQ < 1 - d v := lt_of_not_ge hWle
        have hd_le : ∀ j, j ≠ v → d j ≤ sec7MQ := fun j _ =>
          le_of_not_gt fun hj => hdom (Or.inr ⟨j, hj⟩)
        let lpIn : ClmDControls.R0LPInput := ⟨⟨n, d, hd_nn, hd_sum, v, ht_pos⟩, ⟨hWgt, hd_le⟩⟩
        have hZ2 : ∀ π2, IsControl (d v : ℝ)
            (orderPredecessorMass π2
              (ClmDControls.r0Prob (d v : ℝ) (1 - (d v : ℝ))) none)
            (ClmDControls.controlOfRatBreakpoints (z2Basic (d v) π2)) := fun π2 => by
          rw [← predMass2Q_cast]
          exact hbc _ _ ht_pos (predMass2Q_bounds hWgt π2).1 (predMass2Q_bounds hWgt π2).2
        exact (hr0_sound lpIn (lpSolve lpIn) (z2Basic (d v)) hZ2 (hlp_feas lpIn)).1 (liftOrder π₀)
      · have h := hZ_eta_ok ht_pos (sec7EtaQ (d v)) (sec7EtaQ_nonneg _) (sec7EtaQ_valid _)
        exact ⟨h.1, fun _ => h.2⟩
  refine ⟨hd_len, hd_nn, hd_sum, hctrl_valid, ?_⟩
  intro i
  constructor
  · intro hdi0
    have hdk0 : dS (σ (some i)) = 0 := by
      rw [← hdR_σ]; simp [dR, hdi0]
    have hup := upperEnd_le_zero_of_eq_zero hrules_valid hdS (σ (some i)) hdk0
    have hple : (p (some i) : ℝ) ≤ 0 := (hpb (some i)).2.trans hup
    have hpge : (0 : ℝ) ≤ (p (some i) : ℝ) := by exact_mod_cast hp_nn (some i)
    exact_mod_cast le_antisymm hple hpge
  · intro hi_pos
    set tQ : ℚ := d (some i)
    set bQ : ℚ := p (some i)
    set t : ℝ := (tQ : ℝ)
    set b : ℝ := (bQ : ℝ)
    have ht0_ne : tQ ≠ 0 := hi_pos.ne'
    have ht0 : 0 < t := by dsimp only [t]; exact_mod_cast hi_pos
    have htQ_le1 : tQ ≤ 1 := by
      have := Finset.single_le_sum (f := d) (fun u _ => hd_nn u) (Finset.mem_univ (some i))
      linarith
    have ht1 : t ≤ 1 := by dsimp only [t]; exact_mod_cast htQ_le1
    have hbQ_le1 : bQ ≤ 1 := by
      have := Finset.single_le_sum (f := p) (fun u _ => hp_nn u) (Finset.mem_univ (some i))
      linarith
    have hb0 : 0 ≤ b := by dsimp only [b, bQ]; exact_mod_cast hp_nn (some i)
    have hb1 : b ≤ 1 := by dsimp only [b]; exact_mod_cast hbQ_le1
    have hb_lo : sec7Delta * t ≤ b := (hpb (some i)).1
    have hb_up : b ≤ ClmDFiniteLP.upperEnd rules dS (σ (some i)) := (hpb (some i)).2
    let base : ClmDControls.SimplexVertexInput := ⟨n, d, hd_nn, hd_sum, some i, hi_pos⟩
    let zFn : Option (Fin n) → ClmDMain.PermanentOrder (Option (Fin n)) → Fin 21 → ℚ :=
      fun v π₀ => ClmDMain.ctrlOfList (ctrlFn ⟨inp, v, π₀⟩)
    change ∀ s : ℝ, (s = 0 ∨ s = 1 - b) → ∀ σb : Bool,
      ClmDControls.passesMeshTestsOn targetGamma (fun v => (d v : ℝ)) (some i)
        (fun π => ClmDControls.controlOfRatBreakpoints (zFn (some i) (ofULOrder π))) b s σb
    have hlift_of : ∀ π : UL.PermanentOrder (Option (Fin n)), liftOrder (ofULOrder π) = π :=
      fun π => toULOrder_ofULOrder π
    by_cases htriv : (some i : Option (Fin n)) = none ∨ tQ = 1
    · -- Branch 2: `t = 1` (`W = 0`)
      have htQ1 : tQ = 1 := htriv.resolve_left (by simp)
      have ht_eq1 : t = 1 := by simp [t, htQ1]
      have hZ_eq : (fun π : UL.PermanentOrder (Option (Fin n)) =>
          ClmDControls.controlOfRatBreakpoints (zFn (some i) (ofULOrder π))) =
          fun _ => basicControl t 0 := by
        funext π
        have hz : zFn (some i) (ofULOrder π) =
            ClmDControls.smoothedBreakpointsQ tQ
              (ClmDControls.predecessorMassRat d π (some i)) 0 := by
          change ClmDMain.ctrlOfList (evalCtrlDispatch r0CtrlEval
            (prepareCtrl hbc ⟨(dList, ⟨inp, some i, ofULOrder π⟩), hd_len, hd_nn, hd_sum⟩)) = _
          simp only [prepareCtrl, show ClmDMain.vecOfList inp.n dList (some i) = tQ from rfl,
            ht0_ne, ↓reduceDIte, htriv, evalCtrlDispatch, Sum.elim_inr, ClmDControls.zEtaList,
            hlift_of]
          exact ctrlOfList_map_finRange _
        have hx0 : ClmDControls.predecessorMassRat d π (some i) = 0 :=
          (h_ctrl.2.2.1 base (by change 1 - tQ = 0; linarith)).2.2.1 π
        rw [hz, hx0, controlOfRatBreakpoints_smoothed, Rat.cast_zero, basicControl]
      rw [hZ_eq]
      have hM_le : sec7M ≤ dR (some i) := by
        change sec7M ≤ t; rw [ht_eq1]; exact sec7M_lt_one.le
      have hdom_i := (dom_down h_dom dR hdR (some i) hM_le).2.2.2.1 b ⟨hb_lo, hb1⟩
      intro s hs σb
      apply passesMeshTestsOn_of_meshTestPasses
      have hs_mem : s ∈ Set.Icc (0 : ℝ) (1 - b) := by
        rcases hs with rfl | rfl
        · exact ⟨le_rfl, by linarith⟩
        · exact ⟨by linarith, le_rfl⟩
      have hσ : IsRelevanceBit (if σb then (1 : ℝ) else 0) := by
        cases σb <;> simp [IsRelevanceBit]
      have hpass := hdom_i s hs_mem _ hσ
      have hW0 : 1 - dR (some i) = 0 := by change 1 - t = 0; linarith
      simpa [hW0, dR, t, tQ] using hpass
    · have htQ_ne1 : tQ ≠ 1 := fun h => htriv (Or.inr h)
      have hWQ : 0 < 1 - tQ := by linarith [lt_of_le_of_ne htQ_le1 htQ_ne1]
      have hW_pos : 0 < 1 - t := by dsimp only [t]; exact_mod_cast hWQ
      have hZ1 : ∀ π1 : UL.PermanentOrder (Option Unit),
          IsControl (base.d base.i : ℝ)
            (orderPredecessorMass π1
              (ClmDControls.singleRivalProb (base.d base.i : ℝ) (1 - (base.d base.i : ℝ))) none)
            (ClmDControls.controlOfRatBreakpoints (z1Basic tQ π1)) := fun π1 => by
        change IsControl t (orderPredecessorMass π1 (ClmDControls.singleRivalProb t (1 - t)) none)
          (ClmDControls.controlOfRatBreakpoints (ClmDControls.smoothedBreakpointsQ tQ (predMass1Q tQ π1) 0))
        rw [← predMass1Q_cast]
        exact hbc tQ _ hi_pos (predMass1Q_bounds hWQ π1).1 (predMass1Q_bounds hWQ π1).2
      by_cases hdom_c : sec7MQ ≤ tQ ∨ ∃ u : Option (Fin n), sec7MQ < d u
      · -- Branch 3: dominant vertex (`M ≤ t` or `∃ u, M < d u`)
        have hZ_eq : (fun π : UL.PermanentOrder (Option (Fin n)) =>
            ClmDControls.controlOfRatBreakpoints (zFn (some i) (ofULOrder π))) =
            fun π r =>
              (1 - predecessorMass dR π.precedes (some i) / (1 - t)) * basicControl t 0 r +
              (predecessorMass dR π.precedes (some i) / (1 - t)) * basicControl t (1 - t) r := by
          funext π
          have hz : zFn (some i) (ofULOrder π) =
              ClmDControls.avgSingleRivalBreakpoints n d (some i) (z1Basic tQ) π := by
            change ClmDMain.ctrlOfList (evalCtrlDispatch r0CtrlEval
              (prepareCtrl hbc ⟨(dList, ⟨inp, some i, ofULOrder π⟩), hd_len, hd_nn, hd_sum⟩)) = _
            unfold prepareCtrl
            dsimp only
            rw [dif_neg (show ClmDMain.vecOfList inp.n dList (some i) ≠ 0 from ht0_ne),
                dif_neg (show ¬ ((some i : Option (Fin inp.n)) = none ∨
                  ClmDMain.vecOfList inp.n dList (some i) = 1) from htriv),
                dif_pos (show sec7MQ ≤ ClmDMain.vecOfList inp.n dList (some i) ∨
                  ∃ u : Option (Fin inp.n), sec7MQ < ClmDMain.vecOfList inp.n dList u from hdom_c)]
            simp only [evalCtrlDispatch, Sum.elim_inr, Sum.elim_inl,
              ClmDControls.avgSingleRivalList, hlift_of]
            exact ctrlOfList_map_finRange _
          rw [hz]
          exact avgSingleRival_z1Basic_eq d hd_sum (some i) hWQ π
        rw [hZ_eq]
        have hW_ne : 1 - dR (some i) ≠ 0 := hW_pos.ne'
        by_cases htM : sec7MQ ≤ tQ
        · have htMR : sec7M ≤ dR (some i) := by
            change (sec7MQ : ℝ) ≤ (tQ : ℝ); exact_mod_cast htM
          have hdom_i := (dom_down h_dom dR hdR (some i) htMR).2.2.2.1 b ⟨hb_lo, hb1⟩
          intro s hs σb
          apply passesMeshTestsOn_of_meshTestPasses
          have hs_mem : s ∈ Set.Icc (0 : ℝ) (1 - b) := by
            rcases hs with rfl | rfl
            · exact ⟨le_rfl, by linarith⟩
            · exact ⟨by linarith, le_rfl⟩
          have hσ : IsRelevanceBit (if σb then (1 : ℝ) else 0) := by
            cases σb <;> simp [IsRelevanceBit]
          have hpass := hdom_i s hs_mem _ hσ
          simpa [hW_ne, dR, t, tQ] using hpass
        · rcases hdom_c.resolve_left htM with ⟨u, hu⟩
          have huR : sec7M < dR u := by
            change (sec7MQ : ℝ) < (d u : ℝ); exact_mod_cast hu
          have ht_lt : t < sec7M := by
            change (tQ : ℝ) < (sec7MQ : ℝ); exact_mod_cast lt_of_not_ge htM
          have hne : (some i : Option (Fin n)) ≠ u := by
            intro heq; rw [← heq] at huR; exact not_lt_of_gt huR ht_lt
          have hgtS : ∃ j, ClmDFiniteLP.capM < dS j :=
            ⟨σ u, by rw [finLP_capM_eq_sec7M, ← hdR_σ u]; exact huR⟩
          have hup_eq : ClmDFiniteLP.upperEnd rules dS (σ (some i)) = sec7Delta * t := by
            rw [upperEnd_eq_dominant_of_exists_gt rules dS hgtS (σ (some i)),
              ClmDFiniteLP.dominantUpperEnd, finLP_capM_eq_sec7M, finLP_delta_eq_sec7Delta,
              ← hdR_σ (some i)]
            change (if sec7M ≤ t then 1 else sec7Delta * t) = sec7Delta * t
            rw [if_neg (not_le_of_gt ht_lt)]
          have hb_eq : b = sec7Delta * t := le_antisymm (hup_eq ▸ hb_up) hb_lo
          have hdom_j := (dom_down h_dom dR hdR u huR.le).2.2.2.2.1 (some i) hne ht0
          intro s hs σb
          apply passesMeshTestsOn_of_meshTestPasses
          have hσ : IsRelevanceBit (if σb then (1 : ℝ) else 0) := by
            cases σb <;> simp [IsRelevanceBit]
          rw [hb_eq] at hs ⊢
          have hpass := hdom_j s hs _ hσ
          simpa [hW_ne, dR, t, tQ] using hpass
      · -- `0 < t < M` and `∀ u, d u ≤ M`
        have htQ_ltM : tQ < sec7MQ := lt_of_not_ge fun h => hdom_c (Or.inl h)
        have ht_ltM : t < sec7M := by
          change (tQ : ℝ) < (sec7MQ : ℝ); exact_mod_cast htQ_ltM
        have hdQ_leM : ∀ u, d u ≤ sec7MQ := fun u => le_of_not_gt fun h => hdom_c (Or.inr ⟨u, h⟩)
        have hdR_leM : ∀ u, dR u ≤ sec7M := fun u => by
          change (d u : ℝ) ≤ (sec7MQ : ℝ); exact_mod_cast hdQ_leM u
        have hκ_le : sec7Kappa t ≤ 1 / sec7M := by
          rw [show t = (tQ : ℝ) from rfl, sec7Kappa_ratCast]
          have := (sec7KappaQ_bounds tQ).2
          simpa [sec7M] using (show (sec7KappaQ tQ : ℝ) ≤ ((1 / sec7MQ : ℚ) : ℝ) by exact_mod_cast this)
        by_cases hlo : bQ ≤ sec7KappaQ tQ * tQ
        · have hb_hi : b ≤ sec7Kappa t * t := by
            dsimp only [b, t]; rw [sec7Kappa_ratCast]; exact_mod_cast hlo
          by_cases hWle : 1 - tQ ≤ sec7MQ
          · -- Branch 4a: `b ≤ κ t` and `1 - t ≤ M` (single rival `[W]`)
            have hWleR : 1 - t ≤ sec7M := by
              change 1 - (tQ : ℝ) ≤ (sec7MQ : ℝ); exact_mod_cast hWle
            have hZ_eq : (fun π : UL.PermanentOrder (Option (Fin n)) =>
                ClmDControls.controlOfRatBreakpoints (zFn (some i) (ofULOrder π))) =
                fun π => ClmDControls.controlOfRatBreakpoints
                  (ClmDControls.avgSingleRivalBreakpoints n d (some i) (z1Basic tQ) π) := by
              funext π
              congr 1
              change ClmDMain.ctrlOfList (evalCtrlDispatch r0CtrlEval
                (prepareCtrl hbc ⟨(dList, ⟨inp, some i, ofULOrder π⟩), hd_len, hd_nn, hd_sum⟩)) = _
              unfold prepareCtrl
              dsimp only
              rw [dif_neg (show ClmDMain.vecOfList inp.n dList (some i) ≠ 0 from ht0_ne),
                  dif_neg (show ¬ ((some i : Option (Fin inp.n)) = none ∨
                    ClmDMain.vecOfList inp.n dList (some i) = 1) from htriv),
                  dif_neg (show ¬ (sec7MQ ≤ ClmDMain.vecOfList inp.n dList (some i) ∨
                    ∃ u : Option (Fin inp.n), sec7MQ < ClmDMain.vecOfList inp.n dList u) from hdom_c),
                  dif_pos (show inp.p (some i) ≤
                    sec7KappaQ (ClmDMain.vecOfList inp.n dList (some i)) *
                      ClmDMain.vecOfList inp.n dList (some i) from hlo),
                  dif_pos (show 1 - ClmDMain.vecOfList inp.n dList (some i) ≤ sec7MQ from hWle)]
              simp only [evalCtrlDispatch, Sum.elim_inr, Sum.elim_inl,
                ClmDControls.avgSingleRivalList, hlift_of]
              exact ctrlOfList_map_finRange _
            rw [hZ_eq]
            let prob1 := ClmDControls.singleRivalProb t (1 - t)
            have hprob1 : prob1 ∈ stdSimplex ℝ (Option Unit) :=
              singleRivalProb_simplex ht0.le ht1
            have hfilt1_s : (open Classical in (rivalList prob1 none).filter (· ≠ 0)) =
                (open Classical in (singleRivalMultiset (1 - t)).filter (· ≠ 0)) := by
              rw [rivalList_singleRivalProb]
            have hfilt1_r0 : (open Classical in (rivalList prob1 none).filter (· ≠ 0)) =
                (open Classical in (rZeroMultiset (1 - t)).filter (· ≠ 0)) :=
              hfilt1_s.trans (rZeroMultiset_filter_eq_singleRival_of_le hWleR).symm
            have h_dm : meshTestPasses paperCostTable none prob1
                (fun π1 => basicControl t (predecessorMass prob1 π1.precedes none))
                (sec7Delta * t) (1 - sec7Delta * t) 1 :=
              (e1_down h_e1).1 t ht0 ht1 prob1 none hprob1 rfl hfilt1_s
                (1 - sec7Delta * t) (by simp) 1 (by simp)
            have h4 := r0_four_tests h_v1 h_e1 h_e2 h_term h_auto ht0 ht_ltM.le
              hb_lo hb_hi hκ_le prob1 none hprob1 rfl hfilt1_r0 h_dm
            have hZ1_eq : (fun π1 : UL.PermanentOrder (Option Unit) =>
                ClmDControls.controlOfRatBreakpoints (z1Basic tQ π1)) =
                fun π1 => basicControl t (predecessorMass prob1 π1.precedes none) := by
              funext π1
              rw [z1Basic, controlOfRatBreakpoints_smoothed, Rat.cast_zero, predMass1Q_cast,
                orderPredecessorMass_eq_predecessorMass, basicControl]
            intro s hs σb
            have hs0 : 0 ≤ s := by rcases hs with rfl | rfl <;> linarith
            have hs1 : s ≤ 1 - b := by rcases hs with rfl | rfl <;> linarith
            refine (h_ctrl.1.2.2.2 base (z1Basic tQ) hWQ hZ1).2
              targetGamma b s hb0 hb1 hs0 hs1 σb ?_
            change ClmDControls.passesMeshTestsOn targetGamma prob1 none
              (fun π1 => ClmDControls.controlOfRatBreakpoints (z1Basic tQ π1)) b s σb
            rw [hZ1_eq]
            exact passesMeshTestsOn_of_meshTestPasses targetGamma prob1 none _ b s σb (h4 s hs σb)
          · -- Branch 4b: `b ≤ κ t` and `M < 1 - t` (`r⁰ = (M, W - M)`)
            have hWgtQ : sec7MQ < 1 - tQ := lt_of_not_ge hWle
            have hWgtR : sec7M < 1 - t := by
              change (sec7MQ : ℝ) < 1 - (tQ : ℝ); exact_mod_cast hWgtQ
            let lpIn : ClmDControls.R0LPInput := ⟨base, ⟨hWgtQ, fun j _ => hdQ_leM j⟩⟩
            have hZ2 : ∀ π2 : UL.PermanentOrder (Option (Fin 2)),
                IsControl (lpIn.1.d lpIn.1.i : ℝ)
                  (orderPredecessorMass π2
                    (ClmDControls.r0Prob (lpIn.1.d lpIn.1.i : ℝ) (1 - (lpIn.1.d lpIn.1.i : ℝ))) none)
                  (ClmDControls.controlOfRatBreakpoints (z2Basic tQ π2)) := fun π2 => by
              change IsControl t (orderPredecessorMass π2 (ClmDControls.r0Prob t (1 - t)) none)
                (ClmDControls.controlOfRatBreakpoints
                  (ClmDControls.smoothedBreakpointsQ tQ (predMass2Q tQ π2) 0))
              rw [← predMass2Q_cast]
              exact hbc tQ _ hi_pos (predMass2Q_bounds hWgtQ π2).1 (predMass2Q_bounds hWgtQ π2).2
            have hZ_eq : (fun π : UL.PermanentOrder (Option (Fin n)) =>
                ClmDControls.controlOfRatBreakpoints (zFn (some i) (ofULOrder π))) =
                fun π => ClmDControls.controlOfRatBreakpoints
                  (ClmDControls.avgR0Breakpoints n (some i) (lpSolve lpIn) (z2Basic tQ) π) := by
              funext π
              congr 1
              change ClmDMain.ctrlOfList (evalCtrlDispatch r0CtrlEval
                (prepareCtrl hbc ⟨(dList, ⟨inp, some i, ofULOrder π⟩), hd_len, hd_nn, hd_sum⟩)) = _
              unfold prepareCtrl
              dsimp only
              rw [dif_neg (show ClmDMain.vecOfList inp.n dList (some i) ≠ 0 from ht0_ne),
                  dif_neg (show ¬ ((some i : Option (Fin inp.n)) = none ∨
                    ClmDMain.vecOfList inp.n dList (some i) = 1) from htriv),
                  dif_neg (show ¬ (sec7MQ ≤ ClmDMain.vecOfList inp.n dList (some i) ∨
                    ∃ u : Option (Fin inp.n), sec7MQ < ClmDMain.vecOfList inp.n dList u) from hdom_c),
                  dif_pos (show inp.p (some i) ≤
                    sec7KappaQ (ClmDMain.vecOfList inp.n dList (some i)) *
                      ClmDMain.vecOfList inp.n dList (some i) from hlo),
                  dif_neg (show ¬ (1 - ClmDMain.vecOfList inp.n dList (some i) ≤ sec7MQ) from hWle)]
              simp only [evalCtrlDispatch, Sum.elim_inr, Sum.elim_inl, hr0_eq, hlift_of]
              exact ctrlOfList_map_finRange _
            rw [hZ_eq]
            let prob2 := ClmDControls.r0Prob t (1 - t)
            have hprob2 : prob2 ∈ stdSimplex ℝ (Option (Fin 2)) :=
              r0Prob_simplex ht0.le hWgtR.le
            have hfilt2 : (open Classical in (rivalList prob2 none).filter (· ≠ 0)) =
                (open Classical in (rZeroMultiset (1 - t)).filter (· ≠ 0)) := by
              rw [rivalList_r0Prob hWgtR.le]
            -- Transfer `(δ t, 1 - δ t, 1)` from `[1 - t]` to `prob2` via Lemma 7.1(a)
            have h_dm : meshTestPasses paperCostTable none prob2
                (fun π2 => basicControl t (predecessorMass prob2 π2.precedes none))
                (sec7Delta * t) (1 - sec7Delta * t) 1 := by
              have hsr := isRivalList_singleRivalList hW_pos.le
              have hmaj : ∀ {m : ℕ} (a : Fin m → ℝ),
                  (List.ofFn a : Multiset ℝ) = rivalList prob2 none →
                  Majorizes (fun k : Fin (singleRivalList (1 - t)).length =>
                    (singleRivalList (1 - t))[k]) a :=
                (h_spec (1 - t) hW_pos.le).1 (rivalList prob2 none)
                  (isRivalList_of_simplex hprob2 none)
              have hδ0 : 0 ≤ sec7Delta * t := mul_nonneg sec7Delta_pos.le ht0.le
              have hδ1 : sec7Delta * t ≤ 1 := hb_lo.trans hb1
              have h71 := lem71_marked_down h_lem71 paperCostTable h_v1 prob2 hprob2 none ht0
                (singleRivalList (1 - t)) hsr hmaj 0 (validSmoothingParam_zero t)
                (sec7Delta * t) (1 - sec7Delta * t) ⟨hδ0, hδ1, by linarith, le_rfl⟩
              obtain ⟨hdStar, hfiltStar⟩ := dStar_pos_props ht0.le (singleRivalList (1 - t)) hsr
              exact h71 ((e1_down h_e1).1 t ht0 ht1 _ none hdStar rfl hfiltStar
                (1 - sec7Delta * t) (by simp) 1 (by simp))
            have h4 := r0_four_tests h_v1 h_e1 h_e2 h_term h_auto ht0 ht_ltM.le
              hb_lo hb_hi hκ_le prob2 none hprob2 rfl hfilt2 h_dm
            have hZ2_eq : (fun π2 : UL.PermanentOrder (Option (Fin 2)) =>
                ClmDControls.controlOfRatBreakpoints (z2Basic tQ π2)) =
                fun π2 => basicControl t (predecessorMass prob2 π2.precedes none) := by
              funext π2
              rw [z2Basic, controlOfRatBreakpoints_smoothed, Rat.cast_zero, predMass2Q_cast,
                orderPredecessorMass_eq_predecessorMass, basicControl]
            intro s hs σb
            have hs0 : 0 ≤ s := by rcases hs with rfl | rfl <;> linarith
            have hs1 : s ≤ 1 - b := by rcases hs with rfl | rfl <;> linarith
            refine (hr0_sound lpIn (lpSolve lpIn) (z2Basic tQ) hZ2 (hlp_feas lpIn)).2
              targetGamma b s hb0 hb1 hs0 hs1 σb ?_
            change ClmDControls.passesMeshTestsOn targetGamma prob2 none
              (fun π2 => ClmDControls.controlOfRatBreakpoints (z2Basic tQ π2)) b s σb
            rw [hZ2_eq]
            exact passesMeshTestsOn_of_meshTestPasses targetGamma prob2 none _ b s σb (h4 s hs σb)
        · -- Branch 4c: `κ(t) * t < b`, using `Z_{η(t)} = sec7Control t` directly on `d`
          have hκ_lt_b : sec7Kappa t * t < b := by
            dsimp only [b, t]; rw [sec7Kappa_ratCast]; exact_mod_cast lt_of_not_ge hlo
          have hZ_eq : (fun π : UL.PermanentOrder (Option (Fin n)) =>
              ClmDControls.controlOfRatBreakpoints (zFn (some i) (ofULOrder π))) =
              fun π => sec7Control t (predecessorMass dR π.precedes (some i)) := by
            funext π
            have hz : zFn (some i) (ofULOrder π) =
                ClmDControls.smoothedBreakpointsQ tQ
                  (ClmDControls.predecessorMassRat d π (some i)) (sec7EtaQ tQ) := by
              change ClmDMain.ctrlOfList (evalCtrlDispatch r0CtrlEval
                (prepareCtrl hbc ⟨(dList, ⟨inp, some i, ofULOrder π⟩), hd_len, hd_nn, hd_sum⟩)) = _
              unfold prepareCtrl
              dsimp only
              rw [dif_neg (show ClmDMain.vecOfList inp.n dList (some i) ≠ 0 from ht0_ne),
                  dif_neg (show ¬ ((some i : Option (Fin inp.n)) = none ∨
                    ClmDMain.vecOfList inp.n dList (some i) = 1) from htriv),
                  dif_neg (show ¬ (sec7MQ ≤ ClmDMain.vecOfList inp.n dList (some i) ∨
                    ∃ u : Option (Fin inp.n), sec7MQ < ClmDMain.vecOfList inp.n dList u) from hdom_c),
                  dif_neg (show ¬ (inp.p (some i) ≤
                    sec7KappaQ (ClmDMain.vecOfList inp.n dList (some i)) *
                      ClmDMain.vecOfList inp.n dList (some i)) from hlo)]
              simp only [evalCtrlDispatch, Sum.elim_inr, ClmDControls.zEtaList, hlift_of]
              exact ctrlOfList_map_finRange _
            rw [hz, controlOfRatBreakpoints_smoothed, controls_predMass_cast,
              orderPredecessorMass_eq_predecessorMass, ← sec7Eta_ratCast, sec7Control]
          rw [hZ_eq]
          -- Find an applicable region rule `r` with `b ≤ r.curve t ≤ t / M`
          have hdS_leM : ∀ j, dS j ≤ ClmDFiniteLP.capM := by
            intro j
            rw [finLP_capM_eq_sec7M]
            have := hdR_leM (σ.symm j)
            rwa [hdR_σ, Equiv.apply_symm_apply] at this
          have hdk_eq : dS (σ (some i)) = t := (hdR_σ (some i)).symm
          have hdk_lt : dS (σ (some i)) < ClmDFiniteLP.capM := by
            rw [hdk_eq, finLP_capM_eq_sec7M]; exact ht_ltM
          obtain ⟨r, hr_mem, hr_app, hup_le⟩ :=
            exists_rule_of_upperEnd hrules_valid hdS hdS_leM (σ (some i)) hdk_lt
          have hb_le_rc : b ≤ r.curve t := by
            rw [← hdk_eq]; exact hb_up.trans hup_le
          have hrc_le_div : r.curve t ≤ t / sec7M := by
            have := ((hrules_valid.2.2 n dS hdS r hr_mem hr_app).1 (σ (some i))).2
            rwa [hdk_eq, finLP_capM_eq_sec7M] at this
          have hb_div : b ≤ t / sec7M := hb_le_rc.trans hrc_le_div
          -- Upper marked continuation endpoint from `hrules_marked`, transported to `dR`
          obtain ⟨bUpper, ⟨hrc_le_bU, _⟩, hpass_S⟩ :=
            hrules_marked hdS hr_mem hr_app (σ (some i)) (hdk_eq.symm ▸ ht0)
              (by rw [hdk_eq]; exact hκ_lt_b.trans_le hb_le_rc)
          rw [hdk_eq] at hrc_le_bU hpass_S
          have hpass_hi : meshTestPasses paperCostTable (some i) dR
              (fun π => sec7Control t (predecessorMass dR π.precedes (some i)))
              bUpper (1 - bUpper) 1 := by
            have htr := meshTestPasses_equiv σ.symm
              (i := σ (some i)) (d₁ := dS) (d₂ := dR)
              (Z₁ := fun π => sec7Control t (predecessorMass dS π.precedes (σ (some i))))
              (Z₂ := fun π => sec7Control t (predecessorMass dR π.precedes (some i)))
              (fun j => by rw [hdR_σ, Equiv.apply_symm_apply])
              (fun π₁ π₂ hr _ r' _ => by
                have hpm := predecessorMass_equiv σ.symm (d₁ := dS) (d₂ := dR)
                  (fun j => by rw [hdR_σ, Equiv.apply_symm_apply]) hr (σ (some i))
                rw [Equiv.symm_apply_apply] at hpm
                dsimp only
                rw [hpm])
              hpass_S
            rwa [Equiv.symm_apply_apply] at htr
          -- Lower marked continuation endpoint `κ(t) * t` via `(E2)` + `Z_η = Z_0` + Lemma 7.1(a)
          have hpass_lo : meshTestPasses paperCostTable (some i) dR
              (fun π => sec7Control t (predecessorMass dR π.precedes (some i)))
              (sec7Kappa t * t) (1 - sec7Kappa t * t) 1 := by
            have hr0 := isRivalList_rZeroList hW_pos.le
            have hrl_leM : ∀ x ∈ rivalList dR (some i), x ≤ sec7M := by
              intro x hx
              simp only [rivalList, Multiset.mem_map] at hx
              rcases hx with ⟨j, _, rfl⟩
              exact hdR_leM j
            have hmaj : ∀ {m : ℕ} (a : Fin m → ℝ),
                (List.ofFn a : Multiset ℝ) = rivalList dR (some i) →
                Majorizes (fun idx => (rZeroList (1 - t))[idx]) a :=
              fun {_} a ha => (h_spec (1 - t) hW_pos.le).2 (rivalList dR (some i))
                (isRivalList_of_simplex hdR (some i)) hrl_leM a ha
            have hκ0 : 0 ≤ sec7Kappa t * t := by
              have hκ_ge : sec7Delta ≤ sec7Kappa t := by
                dsimp only [t, sec7Delta]; rw [sec7Kappa_ratCast]
                exact_mod_cast (sec7KappaQ_bounds tQ).1
              exact mul_nonneg (sec7Delta_pos.le.trans hκ_ge) ht0.le
            have hκ1 : sec7Kappa t * t ≤ 1 := hκ_lt_b.le.trans hb1
            have h71 := lem71_marked_down h_lem71 paperCostTable h_v1 dR hdR (some i) ht0
              (rZeroList (1 - t)) hr0 hmaj (sec7Eta t) (validSmoothingParam_sec7Eta t)
              (sec7Kappa t * t) (1 - sec7Kappa t * t) ⟨hκ0, hκ1, by linarith, le_rfl⟩
            obtain ⟨hdStar, hfiltStar⟩ := dStar_pos_props ht0.le (rZeroList (1 - t)) hr0
            have he2 := (e2_down h_e2 t ht0 ht_ltM.le _ none hdStar rfl hfiltStar).2
              (sec7BandOf t) (sec7BandClosed_bandOf ht0 ht_ltM.le)
            apply h71
            refine (meshTestPasses_congr_Z (fun πStar r' _ => ?_)).mp he2
            exact (zeta_r0_down h_zeta ht0 ht_ltM.le _ none πStar hfiltStar).symm ▸ rfl
          -- Terminal and unmarked tests
          have htc := term_smoothed_down h_term paperCostTable h_v1 (e1_anchor_M h_e1) t b
            ht0 ht1 hb0 (le_min hb1 hb_div) dR (some i) hdR rfl
            (sec7Eta t) (validSmoothingParam_sec7Eta t)
          have ha := auto_mesh_down h_auto paperCostTable h_v1 (some i) dR (sec7Control t)
          intro s hs σb
          apply passesMeshTestsOn_of_meshTestPasses
          rcases hs with rfl | rfl <;> cases σb
          · exact ha.1 b hb0
          · exact htc.2
          · exact ha.2 hdR ht0 htc.1 (sec7Kappa t * t) b hκ_lt_b.le
              (e3_down h_e3 dR hdR hdR_leM (some i) ht0)
          · exact meshTestPasses_segment_cont hκ_lt_b.le (hb_le_rc.trans hrc_le_bU)
              hpass_lo hpass_hi

/-- Full correctness of `selFnOf` and `ctrlFnOf`, with the mesh tests in the encoding of
`S_clm_d_main`. -/
theorem selFnOf_ctrlFnOf_correct
    (rules : List ClmDFiniteLP.RegionRule)
    (hrules_valid : ClmDFiniteLP.ValidRegionCollection rules)
    (hrules_marked :
      ∀ {n : ℕ} {d : Fin (n + 1) → ℝ}, d ∈ stdSimplex ℝ (Fin (n + 1)) →
      ∀ {r : ClmDFiniteLP.RegionRule}, r ∈ rules → r.applies d →
      ∀ i : Fin (n + 1), 0 < d i → sec7Kappa (d i) * d i < r.curve (d i) →
        ∃ bUpper ∈ Set.Icc (r.curve (d i)) 1,
          meshTestPasses paperCostTable i d
            (fun π => sec7Control (d i) (predecessorMass d π.precedes i))
            bUpper (1 - bUpper) 1)
    (h_v1 : S_clm_v1)
    (h_e1 : S_clm_e1)
    (h_e2 : S_clm_e2)
    (h_e3 : S_clm_e3)
    (h_dom : S_clm_dominant_vertex)
    (h_term : S_clm_terminal_comparison)
    (h_auto : S_clm_5_3_automatic)
    (h_zeta : S_clm_z_eta_coincides_z0)
    (h_spec : S_clm_special_lists_majorize)
    (h_lem71 : S_lem_7_1)
    (h_ctrl : S_clm_d_controls)
    (hbc : BasicControlValid)
    (solveFn : ClmDFiniteLP.SortedSimplexInput → List ℚ)
    (hsolve_simp : ∀ s : ClmDFiniteLP.SortedSimplexInput,
      (fun k : Fin (s.n + 1) => (solveFn s).getD k.1 0) ∈ stdSimplex ℚ (Fin (s.n + 1)))
    (hsolve_bounds : ∀ s : ClmDFiniteLP.SortedSimplexInput,
      ∀ k : Fin (s.n + 1),
        ClmDFiniteLP.delta * ((solveFn s).getD k.1 0 : ℝ) ≤ (s.p k : ℝ) ∧
        (s.p k : ℝ) ≤ ClmDFiniteLP.upperEnd rules
          (fun j => ((solveFn s).getD j.1 0 : ℝ)) k)
    (lpSolve : ClmDControls.R0LPInput → List ℚ)
    (r0CtrlEval : ClmDControls.R0EvalInput → List ℚ)
    (hlp_feas : ∀ inp : ClmDControls.R0LPInput,
      ClmDControls.IsR0LPFeasibleSolution inp.1.n inp.1.d inp.1.i (lpSolve inp))
    (hr0_eq : ∀ inp : ClmDControls.R0EvalInput,
      r0CtrlEval inp =
        (List.finRange (meshN + 1)).map
          (ClmDControls.avgR0Breakpoints inp.lpIn.1.n inp.lpIn.1.i
            (lpSolve inp.lpIn) inp.Z2 inp.π))
    (hr0_sound : ∀ (lpIn : ClmDControls.R0LPInput) (weights : List ℚ)
        (Z2 : UL.PermanentOrder (Option (Fin 2)) → Fin (meshN + 1) → ℚ),
      (∀ π2 : UL.PermanentOrder (Option (Fin 2)),
        IsControl (lpIn.1.d lpIn.1.i : ℝ)
          (orderPredecessorMass π2
            (ClmDControls.r0Prob (lpIn.1.d lpIn.1.i : ℝ) (1 - lpIn.1.d lpIn.1.i : ℝ)) none)
          (ClmDControls.controlOfRatBreakpoints (Z2 π2))) →
      ClmDControls.IsR0LPFeasibleSolution lpIn.1.n lpIn.1.d lpIn.1.i weights →
      (∀ π : UL.PermanentOrder (Option (Fin lpIn.1.n)),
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
          b s σ))
    (n : ℕ) (p : Option (Fin n) → ℚ)
    (hp_nn : ∀ v, 0 ≤ p v) (hp_sum : ∑ v, p v = 1) :
    let inp : ClmDMain.SimplexInput := ⟨n, p, hp_nn, hp_sum⟩
    let dList := selFnOf solveFn inp
    let d := ClmDMain.vecOfList n dList
    let ctrlFn := ctrlFnOf hbc solveFn hsolve_simp r0CtrlEval
    dList.length = n + 1 ∧
    (∀ v, 0 ≤ d v) ∧
    (∑ v, d v = 1) ∧
    (∀ v : Option (Fin n), ∀ π₀ : ClmDMain.PermanentOrder (Option (Fin n)),
      let zList := ctrlFn ⟨inp, v, π₀⟩
      zList.length = 21 ∧
      (0 < d v →
        ClmDMain.IsRationalControl (d v) (ClmDMain.predecessorMassRat d π₀ v)
          (ClmDMain.ctrlOfList zList))) ∧
    (∀ i : Fin n,
      (d (some i) = 0 → p (some i) = 0) ∧
      (0 < d (some i) →
        ClmDMain.passesMeshTests d
          (fun v π₀ => ClmDMain.evalRationalControl (ClmDMain.ctrlOfList (ctrlFn ⟨inp, v, π₀⟩)))
          i (p (some i) : ℝ))) := by
  have h := selFnOf_ctrlFnOf_on rules hrules_valid hrules_marked h_v1 h_e1 h_e2 h_e3 h_dom h_term h_auto h_zeta h_spec h_lem71 h_ctrl hbc solveFn hsolve_simp hsolve_bounds lpSolve r0CtrlEval hlp_feas hr0_eq hr0_sound n p hp_nn hp_sum
  dsimp only at h ⊢
  obtain ⟨hlen, hnn, hsum, hctrl, htests⟩ := h
  refine ⟨hlen, hnn, hsum, hctrl, fun i => ⟨(htests i).1, fun hi => ?_⟩⟩
  exact clmDMain_passesMeshTests_of_passesMeshTestsOn _ hnn hsum i hi (p (some i) : ℝ)
    (fun v π₀ => ClmDMain.ctrlOfList
      (ctrlFnOf hbc solveFn hsolve_simp r0CtrlEval ⟨⟨n, p, hp_nn, hp_sum⟩, v, π₀⟩))
    (fun π₀ => (hctrl (some i) π₀).2 hi) ((htests i).2 hi)

end UL.Proof_clm_d_main
