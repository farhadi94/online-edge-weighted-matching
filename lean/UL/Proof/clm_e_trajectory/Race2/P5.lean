import Mathlib
import UL.Stmt.clm_e_trajectory

set_option autoImplicit false

namespace UL.Proof_clm_e_trajectory_Race2.P5

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section Helpers

open ClmETrajectory

/-! ### Probability measure instances and measurability -/

private lemma isProbabilityMeasure_uniformUnitMeasure :
    IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · simp [Real.volume_Icc]
  · simp [Real.volume_Icc]

private lemma uniformUnitMeasure_eq_restrict :
    uniformUnitMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  unfold uniformUnitMeasure ProbabilityTheory.cond
  simp [Real.volume_Icc]

private lemma isProbabilityMeasure_keyMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasure V) := by
  haveI := isProbabilityMeasure_uniformUnitMeasure
  dsimp [keyMeasure]
  infer_instance

private lemma isProbabilityMeasure_selMeasure (n : ℕ) :
    IsProbabilityMeasure (selMeasure n) := by
  haveI := isProbabilityMeasure_keyMeasure (Option (Fin n))
  dsimp [selMeasure]
  infer_instance

private lemma isProbabilityMeasure_replayMeasure (n : ℕ) :
    IsProbabilityMeasure (replayMeasure n) := by
  haveI := isProbabilityMeasure_selMeasure n
  dsimp [replayMeasure]
  infer_instance

private lemma measurable_simWinnerCoins_foldl {n : ℕ} (st : SimState n) (act : RatAction n)
    (l : List (Option (Fin n))) (init : (Option (Fin n) → ℝ) → Option (Option (Fin n)))
    (hinit : @Measurable (Option (Fin n) → ℝ) (Option (Option (Fin n))) inferInstance ⊤ init) :
    @Measurable (Option (Fin n) → ℝ) (Option (Option (Fin n))) inferInstance ⊤
      (fun ζ : Option (Fin n) → ℝ =>
        l.foldl (fun cur i => if ζ i < (simEntryProb st act i : ℝ) then some i else cur)
          (init ζ)) := by
  letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
  induction l generalizing init with
  | nil => simpa using hinit
  | cons i rest ih =>
    apply ih
    refine Measurable.ite ?_ measurable_const hinit
    exact measurableSet_lt (measurable_pi_apply i) measurable_const

private lemma measurable_simWinnerCoins {n : ℕ} (st : SimState n) (act : RatAction n) :
    @Measurable (Option (Fin n) → ℝ) (Option (Option (Fin n))) inferInstance ⊤
      (simWinnerCoins st act) := by
  letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
  exact measurable_simWinnerCoins_foldl st act (restrictOrder st.order).scanOrder
    (fun _ => none) measurable_const

private lemma measurable_simStepCoins {n : ℕ} (st : SimState n)
    (arr : RatArrival n) (act : RatAction n) :
    Measurable (simStepCoins st arr act) := by
  letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
  exact (Measurable.of_discrete (f := simUpdateState st arr act)).comp
    (measurable_simWinnerCoins st act)

private lemma measurable_simRunCoinsAux {n : ℕ} (k : ℕ)
    (f : SelOmega n → SimState n) (hf : Measurable f)
    (history : List (RatArrival n × RatAction n)) :
    Measurable (fun ω : SelOmega n => simRunCoinsAux ω k (f ω) history) := by
  induction history generalizing k f with
  | nil => simpa [simRunCoinsAux] using hf
  | cons p rest ih =>
    apply ih (k + 1) (fun ω => simStepCoins (f ω) p.1 p.2 (ω.2 k))
    intro s _
    change MeasurableSet {ω : SelOmega n | simStepCoins (f ω) p.1 p.2 (ω.2 k) ∈ s}
    have h_eq : {ω : SelOmega n | simStepCoins (f ω) p.1 p.2 (ω.2 k) ∈ s} =
        ⋃ st : SimState n, {ω | f ω = st} ∩ {ω | simStepCoins st p.1 p.2 (ω.2 k) ∈ s} := by
      ext ω
      simp
    rw [h_eq]
    refine MeasurableSet.iUnion fun st => MeasurableSet.inter (hf (measurableSet_singleton st)) ?_
    exact ((measurable_simStepCoins st p.1 p.2).comp
      ((measurable_pi_apply k).comp measurable_snd)) trivial

private lemma measurable_simRunCoins {n : ℕ} (history : List (RatArrival n × RatAction n)) :
    Measurable (fun ω : SelOmega n => simRunCoins n ω history) :=
  measurable_simRunCoinsAux 0 (fun ω => simInitOfOrder ω.1)
    ((Measurable.of_discrete (f := simInitOfOrder)).comp measurable_fst) history

/-! ### Uniform entry coins and single-step winner/state law -/

private lemma uniformUnitMeasure_lt (p : ℝ) :
    uniformUnitMeasure {ζ : ℝ | ζ < p} = bernoulliOfReal p true := by
  have hrhs : bernoulliOfReal p true = ENNReal.ofReal (max 0 (min 1 p)) := by
    rw [bernoulliOfReal, PMF.bernoulli_apply, Bool.cond_true,
      ENNReal.ofReal_eq_coe_nnreal (le_max_left 0 (min 1 p))]
  rw [hrhs]
  change uniformUnitMeasure (Set.Iio p) = _
  rw [uniformUnitMeasure_eq_restrict, Measure.restrict_apply measurableSet_Iio]
  by_cases hp0 : p ≤ 0
  · have hinter : Set.Iio p ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx1, hx2, _⟩
      linarith
    rw [hinter, measure_empty, min_eq_right (by linarith), max_eq_left hp0, ENNReal.ofReal_zero]
  · push_neg at hp0
    by_cases hp1 : p ≤ 1
    · have hinter : Set.Iio p ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 p := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
        constructor
        · rintro ⟨hx1, hx2, _⟩; exact ⟨hx2, hx1⟩
        · rintro ⟨hx1, hx2⟩; exact ⟨hx2, hx1, by linarith⟩
      rw [hinter, Real.volume_Ico, sub_zero, min_eq_right hp1, max_eq_right hp0.le]
    · push_neg at hp1
      have hinter : Set.Iio p ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc]
        constructor
        · rintro ⟨_, hx⟩; exact hx
        · rintro ⟨hx1, hx2⟩; exact ⟨by linarith, hx1, hx2⟩
      rw [hinter, Real.volume_Icc, sub_zero, min_eq_left hp1.le, max_eq_right zero_le_one]

private lemma uniformUnitMeasure_not_lt (p : ℝ) :
    uniformUnitMeasure {ζ : ℝ | ¬ ζ < p} = bernoulliOfReal p false := by
  haveI := isProbabilityMeasure_uniformUnitMeasure
  have hcompl : {ζ : ℝ | ¬ ζ < p} = (Set.Iio p)ᶜ := rfl
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Iio]
  change 1 - uniformUnitMeasure {ζ : ℝ | ζ < p} = _
  rw [uniformUnitMeasure_lt p]
  simp [bernoulliOfReal, PMF.bernoulli_apply, ENNReal.coe_sub]

private noncomputable def scanCoins {V : Type*} (p : V → ℝ) (l : List V) (ζ : V → ℝ) : Option V :=
  open Classical in
  l.foldl (fun cur i => if ζ i < p i then some i else cur) none

private noncomputable def scanPMF {V : Type*} (p : V → ℝ) (l : List V) : PMF (Option V) :=
  l.foldl
    (fun m_cur i =>
      m_cur.bind fun cur =>
        (bernoulliOfReal (p i)).map fun b => if b then some i else cur)
    (PMF.pure none)

private lemma scanCoins_append_singleton {V : Type*} (p : V → ℝ) (l : List V) (a : V) (ζ : V → ℝ) :
    scanCoins p (l ++ [a]) ζ = if ζ a < p a then some a else scanCoins p l ζ := by
  classical
  simp [scanCoins, List.foldl_append]

private lemma scanPMF_append_singleton_self {V : Type*} (p : V → ℝ) (l : List V) (a : V) :
    scanPMF p (l ++ [a]) (some a) =
      bernoulliOfReal (p a) true + scanPMF p l (some a) * bernoulliOfReal (p a) false := by
  classical
  have hfold : scanPMF p (l ++ [a]) =
      (scanPMF p l).bind fun cur =>
        (bernoulliOfReal (p a)).map fun b => if b then some a else cur := by
    simp [scanPMF, List.foldl_append]
  rw [hfold, PMF.bind_apply]
  have hterm : ∀ cur : Option V,
      scanPMF p l cur *
          ((bernoulliOfReal (p a)).map fun b => if b then some a else cur) (some a) =
        scanPMF p l cur * bernoulliOfReal (p a) true +
          if cur = some a then scanPMF p l (some a) * bernoulliOfReal (p a) false else 0 := by
    intro cur
    rw [PMF.map_apply, tsum_bool]
    by_cases hcur : cur = some a
    · subst hcur
      simp [mul_add, add_comm]
    · have hne : some a ≠ cur := Ne.symm hcur
      simp [hcur, hne]
  simp_rw [hterm]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, tsum_ite_eq]

private lemma scanPMF_append_singleton_ne {V : Type*} (p : V → ℝ) (l : List V) (a : V)
    {J : Option V} (hJ : J ≠ some a) :
    scanPMF p (l ++ [a]) J = scanPMF p l J * bernoulliOfReal (p a) false := by
  classical
  have hfold : scanPMF p (l ++ [a]) =
      (scanPMF p l).bind fun cur =>
        (bernoulliOfReal (p a)).map fun b => if b then some a else cur := by
    simp [scanPMF, List.foldl_append]
  rw [hfold, PMF.bind_apply]
  have hterm : ∀ cur : Option V,
      scanPMF p l cur *
          ((bernoulliOfReal (p a)).map fun b => if b then some a else cur) J =
        if cur = J then scanPMF p l J * bernoulliOfReal (p a) false else 0 := by
    intro cur
    rw [PMF.map_apply, tsum_bool]
    by_cases hcur : cur = J
    · subst hcur
      simp [hJ]
    · have hne : J ≠ cur := Ne.symm hcur
      simp [hJ, hcur, hne]
  simp_rw [hterm, tsum_ite_eq]

private lemma scanCoins_eq_none_iff {V : Type*} (p : V → ℝ) (l : List V) (ζ : V → ℝ) :
    scanCoins p l ζ = none ↔ ∀ j ∈ l, ¬ ζ j < p j := by
  induction l using List.reverseRecOn with
  | nil => simp [scanCoins]
  | append_singleton l a ih =>
    rw [scanCoins_append_singleton]
    by_cases ha : ζ a < p a
    · simp only [ha, ↓reduceIte, reduceCtorEq, List.mem_append, List.mem_singleton, false_iff]
      intro hall
      exact hall a (Or.inr rfl) ha
    · simp only [ha, ↓reduceIte, ih, List.mem_append, List.mem_singleton]
      constructor
      · rintro h j (hj | rfl)
        · exact h j hj
        · exact ha
      · exact fun h j hj => h j (Or.inl hj)

private lemma scanPMF_none {V : Type*} [DecidableEq V] (p : V → ℝ) (l : List V) (hl : l.Nodup) :
    scanPMF p l none = ∏ j ∈ l.toFinset, bernoulliOfReal (p j) false := by
  induction l using List.reverseRecOn with
  | nil => simp [scanPMF]
  | append_singleton l a ih =>
    rw [List.nodup_append] at hl
    have ha : a ∉ l := fun hmem => hl.2.2 a hmem a (by simp) rfl
    rw [scanPMF_append_singleton_ne p l a (by simp), ih hl.1]
    have hfs : (l ++ [a]).toFinset = insert a l.toFinset := by
      ext x; simp
    rw [hfs, Finset.prod_insert (by simpa using ha), mul_comm]

private lemma scanCoins_ne_some_of_not_mem {V : Type*} (p : V → ℝ) {l : List V} {v : V}
    (hv : v ∉ l) (ζ : V → ℝ) : scanCoins p l ζ ≠ some v := by
  induction l using List.reverseRecOn with
  | nil => simp [scanCoins]
  | append_singleton l a ih =>
    simp only [List.mem_append, List.mem_singleton, not_or] at hv
    rw [scanCoins_append_singleton]
    split_ifs
    · exact fun h => hv.2 (Option.some.inj h).symm
    · exact ih hv.1

private lemma scanPMF_some_of_not_mem {V : Type*} (p : V → ℝ) {l : List V} {v : V}
    (hv : v ∉ l) : scanPMF p l (some v) = 0 := by
  induction l using List.reverseRecOn with
  | nil => simp [scanPMF]
  | append_singleton l a ih =>
    simp only [List.mem_append, List.mem_singleton, not_or] at hv
    rw [scanPMF_append_singleton_ne p l a (fun h => hv.2 (Option.some.inj h)), ih hv.1, zero_mul]

private lemma scanCoins_append_cons_eq_some_iff {V : Type*} (p : V → ℝ)
    {l₁ l₂ : List V} {v : V} (hv₁ : v ∉ l₁) (hv₂ : v ∉ l₂) (ζ : V → ℝ) :
    scanCoins p (l₁ ++ v :: l₂) ζ = some v ↔ ζ v < p v ∧ ∀ j ∈ l₂, ¬ ζ j < p j := by
  induction l₂ using List.reverseRecOn with
  | nil =>
    rw [scanCoins_append_singleton]
    by_cases hv : ζ v < p v
    · simp [hv]
    · simp [hv, scanCoins_ne_some_of_not_mem p hv₁ ζ]
  | append_singleton l₂ a ih =>
    simp only [List.mem_append, List.mem_singleton, not_or] at hv₂
    have hassoc : l₁ ++ v :: (l₂ ++ [a]) = (l₁ ++ v :: l₂) ++ [a] := by simp
    rw [hassoc, scanCoins_append_singleton]
    by_cases ha : ζ a < p a
    · have hne : (some a : Option V) ≠ some v := fun h => hv₂.2 (Option.some.inj h).symm
      simp only [ha, ↓reduceIte, hne, List.mem_append, List.mem_singleton, false_iff, not_and]
      intro _ hall
      exact hall a (Or.inr rfl) ha
    · simp only [ha, ↓reduceIte, ih hv₂.1, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun j hj => ?_⟩
        rcases hj with hj | rfl
        · exact h2 j hj
        · exact ha
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun j hj => h2 j (Or.inl hj)⟩

private lemma scanPMF_append_cons_some {V : Type*} [DecidableEq V] (p : V → ℝ)
    {l₁ l₂ : List V} {v : V} (hv₁ : v ∉ l₁) (hv₂ : v ∉ l₂) (hl₂ : l₂.Nodup) :
    scanPMF p (l₁ ++ v :: l₂) (some v) =
      bernoulliOfReal (p v) true * ∏ j ∈ l₂.toFinset, bernoulliOfReal (p j) false := by
  induction l₂ using List.reverseRecOn with
  | nil =>
    rw [scanPMF_append_singleton_self, scanPMF_some_of_not_mem p hv₁]
    simp
  | append_singleton l₂ a ih =>
    simp only [List.mem_append, List.mem_singleton, not_or] at hv₂
    rw [List.nodup_append] at hl₂
    have ha : a ∉ l₂ := fun hmem => hl₂.2.2 a hmem a (by simp) rfl
    have hassoc : l₁ ++ v :: (l₂ ++ [a]) = (l₁ ++ v :: l₂) ++ [a] := by simp
    rw [hassoc, scanPMF_append_singleton_ne p _ a (fun h => hv₂.2 (Option.some.inj h)),
      ih hv₂.1 hl₂.1]
    have hfs : (l₂ ++ [a]).toFinset = insert a l₂.toFinset := by
      ext x; simp
    rw [hfs, Finset.prod_insert (by simpa using ha), mul_assoc, mul_comm (bernoulliOfReal (p a) false)]

private lemma keyMeasure_scanCoins_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → ℝ) (l : List V) (hl : l.Nodup) (J : Option V) :
    keyMeasure V {ζ : V → ℝ | scanCoins p l ζ = J} = scanPMF p l J := by
  haveI := isProbabilityMeasure_uniformUnitMeasure
  cases J with
  | none =>
    rw [scanPMF_none p l hl]
    have hset : {ζ : V → ℝ | scanCoins p l ζ = none} =
        Set.univ.pi (fun j => if j ∈ l.toFinset then {x : ℝ | ¬ x < p j} else Set.univ) := by
      ext ζ
      simp only [Set.mem_setOf_eq, scanCoins_eq_none_iff, Set.mem_univ_pi, List.mem_toFinset]
      constructor
      · intro h j
        split_ifs with hj
        · exact h j hj
        · trivial
      · intro h j hj
        simpa [hj] using h j
    rw [hset, keyMeasure, Measure.pi_pi]
    have hprod : ∀ j : V,
        uniformUnitMeasure (if j ∈ l.toFinset then {x : ℝ | ¬ x < p j} else Set.univ) =
          if j ∈ l.toFinset then bernoulliOfReal (p j) false else 1 := by
      intro j
      split_ifs
      · exact uniformUnitMeasure_not_lt (p j)
      · exact measure_univ
    simp_rw [hprod]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  | some v =>
    by_cases hv : v ∈ l
    · rcases List.append_of_mem hv with ⟨l₁, l₂, rfl⟩
      have hnd := List.nodup_append.mp hl
      have hnd_cons := List.nodup_cons.mp hnd.2.1
      have hv₁ : v ∉ l₁ := fun hmem => hnd.2.2 v hmem v (by simp) rfl
      have hv₂ : v ∉ l₂ := hnd_cons.1
      have hl₂ : l₂.Nodup := hnd_cons.2
      rw [scanPMF_append_cons_some p hv₁ hv₂ hl₂]
      have hset : {ζ : V → ℝ | scanCoins p (l₁ ++ v :: l₂) ζ = some v} =
          Set.univ.pi (fun j =>
            if j = v then {x : ℝ | x < p v}
            else if j ∈ l₂.toFinset then {x : ℝ | ¬ x < p j}
            else Set.univ) := by
        ext ζ
        simp only [Set.mem_setOf_eq, scanCoins_append_cons_eq_some_iff p hv₁ hv₂,
          Set.mem_univ_pi, List.mem_toFinset]
        constructor
        · rintro ⟨h1, h2⟩ j
          by_cases hjv : j = v
          · subst hjv; simpa using h1
          · simp only [hjv, ↓reduceIte]
            split_ifs with hj
            · exact h2 j hj
            · trivial
        · intro h
          refine ⟨by simpa using h v, fun j hj => ?_⟩
          have hjv : j ≠ v := fun heq => hv₂ (heq ▸ hj)
          simpa [hjv, hj] using h j
      rw [hset, keyMeasure, Measure.pi_pi]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
      congr 1
      · simp [uniformUnitMeasure_lt]
      · have hcongr :
            ∏ j ∈ Finset.univ.erase v,
              uniformUnitMeasure (if j = v then {x : ℝ | x < p v}
                else if j ∈ l₂.toFinset then {x : ℝ | ¬ x < p j} else Set.univ) =
            ∏ j ∈ Finset.univ.erase v,
              if j ∈ l₂.toFinset then bernoulliOfReal (p j) false else 1 := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
          simp only [hjv, ↓reduceIte]
          split_ifs
          · exact uniformUnitMeasure_not_lt (p j)
          · exact measure_univ
        rw [hcongr, Finset.prod_ite_mem]
        have hinter : Finset.univ.erase v ∩ l₂.toFinset = l₂.toFinset := by
          ext j
          simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true,
            List.mem_toFinset, and_iff_right_iff_imp]
          intro hj heq
          exact hv₂ (heq ▸ hj)
        rw [hinter]
    · rw [scanPMF_some_of_not_mem p hv]
      have hset : {ζ : V → ℝ | scanCoins p l ζ = some v} = ∅ := by
        ext ζ
        simp [scanCoins_ne_some_of_not_mem p hv ζ]
      rw [hset, measure_empty]

private lemma map_simStepCoins {n : ℕ} (st : SimState n)
    (arr : RatArrival n) (act : RatAction n) :
    Measure.map (simStepCoins st arr act) (keyMeasure (Option (Fin n))) =
      (simStep st arr act).toMeasure := by
  letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
  have hmeas_win : Measurable (simWinnerCoins st act) := measurable_simWinnerCoins st act
  have hwin : Measure.map (simWinnerCoins st act) (keyMeasure (Option (Fin n))) =
      (simSampleWinner st act).toMeasure := by
    rw [Measure.ext_iff_singleton]
    intro J
    rw [Measure.map_apply hmeas_win (measurableSet_singleton J),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton J)]
    have hnd : (restrictOrder st.order).scanOrder.Nodup :=
      List.nodup_ofFn.mpr (restrictOrder st.order).rank.symm.injective
    have heq_coins : simWinnerCoins st act =
        scanCoins (fun i => (simEntryProb st act i : ℝ)) (restrictOrder st.order).scanOrder := by
      funext ζ
      unfold simWinnerCoins scanCoins
      congr 1
    have heq_pmf : simSampleWinner st act =
        scanPMF (fun i => (simEntryProb st act i : ℝ)) (restrictOrder st.order).scanOrder := rfl
    change keyMeasure (Option (Fin n)) {ζ | simWinnerCoins st act ζ = J} = _
    rw [heq_coins, heq_pmf]
    exact keyMeasure_scanCoins_eq _ _ hnd J
  have hmeas_upd : Measurable (simUpdateState st arr act) := Measurable.of_discrete
  change Measure.map (simUpdateState st arr act ∘ simWinnerCoins st act)
      (keyMeasure (Option (Fin n))) = _
  rw [← Measure.map_map hmeas_upd hmeas_win, hwin, PMF.toMeasure_map _ _ hmeas_upd]
  rfl

/-! ### Independence helpers for `infinitePi` and product measures -/

private lemma indepFun_infinitePi_prefix_eval {α : Type*} [MeasurableSpace α]
    (ν : ℕ → Measure α) [∀ i, IsProbabilityMeasure (ν i)] (k : ℕ) :
    IndepFun (fun ω (m : {m : ℕ // m < k}) => ω m.1) (fun ω => ω k) (Measure.infinitePi ν) := by
  have hi : iIndepFun (fun i (ω : ℕ → α) => ω i) (Measure.infinitePi ν) :=
    iIndepFun_infinitePi (P := ν) (X := fun _ x => x) (fun _ => measurable_id)
  have hdisj : Disjoint (Finset.range k) ({k} : Finset ℕ) := by
    simp [Finset.disjoint_singleton_right]
  have hfin := hi.indepFun_finset (Finset.range k) {k} hdisj (fun i => measurable_pi_apply i)
  let φ : ((i : (Finset.range k : Finset ℕ)) → α) → ({m : ℕ // m < k} → α) :=
    fun g m => g ⟨m.1, Finset.mem_range.mpr m.2⟩
  let ψ : ((i : ({k} : Finset ℕ)) → α) → α :=
    fun g => g ⟨k, Finset.mem_singleton_self k⟩
  have hφ : Measurable φ :=
    measurable_pi_lambda _ fun m =>
      measurable_pi_apply (⟨m.1, Finset.mem_range.mpr m.2⟩ : (Finset.range k : Finset ℕ))
  have hψ : Measurable ψ :=
    measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ({k} : Finset ℕ))
  exact hfin.comp hφ hψ

private lemma indepFun_prod_left
    {Ω₁ Ω₂ β γ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace β] [MeasurableSpace γ]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : Ω₂ → β} {g : Ω₂ → γ} (hf : Measurable f) (hg : Measurable g)
    (hfg : IndepFun f g μ₂) :
    IndepFun (fun p : Ω₁ × Ω₂ => (p.1, f p.2)) (fun p : Ω₁ × Ω₂ => g p.2) (μ₁.prod μ₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  let A : Set (Ω₁ × Ω₂) := (fun p : Ω₁ × Ω₂ => (p.1, f p.2)) ⁻¹' s
  let B : Set (Ω₁ × Ω₂) := (fun p : Ω₁ × Ω₂ => g p.2) ⁻¹' t
  have hA : MeasurableSet A := (measurable_fst.prodMk (hf.comp measurable_snd)) hs
  have hB : MeasurableSet B := (hg.comp measurable_snd) ht
  change (μ₁.prod μ₂) (A ∩ B) = (μ₁.prod μ₂) A * (μ₁.prod μ₂) B
  rw [Measure.prod_apply (hA.inter hB), Measure.prod_apply hA]
  have hslice : ∀ x : Ω₁,
      μ₂ (Prod.mk x ⁻¹' (A ∩ B)) = μ₂ (Prod.mk x ⁻¹' A) * μ₂ (g ⁻¹' t) := by
    intro x
    have h1 : Prod.mk x ⁻¹' (A ∩ B) = f ⁻¹' (Prod.mk x ⁻¹' s) ∩ g ⁻¹' t := rfl
    have h2 : Prod.mk x ⁻¹' A = f ⁻¹' (Prod.mk x ⁻¹' s) := rfl
    rw [h1, h2]
    exact hfg.measure_inter_preimage_eq_mul _ _ (measurable_prodMk_left hs) ht
  simp_rw [hslice]
  rw [lintegral_mul_const' _ _ (measure_ne_top μ₂ _)]
  have hBeq : B = Set.univ ×ˢ (g ⁻¹' t) := by ext p; simp [B]
  rw [hBeq, Measure.prod_prod, measure_univ, one_mul]

private lemma indepFun_prod_right
    {Ω₂ Ω₃ β γ : Type*} [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    [MeasurableSpace β] [MeasurableSpace γ]
    {μ₂ : Measure Ω₂} {μ₃ : Measure Ω₃}
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    {f : Ω₂ → β} {g : Ω₂ → γ} (hf : Measurable f) (hg : Measurable g)
    (hfg : IndepFun f g μ₂) :
    IndepFun (fun p : Ω₂ × Ω₃ => (f p.1, p.2)) (fun p : Ω₂ × Ω₃ => g p.1) (μ₂.prod μ₃) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  let A : Set (Ω₂ × Ω₃) := (fun p : Ω₂ × Ω₃ => (f p.1, p.2)) ⁻¹' s
  let B : Set (Ω₂ × Ω₃) := (fun p : Ω₂ × Ω₃ => g p.1) ⁻¹' t
  have hA : MeasurableSet A := ((hf.comp measurable_fst).prodMk measurable_snd) hs
  have hB : MeasurableSet B := (hg.comp measurable_fst) ht
  change (μ₂.prod μ₃) (A ∩ B) = (μ₂.prod μ₃) A * (μ₂.prod μ₃) B
  rw [Measure.prod_apply_symm (hA.inter hB), Measure.prod_apply_symm hA]
  have hslice : ∀ y : Ω₃,
      μ₂ ((fun x => (x, y)) ⁻¹' (A ∩ B)) = μ₂ ((fun x => (x, y)) ⁻¹' A) * μ₂ (g ⁻¹' t) := by
    intro y
    have h1 : (fun x => (x, y)) ⁻¹' (A ∩ B) = f ⁻¹' ((fun b => (b, y)) ⁻¹' s) ∩ g ⁻¹' t := rfl
    have h2 : (fun x => (x, y)) ⁻¹' A = f ⁻¹' ((fun b => (b, y)) ⁻¹' s) := rfl
    rw [h1, h2]
    exact hfg.measure_inter_preimage_eq_mul _ _ (measurable_prodMk_right hs) ht
  simp_rw [hslice]
  rw [lintegral_mul_const' _ _ (measure_ne_top μ₂ _)]
  have hBeq : B = (g ⁻¹' t) ×ˢ Set.univ := by ext p; simp [B]
  rw [hBeq, Measure.prod_prod, measure_univ, mul_one]

private lemma indepFun_prod_mid
    {Ω₁ Ω₂ Ω₃ β γ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    [MeasurableSpace β] [MeasurableSpace γ]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₃ : Measure Ω₃}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    {f : Ω₂ → β} {g : Ω₂ → γ} (hf : Measurable f) (hg : Measurable g)
    (hfg : IndepFun f g μ₂) :
    IndepFun (fun p : Ω₁ × (Ω₂ × Ω₃) => (p.1, f p.2.1, p.2.2))
      (fun p : Ω₁ × (Ω₂ × Ω₃) => g p.2.1) (μ₁.prod (μ₂.prod μ₃)) := by
  have hr := indepFun_prod_right (μ₃ := μ₃) hf hg hfg
  exact indepFun_prod_left (μ₁ := μ₁)
    ((hf.comp measurable_fst).prodMk measurable_snd) (hg.comp measurable_fst) hr

private lemma iIndepFun_comp_measurePreserving
    {ι Ω Ω' : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)]
    {μ : Measure Ω} {ν : Measure Ω'} {T : Ω → Ω'}
    (hT : MeasurePreserving T μ ν)
    {f : ∀ i, Ω' → β i} (hf : ∀ i, Measurable (f i))
    (hind : iIndepFun f ν) :
    iIndepFun (fun i ω => f i (T ω)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hsets
  have hpre : (⋂ i ∈ S, (fun ω => f i (T ω)) ⁻¹' sets i) =
      T ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) := by
    ext ω; simp
  have hmeas_inter : MeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi => hf i (hsets i hi)
  rw [hpre, ← Measure.map_apply hT.measurable hmeas_inter, hT.map_eq, hind S hsets]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [← hT.map_eq, Measure.map_apply hT.measurable (hf i (hsets i hi))]
  rfl

/-! ### Prefix factorization of `simRunCoins` -/

private lemma simRunCoinsAux_append_singleton {n : ℕ} (ω : SelOmega n) (k : ℕ)
    (st : SimState n) (hist : List (RatArrival n × RatAction n))
    (p : RatArrival n × RatAction n) :
    simRunCoinsAux ω k st (hist ++ [p]) =
      simStepCoins (simRunCoinsAux ω k st hist) p.1 p.2 (ω.2 (k + hist.length)) := by
  induction hist generalizing k st with
  | nil =>
    rcases p with ⟨arr, act⟩
    simp [simRunCoinsAux]
  | cons q rest ih =>
    rcases q with ⟨arr, act⟩
    simp only [List.cons_append, simRunCoinsAux, List.length_cons]
    rw [ih, show k + 1 + rest.length = k + (rest.length + 1) by omega]

private lemma simRunCoins_append_singleton {n : ℕ} (ω : SelOmega n)
    (hist : List (RatArrival n × RatAction n)) (p : RatArrival n × RatAction n) :
    simRunCoins n ω (hist ++ [p]) =
      simStepCoins (simRunCoins n ω hist) p.1 p.2 (ω.2 hist.length) := by
  simpa [simRunCoins] using simRunCoinsAux_append_singleton ω 0 (simInitOfOrder ω.1) hist p

private lemma simRunCoinsAux_congr {n : ℕ} {ω₁ ω₂ : SelOmega n} (k : ℕ)
    (st : SimState n) (hist : List (RatArrival n × RatAction n))
    (h : ∀ m, k ≤ m → m < k + hist.length → ω₁.2 m = ω₂.2 m) :
    simRunCoinsAux ω₁ k st hist = simRunCoinsAux ω₂ k st hist := by
  induction hist generalizing k st with
  | nil => rfl
  | cons q rest ih =>
    rcases q with ⟨arr, act⟩
    simp only [simRunCoinsAux]
    rw [h k le_rfl (by simp)]
    exact ih (k + 1) _ fun m hm1 hm2 => h m (by omega) (by simp only [List.length_cons]; omega)

private def extendPrefix {α : Type*} (d : α) (K : ℕ) (g : {m : ℕ // m < K} → α) : ℕ → α :=
  fun m => if hm : m < K then g ⟨m, hm⟩ else d

private lemma measurable_extendPrefix {α : Type*} [MeasurableSpace α] (d : α) (K : ℕ) :
    Measurable (extendPrefix d K) := by
  refine measurable_pi_lambda _ fun m => ?_
  by_cases hm : m < K
  · simp only [extendPrefix, hm, ↓reduceDIte]
    exact measurable_pi_apply (⟨m, hm⟩ : {m : ℕ // m < K})
  · simp only [extendPrefix, hm, ↓reduceDIte]
    exact measurable_const

private lemma indepFun_simRunCoins_eval {n : ℕ}
    (hist : List (RatArrival n × RatAction n)) :
    IndepFun (fun ω : SelOmega n => simRunCoins n ω hist)
      (fun ω : SelOmega n => ω.2 hist.length) (selMeasure n) := by
  haveI := isProbabilityMeasure_keyMeasure (Option (Fin n))
  let k := hist.length
  let ν : ℕ → Measure (Option (Fin n) → ℝ) := fun _ => keyMeasure (Option (Fin n))
  have hpref := indepFun_infinitePi_prefix_eval ν k
  have hf : Measurable (fun (t : ℕ → Option (Fin n) → ℝ) (m : {m : ℕ // m < k}) => t m.1) :=
    measurable_pi_lambda _ fun m => measurable_pi_apply m.1
  have hg : Measurable (fun t : ℕ → Option (Fin n) → ℝ => t k) := measurable_pi_apply k
  have hlift := indepFun_prod_left
    (μ₁ := (permanentOrderPMF (OfflineWithPhantom n)).toMeasure) hf hg hpref
  let φ : PermanentOrder (OfflineWithPhantom n) × ({m : ℕ // m < k} → Option (Fin n) → ℝ) →
      SimState n :=
    fun q => simRunCoins n (q.1, extendPrefix 0 k q.2) hist
  have hφ : Measurable φ :=
    (measurable_simRunCoins hist).comp
      (measurable_fst.prodMk ((measurable_extendPrefix (0 : Option (Fin n) → ℝ) k).comp
        measurable_snd))
  have hcomp := hlift.comp hφ measurable_id
  have hfeq : (φ ∘ fun ω : SelOmega n => (ω.1, fun m : {m : ℕ // m < k} => ω.2 m.1)) =
      fun ω : SelOmega n => simRunCoins n ω hist := by
    funext ω
    dsimp [φ, simRunCoins]
    refine simRunCoinsAux_congr 0 (simInitOfOrder ω.1) hist fun m _ hm => ?_
    have hmk : m < k := by simpa [k] using hm
    simp [extendPrefix, hmk]
  simpa only [selMeasure, ν, hfeq, Function.id_comp] using hcomp

/-! ### Measurability of planner histories -/

private lemma measurable_planner_history {n : ℕ} (P : RatPlanner n)
    (arrs : List (RatArrival n)) :
    @Measurable P.Ω (List (RatArrival n × RatAction n)) P.instMeasurableSpace ⊤
      (fun ω => P.history ω arrs) := by
  letI := P.instMeasurableSpace
  letI : MeasurableSpace (List (RatArrival n × RatAction n)) := ⊤
  induction arrs using List.reverseRecOn with
  | nil =>
    change Measurable (fun _ : P.Ω => ([] : List (RatArrival n × RatAction n)))
    exact measurable_const
  | append_singleton arrs a ih =>
    intro s _
    have hset : (fun ω => P.history ω (arrs ++ [a])) ⁻¹' s =
        ⋃ h : List (RatArrival n × RatAction n),
          ((fun ω => P.history ω arrs) ⁻¹' {h}) ∩
            ((fun ω => P.choose ω h a) ⁻¹' {act | h ++ [(a, act)] ∈ s}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
        Set.mem_setOf_eq, RatPlanner.history, List.foldl_append, List.foldl_cons, List.foldl_nil]
      constructor
      · intro hω
        exact ⟨_, rfl, hω⟩
      · rintro ⟨h, rfl, hω⟩
        exact hω
    rw [hset]
    exact MeasurableSet.iUnion fun h =>
      (ih (measurableSet_singleton h)).inter (P.measurable_choose h a trivial)

private lemma measurable_planner_choose_history {n : ℕ} (P : RatPlanner n)
    (arrs : List (RatArrival n)) (a : RatArrival n) :
    @Measurable P.Ω (RatAction n) P.instMeasurableSpace inferInstance
      (fun ω => P.choose ω (P.history ω arrs) a) := by
  letI := P.instMeasurableSpace
  letI : MeasurableSpace (List (RatArrival n × RatAction n)) := ⊤
  have hΞ : Measurable (fun ω => P.history ω arrs) := measurable_planner_history P arrs
  intro s _
  have hset : (fun ω => P.choose ω (P.history ω arrs) a) ⁻¹' s =
      ⋃ h : List (RatArrival n × RatAction n),
        ((fun ω => P.history ω arrs) ⁻¹' {h}) ∩ ((fun ω => P.choose ω h a) ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro hω; exact ⟨P.history ω arrs, rfl, hω⟩
    · rintro ⟨h, rfl, hω⟩; exact hω
  rw [hset]
  exact MeasurableSet.iUnion fun h =>
    (hΞ (measurableSet_singleton h)).inter (P.measurable_choose h a trivial)

end Helpers

/-! ### Exported theorems matching the final 3 conjuncts of `UL.S_clm_e_trajectory` -/

theorem part5a :
    ∀ (n : ℕ) (history : List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n)),
      Measure.map (fun ω => ClmETrajectory.simRunCoins n ω history) (ClmETrajectory.selMeasure n) =
        (ClmETrajectory.simRun n history).toMeasure := by
  intro n history
  haveI := isProbabilityMeasure_keyMeasure (Option (Fin n))
  haveI := isProbabilityMeasure_selMeasure n
  induction history using List.reverseRecOn with
  | nil =>
    have hmeas_init : Measurable (ClmETrajectory.simInitOfOrder (n := n)) :=
      Measurable.of_discrete
    change Measure.map (ClmETrajectory.simInitOfOrder ∘ Prod.fst) (ClmETrajectory.selMeasure n) =
      ((permanentOrderPMF (OfflineWithPhantom n)).map ClmETrajectory.simInitOfOrder).toMeasure
    rw [← Measure.map_map hmeas_init measurable_fst]
    have hfst : Measure.map Prod.fst (ClmETrajectory.selMeasure n) =
        (permanentOrderPMF (OfflineWithPhantom n)).toMeasure :=
      (measurePreserving_fst (μ := (permanentOrderPMF (OfflineWithPhantom n)).toMeasure)
        (ν := Measure.infinitePi (fun _ : ℕ => keyMeasure (Option (Fin n))))).map_eq
    rw [hfst, PMF.toMeasure_map _ _ hmeas_init]
  | append_singleton hist p ih =>
    rw [Measure.ext_iff_singleton]
    intro s'
    rw [Measure.map_apply (measurable_simRunCoins (hist ++ [p])) (measurableSet_singleton s'),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s')]
    have hrun : ClmETrajectory.simRun n (hist ++ [p]) =
        (ClmETrajectory.simRun n hist).bind fun st => ClmETrajectory.simStep st p.1 p.2 := by
      simp [ClmETrajectory.simRun, List.foldl_append]
    rw [hrun, PMF.bind_apply]
    let f : ClmETrajectory.SelOmega n → ClmETrajectory.SimState n :=
      fun ω => ClmETrajectory.simRunCoins n ω hist
    let g : ClmETrajectory.SelOmega n → Option (Fin n) → ℝ :=
      fun ω => ω.2 hist.length
    have hf : Measurable f := measurable_simRunCoins hist
    have hg_mp : MeasurePreserving g (ClmETrajectory.selMeasure n) (keyMeasure (Option (Fin n))) :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => keyMeasure (Option (Fin n)))
        hist.length).comp measurePreserving_snd
    have hpre : (fun ω => ClmETrajectory.simRunCoins n ω (hist ++ [p])) ⁻¹' {s'} =
        ⋃ st : ClmETrajectory.SimState n,
          (f ⁻¹' {st}) ∩ (g ⁻¹' (ClmETrajectory.simStepCoins st p.1 p.2 ⁻¹' {s'})) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
        simRunCoins_append_singleton, f, g]
      constructor
      · intro hω; exact ⟨ClmETrajectory.simRunCoins n ω hist, rfl, hω⟩
      · rintro ⟨st, hst, hω⟩; rwa [hst]
    have hdisj : Pairwise (fun st₁ st₂ : ClmETrajectory.SimState n =>
        Disjoint ((f ⁻¹' {st₁}) ∩ (g ⁻¹' (ClmETrajectory.simStepCoins st₁ p.1 p.2 ⁻¹' {s'})))
          ((f ⁻¹' {st₂}) ∩ (g ⁻¹' (ClmETrajectory.simStepCoins st₂ p.1 p.2 ⁻¹' {s'})))) := by
      intro st₁ st₂ hne
      rw [Set.disjoint_left]
      rintro ω ⟨h1, _⟩ ⟨h2, _⟩
      exact hne ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2))
    have hmeas_term : ∀ st : ClmETrajectory.SimState n,
        MeasurableSet
          ((f ⁻¹' {st}) ∩ (g ⁻¹' (ClmETrajectory.simStepCoins st p.1 p.2 ⁻¹' {s'}))) := by
      intro st
      exact (hf (measurableSet_singleton st)).inter
        (hg_mp.measurable (measurable_simStepCoins st p.1 p.2 (measurableSet_singleton s')))
    rw [hpre, measure_iUnion hdisj hmeas_term]
    have hind : IndepFun f g (ClmETrajectory.selMeasure n) := indepFun_simRunCoins_eval hist
    refine tsum_congr fun st => ?_
    have hstep_meas : MeasurableSet (ClmETrajectory.simStepCoins st p.1 p.2 ⁻¹' {s'}) :=
      measurable_simStepCoins st p.1 p.2 (measurableSet_singleton s')
    rw [hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton st) hstep_meas]
    congr 1
    · rw [← Measure.map_apply hf (measurableSet_singleton st)]
      change Measure.map (fun ω => ClmETrajectory.simRunCoins n ω hist)
        (ClmETrajectory.selMeasure n) {st} = _
      rw [ih, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton st)]
    · rw [← Measure.map_apply hg_mp.measurable hstep_meas, hg_mp.map_eq,
        ← Measure.map_apply (measurable_simStepCoins st p.1 p.2) (measurableSet_singleton s'),
        map_simStepCoins, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s')]

theorem part5b :
    ∀ (n : ℕ) (P : ClmETrajectory.RatPlanner n) (arrs : List (ClmETrajectory.RatArrival n)),
      letI := P.instMeasurableSpace
      letI := P.isProbabilityMeasure
      letI : MeasurableSpace (List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n)) := ⊤
      let μ_joint := (ClmETrajectory.selMeasure n).prod P.μ
      let Ξ : P.Ω → List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n) :=
        fun ω_plan => P.history ω_plan arrs
      ProbabilityTheory.IndepFun
        (fun p : ClmETrajectory.SelOmega n × P.Ω => p.1)
        (fun p : ClmETrajectory.SelOmega n × P.Ω => Ξ p.2)
        μ_joint ∧
      (∀ a : ClmETrajectory.RatArrival n,
        ProbabilityTheory.IndepFun
          (fun p : ClmETrajectory.SelOmega n × P.Ω => p.1)
          (fun p : ClmETrajectory.SelOmega n × P.Ω => (Ξ p.2, P.choose p.2 (Ξ p.2) a))
          μ_joint) ∧
      (∀ hist : List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n),
        0 < P.μ {ω_plan | Ξ ω_plan = hist} →
        Measure.map (fun p : ClmETrajectory.SelOmega n × P.Ω =>
            ClmETrajectory.simRunCoins n p.1 (Ξ p.2))
          (ProbabilityTheory.cond μ_joint {p | Ξ p.2 = hist}) =
          (ClmETrajectory.simRun n hist).toMeasure) := by
  intro n P arrs
  letI := P.instMeasurableSpace
  letI := P.isProbabilityMeasure
  letI : MeasurableSpace (List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n)) := ⊤
  haveI := isProbabilityMeasure_selMeasure n
  dsimp only
  let Ξ : P.Ω → List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n) :=
    fun ω_plan => P.history ω_plan arrs
  have hΞ : Measurable Ξ := measurable_planner_history P arrs
  refine ⟨?_, ?_, ?_⟩
  · exact indepFun_prod (X := id) (Y := Ξ) measurable_id hΞ
  · intro a
    exact indepFun_prod (X := id) (Y := fun ω => (Ξ ω, P.choose ω (Ξ ω) a))
      measurable_id (hΞ.prodMk (measurable_planner_choose_history P arrs a))
  · intro hist hpos
    let F : ClmETrajectory.SelOmega n × P.Ω → ClmETrajectory.SimState n :=
      fun p => ClmETrajectory.simRunCoins n p.1 (Ξ p.2)
    have hF : Measurable F := by
      intro s _
      have hset : F ⁻¹' s =
          ⋃ h : List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n),
            ((fun ω => ClmETrajectory.simRunCoins n ω h) ⁻¹' s) ×ˢ (Ξ ⁻¹' {h}) := by
        ext p
        simp only [F, Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
        constructor
        · intro hp; exact ⟨Ξ p.2, hp, rfl⟩
        · rintro ⟨h, hp, hh⟩; rwa [hh]
      rw [hset]
      exact MeasurableSet.iUnion fun h =>
        (measurable_simRunCoins h trivial).prod (hΞ (measurableSet_singleton h))
    let E : Set P.Ω := {ω_plan | Ξ ω_plan = hist}
    have hE : MeasurableSet E := hΞ (measurableSet_singleton hist)
    rw [← part5a n hist]
    ext s hs
    change Measure.map F
        (ProbabilityTheory.cond ((ClmETrajectory.selMeasure n).prod P.μ) {p | Ξ p.2 = hist}) s = _
    rw [Measure.map_apply hF hs, Measure.map_apply (measurable_simRunCoins hist) hs]
    have hEprod : {p : ClmETrajectory.SelOmega n × P.Ω | Ξ p.2 = hist} = Set.univ ×ˢ E := by
      ext p; simp [E]
    rw [hEprod, ProbabilityTheory.cond_apply (MeasurableSet.univ.prod hE)]
    have hinter : (Set.univ ×ˢ E) ∩ (F ⁻¹' s) =
        ((fun ω => ClmETrajectory.simRunCoins n ω hist) ⁻¹' s) ×ˢ E := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_preimage,
        Set.mem_setOf_eq, E, F]
      constructor
      · rintro ⟨hh, hp⟩; exact ⟨hh ▸ hp, hh⟩
      · rintro ⟨hp, hh⟩; exact ⟨hh, hh.symm ▸ hp⟩
    rw [hinter, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul,
      mul_comm (ClmETrajectory.selMeasure n _) (P.μ E), ← mul_assoc,
      ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top P.μ E), one_mul]

theorem part5c :
    ∀ (n : ℕ) (Ω_aux : Type) [MeasurableSpace Ω_aux] (μ_aux : Measure Ω_aux)
        [IsProbabilityMeasure μ_aux]
        (chooseFromReplays : (ℕ → ClmETrajectory.SimState n) → Ω_aux →
          List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n) →
          ClmETrajectory.RatArrival n → ClmETrajectory.RatAction n)
        (hmeas : ∀ hist arr,
          Measurable (fun p : (ℕ → ClmETrajectory.SimState n) × Ω_aux =>
            chooseFromReplays p.1 p.2 hist arr)),
      let P := ClmETrajectory.replayPlanner Ω_aux μ_aux chooseFromReplays hmeas
      letI : IsProbabilityMeasure ((ClmETrajectory.replayMeasure n).prod μ_aux) :=
        P.isProbabilityMeasure
      letI : MeasurableSpace (List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n)) := ⊤
      let μ_joint : Measure (ClmETrajectory.SelOmega n × (ClmETrajectory.ReplayOmega n × Ω_aux)) :=
        (ClmETrajectory.selMeasure n).prod P.μ
      (∀ arrs : List (ClmETrajectory.RatArrival n),
        ProbabilityTheory.IndepFun
          (fun p : ClmETrajectory.SelOmega n × (ClmETrajectory.ReplayOmega n × Ω_aux) => p.1)
          (fun p : ClmETrajectory.SelOmega n × (ClmETrajectory.ReplayOmega n × Ω_aux) =>
            P.history p.2 arrs)
          μ_joint) ∧
      (∀ (k : ℕ) (hist : List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n)),
        ProbabilityTheory.iIndepFun
          (fun r (p : ClmETrajectory.SelOmega n × (ClmETrajectory.ReplayOmega n × Ω_aux)) =>
            ClmETrajectory.simRunCoins n (p.2.1 k r) hist)
          μ_joint ∧
        (∀ r : ℕ,
          Measure.map (fun p : ClmETrajectory.SelOmega n × (ClmETrajectory.ReplayOmega n × Ω_aux) =>
              ClmETrajectory.simRunCoins n (p.2.1 k r) hist) μ_joint =
            (ClmETrajectory.simRun n hist).toMeasure) ∧
        ProbabilityTheory.IndepFun
          (fun p : ClmETrajectory.SelOmega n × (ClmETrajectory.ReplayOmega n × Ω_aux) =>
            (p.1, (fun m : {m : ℕ // m < k} => p.2.1 m.1), p.2.2))
          (fun p : ClmETrajectory.SelOmega n × (ClmETrajectory.ReplayOmega n × Ω_aux) =>
            fun r : ℕ => ClmETrajectory.simRunCoins n (p.2.1 k r) hist)
          μ_joint) := by
  intro n Ω_aux _ μ_aux _ chooseFromReplays hmeas
  let P := ClmETrajectory.replayPlanner Ω_aux μ_aux chooseFromReplays hmeas
  letI : IsProbabilityMeasure ((ClmETrajectory.replayMeasure n).prod μ_aux) :=
    P.isProbabilityMeasure
  letI : MeasurableSpace (List (ClmETrajectory.RatArrival n × ClmETrajectory.RatAction n)) := ⊤
  haveI := isProbabilityMeasure_selMeasure n
  haveI := isProbabilityMeasure_replayMeasure n
  dsimp only
  refine ⟨fun arrs => (part5b n P arrs).1, fun k hist => ?_⟩
  let ν_rep : Measure (ℕ → ClmETrajectory.SelOmega n) :=
    Measure.infinitePi (fun _ : ℕ => ClmETrajectory.selMeasure n)
  haveI : IsProbabilityMeasure ν_rep := inferInstance
  let μ_joint : Measure (ClmETrajectory.SelOmega n × (ClmETrajectory.ReplayOmega n × Ω_aux)) :=
    (ClmETrajectory.selMeasure n).prod ((ClmETrajectory.replayMeasure n).prod μ_aux)
  have hproj_k : MeasurePreserving
      (fun p : ClmETrajectory.SelOmega n × (ClmETrajectory.ReplayOmega n × Ω_aux) => p.2.1 k)
      μ_joint ν_rep :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ν_rep) k).comp
      (measurePreserving_fst.comp measurePreserving_snd)
  refine ⟨?_, ?_, ?_⟩
  · have hi : iIndepFun
        (fun r (ω : ℕ → ClmETrajectory.SelOmega n) => ClmETrajectory.simRunCoins n (ω r) hist)
        ν_rep :=
      iIndepFun_infinitePi (P := fun _ : ℕ => ClmETrajectory.selMeasure n)
        (X := fun _ ω => ClmETrajectory.simRunCoins n ω hist)
        (fun _ => measurable_simRunCoins hist)
    exact iIndepFun_comp_measurePreserving hproj_k
      (fun r => (measurable_simRunCoins hist).comp (measurable_pi_apply r)) hi
  · intro r
    have hproj_kr : MeasurePreserving
        (fun p : ClmETrajectory.SelOmega n × (ClmETrajectory.ReplayOmega n × Ω_aux) => p.2.1 k r)
        μ_joint (ClmETrajectory.selMeasure n) :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => ClmETrajectory.selMeasure n) r).comp
        hproj_k
    change Measure.map
        ((fun ω => ClmETrajectory.simRunCoins n ω hist) ∘
          (fun p : ClmETrajectory.SelOmega n × (ClmETrajectory.ReplayOmega n × Ω_aux) =>
            p.2.1 k r)) μ_joint = _
    rw [← Measure.map_map (measurable_simRunCoins hist) hproj_kr.measurable, hproj_kr.map_eq,
      part5a n hist]
  · have hpref := indepFun_infinitePi_prefix_eval (fun _ : ℕ => ν_rep) k
    have hf : Measurable
        (fun (ω : ClmETrajectory.ReplayOmega n) (m : {m : ℕ // m < k}) => ω m.1) :=
      measurable_pi_lambda _ fun m => measurable_pi_apply m.1
    have hg : Measurable (fun ω : ClmETrajectory.ReplayOmega n => ω k) :=
      measurable_pi_apply k
    have hmid := indepFun_prod_mid
      (μ₁ := ClmETrajectory.selMeasure n) (μ₂ := ClmETrajectory.replayMeasure n) (μ₃ := μ_aux)
      hf hg hpref
    let ψ : (ℕ → ClmETrajectory.SelOmega n) → (ℕ → ClmETrajectory.SimState n) :=
      fun ω r => ClmETrajectory.simRunCoins n (ω r) hist
    have hψ : Measurable ψ :=
      measurable_pi_lambda _ fun r => (measurable_simRunCoins hist).comp (measurable_pi_apply r)
    exact hmid.comp measurable_id hψ

private theorem check_compat : True :=
  let _ := fun h1 h2 h3 h4 h5 =>
    (⟨h1, h2, h3, h4, h5, part5a, part5b, part5c⟩ : UL.S_clm_e_trajectory)
  trivial

end UL.Proof_clm_e_trajectory_Race2.P5
