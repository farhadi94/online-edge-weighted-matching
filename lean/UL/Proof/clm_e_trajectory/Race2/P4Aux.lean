import Mathlib
import UL.Stmt.clm_e_trajectory
import UL.Proof.lem_4_2.Race2.History
import UL.Proof.lem_4_2.Race2.Measure

set_option autoImplicit false

namespace UL.Proof_clm_e_trajectory_Race2.P4Aux

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal
open UL.Proof_lem_4_2_Race2
open UL.ClmETrajectory

/-! ### Product measure rearrangement -/

lemma measurePreserving_swap_right {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun q : (α × β) × γ => ((q.1.1, q.2), q.1.2))
      ((μ.prod ν).prod ρ) ((μ.prod ρ).prod ν) := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × (β × γ))
      ((μ.prod ν).prod ρ) (μ.prod (ν.prod ρ)) :=
    measurePreserving_prodAssoc μ ν ρ
  have h2 : MeasurePreserving (Prod.map (id : α → α) (Prod.swap : β × γ → γ × β))
      (μ.prod (ν.prod ρ)) (μ.prod (ρ.prod ν)) :=
    (MeasurePreserving.id μ).prod Measure.measurePreserving_swap
  have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc : (α × γ) × β ≃ᵐ α × (γ × β)).symm
      (μ.prod (ρ.prod ν)) ((μ.prod ρ).prod ν) :=
    (measurePreserving_prodAssoc μ ρ ν).symm _
  exact (h3.comp h2).comp h1

lemma prod_swap_right_apply {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {S : Set ((α × β) × γ)} (hS : MeasurableSet S) :
    ((μ.prod ν).prod ρ) S =
      ∫⁻ p : α × γ, ν {b : β | ((p.1, b), p.2) ∈ S} ∂(μ.prod ρ) := by
  have hmp := measurePreserving_swap_right μ ρ ν
  have hpre : ((μ.prod ρ).prod ν) ((fun q : (α × γ) × β => ((q.1.1, q.2), q.1.2)) ⁻¹' S) =
      ((μ.prod ν).prod ρ) S := by
    rw [← Measure.map_apply hmp.measurable hS, hmp.map_eq]
  rw [← hpre, Measure.prod_apply (hmp.measurable hS)]
  rfl

lemma ae_prod_swap_right_fst {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {P : α × γ → Prop} (hP : ∀ᵐ p ∂(μ.prod ρ), P p) :
    ∀ᵐ q ∂((μ.prod ν).prod ρ), P (q.1.1, q.2) := by
  have hmp : MeasurePreserving (fun q : (α × β) × γ => (q.1.1, q.2))
      ((μ.prod ν).prod ρ) (μ.prod ρ) :=
    measurePreserving_fst.comp (measurePreserving_swap_right μ ν ρ)
  exact hmp.quasiMeasurePreserving.ae hP

/-! ### `PMF.toMeasure` helpers for countable discrete types -/

lemma pmf_ae_mem_support {α : Type*} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (m : PMF α) :
    ∀ᵐ x ∂m.toMeasure, x ∈ m.support := by
  rw [ae_iff]
  have heq : {x : α | ¬ x ∈ m.support} = ⋃ x ∈ ({x : α | x ∉ m.support} : Set α), {x} := by
    ext x; simp
  rw [heq]
  refine (measure_biUnion_null_iff (Set.to_countable _)).mpr fun x hx => ?_
  rw [PMF.toMeasure_apply_singleton m x (measurableSet_singleton x)]
  exact (PMF.apply_eq_zero_iff m x).mpr hx

lemma pmf_toMeasure_lintegral {α : Type*} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (m : PMF α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂m.toMeasure = ∑' x, m x * f x := by
  rw [lintegral_countable' f]
  refine tsum_congr fun x => ?_
  rw [PMF.toMeasure_apply_singleton m x (measurableSet_singleton x), mul_comm]

lemma measure_eq_pmf_toMeasure_of_singleton {α : Type*} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) (m : PMF α)
    (h : ∀ x, μ {x} = m x) : μ = m.toMeasure := by
  refine Measure.ext_iff_singleton.mpr fun x => ?_
  rw [h x, PMF.toMeasure_apply_singleton m x (measurableSet_singleton x)]

/-! ### `alg1Run` basic invariants -/

lemma alg1Run_append_singleton {n : ℕ} (hist : List (Arrival n × SelectionAction n))
    (a : Arrival n) (act : SelectionAction n) :
    alg1Run n (hist ++ [(a, act)]) = alg1Step (alg1Run n hist) a act := by
  simp [alg1Run, List.foldl_append]

lemma toRealHistory_append_singleton {n : ℕ} (hist : List (RatArrival n × RatAction n))
    (p : RatArrival n × RatAction n) :
    toRealHistory (hist ++ [p]) = toRealHistory hist ++ [(p.1.toArrival, p.2.toSelectionAction)] := by
  simp [toRealHistory]

lemma simRun_append_singleton {n : ℕ} (hist : List (RatArrival n × RatAction n))
    (p : RatArrival n × RatAction n) :
    simRun n (hist ++ [p]) = (simRun n hist).bind (fun st => simStep st p.1 p.2) := by
  simp [simRun, List.foldl_append]

lemma alg1Run_keys_inv (n : ℕ) (hist : List (Arrival n × SelectionAction n)) :
    let st := alg1Run n hist
    letI := st.instMeasurableSpace
    Measurable st.keys ∧
    (∀ ω, st.order ω = permanentOrderOfKeys (st.keys ω)) ∧
    Measure.map st.keys st.μ = keyMeasure (Option (Fin n)) := by
  induction hist using List.reverseRecOn with
  | nil =>
    dsimp [alg1Run, alg1Init]
    exact ⟨measurable_id, fun _ => rfl, Measure.map_id⟩
  | append_singleton hist p ih =>
    rcases p with ⟨a, act⟩
    rw [alg1Run_append_singleton]
    let st := alg1Run n hist
    letI := st.instMeasurableSpace
    letI := st.isProbabilityMeasure
    haveI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) :=
      keyMeasure_isProbability (Option (Fin n))
    rcases ih with ⟨hm, hord, hmap⟩
    refine ⟨hm.comp measurable_fst, fun q => hord q.1, ?_⟩
    change Measure.map (st.keys ∘ Prod.fst)
      (st.μ.prod ((keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n))))) =
      keyMeasure (Option (Fin n))
    rw [← Measure.map_map hm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul, hmap]

lemma condProb_lt_eq_one_sub_condCoverage {n : ℕ} (st : SelectionState n)
    (hinv : StateInvariant st) (i : Option (Fin n)) (w : ℝ) (ω : st.Ω)
    (hpos : 0 < st.μ {ω' | st.record ω' i = st.record ω i}) :
    condProb st.μ (fun ω' => st.record ω' i) (st.record ω i) {ω' | st.value ω' i < w} =
      1 - st.condCoverage i w ω := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  let ν : Measure st.Ω := ProbabilityTheory.cond st.μ {ω' | st.record ω' i = st.record ω i}
  haveI : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure hpos.ne'
  have hdisj : Disjoint {ω' : st.Ω | st.value ω' i < w} {ω' : st.Ω | w ≤ st.value ω' i} := by
    rw [Set.disjoint_left]; intro ω' h1 h2
    simp only [Set.mem_setOf_eq] at h1 h2
    exact not_lt_of_ge h2 h1
  have huniv : {ω' : st.Ω | st.value ω' i < w} ∪ {ω' : st.Ω | w ≤ st.value ω' i} = Set.univ := by
    ext ω'; simp [lt_or_ge]
  have hm : MeasurableSet {ω' : st.Ω | w ≤ st.value ω' i} :=
    (hinv.meas_value i) measurableSet_Ici
  have hadd := measureReal_union (μ := ν) hdisj hm (measure_ne_top _ _) (measure_ne_top _ _)
  rw [huniv, probReal_univ] at hadd
  change ν.real {ω' | st.value ω' i < w} = 1 - ν.real {ω' | w ≤ st.value ω' i}
  linarith

lemma alg1PredMass_pos_of_winner_prec {n : ℕ} (st : SelectionState n) (act : SelectionAction n)
    (ω : st.Ω) (ξ ζ : Option (Fin n) → ℝ) {j i : Option (Fin n)}
    (hbit : alg1EntryBit st act ω ξ ζ j = true)
    (hprec : (st.order ω).precedes j i) :
    0 < alg1PredMass act.d (st.order ω) i := by
  have hdj : 0 < act.d j := by
    by_contra hnot
    simp [alg1EntryBit, hnot] at hbit
  unfold alg1PredMass
  have hle : (if (st.order ω).rank j < (st.order ω).rank i then act.d j else 0) ≤
      ∑ k : Option (Fin n), if (st.order ω).rank k < (st.order ω).rank i then act.d k else 0 := by
    refine Finset.single_le_sum
      (f := fun k : Option (Fin n) =>
        if (st.order ω).rank k < (st.order ω).rank i then act.d k else 0)
      (fun k _ => by
        dsimp only
        split_ifs
        · exact act.d_mem_simplex.1 k
        · exact le_rfl) (Finset.mem_univ j)
  have hlt : (st.order ω).rank j < (st.order ω).rank i := hprec
  simp only [hlt, ↓reduceIte] at hle
  exact lt_of_lt_of_le hdj hle

/-! ### `lookupBin`, `simCoverage`, and `simAtomProb` recovery -/

lemma lookupBin_eq_of_Ioc (bins : List LevelBin) {prev u : ℚ} {w : ℝ}
    (hw1 : (prev : ℝ) < w) (hw2 : w ≤ (u : ℝ))
    (hgap : ∀ b ∈ bins, ¬ (prev < b.upper ∧ b.upper < u)) :
    lookupBin w bins = lookupBin (u : ℝ) bins := by
  induction bins with
  | nil => rfl
  | cons b rest ih =>
    simp only [lookupBin]
    by_cases hwb : w ≤ (b.upper : ℝ)
    · have hpb : prev < b.upper := by
        exact_mod_cast lt_of_lt_of_le hw1 hwb
      have hub : u ≤ b.upper := by
        by_contra hlt
        exact hgap b (by simp) ⟨hpb, lt_of_not_ge hlt⟩
      have hubR : (u : ℝ) ≤ (b.upper : ℝ) := by exact_mod_cast hub
      simp [hwb, hubR]
    · have hubR : ¬ (u : ℝ) ≤ (b.upper : ℝ) := fun h => hwb (hw2.trans h)
      simp only [hwb, hubR, ↓reduceIte]
      exact ih fun b' hb' => hgap b' (List.mem_cons_of_mem _ hb')

lemma lookupBin_eq_none_iff (bins : List LevelBin) (w : ℝ) :
    lookupBin w bins = none ↔ ∀ b ∈ bins, (b.upper : ℝ) < w := by
  induction bins with
  | nil => simp [lookupBin]
  | cons b rest ih =>
    simp only [lookupBin, List.mem_cons, forall_eq_or_imp]
    by_cases hwb : w ≤ (b.upper : ℝ)
    · simp [hwb, not_lt_of_ge hwb]
    · simp [hwb, lt_of_not_ge hwb, ih]

lemma lookupBin_eq_some_self {bins : List LevelBin}
    (hsort : (bins.map LevelBin.upper).Pairwise (· < ·)) {b : LevelBin} (hb : b ∈ bins) :
    lookupBin (b.upper : ℝ) bins = some b := by
  induction bins with
  | nil => cases hb
  | cons b' rest ih =>
    simp only [List.map_cons, List.pairwise_cons] at hsort
    rcases List.mem_cons.mp hb with rfl | hmem
    · simp [lookupBin]
    · have hlt : b'.upper < b.upper := hsort.1 b.upper (List.mem_map_of_mem hmem)
      have hnot : ¬ (b.upper : ℝ) ≤ (b'.upper : ℝ) := not_le.mpr (by exact_mod_cast hlt)
      simp [lookupBin, hnot, ih hsort.2 hmem]

lemma lookupBin_eq_some_spec {bins : List LevelBin}
    (hsort : (bins.map LevelBin.upper).Pairwise (· < ·)) {w : ℝ} {b : LevelBin}
    (h : lookupBin w bins = some b) :
    b ∈ bins ∧ w ≤ (b.upper : ℝ) ∧ ∀ b' ∈ bins, b'.upper < b.upper → (b'.upper : ℝ) < w := by
  induction bins with
  | nil => simp [lookupBin] at h
  | cons b₀ rest ih =>
    simp only [List.map_cons, List.pairwise_cons] at hsort
    simp only [lookupBin] at h
    by_cases hw : w ≤ (b₀.upper : ℝ)
    · simp only [hw, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨by simp, hw, fun b' hb' hlt => ?_⟩
      rcases List.mem_cons.mp hb' with rfl | hmem
      · exact absurd hlt (lt_irrefl _)
      · exact absurd (hsort.1 b'.upper (List.mem_map_of_mem hmem)) (not_lt.mpr hlt.le)
    · simp only [hw, ↓reduceIte] at h
      obtain ⟨hmem, hwb, hprev⟩ := ih hsort.2 h
      refine ⟨List.mem_cons_of_mem _ hmem, hwb, fun b' hb' hlt => ?_⟩
      rcases List.mem_cons.mp hb' with rfl | hmem'
      · exact lt_of_not_ge hw
      · exact hprev b' hmem' hlt

lemma simCoverage_eq_bin_v {n : ℕ} (st : SimState n) (i : Option (Fin n))
    (hpos : ∀ b ∈ (st.vertex i).bins, 0 < b.upper)
    (hsort : ((st.vertex i).bins.map LevelBin.upper).Pairwise (· < ·))
    {b : LevelBin} (hb : b ∈ (st.vertex i).bins) :
    simCoverage st i (b.upper : ℝ) = b.v := by
  have hbpos : (0 : ℝ) < (b.upper : ℝ) := by exact_mod_cast hpos b hb
  simp [simCoverage, not_le.mpr hbpos, lookupBin_eq_some_self hsort hb]

lemma simCoverage_eq_measureReal_all {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (R : Ω → ℝ)
    (st : SimState n) (i : Option (Fin n))
    (hpos : ∀ b ∈ (st.vertex i).bins, 0 < b.upper)
    (hsort : ((st.vertex i).bins.map LevelBin.upper).Pairwise (· < ·))
    (hsupp : ∀ ω, ∃ q ∈ (0 : ℚ) :: (st.vertex i).bins.map LevelBin.upper, R ω = (q : ℝ))
    (hcuts : ∀ u ∈ (st.vertex i).bins.map LevelBin.upper,
      (simCoverage st i (u : ℝ) : ℝ) = ν.real {ω | (u : ℝ) ≤ R ω})
    (w : ℝ) :
    (simCoverage st i w : ℝ) = ν.real {ω | w ≤ R ω} := by
  by_cases hw : w ≤ 0
  · have huniv : {ω : Ω | w ≤ R ω} = Set.univ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      obtain ⟨q, hq, hRq⟩ := hsupp ω
      rw [hRq]
      rcases List.mem_cons.mp hq with rfl | hqm
      · simpa using hw
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hqm
        have : (0 : ℝ) < (b.upper : ℝ) := by exact_mod_cast hpos b hb
        linarith
    simp [simCoverage, hw, huniv, probReal_univ]
  · have hwpos : 0 < w := lt_of_not_ge hw
    cases hlu : lookupBin w (st.vertex i).bins with
    | none =>
      have hall := (lookupBin_eq_none_iff _ w).mp hlu
      have hempty : {ω : Ω | w ≤ R ω} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
        obtain ⟨q, hq, hRq⟩ := hsupp ω
        rw [hRq]
        rcases List.mem_cons.mp hq with rfl | hqm
        · simpa using hwpos
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hqm
          exact hall b hb
      simp [simCoverage, hw, hlu, hempty]
    | some b =>
      obtain ⟨hb, hwb, hprev⟩ := lookupBin_eq_some_spec hsort hlu
      have hset : {ω : Ω | w ≤ R ω} = {ω : Ω | (b.upper : ℝ) ≤ R ω} := by
        ext ω
        simp only [Set.mem_setOf_eq]
        constructor
        · intro hle
          obtain ⟨q, hq, hRq⟩ := hsupp ω
          rw [hRq] at hle ⊢
          rcases List.mem_cons.mp hq with rfl | hqm
          · simp only [Rat.cast_zero] at hle; linarith
          · obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hqm
            by_contra hlt
            have hltQ : b'.upper < b.upper := by exact_mod_cast lt_of_not_ge hlt
            exact not_lt_of_ge hle (hprev b' hb' hltQ)
        · intro hle; exact hwb.trans hle
      have hsc : simCoverage st i w = simCoverage st i (b.upper : ℝ) := by
        rw [simCoverage_eq_bin_v st i hpos hsort hb]
        simp [simCoverage, hw, hlu]
      rw [hsc, hset, hcuts b.upper (List.mem_map_of_mem hb)]

private lemma atomsAux_fst_ge (curU curV : ℚ) (bins : List LevelBin)
    (hsort : (curU :: bins.map LevelBin.upper).Pairwise (· < ·)) :
    ∀ ap ∈ atomsAux curU curV bins, curU ≤ ap.1 := by
  induction bins generalizing curU curV with
  | nil =>
    intro ap hap
    simp only [atomsAux, List.mem_singleton] at hap
    simp [hap]
  | cons b rest ih =>
    simp only [List.map_cons, List.pairwise_cons] at hsort
    intro ap hap
    simp only [atomsAux, List.mem_cons] at hap
    rcases hap with rfl | hmem
    · exact le_rfl
    · have hlt : curU < b.upper := hsort.1 b.upper (by simp)
      have hsort' : (b.upper :: rest.map LevelBin.upper).Pairwise (· < ·) :=
        List.pairwise_cons.mpr hsort.2
      exact hlt.le.trans (ih b.upper b.v hsort' ap hmem)

private lemma atomsAux_filter_eq_measureReal {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {R : Ω → ℝ} (hR : Measurable R)
    (curU curV : ℚ) (bins : List LevelBin)
    (hsort : (curU :: bins.map LevelBin.upper).Pairwise (· < ·))
    (hcur : (curV : ℝ) = ν.real {ω | (curU : ℝ) ≤ R ω})
    (hbins : ∀ b ∈ bins, (b.v : ℝ) = ν.real {ω | (b.upper : ℝ) ≤ R ω})
    (hsupp : ∀ ω, (curU : ℝ) ≤ R ω →
      ∃ q ∈ curU :: bins.map LevelBin.upper, R ω = (q : ℝ))
    {u : ℝ} (hu : (curU : ℝ) ≤ u) :
    open Classical in
    ((((atomsAux curU curV bins).filter fun ap => (ap.1 : ℝ) = u).map Prod.snd).sum : ℝ) =
      ν.real {ω | R ω = u} := by
  classical
  induction bins generalizing curU curV with
  | nil =>
    simp only [atomsAux, List.filter_cons, List.filter_nil]
    by_cases heq : (curU : ℝ) = u
    · subst heq
      simp only [decide_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, hcur]
      congr 1
      ext ω
      simp only [Set.mem_setOf_eq]
      constructor
      · intro hle
        obtain ⟨q, hq, hRq⟩ := hsupp ω hle
        simp only [List.map_nil, List.mem_singleton] at hq
        rw [hRq, hq]
      · intro h; exact h.symm.le
    · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_nil,
        List.sum_nil, Rat.cast_zero]
      have hempty : {ω : Ω | R ω = u} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hRu
        obtain ⟨q, hq, hRq⟩ := hsupp ω (hRu ▸ hu)
        simp only [List.map_nil, List.mem_singleton] at hq
        exact heq (by rw [← hq, ← hRq, hRu])
      simp [hempty]
  | cons b rest ih =>
    have hsort_cons := List.pairwise_cons.mp (by simpa using hsort :
      (curU :: b.upper :: rest.map LevelBin.upper).Pairwise (· < ·))
    have hlt : curU < b.upper := hsort_cons.1 b.upper (by simp)
    have hltR : (curU : ℝ) < (b.upper : ℝ) := by exact_mod_cast hlt
    have hsort' : (b.upper :: rest.map LevelBin.upper).Pairwise (· < ·) := hsort_cons.2
    have htail_empty : ∀ x : ℝ, x < (b.upper : ℝ) →
        (atomsAux b.upper b.v rest).filter (fun ap => decide ((ap.1 : ℝ) = x)) = [] := by
      intro x hx
      rw [List.filter_eq_nil_iff]
      intro ap hap
      have hge : (b.upper : ℝ) ≤ (ap.1 : ℝ) := by
        exact_mod_cast atomsAux_fst_ge b.upper b.v rest hsort' ap hap
      simp only [decide_eq_true_eq]
      linarith
    simp only [atomsAux, List.filter_cons]
    by_cases heq : (curU : ℝ) = u
    · subst heq
      rw [htail_empty (curU : ℝ) hltR]
      simp only [decide_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Rat.cast_sub, hcur, hbins b (by simp)]
      have hpart : {ω : Ω | (curU : ℝ) ≤ R ω} =
          {ω : Ω | R ω = (curU : ℝ)} ∪ {ω : Ω | (b.upper : ℝ) ≤ R ω} := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_union]
        constructor
        · intro hle
          obtain ⟨q, hq, hRq⟩ := hsupp ω hle
          simp only [List.map_cons, List.mem_cons] at hq
          rcases hq with rfl | rfl | hqm
          · exact Or.inl hRq
          · exact Or.inr hRq.symm.le
          · have hbq : b.upper < q := (List.pairwise_cons.mp hsort').1 q hqm
            exact Or.inr (hRq ▸ (by exact_mod_cast hbq.le))
        · rintro (h | h)
          · exact h.symm.le
          · exact hltR.le.trans h
      have hdisj : Disjoint {ω : Ω | R ω = (curU : ℝ)} {ω : Ω | (b.upper : ℝ) ≤ R ω} := by
        rw [Set.disjoint_left]; intro ω h1 h2
        simp only [Set.mem_setOf_eq] at h1 h2; linarith
      have hadd := measureReal_union (μ := ν) hdisj (hR measurableSet_Ici)
        (measure_ne_top _ _) (measure_ne_top _ _)
      rw [← hpart] at hadd
      linarith
    · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hub : u < (b.upper : ℝ)
      · rw [htail_empty u hub]
        simp only [List.map_nil, List.sum_nil, Rat.cast_zero]
        have hempty : {ω : Ω | R ω = u} = ∅ := by
          ext ω
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          intro hRu
          obtain ⟨q, hq, hRq⟩ := hsupp ω (hRu ▸ hu)
          simp only [List.map_cons, List.mem_cons] at hq
          rcases hq with rfl | rfl | hqm
          · exact heq (hRq.symm.trans hRu)
          · linarith
          · have hbq : (b.upper : ℝ) < (q : ℝ) := by
              exact_mod_cast (List.pairwise_cons.mp hsort').1 q hqm
            linarith
        simp [hempty]
      · refine ih b.upper b.v hsort' (hbins b (by simp))
          (fun b' hb' => hbins b' (List.mem_cons_of_mem _ hb')) ?_ (not_lt.mp hub)
        intro ω hω
        obtain ⟨q, hq, hRq⟩ := hsupp ω (hltR.le.trans hω)
        simp only [List.map_cons, List.mem_cons] at hq
        rcases hq with rfl | hrest
        · linarith
        · exact ⟨q, by simpa using hrest, hRq⟩

lemma simAtomProb_eq_measureReal_all {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {R : Ω → ℝ} (hR : Measurable R)
    (st : SimState n) (i : Option (Fin n))
    (hpos : ∀ b ∈ (st.vertex i).bins, 0 < b.upper)
    (hsort : ((st.vertex i).bins.map LevelBin.upper).Pairwise (· < ·))
    (hsupp : ∀ ω, ∃ q ∈ (0 : ℚ) :: (st.vertex i).bins.map LevelBin.upper, R ω = (q : ℝ))
    (hcov : ∀ w : ℝ, (simCoverage st i w : ℝ) = ν.real {ω | w ≤ R ω})
    (u : ℝ) :
    (simAtomProb st i u : ℝ) = ν.real {ω | R ω = u} := by
  classical
  have hsort0 : ((0 : ℚ) :: (st.vertex i).bins.map LevelBin.upper).Pairwise (· < ·) := by
    refine List.pairwise_cons.mpr ⟨fun q hq => ?_, hsort⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    exact hpos b hb
  by_cases hu : 0 ≤ u
  · unfold simAtomProb atomsOfBins
    have hcur : ((1 : ℚ) : ℝ) = ν.real {ω | ((0 : ℚ) : ℝ) ≤ R ω} := by
      have := hcov 0
      simpa [simCoverage] using this
    have hbins : ∀ b ∈ (st.vertex i).bins,
        (b.v : ℝ) = ν.real {ω | (b.upper : ℝ) ≤ R ω} := by
      intro b hb
      rw [← simCoverage_eq_bin_v st i hpos hsort hb, hcov]
    convert atomsAux_filter_eq_measureReal ν hR 0 1 (st.vertex i).bins hsort0 hcur hbins
      (fun ω _ => hsupp ω) (by simpa using hu) using 1
  · have hult : u < 0 := lt_of_not_ge hu
    have hnil : (atomsOfBins (st.vertex i).bins).filter (fun ap => decide ((ap.1 : ℝ) = u)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro ap hap
      have hge : (0 : ℝ) ≤ (ap.1 : ℝ) := by
        exact_mod_cast atomsAux_fst_ge 0 1 (st.vertex i).bins hsort0 ap hap
      simp only [decide_eq_true_eq]
      linarith
    have hempty : {ω : Ω | R ω = u} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hRu
      obtain ⟨q, hq, hRq⟩ := hsupp ω
      rcases List.mem_cons.mp hq with rfl | hqm
      · simp only [Rat.cast_zero] at hRq; linarith
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hqm
        have : (0 : ℝ) < (b.upper : ℝ) := by exact_mod_cast hpos b hb
        linarith
    unfold simAtomProb
    have hfilt : ((atomsOfBins (st.vertex i).bins).filter
        (fun ap => @decide ((ap.1 : ℝ) = u) (Classical.propDecidable _))) = [] := by
      convert hnil
    rw [hfilt]
    simp [hempty]

/-! ### `CostTable.eval` at `(0, 0)` and piecewise-constant integration -/

lemma costTable_eval_zero_zero {T : CostTable} (hT : T.Valid) (τ : Fin 4) (e : Fin 2) :
    T.eval τ e 0 0 = 0 := by
  unfold CostTable.eval exposureInterp
  have hk0 : exposureKnot 0 = 0 := by simp [exposureKnot, exposureKnotsQ]
  simp only [hk0, le_refl, ↓reduceIte]
  unfold CostTable.evalAtKnot meshInterp
  rw [Finset.sum_eq_single 0]
  · simp [hT.1 τ e]
  · intro k _ hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have habs : |(meshN : ℝ) * 0 - (k : ℝ)| = (k : ℝ) := by
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    rw [habs, max_eq_left (by linarith), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by decide : 0 < meshN + 1)) h

lemma integral_Ioi_eq_intervalSumAux (f : ℝ → ℝ) (prev : ℚ) (cuts : List ℚ)
    (hsort : (prev :: cuts).Pairwise (· < ·))
    (htail : ∀ w : ℝ, (prev : ℝ) < w → (∀ u ∈ cuts, (u : ℝ) < w) → f w = 0)
    (hconst : ∀ a b : ℚ, a ∈ prev :: cuts → b ∈ cuts → a < b →
      (∀ c ∈ cuts, ¬ (a < c ∧ c < b)) →
      ∀ w ∈ Set.Ioc (a : ℝ) (b : ℝ), f w = f (b : ℝ)) :
    IntegrableOn f (Set.Ioi (prev : ℝ)) volume ∧
      ∫ w in Set.Ioi (prev : ℝ), f w = intervalSumAux f prev cuts := by
  induction cuts generalizing prev with
  | nil =>
    have hzero : Set.EqOn f (fun _ => (0 : ℝ)) (Set.Ioi (prev : ℝ)) :=
      fun w hw => htail w hw (by simp)
    refine ⟨integrableOn_zero.congr_fun hzero.symm measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero]
    rfl
  | cons u rest ih =>
    have hsc := List.pairwise_cons.mp hsort
    have hpu : prev < u := hsc.1 u (by simp)
    have hpuR : (prev : ℝ) < (u : ℝ) := by exact_mod_cast hpu
    have hsort' : (u :: rest).Pairwise (· < ·) := hsc.2
    have htail' : ∀ w : ℝ, (u : ℝ) < w → (∀ c ∈ rest, (c : ℝ) < w) → f w = 0 := by
      intro w huw hall
      refine htail w (hpuR.trans huw) fun c hc => ?_
      rcases List.mem_cons.mp hc with rfl | hcr
      · exact huw
      · exact hall c hcr
    have hconst' : ∀ a b : ℚ, a ∈ u :: rest → b ∈ rest → a < b →
        (∀ c ∈ rest, ¬ (a < c ∧ c < b)) →
        ∀ w ∈ Set.Ioc (a : ℝ) (b : ℝ), f w = f (b : ℝ) := by
      intro a b ha hb hab hgap
      refine hconst a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) hab ?_
      intro c hc ⟨hac, hcb⟩
      rcases List.mem_cons.mp hc with rfl | hcr
      · rcases List.mem_cons.mp ha with rfl | har
        · exact lt_irrefl _ hac
        · exact not_lt_of_ge ((List.pairwise_cons.mp hsort').1 a har).le hac
      · exact hgap c hcr ⟨hac, hcb⟩
    obtain ⟨hint_rest, hval_rest⟩ := ih u hsort' htail' hconst'
    have heq_Ioc : Set.EqOn f (fun _ => f (u : ℝ)) (Set.Ioc (prev : ℝ) (u : ℝ)) := by
      refine hconst prev u (by simp) (by simp) hpu ?_
      intro c hc ⟨_, hcu⟩
      rcases List.mem_cons.mp hc with rfl | hcr
      · exact lt_irrefl _ hcu
      · exact not_lt_of_ge ((List.pairwise_cons.mp hsort').1 c hcr).le hcu
    have hIoc_fin : volume (Set.Ioc (prev : ℝ) (u : ℝ)) ≠ ⊤ := by
      simp [Real.volume_Ioc]
    have hint_Ioc : IntegrableOn f (Set.Ioc (prev : ℝ) (u : ℝ)) volume :=
      (integrableOn_const (hs := hIoc_fin)).congr_fun heq_Ioc.symm measurableSet_Ioc
    have hunion : Set.Ioc (prev : ℝ) (u : ℝ) ∪ Set.Ioi (u : ℝ) = Set.Ioi (prev : ℝ) :=
      Set.Ioc_union_Ioi_eq_Ioi hpuR.le
    have hdisj : Disjoint (Set.Ioc (prev : ℝ) (u : ℝ)) (Set.Ioi (u : ℝ)) :=
      Set.Ioc_disjoint_Ioi_same
    rw [← hunion]
    refine ⟨hint_Ioc.union hint_rest, ?_⟩
    rw [setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_rest,
      setIntegral_congr_fun measurableSet_Ioc heq_Ioc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le hpuR.le, hval_rest]
    rfl

end UL.Proof_clm_e_trajectory_Race2.P4Aux
