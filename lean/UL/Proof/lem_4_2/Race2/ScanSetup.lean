import Mathlib
import UL.Def.alg_1
import UL.Stmt.lem_4_2
import UL.Stmt.clm_4_1
import UL.Proof.lem_4_2.Race2.Measure
import UL.Proof.lem_4_2.Race2.History

set_option autoImplicit false

namespace UL
namespace Proof_lem_4_2_Race2

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal unitInterval ProbabilityTheory

lemma indep_mono {Ω : Type*} {m₀ m₁ m₂ m₃ m₄ : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} (h : @Indep Ω m₁ m₂ m₀ μ) (h1 : m₃ ≤ m₁) (h2 : m₄ ≤ m₂) :
    @Indep Ω m₃ m₄ m₀ μ :=
  fun s t hs ht => h s t (h1 s hs) (h2 t ht)

lemma prod_univ_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) (μ₂ : Measure β) [IsProbabilityMeasure μ₂] (s : Set α) :
    (μ₁.prod μ₂) (s ×ˢ Set.univ) = μ₁ s := by
  rw [Measure.prod_prod, measure_univ, mul_one]

lemma prod_cond_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) [IsFiniteMeasure μ₁] (μ₂ : Measure β) [IsProbabilityMeasure μ₂]
    {S : Set α} (hS : MeasurableSet S) :
    ProbabilityTheory.cond (μ₁.prod μ₂) (S ×ˢ Set.univ) =
      (ProbabilityTheory.cond μ₁ S).prod μ₂ := by
  refine (Measure.prod_eq (fun s t _ _ => ?_)).symm
  rw [ProbabilityTheory.cond_apply (hS.prod MeasurableSet.univ),
      ProbabilityTheory.cond_apply hS, Set.prod_inter_prod, Set.univ_inter,
      Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, mul_assoc]

lemma prod_keyMeasure_map_fst_eval {α V : Type*} [MeasurableSpace α] [Fintype V]
    (ν : Measure α) [IsProbabilityMeasure ν] (j : V) :
    (ν.prod ((keyMeasure V).prod (keyMeasure V))).map (fun p => p.2.1 j) =
      uniformUnitMeasure := by
  haveI : IsProbabilityMeasure (keyMeasure V) := keyMeasure_isProbability V
  have hcomp : (fun p : α × ((V → ℝ) × (V → ℝ)) => p.2.1 j) =
      (fun x : V → ℝ => x j) ∘ (Prod.fst ∘ Prod.snd) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply j) (measurable_fst.comp measurable_snd),
      ← Measure.map_map measurable_fst measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul,
      keyMeasure_eval_map]

lemma prod_keyMeasure_map_snd_eval {α V : Type*} [MeasurableSpace α] [Fintype V]
    (ν : Measure α) [IsProbabilityMeasure ν] (j : V) :
    (ν.prod ((keyMeasure V).prod (keyMeasure V))).map (fun p => p.2.2 j) =
      uniformUnitMeasure := by
  haveI : IsProbabilityMeasure (keyMeasure V) := keyMeasure_isProbability V
  have hcomp : (fun p : α × ((V → ℝ) × (V → ℝ)) => p.2.2 j) =
      (fun y : V → ℝ => y j) ∘ (Prod.snd ∘ Prod.snd) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply j) (measurable_snd.comp measurable_snd),
      ← Measure.map_map measurable_snd measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul,
      keyMeasure_eval_map]

noncomputable section ScanSetup

attribute [local instance] SelectionState.instMeasurableSpace SelectionState.isProbabilityMeasure

variable {n : ℕ} (st : SelectionState n) (hinv : StateInvariant st)
  (a : Arrival n) (act : SelectionAction n) (π : PermanentOrder (Option (Fin n)))

/-- The slice of `st'.Ω` where the permanent order is `π`. -/
def sliceSet : Set (alg1Step st a act).Ω :=
  {p | st.order p.1 = π}

include hinv in
lemma sliceSet_measurable :
    @MeasurableSet (alg1Step st a act).Ω (alg1Step st a act).instMeasurableSpace
      (sliceSet st a act π) := by
  letI := st.instMeasurableSpace
  exact (hinv.meas_order.comp measurable_fst) (measurableSet_singleton π)

lemma sliceSet_eq_prod :
    sliceSet st a act π = {ω : st.Ω | st.order ω = π} ×ˢ Set.univ := by
  ext ⟨ω, x⟩
  change st.order ω = π ↔ st.order ω = π ∧ True
  simp only [and_true]

noncomputable def condStateMeasure : Measure st.Ω :=
  @ProbabilityTheory.cond st.Ω st.instMeasurableSpace st.μ {ω | st.order ω = π}

noncomputable def sliceMeasure : Measure (alg1Step st a act).Ω :=
  @ProbabilityTheory.cond (alg1Step st a act).Ω (alg1Step st a act).instMeasurableSpace
    (alg1Step st a act).μ (sliceSet st a act π)

include hinv in
lemma sliceMeasure_eq_prod :
    sliceMeasure st a act π =
      (condStateMeasure st π).prod ((keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))) := by
  haveI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) :=
    keyMeasure_isProbability (Option (Fin n))
  unfold sliceMeasure condStateMeasure
  rw [sliceSet_eq_prod]
  exact prod_cond_left st.μ ((keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n))))
    (hinv.meas_order (measurableSet_singleton π))

include hinv in
lemma sliceMeasure_isProbability (hπ_pos : st.μ {ω | st.order ω = π} ≠ 0) :
    @IsProbabilityMeasure (alg1Step st a act).Ω (alg1Step st a act).instMeasurableSpace
      (sliceMeasure st a act π) := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  letI := (alg1Step st a act).instMeasurableSpace
  letI := (alg1Step st a act).isProbabilityMeasure
  letI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) :=
    keyMeasure_isProbability (Option (Fin n))
  have h_meas_A : (alg1Step st a act).μ (sliceSet st a act π) ≠ 0 := by
    change (st.μ.prod ((keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))))
      (sliceSet st a act π) ≠ 0
    rw [sliceSet_eq_prod, Measure.prod_prod, measure_univ, mul_one]
    exact hπ_pos
  exact ProbabilityTheory.cond_isProbabilityMeasure h_meas_A

include hinv in
lemma ae_sliceSet_mem_sliceMeasure :
    ∀ᵐ p ∂(sliceMeasure st a act π), p ∈ sliceSet st a act π := by
  letI := (alg1Step st a act).instMeasurableSpace
  exact ProbabilityTheory.ae_cond_mem (sliceSet_measurable st hinv a act π)

/-! ### Scan indexing and prefix sums -/

def scanLen (n : ℕ) : ℕ := Fintype.card (Option (Fin n))

def scanVert (π : PermanentOrder (Option (Fin n))) (k : Fin (scanLen n)) : Option (Fin n) :=
  π.rank.symm k

lemma scanOrder_eq_ofFn (π : PermanentOrder (Option (Fin n))) :
    π.scanOrder = List.ofFn (scanVert π) := rfl

lemma scanVert_rank (π : PermanentOrder (Option (Fin n))) (j : Option (Fin n)) :
    scanVert π (π.rank j) = j :=
  π.rank.symm_apply_apply j

lemma rank_scanVert (π : PermanentOrder (Option (Fin n))) (k : Fin (scanLen n)) :
    π.rank (scanVert π k) = k :=
  π.rank.apply_symm_apply k

def prefixMass (act : SelectionAction n) (π : PermanentOrder (Option (Fin n))) (m : ℕ) : ℝ :=
  ∑ k : Fin (scanLen n), if (k : ℕ) < m then act.d (scanVert π k) else 0

lemma prefixMass_zero (act : SelectionAction n) (π : PermanentOrder (Option (Fin n))) :
    prefixMass act π 0 = 0 := by
  simp [prefixMass]

lemma prefixMass_succ (act : SelectionAction n) (π : PermanentOrder (Option (Fin n)))
    {m : ℕ} (hm : m < scanLen n) :
    prefixMass act π (m + 1) = prefixMass act π m + act.d (scanVert π ⟨m, hm⟩) := by
  unfold prefixMass
  have heq : ∀ k : Fin (scanLen n),
      (if (k : ℕ) < m + 1 then act.d (scanVert π k) else 0) =
      (if (k : ℕ) < m then act.d (scanVert π k) else 0) +
      (if k = ⟨m, hm⟩ then act.d (scanVert π ⟨m, hm⟩) else 0) := by
    intro k
    by_cases hkm : (k : ℕ) < m
    · have hne : k ≠ ⟨m, hm⟩ := fun h => by subst h; exact Nat.lt_irrefl m hkm
      have hlt1 : (k : ℕ) < m + 1 := Nat.lt_succ_of_lt hkm
      simp [hkm, hlt1, hne]
    · by_cases hkeq : k = ⟨m, hm⟩
      · subst hkeq; simp
      · have hnot : ¬ ((k : ℕ) < m + 1) := by
          intro hlt
          have hkval : (k : ℕ) = m := by omega
          exact hkeq (Fin.ext hkval)
        simp [hkm, hkeq, hnot]
  simp_rw [heq]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma prefixMass_scanLen (act : SelectionAction n) (π : PermanentOrder (Option (Fin n))) :
    prefixMass act π (scanLen n) = 1 := by
  unfold prefixMass
  have h1 : ∀ k : Fin (scanLen n),
      (if (k : ℕ) < scanLen n then act.d (scanVert π k) else 0) = act.d (scanVert π k) :=
    fun k => if_pos k.isLt
  simp_rw [h1]
  have hbij : (∑ k : Fin (scanLen n), act.d (scanVert π k)) = ∑ j : Option (Fin n), act.d j :=
    Fintype.sum_equiv π.rank.symm _ act.d (fun _ => rfl)
  rw [hbij]
  exact act.d_mem_simplex.2

lemma prefixMass_eq_alg1PredMass (act : SelectionAction n) (π : PermanentOrder (Option (Fin n)))
    (k : Fin (scanLen n)) :
    prefixMass act π k = alg1PredMass act.d π (scanVert π k) := by
  unfold prefixMass alg1PredMass
  refine Fintype.sum_equiv π.rank.symm _ _ (fun k' => ?_)
  -- Wait: `Fintype.sum_equiv e f g h` sums `f` over domain and `g` over codomain
  change (if (k' : ℕ) < (k : ℕ) then act.d (scanVert π k') else 0) =
    if π.rank (scanVert π k') < π.rank (scanVert π k) then act.d (scanVert π k') else 0
  rw [rank_scanVert, rank_scanVert]
  rfl

lemma prefixMass_nonneg (act : SelectionAction n) (π : PermanentOrder (Option (Fin n))) (m : ℕ) :
    0 ≤ prefixMass act π m := by
  unfold prefixMass
  refine Finset.sum_nonneg (fun k _ => ?_)
  split_ifs
  · exact act.d_mem_simplex.1 (scanVert π k)
  · exact le_rfl

lemma prefixMass_le_one (act : SelectionAction n) (π : PermanentOrder (Option (Fin n))) (m : ℕ) :
    prefixMass act π m ≤ 1 := by
  calc prefixMass act π m
      ≤ prefixMass act π (scanLen n) := by
        unfold prefixMass
        refine Finset.sum_le_sum (fun k _ => ?_)
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd k.isLt h2
        · exact act.d_mem_simplex.1 (scanVert π k)
        · exact le_rfl
    _ = 1 := prefixMass_scanLen act π

/-! ### Slice-projected random variables and σ-algebras -/

def recOn (j : Option (Fin n)) (p : (alg1Step st a act).Ω) : Option (VertexRecord n) :=
  if st.order p.1 = π then some (st.record p.1 j) else none

def valOn (j : Option (Fin n)) (p : (alg1Step st a act).Ω) : ℝ :=
  if st.order p.1 = π then st.value p.1 j else 0

noncomputable def U_on (j : Option (Fin n)) (p : (alg1Step st a act).Ω) : ℝ :=
  if st.order p.1 = π then st.condQuantile j p.1 (p.2.1 j) else 0

noncomputable def χ_on (j : Option (Fin n)) (p : (alg1Step st a act).Ω) : Bool :=
  open Classical in
  if (recOn st a act π j p).isSome then
    if 0 < act.d j then
      if p.2.2 j < deriv (act.Z j π) (U_on st a act π j p) / (alg1PredMass act.d π j + act.d j)
      then true else false
    else false
  else false

noncomputable def W_on (m : ℕ) (p : (alg1Step st a act).Ω) : Option (Option (Fin n)) :=
  ((List.ofFn (scanVert π)).take m).foldl
    (fun cur j => if χ_on st a act π j p then some j else cur) none

def Surv_on (k m : ℕ) : Set (alg1Step st a act).Ω :=
  {p | ∀ r : Fin (scanLen n), k ≤ (r : ℕ) → (r : ℕ) < m → χ_on st a act π (scanVert π r) p = false}

def E_on (m : ℕ) : Set (alg1Step st a act).Ω :=
  Surv_on st a act π m (scanLen n)

lemma U_on_eq_on_slice (j : Option (Fin n)) {p : (alg1Step st a act).Ω}
    (hp : p ∈ sliceSet st a act π) :
    U_on st a act π j p = st.condQuantile j p.1 (p.2.1 j) := by
  simp [U_on, show st.order p.1 = π from hp]

lemma χ_on_eq_on_slice (j : Option (Fin n)) {p : (alg1Step st a act).Ω}
    (hp : p ∈ sliceSet st a act π) :
    χ_on st a act π j p = alg1EntryBit st act p.1 p.2.1 p.2.2 j := by
  have hord : st.order p.1 = π := hp
  have hsome : (recOn st a act π j p).isSome = true := by simp [recOn, hord]
  unfold χ_on alg1EntryBit
  simp only [hsome, hord, U_on_eq_on_slice st a act π j hp, ↓reduceIte]

lemma W_on_scanLen_eq_on_slice {p : (alg1Step st a act).Ω}
    (hp : p ∈ sliceSet st a act π) :
    W_on st a act π (scanLen n) p = alg1Winner st act p.1 p.2.1 p.2.2 := by
  unfold W_on alg1Winner
  have hord : st.order p.1 = π := hp
  rw [hord, scanOrder_eq_ofFn, List.take_of_length_le (by simp [scanLen])]
  congr 1
  ext cur j
  rw [χ_on_eq_on_slice st a act π j hp]

lemma W_on_succ (m : ℕ) (hm : m < scanLen n) (p : (alg1Step st a act).Ω) :
    W_on st a act π (m + 1) p =
      if χ_on st a act π (scanVert π ⟨m, hm⟩) p then some (scanVert π ⟨m, hm⟩)
      else W_on st a act π m p := by
  unfold W_on
  have hlen : m < (List.ofFn (scanVert π)).length := by simpa [scanLen] using hm
  rw [List.take_succ_eq_append_getElem hlen, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [List.getElem_ofFn]

lemma Surv_on_succ (k m : ℕ) (hm : m < scanLen n) (hkm : k ≤ m) :
    Surv_on st a act π k (m + 1) =
      Surv_on st a act π k m ∩ {p | χ_on st a act π (scanVert π ⟨m, hm⟩) p = false} := by
  ext p
  simp only [Surv_on, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · intro h
    refine ⟨fun r hr1 hr2 => h r hr1 (Nat.lt_succ_of_lt hr2), h ⟨m, hm⟩ hkm (Nat.lt_succ_self m)⟩
  · rintro ⟨h1, h2⟩ r hr1 hr2
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr2) with hlt | heq
    · exact h1 r hr1 hlt
    · have : r = ⟨m, hm⟩ := Fin.ext heq
      subst this; exact h2

lemma E_on_step (m : ℕ) (hm : m < scanLen n) :
    E_on st a act π m =
      {p | χ_on st a act π (scanVert π ⟨m, hm⟩) p = false} ∩ E_on st a act π (m + 1) := by
  ext p
  simp only [E_on, Surv_on, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · intro h
    refine ⟨h ⟨m, hm⟩ le_rfl hm, fun r hr1 hr2 => h r (Nat.le_of_succ_le hr1) hr2⟩
  · rintro ⟨h1, h2⟩ r hr1 hr2
    rcases eq_or_lt_of_le hr1 with heq | hlt
    · have hr : r = ⟨m, hm⟩ := Fin.ext heq.symm
      subst hr; exact h1
    · exact h2 r hlt hr2

lemma E_on_scanLen :
    E_on st a act π (scanLen n) = Set.univ := by
  ext p
  simp only [E_on, Surv_on, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  intro r hr1 hr2
  omega

lemma W_on_eq_of_Surv_on {k m : ℕ} (hkm : k ≤ m) {p : (alg1Step st a act).Ω}
    (hp : p ∈ Surv_on st a act π k m) :
    W_on st a act π m p = W_on st a act π k p := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkm
    rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
      by_cases hm : m < scanLen n
      · rw [W_on_succ st a act π m hm p]
        have hfalse : χ_on st a act π (scanVert π ⟨m, hm⟩) p = false :=
          hp ⟨m, hm⟩ hkm' (Nat.lt_succ_self m)
        rw [hfalse]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hkm' (fun r hr1 hr2 => hp r hr1 (Nat.lt_succ_of_lt hr2))
      · have hlen : (List.ofFn (scanVert π)).length ≤ m := by
          simpa [scanLen] using not_lt.mp hm
        have hstep : W_on st a act π (m + 1) p = W_on st a act π m p := by
          unfold W_on
          rw [List.take_of_length_le (hlen.trans (Nat.le_succ m)), List.take_of_length_le hlen]
        rw [hstep]
        exact ih hkm' (fun r hr1 hr2 => hp r hr1 (Nat.lt_succ_of_lt hr2))

lemma W_on_eq_some_iff {i : Option (Fin n)} {p : (alg1Step st a act).Ω} :
    let k_i : Fin (scanLen n) := π.rank i
    (W_on st a act π (scanLen n) p = some i ↔
      χ_on st a act π i p = true ∧ p ∈ E_on st a act π (k_i + 1)) := by
  intro k_i
  have hk_lt : (k_i : ℕ) < scanLen n := k_i.isLt
  have hv_i : scanVert π ⟨(k_i : ℕ), hk_lt⟩ = i := scanVert_rank π i
  have h_not_before : ∀ m ≤ (k_i : ℕ), ∀ u, W_on st a act π m p = some u →
      (π.rank u : ℕ) < m := by
    intro m hm u hu
    induction m generalizing u with
    | zero => simp [W_on] at hu
    | succ m ih =>
      have hm_lt : m < scanLen n := by omega
      rw [W_on_succ st a act π m hm_lt p] at hu
      by_cases hχ : χ_on st a act π (scanVert π ⟨m, hm_lt⟩) p = true
      · simp only [hχ, ↓reduceIte, Option.some.injEq] at hu
        subst hu
        rw [rank_scanVert]
        exact Nat.lt_succ_self m
      · simp only [hχ, ↓reduceIte] at hu
        exact Nat.lt_succ_of_lt (ih (Nat.le_of_succ_le hm) u hu)
  have h_eq_last : ∀ m, (k_i : ℕ) < m → m ≤ scanLen n →
      (W_on st a act π m p = some i ↔
        χ_on st a act π i p = true ∧ p ∈ Surv_on st a act π (k_i + 1) m) := by
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ m ih =>
      have hm_lt : m < scanLen n := hm2
      rw [W_on_succ st a act π m hm_lt p]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm1) with heq | hgt
      · have hkm : (k_i : ℕ) = m := heq
        have hsurv : Surv_on st a act π (k_i + 1) (m + 1) = Set.univ := by
          ext q; simp only [Surv_on, Set.mem_setOf_eq, Set.mem_univ, iff_true]
          intro r hr1 hr2; omega
        rw [hsurv]
        have hvm : scanVert π ⟨m, hm_lt⟩ = i := by
          have : (⟨m, hm_lt⟩ : Fin (scanLen n)) = k_i := Fin.ext hkm.symm
          rw [this, scanVert_rank]
        rw [hvm]
        by_cases hχ : χ_on st a act π i p = true
        · simp [hχ]
        · have hfalse : χ_on st a act π i p = false := Bool.eq_false_iff.mpr hχ
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
          intro hw
          have := h_not_before m (le_of_eq hkm.symm) i hw
          change (k_i : ℕ) < m at this
          omega
      · have ih' := ih hgt (Nat.le_of_lt hm_lt)
        rw [Surv_on_succ st a act π (k_i + 1) m hm_lt (Nat.succ_le_of_lt hgt)]
        have hne_i : scanVert π ⟨m, hm_lt⟩ ≠ i := by
          intro heq
          have := congrArg π.rank heq
          rw [rank_scanVert] at this
          have := congrArg Fin.val this
          change m = (k_i : ℕ) at this
          omega
        by_cases hχ : χ_on st a act π (scanVert π ⟨m, hm_lt⟩) p = true
        · simp [hχ, hne_i]
        · have hfalse : χ_on st a act π (scanVert π ⟨m, hm_lt⟩) p = false :=
            Bool.eq_false_iff.mpr hχ
          simp [hχ, hfalse, ih']
  exact h_eq_last (scanLen n) hk_lt le_rfl

lemma W_on_eq_some_iff' {i : Option (Fin n)} {p : (alg1Step st a act).Ω} :
    let k_i : Fin (scanLen n) := π.rank i
    (W_on st a act π (scanLen n) p = some i ↔
      χ_on st a act π i p = true ∧ p ∈ E_on st a act π (k_i + 1)) := by
  intro k_i
  have hk_lt : (k_i : ℕ) < scanLen n := k_i.isLt
  have h_not_before : ∀ m ≤ (k_i : ℕ), ∀ u, W_on st a act π m p = some u →
      (π.rank u : ℕ) < m := by
    intro m hm u hu
    induction m generalizing u with
    | zero => simp [W_on] at hu
    | succ m ih =>
      have hm_lt : m < scanLen n := by omega
      rw [W_on_succ st a act π m hm_lt p] at hu
      by_cases hχ : χ_on st a act π (scanVert π ⟨m, hm_lt⟩) p = true
      · simp only [hχ, ↓reduceIte, Option.some.injEq] at hu
        subst hu
        rw [rank_scanVert]
        exact Nat.lt_succ_self m
      · simp only [hχ, ↓reduceIte] at hu
        exact Nat.lt_succ_of_lt (ih (Nat.le_of_succ_le hm) u hu)
  suffices h : ∀ m, (k_i : ℕ) < m → m ≤ scanLen n →
      (W_on st a act π m p = some i ↔
        χ_on st a act π i p = true ∧ p ∈ Surv_on st a act π (k_i + 1) m) from
    h (scanLen n) hk_lt le_rfl
  intro m hm1 hm2
  induction m with
  | zero => omega
  | succ m ih =>
    have hm_lt : m < scanLen n := hm2
    rw [W_on_succ st a act π m hm_lt p]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm1) with heq | hgt
    · have hkm : (k_i : ℕ) = m := heq
      have hsurv : Surv_on st a act π (k_i + 1) (m + 1) = Set.univ := by
        ext q; simp only [Surv_on, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        intro r hr1 hr2; omega
      rw [hsurv]
      have hvm : scanVert π ⟨m, hm_lt⟩ = i := by
        have : (⟨m, hm_lt⟩ : Fin (scanLen n)) = k_i := Fin.ext hkm.symm
        rw [this, scanVert_rank]
      rw [hvm]
      by_cases hχ : χ_on st a act π i p = true
      · simp [hχ]
      · have hfalse : χ_on st a act π i p = false := Bool.eq_false_iff.mpr hχ
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
        intro hw
        have := h_not_before m (le_of_eq hkm.symm) i hw
        change (k_i : ℕ) < m at this
        omega
    · have ih' := ih hgt (Nat.le_of_lt hm_lt)
      rw [Surv_on_succ st a act π (k_i + 1) m hm_lt (Nat.succ_le_of_lt hgt)]
      have hne_i : scanVert π ⟨m, hm_lt⟩ ≠ i := by
        intro heq
        have := congrArg π.rank heq
        rw [rank_scanVert] at this
        have := congrArg Fin.val this
        change m = (k_i : ℕ) at this
        omega
      by_cases hχ : χ_on st a act π (scanVert π ⟨m, hm_lt⟩) p = true
      · simp [hχ, hne_i]
      · have hfalse : χ_on st a act π (scanVert π ⟨m, hm_lt⟩) p = false :=
          Bool.eq_false_iff.mpr hχ
        simp [hχ, hfalse, ih']

lemma earlierWinner_ne_none_iff {i : Option (Fin n)} {p : (alg1Step st a act).Ω} :
    let k_i : Fin (scanLen n) := π.rank i
    (alg1EarlierWinner π (W_on st a act π (scanLen n) p) i ≠ none ↔
      p ∈ E_on st a act π k_i \ E_on st a act π 0) := by
  intro k_i
  have hk_lt : (k_i : ℕ) < scanLen n := k_i.isLt
  have h_char : ∀ m ≤ scanLen n, ∀ u,
      W_on st a act π m p = some u → (π.rank u : ℕ) < m := by
    intro m hm u hu
    induction m generalizing u with
    | zero => simp [W_on] at hu
    | succ m ih =>
      have hm_lt : m < scanLen n := hm
      rw [W_on_succ st a act π m hm_lt p] at hu
      by_cases hχ : χ_on st a act π (scanVert π ⟨m, hm_lt⟩) p = true
      · simp only [hχ, ↓reduceIte, Option.some.injEq] at hu
        subst hu; rw [rank_scanVert]; exact Nat.lt_succ_self m
      · simp only [hχ, ↓reduceIte] at hu
        exact Nat.lt_succ_of_lt (ih (Nat.le_of_succ_le hm) u hu)
  have h_some_iff_not_surv0 : ∀ m ≤ scanLen n,
      (W_on st a act π m p ≠ none ↔ ∃ r : Fin (scanLen n), (r : ℕ) < m ∧ χ_on st a act π (scanVert π r) p = true) := by
    intro m hm
    induction m with
    | zero => simp [W_on]
    | succ m ih =>
      have hm_lt : m < scanLen n := hm
      rw [W_on_succ st a act π m hm_lt p]
      by_cases hχ : χ_on st a act π (scanVert π ⟨m, hm_lt⟩) p = true
      · simp only [hχ, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
        exact ⟨⟨m, hm_lt⟩, Nat.lt_succ_self m, hχ⟩
      · have hfalse : χ_on st a act π (scanVert π ⟨m, hm_lt⟩) p = false :=
          Bool.eq_false_iff.mpr hχ
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        rw [ih (Nat.le_of_lt hm_lt)]
        constructor
        · rintro ⟨r, hr, hrt⟩; exact ⟨r, Nat.lt_succ_of_lt hr, hrt⟩
        · rintro ⟨r, hr, hrt⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | heq
          · exact ⟨r, hlt, hrt⟩
          · have hr_eq : r = ⟨m, hm_lt⟩ := Fin.ext heq
            rw [hr_eq] at hrt
            exact absurd hrt hχ
  constructor
  · intro hne
    unfold alg1EarlierWinner at hne
    rcases hW : W_on st a act π (scanLen n) p with _ | u
    · simp [hW] at hne
    · rw [hW] at hne
      have hur : π.rank u < π.rank i := by
        by_contra hnot
        simp [hnot] at hne
      have h_no_ge : p ∈ E_on st a act π k_i := by
        by_contra hnot
        simp only [E_on, Surv_on, Set.mem_setOf_eq, not_forall, Bool.not_eq_false] at hnot
        rcases hnot with ⟨r, hr1, hr2, hrt⟩
        -- `r` has `(k_i : ℕ) ≤ r` and `χ_on (scanVert r) = true`, so `W_on N p` has rank ≥ r ≥ k_i!
        have h_last_ge : ∀ m, (r : ℕ) < m → m ≤ scanLen n →
            ∃ u', W_on st a act π m p = some u' ∧ (r : ℕ) ≤ (π.rank u' : ℕ) := by
          intro m hrm hmle
          induction m with
          | zero => omega
          | succ m ih =>
            have hm_lt : m < scanLen n := hmle
            rw [W_on_succ st a act π m hm_lt p]
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrm) with heq | hgt
            · have hr_eq : (⟨m, hm_lt⟩ : Fin (scanLen n)) = r := Fin.ext heq.symm
              rw [hr_eq, hrt]
              exact ⟨scanVert π r, rfl, by rw [rank_scanVert]⟩
            · rcases ih hgt (Nat.le_of_lt hm_lt) with ⟨u', hu', hru'⟩
              by_cases hχm : χ_on st a act π (scanVert π ⟨m, hm_lt⟩) p = true
              · exact ⟨scanVert π ⟨m, hm_lt⟩, by simp [hχm], by rw [rank_scanVert]; exact hgt.le⟩
              · exact ⟨u', by simp [hχm, hu'], hru'⟩
        rcases h_last_ge (scanLen n) r.isLt le_rfl with ⟨u', hu', hru'⟩
        rw [hW] at hu'
        cases hu'
        have : (k_i : ℕ) ≤ (π.rank u : ℕ) := hr1.trans hru'
        exact absurd hur (not_lt_of_ge this)
      have h_not_e0 : p ∉ E_on st a act π 0 := by
        intro h0
        have hW0 : W_on st a act π (scanLen n) p = none := by
          rw [W_on_eq_of_Surv_on st a act π (Nat.zero_le _) h0]
          simp [W_on]
        rw [hW0] at hW
        cases hW
      exact ⟨h_no_ge, h_not_e0⟩
  · rintro ⟨h_ek, h_ne0⟩
    have hW_eq : W_on st a act π (scanLen n) p = W_on st a act π k_i p :=
      W_on_eq_of_Surv_on st a act π hk_lt.le h_ek
    have h_some_ki : W_on st a act π k_i p ≠ none := by
      rw [h_some_iff_not_surv0 k_i hk_lt.le]
      by_contra hnot
      push_neg at hnot
      apply h_ne0
      intro r _ hr2
      rcases lt_or_ge (r : ℕ) (k_i : ℕ) with hlt | hge
      · exact Bool.eq_false_iff.mpr (hnot r hlt)
      · exact h_ek r hge hr2
    rw [hW_eq]
    rcases Option.ne_none_iff_exists'.mp h_some_ki with ⟨u, hu⟩
    rw [hu]
    have hur : (π.rank u : ℕ) < (k_i : ℕ) := h_char k_i hk_lt.le u hu
    unfold alg1EarlierWinner
    have hlt : π.rank u < π.rank i := hur
    simp [hlt]

/-! ### Filtration `G` and `F` and independence of `(U_on, ζ)` -/

def m_left : MeasurableSpace (alg1Step st a act).Ω :=
  @MeasurableSpace.comap (alg1Step st a act).Ω st.Ω Prod.fst st.instMeasurableSpace

def m_coord (k : Fin (scanLen n)) : MeasurableSpace (alg1Step st a act).Ω :=
  MeasurableSpace.comap (fun p : (alg1Step st a act).Ω => p.2.1 (scanVert π k)) inferInstance ⊔
  MeasurableSpace.comap (fun p : (alg1Step st a act).Ω => p.2.2 (scanVert π k)) inferInstance

def c_sub (m : ℕ) : MeasurableSpace (alg1Step st a act).Ω :=
  ⨆ (r : Fin (scanLen n)) (_ : (r : ℕ) < m), m_coord st a act π r

def m_recOn (j : Option (Fin n)) : MeasurableSpace (alg1Step st a act).Ω :=
  MeasurableSpace.comap (recOn st a act π j) ⊤

def m_valOn (j : Option (Fin n)) : MeasurableSpace (alg1Step st a act).Ω :=
  MeasurableSpace.comap (valOn st a act π j) inferInstance

def G_fil (m : Fin (scanLen n)) : MeasurableSpace (alg1Step st a act).Ω :=
  m_recOn st a act π (scanVert π m) ⊔ c_sub st a act π m

def F_fil (m : Fin (scanLen n)) : MeasurableSpace (alg1Step st a act).Ω :=
  G_fil st a act π m ⊔ m_valOn st a act π (scanVert π m) ⊔ m_coord st a act π m

def G'_fil (m : ℕ) : MeasurableSpace (alg1Step st a act).Ω :=
  if hm : m < scanLen n then G_fil st a act π ⟨m, hm⟩
  else (alg1Step st a act).instMeasurableSpace

include hinv in
lemma recOn_measurable (j : Option (Fin n)) :
    @Measurable (alg1Step st a act).Ω (Option (VertexRecord n))
      (alg1Step st a act).instMeasurableSpace ⊤ (recOn st a act π j) := by
  letI := st.instMeasurableSpace
  letI : MeasurableSpace (Option (VertexRecord n)) := ⊤
  exact Measurable.ite ((hinv.meas_order.comp measurable_fst) (measurableSet_singleton π))
    (measurable_from_top.comp ((hinv.meas_record j).comp measurable_fst)) measurable_const

include hinv in
lemma valOn_measurable (j : Option (Fin n)) :
    @Measurable (alg1Step st a act).Ω ℝ
      (alg1Step st a act).instMeasurableSpace inferInstance (valOn st a act π j) := by
  letI := st.instMeasurableSpace
  exact Measurable.ite ((hinv.meas_order.comp measurable_fst) (measurableSet_singleton π))
    ((hinv.meas_value j).comp measurable_fst) measurable_const

lemma m_left_le : m_left st a act ≤ (alg1Step st a act).instMeasurableSpace := by
  letI := st.instMeasurableSpace
  exact measurable_fst.comap_le

lemma m_coord_le (k : Fin (scanLen n)) :
    m_coord st a act π k ≤ (alg1Step st a act).instMeasurableSpace := by
  letI := st.instMeasurableSpace
  refine sup_le ?_ ?_
  · exact ((measurable_pi_apply (scanVert π k)).comp (measurable_fst.comp measurable_snd)).comap_le
  · exact ((measurable_pi_apply (scanVert π k)).comp (measurable_snd.comp measurable_snd)).comap_le

lemma c_sub_le (m : ℕ) : c_sub st a act π m ≤ (alg1Step st a act).instMeasurableSpace :=
  iSup₂_le (fun r _ => m_coord_le st a act π r)

include hinv in
lemma m_recOn_le_left (j : Option (Fin n)) :
    m_recOn st a act π j ≤ m_left st a act := by
  letI := st.instMeasurableSpace
  letI : MeasurableSpace (Option (VertexRecord n)) := ⊤
  let g : st.Ω → Option (VertexRecord n) := fun ω => if st.order ω = π then some (st.record ω j) else none
  have hg : @Measurable st.Ω (Option (VertexRecord n)) st.instMeasurableSpace ⊤ g :=
    Measurable.ite (hinv.meas_order (measurableSet_singleton π))
      (measurable_from_top.comp (hinv.meas_record j)) measurable_const
  have hcomp : recOn st a act π j = g ∘ Prod.fst := rfl
  rw [m_recOn, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

include hinv in
lemma m_valOn_le_left (j : Option (Fin n)) :
    m_valOn st a act π j ≤ m_left st a act := by
  letI := st.instMeasurableSpace
  let g : st.Ω → ℝ := fun ω => if st.order ω = π then st.value ω j else 0
  have hg : @Measurable st.Ω ℝ st.instMeasurableSpace inferInstance g :=
    Measurable.ite (hinv.meas_order (measurableSet_singleton π))
      (hinv.meas_value j) measurable_const
  have hcomp : valOn st a act π j = g ∘ Prod.fst := rfl
  rw [m_valOn, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

include hinv in
lemma G_fil_le (m : Fin (scanLen n)) :
    G_fil st a act π m ≤ (alg1Step st a act).instMeasurableSpace :=
  sup_le ((m_recOn_le_left st hinv a act π _).trans (m_left_le st a act)) (c_sub_le st a act π m)

include hinv in
lemma F_fil_le (m : Fin (scanLen n)) :
    F_fil st a act π m ≤ (alg1Step st a act).instMeasurableSpace :=
  sup_le (sup_le (G_fil_le st hinv a act π m)
    ((m_valOn_le_left st hinv a act π _).trans (m_left_le st a act))) (m_coord_le st a act π m)

include hinv in
lemma G'_fil_le (m : ℕ) :
    G'_fil st a act π m ≤ (alg1Step st a act).instMeasurableSpace := by
  unfold G'_fil
  split_ifs with hm
  · exact G_fil_le st hinv a act π ⟨m, hm⟩
  · exact le_rfl

include hinv in
lemma m_recOn_mono {r m : Fin (scanLen n)} (hrm : r < m) :
    m_recOn st a act π (scanVert π r) ≤ m_recOn st a act π (scanVert π m) := by
  rcases (hinv.nested (scanVert π m) (scanVert π r)).1 with ⟨f, hf⟩
  have hpre : π.precedes (scanVert π r) (scanVert π m) := by
    unfold PermanentOrder.precedes
    rw [rank_scanVert, rank_scanVert]
    exact hrm
  let f_opt : Option (VertexRecord n) → Option (VertexRecord n) := Option.map f
  have hcomp : recOn st a act π (scanVert π r) = f_opt ∘ recOn st a act π (scanVert π m) := by
    funext p
    unfold recOn f_opt
    by_cases hp : st.order p.1 = π
    · simp only [hp, ↓reduceIte, Function.comp_apply, Option.map_some]
      congr 1
      exact hf p.1 (hp.symm ▸ hpre)
    · simp [hp]
  rw [m_recOn, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono le_top

include hinv in
lemma m_valOn_le_recOn {r m : Fin (scanLen n)} (hrm : r < m) :
    m_valOn st a act π (scanVert π r) ≤ m_recOn st a act π (scanVert π m) := by
  rcases (hinv.nested (scanVert π m) (scanVert π r)).2 with ⟨g, hg⟩
  have hpre : π.precedes (scanVert π r) (scanVert π m) := by
    unfold PermanentOrder.precedes
    rw [rank_scanVert, rank_scanVert]
    exact hrm
  let g_opt : Option (VertexRecord n) → ℝ := fun o => match o with | none => 0 | some r₀ => g r₀
  have hcomp : valOn st a act π (scanVert π r) = g_opt ∘ recOn st a act π (scanVert π m) := by
    ext p
    unfold valOn recOn g_opt
    by_cases hp : st.order p.1 = π
    · simp only [hp, ↓reduceIte, Function.comp_apply]
      exact hg p.1 (hp.symm ▸ hpre)
    · simp [hp]
  letI : MeasurableSpace (Option (VertexRecord n)) := ⊤
  have hg_meas : @Measurable (Option (VertexRecord n)) ℝ ⊤ inferInstance g_opt := measurable_from_top
  rw [m_valOn, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg_meas.comap_le

lemma c_sub_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : c_sub st a act π m₁ ≤ c_sub st a act π m₂ := by
  refine iSup₂_le (fun r hr => ?_)
  exact le_iSup₂ (f := fun (r : Fin (scanLen n)) (_ : (r : ℕ) < m₂) => m_coord st a act π r) r (lt_of_lt_of_le hr h)

lemma m_coord_le_c_sub {r : Fin (scanLen n)} {m : ℕ} (hrm : (r : ℕ) < m) :
    m_coord st a act π r ≤ c_sub st a act π m :=
  le_iSup₂ (f := fun (r : Fin (scanLen n)) (_ : (r : ℕ) < m) => m_coord st a act π r) r hrm

include hinv in
lemma G_fil_mono {r m : Fin (scanLen n)} (hrm : r ≤ m) :
    G_fil st a act π r ≤ G_fil st a act π m := by
  rcases eq_or_lt_of_le hrm with rfl | hlt
  · exact le_rfl
  · exact sup_le ((m_recOn_mono st hinv a act π hlt).trans le_sup_left)
      ((c_sub_mono st a act π hlt.le).trans le_sup_right)

include hinv in
lemma F_fil_le_G'_fil (m : Fin (scanLen n)) :
    F_fil st a act π m ≤ G'_fil st a act π ((m : ℕ) + 1) := by
  unfold G'_fil
  split_ifs with hm1
  · let m' : Fin (scanLen n) := ⟨(m : ℕ) + 1, hm1⟩
    have hmm' : m < m' := Nat.lt_succ_self (m : ℕ)
    refine sup_le (sup_le ?_ ?_) ?_
    · exact (G_fil_mono st hinv a act π hmm'.le)
    · exact (m_valOn_le_recOn st hinv a act π hmm').trans le_sup_left
    · exact (m_coord_le_c_sub st a act π hmm').trans le_sup_right
  · exact F_fil_le st hinv a act π m

include hinv in
lemma U_on_measurable_left_coord (m : Fin (scanLen n)) :
    @Measurable (alg1Step st a act).Ω ℝ
      (m_left st a act ⊔ m_coord st a act π m) inferInstance
      (U_on st a act π (scanVert π m)) := by
  letI := m_left st a act ⊔ m_coord st a act π m
  letI := st.instMeasurableSpace
  letI : MeasurableSpace (Option (VertexRecord n)) := ⊤
  haveI : MeasurableSingletonClass (Option (VertexRecord n)) := ⟨fun _ => trivial⟩
  let j := scanVert π m
  let f_lt : Option (VertexRecord n) → ℝ → ℝ := fun h r =>
    match h with | none => 0 | some h₀ => condProb st.μ (fun ω => st.record ω j) h₀ {ω' | st.value ω' j < r}
  let f_eq : Option (VertexRecord n) → ℝ → ℝ := fun h r =>
    match h with | none => 0 | some h₀ => condProb st.μ (fun ω => st.record ω j) h₀ {ω' | st.value ω' j = r}
  have hf_lt_meas : ∀ h, Measurable (f_lt h) := by
    rintro (_ | h₀)
    · exact measurable_const
    · refine Monotone.measurable (fun x y hxy => ?_)
      dsimp [f_lt, condProb]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω' (hω' : st.value ω' j < x) => hω'.trans_le hxy)
  have hf_le_meas : ∀ h₀, Measurable (fun r => condProb st.μ (fun ω => st.record ω j) h₀ {ω' | st.value ω' j ≤ r}) := by
    intro h₀
    refine Monotone.measurable (fun x y hxy => ?_)
    dsimp [condProb]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω' (hω' : st.value ω' j ≤ x) => hω'.trans hxy)
  have hf_eq_meas : ∀ h, Measurable (f_eq h) := by
    rintro (_ | h₀)
    · exact measurable_const
    · have heq : f_eq (some h₀) = fun r =>
          condProb st.μ (fun ω => st.record ω j) h₀ {ω' | st.value ω' j ≤ r} -
            f_lt (some h₀) r := by
        ext r; dsimp [f_eq, f_lt, condProb]
        have hm2 : MeasurableSet {ω' | st.value ω' j = r} :=
          (hinv.meas_value j) (measurableSet_singleton r)
        have hsub : {ω' | st.value ω' j ≤ r} = {ω' | st.value ω' j < r} ∪ {ω' | st.value ω' j = r} := by
          ext ω'; simp [le_iff_lt_or_eq]
        have hdisj : Disjoint {ω' | st.value ω' j < r} {ω' | st.value ω' j = r} := by
          rw [Set.disjoint_left]; intro ω' h1 h2; exact ne_of_lt h1 h2
        have h_add : (ProbabilityTheory.cond st.μ {ω' | st.record ω' j = h₀}) {ω' | st.value ω' j ≤ r} =
            (ProbabilityTheory.cond st.μ {ω' | st.record ω' j = h₀}) {ω' | st.value ω' j < r} +
            (ProbabilityTheory.cond st.μ {ω' | st.record ω' j = h₀}) {ω' | st.value ω' j = r} := by
          rw [hsub, measure_union hdisj hm2]
        haveI : IsZeroOrProbabilityMeasure (ProbabilityTheory.cond st.μ {ω' | st.record ω' j = h₀}) :=
          inferInstance
        rw [h_add, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        ring
      rw [heq]
      exact (hf_le_meas h₀).sub (hf_lt_meas (some h₀))
  have hrec_m : Measurable[m_left st a act ⊔ m_coord st a act π m] (recOn st a act π j) :=
    (comap_measurable (recOn st a act π j)).mono ((m_recOn_le_left st hinv a act π j).trans le_sup_left) le_rfl
  have hval_m : Measurable[m_left st a act ⊔ m_coord st a act π m] (valOn st a act π j) :=
    (comap_measurable (valOn st a act π j)).mono ((m_valOn_le_left st hinv a act π j).trans le_sup_left) le_rfl
  have hξ_m : Measurable[m_left st a act ⊔ m_coord st a act π m] (fun p : (alg1Step st a act).Ω => p.2.1 j) :=
    (comap_measurable (fun p : (alg1Step st a act).Ω => p.2.1 j)).mono (le_sup_left.trans le_sup_right) le_rfl
  have h1 : Measurable[m_left st a act ⊔ m_coord st a act π m] (fun p => f_lt (recOn st a act π j p) (valOn st a act π j p)) :=
    measurable_of_countable_discrete hf_lt_meas hrec_m hval_m
  have h2 : Measurable[m_left st a act ⊔ m_coord st a act π m] (fun p => f_eq (recOn st a act π j p) (valOn st a act π j p)) :=
    measurable_of_countable_discrete hf_eq_meas hrec_m hval_m
  have heq : U_on st a act π j = fun p =>
      f_lt (recOn st a act π j p) (valOn st a act π j p) +
        p.2.1 j * f_eq (recOn st a act π j p) (valOn st a act π j p) := by
    ext p
    unfold U_on recOn valOn SelectionState.condQuantile UL.condQuantile
    by_cases hp : st.order p.1 = π
    · simp [hp, f_lt, f_eq]
    · simp [hp, f_lt, f_eq]
  change Measurable (U_on st a act π j)
  rw [heq]
  exact h1.add (hξ_m.mul h2)

include hinv in
lemma U_on_measurable_F (m : Fin (scanLen n)) :
    @Measurable (alg1Step st a act).Ω ℝ (F_fil st a act π m) inferInstance
      (U_on st a act π (scanVert π m)) := by
  letI := F_fil st a act π m
  letI := st.instMeasurableSpace
  letI : MeasurableSpace (Option (VertexRecord n)) := ⊤
  haveI : MeasurableSingletonClass (Option (VertexRecord n)) := ⟨fun _ => trivial⟩
  let j := scanVert π m
  have hrec_F : Measurable[F_fil st a act π m] (recOn st a act π j) :=
    (comap_measurable (recOn st a act π j)).mono (le_sup_left.trans (le_sup_left.trans le_sup_left)) le_rfl
  have hval_F : Measurable[F_fil st a act π m] (valOn st a act π j) :=
    (comap_measurable (valOn st a act π j)).mono (le_sup_right.trans le_sup_left) le_rfl
  have hξ_F : Measurable[F_fil st a act π m] (fun p : (alg1Step st a act).Ω => p.2.1 j) :=
    (comap_measurable (fun p : (alg1Step st a act).Ω => p.2.1 j)).mono (le_sup_left.trans le_sup_right) le_rfl
  -- Use `U_on_measurable_left_coord`? Wait: `m_left` is NOT ≤ `F_fil`, only `m_recOn j ⊔ m_valOn j ≤ F_fil`!
  -- So reuse the same short proof on `F_fil` directly:
  let f_lt : Option (VertexRecord n) → ℝ → ℝ := fun h r =>
    match h with | none => 0 | some h₀ => condProb st.μ (fun ω => st.record ω j) h₀ {ω' | st.value ω' j < r}
  let f_eq : Option (VertexRecord n) → ℝ → ℝ := fun h r =>
    match h with | none => 0 | some h₀ => condProb st.μ (fun ω => st.record ω j) h₀ {ω' | st.value ω' j = r}
  have hf_lt_meas : ∀ h, Measurable (f_lt h) := by
    rintro (_ | h₀)
    · exact measurable_const
    · refine Monotone.measurable (fun x y hxy => ?_)
      dsimp [f_lt, condProb]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω' (hω' : st.value ω' j < x) => hω'.trans_le hxy)
  have hf_le_meas : ∀ h₀, Measurable (fun r => condProb st.μ (fun ω => st.record ω j) h₀ {ω' | st.value ω' j ≤ r}) := by
    intro h₀
    refine Monotone.measurable (fun x y hxy => ?_)
    dsimp [condProb]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω' (hω' : st.value ω' j ≤ x) => hω'.trans hxy)
  have hf_eq_meas : ∀ h, Measurable (f_eq h) := by
    rintro (_ | h₀)
    · exact measurable_const
    · have heq : f_eq (some h₀) = fun r =>
          condProb st.μ (fun ω => st.record ω j) h₀ {ω' | st.value ω' j ≤ r} -
            f_lt (some h₀) r := by
        ext r; dsimp [f_eq, f_lt, condProb]
        have hm2 : MeasurableSet {ω' | st.value ω' j = r} :=
          (hinv.meas_value j) (measurableSet_singleton r)
        have hsub : {ω' | st.value ω' j ≤ r} = {ω' | st.value ω' j < r} ∪ {ω' | st.value ω' j = r} := by
          ext ω'; simp [le_iff_lt_or_eq]
        have hdisj : Disjoint {ω' | st.value ω' j < r} {ω' | st.value ω' j = r} := by
          rw [Set.disjoint_left]; intro ω' h1 h2; exact ne_of_lt h1 h2
        have h_add : (ProbabilityTheory.cond st.μ {ω' | st.record ω' j = h₀}) {ω' | st.value ω' j ≤ r} =
            (ProbabilityTheory.cond st.μ {ω' | st.record ω' j = h₀}) {ω' | st.value ω' j < r} +
            (ProbabilityTheory.cond st.μ {ω' | st.record ω' j = h₀}) {ω' | st.value ω' j = r} := by
          rw [hsub, measure_union hdisj hm2]
        haveI : IsZeroOrProbabilityMeasure (ProbabilityTheory.cond st.μ {ω' | st.record ω' j = h₀}) :=
          inferInstance
        rw [h_add, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        ring
      rw [heq]
      exact (hf_le_meas h₀).sub (hf_lt_meas (some h₀))
  have h1 : Measurable[F_fil st a act π m] (fun p => f_lt (recOn st a act π j p) (valOn st a act π j p)) :=
    measurable_of_countable_discrete hf_lt_meas hrec_F hval_F
  have h2 : Measurable[F_fil st a act π m] (fun p => f_eq (recOn st a act π j p) (valOn st a act π j p)) :=
    measurable_of_countable_discrete hf_eq_meas hrec_F hval_F
  have heq : U_on st a act π j = fun p =>
      f_lt (recOn st a act π j p) (valOn st a act π j p) +
        p.2.1 j * f_eq (recOn st a act π j p) (valOn st a act π j p) := by
    ext p
    unfold U_on recOn valOn SelectionState.condQuantile UL.condQuantile
    by_cases hp : st.order p.1 = π
    · simp [hp, f_lt, f_eq]
    · simp [hp, f_lt, f_eq]
  change Measurable (U_on st a act π j)
  rw [heq]
  exact h1.add (hξ_F.mul h2)

include hinv in
lemma χ_on_measurable_F (m : Fin (scanLen n)) :
    @Measurable (alg1Step st a act).Ω Bool (F_fil st a act π m) inferInstance
      (χ_on st a act π (scanVert π m)) := by
  classical
  letI := F_fil st a act π m
  letI : MeasurableSpace (Option (VertexRecord n)) := ⊤
  let j := scanVert π m
  have hrec_F : Measurable[F_fil st a act π m] (recOn st a act π j) :=
    (comap_measurable (recOn st a act π j)).mono (le_sup_left.trans (le_sup_left.trans le_sup_left)) le_rfl
  have hisSome : MeasurableSet[F_fil st a act π m] {p | (recOn st a act π j p).isSome = true} :=
    hrec_F (t := {o | o.isSome = true}) trivial
  have hU_F : Measurable[F_fil st a act π m] (U_on st a act π j) := U_on_measurable_F st hinv a act π m
  have hζ_F : Measurable[F_fil st a act π m] (fun p : (alg1Step st a act).Ω => p.2.2 j) :=
    (comap_measurable (fun p : (alg1Step st a act).Ω => p.2.2 j)).mono (le_sup_right.trans le_sup_right) le_rfl
  change Measurable (χ_on st a act π j)
  unfold χ_on
  refine Measurable.ite hisSome ?_ measurable_const
  by_cases hd : 0 < act.d j
  · simp only [hd, ↓reduceIte]
    have hcond : MeasurableSet[F_fil st a act π m]
        {p | p.2.2 j < deriv (act.Z j π) (U_on st a act π j p) / (alg1PredMass act.d π j + act.d j)} :=
      measurableSet_lt hζ_F (((measurable_deriv (act.Z j π)).comp hU_F).div_const _)
    exact Measurable.ite hcond measurable_const measurable_const
  · simp only [hd, ↓reduceIte]
    exact measurable_const

include hinv in
lemma χ_on_measurable_G {r m : Fin (scanLen n)} (hrm : r < m) :
    @Measurable (alg1Step st a act).Ω Bool (G_fil st a act π m) inferInstance
      (χ_on st a act π (scanVert π r)) :=
  (χ_on_measurable_F st hinv a act π r).mono
    ((F_fil_le_G'_fil st hinv a act π r).trans (by
      unfold G'_fil
      have hr1 : (r : ℕ) + 1 < scanLen n := Nat.lt_of_le_of_lt hrm m.isLt
      simp only [hr1, ↓reduceDIte]
      exact G_fil_mono st hinv a act π hrm)) le_rfl

include hinv in
lemma χ_on_measurable (j : Option (Fin n)) :
    @Measurable (alg1Step st a act).Ω Bool (alg1Step st a act).instMeasurableSpace inferInstance
      (χ_on st a act π j) := by
  let m := π.rank j
  have heq : j = scanVert π m := (scanVert_rank π j).symm
  rw [heq]
  exact (χ_on_measurable_F st hinv a act π m).mono (F_fil_le st hinv a act π m) le_rfl

include hinv in
lemma E_on_measurable (m : ℕ) :
    @MeasurableSet (alg1Step st a act).Ω (alg1Step st a act).instMeasurableSpace
      (E_on st a act π m) := by
  letI := (alg1Step st a act).instMeasurableSpace
  unfold E_on Surv_on
  have heq : {p : (alg1Step st a act).Ω | ∀ r : Fin (scanLen n), m ≤ (r : ℕ) → (r : ℕ) < scanLen n →
      χ_on st a act π (scanVert π r) p = false} =
      ⋂ (r : Fin (scanLen n)) (_ : m ≤ (r : ℕ)), {p | χ_on st a act π (scanVert π r) p = false} := by
    ext p; simp [Fin.isLt]
  rw [heq]
  exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
    (χ_on_measurable st hinv a act π (scanVert π r)) (measurableSet_singleton false)

/-! ### Joint uniform law and independence of `(U_on, ζ)` from `G_fil` -/

set_option maxHeartbeats 1000000 in
include hinv in
lemma Uζ_indep_and_law (hπ_pos : st.μ {ω | st.order ω = π} ≠ 0) (m : Fin (scanLen n)) :
    let μ_π := sliceMeasure st a act π
    let j := scanVert π m
    let Uζ : (alg1Step st a act).Ω → ℝ × ℝ := fun p => (U_on st a act π j p, p.2.2 j)
    @Measurable (alg1Step st a act).Ω (ℝ × ℝ) (alg1Step st a act).instMeasurableSpace inferInstance Uζ ∧
    @Measure.map _ _ (alg1Step st a act).instMeasurableSpace inferInstance Uζ μ_π =
      uniformUnitMeasure.prod uniformUnitMeasure ∧
    @Indep (alg1Step st a act).Ω (MeasurableSpace.comap Uζ inferInstance)
      (G_fil st a act π m) (alg1Step st a act).instMeasurableSpace μ_π := by
  letI := st.instMeasurableSpace
  letI := st.isProbabilityMeasure
  letI := (alg1Step st a act).instMeasurableSpace
  letI : IsProbabilityMeasure uniformUnitMeasure := uniformUnitMeasure_isProbability
  letI : IsProbabilityMeasure (keyMeasure (Option (Fin n))) :=
    keyMeasure_isProbability (Option (Fin n))
  letI : IsProbabilityMeasure (condStateMeasure st π) :=
    ProbabilityTheory.cond_isProbabilityMeasure hπ_pos
  haveI : IsProbabilityMeasure (sliceMeasure st a act π) :=
    sliceMeasure_isProbability st hinv a act π hπ_pos
  intro μ_π j Uζ
  have hU_lc : Measurable[m_left st a act ⊔ m_coord st a act π m] (U_on st a act π j) :=
    U_on_measurable_left_coord st hinv a act π m
  have hζ_lc : Measurable[m_left st a act ⊔ m_coord st a act π m] (fun p : (alg1Step st a act).Ω => p.2.2 j) :=
    (comap_measurable (fun p : (alg1Step st a act).Ω => p.2.2 j)).mono (le_sup_right.trans le_sup_right) le_rfl
  have hUζ_lc : Measurable[m_left st a act ⊔ m_coord st a act π m] Uζ := hU_lc.prodMk hζ_lc
  have h_lc_le : m_left st a act ⊔ m_coord st a act π m ≤ (alg1Step st a act).instMeasurableSpace :=
    sup_le (m_left_le st a act) (m_coord_le st a act π m)
  have hUζ_meas : Measurable Uζ := hUζ_lc.mono h_lc_le le_rfl
  let m_fam : Option (Option (Fin n) ⊕ Option (Fin n)) → MeasurableSpace (alg1Step st a act).Ω
    | none => MeasurableSpace.comap Prod.fst st.instMeasurableSpace
    | some (Sum.inl k) => MeasurableSpace.comap (fun p => p.2.1 k) inferInstance
    | some (Sum.inr k) => MeasurableSpace.comap (fun p => p.2.2 k) inferInstance
  have hle_fam : ∀ x, m_fam x ≤ (alg1Step st a act).instMeasurableSpace := by
    rintro (_ | (k | k))
    · exact measurable_fst.comap_le
    · exact ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)).comap_le
    · exact ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)).comap_le
  have h_iIndep_of : ∀ (ν : Measure st.Ω) [IsProbabilityMeasure ν]
      (μ' : Measure (alg1Step st a act).Ω),
      μ' = ν.prod ((keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))) →
      iIndep m_fam μ' := by
    intro ν _ μ' hμ'
    have h0 := iIndep_prod_keyMeasure (Ω := st.Ω) (V := Option (Fin n)) (ν := ν)
    dsimp only at h0
    rw [hμ', iIndep_iff]
    intro s f hf
    refine (iIndep_iff _ _).mp h0 s (fun x hx => ?_)
    have hfx := hf x hx
    rcases x with _ | (k | k) <;> exact hfx
  refine ⟨hUζ_meas, ?_⟩
  · -- First show `μ_π ({recOn j = some h} ∩ {Uζ ∈ S_U}) = μ_π {recOn j = some h} * (u × u) S_U`
    have h_atom : ∀ (h : VertexRecord n) (S_U : Set (ℝ × ℝ)),
        MeasurableSet S_U →
        μ_π ({p | recOn st a act π j p = some h} ∩ Uζ ⁻¹' S_U) =
          μ_π {p | recOn st a act π j p = some h} *
            (uniformUnitMeasure.prod uniformUnitMeasure) S_U := by
      intro h S_U hSU
      let S_h : Set (alg1Step st a act).Ω := {p | recOn st a act π j p = some h}
      by_cases hSh0 : μ_π S_h = 0
      · have h0 : μ_π (S_h ∩ Uζ ⁻¹' S_U) = 0 := measure_mono_null Set.inter_subset_left hSh0
        rw [h0, hSh0, zero_mul]
      · have hSh_ne : S_h.Nonempty := by
          by_contra hem
          rw [Set.not_nonempty_iff_eq_empty] at hem
          simp [hem] at hSh0
        rcases hSh_ne with ⟨p₀, hp₀⟩
        have hp₀_ord : st.order p₀.1 = π := by
          by_contra hne; simp [S_h, recOn, hne] at hp₀
        have hp₀_rec : st.record p₀.1 j = h := by
          simpa [S_h, recOn, hp₀_ord] using hp₀
        have hh_ord : h.order = π := by
          rw [← hp₀_rec, hinv.order_eq p₀.1 j, hp₀_ord]
        have hSh_eq : S_h = {ω : st.Ω | st.record ω j = h} ×ˢ Set.univ := by
          ext ⟨ω, x⟩
          change (if st.order ω = π then some (st.record ω j) else none) = some h ↔
            st.record ω j = h ∧ True
          simp only [and_true]
          constructor
          · intro hp
            by_cases hord : st.order ω = π
            · simp [hord] at hp; exact hp
            · simp [hord] at hp
          · intro hrec
            have hord : st.order ω = π := by rw [← hinv.order_eq ω j, hrec, hh_ord]
            simp [hord, hrec]
        have hrec_h_sub : {ω : st.Ω | st.record ω j = h} ⊆ {ω : st.Ω | st.order ω = π} := by
          intro ω hω
          change st.record ω j = h at hω
          change st.order ω = π
          rw [← hinv.order_eq ω j, hω, hh_ord]
        have hrec_h_meas : MeasurableSet {ω : st.Ω | st.record ω j = h} :=
          (hinv.meas_record j) (measurableSet_singleton h)
        let ν_π := condStateMeasure st π
        have hν_h_pos : ν_π {ω | st.record ω j = h} ≠ 0 := by
          intro h0; apply hSh0
          rw [show μ_π = sliceMeasure st a act π from rfl, sliceMeasure_eq_prod st hinv a act π, hSh_eq]
          exact (prod_univ_apply ν_π _ _).trans h0
        let ν_h : Measure st.Ω := ProbabilityTheory.cond ν_π {ω | st.record ω j = h}
        haveI : IsProbabilityMeasure ν_h := ProbabilityTheory.cond_isProbabilityMeasure hν_h_pos
        let μ_h : Measure (alg1Step st a act).Ω := ProbabilityTheory.cond μ_π S_h
        haveI : IsProbabilityMeasure μ_h := ProbabilityTheory.cond_isProbabilityMeasure hSh0
        have hμ_h_eq : μ_h = ν_h.prod ((keyMeasure (Option (Fin n))).prod (keyMeasure (Option (Fin n)))) := by
          change ProbabilityTheory.cond (sliceMeasure st a act π) S_h = _
          rw [sliceMeasure_eq_prod st hinv a act π, hSh_eq]
          exact prod_cond_left ν_π _ hrec_h_meas
        -- Under `μ_h`, `R_j`, `ξ_j`, `ζ_j` are independent
        let R_j : (alg1Step st a act).Ω → ℝ := fun p => st.value p.1 j
        let ξ_j : (alg1Step st a act).Ω → ℝ := fun p => p.2.1 j
        let ζ_j : (alg1Step st a act).Ω → ℝ := fun p => p.2.2 j
        have hR_meas : Measurable R_j := (hinv.meas_value j).comp measurable_fst
        have hξ_meas : Measurable ξ_j := (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
        have hζ_meas : Measurable ζ_j := (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
        have h_iIndep_h : iIndep m_fam μ_h := h_iIndep_of ν_h μ_h hμ_h_eq
        have h_ind_Rξ : R_j ⟂ᵢ[μ_h] ξ_j := by
          have hind := h_iIndep_h.indep (i := none) (j := some (Sum.inl j)) (by simp)
          rw [IndepFun]
          intro s t hs ht
          exact hind s t
            (by rcases hs with ⟨s', hs', rfl⟩; exact ⟨_, hinv.meas_value j hs', rfl⟩)
            (by rcases ht with ⟨t', ht', rfl⟩; exact ⟨_, ht', rfl⟩)
        have h_ind_pair_ζ : Indep (m_left st a act ⊔ MeasurableSpace.comap ξ_j inferInstance)
            (MeasurableSpace.comap ζ_j inferInstance) μ_h := by
          let T₁ : Set (Option (Option (Fin n) ⊕ Option (Fin n))) := {none, some (Sum.inl j)}
          let T₂ : Set (Option (Option (Fin n) ⊕ Option (Fin n))) := {some (Sum.inr j)}
          have hdisj : Disjoint T₁ T₂ := by
            rw [Set.disjoint_left]; rintro x (rfl | rfl) h2 <;> simp [T₂] at h2
          have hind := indep_iSup_of_disjoint hle_fam h_iIndep_h hdisj
          refine indep_mono hind ?_ ?_
          · refine sup_le ?_ ?_
            · exact le_iSup₂ (f := fun x (_ : x ∈ T₁) => m_fam x) none (by simp [T₁])
            · exact le_iSup₂ (f := fun x (_ : x ∈ T₁) => m_fam x)
                (some (Sum.inl j)) (by simp [T₁])
          · exact le_iSup₂ (f := fun x (_ : x ∈ T₂) => m_fam x)
              (some (Sum.inr j)) (by simp [T₂])
        have hξ_law : μ_h.map ξ_j = uniformUnitMeasure := by
          rw [hμ_h_eq]; exact prod_keyMeasure_map_fst_eval ν_h j
        have hζ_law : μ_h.map ζ_j = uniformUnitMeasure := by
          rw [hμ_h_eq]; exact prod_keyMeasure_map_snd_eval ν_h j
        let F_lt : ℝ → ℝ := fun x => μ_h.real {p | R_j p < x}
        let F_le : ℝ → ℝ := fun x => μ_h.real {p | R_j p ≤ x}
        let U_h : (alg1Step st a act).Ω → ℝ :=
          fun p => F_lt (R_j p) + ξ_j p * (F_le (R_j p) - F_lt (R_j p))
        have hUh_res := distributional_transform_map_eq_uniform hR_meas hξ_meas hξ_law h_ind_Rξ
        have hUh_meas : Measurable[m_left st a act ⊔ MeasurableSpace.comap ξ_j inferInstance] U_h := by
          have hF_lt_mono : Monotone F_lt := fun x y hxy =>
            measureReal_mono (fun p (hp : R_j p < x) => hp.trans_le hxy)
          have hF_le_mono : Monotone F_le := fun x y hxy =>
            measureReal_mono (fun p (hp : R_j p ≤ x) => hp.trans hxy)
          have hR_m : Measurable[m_left st a act ⊔ MeasurableSpace.comap ξ_j inferInstance] R_j :=
            ((hinv.meas_value j).comp (comap_measurable Prod.fst)).mono le_sup_left le_rfl
          have hξ_m : Measurable[m_left st a act ⊔ MeasurableSpace.comap ξ_j inferInstance] ξ_j :=
            (comap_measurable ξ_j).mono le_sup_right le_rfl
          exact (hF_lt_mono.measurable.comp hR_m).add
            (hξ_m.mul ((hF_le_mono.measurable.comp hR_m).sub (hF_lt_mono.measurable.comp hR_m)))
        have hUh_ind_ζ : U_h ⟂ᵢ[μ_h] ζ_j := by
          rw [IndepFun]
          intro s t hs ht
          exact h_ind_pair_ζ s t (hUh_meas.comap_le s hs) (by rcases ht with ⟨t', ht', rfl⟩; exact ⟨t', ht', rfl⟩)
        have hU_ae_Uh : U_on st a act π j =ᵐ[μ_h] U_h := by
          have h_mem : ∀ᵐ p ∂μ_h, p ∈ S_h :=
            ProbabilityTheory.ae_cond_mem (by rw [hSh_eq]; exact hrec_h_meas.prod MeasurableSet.univ)
          filter_upwards [h_mem] with p hp
          have hp_ord : st.order p.1 = π := by
            by_contra hne; simp [S_h, recOn, hne] at hp
          have hp_rec : st.record p.1 j = h := by
            simpa [S_h, recOn, hp_ord] using hp
          have h_cond_eq : ∀ E₀ : Set st.Ω, MeasurableSet E₀ →
              condProb st.μ (fun ω => st.record ω j) h E₀ = μ_h.real (E₀ ×ˢ Set.univ) := by
            intro E₀ hE₀
            have h1 : condProb st.μ (fun ω => st.record ω j) h E₀ =
                condProb ν_π (fun ω => st.record ω j) h E₀ :=
              (condProb_cond_of_subset (fun a => (hinv.meas_record j) (measurableSet_singleton a))
                (hinv.meas_order (measurableSet_singleton π)) hrec_h_sub E₀).symm
            rw [h1]
            unfold condProb
            change (ν_h E₀).toReal = μ_h.real (E₀ ×ˢ Set.univ)
            rw [measureReal_def, hμ_h_eq]
            exact (congrArg ENNReal.toReal (prod_univ_apply ν_h _ E₀)).symm
          have hlt_eq : condProb st.μ (fun ω => st.record ω j) (st.record p.1 j)
              {ω' | st.value ω' j < st.value p.1 j} = F_lt (R_j p) := by
            rw [hp_rec, h_cond_eq {ω' | st.value ω' j < st.value p.1 j} ((hinv.meas_value j) measurableSet_Iio)]
            dsimp only [F_lt]
            congr 1; ext ⟨ω', x⟩
            change (st.value ω' j < st.value p.1 j ∧ True) ↔ st.value ω' j < st.value p.1 j
            simp only [and_true]
          have heq_eq : condProb st.μ (fun ω => st.record ω j) (st.record p.1 j)
              {ω' | st.value ω' j = st.value p.1 j} = F_le (R_j p) - F_lt (R_j p) := by
            rw [hp_rec, h_cond_eq {ω' | st.value ω' j = st.value p.1 j} ((hinv.meas_value j) (measurableSet_singleton _))]
            have heq_set : {ω' : st.Ω | st.value ω' j = st.value p.1 j} ×ˢ Set.univ =
                {q : (alg1Step st a act).Ω | R_j q = R_j p} := by
              ext ⟨ω', x⟩
              change (st.value ω' j = st.value p.1 j ∧ True) ↔ st.value ω' j = st.value p.1 j
              simp only [and_true]
            rw [heq_set]
            have hsub : {q : (alg1Step st a act).Ω | R_j q ≤ R_j p} =
                {q | R_j q < R_j p} ∪ {q | R_j q = R_j p} := by
              ext q; simp [le_iff_lt_or_eq]
            have hdisj : Disjoint {q : (alg1Step st a act).Ω | R_j q < R_j p} {q | R_j q = R_j p} := by
              rw [Set.disjoint_left]; intro q h1 h2; exact ne_of_lt h1 h2
            have hm2 : MeasurableSet {q : (alg1Step st a act).Ω | R_j q = R_j p} :=
              hR_meas (measurableSet_singleton _)
            have hadd := measureReal_union hdisj hm2 (measure_ne_top μ_h _) (measure_ne_top μ_h _)
            rw [← hsub] at hadd
            change F_le (R_j p) = F_lt (R_j p) + μ_h.real {q | R_j q = R_j p} at hadd
            linarith
          unfold U_on SelectionState.condQuantile UL.condQuantile
          simp only [hp_ord, ↓reduceIte]
          rw [hlt_eq, heq_eq]
        have hU_law : μ_h.map (U_on st a act π j) = uniformUnitMeasure := by
          rw [Measure.map_congr hU_ae_Uh]
          exact hUh_res.2
        have hU_ind_ζ : (U_on st a act π j) ⟂ᵢ[μ_h] ζ_j :=
          hUh_ind_ζ.congr hU_ae_Uh.symm Filter.EventuallyEq.rfl
        have hUζ_law_h : μ_h.map Uζ = uniformUnitMeasure.prod uniformUnitMeasure := by
          have hU_m : Measurable (U_on st a act π j) := hU_lc.mono h_lc_le le_rfl
          refine (Measure.prod_eq (fun s t hs ht => ?_)).symm
          rw [Measure.map_apply hUζ_meas (hs.prod ht)]
          have hs' : uniformUnitMeasure s = μ_h (U_on st a act π j ⁻¹' s) := by
            rw [← hU_law, Measure.map_apply hU_m hs]
          have ht' : uniformUnitMeasure t = μ_h (ζ_j ⁻¹' t) := by
            rw [← hζ_law, Measure.map_apply hζ_meas ht]
          rw [hs', ht']
          exact hU_ind_ζ.measure_inter_preimage_eq_mul s t hs ht
        have hSh_meas : MeasurableSet S_h := by
          rw [hSh_eq]; exact hrec_h_meas.prod MeasurableSet.univ
        have h_cond_eval := Measure.map_apply hUζ_meas hSU (μ := μ_h)
        rw [hUζ_law_h] at h_cond_eval
        unfold μ_h at h_cond_eval
        rw [ProbabilityTheory.cond_apply hSh_meas] at h_cond_eval
        have heq_mul := congrArg (fun x => μ_π S_h * x) h_cond_eval
        dsimp only at heq_mul
        rw [← mul_assoc, ENNReal.mul_inv_cancel hSh0 (measure_ne_top μ_π _), one_mul] at heq_mul
        exact heq_mul.symm
    -- Sum `h_atom` over countable `VertexRecord n` for any `A ∈ m_recOn j`
    have h_recOn_ind : ∀ A : Set (alg1Step st a act).Ω, MeasurableSet[m_recOn st a act π j] A →
        ∀ S_U : Set (ℝ × ℝ), MeasurableSet S_U →
          μ_π (A ∩ Uζ ⁻¹' S_U) = μ_π A * (uniformUnitMeasure.prod uniformUnitMeasure) S_U := by
      rintro A ⟨T, _, rfl⟩ S_U hSU
      let S_T : Set (VertexRecord n) := {h | some h ∈ T}
      have h_disj : Pairwise (fun h₁ h₂ : S_T => Disjoint
          {p | recOn st a act π j p = some (h₁ : VertexRecord n)}
          {p | recOn st a act π j p = some (h₂ : VertexRecord n)}) := by
        intro h₁ h₂ hab
        rw [Set.disjoint_left]
        intro p ha hb
        exact hab (Subtype.ext (Option.some.inj (ha.symm.trans hb)))
      have h_ae_A : (recOn st a act π j ⁻¹' T : Set _) =ᵐ[μ_π]
          (⋃ h : S_T, {p | recOn st a act π j p = some (h : VertexRecord n)} : Set _) := by
        filter_upwards [ae_sliceSet_mem_sliceMeasure st hinv a act π] with p hp
        change (p ∈ recOn st a act π j ⁻¹' T) =
          (p ∈ ⋃ h : S_T, {p | recOn st a act π j p = some (h : VertexRecord n)})
        apply propext
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq, Subtype.exists, S_T]
        have hp_ord : st.order p.1 = π := hp
        simp only [recOn, hp_ord, ↓reduceIte]
        constructor
        · intro hmem; exact ⟨st.record p.1 j, hmem, rfl⟩
        · rintro ⟨h, hhT, heq⟩; cases heq; exact hhT
      have h_ae_inter : (recOn st a act π j ⁻¹' T ∩ Uζ ⁻¹' S_U : Set _) =ᵐ[μ_π]
          (⋃ h : S_T, ({p | recOn st a act π j p = some (h : VertexRecord n)} ∩ Uζ ⁻¹' S_U) : Set _) := by
        rw [← Set.iUnion_inter]
        filter_upwards [h_ae_A] with p hp
        exact congrArg (· ∧ p ∈ Uζ ⁻¹' S_U) hp
      have hm_atom : ∀ h : S_T, MeasurableSet {p | recOn st a act π j p = some (h : VertexRecord n)} :=
        fun h => (recOn_measurable st hinv a act π j) (t := {some (h : VertexRecord n)}) trivial
      have h_disj2 : Pairwise (fun h₁ h₂ : S_T => Disjoint
          ({p | recOn st a act π j p = some (h₁ : VertexRecord n)} ∩ Uζ ⁻¹' S_U)
          ({p | recOn st a act π j p = some (h₂ : VertexRecord n)} ∩ Uζ ⁻¹' S_U)) :=
        fun h₁ h₂ hab => (h_disj hab).mono Set.inter_subset_left Set.inter_subset_left
      rw [measure_congr h_ae_inter, measure_congr h_ae_A,
          measure_iUnion h_disj2 (fun h => (hm_atom h).inter (hUζ_meas hSU)),
          measure_iUnion h_disj hm_atom]
      simp_rw [h_atom _ S_U hSU]
      exact ENNReal.tsum_mul_right
    have hUζ_law : μ_π.map Uζ = uniformUnitMeasure.prod uniformUnitMeasure := by
      refine Measure.ext (fun S_U hSU => ?_)
      rw [Measure.map_apply hUζ_meas hSU]
      have h1 := h_recOn_ind Set.univ (@MeasurableSet.univ _ (m_recOn st a act π j)) S_U hSU
      simpa [measure_univ] using h1
    refine ⟨hUζ_law, ?_⟩
    -- Part 2: `Indep (comap Uζ) (G_fil m) μ_π`
    have h_iIndep_π : iIndep m_fam μ_π :=
      h_iIndep_of (condStateMeasure st π) μ_π (sliceMeasure_eq_prod st hinv a act π)
    let S₁ : Set (Option (Option (Fin n) ⊕ Option (Fin n))) :=
      {none, some (Sum.inl j), some (Sum.inr j)}
    let S₂ : Set (Option (Option (Fin n) ⊕ Option (Fin n))) :=
      {x | ∃ r : Fin (scanLen n), (r : ℕ) < (m : ℕ) ∧
        (x = some (Sum.inl (scanVert π r)) ∨ x = some (Sum.inr (scanVert π r)))}
    have hdisj_S : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]
      rintro x hx1 ⟨r, hr, hr_eq⟩
      simp only [S₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hx1
      rcases hx1 with rfl | rfl | rfl <;> rcases hr_eq with h | h
      · cases h
      · cases h
      · have heq := congrArg π.rank (Sum.inl.inj (Option.some.inj h))
        simp only [j, rank_scanVert] at heq
        have := congrArg Fin.val heq
        omega
      · cases h
      · cases h
      · have heq := congrArg π.rank (Sum.inr.inj (Option.some.inj h))
        simp only [j, rank_scanVert] at heq
        have := congrArg Fin.val heq
        omega
    have hind_S := indep_iSup_of_disjoint hle_fam h_iIndep_π hdisj_S
    have hind_lc_csub : Indep (m_left st a act ⊔ m_coord st a act π m) (c_sub st a act π m) μ_π := by
      refine indep_mono hind_S ?_ ?_
      · refine sup_le ?_ (sup_le ?_ ?_)
        · exact le_iSup₂ (f := fun x (_ : x ∈ S₁) => m_fam x) none (by simp [S₁])
        · exact le_iSup₂ (f := fun x (_ : x ∈ S₁) => m_fam x) (some (Sum.inl j)) (by simp [S₁])
        · exact le_iSup₂ (f := fun x (_ : x ∈ S₁) => m_fam x) (some (Sum.inr j)) (by simp [S₁])
      · refine iSup₂_le (fun r hr => sup_le ?_ ?_)
        · exact le_iSup₂ (f := fun x (_ : x ∈ S₂) => m_fam x) (some (Sum.inl (scanVert π r))) ⟨r, hr, Or.inl rfl⟩
        · exact le_iSup₂ (f := fun x (_ : x ∈ S₂) => m_fam x) (some (Sum.inr (scanVert π r))) ⟨r, hr, Or.inr rfl⟩
    let p₁ : Set (Set (alg1Step st a act).Ω) :=
      {s | ∃ S_U : Set (ℝ × ℝ), MeasurableSet S_U ∧ s = Uζ ⁻¹' S_U}
    let p₂ : Set (Set (alg1Step st a act).Ω) :=
      {s | ∃ A B, MeasurableSet[m_recOn st a act π j] A ∧ MeasurableSet[c_sub st a act π m] B ∧ s = A ∩ B}
    have hp1 : IsPiSystem p₁ := by
      rintro _ ⟨S₁', hS₁, rfl⟩ _ ⟨S₂', hS₂, rfl⟩ _
      exact ⟨S₁' ∩ S₂', hS₁.inter hS₂, rfl⟩
    have hp2 : IsPiSystem p₂ := by
      rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
      refine ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, ?_⟩
      ext p; simp only [Set.mem_inter_iff]; tauto
    have hgen1 : MeasurableSpace.comap Uζ inferInstance = MeasurableSpace.generateFrom p₁ := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · rintro s ⟨S_U, hSU, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom ⟨S_U, hSU, rfl⟩
      · rintro _ ⟨S_U, hSU, rfl⟩
        exact ⟨S_U, hSU, rfl⟩
    have hgen2 : G_fil st a act π m = MeasurableSpace.generateFrom p₂ := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · refine sup_le ?_ ?_
        · intro A hA
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨A, Set.univ, hA, @MeasurableSet.univ _ (c_sub st a act π m), by simp⟩
        · intro B hB
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨Set.univ, B, @MeasurableSet.univ _ (m_recOn st a act π j), hB, by simp⟩
      · rintro _ ⟨A, B, hA, hB, rfl⟩
        exact (le_sup_left (a := m_recOn st a act π j) (b := c_sub st a act π m) _ hA).inter
          (le_sup_right (a := m_recOn st a act π j) (b := c_sub st a act π m) _ hB)
    refine IndepSets.indep hUζ_meas.comap_le (G_fil_le st hinv a act π m) hp1 hp2 hgen1 hgen2 ?_
    rw [IndepSets_iff]
    rintro _ _ ⟨S_U, hSU, rfl⟩ ⟨A, B, hA, hB, rfl⟩
    have hA_lc : MeasurableSet[m_left st a act ⊔ m_coord st a act π m] A :=
      (le_sup_left : m_left st a act ≤ m_left st a act ⊔ m_coord st a act π m) _
        (m_recOn_le_left st hinv a act π j _ hA)
    have hU_lc_set : MeasurableSet[m_left st a act ⊔ m_coord st a act π m] (Uζ ⁻¹' S_U) := hUζ_lc hSU
    have h_inter1 : μ_π ((A ∩ Uζ ⁻¹' S_U) ∩ B) = μ_π (A ∩ Uζ ⁻¹' S_U) * μ_π B :=
      (Indep_iff _ _ _).mp hind_lc_csub _ _ (hA_lc.inter hU_lc_set) hB
    have h_inter2 : μ_π (A ∩ B) = μ_π A * μ_π B :=
      (Indep_iff _ _ _).mp hind_lc_csub _ _ hA_lc hB
    have h_U_eval : μ_π (Uζ ⁻¹' S_U) = (uniformUnitMeasure.prod uniformUnitMeasure) S_U := by
      rw [← Measure.map_apply hUζ_meas hSU, hUζ_law]
    have h_set_eq : Uζ ⁻¹' S_U ∩ (A ∩ B) = (A ∩ Uζ ⁻¹' S_U) ∩ B := by
      ext p; simp only [Set.mem_inter_iff]; tauto
    rw [h_set_eq, h_inter1, h_recOn_ind A hA S_U hSU, ← h_U_eval, h_inter2]
    ring

/-! ### Record σ-algebra decomposition for `st'.record · i` -/

def rec'_on (i : Option (Fin n)) (p : (alg1Step st a act).Ω) : Option (VertexRecord n) :=
  if st.order p.1 = π then some ((alg1Step st a act).record p i) else none

def B_on (i : Option (Fin n)) (p : (alg1Step st a act).Ω) :
    Option (Option (Fin n) → Option Bool) :=
  if st.order p.1 = π then some (alg1EntryBefore π (fun j => χ_on st a act π j p) i) else none

def E_branch (i : Option (Fin n)) : Set (alg1Step st a act).Ω :=
  {p | st.order p.1 = π ∧ alg1EarlierWinner π (W_on st a act π (scanLen n) p) i ≠ none}

def m_rec'_on (i : Option (Fin n)) : MeasurableSpace (alg1Step st a act).Ω :=
  MeasurableSpace.comap (rec'_on st a act π i) ⊤

def m_HBi (i : Option (Fin n)) : MeasurableSpace (alg1Step st a act).Ω :=
  MeasurableSpace.comap (fun p => (recOn st a act π i p, B_on st a act π i p)) ⊤

lemma E_branch_eq_on_slice (i : Option (Fin n)) :
    E_branch st a act π i ∩ sliceSet st a act π =
      {p | alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i ≠ none} ∩
        sliceSet st a act π := by
  ext p
  simp only [E_branch, sliceSet, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hord, hne⟩, _⟩
    refine ⟨?_, hord⟩
    rwa [hord, ← W_on_scanLen_eq_on_slice st a act π hord]
  · rintro ⟨hne, hord⟩
    refine ⟨⟨hord, ?_⟩, hord⟩
    rwa [W_on_scanLen_eq_on_slice st a act π hord, ← hord]

include hinv in
lemma m_HBi_le_G (i : Option (Fin n)) :
    m_HBi st a act π i ≤ G_fil st a act π (π.rank i) := by
  classical
  let k_i := π.rank i
  have hvi : scanVert π k_i = i := scanVert_rank π i
  letI : MeasurableSpace (Option (VertexRecord n)) := ⊤
  letI : MeasurableSpace (Option (Option (Fin n) → Option Bool)) := ⊤
  letI : MeasurableSpace (Option (VertexRecord n) × Option (Option (Fin n) → Option Bool)) := ⊤
  have hrec_G : Measurable[G_fil st a act π k_i] (recOn st a act π i) := by
    rw [← hvi]
    exact (comap_measurable _).mono le_sup_left le_rfl
  have hB_G : Measurable[G_fil st a act π k_i] (B_on st a act π i) := by
    intro S _
    have huniv : (B_on st a act π i) ⁻¹' S =
        (if none ∈ S then {p | ¬ (recOn st a act π i p).isSome} else ∅) ∪
        ⋃ (χ : (r : Fin (scanLen n)) → ((r : ℕ) < (k_i : ℕ)) → Bool)
          (_ : some (alg1EntryBefore π (fun j => if h : π.rank j < k_i then χ (π.rank j) h else false) i) ∈ S),
          {p | (recOn st a act π i p).isSome = true} ∩
          ⋂ (r : Fin (scanLen n)) (hr : (r : ℕ) < (k_i : ℕ)),
            {p | χ_on st a act π (scanVert π r) p = χ r hr} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_setOf_eq]
      by_cases hord : st.order p.1 = π
      · have hsome : (recOn st a act π i p).isSome = true := by simp [recOn, hord]
        have hB : B_on st a act π i p = some (alg1EntryBefore π (fun j => χ_on st a act π j p) i) := by
          simp [B_on, hord]
        have hleft_false : p ∉ (if none ∈ S then {p | ¬ (recOn st a act π i p).isSome = true} else ∅) := by
          split_ifs <;> simp [recOn, hord]
        simp only [hB, hleft_false, false_or]
        constructor
        · intro hp
          refine ⟨fun r _ => χ_on st a act π (scanVert π r) p, ?_, hsome, fun _ _ => rfl⟩
          have heq_eb : alg1EntryBefore π (fun j => if h : π.rank j < k_i then χ_on st a act π (scanVert π (π.rank j)) p else false) i =
              alg1EntryBefore π (fun j => χ_on st a act π j p) i := by
            funext j
            unfold alg1EntryBefore
            by_cases hj : π.rank j < π.rank i
            · simp [k_i, hj, scanVert_rank]
            · simp [k_i, hj]
          rw [heq_eb]; exact hp
        · rintro ⟨χ, hmem, _, hχ⟩
          have heq_eb : alg1EntryBefore π (fun j => χ_on st a act π j p) i =
              alg1EntryBefore π (fun j => if h : π.rank j < k_i then χ (π.rank j) h else false) i := by
            funext j; unfold alg1EntryBefore
            by_cases hj : π.rank j < π.rank i
            · simp [k_i, hj, ← hχ (π.rank j) hj, scanVert_rank]
            · simp [k_i, hj]
          rw [heq_eb]
          exact hmem
      · have hnone_some : (recOn st a act π i p).isSome = false := by simp [recOn, hord]
        have hB : B_on st a act π i p = none := by simp [B_on, hord]
        rw [hB]
        constructor
        · intro hmem
          left
          simp [hmem, recOn, hord]
        · rintro (hleft | ⟨_, _, hsome, _⟩)
          · by_cases hmem : none ∈ S
            · exact hmem
            · simp [hmem] at hleft
          · simp [hnone_some] at hsome
    rw [huniv]
    letI := G_fil st a act π k_i
    refine MeasurableSet.union ?_ ?_
    · split_ifs
      · exact (hrec_G (t := {o | o.isSome = true}) trivial).compl
      · exact @MeasurableSet.empty _ (G_fil st a act π k_i)
    · refine MeasurableSet.iUnion fun χ => MeasurableSet.iUnion fun _ => ?_
      refine (hrec_G (t := {o | o.isSome = true}) trivial).inter ?_
      refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun hr => ?_
      exact (χ_on_measurable_G st hinv a act π hr) (measurableSet_singleton _)
  -- Combine `hrec_G` and `hB_G` into `m_HBi ≤ G_fil`
  have hprod : @Measurable (alg1Step st a act).Ω
      (Option (VertexRecord n) × Option (Option (Fin n) → Option Bool))
      (G_fil st a act π k_i) ⊤ (fun p => (recOn st a act π i p, B_on st a act π i p)) := by
    intro S _
    have huniv : (fun p => (recOn st a act π i p, B_on st a act π i p)) ⁻¹' S =
        ⋃ (r : Option (VertexRecord n)) (eb : Option (Option (Fin n) → Option Bool))
          (_ : (r, eb) ∈ S),
          {p | recOn st a act π i p = r} ∩ {p | B_on st a act π i p = eb} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · intro hp; exact ⟨_, _, hp, rfl, rfl⟩
      · rintro ⟨r, eb, hmem, hr, heb⟩; rw [hr, heb]; exact hmem
    rw [huniv]
    letI := G_fil st a act π k_i
    refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun eb =>
      MeasurableSet.iUnion fun _ => ?_
    exact (hrec_G (t := {r}) trivial).inter
      (hB_G (t := {eb}) trivial)
  exact hprod.comap_le

include hinv in
lemma E_branch_measurable (i : Option (Fin n)) :
    @MeasurableSet (alg1Step st a act).Ω (alg1Step st a act).instMeasurableSpace
      (E_branch st a act π i) := by
  letI := (alg1Step st a act).instMeasurableSpace
  letI : MeasurableSpace (Option (Option (Fin n))) := ⊤
  have hW : Measurable (W_on st a act π (scanLen n)) := by
    let k : Fin (scanLen n) := ⟨scanLen n - 1, Nat.sub_lt (Fintype.card_pos) Nat.one_pos⟩
    -- Actually `W_on N` uses all `χ_on (scanVert π r)` which are measurable on `st'.Ω`!
    unfold W_on
    suffices h : ∀ (L : List (Option (Fin n))) (init : Option (Option (Fin n))),
        Measurable (fun p : (alg1Step st a act).Ω =>
          L.foldl (fun cur j => if χ_on st a act π j p then some j else cur) init) from
      h _ none
    intro L
    induction L with
    | nil => intro init; exact measurable_const
    | cons b bs ih =>
      intro init
      dsimp only [List.foldl_cons]
      have hite : (fun p : (alg1Step st a act).Ω =>
          List.foldl (fun cur j => if χ_on st a act π j p then some j else cur)
            (if χ_on st a act π b p then some b else init) bs) =
          (fun p => if χ_on st a act π b p then
            List.foldl (fun cur j => if χ_on st a act π j p then some j else cur) (some b) bs
            else List.foldl (fun cur j => if χ_on st a act π j p then some j else cur) init bs) := by
        funext p; by_cases hb : χ_on st a act π b p = true <;> simp [hb]
      rw [hite]
      exact Measurable.ite ((χ_on_measurable st hinv a act π b) (measurableSet_singleton true))
        (ih (some b)) (ih init)
  haveI : MeasurableSingletonClass (Option (Option (Fin n))) := ⟨fun _ => trivial⟩
  have hew : Measurable (fun p : (alg1Step st a act).Ω =>
      alg1EarlierWinner π (W_on st a act π (scanLen n) p) i) :=
    measurable_from_discrete (fun J => alg1EarlierWinner π J i) hW
  have h1 : MeasurableSet {p : (alg1Step st a act).Ω | st.order p.1 = π} :=
    sliceSet_measurable st hinv a act π
  have h2 : MeasurableSet {p : (alg1Step st a act).Ω |
      alg1EarlierWinner π (W_on st a act π (scanLen n) p) i ≠ none} :=
    (hew (measurableSet_singleton none)).compl
  exact h1.inter h2

include hinv in
lemma m_rec'_on_eq (i : Option (Fin n)) :
    m_rec'_on st a act π i =
      m_HBi st a act π i ⊔ MeasurableSpace.generateFrom {E_branch st a act π i} := by
  classical
  letI : MeasurableSpace (Option (VertexRecord n)) := ⊤
  letI : MeasurableSpace (Option (Option (Fin n) → Option Bool)) := ⊤
  letI : MeasurableSpace (Option (VertexRecord n) × Option (Option (Fin n) → Option Bool)) := ⊤
  refine le_antisymm ?_ (sup_le ?_ (MeasurableSpace.generateFrom_le ?_))
  · -- `m_rec'_on ≤ m_HBi ⊔ generateFrom {E_branch}`:
    -- Reconstruct `rec'_on` from `(recOn, B_on)` and `E_branch`
    let reconstruct : Option (VertexRecord n) × Option (Option (Fin n) → Option Bool) → Bool →
        Option (VertexRecord n) :=
      fun ⟨ro, bo⟩ is_e =>
        match ro, bo with
        | some r₀, some eb =>
          let ew := if is_e then
              ((List.ofFn (scanVert π)).take (π.rank i)).foldl
                (fun cur j => if eb j = some true then some j else cur) none
            else none
          some ⟨r₀.order, r₀.steps ++ [⟨eb, ew⟩]⟩
        | _, _ => none
    have h_rec_eq : ∀ p : (alg1Step st a act).Ω,
        rec'_on st a act π i p =
          reconstruct (recOn st a act π i p, B_on st a act π i p)
            (decide (p ∈ E_branch st a act π i)) := by
      intro p
      by_cases hord : st.order p.1 = π
      · have hp_slice : p ∈ sliceSet st a act π := hord
        simp only [rec'_on, recOn, B_on, hord, ↓reduceIte, reconstruct]
        congr 1
        refine congrArg (fun s => VertexRecord.mk (st.record p.1 i).order
          ((st.record p.1 i).steps ++ [s])) (congrArg₂ StepRecord.mk ?_ ?_)
        · rw [hord]
          funext j
          unfold alg1EntryBefore
          split_ifs <;> simp [χ_on_eq_on_slice st a act π _ hp_slice]
        · rw [hord, ← W_on_scanLen_eq_on_slice st a act π hp_slice]
          by_cases hE : p ∈ E_branch st a act π i
          · simp only [hE, decide_true, ↓reduceIte]
            rcases hE with ⟨_, hne⟩
            have h_ek := (earlierWinner_ne_none_iff st a act π).mp hne
            have hW_eq : W_on st a act π (scanLen n) p = W_on st a act π (π.rank i) p :=
              W_on_eq_of_Surv_on st a act π (π.rank i).isLt.le h_ek.1
            have h_eb_fold : ∀ (L : List (Option (Fin n))) (init : Option (Option (Fin n))),
                (∀ j ∈ L, π.rank j < π.rank i) →
                L.foldl (fun cur j => if alg1EntryBefore π (fun j => χ_on st a act π j p) i j = some true then some j else cur) init =
                L.foldl (fun cur j => if χ_on st a act π j p then some j else cur) init := by
              intro L
              induction L with
              | nil => intro _ _; rfl
              | cons b bs ih =>
                intro init hL
                dsimp only [List.foldl_cons]
                have hrank_lt : π.rank b < π.rank i := hL b (by simp)
                simp only [alg1EntryBefore, hrank_lt, ↓reduceIte, Option.some.injEq]
                exact ih _ (fun j hj => hL j (by simp [hj]))
            have h_eb_take : ((List.ofFn (scanVert π)).take (π.rank i)).foldl
                (fun cur j => if alg1EntryBefore π (fun j => χ_on st a act π j p) i j = some true then some j else cur) none =
                W_on st a act π (π.rank i) p := by
              refine h_eb_fold _ none (fun j hj => ?_)
              rcases List.mem_iff_getElem.mp hj with ⟨m, hm, hm_eq⟩
              have hm_lt : m < (π.rank i : ℕ) := by rw [List.length_take] at hm; omega
              rw [List.getElem_take, List.getElem_ofFn] at hm_eq
              rw [← hm_eq, rank_scanVert]
              exact hm_lt
            rw [hW_eq, h_eb_take]
            rcases Option.ne_none_iff_exists'.mp hne with ⟨u, hu⟩
            have h_char : ∀ m ≤ scanLen n, ∀ u',
                W_on st a act π m p = some u' → (π.rank u' : ℕ) < m := by
              intro m hm u' hu'
              induction m generalizing u' with
              | zero => simp [W_on] at hu'
              | succ m ih =>
                have hm_lt : m < scanLen n := hm
                rw [W_on_succ st a act π m hm_lt p] at hu'
                by_cases hχ : χ_on st a act π (scanVert π ⟨m, hm_lt⟩) p = true
                · simp only [hχ, ↓reduceIte, Option.some.injEq] at hu'
                  subst hu'; rw [rank_scanVert]; exact Nat.lt_succ_self m
                · simp only [hχ, ↓reduceIte] at hu'
                  exact Nat.lt_succ_of_lt (ih (Nat.le_of_succ_le hm) u' hu')
            -- `W_on (π.rank i) p` is either `none` or `some u` with `π.rank u < π.rank i`
            rcases hW_ki : W_on st a act π (π.rank i) p with _ | u'
            · rw [hW_eq, hW_ki] at hne; simp [alg1EarlierWinner] at hne
            · have hur : π.rank u' < π.rank i := h_char (π.rank i) (π.rank i).isLt.le u' hW_ki
              simp [alg1EarlierWinner, hur]
          · simp only [hE, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hnot : ¬ (alg1EarlierWinner π (W_on st a act π (scanLen n) p) i ≠ none) :=
              fun h => hE ⟨hord, h⟩
            exact not_not.mp hnot
      · simp [rec'_on, recOn, B_on, hord, reconstruct]
    let m_target := m_HBi st a act π i ⊔ MeasurableSpace.generateFrom {E_branch st a act π i}
    have hm1 : Measurable[m_target] (fun p => (recOn st a act π i p, B_on st a act π i p)) :=
      (comap_measurable _).mono le_sup_left le_rfl
    have hm2 : Measurable[m_target] (fun p => decide (p ∈ E_branch st a act π i)) := by
      have hEm : MeasurableSet[m_target] (E_branch st a act π i) :=
        (le_sup_right : MeasurableSpace.generateFrom {E_branch st a act π i} ≤ m_target) _
          (MeasurableSpace.measurableSet_generateFrom rfl)
      have hdec : (fun p => decide (p ∈ E_branch st a act π i)) =
          fun p => if p ∈ E_branch st a act π i then true else false := by
        funext p; by_cases hp : p ∈ E_branch st a act π i <;> simp [hp]
      rw [hdec]
      letI := m_target
      exact Measurable.ite hEm measurable_const measurable_const
    have hrec_m : Measurable[m_target] (rec'_on st a act π i) := by
      have heq : rec'_on st a act π i = fun p =>
          reconstruct (recOn st a act π i p, B_on st a act π i p)
            (decide (p ∈ E_branch st a act π i)) := funext h_rec_eq
      rw [heq]
      letI := m_target
      haveI : MeasurableSingletonClass
          (Option (VertexRecord n) × Option (Option (Fin n) → Option Bool)) := ⟨fun _ => trivial⟩
      exact measurable_of_countable_discrete (fun _ => measurable_from_top) hm1 hm2
    exact hrec_m.comap_le
  · -- `m_HBi ≤ m_rec'_on`:
    let ext_rec : Option (VertexRecord n) → Option (VertexRecord n) :=
      fun o => o.map (fun r' => ⟨r'.order, r'.steps.dropLast⟩)
    let ext_B : Option (VertexRecord n) → Option (Option (Fin n) → Option Bool) :=
      fun o => o.bind (fun r' => r'.steps.getLast?.map StepRecord.entryBefore)
    have hcomp : (fun p => (recOn st a act π i p, B_on st a act π i p)) =
        (fun o => (ext_rec o, ext_B o)) ∘ rec'_on st a act π i := by
      funext p
      by_cases hord : st.order p.1 = π
      · simp only [Function.comp_apply, rec'_on, recOn, B_on, hord, ↓reduceIte, ext_rec, ext_B,
          Option.map_some, Option.bind_some]
        change (_, _) = _
        have h_dl : ∀ (xs : List (StepRecord n)) (x : StepRecord n), (xs ++ [x]).dropLast = xs := by
          intro xs x
          induction xs with
          | nil => rfl
          | cons hd tl ih =>
            cases tl with
            | nil => rfl
            | cons hd2 tl2 =>
              change hd :: ((hd2 :: tl2) ++ [x]).dropLast = hd :: hd2 :: tl2
              exact congrArg (hd :: ·) ih
        have h_gl : ∀ (xs : List (StepRecord n)) (x : StepRecord n), (xs ++ [x]).getLast? = some x :=
          fun xs x => by rw [List.getLast?_eq_some_getLast (by simp), List.getLast_append_singleton]
        change (some (st.record p.1 i), some (alg1EntryBefore π (fun j => χ_on st a act π j p) i)) =
          (some ⟨(st.record p.1 i).order, ((st.record p.1 i).steps ++ _).dropLast⟩,
           ((st.record p.1 i).steps ++ _).getLast?.map StepRecord.entryBefore)
        rw [h_dl, h_gl]
        simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq]
        refine ⟨?_, ?_⟩
        · trivial
        · rw [hord]
          funext j; unfold alg1EntryBefore
          split_ifs <;> simp [χ_on_eq_on_slice st a act π _ hord]
      · simp [rec'_on, recOn, B_on, hord, ext_rec, ext_B]
    rw [m_HBi, hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  · -- `generateFrom {E_branch} ≤ m_rec'_on`:
    rintro _ rfl
    let is_eb : Option (VertexRecord n) → Bool := fun o =>
      match o with
      | none => false
      | some r' => match r'.steps.getLast? with | none => false | some s => decide (s.earlierWinner ≠ none)
    have hE_eq : E_branch st a act π i = rec'_on st a act π i ⁻¹' {o | is_eb o = true} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_setOf_eq, E_branch, rec'_on]
      by_cases hord : st.order p.1 = π
      · simp only [hord, ↓reduceIte, is_eb, true_and]
        have h_gl : ∀ (xs : List (StepRecord n)) (x : StepRecord n), (xs ++ [x]).getLast? = some x :=
          fun xs x => by rw [List.getLast?_eq_some_getLast (by simp), List.getLast_append_singleton]
        change (alg1EarlierWinner π (W_on st a act π (scanLen n) p) i ≠ none) ↔
          (match ((st.record p.1 i).steps ++
            [StepRecord.mk
              (alg1EntryBefore (st.order p.1) (alg1EntryBit st act p.1 p.2.1 p.2.2) i)
              (alg1EarlierWinner (st.order p.1) (alg1Winner st act p.1 p.2.1 p.2.2) i)]).getLast? with
           | none => false
           | some s => decide (s.earlierWinner ≠ none)) = true
        rw [h_gl]
        simp only [decide_eq_true_eq, hord, W_on_scanLen_eq_on_slice st a act π hord]
      · simp [hord, is_eb]
    rw [hE_eq]
    exact ⟨{o | is_eb o = true}, trivial, rfl⟩

include hinv in
lemma m_rec'_on_le_rec' (i : Option (Fin n)) :
    m_rec'_on st a act π i ≤
      MeasurableSpace.comap (fun p : (alg1Step st a act).Ω => (alg1Step st a act).record p i) inferInstance := by
  let f : VertexRecord n → Option (VertexRecord n) := fun r' =>
    if r'.order = π then some r' else none
  have hcomp : rec'_on st a act π i = f ∘ (fun p => (alg1Step st a act).record p i) := by
    funext p
    simp only [Function.comp_apply, rec'_on, f]
    have hord : ((alg1Step st a act).record p i).order = st.order p.1 := hinv.order_eq p.1 i
    rw [hord]
  rw [m_rec'_on, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono le_top

include hinv in
lemma inter_sliceSet_mem_m_rec'_on (i : Option (Fin n)) {B : Set (alg1Step st a act).Ω}
    (hB : MeasurableSet[MeasurableSpace.comap (fun p => (alg1Step st a act).record p i) inferInstance] B) :
    MeasurableSet[m_rec'_on st a act π i] (B ∩ sliceSet st a act π) := by
  rcases hB with ⟨T, _, rfl⟩
  let T' : Set (Option (VertexRecord n)) := some '' T
  have heq : ((fun p : (alg1Step st a act).Ω => (alg1Step st a act).record p i) ⁻¹' T) ∩ sliceSet st a act π =
      rec'_on st a act π i ⁻¹' T' := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, sliceSet, rec'_on, T', Set.mem_image]
    by_cases hord : st.order p.1 = π
    · simp [hord]
    · simp [hord]
  rw [heq]
  exact ⟨T', trivial, rfl⟩

end ScanSetup

end Proof_lem_4_2_Race2
end UL
