import UL.Stmt.clm_v2
import UL.Stmt.clm_v1
import UL.Stmt.clm_e1
import UL.Stmt.clm_e2
import UL.Stmt.clm_e3
set_option autoImplicit false

namespace UL

section Helpers

open MeasureTheory Filter

private lemma permanentOrder_ext {W : Type*} [Fintype W] {a b : PermanentOrder W}
    (h1 : a.rank = b.rank) (h2 : a.keyClass = b.keyClass) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

private lemma alg1PredMass_eq_predecessorMass {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (π : PermanentOrder V) (i : V) :
    alg1PredMass d π i = predecessorMass d π.precedes i := by
  unfold alg1PredMass predecessorMass PermanentOrder.precedes
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [lt_self_iff_false, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> rfl

private lemma sum_fin_getElem (l : List ℝ) : ∑ j : Fin l.length, l[j] = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [Fin.sum_univ_succ, ih]

private lemma map_univ_fin_getElem (l : List ℝ) :
    (Finset.univ : Finset (Fin l.length)).val.map (fun j => l[j]) = (l : Multiset ℝ) := by
  rw [Fin.univ_def, Multiset.map_coe, Multiset.coe_eq_coe]
  suffices h : (List.finRange l.length).map (fun j : Fin l.length => l[j]) = l by rw [h]
  induction l with
  | nil => simp
  | cons a t ih => simp [List.finRange_succ, List.map_map, Function.comp_def, ih]

private lemma posRivals_sum (r : List ℝ) (hr : ∀ x ∈ r, 0 ≤ x) :
    (ClmV2.posRivals r).sum = r.sum := by
  induction r with
  | nil => simp [ClmV2.posRivals]
  | cons a t ih =>
    have ha : 0 ≤ a := hr a List.mem_cons_self
    have ht : ∀ x ∈ t, 0 ≤ x := fun x hx => hr x (List.mem_cons_of_mem a hx)
    simp only [ClmV2.posRivals, List.filter_cons, decide_eq_true_eq] at ih ⊢
    split_ifs with h
    · simp only [List.sum_cons, ih ht]
    · have ha0 : a = 0 := le_antisymm (not_lt.mp h) ha
      simp only [List.sum_cons, ha0, zero_add, ih ht]

private lemma listProfile_mem_stdSimplex {t : ℝ} {r : List ℝ}
    (ht : 0 ≤ t) (hr : ∀ x ∈ r, 0 ≤ x) (hsum : t + r.sum = 1) :
    ClmV2.listProfile t r ∈ stdSimplex ℝ (Option (Fin (ClmV2.posRivals r).length)) := by
  refine ⟨fun j => ?_, ?_⟩
  · cases j with
    | none => exact ht
    | some j =>
      have hmem : (ClmV2.posRivals r)[j] ∈ ClmV2.posRivals r := List.getElem_mem j.isLt
      simp only [ClmV2.posRivals, List.mem_filter, decide_eq_true_eq] at hmem
      exact hmem.2.le
  · rw [Fintype.sum_option]
    simp only [ClmV2.listProfile]
    rw [sum_fin_getElem, posRivals_sum r hr, hsum]

private lemma filter_ne_zero_posRivals (r : List ℝ) (hr : ∀ x ∈ r, 0 ≤ x) :
    (open Classical in (ClmV2.posRivals r).filter (fun x => decide (x ≠ 0)) =
      r.filter (fun x => decide (x ≠ 0))) := by
  induction r with
  | nil => simp [ClmV2.posRivals]
  | cons a t ih =>
    have ha : 0 ≤ a := hr a List.mem_cons_self
    have ih' := ih fun x hx => hr x (List.mem_cons_of_mem a hx)
    unfold ClmV2.posRivals at ih' ⊢
    by_cases h1 : 0 < a
    · have h2 : a ≠ 0 := h1.ne'
      rw [List.filter_cons, if_pos (decide_eq_true h1),
        List.filter_cons, if_pos (decide_eq_true h2),
        List.filter_cons, if_pos (decide_eq_true h2), ih']
    · have h2 : a = 0 := le_antisymm (not_lt.mp h1) ha
      subst h2
      rw [List.filter_cons, if_neg (by simp),
        List.filter_cons, if_neg (by simp), ih']

private lemma rivalList_listProfile (t : ℝ) (r : List ℝ) :
    rivalList (ClmV2.listProfile t r) none = (ClmV2.posRivals r : Multiset ℝ) := by
  have herase : (Finset.univ : Finset (Option (Fin (ClmV2.posRivals r).length))).erase none =
      Finset.univ.map ⟨some, Option.some_injective _⟩ := by
    ext x
    cases x <;> simp
  unfold rivalList
  rw [herase, Finset.map_val, Multiset.map_map]
  simp only [Function.comp_def, Function.Embedding.coeFn_mk, ClmV2.listProfile]
  exact map_univ_fin_getElem (ClmV2.posRivals r)

private lemma rivalList_comp_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (d : V → ℝ) (i : V) :
    rivalList (d ∘ e.symm) (e i) = rivalList d i := by
  unfold rivalList
  have her : (Finset.univ : Finset W).erase (e i) =
      (Finset.univ.erase i).map e.toEmbedding := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hw
      exact ⟨e.symm w, fun h => hw (by rw [← h, e.apply_symm_apply]), e.apply_symm_apply w⟩
    · rintro ⟨v, hv, rfl⟩ h
      exact hv (e.injective h)
  rw [her, Finset.map_val, Multiset.map_map]
  simp [Function.comp_def]

private lemma rivalList_listProfile_comp_filter {W : Type*} [Fintype W] [DecidableEq W]
    (t : ℝ) (r : List ℝ) (hr : ∀ x ∈ r, 0 ≤ x)
    (e : Option (Fin (ClmV2.posRivals r).length) ≃ W) :
    (open Classical in
      (rivalList (ClmV2.listProfile t r ∘ e.symm) (e none)).filter (· ≠ 0) =
        (r : Multiset ℝ).filter (· ≠ 0)) := by
  rw [rivalList_comp_equiv, rivalList_listProfile]
  simp only [Multiset.filter_coe]
  congr 1
  exact filter_ne_zero_posRivals r hr

private lemma meshTestPasses_interp_s {V : Type*} [Fintype V] [DecidableEq V]
    {T : CostTable} {i : V} {d : V → ℝ} {Z : PermanentOrder V → ℝ → ℝ}
    {b s σ : ℝ} (hb : b < 1) (hs : s ∈ Set.Icc (0 : ℝ) (1 - b))
    (h0 : meshTestPasses T i d Z b 0 σ)
    (h1 : meshTestPasses T i d Z b (1 - b) σ) :
    meshTestPasses T i d Z b s σ := by
  intro q hq X hX ν hν B hB
  have h0' := h0 q hq X hX ν hν B hB
  have h1' := h1 q hq X hX ν hν B hB
  unfold lawTestValueWithGamma testValueFromExpWithGamma at h0' h1' ⊢
  dsimp only at h0' h1' ⊢
  set G := σ * (lawExpectedGain Z ν - targetGamma * b)
  set O := (rivalsOf i).sup' _ (fun A => lawRivalExpectedCost T q i ν A) - T.evalBaseline q * X
  set N := lawPosteriorExpectedCost T q i d Z ν σ B -
    T.evalBaseline (exposureUpdate q (d i) σ) * indepCoverageUpdate X (d i) σ
  nlinarith [hs.1, hs.2]

private lemma sec7BandOf_eq_of_halfOpen {k : Fin 8} {t : ℝ} (hk : sec7BandHalfOpen k t) :
    sec7BandOf t = k := by
  rcases hk with ⟨hlo, hhi⟩
  fin_cases k <;> simp only [sec7BandOf, sec7Table] at hlo hhi ⊢ <;>
    norm_num at hlo hhi <;>
    apply Fin.ext
  · rw [if_pos (by norm_num; linarith)]; rfl
  · rw [if_neg (by norm_num; linarith), if_pos (by norm_num; linarith)]; rfl
  · rw [if_neg (by norm_num; linarith), if_neg (by norm_num; linarith),
      if_pos (by norm_num; linarith)]; rfl
  · rw [if_neg (by norm_num; linarith), if_neg (by norm_num; linarith),
      if_neg (by norm_num; linarith), if_pos (by norm_num; linarith)]; rfl
  · rw [if_neg (by norm_num; linarith), if_neg (by norm_num; linarith),
      if_neg (by norm_num; linarith), if_neg (by norm_num; linarith),
      if_pos (by norm_num; linarith)]; rfl
  · rw [if_neg (by norm_num; linarith), if_neg (by norm_num; linarith),
      if_neg (by norm_num; linarith), if_neg (by norm_num; linarith),
      if_neg (by norm_num; linarith), if_pos (by norm_num; linarith)]; rfl
  · rw [if_neg (by norm_num; linarith), if_neg (by norm_num; linarith),
      if_neg (by norm_num; linarith), if_neg (by norm_num; linarith),
      if_neg (by norm_num; linarith), if_neg (by norm_num; linarith),
      if_pos (by norm_num; linarith)]; rfl
  · rw [if_neg (by norm_num; linarith), if_neg (by norm_num; linarith),
      if_neg (by norm_num; linarith), if_neg (by norm_num; linarith),
      if_neg (by norm_num; linarith), if_neg (by norm_num; linarith),
      if_neg (by norm_num; linarith)]; rfl

private lemma uniformUnitMeasure_isProb : IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_ <;> simp [Real.volume_Icc]

private lemma uniformUnitMeasure_noAtoms : NoAtoms uniformUnitMeasure := by
  refine ⟨fun x => ?_⟩
  unfold uniformUnitMeasure ProbabilityTheory.cond
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x),
    measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]

private lemma keyMeasureWithPhantom_isProb (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasureWithPhantom V) := by
  haveI := uniformUnitMeasure_isProb
  haveI : IsProbabilityMeasure (keyMeasure V) := by dsimp [keyMeasure]; infer_instance
  dsimp [keyMeasureWithPhantom]
  infer_instance

private lemma strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n}
    (hf : StrictMono f) (hbij : Function.Bijective f) : ∀ k : Fin n, f k = k := by
  have hle : ∀ k : Fin n, (k : ℕ) ≤ (f k : ℕ) := fun k => hf.id_le k
  have hsum : ∑ k : Fin n, (k : ℕ) = ∑ k : Fin n, (f k : ℕ) :=
    (Equiv.sum_comp (Equiv.ofBijective f hbij) (fun k : Fin n => (k : ℕ))).symm
  have heq := (Finset.sum_eq_sum_iff_of_le (fun k _ => hle k)).mp hsum
  intro k
  exact Fin.ext (heq k (Finset.mem_univ k)).symm

private lemma permanentOrderOfKeys_precedes_iff {W : Type*} [Fintype W]
    {θ : W → ℝ} (hinj : Function.Injective θ) (a b : W) :
    (permanentOrderOfKeys θ).precedes a b ↔ θ a < θ b := by
  let e₀ := Fintype.equivFin W
  let f : W → Lex (ℝ × Fin (Fintype.card W)) := fun v => toLex (θ v, e₀ v)
  have hf : Function.Injective f := fun x y h =>
    e₀.injective (Prod.ext_iff.mp (ofLex.injective h)).2
  letI : LinearOrder W := LinearOrder.lift' f hf
  have h1 : (permanentOrderOfKeys θ).precedes a b ↔ a < b := by
    change (monoEquivOfFin W rfl).symm a < (monoEquivOfFin W rfl).symm b ↔ a < b
    exact (monoEquivOfFin W rfl).symm.lt_iff_lt
  rw [h1]
  change f a < f b ↔ θ a < θ b
  rw [Prod.Lex.lt_iff]
  constructor
  · rintro (h | ⟨heq, hlt⟩)
    · exact h
    · have hab := hinj heq
      subst hab
      exact (lt_irrefl _ hlt).elim
  · exact Or.inl

private def pullbackOrder {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (π : PermanentOrder W) : PermanentOrder V where
  rank := e.trans (π.rank.trans (finCongr (Fintype.card_congr e.symm)))
  keyClass := π.keyClass ∘ e
  mono := fun h => π.mono h

private lemma permanentOrderOfKeys_comp_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) {θ : W → ℝ} (hinj : Function.Injective θ) :
    permanentOrderOfKeys (θ ∘ e) = pullbackOrder e (permanentOrderOfKeys θ) := by
  refine permanentOrder_ext ?_ rfl
  let rk₁ := (permanentOrderOfKeys (θ ∘ e)).rank
  let rk₂ := (pullbackOrder e (permanentOrderOfKeys θ)).rank
  have hsm : StrictMono (rk₁ ∘ rk₂.symm) := by
    intro x y hxy
    set a := rk₂.symm x
    set b := rk₂.symm y
    have h1 : rk₂ a < rk₂ b := by simpa [a, b] using hxy
    have h2 : (permanentOrderOfKeys θ).precedes (e a) (e b) := h1
    have h3 : θ (e a) < θ (e b) := (permanentOrderOfKeys_precedes_iff hinj _ _).mp h2
    exact (permanentOrderOfKeys_precedes_iff (hinj.comp e.injective) a b).mpr h3
  apply Equiv.ext
  intro v
  simpa [rk₁, rk₂] using strictMono_fin_eq_id hsm (rk₁.bijective.comp rk₂.symm.bijective) (rk₂ v)

private def withPhantomCongr {V W : Type*} (e : V ≃ W) : WithPhantom V ≃ WithPhantom W where
  toFun
    | .base v => .base (e v)
    | .phantom => .phantom
  invFun
    | .base w => .base (e.symm w)
    | .phantom => .phantom
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

private def keyWithPhantomCongr {V W : Type*} (e : V ≃ W) :
    ((W → ℝ) × ℝ) ≃ᵐ ((V → ℝ) × ℝ) where
  toFun p := (p.1 ∘ e, p.2)
  invFun p := (p.1 ∘ e.symm, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun :=
    (measurable_pi_lambda _ fun v => (measurable_pi_apply (e v)).comp measurable_fst).prodMk
      measurable_snd
  measurable_invFun :=
    (measurable_pi_lambda _ fun w => (measurable_pi_apply (e.symm w)).comp measurable_fst).prodMk
      measurable_snd

private lemma measurePreserving_keyWithPhantomCongr {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) :
    MeasurePreserving (keyWithPhantomCongr e)
      (keyMeasureWithPhantom W) (keyMeasureWithPhantom V) := by
  haveI := uniformUnitMeasure_isProb
  haveI : IsProbabilityMeasure (keyMeasure W) := by dsimp [keyMeasure]; infer_instance
  haveI : IsProbabilityMeasure (keyMeasure V) := by dsimp [keyMeasure]; infer_instance
  have hmp : MeasurePreserving (fun θ : W → ℝ => θ ∘ e) (keyMeasure W) (keyMeasure V) := by
    have hm : Measurable (fun θ : W → ℝ => θ ∘ e) :=
      measurable_pi_lambda _ fun v => measurable_pi_apply (e v)
    refine ⟨hm, ?_⟩
    dsimp only [keyMeasure]
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have hpre : (fun θ : W → ℝ => θ ∘ e) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun w : W => s (e.symm w)) := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
      exact ⟨fun h w => by simpa using h (e.symm w), fun h v => by simpa using h (e v)⟩
    rw [hpre, Measure.pi_pi]
    exact Fintype.prod_equiv e.symm _ _ fun _ => rfl
  exact hmp.prod (MeasurePreserving.id _)

private lemma measurable_extendKeysWithPhantom {W : Type*} :
    Measurable (fun p : (W → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) := by
  refine measurable_pi_lambda _ fun w => ?_
  cases w with
  | base v => exact (measurable_pi_apply v).comp measurable_fst
  | phantom => exact measurable_snd

private lemma measurePreserving_extendKeys {W : Type*} [Fintype W] :
    MeasurePreserving (fun p : (W → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2)
      (keyMeasureWithPhantom W) (keyMeasure (WithPhantom W)) := by
  haveI := uniformUnitMeasure_isProb
  haveI : IsProbabilityMeasure (keyMeasure W) := by dsimp [keyMeasure]; infer_instance
  refine ⟨measurable_extendKeysWithPhantom, ?_⟩
  dsimp only [keyMeasure]
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_extendKeysWithPhantom (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (W → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun x : W => s (.base x)) ×ˢ s .phantom := by
    ext ⟨θ, θ_ph⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h; exact ⟨fun x => h (.base x), h .phantom⟩
    · rintro ⟨hb, hp⟩ w
      cases w with
      | base x => exact hb x
      | phantom => exact hp
  rw [hpre, keyMeasureWithPhantom, Measure.prod_prod, keyMeasure, Measure.pi_pi]
  rw [← Fintype.prod_equiv (WithPhantom.equivOption W).symm
    (fun o : Option W => uniformUnitMeasure (s ((WithPhantom.equivOption W).symm o)))
    (fun w => uniformUnitMeasure (s w)) (fun _ => rfl), Fintype.prod_option]
  exact mul_comm _ _

private lemma ae_injective_extendKeys {W : Type*} [Fintype W] [DecidableEq W] :
    ∀ᵐ p : (W → ℝ) × ℝ ∂keyMeasureWithPhantom W,
      Function.Injective (extendKeysWithPhantom p.1 p.2) := by
  haveI := uniformUnitMeasure_isProb
  haveI := uniformUnitMeasure_noAtoms
  haveI := keyMeasureWithPhantom_isProb W
  rw [ae_iff]
  have hsub : {p : (W → ℝ) × ℝ | ¬ Function.Injective (extendKeysWithPhantom p.1 p.2)} ⊆
      ⋃ a : WithPhantom W, ⋃ b : WithPhantom W, ⋃ _ : a ≠ b,
        {p | extendKeysWithPhantom p.1 p.2 a = extendKeysWithPhantom p.1 p.2 b} := by
    intro p hp
    simp only [Set.mem_setOf_eq, Function.Injective, not_forall] at hp
    rcases hp with ⟨a, b, hab, hne⟩
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hne, hab⟩⟩⟩
  refine measure_mono_null hsub
    (measure_iUnion_null fun a => measure_iUnion_null fun b => measure_iUnion_null fun hab => ?_)
  have hmp2 : MeasurePreserving (fun θ : WithPhantom W → ℝ => (θ a, θ b))
      (keyMeasure (WithPhantom W)) (uniformUnitMeasure.prod uniformUnitMeasure) := by
    have hm : Measurable (fun θ : WithPhantom W → ℝ => (θ a, θ b)) :=
      (measurable_pi_apply a).prodMk (measurable_pi_apply b)
    refine ⟨hm, (Measure.prod_eq fun s t hs ht => ?_).symm⟩
    rw [Measure.map_apply hm (hs.prod ht)]
    let F : WithPhantom W → Set ℝ := fun w => if w = a then s else if w = b then t else Set.univ
    have hpre : (fun θ : WithPhantom W → ℝ => (θ a, θ b)) ⁻¹' (s ×ˢ t) = Set.univ.pi F := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, F]
      constructor
      · rintro ⟨ha, hb⟩ w; split_ifs with h1 h2 <;> simp_all
      · intro h
        exact ⟨by simpa using h a, by simpa [hab.symm] using h b⟩
    rw [hpre, keyMeasure, Measure.pi_pi,
      ← Finset.prod_subset (Finset.subset_univ ({a, b} : Finset (WithPhantom W)))]
    · rw [Finset.prod_pair hab]; simp [F, hab.symm]
    · intro w _ hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      simp [F, hw.1, hw.2]
  have hmp := hmp2.comp measurePreserving_extendKeys
  have hdiag : (uniformUnitMeasure.prod uniformUnitMeasure) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    simp
  have hmeas : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  simpa [Function.comp_def, Set.preimage, hdiag] using hmp.measure_preimage hmeas.nullMeasurableSet

private lemma meshTestPasses_congr_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W)
    {γ : ℝ} {T : CostTable} {i : V} {d : V → ℝ} {fZ : ℝ → ℝ → ℝ} {b s σ : ℝ}
    (hW : meshTestPassesWithGamma γ T (e i) (d ∘ e.symm)
      (fun π => fZ (alg1PredMass (d ∘ e.symm) π (e i))) b s σ) :
    meshTestPassesWithGamma γ T i d
      (fun π => fZ (alg1PredMass d π i)) b s σ := by
  intro q hq X hX ν hν B hB
  let ePh := withPhantomCongr e
  let ν' : PermanentOrder (WithPhantom W) → Measure ℝ :=
    fun πExt' => ν (pullbackOrder ePh πExt')
  have hν' : ∀ πExt', IsMeshLawFor q X (ν' πExt') := fun πExt' => hν _
  have hriv : rivalsOf (e i) = (rivalsOf i).map ePh.toEmbedding := by
    ext x
    simp only [rivalsOf, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro hx
      exact ⟨ePh.symm x, fun h => hx (by rw [← ePh.apply_symm_apply x, h]; rfl),
        ePh.apply_symm_apply x⟩
    · rintro ⟨a, ha, rfl⟩ h
      exact ha (ePh.injective (by simpa [ePh, withPhantomCongr] using h))
  have hB' : ePh B ∈ rivalsOf (e i) := by rw [hriv]; exact Finset.mem_map_of_mem _ hB
  have hmp := measurePreserving_keyWithPhantomCongr e
  have hemb := (keyWithPhantomCongr e).measurableEmbedding
  have hae := ae_injective_extendKeys (W := W)
  have hext_eq : ∀ (p : (W → ℝ) × ℝ),
      Function.Injective (extendKeysWithPhantom p.1 p.2) →
      extendedPermanentOrder (p.1 ∘ e) p.2 =
        pullbackOrder ePh (extendedPermanentOrder p.1 p.2) := by
    intro p hinj
    unfold extendedPermanentOrder
    have hcomp : extendKeysWithPhantom (p.1 ∘ e) p.2 =
        extendKeysWithPhantom p.1 p.2 ∘ ePh := by
      funext x; cases x <;> rfl
    rw [hcomp]
    exact permanentOrderOfKeys_comp_equiv ePh hinj
  have hbase_inj : ∀ (p : (W → ℝ) × ℝ),
      Function.Injective (extendKeysWithPhantom p.1 p.2) → Function.Injective p.1 := by
    intro p hinj x y hxy
    have := hinj (a₁ := .base x) (a₂ := .base y) hxy
    cases this; rfl
  have hpred_eq : ∀ (p : (W → ℝ) × ℝ),
      Function.Injective (extendKeysWithPhantom p.1 p.2) →
      alg1PredMass d (permanentOrderOfKeys (p.1 ∘ e)) i =
        alg1PredMass (d ∘ e.symm) (permanentOrderOfKeys p.1) (e i) := by
    intro p hinj
    have hbi := hbase_inj p hinj
    unfold alg1PredMass
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hiff : (permanentOrderOfKeys (p.1 ∘ e)).rank v <
        (permanentOrderOfKeys (p.1 ∘ e)).rank i ↔
        (permanentOrderOfKeys p.1).rank (e v) < (permanentOrderOfKeys p.1).rank (e i) := by
      change (permanentOrderOfKeys (p.1 ∘ e)).precedes v i ↔
        (permanentOrderOfKeys p.1).precedes (e v) (e i)
      rw [permanentOrderOfKeys_precedes_iff (hbi.comp e.injective),
        permanentOrderOfKeys_precedes_iff hbi]
      rfl
    simp [hiff]
  have hri_eq : ∀ (p : (W → ℝ) × ℝ) (A : WithPhantom V),
      Function.Injective (extendKeysWithPhantom p.1 p.2) →
      rivalIndicatorWithPhantom (permanentOrderOfKeys (p.1 ∘ e)) (p.1 ∘ e) p.2 A i =
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 (ePh A) (e i) := by
    intro p A hinj
    have hbi := hbase_inj p hinj
    cases A with
    | base j =>
      change (open Classical in
          if (permanentOrderOfKeys (p.1 ∘ e)).precedes j i then (1 : Fin 2) else 0) =
        (open Classical in
          if (permanentOrderOfKeys p.1).precedes (e j) (e i) then (1 : Fin 2) else 0)
      have hiff : (permanentOrderOfKeys (p.1 ∘ e)).precedes j i ↔
          (permanentOrderOfKeys p.1).precedes (e j) (e i) := by
        rw [permanentOrderOfKeys_precedes_iff (hbi.comp e.injective),
          permanentOrderOfKeys_precedes_iff hbi]
        rfl
      by_cases h1 : (permanentOrderOfKeys (p.1 ∘ e)).precedes j i
      · rw [if_pos h1, if_pos (hiff.mp h1)]
      · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h))]
    | phantom => rfl
  have hGain : lawExpectedGain (fun π => fZ (alg1PredMass d π i)) ν =
      lawExpectedGain (fun π => fZ (alg1PredMass (d ∘ e.symm) π (e i))) ν' := by
    unfold lawExpectedGain
    rw [← hmp.integral_comp hemb]
    refine integral_congr_ae (hae.mono fun p hinj => ?_)
    simp only [keyWithPhantomCongr, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      hpred_eq p hinj, hext_eq p hinj, ν']
  have hOld : ∀ A : WithPhantom V,
      lawRivalExpectedCost T q i ν A = lawRivalExpectedCost T q (e i) ν' (ePh A) := by
    intro A
    unfold lawRivalExpectedCost
    rw [← hmp.integral_comp hemb]
    refine integral_congr_ae (hae.mono fun p hinj => ?_)
    have hkc : (permanentOrderOfKeys (p.1 ∘ e)).keyClass i =
        (permanentOrderOfKeys p.1).keyClass (e i) := rfl
    simp only [keyWithPhantomCongr, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      hkc, hri_eq p A hinj, hext_eq p hinj, ν']
  have hsup : (rivalsOf i).sup'
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
        (lawRivalExpectedCost T q i ν) =
      (rivalsOf (e i)).sup'
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
        (lawRivalExpectedCost T q (e i) ν') := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun A hA => ?_
      rw [hOld A]
      exact Finset.le_sup' (lawRivalExpectedCost T q (e i) ν')
        (by rw [hriv]; exact Finset.mem_map_of_mem _ hA)
    · refine Finset.sup'_le _ _ fun A' hA' => ?_
      rw [hriv, Finset.mem_map] at hA'
      rcases hA' with ⟨A, hA, rfl⟩
      rw [Equiv.toEmbedding_apply, ← hOld A]
      exact Finset.le_sup' (lawRivalExpectedCost T q i ν) hA
  have hPost : lawPosteriorExpectedCost T q i d (fun π => fZ (alg1PredMass d π i)) ν σ B =
      lawPosteriorExpectedCost T q (e i) (d ∘ e.symm)
        (fun π => fZ (alg1PredMass (d ∘ e.symm) π (e i))) ν' σ (ePh B) := by
    unfold lawPosteriorExpectedCost
    rw [← hmp.integral_comp hemb]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    refine integral_congr_ae (hae.mono fun p hinj => ?_)
    have hkc : (permanentOrderOfKeys (p.1 ∘ e)).keyClass i =
        (permanentOrderOfKeys p.1).keyClass (e i) := rfl
    simp only [keyWithPhantomCongr, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      hkc, hpred_eq p hinj, hri_eq p B hinj, hext_eq p hinj, ν']
  have hres := hW q hq X hX ν' hν' (ePh B) hB'
  unfold lawTestValueWithGamma testValueFromExpWithGamma at hres ⊢
  dsimp only at hres ⊢
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at hres
  rwa [hGain, hsup, hPost]

private lemma measurable_permanentOrderOfKeys {W : Type*} [Fintype W] :
    Measurable (permanentOrderOfKeys (V := W)) := by
  refine measurable_to_countable' fun π => ?_
  let e₀ : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  have hchar : permanentOrderOfKeys ⁻¹' ({π} : Set (PermanentOrder W)) =
      (⋂ w : W, {θ : W → ℝ | keyClassOfKey (θ w) = π.keyClass w}) ∩
      (⋂ p : {p : W × W // π.rank p.1 < π.rank p.2},
        {θ : W → ℝ | θ p.1.1 < θ p.1.2 ∨ (θ p.1.1 = θ p.1.2 ∧ e₀ p.1.1 < e₀ p.1.2)}) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_setOf_eq, Subtype.forall, Prod.forall]
    let f : W → Lex (ℝ × Fin (Fintype.card W)) := fun v => toLex (θ v, e₀ v)
    have h_inj : Function.Injective f := fun a b hab =>
      e₀.injective (Prod.ext_iff.mp (ofLex.injective hab)).2
    letI : LinearOrder W := LinearOrder.lift' f h_inj
    have hlt_iff : ∀ a b : W, a < b ↔ θ a < θ b ∨ (θ a = θ b ∧ e₀ a < e₀ b) := fun a b => by
      change f a < f b ↔ _
      exact Prod.Lex.lt_iff
    constructor
    · rintro rfl
      refine ⟨fun _ => rfl, fun a b hab => ?_⟩
      change (monoEquivOfFin W rfl).symm a < (monoEquivOfFin W rfl).symm b at hab
      exact (hlt_iff a b).mp ((monoEquivOfFin W rfl).symm.lt_iff_lt.mp hab)
    · rintro ⟨hcls, hord⟩
      refine permanentOrder_ext ?_ (funext hcls)
      let rk := (permanentOrderOfKeys θ).rank
      have hsm : StrictMono (rk ∘ π.rank.symm) := by
        intro x y hxy
        have h1 : π.rank (π.rank.symm x) < π.rank (π.rank.symm y) := by simpa using hxy
        have h2 : π.rank.symm x < π.rank.symm y := (hlt_iff _ _).mpr (hord _ _ h1)
        change (monoEquivOfFin W rfl).symm (π.rank.symm x) <
          (monoEquivOfFin W rfl).symm (π.rank.symm y)
        exact (monoEquivOfFin W rfl).symm.strictMono h2
      apply Equiv.ext
      intro w
      simpa [rk] using strictMono_fin_eq_id hsm (rk.bijective.comp π.rank.symm.bijective) (π.rank w)
  rw [hchar]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun w => ?_
    have hkc : Measurable keyClassOfKey := by
      unfold keyClassOfKey
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
          (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
            measurable_const))
    exact (hkc.comp (measurable_pi_apply w)) (measurableSet_singleton _)
  · refine MeasurableSet.iInter fun p => MeasurableSet.union ?_ ?_
    · exact measurableSet_lt (measurable_pi_apply p.1.1) (measurable_pi_apply p.1.2)
    · exact (measurableSet_eq_fun (measurable_pi_apply p.1.1) (measurable_pi_apply p.1.2)).inter
        (MeasurableSet.const _)

private lemma continuous_meshInterp (f : ℕ → ℝ) : Continuous (meshInterp f) := by
  unfold meshInterp
  refine continuous_finset_sum _ fun k _ =>
    continuous_const.mul (continuous_const.max (continuous_const.sub
      ((continuous_const.mul continuous_id).sub continuous_const).abs))

private lemma abs_meshInterp_le (f : ℕ → ℝ) (u : ℝ) :
    |meshInterp f u| ≤ ∑ k ∈ Finset.range (meshN + 1), |f k| := by
  unfold meshInterp
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  have h1 : |max (0 : ℝ) (1 - |((meshN : ℝ) * u - (k : ℝ))|)| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [abs_nonneg ((meshN : ℝ) * u - (k : ℝ))])
  nlinarith [abs_nonneg (f k)]

private lemma continuous_costEval (T : CostTable) (τ : Fin 4) (e : Fin 2) (q : ℝ) :
    Continuous (fun u => T.eval τ e q u) := by
  unfold CostTable.eval exposureInterp CostTable.evalAtKnot
  split_ifs
  · exact continuous_meshInterp _
  · exact continuous_meshInterp _
  · refine continuous_finset_sum _ fun j _ => ?_
    split_ifs
    · exact (continuous_const.mul (continuous_meshInterp _)).add
        (continuous_const.mul (continuous_meshInterp _))
    · exact continuous_const

private lemma abs_exposureInterp_le (q M : ℝ) (hM : 0 ≤ M) (g : Fin 12 → ℝ)
    (hg : ∀ j, |g j| ≤ M) :
    |exposureInterp g q| ≤
      (1 + ∑ j : Fin 11,
        (|1 - (q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)| +
         |(q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)|)) * M := by
  set S : ℝ := ∑ j : Fin 11,
    (|1 - (q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)| +
     |(q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)|)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  unfold exposureInterp
  split_ifs
  · nlinarith [hg 0]
  · nlinarith [hg 11]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∑ j : Fin 11,
        |if exposureKnot j.castSucc ≤ q ∧ q < exposureKnot j.succ then
          (1 - (q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)) *
            g j.castSucc +
          (q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc) *
            g j.succ
        else 0| ≤ S * M := by
      rw [show S * M = ∑ j : Fin 11,
        (|1 - (q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)| +
         |(q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)|) * M from
        Finset.sum_mul _ _ _]
      refine Finset.sum_le_sum fun j _ => ?_
      set w := (q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)
      split_ifs
      · calc |(1 - w) * g j.castSucc + w * g j.succ|
            ≤ |(1 - w) * g j.castSucc| + |w * g j.succ| := abs_add_le _ _
          _ = |1 - w| * |g j.castSucc| + |w| * |g j.succ| := by rw [abs_mul, abs_mul]
          _ ≤ |1 - w| * M + |w| * M := add_le_add
              (mul_le_mul_of_nonneg_left (hg j.castSucc) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (hg j.succ) (abs_nonneg _))
          _ = (|1 - w| + |w|) * M := by ring
      · rw [abs_zero]
        exact mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hM
    nlinarith

private lemma abs_costEval_le (T : CostTable) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : Fin 4) (e : Fin 2) (u : ℝ), |T.eval τ e q u| ≤ C := by
  let cell : Fin 4 × Fin 2 × Fin 12 → ℝ := fun p =>
    ∑ k ∈ Finset.range (meshN + 1), |if hk : k < 21 then T.F p.1 p.2.1 p.2.2 ⟨k, hk⟩ else 0|
  obtain ⟨p₀, _, hp₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4 × Fin 2 × Fin 12))
    cell ⟨(0, 0, 0), Finset.mem_univ _⟩
  have hM0 : 0 ≤ cell p₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨_, mul_nonneg ?_ hM0, fun τ e u =>
    abs_exposureInterp_le q (cell p₀) hM0 (fun j => T.evalAtKnot τ e j u)
      (fun j => (abs_meshInterp_le _ u).trans (hp₀ (τ, e, j) (Finset.mem_univ _)))⟩
  have hS : 0 ≤ ∑ j : Fin 11,
    (|1 - (q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)| +
     |(q - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)|) :=
    Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  linarith

private lemma continuous_smoothedControlBreakpoint (η v : ℝ) :
    Continuous (fun p : ℝ × ℝ => smoothedControlBreakpoint p.1 p.2 η v) := by
  unfold smoothedControlBreakpoint
  have h1 : Continuous (fun p : ℝ × ℝ => p.1 * (1 - v)) := continuous_fst.mul continuous_const
  have h2 : Continuous (fun p : ℝ × ℝ => p.1 * v) := continuous_fst.mul continuous_const
  have h3 : Continuous (fun p : ℝ × ℝ => p.2 * (1 - v)) := continuous_snd.mul continuous_const
  by_cases hη : η = 0
  · simp only [hη, ↓reduceIte]; exact h1.add (h2.min h3)
  · simp only [hη, ↓reduceIte]
    exact h1.add (h2.min (h3.min ((continuous_snd.mul continuous_const).div_const η)))

private lemma continuous_smoothedControl_one_sub (t x η : ℝ) :
    Continuous (fun v : ℝ => smoothedControl t x η (1 - v)) := by
  unfold smoothedControl meshInterp
  refine continuous_finset_sum _ fun k _ =>
    continuous_const.mul (continuous_const.max (continuous_const.sub
      ((continuous_const.mul (continuous_const.sub continuous_id)).sub continuous_const).abs))

private lemma tendsto_smoothedControl {tSeq xSeq : ℕ → ℝ} {t x η r : ℝ}
    (ht : Tendsto tSeq atTop (nhds t)) (hx : Tendsto xSeq atTop (nhds x)) :
    Tendsto (fun n => smoothedControl (tSeq n) (xSeq n) η r)
      atTop (nhds (smoothedControl t x η r)) := by
  unfold smoothedControl meshInterp
  refine tendsto_finset_sum _ fun k _ => Tendsto.mul ?_ tendsto_const_nhds
  exact ((continuous_smoothedControlBreakpoint η _).tendsto (t, x)).comp (ht.prodMk_nhds hx)

private lemma posteriorOp_abs_le {G : ℝ → ℝ} {C x t : ℝ} {Z : ℝ → ℝ}
    (hG : ∀ u, |G u| ≤ C) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (v : ℝ) :
    ‖posteriorOp x t Z 0 G v‖ ≤ C := by
  unfold posteriorOp
  rw [Real.norm_eq_abs]
  calc |x * G (branchCoverage1 x t Z v) + (1 - x) * G (branchCoverage0 x t Z 0 v)|
      ≤ |x * G (branchCoverage1 x t Z v)| + |(1 - x) * G (branchCoverage0 x t Z 0 v)| :=
        abs_add_le _ _
    _ = x * |G (branchCoverage1 x t Z v)| + (1 - x) * |G (branchCoverage0 x t Z 0 v)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_nonneg (sub_nonneg.mpr hx1)]
    _ ≤ x * C + (1 - x) * C := add_le_add
        (mul_le_mul_of_nonneg_left (hG _) hx0)
        (mul_le_mul_of_nonneg_left (hG _) (by linarith))
    _ = C := by ring

private lemma tendsto_integral_posteriorOp {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {G : ℝ → ℝ} {C η t x : ℝ} {tSeq xSeq : ℕ → ℝ}
    (hGcont : Continuous G) (hG : ∀ u, |G u| ≤ C)
    (hx_b : ∀ n, 0 ≤ xSeq n ∧ xSeq n ≤ 1) (hx_zero : x = 0 → ∀ n, xSeq n = 0)
    (hx_lt1 : x < 1)
    (ht : Tendsto tSeq atTop (nhds t)) (hx : Tendsto xSeq atTop (nhds x)) :
    Tendsto (fun n => ∫ v : ℝ,
        posteriorOp (xSeq n) (tSeq n) (smoothedControl (tSeq n) (xSeq n) η) 0 G v ∂μ)
      atTop
      (nhds (∫ v : ℝ, posteriorOp x t (smoothedControl t x η) 0 G v ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const C) ?_ ?_
  · intro n
    have hZ : Continuous (fun v : ℝ => smoothedControl (tSeq n) (xSeq n) η (1 - v)) :=
      continuous_smoothedControl_one_sub _ _ _
    have h1 : Continuous (fun v : ℝ =>
        branchCoverage1 (xSeq n) (tSeq n) (smoothedControl (tSeq n) (xSeq n) η) v) :=
      continuous_const.sub (((continuous_const.mul (continuous_const.sub continuous_id)).sub
        hZ).div_const _)
    have h0 : Continuous (fun v : ℝ =>
        branchCoverage0 (xSeq n) (tSeq n) (smoothedControl (tSeq n) (xSeq n) η) 0 v) :=
      continuous_const.sub (((continuous_const.mul (continuous_const.sub continuous_id)).add
        (continuous_const.mul hZ)).div_const _)
    exact ((continuous_const.mul (hGcont.comp h1)).add
      (continuous_const.mul (hGcont.comp h0))).aestronglyMeasurable
  · intro n
    exact ae_of_all _ fun v => posteriorOp_abs_le hG (hx_b n).1 (hx_b n).2 v
  · refine ae_of_all _ fun v => ?_
    have hZ : Tendsto (fun n => smoothedControl (tSeq n) (xSeq n) η (1 - v))
        atTop (nhds (smoothedControl t x η (1 - v))) := tendsto_smoothedControl ht hx
    unfold posteriorOp
    refine Tendsto.add ?_ ?_
    · by_cases hx0 : x = 0
      · simp only [hx_zero hx0, hx0, zero_mul]
        exact tendsto_const_nhds
      · unfold branchCoverage1
        exact hx.mul ((hGcont.tendsto _).comp
          ((tendsto_const_nhds (x := (1 : ℝ))).sub
            ((((hx.add ht).mul_const (1 - v)).sub hZ).div hx hx0)))
    · have h1x : 1 - x ≠ 0 := by linarith
      unfold branchCoverage0
      exact ((tendsto_const_nhds (x := (1 : ℝ))).sub hx).mul ((hGcont.tendsto _).comp
        ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (((((tendsto_const_nhds (x := (1 : ℝ))).sub (hx.add ht)).mul_const (1 - v)).add
            ((tendsto_const_nhds (x := (1 : ℝ) - 0)).mul hZ)).div
            ((tendsto_const_nhds (x := (1 : ℝ))).sub hx) h1x)))

private lemma measurable_orderTriple {V : Type*} [Fintype V] (B : WithPhantom V) (i : V) :
    Measurable (fun p : (V → ℝ) × ℝ =>
      (permanentOrderOfKeys p.1, extendedPermanentOrder p.1 p.2,
        rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i)) := by
  have h1 : Measurable (fun p : (V → ℝ) × ℝ => permanentOrderOfKeys p.1) :=
    measurable_permanentOrderOfKeys.comp measurable_fst
  have h2 : Measurable (fun p : (V → ℝ) × ℝ => extendedPermanentOrder p.1 p.2) :=
    measurable_permanentOrderOfKeys.comp measurable_extendKeysWithPhantom
  have h3 : Measurable (fun p : (V → ℝ) × ℝ =>
      rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i) := by
    unfold rivalIndicatorWithPhantom rivalPrecedes PermanentOrder.precedes
    cases B with
    | base j =>
      dsimp only
      have hset : MeasurableSet {p : (V → ℝ) × ℝ |
          (permanentOrderOfKeys p.1).rank j < (permanentOrderOfKeys p.1).rank i} :=
        h1 (t := {π : PermanentOrder V | π.rank j < π.rank i}) MeasurableSet.of_discrete
      exact Measurable.ite hset measurable_const measurable_const
    | phantom =>
      dsimp only
      exact Measurable.ite
        (measurableSet_lt measurable_snd ((measurable_pi_apply i).comp measurable_fst))
        measurable_const measurable_const
  exact h1.prodMk (h2.prodMk h3)

private lemma e3_right_limit {V : Type*} [Fintype V] [DecidableEq V]
    (T : CostTable) (d : V → ℝ) (hd : d ∈ stdSimplex ℝ V) (hdM : ∀ j : V, d j ≤ sec7M)
    (i : V) (hi : 0 < d i) (k : Fin 8) (hk : sec7BandClosed k (d i))
    (he3 : ∀ d' : V → ℝ, d' ∈ stdSimplex ℝ V → (∀ j, d' j ≤ sec7M) →
      ∀ i' : V, 0 < d' i' →
        meshTestPasses T i' d'
          (fun π => sec7Control (d' i') (alg1PredMass d' π i'))
          (sec7Kappa (d' i') * d' i') (1 - sec7Kappa (d' i') * d' i') 0) :
    meshTestPasses T i d
      (fun π => smoothedControl (d i) (alg1PredMass d π i) ((sec7Table k).eta : ℝ))
      (((sec7Table k).kappa : ℝ) * d i) (1 - ((sec7Table k).kappa : ℝ) * d i) 0 := by
  set κ : ℝ := ((sec7Table k).kappa : ℝ)
  set η : ℝ := ((sec7Table k).eta : ℝ)
  by_cases hgt : ((sec7Table k).lo : ℝ) < d i
  · have hband : sec7BandOf (d i) = k := sec7BandOf_eq_of_halfOpen ⟨hgt, hk.2⟩
    have hκ : sec7Kappa (d i) = κ := by simp only [sec7Kappa, hband, κ]
    have hη : sec7Eta (d i) = η := by simp only [sec7Eta, hband, η]
    have hZ : (fun π => sec7Control (d i) (alg1PredMass d π i)) =
        (fun π => smoothedControl (d i) (alg1PredMass d π i) η) := by
      funext π; rw [sec7Control, hη]
    have h := he3 d hd hdM i hi
    rwa [hκ, hZ] at h
  · set t : ℝ := d i
    have ht_eq : t = ((sec7Table k).lo : ℝ) := le_antisymm (not_lt.mp hgt) hk.1
    set hiK : ℝ := ((sec7Table k).hi : ℝ)
    have hlt_hi : t < hiK := by
      rw [ht_eq]; dsimp only [hiK]
      fin_cases k <;> simp only [sec7Table] <;> norm_num
    have hhi_le_M : hiK ≤ sec7M := by
      dsimp only [hiK]
      fin_cases k <;> simp only [sec7Table, sec7M, sec7MQ] <;> norm_num
    have hM_lt_1 : sec7M < 1 := by simp only [sec7M, sec7MQ]; norm_num
    have h1t_pos : 0 < 1 - t := by linarith
    let ε : ℕ → ℝ := fun n => (hiK - t) / (n + 2 : ℝ)
    have hε_pos : ∀ n, 0 < ε n := fun n => div_pos (by linarith) (by positivity)
    have hε_lt : ∀ n, ε n < hiK - t := fun n => by
      dsimp only [ε]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]
      nlinarith
    have hε_tendsto : Tendsto ε atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht_t : Tendsto (fun n => t + ε n) atTop (nhds t) := by
      simpa using tendsto_const_nhds.add hε_tendsto
    let dSeq : ℕ → V → ℝ := fun n j =>
      if j = i then t + ε n else ((1 - t - ε n) / (1 - t)) * d j
    have hscale_pos : ∀ n, 0 < (1 - t - ε n) / (1 - t) := fun n =>
      div_pos (by linarith [hε_lt n]) h1t_pos
    have hscale_le : ∀ n, (1 - t - ε n) / (1 - t) ≤ 1 := fun n =>
      (div_le_one h1t_pos).mpr (by linarith [hε_pos n])
    have hsum_erase : ∑ j ∈ Finset.univ.erase i, d j = 1 - t := by
      have := hd.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at this
      linarith
    have hdSeq_mem : ∀ n, dSeq n ∈ stdSimplex ℝ V := fun n => by
      refine ⟨fun j => ?_, ?_⟩
      · dsimp only [dSeq]
        split_ifs
        · linarith [hε_pos n]
        · exact mul_nonneg (hscale_pos n).le (hd.1 j)
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have h1 : dSeq n i = t + ε n := by simp [dSeq]
        have h2 : ∑ j ∈ Finset.univ.erase i, dSeq n j =
            ((1 - t - ε n) / (1 - t)) * ∑ j ∈ Finset.univ.erase i, d j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j hj => by simp [dSeq, Finset.ne_of_mem_erase hj]
        rw [h1, h2, hsum_erase]
        field_simp [h1t_pos.ne']
        ring
    have hdSeq_M : ∀ n j, dSeq n j ≤ sec7M := fun n j => by
      dsimp only [dSeq]
      split_ifs
      · linarith [hε_lt n]
      · nlinarith [hscale_le n, hd.1 j, hdM j]
    have hdSeq_i : ∀ n, dSeq n i = t + ε n := fun n => by simp [dSeq]
    have hdSeq_band : ∀ n, sec7BandOf (dSeq n i) = k := fun n =>
      sec7BandOf_eq_of_halfOpen
        ⟨by rw [hdSeq_i, ← ht_eq]; linarith [hε_pos n], by rw [hdSeq_i]; linarith [hε_lt n]⟩
    have hpred_scale : ∀ n (π : PermanentOrder V),
        alg1PredMass (dSeq n) π i = ((1 - t - ε n) / (1 - t)) * alg1PredMass d π i := by
      intro n π
      unfold alg1PredMass
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ hj
        simp [dSeq, hne]
      · simp
    have hpred_nonneg : ∀ π : PermanentOrder V, 0 ≤ alg1PredMass d π i := fun π =>
      Finset.sum_nonneg fun j _ => by split_ifs; exacts [hd.1 j, le_rfl]
    have hpred_le : ∀ π : PermanentOrder V, alg1PredMass d π i ≤ 1 - t := fun π => by
      rw [alg1PredMass_eq_predecessorMass]
      unfold predecessorMass
      rw [← hsum_erase]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs; exacts [le_rfl, hd.1 j]
    intro q hq X hX ν hν B hB
    have hstep : ∀ n, 0 ≤ lawTestValueWithGamma targetGamma T i (dSeq n)
        (fun π => smoothedControl (t + ε n) (alg1PredMass (dSeq n) π i) η)
        q X ν (κ * (t + ε n)) (1 - κ * (t + ε n)) 0 B := fun n => by
      have hn := he3 (dSeq n) (hdSeq_mem n) (hdSeq_M n) i
        (by rw [hdSeq_i]; linarith [hε_pos n]) q hq X hX ν hν B hB
      have hκn : sec7Kappa (dSeq n i) = κ := by simp only [sec7Kappa, hdSeq_band n, κ]
      have hηn : sec7Eta (dSeq n i) = η := by simp only [sec7Eta, hdSeq_band n, η]
      have hZn : (fun π => sec7Control (dSeq n i) (alg1PredMass (dSeq n) π i)) =
          (fun π => smoothedControl (t + ε n) (alg1PredMass (dSeq n) π i) η) := by
        funext π; rw [sec7Control, hηn, hdSeq_i]
      rw [hκn, hZn, hdSeq_i] at hn
      exact hn
    have hqNew_eq : ∀ u : ℝ, exposureUpdate q u 0 = min exposureCap q := fun u => by
      simp [exposureUpdate]
    have hxNew_eq : ∀ u : ℝ, indepCoverageUpdate X u 0 = X := fun u => by
      simp [indepCoverageUpdate]
    set qNew : ℝ := min exposureCap q
    obtain ⟨C, _, hC⟩ := abs_costEval_le T qNew
    let gSeq : ℕ → PermanentOrder V → PermanentOrder (WithPhantom V) → Fin 2 → ℝ :=
      fun n π πExt eB =>
        ∫ v : ℝ,
          posteriorOp (alg1PredMass (dSeq n) π i) (t + ε n)
            (smoothedControl (t + ε n) (alg1PredMass (dSeq n) π i) η) 0
            (fun u => T.eval (π.keyClass i) eB qNew u) v
          ∂(ν πExt)
    let gLim : PermanentOrder V → PermanentOrder (WithPhantom V) → Fin 2 → ℝ :=
      fun π πExt eB =>
        ∫ v : ℝ,
          posteriorOp (alg1PredMass d π i) t
            (smoothedControl t (alg1PredMass d π i) η) 0
            (fun u => T.eval (π.keyClass i) eB qNew u) v
          ∂(ν πExt)
    have hxb : ∀ n (π : PermanentOrder V),
        0 ≤ alg1PredMass (dSeq n) π i ∧ alg1PredMass (dSeq n) π i ≤ 1 := fun n π => by
      rw [hpred_scale]
      exact ⟨mul_nonneg (hscale_pos n).le (hpred_nonneg π),
        by nlinarith [hscale_le n, hpred_le π, hpred_nonneg π]⟩
    have hg_tendsto : ∀ π πExt eB,
        Tendsto (fun n => gSeq n π πExt eB) atTop (nhds (gLim π πExt eB)) := by
      intro π πExt eB
      haveI : IsProbabilityMeasure (ν πExt) := (hν πExt).1.1
      have hs_t : Tendsto (fun n => (1 - t - ε n) / (1 - t)) atTop (nhds 1) := by
        have hnum : Tendsto (fun n => 1 - t - ε n) atTop (nhds (1 - t)) := by
          simpa using tendsto_const_nhds.sub hε_tendsto
        simpa [div_self h1t_pos.ne'] using hnum.div_const (1 - t)
      have hx_t : Tendsto (fun n => alg1PredMass (dSeq n) π i) atTop (nhds (alg1PredMass d π i)) := by
        simp_rw [hpred_scale]
        simpa using hs_t.mul_const (alg1PredMass d π i)
      exact tendsto_integral_posteriorOp (continuous_costEval T _ _ _) (hC _ _)
        (fun n => hxb n π) (fun hx0 n => by rw [hpred_scale, hx0, mul_zero])
        (by linarith [hpred_le π]) ht_t hx_t
    have hg_bound : ∀ n π πExt eB, ‖gSeq n π πExt eB‖ ≤ C := by
      intro n π πExt eB
      haveI : IsProbabilityMeasure (ν πExt) := (hν πExt).1.1
      have h : ‖gSeq n π πExt eB‖ ≤ C * (ν πExt).real Set.univ :=
        norm_integral_le_of_norm_le_const
          (ae_of_all _ fun v => posteriorOp_abs_le (hC (π.keyClass i) eB) (hxb n π).1 (hxb n π).2 v)
      simpa [Measure.real, measure_univ] using h
    haveI : IsProbabilityMeasure (keyMeasureWithPhantom V) := keyMeasureWithPhantom_isProb V
    have hpost_tendsto : Tendsto
        (fun n => lawPosteriorExpectedCost T q i (dSeq n)
          (fun π => smoothedControl (t + ε n) (alg1PredMass (dSeq n) π i) η) ν 0 B)
        atTop
        (nhds (lawPosteriorExpectedCost T q i d
          (fun π => smoothedControl t (alg1PredMass d π i) η) ν 0 B)) := by
      let φ := fun p : (V → ℝ) × ℝ =>
        (permanentOrderOfKeys p.1, extendedPermanentOrder p.1 p.2,
          rivalIndicatorWithPhantom (permanentOrderOfKeys p.1) p.1 p.2 B i)
      have hrewSeq : ∀ n, lawPosteriorExpectedCost T q i (dSeq n)
          (fun π => smoothedControl (t + ε n) (alg1PredMass (dSeq n) π i) η) ν 0 B =
          ∫ p, (fun c : PermanentOrder V × PermanentOrder (WithPhantom V) × Fin 2 =>
            gSeq n c.1 c.2.1 c.2.2) (φ p) ∂(keyMeasureWithPhantom V) := fun n => by
        unfold lawPosteriorExpectedCost
        dsimp only [gSeq, φ]
        simp_rw [hdSeq_i, hqNew_eq]
      have hrewLim : lawPosteriorExpectedCost T q i d
          (fun π => smoothedControl t (alg1PredMass d π i) η) ν 0 B =
          ∫ p, (fun c : PermanentOrder V × PermanentOrder (WithPhantom V) × Fin 2 =>
            gLim c.1 c.2.1 c.2.2) (φ p) ∂(keyMeasureWithPhantom V) := by
        unfold lawPosteriorExpectedCost
        dsimp only [gLim, φ]
        simp_rw [hqNew_eq]
        rfl
      simp_rw [hrewSeq]
      rw [hrewLim]
      refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const C) ?_ ?_
      · intro n
        exact ((Measurable.of_discrete
          (f := fun c : PermanentOrder V × PermanentOrder (WithPhantom V) × Fin 2 =>
            gSeq n c.1 c.2.1 c.2.2)).comp (measurable_orderTriple B i)).aestronglyMeasurable
      · intro n; exact ae_of_all _ fun p => hg_bound n _ _ _
      · exact ae_of_all _ fun p => hg_tendsto _ _ _
    set O : ℝ := (rivalsOf i).sup'
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
        (fun A => lawRivalExpectedCost T q i ν A) - T.evalBaseline q * X
    have hrewV : ∀ n, lawTestValueWithGamma targetGamma T i (dSeq n)
        (fun π => smoothedControl (t + ε n) (alg1PredMass (dSeq n) π i) η)
        q X ν (κ * (t + ε n)) (1 - κ * (t + ε n)) 0 B =
        O - (1 - κ * (t + ε n)) * (lawPosteriorExpectedCost T q i (dSeq n)
          (fun π => smoothedControl (t + ε n) (alg1PredMass (dSeq n) π i) η) ν 0 B -
          T.evalBaseline qNew * X) := fun n => by
      unfold lawTestValueWithGamma testValueFromExpWithGamma
      dsimp only
      rw [zero_mul, zero_add, hqNew_eq, hxNew_eq,
        show κ * (t + ε n) + (1 - κ * (t + ε n)) = 1 by ring, one_mul]
    have hrewVLim : lawTestValueWithGamma targetGamma T i d
        (fun π => smoothedControl t (alg1PredMass d π i) η)
        q X ν (κ * t) (1 - κ * t) 0 B =
        O - (1 - κ * t) * (lawPosteriorExpectedCost T q i d
          (fun π => smoothedControl t (alg1PredMass d π i) η) ν 0 B -
          T.evalBaseline qNew * X) := by
      unfold lawTestValueWithGamma testValueFromExpWithGamma
      dsimp only
      rw [zero_mul, zero_add, hqNew_eq, hxNew_eq, show κ * t + (1 - κ * t) = 1 by ring, one_mul]
    have hcoeff : Tendsto (fun n => 1 - κ * (t + ε n)) atTop (nhds (1 - κ * t)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_t)
    have hval_tendsto : Tendsto
        (fun n => lawTestValueWithGamma targetGamma T i (dSeq n)
          (fun π => smoothedControl (t + ε n) (alg1PredMass (dSeq n) π i) η)
          q X ν (κ * (t + ε n)) (1 - κ * (t + ε n)) 0 B)
        atTop
        (nhds (lawTestValueWithGamma targetGamma T i d
          (fun π => smoothedControl t (alg1PredMass d π i) η)
          q X ν (κ * t) (1 - κ * t) 0 B)) := by
      simp_rw [hrewV]
      rw [hrewVLim]
      exact tendsto_const_nhds.sub (hcoeff.mul (hpost_tendsto.sub tendsto_const_nhds))
    exact ge_of_tendsto' hval_tendsto hstep

private lemma simplex_comp_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) : d ∘ e.symm ∈ stdSimplex ℝ W :=
  ⟨fun w => hd.1 (e.symm w), (Equiv.sum_comp e.symm d).trans hd.2⟩

end Helpers

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_v2 (h_clm_v1 : S_clm_v1) (h_clm_e1 : S_clm_e1) (h_clm_e2 : S_clm_e2) (h_clm_e3 : S_clm_e3) : S_clm_v2 := by
  have _ := h_clm_v1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · -- (E1), first part
    intro t ht0 ht1 dW s hs σ hσ
    have hr : ∀ x ∈ singleRivalList (1 - t), 0 ≤ x := by simp [singleRivalList]; linarith
    have hsum : t + (singleRivalList (1 - t)).sum = 1 := by simp [singleRivalList]
    have hd := listProfile_mem_stdSimplex ht0.le hr hsum
    let e := (Equiv.ulift (α := Option (Fin (ClmV2.posRivals (singleRivalList (1 - t))).length))).symm
    have he1 := fun s' (hs' : s' ∈ ({0, 1 - sec7Delta * t} : Set ℝ)) =>
      h_clm_e1.1 t ht0 ht1 (dW ∘ e.symm) (e none) (simplex_comp_equiv e hd)
        (by simp [dW, ClmV2.listProfile])
        (rivalList_listProfile_comp_filter t (singleRivalList (1 - t)) hr e)
        s' hs' σ (by simpa [IsRelevanceBit] using hσ)
    have hlift : ∀ s' ∈ ({0, 1 - sec7Delta * t} : Set ℝ),
        meshTestPasses paperCostTable none dW
          (fun π => basicControl t (alg1PredMass dW π none)) (sec7Delta * t) s' σ := by
      intro s' hs'
      have h' := he1 s' hs'
      exact meshTestPasses_congr_equiv e (fZ := basicControl t)
        (by simpa only [alg1PredMass_eq_predecessorMass] using h')
    have hb : sec7Delta * t < 1 := by simp only [sec7Delta, sec7DeltaQ]; norm_num; nlinarith
    exact meshTestPasses_interp_s hb hs (hlift 0 (by simp)) (hlift (1 - sec7Delta * t) (by simp))
  · -- (E1), second part (t = M, b = 1, s = 0, σ = 1)
    dsimp only
    have hM0 : 0 < sec7M := by simp only [sec7M, sec7MQ]; norm_num
    have hM1 : sec7M ≤ 1 := by simp only [sec7M, sec7MQ]; norm_num
    have hr : ∀ x ∈ singleRivalList (1 - sec7M), 0 ≤ x := by simp [singleRivalList]; linarith
    have hsum : sec7M + (singleRivalList (1 - sec7M)).sum = 1 := by simp [singleRivalList]
    have hd := listProfile_mem_stdSimplex hM0.le hr hsum
    let dM := ClmV2.listProfile sec7M (singleRivalList (1 - sec7M))
    let e := (Equiv.ulift (α := Option (Fin (ClmV2.posRivals (singleRivalList (1 - sec7M))).length))).symm
    have he1 := h_clm_e1.2 (dM ∘ e.symm) (e none) (simplex_comp_equiv e hd)
      (by simp [dM, ClmV2.listProfile])
      (rivalList_listProfile_comp_filter sec7M (singleRivalList (1 - sec7M)) hr e)
    exact meshTestPasses_congr_equiv e (fZ := basicControl sec7M)
      (by simpa only [alg1PredMass_eq_predecessorMass] using he1)
  · -- (E2)
    intro t ht0 htM dZero
    have hM1 : sec7M ≤ 1 := by simp only [sec7M, sec7MQ]; norm_num
    have hr : ∀ x ∈ rZeroList (1 - t), 0 ≤ x := by
      intro x hx
      simp only [rZeroList, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact le_min (by linarith) (by linarith)
      · exact le_max_right _ _
    have hsum : t + (rZeroList (1 - t)).sum = 1 := by
      simp only [rZeroList, List.sum_cons, List.sum_nil, add_zero]
      rcases le_total sec7M (1 - t) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h, max_eq_right (by linarith)]; ring
    have hd := listProfile_mem_stdSimplex ht0.le hr hsum
    let e := (Equiv.ulift (α := Option (Fin (ClmV2.posRivals (rZeroList (1 - t))).length))).symm
    have he2 := h_clm_e2 t ht0 htM (dZero ∘ e.symm) (e none) (simplex_comp_equiv e hd)
      (by simp [dZero, ClmV2.listProfile])
      (rivalList_listProfile_comp_filter t (rZeroList (1 - t)) hr e)
    refine ⟨?_, fun k hk => ?_⟩
    · have h1 := he2.1
      exact meshTestPasses_congr_equiv e (fZ := basicControl t)
        (by simpa only [alg1PredMass_eq_predecessorMass] using h1)
    · have h2 := he2.2 k hk
      dsimp only at h2
      exact meshTestPasses_congr_equiv e (fZ := basicControl t)
        (by simpa only [alg1PredMass_eq_predecessorMass] using h2)
  · -- (E3)
    intro V _ _ d hd hdM i hi k hk
    have he3_V : ∀ d' : V → ℝ, d' ∈ stdSimplex ℝ V → (∀ j, d' j ≤ sec7M) →
        ∀ i' : V, 0 < d' i' →
          meshTestPasses paperCostTable i' d'
            (fun π => sec7Control (d' i') (alg1PredMass d' π i'))
            (sec7Kappa (d' i') * d' i') (1 - sec7Kappa (d' i') * d' i') 0 := by
      intro d' hd' hd'M i' hi'
      let e := (Fintype.equivFin V).trans Equiv.ulift.symm
      have hW := h_clm_e3 (d' ∘ e.symm) (simplex_comp_equiv e hd')
        (fun w => hd'M (e.symm w)) (e i') (by simpa using hi')
      dsimp only at hW
      exact meshTestPasses_congr_equiv e (fZ := sec7Control (d' i'))
        (by simpa only [Function.comp_apply, Equiv.symm_apply_apply,
          alg1PredMass_eq_predecessorMass] using hW)
    exact e3_right_limit paperCostTable d hd hdM i hi k hk he3_V

end UL
