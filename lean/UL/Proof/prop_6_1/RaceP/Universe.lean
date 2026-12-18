import Mathlib
import UL.Stmt.lem_7_1
import UL.Stmt.lem_8_1
import UL.Stmt.lem_8_2
import UL.Stmt.clm_dominant_vertex
import UL.Stmt.clm_all_vertices_small
import UL.Stmt.clm_finite_rules_closed_graph
import UL.Stmt.clm_fixed_box_props
import UL.Stmt.clm_adaptive_layer_props
import UL.Stmt.clm_bank_small_ranges
import UL.Stmt.clm_count_region_props
import UL.Stmt.clm_rstar_majorizes
import UL.Stmt.clm_price_averaging
set_option autoImplicit false

namespace UL.Proof_prop_6_1_RaceP

open MeasureTheory

/-! ### Transport of `meshTestPasses` along equivalences (for universe lowering) -/

private lemma uniformUnitMeasure_isProb : IsProbabilityMeasure uniformUnitMeasure := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · simp [Real.volume_Icc]
  · simp [Real.volume_Icc]

private lemma uniformUnitMeasure_noAtoms : NoAtoms uniformUnitMeasure := by
  refine ⟨fun x => ?_⟩
  unfold uniformUnitMeasure ProbabilityTheory.cond
  simp only [Measure.smul_apply, smul_eq_mul]
  have h0 : (volume.restrict (Set.Icc (0 : ℝ) 1)) {x} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton x)
  rw [h0, mul_zero]

private lemma keyMeasureWithPhantom_isProb (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasureWithPhantom V) := by
  haveI := uniformUnitMeasure_isProb
  haveI : IsProbabilityMeasure (keyMeasure V) := by dsimp [keyMeasure]; infer_instance
  dsimp [keyMeasureWithPhantom]
  infer_instance

private lemma permanentOrder_ext {V : Type*} [Fintype V] {π₁ π₂ : PermanentOrder V}
    (hr : π₁.rank = π₂.rank) (hk : π₁.keyClass = π₂.keyClass) : π₁ = π₂ := by
  cases π₁; cases π₂
  simp only at hr hk
  subst hr; subst hk; rfl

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

private lemma pullbackOrder_symm_pullbackOrder {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (π : PermanentOrder W) :
    pullbackOrder e.symm (pullbackOrder e π) = π := by
  refine permanentOrder_ext ?_ ?_
  · ext w; simp [pullbackOrder]
  · ext w; simp [pullbackOrder]

private lemma pullbackOrder_precedes {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (π : PermanentOrder W) (j i : V) :
    (pullbackOrder e π).precedes j i ↔ π.precedes (e j) (e i) :=
  Iff.rfl

private lemma predecessorMass_pullbackOrder {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (d : V → ℝ) (π : PermanentOrder W) (i : V) :
    predecessorMass d (pullbackOrder e π).precedes i =
      predecessorMass (d ∘ e.symm) π.precedes (e i) := by
  classical
  unfold predecessorMass
  refine Finset.sum_nbij e (fun j hj => ?_) (fun _ _ _ _ h => e.injective h)
    (fun w hw => ?_) (fun j _ => ?_)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact fun h => hj (e.injective h)
  · simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    exact fun h => hw (by rw [← e.apply_symm_apply w, h])
  · by_cases h : π.precedes (e j) (e i) <;> simp [pullbackOrder_precedes, h]

private lemma predecessorMass_push {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (d : V → ℝ) (π : PermanentOrder V) (i : V) :
    predecessorMass (d ∘ e.symm) (pullbackOrder e.symm π).precedes (e i) =
      predecessorMass d π.precedes i := by
  rw [← predecessorMass_pullbackOrder e d (pullbackOrder e.symm π) i]
  have h : pullbackOrder e (pullbackOrder e.symm π) = π :=
    pullbackOrder_symm_pullbackOrder e.symm π
  rw [h]

private lemma alg1PredMass_pullbackOrder {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (d : V → ℝ) (π : PermanentOrder W) (i : V) :
    alg1PredMass d (pullbackOrder e π) i = alg1PredMass (d ∘ e.symm) π (e i) := by
  unfold alg1PredMass
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hiff : (pullbackOrder e π).rank j < (pullbackOrder e π).rank i ↔
      π.rank (e j) < π.rank (e i) := Iff.rfl
  simp [hiff]

private lemma alg1PredMass_push {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (d : V → ℝ) (π : PermanentOrder V) (i : V) :
    alg1PredMass (d ∘ e.symm) (pullbackOrder e.symm π) (e i) = alg1PredMass d π i := by
  rw [← alg1PredMass_pullbackOrder e d (pullbackOrder e.symm π) i]
  have h : pullbackOrder e (pullbackOrder e.symm π) = π :=
    pullbackOrder_symm_pullbackOrder e.symm π
  rw [h]

private lemma stdSimplex_comp_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V) :
    d ∘ e.symm ∈ stdSimplex ℝ W :=
  ⟨fun w => hd.1 (e.symm w), by simpa [Function.comp_def] using (Equiv.sum_comp e.symm d).trans hd.2⟩

private lemma rivalList_comp_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (d : V → ℝ) (i : V) :
    rivalList (d ∘ e.symm) (e i) = rivalList d i := by
  unfold rivalList
  have herase : (Finset.univ : Finset W).erase (e i) =
      ((Finset.univ : Finset V).erase i).map e.toEmbedding := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Equiv.toEmbedding_apply]
    exact ⟨fun hw => ⟨e.symm w, fun h => hw (by rw [← e.apply_symm_apply w, h]),
      e.apply_symm_apply w⟩,
      fun ⟨v, hv, hvw⟩ h => hv (e.injective (hvw.trans h))⟩
  rw [herase, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun v _ => ?_
  simp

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
  refine Equiv.ext fun v => ?_
  have h := strictMono_fin_eq_id hsm (rk₁.bijective.comp rk₂.symm.bijective) (rk₂ v)
  simpa [rk₁, rk₂] using h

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
      | base v => exact hb v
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

private lemma rivalIndicatorWithPhantom_congr {V W : Type*} [Fintype V] [Fintype W]
    {π : PermanentOrder V} {θ : V → ℝ} {θ_ph : ℝ} {A : WithPhantom V} {i : V}
    {π' : PermanentOrder W} {θ' : W → ℝ} {θ_ph' : ℝ} {A' : WithPhantom W} {i' : W}
    (h : rivalPrecedes π θ θ_ph A i ↔ rivalPrecedes π' θ' θ_ph' A' i') :
    rivalIndicatorWithPhantom π θ θ_ph A i = rivalIndicatorWithPhantom π' θ' θ_ph' A' i' := by
  unfold rivalIndicatorWithPhantom
  by_cases hc : rivalPrecedes π θ θ_ph A i
  · rw [if_pos hc, if_pos (h.mp hc)]
  · rw [if_neg hc, if_neg (fun h' => hc (h.mpr h'))]

private lemma meshTestPasses_of_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W)
    {γ : ℝ} {T : CostTable} {i : V} {d : V → ℝ}
    {ZV : PermanentOrder V → ℝ → ℝ} {ZW : PermanentOrder W → ℝ → ℝ}
    (hZ : ∀ π : PermanentOrder W, ZV (pullbackOrder e π) = ZW π)
    {b s σ : ℝ}
    (hW : meshTestPassesWithGamma γ T (e i) (d ∘ e.symm) ZW b s σ) :
    meshTestPassesWithGamma γ T i d ZV b s σ := by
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
  have hZ_eq : ∀ (p : (W → ℝ) × ℝ),
      Function.Injective (extendKeysWithPhantom p.1 p.2) →
      ZV (permanentOrderOfKeys (p.1 ∘ e)) = ZW (permanentOrderOfKeys p.1) := by
    intro p hinj
    rw [permanentOrderOfKeys_comp_equiv e (hbase_inj p hinj), hZ]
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
    apply rivalIndicatorWithPhantom_congr
    cases A with
    | base j =>
      show (permanentOrderOfKeys (p.1 ∘ e)).precedes j i ↔
        (permanentOrderOfKeys p.1).precedes (e j) (e i)
      rw [permanentOrderOfKeys_precedes_iff (hbi.comp e.injective),
        permanentOrderOfKeys_precedes_iff hbi]
      rfl
    | phantom =>
      show p.2 < (p.1 ∘ e) i ↔ p.2 < p.1 (e i)
      rfl
  have hGain : lawExpectedGain ZV ν = lawExpectedGain ZW ν' := by
    unfold lawExpectedGain
    rw [← hmp.integral_comp hemb]
    refine integral_congr_ae (hae.mono fun p hinj => ?_)
    simp only [keyWithPhantomCongr, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      hZ_eq p hinj, hext_eq p hinj, ν']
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
  have hPost : lawPosteriorExpectedCost T q i d ZV ν σ B =
      lawPosteriorExpectedCost T q (e i) (d ∘ e.symm) ZW ν' σ (ePh B) := by
    unfold lawPosteriorExpectedCost
    dsimp only
    rw [← hmp.integral_comp hemb]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    refine integral_congr_ae (hae.mono fun p hinj => ?_)
    have hkc : (permanentOrderOfKeys (p.1 ∘ e)).keyClass i =
        (permanentOrderOfKeys p.1).keyClass (e i) := rfl
    simp only [keyWithPhantomCongr, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      hkc, hpred_eq p hinj, hZ_eq p hinj, hri_eq p B hinj, hext_eq p hinj, ν']
  have hres := hW q hq X hX ν' hν' (ePh B) hB'
  unfold lawTestValueWithGamma testValueFromExpWithGamma at hres ⊢
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at hres ⊢
  rw [hGain, hsup, hPost]
  exact hres

private lemma meshTestPasses_of_equiv_pred {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W)
    {T : CostTable} {i : V} {d : V → ℝ} {fZ : ℝ → ℝ → ℝ} {b s σ : ℝ}
    (hW : meshTestPasses T (e i) (d ∘ e.symm)
      (fun π => fZ (predecessorMass (d ∘ e.symm) π.precedes (e i))) b s σ) :
    meshTestPasses T i d (fun π => fZ (predecessorMass d π.precedes i)) b s σ :=
  meshTestPasses_of_equiv e (fun π => by rw [predecessorMass_pullbackOrder]) hW

/-! ### `ULift` invariance of `totalExcess` and layer quantities -/

private lemma sum_ulift.{u} {ι : Type} [Fintype ι] (f : ι → ℝ) :
    ∑ j : ULift.{u} ι, f j.down = ∑ j : ι, f j :=
  Equiv.sum_comp (Equiv.ulift : ULift.{u} ι ≃ ι) f

private lemma totalExcess_ulift.{u} {ι : Type} [Fintype ι] (d : ι → ℝ) (c : ℝ) :
    totalExcess (d ∘ (ULift.down : ULift.{u} ι → ι)) c = totalExcess d c :=
  sum_ulift.{u} (fun j => max (d j - c) 0)

private lemma isLayerThreshold_ulift.{u} {ι : Type} [Fintype ι]
    (tr : LayerTriple) (d : ι → ℝ) :
    IsLayerThreshold tr (d ∘ (ULift.down : ULift.{u} ι → ι)) = IsLayerThreshold tr d := by
  funext H
  simp only [IsLayerThreshold, totalExcess_ulift]

private lemma layerH_ulift.{u} {ι : Type} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) :
    layerH tr (d ∘ (ULift.down : ULift.{u} ι → ι)) = layerH tr d := by
  have haux : ∀ (P Q : ℝ → Prop), P = Q →
      (open Classical in if h : ∃ H : ℝ, P H then Classical.choose h else (0 : ℝ)) =
      (open Classical in if h : ∃ H : ℝ, Q H then Classical.choose h else (0 : ℝ)) := by
    rintro P _ rfl; rfl
  exact haux _ _ (isLayerThreshold_ulift.{u} tr d)

private lemma layerLowerH_ulift.{u} {ι : Type} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) :
    layerLowerH tr (d ∘ (ULift.down : ULift.{u} ι → ι)) = layerLowerH tr d := by
  simp only [layerLowerH, layerH_ulift]

private lemma layerU_ulift.{u} {ι : Type} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) :
    layerU tr (d ∘ (ULift.down : ULift.{u} ι → ι)) = layerU tr d := by
  simp only [layerU, layerLowerH_ulift, totalExcess_ulift]

private lemma layerV_ulift.{u} {ι : Type} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) :
    layerV tr (d ∘ (ULift.down : ULift.{u} ι → ι)) = layerV tr d := by
  simp only [layerV, layerH_ulift, totalExcess_ulift]

private lemma layerN0_ulift.{u} {ι : Type} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) :
    layerN0 tr (d ∘ (ULift.down : ULift.{u} ι → ι)) = layerN0 tr d := by
  simp only [layerN0, layerU_ulift, layerH_ulift]

private lemma layerN1_ulift.{u} {ι : Type} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) :
    layerN1 tr (d ∘ (ULift.down : ULift.{u} ι → ι)) = layerN1 tr d := by
  simp only [layerN1, layerU_ulift, layerV_ulift, layerH_ulift]

/-! ### Lowering each universe-polymorphic dependency from `Type u` to `Type 0` -/

lemma lower_lem_7_1.{u} (h : S_lem_7_1.{u}) : S_lem_7_1.{0} := by
  intro T hT V _ _ d hd i hi rStar hr hmaj
  let e : V ≃ ULift.{u} V := Equiv.ulift.symm
  have hd' : d ∘ e.symm ∈ stdSimplex ℝ (ULift.{u} V) := stdSimplex_comp_equiv e hd
  have hmaj' : ∀ {m : ℕ} (a : Fin m → ℝ),
      (List.ofFn a : Multiset ℝ) = rivalList (d ∘ e.symm) (e i) →
      Majorizes (fun k : Fin rStar.length => rStar[k]) a := by
    intro m a ha
    rw [rivalList_comp_equiv] at ha
    exact hmaj a ha
  obtain ⟨hA, hB⟩ := h T hT (d ∘ e.symm) hd' (e i) hi rStar hr hmaj'
  dsimp only at hA hB ⊢
  refine ⟨?_, ?_⟩
  · intro η hη b s hbs hpass
    exact meshTestPasses_of_equiv_pred e
      (fZ := fun x => smoothedControl (d i) x η) (hA η hη b s hbs hpass)
  · intro tests htests ZStar hZc hZp
    obtain ⟨w, hw0, hw1, hZ'c, hZ'p⟩ := hB tests htests ZStar hZc hZp
    refine ⟨fun π πStar => w (pullbackOrder e.symm π) πStar,
      fun π πStar => hw0 _ _, fun π => hw1 _, ?_, ?_⟩
    · intro π
      have hc := hZ'c (pullbackOrder e.symm π)
      rwa [predecessorMass_push e d π i] at hc
    · intro p hp
      refine meshTestPasses_of_equiv e (fun π => ?_) (hZ'p p hp)
      funext r
      simp only [pullbackOrder_symm_pullbackOrder]

lemma lower_dominant_vertex.{u} (h : S_clm_dominant_vertex.{u}) : S_clm_dominant_vertex.{0} := by
  intro V _ _ d hd i hi
  let e : V ≃ ULift.{u} V := Equiv.ulift.symm
  have hd' := stdSimplex_comp_equiv e hd
  obtain ⟨huniq, hδ, hZc, hdom, hoth, hsum⟩ := h (d ∘ e.symm) hd' (e i) hi
  refine ⟨fun j hj => e.injective (huniq (e j) hj), hδ, ?_, ?_, ?_, ?_⟩
  · intro k hk π
    have hc := hZc (e k) hk (pullbackOrder e.symm π)
    dsimp only at hc ⊢
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, predecessorMass_push e d π k] using hc
  · intro b hb s hs σ hσ
    refine meshTestPasses_of_equiv_pred e
      (fZ := fun x => if 1 - d i = 0 then basicControl (d i) 0
        else fun r => (1 - x / (1 - d i)) * basicControl (d i) 0 r +
          (x / (1 - d i)) * basicControl (d i) (1 - d i) r) ?_
    exact hdom b hb s hs σ hσ
  · intro j hji hj s hs σ hσ
    have hji' : e j ≠ e i := fun heq => hji (e.injective heq)
    refine meshTestPasses_of_equiv_pred e
      (fZ := fun x => if 1 - d j = 0 then basicControl (d j) 0
        else fun r => (1 - x / (1 - d j)) * basicControl (d j) 0 r +
          (x / (1 - d j)) * basicControl (d j) (1 - d j) r) ?_
    exact hoth (e j) hji' hj s hs σ hσ
  · dsimp only at hsum ⊢
    have heq : ∑ k : ULift.{u} V, (if k = e i then (1 : ℝ) else sec7Delta * (d ∘ e.symm) k) =
        ∑ k : V, (if k = i then (1 : ℝ) else sec7Delta * d k) := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [e.injective.eq_iff]
    rwa [heq] at hsum

lemma lower_all_vertices_small.{u} (h : S_clm_all_vertices_small.{u}) :
    S_clm_all_vertices_small.{0} := by
  intro V _ _ d hd hle
  let e : V ≃ ULift.{u} V := Equiv.ulift.symm
  have hd' := stdSimplex_comp_equiv e hd
  have hle' : ∀ j : ULift.{u} V, (d ∘ e.symm) j ≤ sec7M := fun j => hle (e.symm j)
  have hpart1 : ∀ (i : V), 0 < d i →
      ∀ (B_i : ℝ),
        sec7Delta * d i ≤ B_i →
        B_i ≤ d i / sec7M →
        (sec7Kappa (d i) * d i < B_i →
          ∃ bUpper ∈ Set.Icc B_i 1,
            meshTestPasses paperCostTable i d
              (fun π => sec7Control (d i) (predecessorMass d π.precedes i))
              bUpper (1 - bUpper) 1) →
        ∀ b ∈ Set.Icc (sec7Delta * d i) B_i,
          ∃ Z_i : PermanentOrder V → ℝ → ℝ,
            (∀ π : PermanentOrder V,
              IsControl (d i) (predecessorMass d π.precedes i) (Z_i π)) ∧
            (∀ s ∈ ({0, 1 - b} : Set ℝ), ∀ σ ∈ ({0, 1} : Set ℝ),
              meshTestPasses paperCostTable i d Z_i b s σ) := by
    intro i hi B_i hB0 hB1 hmk b hb
    have hmk' : sec7Kappa (d i) * d i < B_i →
        ∃ bUpper ∈ Set.Icc B_i 1,
          meshTestPasses paperCostTable (e i) (d ∘ e.symm)
            (fun π => sec7Control (d i) (predecessorMass (d ∘ e.symm) π.precedes (e i)))
            bUpper (1 - bUpper) 1 := by
      intro hgt
      obtain ⟨bU, hbU, hpU⟩ := hmk hgt
      refine ⟨bU, hbU, ?_⟩
      exact meshTestPasses_of_equiv_pred e.symm
        (fZ := fun x => sec7Control (d i) x) hpU
    obtain ⟨ZW, hZWc, hZWp⟩ := (h (d ∘ e.symm) hd' hle').1 (e i) hi B_i hB0 hB1 hmk' b hb
    refine ⟨fun π => ZW (pullbackOrder e.symm π), fun π => ?_, fun s hs σ hσ => ?_⟩
    · have hc := hZWc (pullbackOrder e.symm π)
      rwa [predecessorMass_push e d π i] at hc
    · exact meshTestPasses_of_equiv e
        (fun π => by simp only [pullbackOrder_symm_pullbackOrder]) (hZWp s hs σ hσ)
  refine ⟨hpart1, ?_⟩
  classical
  intro B b hall
  refine ⟨fun i => if hi : 0 < d i then
    Classical.choose (hpart1 i hi (B i) (hall i hi).1 (hall i hi).2.1 (hall i hi).2.2.1
      (b i) (hall i hi).2.2.2)
    else fun _ _ => 0, fun i hi => ?_⟩
  simp only [dif_pos hi]
  exact Classical.choose_spec (hpart1 i hi (B i) (hall i hi).1 (hall i hi).2.1
    (hall i hi).2.2.1 (b i) (hall i hi).2.2.2)

lemma finite_rules_apply.{u, v} (h : S_clm_finite_rules_closed_graph.{u, v})
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (T : CostTable)
    {R : Type} [Fintype R]
    (C : R → Set (ι → ℝ))
    (uRule : R → (ι → ℝ) → ι → ℝ)
    (hsub : ∀ r : R, C r ⊆ stdSimplex ℝ ι)
    (hcl : ∀ r : R, IsClosed (C r))
    (hcov : stdSimplex ℝ ι ⊆ ⋃ r : R, C r)
    (hcont : ∀ r : R, ∀ i : ι, ContinuousOn (fun d => uRule r d i) (C r))
    (hbnd : ∀ r : R, ∀ d ∈ C r,
      (∀ i : ι, sec7Delta * d i ≤ uRule r d i ∧ uRule r d i ≤ d i / sec7M) ∧
      1 ≤ ∑ i : ι, uRule r d i)
    (hfeas : ∀ r : R, ∀ d ∈ C r, ∀ i : ι, 0 < d i →
      ∀ b ∈ Set.Icc (sec7Delta * d i) (uRule r d i), b ≤ 1 →
        ∃ Z : PermanentOrder ι → ℝ → ℝ,
          (∀ π : PermanentOrder ι, IsControl (d i) (alg1PredMass d π i) (Z π)) ∧
          ∀ s ∈ ({0, 1 - b} : Set ℝ), ∀ σ ∈ ({0, 1} : Set ℝ),
            meshTestPasses T i d Z b s σ)
    (p : ι → ℝ) (hp : p ∈ stdSimplex ℝ ι) :
    ∃ d ∈ stdSimplex ℝ ι, ∃ Z : ι → PermanentOrder ι → ℝ → ℝ,
      (∀ i : ι, 0 < p i → sec7M * p i ≤ d i ∧ 0 < sec7M * p i) ∧
      (∀ i : ι, 0 < d i →
        (∀ π : PermanentOrder ι, IsControl (d i) (alg1PredMass d π i) (Z i π)) ∧
        ∀ s ∈ ({0, 1 - p i} : Set ℝ), ∀ σ ∈ ({0, 1} : Set ℝ),
          meshTestPasses T i d (Z i) (p i) s σ) := by
  let e : ι ≃ ULift.{u} ι := Equiv.ulift.symm
  let proj : (ULift.{u} ι → ℝ) → (ι → ℝ) := fun d' => d' ∘ e
  have hproj_cont : Continuous proj := continuous_pi fun i => continuous_apply (e i)
  let C' : ULift.{v} R → Set (ULift.{u} ι → ℝ) := fun r' => proj ⁻¹' C r'.down
  let uRule' : ULift.{v} R → (ULift.{u} ι → ℝ) → ULift.{u} ι → ℝ :=
    fun r' d' i' => uRule r'.down (proj d') (e.symm i')
  have hres := h (ι := ULift.{u} ι) T (R := ULift.{v} R) C' uRule'
    (fun r' d' hd' => by
      have h0 := hsub r'.down hd'
      exact stdSimplex_comp_equiv e h0)
    (fun r' => (hcl r'.down).preimage hproj_cont)
    (fun d' hd' => by
      have h0 : proj d' ∈ stdSimplex ℝ ι := stdSimplex_comp_equiv e.symm hd'
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hcov h0)
      exact Set.mem_iUnion.mpr ⟨ULift.up r, hr⟩)
    (fun r' i' =>
      (hcont r'.down (e.symm i')).comp hproj_cont.continuousOn (fun _ hd' => hd'))
    (fun r' d' hd' => by
      obtain ⟨hb1, hb2⟩ := hbnd r'.down (proj d') hd'
      refine ⟨fun i' => hb1 (e.symm i'), ?_⟩
      have hs : ∑ i' : ULift.{u} ι, uRule' r' d' i' = ∑ i : ι, uRule r'.down (proj d') i :=
        sum_ulift.{u} (fun i => uRule r'.down (proj d') i)
      rwa [hs])
    (fun r' d' hd' i' hi' b hb hb1 => by
      obtain ⟨ZV, hZVc, hZVp⟩ := hfeas r'.down (proj d') hd' (e.symm i') hi' b hb hb1
      refine ⟨fun π' => ZV (pullbackOrder e π'), fun π' => ?_, fun s hs σ hσ => ?_⟩
      · have hc := hZVc (pullbackOrder e π')
        have hpm : alg1PredMass (proj d') (pullbackOrder e π') (e.symm i') =
            alg1PredMass d' π' i' := by
          have := alg1PredMass_pullbackOrder e (proj d') π' (e.symm i')
          exact this
        rwa [hpm] at hc
      · exact meshTestPasses_of_equiv e.symm
          (fun π => congrArg ZV (pullbackOrder_symm_pullbackOrder e.symm π)) (hZVp s hs σ hσ))
  obtain ⟨d', hd', Z', _, hpos', hZ'⟩ := hres.2 (p ∘ e.symm) (stdSimplex_comp_equiv e hp)
  refine ⟨proj d', stdSimplex_comp_equiv e.symm hd',
    fun i π => Z' (e i) (pullbackOrder e.symm π),
    fun i hi => hpos' (e i) hi, fun i hi => ?_⟩
  obtain ⟨hZ'c, hZ'p⟩ := hZ' (e i) hi
  refine ⟨fun π => ?_, fun s hs σ hσ => ?_⟩
  · have hc := hZ'c (pullbackOrder e.symm π)
    have hpm : alg1PredMass d' (pullbackOrder e.symm π) (e i) =
        alg1PredMass (proj d') π i := alg1PredMass_push e (proj d') π i
    rwa [hpm] at hc
  · exact meshTestPasses_of_equiv e
      (fun π' => by simp only [pullbackOrder_symm_pullbackOrder]) (hZ'p s hs σ hσ)

lemma lower_fixed_box_props.{u} (h : S_clm_fixed_box_props.{u}) : S_clm_fixed_box_props.{0} := by
  intro box hbox
  obtain ⟨h1, h2⟩ := h box hbox
  refine ⟨fun {ι} _ d hd => ?_, h2⟩
  let d' : ULift.{u} ι → ℝ := d ∘ ULift.down
  have hd' : d' ∈ box.region (ULift.{u} ι) := by
    rcases hd with ⟨hds, hle, ha, hb, hc, hm⟩
    refine ⟨stdSimplex_comp_equiv Equiv.ulift.symm hds, fun j => hle j.down, ?_, ?_, ?_, ?_⟩
    · simpa only [d', totalExcess_ulift] using ha
    · simpa only [d', totalExcess_ulift] using hb
    · simpa only [d', totalExcess_ulift] using hc
    · intro hβ; simpa only [d', totalExcess_ulift] using hm hβ
  obtain ⟨hs, hcap⟩ := h1 d' hd'
  refine ⟨?_, fun j => hcap (ULift.up j)⟩
  rwa [show ∑ j : ULift.{u} ι, box.priceCurve (d' j) = ∑ j : ι, box.priceCurve (d j) from
    sum_ulift.{u} (fun j => box.priceCurve (d j))] at hs

lemma lower_adaptive_layer_props.{u} (h : S_clm_adaptive_layer_props.{u}) :
    S_clm_adaptive_layer_props.{0} := by
  intro ι _ d hd hle tr htr hgM
  let liftD : (ι → ℝ) → (ULift.{u} ι → ℝ) := fun f => f ∘ ULift.down
  have hd' : liftD d ∈ stdSimplex ℝ (ULift.{u} ι) := stdSimplex_comp_equiv Equiv.ulift.symm hd
  have hle' : ∀ j : ULift.{u} ι, liftD d j ≤ sec7M := fun j => hle j.down
  obtain ⟨hex, hcont, hpos, hlt, hn0s, hn1s, hceil, hn1, hn0, hHeq, hUeq⟩ :=
    h (liftD d) hd' hle' tr htr hgM
  dsimp only at hex hcont hpos hlt hn0s hn1s hceil hn1 hn0 hHeq hUeq ⊢
  simp only [liftD, isLayerThreshold_ulift, layerH_ulift, layerLowerH_ulift, layerU_ulift,
    layerN0_ulift, layerN1_ulift, totalExcess_ulift] at hex hpos hlt hn0s hn1s hceil hn1 hn0 hHeq hUeq
  have hcont0 : ContinuousOn (layerH tr) {d' : ι → ℝ | d' ∈ stdSimplex ℝ ι ∧ ∀ j, d' j ≤ sec7M} := by
    have hlc : Continuous liftD := continuous_pi fun j => continuous_apply j.down
    have hcomp := hcont.comp hlc.continuousOn (s := {d' : ι → ℝ | d' ∈ stdSimplex ℝ ι ∧ ∀ j, d' j ≤ sec7M})
      (fun f hf => ⟨stdSimplex_comp_equiv Equiv.ulift.symm hf.1, fun j => hf.2 j.down⟩)
    have hfeq : layerH tr ∘ liftD = layerH tr := by
      funext f; exact layerH_ulift.{u} tr f
    rwa [hfeq] at hcomp
  simp only [Function.comp_apply] at hn0s hn1s
  rw [sum_ulift.{u} (fun j => layerDelta0 (layerLowerH tr d) (d j))] at hn0s
  rw [sum_ulift.{u} (fun j => layerDelta1 (layerLowerH tr d) (layerH tr d) (d j))] at hn1s
  exact ⟨hex, hcont0, hpos, hlt, hn0s, hn1s, hceil, hn1, hn0, hHeq, hUeq⟩

lemma lower_bank_small_ranges.{u} (h : S_clm_bank_small_ranges.{u}) :
    S_clm_bank_small_ranges.{0} := by
  intro ι _ d hd hpsi hle
  let d' : ULift.{u} ι → ℝ := d ∘ ULift.down
  have hpsi' : (28 / 100 : ℝ) ≤ psi d' (9 / 100) := by
    simpa only [psi, d', totalExcess_ulift] using hpsi
  have hr := h d' (stdSimplex_comp_equiv Equiv.ulift.symm hd) hpsi' (fun j => hle j.down)
  dsimp only at hr ⊢
  simpa only [d', layerH_ulift, layerN0_ulift] using hr

lemma lower_count_region_props.{u} (h : S_clm_count_region_props.{u}) :
    S_clm_count_region_props.{0} := by
  intro tr reg h0 h1 hpd
  obtain ⟨ha, hb⟩ := h tr reg h0 h1 hpd
  refine ⟨ha, fun htr hnn {ι} _ d hd hmem => ?_⟩
  let d' : ULift.{u} ι → ℝ := d ∘ ULift.down
  have hmem' : (layerN0 tr d', layerN1 tr d') ∈ reg.rect := by
    simpa only [d', layerN0_ulift, layerN1_ulift] using hmem
  have hs := hb htr hnn d' (stdSimplex_comp_equiv Equiv.ulift.symm hd) hmem'
  simp only [d', layerH_ulift, layerU_ulift, Function.comp_apply] at hs
  rwa [sum_ulift.{u} (fun j => reg.priceCurve tr (layerH tr d, layerU tr d) (d j))] at hs

lemma lower_rstar_majorizes.{u} (h : S_clm_rstar_majorizes.{u}) :
    S_clm_rstar_majorizes.{0} := by
  intro ι _ _ tr htr d hd i hi
  let e : ι ≃ ULift.{u} ι := Equiv.ulift.symm
  let d' : ULift.{u} ι → ℝ := d ∘ ULift.down
  have hr := h tr htr d' (stdSimplex_comp_equiv e hd) (ULift.up i) hi
  dsimp only at hr ⊢
  have hy0 : layerRivalY0 tr d' (d i) = layerRivalY0 tr d (d i) := by
    simp only [layerRivalY0, d', layerLowerH_ulift, layerN0_ulift]
  have hy1 : layerRivalY1 tr d' (d i) = layerRivalY1 tr d (d i) := by
    simp only [layerRivalY1, d', layerLowerH_ulift, layerH_ulift, layerN1_ulift]
  have hE : layerRivalExcess tr d' (d i) = layerRivalExcess tr d (d i) := by
    simp only [layerRivalExcess, d', layerH_ulift, layerV_ulift]
  have hre : layerRStarEntry tr d' (d i) = layerRStarEntry tr d (d i) := by
    funext l; simp only [layerRStarEntry, hE, hy0, hy1, d', layerH_ulift]
  have hrl : layerRStarList tr d' (d i) = layerRStarList tr d (d i) := by
    simp only [layerRStarList, hE, hy0, hy1, d', layerH_ulift]
  have hdi : d' (ULift.up i) = d i := rfl
  rcases hr with ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
  rw [hdi, hre] at c1 c2 c3
  rw [hdi, hre, hrl] at c4
  rw [hdi, hrl] at c5
  rw [hdi, hy0, hy1, hE, hre, layerH_ulift] at c8
  refine ⟨c1, c2, c3, c4, c5, ?_, ?_, c8⟩
  · intro m em
    let em' : Fin m ≃ {j : ULift.{u} ι // j ≠ ULift.up i} :=
      { toFun := fun j => ⟨ULift.up (em j).1, fun heq => (em j).2 (congrArg ULift.down heq)⟩
        invFun := fun j => em.symm ⟨j.1.down, fun heq => j.2 (ULift.ext _ _ heq)⟩
        left_inv := fun j => by simp
        right_inv := fun j => by ext; simp }
    have hm := c6 em'
    have haux : ∀ (l₁ l₂ : List ℝ), l₁ = l₂ →
        Majorizes (fun idx : Fin l₁.length => l₁[idx]) (fun j : Fin m => d (em j).1) →
        Majorizes (fun idx : Fin l₂.length => l₂[idx]) (fun j : Fin m => d (em j).1) := by
      rintro l _ rfl hl; exact hl
    exact haux _ _ hrl hm
  · intro k S hS hSc
    let S' : Finset (ULift.{u} ι) := S.map e.toEmbedding
    have hS' : S' ⊆ Finset.univ.erase (ULift.up i) := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
      have hji : j ≠ i := (Finset.mem_erase.mp (hS hj)).1
      exact Finset.mem_erase.mpr ⟨fun heq => hji (congrArg ULift.down heq), Finset.mem_univ _⟩
    have hS'c : S'.card ≤ k := by simpa [S'] using hSc
    have hc7 := c7 k S' hS' hS'c
    simp only [S', Finset.sum_map, Equiv.coe_toEmbedding, hdi, hy0, hy1, hE, d', e,
      Equiv.ulift_symm_apply, Function.comp_apply, layerLowerH_ulift, layerH_ulift] at hc7
    exact hc7

lemma lower_lem_8_1.{u} (h : S_lem_8_1.{u}) : S_lem_8_1.{0} := by
  intro ι _ _ d hd_nn hd_sum hd_le i hi g ν wbar H hg0 hg1 hν hνw hH hroot hgH c hc m
  let d' : ULift.{u} ι → ℝ := d ∘ ULift.down
  have hs0 : ∑ j : ULift.{u} ι, d' j = 1 := (sum_ulift.{u} d).trans hd_sum
  have hsH : ∑ j : ULift.{u} ι, max (d' j - H) 0 = ∑ j : ι, max (d j - H) 0 :=
    sum_ulift.{u} (fun j => max (d j - H) 0)
  have hsgH : ∑ j : ULift.{u} ι, max (d' j - g * H) 0 = ∑ j : ι, max (d j - g * H) 0 :=
    sum_ulift.{u} (fun j => max (d j - g * H) 0)
  have hroot' : (∑ j : ULift.{u} ι, max (d' j - H) 0) +
      ν * (∑ j : ULift.{u} ι, max (d' j - g * H) 0) = wbar := by
    rw [hsH, hsgH]; exact hroot
  have hc' : roundedCaseCond g H
      (((∑ j : ULift.{u} ι, max (d' j - g * H) 0) - (∑ j : ULift.{u} ι, max (d' j - H) 0)) /
        ((1 - g) * H))
      (d' (ULift.up i)) (∀ j : ULift.{u} ι, j ≠ ULift.up i → d' j ≤ H) c := by
    rw [hsH, hsgH]
    cases c with
    | case0 => exact hc
    | case1 => exact hc
    | case2 => exact hc
    | case3 =>
      refine ⟨hc.1, hc.2.imp id fun ⟨heq, hsec⟩ => ⟨heq, fun j hji => ?_⟩⟩
      exact hsec j.down (fun h0 => hji (ULift.ext _ _ h0))
  have hr := h d' (fun j => hd_nn j.down) hs0 (fun j => hd_le j.down) (ULift.up i) hi
    g ν wbar H hg0 hg1 hν hνw hH hroot' hgH c hc' m
  dsimp only at hr ⊢
  simp only [hsH, hsgH] at hr
  exact hr

lemma lower_lem_8_2.{u} (h : S_lem_8_2.{u}) : S_lem_8_2.{0} := by
  intro T hT t ht0 htM η hη K s hsc r rStar lam p f hr_nn hr_sum hl_nn hl_sum hrS hp hf htest hfee
  let e : K ≃ ULift.{u} K := Equiv.ulift.symm
  let s' : Finset (ULift.{u} K) := s.map e.toEmbedding
  have hmem : ∀ x ∈ s', x.down ∈ s := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨k, hk, rfl⟩
    exact hk
  have hr := h T hT t ht0 htM η hη s' (by simpa [s'] using hsc)
    (r ∘ ULift.down) rStar (lam ∘ ULift.down) (p ∘ ULift.down) (f ∘ ULift.down)
    (fun k hk => hr_nn k.down (hmem k hk))
    (fun k hk => hr_sum k.down (hmem k hk))
    (fun k hk => hl_nn k.down (hmem k hk))
    (by simpa [s', Finset.sum_map, e] using hl_sum)
    (fun l => by simpa [s', Finset.sum_map, e] using hrS l)
    (fun k hk => hp k.down (hmem k hk))
    (fun k hk => hf k.down (hmem k hk))
    (fun k hk => htest k.down (hmem k hk))
    (fun i hi k hk hne => hfee i.down (hmem i hi) k.down (hmem k hk)
      (fun heq => hne (ULift.ext _ _ heq)))
  obtain ⟨pStar, hp1, hp2, hp3⟩ := hr
  refine ⟨pStar, ?_, hp2, fun m hm1 hm2 => hp3 m hm1 (fun k hk => hm2 k.down (hmem k hk))⟩
  simpa [avgPrice, s', Finset.sum_map, e] using hp1

lemma lower_price_averaging.{u} (h : S_clm_price_averaging.{u}) : S_clm_price_averaging.{0} := by
  intro K s L lam p zVec DVec z D t hl_nn hl_sum hz hD hp_le hprice
  let e : K ≃ ULift.{u} K := Equiv.ulift.symm
  let s' : Finset (ULift.{u} K) := s.map e.toEmbedding
  have hmem : ∀ x ∈ s', x.down ∈ s := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨k, hk, rfl⟩
    exact hk
  have hr := h s' L (lam ∘ ULift.down) (p ∘ ULift.down)
    (zVec ∘ ULift.down) (DVec ∘ ULift.down) z D t
    (fun k hk => hl_nn k.down (hmem k hk))
    (by simpa [s', Finset.sum_map, e] using hl_sum)
    (by simpa [s', Finset.sum_map, e] using hz)
    (by simpa [s', Finset.sum_map, e] using hD)
    (fun k hk hpos => hp_le k.down (hmem k hk) hpos)
    (fun i hi k hk hpi hpk => hprice i.down (hmem i hi) k.down (hmem k hk) hpi hpk)
  dsimp only at hr ⊢
  simpa [avgPrice, s', Finset.sum_map, e] using hr

end UL.Proof_prop_6_1_RaceP
