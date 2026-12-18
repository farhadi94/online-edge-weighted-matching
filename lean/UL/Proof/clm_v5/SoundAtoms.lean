import UL.Proof.clm_v5.SoundCore
import UL.Stmt.clm_a3_bernstein_cell
set_option autoImplicit false

/-!
# Exact atom probabilities of the random extended permanent order

For the tested vertex `none`, `n` listed rivals placed injectively at `some (ι j)`, and a new
rival `B`, the probability (under `keyMeasureWithPhantom`) that the extended permanent order has
predecessor set `S` among the listed rivals, key class `τ` at the tested vertex, and new-rival
bit `e` is exactly `trueMass n β S τ e`.
-/

namespace UL.Proof_clm_v5

open UL MeasureTheory

/-! ### Basic facts on the uniform and key measures -/

private lemma ua_uniformUnitMeasure_eq :
    uniformUnitMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  unfold uniformUnitMeasure ProbabilityTheory.cond
  simp [Real.volume_Icc]

private lemma ua_isProb_uniform : IsProbabilityMeasure uniformUnitMeasure := by
  refine ⟨?_⟩
  rw [ua_uniformUnitMeasure_eq, Measure.restrict_apply_univ, Real.volume_Icc]
  simp

private lemma ua_noAtoms_uniform : NoAtoms uniformUnitMeasure := by
  rw [ua_uniformUnitMeasure_eq]
  infer_instance

private lemma ua_isProb_keyMeasure (W : Type*) [Fintype W] :
    IsProbabilityMeasure (keyMeasure W) := by
  haveI := ua_isProb_uniform
  unfold keyMeasure
  infer_instance

private lemma ua_isProb_keyMeasureWithPhantom (V : Type*) [Fintype V] :
    IsProbabilityMeasure (keyMeasureWithPhantom V) := by
  haveI := ua_isProb_uniform
  haveI := ua_isProb_keyMeasure V
  unfold keyMeasureWithPhantom
  infer_instance

private lemma ua_uniform_Iio {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    uniformUnitMeasure (Set.Iio x) = ENNReal.ofReal x := by
  rw [ua_uniformUnitMeasure_eq, Measure.restrict_apply measurableSet_Iio]
  have hinter : Set.Iio x ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 x := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨hyx, hy0, _⟩; exact ⟨hy0, hyx⟩
    · rintro ⟨hy0, hyx⟩; exact ⟨hyx, hy0, by linarith [hx.2]⟩
  rw [hinter, Real.volume_Ico, sub_zero]

private lemma ua_uniform_Ici {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    uniformUnitMeasure (Set.Ici x) = ENNReal.ofReal (1 - x) := by
  rw [ua_uniformUnitMeasure_eq, Measure.restrict_apply measurableSet_Ici]
  have hinter : Set.Ici x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc x 1 := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    constructor
    · rintro ⟨hxy, _, hy1⟩; exact ⟨hxy, hy1⟩
    · rintro ⟨hxy, hy1⟩; exact ⟨hxy, by linarith [hx.1], hy1⟩
  rw [hinter, Real.volume_Icc]

/-- Measure of `{y | y < x}` or its complement, according to a boolean side. -/
private lemma ua_uniform_side (b : Prop) [Decidable b] {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    uniformUnitMeasure {y : ℝ | y < x ↔ b} = ENNReal.ofReal (if b then x else 1 - x) := by
  by_cases hb : b
  · have : {y : ℝ | y < x ↔ b} = Set.Iio x := by ext y; simp [hb]
    rw [this, ua_uniform_Iio hx, if_pos hb]
  · have : {y : ℝ | y < x ↔ b} = Set.Ici x := by ext y; simp [hb]
    rw [this, ua_uniform_Ici hx, if_neg hb]

private lemma ua_measurable_keyClassOfKey : Measurable keyClassOfKey := by
  unfold keyClassOfKey
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    measurable_const

private lemma ua_measurableSet_keyBin (τ : Fin 4) : MeasurableSet (keyBin τ) := by
  fin_cases τ
  · exact measurableSet_Ico
  · exact measurableSet_Ico
  · exact measurableSet_Ico
  · exact measurableSet_Icc

private lemma ua_keyBin_subset_Icc (τ : Fin 4) : keyBin τ ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  fin_cases τ <;> simp only [keyBin, Set.mem_Ico, Set.mem_Icc] at hx ⊢ <;>
    constructor <;> linarith

private lemma ua_keyClassOfKey_eq_iff {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (τ : Fin 4) :
    keyClassOfKey x = τ ↔ x ∈ keyBin τ := by
  rcases hx with ⟨hx0, hx1⟩
  fin_cases τ <;>
    simp only [keyClassOfKey, keyBin, Set.mem_Ico, Set.mem_Icc, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk] <;>
    split_ifs <;>
    constructor <;> intro h <;>
    first | (exfalso; revert h; decide) | (constructor <;> linarith) | rfl | linarith

private lemma ua_setLIntegral_keyBin_ofReal (τ : Fin 4) {f : ℝ → ℝ}
    (hf : Continuous f) (hf0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) :
    ∫⁻ x in keyBin τ, ENNReal.ofReal (f x) ∂volume =
      ENNReal.ofReal (∫ x in keyCutPoint τ.castSucc..keyCutPoint τ.succ, f x) := by
  have hint : IntegrableOn f (keyBin τ) volume :=
    (hf.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set (ua_keyBin_subset_Icc τ)
  have hae : 0 ≤ᵐ[volume.restrict (keyBin τ)] f :=
    (ae_restrict_mem (ua_measurableSet_keyBin τ)).mono fun x hx =>
      hf0 x (ua_keyBin_subset_Icc τ hx)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae]
  congr 1
  fin_cases τ
  · change ∫ x in Set.Ico (0 : ℝ) (9 / 100), f x = ∫ x in (0 : ℝ)..(9 / 100), f x
    rw [← integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
  · change ∫ x in Set.Ico (9 / 100 : ℝ) (24 / 100), f x = ∫ x in (9 / 100 : ℝ)..(24 / 100), f x
    rw [← integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
  · change ∫ x in Set.Ico (24 / 100 : ℝ) (1 / 2), f x = ∫ x in (24 / 100 : ℝ)..(1 / 2), f x
    rw [← integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
  · change ∫ x in Set.Icc (1 / 2 : ℝ) 1, f x = ∫ x in (1 / 2 : ℝ)..1, f x
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]

private lemma ua_keyCut_mono (τ : Fin 4) :
    0 ≤ keyCutPoint τ.castSucc ∧ keyCutPoint τ.castSucc ≤ keyCutPoint τ.succ ∧
      keyCutPoint τ.succ ≤ 1 := by
  fin_cases τ <;> norm_num [keyCutPoint]

/-! ### Permanent order of keys: ranks, measurability -/

private lemma ua_rank_lt_iff {W : Type*} [Fintype W]
    (θ : W → ℝ) (a b : W) :
    (permanentOrderOfKeys θ).rank a < (permanentOrderOfKeys θ).rank b ↔
      θ a < θ b ∨ (θ a = θ b ∧ Fintype.equivFin W a < Fintype.equivFin W b) := by
  let e₀ : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let f : W → Lex (ℝ × Fin (Fintype.card W)) := fun v => toLex (θ v, e₀ v)
  let h_inj : Function.Injective f := fun x y hxy =>
    e₀.injective (Prod.ext_iff.mp (ofLex.injective hxy)).2
  letI : LinearOrder W := LinearOrder.lift' f h_inj
  let iso : Fin (Fintype.card W) ≃o W := monoEquivOfFin W rfl
  change iso.toEquiv.symm a < iso.toEquiv.symm b ↔ _
  rw [← iso.lt_iff_lt]
  have ha : iso (iso.toEquiv.symm a) = a := iso.toEquiv.apply_symm_apply a
  have hb : iso (iso.toEquiv.symm b) = b := iso.toEquiv.apply_symm_apply b
  rw [ha, hb]
  change f a < f b ↔ _
  exact Prod.Lex.lt_iff

private lemma ua_precedes_iff_of_ne {W : Type*} [Fintype W] (θ : W → ℝ) {a b : W}
    (h : θ a ≠ θ b) : (permanentOrderOfKeys θ).precedes a b ↔ θ a < θ b := by
  unfold PermanentOrder.precedes
  rw [ua_rank_lt_iff]
  simp [h]

private lemma ua_fin_strictMono_le {n : ℕ} {g : Fin n → Fin n} (hg : StrictMono g) :
    ∀ k : Fin n, k ≤ g k := by
  intro ⟨m, hm⟩
  induction m with
  | zero => exact show (0 : ℕ) ≤ (g ⟨0, hm⟩).val from Nat.zero_le _
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have h1 : (⟨m, hm'⟩ : Fin n) ≤ g ⟨m, hm'⟩ := ih hm'
    have h2 : g ⟨m, hm'⟩ < g ⟨m + 1, hm⟩ := hg (by exact Nat.lt_succ_self m)
    exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2))

private lemma ua_fin_equiv_eq_id_of_strictMono {n : ℕ} (g : Fin n ≃ Fin n) (hg : StrictMono g) :
    ∀ k : Fin n, g k = k := by
  have hgs : StrictMono g.symm := by
    intro x y hxy
    by_contra h
    have hle : g.symm y ≤ g.symm x := le_of_not_gt h
    have : y ≤ x := by simpa using hg.monotone hle
    exact not_lt_of_ge this hxy
  intro k
  apply le_antisymm
  · have h := ua_fin_strictMono_le hgs (g k)
    simpa using h
  · exact ua_fin_strictMono_le hg k

private lemma ua_measurable_permanentOrderOfKeys (W : Type*) [Fintype W] :
    Measurable (permanentOrderOfKeys (V := W)) := by
  intro s _
  have hs : permanentOrderOfKeys ⁻¹' s = ⋃ π ∈ s, permanentOrderOfKeys ⁻¹' ({π} : Set _) := by
    ext θ; simp
  rw [hs]
  refine (Set.toFinite s).measurableSet_biUnion fun π _ => ?_
  have hpre : permanentOrderOfKeys ⁻¹' ({π} : Set (PermanentOrder W)) =
      (⋂ a : W, {θ : W → ℝ | keyClassOfKey (θ a) = π.keyClass a}) ∩
      (⋂ a : W, ⋂ b : W, ⋂ (_ : π.rank a < π.rank b),
        {θ : W → ℝ | θ a < θ b ∨
          (θ a = θ b ∧ Fintype.equivFin W a < Fintype.equivFin W b)}) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_setOf_eq, ← ua_rank_lt_iff]
    constructor
    · rintro rfl
      exact ⟨fun _ => rfl, fun _ _ h => h⟩
    · rintro ⟨hk, hr⟩
      apply (PermanentOrder.equivSubtype W).injective
      apply Subtype.ext
      apply Prod.ext
      · let g : Fin (Fintype.card W) ≃ Fin (Fintype.card W) :=
          π.rank.symm.trans (permanentOrderOfKeys θ).rank
        have hg : StrictMono g := by
          intro x y hxy
          exact hr (π.rank.symm x) (π.rank.symm y) (by simpa using hxy)
        ext a
        have := ua_fin_equiv_eq_id_of_strictMono g hg (π.rank a)
        simpa [g, PermanentOrder.equivSubtype] using congrArg Fin.val this
      · funext a
        exact hk a
  rw [hpre]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun a => ?_
    exact (ua_measurable_keyClassOfKey.comp (measurable_pi_apply a)) (measurableSet_singleton _)
  · refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      MeasurableSet.iInter fun _ => ?_
    refine (measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)).union ?_
    exact (measurableSet_eq_fun (measurable_pi_apply a) (measurable_pi_apply b)).inter
      (MeasurableSet.const _)

private lemma ua_measurable_extendKeys (V : Type*) :
    Measurable (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) := by
  refine measurable_pi_lambda _ fun w => ?_
  cases w with
  | base v => exact (measurable_pi_apply v).comp measurable_fst
  | phantom => exact measurable_snd

private lemma ua_measurable_extendedPermanentOrder (V : Type*) [Fintype V] :
    Measurable (fun p : (V → ℝ) × ℝ => extendedPermanentOrder p.1 p.2) :=
  (ua_measurable_permanentOrderOfKeys _).comp (ua_measurable_extendKeys V)

private lemma ua_prod_withPhantom {V : Type*} [Fintype V] (f : WithPhantom V → ENNReal) :
    ∏ u : WithPhantom V, f u = f .phantom * ∏ v : V, f (.base v) := by
  rw [← (WithPhantom.equivOption V).symm.prod_comp, Fintype.prod_option]
  rfl

private lemma ua_measurePreserving_extendKeys (V : Type*) [Fintype V] :
    MeasurePreserving (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2)
      (keyMeasureWithPhantom V) (keyMeasure (WithPhantom V)) := by
  haveI := ua_isProb_uniform
  haveI := ua_isProb_keyMeasure V
  refine ⟨ua_measurable_extendKeys V, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (ua_measurable_extendKeys V) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (V → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun x : V => s (.base x)) ×ˢ s .phantom := by
    ext ⟨θ, θ_ph⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun x => h (.base x), h .phantom⟩
    · rintro ⟨hb, hp⟩ w
      cases w with
      | base x => exact hb x
      | phantom => exact hp
  rw [hpre, keyMeasureWithPhantom, Measure.prod_prod, keyMeasure, Measure.pi_pi,
    ua_prod_withPhantom, mul_comm]

/-! ### Splitting one coordinate off the key measure -/

private lemma ua_prod_splitAt {W : Type*} [Fintype W] [DecidableEq W] (a : W) (f : W → ENNReal) :
    ∏ u : W, f u = f a * ∏ u : {u : W // u ≠ a}, f u.1 := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a)]
  congr 1
  exact Finset.prod_subtype (Finset.univ.erase a) (p := fun u => u ≠ a)
    (fun x => by simp) f

private def ua_splitAtEquiv {W : Type*} [DecidableEq W] (a : W) :
    (W → ℝ) ≃ᵐ ℝ × ({u : W // u ≠ a} → ℝ) where
  toFun f := (f a, fun u => f u.1)
  invFun p u := if h : u = a then p.1 else p.2 ⟨u, h⟩
  left_inv f := by ext u; by_cases h : u = a <;> simp [h]
  right_inv p := by
    rcases p with ⟨x, g⟩
    apply Prod.ext
    · simp
    · ext u; simp [u.2]
  measurable_toFun := (measurable_pi_apply a).prodMk
    (measurable_pi_lambda _ fun u => measurable_pi_apply u.1)
  measurable_invFun := measurable_pi_lambda _ fun u => by
    by_cases h : u = a
    · simpa [h] using (measurable_fst : Measurable fun p : ℝ × ({u : W // u ≠ a} → ℝ) => p.1)
    · simpa [h] using
        (measurable_pi_apply (⟨u, h⟩ : {u : W // u ≠ a})).comp
          (measurable_snd : Measurable fun p : ℝ × ({u : W // u ≠ a} → ℝ) => p.2)

private lemma ua_splitAtEquiv_symm_apply {W : Type*} [DecidableEq W] (a : W)
    (p : ℝ × ({u : W // u ≠ a} → ℝ)) (u : W) :
    (ua_splitAtEquiv a).symm p u = if h : u = a then p.1 else p.2 ⟨u, h⟩ := rfl

private lemma ua_measurePreserving_splitAt {W : Type*} [Fintype W] [DecidableEq W] (a : W) :
    MeasurePreserving (ua_splitAtEquiv a) (keyMeasure W)
      (uniformUnitMeasure.prod (keyMeasure {u : W // u ≠ a})) := by
  haveI := ua_isProb_uniform
  haveI := ua_isProb_keyMeasure {u : W // u ≠ a}
  refine MeasurePreserving.symm (ua_splitAtEquiv a).symm ?_
  refine ⟨(ua_splitAtEquiv a).symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  have hpre : (ua_splitAtEquiv a).symm ⁻¹' Set.univ.pi s =
      s a ×ˢ Set.univ.pi (fun u : {u : W // u ≠ a} => s u.1) := by
    ext ⟨x, g⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, ua_splitAtEquiv,
      MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk]
    constructor
    · intro h
      exact ⟨by simpa using h a, fun u => by simpa [u.2] using h u.1⟩
    · rintro ⟨ha, hg⟩ u
      by_cases hu : u = a
      · subst hu; simpa using ha
      · simpa [hu] using hg ⟨u, hu⟩
  rw [(ua_splitAtEquiv a).symm.map_apply, hpre, Measure.prod_prod, keyMeasure, Measure.pi_pi,
    ua_prod_splitAt a (fun u => uniformUnitMeasure (s u))]

private lemma ua_ae_keyMeasure_ne {W : Type*} [Fintype W] [DecidableEq W] {a b : W}
    (hba : b ≠ a) : ∀ᵐ ψ ∂(keyMeasure W), ψ b ≠ ψ a := by
  haveI := ua_isProb_uniform
  haveI := ua_noAtoms_uniform
  haveI := ua_isProb_keyMeasure {u : W // u ≠ a}
  rw [ae_iff]
  simp only [not_not]
  let S : Set (ℝ × ({u : W // u ≠ a} → ℝ)) := {p | p.2 ⟨b, hba⟩ = p.1}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun
      ((measurable_pi_apply (⟨b, hba⟩ : {u : W // u ≠ a})).comp measurable_snd)
      measurable_fst
  have hpre : {ψ : W → ℝ | ψ b = ψ a} = ua_splitAtEquiv a ⁻¹' S := rfl
  rw [hpre, (ua_measurePreserving_splitAt a).measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply_symm hS]
  have hzero : ∀ g : {u : W // u ≠ a} → ℝ,
      uniformUnitMeasure ((fun x => (x, g)) ⁻¹' S) = 0 := by
    intro g
    have : (fun x => (x, g)) ⁻¹' S = {g ⟨b, hba⟩} := by
      ext x; simp [S, eq_comm]
    rw [this, measure_singleton]
  simp [hzero]

private lemma ua_ae_keyMeasure_ne_all {W : Type*} [Fintype W] [DecidableEq W] (a : W) :
    ∀ᵐ ψ ∂(keyMeasure W), ∀ b : W, b ≠ a → ψ b ≠ ψ a := by
  rw [ae_all_iff]
  intro b
  by_cases hba : b = a
  · exact Filter.Eventually.of_forall fun _ h => (h hba).elim
  · exact (ua_ae_keyMeasure_ne hba).mono fun _ hp _ => hp

/-! ### The product of the section factors -/

private lemma ua_prod_ite_mem {n : ℕ} (S : Finset (Fin n)) (x : ℝ) :
    ∏ j : Fin n, (if j ∈ S then x else 1 - x) = x ^ S.card * (1 - x) ^ (n - S.card) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  · congr 1; ext j; simp
  · rw [Finset.filter_not, Finset.card_sdiff]
    simp [Finset.filter_mem_eq_inter]

private lemma ua_continuous_bitFactor {n : ℕ} (β : Option (Fin n)) (S : Finset (Fin n))
    (e : Fin 2) : Continuous (bitFactor β S e) := by
  cases β with
  | some j => unfold bitFactor; exact continuous_const
  | none =>
    unfold bitFactor
    split_ifs
    · exact continuous_id
    · exact continuous_const.sub continuous_id

private lemma ua_bitFactor_nonneg {n : ℕ} (β : Option (Fin n)) (S : Finset (Fin n))
    (e : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ bitFactor β S e x := by
  cases β with
  | some j => dsimp only [bitFactor]; split_ifs <;> norm_num
  | none =>
    unfold bitFactor
    split_ifs
    · exact hx.1
    · linarith [hx.2]

/-- The per-coordinate section factor. -/
private noncomputable def ua_factor {m n : ℕ} (ι : Fin n → Fin m)
    (B : WithPhantom (Option (Fin m))) (β : Option (Fin n)) (S : Finset (Fin n)) (e : Fin 2)
    (x : ℝ) (w : WithPhantom (Option (Fin m))) : ℝ :=
  (∏ j : Fin n, if w = .base (some (ι j)) then (if j ∈ S then x else 1 - x) else 1) *
    (if w = B then bitFactor β S e x else 1)

private lemma ua_prod_factor {m n : ℕ} (ι : Fin n → Fin m)
    (B : WithPhantom (Option (Fin m))) (β : Option (Fin n)) (S : Finset (Fin n)) (e : Fin 2)
    (x : ℝ) :
    ∏ w : WithPhantom (Option (Fin m)), ua_factor ι B β S e x w =
      x ^ S.card * (1 - x) ^ (n - S.card) * bitFactor β S e x := by
  unfold ua_factor
  rw [Finset.prod_mul_distrib, Finset.prod_comm, ← ua_prod_ite_mem S x]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_ite_eq']
    simp
  · rw [Finset.prod_ite_eq']
    simp

private lemma ua_factor_base_none {m n : ℕ} (ι : Fin n → Fin m)
    (B : WithPhantom (Option (Fin m))) (hB : B ≠ .base none) (β : Option (Fin n))
    (S : Finset (Fin n)) (e : Fin 2) (x : ℝ) :
    ua_factor ι B β S e x (.base none) = 1 := by
  unfold ua_factor
  rw [if_neg (Ne.symm hB), mul_one]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [if_neg]
  intro h
  cases h

private lemma ua_prod_subtype_ne {W M : Type*} [Fintype W] [DecidableEq W] [CommMonoid M]
    (a : W) (f : W → M) (ha : f a = 1) :
    ∏ u : {u : W // u ≠ a}, f u.1 = ∏ u : W, f u := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a), ha, one_mul]
  exact (Finset.prod_subtype (Finset.univ.erase a) (p := fun u => u ≠ a)
    (fun x => by simp) f).symm

/-- The constraint on the key of a vertex `w ≠ none`, given the tested key `x`. -/
private def ua_side {m n : ℕ} (ι : Fin n → Fin m) (B : WithPhantom (Option (Fin m)))
    (S : Finset (Fin n)) (e : Fin 2) (x : ℝ) (w : WithPhantom (Option (Fin m))) : Set ℝ :=
  {y | (∀ j, w = .base (some (ι j)) → (y < x ↔ j ∈ S)) ∧ (w = B → (y < x ↔ e = 1))}

private lemma ua_uniform_side_eq {m n : ℕ} (ι : Fin n → Fin m) (hι : Function.Injective ι)
    (B : WithPhantom (Option (Fin m))) (β : Option (Fin n))
    (hβ : ∀ j, β = some j ↔ B = .base (some (ι j)))
    (S : Finset (Fin n)) (e : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (w : WithPhantom (Option (Fin m))) :
    uniformUnitMeasure (ua_side ι B S e x w) = ENNReal.ofReal (ua_factor ι B β S e x w) := by
  by_cases hj : ∃ j, w = .base (some (ι j))
  · obtain ⟨j, rfl⟩ := hj
    have hprod : (∏ j' : Fin n, if (WithPhantom.base (some (ι j)) : WithPhantom (Option (Fin m)))
        = .base (some (ι j')) then (if j' ∈ S then x else 1 - x) else 1) =
        (if j ∈ S then x else 1 - x) := by
      rw [Finset.prod_eq_single j]
      · simp
      · intro j' _ hj'
        rw [if_neg]
        intro h
        apply hj'
        apply hι
        have : some (ι j) = some (ι j') := WithPhantom.base.inj h
        exact (Option.some.inj this).symm
      · simp
    have hset1 : ∀ y : ℝ, (∀ j', (WithPhantom.base (some (ι j)) : WithPhantom (Option (Fin m)))
        = .base (some (ι j')) → (y < x ↔ j' ∈ S)) ↔ (y < x ↔ j ∈ S) := by
      intro y
      constructor
      · intro h; exact h j rfl
      · intro h j' hj'
        have : j = j' := hι (Option.some.inj (WithPhantom.base.inj hj'))
        subst this; exact h
    unfold ua_factor ua_side
    rw [hprod]
    simp_rw [hset1]
    by_cases hwB : (WithPhantom.base (some (ι j)) : WithPhantom (Option (Fin m))) = B
    · have hβj : β = some j := (hβ j).mpr hwB.symm
      subst hβj
      simp only [hwB, forall_const, if_true, bitFactor]
      by_cases hc : e = (if j ∈ S then 1 else 0)
      · have hset : {y : ℝ | (y < x ↔ j ∈ S) ∧ (y < x ↔ e = 1)} = {y : ℝ | y < x ↔ j ∈ S} := by
          ext y
          simp only [Set.mem_setOf_eq, and_iff_left_iff_imp]
          intro h
          rw [h]
          by_cases hjS : j ∈ S <;> simp [hjS, hc]
        rw [hset, if_pos hc, mul_one, ua_uniform_side _ hx]
      · have hset : {y : ℝ | (y < x ↔ j ∈ S) ∧ (y < x ↔ e = 1)} = ∅ := by
          ext y
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro h h'
          apply hc
          have : (j ∈ S ↔ e = 1) := h.symm.trans h'
          by_cases hjS : j ∈ S
          · simp [hjS, this.mp hjS]
          · simp only [hjS, if_false]
            have : e ≠ 1 := fun he => hjS (this.mpr he)
            fin_cases e <;> simp_all
        rw [hset, if_neg hc, mul_zero, measure_empty, ENNReal.ofReal_zero]
    · simp only [hwB, IsEmpty.forall_iff, and_true, if_false, mul_one]
      exact ua_uniform_side _ hx
  · push_neg at hj
    have hprod : (∏ j' : Fin n, if w = .base (some (ι j')) then
        (if j' ∈ S then x else 1 - x) else 1) = 1 :=
      Finset.prod_eq_one fun j' _ => if_neg (hj j')
    have hset1 : ∀ y : ℝ, (∀ j', w = .base (some (ι j')) → (y < x ↔ j' ∈ S)) := by
      intro y j' h; exact absurd h (hj j')
    have hset : ua_side ι B S e x w = {y | w = B → (y < x ↔ e = 1)} := by
      ext y
      exact ⟨fun h => h.2, fun h => ⟨hset1 y, h⟩⟩
    rw [hset]
    unfold ua_factor
    rw [hprod, one_mul]
    by_cases hwB : w = B
    · have hβn : β = none := by
        cases hb : β with
        | none => rfl
        | some j => exact absurd ((hβ j).mp hb) (fun h => hj j (hwB.trans h))
      subst hβn
      simp only [hwB, forall_const, if_true, bitFactor]
      have := ua_uniform_side (e = 1) hx
      convert this using 2
    · have huniv : {y : ℝ | w = B → (y < x ↔ e = 1)} = Set.univ := by
        ext y; simp [hwB]
      haveI : IsProbabilityMeasure uniformUnitMeasure := ua_isProb_uniform
      rw [huniv, if_neg hwB, measure_univ, ENNReal.ofReal_one]

private lemma ua_factor_nonneg {m n : ℕ} (ι : Fin n → Fin m)
    (B : WithPhantom (Option (Fin m))) (β : Option (Fin n)) (S : Finset (Fin n)) (e : Fin 2)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (w : WithPhantom (Option (Fin m))) :
    0 ≤ ua_factor ι B β S e x w := by
  unfold ua_factor
  refine mul_nonneg (Finset.prod_nonneg fun j _ => ?_) ?_
  · split_ifs <;> linarith [hx.1, hx.2]
  · split_ifs
    · exact ua_bitFactor_nonneg β S e hx
    · norm_num

private lemma ua_measurableSet_lt_iff {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (P : Prop) :
    MeasurableSet {q | f q < g q ↔ P} := by
  by_cases hP : P
  · simp only [hP, iff_true]; exact measurableSet_lt hf hg
  · simp only [hP, iff_false, not_lt]; exact measurableSet_le hg hf

private lemma ua_measurableSet_mem_side {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) {m n : ℕ} (ι : Fin n → Fin m)
    (B : WithPhantom (Option (Fin m))) (S : Finset (Fin n)) (e : Fin 2)
    (w : WithPhantom (Option (Fin m))) :
    MeasurableSet {q | f q ∈ ua_side ι B S e (g q) w} := by
  unfold ua_side
  simp only [Set.mem_setOf_eq]
  rw [Set.setOf_and]
  refine MeasurableSet.inter ?_ ?_
  · rw [Set.setOf_forall]
    refine MeasurableSet.iInter fun j => ?_
    by_cases hw : w = .base (some (ι j))
    · simpa [hw] using ua_measurableSet_lt_iff hf hg (j ∈ S)
    · simp [hw]
  · by_cases hw : w = B
    · simpa [hw] using ua_measurableSet_lt_iff hf hg (e = 1)
    · simp [hw]

/-- The (tie-free) atom event in terms of the keys. -/
private def ua_atomSet {m n : ℕ} (ι : Fin n → Fin m) (B : WithPhantom (Option (Fin m)))
    (S : Finset (Fin n)) (τ : Fin 4) (e : Fin 2) : Set (WithPhantom (Option (Fin m)) → ℝ) :=
  {θ | keyClassOfKey (θ (.base none)) = τ ∧
    ∀ w, w ≠ .base none → θ w ∈ ua_side ι B S e (θ (.base none)) w}

private lemma ua_measure_atomSet {m n : ℕ} (ι : Fin n → Fin m) (hι : Function.Injective ι)
    (B : WithPhantom (Option (Fin m))) (hB : B ≠ .base none) (β : Option (Fin n))
    (hβ : ∀ j, β = some j ↔ B = .base (some (ι j)))
    (S : Finset (Fin n)) (τ : Fin 4) (e : Fin 2) :
    keyMeasure (WithPhantom (Option (Fin m))) (ua_atomSet ι B S τ e) =
      ENNReal.ofReal (trueMass n β S τ e) := by
  classical
  haveI : IsProbabilityMeasure uniformUnitMeasure := ua_isProb_uniform
  set a : WithPhantom (Option (Fin m)) := .base none with ha_def
  let W' := {u : WithPhantom (Option (Fin m)) // u ≠ a}
  haveI : IsProbabilityMeasure (keyMeasure W') := ua_isProb_keyMeasure W'
  let T : Set (ℝ × (W' → ℝ)) :=
    {q | keyClassOfKey q.1 = τ ∧ q.2 ∈ Set.univ.pi (fun u : W' => ua_side ι B S e q.1 u.1)}
  have hT : MeasurableSet T := by
    refine ((ua_measurable_keyClassOfKey.comp measurable_fst)
      (measurableSet_singleton τ)).inter ?_
    have : {q : ℝ × (W' → ℝ) | q.2 ∈ Set.univ.pi (fun u : W' => ua_side ι B S e q.1 u.1)} =
        ⋂ u : W', {q | q.2 u ∈ ua_side ι B S e q.1 u.1} := by
      ext q; simp
    change MeasurableSet {q : ℝ × (W' → ℝ) |
      q.2 ∈ Set.univ.pi (fun u : W' => ua_side ι B S e q.1 u.1)}
    rw [this]
    exact MeasurableSet.iInter fun u =>
      ua_measurableSet_mem_side ((measurable_pi_apply u).comp measurable_snd) measurable_fst
        ι B S e u.1
  have hA : ua_atomSet ι B S τ e = ua_splitAtEquiv a ⁻¹' T := by
    ext θ
    simp only [ua_atomSet, T, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_univ_pi]
    change _ ↔ keyClassOfKey (θ a) = τ ∧ ∀ u : W', θ u.1 ∈ ua_side ι B S e (θ a) u.1
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun u => h2 u.1 u.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun w hw => h2 ⟨w, hw⟩⟩
  let f : ℝ → ℝ := fun x => x ^ S.card * (1 - x) ^ (n - S.card) * bitFactor β S e x
  have hsec : ∀ x ∈ Set.Icc (0 : ℝ) 1, keyMeasure W' (Prod.mk x ⁻¹' T) =
      (keyBin τ).indicator (fun x => ENNReal.ofReal (f x)) x := by
    intro x hx
    by_cases hτ : x ∈ keyBin τ
    · have hk : keyClassOfKey x = τ := (ua_keyClassOfKey_eq_iff hx τ).mpr hτ
      have hpre : Prod.mk x ⁻¹' T = Set.univ.pi (fun u : W' => ua_side ι B S e x u.1) := by
        ext g; simp [T, hk]
      rw [hpre, Set.indicator_of_mem hτ, keyMeasure, Measure.pi_pi]
      simp_rw [ua_uniform_side_eq ι hι B β hβ S e hx]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun u _ => ua_factor_nonneg ι B β S e hx u.1)]
      congr 1
      rw [ua_prod_subtype_ne a (ua_factor ι B β S e x) (ua_factor_base_none ι B hB β S e x),
        ua_prod_factor]
    · have hk : keyClassOfKey x ≠ τ := fun h => hτ ((ua_keyClassOfKey_eq_iff hx τ).mp h)
      have hpre : Prod.mk x ⁻¹' T = ∅ := by
        ext g; simp [T, hk]
      rw [hpre, Set.indicator_of_notMem hτ, measure_empty]
  have hf : Continuous f := by
    have := ua_continuous_bitFactor β S e
    fun_prop
  have hf0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x := by
    intro x hx
    have h1 : 0 ≤ 1 - x := by linarith [hx.2]
    exact mul_nonneg (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg h1 _))
      (ua_bitFactor_nonneg β S e hx)
  rw [hA, (ua_measurePreserving_splitAt a).measure_preimage hT.nullMeasurableSet,
    Measure.prod_apply hT]
  rw [show (∫⁻ x, keyMeasure W' (Prod.mk x ⁻¹' T) ∂uniformUnitMeasure) =
      ∫⁻ x in Set.Icc (0 : ℝ) 1, keyMeasure W' (Prod.mk x ⁻¹' T) ∂volume by
    rw [ua_uniformUnitMeasure_eq]]
  rw [setLIntegral_congr_fun measurableSet_Icc hsec,
    lintegral_indicator (ua_measurableSet_keyBin τ),
    Measure.restrict_restrict (ua_measurableSet_keyBin τ),
    Set.inter_eq_left.mpr (ua_keyBin_subset_Icc τ),
    ua_setLIntegral_keyBin_ofReal τ hf hf0]
  rfl

/-! ### Atoms of the extended permanent order -/

/-- Atom of an extended permanent order: predecessor set among the placed list rivals, key class
of the tested vertex `none`, bit of the new rival `B`. -/
noncomputable def atomOf {m n : ℕ} (ι : Fin n → Fin m) (B : WithPhantom (Option (Fin m)))
    (πExt : PermanentOrder (WithPhantom (Option (Fin m)))) : Finset (Fin n) × Fin 4 × Fin 2 :=
  open Classical in
  (Finset.univ.filter (fun j => πExt.precedes (.base (some (ι j))) (.base none)),
   πExt.keyClass (.base none),
   ClmA3BernsteinCell.extRivalBit none πExt B)

private lemma ua_atomOf_eq_iff {m n : ℕ} (ι : Fin n → Fin m)
    (B : WithPhantom (Option (Fin m))) (hB : B ≠ .base none)
    (S : Finset (Fin n)) (τ : Fin 4) (e : Fin 2) (θ : WithPhantom (Option (Fin m)) → ℝ)
    (hθ : ∀ b, b ≠ .base none → θ b ≠ θ (.base none)) :
    atomOf ι B (permanentOrderOfKeys θ) = (S, τ, e) ↔ θ ∈ ua_atomSet ι B S τ e := by
  classical
  have hprec : ∀ b, b ≠ .base none →
      ((permanentOrderOfKeys θ).precedes b (.base none) ↔ θ b < θ (.base none)) :=
    fun b hb => ua_precedes_iff_of_ne θ (hθ b hb)
  have hbj : ∀ j : Fin n, (WithPhantom.base (some (ι j)) : WithPhantom (Option (Fin m))) ≠
      .base none := fun j h => by cases h
  have h2 : (permanentOrderOfKeys θ).keyClass (.base none) = keyClassOfKey (θ (.base none)) :=
    rfl
  have h3 : ClmA3BernsteinCell.extRivalBit none (permanentOrderOfKeys θ) B = e ↔
      (θ B < θ (.base none) ↔ e = 1) := by
    unfold ClmA3BernsteinCell.extRivalBit
    rw [← hprec B hB]
    by_cases hp : (permanentOrderOfKeys θ).precedes B (.base none)
    · simp only [hp, if_true, true_iff]; exact eq_comm
    · simp only [hp, if_false, false_iff]
      fin_cases e <;> simp
  have hside : (∀ w, w ≠ .base none → θ w ∈ ua_side ι B S e (θ (.base none)) w) ↔
      (∀ j, (θ (.base (some (ι j))) < θ (.base none) ↔ j ∈ S)) ∧
        (θ B < θ (.base none) ↔ e = 1) := by
    constructor
    · intro h
      exact ⟨fun j => (h _ (hbj j)).1 j rfl, (h B hB).2 rfl⟩
    · rintro ⟨hS, he⟩ w _
      refine ⟨fun j hj => ?_, fun hw => ?_⟩
      · subst hj; exact hS j
      · subst hw; exact he
  unfold atomOf
  rw [ua_atomSet, Set.mem_setOf_eq, hside, Prod.mk.injEq, Prod.mk.injEq, h2, h3,
    Finset.ext_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hS, hτ, he⟩; exact ⟨hτ, fun j => (hprec _ (hbj j)).symm.trans (hS j), he⟩
  · rintro ⟨hτ, hS, he⟩; exact ⟨fun j => (hprec _ (hbj j)).trans (hS j), hτ, he⟩

private lemma ua_trueMass_nonneg (n : ℕ) (β : Option (Fin n)) (S : Finset (Fin n)) (τ : Fin 4)
    (e : Fin 2) : 0 ≤ trueMass n β S τ e := by
  obtain ⟨h0, h01, h1⟩ := ua_keyCut_mono τ
  unfold trueMass
  refine intervalIntegral.integral_nonneg h01 fun x hx => ?_
  have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.trans hx.1, hx.2.trans h1⟩
  have h1x : 0 ≤ 1 - x := by linarith [hx'.2]
  exact mul_nonneg (mul_nonneg (pow_nonneg hx'.1 _) (pow_nonneg h1x _))
    (ua_bitFactor_nonneg β S e hx')

/-! ### Main results -/

/-- Exact probability of an atom of the extended permanent order. -/
theorem sum_extOrderProb_atom {m n : ℕ} (ι : Fin n → Fin m) (hι : Function.Injective ι)
    (B : WithPhantom (Option (Fin m))) (hB : B ∈ rivalsOf (none : Option (Fin m)))
    (β : Option (Fin n)) (hβ : ∀ j, β = some j ↔ B = .base (some (ι j)))
    (S : Finset (Fin n)) (τ : Fin 4) (e : Fin 2) :
    (open Classical in ∑ πExt ∈ Finset.univ.filter (fun πExt => atomOf ι B πExt = (S, τ, e)),
      ClmA3BernsteinCell.extOrderProb πExt) = trueMass n β S τ e := by
  have hBne : B ≠ .base none := (Finset.mem_erase.mp hB).1
  let F : (Option (Fin m) → ℝ) × ℝ → PermanentOrder (WithPhantom (Option (Fin m))) :=
    fun p => extendedPermanentOrder p.1 p.2
  have hF : Measurable F := ua_measurable_extendedPermanentOrder (Option (Fin m))
  haveI := ua_isProb_keyMeasureWithPhantom (Option (Fin m))
  unfold ClmA3BernsteinCell.extOrderProb
  change ∑ π ∈ _, (keyMeasureWithPhantom (Option (Fin m))).real (F ⁻¹' {π}) = _
  rw [sum_measureReal_preimage_singleton _ (fun π _ => hF (measurableSet_singleton π))]
  let Z : Set (WithPhantom (Option (Fin m)) → ℝ) :=
    {θ | atomOf ι B (permanentOrderOfKeys θ) = (S, τ, e)}
  have hZ : MeasurableSet Z :=
    ua_measurable_permanentOrderOfKeys _ (MeasurableSet.of_discrete
      (s := {π : PermanentOrder (WithPhantom (Option (Fin m))) | atomOf ι B π = (S, τ, e)}))
  have hpre : F ⁻¹' ↑(Finset.univ.filter (fun πExt => atomOf ι B πExt = (S, τ, e))) =
      (fun p : (Option (Fin m) → ℝ) × ℝ => extendKeysWithPhantom p.1 p.2) ⁻¹' Z := by
    ext p
    simp [F, Z, extendedPermanentOrder]
  rw [hpre, measureReal_def,
    (ua_measurePreserving_extendKeys (Option (Fin m))).measure_preimage hZ.nullMeasurableSet]
  have hae : Z =ᵐ[keyMeasure (WithPhantom (Option (Fin m)))] ua_atomSet ι B S τ e := by
    filter_upwards [ua_ae_keyMeasure_ne_all (.base none)] with θ hθ
    exact propext (ua_atomOf_eq_iff ι B hBne S τ e θ hθ)
  rw [measure_congr hae, ua_measure_atomSet ι hι B hBne β hβ S τ e,
    ENNReal.toReal_ofReal (ua_trueMass_nonneg n β S τ e)]

/-- The extended-order probabilities sum to one. -/
theorem sum_extOrderProb (m : ℕ) :
    ∑ πExt : PermanentOrder (WithPhantom (Option (Fin m))),
      ClmA3BernsteinCell.extOrderProb πExt = 1 := by
  let F : (Option (Fin m) → ℝ) × ℝ → PermanentOrder (WithPhantom (Option (Fin m))) :=
    fun p => extendedPermanentOrder p.1 p.2
  have hF : Measurable F := ua_measurable_extendedPermanentOrder (Option (Fin m))
  haveI := ua_isProb_keyMeasureWithPhantom (Option (Fin m))
  unfold ClmA3BernsteinCell.extOrderProb
  change ∑ π ∈ Finset.univ, (keyMeasureWithPhantom (Option (Fin m))).real (F ⁻¹' {π}) = _
  rw [sum_measureReal_preimage_singleton _ (fun π _ => hF (measurableSet_singleton π)),
    Finset.coe_univ, Set.preimage_univ, probReal_univ]

end UL.Proof_clm_v5
