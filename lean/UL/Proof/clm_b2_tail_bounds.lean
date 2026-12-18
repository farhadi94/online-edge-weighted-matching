import UL.Stmt.clm_b2_tail_bounds
import UL.Stmt.cit_t2

set_option autoImplicit false

namespace UL.Proof_clm_b2_tail_bounds

open MeasureTheory

/-- Single-coordinate Bernoulli measure with parameter `θ ∈ [0, 1]`. -/
noncomputable def bern (θ : ℝ) : Measure Bool :=
  ENNReal.ofReal θ • Measure.dirac true + ENNReal.ofReal (1 - θ) • Measure.dirac false

/-- Product of `n` i.i.d. `bern θ` measures on `Fin n → Bool`. -/
noncomputable def bernPi (n : ℕ) (θ : ℝ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ => bern θ

/-- Conditional product measure on `Fin m → Bool` given rival `B` and bit `e`. -/
noncomputable def P_meas {m : ℕ} (B : Option (Fin m)) (θ : ℝ) (e : Bool) :
    Measure (Fin m → Bool) :=
  Measure.pi fun j =>
    if B = some j then Measure.dirac e else bern θ

lemma isProbabilityMeasure_bern {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsProbabilityMeasure (bern θ) := by
  refine ⟨?_⟩
  simp only [bern, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hθ0 (sub_nonneg.mpr hθ1)]
  norm_num

lemma isProbabilityMeasure_bernPi (n : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsProbabilityMeasure (bernPi n θ) := by
  haveI : IsProbabilityMeasure (bern θ) := isProbabilityMeasure_bern hθ0 hθ1
  unfold bernPi
  infer_instance

lemma isProbabilityMeasure_P_meas {m : ℕ} (B : Option (Fin m)) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (e : Bool) :
    IsProbabilityMeasure (P_meas B θ e) := by
  haveI : IsProbabilityMeasure (bern θ) := isProbabilityMeasure_bern hθ0 hθ1
  haveI : ∀ j : Fin m, IsProbabilityMeasure (if B = some j then Measure.dirac e else bern θ) := by
    intro j
    split_ifs <;> infer_instance
  unfold P_meas
  infer_instance

lemma integral_bern_eval_fn {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (g : Bool → ℝ) :
    (∫ b : Bool, g b ∂(bern θ)) = θ * g true + (1 - θ) * g false := by
  unfold bern
  haveI : IsFiniteMeasure (ENNReal.ofReal θ • Measure.dirac true) := ⟨by simp⟩
  haveI : IsFiniteMeasure (ENNReal.ofReal (1 - θ) • Measure.dirac false) := ⟨by simp⟩
  have hg : StronglyMeasurable g := Measurable.of_discrete.stronglyMeasurable
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure,
    integral_dirac' g true hg, integral_dirac' g false hg]
  simp [ENNReal.toReal_ofReal hθ0, ENNReal.toReal_ofReal (sub_nonneg.mpr hθ1), smul_eq_mul]

lemma integral_bern_ite {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (c : ℝ) :
    (∫ b : Bool, (if b then c else 0) ∂(bern θ)) = θ * c := by
  rw [integral_bern_eval_fn hθ0 hθ1]
  simp

/-- Subtype of coordinates remaining after removing `B`. -/
abbrev remType (m : ℕ) (B : Option (Fin m)) : Type :=
  {j : Fin m // B ≠ some j}

/-- Canonical enumeration of the remaining coordinates. -/
noncomputable def remEquiv {m : ℕ} (B : Option (Fin m)) :
    remType m B ≃ Fin (Fintype.card (remType m B)) :=
  Fintype.equivFin (remType m B)

/-- Normalized weights of the remaining rivals. -/
noncomputable def remWeights {m : ℕ} (W : ℝ) (d : Fin m → ℝ) (B : Option (Fin m)) :
    Fin (Fintype.card (remType m B)) → ℝ :=
  fun i => d ((remEquiv B).symm i).1 / W

lemma remWeights_nonneg {m : ℕ} {W : ℝ} (hW : 0 < W) {d : Fin m → ℝ}
    (hd : ∀ j, 0 ≤ d j) (B : Option (Fin m))
    (i : Fin (Fintype.card (remType m B))) : 0 ≤ remWeights W d B i :=
  div_nonneg (hd _) hW.le

lemma remWeights_le {m : ℕ} {W M : ℝ} (hW : 0 < W) {d : Fin m → ℝ}
    (hd : ∀ j, d j ≤ M) (B : Option (Fin m))
    (i : Fin (Fintype.card (remType m B))) : remWeights W d B i ≤ M / W :=
  div_le_div_of_nonneg_right (hd _) hW.le

lemma remWeights_sum {m : ℕ} {W : ℝ} (hW : 0 < W) {d : Fin m → ℝ}
    (hd_sum : ∑ j, d j = W) (B : Option (Fin m)) :
    ∑ i : Fin (Fintype.card (remType m B)), remWeights W d B i =
      1 - (match B with | some j => d j | none => 0) / W := by
  have hsum_rem : ∑ i : Fin (Fintype.card (remType m B)), d ((remEquiv B).symm i).1 =
      W - (match B with | some j => d j | none => 0) := by
    rw [Equiv.sum_comp (remEquiv B).symm (fun x : remType m B => d x.1)]
    cases B with
    | none =>
      simp only [sub_zero, ← hd_sum]
      refine Finset.sum_bij (fun x _ => x.1) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext h) (fun j _ => ⟨⟨j, by simp⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    | some j₀ =>
      have hsplit : ∑ j : Fin m, d j = d j₀ + ∑ j : remType m (some j₀), d j.1 := by
        rw [← Finset.add_sum_erase Finset.univ d (Finset.mem_univ j₀)]
        congr 1
        refine (Finset.sum_bij (fun j _ => j.1)
          (fun j _ => Finset.mem_erase.mpr ⟨by simpa using j.2.symm, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun j hj => ⟨⟨j, by
            intro h
            have hne := (Finset.mem_erase.mp hj).1
            exact hne (Option.some.inj h).symm⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)).symm
      linarith [hd_sum]
  simp only [remWeights, ← Finset.sum_div, hsum_rem, sub_div, div_self hW.ne']

/-- Width of rival `B` (`0` when `B = none`). -/
def optWeight {m : ℕ} (d : Fin m → ℝ) (B : Option (Fin m)) : ℝ :=
  match B with
  | some j => d j
  | none => 0

theorem integral_z_comp {m : ℕ} {W : ℝ} (_hW : 0 < W) (d : Fin m → ℝ) (B : Option (Fin m))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (e : Bool) (f : ℝ → ℝ) :
    (∫ ω : Fin m → Bool, f ((∑ j : Fin m, if ω j then d j else 0) / W) ∂(P_meas B θ e)) =
      ∫ ω' : Fin (Fintype.card (remType m B)) → Bool,
        f ((optWeight d B / W) * (if e then 1 else 0) +
          ∑ i : Fin (Fintype.card (remType m B)), if ω' i then remWeights W d B i else 0)
        ∂(bernPi (Fintype.card (remType m B)) θ) := by
  haveI : IsProbabilityMeasure (bern θ) := isProbabilityMeasure_bern hθ0 hθ1
  cases B with
  | none =>
    have hP : P_meas (none : Option (Fin m)) θ e = Measure.pi (fun _ : Fin m => bern θ) := by
      simp [P_meas]
    rw [hP]
    dsimp only [bernPi, optWeight]
    simp only [zero_div, zero_mul, zero_add]
    let e0 : Fin m ≃ Fin (Fintype.card (remType m none)) :=
      { toFun := fun j => remEquiv none ⟨j, by simp⟩
        invFun := fun i => ((remEquiv none).symm i).1
        left_inv := fun j => by simp
        right_inv := fun i => by simp }
    have hmp := measurePreserving_piCongrLeft
      (fun _ : Fin (Fintype.card (remType m none)) => bern θ) e0
    have hint := hmp.integral_comp'
      (fun ω' : Fin (Fintype.card (remType m none)) → Bool =>
        f (∑ i : Fin (Fintype.card (remType m none)), if ω' i then remWeights W d none i else 0))
    rw [← hint]
    congr 1
    ext ω
    congr 1
    rw [← Equiv.sum_comp e0 (fun i =>
      if (MeasurableEquiv.piCongrLeft (fun _ => Bool) e0 ω) i then remWeights W d none i else 0)]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp only [remWeights, e0, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    split_ifs <;> simp
  | some j₀ =>
    obtain ⟨k, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos j₀).ne'
    subst hm
    haveI : IsProbabilityMeasure (bernPi k θ) := isProbabilityMeasure_bernPi k hθ0 hθ1
    haveI : ∀ j : Fin (k + 1),
        IsProbabilityMeasure (if some j₀ = some j then Measure.dirac e else bern θ) := by
      intro j; split_ifs <;> infer_instance
    let μ_coord : Fin (k + 1) → Measure Bool :=
      fun j => if some j₀ = some j then Measure.dirac e else bern θ
    have hmp1 := measurePreserving_piFinSuccAbove μ_coord j₀
    have hcoord0 : μ_coord j₀ = Measure.dirac e := by simp [μ_coord]
    have hcoord_rest : (Measure.pi fun i : Fin k => μ_coord (j₀.succAbove i)) = bernPi k θ := by
      unfold bernPi
      congr 1; ext i
      simp [μ_coord]
    have hP_eq : P_meas (some j₀) θ e = Measure.pi μ_coord := rfl
    rw [hP_eq]
    have h1 := hmp1.integral_comp'
      (fun p : Bool × (Fin k → Bool) =>
        f ((if p.1 then d j₀ else 0) / W +
          ∑ i : Fin k, (if p.2 i then d (j₀.succAbove i) else 0) / W))
    have hfun : (∫ ω : Fin (k + 1) → Bool,
        f ((∑ j : Fin (k + 1), if ω j then d j else 0) / W) ∂Measure.pi μ_coord) =
        ∫ ω : Fin (k + 1) → Bool,
          f ((if (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Bool) j₀ ω).1
              then d j₀ else 0) / W +
            ∑ i : Fin k,
              (if (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Bool) j₀ ω).2 i
                then d (j₀.succAbove i) else 0) / W)
          ∂Measure.pi μ_coord := by
      congr 1
      ext ω
      change f ((∑ j : Fin (k + 1), if ω j then d j else 0) / W) =
        f ((if ω j₀ then d j₀ else 0) / W +
          ∑ i : Fin k, (if ω (j₀.succAbove i) then d (j₀.succAbove i) else 0) / W)
      congr 1
      rw [Fin.sum_univ_succAbove _ j₀, add_div, Finset.sum_div]
    rw [hfun, h1, hcoord0, hcoord_rest]
    rw [integral_prod_symm _ Integrable.of_finite]
    have hdirac : ∀ y : Fin k → Bool,
        (∫ x : Bool, f ((if x then d j₀ else 0) / W +
          ∑ i : Fin k, (if y i then d (j₀.succAbove i) else 0) / W) ∂Measure.dirac e) =
        f ((d j₀ / W) * (if e then 1 else 0) +
          ∑ i : Fin k, (if y i then d (j₀.succAbove i) else 0) / W) := by
      intro y
      rw [integral_dirac' _ e Measurable.of_discrete.stronglyMeasurable]
      cases e <;> simp
    simp_rw [hdirac]
    let fk : Fin k → remType (k + 1) (some j₀) := fun i =>
      ⟨j₀.succAbove i, fun h => Fin.succAbove_ne j₀ i (Option.some.inj h).symm⟩
    have hfk_inj : Function.Injective fk := fun a b hab =>
      Fin.succAbove_right_injective (congrArg Subtype.val hab)
    have hcard_rem : Fintype.card (remType (k + 1) (some j₀)) = Fintype.card (Fin k) := by
      rw [Fintype.card_subtype, Fintype.card_fin]
      have hfilt : Finset.univ.filter (fun j : Fin (k + 1) => some j₀ ≠ some j) =
          Finset.univ.erase j₀ := by
        ext j
        simp [ne_comm]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
      omega
    let ek : Fin k ≃ remType (k + 1) (some j₀) :=
      Equiv.ofBijective fk ((Fintype.bijective_iff_injective_and_card fk).mpr ⟨hfk_inj, hcard_rem.symm⟩)
    let e1 : Fin k ≃ Fin (Fintype.card (remType (k + 1) (some j₀))) :=
      ek.trans (remEquiv (some j₀))
    have hmp2 := measurePreserving_piCongrLeft
      (fun _ : Fin (Fintype.card (remType (k + 1) (some j₀))) => bern θ) e1
    have h2 := hmp2.integral_comp'
      (fun ω' : Fin (Fintype.card (remType (k + 1) (some j₀))) → Bool =>
        f ((d j₀ / W) * (if e then 1 else 0) +
          ∑ i : Fin (Fintype.card (remType (k + 1) (some j₀))),
            if ω' i then remWeights W d (some j₀) i else 0))
    dsimp only [bernPi, optWeight] at hcoord_rest ⊢
    rw [← h2]
    congr 1
    ext y
    congr 2
    rw [← Equiv.sum_comp e1 (fun i =>
      if (MeasurableEquiv.piCongrLeft (fun _ => Bool) e1 y) i then remWeights W d (some j₀) i else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp only [remWeights, e1, Equiv.trans_apply, Equiv.symm_apply_apply, ek,
      Equiv.ofBijective_apply, fk]
    split_ifs <;> simp

theorem expectation_z_eq {m : ℕ} {W : ℝ} (hW : 0 < W) (d : Fin m → ℝ)
    (hd_sum : ∑ j, d j = W) (B : Option (Fin m)) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (e : Bool) :
    (∫ ω : Fin m → Bool, (∑ j : Fin m, if ω j then d j else 0) / W ∂(P_meas B θ e)) =
      (1 - (match B with | some j => d j | none => 0) / W) * θ +
        ((match B with | some j => d j | none => 0) / W) * (if e then 1 else 0) := by
  haveI : IsProbabilityMeasure (bern θ) := isProbabilityMeasure_bern hθ0 hθ1
  haveI : IsProbabilityMeasure (bernPi (Fintype.card (remType m B)) θ) :=
    isProbabilityMeasure_bernPi _ hθ0 hθ1
  have hid := integral_z_comp hW d B hθ0 hθ1 e id
  simp only [id_eq] at hid
  rw [hid]
  have hconst_add : ∀ (c : ℝ) (g : (Fin (Fintype.card (remType m B)) → Bool) → ℝ),
      (∫ ω' : Fin (Fintype.card (remType m B)) → Bool, (c + g ω') ∂(bernPi _ θ)) =
      c + ∫ ω' : Fin (Fintype.card (remType m B)) → Bool, g ω' ∂(bernPi _ θ) := by
    intro c g
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const]
    simp [measureReal_def]
  rw [hconst_add]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  have hterm : ∀ i : Fin (Fintype.card (remType m B)),
      (∫ ω' : Fin (Fintype.card (remType m B)) → Bool,
        (if ω' i then remWeights W d B i else 0) ∂(bernPi _ θ)) =
      θ * remWeights W d B i := by
    intro i
    have hint := integral_comp_eval (μ := fun _ : Fin (Fintype.card (remType m B)) => bern θ)
      (i := i) (f := fun b : Bool => if b then remWeights W d B i else 0)
      Measurable.of_discrete.aestronglyMeasurable
    dsimp only [bernPi]
    rw [hint, integral_bern_ite hθ0 hθ1]
  simp_rw [hterm, ← Finset.mul_sum, remWeights_sum hW hd_sum B]
  dsimp only [optWeight]
  ring

/-- Left tail hinge function `L(u) = max (a_hat - u) 0`. -/
def L_fun (a_hat u : ℝ) : ℝ := max (a_hat - u) 0

lemma convexOn_L_fun (a_hat : ℝ) : ConvexOn ℝ Set.univ (L_fun a_hat) :=
  ((convexOn_const a_hat convex_univ).sub (concaveOn_id convex_univ)).sup
    (convexOn_const 0 convex_univ)

lemma convexOn_L_sum {k : ℕ} (a_hat c : ℝ) (ω : Fin k → Bool) :
    ConvexOn ℝ Set.univ (fun v : Fin k → ℝ =>
      L_fun a_hat (c + ∑ j : Fin k, if ω j then v j else 0)) := by
  let ℓ : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ j : Fin k, if ω j then v j else 0
      map_add' := fun u v => by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring }
  have h := (convexOn_L_fun (a_hat - c)).comp_linearMap ℓ
  simpa [Set.preimage_univ, L_fun, ℓ, sub_add_eq_sub_sub] using h

lemma sum_padZeros {m k : ℕ} (hm : m ≤ k) (v : Fin m → ℝ) :
    ∑ j : Fin k, padZeros k v j = ∑ i : Fin m, v i := by
  let emb : Fin m ↪ Fin k :=
    ⟨Fin.castLE hm, fun _ _ h => Fin.ext (by simpa using congrArg (Fin.val : Fin k → ℕ) h)⟩
  have hsub : Finset.univ.map emb ⊆ (Finset.univ : Finset (Fin k)) := Finset.subset_univ _
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      j ∉ Finset.univ.map emb → padZeros k v j = 0 := by
    intro j _ hj
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists] at hj
    unfold padZeros
    split_ifs with h
    · exfalso; exact hj ⟨j.1, h⟩ (Fin.ext rfl)
    · rfl
  rw [← Finset.sum_subset hsub hzero, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold padZeros
  simp [emb, i.isLt]

lemma antitone_sortDesc {k : ℕ} (v : Fin k → ℝ) : Antitone (sortDesc v) :=
  fun _ _ hij => Tuple.monotone_sort (OrderDual.toDual ∘ v) hij

lemma sum_sortDesc {k : ℕ} (v : Fin k → ℝ) :
    ∑ i : Fin k, sortDesc v i = ∑ i : Fin k, v i :=
  Equiv.sum_comp (Tuple.sort (OrderDual.toDual ∘ v)) v

lemma padZeros_nonneg {m k : ℕ} {v : Fin m → ℝ} (hv : ∀ i, 0 ≤ v i) (j : Fin k) :
    0 ≤ padZeros k v j := by
  unfold padZeros
  split_ifs
  · exact hv _
  · exact le_rfl

lemma padZeros_le {m k : ℕ} {v : Fin m → ℝ} {C : ℝ} (hC : 0 ≤ C) (hv : ∀ i, v i ≤ C)
    (j : Fin k) : padZeros k v j ≤ C := by
  unfold padZeros
  split_ifs
  · exact hv _
  · exact hC

lemma integral_padZeros {n k : ℕ} (hnk : n ≤ k) (w : Fin n → ℝ) (c : ℝ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (f : ℝ → ℝ) :
    (∫ ω' : Fin n → Bool, f (c + ∑ i : Fin n, if ω' i then w i else 0) ∂(bernPi n θ)) =
      ∫ ω'' : Fin k → Bool,
        f (c + ∑ j : Fin k, if ω'' j then padZeros k w j else 0) ∂(bernPi k θ) := by
  haveI : IsProbabilityMeasure (bern θ) := isProbabilityMeasure_bern hθ0 hθ1
  haveI : IsProbabilityMeasure (bernPi n θ) := isProbabilityMeasure_bernPi n hθ0 hθ1
  haveI : IsProbabilityMeasure (bernPi (k - n) θ) := isProbabilityMeasure_bernPi (k - n) hθ0 hθ1
  let e : Fin n ⊕ Fin (k - n) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hnk))
  have hmp1 := measurePreserving_piCongrLeft (fun _ : Fin k => bern θ) e
  have hmp2 := (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin (k - n) => bern θ)).symm
  have h1 := hmp1.integral_comp'
    (fun ω'' : Fin k → Bool =>
      f (c + ∑ j : Fin k, if ω'' j then padZeros k w j else 0))
  have h2 := hmp2.integral_comp'
    (fun ωs : (Fin n ⊕ Fin (k - n)) → Bool =>
      f (c + ∑ j : Fin k,
        if (MeasurableEquiv.piCongrLeft (fun _ => Bool) e ωs) j
        then padZeros k w j else 0))
  dsimp only [bernPi] at *
  rw [← h1, ← h2]
  have hsimp : ∀ (p : (Fin n → Bool) × (Fin (k - n) → Bool)),
      (∑ j : Fin k,
        if (MeasurableEquiv.piCongrLeft (fun _ => Bool) e
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ => Bool)).symm p)) j
        then padZeros k w j else 0) =
      ∑ i : Fin n, if p.1 i then w i else 0 := by
    intro p
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_sum_type, MeasurableEquiv.piCongrLeft_apply_apply]
    have hL : ∀ i : Fin n,
        (if ((MeasurableEquiv.sumPiEquivProdPi (fun _ => Bool)).symm p) (Sum.inl i)
          then padZeros k w (e (Sum.inl i)) else 0) =
        (if p.1 i then w i else 0) := by
      intro i
      have he : (e (Sum.inl i) : ℕ) = i.1 := by
        simp [e, finSumFinEquiv]
      have hpad : padZeros k w (e (Sum.inl i)) = w i := by
        unfold padZeros
        simp only [he, i.isLt, ↓reduceDIte]
      have hp : ((MeasurableEquiv.sumPiEquivProdPi (fun _ => Bool)).symm p) (Sum.inl i) = p.1 i := rfl
      rw [hp, hpad]
    have hR : ∀ r : Fin (k - n),
        (if ((MeasurableEquiv.sumPiEquivProdPi (fun _ => Bool)).symm p) (Sum.inr r)
          then padZeros k w (e (Sum.inr r)) else 0) = 0 := by
      intro r
      have he : (e (Sum.inr r) : ℕ) = n + r.1 := by
        simp [e, finSumFinEquiv]
      have hpad : padZeros k w (e (Sum.inr r)) = 0 := by
        unfold padZeros
        split_ifs with h
        · omega
        · rfl
      rw [hpad]
      split_ifs <;> rfl
    simp_rw [hL, hR, Finset.sum_const_zero, add_zero]
  conv_rhs =>
    arg 2; ext p
    rw [hsimp p]
  rw [integral_prod _ Integrable.of_finite]
  have hconst : ∀ x : Fin n → Bool,
      (∫ _ : Fin (k - n) → Bool, f (c + ∑ i : Fin n, if x i then w i else 0)
        ∂(Measure.pi fun _ : Fin (k - n) => bern θ)) =
      f (c + ∑ i : Fin n, if x i then w i else 0) := by
    intro x
    rw [integral_const]
    simp [measureReal_def]
  simp_rw [hconst]

lemma integral_padZeros_two {k : ℕ} (hk : 2 ≤ k) (b : Fin 2 → ℝ) (c : ℝ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (f : ℝ → ℝ) :
    (∫ ω'' : Fin k → Bool,
      f (c + ∑ j : Fin k, if ω'' j then padZeros k b j else 0) ∂(bernPi k θ)) =
      (1 - θ) ^ 2 * f c + (1 - θ) * θ * f (c + b 1) +
        θ * (1 - θ) * f (c + b 0) + θ ^ 2 * f (c + b 0 + b 1) := by
  haveI : IsProbabilityMeasure (bern θ) := isProbabilityMeasure_bern hθ0 hθ1
  rw [← integral_padZeros hk b c hθ0 hθ1 f]
  have hmp := measurePreserving_finTwoArrow (bern θ)
  have h1 := hmp.integral_comp'
    (fun p : Bool × Bool => f (c + (if p.1 then b 0 else 0) + (if p.2 then b 1 else 0)))
  have hfun : (∫ ω' : Fin 2 → Bool, f (c + ∑ i : Fin 2, if ω' i then b i else 0) ∂(bernPi 2 θ)) =
      ∫ ω' : Fin 2 → Bool,
        (fun p : Bool × Bool => f (c + (if p.1 then b 0 else 0) + (if p.2 then b 1 else 0)))
          (MeasurableEquiv.finTwoArrow ω') ∂(Measure.pi fun _ : Fin 2 => bern θ) := by
    dsimp only [bernPi]
    congr 1
    ext ω'
    simp only [MeasurableEquiv.finTwoArrow_apply]
    congr 1
    rw [Fin.sum_univ_two]
    ring
  rw [hfun, h1, integral_prod _ Integrable.of_finite]
  have hinner : ∀ x : Bool,
      (∫ y : Bool, f (c + (if x then b 0 else 0) + (if y then b 1 else 0)) ∂(bern θ)) =
      θ * f (c + (if x then b 0 else 0) + b 1) +
        (1 - θ) * f (c + (if x then b 0 else 0)) := by
    intro x
    rw [integral_bern_eval_fn hθ0 hθ1]
    simp
  simp_rw [hinner, integral_bern_eval_fn hθ0 hθ1]
  simp only [↓reduceIte, Bool.false_eq_true, add_zero]
  ring

lemma majorizes_two {n : ℕ} {w : Fin n → ℝ} {a_hat μ : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw_le : ∀ i, w i ≤ 1 - a_hat)
    (ha_half : a_hat ≤ 1 / 2) (_hμ0 : 0 ≤ μ) (hμ_le : μ ≤ a_hat)
    (hw_sum : ∑ i, w i = 1 - μ) :
    Majorizes ![1 - a_hat, a_hat - μ] w := by
  let b : Fin 2 → ℝ := ![1 - a_hat, a_hat - μ]
  have hb0 : ∀ j : Fin 2, 0 ≤ b j := by
    intro j
    fin_cases j <;> dsimp [b] <;> linarith
  have hsum_eq : ∑ i : Fin n, w i = ∑ j : Fin 2, b j := by
    rw [hw_sum, Fin.sum_univ_two]
    dsimp [b]
    ring
  refine ⟨hw0, hb0, hsum_eq, ?_⟩
  dsimp only
  intro p hp1 hpk
  set k := max n 2
  let w_pad := padZeros k w
  let b_pad := padZeros k b
  let a' := sortDesc w_pad
  let b' := sortDesc b_pad
  have hk2 : 2 ≤ k := le_max_right n 2
  have hkn : n ≤ k := le_max_left n 2
  have ha'_nonneg : ∀ j : Fin k, 0 ≤ a' j := fun j => padZeros_nonneg hw0 _
  have hb'_nonneg : ∀ j : Fin k, 0 ≤ b' j := fun j => padZeros_nonneg hb0 _
  have ha'_le : ∀ j : Fin k, a' j ≤ 1 - a_hat :=
    fun j => padZeros_le (by linarith) hw_le _
  by_cases hp_one : p = 1
  · subst hp_one
    have h0_lt : 0 < k := by omega
    let j0 : Fin k := ⟨0, h0_lt⟩
    have hpref_a : prefixSum a' 1 = a' j0 := by
      unfold prefixSum
      rw [Finset.sum_eq_single j0]
      · simp [j0]
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        split_ifs with h
        · omega
        · rfl
      · intro h; exact absurd (Finset.mem_univ j0) h
    have hpref_b : prefixSum b' 1 = b' j0 := by
      unfold prefixSum
      rw [Finset.sum_eq_single j0]
      · simp [j0]
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        split_ifs with h
        · omega
        · rfl
      · intro h; exact absurd (Finset.mem_univ j0) h
    rw [hpref_a, hpref_b]
    let τb := Tuple.sort (OrderDual.toDual ∘ b_pad)
    let j_inv : Fin k := τb.symm j0
    have hval : b' j_inv = 1 - a_hat := by
      change b_pad (τb (τb.symm j0)) = 1 - a_hat
      rw [Equiv.apply_symm_apply]
      unfold b_pad padZeros
      simp [j0, b]
    have hle_b : 1 - a_hat ≤ b' j0 := by
      rw [← hval]
      haveI : NeZero k := ⟨by omega⟩
      exact antitone_sortDesc b_pad (Fin.zero_le j_inv)
    exact (ha'_le j0).trans hle_b
  · have hp2 : 2 ≤ p := by omega
    have hpref_a : prefixSum a' p ≤ 1 - μ := by
      have hle_sum : prefixSum a' p ≤ ∑ j : Fin k, a' j := by
        unfold prefixSum
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · exact le_rfl
        · exact ha'_nonneg j
      have hsum_a : ∑ j : Fin k, a' j = 1 - μ := by
        rw [sum_sortDesc, sum_padZeros hkn, hw_sum]
      exact hle_sum.trans hsum_a.le
    have hb'_zero : ∀ j : Fin k, 2 ≤ j.1 → b' j = 0 := by
      intro j hj2
      by_contra hjne
      have hj_pos : 0 < b' j := lt_of_le_of_ne (hb'_nonneg j) (Ne.symm hjne)
      let τb := Tuple.sort (OrderDual.toDual ∘ b_pad)
      have hpad_nz : ∀ x : Fin k, padZeros k b x ≠ 0 → x.1 < 2 := by
        intro x hx
        unfold padZeros at hx
        split_ifs at hx with h
        · exact h
        · exact absurd rfl hx
      let idx : Fin 3 → Fin k := fun t =>
        ⟨if t.1 = 0 then 0 else if t.1 = 1 then 1 else j.1, by fin_cases t <;> simp <;> omega⟩
      have hlt2 : ∀ (t : Fin 3), (τb (idx t)).1 < 2 := by
        intro t
        have hit : idx t ≤ j := by
          (fin_cases t <;> simp [idx, Fin.le_def]); omega
        have hpos : 0 < b' (idx t) := lt_of_lt_of_le hj_pos (antitone_sortDesc b_pad hit)
        exact hpad_nz (τb (idx t)) hpos.ne'
      let f32 : Fin 3 → Fin 2 := fun t => ⟨(τb (idx t)).1, hlt2 t⟩
      have hinj : Function.Injective f32 := by
        intro t1 t2 h12
        have hval : idx t1 = idx t2 :=
          τb.injective (Fin.ext (by simpa [f32] using congrArg Fin.val h12))
        have hval' := congrArg Fin.val hval
        fin_cases t1 <;> fin_cases t2 <;> simp [idx] at hval' ⊢ <;> omega
      have hcard := Fintype.card_le_of_injective f32 hinj
      simp at hcard
    have hpref_b : prefixSum b' p = 1 - μ := by
      have hsum_eq' : prefixSum b' p = ∑ j : Fin k, b' j := by
        unfold prefixSum
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with h
        · rfl
        · exact (hb'_zero j (by omega)).symm
      rw [hsum_eq', sum_sortDesc, sum_padZeros hk2, Fin.sum_univ_two]
      dsimp [b]
      ring
    linarith

theorem integral_le_two_of_majorizes (h_cit_t2 : S_cit_t2)
    {n : ℕ} {w : Fin n → ℝ} {a_hat μ c : ℝ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hmaj : Majorizes ![1 - a_hat, a_hat - μ] w) :
    (∫ ω' : Fin n → Bool,
      L_fun a_hat (c + ∑ i : Fin n, if ω' i then w i else 0) ∂(bernPi n θ)) ≤
      ∫ ω'' : Fin (max n 2) → Bool,
        L_fun a_hat (c + ∑ j : Fin (max n 2),
          if ω'' j then padZeros (max n 2) ![1 - a_hat, a_hat - μ] j else 0)
        ∂(bernPi (max n 2) θ) := by
  haveI : IsProbabilityMeasure (bern θ) := isProbabilityMeasure_bern hθ0 hθ1
  haveI : IsProbabilityMeasure (bernPi (max n 2) θ) :=
    isProbabilityMeasure_bernPi (max n 2) hθ0 hθ1
  let b : Fin 2 → ℝ := ![1 - a_hat, a_hat - μ]
  let k := max n 2
  have hw0 : ∀ i, 0 ≤ w i := hmaj.1
  have hb0 : ∀ j, 0 ≤ b j := hmaj.2.1
  have hsum : ∑ i, w i = ∑ j, b j := hmaj.2.2.1
  have hconv_hull := (h_cit_t2 w b hw0 hb0 hsum).mp hmaj
  rcases mem_convexHull_iff_exists_fintype.mp hconv_hull with
    ⟨ι, _, t, z, ht0, ht1, hz, hsum_w⟩
  choose σ hσ using hz
  rw [integral_padZeros (le_max_left n 2) w c hθ0 hθ1 (L_fun a_hat)]
  have hpw : ∀ ω'' : Fin k → Bool,
      L_fun a_hat (c + ∑ j : Fin k, if ω'' j then padZeros k w j else 0) ≤
        ∑ i : ι, t i * L_fun a_hat (c + ∑ j : Fin k, if ω'' j then padZeros k b (σ i j) else 0) := by
    intro ω''
    have hconv := convexOn_L_sum a_hat c ω''
    have hle := hconv.map_sum_le (t := Finset.univ) (fun i _ => ht0 i) ht1
      (fun i _ => Set.mem_univ (z i))
    rw [hsum_w] at hle
    refine hle.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, ← hσ i]
    rfl
  calc
    (∫ ω'' : Fin k → Bool,
      L_fun a_hat (c + ∑ j : Fin k, if ω'' j then padZeros k w j else 0) ∂(bernPi k θ))
      ≤ ∫ ω'' : Fin k → Bool,
          (∑ i : ι, t i * L_fun a_hat
            (c + ∑ j : Fin k, if ω'' j then padZeros k b (σ i j) else 0)) ∂(bernPi k θ) :=
        integral_mono Integrable.of_finite Integrable.of_finite hpw
    _ = ∑ i : ι, t i * ∫ ω'' : Fin k → Bool,
          L_fun a_hat (c + ∑ j : Fin k, if ω'' j then padZeros k b (σ i j) else 0) ∂(bernPi k θ) := by
        rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul]
    _ = ∑ i : ι, t i * ∫ ω'' : Fin k → Bool,
          L_fun a_hat (c + ∑ j : Fin k, if ω'' j then padZeros k b j else 0) ∂(bernPi k θ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        have hmp := measurePreserving_piCongrLeft (fun _ : Fin k => bern θ) (σ i)
        have hcomp := hmp.integral_comp'
          (fun ω'' : Fin k → Bool =>
            L_fun a_hat (c + ∑ j : Fin k, if ω'' j then padZeros k b j else 0))
        dsimp only [bernPi]
        rw [← hcomp]
        congr 1
        ext ω''
        congr 2
        rw [← Equiv.sum_comp (σ i)
          (fun j => if (MeasurableEquiv.piCongrLeft (fun _ => Bool) (σ i) ω'') j
            then padZeros k b j else 0)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [MeasurableEquiv.piCongrLeft_apply_apply]
    _ = ∫ ω'' : Fin k → Bool,
          L_fun a_hat (c + ∑ j : Fin k, if ω'' j then padZeros k b j else 0) ∂(bernPi k θ) := by
        rw [← Finset.sum_mul, ht1, one_mul]

/-- Right tail hinge function `D(u) = max (u - 1 + a_hat) 0`. -/
def D_fun (a_hat u : ℝ) : ℝ := max (u - 1 + a_hat) 0

theorem tail_L_bound (h_cit_t2 : S_cit_t2)
    {M t a_hat : ℝ} {m : ℕ} {d : Fin m → ℝ} (B : Option (Fin m))
    (ht1 : t < 1)
    (hd_nonneg : ∀ j : Fin m, 0 ≤ d j)
    (hd_le : ∀ j : Fin m, d j ≤ M)
    (hd_sum : ∑ j : Fin m, d j = 1 - t)
    (ha0 : 0 ≤ a_hat)
    (ha_pos : 0 < a_hat → a_hat ≤ 1 - M / (1 - t) ∧ a_hat ≤ 1 / 2)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (e : Bool) :
    let W := 1 - t
    let d_B := match B with | some j => d j | none => 0
    let μ := d_B / W
    let r := min a_hat μ
    let eb : ℝ := if e then 1 else 0
    (∫ ω : Fin m → Bool,
      L_fun a_hat ((∑ j : Fin m, if ω j then d j else 0) / W) ∂(P_meas B θ e)) ≤
      (a_hat - r) * (1 - θ) ^ 2 + r * (1 - eb) * (1 - θ) := by
  intro W d_B μ r eb
  have hW : 0 < W := sub_pos.mpr ht1
  have hm_pos : 0 < m := by
    by_contra hm
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hd_sum
    linarith
  have hM0 : 0 ≤ M := (hd_nonneg ⟨0, hm_pos⟩).trans (hd_le ⟨0, hm_pos⟩)
  have hdB0 : 0 ≤ d_B := by
    cases B with
    | none => exact le_rfl
    | some j => exact hd_nonneg j
  have hdB_le_M : d_B ≤ M := by
    cases B with
    | none => exact hM0
    | some j => exact hd_le j
  have hμ0 : 0 ≤ μ := div_nonneg hdB0 hW.le
  have hμ_le_M : μ ≤ M / W := div_le_div_of_nonneg_right hdB_le_M hW.le
  haveI : IsProbabilityMeasure (P_meas B θ e) := isProbabilityMeasure_P_meas B hθ0 hθ1 e
  haveI : IsProbabilityMeasure (bern θ) := isProbabilityMeasure_bern hθ0 hθ1
  haveI : IsProbabilityMeasure (bernPi (Fintype.card (remType m B)) θ) :=
    isProbabilityMeasure_bernPi _ hθ0 hθ1
  rcases ha0.eq_or_lt with rfl | ha_gt
  · have hr0 : r = 0 := min_eq_left hμ0
    have hL0 : ∀ ω : Fin m → Bool,
        L_fun 0 ((∑ j : Fin m, if ω j then d j else 0) / W) = 0 := by
      intro ω
      have hx0 : 0 ≤ (∑ j : Fin m, if ω j then d j else 0) / W := by
        refine div_nonneg (Finset.sum_nonneg fun j _ => ?_) hW.le
        split_ifs
        · exact hd_nonneg j
        · exact le_rfl
      simp only [L_fun, zero_sub]
      exact max_eq_right (neg_nonpos.mpr hx0)
    simp_rw [hL0, integral_zero, hr0]
    norm_num
  · obtain ⟨ha_M, ha_half⟩ := ha_pos ha_gt
    have hμ_le_sub : μ ≤ 1 - a_hat := hμ_le_M.trans (by linarith)
    rw [integral_z_comp hW d B hθ0 hθ1 e (L_fun a_hat)]
    dsimp only [optWeight]
    set n := Fintype.card (remType m B)
    let w := remWeights W d B
    have hw0 : ∀ i : Fin n, 0 ≤ w i := remWeights_nonneg hW hd_nonneg B
    have hw_le : ∀ i : Fin n, w i ≤ 1 - a_hat :=
      fun i => (remWeights_le hW hd_le B i).trans (by linarith)
    have hw_sum : ∑ i : Fin n, w i = 1 - μ := remWeights_sum hW hd_sum B
    by_cases hμa : a_hat ≤ μ
    · have hr : r = a_hat := min_eq_left hμa
      cases e
      · have h1μ : 0 < 1 - μ := by linarith
        let p : Fin n → ℝ := fun i => w i / (1 - μ)
        have hp0 : ∀ i : Fin n, 0 ≤ p i := fun i => div_nonneg (hw0 i) h1μ.le
        have hp_sum : ∑ i : Fin n, p i = 1 := by
          simp only [p, ← Finset.sum_div, hw_sum, div_self h1μ.ne']
        have hpw : ∀ ω' : Fin n → Bool,
            L_fun a_hat (μ * 0 + ∑ i : Fin n, if ω' i then w i else 0) ≤
              ∑ i : Fin n, p i * L_fun a_hat (if ω' i then 1 - μ else 0) := by
          intro ω'
          have heq : μ * 0 + ∑ i : Fin n, (if ω' i then w i else 0) =
              ∑ i : Fin n, p i • (if ω' i then 1 - μ else 0) := by
            rw [mul_zero, zero_add]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [p, smul_eq_mul]
            split_ifs
            · exact (div_mul_cancel₀ _ h1μ.ne').symm
            · ring
          rw [heq]
          have hle : L_fun a_hat (∑ i : Fin n, p i • (if ω' i then 1 - μ else 0)) ≤
              ∑ i : Fin n, p i • L_fun a_hat (if ω' i then 1 - μ else 0) :=
            (convexOn_L_fun a_hat).map_sum_le (fun i _ => hp0 i) hp_sum
              (fun i _ => Set.mem_univ _)
          simpa only [smul_eq_mul] using hle
        have hint_mono :
            (∫ ω' : Fin n → Bool,
              L_fun a_hat (μ * (if false then 1 else 0) +
                ∑ i : Fin n, if ω' i then w i else 0) ∂(bernPi n θ)) ≤
            ∫ ω' : Fin n → Bool,
              (∑ i : Fin n, p i * L_fun a_hat (if ω' i then 1 - μ else 0)) ∂(bernPi n θ) := by
          refine integral_mono Integrable.of_finite Integrable.of_finite ?_
          intro ω'
          simpa using hpw ω'
        have hterm : ∀ i : Fin n,
            (∫ ω' : Fin n → Bool, L_fun a_hat (if ω' i then 1 - μ else 0) ∂(bernPi n θ)) =
              (1 - θ) * a_hat := by
          intro i
          have hint := integral_comp_eval (μ := fun _ : Fin n => bern θ)
            (i := i) (f := fun b : Bool => L_fun a_hat (if b then 1 - μ else 0))
            Measurable.of_discrete.aestronglyMeasurable
          dsimp only [bernPi]
          rw [hint, integral_bern_eval_fn hθ0 hθ1]
          simp only [↓reduceIte, Bool.false_eq_true, L_fun, sub_zero]
          have hL1 : max (a_hat - (1 - μ)) 0 = 0 := max_eq_right (by linarith)
          have hL0 : max a_hat 0 = a_hat := max_eq_left ha0
          rw [hL1, hL0]
          ring
        calc
          (∫ ω' : Fin n → Bool,
            L_fun a_hat (μ * (if false then 1 else 0) +
              ∑ i : Fin n, if ω' i then w i else 0) ∂(bernPi n θ))
            ≤ ∫ ω' : Fin n → Bool,
                (∑ i : Fin n, p i * L_fun a_hat (if ω' i then 1 - μ else 0)) ∂(bernPi n θ) :=
              hint_mono
          _ = ∑ i : Fin n, p i *
                ∫ ω' : Fin n → Bool, L_fun a_hat (if ω' i then 1 - μ else 0) ∂(bernPi n θ) := by
              rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [integral_const_mul]
          _ = (1 - θ) * a_hat := by
              simp_rw [hterm, ← Finset.sum_mul, hp_sum, one_mul]
          _ = (a_hat - r) * (1 - θ) ^ 2 + r * (1 - eb) * (1 - θ) := by
              simp only [eb, hr]
              norm_num
              ring
      · have hL0 : ∀ ω' : Fin n → Bool,
            L_fun a_hat (μ * (if true then 1 else 0) +
              ∑ i : Fin n, if ω' i then w i else 0) = 0 := by
          intro ω'
          have hsum0 : 0 ≤ ∑ i : Fin n, if ω' i then w i else 0 := by
            refine Finset.sum_nonneg fun i _ => ?_
            split_ifs
            · exact hw0 i
            · exact le_rfl
          simp only [L_fun, ↓reduceIte, mul_one]
          exact max_eq_right (by linarith)
        have hint0 : (∫ ω' : Fin n → Bool,
            L_fun a_hat (μ * (if true then 1 else 0) +
              ∑ i : Fin n, if ω' i then w i else 0) ∂(bernPi n θ)) = 0 := by
          rw [integral_congr_ae (ae_of_all _ hL0), integral_zero]
        refine hint0.trans_le ?_
        simp only [eb, hr, ↓reduceIte, sub_self, zero_mul, mul_zero, add_zero, le_rfl]
    · have hμ_le_a : μ ≤ a_hat := le_of_not_ge hμa
      have hr : r = μ := min_eq_right hμ_le_a
      have hmaj := majorizes_two hw0 hw_le ha_half hμ0 hμ_le_a hw_sum
      have hle := integral_le_two_of_majorizes h_cit_t2 hθ0 hθ1
        (c := μ * eb) hmaj
      have heval := integral_padZeros_two (le_max_right n 2)
        ![1 - a_hat, a_hat - μ] (μ * eb) hθ0 hθ1 (L_fun a_hat)
      have hle' := hle.trans_eq heval
      refine hle'.trans_eq ?_
      have hL10 : L_fun a_hat (μ * eb + (![1 - a_hat, a_hat - μ] : Fin 2 → ℝ) 0) = 0 := by
        simp only [L_fun, Matrix.cons_val_zero]
        have heb0 : 0 ≤ eb := by cases e <;> norm_num [eb]
        have hμeb : 0 ≤ μ * eb := mul_nonneg hμ0 heb0
        exact max_eq_right (by linarith)
      have hL11 : L_fun a_hat (μ * eb + (![1 - a_hat, a_hat - μ] : Fin 2 → ℝ) 0 +
          (![1 - a_hat, a_hat - μ] : Fin 2 → ℝ) 1) = 0 := by
        simp only [L_fun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have heb0 : 0 ≤ eb := by cases e <;> norm_num [eb]
        have hμeb : 0 ≤ μ * eb := mul_nonneg hμ0 heb0
        exact max_eq_right (by linarith)
      rw [hL10, hL11, mul_zero, add_zero, mul_zero, add_zero]
      cases e
      · simp only [eb, hr, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, L_fun, sub_zero]
        rw [max_eq_left ha0, max_eq_left (by linarith : 0 ≤ a_hat - (a_hat - μ))]
        ring
      · simp only [eb, hr, ↓reduceIte, mul_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, L_fun]
        rw [max_eq_left (by linarith : 0 ≤ a_hat - μ),
          max_eq_right (by linarith : a_hat - (μ + (a_hat - μ)) ≤ 0)]
        ring

/-- Bitwise negation on `Fin m → Bool`. -/
def negBool {m : ℕ} (ω : Fin m → Bool) : Fin m → Bool := fun j => !ω j

lemma map_negBool_bern (θ : ℝ) : (bern θ).map Bool.not = bern (1 - θ) := by
  have hnot : Measurable Bool.not := Measurable.of_discrete
  unfold bern
  rw [Measure.map_add _ _ hnot, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac hnot true, Measure.map_dirac hnot false]
  simp [add_comm]

lemma map_negBool_P_meas {m : ℕ} (B : Option (Fin m)) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (e : Bool) :
    (P_meas B θ e).map negBool = P_meas B (1 - θ) (!e) := by
  haveI : IsProbabilityMeasure (bern θ) := isProbabilityMeasure_bern hθ0 hθ1
  haveI : IsProbabilityMeasure (bern (1 - θ)) :=
    isProbabilityMeasure_bern (sub_nonneg.mpr hθ1) (by linarith)
  haveI : ∀ j : Fin m,
      SigmaFinite ((if B = some j then Measure.dirac e else bern θ).map Bool.not) := by
    intro j
    split_ifs
    · rw [Measure.map_dirac Measurable.of_discrete]; infer_instance
    · rw [map_negBool_bern]; infer_instance
  unfold P_meas negBool
  rw [Measure.pi_map_pi (fun _ => Measurable.of_discrete.aemeasurable)]
  congr 1
  funext j
  split_ifs
  · exact Measure.map_dirac Measurable.of_discrete e
  · exact map_negBool_bern θ

lemma D_fun_eq_L_fun_negBool {m : ℕ} {W a_hat : ℝ} (hW : W ≠ 0) {d : Fin m → ℝ}
    (hd_sum : ∑ j : Fin m, d j = W) (ω : Fin m → Bool) :
    D_fun a_hat ((∑ j : Fin m, if ω j then d j else 0) / W) =
      L_fun a_hat ((∑ j : Fin m, if negBool ω j then d j else 0) / W) := by
  have hsum : (∑ j : Fin m, if ω j then d j else 0) +
      (∑ j : Fin m, if negBool ω j then d j else 0) = W := by
    rw [← Finset.sum_add_distrib, ← hd_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [negBool]
    by_cases hω : ω j <;> simp [hω]
  have hdiv : (∑ j : Fin m, if negBool ω j then d j else 0) / W =
      1 - (∑ j : Fin m, if ω j then d j else 0) / W := by
    rw [eq_sub_iff_add_eq, ← add_div, add_comm, hsum, div_self hW]
  rw [hdiv]
  simp only [D_fun, L_fun]
  congr 1
  ring

theorem tail_D_bound (h_cit_t2 : S_cit_t2)
    {M t a_hat : ℝ} {m : ℕ} {d : Fin m → ℝ} (B : Option (Fin m))
    (ht1 : t < 1)
    (hd_nonneg : ∀ j : Fin m, 0 ≤ d j)
    (hd_le : ∀ j : Fin m, d j ≤ M)
    (hd_sum : ∑ j : Fin m, d j = 1 - t)
    (ha0 : 0 ≤ a_hat)
    (ha_pos : 0 < a_hat → a_hat ≤ 1 - M / (1 - t) ∧ a_hat ≤ 1 / 2)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (e : Bool) :
    let W := 1 - t
    let d_B := match B with | some j => d j | none => 0
    let μ := d_B / W
    let r := min a_hat μ
    let eb : ℝ := if e then 1 else 0
    (∫ ω : Fin m → Bool,
      D_fun a_hat ((∑ j : Fin m, if ω j then d j else 0) / W) ∂(P_meas B θ e)) ≤
      (a_hat - r) * θ ^ 2 + r * eb * θ := by
  intro W d_B μ r eb
  have hW : W ≠ 0 := (sub_pos.mpr ht1).ne'
  have hint_eq :
      (∫ ω : Fin m → Bool,
        D_fun a_hat ((∑ j : Fin m, if ω j then d j else 0) / W) ∂(P_meas B θ e)) =
      ∫ ω : Fin m → Bool,
        L_fun a_hat ((∑ j : Fin m, if ω j then d j else 0) / W) ∂(P_meas B (1 - θ) (!e)) := by
    rw [← map_negBool_P_meas B hθ0 hθ1 e,
      integral_map_of_stronglyMeasurable Measurable.of_discrete
        Measurable.of_discrete.stronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    exact D_fun_eq_L_fun_negBool hW hd_sum ω
  rw [hint_eq]
  have hbound := tail_L_bound h_cit_t2 B ht1 hd_nonneg hd_le hd_sum ha0 ha_pos
    (sub_nonneg.mpr hθ1) (by linarith) (!e)
  refine hbound.trans_eq ?_
  dsimp only [W, d_B, μ, r, eb]
  cases e <;> simp

end UL.Proof_clm_b2_tail_bounds

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_b2_tail_bounds (h_cit_t2 : S_cit_t2) : S_clm_b2_tail_bounds := by
  intro M t a_hat m d B θ e _ht0 ht1 hd_nonneg hd_le hd_sum ha0 ha_pos hθ0 hθ1
  have hW : 0 < 1 - t := sub_pos.mpr ht1
  refine ⟨?_, ?_, ?_⟩
  · exact Proof_clm_b2_tail_bounds.expectation_z_eq hW d hd_sum B hθ0 hθ1 e
  · exact Proof_clm_b2_tail_bounds.tail_L_bound h_cit_t2 B ht1 hd_nonneg hd_le hd_sum
      ha0 ha_pos hθ0 hθ1 e
  · exact Proof_clm_b2_tail_bounds.tail_D_bound h_cit_t2 B ht1 hd_nonneg hd_le hd_sum
      ha0 ha_pos hθ0 hθ1 e

end UL
