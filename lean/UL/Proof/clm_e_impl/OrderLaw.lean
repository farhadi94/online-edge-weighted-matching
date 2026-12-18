import UL.Proof.clm_e_impl.OrderSampler
set_option autoImplicit false

/-! The insertion sampler has the law of the permanent order with a phantom vertex. -/

namespace UL.Proof_clm_e_impl

open UL.ClmETrajectory
open scoped ENNReal

lemma qCls_eq (c : Fin 4) : qCls c.val = keyClassPMF c := by
  unfold qCls
  rw [PMF.map_apply, tsum_eq_sum (s := Finset.range 100)]
  · have h1 : ∀ r ∈ Finset.range 100, (if c.val = clsOf r then CostModel.uniformNat 100 r else 0) =
        if c.val = clsOf r then (100 : ℝ≥0∞)⁻¹ else 0 := by
      intro r hr
      rw [uniformNat_apply (by norm_num), if_pos (Finset.mem_range.1 hr)]; norm_num
    refine Eq.trans ?_ ((Finset.sum_congr rfl h1).trans ?_)
    · exact Finset.sum_congr rfl fun r _ => by congr
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.range 100).filter fun r => c.val = clsOf r).card =
        (![9, 15, 26, 50] : Fin 4 → ℕ) c := by fin_cases c <;> decide
    rw [hcard]
    change _ = ENNReal.ofReal (keyClassProb c)
    have h100 : (100 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 100) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    rw [h100, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    fin_cases c <;> norm_num [keyClassProb]
  · intro r hr
    rw [uniformNat_apply (by norm_num), if_neg (fun h => hr (Finset.mem_range.2 h))]; simp

section
variable (n : ℕ)

lemma vertsP_nodup : (vertsP n).Nodup := by
  unfold vertsP
  refine List.nodup_append.2 ⟨(verts_nodup n).map fun a b h => by cases h; rfl, by simp, ?_⟩
  intro a ha b hb
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
  simp only [List.mem_singleton] at hb; subst hb; exact fun h => nomatch h

lemma mem_vertsP (v : OfflineWithPhantom n) : v ∈ vertsP n := by
  unfold vertsP
  cases v with
  | base v => exact List.mem_append_left _ (List.mem_map_of_mem (mem_verts v))
  | phantom => simp

lemma filter_vertsP (p : OfflineWithPhantom n → Bool) :
    ((vertsP n).filter p).length = Fintype.card {v // p v = true} := by
  classical
  rw [← List.toFinset_card_of_nodup ((vertsP_nodup n).filter p), Fintype.card_subtype]
  congr 1; ext v; simp [mem_vertsP]

lemma prod_vertsP {M : Type*} [CommMonoid M] (f : OfflineWithPhantom n → M) :
    ((vertsP n).map f).prod = ∏ v, f v := by
  classical
  rw [← List.prod_toFinset f (vertsP_nodup n)]
  congr 1; ext v; simp [mem_vertsP]

/-- Orders within classes. -/
abbrev Within (τ : OfflineWithPhantom n → KeyClass) : Type :=
  (c : KeyClass) → {i // τ i = c} ≃ Fin (Fintype.card {i // τ i = c})

/-- `(class, position)` list of a class assignment with orders within classes. -/
def gOrd (x : Σ τ : OfflineWithPhantom n → KeyClass, Within n τ) : List (ℕ × ℕ) :=
  (vertsP n).map fun v => ((x.1 v).val, (x.2 (x.1 v) ⟨v, rfl⟩).val)

lemma cnt_gOrd (x : Σ τ : OfflineWithPhantom n → KeyClass, Within n τ) (c : KeyClass) :
    cnt c.val (gOrd n x) = Fintype.card {i // x.1 i = c} := by
  unfold cnt gOrd
  rw [List.filter_map, List.length_map, filter_vertsP]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun v => ?_)
  simp [Fin.ext_iff]

lemma gOrd_injective : Function.Injective (gOrd n) := by
  rintro ⟨τ, σ⟩ ⟨τ', σ'⟩ h
  have hpt : ∀ v, ((τ v).val, (σ (τ v) ⟨v, rfl⟩).val) = ((τ' v).val, (σ' (τ' v) ⟨v, rfl⟩).val) :=
    fun v => List.map_inj_left.1 h v (mem_vertsP n v)
  have hτ : τ = τ' := funext fun v => Fin.ext (Prod.mk.inj (hpt v)).1
  subst hτ
  congr 1
  funext c; ext ⟨v, hv⟩
  subst hv; exact (Prod.mk.inj (hpt v)).2

lemma gOrd_valid (x : Σ τ : OfflineWithPhantom n → KeyClass, Within n τ) : OrdValid (gOrd n x) := by
  obtain ⟨τ, σ⟩ := x
  constructor
  · refine (vertsP_nodup n).map_on fun u _ v _ h => ?_
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hc : τ u = τ v := Fin.ext h1
    have key : ∀ (c : KeyClass) (hu : τ u = c) (hv : τ v = c),
        (σ c ⟨u, hu⟩).val = (σ c ⟨v, hv⟩).val → u = v := fun c hu hv he =>
      congrArg Subtype.val ((σ c).injective (Fin.ext he))
    refine key (τ v) hc rfl ?_
    rw [← h2]
    have : ∀ (c : KeyClass) (hu : τ u = c), (σ c ⟨u, hu⟩).val = (σ (τ u) ⟨u, rfl⟩).val := by
      intro c hu; subst hu; rfl
    exact this _ hc
  · intro y hy
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hy
    refine ⟨(τ v).isLt, ?_⟩
    rw [cnt_gOrd]; exact (σ (τ v) ⟨v, rfl⟩).isLt

/-- Joint law of classes and orders within classes. -/
noncomputable def classOrderPMF : PMF (Σ τ : OfflineWithPhantom n → KeyClass, Within n τ) :=
  (classAssignmentPMF (OfflineWithPhantom n)).bind fun τ =>
    (withinClassOrderPMF τ).map fun σ => ⟨τ, σ⟩

lemma uniform_apply_card {α : Type*} (i : Fintype α) (j : Nonempty α) (a : α) (N : ℕ)
    (hN : N = Nat.card α) : (@PMF.uniformOfFintype α i j) a = (N : ℝ≥0∞)⁻¹ := by
  rw [PMF.uniformOfFintype_apply, hN, Nat.card_eq_fintype_card]

lemma within_apply (τ : OfflineWithPhantom n → KeyClass) (σ : Within n τ) :
    withinClassOrderPMF τ σ =
      ((∏ c : KeyClass, (Fintype.card {i // τ i = c}).factorial : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have hcard : ∏ c : KeyClass, (Fintype.card {i // τ i = c}).factorial = Nat.card (Within n τ) := by
    rw [Nat.card_pi]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (σ c)]
  unfold withinClassOrderPMF
  exact uniform_apply_card _ _ σ _ hcard

lemma classOrderPMF_apply (x : Σ τ : OfflineWithPhantom n → KeyClass, Within n τ) :
    classOrderPMF n x = ordF (gOrd n x) := by
  classical
  obtain ⟨τ, σ⟩ := x
  have h1 : classOrderPMF n ⟨τ, σ⟩ = classAssignmentPMF (OfflineWithPhantom n) τ *
      withinClassOrderPMF τ σ := by
    unfold classOrderPMF
    rw [PMF.bind_apply, tsum_eq_single τ]
    · congr 1
      rw [PMF.map_apply, tsum_eq_single σ]
      · rw [if_pos rfl]
      · intro σ' h; rw [if_neg]; intro he
        exact h (eq_of_heq (Sigma.mk.inj he).2).symm
    · intro τ' h
      rw [PMF.map_apply, ENNReal.tsum_eq_zero.2, mul_zero]
      intro σ'; rw [if_neg]; intro he; exact h (Sigma.mk.inj he).1.symm
  rw [h1]
  unfold ordF
  congr 1
  · change ∏ v, keyClassPMF (τ v) = _
    unfold gOrd
    rw [List.map_map, ← prod_vertsP]
    congr 1
    exact List.map_congr_left fun v _ => (qCls_eq (τ v)).symm
  · have hc : ∀ c : KeyClass, cnt c.val (gOrd n ⟨τ, σ⟩) = Fintype.card {i // τ i = c} :=
      cnt_gOrd n ⟨τ, σ⟩
    have h2 : ((∏ c : KeyClass, (Fintype.card {i // τ i = c}).factorial : ℕ) : ℝ≥0∞)⁻¹ =
        ∏ c : KeyClass, ((Fintype.card {i // τ i = c}).factorial : ℝ≥0∞)⁻¹ := by
      rw [Nat.cast_prod]
      refine ENNReal.prod_inv_distrib fun c _ d _ _ => Or.inl ?_
      exact_mod_cast (Nat.factorial_ne_zero _)
    have h3 : ∏ c : KeyClass, ((Fintype.card {i // τ i = c}).factorial : ℝ≥0∞)⁻¹ =
        ∏ c : Fin 4, (fun c : ℕ => ((cnt c (gOrd n ⟨τ, σ⟩)).factorial : ℝ≥0∞)⁻¹) c.val :=
      Finset.prod_congr rfl fun c _ => by beta_reduce; rw [hc c]
    have h4 := Finset.prod_range (n := 4)
      (fun c : ℕ => ((cnt c (gOrd n ⟨τ, σ⟩)).factorial : ℝ≥0∞)⁻¹)
    exact (within_apply n τ σ).trans (h2.trans (h3.trans h4.symm))

/-- The sampler has the law of classes and within-class positions. -/
theorem ordPMF_law : ordPMF (n + 2) = (classOrderPMF n).map (gOrd n) := by
  refine eq_map_of_le (gOrd_injective n) fun x => ?_
  rw [classOrderPMF_apply]
  exact ord_lower (n + 2) _ (by simp [gOrd, vertsP, verts_length]) (gOrd_valid n x)

/-- Convert `(class, position)` data to `(rank, class)` data. -/
def convO (S : List (ℕ × ℕ)) : OrdD :=
  S.map fun x => ((S.filter fun y => decide (y.1 < x.1 ∨ (y.1 = x.1 ∧ y.2 < x.2))).length, x.1)

lemma convO_gOrd (x : Σ τ : OfflineWithPhantom n → KeyClass, Within n τ) :
    convO (gOrd n x) = encO (orderOfClassRank x.1 x.2) := by
  classical
  obtain ⟨τ, σ⟩ := x
  set π := orderOfClassRank τ σ with hπ
  have hcls : ∀ v, π.keyClass v = τ v := fun _ => rfl
  have hrk : ∀ v, (π.rank v).val =
      (∑ i : Fin (τ v).val, Fintype.card {j // τ j = Fin.castLE (τ v).isLt.le i}) +
        (σ (τ v) ⟨v, rfl⟩).val := by
    intro v
    change (finSigmaFinEquiv ((Equiv.sigmaCongrRight σ) ((Equiv.sigmaFiberEquiv τ).symm v))).val = _
    rw [finSigmaFinEquiv_apply]; rfl
  have hiff : ∀ u v, π.rank u < π.rank v ↔
      ((τ u).val < (τ v).val ∨ ((τ u).val = (τ v).val ∧
        (σ (τ u) ⟨u, rfl⟩).val < (σ (τ v) ⟨v, rfl⟩).val)) := by
    intro u v
    rcases lt_trichotomy (τ u).val (τ v).val with h | h | h
    · refine ⟨fun _ => Or.inl h, fun _ => ?_⟩
      by_contra hn
      rcases (not_lt.1 hn).lt_or_eq with h' | h'
      · exact absurd (π.mono h') (not_le.2 h)
      · have := π.rank.injective h'; subst this; exact lt_irrefl _ h
    · have hc : τ u = τ v := Fin.ext h
      rw [Fin.lt_def, hrk u, hrk v]
      have hsum : (∑ i : Fin (τ u).val, Fintype.card {j // τ j = Fin.castLE (τ u).isLt.le i}) =
          ∑ i : Fin (τ v).val, Fintype.card {j // τ j = Fin.castLE (τ v).isLt.le i} := by rw [hc]
      rw [hsum]; simp [h]
    · refine ⟨fun hlt => absurd (π.mono hlt) (not_le.2 h), fun hor => ?_⟩
      rcases hor with h' | h' <;> omega
  unfold convO encO gOrd
  rw [List.map_map]
  refine List.map_congr_left fun v _ => ?_
  refine Prod.ext ?_ rfl
  simp only [Function.comp]
  rw [List.filter_map, List.length_map, filter_vertsP]
  have e1 : Fintype.card {u // ((fun y : ℕ × ℕ => decide (y.1 < (τ v).val ∨ (y.1 = (τ v).val ∧
      y.2 < (σ (τ v) ⟨v, rfl⟩).val))) ∘ fun v => ((τ v).val, (σ (τ v) ⟨v, rfl⟩).val)) u = true} =
      Fintype.card {u // π.rank u < π.rank v} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun u => by
      simp only [Function.comp, decide_eq_true_eq]; exact (hiff u v).symm)
  refine e1.trans ?_
  have e2 : Fintype.card {u // π.rank u < π.rank v} = Fintype.card {k // k < π.rank v} :=
    Fintype.card_congr (π.rank.subtypeEquiv fun u => Iff.rfl)
  rw [e2, Fintype.card_subtype]
  have : (Finset.univ.filter fun k => k < π.rank v) = Finset.Iio (π.rank v) := by ext; simp
  rw [this, Fin.card_Iio]

/-- The sampled order data are the encoded permanent order. -/
theorem order_law : (ordPMF (n + 2)).map convO =
    (permanentOrderPMF (OfflineWithPhantom n)).map encO := by
  rw [ordPMF_law, PMF.map_comp]
  have h1 : convO ∘ gOrd n = fun x => encO (orderOfClassRank x.1 x.2) :=
    funext fun x => convO_gOrd n x
  rw [h1]
  unfold classOrderPMF permanentOrderPMF
  rw [PMF.map_bind, PMF.map_bind]
  congr 1; funext τ
  rw [PMF.map_comp, PMF.map_comp]; rfl

end

end UL.Proof_clm_e_impl
