import Mathlib
import UL.Def.alg_1
import UL.Def.def_4_1
import UL.Def.def_5_7
import UL.Def.def_excess_ac
import UL.Def.def_prices_allowances
import UL.Def.def_rival_list
import UL.Def.def_sec7_constants
import UL.Def.def_t2_majorization
import UL.Stmt.lem_7_1
import UL.Stmt.clm_v4
set_option autoImplicit false

namespace UL.Proof_prop_6_1_RaceP

/-! ### Section 7.1 constants and smoothing parameter -/

lemma sec7M_eq : sec7M = (66 / 100 : ℝ) := by
  unfold sec7M sec7MQ
  norm_num

lemma sec7Delta_eq : sec7Delta = (49 / 100 : ℝ) := by
  unfold sec7Delta sec7DeltaQ
  norm_num

lemma sec7M_pos : 0 < sec7M := by
  rw [sec7M_eq]; norm_num

lemma sec7Delta_nonneg : 0 ≤ sec7Delta := by
  rw [sec7Delta_eq]; norm_num

lemma sec7Delta_mul_le_div_sec7M {t : ℝ} (ht : 0 ≤ t) :
    sec7Delta * t ≤ t / sec7M := by
  rw [sec7Delta_eq, sec7M_eq]
  linarith

lemma sec7Delta_lt_sec7Kappa (t : ℝ) : sec7Delta < sec7Kappa t := by
  rw [sec7Delta_eq]
  unfold sec7Kappa
  generalize sec7BandOf t = j
  fin_cases j <;> norm_num [sec7Table]

lemma sec7Eta_formula (t : ℝ) :
    sec7Eta t =
      if t ≤ (2 / 100 : ℝ) then (60 / 100 : ℝ)
      else if t ≤ (5 / 100 : ℝ) then (45 / 100 : ℝ)
      else if t ≤ (8 / 100 : ℝ) then (30 / 100 : ℝ)
      else 0 := by
  unfold sec7Eta sec7BandOf
  simp only [sec7Table]
  norm_num
  split_ifs <;> norm_num

lemma validSmoothingParam_sec7Eta {t : ℝ} (_ht : 0 ≤ t) :
    ValidSmoothingParam t (sec7Eta t) := by
  unfold ValidSmoothingParam
  rw [sec7Eta_formula]
  split_ifs with h1 h2 h3
  · constructor <;> [norm_num; (intro _; linarith)]
  · constructor <;> [norm_num; (intro _; linarith)]
  · constructor <;> [norm_num; (intro _; linarith)]
  · constructor <;> [norm_num; (intro h; linarith)]

lemma sec7Eta_eq_zero_of_gt {t : ℝ} (ht : (8 / 100 : ℝ) < t) :
    sec7Eta t = 0 := by
  rw [sec7Eta_formula]
  split_ifs <;> linarith

lemma commonGridPairs_no_cross :
    ∀ p ∈ ClmV4.commonGridPairs,
      p.2 ≤ 2000000 ∨
      (2000000 ≤ p.1 ∧ p.2 ≤ 5000000) ∨
      (5000000 ≤ p.1 ∧ p.2 ≤ 8000000) ∨
      8000000 ≤ p.1 := by
  decide

lemma sec7Eta_eq_of_commonGridSeg {t0 t1 : ℕ} {t : ℝ}
    (hseg : ClmV4.IsCommonGridSeg t0 t1)
    (hlt : (t0 : ℝ) / (ClmV4.spendDenom : ℝ) < t)
    (hle : t ≤ (t1 : ℝ) / (ClmV4.spendDenom : ℝ)) :
    sec7Eta ((t1 : ℝ) / (ClmV4.spendDenom : ℝ)) = sec7Eta t := by
  have hden : (ClmV4.spendDenom : ℝ) = 100000000 := by
    unfold ClmV4.spendDenom; norm_num
  rw [hden] at hlt hle ⊢
  set u : ℝ := (t1 : ℝ) / 100000000
  have hnc := commonGridPairs_no_cross (t0, t1) hseg
  rw [sec7Eta_formula u, sec7Eta_formula t]
  rcases hnc with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · have h' : (t1 : ℝ) ≤ 2000000 := by exact_mod_cast h
    have hu : u ≤ 2 / 100 := by dsimp [u]; linarith
    have ht : t ≤ 2 / 100 := le_trans hle hu
    rw [if_pos hu, if_pos ht]
  · have h1' : (2000000 : ℝ) ≤ (t0 : ℝ) := by exact_mod_cast h1
    have h2' : (t1 : ℝ) ≤ 5000000 := by exact_mod_cast h2
    have ht_gt : ¬ t ≤ 2 / 100 := by linarith
    have hu_gt : ¬ u ≤ 2 / 100 := by linarith
    have hu_le : u ≤ 5 / 100 := by dsimp [u]; linarith
    have ht_le : t ≤ 5 / 100 := le_trans hle hu_le
    rw [if_neg hu_gt, if_pos hu_le, if_neg ht_gt, if_pos ht_le]
  · have h1' : (5000000 : ℝ) ≤ (t0 : ℝ) := by exact_mod_cast h1
    have h2' : (t1 : ℝ) ≤ 8000000 := by exact_mod_cast h2
    have ht_gt2 : ¬ t ≤ 2 / 100 := by linarith
    have hu_gt2 : ¬ u ≤ 2 / 100 := by linarith
    have ht_gt5 : ¬ t ≤ 5 / 100 := by linarith
    have hu_gt5 : ¬ u ≤ 5 / 100 := by linarith
    have hu_le : u ≤ 8 / 100 := by dsimp [u]; linarith
    have ht_le : t ≤ 8 / 100 := le_trans hle hu_le
    rw [if_neg hu_gt2, if_neg hu_gt5, if_pos hu_le, if_neg ht_gt2, if_neg ht_gt5, if_pos ht_le]
  · have h' : (8000000 : ℝ) ≤ (t0 : ℝ) := by exact_mod_cast h
    have ht_gt2 : ¬ t ≤ 2 / 100 := by linarith
    have hu_gt2 : ¬ u ≤ 2 / 100 := by linarith
    have ht_gt5 : ¬ t ≤ 5 / 100 := by linarith
    have hu_gt5 : ¬ u ≤ 5 / 100 := by linarith
    have ht_gt8 : ¬ t ≤ 8 / 100 := by linarith
    have hu_gt8 : ¬ u ≤ 8 / 100 := by linarith
    rw [if_neg hu_gt2, if_neg hu_gt5, if_neg hu_gt8, if_neg ht_gt2, if_neg ht_gt5, if_neg ht_gt8]

/-! ### Predecessor mass and `Lemma 7.1(a)` adapter -/

lemma predecessorMass_eq_alg1PredMass {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (π : PermanentOrder V) (i : V) :
    predecessorMass d π.precedes i = alg1PredMass d π i := by
  unfold predecessorMass alg1PredMass PermanentOrder.precedes
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  simp only [lt_irrefl, ↓reduceIte, sub_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : π.rank j < π.rank i <;> simp [h]

lemma rivalProfile_eq_of_length (t : ℝ) (r : List ℝ) :
    rivalProfile t r r.length =
      (fun x : Option (Fin r.length) =>
        match x with
        | none => t
        | some k => r[k]) := by
  funext x
  cases x with
  | none => rfl
  | some k =>
    simp [rivalProfile, List.getD_eq_getElem?_getD, k.isLt]

lemma filter_pos_congr (r : List ℝ)
    (p₁ p₂ : ℝ → Bool) (hp : ∀ x, p₁ x = p₂ x) :
    r.filter p₁ = r.filter p₂ := by
  congr 1; exact funext hp

lemma lem_7_1_a_of_rivalProfile
    (h_lem_7_1 : S_lem_7_1.{0})
    {T : CostTable} (hT : T.Valid)
    {V : Type} [Fintype V] [DecidableEq V]
    {d : V → ℝ} (hd : d ∈ stdSimplex ℝ V)
    {i : V} (hi : 0 < d i)
    (rStar rPos : List ℝ)
    (hrPos : rPos = (open Classical in rStar.filter (fun x => decide (0 < x))))
    (hrList : IsRivalList (1 - d i) (rStar : Multiset ℝ))
    (hmaj : ∀ {m : ℕ} (a : Fin m → ℝ), (List.ofFn a : Multiset ℝ) = rivalList d i →
      Majorizes (fun k : Fin rStar.length => rStar[k]) a)
    {η : ℝ} (hη : ValidSmoothingParam (d i) η)
    {b s : ℝ} (hbs : ValidBenchmarkCoeffs b s)
    (hpass :
      let dP : Option (Fin rPos.length) → ℝ := rivalProfile (d i) rPos rPos.length
      meshTestPasses T (none : Option (Fin rPos.length)) dP
        (fun π => smoothedControl (d i) (alg1PredMass dP π none) η)
        b s 1) :
    meshTestPasses T i d
      (fun π => smoothedControl (d i) (predecessorMass d π.precedes i) η)
      b s 1 := by
  have h1 := (h_lem_7_1 T hT d hd i hi rStar hrList hmaj).1 η hη b s hbs
  apply h1
  clear h1
  dsimp only at hpass ⊢
  have haux : ∀ (l : List ℝ),
      meshTestPasses T (none : Option (Fin l.length)) (rivalProfile (d i) l l.length)
        (fun π => smoothedControl (d i) (alg1PredMass (rivalProfile (d i) l l.length) π none) η)
        b s 1 →
      let dStar : Option (Fin l.length) → ℝ := fun
        | none => d i
        | some k => l[k]
      meshTestPasses T (none : Option (Fin l.length)) dStar
        (fun π => smoothedControl (d i) (predecessorMass dStar π.precedes none) η)
        b s 1 := by
    intro l hl
    dsimp only
    have hd_eq : rivalProfile (d i) l l.length =
        (fun x : Option (Fin l.length) => match x with | none => d i | some k => l[k]) :=
      rivalProfile_eq_of_length (d i) l
    rw [← hd_eq]
    have hZ_eq :
        (fun π : PermanentOrder (Option (Fin l.length)) =>
          smoothedControl (d i)
            (predecessorMass (rivalProfile (d i) l l.length) π.precedes none) η) =
        (fun π : PermanentOrder (Option (Fin l.length)) =>
          smoothedControl (d i)
            (alg1PredMass (rivalProfile (d i) l l.length) π none) η) := by
      funext π
      rw [predecessorMass_eq_alg1PredMass]
    rw [hZ_eq]
    exact hl
  have heq : rPos = (open Classical in rStar.filter (fun x => decide (0 < x))) := hrPos
  subst heq
  exact haux _ hpass

/-! ### Continuity and closedness helpers -/

def smallSet (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {d : ι → ℝ | d ∈ stdSimplex ℝ ι ∧ ∀ j : ι, d j ≤ sec7M}

lemma isClosed_smallSet (ι : Type*) [Fintype ι] : IsClosed (smallSet ι) := by
  refine (isClosed_stdSimplex ι).inter ?_
  have : {d : ι → ℝ | ∀ j : ι, d j ≤ sec7M} = ⋂ j : ι, {d : ι → ℝ | d j ≤ sec7M} := by
    ext d; simp
  change IsClosed {d : ι → ℝ | ∀ j : ι, d j ≤ sec7M}
  rw [this]
  exact isClosed_iInter fun j => isClosed_le (continuous_apply j) continuous_const

lemma continuous_totalExcess {ι : Type*} [Fintype ι] (c : ℝ) :
    Continuous (fun d : ι → ℝ => totalExcess d c) := by
  unfold totalExcess
  exact continuous_finset_sum _ fun j _ =>
    ((continuous_apply j).sub continuous_const).max continuous_const

lemma continuousOn_max_real {α : Type*} [TopologicalSpace α] {s : Set α}
    {f g : α → ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => max (f x) (g x)) s :=
  ContinuousOn.sup hf hg

lemma continuousOn_totalExcess_comp {ι : Type*} [Fintype ι]
    {s : Set (ι → ℝ)} {c : (ι → ℝ) → ℝ} (hc : ContinuousOn c s) :
    ContinuousOn (fun d : ι → ℝ => totalExcess d (c d)) s := by
  unfold totalExcess
  exact continuousOn_finset_sum _ fun j _ =>
    continuousOn_max_real (ContinuousOn.sub (continuous_apply j).continuousOn hc) continuousOn_const

/-! ### Majorization helpers -/

lemma sortDesc_antitone {k : ℕ} (v : Fin k → ℝ) : Antitone (sortDesc v) := by
  intro a b hab
  have hm := Tuple.monotone_sort (OrderDual.toDual ∘ v) hab
  exact hm

lemma card_filter_lt_fin (k p : ℕ) (hp : p ≤ k) :
    (Finset.univ.filter (fun j : Fin k => (j : ℕ) < p)).card = p := by
  have h : Finset.univ.filter (fun j : Fin k => (j : ℕ) < p) =
      (Finset.range p).attach.image (fun x => (⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hp⟩ : Fin k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Subtype.exists, Finset.mem_range]
    constructor
    · intro hj; exact ⟨j.1, hj, Fin.ext rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ha
  rw [h, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Subtype.ext (congrArg Fin.val hab)

lemma sum_le_prefixSum_sortDesc {k : ℕ} (v : Fin k → ℝ) {p : ℕ} (hp : p ≤ k)
    (S : Finset (Fin k)) (hS : S.card = p) :
    ∑ j ∈ S, v j ≤ prefixSum (sortDesc v) p := by
  let σ : Equiv.Perm (Fin k) := Tuple.sort (OrderDual.toDual ∘ v)
  let T : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => (j : ℕ) < p)
  let S' : Finset (Fin k) := S.map σ.symm.toEmbedding
  have hT_card : T.card = p := card_filter_lt_fin k p hp
  have hS'_card : S'.card = p := by simp [S', hS]
  have hsum_S : ∑ j ∈ S, v j = ∑ x ∈ S', sortDesc v x := by
    simp only [S', Finset.sum_map, Equiv.coe_toEmbedding, sortDesc, Function.comp_apply, σ,
      Equiv.apply_symm_apply]
  have hsum_T : prefixSum (sortDesc v) p = ∑ x ∈ T, sortDesc v x := by
    unfold prefixSum
    rw [Finset.sum_filter]
  rw [hsum_S, hsum_T]
  by_cases hpk : p = k
  · have hT_univ : T = Finset.univ := by
      ext j; simp [T, hpk]
    have hS'_univ : S' = Finset.univ := by
      apply Finset.eq_univ_of_card
      simp [hS'_card, hpk]
    rw [hT_univ, hS'_univ]
  · have hplt : p < k := lt_of_le_of_ne hp hpk
    let c : ℝ := sortDesc v ⟨p, hplt⟩
    have hcard_sdiff : (S' \ T).card = (T \ S').card := by
      have h1 := Finset.card_sdiff_add_card_inter S' T
      have h2 := Finset.card_sdiff_add_card_inter T S'
      rw [Finset.inter_comm T S'] at h2
      omega
    have hle1 : ∑ x ∈ S' \ T, sortDesc v x ≤ ((S' \ T).card : ℝ) * c := by
      calc ∑ x ∈ S' \ T, sortDesc v x
          ≤ ∑ _x ∈ S' \ T, c := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxT : ¬ (x : ℕ) < p := by
              intro hlt
              exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
            exact sortDesc_antitone v (show (⟨p, hplt⟩ : Fin k) ≤ x from Nat.le_of_not_lt hxT)
        _ = ((S' \ T).card : ℝ) * c := by simp
    have hle2 : ((T \ S').card : ℝ) * c ≤ ∑ y ∈ T \ S', sortDesc v y := by
      calc ((T \ S').card : ℝ) * c
          = ∑ _y ∈ T \ S', c := by simp
        _ ≤ ∑ y ∈ T \ S', sortDesc v y := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hyT : (y : ℕ) < p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
            exact sortDesc_antitone v (show y ≤ (⟨p, hplt⟩ : Fin k) from le_of_lt hyT)
    have hsplit1 : ∑ x ∈ S' \ T, sortDesc v x + ∑ x ∈ S' ∩ T, sortDesc v x =
        ∑ x ∈ S', sortDesc v x := by
      have he : S' \ T = S' \ (S' ∩ T) := by ext x; simp
      rw [he, Finset.sum_sdiff Finset.inter_subset_left]
    have hsplit2 : ∑ x ∈ T \ S', sortDesc v x + ∑ x ∈ T ∩ S', sortDesc v x =
        ∑ x ∈ T, sortDesc v x := by
      have he : T \ S' = T \ (T ∩ S') := by ext x; simp
      rw [he, Finset.sum_sdiff Finset.inter_subset_left]
    rw [Finset.inter_comm T S'] at hsplit2
    have hcard_eq : ((S' \ T).card : ℝ) = ((T \ S').card : ℝ) := by exact_mod_cast hcard_sdiff
    rw [hcard_eq] at hle1
    linarith

lemma prefixSum_le_prefixSum_sortDesc {k : ℕ} (v : Fin k → ℝ) {p : ℕ} (hp : p ≤ k) :
    prefixSum v p ≤ prefixSum (sortDesc v) p := by
  let S : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => (j : ℕ) < p)
  have h := sum_le_prefixSum_sortDesc v hp S (card_filter_lt_fin k p hp)
  simpa [prefixSum, S, Finset.sum_filter] using h

lemma exists_finset_prefixSum_sortDesc {k : ℕ} (v : Fin k → ℝ) {p : ℕ} (hp : p ≤ k) :
    ∃ S : Finset (Fin k), S.card = p ∧ prefixSum (sortDesc v) p = ∑ j ∈ S, v j := by
  let σ : Equiv.Perm (Fin k) := Tuple.sort (OrderDual.toDual ∘ v)
  let T : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => (j : ℕ) < p)
  refine ⟨T.map σ.toEmbedding, ?_, ?_⟩
  · simp [T, card_filter_lt_fin k p hp]
  · simp only [prefixSum, Finset.sum_map, Equiv.coe_toEmbedding, T, Finset.sum_filter,
      sortDesc, Function.comp_apply, σ]

lemma exists_finset_prefixSum_sortDesc_padZeros {k m : ℕ} (a : Fin m → ℝ) {p : ℕ}
    (hp : p ≤ k) :
    ∃ S : Finset (Fin m), S.card ≤ p ∧
      prefixSum (sortDesc (padZeros k a)) p = ∑ j ∈ S, a j := by
  obtain ⟨S, hSc, hSsum⟩ := exists_finset_prefixSum_sortDesc (padZeros k a) hp
  let Sf : Finset (Fin k) := S.filter (fun j : Fin k => (j : ℕ) < m)
  let emb : {x : Fin k // x ∈ Sf} → Fin m := fun x =>
    ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
  let S0 : Finset (Fin m) := Sf.attach.image emb
  have hinj : Function.Injective emb := by
    intro x y hxy
    have hv : x.1.1 = y.1.1 := congrArg (fun z : Fin m => z.1) hxy
    exact Subtype.ext (Fin.ext hv)
  refine ⟨S0, ?_, ?_⟩
  · calc S0.card = Sf.card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
      _ ≤ S.card := Finset.card_filter_le _ _
      _ = p := hSc
  · rw [hSsum, Finset.sum_image (fun x _ y _ h => hinj h)]
    have h1 : ∑ j ∈ S, padZeros k a j = ∑ j ∈ Sf, padZeros k a j := by
      simp only [Sf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : (j : ℕ) < m <;> simp [padZeros, hj]
    rw [h1, ← Finset.sum_attach Sf]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : (x.1 : ℕ) < m := (Finset.mem_filter.mp x.2).2
    simp [padZeros, emb, hx]

lemma majorizes_of_subset_sum_le {n m : ℕ} (b : Fin n → ℝ) (a : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hsum : ∑ i, a i = ∑ j, b j)
    (hsub : ∀ p : ℕ, 1 ≤ p → p ≤ max m n →
      ∀ S : Finset (Fin m), S.card ≤ p →
        ∑ j ∈ S, a j ≤ prefixSum (padZeros (max m n) b) p) :
    Majorizes b a := by
  refine ⟨ha, hb, hsum, ?_⟩
  dsimp only
  intro p hp1 hpk
  obtain ⟨S, hSc, hSeq⟩ := exists_finset_prefixSum_sortDesc_padZeros a hpk
  calc prefixSum (sortDesc (padZeros (max m n) a)) p
      = ∑ j ∈ S, a j := hSeq
    _ ≤ prefixSum (padZeros (max m n) b) p := hsub p hp1 hpk S hSc
    _ ≤ prefixSum (sortDesc (padZeros (max m n) b)) p :=
        prefixSum_le_prefixSum_sortDesc (padZeros (max m n) b) hpk

lemma exists_equiv_of_list_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[e i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | cons x _ ih =>
    rcases ih with ⟨e, he⟩
    let e' : Fin (_ + 1) ≃ Fin (_ + 1) :=
      { toFun := Fin.cases 0 (fun j => (e j).succ)
        invFun := Fin.cases 0 (fun j => (e.symm j).succ)
        left_inv := fun i => Fin.cases (by simp) (fun j => by simp) i
        right_inv := fun i => Fin.cases (by simp) (fun j => by simp) i }
    refine ⟨e', fun i => ?_⟩
    refine Fin.cases (by simp [e']) (fun j => ?_) i
    simpa [e'] using he j
  | swap x y l =>
    let e : Fin (l.length + 2) ≃ Fin (l.length + 2) := Equiv.swap 0 1
    refine ⟨e, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · change (y :: x :: l)[(0 : Fin (l.length + 2))] = (x :: y :: l)[e 0]
      simp [e]
    · change (y :: x :: l)[(1 : Fin (l.length + 2))] = (x :: y :: l)[e 1]
      simp [e]
    · have h0 : k.succ.succ ≠ (0 : Fin (l.length + 2)) := Fin.succ_ne_zero _
      have h1 : k.succ.succ ≠ (1 : Fin (l.length + 2)) := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      change (y :: x :: l)[k.succ.succ] = (x :: y :: l)[e k.succ.succ]
      simp [e, Equiv.swap_apply_of_ne_of_ne h0 h1]
  | trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨e1, he1⟩
    rcases ih2 with ⟨e2, he2⟩
    exact ⟨e1.trans e2, fun i => (he1 i).trans (he2 (e1 i))⟩

lemma exists_perm_of_ofFn_perm {α : Type*} {m : ℕ} {a a' : Fin m → α}
    (h : (List.ofFn a).Perm (List.ofFn a')) :
    ∃ σ : Equiv.Perm (Fin m), a = a' ∘ σ := by
  obtain ⟨e, he⟩ := exists_equiv_of_list_perm h
  let c1 : Fin m ≃ Fin (List.ofFn a).length := finCongr (List.length_ofFn).symm
  let c2 : Fin (List.ofFn a').length ≃ Fin m := finCongr List.length_ofFn
  refine ⟨(c1.trans e).trans c2, ?_⟩
  funext i
  have hi := he (c1 i)
  simpa [c1, c2] using hi

lemma majorizes_of_comp_perm {n m : ℕ} {b : Fin n → ℝ} {a' : Fin m → ℝ}
    (σ : Equiv.Perm (Fin m)) (hmaj : Majorizes b a') :
    Majorizes b (a' ∘ σ) := by
  rcases hmaj with ⟨ha', hb, hsum, hpref⟩
  refine ⟨fun i => ha' (σ i), hb, ?_, ?_⟩
  · simpa [Function.comp_apply] using (Equiv.sum_comp σ a').trans hsum
  · dsimp only at hpref ⊢
    intro p hp1 hpk
    let k := max m n
    have hmk : m ≤ k := le_max_left m n
    let τ : Equiv.Perm (Fin k) :=
      { toFun := fun j => if hj : (j : ℕ) < m then ⟨(σ ⟨j.1, hj⟩).1, lt_of_lt_of_le (σ _).2 hmk⟩ else j
        invFun := fun j => if hj : (j : ℕ) < m then ⟨(σ.symm ⟨j.1, hj⟩).1, lt_of_lt_of_le (σ.symm _).2 hmk⟩ else j
        left_inv := fun j => by
          by_cases hj : (j : ℕ) < m
          · simp [hj, (σ ⟨j.1, hj⟩).2]
          · simp [hj]
        right_inv := fun j => by
          by_cases hj : (j : ℕ) < m
          · simp [hj, (σ.symm ⟨j.1, hj⟩).2]
          · simp [hj] }
    have hpad : padZeros k (a' ∘ σ) = padZeros k a' ∘ τ := by
      funext j
      by_cases hj : (j : ℕ) < m
      · simp [padZeros, τ, hj, (σ ⟨j.1, hj⟩).2]
      · simp [padZeros, τ, hj]
    obtain ⟨S, hSc, hSeq⟩ := exists_finset_prefixSum_sortDesc (padZeros k (a' ∘ σ)) hpk
    have hle : ∑ j ∈ S, padZeros k (a' ∘ σ) j ≤ prefixSum (sortDesc (padZeros k a')) p := by
      rw [hpad]
      have hmap : ∑ j ∈ S, (padZeros k a' ∘ τ) j = ∑ j ∈ S.map τ.toEmbedding, padZeros k a' j := by
        simp [Finset.sum_map]
      rw [hmap]
      exact sum_le_prefixSum_sortDesc (padZeros k a') hpk (S.map τ.toEmbedding) (by simp [hSc])
    exact (hSeq.trans_le hle).trans (hpref p hp1 hpk)

lemma majorizes_rivalList_of_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {b : Fin n → ℝ} {d : ι → ℝ} {i : ι}
    (h : ∀ {m : ℕ} (e : Fin m ≃ {j : ι // j ≠ i}),
      Majorizes b (fun j : Fin m => d (e j).1))
    {m : ℕ} (a : Fin m → ℝ) (ha : (List.ofFn a : Multiset ℝ) = rivalList d i) :
    Majorizes b a := by
  have hcard : m = Fintype.card {j : ι // j ≠ i} := by
    have h1 := congrArg Multiset.card ha
    simp only [Multiset.coe_card, List.length_ofFn, rivalList, Multiset.card_map,
      Finset.card_val, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h1
    have huniq : Fintype.card {x : ι // x = i} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨i, rfl⟩, fun x => Subtype.ext x.2⟩
    rw [h1, Fintype.card_subtype_compl, huniq]
  let e : Fin m ≃ {j : ι // j ≠ i} := (finCongr hcard).trans (Fintype.equivFin _).symm
  let a' : Fin m → ℝ := fun j => d (e j).1
  have ha' : (List.ofFn a' : Multiset ℝ) = rivalList d i := by
    have hfin : (List.finRange m : Multiset (Fin m)) = (Finset.univ : Finset (Fin m)).val := by
      have hs : (⟨(List.finRange m : Multiset (Fin m)), List.nodup_finRange m⟩ : Finset (Fin m)) =
          Finset.univ := by
        ext x; simp
      exact congrArg Finset.val hs
    have h2 : (Finset.univ : Finset (Fin m)).val.map (fun j => (e j).1) =
        ((Finset.univ : Finset ι).erase i).val := by
      have hset : (Finset.univ : Finset (Fin m)).map
          ⟨fun j => (e j).1, fun x y hxy => e.injective (Subtype.ext hxy)⟩ =
          (Finset.univ : Finset ι).erase i := by
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
          Finset.mem_erase, and_true]
        constructor
        · rintro ⟨j, rfl⟩; exact (e j).2
        · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
      simpa [Finset.map_val] using congrArg Finset.val hset
    calc (List.ofFn a' : Multiset ℝ)
        = (Finset.univ : Finset (Fin m)).val.map a' := by
            rw [List.ofFn_eq_map, ← Multiset.map_coe, hfin]
      _ = ((Finset.univ : Finset (Fin m)).val.map (fun j => (e j).1)).map d := by
            simp [Function.comp_def, a']
      _ = ((Finset.univ : Finset ι).erase i).val.map d := by rw [h2]
      _ = rivalList d i := rfl
  have hperm : (List.ofFn a).Perm (List.ofFn a') :=
    Multiset.coe_eq_coe.mp (ha.trans ha'.symm)
  obtain ⟨σ, rfl⟩ := exists_perm_of_ofFn_perm hperm
  exact majorizes_of_comp_perm σ (h e)

lemma list_range_map_sum (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

end UL.Proof_prop_6_1_RaceP
