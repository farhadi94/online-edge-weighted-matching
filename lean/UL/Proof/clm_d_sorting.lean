import UL.Stmt.clm_d_sorting
import UL.Stmt.clm_d_frozen_price
import UL.Stmt.lem_7_2
set_option autoImplicit false

namespace UL

section Helpers

open Set ClmDSorting

/-- Sorting an arbitrary feasible `d ∈ Δ` into decreasing order preserves `[δ d_i, u_i(d)]`
feasibility for an antitone target `p` whenever `u` is coordinatewise monotone and
permutation-equivariant. -/
private lemma sort_feasible_of_antitone
    {n : ℕ} {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (u : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (hu_mono : ∀ d ∈ stdSimplex ℝ (Fin (n + 1)), ∀ a b : Fin (n + 1), d a ≤ d b → u d a ≤ u d b)
    (hu_perm : ∀ d ∈ stdSimplex ℝ (Fin (n + 1)), ∀ σ : Equiv.Perm (Fin (n + 1)),
      ∀ i : Fin (n + 1), u (d ∘ σ) i = u d (σ i))
    {p : Fin (n + 1) → ℝ} (hp_anti : Antitone p)
    {d : Fin (n + 1) → ℝ} (hd : d ∈ stdSimplex ℝ (Fin (n + 1)))
    (hfeas : ∀ i : Fin (n + 1), δ * d i ≤ p i ∧ p i ≤ u d i) :
    ∃ d' ∈ stdSimplex ℝ (Fin (n + 1)), Antitone d' ∧
      ∀ i : Fin (n + 1), δ * d' i ≤ p i ∧ p i ≤ u d' i := by
  let σ : Equiv.Perm (Fin (n + 1)) := Tuple.sort (OrderDual.toDual ∘ d)
  have hd'_anti : Antitone (d ∘ σ) := fun i j hij =>
    Tuple.monotone_sort (OrderDual.toDual ∘ d) hij
  have hd'_mem : (d ∘ σ) ∈ stdSimplex ℝ (Fin (n + 1)) := by
    refine ⟨fun i => hd.1 (σ i), ?_⟩
    simpa [Function.comp] using (Equiv.sum_comp σ d).trans hd.2
  refine ⟨d ∘ σ, hd'_mem, hd'_anti, fun i => ?_⟩
  constructor
  · have hcard : Fintype.card (Fin (n + 1)) <
        ((Finset.Iic i).image σ).card + (Finset.Ici i).card := by
      rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iic, Fin.card_Ici,
        Fintype.card_fin]
      omega
    obtain ⟨j, hj⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
      (Finset.subset_univ _) (Finset.subset_univ _) hcard
    rw [Finset.mem_inter, Finset.mem_image] at hj
    rcases hj with ⟨⟨k, hk, hkj⟩, hij⟩
    have hdk : d (σ i) ≤ d j := hkj ▸ hd'_anti (Finset.mem_Iic.mp hk)
    calc
      δ * (d ∘ σ) i ≤ δ * d j := mul_le_mul_of_nonneg_left hdk hδ₀
      _ ≤ p j := (hfeas j).1
      _ ≤ p i := hp_anti (Finset.mem_Ici.mp hij)
  · have hcard : Fintype.card (Fin (n + 1)) <
        ((Finset.Ici i).image σ).card + (Finset.Iic i).card := by
      rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Ici, Fin.card_Iic,
        Fintype.card_fin]
      omega
    obtain ⟨j, hj⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
      (Finset.subset_univ _) (Finset.subset_univ _) hcard
    rw [Finset.mem_inter, Finset.mem_image] at hj
    rcases hj with ⟨⟨k, hk, hkj⟩, hji⟩
    have hdj : d j ≤ d (σ i) := hkj ▸ hd'_anti (Finset.mem_Ici.mp hk)
    calc
      p i ≤ p j := hp_anti (Finset.mem_Iic.mp hji)
      _ ≤ u d j := (hfeas j).2
      _ ≤ u d (σ i) := hu_mono d hd j (σ i) hdj
      _ = u (d ∘ σ) i := (hu_perm d hd σ i).symm

/-- Any curve of the form `t ↦ max (δ * t) (t + l₁ * ((t - h₁)_+ - u₁ * t) + l₂ * ((t - h₂)_+ - u₂ * t))`
with `0 ≤ l₁, l₂` and `0 ≤ h₁, h₂` is strictly increasing on `[0, ∞)`. -/
private lemma strictMonoOn_movingPriceEval_of_nonneg
    {l₁ l₂ h₁ h₂ u₁ u₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) :
    StrictMonoOn
      (fun t : ℝ => movingPriceEval (l₁, l₂) (movingPriceD h₁ h₂ u₁ u₂ t) t)
      (Set.Ici 0) := by
  let f : ℝ → ℝ := fun t =>
    t + (l₁ * (max (t - h₁) 0 - t * u₁) + l₂ * (max (t - h₂) 0 - t * u₂))
  have hf_eq : f = fun t =>
      (1 - l₁ * u₁ - l₂ * u₂) * t + l₁ * max (t - h₁) 0 + l₂ * max (t - h₂) 0 := by
    ext t; ring
  have hf_conv : ConvexOn ℝ (Set.Ici 0) f := by
    rw [hf_eq]
    have hlin : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => (1 - l₁ * u₁ - l₂ * u₂) * t) :=
      ((1 - l₁ * u₁ - l₂ * u₂) • LinearMap.id (R := ℝ) (M := ℝ)).convexOn (convex_Ici 0)
    have hm1 : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => max (t - h₁) 0) :=
      ((convexOn_id (convex_Ici (0 : ℝ))).sub (concaveOn_const h₁ (convex_Ici 0))).sup
        (convexOn_const 0 (convex_Ici 0))
    have hm2 : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ => max (t - h₂) 0) :=
      ((convexOn_id (convex_Ici (0 : ℝ))).sub (concaveOn_const h₂ (convex_Ici 0))).sup
        (convexOn_const 0 (convex_Ici 0))
    exact (hlin.add (hm1.smul hl₁)).add (hm2.smul hl₂)
  have hf0 : f 0 = 0 := by
    have h1 : max (-h₁) 0 = 0 := max_eq_right (neg_nonpos.mpr hh₁)
    have h2 : max (-h₂) 0 = 0 := max_eq_right (neg_nonpos.mpr hh₂)
    simp [f, h1, h2]
  have hdelta_pos : (0 : ℝ) < (frozenDelta : ℝ) := by norm_num [frozenDelta]
  intro t₁ ht₁ t₂ ht₂ hlt
  change max ((frozenDelta : ℝ) * t₁) (f t₁) < max ((frozenDelta : ℝ) * t₂) (f t₂)
  rcases le_or_gt (f t₁) ((frozenDelta : ℝ) * t₁) with hle | hgt
  · rw [max_eq_left hle]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt hdelta_pos) (le_max_left _ _)
  · rw [max_eq_right hgt.le]
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁ (by
      rintro rfl
      rw [hf0, mul_zero] at hgt
      exact lt_irrefl 0 hgt)
    have hslope := hf_conv.slope_mono_adjacent (Set.left_mem_Ici (a := (0 : ℝ))) ht₂ ht₁_pos hlt
    rw [hf0, sub_zero, sub_zero] at hslope
    have h1 : (frozenDelta : ℝ) < f t₁ / t₁ := (lt_div_iff₀ ht₁_pos).mpr (by simpa [mul_comm] using hgt)
    have h2 : (frozenDelta : ℝ) < (f t₂ - f t₁) / (t₂ - t₁) := h1.trans_le hslope
    have hpos : 0 < (f t₂ - f t₁) / (t₂ - t₁) := hdelta_pos.trans h2
    have hlt_f : f t₁ < f t₂ := sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hpos)
    exact lt_of_lt_of_le hlt_f (le_max_right _ _)

private lemma regionRule_curve_mono {r : RegionRule} (hr : r.Valid) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : r.curve x ≤ r.curve y := by
  cases r with
  | fixed fb =>
    rcases hr with ⟨hh, _, _, _, _, _, _, _, _, hα, hβ⟩
    exact (strictMonoOn_movingPriceEval_of_nonneg (by exact_mod_cast hα) (by exact_mod_cast hβ)
      (by exact_mod_cast hh.le)
      (by linarith [show (0 : ℝ) ≤ (fb.H_minus : ℝ) from by exact_mod_cast (hh.le.trans ‹_›)])).monotoneOn
      hx (hx.trans hxy) hxy
  | moving mb =>
    have hl1 : 0 ≤ (frozenLPlus mb.L.toReal.eval mb.box).1 := le_max_right _ _
    have hl2 : 0 ≤ (frozenLPlus mb.L.toReal.eval mb.box).2 := le_max_right _ _
    have hh2 : (0 : ℝ) ≤ (mb.box.H0 : ℝ) := by
      dsimp [FrozenGridBox.H0, frozenMinH, frozenGridSpacing]
      positivity
    have hg : (0 : ℝ) ≤ (mb.fam.triple.g : ℝ) := by
      cases mb.fam <;> norm_num [FrozenFamily.triple]
    exact (strictMonoOn_movingPriceEval_of_nonneg hl1 hl2 (mul_nonneg hg hh2) hh2).monotoneOn
      hx (hx.trans hxy) hxy

private lemma offeredUpperEnds_finite {n : ℕ} (rules : List RegionRule)
    (d : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (offeredUpperEnds rules d i).Finite := by
  have hsub : offeredUpperEnds rules d i ⊆
      insert (dominantUpperEnd d i) ((fun r : RegionRule => r.curve (d i)) '' {r | r ∈ rules}) := by
    intro y hy
    rcases hy with ⟨_, rfl⟩ | ⟨r, hr, _, rfl⟩
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨r, hr, rfl⟩
  exact ((rules.finite_toSet.image _).insert _).subset hsub

private lemma offeredUpperEnds_nonempty {n : ℕ} {rules : List RegionRule}
    (hrules : ValidRegionCollection rules) {d : Fin (n + 1) → ℝ}
    (hd : d ∈ stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    (offeredUpperEnds rules d i).Nonempty := by
  by_cases hdom : ∃ j, capM ≤ d j
  · exact ⟨dominantUpperEnd d i, Or.inl ⟨hdom, rfl⟩⟩
  · push_neg at hdom
    obtain ⟨r, hr, hr_app⟩ := hrules.2.1 n d hd (fun j => (hdom j).le)
    exact ⟨r.curve (d i), Or.inr ⟨r, hr, hr_app, rfl⟩⟩

private lemma le_upperEnd_iff {n : ℕ} {rules : List RegionRule}
    (hrules : ValidRegionCollection rules) {d : Fin (n + 1) → ℝ}
    (hd : d ∈ stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) (y : ℝ) :
    y ≤ upperEnd rules d i ↔
      ((∃ j, capM ≤ d j) ∧ ((capM ≤ d i ∧ y ≤ 1) ∨ y ≤ delta * d i)) ∨
      (∃ r ∈ rules, r.applies d ∧ y ≤ r.curve (d i)) := by
  have hfin := offeredUpperEnds_finite rules d i
  have hne := offeredUpperEnds_nonempty hrules hd i
  have hex : ∃ z ∈ offeredUpperEnds rules d i, z = upperEnd rules d i := by
    obtain ⟨z, hz_mem, hz_max⟩ := Finset.exists_mem_eq_sup' (hfin.toFinset_nonempty.mpr hne) id
    have hz_in : z ∈ offeredUpperEnds rules d i := hfin.mem_toFinset.mp hz_mem
    have hsup : upperEnd rules d i = z := by
      refine le_antisymm ?_ (le_csSup hfin.bddAbove hz_in)
      refine csSup_le hne fun w hw => ?_
      calc
        w ≤ hfin.toFinset.sup' (hfin.toFinset_nonempty.mpr hne) id :=
          Finset.le_sup' id (hfin.mem_toFinset.mpr hw)
        _ = z := hz_max
    exact ⟨z, hz_in, hsup.symm⟩
  have hle_dom : ∀ z, z ≤ dominantUpperEnd d i ↔ (capM ≤ d i ∧ z ≤ 1) ∨ z ≤ delta * d i := by
    intro z
    have hdi1 : d i ≤ 1 := (mem_Icc_of_mem_stdSimplex hd i).2
    have hdelta1 : delta ≤ 1 := by norm_num [delta, frozenDelta]
    by_cases hci : capM ≤ d i
    · simp only [dominantUpperEnd, if_pos hci, hci, true_and]
      constructor
      · intro hz; exact Or.inl hz
      · rintro (hz | hz)
        · exact hz
        · exact hz.trans ((mul_le_of_le_one_left (hd.1 i) hdelta1).trans hdi1)
    · simp only [dominantUpperEnd, if_neg hci, hci, false_and, false_or]
      rfl
  constructor
  · intro hy
    obtain ⟨z, hz_mem, hz_eq⟩ := hex
    rw [← hz_eq] at hy
    rcases hz_mem with ⟨hdom, rfl⟩ | ⟨r, hr, hr_app, rfl⟩
    · exact Or.inl ⟨hdom, (hle_dom y).mp hy⟩
    · exact Or.inr ⟨r, hr, hr_app, hy⟩
  · rintro (⟨hdom, hy⟩ | ⟨r, hr, hr_app, hy⟩)
    · exact ((hle_dom y).mpr hy).trans (le_csSup hfin.bddAbove (Or.inl ⟨hdom, rfl⟩))
    · exact hy.trans (le_csSup hfin.bddAbove (Or.inr ⟨r, hr, hr_app, rfl⟩))

private lemma isClosed_fixedBox_applies {n : ℕ} (fb : FixedBoxRegion) :
    IsClosed {d : Fin (n + 1) → ℝ | fb.applies d} := by
  have hex_cont : ∀ c : ℝ, Continuous (fun d : Fin (n + 1) → ℝ => excess d c) := fun c =>
    continuous_finset_sum _ fun j _ => ((continuous_apply j).sub continuous_const).max continuous_const
  have hcap : IsClosed {d : Fin (n + 1) → ℝ | ∀ i, d i ≤ capM} := by
    have : {d : Fin (n + 1) → ℝ | ∀ i, d i ≤ capM} = ⋂ i, {d : Fin (n + 1) → ℝ | d i ≤ capM} := by
      ext d; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const
  have heq : {d : Fin (n + 1) → ℝ | fb.applies d} =
      {d | ∀ i, d i ≤ capM} ∩
      ({d | (fb.l : ℝ) ≤ excess d (fb.h : ℝ)} ∩
      ({d | excess d (fb.h : ℝ) ≤ (fb.U : ℝ)} ∩
      ({d | excess d (fb.H : ℝ) ≤ (fb.V : ℝ)} ∩
       {d | 0 < fb.β → (fb.m : ℝ) ≤ excess d (fb.H_minus : ℝ)}))) := by
    ext d; simp [FixedBoxRegion.applies]
  rw [heq]
  refine hcap.inter ((isClosed_le continuous_const (hex_cont _)).inter
    ((isClosed_le (hex_cont _) continuous_const).inter
    ((isClosed_le (hex_cont _) continuous_const).inter ?_)))
  by_cases hb : 0 < fb.β
  · have : {d : Fin (n + 1) → ℝ | 0 < fb.β → (fb.m : ℝ) ≤ excess d (fb.H_minus : ℝ)} =
        {d | (fb.m : ℝ) ≤ excess d (fb.H_minus : ℝ)} := by ext d; simp [hb]
    rw [this]
    exact isClosed_le continuous_const (hex_cont _)
  · have : {d : Fin (n + 1) → ℝ | 0 < fb.β → (fb.m : ℝ) ≤ excess d (fb.H_minus : ℝ)} =
        Set.univ := by ext d; simp [hb]
    rw [this]
    exact isClosed_univ

private lemma isClosed_movingBox_applies {n : ℕ} (mb : MovingBoxRegion) :
    IsClosed {d : Fin (n + 1) → ℝ | mb.applies d} := by
  let tr := mb.fam.triple
  let K : Set ℝ := Set.Icc (mb.box.H0 : ℝ) (mb.box.H1 : ℝ)
  have hK_cpt : IsCompact K := isCompact_Icc
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  have hH0_pos : (0 : ℝ) < (mb.box.H0 : ℝ) := by
    dsimp [FrozenGridBox.H0, frozenMinH, frozenGridSpacing]
    positivity
  have hex_gH : Continuous (fun z : (Fin (n + 1) → ℝ) × K => excess z.1 ((tr.g : ℝ) * z.2.1)) :=
    continuous_finset_sum _ fun j _ =>
      (((continuous_apply j).comp continuous_fst).sub
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).max continuous_const
  have hex_H : Continuous (fun z : (Fin (n + 1) → ℝ) × K => excess z.1 z.2.1) :=
    continuous_finset_sum _ fun j _ =>
      (((continuous_apply j).comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).max continuous_const
  have hH : Continuous (fun z : (Fin (n + 1) → ℝ) × K => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  let S : Set ((Fin (n + 1) → ℝ) × K) :=
    {z | excess z.1 z.2.1 + (tr.ν : ℝ) * excess z.1 ((tr.g : ℝ) * z.2.1) = (tr.wbar : ℝ)} ∩
    ({z | (mb.box.U0 : ℝ) ≤ excess z.1 ((tr.g : ℝ) * z.2.1)} ∩
    ({z | excess z.1 ((tr.g : ℝ) * z.2.1) ≤ (mb.box.U1 : ℝ)} ∩
    ({z | (mb.a0 : ℝ) * ((tr.g : ℝ) * z.2.1) ≤ 1 - excess z.1 ((tr.g : ℝ) * z.2.1)} ∩
    ({z | 1 - excess z.1 ((tr.g : ℝ) * z.2.1) ≤ (mb.a1 : ℝ) * ((tr.g : ℝ) * z.2.1)} ∩
    ({z | (mb.b0 : ℝ) * ((1 - (tr.g : ℝ)) * z.2.1) ≤
        excess z.1 ((tr.g : ℝ) * z.2.1) - excess z.1 z.2.1} ∩
    ({z | excess z.1 ((tr.g : ℝ) * z.2.1) - excess z.1 z.2.1 ≤
        (mb.b1 : ℝ) * ((1 - (tr.g : ℝ)) * z.2.1)} ∩
     {z | mb.b0 < 2 → ∀ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ → min (z.1 j₁) (z.1 j₂) ≤ z.2.1}))))))
  have hS_closed : IsClosed S := by
    refine IsClosed.inter (isClosed_eq (hex_H.add (continuous_const.mul hex_gH)) continuous_const) ?_
    refine IsClosed.inter (isClosed_le continuous_const hex_gH) ?_
    refine IsClosed.inter (isClosed_le hex_gH continuous_const) ?_
    refine IsClosed.inter (isClosed_le (continuous_const.mul (continuous_const.mul hH))
      (continuous_const.sub hex_gH)) ?_
    refine IsClosed.inter (isClosed_le (continuous_const.sub hex_gH)
      (continuous_const.mul (continuous_const.mul hH))) ?_
    refine IsClosed.inter (isClosed_le (continuous_const.mul (continuous_const.mul hH))
      (hex_gH.sub hex_H)) ?_
    refine IsClosed.inter (isClosed_le (hex_gH.sub hex_H)
      (continuous_const.mul (continuous_const.mul hH))) ?_
    by_cases hb2 : mb.b0 < 2
    · have h2eq :
          {z : (Fin (n + 1) → ℝ) × K |
            mb.b0 < 2 → ∀ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ → min (z.1 j₁) (z.1 j₂) ≤ z.2.1} =
          ⋂ j₁ : Fin (n + 1), ⋂ j₂ : Fin (n + 1), ⋂ _ : j₁ ≠ j₂,
            {z : (Fin (n + 1) → ℝ) × K | min (z.1 j₁) (z.1 j₂) ≤ z.2.1} := by
        ext z; simp [hb2]
      rw [h2eq]
      refine isClosed_iInter fun j₁ => isClosed_iInter fun j₂ => isClosed_iInter fun _ => ?_
      exact isClosed_le
        (((continuous_apply j₁).comp continuous_fst).min ((continuous_apply j₂).comp continuous_fst))
        hH
    · have h2eq :
          {z : (Fin (n + 1) → ℝ) × K |
            mb.b0 < 2 → ∀ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ → min (z.1 j₁) (z.1 j₂) ≤ z.2.1} =
          Set.univ := by
        ext z; simp [hb2]
      rw [h2eq]
      exact isClosed_univ
  have hproj_closed : IsClosed (Prod.fst '' S) :=
    isClosedMap_fst_of_compactSpace S hS_closed
  have heq : {d : Fin (n + 1) → ℝ | mb.applies d} =
      {d | ∀ i, d i ≤ capM} ∩ (Prod.fst '' S) := by
    ext d
    simp only [mem_setOf_eq, mem_inter_iff, mem_image]
    constructor
    · rintro ⟨hcap, H, U, V, _, rfl, rfl, hW, hmem, ha0, ha1, hb0, hb1, h2⟩
      refine ⟨hcap, (d, ⟨H, hmem.1, hmem.2.1⟩), ?_, rfl⟩
      refine ⟨hW, hmem.2.2.1, hmem.2.2.2, ha0, ha1, hb0, hb1, fun hb_lt j₁ j₂ hne => ?_⟩
      rw [min_le_iff]
      by_cases hlt : H < d j₁
      · exact Or.inr (h2 hb_lt j₁ j₂ hne hlt)
      · exact Or.inl (le_of_not_gt hlt)
    · rintro ⟨hcap, ⟨d', H, hH_mem⟩, ⟨hW, hU0, hU1, ha0, ha1, hb0, hb1, h2⟩, rfl⟩
      refine ⟨hcap, H, excess d' ((tr.g : ℝ) * H), excess d' H,
        lt_of_lt_of_le hH0_pos hH_mem.1, rfl, rfl, hW, ⟨hH_mem.1, hH_mem.2, hU0, hU1⟩,
        ha0, ha1, hb0, hb1, fun hb_lt j₁ j₂ hne hgt => ?_⟩
      have hm := h2 hb_lt j₁ j₂ hne
      rw [min_le_iff] at hm
      exact hm.resolve_left (not_le_of_gt hgt)
  have hcap : IsClosed {d : Fin (n + 1) → ℝ | ∀ i, d i ≤ capM} := by
    have : {d : Fin (n + 1) → ℝ | ∀ i, d i ≤ capM} = ⋂ i, {d : Fin (n + 1) → ℝ | d i ≤ capM} := by
      ext d; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const
  rw [heq]
  exact hcap.inter hproj_closed

private lemma regionRule_continuous_curve (r : RegionRule) : Continuous r.curve := by
  cases r with
  | fixed fb =>
    change Continuous (fun t : ℝ =>
      max ((frozenDelta : ℝ) * t)
        (t + ((fb.α : ℝ) * (max (t - (fb.h : ℝ)) 0 - t * (fb.l : ℝ)) +
          (fb.β : ℝ) * (max (t - (fb.H_minus : ℝ)) 0 - t * (fb.m : ℝ)))))
    fun_prop
  | moving mb =>
    change Continuous (fun t : ℝ =>
      max ((frozenDelta : ℝ) * t)
        (t + ((frozenLPlus mb.L.toReal.eval mb.box).1 *
            (max (t - (mb.fam.triple.g : ℝ) * (mb.box.H0 : ℝ)) 0 - t * (mb.box.U0 : ℝ)) +
          (frozenLPlus mb.L.toReal.eval mb.box).2 *
            (max (t - (mb.box.H0 : ℝ)) 0 -
              t * ((mb.fam.triple.wbar : ℝ) - (mb.fam.triple.ν : ℝ) * (mb.box.U1 : ℝ))))))
    fun_prop

private lemma S_clm_d_sorting_part2
    (hpart1 : ∀ (n : ℕ) (δ M : ℝ),
      0 ≤ δ → δ ≤ 1 → 0 < M →
      ∀ (u : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
        (∀ d ∈ stdSimplex ℝ (Fin (n + 1)), ∀ i, δ * d i ≤ u d i) →
        (∀ d ∈ stdSimplex ℝ (Fin (n + 1)), ∀ i, M * u d i ≤ d i) →
        (∀ d ∈ stdSimplex ℝ (Fin (n + 1)), 1 ≤ ∑ i, u d i) →
        IsClosed {r : stdSimplex ℝ (Fin (n + 1)) × stdSimplex ℝ (Fin (n + 1)) |
          ∀ i, δ * (r.1 : Fin (n + 1) → ℝ) i ≤ (r.2 : Fin (n + 1) → ℝ) i ∧
            (r.2 : Fin (n + 1) → ℝ) i ≤ u (r.1 : Fin (n + 1) → ℝ) i} →
        (∀ d ∈ stdSimplex ℝ (Fin (n + 1)), ∀ a b : Fin (n + 1), d a ≤ d b → u d a ≤ u d b) →
        (∀ d ∈ stdSimplex ℝ (Fin (n + 1)), ∀ σ : Equiv.Perm (Fin (n + 1)), ∀ i : Fin (n + 1),
          u (d ∘ σ) i = u d (σ i)) →
        ∀ p ∈ stdSimplex ℝ (Fin (n + 1)), Antitone p →
          ∃ d ∈ stdSimplex ℝ (Fin (n + 1)), Antitone d ∧
            ∀ i : Fin (n + 1), δ * d i ≤ p i ∧ p i ≤ u d i)
    (rules : List RegionRule) (hrules : ValidRegionCollection rules)
    (n : ℕ) (p : Fin (n + 1) → ℝ) (hp : p ∈ stdSimplex ℝ (Fin (n + 1))) (hp_anti : Antitone p) :
    ∃ d ∈ stdSimplex ℝ (Fin (n + 1)), Antitone d ∧
      ∀ i : Fin (n + 1), delta * d i ≤ p i ∧ p i ≤ upperEnd rules d i := by
  have hdelta₀ : 0 ≤ delta := by norm_num [delta, frozenDelta]
  have hdelta₁ : delta ≤ 1 := by norm_num [delta, frozenDelta]
  have hM_pos : 0 < capM := by norm_num [capM]
  refine hpart1 n delta capM hdelta₀ hdelta₁ hM_pos (upperEnd rules) ?_ ?_ ?_ ?_ ?_ ?_ p hp hp_anti
  · intro d hd i
    have hfin := offeredUpperEnds_finite rules d i
    by_cases hdom : ∃ j, capM ≤ d j
    · refine le_trans ?_ (le_csSup hfin.bddAbove (Or.inl ⟨hdom, rfl⟩))
      by_cases hci : capM ≤ d i
      · simp only [dominantUpperEnd, if_pos hci]
        exact (mul_le_of_le_one_left (hd.1 i) hdelta₁).trans (mem_Icc_of_mem_stdSimplex hd i).2
      · simp only [dominantUpperEnd, if_neg hci]
        exact le_rfl
    · push_neg at hdom
      obtain ⟨r, hr, hr_app⟩ := hrules.2.1 n d hd (fun j => (hdom j).le)
      exact ((hrules.2.2 n d hd r hr hr_app).1 i).1.trans
        (le_csSup hfin.bddAbove (Or.inr ⟨r, hr, hr_app, rfl⟩))
  · intro d hd i
    have hle_div : upperEnd rules d i ≤ d i / capM := by
      refine csSup_le (offeredUpperEnds_nonempty hrules hd i) ?_
      rintro y (⟨_, rfl⟩ | ⟨r, hr, hr_app, rfl⟩)
      · by_cases hci : capM ≤ d i
        · simp only [dominantUpperEnd, if_pos hci]
          exact (le_div_iff₀ hM_pos).mpr (by simpa using hci)
        · simp only [dominantUpperEnd, if_neg hci]
          have hmul : delta * capM ≤ 1 := by norm_num [delta, frozenDelta, capM]
          exact (le_div_iff₀ hM_pos).mpr (by nlinarith [hd.1 i])
      · exact ((hrules.2.2 n d hd r hr hr_app).1 i).2
    simpa [mul_comm] using (le_div_iff₀ hM_pos).mp hle_div
  · intro d hd
    have hfin : ∀ i, (offeredUpperEnds rules d i).Finite := offeredUpperEnds_finite rules d
    by_cases hdom : ∃ j, capM ≤ d j
    · rcases hdom with ⟨j, hj⟩
      have hdom_nonneg : ∀ i, 0 ≤ dominantUpperEnd d i := fun i => by
        by_cases hci : capM ≤ d i
        · simp [dominantUpperEnd, hci]
        · simp [dominantUpperEnd, hci]; positivity [hd.1 i]
      calc
        (1 : ℝ) = dominantUpperEnd d j := by simp [dominantUpperEnd, hj]
        _ ≤ ∑ i, dominantUpperEnd d i :=
          Finset.single_le_sum (fun i _ => hdom_nonneg i) (Finset.mem_univ j)
        _ ≤ ∑ i, upperEnd rules d i := Finset.sum_le_sum fun i _ =>
          le_csSup (hfin i).bddAbove (Or.inl ⟨⟨j, hj⟩, rfl⟩)
    · push_neg at hdom
      obtain ⟨r, hr, hr_app⟩ := hrules.2.1 n d hd (fun j => (hdom j).le)
      calc
        (1 : ℝ) ≤ ∑ i, r.curve (d i) := (hrules.2.2 n d hd r hr hr_app).2
        _ ≤ ∑ i, upperEnd rules d i := Finset.sum_le_sum fun i _ =>
          le_csSup (hfin i).bddAbove (Or.inr ⟨r, hr, hr_app, rfl⟩)
  · have hset :
        {r : stdSimplex ℝ (Fin (n + 1)) × stdSimplex ℝ (Fin (n + 1)) |
          ∀ i, delta * (r.1 : Fin (n + 1) → ℝ) i ≤ (r.2 : Fin (n + 1) → ℝ) i ∧
            (r.2 : Fin (n + 1) → ℝ) i ≤ upperEnd rules (r.1 : Fin (n + 1) → ℝ) i} =
        ⋂ i : Fin (n + 1),
          ({r : stdSimplex ℝ (Fin (n + 1)) × stdSimplex ℝ (Fin (n + 1)) |
              delta * (r.1 : Fin (n + 1) → ℝ) i ≤ (r.2 : Fin (n + 1) → ℝ) i} ∩
            ((⋃ j : Fin (n + 1),
              {r : stdSimplex ℝ (Fin (n + 1)) × stdSimplex ℝ (Fin (n + 1)) |
                capM ≤ (r.1 : Fin (n + 1) → ℝ) j} ∩
              ({r | capM ≤ (r.1 : Fin (n + 1) → ℝ) i ∧ (r.2 : Fin (n + 1) → ℝ) i ≤ 1} ∪
               {r | (r.2 : Fin (n + 1) → ℝ) i ≤ delta * (r.1 : Fin (n + 1) → ℝ) i})) ∪
             ⋃ r ∈ rules,
               {p : stdSimplex ℝ (Fin (n + 1)) × stdSimplex ℝ (Fin (n + 1)) |
                 r.applies (p.1 : Fin (n + 1) → ℝ) ∧
                 (p.2 : Fin (n + 1) → ℝ) i ≤ r.curve ((p.1 : Fin (n + 1) → ℝ) i)})) := by
      ext ⟨d, q⟩
      simp only [mem_setOf_eq, mem_iInter, mem_inter_iff, mem_union, mem_iUnion, exists_prop]
      refine forall_congr' fun i => and_congr_right fun _ => ?_
      rw [show (q i ≤ upperEnd rules (d : Fin (n + 1) → ℝ) i) ↔ _ from le_upperEnd_iff hrules d.2 i (q i)]
      constructor
      · rintro (⟨⟨j, hj⟩, hq⟩ | ⟨r, hr, hr_app, hq⟩)
        · exact Or.inl ⟨j, hj, hq⟩
        · exact Or.inr ⟨r, hr, hr_app, hq⟩
      · rintro (⟨j, hj, hq⟩ | ⟨r, hr, hr_app, hq⟩)
        · exact Or.inl ⟨⟨j, hj⟩, hq⟩
        · exact Or.inr ⟨r, hr, hr_app, hq⟩
    rw [hset]
    refine isClosed_iInter fun i => IsClosed.inter ?_ (IsClosed.union ?_ ?_)
    · exact isClosed_le
        (continuous_const.mul ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
    · refine isClosed_iUnion_of_finite fun j => IsClosed.inter ?_ (IsClosed.union ?_ ?_)
      · exact isClosed_le continuous_const ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst))
      · exact (isClosed_le continuous_const ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))).inter
          (isClosed_le ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)) continuous_const)
      · exact isClosed_le
          ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
          (continuous_const.mul ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))
    · refine rules.finite_toSet.isClosed_biUnion fun r _ => IsClosed.inter ?_ ?_
      · have hr_closed : IsClosed {d : Fin (n + 1) → ℝ | r.applies d} := by
          cases r with
          | fixed fb => exact isClosed_fixedBox_applies fb
          | moving mb => exact isClosed_movingBox_applies mb
        exact hr_closed.preimage (continuous_subtype_val.comp continuous_fst)
      · exact isClosed_le
          ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
          ((regionRule_continuous_curve r).comp
            ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))
  · intro d hd a b hab
    refine csSup_le (offeredUpperEnds_nonempty hrules hd a) ?_
    have hfin_b := offeredUpperEnds_finite rules d b
    rintro y (⟨hdom, rfl⟩ | ⟨r, hr, hr_app, rfl⟩)
    · refine le_trans ?_ (le_csSup hfin_b.bddAbove (Or.inl ⟨hdom, rfl⟩))
      by_cases ha : capM ≤ d a
      · have hb : capM ≤ d b := ha.trans hab
        simp [dominantUpperEnd, ha, hb]
      · by_cases hb : capM ≤ d b
        · simp only [dominantUpperEnd, if_neg ha, if_pos hb]
          exact (mul_le_of_le_one_left (hd.1 a) hdelta₁).trans (mem_Icc_of_mem_stdSimplex hd a).2
        · simp only [dominantUpperEnd, if_neg ha, if_neg hb]
          exact mul_le_mul_of_nonneg_left hab hdelta₀
    · exact (regionRule_curve_mono (hrules.1 r hr) (hd.1 a) hab).trans
        (le_csSup hfin_b.bddAbove (Or.inr ⟨r, hr, hr_app, rfl⟩))
  · intro d hd σ i
    have heq_set : offeredUpperEnds rules (d ∘ σ) i = offeredUpperEnds rules d (σ i) := by
      ext y
      simp only [offeredUpperEnds, mem_setOf_eq, Function.comp_apply]
      have hdom_iff : (∃ j, capM ≤ d (σ j)) ↔ (∃ j, capM ≤ d j) :=
        ⟨fun ⟨j, hj⟩ => ⟨σ j, hj⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
      have happ_iff : ∀ r : RegionRule, r.applies (d ∘ σ) ↔ r.applies d := fun r => by
        have hcap : (∀ j, d (σ j) ≤ capM) ↔ (∀ j, d j ≤ capM) :=
          ⟨fun h j => by simpa using h (σ.symm j), fun h j => h (σ j)⟩
        have hex_eq : ∀ c, excess (d ∘ σ) c = excess d c := fun c =>
          Equiv.sum_comp σ (fun x => max (d x - c) 0)
        cases r with
        | fixed fb =>
          simp only [RegionRule.applies, FixedBoxRegion.applies, Function.comp_apply, hcap, hex_eq]
        | moving mb =>
          simp only [RegionRule.applies, MovingBoxRegion.applies, Function.comp_apply, hcap, hex_eq]
          refine and_congr Iff.rfl (exists_congr fun H => exists_congr fun U => exists_congr fun V => ?_)
          have h2_iff : (∀ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ → H < d (σ j₁) → d (σ j₂) ≤ H) ↔
              (∀ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ → H < d j₁ → d j₂ ≤ H) := by
            constructor
            · intro h j₁ j₂ hne hgt
              simpa using h (σ.symm j₁) (σ.symm j₂) (σ.symm.injective.ne hne)
                (by simpa using hgt)
            · intro h j₁ j₂ hne hgt
              exact h (σ j₁) (σ j₂) (σ.injective.ne hne) hgt
          simp only [h2_iff]
      simp only [hdom_iff, dominantUpperEnd, Function.comp_apply, happ_iff]
    simp only [upperEnd, heq_set]

end Helpers

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_d_sorting (h_clm_d_frozen_price : S_clm_d_frozen_price) (h_lem_7_2 : S_lem_7_2) : S_clm_d_sorting := by
  have _ := h_clm_d_frozen_price
  have hpart1 :
      ∀ (n : ℕ) (δ M : ℝ),
        0 ≤ δ → δ ≤ 1 → 0 < M →
        ∀ (u : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ),
          (∀ d ∈ stdSimplex ℝ (Fin (n + 1)), ∀ i, δ * d i ≤ u d i) →
          (∀ d ∈ stdSimplex ℝ (Fin (n + 1)), ∀ i, M * u d i ≤ d i) →
          (∀ d ∈ stdSimplex ℝ (Fin (n + 1)), 1 ≤ ∑ i, u d i) →
          IsClosed {r : stdSimplex ℝ (Fin (n + 1)) × stdSimplex ℝ (Fin (n + 1)) |
            ∀ i, δ * (r.1 : Fin (n + 1) → ℝ) i ≤ (r.2 : Fin (n + 1) → ℝ) i ∧
              (r.2 : Fin (n + 1) → ℝ) i ≤ u (r.1 : Fin (n + 1) → ℝ) i} →
          (∀ d ∈ stdSimplex ℝ (Fin (n + 1)), ∀ a b : Fin (n + 1), d a ≤ d b → u d a ≤ u d b) →
          (∀ d ∈ stdSimplex ℝ (Fin (n + 1)), ∀ σ : Equiv.Perm (Fin (n + 1)), ∀ i : Fin (n + 1),
            u (d ∘ σ) i = u d (σ i)) →
          ∀ p ∈ stdSimplex ℝ (Fin (n + 1)), Antitone p →
            ∃ d ∈ stdSimplex ℝ (Fin (n + 1)), Antitone d ∧
              ∀ i : Fin (n + 1), δ * d i ≤ p i ∧ p i ≤ u d i := by
    intro n δ M hδ₀ hδ₁ hM u h_le_u h_M_u h_sum_u hQ_closed hu_mono hu_perm p hp hp_anti
    let ι' := ULift (Fin (n + 1))
    let downVec : (ι' → ℝ) → (Fin (n + 1) → ℝ) := fun d' i => d' ⟨i⟩
    let u' : (ι' → ℝ) → ι' → ℝ := fun d' j => u (downVec d') j.down
    have hdown_mem :
        ∀ {d' : ι' → ℝ}, d' ∈ stdSimplex ℝ ι' ↔ downVec d' ∈ stdSimplex ℝ (Fin (n + 1)) := by
      intro d'
      constructor
      · intro hd'
        refine ⟨fun i => hd'.1 ⟨i⟩, ?_⟩
        have hsum : ∑ i : Fin (n + 1), d' ⟨i⟩ = ∑ j : ι', d' j := by
          simpa using Equiv.sum_comp Equiv.ulift.symm d'
        exact hsum.trans hd'.2
      · intro hd
        refine ⟨fun j => hd.1 j.down, ?_⟩
        have hsum : ∑ j : ι', d' j = ∑ i : Fin (n + 1), d' ⟨i⟩ := by
          simpa [downVec] using Equiv.sum_comp Equiv.ulift (downVec d')
        exact hsum.trans hd.2
    let Φ : stdSimplex ℝ ι' × stdSimplex ℝ ι' →
        stdSimplex ℝ (Fin (n + 1)) × stdSimplex ℝ (Fin (n + 1)) :=
      fun r => (⟨downVec r.1.1, hdown_mem.mp r.1.2⟩, ⟨downVec r.2.1, hdown_mem.mp r.2.2⟩)
    have hΦ_cont : Continuous Φ := by
      refine Continuous.prodMk ?_ ?_
      · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        exact (continuous_apply (⟨i⟩ : ι')).comp (continuous_subtype_val.comp continuous_fst)
      · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        exact (continuous_apply (⟨i⟩ : ι')).comp (continuous_subtype_val.comp continuous_snd)
    have hQ'_closed : IsClosed {r : stdSimplex ℝ ι' × stdSimplex ℝ ι' |
        ∀ j, δ * (r.1 : ι' → ℝ) j ≤ (r.2 : ι' → ℝ) j ∧
          (r.2 : ι' → ℝ) j ≤ u' (r.1 : ι' → ℝ) j} := by
      have hpre : {r : stdSimplex ℝ ι' × stdSimplex ℝ ι' |
          ∀ j, δ * (r.1 : ι' → ℝ) j ≤ (r.2 : ι' → ℝ) j ∧
            (r.2 : ι' → ℝ) j ≤ u' (r.1 : ι' → ℝ) j} =
          Φ ⁻¹' {r : stdSimplex ℝ (Fin (n + 1)) × stdSimplex ℝ (Fin (n + 1)) |
            ∀ i, δ * (r.1 : Fin (n + 1) → ℝ) i ≤ (r.2 : Fin (n + 1) → ℝ) i ∧
              (r.2 : Fin (n + 1) → ℝ) i ≤ u (r.1 : Fin (n + 1) → ℝ) i} := by
        ext ⟨r1, r2⟩
        simp only [Set.mem_setOf_eq, Set.mem_preimage, Φ, downVec, u']
        exact ⟨fun h i => h ⟨i⟩, fun h j => h j.down⟩
      rw [hpre]
      exact hQ_closed.preimage hΦ_cont
    let p' : ι' → ℝ := fun j => p j.down
    have hp' : p' ∈ stdSimplex ℝ ι' := hdown_mem.mpr (by simpa [downVec, p'] using hp)
    obtain ⟨d', hd', hfeas'⟩ :=
      h_lem_7_2 (ι := ι') δ M hδ₀ hδ₁ hM u'
        (fun d' hd' j => h_le_u _ (hdown_mem.mp hd') j.down)
        (fun d' hd' j => h_M_u _ (hdown_mem.mp hd') j.down)
        (fun d' hd' => by
          have hsum : ∑ j : ι', u' d' j = ∑ i : Fin (n + 1), u (downVec d') i := by
            simpa [u'] using Equiv.sum_comp Equiv.ulift (u (downVec d'))
          rw [hsum]
          exact h_sum_u _ (hdown_mem.mp hd'))
        hQ'_closed p' hp'
    exact sort_feasible_of_antitone hδ₀ u hu_mono hu_perm hp_anti
      (hdown_mem.mp hd') (fun i => hfeas' ⟨i⟩)
  exact ⟨hpart1, S_clm_d_sorting_part2 hpart1⟩

end UL
