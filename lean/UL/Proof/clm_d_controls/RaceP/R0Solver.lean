import UL.Proof.clm_d_controls.RaceP.RawDefs

set_option autoImplicit false

namespace UL.Proof_clm_d_controls.RaceP

open UL UL.ClmDControls

/-! ### Generic `List.getD` and list-sum helpers -/

private lemma getD_of_lt {α : Type*} (l : List α) (d : α) {k : ℕ}
    (hk : k < l.length) : l.getD k d = l[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

private lemma getD_of_ge {α : Type*} (l : List α) (d : α) {k : ℕ}
    (hk : l.length ≤ k) : l.getD k d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
  rfl

private lemma getD_map_of_lt {α β : Type*} (l : List α) (f : α → β) (k : ℕ)
    (d : α) (d' : β) (hk : k < l.length) :
    (l.map f).getD k d' = f (l.getD k d) := by
  have hk' : k < (l.map f).length := by simpa using hk
  rw [getD_of_lt (l.map f) d' hk', getD_of_lt l d hk, List.getElem_map]

private lemma getD_range_map {α : Type*} (n : ℕ) (f : ℕ → α) (k : ℕ) (d : α)
    (hk : k < n) : ((List.range n).map f).getD k d = f k := by
  have hk' : k < ((List.range n).map f).length := by simpa using hk
  rw [getD_of_lt ((List.range n).map f) d hk', List.getElem_map, List.getElem_range]

private lemma getD_mem_of_lt {α : Type*} (l : List α) (k : ℕ) (d : α)
    (hk : k < l.length) : l.getD k d ∈ l := by
  rw [getD_of_lt l d hk]
  exact List.getElem_mem hk

private lemma getD_inj_of_nodup {α : Type*} {l : List α} (hl : l.Nodup) (d : α)
    {a b : ℕ} (ha : a < l.length) (hb : b < l.length) :
    l.getD a d = l.getD b d ↔ a = b := by
  rw [getD_of_lt l d ha, getD_of_lt l d hb]
  exact hl.getElem_inj_iff

private lemma list_eq_range_map_getD {α : Type*} (l : List α) (d : α) :
    l = (List.range l.length).map (fun k => l.getD k d) := by
  apply List.ext_getElem
  · simp
  · intro k hk1 _
    rw [List.getElem_map, List.getElem_range, getD_of_lt l d hk1]

private lemma getD_append_left' {α : Type*} (l1 l2 : List α) (k : ℕ) (d : α)
    (hk : k < l1.length) : (l1 ++ l2).getD k d = l1.getD k d := by
  have hk' : k < (l1 ++ l2).length := by simp; omega
  rw [getD_of_lt (l1 ++ l2) d hk', getD_of_lt l1 d hk, List.getElem_append_left hk]

private lemma getD_append_right' {α : Type*} (l1 l2 : List α) (k : ℕ) (d : α)
    (hk : l1.length ≤ k) (hk2 : k < l1.length + l2.length) :
    (l1 ++ l2).getD k d = l2.getD (k - l1.length) d := by
  have hk' : k < (l1 ++ l2).length := by simpa using hk2
  have hk'' : k - l1.length < l2.length := by omega
  rw [getD_of_lt (l1 ++ l2) d hk', getD_of_lt l2 d hk'', List.getElem_append_right hk]

private lemma getD_set_of_lt {α : Type*} (l : List α) (k : ℕ) (x d : α) (m : ℕ)
    (hk : k < l.length) :
    (l.set k x).getD m d = if m = k then x else l.getD m d := by
  by_cases hm : m < l.length
  · have hm' : m < (l.set k x).length := by simpa using hm
    rw [getD_of_lt (l.set k x) d hm', getD_of_lt l d hm, List.getElem_set]
    by_cases hmk : m = k
    · subst m; simp
    · simp [hmk, Ne.symm hmk]
  · have hmk : m ≠ k := by omega
    have h1 : (l.set k x).length ≤ m := by simp; omega
    have h2 : l.length ≤ m := by omega
    rw [if_neg hmk, getD_of_ge (l.set k x) d h1, getD_of_ge l d h2]

private lemma list_filter_congr' {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons, h x (by simp),
      ih (fun y hy => h y (by simp [hy]))]

private lemma list_flatMap_congr' {α β : Type*} (l : List α) {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x (by simp),
      ih (fun y hy => h y (by simp [hy]))]

private lemma list_sum_eq_sum_fin {M : Type*} [AddCommMonoid M]
    (l : List M) {m : ℕ} (hl : l.length = m) :
    l.sum = ∑ a : Fin m, l.getD a.1 0 := by
  induction l generalizing m with
  | nil =>
    subst hl
    simp
  | cons x xs ih =>
    cases m with
    | zero => simp at hl
    | succ m =>
      have hxs : xs.length = m := by simpa using hl
      rw [List.sum_cons, Fin.sum_univ_succ, ih hxs]
      simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]

private lemma sum_map_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ a : Fin n, f a.1 := by
  have hlen : ((List.range n).map f).length = n := by simp
  rw [list_sum_eq_sum_fin ((List.range n).map f) hlen]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact getD_range_map n f a.1 0 a.2

private lemma sum_map_eq_sum_toFinset {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {l : List α} (hl : l.Nodup) (f : α → M) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp hl with ⟨hx, hxs⟩
    have hx' : x ∉ xs.toFinset := by simpa using hx
    simp [List.toFinset_cons, Finset.sum_insert hx', ih hxs]

private lemma sum_map_flatMap {α β M : Type*} [AddCommMonoid M]
    (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma sum_map_filter {α M : Type*} [AddCommMonoid M]
    (l : List α) (p : α → Bool) (g : α → M) :
    ((l.filter p).map g).sum = (l.map fun x => if p x then g x else 0).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp, ih]

private lemma foldl_flatMap_eq {α β γ : Type*} (f : γ → β → γ) (init : γ)
    (l : List α) (g : α → List β) :
    (l.flatMap g).foldl f init = l.foldl (fun acc x => (g x).foldl f acc) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.foldl_append, ih]

/-! ### Step 1: `allVertices`, `rivalVertices`, and `rivalIdxsRaw` -/

private lemma allVertices_length (n : ℕ) : (allVertices n).length = n + 1 := by
  simp [allVertices]

private lemma allVertices_nodup (n : ℕ) : (allVertices n).Nodup := by
  rw [allVertices, List.nodup_cons]
  refine ⟨by simp, ?_⟩
  exact (List.nodup_finRange n).map (Option.some_injective (Fin n))

private lemma mem_allVertices' {n : ℕ} (v : Option (Fin n)) : v ∈ allVertices n := by
  cases v <;> simp [allVertices]

private lemma vertexIdx_lt {n : ℕ} (v : Option (Fin n)) : vertexIdx v < n + 1 := by
  cases v with
  | none => simp [vertexIdx]
  | some k => exact Nat.succ_lt_succ k.2

private lemma allVertices_getD_vertexIdx {n : ℕ} (v : Option (Fin n)) :
    (allVertices n).getD (vertexIdx v) none = v := by
  cases v with
  | none => rfl
  | some k =>
    simp only [allVertices, vertexIdx, List.getD_cons_succ]
    have hk : k.1 < ((List.finRange n).map some).length := by simp [k.2]
    rw [getD_of_lt ((List.finRange n).map some) none hk, List.getElem_map, List.getElem_finRange]
    exact congrArg some (Fin.ext rfl)

private lemma rivalIdxsRaw_map_allVertices (n : ℕ) (i : Option (Fin n)) :
    (rivalIdxsRaw (n + 1) (vertexIdx i)).map (fun j => (allVertices n).getD j none) =
      rivalVertices n i := by
  have hall : allVertices n = (List.range (n + 1)).map (fun j => (allVertices n).getD j none) := by
    have h := list_eq_range_map_getD (allVertices n) none
    rwa [allVertices_length n] at h
  rw [rivalVertices]
  conv_rhs => rw [hall]
  rw [List.filter_map]
  congr 1
  unfold rivalIdxsRaw
  refine list_filter_congr' (List.range (n + 1)) fun j hj => ?_
  have hjlt : j < (allVertices n).length := by
    rw [allVertices_length]; exact List.mem_range.mp hj
  have hilt : vertexIdx i < (allVertices n).length := by
    rw [allVertices_length]; exact vertexIdx_lt i
  have heq : (allVertices n).getD j none = i ↔ j = vertexIdx i := by
    conv_lhs => rw [← allVertices_getD_vertexIdx i]
    exact getD_inj_of_nodup (allVertices_nodup n) none hjlt hilt
  simp only [Function.comp_apply]
  by_cases h : j = vertexIdx i
  · rw [h, allVertices_getD_vertexIdx i]; simp
  · have hne : (allVertices n).getD j none ≠ i := mt heq.mp h
    have hb : (j == vertexIdx i) = false := by simp [h]
    rw [hb, decide_eq_true hne]
    rfl

private lemma rivalVertices_nodup (n : ℕ) (i : Option (Fin n)) :
    (rivalVertices n i).Nodup :=
  (allVertices_nodup n).filter _

private lemma mem_rivalVertices {n : ℕ} {i v : Option (Fin n)} :
    v ∈ rivalVertices n i ↔ v ≠ i := by
  simp [rivalVertices, mem_allVertices']

private lemma rivalVertices_toFinset (n : ℕ) (i : Option (Fin n)) :
    (rivalVertices n i).toFinset = Finset.univ.erase i := by
  ext v
  simp [mem_rivalVertices]

private lemma rivalVertices_length (n : ℕ) (i : Option (Fin n)) :
    (rivalVertices n i).length = n := by
  rw [← List.toFinset_card_of_nodup (rivalVertices_nodup n i), rivalVertices_toFinset,
    Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp

/-! ### Step 2: Explicit rational marginals `r0MarginalsRaw` -/

private lemma r0MarginalsRaw_spec {n : ℕ} (dr : List ℚ) (W : ℚ)
    (hlen : dr.length = n)
    (hd0 : ∀ a : Fin n, 0 ≤ dr.getD a.1 0)
    (hdM : ∀ a : Fin n, dr.getD a.1 0 ≤ sec7MQ)
    (hW_eq : ∑ a : Fin n, dr.getD a.1 0 = W)
    (hW_lo : sec7MQ < W) (hW_hi : W < 2 * sec7MQ) :
    let p1 := (r0MarginalsRaw dr W).1
    let p2 := (r0MarginalsRaw dr W).2
    p1.length = n ∧
    p2.length = n ∧
    (∀ a : Fin n, 0 ≤ p1.getD a.1 0) ∧
    (∀ a : Fin n, 0 ≤ p2.getD a.1 0) ∧
    (∀ a : Fin n, p1.getD a.1 0 + p2.getD a.1 0 ≤ 1) ∧
    (∑ a : Fin n, p1.getD a.1 0 = 1) ∧
    (∑ a : Fin n, p2.getD a.1 0 = 1) ∧
    (∀ a : Fin n, sec7MQ * p1.getD a.1 0 + (W - sec7MQ) * p2.getD a.1 0 = dr.getD a.1 0) := by
  let M : ℚ := sec7MQ
  have hM : 0 < M := by norm_num [M, sec7MQ]
  have hWM_pos : 0 < W - M := sub_pos.mpr hW_lo
  have h2MW_pos : 0 < 2 * M - W := sub_pos.mpr hW_hi
  have h2MW_ne : 2 * M - W ≠ 0 := h2MW_pos.ne'
  let d : Fin n → ℚ := fun a => dr.getD a.1 0
  have hd_sum : ∑ a : Fin n, d a = W := hW_eq
  let Llist : List ℚ := dr.map fun x => x / M
  let Ulist : List ℚ := dr.map fun x => min 1 (x / (W - M))
  let L : Fin n → ℚ := fun a => d a / M
  let U : Fin n → ℚ := fun a => min 1 (d a / (W - M))
  have hL_get : ∀ a : Fin n, Llist.getD a.1 0 = L a := fun a =>
    getD_map_of_lt dr (fun x => x / M) a.1 0 0 (by omega)
  have hU_get : ∀ a : Fin n, Ulist.getD a.1 0 = U a := fun a =>
    getD_map_of_lt dr (fun x => min 1 (x / (W - M))) a.1 0 0 (by omega)
  have hL_sum : Llist.sum = ∑ a : Fin n, L a := by
    rw [list_sum_eq_sum_fin Llist (by simp [Llist, hlen] : Llist.length = n)]
    exact Finset.sum_congr rfl fun a _ => hL_get a
  have hU_sum : Ulist.sum = ∑ a : Fin n, U a := by
    rw [list_sum_eq_sum_fin Ulist (by simp [Ulist, hlen] : Ulist.length = n)]
    exact Finset.sum_congr rfl fun a _ => hU_get a
  have hLU : ∀ j, L j ≤ U j := fun j => by
    refine le_min ?_ ?_
    · exact div_le_one_of_le₀ (hdM j) hM.le
    · exact div_le_div_of_nonneg_left (hd0 j) hWM_pos (by linarith)
  have hsumL_lt : ∑ j, L j < 2 := by
    have h1 : ∑ j, L j = W / M := by
      simp only [L, ← Finset.sum_div]
      rw [hd_sum]
    rw [h1, div_lt_iff₀ hM]
    linarith
  have hsumU_ge : 2 ≤ ∑ j, U j := by
    let big := Finset.univ.filter fun j : Fin n => W - M ≤ d j
    have hbig : ∀ j ∈ big, U j = 1 := fun j hj =>
      min_eq_left ((one_le_div hWM_pos).mpr (Finset.mem_filter.mp hj).2)
    have hsmall : ∀ j ∉ big, U j = d j / (W - M) := fun j hj => by
      have hlt : d j < W - M :=
        lt_of_not_ge (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
      exact min_eq_right (div_le_one_of_le₀ hlt.le hWM_pos.le)
    by_cases hcard : 2 ≤ big.card
    · calc (2 : ℚ) ≤ big.card := by exact_mod_cast hcard
        _ = ∑ j ∈ big, U j := by simp [Finset.sum_congr rfl hbig]
        _ ≤ ∑ j, U j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
            le_min zero_le_one (div_nonneg (hd0 j) hWM_pos.le)
    · have hcard_lt : big.card ≤ 1 := Nat.lt_succ_iff.mp (lt_of_not_ge hcard)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_lt with h0 | h1
      · have hbig_empty : big = ∅ := Finset.card_eq_zero.mp h0
        have hsum : ∑ j, U j = W / (W - M) := by
          rw [Finset.sum_congr rfl fun j _ => hsmall j (by rw [hbig_empty]; simp)]
          rw [← Finset.sum_div, hd_sum]
        rw [hsum, le_div_iff₀ hWM_pos]
        linarith
      · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
        have hsplit : ∑ j, U j = U j₀ + ∑ j ∈ Finset.univ.erase j₀, U j :=
          (Finset.add_sum_erase Finset.univ U (Finset.mem_univ j₀)).symm
        have hj₀_val : U j₀ = 1 := hbig j₀ (by rw [hj₀]; simp)
        have hrest : ∑ j ∈ Finset.univ.erase j₀, U j = (W - d j₀) / (W - M) := by
          have hcongr : ∑ j ∈ Finset.univ.erase j₀, U j =
              ∑ j ∈ Finset.univ.erase j₀, d j / (W - M) := by
            refine Finset.sum_congr rfl fun j hj => hsmall j ?_
            rw [hj₀, Finset.mem_singleton]
            exact (Finset.mem_erase.mp hj).1
          rw [hcongr, ← Finset.sum_div, Finset.sum_erase_eq_sub (Finset.mem_univ j₀), hd_sum]
        rw [hsplit, hj₀_val, hrest]
        have hdM₀ : d j₀ ≤ M := hdM j₀
        have hge : 1 ≤ (W - d j₀) / (W - M) :=
          (one_le_div hWM_pos).mpr (by linarith)
        linarith
  have hden_pos : 0 < ∑ j, U j - ∑ j, L j := by linarith
  have hden_ne : ∑ j, U j - ∑ j, L j ≠ 0 := hden_pos.ne'
  let α : ℚ := (2 - ∑ j, L j) / (∑ j, U j - ∑ j, L j)
  have hα_eq : (2 - Llist.sum) / (Ulist.sum - Llist.sum) = α := by
    simp only [α, hL_sum, hU_sum]
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hden_pos.le
  have hα1 : α ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  let slist : List ℚ := (List.range dr.length).map fun a =>
    (1 - (2 - Llist.sum) / (Ulist.sum - Llist.sum)) * Llist.getD a 0 +
      ((2 - Llist.sum) / (Ulist.sum - Llist.sum)) * Ulist.getD a 0
  let s : Fin n → ℚ := fun j => (1 - α) * L j + α * U j
  have hs_get : ∀ a : Fin n, slist.getD a.1 0 = s a := fun a => by
    dsimp only [slist]
    rw [getD_range_map dr.length _ a.1 (0 : ℚ) (by omega), hα_eq, hL_get a, hU_get a]
  let p₁ : Fin n → ℚ := fun j => (d j - (W - M) * s j) / (2 * M - W)
  let p₂ : Fin n → ℚ := fun j => s j - p₁ j
  have hp1_get : ∀ a : Fin n, (r0MarginalsRaw dr W).1.getD a.1 0 = p₁ a := fun a => by
    change ((List.range dr.length).map fun k =>
      (dr.getD k 0 - (W - M) * slist.getD k 0) / (2 * M - W)).getD a.1 0 = p₁ a
    rw [getD_range_map dr.length _ a.1 (0 : ℚ) (by omega), hs_get a]
  have hp2_get : ∀ a : Fin n, (r0MarginalsRaw dr W).2.getD a.1 0 = p₂ a := fun a => by
    change ((List.range dr.length).map fun k =>
      slist.getD k 0 - (r0MarginalsRaw dr W).1.getD k 0).getD a.1 0 = p₂ a
    rw [getD_range_map dr.length _ a.1 (0 : ℚ) (by omega), hs_get a, hp1_get a]
  have hs_lo : ∀ j, L j ≤ s j := fun j => by dsimp [s]; nlinarith [hLU j]
  have hs_hi : ∀ j, s j ≤ U j := fun j => by dsimp [s]; nlinarith [hLU j]
  have hs_le1 : ∀ j, s j ≤ 1 := fun j => le_trans (hs_hi j) (min_le_left _ _)
  have hsum_s : ∑ j, s j = 2 := by
    have hexp : ∑ j, s j = (1 - α) * ∑ j, L j + α * ∑ j, U j := by
      simp only [s, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp]
    dsimp [α]
    field_simp [hden_ne]
    ring
  have hsum_p1 : ∑ j, p₁ j = 1 := by
    have h1 : ∑ j, p₁ j = (W - (W - M) * 2) / (2 * M - W) := by
      simp only [p₁, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_s]
      rw [hd_sum]
    rw [h1, div_eq_one_iff_eq h2MW_ne]
    ring
  dsimp only
  refine ⟨by simp [r0MarginalsRaw, hlen], by simp [r0MarginalsRaw, hlen],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [hp1_get j]
    refine div_nonneg ?_ h2MW_pos.le
    have hU : s j ≤ d j / (W - M) := le_trans (hs_hi j) (min_le_right _ _)
    rw [le_div_iff₀ hWM_pos] at hU
    linarith
  · intro j
    rw [hp2_get j]
    have hp2 : p₂ j = (M * s j - d j) / (2 * M - W) := by
      dsimp [p₂, p₁]
      rw [eq_div_iff h2MW_ne, sub_mul, div_mul_cancel₀ _ h2MW_ne]
      ring
    rw [hp2]
    refine div_nonneg ?_ h2MW_pos.le
    have hL : d j / M ≤ s j := hs_lo j
    rw [div_le_iff₀ hM] at hL
    linarith
  · intro j
    rw [hp1_get j, hp2_get j]
    simpa [p₂] using hs_le1 j
  · simp_rw [hp1_get]
    exact hsum_p1
  · simp_rw [hp2_get]
    simp only [p₂, Finset.sum_sub_distrib, hsum_s, hsum_p1]
    norm_num
  · intro j
    rw [hp1_get j, hp2_get j]
    change M * p₁ j + (W - M) * p₂ j = d j
    apply mul_right_cancel₀ h2MW_ne
    dsimp [p₂, p₁]
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ h2MW_ne, mul_assoc,
      sub_mul (s j) _ (2 * M - W), div_mul_cancel₀ _ h2MW_ne]
    ring

/-! ### Step 3: Clearing denominators -/

private lemma prod_map_den_pos (p : List ℚ) : 0 < (p.map Rat.den).prod := by
  induction p with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (Rat.den_pos q) ih

private lemma den_dvd_prod_map_den {p : List ℚ} {q : ℚ} (hq : q ∈ p) :
    q.den ∣ (p.map Rat.den).prod := by
  induction p with
  | nil => cases hq
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hmem) _

private lemma cast_scale_rat {q : ℚ} {D : ℕ} (hq : 0 ≤ q) (hdvd : q.den ∣ D) :
    ((q.num.natAbs * (D / q.den) : ℕ) : ℚ) = (D : ℚ) * q := by
  have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hnum_cast : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_nn]
  have hmul : (q.den : ℚ) * ((D / q.den : ℕ) : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos q).ne'
  rw [Nat.cast_mul, hnum_cast]
  conv_rhs => rw [← Rat.num_div_den q]
  apply mul_left_cancel₀ hden_ne
  calc (q.den : ℚ) * ((q.num : ℚ) * ((D / q.den : ℕ) : ℚ))
      = ((q.den : ℚ) * ((D / q.den : ℕ) : ℚ)) * (q.num : ℚ) := by ring
    _ = (D : ℚ) * (q.num : ℚ) := by rw [hmul]
    _ = (q.den : ℚ) * ((D : ℚ) * ((q.num : ℚ) / (q.den : ℚ))) := by
        rw [mul_left_comm, mul_div_cancel₀ _ hden_ne]

/-! ### Step 4: Flattened matrix indexing and `initMat` -/

private lemma matIdx_lt {n u v : ℕ} (hu : u < n) (hv : v < n) : u * n + v < n * n := by
  have h : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n hu
  rw [Nat.add_mul, one_mul] at h
  omega

private lemma matIdx_eq_iff {n u1 v1 u2 v2 : ℕ} (hv1 : v1 < n) (hv2 : v2 < n) :
    u1 * n + v1 = u2 * n + v2 ↔ u1 = u2 ∧ v1 = v2 := by
  constructor
  · intro h
    have hu : u1 = u2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm : (u1 + 1) * n ≤ u2 * n := Nat.mul_le_mul_right n hlt
        rw [Nat.add_mul, one_mul] at hm
        omega
      · have hm : (u2 + 1) * n ≤ u1 * n := Nat.mul_le_mul_right n hgt
        rw [Nat.add_mul, one_mul] at hm
        omega
    subst hu
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma flatMap_range_map_length {α : Type*} (m n : ℕ) (f : ℕ → ℕ → α) :
    ((List.range m).flatMap fun a => (List.range n).map (f a)).length = m * n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [Nat.succ_mul]

private lemma flatMap_range_map_getD {α : Type*} (m n : ℕ) (f : ℕ → ℕ → α) (d : α)
    {a b : ℕ} (ha : a < m) (hb : b < n) :
    ((List.range m).flatMap fun a => (List.range n).map (f a)).getD (a * n + b) d = f a b := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append]
    have hlen1 : ((List.range m).flatMap fun x => (List.range n).map (f x)).length = m * n :=
      flatMap_range_map_length m n f
    by_cases ham : a < m
    · have hlt : a * n + b <
          ((List.range m).flatMap fun x => (List.range n).map (f x)).length := by
        have hm : (a + 1) * n ≤ m * n := Nat.mul_le_mul_right n ham
        rw [Nat.add_mul, one_mul] at hm
        omega
      rw [getD_append_left' _ _ _ _ hlt, ih ham]
    · have haeq : a = m := by omega
      subst m
      have htail : ([a].flatMap fun x => (List.range n).map (f x)) = (List.range n).map (f a) := by
        simp
      have hge : ((List.range a).flatMap fun x => (List.range n).map (f x)).length ≤
          a * n + b := by omega
      have hlt2 : a * n + b <
          ((List.range a).flatMap fun x => (List.range n).map (f x)).length +
            ((List.range n).map (f a)).length := by
        rw [hlen1, List.length_map, List.length_range]; omega
      rw [htail, getD_append_right' _ _ _ _ hge hlt2,
        hlen1, Nat.add_sub_cancel_left, getD_range_map n (f a) b d hb]

private lemma initMat_length {P1 P2 : List ℕ} {n : ℕ} (hP1 : P1.length = n) :
    (initMat P1 P2).length = n * n := by
  unfold initMat
  dsimp only
  rw [hP1]
  exact flatMap_range_map_length n n _

private lemma initMat_getD {P1 P2 : List ℕ} {n a b : ℕ} (hP1 : P1.length = n)
    (ha : a < n) (hb : b < n) :
    (initMat P1 P2).getD (a * n + b) 0 = P1.getD a 0 * P2.getD b 0 := by
  unfold initMat
  dsimp only
  rw [hP1]
  exact flatMap_range_map_getD n n (fun x y => P1.getD x 0 * P2.getD y 0) 0 ha hb

/-! ### Steps 5–6: 4-cycle diagonal elimination `elimStep` and `elimDiag` -/

private def MatInv (n : ℕ) (R C : Fin n → ℕ) (N : List ℕ) : Prop :=
  N.length = n * n ∧
  (∀ u : Fin n, ∑ v : Fin n, N.getD (u.1 * n + v.1) 0 = R u) ∧
  (∀ v : Fin n, ∑ u : Fin n, N.getD (u.1 * n + v.1) 0 = C v)

private lemma elimStep_length (n : ℕ) (N : List ℕ) (tr : ℕ × ℕ × ℕ) :
    (elimStep n N tr).length = N.length := by
  unfold elimStep
  dsimp only
  split_ifs <;> simp

private lemma elimStep_getD_of_ne {n : ℕ} {N : List ℕ} (hN : N.length = n * n)
    {j a b u v : ℕ} (hj : j < n) (ha : a < n) (hb : b < n) (hv : v < n)
    (haj : a ≠ j) (hbj : b ≠ j) :
    let δ := min (N.getD (j * n + j) 0) (N.getD (a * n + b) 0)
    (elimStep n N (j, a, b)).getD (u * n + v) 0 =
      if u = a ∧ v = j then N.getD (a * n + j) 0 + δ
      else if u = j ∧ v = b then N.getD (j * n + b) 0 + δ
      else if u = a ∧ v = b then N.getD (a * n + b) 0 - δ
      else if u = j ∧ v = j then N.getD (j * n + j) 0 - δ
      else N.getD (u * n + v) 0 := by
  dsimp only
  unfold elimStep
  dsimp only
  rw [if_pos ⟨haj, hbj⟩]
  have hjj : j * n + j < n * n := matIdx_lt hj hj
  have hab : a * n + b < n * n := matIdx_lt ha hb
  have hjb : j * n + b < n * n := matIdx_lt hj hb
  have haj' : a * n + j < n * n := matIdx_lt ha hj
  set δ := min (N.getD (j * n + j) 0) (N.getD (a * n + b) 0)
  set N1 := N.set (j * n + j) (N.getD (j * n + j) 0 - δ)
  set N2 := N1.set (a * n + b) (N.getD (a * n + b) 0 - δ)
  set N3 := N2.set (j * n + b) (N.getD (j * n + b) 0 + δ)
  have h1 : a * n + j < N3.length := by simp [N3, N2, N1, hN, haj']
  have h2 : j * n + b < N2.length := by simp [N2, N1, hN, hjb]
  have h3 : a * n + b < N1.length := by simp [N1, hN, hab]
  have h4 : j * n + j < N.length := by omega
  rw [getD_set_of_lt N3 (a * n + j) _ 0 (u * n + v) h1]
  dsimp only [N3]
  rw [getD_set_of_lt N2 (j * n + b) _ 0 (u * n + v) h2]
  dsimp only [N2]
  rw [getD_set_of_lt N1 (a * n + b) _ 0 (u * n + v) h3]
  dsimp only [N1]
  rw [getD_set_of_lt N (j * n + j) _ 0 (u * n + v) h4]
  simp only [matIdx_eq_iff hv hj, matIdx_eq_iff hv hb]

private lemma elimStep_getD_int {n : ℕ} {N : List ℕ} (hN : N.length = n * n)
    {j a b u v : ℕ} (hj : j < n) (ha : a < n) (hb : b < n) (hv : v < n)
    (haj : a ≠ j) (hbj : b ≠ j) :
    let δ := min (N.getD (j * n + j) 0) (N.getD (a * n + b) 0)
    ((elimStep n N (j, a, b)).getD (u * n + v) 0 : ℤ) =
      (N.getD (u * n + v) 0 : ℤ)
      + (if u = a ∧ v = j then (δ : ℤ) else 0)
      + (if u = j ∧ v = b then (δ : ℤ) else 0)
      - (if u = a ∧ v = b then (δ : ℤ) else 0)
      - (if u = j ∧ v = j then (δ : ℤ) else 0) := by
  intro δ
  have hstep := elimStep_getD_of_ne hN hj ha hb hv haj hbj (u := u)
  dsimp only at hstep
  rw [hstep]
  have hδ1 : δ ≤ N.getD (j * n + j) 0 := Nat.min_le_left _ _
  have hδ2 : δ ≤ N.getD (a * n + b) 0 := Nat.min_le_right _ _
  by_cases h1 : u = a ∧ v = j
  · rcases h1 with ⟨rfl, rfl⟩
    simp only [eq_self, haj, Ne.symm hbj, and_self, true_and, false_and, ↓reduceIte,
      add_zero, sub_zero, Nat.cast_add, δ]
  · by_cases h2 : u = j ∧ v = b
    · rcases h2 with ⟨rfl, rfl⟩
      simp only [eq_self, Ne.symm haj, hbj, and_self, true_and, false_and, ↓reduceIte,
        add_zero, sub_zero, Nat.cast_add, δ]
    · by_cases h3 : u = a ∧ v = b
      · rcases h3 with ⟨rfl, rfl⟩
        simp only [eq_self, haj, hbj, and_self, true_and, false_and, ↓reduceIte,
          add_zero, sub_zero]
        exact Nat.cast_sub hδ2
      · by_cases h4 : u = j ∧ v = j
        · rcases h4 with ⟨rfl, rfl⟩
          simp only [eq_self, Ne.symm haj, Ne.symm hbj, and_self, true_and, false_and,
            ↓reduceIte, add_zero, sub_zero]
          exact Nat.cast_sub hδ1
        · simp only [h1, h2, h3, h4, ↓reduceIte, add_zero, sub_zero]

private lemma ite_and_zero (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)] (z : ℤ) :
    (if p ∧ q then z else 0) = if p then if q then z else 0 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private lemma ite_and_zero_swap (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)]
    (z : ℤ) :
    (if p ∧ q then z else 0) = if q then if p then z else 0 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private lemma elimStep_preserves {n : ℕ} {R C : Fin n → ℕ} {N : List ℕ}
    (hinv : MatInv n R C N) {j a b : ℕ} (hj : j < n) (ha : a < n) (hb : b < n) :
    let N' := elimStep n N (j, a, b)
    MatInv n R C N' ∧
    (∀ k < n, N'.getD (k * n + k) 0 ≤ N.getD (k * n + k) 0) ∧
    (∀ u < n, ∀ v < n, u ≠ j → v ≠ j → N'.getD (u * n + v) 0 ≤ N.getD (u * n + v) 0) ∧
    (a ≠ j → b ≠ j → N'.getD (j * n + j) 0 = 0 ∨ N'.getD (a * n + b) 0 = 0) := by
  dsimp only
  by_cases hne : a ≠ j ∧ b ≠ j
  · rcases hne with ⟨haj, hbj⟩
    rcases hinv with ⟨hlen, hrow, hcol⟩
    let jF : Fin n := ⟨j, hj⟩
    let aF : Fin n := ⟨a, ha⟩
    let bF : Fin n := ⟨b, hb⟩
    let δ : ℕ := min (N.getD (j * n + j) 0) (N.getD (a * n + b) 0)
    have hrow' : ∀ u : Fin n,
        ∑ v : Fin n, (elimStep n N (j, a, b)).getD (u.1 * n + v.1) 0 = R u := by
      intro u
      apply (Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℤ))
      rw [Nat.cast_sum]
      have hcongr : (∑ v : Fin n, ((elimStep n N (j, a, b)).getD (u.1 * n + v.1) 0 : ℤ)) =
          ∑ v : Fin n, ((N.getD (u.1 * n + v.1) 0 : ℤ)
            + (if u = aF then if v = jF then (δ : ℤ) else 0 else 0)
            + (if u = jF then if v = bF then (δ : ℤ) else 0 else 0)
            - (if u = aF then if v = bF then (δ : ℤ) else 0 else 0)
            - (if u = jF then if v = jF then (δ : ℤ) else 0 else 0)) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have hstep := elimStep_getD_int hlen hj ha hb v.2 haj hbj (u := u.1)
        dsimp only at hstep
        rw [hstep]
        simp only [Fin.ext_iff, jF, aF, bF, δ, ite_and_zero]
      rw [hcongr]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Nat.cast_sum, hrow u]
      ring
    have hcol' : ∀ v : Fin n,
        ∑ u : Fin n, (elimStep n N (j, a, b)).getD (u.1 * n + v.1) 0 = C v := by
      intro v
      apply (Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℤ))
      rw [Nat.cast_sum]
      have hcongr : (∑ u : Fin n, ((elimStep n N (j, a, b)).getD (u.1 * n + v.1) 0 : ℤ)) =
          ∑ u : Fin n, ((N.getD (u.1 * n + v.1) 0 : ℤ)
            + (if v = jF then if u = aF then (δ : ℤ) else 0 else 0)
            + (if v = bF then if u = jF then (δ : ℤ) else 0 else 0)
            - (if v = bF then if u = aF then (δ : ℤ) else 0 else 0)
            - (if v = jF then if u = jF then (δ : ℤ) else 0 else 0)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hstep := elimStep_getD_int hlen hj ha hb v.2 haj hbj (u := u.1)
        dsimp only at hstep
        rw [hstep]
        simp only [Fin.ext_iff, jF, aF, bF, δ, ite_and_zero_swap]
      rw [hcongr]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Nat.cast_sum, hcol v]
      ring
    refine ⟨⟨by rw [elimStep_length, hlen], hrow', hcol'⟩, ?_, ?_, ?_⟩
    · intro k hk
      have hstep := elimStep_getD_of_ne hlen hj ha hb hk haj hbj (u := k)
      dsimp only at hstep
      rw [hstep]
      split_ifs with h1 h2 h3 h4
      · omega
      · omega
      · rcases h3 with ⟨rfl, hkb⟩; subst hkb; exact Nat.sub_le _ _
      · rcases h4 with ⟨rfl, _⟩; exact Nat.sub_le _ _
      · exact le_rfl
    · intro u _ v hv huj hvj
      have hstep := elimStep_getD_of_ne hlen hj ha hb hv haj hbj (u := u)
      dsimp only at hstep
      rw [hstep]
      split_ifs with h1 h2 h3 h4
      · omega
      · omega
      · rcases h3 with ⟨rfl, rfl⟩; exact Nat.sub_le _ _
      · omega
      · exact le_rfl
    · intro _ _
      have h1 := elimStep_getD_of_ne hlen hj ha hb hj haj hbj (u := j)
      have h2 := elimStep_getD_of_ne hlen hj ha hb hb haj hbj (u := a)
      dsimp only at h1 h2
      simp only [eq_self, Ne.symm haj, Ne.symm hbj, and_self, true_and, false_and,
        ↓reduceIte] at h1
      simp only [eq_self, haj, hbj, and_self, true_and, false_and, ↓reduceIte] at h2
      rcases le_total (N.getD (j * n + j) 0) (N.getD (a * n + b) 0) with hle | hle
      · left; rw [h1, min_eq_left hle, Nat.sub_self]
      · right; rw [h2, min_eq_right hle, Nat.sub_self]
  · have heq : elimStep n N (j, a, b) = N := by
      unfold elimStep; dsimp only; rw [if_neg hne]
    rw [heq]
    exact ⟨hinv, fun _ _ => le_rfl, fun _ _ _ _ _ _ => le_rfl,
      fun h1 h2 => absurd ⟨h1, h2⟩ hne⟩

private lemma diag_le_off_block_sum_int {n : ℕ} (M : Fin n → Fin n → ℤ)
    (R C : Fin n → ℤ) (D : ℤ)
    (hrow : ∀ a, ∑ b, M a b = R a)
    (hcol : ∀ b, ∑ a, M a b = C b)
    (htot : ∑ a, R a = D)
    (hRC : ∀ j, R j + C j ≤ D) (j : Fin n) :
    M j j ≤ ∑ a : Fin n, ∑ b : Fin n, if a ≠ j ∧ b ≠ j then M a b else 0 := by
  have h1 : (∑ a : Fin n, ∑ b : Fin n, if a ≠ j ∧ b ≠ j then M a b else 0) =
      D - R j - C j + M j j := by
    have hexp : ∀ a : Fin n, (∑ b : Fin n, if a ≠ j ∧ b ≠ j then M a b else 0) =
        if a ≠ j then R a - M a j else 0 := by
      intro a
      by_cases ha : a = j
      · subst ha; simp
      · simp only [ha, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
        rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun b : Fin n => ¬b = j) = Finset.univ.erase j := by
          ext b; simp
        rw [hf, Finset.sum_erase_eq_sub (Finset.mem_univ j), hrow a]
    simp_rw [hexp]
    have hsum_ite : (∑ a : Fin n, if a ≠ j then R a - M a j else 0) =
        (∑ a ∈ Finset.univ.erase j, R a) - ∑ a ∈ Finset.univ.erase j, M a j := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_filter]
      congr 1
      ext a; simp
    rw [hsum_ite, Finset.sum_erase_eq_sub (Finset.mem_univ j),
      Finset.sum_erase_eq_sub (Finset.mem_univ j), htot, hcol j]
    ring
  linarith [hRC j]

private lemma elimStep_foldl_inner {n j : ℕ} {R C : Fin n → ℕ} (hj : j < n)
    (ts : List (ℕ × ℕ × ℕ)) (hts : ∀ tr ∈ ts, tr.1 = j ∧ tr.2.1 < n ∧ tr.2.2 < n)
    (N : List ℕ) (hinv : MatInv n R C N) :
    let N' := ts.foldl (elimStep n) N
    MatInv n R C N' ∧
    (∀ k < n, N'.getD (k * n + k) 0 ≤ N.getD (k * n + k) 0) ∧
    (∀ u < n, ∀ v < n, u ≠ j → v ≠ j → N'.getD (u * n + v) 0 ≤ N.getD (u * n + v) 0) ∧
    (∀ a b, (j, a, b) ∈ ts → a ≠ j → b ≠ j →
      N'.getD (j * n + j) 0 = 0 ∨ N'.getD (a * n + b) 0 = 0) := by
  induction ts generalizing N with
  | nil =>
    exact ⟨hinv, fun _ _ => le_rfl, fun _ _ _ _ _ _ => le_rfl, fun _ _ h => by cases h⟩
  | cons tr ts ih =>
    rcases tr with ⟨j', a0, b0⟩
    have htr := hts (j', a0, b0) (by simp)
    dsimp only at htr
    rcases htr with ⟨hj', ha0, hb0⟩
    subst j'
    have hts' : ∀ t ∈ ts, t.1 = j ∧ t.2.1 < n ∧ t.2.2 < n :=
      fun t ht => hts t (by simp [ht])
    rcases elimStep_preserves hinv hj ha0 hb0 with ⟨hinv1, hdiag1, hoff1, hzero1⟩
    rcases ih hts' (elimStep n N (j, a0, b0)) hinv1 with ⟨hinv2, hdiag2, hoff2, hzero2⟩
    dsimp only [List.foldl_cons]
    refine ⟨hinv2, ?_, ?_, ?_⟩
    · intro k hk
      exact le_trans (hdiag2 k hk) (hdiag1 k hk)
    · intro u hu v hv huj hvj
      exact le_trans (hoff2 u hu v hv huj hvj) (hoff1 u hu v hv huj hvj)
    · intro a b hmem haj hbj
      rcases List.mem_cons.mp hmem with heq | hmem'
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨_, ha_eq, hb_eq⟩
        subst a0; subst b0
        rcases hzero1 haj hbj with hz | hz
        · left; have := hdiag2 j hj; omega
        · right; have := hoff2 a ha0 b hb0 haj hbj; omega
      · exact hzero2 a b hmem' haj hbj

private def passTriples (n j : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun a => (List.range n).map fun b => (j, a, b)

private lemma elimPass_spec {n D j : ℕ} {R C : Fin n → ℕ}
    (htot : ∑ a : Fin n, R a = D) (hRC : ∀ k : Fin n, R k + C k ≤ D)
    (hj : j < n) (N : List ℕ) (hinv : MatInv n R C N) :
    let N' := (passTriples n j).foldl (elimStep n) N
    MatInv n R C N' ∧
    (∀ k < n, N'.getD (k * n + k) 0 ≤ N.getD (k * n + k) 0) ∧
    N'.getD (j * n + j) 0 = 0 := by
  have hts : ∀ tr ∈ passTriples n j, tr.1 = j ∧ tr.2.1 < n ∧ tr.2.2 < n := by
    intro tr htr
    simp only [passTriples, List.mem_flatMap, List.mem_range, List.mem_map] at htr
    rcases htr with ⟨a, ha, b, hb, rfl⟩
    exact ⟨rfl, ha, hb⟩
  rcases elimStep_foldl_inner hj (passTriples n j) hts N hinv with ⟨hinv', hdiag', _, hzero'⟩
  dsimp only
  refine ⟨hinv', hdiag', ?_⟩
  by_contra hne
  let N' := (passTriples n j).foldl (elimStep n) N
  let jF : Fin n := ⟨j, hj⟩
  have hdom := diag_le_off_block_sum_int
    (fun u v : Fin n => (N'.getD (u.1 * n + v.1) 0 : ℤ))
    (fun u => (R u : ℤ)) (fun v => (C v : ℤ)) (D : ℤ)
    (fun u => by dsimp only [N']; rw [← Nat.cast_sum, hinv'.2.1 u])
    (fun v => by dsimp only [N']; rw [← Nat.cast_sum, hinv'.2.2 v])
    (by rw [← Nat.cast_sum, htot])
    (fun k => by dsimp only; rw [← Nat.cast_add]; exact Nat.cast_le.mpr (hRC k))
    jF
  have hsum0 : (∑ a : Fin n, ∑ b : Fin n,
      if a ≠ jF ∧ b ≠ jF then (N'.getD (a.1 * n + b.1) 0 : ℤ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs with hab
    · have haj : a.1 ≠ j := fun h => hab.1 (Fin.ext h)
      have hbj : b.1 ≠ j := fun h => hab.2 (Fin.ext h)
      have hmem : (j, a.1, b.1) ∈ passTriples n j := by
        simp only [passTriples, List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨a.1, a.2, b.1, b.2, rfl⟩
      rcases hzero' a.1 b.1 hmem haj hbj with hz | hz
      · exact absurd hz hne
      · dsimp only [N']; rw [hz]; rfl
    · rfl
  rw [hsum0] at hdom
  dsimp only [jF, N'] at hdom
  omega

private lemma elimOuter_foldl {n D : ℕ} {R C : Fin n → ℕ}
    (htot : ∑ a : Fin n, R a = D) (hRC : ∀ k : Fin n, R k + C k ≤ D)
    (js : List ℕ) (hjs : ∀ j ∈ js, j < n) (N : List ℕ) (hinv : MatInv n R C N) :
    let N' := js.foldl (fun acc j => (passTriples n j).foldl (elimStep n) acc) N
    MatInv n R C N' ∧
    (∀ k < n, N'.getD (k * n + k) 0 ≤ N.getD (k * n + k) 0) ∧
    (∀ j ∈ js, N'.getD (j * n + j) 0 = 0) := by
  induction js generalizing N with
  | nil => exact ⟨hinv, fun _ _ => le_rfl, fun _ h => by cases h⟩
  | cons j js ih =>
    have hj : j < n := hjs j (by simp)
    have hjs' : ∀ k ∈ js, k < n := fun k hk => hjs k (by simp [hk])
    rcases elimPass_spec htot hRC hj N hinv with ⟨hinv1, hdiag1, hzero1⟩
    rcases ih hjs' ((passTriples n j).foldl (elimStep n) N) hinv1 with ⟨hinv2, hdiag2, hzero2⟩
    dsimp only [List.foldl_cons]
    refine ⟨hinv2, fun k hk => le_trans (hdiag2 k hk) (hdiag1 k hk), ?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with hkj | hk'
    · subst k; have := hdiag2 j hj; omega
    · exact hzero2 k hk'

private lemma elimDiag_spec {n D : ℕ} {P1 P2 : List ℕ} {R C : Fin n → ℕ}
    (hP1 : P1.length = n)
    (hinit_row : ∀ u : Fin n, ∑ v : Fin n, (initMat P1 P2).getD (u.1 * n + v.1) 0 = R u)
    (hinit_col : ∀ v : Fin n, ∑ u : Fin n, (initMat P1 P2).getD (u.1 * n + v.1) 0 = C v)
    (htot : ∑ a : Fin n, R a = D) (hRC : ∀ k : Fin n, R k + C k ≤ D) :
    MatInv n R C (elimDiag P1 P2) ∧
    ∀ k : Fin n, (elimDiag P1 P2).getD (k.1 * n + k.1) 0 = 0 := by
  have hinit : MatInv n R C (initMat P1 P2) := ⟨initMat_length hP1, hinit_row, hinit_col⟩
  have hfold : elimDiag P1 P2 =
      (List.range n).foldl (fun acc j => (passTriples n j).foldl (elimStep n) acc)
        (initMat P1 P2) := by
    unfold elimDiag elimTriples
    dsimp only
    rw [hP1]
    exact foldl_flatMap_eq (elimStep n) (initMat P1 P2) (List.range n) (passTriples n)
  rw [hfold]
  rcases elimOuter_foldl htot hRC (List.range n) (fun _ hj => List.mem_range.mp hj)
      (initMat P1 P2) hinit with ⟨hinv', _, hzero'⟩
  exact ⟨hinv', fun k => hzero' k.1 (List.mem_range.mpr k.2)⟩

/-! ### Step 7: `orderedRivalPairs`, `offDiagPairsRaw`, and `lpSolve_feasible` -/

private lemma filter_flatMap_eq {α β : Type*} (l : List α) (p : α → Bool) (g : α → List β) :
    (l.filter p).flatMap g = l.flatMap fun x => if p x then g x else [] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [hp, ih]

private lemma filterMap_pair_eq_filter_map {α : Type*} [DecidableEq α]
    (l : List α) (i j1 : α) (hj1 : j1 ≠ i) :
    l.filterMap (fun j2 => if j1 ≠ i ∧ j2 ≠ i ∧ j1 ≠ j2 then some (j1, j2) else none) =
      ((l.filter fun j2 => decide (j2 ≠ i)).filter fun j2 => decide (j1 ≠ j2)).map
        (fun j2 => (j1, j2)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons, ih]
    by_cases hxi : x = i
    · subst x; simp
    · by_cases hjx : j1 = x
      · subst x; simp [hxi]
      · simp [hj1, hxi, hjx]

private lemma orderedRivalPairs_eq_map_offDiag (n : ℕ) (i : Option (Fin n)) :
    orderedRivalPairs n i =
      (offDiagPairsRaw n).map fun ab =>
        ((rivalVertices n i).getD ab.1 none, (rivalVertices n i).getD ab.2 none) := by
  let rv := rivalVertices n i
  let f : ℕ → Option (Fin n) := fun a => rv.getD a none
  have hstep1 : orderedRivalPairs n i =
      rv.flatMap fun j1 =>
        (rv.filter fun j2 => decide (j1 ≠ j2)).map fun j2 => (j1, j2) := by
    unfold orderedRivalPairs
    dsimp only [rv, rivalVertices]
    rw [filter_flatMap_eq]
    refine list_flatMap_congr' (allVertices n) fun j1 _ => ?_
    by_cases hj1 : j1 = i
    · subst hj1; simp
    · have hd : decide (j1 ≠ i) = true := decide_eq_true hj1
      rw [if_pos hd]
      exact filterMap_pair_eq_filter_map (allVertices n) i j1 hj1
  have hrv_len : rv.length = n := rivalVertices_length n i
  have hrv_nd : rv.Nodup := rivalVertices_nodup n i
  have hrv_eq : rv = (List.range n).map f := by
    have h := list_eq_range_map_getD rv none
    rwa [hrv_len] at h
  rw [hstep1, hrv_eq, List.flatMap_map]
  unfold offDiagPairsRaw
  rw [List.map_flatMap]
  refine list_flatMap_congr' (List.range n) fun a ha => ?_
  have halt : a < rv.length := by rw [hrv_len]; exact List.mem_range.mp ha
  simp only [List.filter_map, List.map_map]
  have hfilt : (List.range n).filter ((fun j2 => decide (f a ≠ j2)) ∘ f) =
      (List.range n).filter (fun b => !(a == b)) := by
    refine list_filter_congr' (List.range n) fun b hb => ?_
    have hblt : b < rv.length := by rw [hrv_len]; exact List.mem_range.mp hb
    have hinj : f a = f b ↔ a = b := getD_inj_of_nodup hrv_nd none halt hblt
    simp only [Function.comp_apply]
    by_cases hab : a = b
    · subst b; simp
    · have hne : f a ≠ f b := mt hinj.mp hab
      have hb' : (a == b) = false := by simp [hab]
      rw [decide_eq_true hne, hb']
      rfl
  rw [hfilt]
  rfl

private lemma sum_map_offDiagPairsRaw {M : Type*} [AddCommMonoid M]
    (n : ℕ) (g : ℕ → ℕ → M) :
    ((offDiagPairsRaw n).map fun ab => g ab.1 ab.2).sum =
      ∑ a : Fin n, ∑ b : Fin n, if a.1 = b.1 then 0 else g a.1 b.1 := by
  unfold offDiagPairsRaw
  rw [sum_map_flatMap, sum_map_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [List.map_map, sum_map_filter, sum_map_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a.1 = b.1 <;> simp [hab]

private lemma lpSolveRaw_eq_of_W (ds : List ℚ) (iIdx : ℕ) (W : ℚ)
    (hW : 1 - ds.getD iIdx 0 = W) :
    lpSolveRaw (ds, iIdx) =
      let dr := (rivalIdxsRaw ds.length iIdx).map fun j => ds.getD j 0
      let pm := r0MarginalsRaw dr W
      let D1 := (pm.1.map Rat.den).prod
      let D2 := (pm.2.map Rat.den).prod
      let P1 := pm.1.map fun q => q.num.natAbs * (D1 / q.den)
      let P2 := pm.2.map fun q => q.num.natAbs * (D2 / q.den)
      let N := elimDiag P1 P2
      (offDiagPairsRaw P1.length).map fun ab =>
        (N.getD (ab.1 * P1.length + ab.2) 0 : ℚ) / ((D1 * D2 : ℕ) : ℚ) := by
  subst hW
  rfl

private lemma offDiag_weights_congr (N : List ℕ) (D : ℕ) {m n : ℕ} (h : m = n) :
    (offDiagPairsRaw m).map (fun ab => (N.getD (ab.1 * m + ab.2) 0 : ℚ) / (D : ℚ)) =
      (offDiagPairsRaw n).map (fun ab => (N.getD (ab.1 * n + ab.2) 0 : ℚ) / (D : ℚ)) := by
  subst h
  rfl

private lemma feasible_of_coupling {n : ℕ} (d : Option (Fin n) → ℚ) (i : Option (Fin n))
    (p1 p2 : Fin n → ℚ) (w : ℕ → ℕ → ℚ)
    (hw_nn : ∀ a b, 0 ≤ w a b)
    (hw_diag : ∀ a : Fin n, w a.1 a.1 = 0)
    (hw_row : ∀ a : Fin n, ∑ b : Fin n, w a.1 b.1 = p1 a)
    (hw_col : ∀ b : Fin n, ∑ a : Fin n, w a.1 b.1 = p2 b)
    (hp1_sum : ∑ a : Fin n, p1 a = 1)
    (hp_marg : ∀ a : Fin n,
      sec7MQ * p1 a + (1 - d i - sec7MQ) * p2 a = d ((rivalVertices n i).getD a.1 none)) :
    IsR0LPFeasibleSolution n d i ((offDiagPairsRaw n).map fun ab => w ab.1 ab.2) := by
  let W : ℚ := 1 - d i
  let rv : List (Option (Fin n)) := rivalVertices n i
  let weights : List ℚ := (offDiagPairsRaw n).map fun ab => w ab.1 ab.2
  have hrv_len : rv.length = n := rivalVertices_length n i
  have hrv_nd : rv.Nodup := rivalVertices_nodup n i
  have hpairs_eq : orderedRivalPairs n i =
      (offDiagPairsRaw n).map fun ab => (rv.getD ab.1 none, rv.getD ab.2 none) :=
    orderedRivalPairs_eq_map_offDiag n i
  have hpairs_len : (orderedRivalPairs n i).length = (offDiagPairsRaw n).length := by
    rw [hpairs_eq, List.length_map]
  unfold IsR0LPFeasibleSolution
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.length_map, hpairs_len]
  · intro x hx
    rcases List.mem_map.mp hx with ⟨ab, _, rfl⟩
    exact hw_nn ab.1 ab.2
  · rw [sum_map_offDiagPairsRaw]
    have hcongr : (∑ a : Fin n, ∑ b : Fin n, if a.1 = b.1 then (0 : ℚ) else w a.1 b.1) =
        ∑ a : Fin n, ∑ b : Fin n, w a.1 b.1 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs with hab
      · rw [← hab, hw_diag a]
      · rfl
    rw [hcongr]
    simp_rw [hw_row]
    exact hp1_sum
  · intro j hji
    have hj_mem : j ∈ rv := mem_rivalVertices.mpr hji
    rcases List.mem_iff_getElem.mp hj_mem with ⟨c0, hc0, hcj⟩
    let c : Fin n := ⟨c0, by rwa [← hrv_len]⟩
    have hc_eq : rv.getD c.1 none = j := by
      dsimp only [c]; rw [getD_of_lt rv none hc0]; exact hcj
    have hrv_iff : ∀ a : Fin n, rv.getD a.1 none = j ↔ a = c := fun a => by
      have ha : a.1 < rv.length := by rw [hrv_len]; exact a.2
      have hc' : c.1 < rv.length := hc0
      rw [← hc_eq, getD_inj_of_nodup hrv_nd none ha hc', Fin.ext_iff]
    let g : ℕ → ℕ → ℚ := fun a b =>
      (if rv.getD a none = j then sec7MQ
       else if rv.getD b none = j then W - sec7MQ else 0) * w a b
    have hsum_eq : (∑ idx : Fin (orderedRivalPairs n i).length,
        (if (orderedRivalPairs n i)[idx].1 = j then sec7MQ
         else if (orderedRivalPairs n i)[idx].2 = j then (1 - d i) - sec7MQ else 0) *
          weights.getD idx.1 0) =
        ((offDiagPairsRaw n).map fun ab => g ab.1 ab.2).sum := by
      have hmap_len : ((offDiagPairsRaw n).map fun ab => g ab.1 ab.2).length =
          (orderedRivalPairs n i).length := by rw [List.length_map, hpairs_len]
      rw [list_sum_eq_sum_fin ((offDiagPairsRaw n).map fun ab => g ab.1 ab.2) hmap_len]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hidx : idx.1 < (offDiagPairsRaw n).length := by rw [← hpairs_len]; exact idx.2
      have hp_get : (orderedRivalPairs n i)[idx] =
          (rv.getD ((offDiagPairsRaw n).getD idx.1 (0, 0)).1 none,
           rv.getD ((offDiagPairsRaw n).getD idx.1 (0, 0)).2 none) := by
        have h1 : (orderedRivalPairs n i).getD idx.1 (none, none) =
            ((offDiagPairsRaw n).map fun ab =>
              (rv.getD ab.1 none, rv.getD ab.2 none)).getD idx.1 (none, none) :=
          congrArg (fun l => l.getD idx.1 (none, none)) hpairs_eq
        exact (getD_of_lt (orderedRivalPairs n i) (none, none) idx.2).symm.trans
          (h1.trans (getD_map_of_lt (offDiagPairsRaw n)
            (fun ab => (rv.getD ab.1 none, rv.getD ab.2 none)) idx.1 (0, 0) (none, none) hidx))
      have hw_get : weights.getD idx.1 0 =
          w ((offDiagPairsRaw n).getD idx.1 (0, 0)).1
            ((offDiagPairsRaw n).getD idx.1 (0, 0)).2 :=
        getD_map_of_lt (offDiagPairsRaw n) (fun ab => w ab.1 ab.2) idx.1 (0, 0) (0 : ℚ) hidx
      have hg_get : ((offDiagPairsRaw n).map fun ab => g ab.1 ab.2).getD idx.1 0 =
          g ((offDiagPairsRaw n).getD idx.1 (0, 0)).1
            ((offDiagPairsRaw n).getD idx.1 (0, 0)).2 :=
        getD_map_of_lt (offDiagPairsRaw n) (fun ab => g ab.1 ab.2) idx.1 (0, 0) (0 : ℚ) hidx
      rw [hp_get, hw_get, hg_get]
    change (∑ idx : Fin (orderedRivalPairs n i).length,
        (if (orderedRivalPairs n i)[idx].1 = j then sec7MQ
         else if (orderedRivalPairs n i)[idx].2 = j then (1 - d i) - sec7MQ else 0) *
          weights.getD idx.1 0) = d j
    rw [hsum_eq, sum_map_offDiagPairsRaw]
    have hsplit : (∑ a : Fin n, ∑ b : Fin n, if a.1 = b.1 then (0 : ℚ) else g a.1 b.1) =
        ∑ a : Fin n, ∑ b : Fin n,
          ((if a = c then sec7MQ * w a.1 b.1 else 0) +
           (if b = c then (W - sec7MQ) * w a.1 b.1 else 0)) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a = b
      · subst b
        simp only [eq_self, ↓reduceIte, hw_diag a, mul_zero, ite_self, add_zero]
      · have hab' : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
        rw [if_neg hab']
        dsimp only [g]
        simp only [hrv_iff a, hrv_iff b]
        by_cases hac : a = c
        · have hbc : b ≠ c := fun h => hab (hac.trans h.symm)
          simp only [if_pos hac, if_neg hbc, add_zero]
        · by_cases hbc : b = c
          · simp only [if_neg hac, if_pos hbc, zero_add]
          · simp only [if_neg hac, if_neg hbc, zero_mul, add_zero]
    rw [hsplit]
    simp only [Finset.sum_add_distrib]
    have hterm1 : (∑ a : Fin n, ∑ b : Fin n, if a = c then sec7MQ * w a.1 b.1 else 0) =
        sec7MQ * p1 c := by
      have h1 : ∀ a : Fin n, (∑ b : Fin n, if a = c then sec7MQ * w a.1 b.1 else 0) =
          if a = c then sec7MQ * p1 a else 0 := fun a => by
        by_cases hac : a = c
        · simp only [if_pos hac, ← Finset.mul_sum, hw_row a]
        · simp only [if_neg hac, Finset.sum_const_zero]
      simp_rw [h1]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hterm2 : (∑ a : Fin n, ∑ b : Fin n, if b = c then (W - sec7MQ) * w a.1 b.1 else 0) =
        (W - sec7MQ) * p2 c := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hw_col c]
    rw [hterm1, hterm2]
    have hm := hp_marg c
    dsimp only [W]
    dsimp only [rv] at hc_eq
    rw [hc_eq] at hm
    exact hm

private lemma coupling_of_marginals {n : ℕ} (p1 p2 : List ℚ)
    (hp1_len : p1.length = n) (hp2_len : p2.length = n)
    (hp1_nn : ∀ a : Fin n, 0 ≤ p1.getD a.1 0)
    (hp2_nn : ∀ a : Fin n, 0 ≤ p2.getD a.1 0)
    (hp_le1 : ∀ a : Fin n, p1.getD a.1 0 + p2.getD a.1 0 ≤ 1)
    (hp1_sum : ∑ a : Fin n, p1.getD a.1 0 = 1)
    (hp2_sum : ∑ a : Fin n, p2.getD a.1 0 = 1) :
    let D1 : ℕ := (p1.map Rat.den).prod
    let D2 : ℕ := (p2.map Rat.den).prod
    let D : ℕ := D1 * D2
    let P1 : List ℕ := p1.map fun q => q.num.natAbs * (D1 / q.den)
    let P2 : List ℕ := p2.map fun q => q.num.natAbs * (D2 / q.den)
    let N : List ℕ := elimDiag P1 P2
    let w : ℕ → ℕ → ℚ := fun a b => (N.getD (a * n + b) 0 : ℚ) / (D : ℚ)
    P1.length = n ∧
    (∀ a : Fin n, w a.1 a.1 = 0) ∧
    (∀ a : Fin n, ∑ b : Fin n, w a.1 b.1 = p1.getD a.1 0) ∧
    (∀ b : Fin n, ∑ a : Fin n, w a.1 b.1 = p2.getD b.1 0) := by
  intro D1 D2 D P1 P2 N w
  have hD1_pos : 0 < D1 := prod_map_den_pos p1
  have hD2_pos : 0 < D2 := prod_map_den_pos p2
  have hD_pos : 0 < D := Nat.mul_pos hD1_pos hD2_pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hP1_len : P1.length = n := by dsimp only [P1]; rw [List.length_map, hp1_len]
  have hP1_cast : ∀ a : Fin n, (P1.getD a.1 0 : ℚ) = (D1 : ℚ) * p1.getD a.1 0 := fun a => by
    have ha : a.1 < p1.length := by rw [hp1_len]; exact a.2
    dsimp only [P1]
    rw [getD_map_of_lt p1 (fun q => q.num.natAbs * (D1 / q.den)) a.1 (0 : ℚ) (0 : ℕ) ha]
    exact cast_scale_rat (hp1_nn a) (den_dvd_prod_map_den (getD_mem_of_lt p1 a.1 0 ha))
  have hP2_cast : ∀ b : Fin n, (P2.getD b.1 0 : ℚ) = (D2 : ℚ) * p2.getD b.1 0 := fun b => by
    have hb : b.1 < p2.length := by rw [hp2_len]; exact b.2
    dsimp only [P2]
    rw [getD_map_of_lt p2 (fun q => q.num.natAbs * (D2 / q.den)) b.1 (0 : ℚ) (0 : ℕ) hb]
    exact cast_scale_rat (hp2_nn b) (den_dvd_prod_map_den (getD_mem_of_lt p2 b.1 0 hb))
  have hP1_sum : ∑ a : Fin n, P1.getD a.1 0 = D1 := by
    apply (Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℚ))
    rw [Nat.cast_sum]
    simp_rw [hP1_cast]
    rw [← Finset.mul_sum, hp1_sum, mul_one]
  have hP2_sum : ∑ b : Fin n, P2.getD b.1 0 = D2 := by
    apply (Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℚ))
    rw [Nat.cast_sum]
    simp_rw [hP2_cast]
    rw [← Finset.mul_sum, hp2_sum, mul_one]
  let R : Fin n → ℕ := fun a => P1.getD a.1 0 * D2
  let C : Fin n → ℕ := fun b => D1 * P2.getD b.1 0
  have hR_cast : ∀ a : Fin n, (R a : ℚ) = (D : ℚ) * p1.getD a.1 0 := fun a => by
    dsimp only [R, D]
    rw [Nat.cast_mul, Nat.cast_mul, hP1_cast a]
    ring
  have hC_cast : ∀ b : Fin n, (C b : ℚ) = (D : ℚ) * p2.getD b.1 0 := fun b => by
    dsimp only [C, D]
    rw [Nat.cast_mul, Nat.cast_mul, hP2_cast b]
    ring
  have hR_sum : ∑ a : Fin n, R a = D := by
    dsimp only [R, D]
    rw [← Finset.sum_mul, hP1_sum]
  have hRC_le : ∀ k : Fin n, R k + C k ≤ D := fun k => by
    have hq : ((R k + C k : ℕ) : ℚ) ≤ (D : ℚ) := by
      rw [Nat.cast_add, hR_cast k, hC_cast k, ← mul_add]
      exact mul_le_of_le_one_right (Nat.cast_nonneg D) (hp_le1 k)
    exact Nat.cast_le.mp hq
  have hinit_row : ∀ u : Fin n, ∑ v : Fin n, (initMat P1 P2).getD (u.1 * n + v.1) 0 = R u := by
    intro u
    have hc : ∀ v : Fin n, (initMat P1 P2).getD (u.1 * n + v.1) 0 =
        P1.getD u.1 0 * P2.getD v.1 0 := fun v => initMat_getD hP1_len u.2 v.2
    simp_rw [hc]
    rw [← Finset.mul_sum, hP2_sum]
  have hinit_col : ∀ v : Fin n, ∑ u : Fin n, (initMat P1 P2).getD (u.1 * n + v.1) 0 = C v := by
    intro v
    have hc : ∀ u : Fin n, (initMat P1 P2).getD (u.1 * n + v.1) 0 =
        P1.getD u.1 0 * P2.getD v.1 0 := fun u => initMat_getD hP1_len u.2 v.2
    simp_rw [hc]
    rw [← Finset.sum_mul, hP1_sum]
  obtain ⟨⟨_, hN_row, hN_col⟩, hN_diag⟩ :
      MatInv n R C N ∧ ∀ k : Fin n, N.getD (k.1 * n + k.1) 0 = 0 :=
    elimDiag_spec hP1_len hinit_row hinit_col hR_sum hRC_le
  refine ⟨hP1_len, ?_, ?_, ?_⟩
  · intro a
    dsimp only [w]
    rw [hN_diag a, Nat.cast_zero, zero_div]
  · intro a
    dsimp only [w]
    rw [← Finset.sum_div, ← Nat.cast_sum, hN_row a, hR_cast a, mul_div_cancel_left₀ _ hD_ne]
  · intro b
    dsimp only [w]
    rw [← Finset.sum_div, ← Nat.cast_sum, hN_col b, hC_cast b, mul_div_cancel_left₀ _ hD_ne]

/-- The constructive rational LP solver `lpSolve` always returns a feasible solution to the
`r⁰ = (M, W - M)` marginal-matching LP on `R0LPInput`. -/
theorem lpSolve_feasible (inp : ClmDControls.R0LPInput) :
    ClmDControls.IsR0LPFeasibleSolution inp.1.n inp.1.d inp.1.i (lpSolve inp) := by
  rcases inp with ⟨⟨n, d, hd_nn, hd_sum, i, hi_pos⟩, hW_lo, hd_le_M⟩
  let ds : List ℚ := (allVertices n).map d
  let iIdx : ℕ := vertexIdx i
  let W : ℚ := 1 - d i
  let rv : List (Option (Fin n)) := rivalVertices n i
  have hds_len : ds.length = n + 1 := by dsimp only [ds]; rw [List.length_map, allVertices_length]
  have hds_get : ∀ j < n + 1, ds.getD j 0 = d ((allVertices n).getD j none) := fun j hj =>
    getD_map_of_lt (allVertices n) d j none 0 (by rwa [allVertices_length])
  have hW_raw : 1 - ds.getD iIdx 0 = W := by
    dsimp only [iIdx, W]
    rw [hds_get (vertexIdx i) (vertexIdx_lt i), allVertices_getD_vertexIdx]
  let dr : List ℚ := (rivalIdxsRaw ds.length iIdx).map fun j => ds.getD j 0
  have hdr_eq : dr = rv.map d := by
    dsimp only [dr, rv, iIdx]
    rw [hds_len, ← rivalIdxsRaw_map_allVertices n i, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hjlt : j < n + 1 := by
      simp only [rivalIdxsRaw, List.mem_filter, List.mem_range] at hj
      exact hj.1
    exact hds_get j hjlt
  have hrv_len : rv.length = n := rivalVertices_length n i
  have hrv_nd : rv.Nodup := rivalVertices_nodup n i
  have hdr_len : dr.length = n := by rw [hdr_eq, List.length_map, hrv_len]
  have hdr_get : ∀ a : Fin n, dr.getD a.1 0 = d (rv.getD a.1 none) := fun a => by
    rw [hdr_eq]
    exact getD_map_of_lt rv d a.1 none 0 (by rw [hrv_len]; exact a.2)
  have hdr_nn : ∀ a : Fin n, 0 ≤ dr.getD a.1 0 := fun a => by
    rw [hdr_get a]; exact hd_nn _
  have hdr_le_M : ∀ a : Fin n, dr.getD a.1 0 ≤ sec7MQ := fun a => by
    rw [hdr_get a]
    refine hd_le_M _ ?_
    exact mem_rivalVertices.mp (getD_mem_of_lt rv a.1 none (by rw [hrv_len]; exact a.2))
  have hrv_fs : rv.toFinset = Finset.univ.erase i := rivalVertices_toFinset n i
  have hdr_sum : ∑ a : Fin n, dr.getD a.1 0 = W := by
    rw [← list_sum_eq_sum_fin dr hdr_len, hdr_eq, sum_map_eq_sum_toFinset hrv_nd d,
      hrv_fs, Finset.sum_erase_eq_sub (Finset.mem_univ i), hd_sum]
  have hW_hi : W < 2 * sec7MQ := by
    have hM : (1 : ℚ) < 2 * sec7MQ := by norm_num [sec7MQ]
    dsimp only [W]
    linarith only [hi_pos, hM]
  let p1 : List ℚ := (r0MarginalsRaw dr W).1
  let p2 : List ℚ := (r0MarginalsRaw dr W).2
  obtain ⟨hp1_len, hp2_len, hp1_nn, hp2_nn, hp_le1, hp1_sum, hp2_sum, hp_marg⟩ :
      p1.length = n ∧
      p2.length = n ∧
      (∀ a : Fin n, 0 ≤ p1.getD a.1 0) ∧
      (∀ a : Fin n, 0 ≤ p2.getD a.1 0) ∧
      (∀ a : Fin n, p1.getD a.1 0 + p2.getD a.1 0 ≤ 1) ∧
      (∑ a : Fin n, p1.getD a.1 0 = 1) ∧
      (∑ a : Fin n, p2.getD a.1 0 = 1) ∧
      (∀ a : Fin n, sec7MQ * p1.getD a.1 0 + (W - sec7MQ) * p2.getD a.1 0 = dr.getD a.1 0) :=
    r0MarginalsRaw_spec dr W hdr_len hdr_nn hdr_le_M hdr_sum hW_lo hW_hi
  let D1 : ℕ := (p1.map Rat.den).prod
  let D2 : ℕ := (p2.map Rat.den).prod
  let D : ℕ := D1 * D2
  let P1 : List ℕ := p1.map fun q => q.num.natAbs * (D1 / q.den)
  let P2 : List ℕ := p2.map fun q => q.num.natAbs * (D2 / q.den)
  let N : List ℕ := elimDiag P1 P2
  let w : ℕ → ℕ → ℚ := fun a b => (N.getD (a * n + b) 0 : ℚ) / (D : ℚ)
  obtain ⟨hP1_len, hw_diag, hw_row, hw_col⟩ :
      P1.length = n ∧
      (∀ a : Fin n, w a.1 a.1 = 0) ∧
      (∀ a : Fin n, ∑ b : Fin n, w a.1 b.1 = p1.getD a.1 0) ∧
      (∀ b : Fin n, ∑ a : Fin n, w a.1 b.1 = p2.getD b.1 0) :=
    coupling_of_marginals p1 p2 hp1_len hp2_len hp1_nn hp2_nn hp_le1 hp1_sum hp2_sum
  have hlp_eq : lpSolve ⟨⟨n, d, hd_nn, hd_sum, i, hi_pos⟩, hW_lo, hd_le_M⟩ =
      (offDiagPairsRaw n).map (fun ab => w ab.1 ab.2) :=
    (lpSolveRaw_eq_of_W ds iIdx W hW_raw).trans (offDiag_weights_congr N D hP1_len)
  dsimp only
  rw [hlp_eq]
  exact feasible_of_coupling d i (fun a => p1.getD a.1 0) (fun b => p2.getD b.1 0) w
    (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    hw_diag hw_row hw_col hp1_sum (fun a => (hp_marg a).trans (hdr_get a))

end UL.Proof_clm_d_controls.RaceP
