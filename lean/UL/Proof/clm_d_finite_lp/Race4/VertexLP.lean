import Mathlib

set_option autoImplicit false

namespace UL.Proof_clm_d_finite_lp.Race4.VertexLP

/-! ### Bounded Rational LP Solver via Gauss-Jordan + Vertex Enumeration in Fixed Dimension -/

/-- Evaluate a rational linear form `∑_{j < K} row[j] * x[j]` over any `CommRing F`. -/
def evalRow {F : Type*} [CommRing F] (f : ℚ →+* F) (K : ℕ) (row : List ℚ) (x : Fin K → F) : F :=
  ∑ j : Fin K, f (row.getD j.1 0) * x j

/-- List-based evaluation of a rational linear form over `ℚ`. -/
def evalRowList (K : ℕ) (row x : List ℚ) : ℚ :=
  ((List.range K).map fun j => row.getD j 0 * x.getD j 0).sum

/-- Inequality satisfaction `∀ (row, rhs) ∈ ineqs, evalRow f K row x ≤ f rhs`. -/
def Satisfies {F : Type*} [CommRing F] [LE F] (f : ℚ →+* F) (K : ℕ)
    (ineqs : List (List ℚ × ℚ)) (x : Fin K → F) : Prop :=
  ∀ c ∈ ineqs, evalRow f K c.1 x ≤ f c.2

lemma sum_range_eq_fin {F : Type*} [AddCommMonoid F] (K : ℕ) (g : ℕ → F) :
    ((List.range K).map g).sum = ∑ j : Fin K, g j.1 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

lemma evalRowList_eq (K : ℕ) (row xList : List ℚ) (x : Fin K → ℚ)
    (hx : ∀ j : Fin K, xList.getD j.1 0 = x j) :
    evalRowList K row xList = evalRow (RingHom.id ℚ) K row x := by
  unfold evalRowList evalRow
  rw [sum_range_eq_fin]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [RingHom.id_apply, hx j]

lemma evalRow_add {F : Type*} [CommRing F] (f : ℚ →+* F) (K : ℕ) (row : List ℚ)
    (x y : Fin K → F) :
    evalRow f K row (x + y) = evalRow f K row x + evalRow f K row y := by
  simp only [evalRow, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma evalRow_smul {F : Type*} [CommRing F] (f : ℚ →+* F) (K : ℕ) (row : List ℚ)
    (t : F) (x : Fin K → F) :
    evalRow f K row (t • x) = t * evalRow f K row x := by
  simp only [evalRow, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Swap rows `i` and `j` in a list of rows. -/
def swapRows (mat : List (List ℚ)) (i j : ℕ) : List (List ℚ) :=
  (List.range mat.length).map fun k =>
    if k = i then mat.getD j [] else if k = j then mat.getD i [] else mat.getD k []

lemma swapRows_length (mat : List (List ℚ)) (i j : ℕ) :
    (swapRows mat i j).length = mat.length := by
  simp [swapRows]

lemma getD_swapRows (mat : List (List ℚ)) (i j k : ℕ) (hk : k < mat.length) :
    (swapRows mat i j).getD k [] =
      if k = i then mat.getD j [] else if k = j then mat.getD i [] else mat.getD k [] := by
  simp only [swapRows, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

lemma mem_swapRows_iff (mat : List (List ℚ)) {i j : ℕ} (hi : i < mat.length) (hj : j < mat.length)
    (r : List ℚ) : r ∈ swapRows mat i j ↔ r ∈ mat := by
  simp only [swapRows, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    split_ifs with hki hkj
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
  · intro hr
    rw [List.mem_iff_getElem] at hr
    rcases hr with ⟨k, hk, rfl⟩
    by_cases hki : k = i
    · subst hki
      refine ⟨j, hj, ?_⟩
      split_ifs with hji hjj
      · subst hji; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      · contradiction
    · by_cases hkj : k = j
      · subst hkj
        refine ⟨i, hi, ?_⟩
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      · refine ⟨k, hk, ?_⟩
        simp [hki, hkj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

lemma getD_zipWith_eq {α β γ : Type*} (f : α → β → γ) (l₁ : List α) (l₂ : List β)
    (a₀ : α) (b₀ : β) (c₀ : γ) (h0 : f a₀ b₀ = c₀) (hle : l₁.length = l₂.length) (j : ℕ) :
    (List.zipWith f l₁ l₂).getD j c₀ = f (l₁.getD j a₀) (l₂.getD j b₀) := by
  induction l₁ generalizing l₂ j with
  | nil =>
    cases l₂ with
    | nil => simp [h0]
    | cons _ _ => simp at hle
  | cons x xs ih =>
    cases l₂ with
    | nil => simp at hle
    | cons y ys =>
      cases j with
      | zero => simp
      | succ k => simp only [List.zipWith_cons_cons, List.getD_cons_succ]; exact ih ys (by simpa using hle) k

lemma getD_map_rat (l : List ℚ) (f : ℚ → ℚ) (hf : f 0 = 0) (j : ℕ) :
    (l.map f).getD j 0 = f (l.getD j 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> simp [hf]

/-- Structural validity of an augmented `K × (K + 1)` matrix. -/
def MatValid (K : ℕ) (mat : List (List ℚ)) : Prop :=
  mat.length = K ∧ ∀ r ∈ mat, r.length = K + 1

lemma matValid_getD_length {K : ℕ} {mat : List (List ℚ)} (hm : MatValid K mat) {i : ℕ}
    (hi : i < K) : (mat.getD i []).length = K + 1 := by
  have hi' : i < mat.length := hm.1 ▸ hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  exact hm.2 _ (List.getElem_mem hi')

lemma getD_mem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

/-- Row satisfaction `∑_{j < K} r[j] * x[j] = r[K]` over a field/ring `F`. -/
def RowSat {F : Type*} [CommRing F] (f : ℚ →+* F) (K : ℕ) (r : List ℚ) (x : Fin K → F) : Prop :=
  evalRow f K r x = f (r.getD K 0)

/-- Matrix satisfaction `∀ r ∈ mat, RowSat f K r x`. -/
def MatSat {F : Type*} [CommRing F] (f : ℚ →+* F) (K : ℕ) (mat : List (List ℚ))
    (x : Fin K → F) : Prop :=
  ∀ r ∈ mat, RowSat f K r x

/-- Reduced row echelon property on columns `0 .. upto - 1`. -/
def IsEchelonUpTo (K upto : ℕ) (mat : List (List ℚ)) : Prop :=
  ∀ i < K, ∀ j < upto, (mat.getD i []).getD j 0 = if i = j then 1 else 0

/-- Single Gauss-Jordan pivot step at column `col`. -/
def gjStep (K col : ℕ) (mat : List (List ℚ)) : Option (List (List ℚ)) :=
  match (List.range K).find? (fun i => decide (col ≤ i) && decide ((mat.getD i []).getD col 0 ≠ 0)) with
  | none => none
  | some p =>
    let mat1 := swapRows mat col p
    let pivRow := mat1.getD col []
    let piv := pivRow.getD col 0
    let normPiv := pivRow.map (· / piv)
    let mat2 := (List.range K).map fun i =>
      if i = col then normPiv
      else
        let r := mat1.getD i []
        let fac := r.getD col 0
        List.zipWith (fun a b => a - fac * b) r normPiv
    some mat2

/-- Iterate Gauss-Jordan elimination over columns `cols`. -/
def gjLoop (K : ℕ) : List ℕ → List (List ℚ) → Option (List (List ℚ))
  | [], mat => some mat
  | col :: cols, mat =>
    match gjStep K col mat with
    | none => none
    | some mat' => gjLoop K cols mat'

/-- Solve a `K × (K + 1)` augmented linear system over `ℚ`. -/
def gaussJordanSolve (K : ℕ) (mat : List (List ℚ)) : Option (List ℚ) :=
  match gjLoop K (List.range K) mat with
  | none => none
  | some res => some ((List.range K).map fun i => (res.getD i []).getD K 0)

lemma gjStep_valid {K col : ℕ} {mat mat' : List (List ℚ)} (hcol : col < K)
    (hm : MatValid K mat) (hstep : gjStep K col mat = some mat') : MatValid K mat' := by
  unfold gjStep at hstep
  cases hfind : (List.range K).find?
      (fun i => decide (col ≤ i) && decide ((mat.getD i []).getD col 0 ≠ 0)) with
  | none => rw [hfind] at hstep; simp at hstep
  | some p =>
    rw [hfind] at hstep
    simp only [Option.some.injEq] at hstep
    subst hstep
    have hp_mem : p ∈ List.range K := List.mem_of_find?_eq_some hfind
    have hp : p < K := List.mem_range.mp hp_mem
    have hmat1 : MatValid K (swapRows mat col p) := by
      refine ⟨by rw [swapRows_length, hm.1], fun r hr => ?_⟩
      rw [mem_swapRows_iff mat (hm.1 ▸ hcol) (hm.1 ▸ hp)] at hr
      exact hm.2 r hr
    have hpiv_len : (swapRows mat col p |>.getD col []).length = K + 1 :=
      matValid_getD_length hmat1 hcol
    refine ⟨by simp, fun r hr => ?_⟩
    simp only [List.mem_map, List.mem_range] at hr
    rcases hr with ⟨i, hi, rfl⟩
    by_cases hic : i = col
    · subst hic; simpa [hpiv_len]
    · have hi_len : (swapRows mat col p |>.getD i []).length = K + 1 :=
        matValid_getD_length hmat1 hi
      rw [if_neg hic, List.length_zipWith, List.length_map, hi_len, hpiv_len]
      exact min_self _

lemma gjStep_matSat_iff {F : Type*} [Field F] (f : ℚ →+* F) {K col : ℕ}
    {mat mat' : List (List ℚ)} (hcol : col < K) (hm : MatValid K mat)
    (hstep : gjStep K col mat = some mat') (x : Fin K → F) :
    MatSat f K mat x ↔ MatSat f K mat' x := by
  unfold gjStep at hstep
  cases hfind : (List.range K).find?
      (fun i => decide (col ≤ i) && decide ((mat.getD i []).getD col 0 ≠ 0)) with
  | none => rw [hfind] at hstep; simp at hstep
  | some p =>
    rw [hfind] at hstep
    simp only [Option.some.injEq] at hstep
    subst hstep
    have hp_mem := List.mem_of_find?_eq_some hfind
    have hp : p < K := List.mem_range.mp hp_mem
    have hp_spec := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_spec
    let mat1 := swapRows mat col p
    have hmat1_len : mat1.length = K := by rw [swapRows_length, hm.1]
    have hmat1_sat : MatSat f K mat x ↔ MatSat f K mat1 x := by
      constructor
      · intro h r hr
        exact h r ((mem_swapRows_iff mat (hm.1 ▸ hcol) (hm.1 ▸ hp) r).mp hr)
      · intro h r hr
        exact h r ((mem_swapRows_iff mat (hm.1 ▸ hcol) (hm.1 ▸ hp) r).mpr hr)
    have hmat1_val : MatValid K mat1 := by
      refine ⟨hmat1_len, fun r hr => ?_⟩
      rw [mem_swapRows_iff mat (hm.1 ▸ hcol) (hm.1 ▸ hp)] at hr
      exact hm.2 r hr
    let pivRow := mat1.getD col []
    let piv := pivRow.getD col 0
    have hpiv_eq : pivRow = mat.getD p [] := by
      simp only [pivRow, mat1, getD_swapRows mat col p col (hm.1 ▸ hcol), ↓reduceIte]
    have hpiv_ne : piv ≠ 0 := by
      simpa [piv, hpiv_eq] using hp_spec.2
    have hpiv_len : pivRow.length = K + 1 := matValid_getD_length hmat1_val hcol
    let normPiv := pivRow.map (· / piv)
    have hnorm_len : normPiv.length = K + 1 := by simp [normPiv, hpiv_len]
    have hnorm_sat : RowSat f K pivRow x ↔ RowSat f K normPiv x := by
      have hmap_get : ∀ j : ℕ, normPiv.getD j 0 = pivRow.getD j 0 / piv := fun j =>
        getD_map_rat pivRow (· / piv) (zero_div piv) j
      simp only [RowSat, evalRow, hmap_get]
      have hdiv : ∀ j : Fin K, f (pivRow.getD j.1 0 / piv) = f (pivRow.getD j.1 0) / f piv :=
        fun j => map_div₀ f _ _
      simp only [hdiv, map_div₀]
      have hfp : f piv ≠ 0 := (map_ne_zero f).mpr hpiv_ne
      have hsum : (∑ j : Fin K, f (pivRow.getD j.1 0) / f piv * x j) =
          (∑ j : Fin K, f (pivRow.getD j.1 0) * x j) / f piv := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, div_eq_div_iff hfp hfp]
      constructor <;> intro h
      · rw [h]
      · exact mul_right_cancel₀ hfp h
    have hzip_sat : ∀ (r : List ℚ), r.length = K + 1 → RowSat f K normPiv x →
        (RowSat f K r x ↔
          RowSat f K (List.zipWith (fun a b => a - r.getD col 0 * b) r normPiv) x) := by
      intro r hrlen hnp
      simp only [RowSat, evalRow]
      have hzip : ∀ k : ℕ,
          (List.zipWith (fun a b => a - r.getD col 0 * b) r normPiv).getD k 0 =
            r.getD k 0 - r.getD col 0 * normPiv.getD k 0 := fun k =>
        getD_zipWith_eq (fun a b => a - r.getD col 0 * b) r normPiv 0 0 0 (by ring)
          (by rw [hrlen, hnorm_len]) k
      simp only [hzip, map_sub, map_mul]
      have hsum : (∑ j : Fin K, (f (r.getD j.1 0) - f (r.getD col 0) * f (normPiv.getD j.1 0)) * x j) =
          (∑ j : Fin K, f (r.getD j.1 0) * x j) -
            f (r.getD col 0) * ∑ j : Fin K, f (normPiv.getD j.1 0) * x j := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      simp only [RowSat, evalRow] at hnp
      rw [hnp]
      exact sub_left_inj.symm
    rw [hmat1_sat]
    constructor
    · intro h r hr
      simp only [List.mem_map, List.mem_range] at hr
      rcases hr with ⟨i, hi, rfl⟩
      by_cases hic : i = col
      · rw [if_pos hic]
        exact hnorm_sat.mp (h pivRow (getD_mem_of_lt mat1 [] (hmat1_len ▸ hcol)))
      · rw [if_neg hic]
        have hri_mem := getD_mem_of_lt mat1 [] (hmat1_len ▸ hi)
        have hpiv_mem := getD_mem_of_lt mat1 [] (hmat1_len ▸ hcol)
        exact (hzip_sat _ (hmat1_val.2 _ hri_mem) (hnorm_sat.mp (h _ hpiv_mem))).mp (h _ hri_mem)
    · intro h r hr
      rw [List.mem_iff_getElem] at hr
      rcases hr with ⟨i, hi, rfl⟩
      have hiK : i < K := hmat1_len ▸ hi
      have hnorm_in : normPiv ∈ (List.range K).map fun idx =>
          if idx = col then normPiv else List.zipWith (fun a b => a - (mat1.getD idx []).getD col 0 * b)
            (mat1.getD idx []) normPiv :=
        List.mem_map.mpr ⟨col, List.mem_range.mpr hcol, by simp⟩
      have hnp : RowSat f K normPiv x := h normPiv hnorm_in
      by_cases hic : i = col
      · have hri_eq : mat1[i]'hi = pivRow := by
          subst hic
          simp only [pivRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          rfl
        rw [hri_eq]
        exact hnorm_sat.mpr hnp
      · have hr_in : List.zipWith (fun a b => a - (mat1.getD i []).getD col 0 * b)
            (mat1.getD i []) normPiv ∈ (List.range K).map fun idx =>
            if idx = col then normPiv else List.zipWith (fun a b => a - (mat1.getD idx []).getD col 0 * b)
              (mat1.getD idx []) normPiv :=
          List.mem_map.mpr ⟨i, List.mem_range.mpr hiK, by simp [hic]⟩
        have hri_eq : mat1[i]'hi = mat1.getD i [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
        rw [hri_eq]
        exact (hzip_sat _ (matValid_getD_length hmat1_val hiK) hnp).mpr (h _ hr_in)

lemma gjStep_echelon {K col : ℕ} {mat mat' : List (List ℚ)} (hcol : col < K)
    (hm : MatValid K mat) (hech : IsEchelonUpTo K col mat)
    (hstep : gjStep K col mat = some mat') :
    IsEchelonUpTo K (col + 1) mat' := by
  unfold gjStep at hstep
  cases hfind : (List.range K).find?
      (fun i => decide (col ≤ i) && decide ((mat.getD i []).getD col 0 ≠ 0)) with
  | none => rw [hfind] at hstep; simp at hstep
  | some p =>
    rw [hfind] at hstep
    simp only [Option.some.injEq] at hstep
    subst hstep
    have hp_mem := List.mem_of_find?_eq_some hfind
    have hp : p < K := List.mem_range.mp hp_mem
    have hp_spec := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_spec
    let mat1 := swapRows mat col p
    have hmat1_len : mat1.length = K := by rw [swapRows_length, hm.1]
    have hmat1_val : MatValid K mat1 := by
      refine ⟨hmat1_len, fun r hr => ?_⟩
      rw [mem_swapRows_iff mat (hm.1 ▸ hcol) (hm.1 ▸ hp)] at hr
      exact hm.2 r hr
    let pivRow := mat1.getD col []
    let piv := pivRow.getD col 0
    have hpiv_eq : pivRow = mat.getD p [] := by
      simp only [pivRow, mat1, getD_swapRows mat col p col (hm.1 ▸ hcol), ↓reduceIte]
    have hpiv_ne : piv ≠ 0 := by simpa [piv, hpiv_eq] using hp_spec.2
    have hpiv_len : pivRow.length = K + 1 := matValid_getD_length hmat1_val hcol
    let normPiv := pivRow.map (· / piv)
    have hnorm_len : normPiv.length = K + 1 := by simp [normPiv, hpiv_len]
    have hnorm_lt : ∀ j < col, normPiv.getD j 0 = 0 := by
      intro j hj
      have hm_get : normPiv.getD j 0 = pivRow.getD j 0 / piv :=
        getD_map_rat pivRow (· / piv) (zero_div piv) j
      rw [hm_get, hpiv_eq]
      have hne : p ≠ j := by omega
      rw [hech p hp j hj, if_neg hne, zero_div]
    have hnorm_col : normPiv.getD col 0 = 1 := by
      have hm_get : normPiv.getD col 0 = pivRow.getD col 0 / piv :=
        getD_map_rat pivRow (· / piv) (zero_div piv) col
      rw [hm_get]
      exact div_self hpiv_ne
    have hmat1_lt : ∀ i < K, ∀ j < col, (mat1.getD i []).getD j 0 = if i = j then 1 else 0 := by
      intro i hi j hj
      simp only [mat1, getD_swapRows mat col p i (hm.1 ▸ hi)]
      by_cases hic : i = col
      · rw [if_pos hic]
        have h1 : p ≠ j := by omega
        have h2 : i ≠ j := by omega
        rw [hech p hp j hj, if_neg h1, if_neg h2]
      · by_cases hip : i = p
        · rw [if_neg hic, if_pos hip]
          have h1 : col ≠ j := by omega
          have h2 : i ≠ j := by omega
          rw [hech col hcol j hj, if_neg h1, if_neg h2]
        · rw [if_neg hic, if_neg hip]
          exact hech i hi j hj
    intro i hi j hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some]
    change (((if i = col then normPiv else
      List.zipWith (fun a b => a - (mat1.getD i []).getD col 0 * b) (mat1.getD i []) normPiv))).getD j 0 =
      if i = j then 1 else 0
    by_cases hic : i = col
    · subst hic
      rw [if_pos rfl]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjeq
      · rw [hnorm_lt j hjlt, if_neg (by omega)]
      · subst hjeq; rw [hnorm_col, if_pos rfl]
    · rw [if_neg hic]
      have hzip := getD_zipWith_eq (fun a b => a - (mat1.getD i []).getD col 0 * b)
        (mat1.getD i []) normPiv 0 0 0 (by ring)
        (by rw [matValid_getD_length hmat1_val hi, hnorm_len]) j
      rw [hzip]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjeq
      · rw [hnorm_lt j hjlt, mul_zero, sub_zero, hmat1_lt i hi j hjlt]
      · subst hjeq
        rw [hnorm_col, mul_one, sub_self, if_neg hic]

lemma gjLoop_props {K : ℕ} (k : ℕ) (hk : k ≤ K) (mat mat' : List (List ℚ))
    (hm : MatValid K mat) (hech : IsEchelonUpTo K k mat)
    (hloop : gjLoop K ((List.range K).drop k) mat = some mat') :
    MatValid K mat' ∧ IsEchelonUpTo K K mat' ∧
      ∀ {F : Type} [Field F] (f : ℚ →+* F) (x : Fin K → F),
        MatSat f K mat x ↔ MatSat f K mat' x := by
  have hdrop : ∀ m : ℕ, m ≤ K → ∀ (mat0 : List (List ℚ)),
      MatValid K mat0 → IsEchelonUpTo K (K - m) mat0 →
      ∀ res, gjLoop K ((List.range K).drop (K - m)) mat0 = some res →
      MatValid K res ∧ IsEchelonUpTo K K res ∧
        ∀ {F : Type} [Field F] (f : ℚ →+* F) (x : Fin K → F),
          MatSat f K mat0 x ↔ MatSat f K res x := by
    intro m
    induction m with
    | zero =>
      intro _ mat0 hm0 hech0 res hl
      have hdrop0 : (List.range K).drop (K - 0) = [] := by
        rw [Nat.sub_zero, List.drop_eq_nil_iff]
        simp
      rw [hdrop0, gjLoop] at hl
      simp only [Option.some.injEq] at hl
      subst hl
      exact ⟨hm0, by simpa using hech0, fun _ _ => Iff.rfl⟩
    | succ m ih =>
      intro hmK mat0 hm0 hech0 res hl
      have hlt : K - (m + 1) < K := by omega
      have hdrop_cons : (List.range K).drop (K - (m + 1)) =
          (K - (m + 1)) :: (List.range K).drop (K - m) := by
        have hlen : K - (m + 1) < (List.range K).length := by
          rw [List.length_range]; exact hlt
        rw [List.drop_eq_getElem_cons hlen, List.getElem_range,
          show K - (m + 1) + 1 = K - m by omega]
      rw [hdrop_cons, gjLoop] at hl
      cases hstep : gjStep K (K - (m + 1)) mat0 with
      | none => rw [hstep] at hl; simp at hl
      | some mat1 =>
        rw [hstep] at hl
        have hm1 := gjStep_valid hlt hm0 hstep
        have hech1 : IsEchelonUpTo K (K - m) mat1 := by
          have : K - (m + 1) + 1 = K - m := by omega
          rw [← this]
          exact gjStep_echelon hlt hm0 hech0 hstep
        obtain ⟨hres_v, hres_e, hres_s⟩ := ih (by omega) mat1 hm1 hech1 res hl
        refine ⟨hres_v, hres_e, fun f x => ?_⟩
        exact (gjStep_matSat_iff f hlt hm0 hstep x).trans (hres_s f x)
  have heq : K - (K - k) = k := by omega
  have hsub : K - k ≤ K := by omega
  exact hdrop (K - k) hsub mat hm (by rw [heq]; exact hech) mat' (by rw [heq]; exact hloop)

lemma matSat_of_echelon_full {F : Type*} [Field F] (f : ℚ →+* F) {K : ℕ}
    (res : List (List ℚ)) (hm : MatValid K res) (hech : IsEchelonUpTo K K res) (x : Fin K → F) :
    MatSat f K res x ↔ ∀ i : Fin K, x i = f ((res.getD i.1 []).getD K 0) := by
  have heval_i : ∀ i : Fin K, evalRow f K (res.getD i.1 []) x = x i := by
    intro i
    simp only [evalRow]
    have hterm : ∀ j : Fin K, f ((res.getD i.1 []).getD j.1 0) * x j =
        if j = i then x i else 0 := by
      intro j
      rw [hech i.1 i.2 j.1 j.2]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := fun h => hij h.symm
        have hval : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        simp [hval, hji]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  constructor
  · intro hsat i
    have hmem := getD_mem_of_lt res [] (by rw [hm.1]; exact i.2)
    have hr := hsat (res.getD i.1 []) hmem
    unfold RowSat at hr
    rw [heval_i i] at hr
    exact hr
  · intro hx r hr
    rw [List.mem_iff_getElem] at hr
    rcases hr with ⟨i, hi, rfl⟩
    have hiK : i < K := hm.1 ▸ hi
    have hri : res[i]'hi = res.getD i [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [hri]
    unfold RowSat
    rw [heval_i ⟨i, hiK⟩, hx ⟨i, hiK⟩]

lemma gaussJordanSolve_sound {K : ℕ} {mat : List (List ℚ)} {xs : List ℚ}
    (hm : MatValid K mat) (hsol : gaussJordanSolve K mat = some xs) :
    xs.length = K ∧ MatSat (RingHom.id ℚ) K mat (fun i => xs.getD i.1 0) := by
  unfold gaussJordanSolve at hsol
  cases hl : gjLoop K (List.range K) mat with
  | none => rw [hl] at hsol; simp at hsol
  | some res =>
    rw [hl] at hsol
    simp only [Option.some.injEq] at hsol
    subst hsol
    have hloop : gjLoop K ((List.range K).drop 0) mat = some res := by simpa using hl
    obtain ⟨hm_res, hech_res, hsat_iff⟩ :=
      gjLoop_props 0 (Nat.zero_le K) mat res hm (fun i _ j hj => by omega) hloop
    have hget : ∀ i : Fin K,
        (((List.range K).map fun idx => (res.getD idx []).getD K 0).getD i.1 0) =
          (res.getD i.1 []).getD K 0 := by
      intro i
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2,
        Option.map_some, Option.getD_some]
    refine ⟨by simp, (hsat_iff (RingHom.id ℚ) _).mpr ?_⟩
    exact (matSat_of_echelon_full (RingHom.id ℚ) res hm_res hech_res _).mpr hget

lemma gjStep_ne_none_of_ker {K col : ℕ} (hcol : col < K) (mat : List (List ℚ))
    (hm : MatValid K mat) (hech : IsEchelonUpTo K col mat)
    (hker : ∀ v : Fin K → ℝ, (∀ r ∈ mat, evalRow (Rat.castHom ℝ) K r v = 0) → v = 0) :
    ∃ mat', gjStep K col mat = some mat' := by
  cases hstep : gjStep K col mat with
  | some mat' => exact ⟨mat', rfl⟩
  | none =>
    exfalso
    have hfind_none : (List.range K).find?
        (fun i => decide (col ≤ i) && decide ((mat.getD i []).getD col 0 ≠ 0)) = none := by
      unfold gjStep at hstep
      cases hf : (List.range K).find?
          (fun i => decide (col ≤ i) && decide ((mat.getD i []).getD col 0 ≠ 0)) with
      | none => rfl
      | some p => rw [hf] at hstep; simp at hstep
    have hzero : ∀ i < K, col ≤ i → (mat.getD i []).getD col 0 = 0 := by
      intro i hi hci
      have h := List.find?_eq_none.mp hfind_none i (List.mem_range.mpr hi)
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_not] at h
      exact h hci
    let v : Fin K → ℝ := fun j =>
      if j.1 < col then -((mat.getD j.1 []).getD col 0 : ℝ) else if j.1 = col then 1 else 0
    have hv_ne : v ≠ 0 := by
      intro hv0
      have := congrFun hv0 ⟨col, hcol⟩
      simp [v] at this
    have hv_ker : ∀ r ∈ mat, evalRow (Rat.castHom ℝ) K r v = 0 := by
      intro r hr
      rw [List.mem_iff_getElem] at hr
      rcases hr with ⟨i, hi, rfl⟩
      have hiK : i < K := hm.1 ▸ hi
      have hri : mat[i]'hi = mat.getD i [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      rw [hri]
      unfold evalRow
      by_cases hicol : i < col
      · have hterm : ∀ j : Fin K, (Rat.castHom ℝ) ((mat.getD i []).getD j.1 0) * v j =
            (if j = ⟨i, hiK⟩ then -((mat.getD i []).getD col 0 : ℝ) else 0) +
            (if j = ⟨col, hcol⟩ then ((mat.getD i []).getD col 0 : ℝ) else 0) := by
          intro j
          by_cases hjlt : j.1 < col
          · have hjcol : j ≠ ⟨col, hcol⟩ := fun h => by subst h; simp at hjlt
            rw [hech i hiK j.1 hjlt]
            by_cases hij : j = ⟨i, hiK⟩
            · subst hij; simp [v, hjlt, hjcol]
            · have hij' : i ≠ j.1 := fun h => hij (Fin.ext h.symm)
              simp [hij, hij', hjcol]
          · by_cases hjc : j.1 = col
            · have hjeq : j = ⟨col, hcol⟩ := Fin.ext hjc
              have hji : j ≠ ⟨i, hiK⟩ := fun h => by
                have hv := congrArg Fin.val h
                rw [hjc] at hv
                exact Nat.ne_of_lt hicol hv.symm
              subst hjeq
              simp [v, hji]
            · have hji : j ≠ ⟨i, hiK⟩ := fun h => by
                have hv := congrArg Fin.val h
                dsimp only at hv
                omega
              have hjc' : j ≠ ⟨col, hcol⟩ := fun h => hjc (congrArg Fin.val h)
              simp [v, hjlt, hjc, hji, hjc']
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      · have hci : col ≤ i := Nat.le_of_not_lt hicol
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hjlt : j.1 < col
        · have hij' : i ≠ j.1 := by omega
          rw [hech i hiK j.1 hjlt, if_neg hij']
          simp
        · by_cases hjc : j.1 = col
          · rw [hjc, hzero i hiK hci]
            simp
          · simp [v, hjlt, hjc]
    exact hv_ne (hker v hv_ker)

lemma gaussJordanSolve_complete {K : ℕ} (mat : List (List ℚ)) (hm : MatValid K mat)
    (x₀ : Fin K → ℝ) (hsat : MatSat (Rat.castHom ℝ) K mat x₀)
    (hker : ∀ v : Fin K → ℝ, (∀ r ∈ mat, evalRow (Rat.castHom ℝ) K r v = 0) → v = 0) :
    ∃ xs : List ℚ, gaussJordanSolve K mat = some xs ∧
      ∀ i : Fin K, x₀ i = (xs.getD i.1 0 : ℝ) := by
  have hdrop : ∀ m : ℕ, m ≤ K → ∀ (mat0 : List (List ℚ)),
      MatValid K mat0 → IsEchelonUpTo K (K - m) mat0 →
      MatSat (Rat.castHom ℝ) K mat0 x₀ →
      (∀ v : Fin K → ℝ, (∀ r ∈ mat0, evalRow (Rat.castHom ℝ) K r v = 0) → v = 0) →
      ∃ res, gjLoop K ((List.range K).drop (K - m)) mat0 = some res ∧
        MatValid K res ∧ IsEchelonUpTo K K res ∧ MatSat (Rat.castHom ℝ) K res x₀ := by
    intro m
    induction m with
    | zero =>
      intro _ mat0 hm0 hech0 hsat0 _
      refine ⟨mat0, ?_, hm0, by simpa using hech0, hsat0⟩
      have hdrop0 : (List.range K).drop (K - 0) = [] := by
        rw [Nat.sub_zero, List.drop_eq_nil_iff]
        simp
      rw [hdrop0, gjLoop]
    | succ m ih =>
      intro hmK mat0 hm0 hech0 hsat0 hker0
      have hlt : K - (m + 1) < K := by omega
      have hdrop_cons : (List.range K).drop (K - (m + 1)) =
          (K - (m + 1)) :: (List.range K).drop (K - m) := by
        have hlen : K - (m + 1) < (List.range K).length := by
          rw [List.length_range]; exact hlt
        rw [List.drop_eq_getElem_cons hlen, List.getElem_range,
          show K - (m + 1) + 1 = K - m by omega]
      obtain ⟨mat1, hstep⟩ := gjStep_ne_none_of_ker hlt mat0 hm0 hech0 hker0
      have hm1 := gjStep_valid hlt hm0 hstep
      have hech1 : IsEchelonUpTo K (K - m) mat1 := by
        have : K - (m + 1) + 1 = K - m := by omega
        rw [← this]
        exact gjStep_echelon hlt hm0 hech0 hstep
      have hsat1 : MatSat (Rat.castHom ℝ) K mat1 x₀ :=
        (gjStep_matSat_iff (Rat.castHom ℝ) hlt hm0 hstep x₀).mp hsat0
      have hker1 : ∀ v : Fin K → ℝ, (∀ r ∈ mat1, evalRow (Rat.castHom ℝ) K r v = 0) → v = 0 := by
        intro v hv
        have hv_add : MatSat (Rat.castHom ℝ) K mat1 (x₀ + v) := by
          intro r hr
          unfold RowSat
          rw [evalRow_add, hv r hr, add_zero]
          exact hsat1 r hr
        have hv_add0 := (gjStep_matSat_iff (Rat.castHom ℝ) hlt hm0 hstep (x₀ + v)).mpr hv_add
        apply hker0 v
        intro r hr
        have h1 := hv_add0 r hr
        have h0 := hsat0 r hr
        unfold RowSat at h1 h0
        rw [evalRow_add] at h1
        linarith
      obtain ⟨res, hl, hrv, hre, hrs⟩ := ih (by omega) mat1 hm1 hech1 hsat1 hker1
      refine ⟨res, ?_, hrv, hre, hrs⟩
      rw [hdrop_cons, gjLoop, hstep]
      exact hl
  obtain ⟨res, hloop, hrv, hre, hrs⟩ :=
    hdrop K le_rfl mat hm (fun i _ j hj => by omega) hsat hker
  have hloop' : gjLoop K (List.range K) mat = some res := by simpa using hloop
  refine ⟨(List.range K).map fun i => (res.getD i []).getD K 0, ?_, ?_⟩
  · unfold gaussJordanSolve
    rw [hloop']
  · have hx := (matSat_of_echelon_full (Rat.castHom ℝ) res hrv hre x₀).mp hrs
    intro i
    have hget : (((List.range K).map fun idx => (res.getD idx []).getD K 0).getD i.1 0) =
        (res.getD i.1 []).getD K 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2,
        Option.map_some, Option.getD_some]
    rw [hget]
    exact hx i

/-! ### Bit-Length / Denominator Bounds for Gauss-Jordan -/

/-- Coordinate bound on numerator magnitude and denominator of a rational number. -/
def ratBound (q : ℚ) (B : ℕ) : Prop :=
  q.num.natAbs ≤ B ∧ q.den ≤ B

lemma ratBound_mono {q : ℚ} {B₁ B₂ : ℕ} (h : ratBound q B₁) (hle : B₁ ≤ B₂) :
    ratBound q B₂ :=
  ⟨h.1.trans hle, h.2.trans hle⟩

lemma ratBound_zero {B : ℕ} (hB : 1 ≤ B) : ratBound 0 B := by
  simp [ratBound, hB]

lemma ratBound_of_div {z : ℤ} {d : ℕ} (hd : 0 < d) {q : ℚ} (hq : q = (z : ℚ) / (d : ℚ)) :
    q.num.natAbs ≤ z.natAbs ∧ q.den ≤ d := by
  have h1 : (q.num : ℚ) / (q.den : ℚ) = (z : ℚ) / (d : ℚ) := by
    rw [← hq, Rat.num_div_den]
  have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hmulQ : ((q.num * (d : ℤ) : ℤ) : ℚ) = ((z * (q.den : ℤ) : ℤ) : ℚ) := by
    push_cast
    exact (div_eq_div_iff hqd hdq).mp h1
  have hmulZ : q.num * (d : ℤ) = z * (q.den : ℤ) := Int.cast_injective hmulQ
  have hnat : q.num.natAbs * d = z.natAbs * q.den := by
    have := congrArg Int.natAbs hmulZ
    simpa [Int.natAbs_mul] using this
  have hden_dvd : q.den ∣ d := by
    have hdvd : q.den ∣ q.num.natAbs * d := ⟨z.natAbs, by rw [hnat, mul_comm]⟩
    exact q.reduced.symm.dvd_of_dvd_mul_left hdvd
  have hden_le : q.den ≤ d := Nat.le_of_dvd hd hden_dvd
  have hnum_le : q.num.natAbs ≤ z.natAbs := by
    by_cases hz : z = 0
    · subst hz
      have hq0 : q = 0 := by simpa using hq
      subst hq0; simp
    · have hzpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
      have hdvd : q.num.natAbs ∣ z.natAbs * q.den := ⟨d, hnat.symm⟩
      exact Nat.le_of_dvd hzpos (q.reduced.dvd_of_dvd_mul_right hdvd)
  exact ⟨hnum_le, hden_le⟩

lemma ratBound_mul {a b : ℚ} {B₁ B₂ : ℕ} (ha : ratBound a B₁) (hb : ratBound b B₂) :
    ratBound (a * b) (B₁ * B₂) := by
  have heq : a * b = ((a.num * b.num : ℤ) : ℚ) / ((a.den * b.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    push_cast; ring
  have hd : 0 < a.den * b.den := Nat.mul_pos a.den_nz.bot_lt b.den_nz.bot_lt
  obtain ⟨h1, h2⟩ := ratBound_of_div hd heq
  refine ⟨h1.trans ?_, h2.trans (Nat.mul_le_mul ha.2 hb.2)⟩
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul ha.1 hb.1

lemma ratBound_div {a b : ℚ} {B₁ B₂ : ℕ} (ha : ratBound a B₁) (hb : ratBound b B₂) (hb0 : b ≠ 0) :
    ratBound (a / b) (B₁ * B₂) := by
  have hbnum : b.num ≠ 0 := Rat.num_ne_zero.mpr hb0
  have hb_abs : 0 < b.num.natAbs := Int.natAbs_pos.mpr hbnum
  have heq : a / b = ((a.num * (if 0 ≤ b.num then (b.den : ℤ) else -(b.den : ℤ)) : ℤ) : ℚ) /
      ((a.den * b.num.natAbs : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    have hbn : (b.num.natAbs : ℚ) = if 0 ≤ b.num then (b.num : ℚ) else -(b.num : ℚ) := by
      split_ifs with h
      · have hz : (b.num.natAbs : ℤ) = b.num := Int.natAbs_of_nonneg h
        have hzq := congrArg (Int.cast (R := ℚ)) hz
        simpa only [Int.cast_natCast] using hzq
      · have hneg : b.num ≤ 0 := le_of_not_ge h
        have hz : (b.num.natAbs : ℤ) = -b.num := Int.ofNat_natAbs_of_nonpos hneg
        have hzq := congrArg (Int.cast (R := ℚ)) hz
        simpa only [Int.cast_natCast, Int.cast_neg] using hzq
    have hden_ne : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have hnum_ne : (b.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hbnum
    have aden_ne : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    split_ifs with h
    · push_cast; rw [hbn, if_pos h]; field_simp
    · push_cast; rw [hbn, if_neg h]; field_simp
  have hd : 0 < a.den * b.num.natAbs := Nat.mul_pos a.den_nz.bot_lt hb_abs
  obtain ⟨h1, h2⟩ := ratBound_of_div hd heq
  refine ⟨h1.trans ?_, h2.trans (Nat.mul_le_mul ha.2 hb.1)⟩
  rw [Int.natAbs_mul]
  have hsign : (if 0 ≤ b.num then (b.den : ℤ) else -(b.den : ℤ)).natAbs = b.den := by
    split_ifs <;> simp
  rw [hsign]
  exact Nat.mul_le_mul ha.1 hb.2

lemma ratBound_sub {a b : ℚ} {B₁ B₂ : ℕ} (ha : ratBound a B₁) (hb : ratBound b B₂) :
    ratBound (a - b) (B₁ * B₂ + B₂ * B₁) := by
  have heq : a - b = ((a.num * (b.den : ℤ) - b.num * (a.den : ℤ) : ℤ) : ℚ) /
      ((a.den * b.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    have h1 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have h2 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    push_cast; field_simp
  have hd : 0 < a.den * b.den := Nat.mul_pos a.den_nz.bot_lt b.den_nz.bot_lt
  obtain ⟨h1, h2⟩ := ratBound_of_div hd heq
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · have htri : (a.num * (b.den : ℤ) - b.num * (a.den : ℤ)).natAbs ≤
        (a.num * (b.den : ℤ)).natAbs + (b.num * (a.den : ℤ)).natAbs :=
      Int.natAbs_sub_le _ _
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
    exact htri.trans (Nat.add_le_add (Nat.mul_le_mul ha.1 hb.2) (Nat.mul_le_mul hb.1 ha.2))
  · exact (Nat.mul_le_mul ha.2 hb.2).trans (Nat.le_add_right _ _)

lemma gjStep_ratBound {K col B : ℕ} (hB : 1 ≤ B) {mat mat' : List (List ℚ)}
    (hm : MatValid K mat) (hcol : col < K)
    (hb : ∀ r ∈ mat, ∀ q ∈ r, ratBound q B)
    (hstep : gjStep K col mat = some mat') :
    ∀ r ∈ mat', ∀ q ∈ r, ratBound q (2 * B ^ 4) := by
  unfold gjStep at hstep
  cases hfind : (List.range K).find?
      (fun i => decide (col ≤ i) && decide ((mat.getD i []).getD col 0 ≠ 0)) with
  | none => rw [hfind] at hstep; simp at hstep
  | some p =>
    rw [hfind] at hstep
    simp only [Option.some.injEq] at hstep
    subst hstep
    have hp : p < K := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hp_spec := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_spec
    let mat1 := swapRows mat col p
    have hmat1_len : mat1.length = K := by rw [swapRows_length, hm.1]
    have hb1 : ∀ r ∈ mat1, ∀ q ∈ r, ratBound q B := by
      intro r hr q hq
      rw [mem_swapRows_iff mat (hm.1 ▸ hcol) (hm.1 ▸ hp)] at hr
      exact hb r hr q hq
    have hb_getD : ∀ i < K, ∀ q ∈ mat1.getD i [], ratBound q B := fun i hi =>
      hb1 _ (getD_mem_of_lt mat1 [] (hmat1_len ▸ hi))
    have hgetD_bound : ∀ i < K, ∀ j, ratBound ((mat1.getD i []).getD j 0) B := by
      intro i hi j
      by_cases hj : j < (mat1.getD i []).length
      · exact hb_getD i hi _ (getD_mem_of_lt _ 0 hj)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
        exact ratBound_zero hB
    let pivRow := mat1.getD col []
    let piv := pivRow.getD col 0
    have hpiv_eq : pivRow = mat.getD p [] := by
      simp only [pivRow, mat1, getD_swapRows mat col p col (hm.1 ▸ hcol), ↓reduceIte]
    have hpiv_ne : piv ≠ 0 := by simpa [piv, hpiv_eq] using hp_spec.2
    have hpiv_b : ratBound piv B := hgetD_bound col hcol col
    let normPiv := pivRow.map (· / piv)
    have hnorm_b : ∀ q ∈ normPiv, ratBound q (B ^ 2) := by
      intro q hq
      simp only [normPiv, List.mem_map] at hq
      rcases hq with ⟨a, ha, rfl⟩
      have := ratBound_div (hb_getD col hcol a ha) hpiv_b hpiv_ne
      simpa [sq] using this
    have hB_pow : B ^ 2 ≤ 2 * B ^ 4 := by
      have h1 : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by omega)
      omega
    intro r hr q hq
    simp only [List.mem_map, List.mem_range] at hr
    rcases hr with ⟨i, hi, rfl⟩
    by_cases hic : i = col
    · rw [if_pos hic] at hq
      exact ratBound_mono (hnorm_b q hq) hB_pow
    · rw [if_neg hic] at hq
      change q ∈ List.zipWith (fun a b => a - (mat1.getD i []).getD col 0 * b)
        (mat1.getD i []) normPiv at hq
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hq
      rw [List.getElem_zipWith]
      have hidx_len := hidx
      rw [List.length_zipWith] at hidx_len
      have ha_b := hb_getD i hi _ (List.getElem_mem (show idx < (mat1.getD i []).length by omega))
      have hb_b := hnorm_b _ (List.getElem_mem (show idx < normPiv.length by omega))
      have hfac_b := hgetD_bound i hi col
      have hmul_b := ratBound_mul hfac_b hb_b
      have hsub_b := ratBound_sub ha_b hmul_b
      have hbd : B * (B * B ^ 2) + B * B ^ 2 * B ≤ 2 * B ^ 4 := by
        have : B * (B * B ^ 2) + B * B ^ 2 * B = 2 * B ^ 4 := by ring
        omega
      exact ratBound_mono hsub_b hbd

lemma gjLoop_ratBound {K B : ℕ} (hB : 1 ≤ B) (k : ℕ) (hk : k ≤ K)
    {mat res : List (List ℚ)} (hm : MatValid K mat)
    (hb : ∀ r ∈ mat, ∀ q ∈ r, ratBound q B)
    (hloop : gjLoop K ((List.range K).drop k) mat = some res) :
    ∀ r ∈ res, ∀ q ∈ r, ratBound q ((2 * B) ^ (4 ^ (K - k))) := by
  have hdrop : ∀ m : ℕ, m ≤ K → ∀ B0 : ℕ, 1 ≤ B0 → ∀ (mat0 : List (List ℚ)),
      MatValid K mat0 → (∀ r ∈ mat0, ∀ q ∈ r, ratBound q B0) →
      ∀ res', gjLoop K ((List.range K).drop (K - m)) mat0 = some res' →
      ∀ r ∈ res', ∀ q ∈ r, ratBound q ((2 * B0) ^ (4 ^ m)) := by
    intro m
    induction m with
    | zero =>
      intro _ B0 hB0 mat0 _ hb0 res' hl r hr q hq
      have hdrop0 : (List.range K).drop (K - 0) = [] := by
        rw [Nat.sub_zero, List.drop_eq_nil_iff]
        simp
      rw [hdrop0, gjLoop] at hl
      simp only [Option.some.injEq] at hl
      subst hl
      have hle : B0 ≤ (2 * B0) ^ (4 ^ 0) := by simp; omega
      exact ratBound_mono (hb0 r hr q hq) hle
    | succ m ih =>
      intro hmK B0 hB0 mat0 hm0 hb0 res' hl
      have hlt : K - (m + 1) < K := by omega
      have hdrop_cons : (List.range K).drop (K - (m + 1)) =
          (K - (m + 1)) :: (List.range K).drop (K - m) := by
        have hlen : K - (m + 1) < (List.range K).length := by
          rw [List.length_range]; exact hlt
        rw [List.drop_eq_getElem_cons hlen, List.getElem_range,
          show K - (m + 1) + 1 = K - m by omega]
      rw [hdrop_cons, gjLoop] at hl
      cases hstep : gjStep K (K - (m + 1)) mat0 with
      | none => rw [hstep] at hl; simp at hl
      | some mat1 =>
        rw [hstep] at hl
        have hm1 := gjStep_valid hlt hm0 hstep
        have hb1 := gjStep_ratBound hB0 hm0 hlt hb0 hstep
        have hB1 : 1 ≤ 2 * B0 ^ 4 := by
          have : 1 ≤ B0 ^ 4 := Nat.one_le_pow 4 B0 hB0
          omega
        have hres := ih (by omega) (2 * B0 ^ 4) hB1 mat1 hm1 hb1 res' hl
        intro r hr q hq
        refine ratBound_mono (hres r hr q hq) ?_
        have hbase : 2 * (2 * B0 ^ 4) ≤ (2 * B0) ^ 4 := by
          have : (2 * B0) ^ 4 = 16 * B0 ^ 4 := by ring
          omega
        calc (2 * (2 * B0 ^ 4)) ^ (4 ^ m)
            ≤ ((2 * B0) ^ 4) ^ (4 ^ m) := Nat.pow_le_pow_left hbase _
          _ = (2 * B0) ^ (4 * 4 ^ m) := by rw [← pow_mul]
          _ = (2 * B0) ^ (4 ^ (m + 1)) := by rw [pow_succ']
  have heq : K - (K - k) = k := by omega
  have hsub : K - k ≤ K := by omega
  exact hdrop (K - k) hsub B hB mat hm hb res (by rw [heq]; exact hloop)

/-! ### Bounded LP Solver via Enumeration of `K`-Tuples of Constraints -/

/-- All `k`-tuples of constraints chosen from `ineqs`. -/
def allTuples {α : Type*} (ineqs : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k + 1 => ineqs.flatMap fun c => (allTuples ineqs k).map fun tl => c :: tl

lemma allTuples_length {α : Type*} (ineqs : List α) (k : ℕ) :
    (allTuples ineqs k).length = ineqs.length ^ k := by
  induction k with
  | zero => simp [allTuples]
  | succ k ih =>
    simp [allTuples, List.length_flatMap, ih, pow_succ']

lemma mem_allTuples_iff {α : Type*} (ineqs : List α) (k : ℕ) (eqs : List α) :
    eqs ∈ allTuples ineqs k ↔ eqs.length = k ∧ ∀ c ∈ eqs, c ∈ ineqs := by
  induction k generalizing eqs with
  | zero =>
    simp only [allTuples, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ k ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨c, hc, tl, htl, rfl⟩
      obtain ⟨htl_len, htl_mem⟩ := (ih tl).mp htl
      refine ⟨by simp [htl_len], fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hc
      · exact htl_mem u hu'
    · rintro ⟨hlen, hmem⟩
      cases eqs with
      | nil => simp at hlen
      | cons c tl =>
        refine ⟨c, hmem c (by simp), tl, (ih tl).mpr ⟨by simpa using hlen, fun u hu => hmem u (by simp [hu])⟩, rfl⟩

/-- Convert a `K`-tuple of `(row, rhs)` constraints into an augmented `K × (K + 1)` matrix. -/
def toAugMat (K : ℕ) (eqs : List (List ℚ × ℚ)) : List (List ℚ) :=
  eqs.map fun c => ((List.range K).map fun j => c.1.getD j 0) ++ [c.2]

lemma toAugMat_valid (K : ℕ) {eqs : List (List ℚ × ℚ)} (hlen : eqs.length = K) :
    MatValid K (toAugMat K eqs) := by
  refine ⟨by simp [toAugMat, hlen], fun r hr => ?_⟩
  simp only [toAugMat, List.mem_map] at hr
  rcases hr with ⟨c, _, rfl⟩
  simp

lemma toAugMat_sat_iff {F : Type*} [Field F] (f : ℚ →+* F) (K : ℕ)
    (eqs : List (List ℚ × ℚ)) (x : Fin K → F) :
    MatSat f K (toAugMat K eqs) x ↔ ∀ c ∈ eqs, evalRow f K c.1 x = f c.2 := by
  simp only [MatSat, toAugMat, List.mem_map]
  constructor
  · intro h c hc
    have hr := h _ ⟨c, hc, rfl⟩
    unfold RowSat at hr
    have hrow : evalRow f K (((List.range K).map fun j => c.1.getD j 0) ++ [c.2]) x =
        evalRow f K c.1 x := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [j.2]),
        List.getElem?_map, List.getElem?_range j.2]
      rfl
    have hrhs : ((((List.range K).map fun j => c.1.getD j 0) ++ [c.2]).getD K 0) = c.2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
      simp
    rw [hrow, hrhs] at hr
    exact hr
  · rintro h r ⟨c, hc, rfl⟩
    unfold RowSat
    have hrow : evalRow f K (((List.range K).map fun j => c.1.getD j 0) ++ [c.2]) x =
        evalRow f K c.1 x := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [j.2]),
        List.getElem?_map, List.getElem?_range j.2]
      rfl
    have hrhs : ((((List.range K).map fun j => c.1.getD j 0) ++ [c.2]).getD K 0) = c.2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
      simp
    rw [hrow, hrhs]
    exact h c hc

lemma toAugMat_hom_iff {F : Type*} [Field F] (f : ℚ →+* F) (K : ℕ)
    (eqs : List (List ℚ × ℚ)) (v : Fin K → F) :
    (∀ r ∈ toAugMat K eqs, evalRow f K r v = 0) ↔ ∀ c ∈ eqs, evalRow f K c.1 v = 0 := by
  simp only [toAugMat, List.mem_map]
  constructor
  · intro h c hc
    have hr := h _ ⟨c, hc, rfl⟩
    have hrow : evalRow f K (((List.range K).map fun j => c.1.getD j 0) ++ [c.2]) v =
        evalRow f K c.1 v := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [j.2]),
        List.getElem?_map, List.getElem?_range j.2]
      rfl
    rwa [hrow] at hr
  · rintro h r ⟨c, hc, rfl⟩
    have hrow : evalRow f K (((List.range K).map fun j => c.1.getD j 0) ++ [c.2]) v =
        evalRow f K c.1 v := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [j.2]),
        List.getElem?_map, List.getElem?_range j.2]
      rfl
    rw [hrow]
    exact h c hc

/-- Check whether `x` satisfies every inequality in `ineqs`. -/
def checkAllIneqs (K : ℕ) (ineqs : List (List ℚ × ℚ)) (x : List ℚ) : Bool :=
  ineqs.all fun c => decide (evalRowList K c.1 x ≤ c.2)

/-- Solve a bounded rational LP in `K` variables by vertex enumeration + Gauss-Jordan. -/
def solveBoundedLP (K : ℕ) (ineqs : List (List ℚ × ℚ)) : Option (List ℚ) :=
  (allTuples ineqs K).findSome? fun eqs =>
    match gaussJordanSolve K (toAugMat K eqs) with
    | none => none
    | some x => if checkAllIneqs K ineqs x then some x else none

lemma solveBoundedLP_sound {K : ℕ} {ineqs : List (List ℚ × ℚ)} {xs : List ℚ}
    (hsol : solveBoundedLP K ineqs = some xs) :
    xs.length = K ∧ Satisfies (RingHom.id ℚ) K ineqs (fun j => xs.getD j.1 0) := by
  unfold solveBoundedLP at hsol
  obtain ⟨eqs, heqs, hmatch⟩ := List.exists_of_findSome?_eq_some hsol
  obtain ⟨heqs_len, _⟩ := (mem_allTuples_iff ineqs K eqs).mp heqs
  cases hgj : gaussJordanSolve K (toAugMat K eqs) with
  | none => rw [hgj] at hmatch; simp at hmatch
  | some x =>
    rw [hgj] at hmatch
    dsimp only at hmatch
    by_cases hchk : checkAllIneqs K ineqs x = true
    · rw [if_pos hchk, Option.some.injEq] at hmatch
      subst hmatch
      have hlen := (gaussJordanSolve_sound (toAugMat_valid K heqs_len) hgj).1
      refine ⟨hlen, fun c hc => ?_⟩
      have hdec := List.all_eq_true.mp hchk c hc
      have hle : evalRowList K c.1 x ≤ c.2 := of_decide_eq_true hdec
      rwa [evalRowList_eq K c.1 x (fun j => x.getD j.1 0) (fun _ => rfl)] at hle
    · rw [if_neg hchk] at hmatch; simp at hmatch

lemma solveBoundedLP_ratBound {K B : ℕ} (hB : 1 ≤ B) {ineqs : List (List ℚ × ℚ)}
    (hb : ∀ c ∈ ineqs, (∀ q ∈ c.1, ratBound q B) ∧ ratBound c.2 B)
    {xs : List ℚ} (hsol : solveBoundedLP K ineqs = some xs) :
    ∀ q ∈ xs, ratBound q ((2 * B) ^ (4 ^ K)) := by
  unfold solveBoundedLP at hsol
  obtain ⟨eqs, heqs, hmatch⟩ := List.exists_of_findSome?_eq_some hsol
  obtain ⟨heqs_len, heqs_mem⟩ := (mem_allTuples_iff ineqs K eqs).mp heqs
  cases hgj : gaussJordanSolve K (toAugMat K eqs) with
  | none => rw [hgj] at hmatch; simp at hmatch
  | some x =>
    rw [hgj] at hmatch
    dsimp only at hmatch
    split_ifs at hmatch with hchk
    simp only [Option.some.injEq] at hmatch
    subst hmatch
    have hmat_b : ∀ r ∈ toAugMat K eqs, ∀ q ∈ r, ratBound q B := by
      intro r hr q hq
      simp only [toAugMat, List.mem_map] at hr
      rcases hr with ⟨c, hc, rfl⟩
      have hcb := hb c (heqs_mem c hc)
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hq
      rcases hq with ⟨j, _, rfl⟩ | rfl
      · by_cases hj : j < c.1.length
        · exact hcb.1 _ (getD_mem_of_lt _ 0 hj)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
          exact ratBound_zero hB
      · exact hcb.2
    unfold gaussJordanSolve at hgj
    cases hl : gjLoop K (List.range K) (toAugMat K eqs) with
    | none => rw [hl] at hgj; simp at hgj
    | some res =>
      rw [hl] at hgj
      simp only [Option.some.injEq] at hgj
      subst hgj
      have hloop : gjLoop K ((List.range K).drop 0) (toAugMat K eqs) = some res := by simpa using hl
      have hres_b := gjLoop_ratBound hB 0 (Nat.zero_le K) (toAugMat_valid K heqs_len) hmat_b hloop
      have hloop_props := gjLoop_props 0 (Nat.zero_le K) (toAugMat K eqs) res
        (toAugMat_valid K heqs_len) (fun i _ j hj => by omega) hloop
      have hB' : 1 ≤ (2 * B) ^ (4 ^ K) := Nat.one_le_pow _ _ (by omega)
      intro q hq
      simp only [List.mem_map, List.mem_range] at hq
      rcases hq with ⟨i, hi, rfl⟩
      by_cases hK : K < (res.getD i []).length
      · have hmem := getD_mem_of_lt res [] (hloop_props.1.1 ▸ hi)
        have hmemq := getD_mem_of_lt (res.getD i []) 0 hK
        simpa using hres_b _ hmem _ hmemq
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hK)]
        exact ratBound_zero hB'

private noncomputable def kerLinearMap (K : ℕ) (active : List (List ℚ × ℚ)) :
    (Fin K → ℝ) →ₗ[ℝ] (Fin active.length → ℝ) where
  toFun v r := evalRow (Rat.castHom ℝ) K active[r.1].1 v
  map_add' u v := by
    ext r; simp [evalRow_add]
  map_smul' a v := by
    ext r; simp [evalRow_smul]

lemma solveBoundedLP_complete {K : ℕ} {ineqs : List (List ℚ × ℚ)}
    (hbnd : ∀ y : Fin K → ℝ, Satisfies (Rat.castHom ℝ) K ineqs y → ∀ j : Fin K, 0 ≤ y j ∧ y j ≤ 1)
    (hex : ∃ x₀ : Fin K → ℝ, Satisfies (Rat.castHom ℝ) K ineqs x₀) :
    ∃ xs : List ℚ, solveBoundedLP K ineqs = some xs := by
  classical
  have hstep : ∀ (d : ℕ) (active : List (List ℚ × ℚ)) (x : Fin K → ℝ),
      Satisfies (Rat.castHom ℝ) K ineqs x →
      (∀ c ∈ active, c ∈ ineqs ∧ evalRow (Rat.castHom ℝ) K c.1 x = (c.2 : ℝ)) →
      active.length + Module.finrank ℝ (LinearMap.ker (kerLinearMap K active)) ≤ K →
      Module.finrank ℝ (LinearMap.ker (kerLinearMap K active)) = d →
      ∃ eqs ∈ allTuples ineqs K,
        ∃ xs : List ℚ, gaussJordanSolve K (toAugMat K eqs) = some xs ∧
          checkAllIneqs K ineqs xs = true := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro active x hsat hact hsum hdim
      by_cases hd0 : d = 0
      · subst hd0
        have hker_bot : LinearMap.ker (kerLinearMap K active) = ⊥ :=
          Submodule.finrank_eq_zero.mp hdim
        have hrk := LinearMap.finrank_range_add_finrank_ker (kerLinearMap K active)
        rw [hdim, add_zero, Module.finrank_pi, Fintype.card_fin] at hrk
        have hrange_le : Module.finrank ℝ (LinearMap.range (kerLinearMap K active)) ≤ active.length := by
          have := Submodule.finrank_le (LinearMap.range (kerLinearMap K active))
          simpa [Module.finrank_pi] using this
        have hlen : active.length = K := by omega
        have heqs_mem : active ∈ allTuples ineqs K :=
          (mem_allTuples_iff ineqs K active).mpr ⟨hlen, fun c hc => (hact c hc).1⟩
        have hmat_sat : MatSat (Rat.castHom ℝ) K (toAugMat K active) x :=
          (toAugMat_sat_iff (Rat.castHom ℝ) K active x).mpr fun c hc => (hact c hc).2
        have hmat_ker : ∀ v : Fin K → ℝ,
            (∀ r ∈ toAugMat K active, evalRow (Rat.castHom ℝ) K r v = 0) → v = 0 := by
          intro v hv
          rw [toAugMat_hom_iff] at hv
          have hvker : v ∈ LinearMap.ker (kerLinearMap K active) := by
            rw [LinearMap.mem_ker]
            ext r
            exact hv _ (List.getElem_mem r.2)
          rw [hker_bot] at hvker
          exact hvker
        obtain ⟨xs, hgj, hxs⟩ := gaussJordanSolve_complete (toAugMat K active)
          (toAugMat_valid K hlen) x hmat_sat hmat_ker
        refine ⟨active, heqs_mem, xs, hgj, ?_⟩
        unfold checkAllIneqs
        rw [List.all_eq_true]
        intro c hc
        rw [decide_eq_true_eq]
        have hleR : evalRow (Rat.castHom ℝ) K c.1 x ≤ (c.2 : ℝ) := hsat c hc
        have hx_eq : x = fun j : Fin K => (xs.getD j.1 0 : ℝ) := funext hxs
        rw [hx_eq] at hleR
        have hlhs : evalRow (Rat.castHom ℝ) K c.1 (fun j : Fin K => (xs.getD j.1 0 : ℝ)) =
            ((evalRow (RingHom.id ℚ) K c.1 (fun j : Fin K => xs.getD j.1 0) : ℚ) : ℝ) := by
          simp only [evalRow, RingHom.id_apply]
          push_cast; rfl
        rw [hlhs, Rat.cast_le] at hleR
        rwa [evalRowList_eq K c.1 xs (fun j => xs.getD j.1 0) (fun _ => rfl)]
      · have hpos : 0 < Module.finrank ℝ (LinearMap.ker (kerLinearMap K active)) := by omega
        have hne_bot : LinearMap.ker (kerLinearMap K active) ≠ ⊥ := by
          intro h; rw [h, finrank_bot] at hpos; omega
        obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
        have hv_zero : ∀ c ∈ active, evalRow (Rat.castHom ℝ) K c.1 v = 0 := by
          intro c hc
          rw [List.mem_iff_getElem] at hc
          rcases hc with ⟨idx, hidx, rfl⟩
          have := congrFun (LinearMap.mem_ker.mp hv_ker) ⟨idx, hidx⟩
          exact this
        let s := ineqs.toFinset.filter fun c => 0 < evalRow (Rat.castHom ℝ) K c.1 v
        have hs_ne : s.Nonempty := by
          by_contra hs_empty
          rw [Finset.not_nonempty_iff_eq_empty] at hs_empty
          have hle0 : ∀ c ∈ ineqs, evalRow (Rat.castHom ℝ) K c.1 v ≤ 0 := by
            intro c hc
            by_contra hgt
            push_neg at hgt
            have hmem : c ∈ s := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc, hgt⟩
            rw [hs_empty] at hmem
            cases hmem
          have hex_j : ∃ j₀ : Fin K, v j₀ ≠ 0 := by
            by_contra h0
            push_neg at h0
            exact hv_ne (funext h0)
          obtain ⟨j₀, hj₀⟩ := hex_j
          let t : ℝ := 2 / |v j₀|
          have ht_pos : 0 < t := div_pos (by norm_num) (abs_pos.mpr hj₀)
          have hsat_t : Satisfies (Rat.castHom ℝ) K ineqs (x + t • v) := by
            intro c hc
            rw [evalRow_add, evalRow_smul]
            have h1 := hsat c hc
            have h2 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hle0 c hc)
            linarith
          have hx0 := hbnd x hsat j₀
          have hxt := hbnd (x + t • v) hsat_t j₀
          have hdiff : |(x + t • v) j₀ - x j₀| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hcalc : (x + t • v) j₀ - x j₀ = t * v j₀ := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hcalc, abs_mul, abs_of_pos ht_pos] at hdiff
          have heq2 : t * |v j₀| = 2 := by
            simp only [t]
            rw [div_mul_cancel₀ _ (abs_ne_zero.mpr hj₀)]
          linarith
        let g : List ℚ × ℚ → ℝ := fun c =>
          ((c.2 : ℝ) - evalRow (Rat.castHom ℝ) K c.1 x) / evalRow (Rat.castHom ℝ) K c.1 v
        obtain ⟨cStar, hcStar_mem, hcStar_min⟩ := Finset.exists_min_image s g hs_ne
        have hcStar_ineq : cStar ∈ ineqs := List.mem_toFinset.mp (Finset.mem_filter.mp hcStar_mem).1
        have hcStar_pos : 0 < evalRow (Rat.castHom ℝ) K cStar.1 v :=
          (Finset.mem_filter.mp hcStar_mem).2
        let tStar : ℝ := g cStar
        have htStar_nn : 0 ≤ tStar :=
          div_nonneg (sub_nonneg.mpr (hsat cStar hcStar_ineq)) hcStar_pos.le
        let x' : Fin K → ℝ := x + tStar • v
        have hsat' : Satisfies (Rat.castHom ℝ) K ineqs x' := by
          intro c hc
          rw [evalRow_add, evalRow_smul]
          by_cases hcpos : 0 < evalRow (Rat.castHom ℝ) K c.1 v
          · have hcm : c ∈ s := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc, hcpos⟩
            have hmin := hcStar_min c hcm
            change tStar ≤ ((c.2 : ℝ) - evalRow (Rat.castHom ℝ) K c.1 x) /
              evalRow (Rat.castHom ℝ) K c.1 v at hmin
            rw [le_div_iff₀ hcpos] at hmin
            change _ ≤ (c.2 : ℝ)
            linarith
          · push_neg at hcpos
            have hmul : tStar * evalRow (Rat.castHom ℝ) K c.1 v ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos htStar_nn hcpos
            linarith [hsat c hc]
        have hact' : ∀ c ∈ cStar :: active,
            c ∈ ineqs ∧ evalRow (Rat.castHom ℝ) K c.1 x' = (c.2 : ℝ) := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hca
          · refine ⟨hcStar_ineq, ?_⟩
            simp only [x', evalRow_add, evalRow_smul, tStar, g]
            rw [div_mul_cancel₀ _ hcStar_pos.ne']
            ring
          · refine ⟨(hact c hca).1, ?_⟩
            simp only [x', evalRow_add, evalRow_smul, hv_zero c hca, mul_zero, add_zero]
            exact (hact c hca).2
        have hker_lt : LinearMap.ker (kerLinearMap K (cStar :: active)) <
            LinearMap.ker (kerLinearMap K active) := by
          rw [SetLike.lt_iff_le_and_exists]
          refine ⟨fun w hw => ?_, ⟨v, hv_ker, ?_⟩⟩
          · rw [LinearMap.mem_ker] at hw ⊢
            ext r
            have := congrFun hw ⟨r.1 + 1, by simp⟩
            simpa [kerLinearMap] using this
          · intro hvin
            have := congrFun (LinearMap.mem_ker.mp hvin) ⟨0, by simp⟩
            simp [kerLinearMap] at this
            linarith
        have hdim_lt : Module.finrank ℝ (LinearMap.ker (kerLinearMap K (cStar :: active))) < d := by
          rw [← hdim]
          exact Submodule.finrank_lt_finrank_of_lt hker_lt
        have hsum' : (cStar :: active).length +
            Module.finrank ℝ (LinearMap.ker (kerLinearMap K (cStar :: active))) ≤ K := by
          simp only [List.length_cons]; omega
        exact ih _ hdim_lt (cStar :: active) x' hsat' hact' hsum' rfl
  have hker_nil : LinearMap.ker (kerLinearMap K []) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [LinearMap.mem_ker]
    ext r
    exact r.elim0
  obtain ⟨x₀, hx₀⟩ := hex
  obtain ⟨eqs, heqs_mem, xs, hgj, hchk⟩ := hstep
    (Module.finrank ℝ (LinearMap.ker (kerLinearMap K []))) [] x₀ hx₀
    (fun _ h => by cases h) (by rw [hker_nil, finrank_top, Module.finrank_pi]; simp) rfl
  unfold solveBoundedLP
  let stepFn : List (List ℚ × ℚ) → Option (List ℚ) := fun eqs =>
    match gaussJordanSolve K (toAugMat K eqs) with
    | none => none
    | some x => if checkAllIneqs K ineqs x then some x else none
  have hfs : stepFn eqs = some xs := by
    dsimp only [stepFn]
    rw [hgj]; simp [hchk]
  have hfind_ne : ∀ (l : List (List (List ℚ × ℚ)))
      (f : List (List ℚ × ℚ) → Option (List ℚ)),
      (∃ a ∈ l, ∃ b, f a = some b) → ∃ res, l.findSome? f = some res := by
    intro l f ⟨a, ha, b, hb⟩
    induction l with
    | nil => cases ha
    | cons x xs ih =>
      simp only [List.findSome?_cons]
      cases hx : f x with
      | some y => exact ⟨y, rfl⟩
      | none =>
        rcases List.mem_cons.mp ha with rfl | hxs
        · rw [hb] at hx; cases hx
        · exact ih hxs
  exact hfind_ne (allTuples ineqs K) stepFn ⟨eqs, heqs_mem, xs, hfs⟩

end UL.Proof_clm_d_finite_lp.Race4.VertexLP
