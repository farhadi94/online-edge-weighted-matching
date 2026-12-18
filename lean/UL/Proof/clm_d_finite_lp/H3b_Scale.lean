import Mathlib
import UL.Stmt.clm_d_finite_lp
import UL.Proof.clm_d_finite_lp.H1_TrialCount
import UL.Proof.clm_d_finite_lp.H3a_FM

set_option autoImplicit false

namespace UL.Proof_clm_d_finite_lp

open UL UL.ClmDFiniteLP

/-! ## 1. Common Denominators and Integer Scaling -/

/-- All rational constants appearing in a single region rule and its positive-slope curve inverses. -/
def ruleRats : RegionRule → List ℚ
  | .fixed fb =>
    [fb.h, fb.H_minus, fb.H, fb.l, fb.m, fb.U, fb.V, fb.α, fb.β] ++
    ((curveBranches (.fixed fb)).filter (fun ab => decide (0 < ab.1))).flatMap fun ab =>
      [1 / ab.1, -ab.2 / ab.1]
  | .moving mb =>
    let tr := mb.fam.triple
    [tr.g, tr.ν, tr.wbar, mb.box.H0, mb.box.H1, mb.box.U0, mb.box.U1,
     mb.a0, mb.a1, mb.b0, mb.b1,
     mb.a0 * tr.g, mb.a1 * tr.g, mb.b0 * (1 - tr.g), mb.b1 * (1 - tr.g)] ++
    ((curveBranches (.moving mb)).filter (fun ab => decide (0 < ab.1))).flatMap fun ab =>
      [1 / ab.1, -ab.2 / ab.1]

/-- All fixed rational constants for a rule collection (including `δ`, `1/δ`, `M`). -/
def allRuleRats (rules : List RegionRule) : List ℚ :=
  [deltaQ, 1 / deltaQ, capMQ] ++ rules.flatMap ruleRats

/-- Positive integer common denominator for all rational constants in `rules`. -/
def rulesDenom (rules : List RegionRule) : ℕ :=
  (allRuleRats rules).foldl (fun acc q => acc * q.den) 1

lemma foldl_mul_den_eq (qs : List ℚ) (init : ℕ) :
    qs.foldl (fun acc q => acc * q.den) init = init * qs.foldl (fun acc q => acc * q.den) 1 := by
  induction qs generalizing init with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (init * q.den), ih q.den, mul_assoc]

lemma foldl_mul_den_pos (qs : List ℚ) (init : ℕ) (hi : 0 < init) :
    0 < qs.foldl (fun acc q => acc * q.den) init := by
  induction qs generalizing init with
  | nil => exact hi
  | cons q qs ih =>
    exact ih _ (Nat.mul_pos hi q.pos)

lemma foldl_mul_den_dvd (qs : List ℚ) (q : ℚ) (hq : q ∈ qs) :
    q.den ∣ qs.foldl (fun acc r => acc * r.den) 1 := by
  induction qs with
  | nil => simp at hq
  | cons r rs ih =>
    simp only [List.foldl_cons, one_mul]
    rw [foldl_mul_den_eq]
    rcases List.mem_cons.mp hq with rfl | hrs
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hrs) _

lemma rulesDenom_pos (rules : List RegionRule) : 0 < rulesDenom rules :=
  foldl_mul_den_pos _ 1 Nat.one_pos

lemma rulesDenom_dvd (rules : List RegionRule) {q : ℚ} (hq : q ∈ allRuleRats rules) :
    q.den ∣ rulesDenom rules :=
  foldl_mul_den_dvd _ q hq

lemma rulesDenom_dvd_rule (rules : List RegionRule) {r : RegionRule} (hr : r ∈ rules)
    {q : ℚ} (hq : q ∈ ruleRats r) : q.den ∣ rulesDenom rules :=
  rulesDenom_dvd rules (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hq⟩))

/-- Scale a rational `q` by a positive integer `D` (exact when `q.den ∣ D`). -/
def scaleInt (D : ℕ) (q : ℚ) : ℤ :=
  q.num * ((D / q.den : ℕ) : ℤ)

lemma scaleInt_cast {D : ℕ} {q : ℚ} (hd : q.den ∣ D) :
    (scaleInt D q : ℚ) = (D : ℚ) * q := by
  simp only [scaleInt, Int.cast_mul, Int.cast_natCast]
  rw [Nat.cast_div hd (Nat.cast_ne_zero.mpr q.den_nz)]
  conv_rhs => rw [← Rat.num_div_den q]
  ring

lemma scaleInt_cast_real {D : ℕ} {q : ℚ} (hd : q.den ∣ D) :
    (scaleInt D q : ℝ) = (D : ℝ) * (q : ℝ) := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (scaleInt_cast hd)
  simpa using h

@[simp] lemma scaleInt_neg (D : ℕ) (q : ℚ) : scaleInt D (-q) = -scaleInt D q := by
  simp [scaleInt]

@[simp] lemma scaleInt_zero (D : ℕ) : scaleInt D 0 = 0 := by
  simp [scaleInt]

lemma scaleInt_one (D : ℕ) : scaleInt D 1 = (D : ℤ) := by
  simp [scaleInt]

/-- Product of denominators of the input vector `p : Fin (n + 1) → ℚ`. -/
def pDenomProd (n : ℕ) (p : Fin (n + 1) → ℚ) : ℕ :=
  (List.finRange (n + 1)).foldl (fun acc i => acc * (p i).den) 1

lemma pDenomProd_eq (n : ℕ) (p : Fin (n + 1) → ℚ) :
    pDenomProd n p = (List.ofFn p).foldl (fun acc q => acc * q.den) 1 := by
  have h : List.ofFn p = (List.finRange (n + 1)).map p := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp only [List.getElem_ofFn, List.getElem_map, List.getElem_finRange]; rfl
  simp only [pDenomProd, h, List.foldl_map]

lemma pDenomProd_pos (n : ℕ) (p : Fin (n + 1) → ℚ) : 0 < pDenomProd n p := by
  rw [pDenomProd_eq]
  exact foldl_mul_den_pos _ 1 Nat.one_pos

lemma pDenomProd_dvd (n : ℕ) (p : Fin (n + 1) → ℚ) (i : Fin (n + 1)) :
    (p i).den ∣ pDenomProd n p := by
  rw [pDenomProd_eq]
  exact foldl_mul_den_dvd _ (p i) (List.mem_ofFn.mpr ⟨i, rfl⟩)

lemma foldl_mul_den_lt (qs : List ℚ) (init : ℕ) (hi : 0 < init) :
    qs.foldl (fun acc q => acc * q.den) init < 2 ^ (init.size + listRatBitLen qs) := by
  induction qs generalizing init with
  | nil =>
    simp only [List.foldl_nil, listRatBitLen, List.map_nil, List.sum_nil, add_zero]
    exact Nat.lt_size_self init
  | cons q qs ih =>
    simp only [List.foldl_cons, listRatBitLen, List.map_cons, List.sum_cons]
    have hmul : init * q.den < 2 ^ (init.size + q.den.size) := by
      rw [pow_add]
      exact Nat.mul_lt_mul'' (Nat.lt_size_self init) (Nat.lt_size_self q.den)
    have hsz : (init * q.den).size ≤ init.size + q.den.size := Nat.size_le.mpr hmul
    have hle := ih (init * q.den) (Nat.mul_pos hi q.pos)
    have hbl : ratBitLen q = q.num.natAbs.size + q.den.size := rfl
    have hsum_eq : listRatBitLen qs = (qs.map fun r => 1 + ratBitLen r).sum := rfl
    exact hle.trans_le (Nat.pow_le_pow_right (by omega) (by rw [hsum_eq, hbl]; omega))

lemma pDenomProd_lt (n : ℕ) (p : Fin (n + 1) → ℚ) :
    pDenomProd n p < 2 ^ (1 + listRatBitLen (List.ofFn p)) := by
  rw [pDenomProd_eq]
  simpa using foldl_mul_den_lt (List.ofFn p) 1 Nat.one_pos

lemma pDenomProd_size_le (n : ℕ) (p : Fin (n + 1) → ℚ) :
    (pDenomProd n p).size ≤ 1 + listRatBitLen (List.ofFn p) :=
  Nat.size_le.mpr (pDenomProd_lt n p)

/-- Scaled integer numerator `Dp * p i`. -/
def pScaled (n : ℕ) (p : Fin (n + 1) → ℚ) (i : Fin (n + 1)) : ℤ :=
  scaleInt (pDenomProd n p) (p i)

lemma pScaled_cast (n : ℕ) (p : Fin (n + 1) → ℚ) (i : Fin (n + 1)) :
    (pScaled n p i : ℚ) = (pDenomProd n p : ℚ) * p i :=
  scaleInt_cast (pDenomProd_dvd n p i)

lemma pScaled_nonneg {n : ℕ} {p : Fin (n + 1) → ℚ} {i : Fin (n + 1)} (hp : 0 ≤ p i) :
    0 ≤ pScaled n p i :=
  mul_nonneg (Rat.num_nonneg.mpr hp) (Nat.cast_nonneg _)

lemma pScaled_natAbs_lt (n : ℕ) (p : Fin (n + 1) → ℚ) (i : Fin (n + 1)) :
    (pScaled n p i).natAbs < 2 ^ (1 + 2 * listRatBitLen (List.ofFn p)) := by
  have hpi : (p i).num.natAbs < 2 ^ listRatBitLen (List.ofFn p) := by
    have hmem : 1 + ratBitLen (p i) ∈ (List.ofFn p).map (fun q => 1 + ratBitLen q) :=
      List.mem_map_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hle := List.le_sum_of_mem hmem
    refine (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) ?_)
    simp only [listRatBitLen, ratBitLen] at hle ⊢
    omega
  have hdp : pDenomProd n p / (p i).den < 2 ^ (1 + listRatBitLen (List.ofFn p)) :=
    (Nat.div_le_self _ _).trans_lt (pDenomProd_lt n p)
  simp only [pScaled, scaleInt, Int.natAbs_mul, Int.natAbs_natCast]
  calc (p i).num.natAbs * (pDenomProd n p / (p i).den)
      < 2 ^ listRatBitLen (List.ofFn p) * 2 ^ (1 + listRatBitLen (List.ofFn p)) :=
        Nat.mul_lt_mul'' hpi hdp
    _ = 2 ^ (1 + 2 * listRatBitLen (List.ofFn p)) := by rw [← pow_add]; congr 1; omega

/-- Integer-scaled exact inverse `R * Dp * invCurveMax S y` where `y = Qi / Dp` and `Dp > 0`. -/
def invCurveMaxInt (R : ℕ) (S : List RegionRule) (Dp Qi : ℤ) : ℤ :=
  if Qi ≤ 0 then 0
  else
    let posVals := ((S.flatMap curveBranches).filter (fun ab => decide (0 < ab.1))).map
      (fun ab => Qi * scaleInt R (1 / ab.1) + Dp * scaleInt R (-ab.2 / ab.1))
    posVals.foldl min (Qi * scaleInt R (1 / deltaQ))

private lemma foldl_min_cast_scale {α : Type*} (l : List α) (f : α → ℤ) (g : α → ℚ)
    (initI : ℤ) (initQ : ℚ) (D : ℚ) (hD : 0 ≤ D)
    (hinit : (initI : ℚ) = D * initQ) (hf : ∀ a ∈ l, (f a : ℚ) = D * g a) :
    ((List.foldl min initI (l.map f) : ℤ) : ℚ) = D * List.foldl min initQ (l.map g) := by
  induction l generalizing initI initQ with
  | nil => simpa using hinit
  | cons a as ih =>
    simp only [List.map_cons, List.foldl_cons]
    apply ih (min initI (f a)) (min initQ (g a))
    · push_cast
      rw [hinit, hf a List.mem_cons_self, mul_min_of_nonneg _ _ hD]
    · intro x hx; exact hf x (List.mem_cons_of_mem a hx)

lemma invCurveMaxInt_cast (rules S : List RegionRule) (hsub : ∀ r ∈ S, r ∈ rules)
    (Dp : ℕ) (hDp : 0 < Dp) (Qi : ℤ) (y : ℚ) (hy : (Qi : ℚ) = (Dp : ℚ) * y) :
    (invCurveMaxInt (rulesDenom rules) S (Dp : ℤ) Qi : ℚ) =
      ((rulesDenom rules * Dp : ℕ) : ℚ) * invCurveMax S y := by
  set R := rulesDenom rules
  have hDpQ : (0 : ℚ) < (Dp : ℚ) := Nat.cast_pos.mpr hDp
  have hRQ : (0 : ℚ) ≤ (R : ℚ) := Nat.cast_nonneg R
  have hDQ : (0 : ℚ) ≤ ((R * Dp : ℕ) : ℚ) := Nat.cast_nonneg _
  have hle_iff : Qi ≤ 0 ↔ y ≤ 0 := by
    constructor
    · intro h
      have : (Dp : ℚ) * y ≤ 0 := by rw [← hy]; exact_mod_cast h
      nlinarith
    · intro h
      have : (Qi : ℚ) ≤ 0 := by rw [hy]; nlinarith
      exact_mod_cast this
  simp only [invCurveMaxInt, invCurveMax]
  split_ifs with h1 h2 h3
  · simp
  · exact absurd (hle_iff.mp h1) h2
  · exact absurd (hle_iff.mpr h3) h1
  · have hd_inv : (1 / deltaQ).den ∣ R := rulesDenom_dvd rules (by simp [allRuleRats])
    have hinit : ((Qi * scaleInt R (1 / deltaQ) : ℤ) : ℚ) =
        ((R * Dp : ℕ) : ℚ) * (y / deltaQ) := by
      push_cast
      rw [hy, scaleInt_cast hd_inv]
      ring
    exact foldl_min_cast_scale _ _ _ _ _ ((R * Dp : ℕ) : ℚ) hDQ hinit (fun ab hab => by
      rcases List.mem_filter.mp hab with ⟨habS, hpos⟩
      have hpos' : 0 < ab.1 := of_decide_eq_true hpos
      rcases List.mem_flatMap.mp habS with ⟨r, hrS, habr⟩
      have hrR : r ∈ rules := hsub r hrS
      have h1d : (1 / ab.1).den ∣ R := by
        apply rulesDenom_dvd_rule rules hrR
        cases r <;> simp only [ruleRats, List.mem_append, List.mem_flatMap] <;>
          exact Or.inr ⟨ab, List.mem_filter.mpr ⟨habr, hpos⟩, by simp⟩
      have h2d : (-ab.2 / ab.1).den ∣ R := by
        apply rulesDenom_dvd_rule rules hrR
        cases r <;> simp only [ruleRats, List.mem_append, List.mem_flatMap] <;>
          exact Or.inr ⟨ab, List.mem_filter.mpr ⟨habr, hpos⟩, by simp⟩
      push_cast
      rw [hy, scaleInt_cast h1d, scaleInt_cast h2d]
      ring)

/-! ## 2. Insertion Sort for Small `List ℕ` -/

/-- Insert `x` into a sorted `List ℕ`. -/
def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insNat x ys

/-- Insertion sort on `List ℕ` (nondecreasing). -/
def sortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insNat x (sortNat xs)

lemma insNat_perm (x : ℕ) (l : List ℕ) : (insNat x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insNat]
  | cons y ys ih =>
    simp only [insNat]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

lemma sortNat_perm (l : List ℕ) : (sortNat l).Perm l := by
  induction l with
  | nil => simp [sortNat]
  | cons x xs ih => exact (insNat_perm x _).trans (List.Perm.cons x ih)

lemma insNat_pairwise (x : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    (insNat x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insNat]
  | cons y ys ih =>
    simp only [insNat]
    rcases List.pairwise_cons.mp hl with ⟨hy, hys⟩
    split_ifs with hxy
    · exact List.pairwise_cons.mpr ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact hxy
        · exact hxy.trans (hy z hzs), hl⟩
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hys⟩
      rcases List.mem_cons.mp ((insNat_perm x ys).subset hz) with rfl | hzs
      · omega
      · exact hy z hzs

lemma sortNat_pairwise (l : List ℕ) : (sortNat l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [sortNat]
  | cons x xs ih => exact insNat_pairwise x ih

lemma sortNat_length (l : List ℕ) : (sortNat l).length = l.length :=
  (sortNat_perm l).length_eq

lemma sortNat_mem {x : ℕ} {l : List ℕ} : x ∈ sortNat l ↔ x ∈ l :=
  (sortNat_perm l).mem_iff

lemma sortNat_eq_of_perm_pairwise {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂)
    (h1 : l₁.Pairwise (· ≤ ·)) (h2 : l₂.Pairwise (· ≤ ·)) : l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ ha hb => le_antisymm ha hb) h1 h2

lemma sortNat_mono {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) {i j : ℕ}
    (hij : i ≤ j) (hj : j < l.length) : l[i]'(hij.trans_lt hj) ≤ l[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hl i j (hlt.trans hj) hj hlt

lemma sortNat_getD_zero_of_mem_zero {l : List ℕ} (h0 : 0 ∈ l) :
    (sortNat l).getD 0 0 = 0 := by
  have hmem : 0 ∈ sortNat l := sortNat_mem.mpr h0
  rcases List.getElem_of_mem hmem with ⟨i, hi, hzi⟩
  have hpos : 0 < (sortNat l).length := by omega
  have hle := sortNat_mono (sortNat_pairwise l) (Nat.zero_le i) hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
  omega

lemma sortNat_getD_last_of_mem_max {l : List ℕ} {M : ℕ} (hM : M ∈ l)
    (hle : ∀ x ∈ l, x ≤ M) :
    (sortNat l).getD (l.length - 1) 0 = M := by
  have hmem : M ∈ sortNat l := sortNat_mem.mpr hM
  rcases List.getElem_of_mem hmem with ⟨i, hi, hMi⟩
  have hlen : (sortNat l).length = l.length := sortNat_length l
  have hlast : l.length - 1 < (sortNat l).length := by omega
  have h1 := sortNat_mono (sortNat_pairwise l) (show i ≤ l.length - 1 by omega) hlast
  have h2 := hle _ (sortNat_mem.mp (List.getElem_mem hlast))
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast, Option.getD_some]
  omega

lemma exists_block_of_sorted_mem {pts : List ℕ} (hsorted : pts.Pairwise (· ≤ ·))
    (h0 : pts.getD 0 0 = 0) {n : ℕ} (hlen : 2 ≤ pts.length)
    (hlast : pts.getD (pts.length - 1) n = n) (i : ℕ) (hi : i < n) :
    ∃ r : ℕ, r + 1 < pts.length ∧ pts.getD r 0 ≤ i ∧ i < pts.getD (r + 1) 0 := by
  have hget : ∀ (k : ℕ) (hk : k < pts.length), pts.getD k 0 = pts[k] := by
    intro k hk; simp [List.getD_eq_getElem?_getD, hk]
  have h0' : pts[0]'(by omega) = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h0
    exact h0
  have hlast' : pts[pts.length - 1]'(by omega) = n := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hlast
    exact hlast
  classical
  have hex : ∃ t, ∃ ht : t < pts.length, i < pts[t] := ⟨pts.length - 1, by omega, by omega⟩
  set t := Nat.find hex with ht_def
  obtain ⟨ht, hit⟩ : ∃ ht : t < pts.length, i < pts[t] := Nat.find_spec hex
  have ht0 : 0 < t := by
    by_contra h
    have heq : t = 0 := by omega
    have hlt0 : i < pts[0]'(by omega) := by
      have : pts[0]'(by omega) = pts[t] := by congr 1; exact heq.symm
      omega
    omega
  refine ⟨t - 1, by omega, ?_, ?_⟩
  · rw [hget (t - 1) (by omega)]
    have hnot : ¬ (∃ ht' : t - 1 < pts.length, i < pts[t - 1]) :=
      Nat.find_min hex (show t - 1 < t by omega)
    by_contra hlt
    exact hnot ⟨by omega, by omega⟩
  · have he : t - 1 + 1 = t := by omega
    rw [he, hget t ht]
    exact hit

lemma exists_block_exact_of_mem {pts : List ℕ} (hsorted : pts.Pairwise (· ≤ ·))
    {a : ℕ} (ha : a ∈ pts) (ha1 : a + 1 ∈ pts) :
    ∃ r : ℕ, r + 1 < pts.length ∧ pts.getD r 0 = a ∧ pts.getD (r + 1) 0 = a + 1 := by
  obtain ⟨ia, hia, haeq⟩ := List.getElem_of_mem ha
  obtain ⟨ib, hib, hbeq⟩ := List.getElem_of_mem ha1
  classical
  have hex : ∃ t, ∃ ht : t < pts.length, a < pts[t] := ⟨ib, hib, by omega⟩
  set t := Nat.find hex
  obtain ⟨ht, hit⟩ : ∃ ht : t < pts.length, a < pts[t] := Nat.find_spec hex
  have hiat : ia < t := by
    by_contra h
    have hle := sortNat_mono hsorted (show t ≤ ia by omega) hia
    omega
  have htib : t ≤ ib := Nat.find_min' hex ⟨hib, by omega⟩
  have ht1 : pts[t - 1]'(by omega) ≤ a := by
    have hnot : ¬ (∃ ht' : t - 1 < pts.length, a < pts[t - 1]) :=
      Nat.find_min hex (show t - 1 < t by omega)
    by_contra hlt
    exact hnot ⟨by omega, by omega⟩
  have ht1' : a ≤ pts[t - 1]'(by omega) := by
    have hle := sortNat_mono hsorted (show ia ≤ t - 1 by omega) (by omega)
    omega
  have ht2 : pts[t] ≤ a + 1 := by
    have hle := sortNat_mono hsorted htib hib
    omega
  refine ⟨t - 1, by omega, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    omega
  · have he : t - 1 + 1 = t := by omega
    rw [he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
    omega

/-! ## 3. Prefix Sums and `mkIntIneq` -/

/-- Prefix sum `∑_{j ∈ Finset.range k} f j`. -/
def intPrefSum (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range k, f j

lemma intPrefSum_range_sub (f : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, f j = intPrefSum f b - intPrefSum f a := by
  simp only [intPrefSum]
  have := Finset.sum_range_add_sum_Ico f hab
  omega

/-- Construct an `IntIneq` of length `K` from `(varIdx, coeff)` pairs (summing duplicates) and `rhs`. -/
def mkIntIneq (K : ℕ) (terms : List (ℕ × ℤ)) (rhs : ℤ) : IntIneq :=
  ((List.range K).map fun j =>
    (terms.filter (fun t => decide (t.1 = j))).foldl (fun acc t => acc + t.2) 0, rhs)

lemma mkIntIneq_len (K : ℕ) (terms : List (ℕ × ℤ)) (rhs : ℤ) :
    (mkIntIneq K terms rhs).1.length = K := by
  simp [mkIntIneq]

private lemma foldl_add_snd_int (l : List (ℕ × ℤ)) (init : ℤ) :
    l.foldl (fun acc t => acc + t.2) init = init + (l.map Prod.snd).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

lemma evalIntIneq_mkIntIneq {F : Type*} [CommRing F] (K : ℕ) (terms : List (ℕ × ℤ)) (rhs : ℤ)
    (ht : ∀ t ∈ terms, t.1 < K) (x : Fin K → F) :
    evalIntIneq K (mkIntIneq K terms rhs) x =
      (terms.map fun t => (t.2 : F) * if h : t.1 < K then x ⟨t.1, h⟩ else 0).sum := by
  simp only [evalIntIneq, mkIntIneq]
  have hget : ∀ j : Fin K,
      (((List.range K).map fun i =>
        (terms.filter (fun t => decide (t.1 = i))).foldl (fun acc t => acc + t.2) 0).getD j.1 0) =
      ((terms.filter (fun t => decide (t.1 = j.1))).map Prod.snd).sum := by
    intro j
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2]
    simp [foldl_add_snd_int]
  simp_rw [hget]
  clear hget rhs
  induction terms with
  | nil => simp
  | cons a as ih =>
    have ha : a.1 < K := ht a List.mem_cons_self
    have has : ∀ t ∈ as, t.1 < K := fun t h => ht t (List.mem_cons_of_mem a h)
    rw [List.map_cons, List.sum_cons, dif_pos ha, ← ih has]
    have hsplit : ∀ j : Fin K,
        ((((a :: as).filter (fun t => decide (t.1 = j.1))).map Prod.snd).sum : ℤ) =
        (if a.1 = j.1 then a.2 else 0) +
          ((as.filter (fun t => decide (t.1 = j.1))).map Prod.snd).sum := by
      intro j
      simp only [List.filter_cons]
      split_ifs <;> simp_all
    simp_rw [hsplit, Int.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨a.1, ha⟩]
    · simp
    · intro b _ hb
      have : a.1 ≠ b.1 := fun h => hb (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Pair of inequalities encoding equality `lhs = rhs`. -/
def mkIntEq (K : ℕ) (terms : List (ℕ × ℤ)) (rhs : ℤ) : List IntIneq :=
  [mkIntIneq K terms rhs, mkIntIneq K (terms.map fun t => (t.1, -t.2)) (-rhs)]

lemma mkIntIneq_getD_mem (K : ℕ) (terms : List (ℕ × ℤ)) (rhs : ℤ) (B : ℕ)
    (ht : (terms.map fun t => t.2.natAbs).sum < 2 ^ B) (hr : rhs.natAbs < 2 ^ B) :
    (∀ z ∈ (mkIntIneq K terms rhs).1, z.natAbs < 2 ^ B) ∧ (mkIntIneq K terms rhs).2.natAbs < 2 ^ B := by
  refine ⟨?_, hr⟩
  intro z hz
  simp only [mkIntIneq, List.mem_map] at hz
  rcases hz with ⟨j, _, rfl⟩
  rw [foldl_add_snd_int, zero_add]
  have h1 : ∀ l : List (ℕ × ℤ),
      ((l.filter (fun t => decide (t.1 = j))).map Prod.snd).sum.natAbs ≤
        (l.map fun t => t.2.natAbs).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      split_ifs
      · simp only [List.map_cons, List.sum_cons]
        exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
      · exact ih.trans (Nat.le_add_left _ _)
  exact (h1 terms).trans_lt ht

lemma mkIntIneq_getD_eq_of_nodup (K : ℕ) (terms : List (ℕ × ℤ)) (rhs : ℤ) (j : ℕ) :
    (mkIntIneq K terms rhs).1.getD j 0 =
      if j < K then (terms.filter (fun t => decide (t.1 = j))).foldl (fun acc t => acc + t.2) 0
      else 0 := by
  simp only [mkIntIneq, List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-! ## 4. Positive Denominator Product -/

/-- Product of the second components of `xs : List (ℤ × ℤ)`. -/
def denomProd (xs : List (ℤ × ℤ)) : ℤ :=
  xs.foldl (fun acc p => acc * p.2) 1

lemma denomProd_cons_eq (xs : List (ℤ × ℤ)) (init : ℤ) :
    xs.foldl (fun acc p => acc * p.2) init = init * denomProd xs := by
  simp only [denomProd]
  induction xs generalizing init with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (init * p.2), ih p.2, mul_assoc]

lemma denomProd_pos (xs : List (ℤ × ℤ)) (h : ∀ p ∈ xs, 0 < p.2) : 0 < denomProd xs := by
  induction xs with
  | nil => simp [denomProd]
  | cons p ps ih =>
    simp only [denomProd, List.foldl_cons, one_mul]
    rw [denomProd_cons_eq]
    exact mul_pos (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem p hq))

lemma denomProd_dvd (xs : List (ℤ × ℤ)) {p : ℤ × ℤ} (hp : p ∈ xs) : p.2 ∣ denomProd xs := by
  induction xs with
  | nil => simp at hp
  | cons q qs ih =>
    simp only [denomProd, List.foldl_cons, one_mul]
    rw [denomProd_cons_eq]
    rcases List.mem_cons.mp hp with rfl | hqs
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hqs) _

lemma denomProd_natAbs_lt (xs : List (ℤ × ℤ)) (H : ℕ)
    (h : ∀ p ∈ xs, p.2.natAbs < 2 ^ H) :
    (denomProd xs).natAbs < 2 ^ (xs.length * H + 1) := by
  have hle : (denomProd xs).natAbs ≤ 2 ^ (xs.length * H) := by
    induction xs with
    | nil => simp [denomProd]
    | cons p ps ih =>
      simp only [denomProd, List.foldl_cons, one_mul, List.length_cons]
      rw [denomProd_cons_eq, Int.natAbs_mul]
      calc p.2.natAbs * (denomProd ps).natAbs
          ≤ 2 ^ H * 2 ^ (ps.length * H) :=
            Nat.mul_le_mul (h p List.mem_cons_self).le
              (ih fun q hq => h q (List.mem_cons_of_mem p hq))
        _ = 2 ^ ((ps.length + 1) * H) := by rw [← pow_add]; congr 1; ring
  exact hle.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))

/-! ## 5. Block Rational Interpolation Lemma -/

/-- Exact integer-scaled rational interpolation of `i ∈ [c0, c1)` inside a nonempty block,
given integer bounds `lo, hi` (already scaled by `D`), common multiplier `G > 0`, and
block parameters `(U, V, S)` (already scaled by `D * G`). Returns `(num, den)` representing
`d_i * (D * G)`. -/
def blockInterpPair (c0 c1 : ℕ) (lo hi : ℕ → ℤ) (G U V S : ℤ) (i : ℕ) : ℤ × ℤ :=
  let l' := fun j => max (G * lo j) V
  let h' := fun j => min (G * hi j) U
  let α := ∑ j ∈ Finset.Ico c0 c1, l' j
  let β := ∑ j ∈ Finset.Ico c0 c1, h' j
  if α = β then (l' i, 1)
  else ((β - S) * l' i + (S - α) * h' i, β - α)

/-- Check `blockInterpPair` produces valid rational values in `[l' i, h' i]`, antitone, summing to `S`. -/
lemma blockInterp_spec (c0 c1 : ℕ) (lo hi : ℕ → ℤ) (G U V S : ℤ)
    (hlo_anti : ∀ i j, c0 ≤ i → i ≤ j → j < c1 → lo j ≤ lo i)
    (hhi_anti : ∀ i j, c0 ≤ i → i ≤ j → j < c1 → hi j ≤ hi i)
    (hG : 0 ≤ G)
    (hlh : ∀ j, c0 ≤ j → j < c1 → max (G * lo j) V ≤ min (G * hi j) U)
    (hα : ∑ j ∈ Finset.Ico c0 c1, max (G * lo j) V ≤ S)
    (hβ : S ≤ ∑ j ∈ Finset.Ico c0 c1, min (G * hi j) U) :
    let val := fun i => pairToRat (blockInterpPair c0 c1 lo hi G U V S i)
    (∀ i, c0 ≤ i → i < c1 → 0 < (blockInterpPair c0 c1 lo hi G U V S i).2) ∧
    (∀ i, c0 ≤ i → i < c1 →
      (max (G * lo i) V : ℚ) ≤ val i ∧ val i ≤ (min (G * hi i) U : ℚ)) ∧
    (∀ i j, c0 ≤ i → i ≤ j → j < c1 → val j ≤ val i) ∧
    (∑ i ∈ Finset.Ico c0 c1, val i = (S : ℚ)) := by
  set l' := fun j => max (G * lo j) V
  set h' := fun j => min (G * hi j) U
  set α := ∑ j ∈ Finset.Ico c0 c1, l' j
  set β := ∑ j ∈ Finset.Ico c0 c1, h' j
  dsimp only
  have hl'_anti : ∀ i j, c0 ≤ i → i ≤ j → j < c1 → l' j ≤ l' i := fun i j hi hij hj =>
    max_le_max_right V (mul_le_mul_of_nonneg_left (hlo_anti i j hi hij hj) hG)
  have hh'_anti : ∀ i j, c0 ≤ i → i ≤ j → j < c1 → h' j ≤ h' i := fun i j hi hij hj =>
    min_le_min_right U (mul_le_mul_of_nonneg_left (hhi_anti i j hi hij hj) hG)
  by_cases heq : α = β
  · have hval : ∀ i, pairToRat (blockInterpPair c0 c1 lo hi G U V S i) = (l' i : ℚ) := by
      intro i; simp [blockInterpPair, pairToRat, l', h', α, β, heq]
    have hS : S = α := by omega
    refine ⟨fun _ _ _ => by simp [blockInterpPair, l', h', α, β, heq], ?_, ?_, ?_⟩
    · intro i hi0 hi1
      rw [hval i]
      exact ⟨by simp [l'], by exact_mod_cast hlh i hi0 hi1⟩
    · intro i j hi0 hij hj1
      rw [hval i, hval j]
      exact_mod_cast hl'_anti i j hi0 hij hj1
    · simp_rw [hval]
      rw [← Int.cast_sum, hS]
  · have hΔ_pos : 0 < β - α := by omega
    have hΔQ : (0 : ℚ) < ((β - α : ℤ) : ℚ) := by exact_mod_cast hΔ_pos
    have hw1 : (0 : ℤ) ≤ β - S := by omega
    have hw2 : (0 : ℤ) ≤ S - α := by omega
    have hval : ∀ i, pairToRat (blockInterpPair c0 c1 lo hi G U V S i) =
        (((β - S) * l' i + (S - α) * h' i : ℤ) : ℚ) / ((β - α : ℤ) : ℚ) := by
      intro i; simp [blockInterpPair, pairToRat, l', h', α, β, heq]
    refine ⟨fun _ _ _ => by simp only [blockInterpPair]; exact (if_neg heq) ▸ hΔ_pos, ?_, ?_, ?_⟩
    · intro i hi0 hi1
      rw [hval i, le_div_iff₀ hΔQ, div_le_iff₀ hΔQ]
      have hli : l' i ≤ h' i := hlh i hi0 hi1
      constructor <;> (change _ ≤ _; norm_cast; nlinarith)
    · intro i j hi0 hij hj1
      rw [hval i, hval j]
      apply div_le_div_of_nonneg_right _ hΔQ.le
      have h1 := hl'_anti i j hi0 hij hj1
      have h2 := hh'_anti i j hi0 hij hj1
      norm_cast
      nlinarith
    · simp_rw [hval, ← Finset.sum_div, ← Int.cast_sum]
      have hsum : ∑ i ∈ Finset.Ico c0 c1, ((β - S) * l' i + (S - α) * h' i) = S * (β - α) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        change (β - S) * α + (S - α) * β = S * (β - α)
        ring
      rw [hsum, Int.cast_mul, mul_div_cancel_right₀ _ hΔQ.ne']

/-! ## 6. Exact Sum of `max (lo j) v` and `min (hi j) u` at Antitone Cuts -/

lemma sum_max_eq_cut {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    (f : ℕ → F) (v : F) {c0 a c1 : ℕ} (hca : c0 ≤ a) (hac : a ≤ c1)
    (hanti : ∀ i j, c0 ≤ i → i ≤ j → j < c1 → f j ≤ f i)
    (hlo : c0 < a → v ≤ f (a - 1)) (hhi : a < c1 → f a ≤ v) :
    ∑ j ∈ Finset.Ico c0 c1, max (f j) v =
      (∑ j ∈ Finset.Ico c0 a, f j) + ((c1 - a : ℕ) : F) * v := by
  rw [← Finset.sum_Ico_consecutive _ hca hac]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact max_eq_left ((hlo (by omega)).trans (hanti j (a - 1) hj.1 (by omega) (by omega)))
  · calc ∑ j ∈ Finset.Ico a c1, max (f j) v
        = ∑ _j ∈ Finset.Ico a c1, v := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_Ico] at hj
          exact max_eq_right ((hanti a j hca hj.1 hj.2).trans (hhi (by omega)))
      _ = ((c1 - a : ℕ) : F) * v := by simp

lemma sum_min_eq_cut {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    (f : ℕ → F) (u : F) {c0 b c1 : ℕ} (hcb : c0 ≤ b) (hbc : b ≤ c1)
    (hanti : ∀ i j, c0 ≤ i → i ≤ j → j < c1 → f j ≤ f i)
    (hlo : c0 < b → u ≤ f (b - 1)) (hhi : b < c1 → f b ≤ u) :
    ∑ j ∈ Finset.Ico c0 c1, min (f j) u =
      ((b - c0 : ℕ) : F) * u + ∑ j ∈ Finset.Ico b c1, f j := by
  rw [← Finset.sum_Ico_consecutive _ hcb hbc]
  congr 1
  · calc ∑ j ∈ Finset.Ico c0 b, min (f j) u
        = ∑ _j ∈ Finset.Ico c0 b, u := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_Ico] at hj
          exact min_eq_right ((hlo (by omega)).trans (hanti j (b - 1) hj.1 (by omega) (by omega)))
      _ = ((b - c0 : ℕ) : F) * u := by simp
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact min_eq_left ((hanti b j hcb hj.1 hj.2).trans (hhi (by omega)))

lemma exists_antitone_cut_ico {F : Type*} [LinearOrder F] (f : ℕ → F) (v : F)
    {c0 c1 : ℕ} (hc : c0 ≤ c1)
    (hanti : ∀ i j, c0 ≤ i → i ≤ j → j < c1 → f j ≤ f i) :
    ∃ a : ℕ, c0 ≤ a ∧ a ≤ c1 ∧ (c0 < a → v ≤ f (a - 1)) ∧ (a < c1 → f a ≤ v) := by
  classical
  let s := (Finset.Ico c0 c1).filter (fun j => v ≤ f j)
  let a := c0 + s.card
  have hsc : s.card ≤ c1 - c0 := by
    calc s.card ≤ (Finset.Ico c0 c1).card := Finset.card_filter_le _ _
      _ = c1 - c0 := Nat.card_Ico c0 c1
  have hseq : s = Finset.Ico c0 a := by
    -- `s` is a downward-closed subset of `Ico c0 c1`, hence equals `Ico c0 (c0 + s.card)`.
    by_cases hne : s.Nonempty
    · have hmax_mem : s.max' hne ∈ s := Finset.max'_mem s hne
      have hmax_ge : v ≤ f (s.max' hne) := (Finset.mem_filter.mp hmax_mem).2
      have hmax_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hmax_mem).1
      have hsub : s = Finset.Ico c0 (s.max' hne + 1) := by
        ext j
        simp only [Finset.mem_Ico]
        constructor
        · intro hjs
          have hjico := Finset.mem_Ico.mp (Finset.mem_filter.mp hjs).1
          have hjle := Finset.le_max' s j hjs
          omega
        · rintro ⟨hj0, hj1⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj0, by omega⟩,
            hmax_ge.trans (hanti j (s.max' hne) hj0 (by omega) hmax_ico.2)⟩
      have hcard : s.card = s.max' hne + 1 - c0 := by
        calc s.card = (Finset.Ico c0 (s.max' hne + 1)).card := congrArg Finset.card hsub
          _ = s.max' hne + 1 - c0 := Nat.card_Ico _ _
      rw [hsub]; congr 1; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [a, hne]
  refine ⟨a, by omega, by omega, ?_, ?_⟩
  · intro hlt
    have hm : a - 1 ∈ s := by rw [hseq, Finset.mem_Ico]; omega
    exact (Finset.mem_filter.mp hm).2
  · intro hlt
    by_contra hnot
    push_neg at hnot
    have hm : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hlt⟩, hnot.le⟩
    rw [hseq, Finset.mem_Ico] at hm
    omega

/-! ## 7. Dominant-Vertex Closed-Form Solver -/

/-- Check if `p` admits a dominant-vertex solution (`(100 * p 0 - 51) / 49 ≥ 66 / 100`). -/
def dominantCheck (p0 : ℚ) : Bool :=
  decide (8334 * (p0.den : ℤ) ≤ 10000 * p0.num)

/-- Closed-form dominant-vertex rational solution for `p : Fin (n + 1) → ℚ`. -/
def dominantSol (n : ℕ) (p : Fin (n + 1) → ℚ) : List ℚ :=
  ((100 * (p 0).num - 51 * ((p 0).den : ℤ) : ℤ) : ℚ) / (49 * ((p 0).den : ℤ) : ℚ) ::
    (List.finRange n).map fun i =>
      ((100 * (p i.succ).num : ℤ) : ℚ) / (49 * ((p i.succ).den : ℤ) : ℚ)

lemma dominantSol_length (n : ℕ) (p : Fin (n + 1) → ℚ) :
    (dominantSol n p).length = n + 1 := by
  simp [dominantSol]

lemma dominantSol_getD_zero (n : ℕ) (p : Fin (n + 1) → ℚ) :
    (dominantSol n p).getD 0 0 = (100 * p 0 - 51) / 49 := by
  simp only [dominantSol, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
  have hd : ((p 0).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p 0).den_nz
  conv_rhs => rw [← Rat.num_div_den (p 0)]
  push_cast
  field_simp [hd]

lemma dominantSol_getD_succ (n : ℕ) (p : Fin (n + 1) → ℚ) (i : Fin n) :
    (dominantSol n p).getD (i.1 + 1) 0 = p i.succ / deltaQ := by
  have hfr : (List.finRange n)[i.1]? = some i := by
    rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact i.2)]; simp
  simp only [dominantSol, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_map, hfr, Option.map_some, Option.getD_some,
    deltaQ, frozenDelta]
  have hd : ((p i.succ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p i.succ).den_nz
  conv_rhs => rw [← Rat.num_div_den (p i.succ)]
  push_cast
  field_simp [hd]

lemma dominantSol_bitLen (n : ℕ) (p : Fin (n + 1) → ℚ) :
    listRatBitLen (dominantSol n p) ≤ 20 * (n + 1) + 2 * listRatBitLen (List.ofFn p) := by
  have hq : ∀ (q : ℚ), ratBitLen (((100 * q.num : ℤ) : ℚ) / (49 * (q.den : ℤ) : ℚ)) ≤
      15 + ratBitLen q := by
    intro q
    have hd : (0 : ℤ) < 49 * (q.den : ℤ) := by positivity
    have h1 := ratBitLen_div_le (100 * q.num) (49 * (q.den : ℤ)) hd
    have h2 : (100 * q.num).natAbs.size ≤ 7 + q.num.natAbs.size := by
      rw [Nat.size_le, Int.natAbs_mul, pow_add]
      exact Nat.mul_lt_mul'' (by decide) (Nat.lt_size_self _)
    have h3 : (49 * (q.den : ℤ)).natAbs.size ≤ 6 + q.den.size := by
      rw [Nat.size_le, Int.natAbs_mul, Int.natAbs_natCast, pow_add]
      exact Nat.mul_lt_mul'' (by decide) (Nat.lt_size_self _)
    have h1' : ratBitLen (((100 * q.num : ℤ) : ℚ) / (49 * (q.den : ℤ) : ℚ)) ≤
        (100 * q.num).natAbs.size + (49 * (q.den : ℤ)).natAbs.size := by
      simpa using h1
    have hrb : ratBitLen q = q.num.natAbs.size + q.den.size := rfl
    omega
  have h0 : ratBitLen (((100 * (p 0).num - 51 * ((p 0).den : ℤ) : ℤ) : ℚ) /
      (49 * ((p 0).den : ℤ) : ℚ)) ≤ 18 + 2 * ratBitLen (p 0) := by
    have hd : (0 : ℤ) < 49 * ((p 0).den : ℤ) := by positivity
    have h1 := ratBitLen_div_le (100 * (p 0).num - 51 * ((p 0).den : ℤ)) (49 * ((p 0).den : ℤ)) hd
    have h2 : (100 * (p 0).num - 51 * ((p 0).den : ℤ)).natAbs.size ≤
        8 + (p 0).num.natAbs.size + (p 0).den.size := by
      rw [Nat.size_le]
      have ha : (p 0).num.natAbs < 2 ^ (p 0).num.natAbs.size := Nat.lt_size_self _
      have hb : (p 0).den < 2 ^ (p 0).den.size := Nat.lt_size_self _
      have hp1 : 2 ^ (p 0).num.natAbs.size ≤ 2 ^ ((p 0).num.natAbs.size + (p 0).den.size) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hp2 : 2 ^ (p 0).den.size ≤ 2 ^ ((p 0).num.natAbs.size + (p 0).den.size) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have htri : (100 * (p 0).num - 51 * ((p 0).den : ℤ)).natAbs ≤
          100 * (p 0).num.natAbs + 51 * (p 0).den := by omega
      have hpow : 2 ^ (8 + (p 0).num.natAbs.size + (p 0).den.size) =
          256 * 2 ^ ((p 0).num.natAbs.size + (p 0).den.size) := by
        rw [Nat.add_assoc, pow_add]; norm_num
      omega
    have h3 : (49 * ((p 0).den : ℤ)).natAbs.size ≤ 6 + (p 0).den.size := by
      rw [Nat.size_le, Int.natAbs_mul, Int.natAbs_natCast, pow_add]
      exact Nat.mul_lt_mul'' (by decide) (Nat.lt_size_self _)
    have h1' : ratBitLen (((100 * (p 0).num - 51 * ((p 0).den : ℤ) : ℤ) : ℚ) /
        (49 * ((p 0).den : ℤ) : ℚ)) ≤
        (100 * (p 0).num - 51 * ((p 0).den : ℤ)).natAbs.size +
          (49 * ((p 0).den : ℤ)).natAbs.size := by
      simpa using h1
    have hrb : ratBitLen (p 0) = (p 0).num.natAbs.size + (p 0).den.size := rfl
    omega
  simp only [dominantSol, listRatBitLen, List.map_cons, List.sum_cons, List.ofFn_succ,
    List.map_map]
  have htail : ((List.finRange n).map fun i => 1 + ratBitLen
      (((100 * (p i.succ).num : ℤ) : ℚ) / (49 * ((p i.succ).den : ℤ) : ℚ))).sum ≤
      20 * n + ((List.finRange n).map fun i => 1 + ratBitLen (p i.succ)).sum := by
    have haux : ∀ l : List (Fin n),
        (l.map fun i => 1 + ratBitLen
          (((100 * (p i.succ).num : ℤ) : ℚ) / (49 * ((p i.succ).den : ℤ) : ℚ))).sum ≤
        20 * l.length + (l.map fun i => 1 + ratBitLen (p i.succ)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons i is ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hq (p i.succ)
        omega
    simpa [List.length_finRange] using haux (List.finRange n)
  have hof : (List.ofFn fun i : Fin n => p i.succ) = (List.finRange n).map (fun i => p i.succ) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp only [List.getElem_ofFn, List.getElem_map, List.getElem_finRange]; rfl
  rw [hof, List.map_map]
  simp only [Function.comp_def] at htail ⊢
  omega

/-! ## 8. General `Nat.size` / Power-of-2 Helpers -/

lemma natAbs_lt_of_size_le {z : ℤ} {B : ℕ} (h : z.natAbs.size ≤ B) : z.natAbs < 2 ^ B :=
  Nat.size_le.mp h

lemma size_le_of_natAbs_lt {z : ℤ} {B : ℕ} (h : z.natAbs < 2 ^ B) : z.natAbs.size ≤ B :=
  Nat.size_le.mpr h

lemma nat_lt_two_pow (n : ℕ) : n < 2 ^ n := Nat.lt_two_pow_self

lemma list_sum_natAbs_le_mul {l : List ℤ} {M : ℕ} (h : ∀ z ∈ l, z.natAbs ≤ M) :
    l.sum.natAbs ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons, List.length_cons]
    have ha := h a List.mem_cons_self
    have has := ih fun z hz => h z (List.mem_cons_of_mem a hz)
    have htri := Int.natAbs_add_le a as.sum
    nlinarith

lemma finset_sum_natAbs_le_mul {ι : Type*} (s : Finset ι) (f : ι → ℤ) {M : ℕ}
    (h : ∀ i ∈ s, (f i).natAbs ≤ M) :
    (∑ i ∈ s, f i).natAbs ≤ s.card * M := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have htri := Int.natAbs_add_le (f a) (∑ i ∈ s, f i)
    nlinarith

lemma poly_of_nat_bound {α : Type*} (sz : α → ℕ) (f : α → ℕ) (c d : ℕ)
    (h : ∀ a, f a ≤ c * (sz a + 1) ^ d) :
    ∃ P : Polynomial ℕ, ∀ a, f a ≤ P.eval (sz a) := by
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, fun a => ?_⟩
  simpa using h a

end UL.Proof_clm_d_finite_lp
