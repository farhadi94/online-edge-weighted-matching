import UL.Proof.clm_v5.SoundBridge
import UL.Proof.clm_v5.BridgeBuild
import UL.Proof.clm_v5.SoundConcave
import UL.Proof.clm_4_1
import UL.Proof.clm_v1
import UL.Proof.clm_c_ell_bound
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# Soundness of the values computed by `evaluate`

* `expStats_sound` (V1): `expStats` gives outward bounds of `ℓ(q)`, `u(q)` (Claim C.7).
* `arcVals_sound` (V2): the four value rows of an arc are lower bounds of `Y_k` at mesh points
  (Claims C.8, C.9).
* `constTerms_sound` (V3): the affine constant terms are lower bounds of `A_k(0)`, `A_k(1)`.
-/

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace Vals

/-! ## Directed rounding on `Int` -/

theorem D_eq : D = 17592186044416 := rfl

theorem D_cast : ((D : Int) : ℝ) = 17592186044416 := by rw [D_eq]; norm_num

theorem floor_le {a b : Int} (hb : 0 < b) : ((a / b : Int) : ℝ) ≤ (a : ℝ) / b :=
  Build.idiv_le hb

theorem lt_floor {a b : Int} (hb : 0 < b) : (a : ℝ) / b < ((a / b : Int) : ℝ) + 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_lt_iff₀ hb']
  have := Int.lt_ediv_add_one_mul_self a hb
  exact_mod_cast this

theorem le_ceil {a b : Int} (hb : 0 < b) : (a : ℝ) / b ≤ (((a + (b - 1)) / b : Int) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h := Int.lt_ediv_add_one_mul_self (a + (b - 1)) hb
  have : a ≤ (a + (b - 1)) / b * b := by nlinarith
  exact_mod_cast this

theorem floor_eq {a b : Int} (hb : 0 < b) : ⌊(a : ℝ) / b⌋ = a / b := by
  rw [Int.floor_eq_iff]
  exact ⟨floor_le hb, lt_floor hb⟩

theorem D_pos : (0 : Int) < D := by rw [D_eq]; norm_num

theorem mul_le (a b : Int) : ((mul a b : Int) : ℝ) ≤ (a : ℝ) * b / 17592186044416 := by
  have := floor_le (a := a * b) D_pos
  rw [D_cast] at this
  unfold mul; push_cast at this ⊢; exact this

theorem le_mulup (a b : Int) : (a : ℝ) * b / 17592186044416 ≤ ((mulup a b : Int) : ℝ) := by
  have := le_ceil (a := a * b) D_pos
  rw [D_cast] at this
  unfold mulup; push_cast at this ⊢; exact this

theorem le_up {a b : Int} (hb : 0 < b) : (a : ℝ) / b ≤ ((up a b : Int) : ℝ) := le_ceil hb

theorem up_sq_le {d v : Int} (hd : 0 < d) (hv : d ≤ v) : up (d * d) v ≤ d := by
  unfold up
  have : (d * d + (v - 1)) / v < d + 1 := by
    apply Int.ediv_lt_of_lt_mul (by omega)
    nlinarith
  omega

/-! ## V1 -/

theorem expLower_eq (q : Int) :
    expLower q = (List.range' 1 28).reverse.foldl
      (fun (v : ℤ) (j : ℕ) => (2 ^ 44 : ℤ) + ⌊(v : ℝ) * ((q : ℝ) / 102400000000) / (j : ℝ)⌋) (2 ^ 44) := by
  have hl : (List.range' 1 28).reverse = (List.range 28).map (fun jj => 28 - jj) := by decide
  have hD : (2 ^ 44 : ℤ) = D := rfl
  rw [hl, List.foldl_map, hD]
  unfold expLower
  have key : ∀ (l : List ℕ) (v0 : ℤ), (∀ j ∈ l, j < 28) →
      l.foldl (fun (v : ℤ) jj => D + v * q / (R * ((28 - jj : ℕ) : Int))) v0 =
      l.foldl (fun (v : ℤ) jj => D + ⌊(v : ℝ) * ((q : ℝ) / 102400000000) / ((28 - jj : ℕ) : ℝ)⌋) v0 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a l ih =>
      intro v0 h
      simp only [List.foldl_cons]
      have ha : a < 28 := h a (by simp)
      have hpos : (0 : Int) < R * ((28 - a : ℕ) : Int) := by
        apply Int.mul_pos (by decide); omega
      have e : (v0 : ℝ) * ((q : ℝ) / 102400000000) / ((28 - a : ℕ) : ℝ) =
          ((v0 * q : ℤ) : ℝ) / ((R * ((28 - a : ℕ) : Int) : ℤ) : ℝ) := by
        have hR : ((R : ℤ) : ℝ) = 102400000000 := by
          have : R = 102400000000 := rfl
          rw [this]; norm_num
        rw [Int.cast_mul, Int.cast_mul, hR, Int.cast_natCast, mul_div_assoc', div_div]
      rw [e, floor_eq hpos]
      exact ih _ (fun j hj => h j (by simp [hj]))
  exact key _ _ (fun j hj => List.mem_range.mp hj)

theorem D_le_expLower {q : Int} (h0 : 0 ≤ q) : D ≤ expLower q := by
  unfold expLower
  have key : ∀ (l : List ℕ) (v0 : ℤ), D ≤ v0 →
      D ≤ l.foldl (fun (v : ℤ) jj => D + v * q / (R * ((28 - jj : ℕ) : Int))) v0 := by
    intro l
    induction l with
    | nil => intro _ h; exact h
    | cons a l ih =>
      intro v0 h
      simp only [List.foldl_cons]
      apply ih
      have : 0 ≤ v0 * q / (R * ((28 - a : ℕ) : Int)) := by
        apply Int.ediv_nonneg (mul_nonneg (le_trans D_pos.le h) h0)
        exact mul_nonneg (by decide) (by omega)
      omega
  exact key _ _ le_rfl

theorem foldl_cast_list (L : List ℕ) (f : ℤ → ℝ → ℤ) :
    ∀ v₀ : ℤ, List.foldl f v₀ (do let a ← L; pure (a : ℝ)) =
      L.foldl (fun v (a : ℕ) => f v (a : ℝ)) v₀ := by
  induction L with
  | nil => intro v₀; rfl
  | cons a as ih =>
    intro v₀
    change List.foldl f v₀ ((a : ℝ) :: (do let b ← as; pure (b : ℝ))) = _
    simp only [List.foldl_cons]
    exact ih (f v₀ (a : ℝ))

end Vals

open Vals in
/-- V1: the exposure statistics of `expStats` are outward bounds (scale `D`). -/
theorem expStats_sound {q : Int} (h0 : 0 ≤ q) (hq : q ≤ 358400000000) :
    0 ≤ (expStats q).1 ∧ (expStats q).1 ≤ (expStats q).2 ∧ (expStats q).2 ≤ 17592186044416 ∧
    ((expStats q).1 : ℝ) / 17592186044416 ≤ exposureLower ((q : ℝ) / 102400000000) ∧
    exposureUpper ((q : ℝ) / 102400000000) ≤ ((expStats q).2 : ℝ) / 17592186044416 := by
  have hq0 : (0 : ℝ) ≤ (q : ℝ) / 102400000000 := by
    have : (0 : ℝ) ≤ q := by exact_mod_cast h0
    positivity
  have hv := D_le_expLower h0
  have hvpos : 0 < expLower q := lt_of_lt_of_le D_pos hv
  have hb := Proof_clm_c_ell_bound.clm_c_ell_bound_aux (2 ^ 44) (by norm_num) 28 _ hq0
  simp only [foldl_cast_list] at hb
  rw [← expLower_eq] at hb
  have e1 : (expStats q).1 = D - up (D * D) (expLower q) := rfl
  have e2 : (expStats q).2 = min D (up (D * q) R) := rfl
  have hup : up (D * D) (expLower q) ≤ D := up_sq_le D_pos hv
  have hDr : (0 : ℝ) < 17592186044416 := by norm_num
  have l1 : ((expStats q).1 : ℝ) / 17592186044416 ≤ exposureLower ((q : ℝ) / 102400000000) := by
    unfold exposureLower
    refine le_trans ?_ hb
    have hc : (⌈(((2 ^ 44 : ℤ)) : ℝ) ^ 2 / ((expLower q : ℤ) : ℝ)⌉ : ℤ) ≤ up (D * D) (expLower q) := by
      rw [Int.ceil_le]
      have := le_up (a := D * D) hvpos
      have e : (((D * D : ℤ)) : ℝ) = (((2 ^ 44 : ℤ)) : ℝ) ^ 2 := by
        rw [Int.cast_mul, D_cast]; norm_num
      rwa [e] at this
    have hc' : ((⌈(((2 ^ 44 : ℤ)) : ℝ) ^ 2 / ((expLower q : ℤ) : ℝ)⌉ : ℤ) : ℝ) ≤
        ((up (D * D) (expLower q) : ℤ) : ℝ) := by exact_mod_cast hc
    rw [e1, Int.cast_sub, D_cast, sub_div, div_self hDr.ne']
    have h2 : (((2 ^ 44 : ℤ)) : ℝ) = 17592186044416 := by norm_num
    rw [h2] at hc' ⊢
    have := div_le_div_of_nonneg_right hc' hDr.le
    linarith
  have hRpos : (0 : Int) < R := by decide
  have l2 : exposureUpper ((q : ℝ) / 102400000000) ≤ ((expStats q).2 : ℝ) / 17592186044416 := by
    unfold exposureUpper
    rw [e2, Int.cast_min, D_cast, le_div_iff₀ hDr]
    have := le_up (a := D * q) hRpos
    have hR : ((R : ℤ) : ℝ) = 102400000000 := by
      have : R = 102400000000 := rfl
      rw [this]; norm_num
    rw [Int.cast_mul, D_cast, hR] at this
    refine le_min ?_ (le_trans ?_ this)
    · have := mul_le_mul_of_nonneg_right (min_le_left 1 ((q : ℝ) / 102400000000)) hDr.le
      rwa [one_mul] at this
    · have := min_le_right 1 ((q : ℝ) / 102400000000)
      have := mul_le_mul_of_nonneg_right this hDr.le
      refine this.trans (le_of_eq (by ring))
  refine ⟨by rw [e1]; omega, ?_, ?_, l1, l2⟩
  · have h : exposureLower ((q : ℝ) / 102400000000) ≤ exposureUpper ((q : ℝ) / 102400000000) := by
      unfold exposureLower exposureUpper
      refine le_min ?_ ?_
      · have := Real.exp_pos (-((q : ℝ) / 102400000000)); linarith
      · have := Real.add_one_le_exp (-((q : ℝ) / 102400000000)); linarith
    have := (div_le_div_iff_of_pos_right hDr).mp ((l1.trans h).trans l2)
    exact_mod_cast this
  · rw [e2]; exact min_le_left _ _

end UL.Proof_clm_v5

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace Vals

/-! ## Exposure interpolation on one knot segment -/

theorem exposureInterp_seg (g : Fin 12 → ℝ) (j : Fin 11) {r : ℝ}
    (hr0 : exposureKnot j.castSucc ≤ r) (hr1 : r ≤ exposureKnot j.succ) :
    exposureInterp g r =
      (1 - (r - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)) *
        g j.castSucc +
      ((r - exposureKnot j.castSucc) / (exposureKnot j.succ - exposureKnot j.castSucc)) *
        g j.succ := by
  have hsm := Proof_clm_v1.exposureKnot_strictMono
  have hdiff : 0 < exposureKnot j.succ - exposureKnot j.castSucc :=
    sub_pos.mpr (hsm j.castSucc_lt_succ)
  have huniq : ∀ (a b : Fin 11),
      exposureKnot a.castSucc ≤ r → r < exposureKnot a.succ →
      exposureKnot b.castSucc ≤ r → r < exposureKnot b.succ → a = b := by
    intro a b ha0 ha1 hb0 hb1
    rcases lt_trichotomy a b with hab | hab | hba
    · have hle : a.succ ≤ b.castSucc := by
        change a.val + 1 ≤ b.val; exact hab
      linarith [hsm.monotone hle]
    · exact hab
    · have hle : b.succ ≤ a.castSucc := by
        change b.val + 1 ≤ a.val; exact hba
      linarith [hsm.monotone hle]
  unfold exposureInterp
  by_cases h0 : r ≤ exposureKnot 0
  · rw [if_pos h0]
    have hj0_le : j.castSucc ≤ (0 : Fin 12) := hsm.le_iff_le.mp (hr0.trans h0)
    have hj0 : j.castSucc = 0 := le_antisymm hj0_le (Fin.zero_le _)
    have hreq : r = exposureKnot 0 := le_antisymm h0 (hj0 ▸ hr0)
    rw [hj0, hreq]
    simp
  · rw [if_neg h0]
    by_cases h11 : exposureKnot 11 ≤ r
    · rw [if_pos h11]
      have hj11_ge : (11 : Fin 12) ≤ j.succ := hsm.le_iff_le.mp (h11.trans hr1)
      have hj11_le : j.succ ≤ (11 : Fin 12) := by
        change j.val + 1 ≤ 11; omega
      have hj11 : j.succ = 11 := le_antisymm hj11_le hj11_ge
      have hreq : r = exposureKnot 11 := le_antisymm (hj11 ▸ hr1) h11
      have hne : exposureKnot 11 - exposureKnot j.castSucc ≠ 0 := hj11 ▸ hdiff.ne'
      rw [hj11, hreq, div_self hne]
      ring
    · rw [if_neg h11]
      rcases lt_or_eq_of_le hr1 with hlt | heq
      · rw [Finset.sum_eq_single j]
        · rw [if_pos ⟨hr0, hlt⟩]
        · intro i _ hij
          rw [if_neg]
          rintro ⟨hi0, hi1⟩
          exact hij (huniq i j hi0 hi1 hr0 hlt)
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · have hj_lt : j.val + 1 < 11 := by
          by_contra hge
          have hjeq : j.succ = (11 : Fin 12) := by
            ext; change j.val + 1 = 11; omega
          exact h11 (by rw [heq, hjeq])
        let j' : Fin 11 := ⟨j.val + 1, hj_lt⟩
        have hj'_cast : j'.castSucc = j.succ := by ext; rfl
        have hj'0 : exposureKnot j'.castSucc ≤ r := by rw [hj'_cast, heq]
        have hj'1 : r < exposureKnot j'.succ := by
          rw [heq, ← hj'_cast]; exact hsm j'.castSucc_lt_succ
        rw [Finset.sum_eq_single j']
        · rw [if_pos ⟨hj'0, hj'1⟩, hj'_cast, heq, sub_self, zero_div, div_self hdiff.ne']
          ring
        · intro i _ hij
          rw [if_neg]
          rintro ⟨hi0, hi1⟩
          exact hij (huniq i j' hi0 hi1 hj'0 hj'1)
        · intro hj; exact (hj (Finset.mem_univ j')).elim

/-! ## The knots of `paperCtx` -/

/-- Scaled knots. -/
def KN : Array Int := #[0, 8806400000, 18432000000, 30720000000, 44032000000, 60416000000,
  80384000000, 102400000000, 135168000000, 184320000000, 253952000000, 358400000000]

theorem knots_eq : paperCtx.knots = KN := by
  change paperKnotsFile.map (· * (R / 10000)) = KN
  simp [paperKnotsFile, KN, R]

theorem top_eq : paperCtx.top = 358400000000 := by
  unfold Ctx.top
  rw [knots_eq]; rfl

theorem knot_cast (j : Fin 12) : ((rd KN j.val : Int) : ℝ) = exposureKnot j * 102400000000 := by
  fin_cases j <;> simp [KN, rd, exposureKnot, exposureKnotsQ] <;> norm_num

theorem filter_len (p : ℕ → Bool) (n : ℕ) (h : ∀ i, i + 1 < n → p (i + 1) = true → p i = true) :
    ((List.range n).filter p).length ≤ n ∧
      ∀ i < n, (p i = true ↔ i < ((List.range n).filter p).length) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (by omega))
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hp : p n = true
    · have hall : ∀ m ≤ n, p (n - m) = true := by
        intro m
        induction m with
        | zero => intro _; simpa using hp
        | succ m ihm =>
          intro hm
          have := ihm (by omega)
          apply h (n - (m + 1)) (by omega)
          rwa [show n - (m + 1) + 1 = n - m by omega]
      have hlen : ((List.range n).filter p).length = n := by
        rcases Nat.lt_or_ge ((List.range n).filter p).length n with hlt | hge
        · have := (h2 _ hlt).mp (by simpa [Nat.sub_sub_self hlt.le] using hall (n - ((List.range n).filter p).length) (by omega))
          omega
        · omega
      simp only [hlen, List.filter_cons, hp, if_true, List.filter_nil, List.length_singleton]
      refine ⟨le_rfl, fun i hi => ⟨fun _ => hi, fun _ => ?_⟩⟩
      simpa [Nat.sub_sub_self (Nat.lt_succ_iff.mp hi)] using hall (n - i) (by omega)
    · simp only [List.filter_cons, hp, Bool.false_eq_true, if_false, List.filter_nil, List.length_nil,
        Nat.add_zero]
      refine ⟨by omega, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h3 | rfl
      · exact h2 i h3
      · constructor
        · intro h4; exact absurd h4 hp
        · intro h4; omega

theorem segIndex_spec {q : Int} (h0 : 0 ≤ q) (h1 : q ≤ 358400000000) :
    segIndex paperCtx q < 11 ∧ rd KN (segIndex paperCtx q) ≤ q ∧
      q ≤ rd KN (segIndex paperCtx q + 1) := by
  have e : segIndex paperCtx q =
      ((List.range 10).filter (fun i => decide (rd KN (i + 1) < q))).length := by
    unfold segIndex; rw [knots_eq]; rfl
  have hmono : ∀ i < 10, rd KN (i + 1) < rd KN (i + 1 + 1) := by decide
  obtain ⟨g1, g2⟩ := filter_len (fun i => decide (rd KN (i + 1) < q)) 10 (by
    intro i hi h
    have h' := of_decide_eq_true h
    exact decide_eq_true ((hmono i (by omega)).trans h'))
  rw [← e] at g1 g2
  generalize segIndex paperCtx q = j at g1 g2
  refine ⟨by omega, ?_, ?_⟩
  · rcases j with _ | j
    · exact h0
    · exact (of_decide_eq_true ((g2 j (by omega)).mpr (by omega))).le
  · rcases Nat.lt_or_ge j 10 with h | h
    · by_contra hc
      have := (g2 j h).mp (decide_eq_true (not_le.mp hc))
      omega
    · have : j = 10 := by omega
      subst this; exact h1

/-! ## Rounded interpolation -/

theorem ler_bounds (x y r s : Int) (h : 0 < r + s) {gx gy th : ℝ}
    (hx : gx = (x : ℝ) / 1000000000) (hy : gy = (y : ℝ) / 1000000000)
    (hth : th = (s : ℝ) / ((r + s : Int) : ℝ)) :
    ((ler x y r s false : Int) : ℝ) ≤ 17592186044416 * ((1 - th) * gx + th * gy) ∧
      17592186044416 * ((1 - th) * gx + th * gy) ≤ ((ler x y r s true : Int) : ℝ) := by
  have hpos : (0 : Int) < (r + s) * 1000000000 := by omega
  have hr : (0 : ℝ) < (r : ℝ) + s := by exact_mod_cast h
  have e : 17592186044416 * ((1 - th) * gx + th * gy) =
      (((x * r + y * s) * D : Int) : ℝ) / (((r + s) * 1000000000 : Int) : ℝ) := by
    rw [hx, hy, hth, Int.cast_mul _ D, D_cast]
    push_cast
    field_simp
    ring
  rw [e]
  constructor
  · have : ler x y r s false = (x * r + y * s) * D / ((r + s) * 1000000000) := by
      simp [ler]
    rw [this]; exact floor_le hpos
  · have : ler x y r s true = ((x * r + y * s) * D + ((r + s) * 1000000000 - 1)) / ((r + s) * 1000000000) := by
      simp [ler]
    rw [this]; exact le_ceil hpos

theorem interp_bounds_aux {q K0 K1 : Int} (j : Fin 11) {z0 z1 : Int}
    (k0 : (K0 : ℝ) = exposureKnot j.castSucc * 102400000000)
    (k1 : (K1 : ℝ) = exposureKnot j.succ * 102400000000)
    (h2 : K0 ≤ q) (h3 : q ≤ K1) (g : Fin 12 → ℝ)
    (g0 : g j.castSucc = (z0 : ℝ) / 1000000000) (g1 : g j.succ = (z1 : ℝ) / 1000000000) :
    ((ler z0 z1 (K1 - q) (q - K0) false : Int) : ℝ) ≤
        17592186044416 * exposureInterp g ((q : ℝ) / 102400000000) ∧
      17592186044416 * exposureInterp g ((q : ℝ) / 102400000000) ≤
        ((ler z0 z1 (K1 - q) (q - K0) true : Int) : ℝ) := by
  have hsm := Proof_clm_v1.exposureKnot_strictMono j.castSucc_lt_succ
  have h2' : (K0 : ℝ) ≤ q := by exact_mod_cast h2
  have h3' : (q : ℝ) ≤ (K1 : ℝ) := by exact_mod_cast h3
  rw [k0] at h2'
  rw [k1] at h3'
  rw [exposureInterp_seg g j (by rw [le_div_iff₀ (by norm_num)]; exact h2')
    (by rw [div_le_iff₀ (by norm_num)]; exact h3')]
  have hpos : 0 < (K1 - q) + (q - K0) := by
    have : (K0 : ℝ) < (K1 : ℝ) := by
      rw [k0, k1]; linarith
    have : K0 < K1 := by exact_mod_cast this
    omega
  apply ler_bounds _ _ _ _ hpos g0 g1
  push_cast
  rw [k0, k1]
  generalize exposureKnot j.castSucc = u at *
  generalize exposureKnot j.succ = v at *
  have : (0 : ℝ) < v - u := by linarith
  rw [div_eq_div_iff this.ne' (by nlinarith)]
  ring

theorem interp_bounds {q : Int} {j : ℕ} (hj : j < 11) (h2 : rd KN j ≤ q)
    (h3 : q ≤ rd KN (j + 1)) (g : Fin 12 → ℝ)
    (z : ℕ → Int) (hz : ∀ j : Fin 12, g j = (z j.val : ℝ) / 1000000000) :
    ((ler (z j) (z (j + 1)) (rd KN (j + 1) - q) (q - rd KN j) false : Int) : ℝ) ≤
        17592186044416 * exposureInterp g ((q : ℝ) / 102400000000) ∧
      17592186044416 * exposureInterp g ((q : ℝ) / 102400000000) ≤
        ((ler (z j) (z (j + 1)) (rd KN (j + 1) - q) (q - rd KN j) true : Int) : ℝ) :=
  interp_bounds_aux ⟨j, hj⟩ (knot_cast (⟨j, hj⟩ : Fin 11).castSucc)
    (knot_cast (⟨j, hj⟩ : Fin 11).succ) h2 h3 g (hz (⟨j, hj⟩ : Fin 11).castSucc)
    (hz (⟨j, hj⟩ : Fin 11).succ)

/-! ## `loadValues` -/

theorem rd_rows (A B : ℕ) (f : ℕ → ℕ → Int) {k i : ℕ} (hk : k < A) (hi : i < B) :
    rd (Id.run do
      let mut a : Array Int := Array.mkEmpty (A * B)
      for k in [0:A] do
        for i in [0:B] do
          a := a.push (f k i)
      return a) (k * B + i) = f k i := by
  have e : (Id.run do
      let mut a : Array Int := Array.mkEmpty (A * B)
      for k in [0:A] do
        for i in [0:B] do
          a := a.push (f k i)
      return a) = Build.loop (fun k a => Build.loop (fun i a => a.push (f k i)) a B) #[] A := by
    simp only [bind_pure_comp, map_pure]
    rw [Build.forIn_range_id (fun k a => Build.loop (fun i a => a.push (f k i)) a B)]
    · rfl
    · intro k a
      rw [Build.forIn_range_id (fun i a => a.push (f k i))]
      · rfl
      · intro i s; rfl
  rw [e]
  have := Build.loop_inv (n := A) (b := (#[] : Array Int))
    (g := fun k a => Build.loop (fun i a => a.push (f k i)) a B)
    (fun m a => a.size = m * B ∧ ∀ k < m, ∀ i < B, rd a (k * B + i) = f k i)
    ⟨by simp, by simp⟩ (by
      rintro m - a ⟨hs, ha⟩
      have := Build.loop_inv (n := B) (b := a) (g := fun i a => a.push (f m i))
        (fun l a => a.size = m * B + l ∧ (∀ k < m, ∀ i < B, rd a (k * B + i) = f k i) ∧
          ∀ i < l, rd a (m * B + i) = f m i) ⟨hs, ha, by simp⟩ (by
          rintro l - a ⟨h1, h2, h3⟩
          refine ⟨by simp only [Array.size_push, h1]; omega, fun k hk i hi => ?_, fun i hi => ?_⟩
          · rw [Build.rd_push, if_neg, h2 k hk i hi]
            rw [h1]
            have : (k + 1) * B ≤ m * B := Nat.mul_le_mul_right _ hk
            rw [Nat.add_mul] at this
            omega
          · rw [Build.rd_push, h1]
            by_cases h : i = l
            · rw [h, if_pos rfl]
            · rw [if_neg (by omega), h3 i (by omega)])
      obtain ⟨h1, h2, h3⟩ := this
      refine ⟨by rw [h1]; ring, fun k hk i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
      · exact h2 k h i hi
      · exact h3 i hi)
  exact this.2 k hk i hi

theorem loadValues_at (q0 : Int) (post : Bool) {k i : ℕ} (hk : k < TT) (hi : i < N + 1) :
    (loadValues paperCtx q0 post).at k i =
      let q := min q0 paperCtx.top
      let j := segIndex paperCtx q
      ler (paperCtx.costAt j k i) (paperCtx.costAt (j + 1) k i) (rd paperCtx.knots (j + 1) - q)
        (q - rd paperCtx.knots j) post := by
  unfold Values.at loadValues
  exact rd_rows TT (N + 1) (fun k i => ler (paperCtx.costAt (segIndex paperCtx (min q0 paperCtx.top)) k i)
    (paperCtx.costAt (segIndex paperCtx (min q0 paperCtx.top) + 1) k i)
    (rd paperCtx.knots (segIndex paperCtx (min q0 paperCtx.top) + 1) - min q0 paperCtx.top)
        (min q0 paperCtx.top - rd paperCtx.knots (segIndex paperCtx (min q0 paperCtx.top))) post) hk hi

theorem loadValues_a (q0 : Int) (post : Bool) :
    (loadValues paperCtx q0 post).a =
      let q := min q0 paperCtx.top
      let j := segIndex paperCtx q
      ler (rd paperCtx.reserve j) (rd paperCtx.reserve (j + 1)) (rd paperCtx.knots (j + 1) - q)
        (q - rd paperCtx.knots j) (!post) := rfl

theorem costAt_eq (j : Fin 12) {k : ℕ} (hk : k < 8) {i : ℕ} (hi : i < 21) :
    paperCostTable.evalAtKnot (Fin.ofNat 4 (k / 2)) (Fin.ofNat 2 (k % 2)) j (meshPoint i) =
      ((paperCtx.costAt j.val k i : Int) : ℝ) / 1000000000 := by
  unfold CostTable.evalAtKnot
  rw [Proof_clm_4_1_Race2.meshInterp_meshPoint _ (by change i ≤ 20; omega), dif_pos hi]
  change ((paperEntry _ _ _ _ : ℚ) : ℝ) = _
  unfold paperEntry Ctx.costAt
  have e1 : (Fin.ofNat 4 (k / 2)).val = k / 2 := by simp [Fin.ofNat]; omega
  have e2 : (Fin.ofNat 2 (k % 2)).val = k % 2 := by simp [Fin.ofNat]
  have e3 : j.val * 8 + (k / 2) * 2 + k % 2 = j.val * TT + k := by
    change _ = j.val * 8 + k; omega
  rw [e1, e2, e3]
  have e4 : rd (paperCtx.cost.getD (j.val * TT + k) #[]) i =
      (paperCostRows.getD (j.val * TT + k) []).getD i 0 := by
    change rd ((paperCostRows.map List.toArray).toArray.getD (j.val * TT + k) #[]) i = _
    generalize paperCostRows = rows
    unfold rd
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases rows[j.val * TT + k]? <;> simp
  rw [e4]
  have e5 : ((paperCostDenom : ℚ)) = 1000000000 := by unfold paperCostDenom; norm_num
  rw [e5]
  push_cast
  rfl

theorem reserve_eq (j : Fin 12) :
    paperCostTable.a j = ((rd paperCtx.reserve j.val : Int) : ℝ) / 1000000000 := by
  change ((paperBaseline j : ℚ) : ℝ) = _
  unfold paperBaseline
  have e4 : rd paperCtx.reserve j.val = paperBaselineNums.getD j.val 0 := by
    change rd paperBaselineNums.toArray j.val = _
    unfold rd
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have e5 : ((paperCostDenom : ℚ)) = 1000000000 := by unfold paperCostDenom; norm_num
  rw [e4, e5]
  push_cast
  rfl

/-- The cost rows of `loadValues` bracket the exact table values at mesh points. -/
theorem loadValues_row {q0 : Int} (h0 : 0 ≤ q0) {k i : ℕ} (hk : k < 8) (hi : i < 21) :
    (((loadValues paperCtx q0 false).at k i : Int) : ℝ) ≤ 17592186044416 *
      paperCostTable.eval (Fin.ofNat 4 (k / 2)) (Fin.ofNat 2 (k % 2))
        (((min q0 358400000000 : Int) : ℝ) / 102400000000) (meshPoint i) ∧
    17592186044416 *
      paperCostTable.eval (Fin.ofNat 4 (k / 2)) (Fin.ofNat 2 (k % 2))
        (((min q0 358400000000 : Int) : ℝ) / 102400000000) (meshPoint i) ≤
      (((loadValues paperCtx q0 true).at k i : Int) : ℝ) := by
  rw [loadValues_at q0 false hk hi, loadValues_at q0 true hk hi, top_eq, knots_eq]
  obtain ⟨hj, h2, h3⟩ := segIndex_spec (q := min q0 358400000000) (by omega) (by omega)
  exact interp_bounds hj h2 h3 _
    (fun j => paperCtx.costAt j k i) (fun j => costAt_eq j hk hi)

theorem loadValues_base {q0 : Int} (h0 : 0 ≤ q0) :
    (((loadValues paperCtx q0 true).a : Int) : ℝ) ≤ 17592186044416 *
      paperCostTable.evalBaseline (((min q0 358400000000 : Int) : ℝ) / 102400000000) ∧
    17592186044416 *
      paperCostTable.evalBaseline (((min q0 358400000000 : Int) : ℝ) / 102400000000) ≤
      (((loadValues paperCtx q0 false).a : Int) : ℝ) := by
  rw [loadValues_a, loadValues_a, top_eq, knots_eq]
  obtain ⟨hj, h2, h3⟩ := segIndex_spec (q := min q0 358400000000) (by omega) (by omega)
  exact interp_bounds hj h2 h3 _
    (fun j => rd paperCtx.reserve j) (fun j => reserve_eq j)

/-- Table costs are affine on every mesh interval. -/
theorem eval_affine (τ : Fin 4) (e : Fin 2) {q : Int} (h0 : 0 ≤ q) (h1 : q ≤ 358400000000)
    {m : ℕ} (hm : m < 20) : ∃ a b : ℝ, ∀ r ∈ Set.Icc (meshPoint m) (meshPoint (m + 1)),
      paperCostTable.eval τ e ((q : ℝ) / 102400000000) r = a * r + b := by
  obtain ⟨hj, h2, h3⟩ := segIndex_spec h0 h1
  generalize segIndex paperCtx q = j at hj h2 h3
  have k0 := knot_cast (⟨j, hj⟩ : Fin 11).castSucc
  have k1 := knot_cast (⟨j, hj⟩ : Fin 11).succ
  have h2' : ((rd KN j : Int) : ℝ) ≤ q := by exact_mod_cast h2
  have h3' : (q : ℝ) ≤ ((rd KN (j + 1) : Int) : ℝ) := by exact_mod_cast h3
  change ((rd KN j : Int) : ℝ) = _ at k0
  change ((rd KN (j + 1) : Int) : ℝ) = _ at k1
  rw [k0] at h2'
  rw [k1] at h3'
  obtain ⟨a0, b0, hab0⟩ := (Proof_clm_4_1_Race2.meshInterp_isPiecewiseLinear
    (fun k => if hk : k < 21 then paperCostTable.F τ e (⟨j, hj⟩ : Fin 11).castSucc ⟨k, hk⟩ else 0)).2 m hm
  obtain ⟨a1, b1, hab1⟩ := (Proof_clm_4_1_Race2.meshInterp_isPiecewiseLinear
    (fun k => if hk : k < 21 then paperCostTable.F τ e (⟨j, hj⟩ : Fin 11).succ ⟨k, hk⟩ else 0)).2 m hm
  set th : ℝ := ((q : ℝ) / 102400000000 - exposureKnot (⟨j, hj⟩ : Fin 11).castSucc) /
    (exposureKnot (⟨j, hj⟩ : Fin 11).succ - exposureKnot (⟨j, hj⟩ : Fin 11).castSucc) with hth
  refine ⟨(1 - th) * a0 + th * a1, (1 - th) * b0 + th * b1, fun r hr => ?_⟩
  unfold CostTable.eval
  rw [exposureInterp_seg _ ⟨j, hj⟩ (by rw [le_div_iff₀ (by norm_num)]; exact h2')
    (by rw [div_le_iff₀ (by norm_num)]; exact h3'), ← hth]
  unfold CostTable.evalAtKnot
  rw [hab0 r hr, hab1 r hr]
  ring

end Vals
end UL.Proof_clm_v5

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace Vals

/-! ## Branches of the occupancy interpolation -/

/-- `G` is affine on every mesh interval. -/
def AffCells (G : ℝ → ℝ) : Prop :=
  ∀ m < 20, ∃ a b : ℝ, ∀ r ∈ Set.Icc (meshPoint m) (meshPoint (m + 1)), G r = a * r + b

theorem mkBranch_spec {mass index : Int} {br : Branch} (h : mkBranch mass index = some br)
    (hm : 0 ≤ mass) (hi : 0 ≤ index) :
    index = mass * (br.j : Int) + br.r ∧ 0 ≤ br.r ∧ br.r ≤ mass ∧ br.wr = mass - br.r ∧ br.j < 20 := by
  unfold mkBranch at h
  have hN : ((N : ℕ) : Int) = 20 := rfl
  rw [hN] at h
  simp only at h
  set j : Int := if (mass != 0) = true then min (20 - 1) (index / mass) else 0 with hj
  have hj0 : 0 ≤ j ∧ j < 20 := by
    rw [hj]
    split_ifs
    · have := Int.ediv_nonneg hi hm
      omega
    · omega
  split_ifs at h with hc
  obtain ⟨h1, h2⟩ := by simpa using hc
  have h := Option.some.inj h
  subst h
  refine ⟨?_, by dsimp only; linarith, by dsimp only; linarith, rfl, by dsimp only; omega⟩
  dsimp only
  rw [Int.toNat_of_nonneg hj0.1]; ring

theorem branch_value {mass index : Int} {br : Branch} (h : mkBranch mass index = some br)
    (hm : 0 ≤ mass) (hi : 0 ≤ index) {G : ℝ → ℝ} (hG : AffCells G) {vals : Values} {k : ℕ}
    (hv : ∀ i ≤ 20, 0 ≤ G (meshPoint i) ∧
      17592186044416 * G (meshPoint i) ≤ ((vals.at k i : Int) : ℝ))
    {y : ℝ} (hy : (mass : ℝ) * y * 20 = (index : ℝ)) :
    0 ≤ (mass : ℝ) * G y ∧
      17592186044416 * ((mass : ℝ) * G y) ≤ ((br.value vals k : Int) : ℝ) := by
  obtain ⟨e, r0, r1, hw, hj⟩ := mkBranch_spec h hm hi
  have r0' : (0 : ℝ) ≤ br.r := by exact_mod_cast r0
  have r1' : (br.r : ℝ) ≤ mass := by exact_mod_cast r1
  have hm' : (0 : ℝ) ≤ mass := by exact_mod_cast hm
  have e' : (index : ℝ) = mass * (br.j : ℝ) + br.r := by exact_mod_cast e
  have hval : ((br.value vals k : Int) : ℝ) =
      ((mass : ℝ) - br.r) * ((vals.at k br.j : Int) : ℝ) + br.r * ((vals.at k (br.j + 1) : Int) : ℝ) := by
    unfold Branch.value; rw [hw]; push_cast; ring
  obtain ⟨g0, g0'⟩ := hv br.j (by omega)
  obtain ⟨g1, g1'⟩ := hv (br.j + 1) (by omega)
  have hm0 : (0 : ℝ) ≤ (mass : ℝ) - br.r := by linarith
  have key : (mass : ℝ) * G y =
      ((mass : ℝ) - br.r) * G (meshPoint br.j) + br.r * G (meshPoint (br.j + 1)) := by
    rcases eq_or_lt_of_le hm' with h0 | hpos
    · have : (br.r : ℝ) = 0 := by linarith
      rw [← h0, this]; ring
    · obtain ⟨a, b, hab⟩ := hG br.j hj
      have hy' : y = ((br.j : ℝ) + br.r / mass) / 20 := by
        field_simp
        linarith
      have q0 : 0 ≤ (br.r : ℝ) / mass := div_nonneg r0' hm'
      have q1 : (br.r : ℝ) / mass ≤ 1 := (div_le_one hpos).mpr r1'
      have m0 : meshPoint br.j = (br.j : ℝ) / 20 := by simp [meshPoint, meshN]
      have m1 : meshPoint (br.j + 1) = ((br.j : ℝ) + 1) / 20 := by simp [meshPoint, meshN]
      have hle : meshPoint br.j ≤ meshPoint (br.j + 1) := by rw [m0, m1]; linarith
      rw [hab y ⟨by rw [m0, hy']; linarith, by rw [m1, hy']; linarith⟩, hab _ ⟨le_rfl, hle⟩,
        hab _ ⟨hle, le_rfl⟩, m0, m1, hy']
      field_simp
      ring
  rw [key, hval]
  constructor
  · positivity
  · have := mul_le_mul_of_nonneg_left g0' hm0
    have := mul_le_mul_of_nonneg_left g1' r0'
    linarith

/-! ## `meshEnd` -/

/-- The excess part of `Z_η(1 - v)`. -/
noncomputable def exPart (t x η v : ℝ) : ℝ :=
  if η = 0 then min (t * v) (x * (1 - v)) else min (t * v) (min (x * (1 - v)) (x * v / η))

theorem exPart_bounds {t x η v : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hη : 0 ≤ η) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    0 ≤ exPart t x η v ∧ exPart t x η v ≤ x * (1 - v) := by
  have h2 : 0 ≤ 1 - v := by linarith
  unfold exPart
  split_ifs
  · exact ⟨le_min (by positivity) (by positivity), min_le_right _ _⟩
  · exact ⟨le_min (by positivity) (le_min (by positivity) (by positivity)),
      (min_le_right _ _).trans (min_le_left _ _)⟩

/-- `extra` of `meshEnd`. -/
def extraI (eta x d : Int) (v : ℕ) : Int :=
  if eta != 0 then min (9 * min (x * (20 - (v : Int))) (d * (v : Int))) (eta * x * (v : Int))
  else 9 * min (x * (20 - (v : Int))) (d * (v : Int))

theorem etaQ_cases {eta : Int} (h : eta = 0 ∨ eta = 15 ∨ eta = 20 ∨ eta = 30) :
    (eta = 0 ∧ ((etaQ eta : ℚ) : ℝ) = 0) ∨
      (eta ≠ 0 ∧ 0 < ((etaQ eta : ℚ) : ℝ) ∧ ((etaQ eta : ℚ) : ℝ) * (eta : ℝ) = 9) := by
  rcases h with rfl | rfl | rfl | rfl
  · left; constructor <;> simp [etaQ]
  all_goals right; refine ⟨by norm_num, ?_, ?_⟩ <;> norm_num [etaQ]

theorem extraI_cast {eta x d : Int} {v : ℕ} {S : ℝ} (hS : 0 < S)
    (h : eta = 0 ∨ eta = 15 ∨ eta = 20 ∨ eta = 30) :
    ((extraI eta x d v : Int) : ℝ) =
      180 * S * exPart ((d : ℝ) / S) ((x : ℝ) / S) ((etaQ eta : ℚ) : ℝ) ((v : ℝ) / 20) := by
  have h180 : 0 ≤ 180 * S := by positivity
  have e1 : 180 * S * ((d : ℝ) / S * ((v : ℝ) / 20)) = 9 * (d * v) := by field_simp; ring
  have e2 : 180 * S * ((x : ℝ) / S * (1 - (v : ℝ) / 20)) = 9 * (x * (20 - v)) := by field_simp; ring
  have h9 : ∀ a b : ℝ, 9 * min a b = min (9 * a) (9 * b) := fun a b => mul_min_of_nonneg _ _ (by norm_num)
  rcases etaQ_cases h with ⟨h0, hq⟩ | ⟨h0, hq, hq2⟩
  · unfold extraI exPart
    rw [if_pos hq, h0]
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
    push_cast
    rw [mul_min_of_nonneg _ _ h180, e1, e2, h9, min_comm]
  · unfold extraI exPart
    rw [if_neg hq.ne']
    have hb : (eta != 0) = true := by simpa using h0
    simp only [hb, if_true]
    push_cast
    have e3 : 180 * S * ((x : ℝ) / S * ((v : ℝ) / 20) / ((etaQ eta : ℚ) : ℝ)) = eta * x * v := by
      generalize ((etaQ eta : ℚ) : ℝ) = η at hq hq2
      have : (eta : ℝ) = 9 / η := by field_simp; linarith
      rw [this]
      field_simp; ring
    rw [mul_min_of_nonneg _ _ h180, mul_min_of_nonneg _ _ h180, e1, e2, e3, h9, ← min_assoc,
      min_comm (9 * ((d : ℝ) * v))]

theorem meshEnd_eq {law : Law} {x d : Int} {v : ℕ} {m : MeshEnd} (h : meshEnd law x d v = some m) :
    m.Z = D * (9 * d * (20 - (v : Int)) + extraI law.eta x d v) / (9 * (E * law.K) * 20) ∧
    mkBranch (9 * x) (9 * x * (v : Int) + extraI law.eta x d v) = some m.A ∧
    mkBranch (9 * (E * law.K - x)) (9 * ((E * law.K - x) * (v : Int) + d * (20 - (v : Int)))) = some m.B := by
  unfold meshEnd at h
  obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.mp h
  have h := Option.some.inj h
  subst h
  exact ⟨rfl, hA, hB⟩

theorem meshEnd_sound {law : Law} {x d : Int} {v : ℕ} {m : MeshEnd}
    (h : meshEnd law x d v = some m) (hK : 0 < law.K) (hx : 0 ≤ x) (hd : 0 ≤ d)
    (hxd : x + d ≤ 100000000 * law.K) (hv : v ≤ 20)
    (he : law.eta = 0 ∨ law.eta = 15 ∨ law.eta = 20 ∨ law.eta = 30) {xr tr : ℝ}
    (hxr : xr = (x : ℝ) / (100000000 * law.K)) (htr : tr = (d : ℝ) / (100000000 * law.K)) :
    ((m.Z : Int) : ℝ) ≤ 17592186044416 *
      smoothedControl tr xr ((etaQ law.eta : ℚ) : ℝ) (1 - meshPoint v) ∧
    ∀ {G : ℝ → ℝ}, AffCells G → ∀ {vals : Values} {k : ℕ},
      (∀ i ≤ 20, 0 ≤ G (meshPoint i) ∧
        17592186044416 * G (meshPoint i) ≤ ((vals.at k i : Int) : ℝ)) →
      0 ≤ posteriorOp xr tr (smoothedControl tr xr ((etaQ law.eta : ℚ) : ℝ)) 1 G (meshPoint v) ∧
      17592186044416 *
        posteriorOp xr tr (smoothedControl tr xr ((etaQ law.eta : ℚ) : ℝ)) 1 G (meshPoint v) ≤
        (((m.A.value vals k + m.B.value vals k + (9 * (100000000 * law.K) - 1)) /
          (9 * (100000000 * law.K)) : Int) : ℝ) := by
  obtain ⟨hZ, hA, hB⟩ := meshEnd_eq h
  have hEE : E = 100000000 := rfl
  rw [hEE] at hZ hB
  have hKr : (0 : ℝ) < law.K := by exact_mod_cast hK
  have hS : (0 : ℝ) < 100000000 * (law.K : ℝ) := by positivity
  have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hdR : (0 : ℝ) ≤ d := by exact_mod_cast hd
  have hxdR : (x : ℝ) + d ≤ 100000000 * law.K := by exact_mod_cast hxd
  have hvR : (v : ℝ) ≤ 20 := by exact_mod_cast hv
  have hvR0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hex := extraI_cast (x := x) (d := d) (v := v) hS he
  rw [← hxr, ← htr] at hex
  have hmp : meshPoint v = (v : ℝ) / 20 := by simp [meshPoint, meshN]
  have hη : 0 ≤ ((etaQ law.eta : ℚ) : ℝ) := by
    rcases etaQ_cases he with ⟨_, h⟩ | ⟨_, h, _⟩
    · exact h.ge
    · exact h.le
  have hxr0 : 0 ≤ xr := by rw [hxr]; positivity
  have htr0 : 0 ≤ tr := by rw [htr]; positivity
  obtain ⟨b0, b1⟩ := exPart_bounds (η := ((etaQ law.eta : ℚ) : ℝ)) (v := (v : ℝ) / 20) htr0 hxr0 hη
    (by positivity) (by linarith)
  have hsc : smoothedControl tr xr ((etaQ law.eta : ℚ) : ℝ) (1 - meshPoint v) =
      tr * (1 - (v : ℝ) / 20) + exPart tr xr ((etaQ law.eta : ℚ) : ℝ) ((v : ℝ) / 20) := by
    rw [SoundConcave.smoothedControl_one_sub_meshPoint_eq _ _ _ hv, hmp]
    rfl
  set P := exPart tr xr ((etaQ law.eta : ℚ) : ℝ) ((v : ℝ) / 20) with hP
  generalize extraI law.eta x d v = ex at hex hZ hA
  have hxS : (x : ℝ) = xr * (100000000 * law.K) := by rw [hxr]; field_simp
  have hdS : (d : ℝ) = tr * (100000000 * law.K) := by rw [htr]; field_simp
  generalize hSS : (100000000 * (law.K : ℝ)) = S at *
  constructor
  · have hden : (0 : Int) < 9 * (100000000 * law.K) * 20 := by positivity
    rw [hZ, hsc]
    refine (floor_le hden).trans (le_of_eq ?_)
    rw [Int.cast_mul, D_cast]
    push_cast
    rw [hSS, hex, hdS]
    field_simp
    ring
  · intro G hG vals k hvals
    have hex0 : 0 ≤ ex := by
      have : (0 : ℝ) ≤ ex := by rw [hex]; positivity
      exact_mod_cast this
    have hv0 : (0 : Int) ≤ 20 - (v : Int) := by omega
    have hSx : 0 ≤ 100000000 * law.K - x := by linarith
    obtain ⟨p1, q1⟩ := branch_value hA (by positivity) (by positivity) hG hvals
      (y := branchCoverage1 xr tr (smoothedControl tr xr ((etaQ law.eta : ℚ) : ℝ)) (meshPoint v)) (by
        unfold branchCoverage1
        simp only
        rw [hsc, hmp]
        push_cast
        rw [hex, hxS]
        rcases eq_or_lt_of_le hxr0 with h0 | hpos
        · rw [← h0] at b1 ⊢
          have : P = 0 := by linarith
          rw [this]; ring
        · field_simp
          ring)
    obtain ⟨p0, q0⟩ := branch_value hB (by positivity) (by positivity) hG hvals
      (y := branchCoverage0 xr tr (smoothedControl tr xr ((etaQ law.eta : ℚ) : ℝ)) 1 (meshPoint v)) (by
        unfold branchCoverage0
        simp only
        rw [hmp]
        push_cast
        rw [hSS, hdS, hxS]
        have hxt : xr + tr ≤ 1 := by
          have : (xr + tr) * S ≤ 1 * S := by linarith
          exact le_of_mul_le_mul_right this hS
        rcases eq_or_lt_of_le (show 0 ≤ 1 - xr by linarith) with h0 | hpos
        · have h1 : xr = 1 := by linarith
          have h2 : tr = 0 := by linarith
          rw [h1, h2]; ring
        · field_simp
          ring)
    unfold posteriorOp
    generalize G (branchCoverage1 xr tr (smoothedControl tr xr ((etaQ law.eta : ℚ) : ℝ)) (meshPoint v)) = G1 at *
    generalize G (branchCoverage0 xr tr (smoothedControl tr xr ((etaQ law.eta : ℚ) : ℝ)) 1 (meshPoint v)) = G0 at *
    push_cast at p1 q1 p0 q0
    rw [hxS] at p1 q1
    rw [hSS, hxS] at p0 q0
    have hden : (0 : Int) < 9 * (100000000 * law.K) := by positivity
    have hc := le_ceil (a := m.A.value vals k + m.B.value vals k) hden
    have hdenR : ((9 * (100000000 * law.K) : Int) : ℝ) = 9 * S := by push_cast; rw [hSS]
    rw [hdenR, Int.cast_add] at hc
    have e : xr * G1 + (1 - xr) * G0 = (9 * (xr * S) * G1 + 9 * (S - xr * S) * G0) / (9 * S) := by
      field_simp
    rw [e]
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · refine le_trans ?_ hc
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith

/-! ## Tilted old cost and products -/

theorem old_sound {raw flp ang : Int} {p Fu Ff : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hu : (raw : ℝ) ≤ 17592186044416 * Fu) (hf : (flp : ℝ) ≤ 17592186044416 * Ff)
    (h1 : (ang : ℝ) ≤ 17592186044416 * p) (h2 : 17592186044416 * p ≤ (ang : ℝ) + 1) :
    ((raw + mul (ang + (if flp - raw < 0 then 1 else 0)) (flp - raw) : Int) : ℝ) ≤
      17592186044416 * ((1 - p) * Fu + p * Ff) := by
  have a1 := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hp1)
  have a2 := mul_le_mul_of_nonneg_left hf hp0
  have a3 := mul_le (ang + (if flp - raw < 0 then 1 else 0)) (flp - raw)
  have a4 : ((ang + (if flp - raw < 0 then 1 else 0) : Int) : ℝ) * ((flp - raw : Int) : ℝ) /
      17592186044416 ≤ p * ((flp : ℝ) - raw) := by
    rw [div_le_iff₀ (by norm_num)]
    split_ifs with hs
    · have hs' : (flp : ℝ) - raw ≤ 0 := by
        have : flp - raw ≤ 0 := hs.le
        exact_mod_cast this
      push_cast
      have := mul_le_mul_of_nonpos_right h2 hs'
      linarith
    · have hs' : 0 ≤ (flp : ℝ) - raw := by
        have : 0 ≤ flp - raw := not_lt.mp hs
        exact_mod_cast this
      push_cast
      have := mul_le_mul_of_nonneg_right h1 hs'
      linarith
  push_cast at a3 a4 ⊢
  linarith

theorem mulup_ge {dpl p : Int} {s P : ℝ} (hs : 0 ≤ s) (hP : 0 ≤ P)
    (h1 : 17592186044416 * s ≤ dpl) (h2 : 17592186044416 * P ≤ p) :
    17592186044416 * (s * P) ≤ ((mulup dpl p : Int) : ℝ) := by
  refine le_trans ?_ (le_mulup dpl p)
  rw [le_div_iff₀ (by norm_num)]
  have : (0 : ℝ) ≤ dpl := le_trans (by positivity) h1
  have h3 := mul_le_mul_of_nonneg_left h2 this
  have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 17592186044416 * P by positivity)
  linarith

theorem tripleSum_0 (f : Fin 2 → Fin 2 → Fin 2 → ℝ) : tripleSum 0 f = f 0 0 0 := by
  simp [tripleSum, Fin.sum_univ_two]
theorem tripleSum_1 (f : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    tripleSum 1 f = f 0 0 1 + f 0 1 0 + f 1 0 0 := by
  simp [tripleSum, Fin.sum_univ_two]
theorem tripleSum_2 (f : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    tripleSum 2 f = f 0 1 1 + f 1 0 1 + f 1 1 0 := by
  simp [tripleSum, Fin.sum_univ_two, add_assoc]
theorem tripleSum_3 (f : Fin 2 → Fin 2 → Fin 2 → ℝ) : tripleSum 3 f = f 1 1 1 := by
  simp [tripleSum, Fin.sum_univ_two]

end Vals
end UL.Proof_clm_v5

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace Vals

theorem up_le_of_le {n d c : Int} (hd : 0 < d) (h : n ≤ c * d) : up n d ≤ c := by
  unfold up
  have : (n + (d - 1)) / d < c + 1 := by
    apply Int.ediv_lt_of_lt_mul hd
    linarith
  omega

/-! ## Endpoint data -/

/-- What `endData` guarantees at spend `t` along the exposure edge `φ`. -/
structure EndOK (L : LawQ) (φ : PhaseQ) (t : ℝ) (e : EndData) : Prop where
  dpl : e.dpl = D - e.pl
  price_lo : ((e.pl : Int) : ℝ) ≤ 17592186044416 * L.price t
  price_hi : 17592186044416 * L.price t ≤ ((e.pu : Int) : ℝ)
  pu_le : e.pu ≤ D
  p0 : 0 ≤ L.price t
  p1 : L.price t ≤ 1
  F : ∀ k < 8, ∀ i < 21, ((e.F.at k i : Int) : ℝ) ≤ 17592186044416 *
    paperCostTable.eval (Fin.ofNat 4 (k / 2)) (Fin.ofNat 2 (k % 2)) (φ.eval t) (meshPoint i)
  G : ∀ k < 8, ∀ i < 21, 17592186044416 *
    paperCostTable.eval (Fin.ofNat 4 (k / 2)) (Fin.ofNat 2 (k % 2))
      (exposureUpdate (φ.eval t) t 1) (meshPoint i) ≤ ((e.G.at k i : Int) : ℝ)
  Gaff : ∀ τ b, AffCells (paperCostTable.eval τ b (exposureUpdate (φ.eval t) t 1))
  Gnn : ∀ τ b, ∀ i ≤ 20, 0 ≤ paperCostTable.eval τ b (exposureUpdate (φ.eval t) t 1) (meshPoint i)
  Gan : 0 ≤ paperCostTable.evalBaseline (exposureUpdate (φ.eval t) t 1)
  Fa : 17592186044416 * paperCostTable.evalBaseline (φ.eval t) ≤ ((e.F.a : Int) : ℝ)
  Ga : ((e.G.a : Int) : ℝ) ≤
    17592186044416 * paperCostTable.evalBaseline (exposureUpdate (φ.eval t) t 1)

theorem endData_eq {law : Law} {ph : Phase} {a : Int} {e : EndData}
    (he : endData paperCtx law ph a = some e) :
    (0 ≤ ph.at a ∧ ph.at a ≤ 358400000000) ∧
    e = { t := a, pl := (law.price a).1, pu := (law.price a).2, dpl := D - (law.price a).1,
          F := loadValues paperCtx (ph.at a) false,
          G := loadValues paperCtx (ph.at a + a * 1024) true } := by
  unfold endData at he
  simp only [top_eq] at he
  split_ifs at he with hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨hc, (Option.some.inj he).symm⟩

theorem qE_cast (a : Int) : ((qE a : ℚ) : ℝ) = (a : ℝ) / 100000000 := by
  unfold qE; push_cast; rfl

theorem interp_int {law : Law} {r : List (Int × Int)} (h : law.lo < law.hi) (u v : ℚ) (a : Int) :
    (lawQ law r).interp (u, v) ((qE a : ℚ) : ℝ) =
      ((u : ℝ) * (law.hi - a) + v * (a - law.lo)) / (law.hi - law.lo) := by
  have hR : (0 : ℝ) < (law.hi : ℝ) - law.lo := by
    have : (law.lo : ℝ) < law.hi := by exact_mod_cast h
    linarith
  unfold LawQ.interp
  change (u : ℝ) + (((qE a : ℚ) : ℝ) - ((qE law.lo : ℚ) : ℝ)) /
    (((qE law.hi : ℚ) : ℝ) - ((qE law.lo : ℚ) : ℝ)) * ((v : ℝ) - u) = _
  rw [qE_cast, qE_cast, qE_cast]
  have : (law.hi : ℝ) / 100000000 - (law.lo : ℝ) / 100000000 ≠ 0 := by
    have : 0 < ((law.hi : ℝ) - law.lo) / 100000000 := by positivity
    rw [sub_div] at this; exact this.ne'
  field_simp
  ring

theorem price_eq {law : Law} {r : List (Int × Int)} (h : law.lo < law.hi) (a : Int) :
    17592186044416 * (lawQ law r).price ((qE a : ℚ) : ℝ) =
      (((law.p0 * (law.hi - a) + law.p1 * (a - law.lo)) * D : Int) : ℝ) /
        ((P * (law.hi - law.lo) : Int) : ℝ) := by
  have hR : (0 : ℝ) < (law.hi : ℝ) - law.lo := by
    have : (law.lo : ℝ) < law.hi := by exact_mod_cast h
    linarith
  unfold LawQ.price
  change 17592186044416 * (lawQ law r).interp (qP law.p0, qP law.p1) ((qE a : ℚ) : ℝ) = _
  rw [interp_int h, Int.cast_mul, D_cast, show P = 1000000000000 from rfl]
  unfold qP
  push_cast
  field_simp

theorem phase_eval (ph : Phase) (a : Int) :
    (phaseQ ph).eval ((qE a : ℚ) : ℝ) = ((ph.at a : Int) : ℝ) / 102400000000 := by
  unfold PhaseQ.eval phaseQ Phase.at
  rw [qE_cast]
  unfold qR
  push_cast
  ring

theorem update_eval (q a : Int) :
    exposureUpdate ((q : ℝ) / 102400000000) ((qE a : ℚ) : ℝ) 1 =
      ((min (q + a * 1024) 358400000000 : Int) : ℝ) / 102400000000 := by
  unfold exposureUpdate exposureCap
  rw [qE_cast, Int.cast_min, ← min_div_div_right (by norm_num), min_comm]
  push_cast
  congr 1
  · ring
  · norm_num

theorem endData_ok {law : Law} {r : List (Int × Int)} (hF : LawFacts law r) {a : Int}
    (hla : law.lo ≤ a) (hbh : a ≤ law.hi) {ph : Phase} {e : EndData}
    (he : endData paperCtx law ph a = some e) :
    EndOK (lawQ law r) (phaseQ ph) ((qE a : ℚ) : ℝ) e ∧ e.t = a := by
  obtain ⟨⟨h0, h1⟩, rfl⟩ := endData_eq he
  refine ⟨?_, rfl⟩
  have hd : (0 : Int) < P * (law.hi - law.lo) :=
    Int.mul_pos (by decide) (by have := hF.lo_lt_hi; omega)
  have ha0 : 0 ≤ a := hF.lo_nonneg.trans hla
  have hp := Cell.price_mem (L := lawQ law r) hF.wellFormed (t := ((qE a : ℚ) : ℝ))
    (by
      change ((qE law.lo : ℚ) : ℝ) ≤ _
      rw [qE_cast, qE_cast]
      have : (law.lo : ℝ) ≤ a := by exact_mod_cast hla
      linarith)
    (by
      change _ ≤ ((qE law.hi : ℚ) : ℝ)
      rw [qE_cast, qE_cast]
      have : (a : ℝ) ≤ law.hi := by exact_mod_cast hbh
      linarith)
  have hG0 : 0 ≤ ph.at a + a * 1024 := by omega
  have hmin : min (ph.at a) 358400000000 = ph.at a := min_eq_left h1
  have m0 : 0 ≤ min (ph.at a + a * 1024) 358400000000 := by omega
  have m1 : min (ph.at a + a * 1024) 358400000000 ≤ 358400000000 := by omega
  have hmax : maxExposure = 7 / 2 := by norm_num [maxExposure, maxExposureQ, exposureKnotsQ]
  have hmem : ((min (ph.at a + a * 1024) 358400000000 : Int) : ℝ) / 102400000000 ∈
      Set.Icc (0 : ℝ) maxExposure := by
    have m0' : (0 : ℝ) ≤ ((min (ph.at a + a * 1024) 358400000000 : Int) : ℝ) := by exact_mod_cast m0
    have m1' : ((min (ph.at a + a * 1024) 358400000000 : Int) : ℝ) ≤ 358400000000 := by exact_mod_cast m1
    rw [hmax]
    constructor
    · positivity
    · rw [div_le_iff₀ (by norm_num)]; linarith
  constructor
  · rfl
  · rw [price_eq hF.lo_lt_hi]; exact floor_le hd
  · rw [price_eq hF.lo_lt_hi]; exact le_up hd
  · have h2 : 17592186044416 * (lawQ law r).price ((qE a : ℚ) : ℝ) ≤ 17592186044416 := by
      linarith [hp.2]
    have hd' : (0 : ℝ) < ((P * (law.hi - law.lo) : Int) : ℝ) := by exact_mod_cast hd
    rw [price_eq hF.lo_lt_hi, div_le_iff₀ hd', ← D_cast] at h2
    exact up_le_of_le hd (by exact_mod_cast h2)
  · exact hp.1
  · exact hp.2
  · intro k hk i hi
    have := (loadValues_row h0 hk hi).1
    rw [hmin] at this
    rw [phase_eval]; exact this
  · intro k hk i hi
    rw [phase_eval, update_eval]
    exact (loadValues_row hG0 hk hi).2
  · intro τ b m hm
    rw [phase_eval, update_eval]
    exact eval_affine τ b m0 m1 hm
  · intro τ b i hi
    rw [phase_eval, update_eval]
    have := (P_clm_v1.2.2 τ b _ hmem).1 (meshPoint i) (SoundConcave.meshPoint_mem_Icc' hi)
    exact this.1.trans this.2.1
  · rw [phase_eval, update_eval]
    exact (P_clm_v1.2.1 _ hmem).1
  · have := (loadValues_base h0).2
    rw [hmin] at this
    rw [phase_eval]; exact this
  · rw [phase_eval, update_eval]
    exact (loadValues_base hG0).1

/-! ## Constant terms -/

theorem constTerms_eq (law : Law) (e0 e1 : EndData) :
    ∀ k : Fin 4,
    let s := fun (er ej : EndData) => mul (D - er.pu) ej.G.a
    let tax := fun (er : EndData) => mulup (up (gamma0 * D) E) er.pu
    let z := fun (ei ej er : EndData) =>
      s er ej * ei.t / E - tax er - up (law.rate * D * ei.t) (E * E)
    let w := fun (_ ej er : EndData) => s er ej - ej.F.a - tax er
    rd (constTerms law #[e0, e1]).1 k.val =
      ![z e0 e0 e0, z e0 e0 e1 + z e0 e1 e0 + z e1 e0 e0,
        z e0 e1 e1 + z e1 e0 e1 + z e1 e1 e0, z e1 e1 e1] k ∧
    rd (constTerms law #[e0, e1]).2 k.val =
      ![w e0 e0 e0, w e0 e0 e1 + w e0 e1 e0 + w e1 e0 e0,
        w e0 e1 e1 + w e1 e0 e1 + w e1 e1 e0, w e1 e1 e1] k := by
  intro k
  unfold constTerms
  simp only [Std.Range.forIn_eq_forIn_range', Std.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, List.range', List.forIn_cons, List.forIn_nil, pure_bind]
  fin_cases k <;> simp [rd, Id.run] <;> exact ⟨rfl, rfl⟩

theorem term0 {L : LawQ} {φ : PhaseQ} {ti tj tr : ℝ} {a : Int} {ei ej er : EndData} {rate : Int}
    (hj : EndOK L φ tj ej) (hr : EndOK L φ tr er) (ha : 0 ≤ a) (hi : ei.t = a)
    (hti : ti = (a : ℝ) / 100000000) (hfee : ((L.fee : ℚ) : ℝ) = (rate : ℝ) / 100000000) :
    ((mul (D - er.pu) ej.G.a * ei.t / E - mulup (up (gamma0 * D) E) er.pu -
      up (rate * D * ei.t) (E * E) : Int) : ℝ) ≤ 17592186044416 *
      ((1 - L.price tr) * paperCostTable.evalBaseline (exposureUpdate (φ.eval tj) tj 1) * ti -
        gammaChk * L.price tr - ((L.fee : ℚ) : ℝ) * ti) ∧
    ((mul (D - er.pu) ej.G.a - ej.F.a - mulup (up (gamma0 * D) E) er.pu : Int) : ℝ) ≤
      17592186044416 *
      ((1 - L.price tr) * paperCostTable.evalBaseline (exposureUpdate (φ.eval tj) tj 1) -
        gammaChk * L.price tr - paperCostTable.evalBaseline (φ.eval tj)) := by
  have hX := hj.Gan
  have hE : (0 : Int) < E := by decide
  have hEE : (0 : Int) < E * E := by decide
  have haR : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hti0 : 0 ≤ ti := by rw [hti]; positivity
  have hEr : ((E : Int) : ℝ) = 100000000 := by rw [show E = 100000000 from rfl]; norm_num
  have hx0 : (0 : ℝ) ≤ 17592186044416 - er.pu := by
    have : ((er.pu : Int) : ℝ) ≤ ((D : Int) : ℝ) := by exact_mod_cast hr.pu_le
    rw [D_cast] at this; linarith
  have hs := mul_le (D - er.pu) ej.G.a
  have hgoal : 17592186044416 * gammaChk ≤ ((up (gamma0 * D) E : Int) : ℝ) := by
    refine le_trans (le_of_eq ?_) (le_up hE)
    rw [Int.cast_mul, D_cast, hEr, show gamma0 = 60001000 from rfl]
    unfold gammaChk gammaChkQ
    norm_num
  have hg0 : 0 ≤ gammaChk := by unfold gammaChk gammaChkQ; norm_num
  have htax := mulup_ge hg0 hr.p0 hgoal hr.price_hi
  have hfee' : 17592186044416 * (((L.fee : ℚ) : ℝ) * ti) ≤ ((up (rate * D * ei.t) (E * E) : Int) : ℝ) := by
    refine le_trans (le_of_eq ?_) (le_up hEE)
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, D_cast, hEr, hfee, hti, hi]
    ring
  have hfl := floor_le (a := mul (D - er.pu) ej.G.a * ei.t) hE
  rw [Int.cast_mul, hEr, hi, mul_div_assoc, ← hti] at hfl
  have hs2 : ((mul (D - er.pu) ej.G.a : Int) : ℝ) ≤ 17592186044416 *
      ((1 - L.price tr) * paperCostTable.evalBaseline (exposureUpdate (φ.eval tj) tj 1)) := by
    refine hs.trans ?_
    rw [div_le_iff₀ (by norm_num), Int.cast_sub, D_cast]
    have h1 := mul_le_mul_of_nonneg_left hj.Ga hx0
    have h2 : (17592186044416 : ℝ) - er.pu ≤ 17592186044416 * (1 - L.price tr) := by
      linarith [hr.price_hi]
    have h3 := mul_le_mul_of_nonneg_right h2
      (show 0 ≤ 17592186044416 * paperCostTable.evalBaseline (exposureUpdate (φ.eval tj) tj 1) by positivity)
    linarith
  have hs3 := mul_le_mul_of_nonneg_right hs2 hti0
  have hFa := hj.Fa
  rw [hi] at hfee' ⊢
  generalize mul (D - er.pu) ej.G.a = s at *
  generalize mulup (up (gamma0 * D) E) er.pu = tax at *
  generalize up (rate * D * a) (E * E) = fe at *
  generalize s * a / E = sa at *
  push_cast
  constructor <;> linarith

end Vals

open Vals in
/-- V3: the affine constant terms are lower bounds of `A_k` at `X = 0` and `X = 1`. -/
theorem constTerms_sound {law : Law} {r : List (Int × Int)} (hF : LawFacts law r) {a b : Int}
    (hla : law.lo ≤ a) (hab : a < b) (hbh : b ≤ law.hi) {ph : Phase} {e0 e1 : EndData}
    (he0 : endData paperCtx law ph a = some e0) (he1 : endData paperCtx law ph b = some e1)
    (C : CellQ) (hCa : C.a = qE a) (hCb : C.b = qE b) (k : Fin 4) :
    ((rd (constTerms law #[e0, e1]).1 k.val : ℤ) : ℝ) / 17592186044416 ≤
        aK gammaChk paperCostTable (lawQ law r) C (phaseQ ph) k 0 ∧
    ((rd (constTerms law #[e0, e1]).2 k.val : ℤ) : ℝ) / 17592186044416 ≤
        aK gammaChk paperCostTable (lawQ law r) C (phaseQ ph) k 1 := by
  obtain ⟨h0, t0⟩ := endData_ok hF hla (hab.le.trans hbh) he0
  obtain ⟨h1, t1⟩ := endData_ok hF (hla.trans hab.le) hbh he1
  have ha0 : 0 ≤ a := hF.lo_nonneg.trans hla
  have hb0 : 0 ≤ b := ha0.trans hab.le
  have hfee : (((lawQ law r).fee : ℚ) : ℝ) = (law.rate : ℝ) / 100000000 := qE_cast _
  have T000 := term0 (ei := e0) h0 h0 ha0 t0 (qE_cast a) hfee
  have T001 := term0 (ei := e0) h0 h1 ha0 t0 (qE_cast a) hfee
  have T010 := term0 (ei := e0) h1 h0 ha0 t0 (qE_cast a) hfee
  have T011 := term0 (ei := e0) h1 h1 ha0 t0 (qE_cast a) hfee
  have T100 := term0 (ei := e1) h0 h0 hb0 t1 (qE_cast b) hfee
  have T101 := term0 (ei := e1) h0 h1 hb0 t1 (qE_cast b) hfee
  have T110 := term0 (ei := e1) h1 h0 hb0 t1 (qE_cast b) hfee
  have T111 := term0 (ei := e1) h1 h1 hb0 t1 (qE_cast b) hfee
  obtain ⟨c0, c1⟩ := constTerms_eq law e0 e1 k
  have E0 : ((C.tEnd 0 : ℚ) : ℝ) = ((qE a : ℚ) : ℝ) := by simp [CellQ.tEnd, hCa]
  have E1 : ((C.tEnd 1 : ℚ) : ℝ) = ((qE b : ℚ) : ℝ) := by simp [CellQ.tEnd, hCb]
  rw [c0, c1, div_le_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
  clear c0 c1 h0 h1 he0 he1
  unfold aK
  fin_cases k
  · change ((_ : Int) : ℝ) ≤ tripleSum 0 _ * _ ∧ ((_ : Int) : ℝ) ≤ tripleSum 0 _ * _
    rw [tripleSum_0, tripleSum_0]
    simp only [aTerm, E0, E1, Fin.zero_eta, Matrix.cons_val_zero]
    constructor
    · refine T000.1.trans (le_of_eq (by ring))
    · refine T000.2.trans (le_of_eq (by ring))
  · change ((_ + _ + _ : Int) : ℝ) ≤ tripleSum 1 _ * _ ∧ ((_ + _ + _ : Int) : ℝ) ≤ tripleSum 1 _ * _
    rw [tripleSum_1, tripleSum_1]
    simp only [aTerm, E0, E1]
    rw [Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_add]
    constructor
    · refine (add_le_add (add_le_add T001.1 T010.1) T100.1).trans (le_of_eq (by ring))
    · refine (add_le_add (add_le_add T001.2 T010.2) T100.2).trans (le_of_eq (by ring))
  · change ((_ + _ + _ : Int) : ℝ) ≤ tripleSum 2 _ * _ ∧ ((_ + _ + _ : Int) : ℝ) ≤ tripleSum 2 _ * _
    rw [tripleSum_2, tripleSum_2]
    simp only [aTerm, E0, E1]
    rw [Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_add]
    constructor
    · refine (add_le_add (add_le_add T011.1 T101.1) T110.1).trans (le_of_eq (by ring))
    · refine (add_le_add (add_le_add T011.2 T101.2) T110.2).trans (le_of_eq (by ring))
  · change ((_ : Int) : ℝ) ≤ tripleSum 3 _ * _ ∧ ((_ : Int) : ℝ) ≤ tripleSum 3 _ * _
    rw [tripleSum_3, tripleSum_3]
    simp only [aTerm, E0, E1]
    constructor
    · refine T111.1.trans (le_of_eq (by ring))
    · refine T111.2.trans (le_of_eq (by ring))

end UL.Proof_clm_v5

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace Vals

/-! ## The value rows of one arc -/

theorem pos_eq {law : Law} {r : List (Int × Int)} (h : law.lo < law.hi) (hK : 0 < law.K)
    {X Y a x : Int} (hx : law.pos X Y a = some x) :
    pathAt (lawQ law r) ((X : ℚ) / (100000000 * (law.K : ℚ))) ((Y : ℚ) / (100000000 * (law.K : ℚ)))
      ((qE a : ℚ) : ℝ) = (x : ℝ) / (100000000 * law.K) := by
  unfold Law.pos at hx
  split_ifs at hx with hc
  have hx := Option.some.inj hx
  have hd : (law.hi - law.lo) ∣ (Y - X) := Int.dvd_of_emod_eq_zero (by simpa using hc)
  obtain ⟨z, hz⟩ := hd
  have hne : law.hi - law.lo ≠ 0 := by omega
  rw [hz, Int.mul_ediv_cancel_left _ hne] at hx
  have hR : (0 : ℝ) < (law.hi : ℝ) - law.lo := by
    have : (law.lo : ℝ) < law.hi := by exact_mod_cast h
    linarith
  have hKr : (0 : ℝ) < law.K := by exact_mod_cast hK
  have hY : (Y : ℝ) = X + (law.hi - law.lo) * z := by
    have : Y = X + (law.hi - law.lo) * z := by linarith
    exact_mod_cast this
  unfold pathAt
  rw [interp_int h, ← hx]
  push_cast
  rw [hY]
  field_simp
  ring

theorem etaOf_cases (b : Int) :
    etaOf b = 0 ∨ etaOf b = 15 ∨ etaOf b = 20 ∨ etaOf b = 30 := by
  unfold etaOf; split_ifs <;> simp

theorem flip_idx : ∀ k < 8, (k ^^^ 1) < 8 ∧ (k ^^^ 1) / 2 = k / 2 ∧ (k ^^^ 1) % 2 = 1 - k % 2 := by
  decide

/-- The old-rival entry `raw + mul (ang + bump) slope` is below the tilted old cost. -/
theorem old_entry {L : LawQ} {φ : PhaseQ} {s : ℝ} {e : EndData} (hj : EndOK L φ s e)
    {tilt K a x ang : Int} {k v : ℕ} (hk : k < 8) (hv : v ≤ 20) (hK : 0 < K)
    (ht0 : 0 ≤ tilt) (ht1 : tilt ≤ 400) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hxa : x + a * K ≤ 100000000 * K)
    (hang : ang = tilt * D * a * (if k % 2 == 1 then 100000000 * K - x - a * K else x)
      / (100 * 100000000 * (100000000 * K))) {c t xr : ℝ} (hc : c = (tilt : ℝ) / 100)
    (ht : t = (a : ℝ) / 100000000) (hxr : xr = (x : ℝ) / (100000000 * K)) :
    ((e.F.at k v + mul (ang + (if e.F.at (k ^^^ 1) v - e.F.at k v < 0 then 1 else 0))
        (e.F.at (k ^^^ 1) v - e.F.at k v) : Int) : ℝ) ≤ 17592186044416 *
      tiltedOld paperCostTable c t xr (Fin.ofNat 4 (k / 2)) (Fin.ofNat 2 (k % 2)) (φ.eval s)
        (meshPoint v) := by
  obtain ⟨f1, f2, f3⟩ := flip_idx k hk
  have hu := hj.F k hk v (by omega)
  have hf := hj.F _ f1 v (by omega)
  rw [f2, f3] at hf
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hden : (0 : Int) < 100 * 100000000 * (100000000 * K) := by positivity
  have haR : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hc0 : 0 ≤ c := by
    have : (0 : ℝ) ≤ tilt := by exact_mod_cast ht0
    rw [hc]; positivity
  have hc1 : c ≤ 4 := by
    have : (tilt : ℝ) ≤ 400 := by exact_mod_cast ht1
    rw [hc]; linarith
  have ht0' : 0 ≤ t := by rw [ht]; positivity
  have hx0' : 0 ≤ xr := by rw [hxr]; positivity
  have hxt : xr + t ≤ 1 := by
    have h1 : (x : ℝ) + a * K ≤ 100000000 * K := by exact_mod_cast hxa
    have : xr + t = ((x : ℝ) + a * K) / (100000000 * K) := by
      rw [hxr, ht]; field_simp
    rw [this, div_le_one (by positivity)]; exact h1
  have quarter : ∀ y : ℝ, 0 ≤ y → y + t ≤ 1 → 0 ≤ c * t * y ∧ c * t * y ≤ 1 := by
    intro y hy hyt
    refine ⟨by positivity, ?_⟩
    have h1 : t * y ≤ 1 / 4 := by nlinarith [sq_nonneg (t - y)]
    have h2 : 0 ≤ t * y := by positivity
    have := mul_le_mul hc1 h1 h2 (by norm_num)
    linarith
  rcases Nat.mod_two_eq_zero_or_one k with hb | hb
  · have hb' : (k % 2 == 1) = false := by rw [hb]; rfl
    rw [hb', if_neg (by simp)] at hang
    rw [hb] at hu hf ⊢
    obtain ⟨p0, p1⟩ := quarter xr hx0' hxt
    have e1 : 17592186044416 * (c * t * xr) = ((tilt * D * a * x : Int) : ℝ) /
        ((100 * 100000000 * (100000000 * K) : Int) : ℝ) := by
      rw [hc, ht, hxr, Int.cast_mul, Int.cast_mul, Int.cast_mul, D_cast]
      push_cast
      field_simp
      ring
    have := old_sound p0 p1 hu hf (ang := ang)
      (by rw [hang, e1]; exact floor_le hden) (by rw [hang, e1]; exact (lt_floor hden).le)
    refine this.trans (le_of_eq ?_)
    unfold tiltedOld
    change _ * ((1 - c * t * xr) * paperCostTable.eval _ 0 _ _ + c * t * xr * paperCostTable.eval _ 1 _ _) =
      _ * ((1 - c * t * (1 - t)) * paperCostTable.eval _ 0 _ _ + _ + _)
    ring
  · have hb' : (k % 2 == 1) = true := by rw [hb]; rfl
    rw [hb', if_pos rfl] at hang
    rw [hb] at hu hf ⊢
    obtain ⟨p0, p1⟩ := quarter (1 - t - xr) (by linarith) (by linarith)
    have e1 : 17592186044416 * (c * t * (1 - t - xr)) =
        ((tilt * D * a * (100000000 * K - x - a * K) : Int) : ℝ) /
        ((100 * 100000000 * (100000000 * K) : Int) : ℝ) := by
      rw [hc, ht, hxr, Int.cast_mul, Int.cast_mul, Int.cast_mul, D_cast]
      push_cast
      field_simp
      ring
    have := old_sound p0 p1 hu hf (ang := ang)
      (by rw [hang, e1]; exact floor_le hden) (by rw [hang, e1]; exact (lt_floor hden).le)
    refine this.trans (le_of_eq ?_)
    unfold tiltedOld
    change _ * ((1 - c * t * (1 - t - xr)) * paperCostTable.eval _ 1 _ _ +
        c * t * (1 - t - xr) * paperCostTable.eval _ 0 _ _) =
      _ * ((1 - c * t * (1 - t)) * paperCostTable.eval _ 1 _ _ + _ + _)
    ring

/-- Purely arithmetic assembly of the four rows. -/
theorem rows_assemble {Z0 Z1 o00 o01 o10 o11 d0 d1 p00 p01 p10 p11 : Int}
    {z0 z1 w00 w01 w10 w11 s0 s1 q00 q01 q10 q11 : ℝ}
    (hZ0 : (Z0 : ℝ) ≤ 17592186044416 * z0) (hZ1 : (Z1 : ℝ) ≤ 17592186044416 * z1)
    (ho00 : (o00 : ℝ) ≤ 17592186044416 * w00) (ho01 : (o01 : ℝ) ≤ 17592186044416 * w01)
    (ho10 : (o10 : ℝ) ≤ 17592186044416 * w10) (ho11 : (o11 : ℝ) ≤ 17592186044416 * w11)
    (hs0 : 0 ≤ s0) (hs1 : 0 ≤ s1)
    (hd0 : 17592186044416 * s0 ≤ d0) (hd1 : 17592186044416 * s1 ≤ d1)
    (h00 : 0 ≤ q00 ∧ 17592186044416 * q00 ≤ p00) (h01 : 0 ≤ q01 ∧ 17592186044416 * q01 ≤ p01)
    (h10 : 0 ≤ q10 ∧ 17592186044416 * q10 ≤ p10) (h11 : 0 ≤ q11 ∧ 17592186044416 * q11 ≤ p11) :
    ((Z0 + o00 - mulup d0 p00 : Int) : ℝ) ≤ 17592186044416 * (z0 + w00 - s0 * q00) ∧
    ((2 * Z0 + Z1 + o00 + (o01 + o10) - mulup d1 p00 - mulup d0 (p01 + p10) : Int) : ℝ) ≤
      17592186044416 * ((z0 + w00 - s1 * q00) + (z0 + w01 - s0 * q01) + (z1 + w10 - s0 * q10)) ∧
    ((2 * Z1 + Z0 + o11 + (o01 + o10) - mulup d0 p11 - mulup d1 (p01 + p10) : Int) : ℝ) ≤
      17592186044416 * ((z0 + w01 - s1 * q01) + (z1 + w10 - s1 * q10) + (z1 + w11 - s0 * q11)) ∧
    ((Z1 + o11 - mulup d1 p11 : Int) : ℝ) ≤ 17592186044416 * (z1 + w11 - s1 * q11) := by
  have hc : 17592186044416 * (q01 + q10) ≤ ((p01 + p10 : Int) : ℝ) := by
    push_cast; linarith [h01.2, h10.2]
  have hc0 : 0 ≤ q01 + q10 := add_nonneg h01.1 h10.1
  have m1 := mulup_ge hs0 h00.1 hd0 h00.2
  have m2 := mulup_ge hs1 h00.1 hd1 h00.2
  have m3 := mulup_ge hs0 hc0 hd0 hc
  have m4 := mulup_ge hs1 hc0 hd1 hc
  have m5 := mulup_ge hs0 h11.1 hd0 h11.2
  have m6 := mulup_ge hs1 h11.1 hd1 h11.2
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end Vals

open Vals in
/-- V2: the four value rows of one arc at one mesh point are lower bounds of `Y_k` (scale `D`). -/
theorem arcVals_sound {law : Law} {r : List (Int × Int)} (hF : LawFacts law r) {a b : Int}
    (hla : law.lo ≤ a) (hab : a < b) (hbh : b ≤ law.hi) {ph : Phase} {e0 e1 : EndData}
    (he0 : endData paperCtx law ph a = some e0) (he1 : endData paperCtx law ph b = some e1)
    {X Y x0 x1 : Int} (hX0 : 0 ≤ X) (hX1 : X ≤ law.K * (100000000 - law.lo))
    (hY0 : 0 ≤ Y) (hY1 : Y ≤ law.K * (100000000 - law.hi))
    (hx0 : law.pos X Y a = some x0) (hx1 : law.pos X Y b = some x1)
    (hx00 : 0 ≤ x0) (hx01 : x0 + a * law.K ≤ 100000000 * law.K)
    (hx10 : 0 ≤ x1) (hx11 : x1 + b * law.K ≤ 100000000 * law.K)
    {v : Nat} (hv : v ≤ 20) {m0 m1 : MeshEnd}
    (hm0 : meshEnd law x0 (a * law.K) v = some m0) (hm1 : meshEnd law x1 (b * law.K) v = some m1)
    {k : Nat} (hk : k < 8) {ang0 ang1 : Int}
    (hang0 : ang0 = law.tilt * D * a * (if k % 2 == 1 then 100000000 * law.K - x0 - a * law.K else x0)
      / (100 * 100000000 * (100000000 * law.K)))
    (hang1 : ang1 = law.tilt * D * b * (if k % 2 == 1 then 100000000 * law.K - x1 - b * law.K else x1)
      / (100 * 100000000 * (100000000 * law.K)))
    (ha0 : 0 ≤ ang0) (ha0' : ang0 ≤ D) (ha1 : 0 ≤ ang1) (ha1' : ang1 ≤ D)
    (C : CellQ) (hCa : C.a = qE a) (hCb : C.b = qE b) (i : Fin 4) :
    (((match i with
        | 0 => (arcVals e0 e1 (9 * (100000000 * law.K) - 1) (9 * (100000000 * law.K)) k m0 m1 ang0 ang1 v).1
        | 1 => (arcVals e0 e1 (9 * (100000000 * law.K) - 1) (9 * (100000000 * law.K)) k m0 m1 ang0 ang1 v).2.1
        | 2 => (arcVals e0 e1 (9 * (100000000 * law.K) - 1) (9 * (100000000 * law.K)) k m0 m1 ang0 ang1 v).2.2.1
        | 3 => (arcVals e0 e1 (9 * (100000000 * law.K) - 1) (9 * (100000000 * law.K)) k m0 m1 ang0 ang1 v).2.2.2) : Int) : ℝ)
      / 17592186044416 ≤
      yK paperCostTable (lawQ law r) C (phaseQ ph) ((X : ℚ) / (100000000 * (law.K : ℚ)))
        ((Y : ℚ) / (100000000 * (law.K : ℚ))) (Fin.ofNat 4 (k / 2)) (Fin.ofNat 2 (k % 2)) i
        (meshPoint v) := by
  obtain ⟨h0, -⟩ := endData_ok hF hla (hab.le.trans hbh) he0
  obtain ⟨h1, -⟩ := endData_ok hF (hla.trans hab.le) hbh he1
  have han : 0 ≤ a := hF.lo_nonneg.trans hla
  have hbn : 0 ≤ b := han.trans hab.le
  have hK := hF.K_pos
  have hKr : (0 : ℝ) < law.K := by exact_mod_cast hK
  have heta : law.eta = 0 ∨ law.eta = 15 ∨ law.eta = 20 ∨ law.eta = 30 := by
    rw [hF.eta_eq]; exact etaOf_cases _
  have P0 := pos_eq (r := r) hF.lo_lt_hi hK hx0
  have P1 := pos_eq (r := r) hF.lo_lt_hi hK hx1
  have hta : ((qE a : ℚ) : ℝ) = ((a * law.K : Int) : ℝ) / (100000000 * law.K) := by
    rw [qE_cast]; push_cast; field_simp
  have htb : ((qE b : ℚ) : ℝ) = ((b * law.K : Int) : ℝ) / (100000000 * law.K) := by
    rw [qE_cast]; push_cast; field_simp
  obtain ⟨z0, g0⟩ := meshEnd_sound hm0 hK hx00 (by positivity) hx01 hv heta P0 hta
  obtain ⟨z1, g1⟩ := meshEnd_sound hm1 hK hx10 (by positivity) hx11 hv heta P1 htb
  have G0 := fun i (hi : i ≤ 20) => And.intro
    (h0.Gnn (Fin.ofNat 4 (k / 2)) (Fin.ofNat 2 (k % 2)) i hi) (h0.G k hk i (by omega))
  have G1 := fun i (hi : i ≤ 20) => And.intro
    (h1.Gnn (Fin.ofNat 4 (k / 2)) (Fin.ofNat 2 (k % 2)) i hi) (h1.G k hk i (by omega))
  have q00 := g0 (h0.Gaff _ _) G0
  have q01 := g0 (h1.Gaff _ _) G1
  have q10 := g1 (h0.Gaff _ _) G0
  have q11 := g1 (h1.Gaff _ _) G1
  have hc : (((lawQ law r).tilt : ℚ) : ℝ) = (law.tilt : ℝ) / 100 := by
    change (((law.tilt : ℚ) / 100 : ℚ) : ℝ) = _; push_cast; rfl
  have o00 := old_entry h0 hk hv hK hF.tilt_nonneg hF.tilt_le han hx00 hx01 hang0 hc (qE_cast a) P0
  have o01 := old_entry h1 hk hv hK hF.tilt_nonneg hF.tilt_le han hx00 hx01 hang0 hc (qE_cast a) P0
  have o10 := old_entry h0 hk hv hK hF.tilt_nonneg hF.tilt_le hbn hx10 hx11 hang1 hc (qE_cast b) P1
  have o11 := old_entry h1 hk hv hK hF.tilt_nonneg hF.tilt_le hbn hx10 hx11 hang1 hc (qE_cast b) P1
  have d0 : 17592186044416 * (1 - (lawQ law r).price ((qE a : ℚ) : ℝ)) ≤ ((e0.dpl : Int) : ℝ) := by
    rw [h0.dpl, Int.cast_sub, D_cast]; linarith [h0.price_lo]
  have d1 : 17592186044416 * (1 - (lawQ law r).price ((qE b : ℚ) : ℝ)) ≤ ((e1.dpl : Int) : ℝ) := by
    rw [h1.dpl, Int.cast_sub, D_cast]; linarith [h1.price_lo]
  obtain ⟨R0, R1, R2, R3⟩ := rows_assemble z0 z1 o00 o01 o10 o11 (sub_nonneg.mpr h0.p1)
    (sub_nonneg.mpr h1.p1) d0 d1 q00 q01 q10 q11
  have E0 : ((C.tEnd 0 : ℚ) : ℝ) = ((qE a : ℚ) : ℝ) := by simp [CellQ.tEnd, hCa]
  have E1 : ((C.tEnd 1 : ℚ) : ℝ) = ((qE b : ℚ) : ℝ) := by simp [CellQ.tEnd, hCb]
  rw [div_le_iff₀ (by norm_num), mul_comm _ (17592186044416 : ℝ)]
  clear he0 he1 h0 h1 g0 g1 G0 G1 hm0 hm1
  unfold yK
  fin_cases i
  · change _ ≤ _ * tripleSum 0 _
    rw [tripleSum_0]
    simp only [yTerm, E0, E1]
    exact R0
  · change _ ≤ _ * tripleSum 1 _
    rw [tripleSum_1]
    simp only [yTerm, E0, E1]
    exact R1
  · change _ ≤ _ * tripleSum 2 _
    rw [tripleSum_2]
    simp only [yTerm, E0, E1]
    exact R2
  · change _ ≤ _ * tripleSum 3 _
    rw [tripleSum_3]
    simp only [yTerm, E0, E1]
    exact R3

end UL.Proof_clm_v5
