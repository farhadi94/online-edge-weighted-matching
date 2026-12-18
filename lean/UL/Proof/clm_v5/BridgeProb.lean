import UL.Proof.clm_v5.SoundBridge
import Mathlib.RingTheory.Polynomial.Bernstein
set_option autoImplicit false

/-!
# Soundness of the binomial table of `marked.cpp`

`probAt_sound`: the table entry `prob[n][j][k]` is at most `2^54` times the probability that the
tested key lies in class `k` and exactly `j` of `n` other i.i.d. uniform keys precede it.
-/

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace BridgeProb

/-! ## Binomial weights -/

/-- Binomial probability `C(i,r) p^r (1-p)^(i-r)`. -/
noncomputable def bpmf (p : ℝ) (i r : ℕ) : ℝ := (bernsteinPolynomial ℝ i r).eval p

theorem bpmf_eq (p : ℝ) (i r : ℕ) :
    bpmf p i r = (i.choose r : ℝ) * p ^ r * (1 - p) ^ (i - r) := by
  simp [bpmf, bernsteinPolynomial]

theorem bpmf_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (i r : ℕ) : 0 ≤ bpmf p i r := by
  rw [bpmf_eq]
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem bpmf_succ_zero (p : ℝ) (i : ℕ) : bpmf p (i + 1) 0 = (1 - p) * bpmf p i 0 := by
  simp [bpmf_eq, pow_succ]; ring

theorem bpmf_succ_succ (p : ℝ) (i r : ℕ) :
    bpmf p (i + 1) (r + 1) = (1 - p) * bpmf p i (r + 1) + p * bpmf p i r := by
  simp only [bpmf_eq, Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.add_sub_add_right]
  rcases Nat.lt_or_ge r i with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, i = r + 1 + d := ⟨i - (r + 1), by omega⟩
    have e1 : r + 1 + d - r = d + 1 := by omega
    have e2 : r + 1 + d - (r + 1) = d := by omega
    rw [e1, e2]; push_cast; ring
  · rw [Nat.choose_eq_zero_of_lt (show i < r + 1 by omega)]
    push_cast; ring

/-- `P(Bin(n+1,p) ≥ j+1)`. -/
noncomputable def btail (n j : ℕ) (p : ℝ) : ℝ := ∑ r ∈ Finset.Ico j (n + 1), bpmf p (n + 1) (r + 1)

theorem hasDerivAt_btail (n j : ℕ) (hj : j ≤ n) (p : ℝ) :
    HasDerivAt (btail n j) (((n : ℝ) + 1) * bpmf p n j) p := by
  have h : HasDerivAt (btail n j)
      (∑ r ∈ Finset.Ico j (n + 1), ((n : ℝ) + 1) * (bpmf p n r - bpmf p n (r + 1))) p := by
    unfold btail
    apply HasDerivAt.fun_sum
    intro r _
    have := (bernsteinPolynomial ℝ (n + 1) (r + 1)).hasDerivAt p
    rw [bernsteinPolynomial.derivative_succ] at this
    simpa [bpmf] using this
  convert h using 1
  rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
  have := Finset.sum_range_sub' (fun t => bpmf p n (j + t)) (n + 1 - j)
  simp only [← add_assoc] at this
  rw [this]
  have e : j + (n + 1 - j) = n + 1 := by omega
  rw [e, add_zero, bpmf_eq p n (n + 1)]
  simp

theorem btail_sub (n j : ℕ) (hj : j ≤ n) (a b : ℝ) :
    btail n j b - btail n j a =
      ((n : ℝ) + 1) * ∫ θ in a..b, (n.choose j : ℝ) * θ ^ j * (1 - θ) ^ (n - j) := by
  rw [← intervalIntegral.integral_const_mul]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    have := hasDerivAt_btail n j hj x
    rwa [bpmf_eq] at this
  · apply Continuous.intervalIntegrable
    fun_prop

/-- Upper tail summed downwards from the top, as the code does. -/
theorem tail_hi (n j : ℕ) (hj : j ≤ n) (p : ℝ) :
    ∑ t ∈ Finset.range (n - j + 1), bpmf p (n + 1) (n + 1 - t) = btail n j p := by
  unfold btail
  rw [Finset.sum_Ico_eq_sum_range, show n + 1 - j = n - j + 1 by omega,
    ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro t ht
  have := Finset.mem_range.1 ht
  congr 1; omega

theorem tail_lo (n j : ℕ) (hj : j ≤ n) (p : ℝ) :
    ∑ t ∈ Finset.range (j + 1), bpmf (1 - p) (n + 1) (n + 1 - t) = 1 - btail n j p := by
  have h1 : ∑ t ∈ Finset.range (n + 1 + 1), bpmf p (n + 1) t = 1 := by
    have := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum ℝ (n + 1))
    simpa [Polynomial.eval_finset_sum, bpmf] using this
  have h2 : ∑ t ∈ Finset.range (j + 1), bpmf (1 - p) (n + 1) (n + 1 - t) =
      ∑ t ∈ Finset.range (j + 1), bpmf p (n + 1) t := by
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.1 ht
    have e : n + 1 - (n + 1 - t) = t := by omega
    rw [bpmf_eq, bpmf_eq, e, Nat.choose_symm (by omega)]
    ring
  have h3 : btail n j p = ∑ t ∈ Finset.Ico (j + 1) (n + 1 + 1), bpmf p (n + 1) t := by
    unfold btail
    rw [Finset.sum_Ico_add' (fun t => bpmf p (n + 1) t) j (n + 1) 1]
  rw [h2, h3, ← h1, ← Finset.sum_range_add_sum_Ico _ (show j + 1 ≤ n + 1 + 1 by omega)]
  ring

/-! ## Arrays -/

theorem rd_set (a : Array Int) (i j : ℕ) (v : Int) (hi : i < a.size) :
    rd (a.set! i v) j = if i = j then v else rd a j := by
  unfold rd
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  split_ifs <;> simp_all

theorem size_set (a : Array Int) (i : ℕ) (v : Int) : (a.set! i v).size = a.size := by
  simp

theorem rd_replicate (n i : ℕ) : rd (Array.replicate n (0 : Int)) i = 0 := by
  unfold rd
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split_ifs <;> rfl

/-- Integer floor division is at most real division. -/
theorem cast_ediv_le (z d : ℤ) (hd : 0 < d) : ((z / d : ℤ) : ℝ) ≤ (z : ℝ) / (d : ℝ) := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hd']
  exact_mod_cast Int.ediv_mul_le z hd.ne'

/-! ## One binomial step -/

/-- The new value of `w[j]`. -/
def stepVal (p : Int) (w : Array Int) (j : ℕ) : Int :=
  ((10000 - p) * rd w j + (if j > 0 then p * rd w (j - 1) else 0)) / 10000

theorem binomStep_spec (p : Int) (i : ℕ) (w : Array Int) (hw : i < w.size) :
    (binomStep p i w).size = w.size ∧
    ∀ j, rd (binomStep p i w) j = if j ≤ i then stepVal p w j else rd w j := by
  have key : ∀ m, m ≤ i + 1 →
      ((List.range m).foldl (fun w jj =>
        let j := i - jj
        let prev : Int := if j > 0 then p * rd w (j - 1) else 0
        w.set! j (((10000 - p) * rd w j + prev) / 10000)) w).size = w.size ∧
      ∀ j, rd ((List.range m).foldl (fun w jj =>
        let j := i - jj
        let prev : Int := if j > 0 then p * rd w (j - 1) else 0
        w.set! j (((10000 - p) * rd w j + prev) / 10000)) w) j =
          if i < j + m ∧ j ≤ i then stepVal p w j else rd w j := by
    intro m
    induction m with
    | zero => intro _; refine ⟨rfl, fun j => ?_⟩; rw [if_neg (by omega)]; rfl
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by rw [size_set, h1], fun j => ?_⟩
      rw [rd_set _ _ _ _ (by rw [h1]; omega)]
      by_cases hj : i - m = j
      · rw [if_pos hj, if_pos (show i < j + (m + 1) ∧ j ≤ i by omega), h2, h2,
          if_neg (show ¬ (i < i - m + m ∧ i - m ≤ i) by omega),
          if_neg (show ¬ (i < i - m - 1 + m ∧ i - m - 1 ≤ i) by omega), hj]
        rfl
      · rw [if_neg hj, h2]
        by_cases hc : i < j + m ∧ j ≤ i
        · rw [if_pos hc, if_pos (by omega)]
        · rw [if_neg hc, if_neg (by omega)]
  obtain ⟨h1, h2⟩ := key (i + 1) le_rfl
  refine ⟨h1, fun j => (h2 j).trans ?_⟩
  by_cases hj : j ≤ i
  · rw [if_pos hj, if_pos (by omega)]
  · rw [if_neg hj, if_neg (by omega)]

/-- Initial row. -/
def wInit : Array Int := (Array.replicate (NB + 2) (0 : Int)).set! 0 W

/-- Row `m` of the rounded binomial recursion. -/
def wRow (p : Int) : ℕ → Array Int
  | 0 => wInit
  | m + 1 => binomStep p (m + 1) (wRow p m)

theorem wInit_size : wInit.size = 372 := by
  unfold wInit; rw [size_set, Array.size_replicate]; rfl

theorem wRow_size (p : Int) (m : ℕ) (hm : m ≤ 371) : (wRow p m).size = 372 := by
  induction m with
  | zero => exact wInit_size
  | succ m ih =>
    have h := ih (by omega)
    exact ((binomStep_spec p (m + 1) (wRow p m) (by omega)).1).trans h

theorem wRow_bound (p : Int) (h0 : 0 ≤ p) (h1 : p ≤ 10000) (m : ℕ) (hm : m ≤ 371) (j : ℕ) :
    0 ≤ rd (wRow p m) j ∧
    ((rd (wRow p m) j : ℤ) : ℝ) ≤ (2 : ℝ) ^ 54 * bpmf ((p : ℝ) / 10000) m j := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) / 10000 := by
    have : (0 : ℝ) ≤ p := by exact_mod_cast h0
    positivity
  have hp1 : (p : ℝ) / 10000 ≤ 1 := by
    have : (p : ℝ) ≤ 10000 := by exact_mod_cast h1
    rw [div_le_one (by norm_num)]; exact this
  induction m generalizing j with
  | zero =>
    have : rd (wRow p 0) j = if 0 = j then W else 0 := by
      show rd wInit j = _
      unfold wInit
      rw [rd_set _ _ _ _ (by rw [Array.size_replicate]; unfold NB; omega), rd_replicate]
    rw [this]
    split_ifs with h
    · subst h
      refine ⟨by unfold W; norm_num, ?_⟩
      rw [bpmf_eq]; unfold W; norm_num
    · refine ⟨le_rfl, ?_⟩
      have := bpmf_nonneg hp0 hp1 0 j
      push_cast; positivity
  | succ m ih =>
    have ih := fun j => ih (by omega) j
    have hs := wRow_size p m (by omega)
    have hspec := (binomStep_spec p (m + 1) (wRow p m) (by omega)).2 j
    show 0 ≤ rd (binomStep p (m + 1) (wRow p m)) j ∧
      ((rd (binomStep p (m + 1) (wRow p m)) j : ℤ) : ℝ) ≤ _
    rw [hspec]
    have hfl : ∀ z : ℤ, ((z / 10000 : ℤ) : ℝ) ≤ (z : ℝ) / 10000 := by
      intro z
      have := cast_ediv_le z 10000 (by norm_num)
      simpa using this
    have h1' : (0 : ℤ) ≤ 10000 - p := by omega
    have h1r : (0 : ℝ) ≤ 10000 - (p : ℝ) := by exact_mod_cast h1'
    have h0r : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h0
    split_ifs with hj
    · unfold stepVal
      cases j with
      | zero =>
        simp only [gt_iff_lt, lt_irrefl, if_false, add_zero]
        refine ⟨Int.ediv_nonneg (mul_nonneg h1' (ih 0).1) (by norm_num), (hfl _).trans ?_⟩
        rw [bpmf_succ_zero]
        have := mul_le_mul_of_nonneg_left (ih 0).2 h1r
        push_cast
        rw [div_le_iff₀ (by norm_num)]
        linarith
      | succ j =>
        simp only [gt_iff_lt, Nat.succ_pos, if_true, Nat.add_sub_cancel]
        refine ⟨Int.ediv_nonneg (add_nonneg (mul_nonneg h1' (ih _).1)
          (mul_nonneg h0 (ih _).1)) (by norm_num), (hfl _).trans ?_⟩
        rw [bpmf_succ_succ]
        have e1 := mul_le_mul_of_nonneg_left (ih (j + 1)).2 h1r
        have e2 := mul_le_mul_of_nonneg_left (ih j).2 h0r
        push_cast
        rw [div_le_iff₀ (by norm_num)]
        linarith
    · refine ⟨(ih j).1, (ih j).2.trans ?_⟩
      have e1 : bpmf ((p : ℝ) / 10000) m j = 0 := by
        rw [bpmf_eq, Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [e1, mul_zero]
      have := bpmf_nonneg hp0 hp1 (m + 1) j
      positivity

/-! ## Loops acting on one cell -/

/-- On arrays of size `S`, `f` preserves the size and acts on cell `x` as `φ`. -/
def Acts (S x : ℕ) (f : Array Int → Array Int) (φ : Int → Int) : Prop :=
  ∀ a : Array Int, a.size = S → (f a).size = S ∧ rd (f a) x = φ (rd a x)

theorem acts_fold_add (S x : ℕ) (F : ℕ → Array Int → Array Int) (c : ℕ → Int) (m : ℕ)
    (h : ∀ t < m, Acts S x (F t) (· + c t)) :
    Acts S x (fun a => (List.range' 0 m).foldl (fun b t => F t b) a)
      (· + ∑ t ∈ Finset.range m, c t) := by
  induction m with
  | zero => intro a ha; simp [ha]
  | succ m ih =>
    intro a ha
    obtain ⟨h1, h2⟩ := ih (fun t ht => h t (by omega)) a ha
    obtain ⟨h3, h4⟩ := h m (by omega) _ h1
    simp only [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, zero_add]
    refine ⟨h3, ?_⟩
    rw [h4]
    beta_reduce at h2 ⊢
    rw [h2, Finset.sum_range_succ, add_assoc]

theorem acts_fold_miss (S x : ℕ) (F : ℕ → Array Int → Array Int) (m : ℕ)
    (h : ∀ t < m, Acts S x (F t) id) :
    Acts S x (fun a => (List.range' 0 m).foldl (fun b t => F t b) a) id := by
  have := acts_fold_add S x F (fun _ => 0) m (fun t ht a ha => by simpa using h t ht a ha)
  intro a ha
  simpa using this a ha

theorem acts_fold_hit (S x : ℕ) (F : ℕ → Array Int → Array Int) (φ : Int → Int) (m t0 : ℕ)
    (h0 : t0 < m) (hit : Acts S x (F t0) φ) (h : ∀ t < m, t ≠ t0 → Acts S x (F t) id) :
    Acts S x (fun a => (List.range' 0 m).foldl (fun b t => F t b) a) φ := by
  induction m with
  | zero => omega
  | succ m ih =>
    intro a ha
    simp only [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, zero_add]
    by_cases e : t0 = m
    · subst e
      obtain ⟨h1, h2⟩ := acts_fold_miss S x F t0 (fun t ht => h t (by omega) (by omega)) a ha
      obtain ⟨h3, h4⟩ := hit _ h1
      refine ⟨h3, ?_⟩
      rw [h4]; beta_reduce at h2; rw [h2]; rfl
    · obtain ⟨h1, h2⟩ := ih (by omega) (fun t ht => h t (by omega)) a ha
      obtain ⟨h3, h4⟩ := h m (by omega) (fun q => e q.symm) _ h1
      refine ⟨h3, ?_⟩
      rw [h4]; beta_reduce at h2; rw [← h2]; rfl

/-! ## The tail-accumulation loops -/

/-- Inner (`jj`) loop: running sum `s` added to the cell `idx jj`. -/
def jLoop (idx : ℕ → ℕ) (f : ℕ → Int) (m : ℕ) (a : Array Int) : MProd (Array Int) Int :=
  (List.range' 0 m).foldl (fun b jj =>
    ⟨b.1.set! (idx jj) (rd b.1 (idx jj) + (b.2 + f jj)), b.2 + f jj⟩) ⟨a, 0⟩

theorem jLoop_spec (S x : ℕ) (idx : ℕ → ℕ) (f : ℕ → Int) (m : ℕ)
    (hidx : ∀ t < m, idx t < S) (a : Array Int) (ha : a.size = S) :
    (jLoop idx f m a).1.size = S ∧ (jLoop idx f m a).2 = ∑ t ∈ Finset.range m, f t ∧
    rd (jLoop idx f m a).1 x = rd a x +
      ∑ t ∈ Finset.range m, if idx t = x then ∑ u ∈ Finset.range (t + 1), f u else 0 := by
  induction m with
  | zero => simp [jLoop, ha]
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun t ht => hidx t (by omega))
    have e : jLoop idx f (m + 1) a =
        ⟨(jLoop idx f m a).1.set! (idx m)
          (rd (jLoop idx f m a).1 (idx m) + ((jLoop idx f m a).2 + f m)),
          (jLoop idx f m a).2 + f m⟩ := by
      simp only [jLoop, List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
        zero_add]
    rw [e]
    refine ⟨by rw [size_set, h1], by rw [h2, Finset.sum_range_succ], ?_⟩
    rw [rd_set _ _ _ _ (by rw [h1]; exact hidx m (by omega)), Finset.sum_range_succ, h2,
      ← Finset.sum_range_succ f m]
    split_ifs with hx
    · rw [hx, h3]; ring
    · rw [h3]; ring

/-- Numerator of the success probability for class `k`, direction `dir`. -/
def pOf (cuts : Array Int) (k dir : ℕ) : Int :=
  if (dir == 1) = true then 10000 - rd cuts k else rd cuts (k + 1)

/-- Target cell for trial count `i`, loop index `jj`. -/
def idxOf (k dir i jj : ℕ) : ℕ :=
  probIdx (i - 1) (if (dir == 1) = true then i - (i - jj) else i - jj - 1) k

/-- Middle (`i`) loop. -/
def iLoop (p : Int) (k dir m : ℕ) (a : Array Int) : MProd (Array Int) (Array Int) :=
  (List.range' 1 m).foldl (fun b i =>
    ⟨(jLoop (idxOf k dir i) (fun jj => rd (binomStep p i b.2) (i - jj)) i b.1).1,
      binomStep p i b.2⟩) ⟨a, wInit⟩

/-- Contribution of the `i`-loop iteration with trial count `i` to cell `x`. -/
def contrib (p : Int) (k dir x i : ℕ) : Int :=
  ∑ t ∈ Finset.range i, if idxOf k dir i t = x then
    ∑ u ∈ Finset.range (t + 1), rd (wRow p i) (i - u) else 0

/-- Size of the table. -/
def tabSize : ℕ := (NB + 1) * (NB + 1) * 4

theorem probIdx_lt {n j k : ℕ} (hn : n ≤ 370) (hj : j ≤ 370) (hk : k < 4) :
    probIdx n j k < tabSize := by
  unfold probIdx tabSize NB; omega

theorem probIdx_inj {n j k n' j' k' : ℕ} (hj : j ≤ 370) (hj' : j' ≤ 370) (hk : k < 4)
    (hk' : k' < 4) (h : probIdx n j k = probIdx n' j' k') : n = n' ∧ j = j' ∧ k = k' := by
  unfold probIdx NB at h; omega

theorem idxOf_lt {k dir i jj : ℕ} (hk : k < 4) (hi : i ≤ 371) (hj : jj < i) :
    idxOf k dir i jj < tabSize := by
  unfold idxOf
  apply probIdx_lt (by omega) _ hk
  split_ifs <;> omega

theorem iLoop_spec (x : ℕ) (p : Int) (k dir m : ℕ) (hk : k < 4) (hm : m ≤ 371) (a : Array Int)
    (ha : a.size = tabSize) :
    (iLoop p k dir m a).1.size = tabSize ∧ (iLoop p k dir m a).2 = wRow p m ∧
    rd (iLoop p k dir m a).1 x = rd a x + ∑ i ∈ Finset.range m, contrib p k dir x (i + 1) := by
  induction m with
  | zero => simp [iLoop, ha, wRow]
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have e : iLoop p k dir (m + 1) a =
        ⟨(jLoop (idxOf k dir (m + 1))
            (fun jj => rd (binomStep p (m + 1) (iLoop p k dir m a).2) (m + 1 - jj)) (m + 1)
            (iLoop p k dir m a).1).1,
          binomStep p (m + 1) (iLoop p k dir m a).2⟩ := by
      simp only [iLoop, List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Nat.add_comm 1 m]
    rw [e, h2]
    obtain ⟨g1, -, g3⟩ := jLoop_spec tabSize x (idxOf k dir (m + 1))
      (fun jj => rd (binomStep p (m + 1) (wRow p m)) (m + 1 - jj)) (m + 1)
      (fun t ht => idxOf_lt hk hm ht) _ h1
    refine ⟨g1, rfl, ?_⟩
    rw [Finset.sum_range_succ, ← add_assoc, ← h3]
    exact g3

/-- The first phase of `mkProb`. -/
def phase1 (cuts : Array Int) (a : Array Int) : Array Int :=
  (List.range' 0 4).foldl (fun b k =>
    (List.range' 0 2).foldl (fun b dir => (iLoop (pOf cuts k dir) k dir (NB + 1) b).1) b) a

/-- The normalization phase of `mkProb`. -/
def phase2 (a : Array Int) : Array Int :=
  (List.range' 0 (NB + 1)).foldl (fun b n =>
    (List.range' 0 (n + 1)).foldl (fun b j =>
      (List.range' 0 4).foldl (fun b k =>
        b.set! (probIdx n j k) (disp (rd b (probIdx n j k) - W) / ((n : Int) + 1))) b) b) a

/-- `mkProb` with the loop bound `nb` and array size as variables (keeps the kernel from
evaluating numerals). -/
def mkProbG (nb sz : ℕ) (cuts w0 : Array Int) : Array Int := Id.run do
  let mut prob : Array Int := Array.replicate sz 0
  for k in [0:4] do
    for dir in [0:2] do
      let p : Int := if dir == 1 then 10000 - rd cuts k else rd cuts (k + 1)
      let mut w : Array Int := w0
      for i in [1:nb + 2] do
        w := binomStep p i w
        let mut s : Int := 0
        for jj in [0:i] do
          let j := i - jj
          s := s + rd w j
          let col := if dir == 1 then i - j else j - 1
          let idx := probIdx (i - 1) col k
          prob := prob.set! idx (rd prob idx + s)
  for n in [0:nb + 1] do
    for j in [0:n + 1] do
      for k in [0:4] do
        let idx := probIdx n j k
        prob := prob.set! idx (disp (rd prob idx - W) / ((n : Int) + 1))
  return prob

theorem mkProbG_eq (nb sz : ℕ) (cuts w0 : Array Int) :
    mkProbG nb sz cuts w0 =
    (List.range' 0 (nb + 1)).foldl (fun b n =>
      (List.range' 0 (n + 1)).foldl (fun b j =>
        (List.range' 0 4).foldl (fun b k =>
          b.set! (probIdx n j k) (disp (rd b (probIdx n j k) - W) / ((n : Int) + 1))) b) b)
    ((List.range' 0 4).foldl (fun b k =>
      (List.range' 0 2).foldl (fun b dir =>
        ((List.range' 1 (nb + 1)).foldl (fun (b : MProd (Array Int) (Array Int)) i =>
          ⟨(jLoop (idxOf k dir i) (fun jj => rd (binomStep (pOf cuts k dir) i b.2) (i - jj)) i
              b.1).1, binomStep (pOf cuts k dir) i b.2⟩) ⟨b, w0⟩).1) b) (Array.replicate sz 0)) := by
  have e1 : (4 - 0 + 1 - 1) / 1 = 4 := by norm_num
  have e2 : (2 - 0 + 1 - 1) / 1 = 2 := by norm_num
  have e3 : (nb + 2 - 1 + 1 - 1) / 1 = nb + 1 := by simp
  have e5 : ∀ a : ℕ, (a - 0 + 1 - 1) / 1 = a := by intro a; simp
  unfold mkProbG
  simp only [Std.Range.forIn_eq_forIn_range', Std.Range.size, List.forIn_pure_yield_eq_foldl,
    Id.run_pure, bind_pure_comp, map_pure, pure_bind, e1, e2, e3, e5]
  rfl

theorem mkProb_eq_1 (cuts : Array Int) : mkProb cuts = mkProbG NB ((NB + 1) * (NB + 1) * 4) cuts ((Array.replicate (NB + 2) (0 : Int)).set! 0 W) := by
  delta mkProb mkProbG
  exact Eq.refl _

theorem mkProb_eq_2 (cuts : Array Int) : mkProbG NB ((NB + 1) * (NB + 1) * 4) cuts ((Array.replicate (NB + 2) (0 : Int)).set! 0 W) = mkProbG NB tabSize cuts wInit := by
  unfold tabSize wInit
  exact Eq.refl _

theorem mkProb_eq_3 (cuts : Array Int) : mkProbG NB tabSize cuts wInit = phase2 (phase1 cuts (Array.replicate tabSize 0)) := by
  rw [mkProbG_eq]
  unfold phase2 phase1 iLoop
  exact Eq.refl _

theorem mkProb_eq (cuts : Array Int) :
    mkProb cuts = phase2 (phase1 cuts (Array.replicate tabSize 0)) :=
  (mkProb_eq_1 cuts).trans ((mkProb_eq_2 cuts).trans (mkProb_eq_3 cuts))

theorem phase1_spec (cuts : Array Int) (x : ℕ) :
    Acts tabSize x (phase1 cuts) (· + ∑ k ∈ Finset.range 4, ∑ dir ∈ Finset.range 2,
      ∑ i ∈ Finset.range 371, contrib (pOf cuts k dir) k dir x (i + 1)) := by
  unfold phase1
  rw [show NB + 1 = 371 from rfl]
  apply acts_fold_add tabSize x
    (fun k b => (List.range' 0 2).foldl (fun b dir => (iLoop (pOf cuts k dir) k dir 371 b).1) b)
  intro k hk
  apply acts_fold_add tabSize x (fun dir b => (iLoop (pOf cuts k dir) k dir 371 b).1)
  intro dir _ a ha
  obtain ⟨h1, -, h3⟩ := iLoop_spec x (pOf cuts k dir) k dir 371 hk le_rfl a ha
  exact ⟨h1, h3⟩

theorem phase2_spec {n j k : ℕ} (hj : j ≤ n) (hn : n ≤ 370) (hk : k < 4) :
    Acts tabSize (probIdx n j k) phase2 (fun z => disp (z - W) / ((n : Int) + 1)) := by
  have base : ∀ n' j' k', n' ≤ 370 → j' ≤ n' → k' < 4 → (n' ≠ n ∨ j' ≠ j ∨ k' ≠ k) →
      Acts tabSize (probIdx n j k) (fun b => b.set! (probIdx n' j' k')
        (disp (rd b (probIdx n' j' k') - W) / ((n' : Int) + 1))) id := by
    intro n' j' k' h1 h2 h3 hne a ha
    refine ⟨by rw [size_set, ha], ?_⟩
    beta_reduce
    rw [rd_set _ _ _ _ (by rw [ha]; exact probIdx_lt h1 (by omega) h3), if_neg]
    · rfl
    · intro h
      obtain ⟨q1, q2, q3⟩ := probIdx_inj (by omega) (by omega) h3 hk h
      omega
  unfold phase2
  rw [show NB + 1 = 371 from rfl]
  apply acts_fold_hit tabSize _ (fun n b => (List.range' 0 (n + 1)).foldl (fun b j =>
      (List.range' 0 4).foldl (fun b k =>
        b.set! (probIdx n j k) (disp (rd b (probIdx n j k) - W) / ((n : Int) + 1))) b) b)
      _ 371 n (by omega)
  · apply acts_fold_hit tabSize _ (fun j b => (List.range' 0 4).foldl (fun b k =>
        b.set! (probIdx n j k) (disp (rd b (probIdx n j k) - W) / ((n : Int) + 1))) b)
        _ (n + 1) j (by omega)
    · apply acts_fold_hit tabSize _ (fun k b =>
        b.set! (probIdx n j k) (disp (rd b (probIdx n j k) - W) / ((n : Int) + 1)))
        _ 4 k hk
      · intro a ha
        refine ⟨by rw [size_set, ha], ?_⟩
        beta_reduce
        rw [rd_set _ _ _ _ (by rw [ha]; exact probIdx_lt hn (by omega) hk), if_pos rfl]
      · intro k' hk' hne
        exact base n j k' hn hj hk' (by omega)
    · intro j' hj' hne
      apply acts_fold_miss tabSize _ (fun k b =>
        b.set! (probIdx n j' k) (disp (rd b (probIdx n j' k) - W) / ((n : Int) + 1)))
      intro k' hk'
      exact base n j' k' hn (by omega) hk' (by omega)
  · intro n' hn' hne
    apply acts_fold_miss tabSize _ (fun j b => (List.range' 0 4).foldl (fun b k =>
        b.set! (probIdx n' j k) (disp (rd b (probIdx n' j k) - W) / ((n' : Int) + 1))) b)
    intro j' hj'
    apply acts_fold_miss tabSize _ (fun k b =>
        b.set! (probIdx n' j' k) (disp (rd b (probIdx n' j' k) - W) / ((n' : Int) + 1)))
    intro k' hk'
    exact base n' j' k' (by omega) (by omega) hk' (by omega)

/-- Rounded tail: the `m` top entries of row `i`. -/
def wTail (p : Int) (i m : ℕ) : Int := ∑ u ∈ Finset.range m, rd (wRow p i) (i - u)

theorem contrib_miss (p : Int) {k dir n j k' i : ℕ} (hn : n ≤ 370) (hj : j ≤ n) (hk : k < 4)
    (hk' : k' < 4) (hi : i < 371) (h : k' ≠ k ∨ i ≠ n) :
    contrib p k' dir (probIdx n j k) (i + 1) = 0 := by
  unfold contrib
  apply Finset.sum_eq_zero
  intro t ht
  have ht := Finset.mem_range.1 ht
  rw [if_neg]
  intro e
  unfold idxOf at e
  obtain ⟨q1, q2, q3⟩ := probIdx_inj (by split_ifs <;> omega) (by omega) hk' hk e
  omega

theorem contrib_hit (p : Int) {k dir n j : ℕ} (hn : n ≤ 370) (hj : j ≤ n) (hk : k < 4) :
    contrib p k dir (probIdx n j k) (n + 1) =
      wTail p (n + 1) (if (dir == 1) = true then j + 1 else n - j + 1) := by
  unfold contrib
  rw [Finset.sum_eq_single (if (dir == 1) = true then j else n - j)]
  · rw [if_pos]
    · unfold wTail; split_ifs <;> rfl
    · unfold idxOf
      congr 1
      split_ifs <;> omega
  · intro t ht hne
    have ht := Finset.mem_range.1 ht
    rw [if_neg]
    intro e
    unfold idxOf at e
    obtain ⟨q1, q2, q3⟩ := probIdx_inj (by split_ifs <;> omega) (by omega) hk hk e
    split_ifs at q2 hne <;> omega
  · intro h
    exfalso; apply h
    rw [Finset.mem_range]; split_ifs <;> omega

/-- Exact description of the table. -/
theorem mkProb_cell (cuts : Array Int) {n j k : ℕ} (hj : j ≤ n) (hn : n ≤ 370) (hk : k < 4) :
    rd (mkProb cuts) (probIdx n j k) =
      disp (wTail (rd cuts (k + 1)) (n + 1) (n - j + 1) +
        wTail (10000 - rd cuts k) (n + 1) (j + 1) - W) / ((n : Int) + 1) := by
  rw [mkProb_eq]
  obtain ⟨h1, h2⟩ := phase1_spec cuts (probIdx n j k) (Array.replicate tabSize 0)
    Array.size_replicate
  rw [(phase2_spec hj hn hk _ h1).2, h2, rd_replicate]
  beta_reduce
  have hs : ∀ dir, ∑ i ∈ Finset.range 371,
      contrib (pOf cuts k dir) k dir (probIdx n j k) (i + 1) =
      wTail (pOf cuts k dir) (n + 1) (if (dir == 1) = true then j + 1 else n - j + 1) := by
    intro dir
    rw [Finset.sum_eq_single n, contrib_hit _ hn hj hk]
    · intro i hi hne
      exact contrib_miss _ hn hj hk hk (Finset.mem_range.1 hi) (Or.inr hne)
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_congr rfl (fun dir _ => hs dir), Finset.sum_range_succ, Finset.sum_range_one]
    simp [pOf]
  · intro k' hk' hne
    apply Finset.sum_eq_zero; intro dir _
    apply Finset.sum_eq_zero; intro i hi
    exact contrib_miss _ hn hj hk (Finset.mem_range.1 hk') (Finset.mem_range.1 hi) (Or.inl hne)
  · intro h; exact absurd (Finset.mem_range.2 hk) h

theorem wTail_le (p : Int) (h0 : 0 ≤ p) (h1 : p ≤ 10000) (i m : ℕ) (hi : i ≤ 371) :
    ((wTail p i m : ℤ) : ℝ) ≤
      (2 : ℝ) ^ 54 * ∑ u ∈ Finset.range m, bpmf ((p : ℝ) / 10000) i (i - u) := by
  unfold wTail
  rw [Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_le_sum (fun u _ => (wRow_bound p h0 h1 i hi _).2)

theorem cuts_range (i : Fin 5) : 0 ≤ rd paperCutsFile i.val ∧ rd paperCutsFile i.val ≤ 10000 := by
  fin_cases i <;> decide

/-- The analytic part: from integer cuts to the integral. -/
theorem cell_sound (n j : ℕ) (hj : j ≤ n) (hn : n ≤ 370) (za zb : Int) (a b : ℝ)
    (hca : (za : ℝ) = a * 10000) (hcb : (zb : ℝ) = b * 10000) (ra : 0 ≤ za ∧ za ≤ 10000)
    (rb : 0 ≤ zb ∧ zb ≤ 10000) (hab : a ≤ b) :
    0 ≤ disp (wTail zb (n + 1) (n - j + 1) + wTail (10000 - za) (n + 1) (j + 1) - W) /
      ((n : Int) + 1) ∧
    ((disp (wTail zb (n + 1) (n - j + 1) + wTail (10000 - za) (n + 1) (j + 1) - W) /
      ((n : Int) + 1) : ℤ) : ℝ) ≤
      (2 : ℝ) ^ 54 * ∫ θ in a..b, (n.choose j : ℝ) * θ ^ j * (1 - θ) ^ (n - j) := by
  have a0 : 0 ≤ a := by
    have : (0 : ℝ) ≤ a * 10000 := by rw [← hca]; exact_mod_cast ra.1
    linarith
  have b1 : b ≤ 1 := by
    have : b * 10000 ≤ 10000 := by rw [← hcb]; exact_mod_cast rb.2
    linarith
  have t1 := wTail_le _ rb.1 rb.2 (n + 1) (n - j + 1) (by omega)
  have t2 := wTail_le (10000 - za) (by omega) (by omega) (n + 1) (j + 1) (by omega)
  rw [hcb, mul_div_assoc, div_self (by norm_num), mul_one, tail_hi n j hj] at t1
  have ea : ((10000 - za : ℤ) : ℝ) / 10000 = 1 - a := by
    push_cast; rw [hca]; ring
  rw [ea, tail_lo n j hj] at t2
  have hd := btail_sub n j hj a b
  set I := ∫ θ in a..b, (n.choose j : ℝ) * θ ^ j * (1 - θ) ^ (n - j) with hI
  have hI0 : 0 ≤ I := by
    apply intervalIntegral.integral_nonneg hab
    intro θ hθ
    have h0 : 0 ≤ θ := a0.trans hθ.1
    have h1 : 0 ≤ 1 - θ := by linarith [hθ.2]
    positivity
  set T1 := wTail (zb) (n + 1) (n - j + 1)
  set T2 := wTail (10000 - za) (n + 1) (j + 1)
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨Int.ediv_nonneg (le_max_left _ _) (by positivity), ?_⟩
  have hfl : ((disp (T1 + T2 - W) / ((n : ℤ) + 1) : ℤ) : ℝ) ≤
      ((disp (T1 + T2 - W) : ℤ) : ℝ) / ((n : ℝ) + 1) := by
    have := cast_ediv_le (disp (T1 + T2 - W)) ((n : ℤ) + 1) (by positivity)
    rwa [Int.cast_add, Int.cast_natCast, Int.cast_one] at this
  refine hfl.trans ?_
  rw [div_le_iff₀ hn0]
  have hW : ((W : ℤ) : ℝ) = (2 : ℝ) ^ 54 := by unfold W; norm_num
  unfold disp
  rw [Int.cast_max]
  apply max_le
  · rw [Int.cast_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hI0) hn0.le
  · rw [Int.cast_sub, Int.cast_add, hW]
    linear_combination t1 + t2 + (2 : ℝ) ^ 54 * hd

end BridgeProb

open BridgeProb

/-- The binomial table of the checker is a lower bound of the exact position masses. -/
theorem probAt_sound (n j k : ℕ) (hj : j ≤ n) (hn : n ≤ 370) (hk : k < 4) :
    0 ≤ paperCtx.probAt n j k ∧
    ((paperCtx.probAt n j k : ℤ) : ℝ) ≤ (2 : ℝ) ^ 54 *
      ∫ θ in keyCutPoint (⟨k, hk⟩ : Fin 4).castSucc..keyCutPoint (⟨k, hk⟩ : Fin 4).succ,
        (n.choose j : ℝ) * θ ^ j * (1 - θ) ^ (n - j) := by
  have e : paperCtx.probAt n j k = rd (mkProb paperCutsFile) (probIdx n j k) := rfl
  rw [e, mkProb_cell _ hj hn hk]
  refine cell_sound n j hj hn _ _ _ _ (paperCuts_eq (⟨k, hk⟩ : Fin 4).castSucc)
    (paperCuts_eq (⟨k, hk⟩ : Fin 4).succ) (cuts_range (⟨k, hk⟩ : Fin 4).castSucc)
    (cuts_range (⟨k, hk⟩ : Fin 4).succ) ?_
  interval_cases k <;> simp [keyCutPoint] <;> norm_num

end UL.Proof_clm_v5
