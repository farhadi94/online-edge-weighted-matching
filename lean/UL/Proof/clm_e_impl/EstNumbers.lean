import UL.Proof.clm_e_impl.PolyTools
set_option autoImplicit false

/-! Numbers of the estimator: `H`, `L`, the truncation level, and loop lengths in unary. -/

namespace UL.Proof_clm_e_impl

open UL.Proof_clm_d_finite_lp.Race4
open scoped ENNReal

lemma clog_eq_size {x : ℕ} (hx : 0 < x) : Nat.clog 2 x = (x - 1).size := by
  refine le_antisymm (Nat.clog_le_of_le_pow ?_) (Nat.size_le.2 ?_)
  · have := Nat.lt_size_self (x - 1); omega
  · have := Nat.le_pow_clog (b := 2) (by norm_num) x; omega

/-- `H`. -/
def HN (n : ℕ) : ℕ := 1 + (4 * (n + 1) - 1).size
/-- `H B² - 1`, whose binary size is `L`. -/
def LN (n B : ℕ) : ℕ := HN n * B ^ 2 - 1

lemma HN_eq (n : ℕ) : HN n = gradEstH n := by
  unfold HN gradEstH; rw [clog_eq_size (by omega)]

lemma LN_eq (n : ℕ) {B : ℕ} (hB : 0 < B) : (LN n B).size = gradEstL n B := by
  unfold LN gradEstL
  rw [HN_eq, clog_eq_size]
  exact Nat.mul_pos (by unfold gradEstH; omega) (pow_pos hB 2)

lemma size_eq_iff {r s : ℕ} (hs : 0 < s) : r.size = s ↔ 2 ^ (s - 1) ≤ r ∧ r < 2 ^ s := by
  constructor
  · rintro rfl
    exact ⟨Nat.lt_size.1 (by omega), Nat.lt_size_self r⟩
  · rintro ⟨h1, h2⟩
    have := Nat.size_le.2 h2; have := Nat.lt_size.2 h1; omega

/-- The truncation level from one uniform draw. -/
theorem kDraw_law (L : ℕ) : (CostModel.uniformNat (2 ^ L)).map (fun r => L - r.size) =
    (gradEstKPMF L).map Fin.val := by
  classical
  have hpos : 0 < 2 ^ L := by positivity
  symm
  refine (eq_map_of_le (p := (CostModel.uniformNat (2 ^ L)).map fun r => L - r.size)
    (q := gradEstKPMF L) (g := Fin.val) Fin.val_injective fun k => ?_).symm
  have hk : k.val ≤ L := Nat.lt_succ_iff.1 k.isLt
  -- the preimage
  let S : Finset ℕ := (Finset.range (2 ^ L)).filter fun r => L - r.size = k.val
  have hcard : (S.card : ℝ) = 2 ^ L * gradEstKProb L k := by
    unfold gradEstKProb gradEstKProbQ
    by_cases hlt : k.val < L
    · have hS : S = Finset.Ico (2 ^ (L - k.val - 1)) (2 ^ (L - k.val)) := by
        ext r
        simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        rw [← size_eq_iff (r := r) (s := L - k.val) (by omega)]
        constructor
        · rintro ⟨h1, h2⟩; have := Nat.size_le.2 h1; omega
        · intro h; refine ⟨Nat.size_le.1 (by omega), by omega⟩
      rw [hS, Nat.card_Ico, if_pos hlt]
      have e1 : 2 ^ (L - k.val) = 2 * 2 ^ (L - k.val - 1) := by
        rw [← pow_succ']; congr 1; omega
      have e2 : (2 : ℝ) ^ L = 2 ^ (L - k.val - 1) * 2 ^ (k.val + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [e1, show 2 * 2 ^ (L - k.val - 1) - 2 ^ (L - k.val - 1) = 2 ^ (L - k.val - 1) by omega, e2]
      push_cast
      rw [mul_assoc, ← mul_pow]; norm_num
    · have hkL : k.val = L := by omega
      have hS : S = {0} := by
        ext r
        simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          have h3 := Nat.size_le.2 h1
          rcases Nat.eq_zero_or_pos L with h0 | h0
          · rw [h0] at h1; omega
          · exact Nat.size_eq_zero.1 (by omega)
        · rintro rfl; exact ⟨hpos, by simp [hkL]⟩
      rw [hS, if_neg hlt]; push_cast
      rw [← mul_pow]; norm_num
  have hlow : ∑ r ∈ S, CostModel.uniformNat (2 ^ L) r ≤
      ((CostModel.uniformNat (2 ^ L)).map fun r => L - r.size) k.val := by
    rw [PMF.map_apply]
    refine le_trans (Finset.sum_le_sum fun r hr => ?_) (ENNReal.sum_le_tsum S)
    rw [if_pos (Finset.mem_filter.1 hr).2.symm]
  refine le_trans (le_of_eq ?_) hlow
  rw [Finset.sum_congr rfl fun r hr => by
    rw [uniformNat_apply hpos, if_pos (Finset.mem_range.1 (Finset.mem_filter.1 hr).1)],
    Finset.sum_const, nsmul_eq_mul]
  change ENNReal.ofReal (gradEstKProb L k) = _
  have hp : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hpos
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (2 ^ L), ← ENNReal.ofReal_inv_of_pos hp,
    ← ENNReal.ofReal_mul (by positivity), hcard]
  congr 1
  push_cast; field_simp

/-- `x` in unary, cut out of a long enough unary number. -/
def unary (W : List Unit) (x : ℕ) : List Unit :=
  ((List.range W.length).filter fun i => decide (i < x)).map fun _ => ()

lemma unary_eq {W : List Unit} {x : ℕ} (h : x ≤ W.length) : unary W x = units x := by
  refine List.eq_replicate_iff.2 ⟨?_, fun _ _ => rfl⟩
  unfold unary
  rw [List.length_map]
  have : (List.range W.length).filter (fun i => decide (i < x)) = List.range x := by
    generalize W.length = N at h
    induction N with
    | zero => have : x = 0 := by omega
              subst this; rfl
    | succ N ih =>
      rcases Nat.lt_or_ge N x with h1 | h1
      · have : x = N + 1 := by omega
        subst this
        rw [List.filter_eq_self]; intro i hi; simpa using hi
      · rw [List.range_succ, List.filter_append, ih h1]; simp [h1]
  rw [this, List.length_range]

lemma unary_length_le (W : List Unit) (x : ℕ) : (unary W x).length ≤ W.length := by
  unfold unary; rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

section
variable {α : Type} [PEnc α]

lemma poly_unary {W : α → List Unit} {x : α → ℕ} (hW : Poly W) (hx : Poly x) :
    Poly fun a => unary (W a) (x a) :=
  pmapL (f := fun _ : α × ℕ => ()) (pconst ())
    (Poly.filter (p := fun p : α × ℕ => decide (p.2 < x p.1))
      (Poly.snd.nat_lt (hx.comp Poly.fst)) (Poly.range_length hW))

lemma poly_take {β : Type} [PEnc β] {l : α → List β} {k : α → ℕ} (hl : Poly l) (hk : Poly k) :
    Poly fun a => (l a).take (k a) := by
  have h1 := Poly.filter (p := fun p : α × (β × ℕ) => decide (p.2.2 < k p.1))
    (Poly.snd.snd'.nat_lt (hk.comp Poly.fst)) (hl.zip (Poly.range_length hl))
  refine (pmapL (f := fun p : α × (β × ℕ) => p.2.1) Poly.snd.fst' h1).congr fun a => ?_
  dsimp only
  generalize l a = l
  generalize k a = k
  have key : ∀ (l : List β) (k i : ℕ),
      ((l.zip (List.range' i l.length)).filter fun p => decide (p.2 < i + k)).map Prod.fst =
        l.take k := by
    intro l
    induction l with
    | nil => intro k i; simp
    | cons x l ih =>
      intro k i
      rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.filter_cons]
      cases k with
      | zero =>
        simp only [add_zero, lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.take_zero]
        rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
        rintro ⟨p, j⟩ hp
        have := List.of_mem_zip hp
        have := List.mem_range'_1.1 this.2
        simp; omega
      | succ k =>
        have : i < i + (k + 1) := by omega
        simp only [this, decide_true, if_true, List.map_cons, List.take_succ_cons]
        congr 1
        rw [← ih k (i + 1)]; congr 2; funext p; congr 1; apply propext; omega
  have := key l k 0
  rw [← List.range_eq_range'] at this
  simp only [zero_add] at this
  exact this

lemma poly_HN {n : α → ℕ} (hn : Poly n) : Poly fun a => HN (n a) :=
  (pconst 1).nat_add (Poly.p_size (((pconst 4).nat_mul (hn.nat_add (pconst 1))).nat_sub (pconst 1)))

lemma poly_LN {n B : α → ℕ} (hn : Poly n) (hB : Poly B) : Poly fun a => LN (n a) (B a) :=
  (((poly_HN hn).nat_mul (hB.nat_mul hB)).nat_sub (pconst 1)).congr fun a => by
    unfold LN; rw [pow_two]

end

end UL.Proof_clm_e_impl
