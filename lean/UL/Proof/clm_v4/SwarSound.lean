import Mathlib
import UL.Proof.clm_v4.Consts
set_option autoImplicit false

/-! Soundness lemmas for the pure-`Nat` SWAR primitives, mod-`2^128` arithmetic,
grid indexing, `BTree` / `treeMask`, and `NatBST` in `UL.Proof.clm_v4.Core`. -/

namespace UL.Proof_clm_v4

/-! ### Basic `Nat` and `Int` helpers -/

lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
lemma nat_shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma nat_shr_eq (a b : Nat) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b
lemma nat_land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
lemma nat_lor_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl

lemma nmin_eq (a b : Nat) : nmin a b = min a b := by
  unfold nmin
  split_ifs with h
  · have := Nat.le_of_ble_eq_true h; omega
  · have : ¬ (a ≤ b) := fun hle => h (Nat.ble_eq_true_of_le hle)
    omega

lemma nmax_eq (a b : Nat) : nmax a b = max a b := by
  unfold nmax
  split_ifs with h
  · have := Nat.le_of_ble_eq_true h; omega
  · have : ¬ (a ≤ b) := fun hle => h (Nat.ble_eq_true_of_le hle)
    omega

lemma ndiff_cast_int (a b : Nat) : (ndiff a b : Int) = |(a : Int) - (b : Int)| := by
  unfold ndiff
  change ((a - b + (b - a) : Nat) : Int) = _
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

lemma ndiff_cast_real (a b : Nat) : (ndiff a b : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  have h := congrArg (Int.cast (R := ℝ)) (ndiff_cast_int a b)
  simpa [Int.cast_abs, Int.cast_sub, Int.cast_natCast] using h

lemma divUp_eq (x y : Nat) : divUp x y = (x + y - 1) / y := rfl

lemma le_divUp_mul {x y : Nat} (hy : 0 < y) : x ≤ divUp x y * y := by
  rw [divUp_eq]
  have h := Nat.div_add_mod (x + y - 1) y
  have hm := Nat.mod_lt (x + y - 1) hy
  have : y * ((x + y - 1) / y) = (x + y - 1) / y * y := Nat.mul_comm _ _
  omega

lemma divUp_le_of_le_mul {x y q : Nat} (hy : 0 < y) (h : x ≤ q * y) : divUp x y ≤ q := by
  rw [divUp_eq]
  have h1 : (q + 1) * y = q * y + y := by ring
  have : x + y - 1 < y * (q + 1) := by rw [Nat.mul_comm, h1]; omega
  have hd := Nat.div_lt_of_lt_mul this
  omega

lemma intPos_sub_intNeg (x : Int) : (intPos x : Int) - (intNeg x : Int) = x := by
  cases x <;> simp [intPos, intNeg] <;> omega

lemma dot3Nonneg_sound {c0 c1 c2 : Int} {z0 z1 z2 : Nat}
    (h : dot3Nonneg c0 c1 c2 z0 z1 z2 = true) :
    0 ≤ c0 * (z0 : Int) + c1 * (z1 : Int) + c2 * (z2 : Int) := by
  unfold dot3Nonneg at h
  have hle : intNeg c0 * z0 + intNeg c1 * z1 + intNeg c2 * z2 ≤
      intPos c0 * z0 + intPos c1 * z1 + intPos c2 * z2 := Nat.le_of_ble_eq_true h
  have hle' : ((intNeg c0 * z0 + intNeg c1 * z1 + intNeg c2 * z2 : Nat) : Int) ≤
      ((intPos c0 * z0 + intPos c1 * z1 + intPos c2 * z2 : Nat) : Int) := by exact_mod_cast hle
  push_cast at hle'
  have h0 := intPos_sub_intNeg c0
  have h1 := intPos_sub_intNeg c1
  have h2 := intPos_sub_intNeg c2
  nlinarith

/-! ### Mod-`2^128` arithmetic -/

lemma M128_eq : M128 = 2 ^ 128 := by decide
lemma MASK128_eq : MASK128 = 2 ^ 128 - 1 := by decide
lemma BQ_eq : BQ = 2 ^ 95 := by decide

lemma land_mask128 (x : Nat) : Nat.land x MASK128 = x % 2 ^ 128 := by
  rw [MASK128_eq]
  exact Nat.and_two_pow_sub_one_eq_mod x 128

def ModRep (n : Nat) (z : Int) : Prop :=
  Int.ModEq (2 ^ 128 : Int) (n : Int) z

lemma modRep_nat (n : Nat) : ModRep n (n : Int) := Int.ModEq.refl _

lemma modRep_add {n1 n2 : Nat} {z1 z2 : Int} (h1 : ModRep n1 z1) (h2 : ModRep n2 z2) :
    ModRep (Nat.add n1 n2) (z1 + z2) := by
  unfold ModRep at *
  change ((n1 + n2 : Nat) : Int) ≡ z1 + z2 [ZMOD (2 ^ 128 : Int)]
  push_cast
  exact h1.add h2

lemma modRep_mul {n1 n2 : Nat} {z1 z2 : Int} (h1 : ModRep n1 z1) (h2 : ModRep n2 z2) :
    ModRep (Nat.mul n1 n2) (z1 * z2) := by
  unfold ModRep at *
  change ((n1 * n2 : Nat) : Int) ≡ z1 * z2 [ZMOD (2 ^ 128 : Int)]
  push_cast
  exact h1.mul h2

lemma modRep_mred {n : Nat} {z : Int} (h : ModRep n z) : ModRep (mred n) z := by
  unfold mred ModRep at *
  rw [land_mask128]
  have hm : ((n % 2 ^ 128 : Nat) : Int) = (n : Int) % (2 ^ 128 : Int) := by
    push_cast; rfl
  rw [hm]
  exact (Int.mod_modEq (n : Int) (2 ^ 128 : Int)).trans h

lemma modRep_mneg {n : Nat} {z : Int} (h : ModRep n z) : ModRep (mneg n) (-z) := by
  unfold mneg ModRep at *
  rw [land_mask128, M128_eq]
  have hlt : n % 2 ^ 128 ≤ 2 ^ 128 := Nat.le_of_lt (Nat.mod_lt _ (by positivity))
  change ((2 ^ 128 - n % 2 ^ 128 : Nat) : Int) ≡ -z [ZMOD (2 ^ 128 : Int)]
  rw [Nat.cast_sub hlt]
  have hm : ((n % 2 ^ 128 : Nat) : Int) ≡ z [ZMOD (2 ^ 128 : Int)] := by
    have : ((n % 2 ^ 128 : Nat) : Int) = (n : Int) % (2 ^ 128 : Int) := by push_cast; rfl
    rw [this]; exact (Int.mod_modEq _ _).trans h
  have h0 : ((2 ^ 128 : Nat) : Int) ≡ 0 [ZMOD (2 ^ 128 : Int)] := by
    push_cast; exact Int.modEq_zero_iff_dvd.mpr dvd_rfl
  simpa using h0.sub hm

lemma modRep_msub {n1 n2 : Nat} {z1 z2 : Int} (h1 : ModRep n1 z1) (h2 : ModRep n2 z2) :
    ModRep (msub n1 n2) (z1 - z2) := by
  unfold msub
  rw [sub_eq_add_neg]
  exact modRep_mred (modRep_add h1 (modRep_mneg h2))

lemma modRep_intToMod {z : Int} (hz : z.natAbs < 2 ^ 128) : ModRep (intToMod z) z := by
  cases z with
  | ofNat n =>
    simp only [intToMod]
    exact modRep_mred (modRep_nat n)
  | negSucc n =>
    simp only [intToMod, M128_eq]
    simp only [Int.natAbs_negSucc] at hz
    have hle : n + 1 ≤ 2 ^ 128 := Nat.le_of_lt hz
    unfold ModRep
    change ((2 ^ 128 - (n + 1) : Nat) : Int) ≡ Int.negSucc n [ZMOD (2 ^ 128 : Int)]
    rw [Nat.cast_sub hle, Int.negSucc_eq]
    have h0 : ((2 ^ 128 : Nat) : Int) ≡ 0 [ZMOD (2 ^ 128 : Int)] := by
      push_cast; exact Int.modEq_zero_iff_dvd.mpr dvd_rfl
    have h1 : ((n + 1 : Nat) : Int) ≡ (n : Int) + 1 [ZMOD (2 ^ 128 : Int)] := by
      push_cast; exact Int.ModEq.refl _
    simpa [sub_eq_add_neg] using h0.sub h1

lemma modRep_unbias {n : Nat} {z : Int} (h : ModRep n z)
    (hlo : -(2 ^ 95 : Int) ≤ z) (hhi : z < 2 ^ 95) :
    (mred (Nat.add n BQ) : Int) = z + 2 ^ 95 ∧ mred (Nat.add n BQ) < 2 ^ 96 := by
  have h1 : ModRep (mred (Nat.add n BQ)) (z + (BQ : Int)) :=
    modRep_mred (modRep_add h (modRep_nat BQ))
  have hbq : (BQ : Int) = (2 ^ 95 : Int) := by rw [BQ_eq]; push_cast
  rw [hbq] at h1
  have hlt_n : mred (Nat.add n BQ) < 2 ^ 128 := by
    unfold mred; rw [land_mask128]; exact Nat.mod_lt _ (by positivity)
  have hlt_n' : (mred (Nat.add n BQ) : Int) < 2 ^ 128 := by exact_mod_cast hlt_n
  have hge_n' : (0 : Int) ≤ (mred (Nat.add n BQ) : Int) := Nat.cast_nonneg _
  have hge_z : (0 : Int) ≤ z + 2 ^ 95 := by linarith
  have hlt_z : z + 2 ^ 95 < 2 ^ 128 := by linarith [show (2 ^ 95 : Int) * 2 < 2 ^ 128 by norm_num]
  have heq : (mred (Nat.add n BQ) : Int) = z + 2 ^ 95 := by
    unfold ModRep Int.ModEq at h1
    rw [Int.emod_eq_of_lt hge_n' hlt_n', Int.emod_eq_of_lt hge_z hlt_z] at h1
    exact h1
  refine ⟨heq, ?_⟩
  have : (mred (Nat.add n BQ) : Int) < (2 ^ 96 : Int) := by
    rw [heq]; linarith [show (2 ^ 95 : Int) + 2 ^ 95 = 2 ^ 96 by norm_num]
  exact_mod_cast this

/-! ### 128-bit SWAR packing and lane arithmetic -/

lemma packN_zero (f : Nat → Nat) : packN f 0 = 0 := rfl

lemma packN_succ (f : Nat → Nat) (n : Nat) :
    packN f (n + 1) = packN f n + f n * 2 ^ (n * 128) := by
  simp only [packN, nat_add_eq, nat_shl_eq, nat_mul_eq]

lemma packN_eq_sum (f : Nat → Nat) (n : Nat) :
    packN f n = ∑ m ∈ Finset.range n, f m * 2 ^ (m * 128) := by
  induction n with
  | zero => simp [packN_zero]
  | succ n ih => rw [packN_succ, ih, Finset.sum_range_succ]

lemma packN_congr {f g : Nat → Nat} {n : Nat} (h : ∀ m < n, f m = g m) :
    packN f n = packN g n := by
  rw [packN_eq_sum, packN_eq_sum]
  exact Finset.sum_congr rfl fun m hm => by rw [h m (Finset.mem_range.mp hm)]

lemma packN_add (f g : Nat → Nat) (n : Nat) :
    packN f n + packN g n = packN (fun m => f m + g m) n := by
  simp only [packN_eq_sum, ← Finset.sum_add_distrib, add_mul]

lemma packN_mul (c : Nat) (f : Nat → Nat) (n : Nat) :
    c * packN f n = packN (fun m => c * f m) n := by
  simp only [packN_eq_sum, Finset.mul_sum, mul_assoc]

lemma packN_sub {f g : Nat → Nat} {n : Nat} (h : ∀ m < n, g m ≤ f m) :
    packN f n - packN g n = packN (fun m => f m - g m) n := by
  apply Nat.sub_eq_of_eq_add
  rw [packN_add]
  exact packN_congr fun m hm => (Nat.sub_add_cancel (h m hm)).symm

lemma packN_lt {f : Nat → Nat} {n : Nat} (hf : ∀ m < n, f m < 2 ^ 128) :
    packN f n < 2 ^ (n * 128) := by
  induction n with
  | zero => simp [packN_zero]
  | succ n ih =>
    rw [packN_succ]
    have h1 : packN f n < 2 ^ (n * 128) := ih fun m hm => hf m (Nat.lt_succ_of_lt hm)
    have h2 : f n ≤ 2 ^ 128 - 1 := Nat.le_pred_of_lt (hf n (Nat.lt_succ_self n))
    have h3 : f n * 2 ^ (n * 128) ≤ (2 ^ 128 - 1) * 2 ^ (n * 128) :=
      Nat.mul_le_mul_right _ h2
    have h4 : (2 ^ 128 - 1) * 2 ^ (n * 128) + 2 ^ (n * 128) = 2 ^ ((n + 1) * 128) := by
      have hp : (1 : Nat) ≤ 2 ^ 128 := Nat.one_le_pow _ _ (by omega)
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by positivity)),
          show (n + 1) * 128 = 128 + n * 128 by ring, pow_add]
    omega

lemma packN_append (f : Nat → Nat) (a b : Nat) :
    packN f (a + b) = packN f a + packN (fun m => f (m + a)) b * 2 ^ (a * 128) := by
  induction b with
  | zero => simp [packN_zero]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, packN_succ, ih, packN_succ, add_assoc]
    congr 1
    rw [show a + b = b + a by omega, show (b + a) * 128 = b * 128 + a * 128 by ring, pow_add]
    ring

lemma pack4x67_eq (f : Nat → Nat) : pack4x67 f = packN f 268 := by
  unfold pack4x67
  change (packN f 67 + packN (fun m => f (m + 67)) 67 <<< 8576) +
    (packN (fun m => f (m + 134)) 67 <<< 17152 + packN (fun m => f (m + 201)) 67 <<< 25728) = _
  simp only [Nat.shiftLeft_eq]
  have h1 := packN_append f 67 67
  have h2 := packN_append f 134 67
  have h3 := packN_append f 201 67
  norm_num at h1 h2 h3
  omega

lemma packN_four_blocks (f0 f1 f2 f3 : Nat → Nat) :
    (packN f0 67 + packN f1 67 * 2 ^ 8576) +
      (packN f2 67 * 2 ^ 17152 + packN f3 67 * 2 ^ 25728) =
    packN (fun idx =>
      if idx < 67 then f0 idx
      else if idx < 134 then f1 (idx - 67)
      else if idx < 201 then f2 (idx - 134)
      else f3 (idx - 201)) 268 := by
  rw [← pack4x67_eq]
  unfold pack4x67
  simp only [nat_add_eq, nat_shl_eq]
  set F : Nat → Nat := fun idx =>
    if idx < 67 then f0 idx
    else if idx < 134 then f1 (idx - 67)
    else if idx < 201 then f2 (idx - 134)
    else f3 (idx - 201)
  have e0 : packN f0 67 = packN F 67 := packN_congr fun m hm => by simp [F, hm]
  have e1 : packN f1 67 = packN (fun m => F (m + 67)) 67 := packN_congr fun m hm => by
    simp [F, show ¬ (m + 67 < 67) by omega, show m + 67 < 134 by omega]
  have e2 : packN f2 67 = packN (fun m => F (m + 134)) 67 := packN_congr fun m hm => by
    simp [F, show ¬ (m + 134 < 67) by omega, show ¬ (m + 134 < 134) by omega, show m + 134 < 201 by omega]
  have e3 : packN f3 67 = packN (fun m => F (m + 201)) 67 := packN_congr fun m hm => by
    simp [F, show ¬ (m + 201 < 67) by omega, show ¬ (m + 201 < 134) by omega, show ¬ (m + 201 < 201) by omega]
  rw [e0, e1, e2, e3]

lemma lane_eq (x m : Nat) : lane x m = (x / 2 ^ (m * 128)) % 2 ^ 128 := by
  unfold lane laneAt
  rw [land_mask128, nat_shr_eq, nat_mul_eq]

lemma lane_lt (x m : Nat) : lane x m < 2 ^ 128 := by
  rw [lane_eq]; exact Nat.mod_lt _ (by positivity)

lemma lane_packN {f : Nat → Nat} {n m : Nat} (hf : ∀ k < n, f k < 2 ^ 128) :
    lane (packN f n) m = if m < n then f m else 0 := by
  rw [lane_eq]
  split_ifs with hm
  · have hsplit : n = m + (1 + (n - m - 1)) := by omega
    rw [hsplit, packN_append f m (1 + (n - m - 1))]
    have hlo : packN f m < 2 ^ (m * 128) := packN_lt fun k hk => hf k (by omega)
    have hpos : 0 < 2 ^ (m * 128) := by positivity
    rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
    rw [packN_append (fun k => f (k + m)) 1 (n - m - 1)]
    simp only [packN_succ, packN_zero, zero_add, zero_mul, pow_zero, mul_one, one_mul]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf m hm)]
  · have hlt : packN f n < 2 ^ (n * 128) := packN_lt hf
    have hle : 2 ^ (n * 128) ≤ 2 ^ (m * 128) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hle), Nat.zero_mod]

lemma eq_packN_lane {x n : Nat} (hx : x < 2 ^ (n * 128)) :
    x = packN (lane x) n := by
  induction n generalizing x with
  | zero =>
    simp only [zero_mul, pow_zero] at hx
    simp [packN_zero]; omega
  | succ n ih =>
    rw [packN_succ]
    have hpos : 0 < 2 ^ (n * 128) := by positivity
    have hmod_lt : x % 2 ^ (n * 128) < 2 ^ (n * 128) := Nat.mod_lt x hpos
    have hih := ih hmod_lt
    have hcongr : packN (lane (x % 2 ^ (n * 128))) n = packN (lane x) n := by
      apply packN_congr
      intro m hm
      rw [lane_eq, lane_eq]
      have hd : x = x % 2 ^ (n * 128) + (x / 2 ^ (n * 128)) * 2 ^ (n * 128) := by
        linarith [Nat.div_add_mod x (2 ^ (n * 128)), Nat.mul_comm (2 ^ (n * 128)) (x / 2 ^ (n * 128))]
      have hpow : 2 ^ (n * 128) = 2 ^ ((n - m - 1) * 128) * 2 ^ 128 * 2 ^ (m * 128) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hd' : x = x % 2 ^ (n * 128) +
          (x / 2 ^ (n * 128) * 2 ^ ((n - m - 1) * 128) * 2 ^ 128) * 2 ^ (m * 128) := by
        calc x = x % 2 ^ (n * 128) + x / 2 ^ (n * 128) * 2 ^ (n * 128) := hd
          _ = x % 2 ^ (n * 128) +
              x / 2 ^ (n * 128) * (2 ^ ((n - m - 1) * 128) * 2 ^ 128 * 2 ^ (m * 128)) := by
            congr 2
          _ = _ := by ring
      conv_rhs => rw [hd']
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
    have hdiv_lt : x / 2 ^ (n * 128) < 2 ^ 128 := by
      apply Nat.div_lt_of_lt_mul
      rwa [← pow_add, show n * 128 + 128 = (n + 1) * 128 by ring]
    have hln : lane x n = x / 2 ^ (n * 128) := by
      rw [lane_eq, Nat.mod_eq_of_lt hdiv_lt]
    rw [← hcongr, ← hih, hln]
    linarith [Nat.div_add_mod x (2 ^ (n * 128)), Nat.mul_comm (2 ^ (n * 128)) (x / 2 ^ (n * 128))]

lemma land_mask_sound {x k n : Nat} (hk : k ≤ 128)
    (h : Nat.land x (packN (fun _ => 2 ^ k - 1) n) = x) :
    x < 2 ^ (n * 128) ∧ ∀ m < n, lane x m < 2 ^ k := by
  set M := packN (fun _ => 2 ^ k - 1) n
  have hM_lane : ∀ m < n, (2 ^ k - 1 : Nat) < 2 ^ 128 := fun _ _ => by
    have : 2 ^ k ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) hk
    have : 0 < 2 ^ k := by positivity
    omega
  have hM_lt : M < 2 ^ (n * 128) := packN_lt hM_lane
  have hx_le : x ≤ M := by
    rw [← h]; exact Nat.and_le_right
  refine ⟨lt_of_le_of_lt hx_le hM_lt, fun m hm => ?_⟩
  have hland : lane x m = lane x m &&& lane M m := by
    unfold lane laneAt
    change ((x >>> (m * 128)) &&& MASK128) =
      ((x >>> (m * 128)) &&& MASK128) &&& ((M >>> (m * 128)) &&& MASK128)
    have hxM : x &&& M = x := h
    apply Nat.eq_of_testBit_eq
    intro b
    simp only [Nat.testBit_and, Nat.testBit_shiftRight]
    have hb := congrArg (fun t => t.testBit (m * 128 + b)) hxM
    simp only [Nat.testBit_and] at hb
    cases h1 : x.testBit (m * 128 + b) <;> cases h2 : M.testBit (m * 128 + b) <;>
      cases h3 : MASK128.testBit b <;> simp_all
  rw [lane_packN hM_lane, if_pos hm] at hland
  have hle : lane x m ≤ 2 ^ k - 1 := by rw [hland]; exact Nat.and_le_right
  have : 0 < 2 ^ k := by positivity
  omega

lemma testBit_lane_sign (x m : Nat) :
    x.testBit (m * 128 + 127) = decide (2 ^ 127 ≤ lane x m) := by
  rw [lane_eq]
  have h1 : x.testBit (m * 128 + 127) = (x / 2 ^ (m * 128)).testBit 127 := by
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  rw [h1]
  have h2 : (x / 2 ^ (m * 128) % 2 ^ 128).testBit 127 = (x / 2 ^ (m * 128)).testBit 127 := by
    rw [Nat.testBit_mod_two_pow]; simp
  rw [← h2]
  set y := x / 2 ^ (m * 128) % 2 ^ 128
  have hy : y < 2 ^ 128 := Nat.mod_lt _ (by positivity)
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : (2 : Nat) ^ 128 = 2 * 2 ^ 127 := by norm_num
  by_cases hle : 2 ^ 127 ≤ y
  · have hd : y / 2 ^ 127 = 1 := by omega
    rw [hd, decide_eq_true (by decide), decide_eq_true hle]
  · have hd : y / 2 ^ 127 = 0 := by omega
    rw [hd, decide_eq_false (by decide), decide_eq_false hle]

lemma land_eq_self_testBit {z rm b : Nat} (h : Nat.land z rm = rm) (hb : rm.testBit b = true) :
    z.testBit b = true := by
  have ht := congrArg (fun t => t.testBit b) h
  change (z &&& rm).testBit b = rm.testBit b at ht
  rw [Nat.testBit_and, hb] at ht
  simpa using ht

lemma swar_le_of_testBit {f g : Nat → Nat} {n m : Nat} (hm : m < n)
    (hf : ∀ k < n, f k < 2 ^ 127) (hg : ∀ k < n, g k < 2 ^ 127)
    (ht : (packN g n + packN (fun _ => 2 ^ 127) n - packN f n).testBit (m * 128 + 127) = true) :
    f m ≤ g m := by
  rw [packN_add, packN_sub (fun k hk => by have := hf k hk; omega)] at ht
  rw [testBit_lane_sign, lane_packN (fun k hk => by
    have := hf k hk; have := hg k hk
    have : (2 : Nat) ^ 127 + 2 ^ 127 = 2 ^ 128 := by norm_num
    omega), if_pos hm] at ht
  have hle : 2 ^ 127 ≤ g m + 2 ^ 127 - f m := of_decide_eq_true ht
  have := hf m hm
  omega

lemma packN_const_shiftRight {v n k : Nat} (hv : v < 2 ^ 128) (hk : k ≤ n) :
    Nat.shiftRight (packN (fun _ => v) n) ((n - k) * 128) = packN (fun _ => v) k := by
  rw [nat_shr_eq]
  have hsplit : packN (fun _ => v) n =
      packN (fun _ => v) (n - k) + packN (fun _ => v) k * 2 ^ ((n - k) * 128) := by
    conv_lhs => rw [show n = (n - k) + k by omega, packN_append (fun _ => v) (n - k) k]
  rw [hsplit]
  have hlo : packN (fun _ => v) (n - k) < 2 ^ ((n - k) * 128) := packN_lt fun _ _ => hv
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add]

/-! ### `swarC` constant specifications -/

lemma cSign67_spec : cSign67 = packN (fun _ => 2 ^ 127) 67 := by
  have h := Nat.eq_of_beq_eq_true cSign67_eq
  simpa [nat_shl_eq] using h

lemma cMask40_spec : cMask40 = packN (fun _ => 2 ^ 40 - 1) 67 := by
  have h := Nat.eq_of_beq_eq_true cMask40_eq
  exact h

lemma cMask56_spec : cMask56 = packN (fun _ => 2 ^ 56 - 1) 67 := by
  have h := Nat.eq_of_beq_eq_true cMask56_eq
  exact h

lemma cVTau0P_spec : cVTau0P = packN (fun m => gridTau m * 1000000000000) 67 :=
  Nat.eq_of_beq_eq_true cVTau0P_eq

lemma cVTau1P_spec : cVTau1P = packN (fun m => gridTau (m + 1) * 1000000000000) 67 :=
  Nat.eq_of_beq_eq_true cVTau1P_eq

lemma cVb0_spec : cVb0 = packN vb0Fn 268 := by
  rw [Nat.eq_of_beq_eq_true cVb0_eq, pack4x67_eq]

lemma cVb1_spec : cVb1 = packN vb1Fn 268 := by
  rw [Nat.eq_of_beq_eq_true cVb1_eq, pack4x67_eq]

lemma cVb2_spec : cVb2 = packN vb2Fn 268 := by
  rw [Nat.eq_of_beq_eq_true cVb2_eq, pack4x67_eq]

lemma cVb3_spec : cVb3 = packN vb3Fn 268 := by
  rw [Nat.eq_of_beq_eq_true cVb3_eq, pack4x67_eq]

lemma cVBiasSign_spec :
    cVBiasSign = packN (fun idx => 2 ^ 95 * (vb0Fn idx + vb1Fn idx + vb2Fn idx + vb3Fn idx)) 268 +
      packN (fun _ => 2 ^ 127) 268 := by
  have h := Nat.eq_of_beq_eq_true cVBiasSign_eq
  change cVBiasSign = BQ * ((cVb0 + cVb1) + (cVb2 + cVb3)) +
    pack4x67 (fun _ => (1 : Nat) <<< 127) at h
  rw [h, BQ_eq, cVb0_spec, cVb1_spec, cVb2_spec, cVb3_spec, pack4x67_eq]
  simp only [packN_add, packN_mul, Nat.shiftLeft_eq, one_mul, add_assoc]

lemma testBit_rangeSign {gLo gHi m : Nat} (h1 : gLo ≤ m) (h2 : m < gHi) (h3 : gHi ≤ 67) :
    (rangeSign cSign67 gLo gHi).testBit (m * 128 + 127) = true := by
  unfold rangeSign
  rw [cSign67_spec]
  have hv : (2 : Nat) ^ 127 < 2 ^ 128 := by norm_num
  change ((Nat.shiftRight (packN (fun _ => 2 ^ 127) 67) ((67 - gHi) * 128)) -
    (Nat.shiftRight (packN (fun _ => 2 ^ 127) 67) ((67 - gLo) * 128))).testBit (m * 128 + 127) = true
  rw [packN_const_shiftRight hv h3, packN_const_shiftRight hv (by omega)]
  have hpad : ∀ k ≤ 67, packN (fun _ => 2 ^ 127) k =
      packN (fun r => if r < k then 2 ^ 127 else 0) 67 := by
    intro k hk
    have h67 : 67 = k + (67 - k) := by omega
    conv_rhs => rw [h67, packN_append]
    have hz : packN (fun r => if r + k < k then 2 ^ 127 else 0) (67 - k) = 0 := by
      rw [packN_eq_sum]; apply Finset.sum_eq_zero; intro r _; simp
    rw [hz, zero_mul, add_zero]
    exact packN_congr fun r hr => by simp [hr]
  rw [hpad gHi h3, hpad gLo (by omega), packN_sub (fun r _ => by split_ifs <;> omega)]
  rw [testBit_lane_sign, lane_packN (fun r _ => by split_ifs <;> norm_num), if_pos (by omega)]
  simp [h2, show ¬ (m < gLo) by omega]

/-! ### Grid and Bernstein-basis bounds -/

lemma gridTau_eq (m : Nat) :
    gridTau m = if m ≤ 12 then 2 * m else if m = 13 then 25 else 2 * m - 2 := by
  unfold gridTau
  simp only [Nat.ble_eq, Nat.beq_eq, nat_add_eq, nat_sub_eq]
  split_ifs <;> omega

lemma gridTau_strictMono {a b : Nat} (h : a < b) : gridTau a < gridTau b := by
  rw [gridTau_eq, gridTau_eq]; split_ifs <;> omega

lemma gridTau_mono {a b : Nat} (h : a ≤ b) : gridTau a ≤ gridTau b := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact Nat.le_of_lt (gridTau_strictMono hlt)

lemma gridTau_le_132 {m : Nat} (hm : m ≤ 67) : gridTau m ≤ 132 := by
  rw [gridTau_eq]; split_ifs <;> omega

lemma bisectLo_eq (left : Nat) :
    bisectLo left = if left < 12500000 then left / 1000000
      else if left < 13000000 then 13 else left / 1000000 + 1 := by
  unfold bisectLo
  simp only [Nat.blt_eq, nat_div_eq, nat_add_eq, decide_eq_true_eq]

lemma bisectHi_eq (right : Nat) :
    bisectHi right = if right ≤ 12000000 then (right + 999999) / 1000000
      else if right ≤ 12500000 then 13
      else if right ≤ 13000000 then 14
      else (right + 999999) / 1000000 + 1 := by
  unfold bisectHi
  simp only [Nat.ble_eq, nat_div_eq, nat_add_eq, decide_eq_true_eq]

lemma bisectLo_le_iff {left m : Nat} (hl : left < 66000000) (hm : m < 67) :
    bisectLo left ≤ m ↔ left < gridTau (m + 1) * 500000 := by
  rw [bisectLo_eq, gridTau_eq]
  split_ifs <;> omega

lemma lt_bisectHi_iff {right m : Nat} (hr : right ≤ 66000000) (hm : m < 67) :
    m < bisectHi right ↔ gridTau m * 500000 < right := by
  rw [bisectHi_eq, gridTau_eq]
  split_ifs <;> omega

lemma bisectHi_le_67 {right : Nat} (hr : right ≤ 66000000) : bisectHi right ≤ 67 := by
  rw [bisectHi_eq]; split_ifs <;> omega

lemma bisectLo_mono {a b : Nat} (h : a ≤ b) : bisectLo a ≤ bisectLo b := by
  rw [bisectLo_eq, bisectLo_eq]; split_ifs <;> omega

lemma bisectHi_mono {a b : Nat} (h : a ≤ b) : bisectHi a ≤ bisectHi b := by
  rw [bisectHi_eq, bisectHi_eq]; split_ifs <;> omega

lemma vb0Fn_lt (idx : Nat) : vb0Fn idx < 2 ^ 25 := by
  unfold vb0Fn; dsimp; split_ifs <;> norm_num

lemma vb1Fn_lt (idx : Nat) : vb1Fn idx < 2 ^ 25 := by
  unfold vb1Fn
  have hm : idx % 67 < 67 := Nat.mod_lt _ (by omega)
  have h0 : gridTau (idx % 67) ≤ 132 := gridTau_le_132 (by omega)
  have h1 : gridTau (idx % 67 + 1) ≤ 132 := gridTau_le_132 (by omega)
  simp only [nat_div_eq, nat_mod_eq, nat_add_eq, nat_mul_eq]
  split_ifs <;> omega

lemma vb2Fn_lt (idx : Nat) : vb2Fn idx < 2 ^ 25 := by
  unfold vb2Fn
  have hm : idx % 67 < 67 := Nat.mod_lt _ (by omega)
  have h0 : gridTau (idx % 67) ≤ 132 := gridTau_le_132 (by omega)
  have h1 : gridTau (idx % 67 + 1) ≤ 132 := gridTau_le_132 (by omega)
  simp only [nat_div_eq, nat_mod_eq, nat_add_eq, nat_mul_eq]
  split_ifs <;> nlinarith

lemma vb3Fn_lt (idx : Nat) : vb3Fn idx < 2 ^ 25 := by
  unfold vb3Fn
  have hm : idx % 67 < 67 := Nat.mod_lt _ (by omega)
  have h0 : gridTau (idx % 67) ≤ 132 := gridTau_le_132 (by omega)
  have h1 : gridTau (idx % 67 + 1) ≤ 132 := gridTau_le_132 (by omega)
  have h00 : gridTau (idx % 67) * gridTau (idx % 67) ≤ 132 * 132 := Nat.mul_le_mul h0 h0
  have h11 : gridTau (idx % 67 + 1) * gridTau (idx % 67 + 1) ≤ 132 * 132 := Nat.mul_le_mul h1 h1
  simp only [nat_div_eq, nat_mod_eq, nat_add_eq, nat_mul_eq]
  split_ifs <;> nlinarith

/-! ### SWAR soundness for `checkFeeEnd` and `checkPricePair` -/

lemma checkFeeEnd_sound {cD cK dp1 dp2 f1 f2 gLo gHi m : Nat}
    (hcD : cD < 2 ^ 44) (hcK : cK < 2 ^ 59)
    (hdp1 : dp1 < 2 ^ (67 * 128) ∧ ∀ k < 67, lane dp1 k < 2 ^ 56)
    (hdp2 : dp2 < 2 ^ (67 * 128) ∧ ∀ k < 67, lane dp2 k < 2 ^ 56)
    (hf1 : f1 < 2 ^ (67 * 128) ∧ ∀ k < 67, lane f1 k < 2 ^ 40)
    (hf2 : f2 < 2 ^ (67 * 128) ∧ ∀ k < 67, lane f2 k < 2 ^ 40)
    (hm1 : gLo ≤ m) (hm2 : m < gHi) (hhi : gHi ≤ 67)
    (hok : checkFeeEnd cSign67 cD cK dp1 dp2 f1 f2 (rangeSign cSign67 gLo gHi) = true) :
    (cD : Int) * |(lane dp1 m : Int) - (lane dp2 m : Int)| ≤
      (cK : Int) * min (lane f1 m : Int) (lane f2 m : Int) := by
  unfold checkFeeEnd at hok
  have heq := Nat.eq_of_beq_eq_true hok
  have hrm := testBit_rangeSign hm1 hm2 hhi
  have ht := land_eq_self_testBit heq hrm
  simp only [nat_land_eq, Nat.testBit_and, Bool.and_eq_true] at ht
  rcases ht with ⟨⟨ht1, ht2⟩, ⟨ht3, ht4⟩⟩
  have hdp1e := eq_packN_lane hdp1.1
  have hdp2e := eq_packN_lane hdp2.1
  have hf1e := eq_packN_lane hf1.1
  have hf2e := eq_packN_lane hf2.1
  have ha_lt : ∀ k < 67, cD * lane dp1 k < 2 ^ 100 := fun k hk => by
    calc cD * lane dp1 k < 2 ^ 44 * 2 ^ 56 := Nat.mul_lt_mul_of_lt_of_lt hcD (hdp1.2 k hk)
      _ = 2 ^ 100 := by norm_num
  have hb_lt : ∀ k < 67, cD * lane dp2 k < 2 ^ 100 := fun k hk => by
    calc cD * lane dp2 k < 2 ^ 44 * 2 ^ 56 := Nat.mul_lt_mul_of_lt_of_lt hcD (hdp2.2 k hk)
      _ = 2 ^ 100 := by norm_num
  have hc1_lt : ∀ k < 67, cK * lane f1 k < 2 ^ 99 := fun k hk => by
    calc cK * lane f1 k < 2 ^ 59 * 2 ^ 40 := Nat.mul_lt_mul_of_lt_of_lt hcK (hf1.2 k hk)
      _ = 2 ^ 99 := by norm_num
  have hc2_lt : ∀ k < 67, cK * lane f2 k < 2 ^ 99 := fun k hk => by
    calc cK * lane f2 k < 2 ^ 59 * 2 ^ 40 := Nat.mul_lt_mul_of_lt_of_lt hcK (hf2.2 k hk)
      _ = 2 ^ 99 := by norm_num
  have h100 : (2 : Nat) ^ 100 + 2 ^ 99 < 2 ^ 127 := by norm_num
  have hm : m < 67 := by omega
  have step : ∀ (u v w : Nat → Nat),
      (∀ k < 67, u k < 2 ^ 100) → (∀ k < 67, v k < 2 ^ 100) → (∀ k < 67, w k < 2 ^ 99) →
      (packN v 67 + packN w 67 + cSign67 - packN u 67).testBit (m * 128 + 127) = true →
      u m ≤ v m + w m := by
    intro u v w hu hv hw htb
    rw [packN_add, cSign67_spec] at htb
    exact swar_le_of_testBit hm
      (fun k hk => by have := hu k hk; omega)
      (fun k hk => by have := hv k hk; have := hw k hk; omega) htb
  have rw_a : Nat.mul cD dp1 = packN (fun k => cD * lane dp1 k) 67 := by
    change cD * dp1 = _; conv_lhs => rw [hdp1e]; exact packN_mul _ _ _
  have rw_b : Nat.mul cD dp2 = packN (fun k => cD * lane dp2 k) 67 := by
    change cD * dp2 = _; conv_lhs => rw [hdp2e]; exact packN_mul _ _ _
  have rw_c1 : Nat.mul cK f1 = packN (fun k => cK * lane f1 k) 67 := by
    change cK * f1 = _; conv_lhs => rw [hf1e]; exact packN_mul _ _ _
  have rw_c2 : Nat.mul cK f2 = packN (fun k => cK * lane f2 k) 67 := by
    change cK * f2 = _; conv_lhs => rw [hf2e]; exact packN_mul _ _ _
  simp only [nat_add_eq, nat_sub_eq, rw_a, rw_b, rw_c1, rw_c2] at ht1 ht2 ht3 ht4
  have i1 := step _ _ _ ha_lt hb_lt hc1_lt ht1
  have i2 := step _ _ _ hb_lt ha_lt hc1_lt ht2
  have i3 := step _ _ _ ha_lt hb_lt hc2_lt ht3
  have i4 := step _ _ _ hb_lt ha_lt hc2_lt ht4
  have i1' : (cD : Int) * lane dp1 m ≤ (cD : Int) * lane dp2 m + (cK : Int) * lane f1 m := by exact_mod_cast i1
  have i2' : (cD : Int) * lane dp2 m ≤ (cD : Int) * lane dp1 m + (cK : Int) * lane f1 m := by exact_mod_cast i2
  have i3' : (cD : Int) * lane dp1 m ≤ (cD : Int) * lane dp2 m + (cK : Int) * lane f2 m := by exact_mod_cast i3
  have i4' : (cD : Int) * lane dp2 m ≤ (cD : Int) * lane dp1 m + (cK : Int) * lane f2 m := by exact_mod_cast i4
  rcases le_total (lane dp1 m : Int) (lane dp2 m : Int) with h | h <;>
    rcases le_total (lane f1 m : Int) (lane f2 m : Int) with hf | hf <;>
    simp [abs_of_nonpos, abs_of_nonneg, min_eq_left, min_eq_right, h, hf, sub_nonpos, sub_nonneg] <;>
    linarith

lemma checkPriceSWAR_sound {u0 u1 u2 u3 K12 p0a p0b p1a p1b gLo gHi m : Nat}
    {q0 q1 q2 q3 : Int}
    (hu0 : (u0 : Int) = q0 + 2 ^ 95 ∧ u0 < 2 ^ 96)
    (hu1 : (u1 : Int) = q1 + 2 ^ 95 ∧ u1 < 2 ^ 96)
    (hu2 : (u2 : Int) = q2 + 2 ^ 95 ∧ u2 < 2 ^ 96)
    (hu3 : (u3 : Int) = q3 + 2 ^ 95 ∧ u3 < 2 ^ 96)
    (hK : K12 ≤ 16000000000000)
    (hp0a : p0a < 2 ^ (67 * 128) ∧ ∀ k < 67, lane p0a k < 2 ^ 40)
    (hp0b : p0b < 2 ^ (67 * 128) ∧ ∀ k < 67, lane p0b k < 2 ^ 40)
    (hp1a : p1a < 2 ^ (67 * 128) ∧ ∀ k < 67, lane p1a k < 2 ^ 40)
    (hp1b : p1b < 2 ^ (67 * 128) ∧ ∀ k < 67, lane p1b k < 2 ^ 40)
    (hm1 : gLo ≤ m) (hm2 : m < gHi) (hhi : gHi ≤ 67)
    (hok :
      let fac := Nat.mul (nat_lit 800000) K12
      let r0 := Nat.mul fac (Nat.add p0a p0b)
      let r1 := Nat.mul fac (Nat.add p1a p1b)
      let r268 := Nat.add
        (Nat.add r0 (Nat.shiftLeft (Nat.add (Nat.add r0 r0) r1) (nat_lit 8576)))
        (Nat.add (Nat.shiftLeft (Nat.add r0 (Nat.add r1 r1)) (nat_lit 17152))
                 (Nat.shiftLeft r1 (nat_lit 25728)))
      let lhs := Nat.add
        (Nat.add (Nat.mul u0 cVb0) (Nat.mul u1 cVb1))
        (Nat.add (Nat.mul u2 cVb2) (Nat.mul u3 cVb3))
      let z := Nat.sub (Nat.add r268 cVBiasSign) lhs
      let z0 := Nat.land z (Nat.shiftRight z (nat_lit 17152))
      let z1 := Nat.land z0 (Nat.shiftRight z0 (nat_lit 8576))
      Nat.beq (Nat.land z1 (rangeSign cSign67 gLo gHi)) (rangeSign cSign67 gLo gHi) = true) :
    ∀ b : Nat, b < 4 →
      let idx := b * 67 + m
      let rv0 : Int := 800000 * (K12 : Int) * ((lane p0a m : Int) + (lane p0b m : Int))
      let rv1 : Int := 800000 * (K12 : Int) * ((lane p1a m : Int) + (lane p1b m : Int))
      let rb : Int := if b = 0 then rv0 else if b = 1 then 2 * rv0 + rv1
                      else if b = 2 then rv0 + 2 * rv1 else rv1
      q0 * vb0Fn idx + q1 * vb1Fn idx + q2 * vb2Fn idx + q3 * vb3Fn idx ≤ rb := by
  dsimp only at hok
  have heq := Nat.eq_of_beq_eq_true hok
  have hrm := testBit_rangeSign hm1 hm2 hhi
  have ht := land_eq_self_testBit heq hrm
  set fac := 800000 * K12
  set f0 : Nat → Nat := fun k => fac * (lane p0a k + lane p0b k)
  set f1 : Nat → Nat := fun k => fac * (lane p1a k + lane p1b k)
  have hr0 : Nat.mul (Nat.mul 800000 K12) (Nat.add p0a p0b) = packN f0 67 := by
    change fac * (p0a + p0b) = _
    conv_lhs => rw [eq_packN_lane hp0a.1, eq_packN_lane hp0b.1]
    rw [packN_add, packN_mul]
  have hr1 : Nat.mul (Nat.mul 800000 K12) (Nat.add p1a p1b) = packN f1 67 := by
    change fac * (p1a + p1b) = _
    conv_lhs => rw [eq_packN_lane hp1a.1, eq_packN_lane hp1b.1]
    rw [packN_add, packN_mul]
  set rFn : Nat → Nat := fun idx =>
    if idx < 67 then f0 idx
    else if idx < 134 then f0 (idx - 67) + f0 (idx - 67) + f1 (idx - 67)
    else if idx < 201 then f0 (idx - 134) + (f1 (idx - 134) + f1 (idx - 134))
    else f1 (idx - 201)
  set lhsFn : Nat → Nat := fun idx =>
    u0 * vb0Fn idx + u1 * vb1Fn idx + (u2 * vb2Fn idx + u3 * vb3Fn idx)
  set biasFn : Nat → Nat := fun idx =>
    2 ^ 95 * (vb0Fn idx + vb1Fn idx + vb2Fn idx + vb3Fn idx)
  have hr268 :
      Nat.add
        (Nat.add (packN f0 67)
          (Nat.shiftLeft (Nat.add (Nat.add (packN f0 67) (packN f0 67)) (packN f1 67)) 8576))
        (Nat.add
          (Nat.shiftLeft (Nat.add (packN f0 67) (Nat.add (packN f1 67) (packN f1 67))) 17152)
          (Nat.shiftLeft (packN f1 67) 25728)) = packN rFn 268 := by
    simp only [nat_add_eq, nat_shl_eq, packN_add]
    exact packN_four_blocks _ _ _ _
  have hlhs :
      Nat.add (Nat.add (Nat.mul u0 cVb0) (Nat.mul u1 cVb1))
              (Nat.add (Nat.mul u2 cVb2) (Nat.mul u3 cVb3)) = packN lhsFn 268 := by
    simp only [nat_add_eq, nat_mul_eq, cVb0_spec, cVb1_spec, cVb2_spec, cVb3_spec,
      packN_mul, packN_add]
    rfl
  set z := packN (fun idx => rFn idx + biasFn idx) 268 + packN (fun _ => 2 ^ 127) 268 -
    packN lhsFn 268
  have hz_eq :
      Nat.sub (Nat.add (packN rFn 268) cVBiasSign) (packN lhsFn 268) = z := by
    simp only [nat_sub_eq, nat_add_eq, cVBiasSign_spec, ← add_assoc, packN_add, z, biasFn]
  rw [hr0, hr1, hr268, hlhs, hz_eq] at ht
  change ((z &&& (z >>> 17152)) &&& ((z &&& (z >>> 17152)) >>> 8576)).testBit (m * 128 + 127) = true at ht
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at ht
  rcases ht with ⟨⟨hz0, hz2⟩, ⟨hz1, hz3⟩⟩
  have hf0_lt : ∀ k < 67, f0 k < 2 ^ 106 := fun k hk => by
    have hfac : fac < 2 ^ 64 := by dsimp [fac]; omega
    have hp : lane p0a k + lane p0b k < 2 ^ 41 := by
      have := hp0a.2 k hk; have := hp0b.2 k hk; omega
    calc f0 k < 2 ^ 64 * 2 ^ 41 := Nat.mul_lt_mul_of_lt_of_lt hfac hp
      _ < 2 ^ 106 := by norm_num
  have hf1_lt : ∀ k < 67, f1 k < 2 ^ 106 := fun k hk => by
    have hfac : fac < 2 ^ 64 := by dsimp [fac]; omega
    have hp : lane p1a k + lane p1b k < 2 ^ 41 := by
      have := hp1a.2 k hk; have := hp1b.2 k hk; omega
    calc f1 k < 2 ^ 64 * 2 ^ 41 := Nat.mul_lt_mul_of_lt_of_lt hfac hp
      _ < 2 ^ 106 := by norm_num
  have hr_lt : ∀ idx < 268, rFn idx < 2 ^ 108 := fun idx hidx => by
    dsimp [rFn]
    split_ifs with h1 h2 h3
    · have := hf0_lt idx h1; omega
    · have := hf0_lt (idx - 67) (by omega); have := hf1_lt (idx - 67) (by omega); omega
    · have := hf0_lt (idx - 134) (by omega); have := hf1_lt (idx - 134) (by omega); omega
    · have := hf1_lt (idx - 201) (by omega); omega
  have hlhs_lt : ∀ idx < 268, lhsFn idx < 2 ^ 127 := fun idx _ => by
    have t0 : u0 * vb0Fn idx < 2 ^ 121 := by
      calc u0 * vb0Fn idx < 2 ^ 96 * 2 ^ 25 := Nat.mul_lt_mul_of_lt_of_lt hu0.2 (vb0Fn_lt idx)
        _ = 2 ^ 121 := by norm_num
    have t1 : u1 * vb1Fn idx < 2 ^ 121 := by
      calc u1 * vb1Fn idx < 2 ^ 96 * 2 ^ 25 := Nat.mul_lt_mul_of_lt_of_lt hu1.2 (vb1Fn_lt idx)
        _ = 2 ^ 121 := by norm_num
    have t2 : u2 * vb2Fn idx < 2 ^ 121 := by
      calc u2 * vb2Fn idx < 2 ^ 96 * 2 ^ 25 := Nat.mul_lt_mul_of_lt_of_lt hu2.2 (vb2Fn_lt idx)
        _ = 2 ^ 121 := by norm_num
    have t3 : u3 * vb3Fn idx < 2 ^ 121 := by
      calc u3 * vb3Fn idx < 2 ^ 96 * 2 ^ 25 := Nat.mul_lt_mul_of_lt_of_lt hu3.2 (vb3Fn_lt idx)
        _ = 2 ^ 121 := by norm_num
    dsimp [lhsFn]
    have : 4 * (2 : Nat) ^ 121 < 2 ^ 127 := by norm_num
    omega
  have hrhs_lt : ∀ idx < 268, rFn idx + biasFn idx < 2 ^ 127 := fun idx hidx => by
    have hsum : vb0Fn idx + vb1Fn idx + vb2Fn idx + vb3Fn idx < 2 ^ 27 := by
      have := vb0Fn_lt idx; have := vb1Fn_lt idx; have := vb2Fn_lt idx; have := vb3Fn_lt idx
      omega
    have hb : biasFn idx < 2 ^ 122 := by
      dsimp [biasFn]
      calc 2 ^ 95 * (vb0Fn idx + vb1Fn idx + vb2Fn idx + vb3Fn idx)
          < 2 ^ 95 * 2 ^ 27 := Nat.mul_lt_mul_of_pos_left hsum (by positivity)
        _ = 2 ^ 122 := by norm_num
    have hr := hr_lt idx hidx
    have : (2 : Nat) ^ 108 + 2 ^ 122 < 2 ^ 127 := by norm_num
    omega
  intro b hb
  have hm : m < 67 := by omega
  have hzb : z.testBit ((b * 67 + m) * 128 + 127) = true := by
    interval_cases b
    · rw [show (0 * 67 + m) * 128 + 127 = m * 128 + 127 by omega]; exact hz0
    · rw [show (1 * 67 + m) * 128 + 127 = 8576 + (m * 128 + 127) by omega]; exact hz1
    · rw [show (2 * 67 + m) * 128 + 127 = 17152 + (m * 128 + 127) by omega]; exact hz2
    · rw [show (3 * 67 + m) * 128 + 127 = 17152 + (8576 + (m * 128 + 127)) by omega]; exact hz3
  have hle : lhsFn (b * 67 + m) ≤ rFn (b * 67 + m) + biasFn (b * 67 + m) :=
    swar_le_of_testBit (by omega) hlhs_lt hrhs_lt hzb
  have hle' : (lhsFn (b * 67 + m) : Int) ≤ (rFn (b * 67 + m) : Int) + (biasFn (b * 67 + m) : Int) := by
    exact_mod_cast hle
  dsimp only [lhsFn, biasFn] at hle'
  push_cast at hle'
  rw [hu0.1, hu1.1, hu2.1, hu3.1] at hle'
  have hrb : (rFn (b * 67 + m) : Int) =
      let rv0 : Int := 800000 * (K12 : Int) * ((lane p0a m : Int) + (lane p0b m : Int))
      let rv1 : Int := 800000 * (K12 : Int) * ((lane p1a m : Int) + (lane p1b m : Int))
      if b = 0 then rv0 else if b = 1 then 2 * rv0 + rv1
      else if b = 2 then rv0 + 2 * rv1 else rv1 := by
    interval_cases b <;>
      simp [rFn, f0, f1, fac, hm, show m + 67 < 134 by omega, show ¬ (m + 67 < 67) by omega,
        show ¬ (134 + m < 67) by omega, show ¬ (134 + m < 134) by omega, show 134 + m < 201 by omega,
        show ¬ (67 + m < 67) by omega, show 67 + m < 134 by omega,
        show ¬ (201 + m < 67) by omega, show ¬ (201 + m < 134) by omega, show ¬ (201 + m < 201) by omega] <;>
      ring
  dsimp only at hrb ⊢
  linarith

/-! ### `BTree`, `checkSeriesTree`, `treeMask`, `NatBST`, `stepList` -/

lemma getAt_lt {α : Type} : ∀ (d : Nat) (t : BTree α) (idx : Nat) (x : α),
    BTree.getAt d t idx = some x → idx < 2 ^ d
  | 0, .leaf _, idx, _, h => by
    simp only [BTree.getAt] at h
    split_ifs at h with h0
    have := Nat.eq_of_beq_eq_true h0; omega
  | d + 1, .node l r, idx, x, h => by
    simp only [BTree.getAt, nat_shl_eq, one_mul] at h
    split_ifs at h with hle
    · have := getAt_lt d r (idx - 2 ^ d) x h
      have := Nat.le_of_ble_eq_true hle
      rw [pow_succ]; omega
    · have := getAt_lt d l idx x h
      rw [pow_succ]; omega

lemma checkSeriesTree_mono {pred : Series → Bool} :
    ∀ (t : BTree Series) (prev out : Nat),
      checkSeriesTree pred t prev = some out → prev ≤ out
  | .empty, prev, out, h => by simp [checkSeriesTree] at h; omega
  | .leaf s, prev, out, h => by
    simp only [checkSeriesTree] at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true] at hc
    have := Nat.le_of_ble_eq_true hc.1
    cases h; change prev ≤ s.hjik + 1; omega
  | .node l r, prev, out, h => by
    simp only [checkSeriesTree] at h
    cases hl : checkSeriesTree pred l prev with
    | none => simp [hl] at h
    | some mid =>
      simp [hl] at h
      exact le_trans (checkSeriesTree_mono l prev mid hl) (checkSeriesTree_mono r mid out h)

lemma checkSeriesTree_getAt {pred : Series → Bool} :
    ∀ (d : Nat) (t : BTree Series) (prev out idx : Nat) (s : Series),
      checkSeriesTree pred t prev = some out →
      BTree.getAt d t idx = some s →
      pred s = true ∧ prev ≤ s.hjik ∧ s.hjik < out
  | 0, .leaf s', prev, out, idx, s, ht, hg => by
    simp only [BTree.getAt] at hg
    split_ifs at hg with h0
    cases hg
    simp only [checkSeriesTree] at ht
    split_ifs at ht with hc
    simp only [Bool.and_eq_true] at hc
    cases ht
    exact ⟨hc.2, Nat.le_of_ble_eq_true hc.1, Nat.lt_succ_self _⟩
  | d + 1, .node l r, prev, out, idx, s, ht, hg => by
    simp only [checkSeriesTree] at ht
    cases hl : checkSeriesTree pred l prev with
    | none => simp [hl] at ht
    | some mid =>
      simp only [hl] at ht
      simp only [BTree.getAt, nat_shl_eq, one_mul] at hg
      split_ifs at hg with hle
      · obtain ⟨hp, h1, h2⟩ := checkSeriesTree_getAt d r mid out (idx - 2 ^ d) s ht hg
        exact ⟨hp, le_trans (checkSeriesTree_mono l prev mid hl) h1, h2⟩
      · obtain ⟨hp, h1, h2⟩ := checkSeriesTree_getAt d l prev mid idx s hl hg
        exact ⟨hp, h1, lt_of_lt_of_le h2 (checkSeriesTree_mono r mid out ht)⟩

lemma checkSeriesTree_strictMono {pred : Series → Bool} :
    ∀ (d : Nat) (t : BTree Series) (prev out i1 i2 : Nat) (s1 s2 : Series),
      checkSeriesTree pred t prev = some out →
      BTree.getAt d t i1 = some s1 →
      BTree.getAt d t i2 = some s2 →
      i1 < i2 → s1.hjik < s2.hjik
  | 0, .leaf _, _, _, i1, i2, s1, s2, _, hg1, hg2, hlt => by
    have h1 := getAt_lt 0 _ i1 s1 hg1
    have h2 := getAt_lt 0 _ i2 s2 hg2
    omega
  | d + 1, .node l r, prev, out, i1, i2, s1, s2, ht, hg1, hg2, hlt => by
    simp only [checkSeriesTree] at ht
    cases hl : checkSeriesTree pred l prev with
    | none => simp [hl] at ht
    | some mid =>
      simp only [hl] at ht
      simp only [BTree.getAt, nat_shl_eq, one_mul] at hg1 hg2
      split_ifs at hg1 with h1 <;> split_ifs at hg2 with h2
      · have := Nat.le_of_ble_eq_true h1
        have := Nat.le_of_ble_eq_true h2
        exact checkSeriesTree_strictMono d r mid out (i1 - 2 ^ d) (i2 - 2 ^ d) s1 s2 ht hg1 hg2 (by omega)
      · have := Nat.le_of_ble_eq_true h1
        have : ¬ (2 ^ d ≤ i2) := fun hc => h2 (Nat.ble_eq_true_of_le hc)
        omega
      · have a1 := (checkSeriesTree_getAt d l prev mid i1 s1 hl hg1).2.2
        have a2 := (checkSeriesTree_getAt d r mid out (i2 - 2 ^ d) s2 ht hg2).2.1
        omega
      · exact checkSeriesTree_strictMono d l prev mid i1 i2 s1 s2 hl hg1 hg2 hlt

lemma testBit_rangeBits {lo hi b : Nat} (h : lo ≤ hi) :
    (2 ^ hi - 2 ^ lo).testBit b = decide (lo ≤ b ∧ b < hi) := by
  by_cases h1 : lo ≤ b ∧ b < hi
  · simp only [h1, and_self, decide_true]
    have hlo : 2 ^ lo ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h1.1
    have hhi : 2 ^ hi = 2 ^ (hi - b - 1) * (2 * 2 ^ b) := by
      rw [show 2 * 2 ^ b = 2 ^ (b + 1) by ring, ← pow_add]; congr 1; omega
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hpos : 0 < 2 ^ (hi - b - 1) := by positivity
    have hlo_pos : 0 < 2 ^ lo := by positivity
    have hsub : 2 ^ hi - 2 ^ lo = (2 * 2 ^ (hi - b - 1) - 1) * 2 ^ b + (2 ^ b - 2 ^ lo) := by
      have : 1 ≤ 2 * 2 ^ (hi - b - 1) := by omega
      rw [Nat.sub_mul, one_mul]
      have hm : 2 * 2 ^ (hi - b - 1) * 2 ^ b = 2 ^ hi := by linarith
      have hb_le : 2 ^ b ≤ 2 ^ hi := by
        rw [hhi]; nlinarith
      omega
    rw [hsub, Nat.mul_comm (2 * 2 ^ (hi - b - 1) - 1) (2 ^ b),
        Nat.mul_add_div (by positivity : 0 < 2 ^ b),
        Nat.div_eq_of_lt (by omega : 2 ^ b - 2 ^ lo < 2 ^ b), add_zero]
    have : (2 * 2 ^ (hi - b - 1) - 1) % 2 = 1 := by omega
    simp [this]
  · simp only [h1, decide_false]
    by_cases hge : hi ≤ b
    · apply Nat.testBit_lt_two_pow
      have : 2 ^ hi ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hge
      have : 0 < 2 ^ lo := by positivity
      have : 2 ^ lo ≤ 2 ^ hi := Nat.pow_le_pow_right (by omega) h
      omega
    · have hbl : b < lo := by omega
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hd1 : 2 ^ hi = 2 ^ (hi - b - 1) * 2 * 2 ^ b := by
        rw [mul_assoc, show 2 * 2 ^ b = 2 ^ (b + 1) by ring, ← pow_add]; congr 1; omega
      have hd2 : 2 ^ lo = 2 ^ (lo - b - 1) * 2 * 2 ^ b := by
        rw [mul_assoc, show 2 * 2 ^ b = 2 ^ (b + 1) by ring, ← pow_add]; congr 1; omega
      rw [hd1, hd2, ← Nat.sub_mul, Nat.mul_div_cancel _ (by positivity)]
      have : (2 ^ (hi - b - 1) * 2 - 2 ^ (lo - b - 1) * 2) % 2 = 0 := by omega
      simp [this]

lemma treeMask_testBit_of_getAt :
    ∀ (d : Nat) (t : BTree Series) (sid gi : Nat) (s : Series),
      BTree.getAt d t sid = some s → s.gLo ≤ gi → gi < s.gHi →
      (treeMask d t).testBit (sid * 67 + gi) = true
  | 0, .leaf s', sid, gi, s, hg, hlo, hhi => by
    simp only [BTree.getAt] at hg
    split_ifs at hg with h0
    cases hg
    have hsid := Nat.eq_of_beq_eq_true h0
    subst hsid
    simp only [treeMask, nat_shl_eq, one_mul, nat_sub_eq, zero_mul, zero_add]
    rw [testBit_rangeBits (by omega)]
    simp [hlo, hhi]
  | d + 1, .node l r, sid, gi, s, hg, hlo, hhi => by
    simp only [BTree.getAt, nat_shl_eq, one_mul] at hg
    simp only [treeMask, nat_lor_eq, nat_mul_eq]
    rw [show Nat.shiftLeft 1 d = 2 ^ d by rw [nat_shl_eq, one_mul]]
    change ((treeMask d l) ||| ((treeMask d r) <<< (2 ^ d * 67))).testBit (sid * 67 + gi) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    split_ifs at hg with hle
    · have hle' := Nat.le_of_ble_eq_true hle
      have ih := treeMask_testBit_of_getAt d r (sid - 2 ^ d) gi s hg hlo hhi
      have hge : 2 ^ d * 67 ≤ sid * 67 + gi := by
        have := Nat.mul_le_mul_right 67 hle'; omega
      have hsub : sid * 67 + gi - 2 ^ d * 67 = (sid - 2 ^ d) * 67 + gi := by
        rw [Nat.sub_mul]; omega
      simp [hge, hsub, ih]
    · have ih := treeMask_testBit_of_getAt d l sid gi s hg hlo hhi
      simp [ih]

lemma NatBST_mem_toListAcc : ∀ (t : NatBST) (acc : List Nat) (x : Nat),
    x ∈ t.toListAcc acc ↔ (x ∈ acc ∨ x ∈ t.toListAcc [])
  | .empty, acc, x => by simp [NatBST.toListAcc]
  | .node k l r, acc, x => by
    simp only [NatBST.toListAcc]
    rw [NatBST_mem_toListAcc l, NatBST_mem_toListAcc l (k :: r.toListAcc [])]
    simp only [List.mem_cons]
    rw [NatBST_mem_toListAcc r acc]
    tauto

lemma NatBST_mem_sound : ∀ (t : NatBST) (x : Nat),
    t.mem x = true → x ∈ t.toListAcc []
  | .empty, _, h => by simp [NatBST.mem] at h
  | .node k l r, x, h => by
    simp only [NatBST.mem] at h
    simp only [NatBST.toListAcc]
    rw [NatBST_mem_toListAcc]
    split_ifs at h with h1 h2
    · exact Or.inr (NatBST_mem_sound l x h)
    · exact Or.inl (List.mem_cons_of_mem _ (NatBST_mem_sound r x h))
    · have : ¬ (x < k) := fun hc => h1 (by simpa [Nat.blt_eq] using hc)
      have : ¬ (k < x) := fun hc => h2 (by simpa [Nat.blt_eq] using hc)
      have hxk : x = k := by omega
      exact Or.inl (hxk ▸ List.mem_cons_self)

lemma listNatEq_sound : ∀ (xs ys : List Nat), listNatEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [listNatEq, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, listNatEq_sound xs ys h.2]
  | [], _ :: _, h => by simp [listNatEq] at h
  | _ :: _, [], h => by simp [listNatEq] at h

lemma checkCellsSorted_ge : ∀ (rs : List RawCell) (prev : Nat),
    checkCellsSorted rs prev = true →
    ∀ r ∈ rs, prev ≤ cellKeyNat r.a r.b r.h
  | [], _, _, _, h => by cases h
  | r :: rs, prev, h, x, hx => by
    simp only [checkCellsSorted, Bool.and_eq_true] at h
    have h0 := Nat.le_of_ble_eq_true h.1
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h0
    · have := checkCellsSorted_ge rs (cellKeyNat r.a r.b r.h + 1) h.2 x hx'
      omega

lemma checkCellsSorted_nodup : ∀ (rs : List RawCell) (prev : Nat),
    checkCellsSorted rs prev = true →
    (rs.map fun r => cellKeyNat r.a r.b r.h).Nodup
  | [], _, _ => List.nodup_nil
  | r :: rs, prev, h => by
    simp only [checkCellsSorted, Bool.and_eq_true] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, checkCellsSorted_nodup rs _ h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, heq⟩
    have := checkCellsSorted_ge rs (cellKeyNat r.a r.b r.h + 1) h.2 x hx
    omega

lemma checkRangeAll_sound {f : Nat → Bool} : ∀ (n start : Nat),
    checkRangeAll f n start = true → ∀ k, start ≤ k → k < start + n → f k = true
  | 0, _, _, _, _, _ => by omega
  | n + 1, start, h, k, h1, h2 => by
    simp only [checkRangeAll, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact checkRangeAll_sound n (start + 1) h.2 k (by omega) (by omega)

lemma mem_stepList_of_mul : ∀ (cnt start step q : Nat),
    q < cnt → start + q * step ∈ stepList cnt start step
  | 0, _, _, _, hq => by omega
  | n + 1, start, step, 0, _ => by simp [stepList]
  | n + 1, start, step, q + 1, hq => by
    simp only [stepList, List.mem_cons]
    right
    have ih := mem_stepList_of_mul n (start + step) step q (by omega)
    rwa [show start + step + q * step = start + (q + 1) * step by ring] at ih

lemma cellKeyNat_inj {a1 b1 h1 a2 b2 h2 : Nat}
    (hb1 : b1 < 1000) (hh1 : h1 < 1000) (hb2 : b2 < 1000) (hh2 : h2 < 1000)
    (heq : cellKeyNat a1 b1 h1 = cellKeyNat a2 b2 h2) :
    a1 = a2 ∧ b1 = b2 ∧ h1 = h2 := by
  unfold cellKeyNat at heq
  simp only [nat_add_eq, nat_mul_eq] at heq
  omega

lemma mkHjik_inj {h1 j1 i1 k1 h2 j2 i2 k2 : Nat}
    (hj1 : j1 < 10) (hi1 : i1 < 10000) (hk1 : k1 < 1000)
    (hj2 : j2 < 10) (hi2 : i2 < 10000) (hk2 : k2 < 1000)
    (heq : mkHjik h1 j1 i1 k1 = mkHjik h2 j2 i2 k2) :
    h1 = h2 ∧ j1 = j2 ∧ i1 = i2 ∧ k1 = k2 := by
  unfold mkHjik at heq
  simp only [nat_add_eq, nat_mul_eq] at heq
  omega

end UL.Proof_clm_v4
