import Mathlib
import UL.Def.def_5_2
import UL.Proof.clm_e2.Core

set_option autoImplicit false

/-! Bit-level soundness of the 672-lane (`21 × 32`, 128 bits/lane) `Nat` SWAR
primitives in `Core.lean`, and verification that `CostData.lean` matches
`UL.paperCostRows`, `UL.paperBaselineNums`, and `UL.exposureKnotsQ`. -/

namespace UL.Proof_clm_e2

/-! ### 1. General base-`2^W` digit and `testBit` lemmas -/

lemma sum_pow_lt {b : Nat} (hb : 0 < b) :
    ∀ (n : Nat) (f : Nat → Nat), (∀ i < n, f i < b) →
      ∑ i ∈ Finset.range n, f i * b ^ i < b ^ n
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    rw [Finset.sum_range_succ, pow_succ']
    have ih := sum_pow_lt hb n f (fun i hi => hf i (by omega))
    have hfn : f n + 1 ≤ b := hf n (by omega)
    have h1 : f n * b ^ n + b ^ n ≤ b * b ^ n := by
      calc f n * b ^ n + b ^ n = (f n + 1) * b ^ n := by ring
        _ ≤ b * b ^ n := Nat.mul_le_mul_right _ hfn
    omega

lemma sum_pow_div_mod {b : Nat} (hb : 0 < b) (n : Nat) (f : Nat → Nat)
    (hf : ∀ i < n, f i < b) (k : Nat) :
    (∑ i ∈ Finset.range n, f i * b ^ i) / b ^ k % b = if k < n then f k else 0 := by
  by_cases hk : k < n
  · rw [if_pos hk]
    have hsplit : ∑ i ∈ Finset.range n, f i * b ^ i =
        (∑ i ∈ Finset.range k, f i * b ^ i) +
        f k * b ^ k +
        (∑ j ∈ Finset.range (n - k - 1), f (k + 1 + j) * b ^ j) * b ^ (k + 1) := by
      have hn : n = (k + 1) + (n - k - 1) := by omega
      conv_lhs => rw [hn, Finset.sum_range_add, Finset.sum_range_succ]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add, mul_assoc, mul_comm (b ^ (k + 1)) (b ^ j)]
    set lo := ∑ i ∈ Finset.range k, f i * b ^ i
    set hi := ∑ j ∈ Finset.range (n - k - 1), f (k + 1 + j) * b ^ j
    have hlo : lo < b ^ k := sum_pow_lt hb k f (fun i hi' => hf i (by omega))
    have hbk : 0 < b ^ k := pow_pos hb k
    have heq : lo + f k * b ^ k + hi * b ^ (k + 1) = lo + (f k + hi * b) * b ^ k := by
      rw [pow_succ]; ring
    rw [hsplit, heq, Nat.add_mul_div_right _ _ hbk, Nat.div_eq_of_lt hlo, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf k hk)]
  · rw [if_neg hk]
    have hlt : ∑ i ∈ Finset.range n, f i * b ^ i < b ^ n := sum_pow_lt hb n f hf
    have hle : b ^ n ≤ b ^ k := Nat.pow_le_pow_right hb (by omega)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hle), Nat.zero_mod]

lemma testBit_div_mod_pow (x w k : Nat) (hw : 0 < w) :
    x.testBit k = ((x / (2 ^ w) ^ (k / w)) % (2 ^ w)).testBit (k % w) := by
  have hmod : k % w < w := Nat.mod_lt k hw
  rw [Nat.testBit_mod_two_pow, decide_eq_true hmod, Bool.true_and,
    ← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
    Nat.div_add_mod k w]

lemma testBit_sum_two_pow {w : Nat} (hw : 0 < w) (n : Nat) (f : Nat → Nat)
    (hf : ∀ i < n, f i < 2 ^ w) (k : Nat) :
    (∑ i ∈ Finset.range n, f i * (2 ^ w) ^ i).testBit k =
      if k / w < n then (f (k / w)).testBit (k % w) else false := by
  rw [testBit_div_mod_pow _ w k hw, sum_pow_div_mod (by positivity) n f hf (k / w)]
  split_ifs with h
  · rfl
  · simp

lemma land_sum_two_pow {w : Nat} (hw : 0 < w) (n : Nat) (f g : Nat → Nat)
    (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) :
    Nat.land (∑ i ∈ Finset.range n, f i * (2 ^ w) ^ i)
             (∑ i ∈ Finset.range n, g i * (2 ^ w) ^ i) =
      ∑ i ∈ Finset.range n, Nat.land (f i) (g i) * (2 ^ w) ^ i := by
  have hfg : ∀ i < n, Nat.land (f i) (g i) < 2 ^ w := fun i hi =>
    lt_of_le_of_lt Nat.and_le_left (hf i hi)
  apply Nat.eq_of_testBit_eq
  intro k
  change Nat.testBit ((∑ i ∈ Finset.range n, f i * (2 ^ w) ^ i) &&&
    (∑ i ∈ Finset.range n, g i * (2 ^ w) ^ i)) k = _
  rw [Nat.testBit_and, testBit_sum_two_pow hw n f hf k,
    testBit_sum_two_pow hw n g hg k, testBit_sum_two_pow hw n _ hfg k]
  split_ifs
  · exact (Nat.testBit_and _ _ _).symm
  · rfl

lemma land_mask_low {w r : Nat} (hw : 0 < w) (hr : r ≤ w) (n x : Nat) :
    Nat.land x (∑ i ∈ Finset.range n, (2 ^ r - 1) * (2 ^ w) ^ i) =
      ∑ i ∈ Finset.range n, ((x / (2 ^ w) ^ i) % 2 ^ r) * (2 ^ w) ^ i := by
  have hrw : 2 ^ r ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hr
  have hm : ∀ i < n, 2 ^ r - 1 < 2 ^ w := fun _ _ => by
    have : 0 < 2 ^ r := by positivity
    omega
  have hx : ∀ i < n, (x / (2 ^ w) ^ i) % 2 ^ r < 2 ^ w := fun i _ =>
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hrw
  apply Nat.eq_of_testBit_eq
  intro k
  change (x &&& _).testBit k = _
  rw [Nat.testBit_and, testBit_sum_two_pow hw n _ hm k,
    testBit_sum_two_pow hw n _ hx k]
  split_ifs with hk
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
    by_cases hkr : k % w < r
    · simp only [decide_eq_true hkr, Bool.and_true, Bool.true_and]
      rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.div_add_mod k w]
    · simp [hkr]
  · simp

lemma shiftRight_sum_two_pow {w : Nat} (hw : 0 < w) (n : Nat) (f : Nat → Nat)
    (hf : ∀ i < n + 1, f i < 2 ^ w) :
    Nat.shiftRight (∑ i ∈ Finset.range (n + 1), f i * (2 ^ w) ^ i) w =
      ∑ i ∈ Finset.range n, f (i + 1) * (2 ^ w) ^ i := by
  change (∑ i ∈ Finset.range (n + 1), f i * (2 ^ w) ^ i) >>> w = _
  rw [Nat.shiftRight_eq_div_pow, Finset.sum_range_succ']
  simp only [pow_zero, mul_one]
  have hfac : ∑ i ∈ Finset.range n, f (i + 1) * (2 ^ w) ^ (i + 1) =
      (∑ i ∈ Finset.range n, f (i + 1) * (2 ^ w) ^ i) * 2 ^ w := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
  rw [hfac, add_comm, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (hf 0 (by omega)), zero_add]

lemma swar_le_of_land {w : Nat} (hw : 0 < w) (n : Nat) (fl fr : Nat → Nat)
    (hfl : ∀ i < n, fl i < 2 ^ (w - 1))
    (hfr : ∀ i < n, fr i < 2 ^ (w - 1))
    (hchk :
      let m := ∑ i ∈ Finset.range n, 2 ^ (w - 1) * (2 ^ w) ^ i
      let lhs := ∑ i ∈ Finset.range n, fl i * (2 ^ w) ^ i
      let rhs := ∑ i ∈ Finset.range n, fr i * (2 ^ w) ^ i
      Nat.land (rhs + m - lhs) m = m) :
    ∀ i < n, fl i ≤ fr i := by
  have h2 : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv_lhs => rw [show w = (w - 1) + 1 by omega, pow_succ']
  set H := 2 ^ (w - 1)
  set B := 2 ^ w
  have hsub_eq :
      (∑ i ∈ Finset.range n, fr i * B ^ i) +
      (∑ i ∈ Finset.range n, H * B ^ i) -
      (∑ i ∈ Finset.range n, fl i * B ^ i) =
      ∑ i ∈ Finset.range n, (fr i + H - fl i) * B ^ i := by
    apply Nat.sub_eq_of_eq_add
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hli := hfl i hi'
    rw [← add_mul, ← add_mul]
    congr 1
    omega
  have hd_lt : ∀ i < n, fr i + H - fl i < B := fun i hi => by
    have := hfl i hi; have := hfr i hi; omega
  have hm_lt : ∀ i < n, H < B := fun _ _ => by
    have : 0 < H := by positivity
    omega
  dsimp only at hchk
  rw [hsub_eq, land_sum_two_pow hw n _ _ hd_lt hm_lt] at hchk
  intro i hi
  have hbit := congrArg (fun z => z.testBit (w * i + (w - 1))) hchk
  have hdiv : (w * i + (w - 1)) / w = i := by
    rw [Nat.mul_add_div hw, Nat.div_eq_of_lt (by omega), add_zero]
  have hmod : (w * i + (w - 1)) % w = w - 1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hland_lt : ∀ j < n, Nat.land (fr j + H - fl j) H < B := fun j hj =>
    lt_of_le_of_lt Nat.and_le_right (hm_lt j hj)
  dsimp only at hbit
  rw [testBit_sum_two_pow hw n _ hland_lt, testBit_sum_two_pow hw n _ hm_lt,
    hdiv, hmod, if_pos hi, if_pos hi] at hbit
  change ((fr i + H - fl i) &&& H).testBit (w - 1) = H.testBit (w - 1) at hbit
  rw [Nat.testBit_and, show H = 2 ^ (w - 1) from rfl, Nat.testBit_two_pow_self,
    Bool.and_true] at hbit
  by_contra hlt
  push_neg at hlt
  have hsmall : fr i + H - fl i < 2 ^ (w - 1) := by
    have := hfl i hi; omega
  rw [Nat.testBit_lt_two_pow hsmall] at hbit
  exact Bool.false_ne_true hbit

/-! ### 2. Constants and packing helpers in `Core.lean` -/

private lemma nat_shiftLeft_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b :=
  Nat.shiftLeft_eq a b

private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl

private lemma cond_ble_min (a b : Nat) : cond (Nat.ble a b) a b = min a b := by
  cases hb : Nat.ble a b
  · have h : ¬ a ≤ b := fun hle => by
      have : Nat.ble a b = true := Nat.ble_eq.mpr hle
      rw [this] at hb; exact Bool.false_ne_true hb.symm
    simp [Nat.min_eq_right (Nat.le_of_not_ge h)]
  · simp [Nat.min_eq_left (Nat.le_of_ble_eq_true hb)]

lemma swarB_eq : swarB = 2 ^ 128 := by rw [swarB, nat_shiftLeft_eq, one_mul]
lemma swarH_eq : swarH = 2 ^ 127 := by rw [swarH, nat_shiftLeft_eq, one_mul]
lemma swarBM1_eq : swarBM1 = 2 ^ 128 - 1 := by rw [swarBM1, Nat.sub_eq, swarB_eq]
lemma swarB8_eq : swarB8 = swarB ^ 8 := by
  rw [swarB8, nat_shiftLeft_eq, one_mul, swarB_eq, ← pow_mul]
lemma swarB32_eq : swarB32 = swarB ^ 32 := by
  rw [swarB32, nat_shiftLeft_eq, one_mul, swarB_eq, ← pow_mul]
lemma swarB672_eq : swarB672 = swarB ^ 672 := by
  rw [swarB672, Nat.mul_eq, nat_shiftLeft_eq, one_mul, ← pow_add, swarB_eq, ← pow_mul]
lemma swarM672All_eq : swarM672All = 2 ^ 86016 - 1 := by
  rw [swarM672All, Nat.sub_eq, swarB672_eq, swarB_eq, ← pow_mul]
lemma swarSCALE_eq : swarSCALE = 2 ^ 28 := by norm_num [swarSCALE]
lemma swarCB_eq : swarCB = 2 ^ 31 := by norm_num [swarCB]
lemma swarCOORD_eq : swarCOORD = 2 ^ 24 := by norm_num [swarCOORD]
lemma swarEXPK_eq : swarEXPK = 2 ^ 48 := by norm_num [swarEXPK]
lemma swarMaxScale_eq : swarMaxScale = 2 ^ 89 := by rw [swarMaxScale, nat_shiftLeft_eq, one_mul]
lemma swarB_pos : 0 < swarB := by rw [swarB_eq]; positivity

lemma repNat_eq (x s : Nat) : ∀ n, repNat x s n = ∑ k ∈ Finset.range n, x * s ^ k
  | 0 => by simp [repNat]
  | n + 1 => by
    simp only [repNat, Nat.add_eq, Nat.mul_eq, repNat_eq x s n, Finset.sum_range_succ',
      pow_zero, mul_one, Finset.sum_mul, add_comm x]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring

lemma rampNat_eq (s : Nat) : ∀ n, rampNat s n = ∑ k ∈ Finset.range n, k * s ^ k
  | 0 => by simp [rampNat]
  | n + 1 => by
    simp only [rampNat, Nat.add_eq, Nat.mul_eq, rampNat_eq s n, repNat_eq 1 s n, one_mul,
      ← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_range_succ', zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring

lemma packHorner_eq (s : Nat) (f : Nat → Nat) :
    ∀ k acc, packHorner s f k acc = acc * s ^ k + ∑ i ∈ Finset.range k, f i * s ^ i
  | 0, acc => by simp [packHorner]
  | k + 1, acc => by
    simp only [packHorner, Nat.add_eq, Nat.mul_eq, packHorner_eq s f k,
      Finset.sum_range_succ, pow_succ']
    ring

lemma pack21Shift_eq (f : Nat → Nat) :
    ∀ n acc, pack21Shift f n acc =
      acc * swarB32 ^ n + ∑ j ∈ Finset.range (n + 1), f j * swarB32 ^ j
  | 0, acc => by simp [pack21Shift]
  | n + 1, acc => by
    have hsh : ∀ z : Nat, Nat.shiftLeft z 4096 = z * swarB32 := fun z => by
      rw [nat_shiftLeft_eq, swarB32, nat_shiftLeft_eq, one_mul]
    simp only [pack21Shift, Nat.add_eq, hsh, pack21Shift_eq f n,
      Finset.sum_range_succ, pow_succ']
    ring

lemma mix2_eq (w0 w1 x0 x1 : Nat) : mix2 w0 w1 x0 x1 = w0 * x0 + w1 * x1 := by
  unfold mix2
  cases h1 : Nat.beq w1 0
  · cases h0 : Nat.beq w0 0
    · simp
    · have : w0 = 0 := Nat.eq_of_beq_eq_true h0
      simp [this]
  · have : w1 = 0 := Nat.eq_of_beq_eq_true h1
    simp [this]

/-! ### 3. `Packs672`, `Packs32`, `PacksEven`, `checkSwarLe`, `dot32` -/

/-- `v` is the 672-lane base-`swarB` encoding of `f : Fin 32 → Fin 21 → Nat`
(arc `a` inner, mesh point `j` outer). -/
def Packs672 (v : Nat) (f : Fin 32 → Fin 21 → Nat) : Prop :=
  v = ∑ j : Fin 21, ∑ a : Fin 32, f a j * swarB ^ (32 * j.val + a.val)

/-- `v` is the 32-lane base-`swarB` encoding of `f : Fin 32 → Nat`. -/
def Packs32 (v : Nat) (f : Fin 32 → Nat) : Prop :=
  v = ∑ a : Fin 32, f a * swarB ^ a.val

/-- `v` is supported on the `pos = 0, e = 0` lanes `32 * j + 2 * τ`. -/
def PacksEven (v : Nat) (f : Fin 4 → Fin 21 → Nat) : Prop :=
  v = ∑ j : Fin 21, ∑ τ : Fin 4, f τ j * swarB ^ (32 * j.val + 2 * τ.val)

lemma Packs672.add {v1 v2 : Nat} {f1 f2 : Fin 32 → Fin 21 → Nat}
    (h1 : Packs672 v1 f1) (h2 : Packs672 v2 f2) :
    Packs672 (v1 + v2) (fun a j => f1 a j + f2 a j) := by
  unfold Packs672 at *
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma Packs672.mul_left {v : Nat} {f : Fin 32 → Fin 21 → Nat} (c : Nat)
    (h : Packs672 v f) :
    Packs672 (c * v) (fun a j => c * f a j) := by
  unfold Packs672 at *
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma Packs672.mix2 {v0 v1 : Nat} {f0 f1 : Fin 32 → Fin 21 → Nat} (w0 w1 : Nat)
    (h0 : Packs672 v0 f0) (h1 : Packs672 v1 f1) :
    Packs672 (UL.Proof_clm_e2.mix2 w0 w1 v0 v1) (fun a j => w0 * f0 a j + w1 * f1 a j) := by
  rw [mix2_eq]
  exact (h0.mul_left w0).add (h1.mul_left w1)

lemma PacksEven.mix2 {v0 v1 : Nat} {f0 f1 : Fin 4 → Fin 21 → Nat} (w0 w1 : Nat)
    (h0 : PacksEven v0 f0) (h1 : PacksEven v1 f1) :
    PacksEven (UL.Proof_clm_e2.mix2 w0 w1 v0 v1) (fun τ j => w0 * f0 τ j + w1 * f1 τ j) := by
  unfold PacksEven at *
  rw [mix2_eq, h0, h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => by ring

lemma sum_fin21_fin32_eq_range672 (g : Nat → Nat) :
    ∑ j : Fin 21, ∑ a : Fin 32, g (32 * j.val + a.val) =
      ∑ k ∈ Finset.range 672, g k := by
  rw [← Fin.sum_univ_eq_sum_range g 672, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_
  simp only [finProdFinEquiv, Equiv.coe_fn_mk]
  congr 1; ring

lemma Packs672.eq_range672 {v : Nat} {f : Fin 32 → Fin 21 → Nat} (h : Packs672 v f) :
    v = ∑ k ∈ Finset.range 672,
      (if hk : k < 672 then f ⟨k % 32, by omega⟩ ⟨k / 32, by omega⟩ else 0) * swarB ^ k := by
  rw [h, ← sum_fin21_fin32_eq_range672]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  have hk : 32 * j.val + a.val < 672 := by omega
  have hmod : (32 * j.val + a.val) % 32 = a.val := by omega
  have hdiv : (32 * j.val + a.val) / 32 = j.val := by omega
  simp [hk, hmod, hdiv]

lemma Packs672.lt_B672 {v : Nat} {f : Fin 32 → Fin 21 → Nat}
    (h : Packs672 v f) (hf : ∀ a j, f a j < swarB) : v < swarB ^ 672 := by
  rw [h.eq_range672]
  refine sum_pow_lt swarB_pos 672 _ fun k hk => ?_
  simp only [hk, ↓reduceDIte]
  exact hf _ _

lemma ones32_packs : Packs32 ones32 (fun _ => 1) := by
  unfold Packs32 ones32
  rw [repNat_eq, ← Fin.sum_univ_eq_sum_range]

lemma ones21_eq : ones21 = ∑ j : Fin 21, swarB ^ (32 * j.val) := by
  unfold ones21
  rw [repNat_eq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => by rw [one_mul, swarB32_eq, ← pow_mul]

lemma ramp21_eq : ramp21 = ∑ j : Fin 21, j.val * swarB ^ (32 * j.val) := by
  unfold ramp21
  rw [rampNat_eq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => by rw [swarB32_eq, ← pow_mul]

lemma Packs32.mul_ones21 {v : Nat} {f : Fin 32 → Nat} (h : Packs32 v f) :
    Packs672 (v * ones21) (fun a _ => f a) := by
  unfold Packs672
  rw [h, ones21_eq, mul_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by rw [pow_add]; ring

lemma Packs32.mul_ramp21 {v : Nat} {f : Fin 32 → Nat} (h : Packs32 v f) :
    Packs672 (v * ramp21) (fun a j => f a * j.val) := by
  unfold Packs672
  rw [h, ramp21_eq, mul_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by rw [pow_add]; ring

lemma ones672_packs : Packs672 ones672 (fun _ _ => 1) :=
  ones32_packs.mul_ones21

lemma mask672_eq_range : mask672 = ∑ k ∈ Finset.range 672, 2 ^ 127 * (2 ^ 128) ^ k := by
  have h : Packs672 mask672 (fun _ _ => swarH) := by
    simpa [mask672] using ones672_packs.mul_left swarH
  rw [h.eq_range672, swarB_eq, swarH_eq]
  refine Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]

/-- Lane `a` (low 32 bits) of `x`. -/
def lane32 (x : Nat) (a : Fin 32) : Nat :=
  (x / swarB ^ a.val) % 2 ^ 32

lemma lane32_lt (x : Nat) (a : Fin 32) : lane32 x a < 2 ^ 32 :=
  Nat.mod_lt _ (by positivity)

lemma land_mask32Low_packs (x : Nat) : Packs32 (Nat.land x mask32Low) (lane32 x) := by
  unfold Packs32 mask32Low lane32
  rw [repNat_eq, show (4294967295 : Nat) = 2 ^ 32 - 1 by norm_num, swarB_eq,
    land_mask_low (by norm_num) (by norm_num) 32 x, ← Fin.sum_univ_eq_sum_range]

def witC (p : Nat) (a : Fin 32) : Nat := lane32 p a
def witBp (p : Nat) (a : Fin 32) : Nat := lane32 (Nat.shiftRight p 32) a
def witBn (p : Nat) (a : Fin 32) : Nat := lane32 (Nat.shiftRight p 64) a

lemma unpackC_packs (p : Nat) : Packs32 (unpackC p) (witC p) :=
  land_mask32Low_packs p
lemma unpackBp_packs (p : Nat) : Packs32 (unpackBp p) (witBp p) :=
  land_mask32Low_packs _
lemma unpackBn_packs (p : Nat) : Packs32 (unpackBn p) (witBn p) :=
  land_mask32Low_packs _

lemma checkSwarLe_sound {scale yPos yNeg p : Nat} {fp fn : Fin 32 → Fin 21 → Nat}
    (hscale : scale ≤ swarMaxScale)
    (hp : Packs672 yPos fp) (hn : Packs672 yNeg fn)
    (hfp : ∀ a j, fp a j ≤ 24 * scale)
    (hfn : ∀ a j, fn a j ≤ 24 * scale)
    (hchk : checkSwarLe scale yPos yNeg p = true) :
    ∀ (a : Fin 32) (j : Fin 21),
      scale * (witC p a + witBp p a * j.val) + swarSCALE * fn a j ≤
        scale * (swarCB + witBn p a * j.val) + swarSCALE * fp a j := by
  set fl : Fin 32 → Fin 21 → Nat :=
    fun a j => scale * (witC p a + witBp p a * j.val) + swarSCALE * fn a j
  set fr : Fin 32 → Fin 21 → Nat :=
    fun a j => scale * (swarCB + witBn p a * j.val) + swarSCALE * fp a j
  have hL : Packs672
      (scale * (unpackC p * ones21 + unpackBp p * ramp21) + swarSCALE * yNeg) fl :=
    (((unpackC_packs p).mul_ones21.add (unpackBp_packs p).mul_ramp21).mul_left scale).add
      (hn.mul_left swarSCALE)
  have hR : Packs672
      (scale * (swarCB * ones672 + unpackBn p * ramp21) + swarSCALE * yPos) fr := by
    have hcb : Packs672 (swarCB * ones672) (fun _ _ => swarCB) := by
      simpa using ones672_packs.mul_left swarCB
    exact ((hcb.add (unpackBn_packs p).mul_ramp21).mul_left scale).add (hp.mul_left swarSCALE)
  have hfl_lt : ∀ a j, fl a j < 2 ^ 127 := by
    intro a j
    have hc : witC p a < 2 ^ 32 := lane32_lt _ _
    have hbp : witBp p a < 2 ^ 32 := lane32_lt _ _
    have hj : j.val ≤ 20 := by omega
    have hfn' := hfn a j
    have hs : scale ≤ 2 ^ 89 := by simpa [swarMaxScale_eq] using hscale
    dsimp [fl]
    rw [swarSCALE_eq]
    have h1 : witC p a + witBp p a * j.val ≤ 21 * 2 ^ 32 := by nlinarith
    have h2 : scale * (witC p a + witBp p a * j.val) + 2 ^ 28 * fn a j ≤
        scale * (21 * 2 ^ 32 + 24 * 2 ^ 28) := by nlinarith
    have h3 : scale * (21 * 2 ^ 32 + 24 * 2 ^ 28) ≤ 2 ^ 89 * (21 * 2 ^ 32 + 24 * 2 ^ 28) :=
      Nat.mul_le_mul_right _ hs
    have h4 : (2 ^ 89 * (21 * 2 ^ 32 + 24 * 2 ^ 28) : Nat) < 2 ^ 127 := by norm_num
    omega
  have hfr_lt : ∀ a j, fr a j < 2 ^ 127 := by
    intro a j
    have hbn : witBn p a < 2 ^ 32 := lane32_lt _ _
    have hj : j.val ≤ 20 := by omega
    have hfp' := hfp a j
    have hs : scale ≤ 2 ^ 89 := by simpa [swarMaxScale_eq] using hscale
    dsimp [fr]
    rw [swarSCALE_eq, swarCB_eq]
    have h1 : 2 ^ 31 + witBn p a * j.val ≤ 21 * 2 ^ 32 := by nlinarith
    have h2 : scale * (2 ^ 31 + witBn p a * j.val) + 2 ^ 28 * fp a j ≤
        scale * (21 * 2 ^ 32 + 24 * 2 ^ 28) := by nlinarith
    have h3 : scale * (21 * 2 ^ 32 + 24 * 2 ^ 28) ≤ 2 ^ 89 * (21 * 2 ^ 32 + 24 * 2 ^ 28) :=
      Nat.mul_le_mul_right _ hs
    have h4 : (2 ^ 89 * (21 * 2 ^ 32 + 24 * 2 ^ 28) : Nat) < 2 ^ 127 := by norm_num
    omega
  unfold checkSwarLe at hchk
  have heq := Nat.eq_of_beq_eq_true hchk
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at heq
  rw [hL.eq_range672, hR.eq_range672, mask672_eq_range, swarB_eq] at heq
  have hres := swar_le_of_land (w := 128) (by norm_num) 672
    (fun k => if hk : k < 672 then fl ⟨k % 32, by omega⟩ ⟨k / 32, by omega⟩ else 0)
    (fun k => if hk : k < 672 then fr ⟨k % 32, by omega⟩ ⟨k / 32, by omega⟩ else 0)
    (fun k hk => by simp only [hk, ↓reduceDIte]; exact hfl_lt _ _)
    (fun k hk => by simp only [hk, ↓reduceDIte]; exact hfr_lt _ _)
    heq
  intro a j
  have hk : 32 * j.val + a.val < 672 := by omega
  have h := hres (32 * j.val + a.val) hk
  have hmod : (32 * j.val + a.val) % 32 = a.val := by omega
  have hdiv : (32 * j.val + a.val) / 32 = j.val := by omega
  simpa [hk, hmod, hdiv] using h

lemma dot32_eq {v : Nat} {f : Fin 32 → Nat} (hv : Packs32 v f)
    (hf : ∀ a, f a < 2 ^ 32) (two : Bool) (opp : Fin 3) :
    dot32 v (mkWRev two opp) = ∑ a : Fin 32, f a * arcWeight two opp a := by
  have hw_lt : ∀ a : Fin 32, arcWeight two opp a < 2 ^ 31 := by
    cases two <;> fin_cases opp <;> decide
  have hwr : mkWRev two opp =
      ∑ b : Fin 32, arcWeight two opp ⟨31 - b.val, by omega⟩ * swarB ^ b.val := by
    unfold mkWRev
    rw [packHorner_eq, zero_mul, zero_add, ← Fin.sum_univ_eq_sum_range]
    rfl
  let conv : Nat → Nat := fun s =>
    ∑ a : Fin 32, ∑ b : Fin 32,
      if a.val + b.val = s then f a * arcWeight two opp ⟨31 - b.val, by omega⟩ else 0
  have hprod : v * mkWRev two opp = ∑ s ∈ Finset.range 63, conv s * swarB ^ s := by
    rw [hv, hwr, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have h1 : ∀ a : Fin 32, ∀ b : Fin 32,
        f a * swarB ^ a.val * (arcWeight two opp ⟨31 - b.val, by omega⟩ * swarB ^ b.val) =
          ∑ s ∈ Finset.range 63,
            (if a.val + b.val = s then f a * arcWeight two opp ⟨31 - b.val, by omega⟩ else 0) *
              swarB ^ s := by
      intro a b
      rw [Finset.sum_eq_single (a.val + b.val)]
      · simp [pow_add]; ring
      · intro s _ hs; simp [Ne.symm hs]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    simp_rw [h1]
    rw [show (∑ a : Fin 32, ∑ b : Fin 32, ∑ s ∈ Finset.range 63,
          (if a.val + b.val = s then f a * arcWeight two opp ⟨31 - b.val, by omega⟩ else 0) *
            swarB ^ s) =
        ∑ s ∈ Finset.range 63, ∑ a : Fin 32, ∑ b : Fin 32,
          (if a.val + b.val = s then f a * arcWeight two opp ⟨31 - b.val, by omega⟩ else 0) *
            swarB ^ s by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 32))) (t := Finset.range 63)]]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [conv, Finset.sum_mul]
  have hconv_lt : ∀ s < 63, conv s < swarB := by
    intro s _
    have hle : conv s ≤ ∑ _a : Fin 32, ∑ _b : Fin 32, (2 ^ 32 * 2 ^ 31 : Nat) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      split_ifs
      · exact Nat.mul_le_mul (hf a).le (hw_lt _).le
      · exact Nat.zero_le _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    rw [swarB_eq]
    exact lt_of_le_of_lt hle (by norm_num)
  unfold dot32
  change ((v * mkWRev two opp) >>> 3968) &&& swarBM1 = _
  rw [swarBM1_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    show (2 : Nat) ^ 3968 = swarB ^ 31 by rw [swarB_eq, ← pow_mul],
    ← swarB_eq, hprod, sum_pow_div_mod swarB_pos 63 conv hconv_lt 31, if_pos (by omega)]
  dsimp only [conv]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single ⟨31 - a.val, by omega⟩]
  · have h1 : a.val + (31 - a.val) = 31 := by omega
    have h2 : 31 - (31 - a.val) = a.val := by omega
    simp [h1, h2]
  · intro b _ hb
    have : a.val + b.val ≠ 31 := by
      intro heq; apply hb; ext; dsimp; omega
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 4. Verification of `CostData.lean` against `UL.paperCostTable` -/

/-- Natural-number numerator of `paperCostTable.F τ e m j` (for `tag = 2 * τ + e`). -/
def costEntryNat (m : Fin 12) (tag : Fin 8) (j : Fin 21) : Nat :=
  ((UL.paperCostRows.getD (m.val * 8 + tag.val) []).getD j.val 0).toNat

private def checkCostSliceAll : Bool :=
  (List.finRange 12).all fun m =>
    (List.finRange 21).all fun j =>
      let s := costSlice m.val j.val
      let expected := packHorner swarB
        (fun tag => ((UL.paperCostRows.getD (m.val * 8 + tag) []).getD j.val 0).toNat) 8 0
      Nat.beq s expected &&
      (List.finRange 8).all fun tag =>
        let z := (UL.paperCostRows.getD (m.val * 8 + tag.val) []).getD j.val 0
        decide (0 ≤ z) && decide (z ≤ 1000000000)

set_option maxHeartbeats 2000000 in
private theorem checkCostSliceAll_ok : checkCostSliceAll = true := by decide

lemma costSlice_eq (m : Fin 12) (j : Fin 21) :
    costSlice m.val j.val = ∑ tag : Fin 8, costEntryNat m tag j * swarB ^ tag.val := by
  have h := List.all_eq_true.mp checkCostSliceAll_ok m (List.mem_finRange m)
  have hj := List.all_eq_true.mp h j (List.mem_finRange j)
  simp only [Bool.and_eq_true] at hj
  have heq := Nat.eq_of_beq_eq_true hj.1
  rw [heq, packHorner_eq, zero_mul, zero_add, ← Fin.sum_univ_eq_sum_range]
  rfl

lemma costEntryNat_le (m : Fin 12) (tag : Fin 8) (j : Fin 21) :
    costEntryNat m tag j ≤ swarDataUnit := by
  have h := List.all_eq_true.mp checkCostSliceAll_ok m (List.mem_finRange m)
  have hj := List.all_eq_true.mp h j (List.mem_finRange j)
  simp only [Bool.and_eq_true] at hj
  have ht := List.all_eq_true.mp hj.2 tag (List.mem_finRange tag)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  unfold costEntryNat swarDataUnit
  omega

lemma paperCostTable_F_eq (τ : Fin 4) (e : Fin 2) (m : Fin 12) (j : Fin 21) :
    UL.paperCostTable.F τ e m j =
      (costEntryNat m ⟨τ.val * 2 + e.val, by omega⟩ j : ℝ) / (swarDataUnit : ℝ) := by
  let tag : Fin 8 := ⟨τ.val * 2 + e.val, by omega⟩
  have h := List.all_eq_true.mp checkCostSliceAll_ok m (List.mem_finRange m)
  have hj := List.all_eq_true.mp h j (List.mem_finRange j)
  simp only [Bool.and_eq_true] at hj
  have ht := List.all_eq_true.mp hj.2 tag (List.mem_finRange tag)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  have hz : ((costEntryNat m tag j : ℕ) : ℤ) =
      (UL.paperCostRows.getD (m.val * 8 + τ.val * 2 + e.val) []).getD j.val 0 := by
    unfold costEntryNat
    rw [Int.toNat_of_nonneg ht.1]
    congr 2; dsimp [tag]; omega
  simp only [UL.paperCostTable, UL.paperEntry, UL.paperCostDenom, swarDataUnit,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  rw [← hz]
  push_cast
  norm_num
  rfl

lemma knot1000_eq (m : Fin 12) :
    UL.exposureKnot m = (knot1000 m.val : ℝ) / 1000 := by
  fin_cases m <;> norm_num [UL.exposureKnot, UL.exposureKnotsQ, knot1000]

lemma knot1000_lt (m : Fin 11) : knot1000 m.val < knot1000 (m.val + 1) := by
  fin_cases m <;> decide

lemma baseNum_eq (m : Fin 12) :
    UL.paperCostTable.a m = (baseNum m.val : ℝ) / (swarDataUnit : ℝ) := by
  have hz : ∀ m : Fin 12, (baseNum m.val : ℤ) = UL.paperBaselineNums.getD m.val 0 := by
    decide
  simp only [UL.paperCostTable, UL.paperBaseline, UL.paperCostDenom, swarDataUnit,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, ← hz m]
  push_cast
  norm_num

/-! ### 5. Soundness of `costFull`, `costEven`, `costOdd`, `costAllSlice` -/

lemma sum_fin32_eq_pos_tag (g : Fin 32 → Nat) :
    ∑ a : Fin 32, g a =
      ∑ pos : Fin 4, ∑ tag : Fin 8, g ⟨pos.val * 8 + tag.val, by omega⟩ := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_
  congr 1; ext; simp only [finProdFinEquiv, Equiv.coe_fn_mk]; ring

lemma sum_fin8_eq_tau_bit (g : Fin 8 → Nat) :
    ∑ tag : Fin 8, g tag =
      ∑ τ : Fin 4, ∑ e : Fin 2, g ⟨τ.val * 2 + e.val, by omega⟩ := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_
  congr 1; ext; simp only [finProdFinEquiv, Equiv.coe_fn_mk]; ring

lemma mkCostCol_eq (m : Fin 12) :
    mkCostCol m.val =
      ∑ j : Fin 21, ∑ tag : Fin 8, costEntryNat m tag j * swarB ^ (32 * j.val + tag.val) := by
  unfold mkCostCol
  rw [packHorner_eq, zero_mul, zero_add, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [costSlice_eq m j, Finset.sum_mul]
  refine Finset.sum_congr rfl fun tag _ => ?_
  rw [swarB32_eq, ← pow_mul, pow_add]; ring

lemma costFull_eq_mk (m : Fin 12) : costFull m.val = mkCostCol m.val * rep4 := by
  fin_cases m <;> rfl

lemma costEven_eq_mk (m : Fin 12) : costEven m.val = Nat.land (mkCostCol m.val) maskEven := by
  fin_cases m <;> rfl

lemma costOdd_eq_mk (m : Fin 12) :
    costOdd m.val = Nat.land (Nat.shiftRight (mkCostCol m.val) 128) maskEven := by
  fin_cases m <;> rfl

lemma costAllSlice_eq_mk (j : Fin 21) : costAllSlice j.val = mkCostAllSlice j.val := by
  fin_cases j <;> rfl

lemma costFull_packs (m : Fin 12) :
    Packs672 (costFull m.val) (fun a j => costEntryNat m (arcTag a) j) := by
  unfold Packs672
  rw [costFull_eq_mk, mkCostCol_eq]
  have hr4 : rep4 = ∑ pos : Fin 4, swarB ^ (8 * pos.val) := by
    unfold rep4
    rw [repNat_eq, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun pos _ => by rw [one_mul, swarB8_eq, ← pow_mul]
  rw [hr4, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_fin32_eq_pos_tag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pos _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun tag _ => ?_
  dsimp only
  have htag : arcTag ⟨pos.val * 8 + tag.val, by omega⟩ = tag := by
    ext; simp [arcTag]
  rw [htag, show 32 * j.val + (pos.val * 8 + tag.val) = (32 * j.val + tag.val) + 8 * pos.val by omega,
    pow_add]
  ring

private lemma mkCostCol_packs (m : Fin 12) :
    Packs672 (mkCostCol m.val)
      (fun a j => if a.val < 8 then costEntryNat m (arcTag a) j else 0) := by
  unfold Packs672
  rw [mkCostCol_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  symm
  rw [sum_fin32_eq_pos_tag, Finset.sum_eq_single 0]
  · refine Finset.sum_congr rfl fun tag _ => ?_
    have hlt : 0 * 8 + tag.val < 8 := by omega
    have htag : arcTag ⟨0 * 8 + tag.val, by omega⟩ = tag := by
      ext; dsimp [arcTag]; omega
    dsimp only [Fin.val_zero]
    rw [if_pos hlt, htag]
    simp only [zero_mul, zero_add]
  · intro pos _ hpos
    refine Finset.sum_eq_zero fun tag _ => ?_
    have : ¬ (pos.val * 8 + tag.val < 8) := by
      have : 0 < pos.val := Nat.pos_of_ne_zero (fun h => hpos (Fin.ext h))
      omega
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma maskEven_packs :
    Packs672 maskEven (fun a _ => if a.val < 8 ∧ a.val % 2 = 0 then swarBM1 else 0) := by
  have h32 : Packs32 (repNat swarBM1 (swarB * swarB) 4)
      (fun a => if a.val < 8 ∧ a.val % 2 = 0 then swarBM1 else 0) := by
    unfold Packs32
    rw [repNat_eq, ← Fin.sum_univ_eq_sum_range]
    symm
    rw [sum_fin32_eq_pos_tag, Finset.sum_eq_single 0]
    · rw [sum_fin8_eq_tau_bit]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Fin.sum_univ_two]
      have h0 : 0 * 8 + (τ.val * 2 + 0) < 8 ∧ (0 * 8 + (τ.val * 2 + 0)) % 2 = 0 := by omega
      have h1 : ¬ (0 * 8 + (τ.val * 2 + 1) < 8 ∧ (0 * 8 + (τ.val * 2 + 1)) % 2 = 0) := by omega
      dsimp only [Fin.val_zero, Fin.val_one]
      rw [if_pos h0, if_neg h1, ← sq, ← pow_mul]
      simp only [zero_mul, zero_add, add_zero]
      rw [show τ.val * 2 = 2 * τ.val by omega]
    · intro pos _ hpos
      refine Finset.sum_eq_zero fun tag _ => ?_
      have : ¬ (pos.val * 8 + tag.val < 8) := by
        have : 0 < pos.val := Nat.pos_of_ne_zero (fun h => hpos (Fin.ext h))
        omega
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact h32.mul_ones21

private lemma packsEven_of_packs672 {v : Nat} (f : Fin 4 → Fin 21 → Nat)
    (h : Packs672 v (fun a j => if a.val < 8 ∧ a.val % 2 = 0 then f (arcTau a) j else 0)) :
    PacksEven v f := by
  unfold PacksEven
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_fin32_eq_pos_tag, Finset.sum_eq_single 0]
  · rw [sum_fin8_eq_tau_bit]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Fin.sum_univ_two]
    have h0 : 0 * 8 + (τ.val * 2 + 0) < 8 ∧ (0 * 8 + (τ.val * 2 + 0)) % 2 = 0 := by omega
    have h1 : ¬ (0 * 8 + (τ.val * 2 + 1) < 8 ∧ (0 * 8 + (τ.val * 2 + 1)) % 2 = 0) := by omega
    have htau : arcTau ⟨0 * 8 + (τ.val * 2 + 0), by omega⟩ = τ := by ext; simp [arcTau]; omega
    dsimp only [Fin.val_zero, Fin.val_one]
    rw [if_pos h0, if_neg h1, htau]
    simp only [zero_mul, zero_add, add_zero]
    rw [show τ.val * 2 = 2 * τ.val by omega]
  · intro pos _ hpos
    refine Finset.sum_eq_zero fun tag _ => ?_
    have : ¬ (pos.val * 8 + tag.val < 8) := by
      have : 0 < pos.val := Nat.pos_of_ne_zero (fun h => hpos (Fin.ext h))
      omega
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma costEntryNat_lt_B (m : Fin 12) (tag : Fin 8) (j : Fin 21) :
    costEntryNat m tag j < swarB := by
  have := costEntryNat_le m tag j
  rw [swarB_eq]; unfold swarDataUnit at this; omega

lemma costEven_packs (m : Fin 12) :
    PacksEven (costEven m.val) (fun τ j => costEntryNat m ⟨τ.val * 2, by omega⟩ j) := by
  apply packsEven_of_packs672
  unfold Packs672
  rw [costEven_eq_mk, (mkCostCol_packs m).eq_range672, maskEven_packs.eq_range672, swarB_eq]
  rw [land_sum_two_pow (by norm_num) 672 _ _
    (fun k hk => by
      simp only [hk, ↓reduceDIte]; split_ifs
      · simpa [swarB_eq] using costEntryNat_lt_B m _ _
      · positivity)
    (fun k hk => by
      simp only [hk, ↓reduceDIte]; split_ifs
      · rw [swarBM1_eq]; norm_num
      · positivity)]
  rw [← sum_fin21_fin32_eq_range672]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  have hk : 32 * j.val + a.val < 672 := by omega
  have hmod : (32 * j.val + a.val) % 32 = a.val := by omega
  have hdiv : (32 * j.val + a.val) / 32 = j.val := by omega
  simp only [hk, ↓reduceDIte, hmod, hdiv, Fin.eta]
  by_cases ha : a.val < 8 ∧ a.val % 2 = 0
  · simp only [ha.1, ha, and_self, ↓reduceIte, swarBM1_eq]
    change (costEntryNat m (arcTag a) j &&& (2 ^ 128 - 1)) * _ = _
    rw [Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by simpa [swarB_eq] using costEntryNat_lt_B m (arcTag a) j)]
    have htag : arcTag a = ⟨(arcTau a).val * 2, by omega⟩ := by
      ext; simp [arcTag, arcTau]; omega
    rw [htag]
  · simp only [ha, ↓reduceIte]
    change (_ &&& 0) * _ = 0 * _
    simp

lemma costOdd_packs (m : Fin 12) :
    PacksEven (costOdd m.val) (fun τ j => costEntryNat m ⟨τ.val * 2 + 1, by omega⟩ j) := by
  apply packsEven_of_packs672
  unfold Packs672
  let fc : Nat → Nat := fun k =>
    if hk : k < 672 then
      if h8 : k % 32 < 8 then costEntryNat m ⟨k % 32, h8⟩ ⟨k / 32, by omega⟩ else 0
    else 0
  have hcol : mkCostCol m.val = ∑ k ∈ Finset.range 673, fc k * (2 ^ 128) ^ k := by
    rw [(mkCostCol_packs m).eq_range672, swarB_eq]
    conv_rhs => rw [show (673 : Nat) = 672 + 1 from rfl, Finset.sum_range_succ]
    have h672 : fc 672 = 0 := by simp [fc]
    rw [h672, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    simp only [fc, hk', ↓reduceDIte]
    by_cases h8 : k % 32 < 8
    · simp only [h8, ↓reduceIte, ↓reduceDIte]
      have htag : arcTag ⟨k % 32, by omega⟩ = ⟨k % 32, h8⟩ := by ext; simp [arcTag]; omega
      rw [htag]
    · simp [h8]
  have hfc_lt : ∀ k < 673, fc k < 2 ^ 128 := fun k _ => by
    dsimp [fc]; split_ifs
    · simpa [swarB_eq] using costEntryNat_lt_B m _ _
    · positivity
    · positivity
  have hsh : Nat.shiftRight (mkCostCol m.val) 128 =
      ∑ k ∈ Finset.range 672, fc (k + 1) * (2 ^ 128) ^ k := by
    rw [hcol]; exact shiftRight_sum_two_pow (by norm_num) 672 fc hfc_lt
  rw [costOdd_eq_mk, hsh, maskEven_packs.eq_range672, swarB_eq]
  rw [land_sum_two_pow (by norm_num) 672 _ _
    (fun k hk => hfc_lt (k + 1) (by omega))
    (fun k hk => by
      simp only [hk, ↓reduceDIte]; split_ifs
      · rw [swarBM1_eq]; norm_num
      · positivity)]
  rw [← sum_fin21_fin32_eq_range672]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  have hk : 32 * j.val + a.val < 672 := by omega
  have hmod : (32 * j.val + a.val) % 32 = a.val := by omega
  simp only [hk, ↓reduceDIte, hmod]
  by_cases ha : a.val < 8 ∧ a.val % 2 = 0
  · simp only [ha, and_self, ↓reduceIte, swarBM1_eq]
    have hk1 : 32 * j.val + a.val + 1 < 672 := by omega
    have hmod1 : (32 * j.val + a.val + 1) % 32 = a.val + 1 := by omega
    have hdiv1 : (32 * j.val + a.val + 1) / 32 = j.val := by omega
    have ha1 : a.val + 1 < 8 := by omega
    have hfc1 : fc (32 * j.val + a.val + 1) =
        costEntryNat m ⟨(arcTau a).val * 2 + 1, by omega⟩ j := by
      simp only [fc, hk1, ↓reduceDIte, hmod1, ha1, hdiv1, Fin.eta]
      have hteq : (⟨a.val + 1, ha1⟩ : Fin 8) = ⟨(arcTau a).val * 2 + 1, by omega⟩ := by
        ext; simp [arcTau]; omega
      rw [hteq]
    rw [hfc1]
    change (costEntryNat m ⟨(arcTau a).val * 2 + 1, by omega⟩ j &&& (2 ^ 128 - 1)) * _ = _
    rw [Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by simpa [swarB_eq] using costEntryNat_lt_B m ⟨(arcTau a).val * 2 + 1, by omega⟩ j)]
  · simp only [ha, ↓reduceIte]
    change (_ &&& 0) * _ = 0 * _
    simp

/-! ### 6. Soundness of `postAll`, `extractKnot`, `gainVec`, `mkTiltTx`, `mkTiltTy` -/

def blendNat (m : Fin 12) (tag : Fin 8) (mass idx : Nat) : Nat :=
  if mass = 0 then 0
  else
    let k := idx / mass
    let r := idx % mass
    (mass - r) * (if hk : k < 21 then costEntryNat m tag ⟨k, hk⟩ else 0) +
      (if r = 0 then 0 else r * (if hk1 : k + 1 < 21 then costEntryNat m tag ⟨k + 1, hk1⟩ else 0))

lemma blendNat_le (m : Fin 12) (tag : Fin 8) (mass idx : Nat) :
    blendNat m tag mass idx ≤ mass * swarDataUnit := by
  unfold blendNat
  by_cases hm : mass = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    have h1 : (if hk : idx / mass < 21 then costEntryNat m tag ⟨idx / mass, hk⟩ else 0) ≤
        swarDataUnit := by split_ifs; exact costEntryNat_le _ _ _; exact Nat.zero_le _
    by_cases hr : idx % mass = 0
    · simp only [hr, ↓reduceIte, Nat.sub_zero, add_zero]
      exact Nat.mul_le_mul_left _ h1
    · simp only [hr, ↓reduceIte]
      have h2 : (if hk : idx / mass + 1 < 21 then costEntryNat m tag ⟨idx / mass + 1, hk⟩ else 0) ≤
          swarDataUnit := by split_ifs; exact costEntryNat_le _ _ _; exact Nat.zero_le _
      have hrm : idx % mass < mass := Nat.mod_lt _ (Nat.pos_of_ne_zero hm)
      calc (mass - idx % mass) * _ + (idx % mass) * _
          ≤ (mass - idx % mass) * swarDataUnit + (idx % mass) * swarDataUnit :=
            Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
        _ = mass * swarDataUnit := by rw [← add_mul, Nat.sub_add_cancel hrm.le]

lemma costAllSlice_eq_sum (k : Fin 21) :
    costAllSlice k.val =
      ∑ m : Fin 12, (∑ tag : Fin 8, costEntryNat m tag k * swarB ^ tag.val) *
        swarB672 ^ m.val := by
  rw [costAllSlice_eq_mk, mkCostAllSlice, packHorner_eq, zero_mul, zero_add,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ => by rw [costSlice_eq m k]

lemma blendAll_eq (mass idx : Nat) (hidx : idx ≤ 20 * mass) :
    blendAll mass idx =
      ∑ m : Fin 12, (∑ tag : Fin 8, blendNat m tag mass idx * swarB ^ tag.val) *
        swarB672 ^ m.val := by
  unfold blendAll
  cases hm : Nat.beq mass 0
  · have hm0 : mass ≠ 0 := fun h => by simp [h] at hm
    have hmpos : 0 < mass := Nat.pos_of_ne_zero hm0
    have hk21 : idx / mass < 21 := by
      rw [Nat.div_lt_iff_lt_mul hmpos]; omega
    simp only [cond_false, nat_div_eq, nat_mod_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
    cases hr : Nat.beq (idx % mass) 0
    · have hr0 : idx % mass ≠ 0 := fun h => by simp [h] at hr
      have hk20 : idx / mass + 1 < 21 := by
        have hdm := Nat.div_add_mod idx mass
        have : idx / mass < 20 := by
          by_contra hge
          push_neg at hge
          have : 20 * mass ≤ mass * (idx / mass) := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ hge
          omega
        omega
      simp only [cond_false]
      rw [show costAllSlice (idx / mass) = costAllSlice (⟨idx / mass, hk21⟩ : Fin 21).val from rfl,
        show costAllSlice (idx / mass + 1) = costAllSlice (⟨idx / mass + 1, hk20⟩ : Fin 21).val from rfl,
        costAllSlice_eq_sum, costAllSlice_eq_sum,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← add_mul, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun tag _ => ?_
      simp only [blendNat, hm0, ↓reduceIte, hk21, ↓reduceDIte, hr0, hk20]
      ring
    · have hr0 : idx % mass = 0 := Nat.eq_of_beq_eq_true hr
      simp only [cond_true]
      rw [show costAllSlice (idx / mass) = costAllSlice (⟨idx / mass, hk21⟩ : Fin 21).val from rfl,
        costAllSlice_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun tag _ => ?_
      simp only [blendNat, hm0, ↓reduceIte, hk21, ↓reduceDIte, hr0, Nat.sub_zero, add_zero]
      ring
  · have hm0 : mass = 0 := Nat.eq_of_beq_eq_true hm
    simp [hm0, blendNat]

def postEntryNat (mark : Bool) (D T x : Nat) (m : Fin 12) (tag : Fin 8) (j : Fin 21) : Nat :=
  let rj := 20 - j.val
  let g := min (T * j.val) (x * rj)
  let lf := x * j.val + g
  let dmx := D - x
  let rt := if mark then dmx * j.val + T * rj else dmx * j.val - g
  blendNat m tag x lf + blendNat m tag dmx rt

lemma postEntryNat_le (mark : Bool) (D T x : Nat) (hx : x ≤ D)
    (m : Fin 12) (tag : Fin 8) (j : Fin 21) :
    postEntryNat mark D T x m tag j ≤ D * swarDataUnit := by
  unfold postEntryNat
  dsimp only
  calc blendNat m tag x _ + blendNat m tag (D - x) _
      ≤ x * swarDataUnit + (D - x) * swarDataUnit :=
        Nat.add_le_add (blendNat_le _ _ _ _) (blendNat_le _ _ _ _)
    _ = D * swarDataUnit := by rw [← add_mul, Nat.add_sub_cancel' hx]

def posMassNatFn (two : Bool) (D T : Nat) : Fin 4 → Nat
  | 0 => 0
  | 1 => D - T
  | 2 => if two then 33 * (D / 50) else 0
  | 3 => if two then D - T - 33 * (D / 50) else 0

lemma posMassNatFn_le (two : Bool) (D T : Nat) (hD50 : D % 50 = 0)
    (hT : T ≤ if two then 17 * (D / 50) else D) (pos : Fin 4) :
    posMassNatFn two D T pos ≤ D - T := by
  cases two <;> fin_cases pos <;> simp [posMassNatFn] at hT ⊢ <;> omega

lemma postPosJ_eq (mark : Bool) (D T x : Nat) (hT : T ≤ D) (hx : x ≤ D - T) (j : Fin 21) :
    postPosJ mark D T x j.val =
      ∑ m : Fin 12, (∑ tag : Fin 8, postEntryNat mark D T x m tag j * swarB ^ tag.val) *
        swarB672 ^ m.val := by
  have hj : j.val ≤ 20 := by omega
  set rj := 20 - j.val
  set g := min (T * j.val) (x * rj)
  have hcond : cond (Nat.ble (T * j.val) (x * rj)) (T * j.val) (x * rj) = g :=
    cond_ble_min _ _
  have hlf : x * j.val + g ≤ 20 * x := by
    have : g ≤ x * rj := Nat.min_le_right _ _
    have : x * j.val + x * rj = 20 * x := by
      rw [← mul_add, show j.val + rj = 20 by omega, mul_comm]
    omega
  have hrt : (if mark then (D - x) * j.val + T * rj else (D - x) * j.val - g) ≤ 20 * (D - x) := by
    cases mark
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have : (D - x) * j.val ≤ (D - x) * 20 := Nat.mul_le_mul_left _ hj
      omega
    · simp only [↓reduceIte]
      have hTdx : T ≤ D - x := by omega
      have : T * rj ≤ (D - x) * rj := Nat.mul_le_mul_right _ hTdx
      have : (D - x) * j.val + (D - x) * rj = 20 * (D - x) := by
        rw [← mul_add, show j.val + rj = 20 by omega, mul_comm]
      omega
  unfold postPosJ
  simp only [Nat.sub_eq, Nat.mul_eq, Nat.add_eq]
  rw [hcond, show cond mark ((D - x) * j.val + T * rj) ((D - x) * j.val - g) =
      if mark then (D - x) * j.val + T * rj else (D - x) * j.val - g by cases mark <;> rfl]
  rw [blendAll_eq x _ hlf, blendAll_eq (D - x) _ hrt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← add_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun tag _ => ?_
  simp only [postEntryNat, rj, g, add_mul]

lemma extractKnot_postAll_packs (two mark : Bool) (D T : Nat)
    (hD50 : D % 50 = 0) (hT : T ≤ if two then 17 * (D / 50) else D)
    (hDB : D * swarDataUnit < swarB) (m : Fin 12) :
    let x := posMassNatFn two D T
    Packs672 (extractKnot (postAll two mark D T (x 0) (x 1) (x 2) (x 3)) m.val)
      (fun a j => postEntryNat mark D T (x (arcPos a)) m (arcTag a) j) := by
  intro x
  have hTD : T ≤ D := by cases two <;> simp at hT <;> omega
  have hx : ∀ pos : Fin 4, x pos ≤ D - T := posMassNatFn_le two D T hD50 hT
  have hpostJ : ∀ j : Fin 21,
      postJ two mark D T (x 0) (x 1) (x 2) (x 3) j.val =
        ∑ m' : Fin 12,
          (∑ a : Fin 32, postEntryNat mark D T (x (arcPos a)) m' (arcTag a) j * swarB ^ a.val) *
            swarB672 ^ m'.val := by
    intro j
    have hp : postJ two mark D T (x 0) (x 1) (x 2) (x 3) j.val =
        ∑ pos : Fin 4, postPosJ mark D T (x pos) j.val * swarB ^ (8 * pos.val) := by
      unfold postJ
      have hsh1 : ∀ z, Nat.shiftLeft z 1024 = z * swarB ^ 8 := fun z => by
        rw [nat_shiftLeft_eq, swarB_eq, ← pow_mul]
      have hsh2 : ∀ z, Nat.shiftLeft z 2048 = z * swarB ^ 16 := fun z => by
        rw [nat_shiftLeft_eq, swarB_eq, ← pow_mul]
      have hsh3 : ∀ z, Nat.shiftLeft z 3072 = z * swarB ^ 24 := fun z => by
        rw [nat_shiftLeft_eq, swarB_eq, ← pow_mul]
      rw [Fin.sum_univ_four]
      cases two
      · have hx2 : x 2 = x 0 := rfl
        have hx3 : x 3 = x 0 := rfl
        simp only [cond_false, Nat.add_eq, hsh1, hsh2, hsh3, hx2, hx3,
          Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, mul_zero, pow_zero, mul_one]
        norm_num; ring
      · simp only [cond_true, Nat.add_eq, hsh1, hsh2, hsh3,
          Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, mul_zero, pow_zero, mul_one]
        norm_num; ring
    rw [hp]
    simp_rw [fun pos => postPosJ_eq mark D T (x pos) hTD (hx pos) j, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [sum_fin32_eq_pos_tag]
    refine Finset.sum_congr rfl fun pos _ => ?_
    refine Finset.sum_congr rfl fun tag _ => ?_
    dsimp only
    have hpos : arcPos ⟨pos.val * 8 + tag.val, by omega⟩ = pos := by ext; simp [arcPos]; omega
    have htag : arcTag ⟨pos.val * 8 + tag.val, by omega⟩ = tag := by ext; simp [arcTag]
    rw [hpos, htag, show pos.val * 8 + tag.val = tag.val + 8 * pos.val by omega, pow_add]
    ring
  let blk : Nat → Nat := fun k =>
    if hk : k < 12 then
      ∑ j : Fin 21, ∑ a : Fin 32,
        postEntryNat mark D T (x (arcPos a)) ⟨k, hk⟩ (arcTag a) j * swarB ^ (32 * j.val + a.val)
    else 0
  have hpa : postAll two mark D T (x 0) (x 1) (x 2) (x 3) =
      ∑ k ∈ Finset.range 12, blk k * swarB672 ^ k := by
    unfold postAll
    rw [pack21Shift_eq, zero_mul, zero_add, ← Fin.sum_univ_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range (n := 12)]
    simp_rw [hpostJ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => ?_
    simp only [blk, m'.isLt, ↓reduceDIte, Fin.eta, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [swarB32_eq, ← pow_mul, pow_add]; ring
  have hblk_lt : ∀ k < 12, blk k < swarB672 := by
    intro k hk
    rw [swarB672_eq]
    have hpk : Packs672 (blk k)
        (fun a j => postEntryNat mark D T (x (arcPos a)) ⟨k, hk⟩ (arcTag a) j) := by
      simp [Packs672, blk, hk]
    refine hpk.lt_B672 fun a j => ?_
    exact lt_of_le_of_lt (postEntryNat_le mark D T _ (le_trans (hx _) (Nat.sub_le _ _)) _ _ _) hDB
  unfold Packs672 extractKnot
  change ((postAll _ _ _ _ _ _ _ _) >>> (m.val * 86016)) &&& swarM672All = _
  rw [swarM672All_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    show (2 : Nat) ^ (m.val * 86016) = swarB672 ^ m.val by
      rw [swarB672_eq, swarB_eq, ← pow_mul, ← pow_mul]; ring_nf,
    show (2 : Nat) ^ 86016 = swarB672 by rw [swarB672_eq, swarB_eq, ← pow_mul],
    hpa, sum_pow_div_mod (by rw [swarB672_eq]; exact pow_pos swarB_pos _) 12 blk hblk_lt m.val,
    if_pos m.isLt]
  simp [blk, m.isLt]

lemma gainVec_packs (T : Nat) (x : Fin 4 → Nat) :
    Packs672 (gainVec T (x 0) (x 1) (x 2) (x 3))
      (fun a j => gainNat T (x (arcPos a)) j.val) := by
  unfold Packs672 gainVec
  rw [pack21Shift_eq, zero_mul, zero_add, ← Fin.sum_univ_eq_sum_range]
  have ho8 : ones8 = ∑ tag : Fin 8, swarB ^ tag.val := by
    unfold ones8; rw [repNat_eq, ← Fin.sum_univ_eq_sum_range]; simp
  refine Finset.sum_congr rfl fun j _ => ?_
  have hgj : gainJ T (x 0) (x 1) (x 2) (x 3) j.val =
      ones8 * ∑ pos : Fin 4, gainNat T (x pos) j.val * swarB ^ (8 * pos.val) := by
    unfold gainJ
    have hsh1 : ∀ z, Nat.shiftLeft z 1024 = z * swarB ^ 8 := fun z => by
      rw [nat_shiftLeft_eq, swarB_eq, ← pow_mul]
    have hsh2 : ∀ z, Nat.shiftLeft z 2048 = z * swarB ^ 16 := fun z => by
      rw [nat_shiftLeft_eq, swarB_eq, ← pow_mul]
    have hsh3 : ∀ z, Nat.shiftLeft z 3072 = z * swarB ^ 24 := fun z => by
      rw [nat_shiftLeft_eq, swarB_eq, ← pow_mul]
    rw [Fin.sum_univ_four]
    simp only [Nat.mul_eq, Nat.add_eq, hsh1, hsh2, hsh3,
      Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, pow_zero, mul_one]
    congr 1
    change _ = _ + _ + _ + gainNat T (x 3) j.val * swarB ^ 24
    ring
  rw [hgj, ho8, Finset.mul_sum, Finset.sum_mul, sum_fin32_eq_pos_tag]
  refine Finset.sum_congr rfl fun pos _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun tag _ => ?_
  dsimp only
  have hpos : arcPos ⟨pos.val * 8 + tag.val, by omega⟩ = pos := by ext; simp [arcPos]; omega
  rw [hpos, swarB32_eq, ← pow_mul,
    show 32 * j.val + (pos.val * 8 + tag.val) = tag.val + 8 * pos.val + 32 * j.val by omega,
    pow_add, pow_add]
  ring

lemma gainNat_eq (T x j : Nat) :
    gainNat T x j = T * (20 - j) + min (T * j) (x * (20 - j)) := by
  unfold gainNat
  simp only [Nat.sub_eq, Nat.mul_eq, Nat.add_eq, cond_ble_min]

lemma gainNat_le (D T x : Nat) (hT : T ≤ D) (j : Fin 21) :
    gainNat T x j.val ≤ 20 * D := by
  rw [gainNat_eq]
  have h1 : min (T * j.val) (x * (20 - j.val)) ≤ T * j.val := Nat.min_le_left _ _
  have h2 : T * (20 - j.val) + T * j.val = 20 * T := by
    rw [← mul_add, show 20 - j.val + j.val = 20 by omega, mul_comm]
  omega

lemma tilt_mul_packs {v0 v1 : Nat} {f0 f1 : Fin 4 → Fin 21 → Nat}
    (hv0 : PacksEven v0 f0) (hv1 : PacksEven v1 f1)
    (D T : Nat) (x : Fin 4 → Nat) :
    Packs672 (v1 * mkTiltTx T (x 0) (x 1) (x 2) (x 3) +
              v0 * mkTiltTy D T (x 0) (x 1) (x 2) (x 3))
      (fun a j =>
        if (arcBit a).val = 0 then 13200 * T * x (arcPos a) * f1 (arcTau a) j
        else 13200 * T * (D - T - x (arcPos a)) * f0 (arcTau a) j) := by
  have hsh1 : ∀ z, Nat.shiftLeft z 1024 = z * swarB ^ 8 := fun z => by
    rw [nat_shiftLeft_eq, swarB_eq, ← pow_mul]
  have hsh2 : ∀ z, Nat.shiftLeft z 2048 = z * swarB ^ 16 := fun z => by
    rw [nat_shiftLeft_eq, swarB_eq, ← pow_mul]
  have hsh3 : ∀ z, Nat.shiftLeft z 3072 = z * swarB ^ 24 := fun z => by
    rw [nat_shiftLeft_eq, swarB_eq, ← pow_mul]
  have htx : mkTiltTx T (x 0) (x 1) (x 2) (x 3) =
      ∑ pos : Fin 4, (13200 * T * x pos) * swarB ^ (8 * pos.val) := by
    unfold mkTiltTx
    rw [Fin.sum_univ_four]
    simp only [Nat.mul_eq, Nat.add_eq, hsh1, hsh2, hsh3,
      Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, pow_zero, mul_one]
    norm_num; ring
  have hty : mkTiltTy D T (x 0) (x 1) (x 2) (x 3) =
      ∑ pos : Fin 4, (13200 * T * (D - T - x pos)) * swarB ^ (8 * pos.val + 1) := by
    unfold mkTiltTy
    dsimp only
    rw [nat_shiftLeft_eq, ← swarB_eq, Fin.sum_univ_four]
    simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq, hsh1, hsh2, hsh3,
      Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, pow_zero, mul_one, pow_succ]
    norm_num; ring
  unfold Packs672
  rw [hv1, hv0, htx, hty, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, sum_fin32_eq_pos_tag]
  simp_rw [sum_fin8_eq_tau_bit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun pos _ => ?_
  rw [Fin.sum_univ_two]
  have hp0 : arcPos ⟨pos.val * 8 + (τ.val * 2 + 0), by omega⟩ = pos := by ext; simp [arcPos]; omega
  have hp1 : arcPos ⟨pos.val * 8 + (τ.val * 2 + 1), by omega⟩ = pos := by ext; simp [arcPos]; omega
  have ht0 : arcTau ⟨pos.val * 8 + (τ.val * 2 + 0), by omega⟩ = τ := by ext; simp [arcTau]; omega
  have ht1 : arcTau ⟨pos.val * 8 + (τ.val * 2 + 1), by omega⟩ = τ := by ext; simp [arcTau]; omega
  have hb0 : (arcBit ⟨pos.val * 8 + (τ.val * 2 + 0), by omega⟩).val = 0 := by simp [arcBit]; omega
  have hb1 : (arcBit ⟨pos.val * 8 + (τ.val * 2 + 1), by omega⟩).val = 1 := by simp [arcBit]; omega
  simp only [Fin.val_zero, Fin.val_one, hp0, hp1, ht0, ht1, hb0, hb1, ↓reduceIte,
    one_ne_zero]
  have he0 : 32 * j.val + (pos.val * 8 + (τ.val * 2 + 0)) =
      (32 * j.val + 2 * τ.val) + 8 * pos.val := by omega
  have he1 : 32 * j.val + (pos.val * 8 + (τ.val * 2 + 1)) =
      (32 * j.val + 2 * τ.val) + (8 * pos.val + 1) := by omega
  rw [he0, he1, pow_add, pow_add]
  ring

end UL.Proof_clm_e2
