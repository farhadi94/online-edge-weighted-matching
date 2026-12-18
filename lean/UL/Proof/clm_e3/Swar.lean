import Mathlib
import UL.Proof.clm_e3.Checker
set_option autoImplicit false

namespace UL.Proof_clm_e3

def LanesLt (L B x : Nat) : Prop :=
  x < 2 ^ (128 * L) ∧ ∀ r < L, lane x r < B

def repLane : Nat → Nat → Nat
  | 0, _ => 0
  | L + 1, v => v + 2 ^ 128 * repLane L v

private lemma eq_of_nat_beq {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma land_le_left (a b : Nat) : Nat.land a b ≤ a := Nat.and_le_left
private lemma land_le_right (a b : Nat) : Nat.land a b ≤ b := Nat.and_le_right
private lemma land_zero (a : Nat) : Nat.land a 0 = 0 := Nat.and_zero a
private lemma land_two_pow_sub_one (a k : Nat) : Nat.land a (2 ^ k - 1) = a % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod a k
private lemma shiftRight_div (a k : Nat) : Nat.shiftRight a k = a / 2 ^ k :=
  Nat.shiftRight_eq_div_pow a k
private lemma testBit_land (a b i : Nat) :
    (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_and a b i

private lemma shiftLeft_one_eq_pow (k : Nat) : Nat.shiftLeft (nat_lit 1) k = 2 ^ k := by
  change (1 <<< k) = 2 ^ k
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private lemma sub_one_shiftLeft (k : Nat) :
    Nat.sub (Nat.shiftLeft (nat_lit 1) k) (nat_lit 1) = 2 ^ k - 1 := by
  rw [shiftLeft_one_eq_pow]
  rfl

private lemma eq_pow_sub_one_of_beq {x k n : Nat} (hk : k = n)
    (h : Nat.beq x (Nat.sub (Nat.shiftLeft (nat_lit 1) n) (nat_lit 1)) = true) :
    x = 2 ^ k - 1 := by
  rw [hk, ← sub_one_shiftLeft]
  exact eq_of_nat_beq h

private lemma lane_mask_eq : LANE_MASK = 2 ^ 128 - 1 :=
  eq_pow_sub_one_of_beq (n := nat_lit 128) rfl (Eq.refl true)

private lemma mask8_eq : MASK8 = 2 ^ (128 * 8) - 1 :=
  eq_pow_sub_one_of_beq (n := nat_lit 1024) rfl (Eq.refl true)

private lemma mask112_eq : MASK112 = 2 ^ (128 * 112) - 1 :=
  eq_pow_sub_one_of_beq (n := nat_lit 14336) rfl (Eq.refl true)

private lemma off_eq : OFF = 2 ^ 37 := by
  rw [show (37 : Nat) = nat_lit 37 from rfl, ← shiftLeft_one_eq_pow]
  exact eq_of_nat_beq (Eq.refl true)

private lemma pow128_pos : 0 < 2 ^ 128 := Nat.two_pow_pos 128

private lemma pow128_succ (L : Nat) : 2 ^ (128 * (L + 1)) = 2 ^ 128 * 2 ^ (128 * L) := by
  rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]

lemma lane_eq_div_mod (x r : Nat) : lane x r = (x / 2 ^ (128 * r)) % 2 ^ 128 := by
  unfold lane
  rw [nat_mul_eq, show (nat_lit 128 : Nat) = 128 from rfl,
    shiftRight_div, lane_mask_eq, land_two_pow_sub_one]

private lemma lane_zero_idx (x : Nat) : lane x 0 = x % 2 ^ 128 := by
  rw [lane_eq_div_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one]

private lemma lane_succ_idx (x r : Nat) : lane x (r + 1) = lane (x / 2 ^ 128) r := by
  rw [lane_eq_div_mod, lane_eq_div_mod, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    Nat.mul_succ, Nat.add_comm]

private lemma testBit_lane (x r i : Nat) :
    (lane x r).testBit i = (decide (i < 128) && x.testBit (128 * r + i)) := by
  rw [lane_eq_div_mod, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm i]

lemma lane_lt_pow (x r : Nat) : lane x r < 2 ^ 128 := by
  rw [lane_eq_div_mod]
  exact Nat.mod_lt _ pow128_pos

lemma lane_zero (r : Nat) : lane 0 r = 0 := by
  rw [lane_eq_div_mod, Nat.zero_div, Nat.zero_mod]

lemma lanesLt_zero (L B : Nat) (hB : 0 < B) : LanesLt L B 0 :=
  ⟨Nat.two_pow_pos _, fun r _ => by rwa [lane_zero]⟩

lemma lanesLt_mono {L B₁ B₂ x : Nat} (h : LanesLt L B₁ x) (hle : B₁ ≤ B₂) :
    LanesLt L B₂ x :=
  ⟨h.1, fun r hr => Nat.lt_of_lt_of_le (h.2 r hr) hle⟩

private lemma div_pow128_lt {L x : Nat} (hx : x < 2 ^ (128 * (L + 1))) :
    x / 2 ^ 128 < 2 ^ (128 * L) := by
  rw [pow128_succ] at hx
  exact Nat.div_lt_of_lt_mul hx

private lemma lt_pow128_succ_of_div {L x : Nat} (hx : x / 2 ^ 128 < 2 ^ (128 * L)) :
    x < 2 ^ (128 * (L + 1)) := by
  rw [pow128_succ, Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul pow128_pos).mp hx

private lemma add_mod_div {P x y : Nat} (h : x % P + y % P < P) :
    (x + y) % P = x % P + y % P ∧ (x + y) / P = x / P + y / P := by
  have hP : 0 < P := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have hdecomp : x + y = (x % P + y % P) + P * (x / P + y / P) := by
    have hx := Nat.mod_add_div x P
    have hy := Nat.mod_add_div y P
    rw [Nat.mul_add]
    omega
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h,
    Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt h, Nat.zero_add]
  exact ⟨rfl, rfl⟩

private lemma mul_mod_div {P c x : Nat} (h : c * (x % P) < P) :
    (c * x) % P = c * (x % P) ∧ (c * x) / P = c * (x / P) := by
  have hP : 0 < P := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have hdecomp : c * x = c * (x % P) + P * (c * (x / P)) := by
    conv_lhs => rw [← Nat.mod_add_div x P]
    rw [Nat.mul_add, Nat.mul_left_comm]
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h,
    Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt h, Nat.zero_add]
  exact ⟨rfl, rfl⟩

private lemma sub_mod_div {P x y : Nat} (hP : 0 < P)
    (hmod : y % P ≤ x % P) (hdiv : y / P ≤ x / P) :
    y ≤ x ∧ (x - y) % P = x % P - y % P ∧ (x - y) / P = x / P - y / P := by
  have hx := Nat.mod_add_div x P
  have hy := Nat.mod_add_div y P
  have hmul : P * (y / P) ≤ P * (x / P) := Nat.mul_le_mul_left P hdiv
  have hle : y ≤ x := by omega
  have hdecomp : x - y = (x % P - y % P) + P * (x / P - y / P) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hlt : x % P - y % P < P :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt x hP)
  refine ⟨hle, ?_, ?_⟩
  · rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rw [hdecomp, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hlt, Nat.zero_add]

lemma lane_add {L x y : Nat} (hx : x < 2 ^ (128 * L)) (hy : y < 2 ^ (128 * L))
    (h : ∀ r < L, lane x r + lane y r < 2 ^ 128) :
    x + y < 2 ^ (128 * L) ∧ ∀ r < L, lane (x + y) r = lane x r + lane y r := by
  induction L generalizing x y with
  | zero =>
    simp only [Nat.mul_zero, Nat.pow_zero] at hx hy ⊢
    exact ⟨by omega, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
  | succ L ih =>
    have h0 : x % 2 ^ 128 + y % 2 ^ 128 < 2 ^ 128 := by
      simpa only [lane_zero_idx] using h 0 (Nat.zero_lt_succ L)
    obtain ⟨hmod, hdiv⟩ := add_mod_div h0
    have hih := ih (div_pow128_lt hx) (div_pow128_lt hy) fun r hr => by
      simpa only [lane_succ_idx] using h (r + 1) (Nat.succ_lt_succ hr)
    refine ⟨lt_pow128_succ_of_div (by rw [hdiv]; exact hih.1), fun r hr => ?_⟩
    cases r with
    | zero => simpa only [lane_zero_idx] using hmod
    | succ r =>
      rw [lane_succ_idx, lane_succ_idx, lane_succ_idx, hdiv]
      exact hih.2 r (Nat.lt_of_succ_lt_succ hr)

private lemma add_lt_of_lt_of_le {a b B₁ B₂ P : Nat}
    (ha : a < B₁) (hb : b < B₂) (hB : B₁ + B₂ ≤ P + 1) : a + b < P := by
  omega

lemma lanesLt_add {L B₁ B₂ x y : Nat} (hx : LanesLt L B₁ x) (hy : LanesLt L B₂ y)
    (hB : B₁ + B₂ ≤ 2 ^ 128 + 1) :
    LanesLt L (B₁ + B₂) (x + y) ∧ ∀ r < L, lane (x + y) r = lane x r + lane y r := by
  have hadd := lane_add hx.1 hy.1 fun r hr =>
    add_lt_of_lt_of_le (hx.2 r hr) (hy.2 r hr) hB
  refine ⟨⟨hadd.1, fun r hr => ?_⟩, hadd.2⟩
  rw [hadd.2 r hr]
  exact Nat.add_lt_add (hx.2 r hr) (hy.2 r hr)

lemma lane_mul {L c x : Nat} (hx : x < 2 ^ (128 * L))
    (h : ∀ r < L, c * lane x r < 2 ^ 128) :
    c * x < 2 ^ (128 * L) ∧ ∀ r < L, lane (c * x) r = c * lane x r := by
  induction L generalizing x with
  | zero =>
    simp only [Nat.mul_zero, Nat.pow_zero] at hx ⊢
    have hx0 : x = 0 := by omega
    subst hx0
    exact ⟨by simp, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
  | succ L ih =>
    have h0 : c * (x % 2 ^ 128) < 2 ^ 128 := by
      simpa only [lane_zero_idx] using h 0 (Nat.zero_lt_succ L)
    obtain ⟨hmod, hdiv⟩ := mul_mod_div h0
    have hih := ih (div_pow128_lt hx) fun r hr => by
      simpa only [lane_succ_idx] using h (r + 1) (Nat.succ_lt_succ hr)
    refine ⟨lt_pow128_succ_of_div (by rw [hdiv]; exact hih.1), fun r hr => ?_⟩
    cases r with
    | zero => simpa only [lane_zero_idx] using hmod
    | succ r =>
      rw [lane_succ_idx, lane_succ_idx, hdiv]
      exact hih.2 r (Nat.lt_of_succ_lt_succ hr)

lemma lanesLt_mul_left {L B c x : Nat} (hx : LanesLt L B x)
    (hB : c * B < 2 ^ 128) :
    LanesLt L (c * B + 1) (c * x) ∧ ∀ r < L, lane (c * x) r = c * lane x r := by
  have hmul := lane_mul hx.1 fun r hr =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.le_of_lt (hx.2 r hr))) hB
  refine ⟨⟨hmul.1, fun r hr => ?_⟩, hmul.2⟩
  rw [hmul.2 r hr]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_left c (Nat.le_of_lt (hx.2 r hr)))

lemma lanesLt_mul_right {L B c x : Nat} (hx : LanesLt L B x)
    (hB : c * B < 2 ^ 128) :
    LanesLt L (c * B + 1) (x * c) ∧ ∀ r < L, lane (x * c) r = lane x r * c := by
  have h := lanesLt_mul_left hx hB
  rw [Nat.mul_comm x c]
  exact ⟨h.1, fun r hr => by rw [h.2 r hr, Nat.mul_comm]⟩

private lemma lane_sub_aux {L x y : Nat} (hx : x < 2 ^ (128 * L)) (hy : y < 2 ^ (128 * L))
    (h : ∀ r < L, lane y r ≤ lane x r) :
    y ≤ x ∧ x - y < 2 ^ (128 * L) ∧ ∀ r < L, lane (x - y) r = lane x r - lane y r := by
  induction L generalizing x y with
  | zero =>
    simp only [Nat.mul_zero, Nat.pow_zero] at hx hy ⊢
    exact ⟨by omega, by omega, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
  | succ L ih =>
    have h0 : y % 2 ^ 128 ≤ x % 2 ^ 128 := by
      simpa only [lane_zero_idx] using h 0 (Nat.zero_lt_succ L)
    obtain ⟨hdiv_le, _, hih⟩ := ih (div_pow128_lt hx) (div_pow128_lt hy) fun r hr => by
      simpa only [lane_succ_idx] using h (r + 1) (Nat.succ_lt_succ hr)
    obtain ⟨hle, hmod, hdiv⟩ := sub_mod_div pow128_pos h0 hdiv_le
    refine ⟨hle, Nat.lt_of_le_of_lt (Nat.sub_le x y) hx, fun r hr => ?_⟩
    cases r with
    | zero => simpa only [lane_zero_idx] using hmod
    | succ r =>
      rw [lane_succ_idx, lane_succ_idx, lane_succ_idx, hdiv]
      exact hih r (Nat.lt_of_succ_lt_succ hr)

lemma lane_sub {L x y : Nat} (hx : x < 2 ^ (128 * L)) (hy : y < 2 ^ (128 * L))
    (h : ∀ r < L, lane y r ≤ lane x r) :
    x - y < 2 ^ (128 * L) ∧ ∀ r < L, lane (x - y) r = lane x r - lane y r :=
  (lane_sub_aux hx hy h).2

lemma lane_land (x y r : Nat) :
    lane (Nat.land x y) r = Nat.land (lane x r) (lane y r) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lane, testBit_land, testBit_land, testBit_lane, testBit_lane]
  cases decide (i < 128) <;> rfl

lemma slice8_lanesLt {B x m : Nat} (hx : LanesLt 112 B x) (hm : m < 14) :
    LanesLt 8 B (slice8 x m) ∧ ∀ k < 8, lane (slice8 x m) k = lane x (8 * m + k) := by
  have hs : slice8 x m = (x / 2 ^ (1024 * m)) % 2 ^ (128 * 8) := by
    unfold slice8
    rw [nat_mul_eq, show (nat_lit 1024 : Nat) = 1024 from rfl,
      shiftRight_div, mask8_eq, land_two_pow_sub_one]
  have hlt : slice8 x m < 2 ^ (128 * 8) := by
    rw [hs]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlane : ∀ k < 8, lane (slice8 x m) k = lane x (8 * m + k) := by
    intro k hk
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_lane, testBit_lane, hs, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i < 128
    · have hki : 128 * k + i < 128 * 8 := by omega
      have hidx : 128 * k + i + 1024 * m = 128 * (8 * m + k) + i := by omega
      rw [decide_eq_true hi, decide_eq_true hki, hidx, Bool.true_and, Bool.true_and]
    · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]
  refine ⟨⟨hlt, fun k hk => ?_⟩, hlane⟩
  rw [hlane k hk]
  exact hx.2 (8 * m + k) (by omega)

lemma getF_lt (j : Nat) : getF j < 2 ^ (128 * 112) := by
  unfold getF
  refine Nat.lt_of_le_of_lt (land_le_right _ MASK112) ?_
  rw [mask112_eq]
  exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos

private lemma geom_step {P Q : Nat} (hP : 1 ≤ P) (hQ : 1 ≤ Q) :
    P - 1 + P * (Q - 1) = P * Q - 1 := by
  have hPQ : P ≤ P * Q := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left P hQ
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

private lemma repLane_geom (L v : Nat) :
    repLane L v * (2 ^ 128 - 1) = v * (2 ^ (128 * L) - 1) := by
  induction L with
  | zero => simp [repLane]
  | succ L ih =>
    simp only [repLane, Nat.add_mul, Nat.mul_assoc, ih, pow128_succ]
    rw [Nat.mul_left_comm (2 ^ 128) v, ← Nat.mul_add]
    exact congrArg (v * ·) (geom_step pow128_pos (Nat.two_pow_pos _))

private lemma eq_repLane_of_geom {L v x : Nat}
    (h : x * (2 ^ 128 - 1) = v * (2 ^ (128 * L) - 1)) : x = repLane L v := by
  have h1 : 1 < 2 ^ 128 := by
    simpa only [Nat.pow_zero] using
      (Nat.pow_lt_pow_right (a := 2) (by decide) (by decide : 0 < 128))
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt h1) (h.trans (repLane_geom L v).symm)

private lemma eq_repLane112 {v x : Nat}
    (h : Nat.beq (Nat.mul x LANE_MASK) (Nat.mul v MASK112) = true) :
    x = repLane 112 v := by
  apply eq_repLane_of_geom
  have heq : x * LANE_MASK = v * MASK112 := eq_of_nat_beq h
  rwa [lane_mask_eq, mask112_eq] at heq

private lemma eq_repLane8 {v x : Nat}
    (h : Nat.beq (Nat.mul x LANE_MASK) (Nat.mul v MASK8) = true) :
    x = repLane 8 v := by
  apply eq_repLane_of_geom
  have heq : x * LANE_MASK = v * MASK8 := eq_of_nat_beq h
  rwa [lane_mask_eq, mask8_eq] at heq

private lemma guard112_eq : GUARD112 = repLane 112 (2 ^ 127) := by
  rw [show (127 : Nat) = nat_lit 127 from rfl, ← shiftLeft_one_eq_pow]
  exact eq_repLane112 (Eq.refl true)

private lemma guard8_eq : GUARD8 = repLane 8 (2 ^ 127) := by
  rw [show (127 : Nat) = nat_lit 127 from rfl, ← shiftLeft_one_eq_pow]
  exact eq_repLane8 (Eq.refl true)

private lemma mask38_112_eq : MASK38_112 = repLane 112 (2 ^ 38 - 1) := by
  rw [show (38 : Nat) = nat_lit 38 from rfl, ← sub_one_shiftLeft]
  exact eq_repLane112 (Eq.refl true)

private lemma mask38_8_eq : MASK38_8 = repLane 8 (2 ^ 38 - 1) := by
  rw [show (38 : Nat) = nat_lit 38 from rfl, ← sub_one_shiftLeft]
  exact eq_repLane8 (Eq.refl true)

private lemma mask37_112_eq : MASK37_112 = repLane 112 (2 ^ 37 - 1) := by
  rw [show (37 : Nat) = nat_lit 37 from rfl, ← sub_one_shiftLeft]
  exact eq_repLane112 (Eq.refl true)

private lemma mask16_8_eq : MASK16_8 = repLane 8 (2 ^ 16 - 1) := by
  rw [show (16 : Nat) = nat_lit 16 from rfl, ← sub_one_shiftLeft]
  exact eq_repLane8 (Eq.refl true)

private lemma off112_eq : OFF112 = repLane 112 OFF :=
  eq_repLane112 (Eq.refl true)

private lemma off8_eq : OFF8 = repLane 8 OFF :=
  eq_repLane8 (Eq.refl true)

private lemma repLane_lanes {L v : Nat} (hv : v < 2 ^ 128) :
    LanesLt L (v + 1) (repLane L v) ∧ ∀ r < L, lane (repLane L v) r = v := by
  induction L with
  | zero =>
    exact ⟨lanesLt_zero 0 (v + 1) (Nat.succ_pos v), fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
  | succ L ih =>
    have hmod : (v + 2 ^ 128 * repLane L v) % 2 ^ 128 = v := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
    have hdiv : (v + 2 ^ 128 * repLane L v) / 2 ^ 128 = repLane L v := by
      rw [Nat.add_mul_div_left _ _ pow128_pos, Nat.div_eq_of_lt hv, Nat.zero_add]
    have hlane : ∀ r < L + 1, lane (repLane (L + 1) v) r = v := by
      intro r hr
      cases r with
      | zero => simpa only [repLane, lane_zero_idx] using hmod
      | succ r =>
        simp only [repLane, lane_succ_idx, hdiv]
        exact ih.2 r (Nat.lt_of_succ_lt_succ hr)
    have hlt : repLane (L + 1) v < 2 ^ (128 * (L + 1)) :=
      lt_pow128_succ_of_div (by simpa only [repLane, hdiv] using ih.1.1)
    exact ⟨⟨hlt, fun r hr => by rw [hlane r hr]; exact Nat.lt_succ_self v⟩, hlane⟩

private lemma lane_eq_zero_of_lt {L x r : Nat} (hx : x < 2 ^ (128 * L)) (hr : L ≤ r) :
    lane x r = 0 := by
  rw [lane_eq_div_mod]
  have hle : 2 ^ (128 * L) ≤ 2 ^ (128 * r) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 128 hr)
  rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx hle), Nat.zero_mod]

private lemma le_of_guard_le {a b G : Nat} (ha : a < G) (h : G ≤ b + G - a) : a ≤ b := by
  omega

private lemma swarLe_sound {L lhs rhs g : Nat} (hg : g = repLane L (2 ^ 127))
    (hl : LanesLt L (2 ^ 127) lhs) (hr : LanesLt L (2 ^ 127) rhs)
    (h : Nat.beq (Nat.land (Nat.sub (Nat.add rhs g) lhs) g) g = true) :
    ∀ r < L, lane lhs r ≤ lane rhs r := by
  have h127 : (2 : Nat) ^ 127 < 2 ^ 128 :=
    Nat.pow_lt_pow_right (by decide) (by decide)
  have h128 : (2 : Nat) ^ 127 + 2 ^ 127 = 2 ^ 128 := by
    rw [← Nat.mul_two, ← Nat.pow_succ]
  obtain ⟨hgLt, hgLane⟩ := repLane_lanes (L := L) h127
  rw [← hg] at hgLt hgLane
  have hadd := lane_add hr.1 hgLt.1 fun r hrr => by
    rw [hgLane r hrr, ← h128]
    exact Nat.add_lt_add_right (hr.2 r hrr) _
  have hsub := lane_sub hadd.1 hl.1 fun r hrr => by
    rw [hadd.2 r hrr, hgLane r hrr]
    exact Nat.le_trans (Nat.le_of_lt (hl.2 r hrr)) (Nat.le_add_left _ _)
  have heq : Nat.land (rhs + g - lhs) g = g := eq_of_nat_beq h
  intro r hrr
  have hlr := congrArg (fun z => lane z r) heq
  dsimp only at hlr
  rw [lane_land, hsub.2 r hrr, hadd.2 r hrr, hgLane r hrr] at hlr
  have hle : 2 ^ 127 ≤ lane rhs r + 2 ^ 127 - lane lhs r := by
    have h0 := land_le_left (lane rhs r + 2 ^ 127 - lane lhs r) (2 ^ 127)
    rwa [hlr] at h0
  exact le_of_guard_le (hl.2 r hrr) hle

lemma swarLe112_sound {lhs rhs : Nat}
    (hl : LanesLt 112 (2 ^ 127) lhs) (hr : LanesLt 112 (2 ^ 127) rhs)
    (h : swarLe112 lhs rhs = true) :
    ∀ r < 112, lane lhs r ≤ lane rhs r :=
  swarLe_sound guard112_eq hl hr h

lemma swarLe8_sound {lhs rhs : Nat}
    (hl : LanesLt 8 (2 ^ 127) lhs) (hr : LanesLt 8 (2 ^ 127) rhs)
    (h : swarLe8 lhs rhs = true) :
    ∀ r < 8, lane lhs r ≤ lane rhs r :=
  swarLe_sound guard8_eq hl hr h

private lemma lanesLt_of_land_repLane {L k x m : Nat} (hk : k < 128)
    (hm : m = repLane L (2 ^ k - 1)) (h : Nat.land x m = x) :
    LanesLt L (2 ^ k) x := by
  have hv : 2 ^ k - 1 < 2 ^ 128 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) hk)
  obtain ⟨hmLt, hmLane⟩ := repLane_lanes (L := L) hv
  rw [← hm] at hmLt hmLane
  refine ⟨Nat.lt_of_le_of_lt (h ▸ land_le_right x m) hmLt.1, fun r hr => ?_⟩
  have hlr : Nat.land (lane x r) (2 ^ k - 1) = lane x r := by
    have := congrArg (fun z => lane z r) h
    dsimp only at this
    rwa [lane_land, hmLane r hr] at this
  exact Nat.lt_of_le_of_lt (hlr ▸ land_le_right (lane x r) (2 ^ k - 1))
    (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos)

lemma lanesLt_of_mask38_112 {x : Nat} (h : Nat.land x MASK38_112 = x) :
    LanesLt 112 (2 ^ 38) x :=
  lanesLt_of_land_repLane (by decide) mask38_112_eq h

lemma lanesLt_of_mask38_8 {x : Nat} (h : Nat.land x MASK38_8 = x) :
    LanesLt 8 (2 ^ 38) x :=
  lanesLt_of_land_repLane (by decide) mask38_8_eq h

lemma lanesLt_of_mask16_8 {x : Nat} (h : Nat.land x MASK16_8 = x) :
    LanesLt 8 (2 ^ 16) x :=
  lanesLt_of_land_repLane (by decide) mask16_8_eq h

private lemma off_lt_pow128 : OFF < 2 ^ 128 := by
  rw [off_eq]
  exact Nat.pow_lt_pow_right (by decide) (by decide)

lemma off112_lanes : LanesLt 112 (OFF + 1) OFF112 ∧ ∀ r < 112, lane OFF112 r = OFF := by
  rw [off112_eq]
  exact repLane_lanes off_lt_pow128

lemma off8_lanes : LanesLt 8 (OFF + 1) OFF8 ∧ ∀ r < 8, lane OFF8 r = OFF := by
  rw [off8_eq]
  exact repLane_lanes off_lt_pow128

private lemma testBit_eq_testBit_lane {x r k : Nat} (hk : k < 128) :
    x.testBit (128 * r + k) = (lane x r).testBit k := by
  rw [testBit_lane, decide_eq_true hk, Bool.true_and]

private lemma testBit_one_of_pos {i : Nat} (hi : 0 < i) : (1 : Nat).testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
    (Nat.pow_le_pow_right (by decide) hi))

private lemma testBit_of_lt_two_pow_succ {k a : Nat} (ha : a < 2 ^ (k + 1)) :
    a.testBit k = decide (2 ^ k ≤ a) := by
  have htb : a.testBit k = (a / 2 ^ k).testBit 0 := by
    rw [Nat.testBit_div_two_pow, Nat.zero_add]
  have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [htb]
  by_cases h : 2 ^ k ≤ a
  · have hsub_lt : a - 2 ^ k < 2 ^ k := Nat.sub_lt_left_of_lt_add h (h2 ▸ ha)
    have hdecomp : a = (a - 2 ^ k) + 2 ^ k * 1 := by
      rw [Nat.mul_one, Nat.sub_add_cancel h]
    have hdiv : a / 2 ^ k = 1 := by
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hsub_lt, Nat.zero_add]
    rw [hdiv, decide_eq_true h]
    rfl
  · have hdiv : a / 2 ^ k = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge h)
    rw [hdiv, decide_eq_false h]
    rfl

lemma splitSigned112_sound {bs : Nat} (hbs : LanesLt 112 (2 ^ 38) bs) :
    LanesLt 112 (2 ^ 38) (splitSigned112 bs).1 ∧
    LanesLt 112 (2 ^ 38) (splitSigned112 bs).2 ∧
    ∀ r < 112, (lane (splitSigned112 bs).1 r : ℤ) - (lane (splitSigned112 bs).2 r : ℤ) =
      (lane bs r : ℤ) - (OFF : ℤ) := by
  have hc37 : (nat_lit 137438953471 : Nat) = 2 ^ 37 - 1 :=
    eq_pow_sub_one_of_beq (n := nat_lit 37) rfl (Eq.refl true)
  have hc38 : (nat_lit 274877906943 : Nat) = 2 ^ 38 - 1 :=
    eq_pow_sub_one_of_beq (n := nat_lit 38) rfl (Eq.refl true)
  obtain ⟨hoffLt, hoffLane⟩ := off112_lanes
  have hm37v : 2 ^ 37 - 1 < 2 ^ 128 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by decide))
  have hm38v : 2 ^ 38 - 1 < 2 ^ 128 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by decide))
  obtain ⟨hm37Lt, hm37Lane⟩ := repLane_lanes (L := 112) hm37v
  rw [← mask37_112_eq] at hm37Lt hm37Lane
  obtain ⟨hm38Lt, hm38Lane⟩ := repLane_lanes (L := 112) hm38v
  rw [← mask38_112_eq] at hm38Lt hm38Lane
  set sb := Nat.land bs OFF112
  set lo := Nat.land bs MASK37_112
  set bit := Nat.shiftRight sb (nat_lit 37)
  set pm := Nat.mul bit (nat_lit 137438953471)
  set nm := Nat.sub MASK38_112 (Nat.mul bit (nat_lit 274877906943))
  have hsb_lt : sb < 2 ^ (128 * 112) :=
    Nat.lt_of_le_of_lt (land_le_right bs OFF112) hoffLt.1
  have hbit_eq : bit = sb / 2 ^ 37 := by
    change Nat.shiftRight sb (nat_lit 37) = _
    rw [shiftRight_div, show (nat_lit 37 : Nat) = 37 from rfl]
  have hbit_lt : bit < 2 ^ (128 * 112) := by
    rw [hbit_eq]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hsb_lt
  have hbit_lane : ∀ r < 112, lane bit r = if 2 ^ 37 ≤ lane bs r then 1 else 0 := by
    intro r hr
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_lane, hbit_eq, Nat.testBit_div_two_pow]
    by_cases hi : i < 128
    · rw [decide_eq_true hi, Bool.true_and]
      by_cases hi2 : i + 37 < 128
      · rw [Nat.add_assoc, testBit_eq_testBit_lane hi2]
        have hsb_r : lane sb r = Nat.land (lane bs r) (2 ^ 37) := by
          change lane (Nat.land bs OFF112) r = _
          rw [lane_land, hoffLane r hr, off_eq]
        rw [hsb_r, testBit_land, Nat.testBit_two_pow]
        cases i with
        | zero =>
          rw [Nat.zero_add, decide_eq_true rfl, Bool.and_true,
            testBit_of_lt_two_pow_succ (k := 37) (hbs.2 r hr)]
          by_cases hge : 2 ^ 37 ≤ lane bs r
          · rw [decide_eq_true hge, if_pos hge]; rfl
          · rw [decide_eq_false hge, if_neg hge]; rfl
        | succ i =>
          rw [decide_eq_false (by omega), Bool.and_false]
          split_ifs
          · exact (testBit_one_of_pos (Nat.succ_pos i)).symm
          · exact (Nat.zero_testBit _).symm
      · have hk : i + 37 - 128 < 128 := by omega
        have hidx : 128 * r + i + 37 = 128 * (r + 1) + (i + 37 - 128) := by omega
        rw [hidx, testBit_eq_testBit_lane hk]
        have hsb_r1 : lane sb (r + 1) = Nat.land (lane bs (r + 1)) (lane OFF112 (r + 1)) :=
          lane_land bs OFF112 (r + 1)
        rw [hsb_r1, testBit_land]
        have hoff_tb : (lane OFF112 (r + 1)).testBit (i + 37 - 128) = false := by
          by_cases hr1 : r + 1 < 112
          · rw [hoffLane (r + 1) hr1, off_eq, Nat.testBit_two_pow]
            exact decide_eq_false (by omega)
          · rw [lane_eq_zero_of_lt hoffLt.1 (by omega), Nat.zero_testBit]
        rw [hoff_tb, Bool.and_false]
        split_ifs
        · exact (testBit_one_of_pos (by omega)).symm
        · exact (Nat.zero_testBit _).symm
    · rw [decide_eq_false hi, Bool.false_and]
      split_ifs
      · exact (testBit_one_of_pos (by omega)).symm
      · exact (Nat.zero_testBit _).symm
  have hbitLt : LanesLt 112 2 bit := ⟨hbit_lt, fun r hr => by
    rw [hbit_lane r hr]; split_ifs <;> decide⟩
  have hlo_lt : lo < 2 ^ (128 * 112) :=
    Nat.lt_of_le_of_lt (land_le_right bs MASK37_112) hm37Lt.1
  have hlo_lane : ∀ r < 112, lane lo r = lane bs r % 2 ^ 37 := by
    intro r hr
    change lane (Nat.land bs MASK37_112) r = _
    rw [lane_land, hm37Lane r hr, land_two_pow_sub_one]
  have hpm_b : (2 ^ 37 - 1) * 2 < 2 ^ 128 := by
    calc (2 ^ 37 - 1) * 2 ≤ 2 ^ 37 * 2 := Nat.mul_le_mul_right 2 (Nat.sub_le _ _)
      _ = 2 ^ 38 := by rw [← Nat.pow_succ]
      _ < 2 ^ 128 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hpm_eq : pm = bit * (2 ^ 37 - 1) := by
    change Nat.mul bit (nat_lit 137438953471) = _
    rw [nat_mul_eq, hc37]
  have hpm_lane : ∀ r < 112, lane pm r = lane bit r * (2 ^ 37 - 1) := by
    rw [hpm_eq]
    exact (lanesLt_mul_right hbitLt hpm_b).2
  have hbm_b : (2 ^ 38 - 1) * 2 < 2 ^ 128 := by
    calc (2 ^ 38 - 1) * 2 ≤ 2 ^ 38 * 2 := Nat.mul_le_mul_right 2 (Nat.sub_le _ _)
      _ = 2 ^ 39 := by rw [← Nat.pow_succ]
      _ < 2 ^ 128 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hbm := lanesLt_mul_right hbitLt hbm_b
  have hnm_eq : nm = MASK38_112 - bit * (2 ^ 38 - 1) := by
    change Nat.sub MASK38_112 (Nat.mul bit (nat_lit 274877906943)) = _
    rw [nat_sub_eq, nat_mul_eq, hc38]
  have hnm_sub := lane_sub hm38Lt.1 hbm.1.1 fun r hr => by
    rw [hm38Lane r hr, hbm.2 r hr, hbit_lane r hr]
    split_ifs
    · rw [Nat.one_mul]
    · rw [Nat.zero_mul]; exact Nat.zero_le _
  have hnm_lane : ∀ r < 112, lane nm r = (2 ^ 38 - 1) - lane bit r * (2 ^ 38 - 1) := by
    intro r hr
    rw [hnm_eq, hnm_sub.2 r hr, hm38Lane r hr, hbm.2 r hr]
  have hdiff_sub := lane_sub hoffLt.1 hlo_lt fun r hr => by
    rw [hoffLane r hr, off_eq, hlo_lane r hr]
    exact Nat.le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 37))
  have h37_lt_38 : (2 : Nat) ^ 37 < 2 ^ 38 :=
    Nat.pow_lt_pow_right (by decide) (by decide)
  have h38_eq : (2 : Nat) ^ 38 = 2 ^ 37 + 2 ^ 37 := by
    rw [← Nat.mul_two, ← Nat.pow_succ]
  have hsp1 : (splitSigned112 bs).1 = Nat.land lo pm := rfl
  have hsp2 : (splitSigned112 bs).2 = Nat.land (OFF112 - lo) nm := rfl
  rw [hsp1, hsp2]
  refine ⟨⟨?_, fun r hr => ?_⟩, ⟨?_, fun r hr => ?_⟩, fun r hr => ?_⟩
  · exact Nat.lt_of_le_of_lt (land_le_left lo pm) hlo_lt
  · rw [lane_land]
    calc Nat.land (lane lo r) (lane pm r) ≤ lane lo r := land_le_left _ _
      _ = lane bs r % 2 ^ 37 := hlo_lane r hr
      _ < 2 ^ 37 := Nat.mod_lt _ (Nat.two_pow_pos 37)
      _ < 2 ^ 38 := h37_lt_38
  · exact Nat.lt_of_le_of_lt (land_le_left (OFF112 - lo) nm) hdiff_sub.1
  · rw [lane_land]
    calc Nat.land (lane (OFF112 - lo) r) (lane nm r) ≤ lane (OFF112 - lo) r := land_le_left _ _
      _ = 2 ^ 37 - lane bs r % 2 ^ 37 := by
          rw [hdiff_sub.2 r hr, hoffLane r hr, off_eq, hlo_lane r hr]
      _ ≤ 2 ^ 37 := Nat.sub_le _ _
      _ < 2 ^ 38 := h37_lt_38
  · have ha : lane bs r < 2 ^ 38 := hbs.2 r hr
    rw [lane_land lo pm r, lane_land (OFF112 - lo) nm r, hlo_lane r hr, hpm_lane r hr,
      hdiff_sub.2 r hr, hoffLane r hr, off_eq, hlo_lane r hr, hnm_lane r hr, hbit_lane r hr]
    by_cases hge : 2 ^ 37 ≤ lane bs r
    · rw [if_pos hge, Nat.one_mul, Nat.one_mul, Nat.sub_self,
        land_two_pow_sub_one, Nat.mod_mod, land_zero]
      have hmod : lane bs r % 2 ^ 37 = lane bs r - 2 ^ 37 := by
        have hsub_lt : lane bs r - 2 ^ 37 < 2 ^ 37 :=
          Nat.sub_lt_left_of_lt_add hge (h38_eq ▸ ha)
        conv_lhs => rw [← Nat.sub_add_cancel hge]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
      rw [hmod, Nat.cast_sub hge, Nat.cast_zero, sub_zero]
    · have hlt : lane bs r < 2 ^ 37 := Nat.lt_of_not_ge hge
      rw [if_neg hge, Nat.zero_mul, Nat.zero_mul, Nat.sub_zero, land_zero, land_two_pow_sub_one,
        Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le (2 ^ 37) (lane bs r)) h37_lt_38),
        Nat.cast_zero, Nat.cast_sub (Nat.le_of_lt hlt), zero_sub, neg_sub]

end UL.Proof_clm_e3
