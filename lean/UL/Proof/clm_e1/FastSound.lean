import UL.Proof.clm_e1.FastChecker
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
set_option autoImplicit false

namespace UL.Proof_clm_e1

/-! ### Equivalence of `FastChecker` and `Checker` -/

private lemma nmin_eq (a b : Nat) : nmin a b = Nat.min a b := by
  unfold nmin Nat.min
  cases h : Nat.ble a b with
  | true => simp [Nat.ble_eq.mp h]
  | false =>
    have : ¬ a ≤ b := fun hc => by rw [Nat.ble_eq.mpr hc] at h; cases h
    simp; omega

private lemma fget_eq (r : Row21) {k : Nat} (hk : k ≤ 20) : fget r k = r.get k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 => rfl
  | _ + 21 => omega

private lemma fseg_eq (r : Row21) (w0 w1 : Nat) {k : Nat} (hk : k < 20) :
    fseg r w0 w1 k = w0 * r.get k + w1 * r.get (k + 1) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _ + 20 => omega

private lemma fblend_eq (r : Row21) (mass idx : Nat) (hidx : idx ≤ 20 * mass) :
    fblend r mass idx = blendNat r mass idx := by
  unfold fblend blendNat
  cases hm : Nat.beq mass 0 with
  | true => rfl
  | false =>
    have hmpos : 0 < mass := by
      have : mass ≠ 0 := fun h => by rw [Nat.beq_eq.mpr h] at hm; cases hm
      omega
    have hdm := Nat.div_add_mod idx mass
    dsimp only [cond_false]
    have hdiv : Nat.div idx mass = idx / mass := rfl
    have hmod : Nat.mod idx mass = idx % mass := rfl
    have hsub : Nat.sub mass (idx % mass) = mass - idx % mass := rfl
    rw [hdiv, hmod, hsub]
    cases hr : Nat.beq (idx % mass) 0 with
    | true =>
      have hr0 : idx % mass = 0 := Nat.beq_eq.mp hr
      have hq : idx / mass ≤ 20 := by
        have : mass * (idx / mass) ≤ mass * 20 := by
          rw [Nat.mul_comm mass 20]; omega
        exact Nat.le_of_mul_le_mul_left this hmpos
      dsimp only [cond_true]
      rw [fget_eq r hq]; rfl
    | false =>
      have hrpos : 0 < idx % mass := by
        have : idx % mass ≠ 0 := fun h => by rw [Nat.beq_eq.mpr h] at hr; cases hr
        omega
      have hq : idx / mass < 20 := by
        by_contra hge
        have : 20 * mass ≤ mass * (idx / mass) := by
          rw [Nat.mul_comm 20 mass]; exact Nat.mul_le_mul_left mass (by omega)
        omega
      dsimp only [cond_false]
      exact fseg_eq r _ _ hq

private lemma fmixRow_eq (w0 w1 wr : Nat) (a b : Row21) :
    fmixRow w0 w1 wr a b = Row21.mix w0 w1 wr a b := rfl

private lemma fmixPhase_eq (w0 w1 wr : Nat) (a b : Phase8) :
    fmixPhase w0 w1 wr a b = Phase8.mix w0 w1 wr a b := rfl

private lemma finterpPhase_eq (j qn qd : Nat) :
    finterpPhase j qn qd = interpPhase j qn qd := by
  unfold finterpPhase interpPhase
  dsimp only
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, fmixPhase_eq]
  cases Nat.beq (1000 * qn - knotNum j * qd) 0 with
  | true => rfl
  | false =>
    cases Nat.beq (1000 * qn - knotNum j * qd) ((knotNum (j + 1) - knotNum j) * qd) <;> rfl

private lemma finterpPost_eq (jp qn qd : Nat) :
    finterpPost jp qn qd = interpPost jp qn qd := by
  unfold finterpPost interpPost
  cases Nat.beq jp 11 with
  | true => rfl
  | false => exact finterpPhase_eq jp qn qd

private lemma intPos_sub_intNeg (x : Int) : (intPos x : Int) - (intNeg x : Int) = x := by
  cases x with
  | ofNat n => simp [intPos, intNeg]
  | negSucc n => simp [intPos, intNeg]; omega

private lemma leSigned_mp {al b : Int} {d m rP rN : Nat}
    (h : leSigned (Nat.mul (intPos al) d) (Nat.mul (intNeg al) d)
      (Nat.mul (intPos b) d) (Nat.mul (intNeg b) d) m rP rN = true) :
    (al + b * (m : Int)) * (d : Int) ≤ (rP : Int) - (rN : Int) := by
  unfold leSigned at h
  simp only [Nat.ble_eq, Nat.add_eq, Nat.mul_eq] at h
  have hZ : (rN : Int) + ((intPos al : Int) * d + (intPos b : Int) * d * m) ≤
      (rP : Int) + ((intNeg al : Int) * d + (intNeg b : Int) * d * m) := by exact_mod_cast h
  rw [← intPos_sub_intNeg al, ← intPos_sub_intNeg b]
  linarith only [hZ]

private lemma ltSigned_mp {al b : Int} {d m rP rN : Nat}
    (h : ltSigned (Nat.mul (intPos al) d) (Nat.mul (intNeg al) d) d
      (Nat.mul (intPos b) d) (Nat.mul (intNeg b) d) m rP rN = true) :
    (rP : Int) - (rN : Int) < (al + 1 + b * (m : Int)) * (d : Int) := by
  unfold ltSigned at h
  simp only [Nat.ble_eq, Nat.add_eq, Nat.mul_eq] at h
  have hZ : (rP : Int) + ((intNeg al : Int) * d + (intNeg b : Int) * d * m) + 1 ≤
      (rN : Int) + ((intPos al : Int) * d + d + (intPos b : Int) * d * m) := by exact_mod_cast h
  rw [← intPos_sub_intNeg al, ← intPos_sub_intNeg b]
  linarith only [hZ]

private lemma int_le_ediv_of_mul_le {q a : Int} {d : Nat} (hd : 0 < d)
    (h : q * (d : Int) ≤ a) : q ≤ a / (d : Int) :=
  (Int.le_ediv_iff_mul_le (by omega : (0 : Int) < (d : Int))).mpr h

private lemma int_ediv_lt_of_lt_mul {q a : Int} {d : Nat} (hd : 0 < d)
    (h : a < q * (d : Int)) : a / (d : Int) < q :=
  (Int.ediv_lt_iff_lt_mul (by omega : (0 : Int) < (d : Int))).mpr h

private lemma intMin_eq' (a b : Int) : intMin a b = min a b := by
  unfold intMin
  cases h : b - a with
  | ofNat n =>
    have h0 : (0 : Int) ≤ b - a := by rw [h]; exact Int.ofNat_nonneg n
    simp [intNonneg, min_eq_left (by omega : a ≤ b)]
  | negSucc n =>
    have h0 : b - a < 0 := by rw [h]; exact Int.negSucc_lt_zero n
    simp [intNonneg, min_eq_right (by omega : b ≤ a)]

private lemma le_minLoop {f : Nat → Int} {c : Int} :
    ∀ n acc, c ≤ acc → (∀ k, 1 ≤ k → k ≤ n → c ≤ f k) → c ≤ minLoop f n acc
  | 0, _, hacc, _ => hacc
  | n + 1, acc, hacc, hf => by
    simp only [minLoop, intMin_eq']
    exact le_minLoop n _ (le_min hacc (hf (n + 1) (by omega) le_rfl))
      (fun k h1 h2 => hf k h1 (by omega))

private lemma minLoop_le' (f : Nat → Int) :
    ∀ n acc, minLoop f n acc ≤ acc ∧ ∀ k, 1 ≤ k → k ≤ n → minLoop f n acc ≤ f k
  | 0, _ => ⟨le_rfl, fun _ h1 h2 => by omega⟩
  | n + 1, acc => by
    simp only [minLoop, intMin_eq']
    obtain ⟨h1, h2⟩ := minLoop_le' f n (min acc (f (n + 1)))
    refine ⟨h1.trans (min_le_left _ _), fun k hk1 hk2 => ?_⟩
    rcases eq_or_lt_of_le hk2 with rfl | hlt
    · exact h1.trans (min_le_right _ _)
    · exact h2 k hk1 (by omega)

private lemma min21_eq_of_bounds {f : Nat → Int} {c : Int} {ks : Nat}
    (hks : ks ≤ 20) (hlo : ∀ k ≤ 20, c ≤ f k) (hhi : f ks ≤ c) :
    min21 f = c := by
  apply le_antisymm
  · obtain ⟨h0, h1⟩ := minLoop_le' f 20 (f 0)
    rcases Nat.eq_zero_or_pos ks with rfl | hpos
    · exact h0.trans hhi
    · exact (h1 ks hpos hks).trans hhi
  · exact le_minLoop 20 (f 0) (hlo 0 (by omega)) (fun k _ hk => hlo k hk)

private lemma min21_ediv_eq {f : Nat → Int} {al : Int} {d ks : Nat}
    (hd : 0 < d) (hks : ks ≤ 20)
    (hlo : ∀ k ≤ 20, al * (d : Int) ≤ f k)
    (hhi : f ks < (al + 1) * (d : Int)) :
    min21 f / Int.ofNat d = al := by
  have h1 : al * (d : Int) ≤ min21 f :=
    le_minLoop 20 (f 0) (hlo 0 (by omega)) (fun k _ hk => hlo k hk)
  have h2 : min21 f < (al + 1) * (d : Int) := by
    obtain ⟨a0, a1⟩ := minLoop_le' f 20 (f 0)
    rcases Nat.eq_zero_or_pos ks with rfl | hpos
    · exact lt_of_le_of_lt a0 hhi
    · exact lt_of_le_of_lt (a1 ks hpos hks) hhi
  have q1 := int_le_ediv_of_mul_le hd h1
  have q2 := int_ediv_lt_of_lt_mul hd h2
  change min21 f / (d : Int) = al
  omega

private lemma forall21_row (r : Row21) (step : Nat → Nat → Bool)
    (h : (step 0 r.v0 && step 1 r.v1 && step 2 r.v2 && step 3 r.v3 && step 4 r.v4 &&
          step 5 r.v5 && step 6 r.v6 && step 7 r.v7 && step 8 r.v8 && step 9 r.v9 &&
          step 10 r.v10 && step 11 r.v11 && step 12 r.v12 && step 13 r.v13 && step 14 r.v14 &&
          step 15 r.v15 && step 16 r.v16 && step 17 r.v17 && step 18 r.v18 && step 19 r.v19 &&
          step 20 r.v20) = true) :
    ∀ k ≤ 20, step k (r.get k) = true := by
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩
  intro k hk
  match k with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
  | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | 8 => exact h8 | 9 => exact h9
  | 10 => exact h10 | 11 => exact h11 | 12 => exact h12 | 13 => exact h13 | 14 => exact h14
  | 15 => exact h15 | 16 => exact h16 | 17 => exact h17 | 18 => exact h18 | 19 => exact h19
  | 20 => exact h20
  | _ + 21 => omega

private lemma forall21_row4 (f0 f1 ft0 ft1 : Row21)
    (step : Nat → Nat → Nat → Nat → Nat → Bool)
    (h : (step 0 f0.v0 f1.v0 ft0.v0 ft1.v0 && step 1 f0.v1 f1.v1 ft0.v1 ft1.v1 &&
          step 2 f0.v2 f1.v2 ft0.v2 ft1.v2 && step 3 f0.v3 f1.v3 ft0.v3 ft1.v3 &&
          step 4 f0.v4 f1.v4 ft0.v4 ft1.v4 && step 5 f0.v5 f1.v5 ft0.v5 ft1.v5 &&
          step 6 f0.v6 f1.v6 ft0.v6 ft1.v6 && step 7 f0.v7 f1.v7 ft0.v7 ft1.v7 &&
          step 8 f0.v8 f1.v8 ft0.v8 ft1.v8 && step 9 f0.v9 f1.v9 ft0.v9 ft1.v9 &&
          step 10 f0.v10 f1.v10 ft0.v10 ft1.v10 && step 11 f0.v11 f1.v11 ft0.v11 ft1.v11 &&
          step 12 f0.v12 f1.v12 ft0.v12 ft1.v12 && step 13 f0.v13 f1.v13 ft0.v13 ft1.v13 &&
          step 14 f0.v14 f1.v14 ft0.v14 ft1.v14 && step 15 f0.v15 f1.v15 ft0.v15 ft1.v15 &&
          step 16 f0.v16 f1.v16 ft0.v16 ft1.v16 && step 17 f0.v17 f1.v17 ft0.v17 ft1.v17 &&
          step 18 f0.v18 f1.v18 ft0.v18 ft1.v18 && step 19 f0.v19 f1.v19 ft0.v19 ft1.v19 &&
          step 20 f0.v20 f1.v20 ft0.v20 ft1.v20) = true) :
    ∀ k ≤ 20, step k (f0.get k) (f1.get k) (ft0.get k) (ft1.get k) = true := by
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩
  intro k hk
  match k with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
  | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | 8 => exact h8 | 9 => exact h9
  | 10 => exact h10 | 11 => exact h11 | 12 => exact h12 | 13 => exact h13 | 14 => exact h14
  | 15 => exact h15 | 16 => exact h16 | 17 => exact h17 | 18 => exact h18 | 19 => exact h19
  | 20 => exact h20
  | _ + 21 => omega

/-! ### Unmarked equivalence -/

private lemma fUnmIncP_eq (r : Row21) {T k : Nat} (hk : k ≤ 20) :
    (fUnmIncP r T (20 - T) k : Int) - (20 * r.get k : Nat) = unmInc r T k := by
  unfold fUnmIncP unmInc
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, nmin_eq, Int.ofNat_eq_natCast]
  rw [fblend_eq r (20 - T) _ (Nat.mul_le_mul_left 20 (Nat.min_le_right _ _)),
      fblend_eq r T _ (Nat.mul_le_mul_left 20 (by omega))]

private lemma fUnm_num_eq (r : Row21) (base m T : Nat) {k : Nat} (hk : k ≤ 20) :
    let c := 2000 - 49 * m
    (((49 * T * 20 + c * 20) * r.get k : Nat) : Int) -
      ((49 * T * base * k + c * fUnmIncP r T (20 - T) k : Nat) : Int) =
    49 * (Int.ofNat (20 * r.get k) - Int.ofNat (k * base)) * Int.ofNat T -
      Int.ofNat c * unmInc r T k := by
  dsimp only
  rw [← fUnmIncP_eq r hk]
  simp only [Int.ofNat_eq_natCast]
  push_cast; ring

private lemma fUnm_step_le (r : Row21) (base m T : Nat) (hT : 0 < T) (w : UnmWit)
    {k : Nat} (hk : k ≤ 20)
    (h : leSigned (Nat.mul (intPos w.al) (Nat.mul 2000 T))
          (Nat.mul (intNeg w.al) (Nat.mul 2000 T))
          (Nat.mul (intPos w.b) (Nat.mul 2000 T))
          (Nat.mul (intNeg w.b) (Nat.mul 2000 T)) k
          (Nat.mul (Nat.add (Nat.mul (Nat.mul 49 T) 20)
            (Nat.mul (Nat.sub 2000 (Nat.mul 49 m)) 20)) (r.get k))
          (Nat.add (Nat.mul (Nat.mul (Nat.mul 49 T) base) k)
            (Nat.mul (Nat.sub 2000 (Nat.mul 49 m)) (fUnmIncP r T (Nat.sub 20 T) k))) = true) :
    w.al + w.b * (k : Int) ≤ unmValAt r base m T k := by
  have hk' := leSigned_mp h
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hk'
  rw [fUnm_num_eq r base m T hk] at hk'
  unfold unmValAt
  exact int_le_ediv_of_mul_le (d := 2000 * T) (by omega) hk'

private lemma fUnm_tight_le (r : Row21) (base m T : Nat) (hT : 0 < T) (w : UnmWit)
    (hks : w.ks ≤ 20)
    (h : ltSigned (Nat.mul (intPos w.al) (Nat.mul 2000 T))
          (Nat.mul (intNeg w.al) (Nat.mul 2000 T)) (Nat.mul 2000 T)
          (Nat.mul (intPos w.b) (Nat.mul 2000 T))
          (Nat.mul (intNeg w.b) (Nat.mul 2000 T)) w.ks
          (Nat.mul (Nat.add (Nat.mul (Nat.mul 49 T) 20)
            (Nat.mul (Nat.sub 2000 (Nat.mul 49 m)) 20)) (fget r w.ks))
          (Nat.add (Nat.mul (Nat.mul (Nat.mul 49 T) base) w.ks)
            (Nat.mul (Nat.sub 2000 (Nat.mul 49 m)) (fUnmIncP r T (Nat.sub 20 T) w.ks))) = true) :
    unmValAt r base m T w.ks ≤ w.al + w.b * (w.ks : Int) := by
  rw [fget_eq r hks] at h
  have ht' := ltSigned_mp h
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at ht'
  rw [fUnm_num_eq r base m T hks] at ht'
  unfold unmValAt
  have hd := int_ediv_lt_of_lt_mul (d := 2000 * T) (by omega) ht'
  change _ / ((2000 * T : Nat) : Int) ≤ _
  linarith only [hd]

private lemma fCheckUnmArc_sound (r : Row21) (base m pos : Nat) (w : UnmWit)
    (h : fCheckUnmArc r base m pos w = true) :
    min21 (fun k => unmScoreZ r base m pos k - w.b * Int.ofNat k) = w.al := by
  unfold fCheckUnmArc at h
  obtain ⟨hks_b, hbody⟩ := (Bool.and_eq_true _ _).mp h
  have hks : w.ks ≤ 20 := Nat.ble_eq.mp hks_b
  clear hks_b
  cases hp : Nat.beq pos 0 with
  | true =>
    rw [hp] at hbody
    obtain ⟨hall, htight⟩ := (Bool.and_eq_true _ _).mp hbody
    let st0 : Nat → Nat → Bool := fun k rk =>
      leSigned (Nat.mul (intPos w.al) 2000) (Nat.mul (intNeg w.al) 2000)
        (Nat.mul (intPos w.b) 2000) (Nat.mul (intNeg w.b) 2000) k
        (Nat.mul 980 rk) (Nat.mul (Nat.mul 49 base) k)
    have hstep : ∀ k ≤ 20, st0 k (r.get k) = true := forall21_row r st0 hall
    clear hall
    refine min21_eq_of_bounds hks (fun k hk => ?_) ?_
    · have hk' := leSigned_mp (hstep k hk)
      simp only [Nat.mul_eq] at hk'
      have hnum : ((980 * r.get k : Nat) : Int) - ((49 * base * k : Nat) : Int) =
          49 * (((20 * r.get k : Nat) : Int) - ((k * base : Nat) : Int)) := by
        push_cast; ring
      rw [hnum] at hk'
      have hd := int_le_ediv_of_mul_le (d := 2000) (by omega) hk'
      change w.al + w.b * (k : Int) ≤
        49 * (((20 * r.get k : Nat) : Int) - ((k * base : Nat) : Int)) / (2000 : Int) at hd
      simp only [unmScoreZ, hp, cond_true, Int.ofNat_eq_natCast]
      change w.al ≤ 49 * _ / (2000 : Int) - w.b * (k : Int)
      linarith only [hd]
    · rw [fget_eq r hks] at htight
      have ht := ltSigned_mp htight
      simp only [Nat.mul_eq] at ht
      have hnum : ((980 * r.get w.ks : Nat) : Int) - ((49 * base * w.ks : Nat) : Int) =
          49 * (((20 * r.get w.ks : Nat) : Int) - ((w.ks * base : Nat) : Int)) := by
        push_cast; ring
      rw [hnum] at ht
      have hd := int_ediv_lt_of_lt_mul (d := 2000) (by omega) ht
      change 49 * (((20 * r.get w.ks : Nat) : Int) - ((w.ks * base : Nat) : Int)) / (2000 : Int) <
        w.al + 1 + w.b * (w.ks : Int) at hd
      simp only [unmScoreZ, hp, cond_true, Int.ofNat_eq_natCast]
      change 49 * _ / (2000 : Int) - w.b * (w.ks : Int) ≤ w.al
      linarith only [hd]
  | false =>
    rw [hp] at hbody
    let stT (T : Nat) : Nat → Nat → Bool := fun k rk =>
      leSigned (Nat.mul (intPos w.al) (Nat.mul 2000 T))
        (Nat.mul (intNeg w.al) (Nat.mul 2000 T))
        (Nat.mul (intPos w.b) (Nat.mul 2000 T))
        (Nat.mul (intNeg w.b) (Nat.mul 2000 T)) k
        (Nat.mul (Nat.add (Nat.mul (Nat.mul 49 T) 20)
          (Nat.mul (Nat.sub 2000 (Nat.mul 49 m)) 20)) rk)
        (Nat.add (Nat.mul (Nat.mul (Nat.mul 49 T) base) k)
          (Nat.mul (Nat.sub 2000 (Nat.mul 49 m)) (fUnmIncP r T (Nat.sub 20 T) k)))
    cases hm : Nat.beq m 0 with
    | true =>
      have hm0 : m = 0 := Nat.beq_eq.mp hm
      rw [hm] at hbody
      obtain ⟨hc1, ht1⟩ := (Bool.and_eq_true _ _).mp hbody
      have hs1 : ∀ k ≤ 20, stT 1 k (r.get k) = true := forall21_row r (stT 1) hc1
      clear hc1
      have hhi := fUnm_tight_le r base m 1 (by omega) w hks ht1
      clear ht1
      refine min21_eq_of_bounds hks (fun k hk => ?_) ?_
      · have hlo := fUnm_step_le r base m 1 (by omega) w hk (hs1 k hk)
        rw [hm0] at hlo
        simp only [unmScoreZ, hp, hm, cond_false, cond_true, Int.ofNat_eq_natCast]
        linarith only [hlo]
      · rw [hm0] at hhi
        simp only [unmScoreZ, hp, hm, cond_false, cond_true, Int.ofNat_eq_natCast]
        linarith only [hhi]
    | false =>
      have hmpos : 0 < m := by
        have : m ≠ 0 := fun h => by rw [Nat.beq_eq.mpr h] at hm; cases hm
        exact Nat.pos_of_ne_zero this
      rw [hm] at hbody
      obtain ⟨hc01, htor⟩ := (Bool.and_eq_true _ _).mp hbody
      obtain ⟨hc0, hc1⟩ := (Bool.and_eq_true _ _).mp hc01
      have hs0 : ∀ k ≤ 20, stT m k (r.get k) = true := forall21_row r (stT m) hc0
      have hs1 : ∀ k ≤ 20, stT (m + 1) k (r.get k) = true := forall21_row r (stT (m + 1)) hc1
      clear hc0 hc1
      have ht := (Bool.or_eq_true _ _).mp htor
      clear htor
      refine min21_eq_of_bounds hks (fun k hk => ?_) ?_
      · have a := fUnm_step_le r base m m hmpos w hk (hs0 k hk)
        have b := fUnm_step_le r base m (m + 1) (Nat.succ_pos m) w hk (hs1 k hk)
        simp only [unmScoreZ, hp, hm, cond_false, intMin_eq', Int.ofNat_eq_natCast]
        have ab := le_min a b
        linarith only [ab]
      · simp only [unmScoreZ, hp, hm, cond_false, intMin_eq', Int.ofNat_eq_natCast]
        rcases ht with ht0 | ht1
        · have a := fUnm_tight_le r base m m hmpos w hks ht0
          have mn := min_le_left (unmValAt r base m m w.ks) (unmValAt r base m (m + 1) w.ks)
          linarith only [a, mn]
        · have b := fUnm_tight_le r base m (m + 1) (Nat.succ_pos m) w hks ht1
          have mn := min_le_right (unmValAt r base m m w.ks) (unmValAt r base m (m + 1) w.ks)
          linarith only [b, mn]

private lemma fFoldUnmArcs_eq (ph : Phase8) (m : Nat) :
    ∀ (as : List (Nat × Nat × Nat)) (ws : List UnmWit) (acc : Line3),
      fCheckUnmArcs ph m as ws = true →
      fFoldUnmArcs as ws acc =
        foldArcs (fun tag pos b =>
          let r := ph.get tag
          min21 (fun k => unmScoreZ r ph.base m pos k - b * Int.ofNat k))
          as (ws.map UnmWit.b) acc
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [fCheckUnmArcs] at h
  | _ :: _, [], _, h => by simp [fCheckUnmArcs] at h
  | (tag, pos, wt) :: as, w :: ws, acc, h => by
    simp only [fCheckUnmArcs, Bool.and_eq_true] at h
    simp only [fFoldUnmArcs, List.map_cons, foldArcs]
    rw [fCheckUnmArc_sound _ _ _ _ _ h.1]
    exact fFoldUnmArcs_eq ph m as ws _ h.2

private lemma checkKnotChain_congr {f g : Nat → Line3} :
    ∀ rem j L0 l0 u0,
      (∀ i, j < i → i ≤ j + rem → f i = g i) →
      checkKnotChain f rem j L0 l0 u0 = checkKnotChain g rem j L0 l0 u0
  | 0, _, _, _, _, _ => rfl
  | rem + 1, j, L0, l0, u0, h => by
    simp only [checkKnotChain]
    rw [h (j + 1) (by omega) (by omega)]
    rw [checkKnotChain_congr rem (j + 1) _ _ _ (fun i h1 h2 => h i (by omega) (by omega))]

theorem fCheckUnmSeg_sound {opp1 : Bool} {m : Nat} {allWs : List (List UnmWit)}
    (h : fCheckUnmSeg opp1 m allWs = true) :
    checkUnmSeg opp1 m (allWs.map fun ws => ws.map UnmWit.b) = true := by
  unfold fCheckUnmSeg at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, hchain⟩
  have hk : ∀ j ≤ 11, fCheckUnmKnot opp1 m j (allWs.getD j []) = true := by
    intro j hj
    match j with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
    | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
    | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
    | _ + 12 => omega
  have hgetD : ∀ j, (allWs.map fun ws => ws.map UnmWit.b).getD j [] =
      (allWs.getD j []).map UnmWit.b := by
    intro j
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases allWs[j]? <;> rfl
  have heq : ∀ j ≤ 11, fUnmKnotLine opp1 (allWs.getD j []) =
      unmKnotLine opp1 m j ((allWs.map fun ws => ws.map UnmWit.b).getD j []) := by
    intro j hj
    rw [hgetD j]
    unfold fUnmKnotLine unmKnotLine
    rw [fFoldUnmArcs_eq (getPhase j) m _ _ _ (hk j hj)]
  unfold checkUnmSeg checkAllKnots at *
  dsimp only at hchain ⊢
  rw [← heq 0 (by omega),
      ← checkKnotChain_congr
        (f := fun j => fUnmKnotLine opp1 (allWs.getD j []))
        (g := fun j => unmKnotLine opp1 m j ((allWs.map fun ws => ws.map UnmWit.b).getD j []))
        11 0 _ _ _ (fun i _ hi => heq i (by omega))]
  exact hchain

/-! ### Marked equivalence -/

private lemma fPostHi_eq (g : Row21) {D T m : Nat} (hTD : T ≤ D) (hm : m ≤ 20) (pos : Nat) :
    fPostHi g D T (D - T) pos m = mkPostHi g D T (D - T) pos m := by
  unfold fPostHi mkPostHi
  cases hp : Nat.beq pos 0 with
  | true =>
    simp only [cond_true, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
    have hidx : D * m + T * (20 - m) ≤ 20 * D := by
      have : T * (20 - m) ≤ D * (20 - m) := Nat.mul_le_mul_right _ hTD
      have : D * m + D * (20 - m) = 20 * D := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hm, Nat.mul_comm]
      omega
    rw [fblend_eq g D _ hidx]
  | false =>
    simp only [cond_false, Nat.add_eq, Nat.mul_eq, nmin_eq]
    rw [fblend_eq g (D - T) _ (Nat.min_le_right _ _)]

private lemma fGainP_sub_eq (D T pos m : Nat) :
    (fGainP (5000000000 * D) D T pos m : Int) - ((29400000000 * D * T : Nat) : Int) =
      mkGainRaw D T pos m := by
  unfold fGainP mkGainRaw
  cases Nat.beq pos 0 <;>
    simp only [cond_true, cond_false, Nat.mul_eq, Nat.sub_eq, nmin_eq, Int.ofNat_eq_natCast] <;>
    push_cast <;> ring

private lemma minLoop4_projs (g : Nat → Int4) :
    ∀ n acc,
      (minLoop4 g n acc).x0 = minLoop (fun m => (g m).x0) n acc.x0 ∧
      (minLoop4 g n acc).x1 = minLoop (fun m => (g m).x1) n acc.x1 ∧
      (minLoop4 g n acc).x2 = minLoop (fun m => (g m).x2) n acc.x2 ∧
      (minLoop4 g n acc).x3 = minLoop (fun m => (g m).x3) n acc.x3
  | 0, _ => ⟨rfl, rfl, rfl, rfl⟩
  | n + 1, acc => minLoop4_projs g n (Int4.min acc (g (n + 1)))

private noncomputable def mkStepFn (D T0 T1 X0 X1 s0 s1 al0 al1 c0 c1 DD D5e9 gvN0 gvN1 : Nat)
    (g0 g1 : Row21) (pos : Nat) (w : MkWit)
    (m f0m f1m ft0m ft1m : Nat) : Bool :=
  let t0z := Nat.beq T0 0
  let a0P := Nat.mul (intPos w.al0) DD; let a0N := Nat.mul (intNeg w.al0) DD
  let a1P := Nat.mul (intPos w.al1) DD; let a1N := Nat.mul (intNeg w.al1) DD
  let a2P := Nat.mul (intPos w.al2) DD; let a2N := Nat.mul (intNeg w.al2) DD
  let a3P := Nat.mul (intPos w.al3) DD; let a3N := Nat.mul (intNeg w.al3) DD
  let b0P := Nat.mul (intPos w.b0) DD; let b0N := Nat.mul (intNeg w.b0) DD
  let b1P := Nat.mul (intPos w.b1) DD; let b1N := Nat.mul (intNeg w.b1) DD
  let b2P := Nat.mul (intPos w.b2) DD; let b2N := Nat.mul (intNeg w.b2) DD
  let b3P := Nat.mul (intPos w.b3) DD; let b3N := Nat.mul (intNeg w.b3) DD
  let gvN1' := Nat.add (Nat.mul 2 gvN0) gvN1
  let gvN2' := Nat.add gvN0 (Nat.mul 2 gvN1)
  let gP0 := fGainP D5e9 D T0 pos m
  let gP1 := fGainP D5e9 D T1 pos m
  let H00 := Nat.add (Nat.mul c0 f0m) (Nat.mul al0 ft0m)
  let H01 := Nat.add (Nat.mul c0 f1m) (Nat.mul al0 ft1m)
  let H10 := Nat.add (Nat.mul c1 f0m) (Nat.mul al1 ft0m)
  let H11 := Nat.add (Nat.mul c1 f1m) (Nat.mul al1 ft1m)
  let P00 := fPostHi g0 D T0 X0 pos m
  let P01 := fPostHi g1 D T0 X0 pos m
  let P10 := fPostHi g0 D T1 X1 pos m
  let P11 := fPostHi g1 D T1 X1 pos m
  let Pm := Nat.add P01 P10
  let ok0 := Bool.rec
    (leSigned a0P a0N b0P b0N m (Nat.add gP0 H00) (Nat.add gvN0 (Nat.mul s0 P00)))
    true t0z
  let ok1 := leSigned a1P a1N b1P b1N m
    (Nat.add (Nat.add (Nat.mul 2 gP0) gP1) (Nat.add (Nat.add H00 H01) H10))
    (Nat.add gvN1' (Nat.add (Nat.mul s0 Pm) (Nat.mul s1 P00)))
  let ok2 := leSigned a2P a2N b2P b2N m
    (Nat.add (Nat.add gP0 (Nat.mul 2 gP1)) (Nat.add (Nat.add H01 H10) H11))
    (Nat.add gvN2' (Nat.add (Nat.mul s0 P11) (Nat.mul s1 Pm)))
  let ok3 := leSigned a3P a3N b3P b3N m
    (Nat.add gP1 H11) (Nat.add gvN1 (Nat.mul s1 P11))
  ok0 && ok1 && ok2 && ok3

private lemma fCheckMkArc_raw0 {D T0 T1 : Nat} (hT0 : T0 ≤ D)
    (al0 al1 : Nat) (f0 f1 ft0 ft1 g0 g1 : Row21) (pos : Nat) (b : Int4)
    {m : Nat} (hm : m ≤ 20) (htz : Nat.beq T0 0 = false) :
    ((fGainP (5000000000 * D) D T0 pos m +
        ((100 * D * D - al0) * f0.get m + al0 * ft0.get m) : Nat) : Int) -
      ((29400000000 * D * T0 + (100 * D - 49 * T0) * fPostHi g0 D T0 (D - T0) pos m : Nat) : Int) =
    (mkArcAt D T0 T1 (D - T0) (D - T1) (100 * D - 49 * T0) (100 * D - 49 * T1)
      al0 al1 (100 * D * D) f0 f1 ft0 ft1 g0 g1 pos b m).x0 +
      b.x0 * (m : Int) * ((100 * D * D : Nat) : Int) := by
  simp only [mkArcAt, htz, cond_false, Int.ofNat_eq_natCast]
  rw [← fPostHi_eq g0 hT0 hm pos, ← fGainP_sub_eq D T0 pos m]
  push_cast; ring

private lemma fCheckMkArc_raw1 {D T0 T1 : Nat} (hT0 : T0 ≤ D) (hT1 : T1 ≤ D)
    (al0 al1 : Nat) (f0 f1 ft0 ft1 g0 g1 : Row21) (pos : Nat) (b : Int4)
    {m : Nat} (hm : m ≤ 20) :
    ((2 * fGainP (5000000000 * D) D T0 pos m + fGainP (5000000000 * D) D T1 pos m +
        ((100 * D * D - al0) * f0.get m + al0 * ft0.get m +
          ((100 * D * D - al0) * f1.get m + al0 * ft1.get m) +
          ((100 * D * D - al1) * f0.get m + al1 * ft0.get m)) : Nat) : Int) -
      ((2 * (29400000000 * D * T0) + 29400000000 * D * T1 +
        ((100 * D - 49 * T0) * (fPostHi g1 D T0 (D - T0) pos m + fPostHi g0 D T1 (D - T1) pos m) +
          (100 * D - 49 * T1) * fPostHi g0 D T0 (D - T0) pos m) : Nat) : Int) =
    (mkArcAt D T0 T1 (D - T0) (D - T1) (100 * D - 49 * T0) (100 * D - 49 * T1)
      al0 al1 (100 * D * D) f0 f1 ft0 ft1 g0 g1 pos b m).x1 +
      b.x1 * (m : Int) * ((100 * D * D : Nat) : Int) := by
  simp only [mkArcAt, Int.ofNat_eq_natCast]
  rw [← fPostHi_eq g0 hT0 hm pos, ← fPostHi_eq g1 hT0 hm pos, ← fPostHi_eq g0 hT1 hm pos,
      ← fGainP_sub_eq D T0 pos m, ← fGainP_sub_eq D T1 pos m]
  push_cast; ring

private lemma fCheckMkArc_raw2 {D T0 T1 : Nat} (hT0 : T0 ≤ D) (hT1 : T1 ≤ D)
    (al0 al1 : Nat) (f0 f1 ft0 ft1 g0 g1 : Row21) (pos : Nat) (b : Int4)
    {m : Nat} (hm : m ≤ 20) :
    ((fGainP (5000000000 * D) D T0 pos m + 2 * fGainP (5000000000 * D) D T1 pos m +
        ((100 * D * D - al0) * f1.get m + al0 * ft1.get m +
          ((100 * D * D - al1) * f0.get m + al1 * ft0.get m) +
          ((100 * D * D - al1) * f1.get m + al1 * ft1.get m)) : Nat) : Int) -
      ((29400000000 * D * T0 + 2 * (29400000000 * D * T1) +
        ((100 * D - 49 * T0) * fPostHi g1 D T1 (D - T1) pos m +
          (100 * D - 49 * T1) * (fPostHi g1 D T0 (D - T0) pos m + fPostHi g0 D T1 (D - T1) pos m)) : Nat) : Int) =
    (mkArcAt D T0 T1 (D - T0) (D - T1) (100 * D - 49 * T0) (100 * D - 49 * T1)
      al0 al1 (100 * D * D) f0 f1 ft0 ft1 g0 g1 pos b m).x2 +
      b.x2 * (m : Int) * ((100 * D * D : Nat) : Int) := by
  simp only [mkArcAt, Int.ofNat_eq_natCast]
  rw [← fPostHi_eq g1 hT1 hm pos, ← fPostHi_eq g1 hT0 hm pos, ← fPostHi_eq g0 hT1 hm pos,
      ← fGainP_sub_eq D T0 pos m, ← fGainP_sub_eq D T1 pos m]
  push_cast; ring

private lemma fCheckMkArc_raw3 {D T0 T1 : Nat} (hT1 : T1 ≤ D)
    (al0 al1 : Nat) (f0 f1 ft0 ft1 g0 g1 : Row21) (pos : Nat) (b : Int4)
    {m : Nat} (hm : m ≤ 20) :
    ((fGainP (5000000000 * D) D T1 pos m +
        ((100 * D * D - al1) * f1.get m + al1 * ft1.get m) : Nat) : Int) -
      ((29400000000 * D * T1 + (100 * D - 49 * T1) * fPostHi g1 D T1 (D - T1) pos m : Nat) : Int) =
    (mkArcAt D T0 T1 (D - T0) (D - T1) (100 * D - 49 * T0) (100 * D - 49 * T1)
      al0 al1 (100 * D * D) f0 f1 ft0 ft1 g0 g1 pos b m).x3 +
      b.x3 * (m : Int) * ((100 * D * D : Nat) : Int) := by
  simp only [mkArcAt, Int.ofNat_eq_natCast]
  rw [← fPostHi_eq g1 hT1 hm pos, ← fGainP_sub_eq D T1 pos m]
  push_cast; ring

private lemma fCheckMkArc_elim (D T0 T1 X0 X1 s0 s1 al0 al1 c0 c1 DD D5 gvN0 gvN1 : Nat)
    (f0 f1 ft0 ft1 g0 g1 : Row21) (pos : Nat) (w : MkWit)
    (h : fCheckMkArc D T0 T1 X0 X1 s0 s1 al0 al1 c0 c1 DD D5 gvN0 gvN1
      f0 f1 ft0 ft1 g0 g1 pos w = true) :
    (∀ m ≤ 20, mkStepFn D T0 T1 X0 X1 s0 s1 al0 al1 c0 c1 DD D5 gvN0 gvN1 g0 g1 pos w
      m (f0.get m) (f1.get m) (ft0.get m) (ft1.get m) = true) ∧
    (Bool.rec (motive := fun _ => Bool)
      (Nat.ble w.k0 20 &&
        ltSigned (Nat.mul (intPos w.al0) DD) (Nat.mul (intNeg w.al0) DD) DD
          (Nat.mul (intPos w.b0) DD) (Nat.mul (intNeg w.b0) DD) w.k0
          (Nat.add (fGainP D5 D T0 pos w.k0)
            (Nat.add (Nat.mul c0 (fget f0 w.k0)) (Nat.mul al0 (fget ft0 w.k0))))
          (Nat.add gvN0 (Nat.mul s0 (fPostHi g0 D T0 X0 pos w.k0))))
      (intEq w.al0 0) (Nat.beq T0 0)) = true ∧
    (Nat.ble w.k1 20 &&
      ltSigned (Nat.mul (intPos w.al1) DD) (Nat.mul (intNeg w.al1) DD) DD
        (Nat.mul (intPos w.b1) DD) (Nat.mul (intNeg w.b1) DD) w.k1
        (Nat.add (Nat.add (Nat.mul 2 (fGainP D5 D T0 pos w.k1)) (fGainP D5 D T1 pos w.k1))
          (Nat.add (Nat.add (Nat.add (Nat.mul c0 (fget f0 w.k1)) (Nat.mul al0 (fget ft0 w.k1)))
            (Nat.add (Nat.mul c0 (fget f1 w.k1)) (Nat.mul al0 (fget ft1 w.k1))))
            (Nat.add (Nat.mul c1 (fget f0 w.k1)) (Nat.mul al1 (fget ft0 w.k1)))))
        (Nat.add (Nat.add (Nat.mul 2 gvN0) gvN1)
          (Nat.add (Nat.mul s0 (Nat.add (fPostHi g1 D T0 X0 pos w.k1) (fPostHi g0 D T1 X1 pos w.k1)))
            (Nat.mul s1 (fPostHi g0 D T0 X0 pos w.k1))))) = true ∧
    (Nat.ble w.k2 20 &&
      ltSigned (Nat.mul (intPos w.al2) DD) (Nat.mul (intNeg w.al2) DD) DD
        (Nat.mul (intPos w.b2) DD) (Nat.mul (intNeg w.b2) DD) w.k2
        (Nat.add (Nat.add (fGainP D5 D T0 pos w.k2) (Nat.mul 2 (fGainP D5 D T1 pos w.k2)))
          (Nat.add (Nat.add (Nat.add (Nat.mul c0 (fget f1 w.k2)) (Nat.mul al0 (fget ft1 w.k2)))
            (Nat.add (Nat.mul c1 (fget f0 w.k2)) (Nat.mul al1 (fget ft0 w.k2))))
            (Nat.add (Nat.mul c1 (fget f1 w.k2)) (Nat.mul al1 (fget ft1 w.k2)))))
        (Nat.add (Nat.add gvN0 (Nat.mul 2 gvN1))
          (Nat.add (Nat.mul s0 (fPostHi g1 D T1 X1 pos w.k2))
            (Nat.mul s1 (Nat.add (fPostHi g1 D T0 X0 pos w.k2) (fPostHi g0 D T1 X1 pos w.k2)))))) = true ∧
    (Nat.ble w.k3 20 &&
      ltSigned (Nat.mul (intPos w.al3) DD) (Nat.mul (intNeg w.al3) DD) DD
        (Nat.mul (intPos w.b3) DD) (Nat.mul (intNeg w.b3) DD) w.k3
        (Nat.add (fGainP D5 D T1 pos w.k3)
          (Nat.add (Nat.mul c1 (fget f1 w.k3)) (Nat.mul al1 (fget ft1 w.k3))))
        (Nat.add gvN1 (Nat.mul s1 (fPostHi g1 D T1 X1 pos w.k3)))) = true := by
  have h012 := (Bool.and_eq_true _ _).mp h
  have h01 := (Bool.and_eq_true _ _).mp h012.1
  have h0 := (Bool.and_eq_true _ _).mp h01.1
  have hs := (Bool.and_eq_true _ _).mp h0.1
  exact ⟨forall21_row4 f0 f1 ft0 ft1
    (mkStepFn D T0 T1 X0 X1 s0 s1 al0 al1 c0 c1 DD D5 gvN0 gvN1 g0 g1 pos w) hs.1,
    hs.2, h0.2, h01.2, h012.2⟩

private lemma fCheckMkArc_sound {D T0 T1 : Nat} (hD : 0 < D) (hT0 : T0 ≤ D) (hT1 : T1 ≤ D)
    (al0 al1 : Nat) (f0 f1 ft0 ft1 g0 g1 : Row21) (pos : Nat) (w : MkWit)
    (h : fCheckMkArc D T0 T1 (D - T0) (D - T1) (100 * D - 49 * T0) (100 * D - 49 * T1)
      al0 al1 (100 * D * D - al0) (100 * D * D - al1) (100 * D * D)
      (5000000000 * D) (29400000000 * D * T0) (29400000000 * D * T1)
      f0 f1 ft0 ft1 g0 g1 pos w = true) :
    let DD := 100 * D * D
    let mn := min21_4 (mkArcAt D T0 T1 (D - T0) (D - T1) (100 * D - 49 * T0) (100 * D - 49 * T1)
      al0 al1 DD f0 f1 ft0 ft1 g0 g1 pos ⟨w.b0, w.b1, w.b2, w.b3⟩)
    (⟨cond (Nat.beq T0 0) 0 (mn.x0 / Int.ofNat DD),
      mn.x1 / Int.ofNat DD, mn.x2 / Int.ofNat DD, mn.x3 / Int.ofNat DD⟩ : Int4) =
      ⟨w.al0, w.al1, w.al2, w.al3⟩ := by
  have hDD : 0 < 100 * D * D := Nat.mul_pos (Nat.mul_pos (by omega) hD) hD
  obtain ⟨hstep, ht0, ht1, ht2, ht3⟩ := fCheckMkArc_elim _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    f0 f1 ft0 ft1 g0 g1 pos w h
  let b : Int4 := ⟨w.b0, w.b1, w.b2, w.b3⟩
  let g := mkArcAt D T0 T1 (D - T0) (D - T1) (100 * D - 49 * T0) (100 * D - 49 * T1)
    al0 al1 (100 * D * D) f0 f1 ft0 ft1 g0 g1 pos b
  obtain ⟨hp0, hp1, hp2, hp3⟩ := minLoop4_projs g 20 (g 0)
  have he0 : cond (Nat.beq T0 0) 0 ((min21_4 g).x0 / Int.ofNat (100 * D * D)) = w.al0 := by
    cases htz : Nat.beq T0 0 with
    | true =>
      rw [htz] at ht0
      dsimp only [cond_true] at ht0 ⊢
      cases ha : w.al0 with
      | ofNat n =>
        rw [ha] at ht0
        have hn : n = 0 := Nat.beq_eq.mp ht0
        simp [hn]
      | negSucc n =>
        rw [ha] at ht0; cases ht0
    | false =>
      rw [htz] at ht0
      obtain ⟨hk0b, hlt0⟩ := (Bool.and_eq_true _ _).mp ht0
      have hk0 : w.k0 ≤ 20 := Nat.ble_eq.mp hk0b
      simp only [cond_false, min21_4, hp0]
      refine min21_ediv_eq hDD hk0 (fun m hm => ?_) ?_
      · have hs := hstep m hm
        unfold mkStepFn at hs
        simp only [Bool.and_eq_true] at hs
        have hs0 := hs.1.1.1
        rw [htz] at hs0
        have hle := leSigned_mp hs0
        simp only [Nat.add_eq, Nat.mul_eq] at hle
        rw [fCheckMkArc_raw0 (T1 := T1) hT0 al0 al1 f0 f1 ft0 ft1 g0 g1 pos b hm htz] at hle
        change w.al0 * ((100 * D * D : Nat) : Int) ≤ (g m).x0
        linarith only [hle]
      · rw [fget_eq f0 hk0, fget_eq ft0 hk0] at hlt0
        have hlt := ltSigned_mp hlt0
        simp only [Nat.add_eq, Nat.mul_eq] at hlt
        rw [fCheckMkArc_raw0 (T1 := T1) hT0 al0 al1 f0 f1 ft0 ft1 g0 g1 pos b hk0 htz] at hlt
        change (g w.k0).x0 < (w.al0 + 1) * ((100 * D * D : Nat) : Int)
        linarith only [hlt]
  have he1 : (min21_4 g).x1 / Int.ofNat (100 * D * D) = w.al1 := by
    obtain ⟨hk1b, hlt1⟩ := (Bool.and_eq_true _ _).mp ht1
    have hk1 : w.k1 ≤ 20 := Nat.ble_eq.mp hk1b
    simp only [min21_4, hp1]
    refine min21_ediv_eq hDD hk1 (fun m hm => ?_) ?_
    · have hs := hstep m hm
      unfold mkStepFn at hs
      simp only [Bool.and_eq_true] at hs
      have hle := leSigned_mp hs.1.1.2
      simp only [Nat.add_eq, Nat.mul_eq] at hle
      rw [fCheckMkArc_raw1 hT0 hT1 al0 al1 f0 f1 ft0 ft1 g0 g1 pos b hm] at hle
      change w.al1 * ((100 * D * D : Nat) : Int) ≤ (g m).x1
      linarith only [hle]
    · rw [fget_eq f0 hk1, fget_eq f1 hk1, fget_eq ft0 hk1, fget_eq ft1 hk1] at hlt1
      have hlt := ltSigned_mp hlt1
      simp only [Nat.add_eq, Nat.mul_eq] at hlt
      rw [fCheckMkArc_raw1 hT0 hT1 al0 al1 f0 f1 ft0 ft1 g0 g1 pos b hk1] at hlt
      change (g w.k1).x1 < (w.al1 + 1) * ((100 * D * D : Nat) : Int)
      linarith only [hlt]
  have he2 : (min21_4 g).x2 / Int.ofNat (100 * D * D) = w.al2 := by
    obtain ⟨hk2b, hlt2⟩ := (Bool.and_eq_true _ _).mp ht2
    have hk2 : w.k2 ≤ 20 := Nat.ble_eq.mp hk2b
    simp only [min21_4, hp2]
    refine min21_ediv_eq hDD hk2 (fun m hm => ?_) ?_
    · have hs := hstep m hm
      unfold mkStepFn at hs
      simp only [Bool.and_eq_true] at hs
      have hle := leSigned_mp hs.1.2
      simp only [Nat.add_eq, Nat.mul_eq] at hle
      rw [fCheckMkArc_raw2 hT0 hT1 al0 al1 f0 f1 ft0 ft1 g0 g1 pos b hm] at hle
      change w.al2 * ((100 * D * D : Nat) : Int) ≤ (g m).x2
      linarith only [hle]
    · rw [fget_eq f0 hk2, fget_eq f1 hk2, fget_eq ft0 hk2, fget_eq ft1 hk2] at hlt2
      have hlt := ltSigned_mp hlt2
      simp only [Nat.add_eq, Nat.mul_eq] at hlt
      rw [fCheckMkArc_raw2 hT0 hT1 al0 al1 f0 f1 ft0 ft1 g0 g1 pos b hk2] at hlt
      change (g w.k2).x2 < (w.al2 + 1) * ((100 * D * D : Nat) : Int)
      linarith only [hlt]
  have he3 : (min21_4 g).x3 / Int.ofNat (100 * D * D) = w.al3 := by
    obtain ⟨hk3b, hlt3⟩ := (Bool.and_eq_true _ _).mp ht3
    have hk3 : w.k3 ≤ 20 := Nat.ble_eq.mp hk3b
    simp only [min21_4, hp3]
    refine min21_ediv_eq hDD hk3 (fun m hm => ?_) ?_
    · have hs := hstep m hm
      unfold mkStepFn at hs
      simp only [Bool.and_eq_true] at hs
      have hle := leSigned_mp hs.2
      simp only [Nat.add_eq, Nat.mul_eq] at hle
      rw [fCheckMkArc_raw3 (T0 := T0) hT1 al0 al1 f0 f1 ft0 ft1 g0 g1 pos b hm] at hle
      change w.al3 * ((100 * D * D : Nat) : Int) ≤ (g m).x3
      linarith only [hle]
    · rw [fget_eq f1 hk3, fget_eq ft1 hk3] at hlt3
      have hlt := ltSigned_mp hlt3
      simp only [Nat.add_eq, Nat.mul_eq] at hlt
      rw [fCheckMkArc_raw3 (T0 := T0) hT1 al0 al1 f0 f1 ft0 ft1 g0 g1 pos b hk3] at hlt
      change (g w.k3).x3 < (w.al3 + 1) * ((100 * D * D : Nat) : Int)
      linarith only [hlt]
  dsimp only
  change (⟨cond (Nat.beq T0 0) 0 ((min21_4 g).x0 / Int.ofNat (100 * D * D)),
    (min21_4 g).x1 / Int.ofNat (100 * D * D), (min21_4 g).x2 / Int.ofNat (100 * D * D),
    (min21_4 g).x3 / Int.ofNat (100 * D * D)⟩ : Int4) = _
  rw [he0, he1, he2, he3]

private lemma fFoldMkArcs_eq {D T0 T1 : Nat} (hD : 0 < D) (hT0 : T0 ≤ D) (hT1 : T1 ≤ D)
    (al0 al1 : Nat) (F0 F1 G0 G1 : Phase8) :
    ∀ (as : List (Nat × Nat × Nat)) (ws : List MkWit) (acc : EdgeLines),
      fCheckMkArcs D T0 T1 (D - T0) (D - T1) (100 * D - 49 * T0) (100 * D - 49 * T1)
        al0 al1 (100 * D * D - al0) (100 * D * D - al1) (100 * D * D)
        (5000000000 * D) (29400000000 * D * T0) (29400000000 * D * T1)
        F0 F1 G0 G1 as ws = true →
      fFoldMkArcs as ws acc =
        foldArcs4 (fun tag pos b =>
          let tagPos := 2 * (tag / 2) + pos
          let mn := min21_4 (mkArcAt D T0 T1 (D - T0) (D - T1)
            (100 * D - 49 * T0) (100 * D - 49 * T1) al0 al1 (100 * D * D)
            (F0.get tag) (F1.get tag) (F0.get tagPos) (F1.get tagPos)
            (G0.get tag) (G1.get tag) pos b)
          ⟨cond (Nat.beq T0 0) 0 (mn.x0 / Int.ofNat (100 * D * D)),
           mn.x1 / Int.ofNat (100 * D * D), mn.x2 / Int.ofNat (100 * D * D),
           mn.x3 / Int.ofNat (100 * D * D)⟩)
          as (ws.map fun w => ⟨w.b0, w.b1, w.b2, w.b3⟩) acc
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [fCheckMkArcs] at h
  | _ :: _, [], _, h => by simp [fCheckMkArcs] at h
  | (tag, pos, wt) :: as, w :: ws, acc, h => by
    simp only [fCheckMkArcs, Bool.and_eq_true] at h
    simp only [fFoldMkArcs, List.map_cons, foldArcs4]
    have ha := fCheckMkArc_sound hD hT0 hT1 al0 al1
      (F0.get tag) (F1.get tag) (F0.get (2 * (tag / 2) + pos)) (F1.get (2 * (tag / 2) + pos))
      (G0.get tag) (G1.get tag) pos w h.1
    dsimp only at ha
    rw [ha]
    exact fFoldMkArcs_eq hD hT0 hT1 al0 al1 F0 F1 G0 G1 as ws _ h.2

theorem fCheckMkEdge_sound {opp1 : Bool} {j : Nat} {s : EdgeSummary}
    {jp : Nat} {ws : List MkWit}
    (h : fCheckMkEdge opp1 j s jp ws = true) :
    checkMkEdge opp1 j s jp (ws.map fun w => ⟨w.b0, w.b1, w.b2, w.b3⟩) = true := by
  unfold fCheckMkEdge at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD, hT01⟩, hT1D⟩, hq0⟩, hq1⟩, hp0⟩, hp1⟩, hl0⟩, hu0⟩, hl1⟩, hu1⟩, hbeq⟩, harcs⟩
  have hDpos : 0 < s.D := Nat.ble_eq.mp hD
  have hT1 : s.T1 ≤ s.D := Nat.ble_eq.mp hT1D
  have hT0 : s.T0 ≤ s.D := (Nat.ble_eq.mp hT01).trans hT1
  have hal : ∀ T X, (Bool.rec (motive := fun _ => Nat) 0 (Nat.mul (Nat.mul 330 T) X) opp1) =
      cond opp1 (330 * T * X) 0 := fun _ _ => by cases opp1 <;> rfl
  simp only [hal] at harcs
  simp only [finterpPhase_eq, finterpPost_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq] at hbeq harcs
  unfold checkMkEdge computeMkEdge
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD, hT01⟩, hT1D⟩, hq0⟩, hq1⟩, hp0⟩, hp1⟩, hl0⟩, hu0⟩, hl1⟩, hu1⟩, ?_⟩
  rw [← fFoldMkArcs_eq hDpos hT0 hT1 _ _ _ _ _ _ _ _ _ harcs]
  exact hbeq

theorem fAllEdgeChecked_sound {opp1 : Bool} {j : Nat} :
    ∀ {es : List EdgeSummary}, FAllEdgeChecked opp1 j es → AllEdgeChecked opp1 j es := by
  intro es
  induction es with
  | nil => intro _; exact trivial
  | cons s ss ih =>
    intro h
    exact And.intro
      (Exists.elim h.1 fun jp hjp =>
        Exists.elim hjp fun ws hws =>
          Exists.intro jp (Exists.intro _ (fCheckMkEdge_sound hws)))
      (ih h.2)

end UL.Proof_clm_e1
