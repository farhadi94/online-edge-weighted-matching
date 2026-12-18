import UL.Proof.clm_v5.SoundBridge
import UL.Proof.clm_c_lower_hull_rounding
import UL.Proof.lem_4_2
import UL.Proof.lem_5_1
import UL.Proof.clm_4_1
set_option autoImplicit false

/-!
# Soundness of `evaluate` (port of `marked.cpp`)

`evaluate_sound`: if `evaluate paperCtx law a b ph = some faces`, every face of `faces` is a valid
face (`FaceValid`) of the cell `[a, b]` along the phase line `ph`.  The per-arc value rows, constant
terms and exposure statistics enter only through `ValsOK`, the bundle of the statements
`expStats_sound`, `arcVals_sound`, `constTerms_sound` of `BridgeVals.lean`.

Structure:
* mesh interpolation `ip` and the per-arc split bound `arc_bound`, from Claim C.10
  (`clm_c_lower_hull_rounding`) applied to a single arc with weight 1;
* `agg_bound`: the aggregated, floor-divided splits and any support lines of them bound the
  arc-weighted score (no relation between the weights and the missing mass is needed);
* `lowerHull_eq`, `support_spec`, `add_spec`: the port's `lowerHull`, `Dual.support`, `Spline.add`;
* `group_spec`, `evaluate_spec`: the loops of `addArcGroup` and `evaluate`.
-/

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace Eval
open _root_.UL.ClmCLowerHullRounding (hullEnv splineSplitH splineSplitG adjPairs segLine segSlope
  lowerHullIntRev popBadInt)

theorem claimC10 : S_clm_c_lower_hull_rounding.{0} :=
  P_clm_c_lower_hull_rounding (P_lem_4_2.{0} P_clm_4_1) (P_lem_5_1.{0} P_clm_4_1 (P_lem_4_2.{0} P_clm_4_1))

/-! ## Interpolation of mesh functions on `[0, 20]` -/

noncomputable def ip (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  (1 - (x - (min 19 ⌊x⌋₊ : ℕ))) * f (min 19 ⌊x⌋₊) + (x - (min 19 ⌊x⌋₊ : ℕ)) * f (min 19 ⌊x⌋₊ + 1)

theorem exists_ip {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 20) :
    ∃ (j : ℕ) (θ : ℝ), j ≤ 19 ∧ 0 ≤ θ ∧ θ ≤ 1 ∧ x = j + θ ∧
      ∀ f : ℕ → ℝ, ip f x = (1 - θ) * f j + θ * f (j + 1) := by
  refine ⟨min 19 ⌊x⌋₊, x - (min 19 ⌊x⌋₊ : ℕ), min_le_left _ _, ?_, ?_, by ring, fun f => rfl⟩
  · have h := Nat.floor_le h0
    have : ((min 19 ⌊x⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast min_le_right _ _
    linarith
  · rcases le_total 19 ⌊x⌋₊ with h | h
    · rw [min_eq_left h]; push_cast; linarith
    · rw [min_eq_right h]; have := Nat.lt_floor_add_one x; linarith

theorem ip_mono {f : ℕ → ℝ} (hf : ∀ a b, a ≤ b → b ≤ 20 → f a ≤ f b) {x y : ℝ} (h0 : 0 ≤ x)
    (hxy : x ≤ y) (h1 : y ≤ 20) : ip f x ≤ ip f y := by
  obtain ⟨j, θ, hj, t0, t1, rfl, e⟩ := exists_ip h0 (hxy.trans h1)
  obtain ⟨i, η, hi, s0, s1, rfl, e'⟩ := exists_ip (h0.trans hxy) h1
  rw [e, e']
  have a1 := hf j (j + 1) (by omega) (by omega)
  have a2 := hf i (i + 1) (by omega) (by omega)
  rcases lt_trichotomy j i with h | h | h
  · have := hf (j + 1) i (by omega) (by omega)
    nlinarith
  · subst h
    have : θ ≤ η := by linarith
    nlinarith
  · have h2 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    have e1 : θ = 0 := by linarith
    have e2 : η = 1 := by linarith
    have : i + 1 = j := by
      have : ((i + 1 : ℕ) : ℝ) = j := by push_cast; linarith
      exact_mod_cast this
    subst e1 e2 this
    simp

theorem ip_le {f g : ℕ → ℝ} (h : ∀ j ≤ 20, f j ≤ g j) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 20) :
    ip f x ≤ ip g x := by
  obtain ⟨j, θ, hj, t0, t1, rfl, e⟩ := exists_ip h0 h1
  rw [e, e]
  have a1 := h j (by omega)
  have a2 := h (j + 1) (by omega)
  nlinarith

theorem ip_add (f g : ℕ → ℝ) (x : ℝ) : ip (fun j => f j + g j) x = ip f x + ip g x := by
  unfold ip; ring

theorem ip_affine (a b : ℝ) (x : ℝ) : ip (fun j => a + b * j) x = a + b * x := by
  unfold ip; push_cast; ring

theorem ip_mul (c : ℝ) (f : ℕ → ℝ) (x : ℝ) : ip (fun j => c * f j) x = c * ip f x := by
  unfold ip; ring

theorem ip_sum {α : Type} (l : List α) (F : α → ℕ → ℝ) (x : ℝ) :
    ip (fun j => (l.map fun a => F a j).sum) x = (l.map fun a => ip (F a) x).sum := by
  induction l with
  | nil => simp [ip]
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [ip_add, ih]

/-! ## The split of one arc -/

/-- The hull of the port's rows as a list (left to right). -/
noncomputable def hullL (v : ℕ → ℤ) : List ℕ := ClmCLowerHullRounding.lowerHull (fun k => (v k : ℝ)) 20
noncomputable def HH (v : ℕ → ℤ) : ℕ → ℤ := splineSplitH v 20 (hullL v)
noncomputable def GG' (v : ℕ → ℤ) : ℕ → ℤ := splineSplitG v 20 (hullL v)

theorem arc_split (v : ℕ → ℤ) : ∃ G1 G2 e : ℕ → ℝ,
    (∀ j ≤ 20, (HH v j : ℝ) ≤ G1 j) ∧ (∀ j ≤ 20, (GG' v j : ℝ) ≤ G2 j) ∧
    (∀ j ≤ 20, G1 j + G2 j = e j) ∧ (∀ j ≤ 20, e j ≤ v j) ∧
    (∀ a b, a ≤ b → b ≤ 20 → G1 a ≤ G1 b) ∧ (∀ a b, a ≤ b → b ≤ 20 → G2 b ≤ G2 a) ∧
    (∀ j < 20, ∀ m : ℕ, m ≤ 20 → e j + (e (j + 1) - e j) * ((m : ℝ) - j) ≤ e m) := by
  have key := claimC10.2.1.1 20 (by norm_num) 1 (by norm_num) 1 (by norm_num) (ι := Unit) (fun _ => 1)
    (by simp) (fun _ k => (v k : ℝ)) (fun _ => v) (by simp) 0 0 0 0 (by simp) (by simp)
  have conv := (claimC10.1 20 (by norm_num) (fun k => (v k : ℝ))).2.1
  obtain ⟨⟨js, hjs⟩, key⟩ := key
  obtain ⟨hs, hmin⟩ := hjs ()
  have hk := (key js hjs).2.2.2.1
  clear key hjs
  simp only [Int.cast_one, div_one, Nat.cast_one, one_mul, Finset.univ_unique, Finset.sum_singleton,
    mul_zero, add_zero, Nat.cast_ofNat, Int.zero_ediv, Int.ediv_one] at hk hmin
  change ∀ k ≤ 20, _ ≤ hullEnv _ _ (20 * max (_ / 20) ((js () : ℝ) / 20)) ∧
    _ ≤ hullEnv _ _ (20 * min (_ / 20) ((js () : ℝ) / 20)) - hullEnv _ _ (20 * ((js () : ℝ) / 20)) at hk
  obtain ⟨c1, c2, -⟩ := conv
  set env := hullEnv (fun k => (v k : ℝ)) 20 with henv
  have hmin' : ∀ x : ℝ, 0 ≤ x → x ≤ 20 → env (js ()) ≤ env x := by
    intro x h0 h1
    have := hmin (show x / 20 ∈ Set.Icc (0:ℝ) 1 from ⟨by positivity, by linarith⟩)
    simp only [Set.mem_setOf_eq] at this
    convert this using 2 <;> ring
  generalize js () = s at *
  have hs' : (s : ℝ) ≤ 20 := by exact_mod_cast hs
  have hm : ∀ j : ℕ, 20 * max ((j : ℝ) / 20) ((s : ℝ) / 20) = ((max j s : ℕ) : ℝ) := by
    intro j; rw [max_div_div_right (by norm_num)]; push_cast; ring
  have hn : ∀ j : ℕ, 20 * min ((j : ℝ) / 20) ((s : ℝ) / 20) = ((min j s : ℕ) : ℝ) := by
    intro j; rw [min_div_div_right (by norm_num)]; push_cast; ring
  have hss : 20 * ((s : ℝ) / 20) = s := by ring
  have dconv : ∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ c → c ≤ 20 →
      (c - a) * env b ≤ (c - b) * env a + (b - a) * env c := by
    intro a b c h0 h1 h2 h3
    rcases (h1.trans h2).eq_or_lt with h | h
    · have : a = b := by linarith
      subst this; subst h; simp
    have hp : 0 < c - a := by linarith
    have c3 := c1.2
    have := @c3 a ⟨h0, by push_cast; linarith⟩ c ⟨by linarith, by push_cast; linarith⟩
      ((c - b) / (c - a)) ((b - a) / (c - a)) (div_nonneg (by linarith) hp.le)
      (div_nonneg (by linarith) hp.le) (by field_simp; ring)
    simp only [smul_eq_mul] at this
    have e1 : (c - b) / (c - a) * a + (b - a) / (c - a) * c = b := by field_simp; ring
    rw [e1] at this
    have h4 := mul_le_mul_of_nonneg_left this hp.le
    calc _ ≤ _ := h4
      _ = _ := by field_simp
  refine ⟨fun j => env ((max j s : ℕ) : ℝ), fun j => env ((min j s : ℕ) : ℝ) - env s, fun j => env j,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have := (hk j hj).1
    rw [hm] at this
    exact this
  · intro j hj
    have := (hk j hj).2
    rw [hn, hss] at this
    exact this
  · intro j hj
    rcases le_total j s with h | h
    · simp only [max_eq_right h, min_eq_left h]; ring
    · simp only [max_eq_left h, min_eq_right h]; ring
  · exact c2
  · intro a b hab hb
    have h1 : ((max a s : ℕ) : ℝ) ≤ ((max b s : ℕ) : ℝ) := by exact_mod_cast max_le_max_right s hab
    have h2 : (s : ℝ) ≤ ((max a s : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have h3 : ((max b s : ℕ) : ℝ) ≤ 20 := by exact_mod_cast max_le hb hs
    have := dconv s _ _ (by positivity) h2 h1 h3
    have h4 := hmin' ((max b s : ℕ) : ℝ) (by positivity) h3
    simp only
    generalize ((max a s : ℕ) : ℝ) = A at *
    generalize ((max b s : ℕ) : ℝ) = B at *
    rcases h1.eq_or_lt with h | h
    · rw [h]
    · by_contra hc
      push_neg at hc
      have : (B - s) * env B < (B - s) * env A := mul_lt_mul_of_pos_left hc (by linarith)
      nlinarith
  · intro a b hab hb
    have h1 : ((min a s : ℕ) : ℝ) ≤ ((min b s : ℕ) : ℝ) := by exact_mod_cast min_le_min_right s hab
    have h2 : ((min b s : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast min_le_right _ _
    have h3 : (0 : ℝ) ≤ ((min a s : ℕ) : ℝ) := by positivity
    have := dconv _ _ _ h3 h1 h2 hs'
    have h4 := hmin' ((min a s : ℕ) : ℝ) h3 (by linarith)
    simp only
    generalize ((min a s : ℕ) : ℝ) = A at *
    generalize ((min b s : ℕ) : ℝ) = B at *
    rcases h1.eq_or_lt with h | h
    · rw [h]
    · by_contra hc
      push_neg at hc
      have : (s - A) * env A < (s - A) * env B := mul_lt_mul_of_pos_left (by linarith) (by linarith)
      nlinarith
  · intro j hj m hm
    have hj' : ((j : ℝ)) + 1 ≤ 20 := by exact_mod_cast hj
    have hm' : (m : ℝ) ≤ 20 := by exact_mod_cast hm
    simp only
    push_cast
    rcases Nat.lt_or_ge j m with h | h
    · have h' : (j : ℝ) + 1 ≤ m := by exact_mod_cast h
      have := dconv j (j + 1) m (by positivity) (by linarith) h' hm'
      nlinarith
    · have h' : (m : ℝ) ≤ j := by exact_mod_cast h
      have := dconv m j (j + 1) (by positivity) h' (by linarith) hj'
      nlinarith

/-- One arc: the interpolated split is below the mean value of the row for every mesh law with
mean in `[X, u]` (mesh units). -/
theorem arc_bound (v : ℕ → ℤ) (p : Fin 21 → ℝ) (h0 : ∀ k, 0 ≤ p k) (h1 : ∑ k, p k = 1) {X u : ℝ}
    (hX : 0 ≤ X) (hu : u ≤ 20) (hXm : X ≤ ∑ k : Fin 21, p k * (k.val : ℝ))
    (hmu : ∑ k : Fin 21, p k * (k.val : ℝ) ≤ u) :
    ip (fun j => (HH v j : ℝ)) X + ip (fun j => (GG' v j : ℝ)) u ≤ ∑ k : Fin 21, p k * (v k.val : ℝ) := by
  obtain ⟨G1, G2, e, a1, a2, a3, a4, a5, a6, a7⟩ := arc_split v
  set x := ∑ k : Fin 21, p k * (k.val : ℝ) with hx
  have b1 := ip_le a1 hX (by linarith)
  have b2 := ip_le a2 (by linarith : 0 ≤ u) hu
  have b3 := ip_mono a5 hX hXm (by linarith)
  have b4 : ip G2 u ≤ ip G2 x := by
    have := ip_mono (f := fun j => (-1) * G2 j) (fun a b h h' => by have := a6 a b h h'; linarith)
      (by linarith : 0 ≤ x) hmu hu
    rw [ip_mul, ip_mul] at this; linarith
  have b5 : ip G1 x + ip G2 x ≤ ip e x := by
    rw [← ip_add]; exact ip_le (fun j hj => (a3 j hj).le) (by linarith) (by linarith)
  have b6 : ip e x ≤ ∑ k : Fin 21, p k * (v k.val : ℝ) := by
    obtain ⟨j, θ, hj, t0, t1, hxe, he⟩ := exists_ip (x := x) (by linarith) (by linarith)
    rw [he]
    calc (1 - θ) * e j + θ * e (j + 1) = e j * 1 + (e (j + 1) - e j) * (x - j * 1) := by
          rw [hxe]; ring
      _ = ∑ k : Fin 21, p k * (e j + (e (j + 1) - e j) * ((k.val : ℝ) - j)) := by
          rw [← h1, hx, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intros; ring
      _ ≤ _ := by
          apply Finset.sum_le_sum; intro k _
          exact mul_le_mul_of_nonneg_left
            ((a7 j (by omega) k.val (by omega)).trans (a4 k.val (by omega))) (h0 k)
  linarith
end Eval
end UL.Proof_clm_v5

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace Eval

theorem cdl (z d : ℤ) (hd : 0 < d) : ((z / d : ℤ) : ℝ) ≤ (z : ℝ) / (d : ℝ) := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hd']
  exact_mod_cast Int.ediv_mul_le z hd.ne'

open _root_.UL.ClmCLowerHullRounding (hullEnv splineSplitH splineSplitG adjPairs segLine segSlope
  lowerHullIntRev popBadInt)

/-! ## Aggregation over the arcs -/

theorem ip_fsum {n : ℕ} (w : Fin n → ℝ) (F : Fin n → ℕ → ℝ) (x : ℝ) :
    ip (fun j => ∑ g, w g * F g j) x = ∑ g, w g * ip (F g) x := by
  unfold ip
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intros; ring

theorem agg_bound {n : ℕ} (w : Fin n → ℤ) (hw : ∀ g, 0 ≤ w g) (v : Fin n → ℕ → ℤ)
    (Y : Fin n → ℕ → ℝ) (hY : ∀ g, ∀ m ≤ 20, (v g m : ℝ) / 17592186044416 ≤ Y g m)
    (miss r0 r1 : ℤ) (hh gg : ℕ → ℤ)
    (hhe : ∀ j ≤ 20, hh j = ((∑ g, w g * HH (v g) j) - 3 * 17592186044416 * miss) /
      18014398509481984 + ((20 - (j : ℤ)) * r0 + (j : ℤ) * r1) / 20)
    (gge : ∀ j ≤ 20, gg j = (∑ g, w g * GG' (v g) j) / 18014398509481984)
    (a1 s1 a2 s2 : ℤ) (h1 : ∀ j ≤ 20, (a1 : ℝ) + s1 / 20 * j ≤ hh j)
    (h2 : ∀ j ≤ 20, (a2 : ℝ) + s2 / 20 * j ≤ gg j) {X u : ℝ} (hX : 0 ≤ X) (hXu : X ≤ u) (hu : u ≤ 1)
    (p : Fin n → Fin 21 → ℝ) (hp : ∀ g, IsMeshVec X u (p g)) :
    ((a1 : ℝ) + s1 * X + (a2 + s2 * u)) / 17592186044416 ≤
      (∑ g, (w g : ℝ) / 18014398509481984 * ∑ m : Fin 21, p g m * Y g m.val) -
        3 * ((miss : ℝ) / 18014398509481984) +
        ((1 - X) * (r0 / 17592186044416) + X * (r1 / 17592186044416)) := by
  have m1 : ip (fun j => (a1 : ℝ) + s1 / 20 * j) (20 * X) ≤ ip (fun j => (hh j : ℝ)) (20 * X) :=
    ip_le h1 (by linarith) (by linarith)
  have m2 : ip (fun j => (a2 : ℝ) + s2 / 20 * j) (20 * u) ≤ ip (fun j => (gg j : ℝ)) (20 * u) :=
    ip_le h2 (by linarith) (by linarith)
  rw [ip_affine] at m1 m2
  have m3 : ip (fun j => (hh j : ℝ)) (20 * X) ≤ ip (fun j => (∑ g, ((w g : ℝ) / 18014398509481984) * (HH (v g) j : ℝ)) +
      ((r0 - 3 * 17592186044416 * miss / 18014398509481984 : ℝ) + ((r1 - r0) / 20 : ℝ) * j)) (20 * X) := by
    apply ip_le _ (by linarith) (by linarith)
    intro j hj
    rw [hhe j hj]
    push_cast
    have e1 := cdl ((∑ g, w g * HH (v g) j) - 3 * 17592186044416 * miss)
      18014398509481984 (by norm_num)
    have e2 := cdl ((20 - (j : ℤ)) * r0 + (j : ℤ) * r1) 20 (by norm_num)
    push_cast at e1 e2
    refine (add_le_add e1 e2).trans (le_of_eq ?_)
    simp only [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    ring
  have m4 : ip (fun j => (gg j : ℝ)) (20 * u) ≤ ip (fun j => (∑ g, ((w g : ℝ) / 18014398509481984) * (GG' (v g) j : ℝ))) (20 * u) := by
    apply ip_le _ (by linarith) (by linarith)
    intro j hj
    rw [gge j hj]
    have e1 := cdl (∑ g, w g * GG' (v g) j) 18014398509481984 (by norm_num)
    push_cast at e1
    refine e1.trans (le_of_eq ?_)
    simp only [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
  rw [ip_add, ip_fsum, ip_affine] at m3
  rw [ip_fsum] at m4
  have m5 : (∑ g, ((w g : ℝ) / 18014398509481984) * ip (fun j => (HH (v g) j : ℝ)) (20 * X)) +
      (∑ g, ((w g : ℝ) / 18014398509481984) * ip (fun j => (GG' (v g) j : ℝ)) (20 * u)) ≤
      17592186044416 * ∑ g, (w g : ℝ) / 18014398509481984 * ∑ m : Fin 21, p g m * Y g m.val := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro g _
    rw [← mul_add, mul_left_comm]
    apply mul_le_mul_of_nonneg_left
    · obtain ⟨p0, p1, p2, p3⟩ := hp g
      have hm : ∑ k : Fin 21, p g k * (k.val : ℝ) = 20 * ∑ k : Fin 21, p g k * meshPoint k.val := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
        simp only [meshPoint, meshN]; push_cast; ring
      refine (arc_bound (v g) (p g) p0 p1 (X := 20 * X) (u := 20 * u) (by linarith) (by linarith)
        (by rw [hm]; linarith) (by rw [hm]; linarith)).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m _
      have := hY g m.val (by omega)
      rw [div_le_iff₀ (by norm_num)] at this
      calc _ ≤ p g m * (Y g m.val * 17592186044416) := mul_le_mul_of_nonneg_left this (p0 m)
        _ = _ := by ring
    · exact div_nonneg (by exact_mod_cast hw g) (by norm_num)
  rw [div_le_iff₀ (by norm_num)]
  generalize (∑ g, (w g : ℝ) / 18014398509481984 * ∑ m : Fin 21, p g m * Y g m.val) = S at *
  linarith

/-! ## The hull -/

theorem hullL_facts (v : ℕ → ℤ) : 2 ≤ (hullL v).length ∧ (hullL v).head? = some 0 ∧
    (hullL v).getLast? = some 20 ∧ (hullL v).IsChain (· < ·) ∧ ∀ j ∈ hullL v, j ≤ 20 := by
  have := (claimC10.1 20 (by norm_num) (fun k => (v k : ℝ))).1
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩

theorem hullL_rev (v : ℕ → ℤ) : hullL v = (lowerHullIntRev v 20).reverse :=
  ((claimC10.1 20 (by norm_num) (fun k => (v k : ℝ))).2.2.2 v).1.symm

theorem hullPop_eq (v : Array Int) (k : ℕ) : ∀ (fuel : ℕ) (l : List ℕ), l.length ≤ fuel →
    hullPop v k fuel l.reverse.toArray = (popBadInt (rd v) k l).reverse.toArray := by
  intro fuel
  induction fuel with
  | zero => intro l hl; simp at hl; subst hl; simp [hullPop, popBadInt]
  | succ n ih =>
    intro l hl
    match l with
    | [] => simp [hullPop, popBadInt]
    | [a] => simp [hullPop, popBadInt]
    | p :: i :: rest =>
      have e1 : ((p :: i :: rest).reverse.toArray)[(p :: i :: rest).reverse.toArray.size - 2]! = i := by
        simp
      have e2 : ((p :: i :: rest).reverse.toArray)[(p :: i :: rest).reverse.toArray.size - 1]! = p := by
        simp
      have e3 : ((p :: i :: rest).reverse.toArray).pop = (i :: rest).reverse.toArray := by
        simp
      unfold hullPop popBadInt
      rw [if_pos (by simp)]
      simp only [e1, e2, e3]
      split_ifs with h1 h2 h2
      · omega
      · rfl
      · exact ih _ (by simpa using hl)
      · omega

theorem lowerHull_eq (v : Array Int) : (lowerHull v).toList = hullL (rd v) := by
  rw [hullL_rev]
  have : ∀ n, (List.range n).foldl (fun st k => (hullPop v k st.size st).push k) #[] =
      ((List.range n).foldl (fun stk k => k :: popBadInt (rd v) k stk) []).reverse.toArray := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [hullPop_eq _ _ _ _ (by simp)]
      simp
  unfold lowerHull lowerHullIntRev
  rw [show N + 1 = 20 + 1 from rfl, this]

theorem mem_adjPairs (l : List ℕ) : ∀ h, ∀ h1 : h + 1 < l.length,
    (l[h], l[h + 1]) ∈ adjPairs l := by
  induction l with
  | nil => intro h h1; simp at h1
  | cons a l ih =>
    intro h h1
    match l with
    | [] => simp at h1
    | b :: rest =>
      unfold adjPairs
      cases h with
      | zero => simp
      | succ h =>
        have := ih h (by simpa using h1)
        simp only [List.mem_cons]
        right
        simpa using this

theorem chain_lt {l : List ℕ} (hl : l.IsChain (· < ·)) {i j : ℕ} (hij : i < j) (hj : j < l.length) :
    l[i] < l[j] :=
  List.pairwise_iff_getElem.1 (List.isChain_iff_pairwise.1 hl) i j (by omega) hj hij

theorem edge_arith (env : ℝ → ℝ) (A B i p j : ℝ) (hip : i < p)
    (dconv : ∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ c → c ≤ 20 → a < c →
      (c - a) * env b ≤ (c - b) * env a + (b - a) * env c)
    (hi : 0 ≤ i) (hp : p ≤ 20) (hj0 : 0 ≤ j) (hj : j ≤ 20) (ei : env i = A) (ep : env p = B)
    (hl : i ≤ j → j ≤ p → env j = A + (B - A) / (p - i) * (j - i)) :
    A + (B - A) / (p - i) * (j - i) ≤ env j := by
  have hpi : 0 < p - i := by linarith
  have e : A + (B - A) / (p - i) * (j - i) = ((p - i) * A + (B - A) * (j - i)) / (p - i) := by
    rw [add_div, mul_div_cancel_left₀ _ hpi.ne']; ring
  rcases lt_or_ge j i with h1 | h1
  · rw [e, div_le_iff₀ hpi]
    have := dconv j i p hj0 h1.le hip.le hp (by linarith)
    rw [ei, ep] at this
    linarith
  · rcases le_or_gt j p with h2 | h2
    · exact (hl h1 h2).ge
    · rw [e, div_le_iff₀ hpi]
      have := dconv i p j hi hip.le h2.le hj (by linarith)
      rw [ei, ep] at this
      linarith

theorem env_conv {env : ℝ → ℝ} (c1 : ConvexOn ℝ (Set.Icc (0 : ℝ) ((20 : ℕ) : ℝ)) env) (a b c : ℝ)
    (h0 : 0 ≤ a) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ 20) (h : a < c) :
      (c - a) * env b ≤ (c - b) * env a + (b - a) * env c := by
  have c3 := c1.2
  have hp : 0 < c - a := by linarith
  have := @c3 a ⟨h0, by push_cast; linarith⟩ c ⟨by linarith, by push_cast; linarith⟩
    ((c - b) / (c - a)) ((b - a) / (c - a)) (div_nonneg (by linarith) hp.le)
    (div_nonneg (by linarith) hp.le) (by field_simp; ring)
  simp only [smul_eq_mul] at this
  have e1 : (c - b) / (c - a) * a + (b - a) / (c - a) * c = b := by field_simp; ring
  rw [e1] at this
  have h4 := mul_le_mul_of_nonneg_left this hp.le
  calc _ ≤ _ := h4
    _ = _ := by field_simp

/-- A hull edge supports the mesh function. -/
theorem edge_support (v : ℕ → ℤ) {i p : ℕ} (hip : i < p) (hp : p ≤ 20)
    (h : (i, p) ∈ adjPairs (hullL v)) (j : ℕ) (hj : j ≤ 20) :
    (v i : ℝ) + ((v p : ℝ) - v i) / ((p : ℝ) - i) * ((j : ℝ) - i) ≤ v j := by
  have key := (claimC10.1 20 (by norm_num) (fun k => (v k : ℝ))).2.1
  obtain ⟨c1, c2, -, c4, -⟩ := key
  have c5 := c4 _ h
  clear c4 h
  refine le_trans ?_ (c2 j hj)
  generalize hullEnv (fun k => (v k : ℝ)) 20 = env at *
  have hip' : (i : ℝ) < p := by exact_mod_cast hip
  have hd : (p : ℝ) - i ≠ 0 := by linarith
  refine edge_arith env (v i) (v p) i p j hip' (env_conv c1) (by positivity) (by exact_mod_cast hp)
    (by positivity) (by exact_mod_cast hj) ?_ ?_ ?_
  · rw [c5 i ⟨le_rfl, hip'.le⟩]; simp [segLine]
  · rw [c5 p ⟨hip'.le, le_rfl⟩]; simp only [segLine, segSlope]; rw [div_mul_cancel₀ _ hd]; ring
  · intro h1 h2; rw [c5 j ⟨h1, h2⟩]; rfl

/-! ## `argMin`, `minVal`, `Dual.support` -/

theorem argMin_spec (v : Array Int) : argMin v ≤ 20 ∧ ∀ k ≤ 20, rd v (argMin v) ≤ rd v k := by
  have : ∀ n, (List.range (n + 1)).foldl (fun m k => if rd v k < rd v m then k else m) 0 ≤ n ∧
      ∀ k ≤ n, rd v ((List.range (n + 1)).foldl (fun m k => if rd v k < rd v m then k else m) 0) ≤ rd v k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      generalize (List.range (n + 1)).foldl (fun m k => if rd v k < rd v m then k else m) 0 = m at *
      split_ifs with h
      · refine ⟨le_rfl, fun k hk => ?_⟩
        rcases Nat.lt_or_ge k (n + 1) with h' | h'
        · exact h.le.trans (ih.2 k (by omega))
        · rw [show k = n + 1 by omega]
      · refine ⟨by omega, fun k hk => ?_⟩
        rcases Nat.lt_or_ge k (n + 1) with h' | h'
        · exact ih.2 k (by omega)
        · rw [show k = n + 1 by omega]; omega
  exact this 20

theorem minVal_eq (v : Array Int) : minVal v =
    (Finset.range (20 + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos 20)⟩ (rd v) := by
  have : ∀ n, (∃ k ≤ n, (List.range (n + 1)).foldl (fun m k => min m (rd v k)) (rd v 0) = rd v k) ∧
      ∀ k ≤ n, (List.range (n + 1)).foldl (fun m k => min m (rd v k)) (rd v 0) ≤ rd v k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      generalize (List.range (n + 1)).foldl (fun m k => min m (rd v k)) (rd v 0) = m at *
      obtain ⟨⟨k0, hk0, e⟩, ih⟩ := ih
      constructor
      · rcases le_total m (rd v (n + 1)) with h | h
        · exact ⟨k0, by omega, by rw [min_eq_left h, e]⟩
        · exact ⟨n + 1, le_rfl, by rw [min_eq_right h]⟩
      · intro k hk
        rcases Nat.lt_or_ge k (n + 1) with h' | h'
        · exact (min_le_left _ _).trans (ih k (by omega))
        · rw [show k = n + 1 by omega]; exact min_le_right _ _
  obtain ⟨⟨k, hk, e⟩, h⟩ := this 20
  apply le_antisymm
  · apply Finset.le_inf'; intro j hj; exact h j (by have := Finset.mem_range.1 hj; omega)
  · refine (Finset.inf'_le _ (Finset.mem_range.2 (show k < 20 + 1 by omega))).trans ?_
    exact e.ge

theorem line_floor {v : Array Int} {i p : ℕ} (hip : i < p)
    (hsup : ∀ j : ℕ, j ≤ 20 →
      (rd v i : ℝ) + ((rd v p : ℝ) - rd v i) / ((p : ℝ) - i) * ((j : ℝ) - i) ≤ rd v j) (j : ℕ)
    (hj : j ≤ 20) : ((down ((p : Int) * rd v i - (i : Int) * rd v p) ((p : Int) - i) : ℤ) : ℝ) +
          ((down ((N : Int) * (rd v p - rd v i)) ((p : Int) - i) : ℤ) : ℝ) / 20 * j ≤ rd v j := by
  have hpi : (0 : ℤ) < (p : ℤ) - i := by omega
  have hpi' : (p : ℝ) - i ≠ 0 := by
    have : (0 : ℝ) < (p : ℝ) - i := by exact_mod_cast hpi
    exact this.ne'
  have e1 := cdl ((p : Int) * rd v i - (i : Int) * rd v p) _ hpi
  have e2 := cdl ((N : Int) * (rd v p - rd v i)) _ hpi
  refine le_trans ?_ (hsup j hj)
  unfold down
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have e3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right e2 (show (0 : ℝ) ≤ 20 by norm_num)) hj0
  refine (add_le_add e1 e3).trans (le_of_eq ?_)
  have hN : ((N : ℤ) : ℝ) = 20 := by norm_num [N]
  push_cast
  push_cast at hN
  rw [hN]
  generalize (rd v i : ℝ) = A
  generalize (rd v p : ℝ) = B
  generalize (p : ℝ) = P at *
  generalize (i : ℝ) = I at *
  field_simp
  ring

end Eval
end UL.Proof_clm_v5

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace Eval
open _root_.UL.ClmCLowerHullRounding (hullEnv splineSplitH splineSplitG adjPairs segLine segSlope
  lowerHullIntRev popBadInt)

theorem find_edge {v : Array Int} {q : ℕ × ℕ → Bool} {i p : ℕ}
    (hf : ((List.range ((lowerHull v).size - 1)).map
      (fun h => ((lowerHull v)[h]!, (lowerHull v)[h + 1]!))).find? q = some (i, p)) :
    q (i, p) = true ∧ i < p ∧ p ≤ 20 ∧ (i, p) ∈ adjPairs (hullL (rd v)) := by
  have hskip := List.find?_some hf
  have hmem := List.mem_of_find?_eq_some hf
  refine ⟨hskip, ?_⟩
  clear hf hskip
  obtain ⟨t, ht, hte⟩ := List.mem_map.1 hmem
  have ht := List.mem_range.1 ht
  obtain ⟨f1, f2, f3, f4, f5⟩ := hullL_facts (rd v)
  rw [← lowerHull_eq] at *
  generalize lowerHull v = H at *
  have ht' : t + 1 < H.toList.length := by simp; omega
  have hsz : H.size = H.toList.length := by simp
  rw [getElem!_pos H t (by omega), getElem!_pos H (t + 1) (by omega), Prod.mk.injEq] at hte
  have hadj := mem_adjPairs _ t ht'
  simp only [Array.getElem_toList] at hadj
  rw [hte.1, hte.2] at hadj
  refine ⟨?_, ?_, hadj⟩
  · rw [← hte.1, ← hte.2]; exact chain_lt f4 (Nat.lt_succ_self t) ht'
  · rw [← hte.2]; exact f5 _ (by simp)

theorem support_cases {z z' : Dual} {v : Array Int} {l u : Int} (h : z.support v l u = some z') :
    z' = { z with a := z.a + rd v (argMin v) } ∨
    ∃ i p : ℕ, i < p ∧ p ≤ 20 ∧ (i, p) ∈ adjPairs (hullL (rd v)) ∧
      ((rd v i ≤ rd v p ∧ z' = { z with
          a := z.a + down ((p : Int) * rd v i - (i : Int) * rd v p) ((p : Int) - i)
          b := z.b + down ((N : Int) * (rd v p - rd v i)) ((p : Int) - i) }) ∨
       (rd v p ≤ rd v i ∧ z' = { z with
          a := z.a + down ((p : Int) * rd v i - (i : Int) * rd v p) ((p : Int) - i)
          c := z.c + down ((N : Int) * (rd v p - rd v i)) ((p : Int) - i) })) := by
  unfold Dual.support at h
  extract_lets m Ni right y hull edges skip at h
  split at h
  · left; exact (Option.some.inj h).symm
  · right
    split at h
    · simp at h
    · rename_i i p hf
      obtain ⟨hs, h1, h2, h3⟩ := find_edge hf
      refine ⟨i, p, h1, h2, h3, ?_⟩
      simp only [skip, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hs
      split at h
      · simp at h
      rename_i c1
      split at h
      · simp at h
      split at h
      · rename_i c3
        left
        refine ⟨?_, (Option.some.inj h).symm⟩
        rcases hs.2 with h' | h'
        · exact absurd c3 h'
        · exact not_lt.1 h'
      · rename_i c3
        right
        refine ⟨?_, (Option.some.inj h).symm⟩
        by_contra h'
        apply c1
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        exact ⟨c3, not_le.1 h'⟩

/-- What a `Dual.support` step adds: a line `a + s j / 20` below `v`, with the slope booked to
`b` if nonnegative and to `c` if nonpositive. -/
theorem support_spec {z z' : Dual} {v : Array Int} {l u : Int} (h : z.support v l u = some z') :
    ∃ a b c : Int, z'.a = z.a + a ∧ z'.b = z.b + b ∧ z'.c = z.c + c ∧ 0 ≤ b ∧ c ≤ 0 ∧
      (b = 0 ∨ c = 0) ∧ ∀ j : ℕ, j ≤ 20 → (a : ℝ) + ((b + c : ℤ) : ℝ) / 20 * j ≤ rd v j := by
  rcases support_cases h with h | ⟨i, p, hip, hp, hadj, h⟩
  · subst h
    obtain ⟨-, hm2⟩ := argMin_spec v
    generalize argMin v = m at *
    refine ⟨rd v m, 0, 0, rfl, (add_zero _).symm, (add_zero _).symm, le_rfl, le_rfl, Or.inl rfl, fun j hj => ?_⟩
    have : ((rd v m : ℤ) : ℝ) ≤ rd v j := by exact_mod_cast hm2 j hj
    simpa using this
  · have hline := line_floor hip (edge_support (rd v) hip hp hadj)
    have hpi : (0 : ℤ) < (p : ℤ) - i := by omega
    have hN : (0 : Int) ≤ (N : Int) := by positivity
    rcases h with ⟨hr, h⟩ | ⟨hr, h⟩
    · subst h
      refine ⟨_, _, 0, rfl, rfl, (add_zero _).symm, ?_, le_rfl, Or.inr rfl, ?_⟩
      · exact Int.ediv_nonneg (mul_nonneg hN (by omega)) (by omega)
      · rw [add_zero]; exact hline
    · subst h
      refine ⟨_, 0, _, rfl, (add_zero _).symm, rfl, le_rfl, ?_, Or.inl rfl, ?_⟩
      · exact Int.ediv_nonpos_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hN (by omega)) (by omega)
      · rw [zero_add]; exact hline
end Eval
end UL.Proof_clm_v5

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace Eval
open _root_.UL.ClmCLowerHullRounding (hullEnv splineSplitH splineSplitG adjPairs segLine segSlope
  lowerHullIntRev popBadInt)

/-! ## Loop invariants -/

theorem list_opt_inv {α β : Type} (f : α → β → Option (ForInStep β)) (I : List α → β → Prop) :
    ∀ (l done : List α) (b s : β), I done b →
      (∀ p x q, done ++ l = p ++ x :: q → ∀ s r, I p s → f x s = some r →
        ∃ s', r = ForInStep.yield s' ∧ I (p ++ [x]) s') →
      forIn l b f = some s → I (done ++ l) s := by
  intro l
  induction l with
  | nil => intro done b s h0 _ h; simp at h; subst h; simpa using h0
  | cons x l ih =>
    intro done b s h0 hs h
    rw [List.forIn_cons] at h
    cases hf : f x b with
    | none => rw [hf] at h; simp at h
    | some r =>
      obtain ⟨s', rfl, hI⟩ := hs done x l rfl b r h0 hf
      rw [hf] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      have := ih (done ++ [x]) s' s hI (fun p y q hq => hs p y q (by rw [← hq]; simp)) h
      simpa using this

theorem range_opt_inv {β : Type} {a n : ℕ} (han : a ≤ n) {b s : β}
    {f : ℕ → β → Option (ForInStep β)} (I : ℕ → β → Prop) (h0 : I a b)
    (hs : ∀ i, a ≤ i → i < n → ∀ s r, I i s → f i s = some r →
      ∃ s', r = ForInStep.yield s' ∧ I (i + 1) s')
    (h : forIn [a:n] b f = some s) : I n s := by
  rw [Std.Range.forIn_eq_forIn_range'] at h
  simp only [Std.Range.size, Nat.add_sub_cancel, Nat.div_one] at h
  have := list_opt_inv f (fun p s => I (a + p.length) s) (List.range' a (n - a)) [] b s (by simpa using h0) ?_ h
  · simpa [Nat.add_sub_cancel' han] using this
  · intro p x q hq s r hI hf
    have hl := congrArg List.length hq
    simp only [List.nil_append, List.length_range', List.length_append, List.length_cons] at hl
    have hx : x = a + p.length := by
      have := congrArg (fun l => l[p.length]?) hq
      have hlt : p.length < n - a := by omega
      simpa [hlt, List.getElem?_range'] using this.symm
    subst hx
    obtain ⟨s', h1, h2⟩ := hs _ (by omega) (by omega) s r hI hf
    exact ⟨s', h1, by simpa [Nat.add_assoc] using h2⟩

theorem list_id_inv {α β : Type} (f : α → β → Id (ForInStep β)) (I : ℕ → β → Prop) :
    ∀ (l : List α) (n : ℕ) (b : β), I n b →
      (∀ i (hi : i < l.length), ∀ s, I (n + i) s → ∃ s', f l[i] s = ForInStep.yield s' ∧ I (n + i + 1) s') →
      I (n + l.length) (forIn (m := Id) l b f) := by
  intro l
  induction l with
  | nil => intro n b h0 _; simpa using h0
  | cons x l ih =>
    intro n b h0 hs
    rw [List.forIn_cons]
    obtain ⟨s', h1, h2⟩ := hs 0 (by simp) b h0
    simp only [List.getElem_cons_zero] at h1
    rw [h1]
    have := ih (n + 1) s' h2 (fun i hi s hI => by
      have := hs (i + 1) (by simpa using hi) s (by rw [show n + (i + 1) = n + 1 + i by omega]; exact hI)
      simpa [show n + (i + 1) = n + 1 + i by omega] using this)
    rw [List.length_cons, show n + (l.length + 1) = n + 1 + l.length by omega]
    exact this

theorem range_id_inv {β : Type} {a n : ℕ} (han : a ≤ n) {b : β}
    {f : ℕ → β → Id (ForInStep β)} (I : ℕ → β → Prop) (h0 : I a b)
    (hs : ∀ i, a ≤ i → i < n → ∀ s, I i s → ∃ s', f i s = ForInStep.yield s' ∧ I (i + 1) s') :
    I n (forIn (m := Id) [a:n] b f) := by
  rw [Std.Range.forIn_eq_forIn_range']
  simp only [Std.Range.size, Nat.add_sub_cancel, Nat.div_one]
  have := list_id_inv f I (List.range' a (n - a)) a b h0 ?_
  · simpa [Nat.add_sub_cancel' han] using this
  · intro i hi s hI
    simp only [List.length_range'] at hi
    simpa using hs (a + i) (by omega) (by omega) s hI

/-! ## The split along the hull list -/

theorem splitH_at (v : ℕ → ℤ) (N : ℕ) : ∀ (l : List ℕ), l.IsChain (· < ·) →
    ∀ t i e k, l[t]? = some i → l[t + 1]? = some e → i ≤ k → k < e →
    splineSplitH v N l k =
      (if 0 ≤ (v e - v i) / ((e : ℤ) - (i : ℤ)) then
        v i + (v e - v i) / ((e : ℤ) - (i : ℤ)) * ((k : ℤ) - (i : ℤ))
      else (Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ v) ∧
    splineSplitG v N l k =
      (if 0 ≤ (v e - v i) / ((e : ℤ) - (i : ℤ)) then 0
      else v i + (v e - v i) / ((e : ℤ) - (i : ℤ)) * ((k : ℤ) - (i : ℤ)) -
        (Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ v) := by
  intro l
  induction l with
  | nil => intro _ t i e k ht; simp at ht
  | cons a l ih =>
    intro hc t i e k hi he h1 h2
    match l with
    | [] => simp at he
    | b :: rest =>
      cases t with
      | zero =>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.zero_add,
          Option.some.injEq] at hi he
        subst hi he
        unfold splineSplitH splineSplitG
        have hc : a ≤ k ∧ k < b := ⟨h1, h2⟩
        simp only [hc, and_self, if_true]
      | succ t =>
        rw [List.getElem?_cons_succ] at hi he
        have hb : b ≤ i := by
          obtain ⟨ht, rfl⟩ := List.getElem?_eq_some_iff.1 hi
          rcases Nat.eq_zero_or_pos t with h | h
          · subst h; simp
          · exact (chain_lt hc.tail h ht).le
        unfold splineSplitH splineSplitG
        have hn : ¬ (a ≤ k ∧ k < b) := by omega
        simp only [hn, if_false]
        exact ih hc.tail t i e k hi he h1 h2

theorem split_last (v : ℕ → ℤ) (N k : ℕ) : ∀ (l : List ℕ), (∀ j ∈ l, j ≤ k) →
    splineSplitH v N l k = v k ∧ splineSplitG v N l k = 0 := by
  intro l
  induction l with
  | nil => intro _; simp [splineSplitH, splineSplitG]
  | cons a l ih =>
    intro h
    match l with
    | [] => simp [splineSplitH, splineSplitG]
    | b :: rest =>
      unfold splineSplitH splineSplitG
      have := h b (by simp)
      rw [if_neg (by omega), if_neg (by omega)]
      exact ih (fun j hj => h j (by simp [hj]))

theorem HH_last (v : ℕ → ℤ) : HH v 20 = v 20 ∧ GG' v 20 = 0 :=
  split_last v 20 20 _ (hullL_facts v).2.2.2.2

/-! ## `Spline.add` -/

theorem rd_set' (a : Array Int) (i j : ℕ) (v : Int) (hi : i < a.size) :
    rd (a.set! i v) j = if i = j then v else rd a j := by
  unfold rd
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  split_ifs <;> simp_all


theorem idx_inj {J a b l l' : ℕ} (hl : l < J) (hl' : l' < J) :
    a * J + l = b * J + l' ↔ a = b ∧ l = l' := by
  constructor
  · intro h
    have h1 := congrArg (· / J) h
    have h2 := congrArg (· % J) h
    simp only [Nat.mul_comm _ J, Nat.mul_add_div (by omega : 0 < J), Nat.div_eq_of_lt hl, Nat.div_eq_of_lt hl',
      Nat.mul_add_mod, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl', Nat.add_zero] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- `h'` is `h` with `f l` added in row `k`, columns `l < n`. -/
def RowAdd (J k n : ℕ) (f : ℕ → ℤ) (h h' : Array Int) : Prop :=
  h'.size = h.size ∧ ∀ j ≤ 20, ∀ l < J, rd h' (j * J + l) = rd h (j * J + l) + if j = k ∧ l < n then f l else 0

theorem idx_lt {J k l : ℕ} (hk : k ≤ 20) (hl : l < J) : k * J + l < 21 * J := by
  have := Nat.mul_le_mul_right J hk; omega

theorem rowAdd_step {J k n : ℕ} {f : ℕ → ℤ} {h h' : Array Int} (hk : k ≤ 20) (hn : n < J)
    (hsz : h.size = 21 * J) (H : RowAdd J k n f h h') :
    RowAdd J k (n + 1) f h (h'.set! (k * J + n) (rd h' (k * J + n) + f n)) := by
  obtain ⟨h1, h2⟩ := H
  refine ⟨by rw [← h1]; simp, fun j hj l hl => ?_⟩
  rw [rd_set' _ _ _ _ (by rw [h1, hsz]; exact idx_lt hk hn)]
  simp only [idx_inj hn hl]
  by_cases hc : k = j ∧ n = l
  · obtain ⟨rfl, rfl⟩ := hc
    rw [if_pos ⟨rfl, rfl⟩, h2 _ hk _ hn, if_neg (by omega), if_pos ⟨rfl, by omega⟩]; ring
  · rw [if_neg hc, h2 _ hj _ hl]
    congr 1
    by_cases hd : j = k ∧ l < n
    · rw [if_pos hd, if_pos ⟨hd.1, by omega⟩]
    · rw [if_neg hd, if_neg (by omega)]

theorem rowLoop {J k : ℕ} {f : ℕ → ℤ} {h : Array Int} (hk : k ≤ 20) (hsz : h.size = 21 * J)
    {F : ℕ → Array Int → Id (ForInStep (Array Int))}
    (hF : ∀ l s, F l s = ForInStep.yield (s.set! (k * J + l) (rd s (k * J + l) + f l))) :
    RowAdd J k J f h (forIn (m := Id) [0:J] h F) := by
  refine range_id_inv (Nat.zero_le J) (fun n h' => RowAdd J k n f h h') ⟨rfl, by simp⟩ ?_
  intro i _ hi s hI
  exact ⟨_, hF i s, rowAdd_step hk hi hsz hI⟩

theorem rowLoop2 {J k : ℕ} {f g : ℕ → ℤ} {h h2 : Array Int} (hk : k ≤ 20) (hsz : h.size = 21 * J)
    (hsz2 : h2.size = 21 * J)
    {F : ℕ → MProd (Array Int) (Array Int) → Id (ForInStep (MProd (Array Int) (Array Int)))}
    (hF : ∀ l s, F l s = ForInStep.yield ⟨s.1.set! (k * J + l) (rd s.1 (k * J + l) + g l),
      s.2.set! (k * J + l) (rd s.2 (k * J + l) + f l)⟩) :
    RowAdd J k J f h (forIn (m := Id) [0:J] (⟨h2, h⟩ : MProd _ _) F).2 ∧
    RowAdd J k J g h2 (forIn (m := Id) [0:J] (⟨h2, h⟩ : MProd _ _) F).1 := by
  refine range_id_inv (Nat.zero_le J) (fun n (s : MProd (Array Int) (Array Int)) => RowAdd J k n f h s.2 ∧ RowAdd J k n g h2 s.1)
    ⟨⟨rfl, by simp⟩, ⟨rfl, by simp⟩⟩ ?_
  intro i _ hi s hI
  exact ⟨_, hF i s, rowAdd_step hk hi hsz hI.1, rowAdd_step hk hi hsz2 hI.2⟩

/-- `h'` is `h` with `f j l` added in rows `j < n`. -/
def RowsAdd (J n : ℕ) (f : ℕ → ℕ → ℤ) (h h' : Array Int) : Prop :=
  h'.size = h.size ∧ ∀ j ≤ 20, ∀ l < J, rd h' (j * J + l) = rd h (j * J + l) + if j < n then f j l else 0

theorem rowsAdd_step {J k : ℕ} {f : ℕ → ℕ → ℤ} {h h1 h2 : Array Int}
    (H : RowsAdd J k f h h1) (H' : RowAdd J k J (f k) h1 h2) : RowsAdd J (k + 1) f h h2 := by
  refine ⟨H'.1.trans H.1, fun j hj l hl => ?_⟩
  rw [H'.2 j hj l hl, H.2 j hj l hl, add_assoc]
  congr 1
  rcases lt_trichotomy j k with h | h | h
  · rw [if_pos h, if_neg (by omega), if_pos (by omega)]; ring
  · subst h; rw [if_neg (by omega), if_pos ⟨rfl, hl⟩, if_pos (by omega)]; ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring

theorem rowsAdd_congr {J k : ℕ} {f : ℕ → ℕ → ℤ} {h h1 h2 : Array Int}
    (H : RowsAdd J k f h h1) (h0 : ∀ l < J, f k l = 0) (e : h2 = h1) : RowsAdd J (k + 1) f h h2 := by
  subst e
  refine ⟨H.1, fun j hj l hl => ?_⟩
  rw [H.2 j hj l hl]
  congr 1
  rcases lt_trichotomy j k with h | h | h
  · rw [if_pos h, if_pos (by omega)]
  · subst h; rw [if_neg (by omega), if_pos (by omega), h0 l hl]
  · rw [if_neg (by omega), if_neg (by omega)]

end Eval
end UL.Proof_clm_v5

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace Eval
open _root_.UL.ClmCLowerHullRounding (hullEnv splineSplitH splineSplitG adjPairs segLine segSlope
  lowerHullIntRev popBadInt)

theorem hget (v : Array Int) (t : ℕ) (ht : t < (lowerHull v).size) :
    (hullL (rd v))[t]? = some ((lowerHull v)[t]!) := by
  rw [← lowerHull_eq]; simp [ht]

theorem rowsAdd_inner {J k e : ℕ} {f : ℕ → ℕ → ℤ} {F : ℕ → ℤ} {h h1 h2 : Array Int}
    (H : RowsAdd J k f h h1) (H' : RowAdd J k J F h1 h2) (hf : ∀ l < J, F l = f k l) (he : e = k + 1) :
    RowsAdd J e f h h2 := by
  subst he
  refine rowsAdd_step H ⟨H'.1, fun j hj l hl => ?_⟩
  rw [H'.2 j hj l hl, hf l hl]

theorem seg_loop (v wt : Array Int) (J i e : ℕ) (hie : i < e) (he : e ≤ 20) (least : ℤ)
    (h0 g0 : Array Int) (h1 : h0.size = 21 * J) (h2 : g0.size = 21 * J)
    (hs1 : ∀ k, i ≤ k → k < e →
      HH (rd v) k = (if 0 ≤ (rd v e - rd v i) / ((e : ℤ) - (i : ℤ)) then
        rd v i + (rd v e - rd v i) / ((e : ℤ) - (i : ℤ)) * ((k : ℤ) - (i : ℤ)) else least) ∧
      GG' (rd v) k = (if 0 ≤ (rd v e - rd v i) / ((e : ℤ) - (i : ℤ)) then 0 else
        rd v i + (rd v e - rd v i) / ((e : ℤ) - (i : ℤ)) * ((k : ℤ) - (i : ℤ)) - least))
    (s : MProd (Array Int) (Array Int))
    (hI : RowsAdd J i (fun j l => rd wt l * HH (rd v) j) h0 s.2 ∧
        RowsAdd J i (fun j l => rd wt l * GG' (rd v) j) g0 s.1)
    {F : ℕ → MProd (Array Int) (Array Int) → Id (ForInStep (MProd (Array Int) (Array Int)))}
    (hF1 : 0 ≤ (rd v e - rd v i) / ((e : ℤ) - (i : ℤ)) → ∀ k s, F k s = ForInStep.yield
      ⟨s.1, forIn (m := Id) [0:J] s.2 fun l r => ForInStep.yield (r.set! (k * J + l) (rd r (k * J + l) +
        rd wt l * (rd v i + (rd v e - rd v i) / ((e : ℤ) - (i : ℤ)) * ((k : ℤ) - (i : ℤ)))))⟩)
    (hF2 : ¬ 0 ≤ (rd v e - rd v i) / ((e : ℤ) - (i : ℤ)) → ∀ k s, F k s = ForInStep.yield
      (forIn (m := Id) [0:J] (⟨s.1, s.2⟩ : MProd (Array Int) (Array Int)) fun l r => ForInStep.yield
        ⟨r.1.set! (k * J + l) (rd r.1 (k * J + l) + rd wt l *
          (rd v i + (rd v e - rd v i) / ((e : ℤ) - (i : ℤ)) * ((k : ℤ) - (i : ℤ)) - least)),
         r.2.set! (k * J + l) (rd r.2 (k * J + l) + rd wt l * least)⟩)) :
    RowsAdd J e (fun j l => rd wt l * HH (rd v) j) h0 (forIn (m := Id) [i:e] (⟨s.1, s.2⟩ : MProd _ _) F).2 ∧
    RowsAdd J e (fun j l => rd wt l * GG' (rd v) j) g0 (forIn (m := Id) [i:e] (⟨s.1, s.2⟩ : MProd _ _) F).1 := by
  refine range_id_inv (a := i) (n := e) hie.le
    (fun k (s : MProd (Array Int) (Array Int)) =>
      RowsAdd J k (fun j l => rd wt l * HH (rd v) j) h0 s.2 ∧
      RowsAdd J k (fun j l => rd wt l * GG' (rd v) j) g0 s.1) hI ?_
  intro k hk1 hk2 s hI
  obtain ⟨e1, e2⟩ := hs1 k hk1 hk2
  have g1 : s.2.size = 21 * J := hI.1.1.trans h1
  have g2 : s.1.size = 21 * J := hI.2.1.trans h2
  have hk : k ≤ 20 := by omega
  by_cases hr : 0 ≤ (rd v e - rd v i) / ((e : ℤ) - (i : ℤ))
  · rw [if_pos hr] at e1 e2
    refine ⟨_, hF1 hr k s, ?_, ?_⟩
    · refine rowsAdd_inner hI.1 (rowLoop (J := J) (k := k) (f := fun l => rd wt l *
        (rd v i + (rd v e - rd v i) / ((e : ℤ) - (i : ℤ)) * ((k : ℤ) - (i : ℤ)))) hk g1
          (fun l s => rfl)) ?_ rfl
      intro l hl; rw [e1]
    · refine rowsAdd_congr hI.2 ?_ rfl
      intro l hl; rw [e2, mul_zero]
  · rw [if_neg hr] at e1 e2
    refine ⟨_, hF2 hr k s, ?_⟩
    have := rowLoop2 (J := J) (k := k) (f := fun l => rd wt l * least)
      (g := fun l => rd wt l * (rd v i + (rd v e - rd v i) / ((e : ℤ) - (i : ℤ)) * ((k : ℤ) - (i : ℤ)) - least))
      hk g1 g2 (fun l s => rfl)
    refine ⟨rowsAdd_inner hI.1 this.1 ?_ rfl, rowsAdd_inner hI.2 this.2 ?_ rfl⟩
    · intro l hl; rw [e1]
    · intro l hl; rw [e2]

theorem add_spec (sp : Spline) (v wt : Array Int) (J : ℕ) (h1 : sp.h.size = 21 * J)
    (h2 : sp.g.size = 21 * J) :
    RowsAdd J 21 (fun j l => rd wt l * HH (rd v) j) sp.h (sp.add v wt J).h ∧
    RowsAdd J 21 (fun j l => rd wt l * GG' (rd v) j) sp.g (sp.add v wt J).g := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := hullL_facts (rd v)
  have hsplit := splitH_at (rd v) 20 _ f4
  have hlast := HH_last (rd v)
  have hg := hget v
  have hsz : (lowerHull v).size = (hullL (rd v)).length := by rw [← lowerHull_eq]; simp
  rw [List.getLast?_eq_getElem?, ← hsz, hg _ (by omega), Option.some.injEq] at f3
  rw [List.head?_eq_getElem?, hg _ (by omega), Option.some.injEq] at f2
  have hle : ∀ t < (lowerHull v).size, (lowerHull v)[t]! ≤ 20 := fun t ht =>
    f5 _ (List.mem_of_getElem? (hg t ht))
  have hlt : ∀ t, t + 1 < (lowerHull v).size → (lowerHull v)[t]! < (lowerHull v)[t + 1]! := by
    intro t ht
    obtain ⟨a1, a2⟩ := List.getElem?_eq_some_iff.1 (hg t (by omega))
    obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 (hg (t + 1) ht)
    rw [← a2, ← b2]; exact chain_lt f4 (Nat.lt_succ_self t) b1
  unfold Spline.add
  simp only [Id.run, bind, pure]
  rw [minVal_eq]
  generalize hT : (forIn (m := Id) [1:(lowerHull v).size] _ _ : Id (MProd (Array Int) (Array Int))) = T
  have key : RowsAdd J (lowerHull v)[(lowerHull v).size - 1]! (fun j l => rd wt l * HH (rd v) j) sp.h T.2 ∧
      RowsAdd J (lowerHull v)[(lowerHull v).size - 1]! (fun j l => rd wt l * GG' (rd v) j) sp.g T.1 := by
    rw [← hT]
    refine range_id_inv (a := 1) (n := (lowerHull v).size) (by omega)
      (fun b (s : MProd (Array Int) (Array Int)) =>
        RowsAdd J (lowerHull v)[b - 1]! (fun j l => rd wt l * HH (rd v) j) sp.h s.2 ∧
        RowsAdd J (lowerHull v)[b - 1]! (fun j l => rd wt l * GG' (rd v) j) sp.g s.1) ?_ ?_
    · simp only [Nat.sub_self, f2]
      exact ⟨⟨rfl, by simp⟩, ⟨rfl, by simp⟩⟩
    · intro b hb1 hb2 s hI
      refine ⟨_, rfl, ?_⟩
      obtain ⟨t, rfl⟩ : ∃ t, b = t + 1 := ⟨b - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hI ⊢
      exact seg_loop v wt J _ _ (hlt t hb2) (hle _ hb2) _ sp.h sp.g h1 h2
        (fun k hk1 hk2 => hsplit t _ _ k (hg t (by omega)) (hg (t + 1) hb2) hk1 hk2) s hI
        (fun hr k s => if_pos hr) (fun hr k s => if_neg hr)
  clear hT
  rw [f3] at key
  refine ⟨?_, ?_⟩
  · refine rowsAdd_inner key.1 (rowLoop (J := J) (k := 20) (f := fun l => rd wt l * rd v 20) le_rfl
      (key.1.1.trans h1) (fun l s => rfl)) ?_ rfl
    intro l hl; rw [hlast.1]
  · refine rowsAdd_congr key.2 ?_ rfl
    intro l hl; rw [hlast.2, mul_zero]
end Eval
end UL.Proof_clm_v5

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace Eval

/-! ## `addArcGroup` -/

/-- One processed arc: its group, its tag and weights, and its four integer rows. -/
structure Rec where
  grp : ArcGroup
  p : ℕ × Array Int
  rows : ℕ → Array Int

/-- The `i`-th component of the value quadruple. -/
def comp (V : Int × Int × Int × Int) (i : ℕ) : Int :=
  if i = 0 then V.1 else if i = 1 then V.2.1 else if i = 2 then V.2.2.1 else V.2.2.2

def angOf (law : Law) (t x : Int) (k : ℕ) : Int :=
  law.tilt * D * t * (if k % 2 == 1 then E * law.K - x - t * law.K else x) / (100 * E * (E * law.K))

/-- The rows of a processed arc are the values computed by `arcVals`, with all guards passed. -/
def Good (law : Law) (e0 e1 : EndData) (a : Rec) : Prop :=
  ∃ x0 x1 : Int, law.pos a.grp.x a.grp.y e0.t = some x0 ∧ law.pos a.grp.x a.grp.y e1.t = some x1 ∧
    0 ≤ x0 ∧ x0 + e0.t * law.K ≤ E * law.K ∧ 0 ≤ x1 ∧ x1 + e1.t * law.K ≤ E * law.K ∧
    0 ≤ angOf law e0.t x0 a.p.1 ∧ angOf law e0.t x0 a.p.1 ≤ D ∧
    0 ≤ angOf law e1.t x1 a.p.1 ∧ angOf law e1.t x1 a.p.1 ≤ D ∧
    ∀ v : ℕ, v < 21 → ∃ m0 m1, meshEnd law x0 (e0.t * law.K) v = some m0 ∧
      meshEnd law x1 (e1.t * law.K) v = some m1 ∧
      ∀ i < 4, rd (a.rows i) v = comp (arcVals e0 e1 (9 * (E * law.K) - 1) (9 * (E * law.K)) a.p.1 m0 m1
        (angOf law e0.t x0 a.p.1) (angOf law e1.t x1 a.p.1) v) i

/-- The spline accumulators hold the splits of the processed arcs `L`. -/
def Acc (J first : ℕ) (arr : Array Spline) (L : List Rec) : Prop :=
  arr.size = 4 ∧ ∀ i, first ≤ i → i < 4 →
    (arr[i]!).h.size = 21 * J ∧ (arr[i]!).g.size = 21 * J ∧
    ∀ j ≤ 20, ∀ l < J,
      rd (arr[i]!).h (j * J + l) = (L.map fun a => rd a.p.2 l * HH (rd (a.rows i)) j).sum ∧
      rd (arr[i]!).g (j * J + l) = (L.map fun a => rd a.p.2 l * GG' (rd (a.rows i)) j).sum

theorem acc_step {J first : ℕ} {arr arr' : Array Spline} {L : List Rec} (H : Acc J first arr L)
    (a : Rec) (hs : arr'.size = 4)
    (h : ∀ i, first ≤ i → i < 4 → arr'[i]! = (arr[i]!).add (a.rows i) a.p.2 J) :
    Acc J first arr' (L ++ [a]) := by
  refine ⟨hs, fun i h1 h2 => ?_⟩
  obtain ⟨a1, a2, a3⟩ := H.2 i h1 h2
  obtain ⟨b1, b2⟩ := add_spec (arr[i]!) (a.rows i) a.p.2 J a1 a2
  rw [h i h1 h2]
  refine ⟨b1.1.trans a1, b2.1.trans a2, fun j hj l hl => ?_⟩
  rw [b1.2 j hj l hl, b2.2 j hj l hl, (a3 j hj l hl).1, (a3 j hj l hl).2, if_pos (by omega), if_pos (by omega)]
  simp

theorem guard_b {β : Type} {c : Prop} [Decidable c] {f : PUnit → Option β} {x : β}
    (h : (if c then ((pure PUnit.unit : Option PUnit).bind f) else (none : Option PUnit).bind f) = some x) :
    c ∧ f PUnit.unit = some x := by
  split_ifs at h with hc
  · exact ⟨hc, h⟩
  · cases h

theorem get_push {α : Type} [Inhabited α] (s : Array α) (x : α) (w : ℕ) (hw : w < s.size + 1) :
    (s.push x)[w]! = if w = s.size then x else s[w]! := by
  rw [getElem!_pos _ _ (by simpa using hw), Array.getElem_push]
  split_ifs with h1 h2 h2
  · omega
  · rw [getElem!_pos]
  · rfl
  · omega

theorem rd_push (s : Array Int) (x : Int) (w : ℕ) (hw : w < s.size + 1) :
    rd (s.push x) w = if w = s.size then x else rd s w := by
  have e : ∀ t : Array Int, ∀ i, rd t i = t[i]! := by
    intro t i; unfold rd; rw [Array.getD_eq_getD_getElem?, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]; rfl
  rw [e, e, get_push s x w hw]

/-- The mesh loop. -/
theorem mesh_loop {law : Law} {x0 x1 d0 d1 : Int} {F} {r : MProd (Array MeshEnd) (Array MeshEnd)}
    {b : MProd (Array MeshEnd) (Array MeshEnd)} (hb0 : b.1.size = 0) (hb1 : b.2.size = 0)
    (h : forIn [0:21] b F = some r)
    (hF : ∀ v s, F v s = (meshEnd law x0 d0 v).bind fun a => (meshEnd law x1 d1 v).bind fun a' =>
      some (ForInStep.yield ⟨s.1.push a, s.2.push a'⟩)) :
    ∀ v < 21, meshEnd law x0 d0 v = some r.1[v]! ∧ meshEnd law x1 d1 v = some r.2[v]! := by
  refine (range_opt_inv (Nat.zero_le 21) (fun n (s : MProd (Array MeshEnd) (Array MeshEnd)) => s.1.size = n ∧ s.2.size = n ∧
    ∀ v < n, meshEnd law x0 d0 v = some s.1[v]! ∧ meshEnd law x1 d1 v = some s.2[v]!)
    ⟨hb0, hb1, by simp⟩ ?_ h).2.2
  rintro i - hi s q ⟨h1, h2, h3⟩ hq
  rw [hF, Option.bind_eq_some_iff] at hq
  obtain ⟨a, ha, hq⟩ := hq
  rw [Option.bind_eq_some_iff] at hq
  obtain ⟨a', ha', hq⟩ := hq
  refine ⟨_, (Option.some.inj hq).symm, by simp [h1], by simp [h2], fun v hv => ?_⟩
  simp only
  rw [get_push _ _ _ (by omega), get_push _ _ _ (by omega), h1, h2]
  by_cases hvi : v = i
  · subst hvi; simp [ha, ha']
  · rw [if_neg hvi, if_neg hvi]; exact h3 v (by omega)

abbrev R4 := MProd (Array Int) (MProd (Array Int) (MProd (Array Int) (Array Int)))

/-- The value loop. -/
theorem vals_loop {A : ℕ → Int × Int × Int × Int} {F} {r : R4} {b : R4}
    (hb : b.1.size = 0 ∧ b.2.1.size = 0 ∧ b.2.2.1.size = 0 ∧ b.2.2.2.size = 0)
    (h : forIn [0:21] b F = some r)
    (hF : ∀ v s, F v s = some (ForInStep.yield (⟨s.1.push (A v).1, s.2.1.push (A v).2.1,
      s.2.2.1.push (A v).2.2.1, s.2.2.2.push (A v).2.2.2⟩ : R4))) :
    ∀ v < 21, ∀ i < 4, rd (#[r.1, r.2.1, r.2.2.1, r.2.2.2][i]!) v = comp (A v) i := by
  have := (range_opt_inv (Nat.zero_le 21) (fun n (s : R4) => (s.1.size = n ∧ s.2.1.size = n ∧
    s.2.2.1.size = n ∧ s.2.2.2.size = n) ∧
    ∀ v < n, rd s.1 v = (A v).1 ∧ rd s.2.1 v = (A v).2.1 ∧ rd s.2.2.1 v = (A v).2.2.1 ∧
      rd s.2.2.2 v = (A v).2.2.2) ⟨hb, by simp⟩ ?_ h).2
  · intro v hv i hi
    obtain ⟨h1, h2, h3, h4⟩ := this v hv
    match i, hi with
    | 0, _ => simpa [comp] using h1
    | 1, _ => simpa [comp] using h2
    | 2, _ => simpa [comp] using h3
    | 3, _ => simpa [comp] using h4
  · rintro i - hi s q ⟨⟨h1, h2, h3, h4⟩, h5⟩ hq
    rw [hF] at hq
    refine ⟨_, (Option.some.inj hq).symm, ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4]⟩,
      fun v hv => ?_⟩
    simp only
    rw [rd_push _ _ _ (by omega), rd_push _ _ _ (by omega), rd_push _ _ _ (by omega),
      rd_push _ _ _ (by omega), h1, h2, h3, h4]
    by_cases hvi : v = i
    · subst hvi; simp
    · simp only [if_neg hvi]; exact h5 v (by omega)

/-- The loop adding the four rows. -/
theorem modify_loop {first : ℕ} (hf : first ≤ 4) {G : ℕ → Spline → Spline} {F}
    {arr r : Array Spline} (hs : arr.size = 4) (h : forIn [first:4] arr F = some r)
    (hF : ∀ i s, F i s = some (ForInStep.yield (s.modify i (G i)))) :
    r.size = 4 ∧ ∀ i, first ≤ i → i < 4 → r[i]! = G i (arr[i]!) := by
  have := range_opt_inv hf (fun n (s : Array Spline) => s.size = 4 ∧
    ∀ i, first ≤ i → i < 4 → s[i]! = if i < n then G i (arr[i]!) else arr[i]!)
    ⟨hs, fun i h1 h2 => by rw [if_neg (by omega)]⟩ ?_ h
  · exact ⟨this.1, fun i h1 h2 => by rw [this.2 i h1 h2, if_pos h2]⟩
  · rintro n h1 h2 s q ⟨h3, h4⟩ hq
    rw [hF] at hq
    refine ⟨_, (Option.some.inj hq).symm, by simp [h3], fun i hi hi' => ?_⟩
    rw [getElem!_pos _ _ (by simp [h3, hi']), Array.getElem_modify]
    have := h4 i hi hi'
    rw [getElem!_pos s i (by omega)] at this
    rw [this]
    by_cases hc : n = i
    · subst hc; rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
    · rw [if_neg hc]
      by_cases hd : i < n
      · rw [if_pos hd, if_pos (by omega)]
      · rw [if_neg hd, if_neg (by omega)]

theorem group_spec {law : Law} {e0 e1 : EndData} {first : ℕ} (hf : first ≤ 4)
    {arr arr' : Array Spline} {grp : ArcGroup} {L : List Rec} (hA : Acc law.J first arr L)
    (h : addArcGroup law e0 e1 first arr grp = some arr') :
    ∃ L' : List Rec, L'.map (fun a => (a.grp, a.p)) = grp.arcs.toList.map (fun p => (grp, p)) ∧
      (∀ a ∈ L', Good law e0 e1 a) ∧ Acc law.J first arr' (L ++ L') := by
  unfold addArcGroup at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x0, hx0, x1, hx1, h⟩ := h
  obtain ⟨hg, h⟩ := guard_b h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hg
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨ms, hms, h⟩ := h
  have hmesh := mesh_loop (by simp) (by simp) hms (fun v s => rfl)
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨arr2, hL, he⟩ := h
  obtain rfl := Option.some.inj he
  rw [← Array.forIn_toList] at hL
  have := list_opt_inv _ (fun (done : List (ℕ × Array Int)) (s : Array Spline) => ∃ L' : List Rec,
    L'.map (fun a => (a.grp, a.p)) = done.map (fun p => (grp, p)) ∧
      (∀ a ∈ L', Good law e0 e1 a) ∧ Acc law.J first s (L ++ L')) _ [] _ _ ⟨[], by simp, by simp, by simpa using hA⟩ ?_ hL
  · simpa using this
  · rintro p x q - s r ⟨L', i1, i2, i3⟩ hr
    obtain ⟨ha, hr⟩ := guard_b hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := ha
    rw [Option.bind_eq_some_iff] at hr
    obtain ⟨rows, hrows, hr⟩ := hr
    have hv := vals_loop (A := fun v => arcVals e0 e1 (9 * (E * law.K) - 1) (9 * (E * law.K)) x.1
      ms.1[v]! ms.2[v]! (angOf law e0.t x0 x.1) (angOf law e1.t x1 x.1) v)
      ⟨by simp, by simp, by simp, by simp⟩ hrows (fun v s => rfl)
    rw [Option.bind_eq_some_iff] at hr
    obtain ⟨s', hs', hr⟩ := hr
    obtain ⟨m1, m2⟩ := modify_loop hf i3.1 hs' (fun i s => rfl)
    refine ⟨s', (Option.some.inj hr).symm, L' ++ [⟨grp, x, fun i =>
      #[rows.1, rows.2.1, rows.2.2.1, rows.2.2.2][i]!⟩], by simp [i1], ?_, ?_⟩
    · intro a ha
      rw [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | ha
      · exact i2 a ha
      · subst ha
        exact ⟨x0, x1, hx0, hx1, g1, g2, g3, g4, a1, a2, a3, a4, fun v hv' =>
          ⟨_, _, (hmesh v hv').1, (hmesh v hv').2, hv v hv'⟩⟩
    · rw [← List.append_assoc]
      exact acc_step i3 _ m1 m2
end Eval
end UL.Proof_clm_v5

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace Eval

/-! ## `evaluate` -/

def hhArr (law : Law) (sp : Spline) (r0 r1 : Array Int) (k h : ℕ) : Array Int :=
  (List.range (N + 1)).toArray.map (fun j =>
        (rd sp.h (j * law.J + h) - 3 * D * rd law.missing h) / W +
          down (((N : Int) - j) * rd r0 k + (j : Int) * rd r1 k) (N : Int))

def ggArr (law : Law) (sp : Spline) (h : ℕ) : Array Int :=
  (List.range (N + 1)).toArray.map (fun j => rd sp.g (j * law.J + h) / W)

theorem rd_range_map (f : ℕ → Int) (j : ℕ) (hj : j ≤ 20) :
    rd ((List.range (N + 1)).toArray.map f) j = f j := by
  have : j < N + 1 := by unfold N; omega
  unfold rd
  simp [this]

/-- What is known about the output face of class `h`. -/
def FaceOK (law : Law) (first : ℕ) (arr : Array Spline) (r0 r1 : Array Int) (s0 s1 : Int × Int) (h : ℕ)
    (f : Face) : Prop :=
  f.l0 = s0.1 ∧ f.u0 = s0.2 ∧ f.l1 = s1.1 ∧ f.u1 = s1.2 ∧ f.z.size = 4 ∧
  ∀ k < 4, (k < first → f.z[k]! = ({} : Dual)) ∧ (first ≤ k → ∃ (z1 : Dual) (l u l' u' : Int),
    Dual.support {} (hhArr law (arr[k]!) r0 r1 k h) l u = some z1 ∧
    z1.support (ggArr law (arr[k]!) h) l' u' = some (f.z[k]!))

theorem zs_loop {law : Law} {first : ℕ} (hf : first ≤ 4) {arr : Array Spline} {r0 r1 : Array Int} {h : ℕ}
    {l u : ℕ → Int} {F} {b r : Array Dual} (hb : b = #[{}, {}, {}, {}])
    (hr : forIn [first:4] b F = some r)
    (hF : ∀ k s, F k s = ((s[k]!).support (hhArr law (arr[k]!) r0 r1 k h) (l k) (u k)).bind fun z1 =>
      (z1.support (ggArr law (arr[k]!) h) (u k) (u k)).bind fun z2 => some (ForInStep.yield (s.set! k z2))) :
    r.size = 4 ∧ ∀ k < 4, (k < first → r[k]! = ({} : Dual)) ∧ (first ≤ k → ∃ (z1 : Dual) (l u l' u' : Int),
    Dual.support {} (hhArr law (arr[k]!) r0 r1 k h) l u = some z1 ∧
    z1.support (ggArr law (arr[k]!) h) l' u' = some (r[k]!)) := by
  have hb4 : b.size = 4 := by subst hb; rfl
  have hbz : ∀ k < 4, b[k]! = ({} : Dual) := by
    subst hb; intro k hk
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  clear hb
  have := range_opt_inv hf (fun n (s : Array Dual) => s.size = 4 ∧ ∀ k < 4, (k < first ∨ n ≤ k → s[k]! = ({} : Dual)) ∧
    (first ≤ k → k < n → ∃ (z1 : Dual) (l u l' u' : Int),
    Dual.support {} (hhArr law (arr[k]!) r0 r1 k h) l u = some z1 ∧
    z1.support (ggArr law (arr[k]!) h) l' u' = some (s[k]!)))
    ⟨hb4, fun k hk => ⟨fun _ => hbz k hk, fun h1 h2 => by omega⟩⟩ ?_ hr
  · exact ⟨this.1, fun k hk => ⟨fun h => (this.2 k hk).1 (Or.inl h), fun h => (this.2 k hk).2 h hk⟩⟩
  · rintro n h1 h2 s q ⟨h3, h4⟩ hq
    rw [hF, Option.bind_eq_some_iff] at hq
    obtain ⟨z1, hz1, hq⟩ := hq
    rw [Option.bind_eq_some_iff] at hq
    obtain ⟨z2, hz2, hq⟩ := hq
    rw [(h4 n h2).1 (Or.inr le_rfl)] at hz1
    have hget : ∀ k < 4, (s.set! n z2)[k]! = if n = k then z2 else s[k]! := by
      intro k hk
      rw [getElem!_pos _ _ (by simp [h3, hk]), getElem!_pos s k (by omega)]
      simp [Array.getElem_setIfInBounds, h3, hk]
    refine ⟨_, (Option.some.inj hq).symm, by simp [h3], fun k hk => ?_⟩
    rw [hget k hk]
    by_cases hc : n = k
    · subst hc
      rw [if_pos rfl]
      exact ⟨fun h => by omega, fun _ _ => ⟨z1, _, _, _, _, hz1, hz2⟩⟩
    · rw [if_neg hc]
      exact ⟨fun h => (h4 k hk).1 (by omega), fun h h' => (h4 k hk).2 h (by omega)⟩

theorem evaluate_spec {c : Ctx} {law : Law} {a b : Int} {ph : Phase} {faces : Array Face}
    (h : evaluate c law a b ph = some faces) :
    ∃ (e0 e1 : EndData) (arr : Array Spline) (L : List Rec),
      endData c law ph a = some e0 ∧ endData c law ph b = some e1 ∧
      L.map (fun a => (a.grp, a.p)) =
        law.arcs.toList.flatMap (fun grp => grp.arcs.toList.map fun p => (grp, p)) ∧
      (∀ a ∈ L, Good law e0 e1 a) ∧ Acc law.J (if a == 0 then 1 else 0) arr L ∧
      faces.size = law.J ∧ ∀ h < law.J, FaceOK law (if a == 0 then 1 else 0) arr
        (constTerms law #[e0, e1]).1 (constTerms law #[e0, e1]).2 (expStats (ph.at a)) (expStats (ph.at b))
        h (faces[h]!) := by
  unfold evaluate at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨e0, he0, e1, he1, arr, harr, out, hout, he⟩ := h
  obtain rfl := Option.some.inj he
  have hf : (if a == 0 then 1 else 0 : ℕ) ≤ 4 := by split <;> omega
  generalize hfi : (if a == 0 then 1 else 0 : ℕ) = first at *
  rw [← Array.forIn_toList] at harr
  have h0 : Acc law.J first (Array.replicate 4 (Spline.empty law.J)) [] := by
    refine ⟨by simp, fun i _ hi => ?_⟩
    rw [getElem!_pos _ _ (by simpa using hi), Array.getElem_replicate]
    refine ⟨by simp [Spline.empty, N], by simp [Spline.empty, N], fun j _ l _ => ?_⟩
    have : ∀ n i, rd (Array.replicate n (0 : Int)) i = 0 := by
      intro n i; unfold rd; simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split_ifs <;> rfl
    simp [Spline.empty, this]
  have hA := list_opt_inv _ (fun (done : List ArcGroup) (s : Array Spline) => ∃ L : List Rec,
    L.map (fun a => (a.grp, a.p)) = done.flatMap (fun grp => grp.arcs.toList.map fun p => (grp, p)) ∧
      (∀ a ∈ L, Good law e0 e1 a) ∧ Acc law.J first s L) _ [] _ _ ⟨[], by simp, by simp, h0⟩ ?_ harr
  · obtain ⟨L, l1, l2, l3⟩ := hA
    refine ⟨e0, e1, arr, L, he0, he1, by simpa using l1, l2, l3, ?_⟩
    have := range_opt_inv (Nat.zero_le law.J) (fun n (s : Array Face) => s.size = n ∧ ∀ h < n,
      FaceOK law first arr (constTerms law #[e0, e1]).1 (constTerms law #[e0, e1]).2
        (expStats (ph.at a)) (expStats (ph.at b)) h (s[h]!)) ⟨by simp, by simp⟩ ?_ hout
    · exact this
    · rintro n - hn s q ⟨s1, s2⟩ hq
      rw [Option.bind_eq_some_iff] at hq
      obtain ⟨zs, hzs, hq⟩ := hq
      have hz := zs_loop (law := law) (arr := arr) (r0 := (constTerms law #[e0, e1]).1)
        (r1 := (constTerms law #[e0, e1]).2) (h := n) hf rfl hzs (fun k s => rfl)
      refine ⟨_, (Option.some.inj hq).symm, by simp [s1], fun h hh => ?_⟩
      rw [get_push _ _ _ (by omega), s1]
      by_cases hc : h = n
      · subst hc
        rw [if_pos rfl]
        exact ⟨rfl, rfl, rfl, rfl, hz.1, hz.2⟩
      · rw [if_neg hc]; exact s2 h (by omega)
  · rintro p x q - s r ⟨L, i1, i2, i3⟩ hr
    rw [Option.bind_eq_some_iff] at hr
    obtain ⟨s', hs', hr⟩ := hr
    obtain ⟨L', j1, j2, j3⟩ := group_spec hf i3 hs'
    refine ⟨s', (Option.some.inj hr).symm, L ++ L', by simp [i1, j1], ?_, j3⟩
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact i2 a ha
    · exact j2 a ha

theorem endData_spec {c : Ctx} {law : Law} {ph : Phase} {t : Int} {e : EndData}
    (h : endData c law ph t = some e) : e.t = t ∧ 0 ≤ ph.at t ∧ ph.at t ≤ c.top := by
  unfold endData at h
  simp only at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨rfl, hc.1, hc.2⟩

theorem paperCtx_top : paperCtx.top = 358400000000 := by
  have : paperCtx.knots = paperKnotsFile.map (· * (R / 10000)) := rfl
  unfold Ctx.top
  rw [this]
  simp [rd, paperKnotsFile, R, L]
end Eval
end UL.Proof_clm_v5

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

/-- The three value statements of `BridgeVals.lean` (`expStats_sound`, `arcVals_sound`,
`constTerms_sound`), bundled. -/
def ValsOK : Prop :=
  (∀ {q : Int}, 0 ≤ q → q ≤ 358400000000 →
    0 ≤ (expStats q).1 ∧ (expStats q).1 ≤ (expStats q).2 ∧ (expStats q).2 ≤ 17592186044416 ∧
    ((expStats q).1 : ℝ) / 17592186044416 ≤ exposureLower ((q : ℝ) / 102400000000) ∧
    exposureUpper ((q : ℝ) / 102400000000) ≤ ((expStats q).2 : ℝ) / 17592186044416) ∧
  (∀ {law : Law} {r : List (Int × Int)}, LawFacts law r → ∀ {a b : Int}, law.lo ≤ a → a < b →
    b ≤ law.hi → ∀ {ph : Phase} {e0 e1 : EndData}, endData paperCtx law ph a = some e0 →
    endData paperCtx law ph b = some e1 → ∀ {X Y x0 x1 : Int}, 0 ≤ X →
    X ≤ law.K * (100000000 - law.lo) → 0 ≤ Y → Y ≤ law.K * (100000000 - law.hi) →
    law.pos X Y a = some x0 → law.pos X Y b = some x1 → 0 ≤ x0 →
    x0 + a * law.K ≤ 100000000 * law.K → 0 ≤ x1 → x1 + b * law.K ≤ 100000000 * law.K →
    ∀ {v : Nat}, v ≤ 20 → ∀ {m0 m1 : MeshEnd}, meshEnd law x0 (a * law.K) v = some m0 →
    meshEnd law x1 (b * law.K) v = some m1 → ∀ {k : Nat}, k < 8 → ∀ {ang0 ang1 : Int},
    ang0 = law.tilt * D * a * (if k % 2 == 1 then 100000000 * law.K - x0 - a * law.K else x0) /
      (100 * 100000000 * (100000000 * law.K)) →
    ang1 = law.tilt * D * b * (if k % 2 == 1 then 100000000 * law.K - x1 - b * law.K else x1) /
      (100 * 100000000 * (100000000 * law.K)) →
    0 ≤ ang0 → ang0 ≤ D → 0 ≤ ang1 → ang1 ≤ D →
    ∀ (C : CellQ), C.a = qE a → C.b = qE b →
    let V := arcVals e0 e1 (9 * (100000000 * law.K) - 1) (9 * (100000000 * law.K)) k m0 m1 ang0 ang1 v
    ∀ i : Fin 4,
      (((match i with | 0 => V.1 | 1 => V.2.1 | 2 => V.2.2.1 | 3 => V.2.2.2 : Int)) : ℝ) /
        17592186044416 ≤
      yK paperCostTable (lawQ law r) C (phaseQ ph) ((X : ℚ) / (100000000 * (law.K : ℚ)))
        ((Y : ℚ) / (100000000 * (law.K : ℚ))) (Fin.ofNat 4 (k / 2)) (Fin.ofNat 2 (k % 2)) i
        (meshPoint v)) ∧
  (∀ {law : Law} {r : List (Int × Int)}, LawFacts law r → ∀ {a b : Int}, law.lo ≤ a → a < b →
    b ≤ law.hi → ∀ {ph : Phase} {e0 e1 : EndData}, endData paperCtx law ph a = some e0 →
    endData paperCtx law ph b = some e1 → ∀ (C : CellQ), C.a = qE a → C.b = qE b → ∀ k : Fin 4,
    ((rd (constTerms law #[e0, e1]).1 k.val : ℤ) : ℝ) / 17592186044416 ≤
      aK gammaChk paperCostTable (lawQ law r) C (phaseQ ph) k 0 ∧
    ((rd (constTerms law #[e0, e1]).2 k.val : ℤ) : ℝ) / 17592186044416 ≤
      aK gammaChk paperCostTable (lawQ law r) C (phaseQ ph) k 1)

namespace Eval

theorem aK_affine (γ : ℝ) (T : CostTable) (L : LawQ) (C : CellQ) (φ : PhaseQ) (k : Fin 4) (X : ℝ) :
    aK γ T L C φ k X = (1 - X) * aK γ T L C φ k 0 + X * aK γ T L C φ k 1 := by
  have h : ∀ i j r, aTerm γ T L C φ i j r X =
      (1 - X) * aTerm γ T L C φ i j r 0 + X * aTerm γ T L C φ i j r 1 := by
    intro i j r; unfold aTerm; ring
  unfold aK tripleSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · exact h i j r
  · ring

theorem good_row (hV : ValsOK) {law : Law} {r : List (Int × Int)} (hF : LawFacts law r) {a b : Int}
    (hla : law.lo ≤ a) (hab : a < b) (hbh : b ≤ law.hi) {ph : Phase} {e0 e1 : EndData}
    (h0 : endData paperCtx law ph a = some e0) (h1 : endData paperCtx law ph b = some e1)
    {x : Rec} (hx : Good law e0 e1 x) (hg : x.grp ∈ law.arcs.toList) (hp : x.p ∈ x.grp.arcs.toList)
    (C : CellQ) (ha : C.a = qE a) (hb : C.b = qE b) (i : Fin 4) (v : ℕ) (hv : v ≤ 20) :
    (rd (x.rows i.val) v : ℝ) / 17592186044416 ≤
      yK paperCostTable (lawQ law r) C (phaseQ ph) ((x.grp.x : ℚ) / (100000000 * (law.K : ℚ)))
        ((x.grp.y : ℚ) / (100000000 * (law.K : ℚ))) (Fin.ofNat 4 (x.p.1 / 2)) (Fin.ofNat 2 (x.p.1 % 2)) i
        (meshPoint v) := by
  obtain ⟨t0, -, -⟩ := endData_spec h0
  obtain ⟨t1, -, -⟩ := endData_spec h1
  obtain ⟨x0, x1, p0, p1, g1, g2, g3, g4, a1, a2, a3, a4, hrow⟩ := hx
  obtain ⟨m0, m1, hm0, hm1, hr⟩ := hrow v (by omega)
  rw [t0] at p0 g2 a1 a2 hm0 hr
  rw [t1] at p1 g4 a3 a4 hm1 hr
  obtain ⟨f1, f2, f3, f4, f5⟩ := hF.arcs_ok _ hg
  have key := hV.2.1 hF hla hab hbh h0 h1 f1 f2 f3 f4 p0 p1 g1 g2 g3 g4 hv hm0 hm1 (f5 _ hp).1
    (ang0 := angOf law a x0 x.p.1) (ang1 := angOf law b x1 x.p.1) rfl rfl a1 a2 a3 a4 C ha hb i
  rw [hr i.val i.isLt]
  refine le_trans (le_of_eq ?_) key
  fin_cases i <;> rfl

/-- Two successive supports give a dual below the aggregated score. -/
theorem dual_add {z1 z2 : Dual} {hh gg : Array Int} {l u l' u' : Int}
    (h1 : Dual.support {} hh l u = some z1) (h2 : z1.support gg l' u' = some z2) :
    0 ≤ z2.b ∧ z2.c ≤ 0 ∧ ∃ a1 s1 a2 s2 : Int,
      (∀ j : ℕ, j ≤ 20 → (a1 : ℝ) + (s1 : ℝ) / 20 * j ≤ rd hh j) ∧
      (∀ j : ℕ, j ≤ 20 → (a2 : ℝ) + (s2 : ℝ) / 20 * j ≤ rd gg j) ∧
      ∀ X u : ℝ, X ≤ u → (z2.a : ℝ) + z2.b * X + z2.c * u ≤ (a1 : ℝ) + s1 * X + (a2 + s2 * u) := by
  obtain ⟨a1, b1, c1, e1, e2, e3, e4, e5, -, e6⟩ := support_spec h1
  obtain ⟨a2, b2, c2, d1, d2, d3, d4, d5, -, d6⟩ := support_spec h2
  have q1 : z1.a = a1 := by rw [e1]; exact zero_add _
  have q2 : z1.b = b1 := by rw [e2]; exact zero_add _
  have q3 : z1.c = c1 := by rw [e3]; exact zero_add _
  rw [q1] at d1; rw [q2] at d2; rw [q3] at d3
  refine ⟨by omega, by omega, a1, b1 + c1, a2, b2 + c2, e6, d6, fun X u hXu => ?_⟩
  rw [d1, d2, d3]
  push_cast
  have e5' : (c1 : ℝ) ≤ 0 := by exact_mod_cast e5
  have d4' : (0 : ℝ) ≤ b2 := by exact_mod_cast d4
  nlinarith

theorem phase_eval (ph : Phase) (t : Int) :
    (phaseQ ph).eval ((qE t : ℚ) : ℝ) = ((ph.at t : Int) : ℝ) / 102400000000 := by
  unfold PhaseQ.eval phaseQ qE qR Phase.at
  push_cast
  ring

end Eval
open Eval

theorem evaluate_sound (hV : ValsOK) {law : Law} {r : List (Int × Int)} (hF : LawFacts law r)
    {a b : Int} (hla : law.lo ≤ a) (hab : a < b) (hbh : b ≤ law.hi) {ph : Phase}
    {faces : Array Face} (h : evaluate paperCtx law a b ph = some faces) :
    faces.size = law.J ∧ ∀ c < law.J, ∀ C : CellQ, C.a = qE a → C.b = qE b →
      FaceValid gammaChk paperCostTable (lawQ law r) (arcsQ law) (missingQ law) c C (phaseQ ph)
        (faceQ faces[c]!) := by
  obtain ⟨e0, e1, arr, L, h0, h1, hL, hG, hA, hsz, hfaces⟩ := evaluate_spec h
  refine ⟨hsz, fun c hc C hCa hCb => ?_⟩
  obtain ⟨z1, z2, z3, z4, z5, hz⟩ := hfaces c hc
  generalize faces[c]! = f at *
  clear hfaces h
  obtain ⟨-, qa0, qa1⟩ := endData_spec h0
  obtain ⟨-, qb0, qb1⟩ := endData_spec h1
  rw [paperCtx_top] at qa1 qb1
  have ea := hV.1 qa0 qa1
  have eb := hV.1 qb0 qb1
  have hfirst : C.a = 0 ↔ a = 0 := by
    rw [hCa]; unfold qE
    constructor
    · intro h; have : (a : ℚ) = 0 := by linarith
      exact_mod_cast this
    · rintro rfl; simp
  have hdual0 : ∀ k : Fin 4, k.val < (if a == 0 then 1 else 0) → (faceQ f).dual k = (0, 0, 0) := by
    intro k hk
    unfold faceQ
    simp only [(hz k.val k.isLt).1 hk]
    simp [qD]
  have hsome : ∀ k : Fin 4, ¬ k.val < (if a == 0 then 1 else 0) → ∃ (z1 : Dual) (l u l' u' : Int),
      Dual.support {} (hhArr law (arr[k.val]!) (constTerms law #[e0, e1]).1 (constTerms law #[e0, e1]).2 k.val c) l u = some z1 ∧
      z1.support (ggArr law (arr[k.val]!) c) l' u' = some (f.z[k.val]!) :=
    fun k hk => (hz k.val k.isLt).2 (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · change ((qD f.l0 : ℚ) : ℝ) ≤ exposureLower ((phaseQ ph).eval (C.a : ℝ)) ∧
        exposureUpper ((phaseQ ph).eval (C.a : ℝ)) ≤ ((qD f.u0 : ℚ) : ℝ)
      rw [hCa, phase_eval, z1, z2]
      unfold qD; push_cast
      exact ea.2.2.2
    · change ((qD f.l1 : ℚ) : ℝ) ≤ exposureLower ((phaseQ ph).eval (C.b : ℝ)) ∧
        exposureUpper ((phaseQ ph).eval (C.b : ℝ)) ≤ ((qD f.u1 : ℚ) : ℝ)
      rw [hCb, phase_eval, z3, z4]
      unfold qD; push_cast
      exact eb.2.2.2
  · intro k
    by_cases hk : k.val < (if a == 0 then 1 else 0)
    · rw [hdual0 k hk]; simp
    · obtain ⟨y, l, u, l', u', s1, s2⟩ := hsome k hk
      obtain ⟨b1, b2, -⟩ := dual_add s1 s2
      unfold faceQ qD
      constructor
      · exact div_nonneg (by exact_mod_cast b1) (by norm_num)
      · exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast b2) (by norm_num)
  · intro h
    apply hdual0
    rw [hfirst] at h
    simp [h]
  · intro k hk X u hX hXu hu p hp
    have hk' : ¬ k.val < (if a == 0 then 1 else 0) := by
      intro h'
      apply hk
      split at h'
      · rename_i h2
        exact ⟨hfirst.2 (by simpa using h2), Fin.ext (by simpa using h')⟩
      · omega
    obtain ⟨y, l, v, l', u', s1, s2⟩ := hsome k hk'
    obtain ⟨-, -, a1, t1, a2, t2, d1, d2, d3⟩ := dual_add s1 s2
    obtain ⟨-, -, hacc⟩ := hA.2 k.val (by omega) k.isLt
    -- index the processed arcs by the arcs of the certificate
    have harcs : arcsQ law = L.map (fun x : Rec =>
        ({ x := (x.grp.x : ℚ) / (100000000 * (law.K : ℚ))
           y := (x.grp.y : ℚ) / (100000000 * (law.K : ℚ))
           cls := Fin.ofNat 4 (x.p.1 / 2)
           bit := Fin.ofNat 2 (x.p.1 % 2)
           wt := x.p.2.toList.map qW } : ArcQ)) := by
      have := congrArg (List.map (fun x : ArcGroup × (ℕ × Array Int) =>
        ({ x := (x.1.x : ℚ) / (100000000 * (law.K : ℚ))
           y := (x.1.y : ℚ) / (100000000 * (law.K : ℚ))
           cls := Fin.ofNat 4 (x.2.1 / 2)
           bit := Fin.ofNat 2 (x.2.1 % 2)
           wt := x.2.2.toList.map qW } : ArcQ))) hL
      rw [List.map_map, List.map_flatMap] at this
      simp only [List.map_map] at this
      exact this.symm
    have hmem : ∀ x ∈ L, x.grp ∈ law.arcs.toList ∧ x.p ∈ x.grp.arcs.toList := by
      intro x hx
      have : (x.grp, x.p) ∈ L.map (fun a => (a.grp, a.p)) := List.mem_map.2 ⟨x, hx, rfl⟩
      rw [hL, List.mem_flatMap] at this
      obtain ⟨g, hg, hq⟩ := this
      obtain ⟨q, hq, he⟩ := List.mem_map.1 hq
      rw [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hg, hq⟩
    have hwt : ∀ t : Array Int, (t.toList.map qW).getD c 0 = qW (rd t c) := by
      intro t
      unfold rd
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getD_eq_getD_getElem?, Array.getElem?_toList]
      cases t[c]? <;> simp [qW]
    revert p hp
    rw [harcs]
    intro p hp
    have hlen : ∀ g : Fin (L.map (fun x : Rec =>
        ({ x := (x.grp.x : ℚ) / (100000000 * (law.K : ℚ))
           y := (x.grp.y : ℚ) / (100000000 * (law.K : ℚ))
           cls := Fin.ofNat 4 (x.p.1 / 2)
           bit := Fin.ofNat 2 (x.p.1 % 2)
           wt := x.p.2.toList.map qW } : ArcQ))).length, g.val < L.length := fun g => by
      have := g.isLt; simpa using this
    have hsumL : ∀ F : Rec → ℤ, (L.map F).sum = ∑ g : Fin (L.map (fun x : Rec =>
        ({ x := (x.grp.x : ℚ) / (100000000 * (law.K : ℚ))
           y := (x.grp.y : ℚ) / (100000000 * (law.K : ℚ))
           cls := Fin.ofNat 4 (x.p.1 / 2)
           bit := Fin.ofNat 2 (x.p.1 % 2)
           wt := x.p.2.toList.map qW } : ArcQ))).length, F (L[g.val]'(hlen g)) := by
      intro F
      rw [← Fin.sum_univ_fun_getElem]
      exact Fintype.sum_equiv (finCongr (by simp)) _ _ (fun i => rfl)
    have hcon := hV.2.2 hF hla hab hbh h0 h1 C hCa hCb k
    have main := agg_bound (fun g => rd (L[g.val]'(hlen g)).p.2 c) ?_
      (fun g => rd ((L[g.val]'(hlen g)).rows k.val))
      (fun g m => yK paperCostTable (lawQ law r) C (phaseQ ph)
        (((L[g.val]'(hlen g)).grp.x : ℚ) / (100000000 * (law.K : ℚ)))
        (((L[g.val]'(hlen g)).grp.y : ℚ) / (100000000 * (law.K : ℚ)))
        (Fin.ofNat 4 ((L[g.val]'(hlen g)).p.1 / 2)) (Fin.ofNat 2 ((L[g.val]'(hlen g)).p.1 % 2)) k
        (meshPoint m)) ?_
      (rd law.missing c) (rd (constTerms law #[e0, e1]).1 k.val) (rd (constTerms law #[e0, e1]).2 k.val)
      _ _ ?_ ?_ a1 t1 a2 t2 d1 d2 hX hXu hu p hp
    · have hd := d3 X u hXu
      calc dualValR ((faceQ f).dual k) X u
          = (((f.z[k.val]!).a : ℝ) + (f.z[k.val]!).b * X + (f.z[k.val]!).c * u) / 17592186044416 := by
            unfold dualValR faceQ qD; push_cast; ring
        _ ≤ _ := div_le_div_of_nonneg_right hd (by norm_num)
        _ ≤ _ := main
        _ ≤ _ := by
            apply add_le_add
            · apply le_of_eq
              congr 1
              · refine Finset.sum_congr rfl fun g _ => ?_
                simp only [List.get_eq_getElem, List.getElem_map, hwt]
                congr 1
                unfold qW; push_cast; rfl
              · unfold missingQ; rw [hwt]; unfold qW; push_cast; rfl
            · rw [aK_affine]
              exact add_le_add (mul_le_mul_of_nonneg_left hcon.1 (by linarith))
                (mul_le_mul_of_nonneg_left hcon.2 hX)
    · intro g
      obtain ⟨m1, m2⟩ := hmem _ (List.getElem_mem (hlen g))
      obtain ⟨_, -, hw⟩ := (hF.arcs_ok _ m1).2.2.2.2 _ m2
      simp only
      unfold rd
      rw [Array.getD_eq_getD_getElem?]
      cases hq : (L[g.val]'(hlen g)).p.2[c]? with
      | none => simp
      | some w =>
        simp only [Option.getD_some]
        exact hw w (by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hq)
    · intro g m hm
      obtain ⟨m1, m2⟩ := hmem _ (List.getElem_mem (hlen g))
      exact good_row hV hF hla hab hbh h0 h1 (hG _ (List.getElem_mem (hlen g))) m1 m2 C hCa hCb k m hm
    · intro j hj
      unfold hhArr
      rw [rd_range_map _ _ hj, (hacc j hj c hc).1, hsumL]
      rfl
    · intro j hj
      unfold ggArr
      rw [rd_range_map _ _ hj, (hacc j hj c hc).2, hsumL]
      rfl

end UL.Proof_clm_v5
