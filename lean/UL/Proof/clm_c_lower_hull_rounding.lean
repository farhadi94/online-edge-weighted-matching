import UL.Stmt.clm_c_lower_hull_rounding
import UL.Stmt.lem_4_2
import UL.Stmt.lem_5_1
set_option autoImplicit false

namespace UL

namespace Proof_clm_c_lower_hull_rounding_Race2

open ClmCLowerHullRounding

/-! ### Basic arithmetic and grid helpers -/

private lemma int_ediv_cast_le {a b : ℤ} (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

private lemma int_ediv_nonneg_iff {a b : ℤ} (hb : 0 < b) : 0 ≤ a / b ↔ 0 ≤ a := by
  constructor
  · intro h
    exact (Int.mul_nonneg h hb.le).trans (Int.ediv_mul_le a hb.ne')
  · intro h
    exact Int.ediv_nonneg h hb.le

private lemma int_ediv_nonpos_of_nonpos {a b : ℤ} (hb : 0 < b) (ha : a ≤ 0) : a / b ≤ 0 := by
  by_contra h
  push_neg at h
  have h1 : 0 < (a / b) * b := Int.mul_pos h hb
  have h2 : (a / b) * b ≤ a := Int.ediv_mul_le a hb.ne'
  omega

private lemma dualEval_div_le {D : ℤ} (hD : 0 < D) (d : ℤ × ℤ × ℤ) (l u : ℤ) :
    (dualEval D d l u : ℝ) / (D : ℝ) ≤
      (d.1 : ℝ) / (D : ℝ) +
        ((d.2.1 : ℝ) / (D : ℝ)) * ((l : ℝ) / (D : ℝ)) +
        ((d.2.2 : ℝ) / (D : ℝ)) * ((u : ℝ) / (D : ℝ)) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have h1 : (((d.2.1 * l) / D : ℤ) : ℝ) ≤ (d.2.1 : ℝ) * (l : ℝ) / (D : ℝ) := by
    simpa only [Int.cast_mul] using int_ediv_cast_le (a := d.2.1 * l) hD
  have h2 : (((d.2.2 * u) / D : ℤ) : ℝ) ≤ (d.2.2 : ℝ) * (u : ℝ) / (D : ℝ) := by
    simpa only [Int.cast_mul] using int_ediv_cast_le (a := d.2.2 * u) hD
  have hsum : (dualEval D d l u : ℝ) ≤
      (d.1 : ℝ) + (d.2.1 : ℝ) * (l : ℝ) / (D : ℝ) + (d.2.2 : ℝ) * (u : ℝ) / (D : ℝ) := by
    unfold dualEval
    push_cast
    linarith
  have hdiv := div_le_div_of_nonneg_right hsum hDR.le
  refine hdiv.trans_eq ?_
  ring

private lemma grid_decomp {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (N : ℝ)) :
    let k := min (N - 1) (Nat.floor x)
    let θ := x - (k : ℝ)
    k < N ∧ 0 ≤ θ ∧ θ ≤ 1 ∧ (k : ℝ) ≤ x ∧ x ≤ ((k + 1 : ℕ) : ℝ) ∧
      (1 - θ) * (k : ℝ) + θ * ((k + 1 : ℕ) : ℝ) = x := by
  dsimp only
  set k := min (N - 1) (Nat.floor x)
  have hk_lt : k < N := by omega
  have hk_le_floor : k ≤ Nat.floor x := min_le_right _ _
  have hkx : (k : ℝ) ≤ x :=
    (Nat.cast_le.mpr hk_le_floor).trans (Nat.floor_le hx.1)
  have hxk1 : x ≤ ((k + 1 : ℕ) : ℝ) := by
    rcases le_total (N - 1) (Nat.floor x) with h | h
    · have hk_eq : k = N - 1 := min_eq_left h
      have hk1 : k + 1 = N := by omega
      rw [hk1]
      exact hx.2
    · have hk_eq : k = Nat.floor x := min_eq_right h
      rw [hk_eq, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one x).le
  have hθ0 : 0 ≤ x - (k : ℝ) := sub_nonneg.mpr hkx
  have hθ1 : x - (k : ℝ) ≤ 1 := by
    rw [Nat.cast_add, Nat.cast_one] at hxk1
    linarith
  refine ⟨hk_lt, hθ0, hθ1, hkx, hxk1, ?_⟩
  push_cast
  ring

/-! ### Segment slope and line lemmas -/

private lemma segLine_left (y : ℕ → ℝ) (i e : ℕ) : segLine y i e (i : ℝ) = y i := by
  simp [segLine]

private lemma segLine_right (y : ℕ → ℝ) {i e : ℕ} (hie : i < e) :
    segLine y i e (e : ℝ) = y e := by
  have hne : (e : ℝ) - (i : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hie.ne')
  simp only [segLine, segSlope]
  field_simp [hne]
  ring

private lemma segLine_affine (y : ℕ → ℝ) (i e : ℕ) (a b x₁ x₂ : ℝ) (hab : a + b = 1) :
    segLine y i e (a * x₁ + b * x₂) = a * segLine y i e x₁ + b * segLine y i e x₂ := by
  unfold segLine
  have hb : b = 1 - a := by linarith
  rw [hb]
  ring

private lemma cross_ge_iff_slope_le (y : ℕ → ℝ) {i p k : ℕ} (hip : i < p) (hpk : p < k) :
    (y k - y p) * ((p : ℝ) - (i : ℝ)) ≤ (y p - y i) * ((k : ℝ) - (p : ℝ)) ↔
      segSlope y p k ≤ segSlope y i p := by
  have h1 : (0 : ℝ) < (p : ℝ) - (i : ℝ) := sub_pos.mpr (by exact_mod_cast hip)
  have h2 : (0 : ℝ) < (k : ℝ) - (p : ℝ) := sub_pos.mpr (by exact_mod_cast hpk)
  unfold segSlope
  rw [div_le_div_iff₀ h2 h1]

private lemma int_cross_iff_slope_le (v : ℕ → ℤ) {i p k : ℕ} (hip : i < p) (hpk : p < k) :
    (v k - v p) * ((p : ℤ) - (i : ℤ)) ≤ (v p - v i) * ((k : ℤ) - (p : ℤ)) ↔
      segSlope (fun n => (v n : ℝ)) p k ≤ segSlope (fun n => (v n : ℝ)) i p := by
  rw [← cross_ge_iff_slope_le (fun n => (v n : ℝ)) hip hpk]
  constructor <;> intro h <;> exact_mod_cast h

private lemma popped_above_chord (y : ℕ → ℝ) {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (hslope : segSlope y b c ≤ segSlope y a b) :
    segLine y a c (b : ℝ) ≤ y b := by
  have hac : a < c := hab.trans hbc
  have h3 : (0 : ℝ) < (c : ℝ) - (a : ℝ) := sub_pos.mpr (by exact_mod_cast hac)
  have hcross : (y c - y b) * ((b : ℝ) - (a : ℝ)) ≤ (y b - y a) * ((c : ℝ) - (b : ℝ)) :=
    (cross_ge_iff_slope_le y hab hbc).mpr hslope
  unfold segLine segSlope
  rw [← le_sub_iff_add_le', div_mul_eq_mul_div, div_le_iff₀ h3]
  nlinarith

private lemma segLine_le_segLine_of_endpoints (y : ℕ → ℝ) {i₁ e₁ i₂ e₂ : ℕ} {b c x : ℝ}
    (hbc : b < c) (hb : segLine y i₁ e₁ b ≤ segLine y i₂ e₂ b)
    (hc : segLine y i₁ e₁ c ≤ segLine y i₂ e₂ c) (hbx : b ≤ x) (hxc : x ≤ c) :
    segLine y i₁ e₁ x ≤ segLine y i₂ e₂ x := by
  have hpos : 0 < c - b := sub_pos.mpr hbc
  let t := (x - b) / (c - b)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hbx) hpos.le
  have ht1 : t ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hxc b) hpos.le
  have hx_eq : x = (1 - t) * b + t * c := by
    dsimp [t]; field_simp [hpos.ne']; ring
  rw [hx_eq, segLine_affine y i₁ e₁ _ _ _ _ (by ring), segLine_affine y i₂ e₂ _ _ _ _ (by ring)]
  nlinarith

private lemma segLine_le_next_right (y : ℕ → ℝ) {a b c : ℕ} (hab : a < b)
    (hslope : segSlope y a b ≤ segSlope y b c) {x : ℝ} (hbx : (b : ℝ) ≤ x) :
    segLine y a b x ≤ segLine y b c x := by
  have h1 : segLine y a b (b : ℝ) = y b := segLine_right y hab
  unfold segLine at h1 ⊢
  nlinarith

private lemma segLine_next_le_left (y : ℕ → ℝ) {a b c : ℕ} (hab : a < b)
    (hslope : segSlope y a b ≤ segSlope y b c) {x : ℝ} (hxb : x ≤ (b : ℝ)) :
    segLine y b c x ≤ segLine y a b x := by
  have h1 : segLine y a b (b : ℝ) = y b := segLine_right y hab
  unfold segLine at h1 ⊢
  nlinarith

/-! ### `adjPairs` and `adjTriples` helpers -/

private lemma adjPairs_cons_cons {α : Type*} {a b : α} {l : List α} {p : α × α} :
    p ∈ adjPairs (a :: b :: l) ↔ p = (a, b) ∨ p ∈ adjPairs (b :: l) :=
  List.mem_cons

private lemma adjPairs_cons_subset {α : Type*} {a : α} {l : List α} {p : α × α}
    (hp : p ∈ adjPairs l) : p ∈ adjPairs (a :: l) := by
  cases l with
  | nil => simp [adjPairs] at hp
  | cons b rest => exact List.mem_cons_of_mem _ hp

private lemma adjTriples_cons_subset {α : Type*} {a : α} {l : List α} {t : α × α × α}
    (ht : t ∈ adjTriples l) : t ∈ adjTriples (a :: l) := by
  cases l with
  | nil => simp [adjTriples] at ht
  | cons b rest =>
    cases rest with
    | nil => simp [adjTriples] at ht
    | cons c rest' => exact List.mem_cons_of_mem _ ht

private lemma mem_adjPairs_iff {α : Type*} :
    ∀ (l : List α) (p : α × α),
      p ∈ adjPairs l ↔ ∃ (i : ℕ) (h : i + 1 < l.length), p = (l[i], l[i + 1])
  | [], p => by simp [adjPairs]
  | [a], p => by simp [adjPairs]
  | a :: b :: rest, p => by
    simp only [adjPairs, List.mem_cons, mem_adjPairs_iff (b :: rest) p]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨i + 1, by simp at hi ⊢; omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨j, by simp at hi ⊢; omega, rfl⟩

private lemma mem_adjTriples_iff {α : Type*} :
    ∀ (l : List α) (t : α × α × α),
      t ∈ adjTriples l ↔ ∃ (i : ℕ) (h : i + 2 < l.length), t = (l[i], l[i + 1], l[i + 2])
  | [], t => by simp [adjTriples]
  | [a], t => by simp [adjTriples]
  | [a, b], t => by simp [adjTriples]
  | a :: b :: c :: rest, t => by
    simp only [adjTriples, List.mem_cons, mem_adjTriples_iff (b :: c :: rest) t]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨i + 1, by simp at hi ⊢; omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨j, by simp at hi ⊢; omega, rfl⟩

private lemma mem_adjPairs_reverse {α : Type*} {l : List α} {p : α × α}
    (hp : p ∈ adjPairs l.reverse) : (p.2, p.1) ∈ adjPairs l := by
  rw [mem_adjPairs_iff] at hp ⊢
  rcases hp with ⟨i, hi, rfl⟩
  have hlen : i + 1 < l.length := by simpa using hi
  refine ⟨l.length - 1 - (i + 1), by omega, ?_⟩
  simp only [List.getElem_reverse]
  have h1 : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
  simp [h1]

private lemma mem_adjTriples_reverse {α : Type*} {l : List α} {t : α × α × α}
    (ht : t ∈ adjTriples l.reverse) : (t.2.2, t.2.1, t.1) ∈ adjTriples l := by
  rw [mem_adjTriples_iff] at ht ⊢
  rcases ht with ⟨i, hi, rfl⟩
  have hlen : i + 2 < l.length := by simpa using hi
  refine ⟨l.length - 1 - (i + 2), by omega, ?_⟩
  simp only [List.getElem_reverse]
  have h1 : l.length - 1 - (i + 2) + 1 = l.length - 1 - (i + 1) := by omega
  have h2 : l.length - 1 - (i + 2) + 2 = l.length - 1 - i := by omega
  simp [h1, h2]

private lemma adjPairs_lt_of_isChain {l : List ℕ} (hc : l.IsChain (· < ·))
    {p : ℕ × ℕ} (hp : p ∈ adjPairs l) : p.1 < p.2 := by
  induction l with
  | nil => simp [adjPairs] at hp
  | cons a rest ih =>
    cases rest with
    | nil => simp [adjPairs] at hp
    | cons b rest' =>
      rcases adjPairs_cons_cons.mp hp with rfl | hp'
      · exact (List.isChain_cons_cons.mp hc).1
      · exact ih (List.isChain_cons_cons.mp hc).2 hp'

private lemma adjPairs_mem_of_mem {α : Type*} {l : List α} {p : α × α}
    (hp : p ∈ adjPairs l) : p.1 ∈ l ∧ p.2 ∈ l := by
  rcases (mem_adjPairs_iff l p).mp hp with ⟨i, hi, rfl⟩
  exact ⟨List.getElem_mem (by omega), List.getElem_mem hi⟩

private lemma adjPairs_head_le_fst :
    ∀ (u : ℕ) (rs : List ℕ), (u :: rs).IsChain (· < ·) →
      ∀ p ∈ adjPairs (u :: rs), u ≤ p.1
  | _, [], _, p, hp => by simp [adjPairs] at hp
  | u, v :: rs', hc, p, hp => by
    rcases adjPairs_cons_cons.mp hp with rfl | hp'
    · exact le_rfl
    · have huv : u < v := (List.isChain_cons_cons.mp hc).1
      exact huv.le.trans (adjPairs_head_le_fst v rs' (List.isChain_cons_cons.mp hc).2 p hp')

private lemma mem_le_head_of_decr :
    ∀ (l : List ℕ) (hne : l ≠ []), l.IsChain (fun a b => b < a) →
      ∀ j ∈ l, j ≤ l.head hne
  | [], hne, _, _, _ => absurd rfl hne
  | [a], _, _, j, hj => by simp at hj; subst hj; simp
  | a :: b :: rest, _, hc, j, hj => by
    simp only [List.head_cons]
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact le_rfl
    · have hba : b < a := (List.isChain_cons_cons.mp hc).1
      have ih := mem_le_head_of_decr (b :: rest) (List.cons_ne_nil _ _)
        (List.isChain_cons_cons.mp hc).2 j hj'
      simp only [List.head_cons] at ih
      exact ih.trans hba.le

private lemma exists_adjPair_of_mem {α : Type*} :
    ∀ (l : List α), 2 ≤ l.length → ∀ j ∈ l, ∃ p ∈ adjPairs l, j = p.1 ∨ j = p.2
  | [], h, _, _ => by simp at h
  | [_], h, _, _ => by simp at h
  | [a, b], _, j, hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    exact ⟨(a, b), by simp [adjPairs], hj⟩
  | a :: b :: c :: rest, _, j, hj => by
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact ⟨(j, b), List.mem_cons_self, Or.inl rfl⟩
    · rcases exists_adjPair_of_mem (b :: c :: rest) (by simp) j hj' with ⟨p, hp, hjp⟩
      exact ⟨p, List.mem_cons_of_mem _ hp, hjp⟩

private lemma adjPairs_cover_real :
    ∀ (l : List ℕ) {a b : ℕ}, 2 ≤ l.length → l.head? = some a → l.getLast? = some b →
      ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) →
        ∃ p ∈ adjPairs l, (p.1 : ℝ) ≤ x ∧ x ≤ (p.2 : ℝ)
  | [], _, _, h, _, _, _, _, _ => by simp at h
  | [_], _, _, h, _, _, _, _, _ => by simp at h
  | [i, e], a, b, _, ha, hb, x, hax, hxb => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hb
    subst ha hb
    exact ⟨(i, e), List.mem_cons_self, hax, hxb⟩
  | i :: e :: c :: rest, a, b, _, ha, hb, x, hax, hxb => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    by_cases hxe : x ≤ (e : ℝ)
    · exact ⟨(i, e), List.mem_cons_self, hax, hxe⟩
    · have hex : (e : ℝ) ≤ x := (lt_of_not_ge hxe).le
      have hb' : (e :: c :: rest).getLast? = some b := by simpa using hb
      rcases adjPairs_cover_real (e :: c :: rest) (by simp) rfl hb' x hex hxb with ⟨p, hp, h1, h2⟩
      exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩

private lemma adjPairs_cover_nat :
    ∀ (l : List ℕ) {a b : ℕ}, 2 ≤ l.length → l.head? = some a → l.getLast? = some b →
      ∀ k : ℕ, a ≤ k → k < b →
        ∃ p ∈ adjPairs l, p.1 ≤ k ∧ k < p.2
  | [], _, _, h, _, _, _, _, _ => by simp at h
  | [_], _, _, h, _, _, _, _, _ => by simp at h
  | [i, e], a, b, _, ha, hb, k, hak, hkb => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hb
    subst ha hb
    exact ⟨(i, e), List.mem_cons_self, hak, hkb⟩
  | i :: e :: c :: rest, a, b, _, ha, hb, k, hak, hkb => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    by_cases hke : k < e
    · exact ⟨(i, e), List.mem_cons_self, hak, hke⟩
    · have hek : e ≤ k := Nat.le_of_not_lt hke
      have hb' : (e :: c :: rest).getLast? = some b := by simpa using hb
      rcases adjPairs_cover_nat (e :: c :: rest) (by simp) rfl hb' k hek hkb with ⟨p, hp, h1, h2⟩
      exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩

/-! ### Monotone-chain scan invariant -/

private structure StackInv (y : ℕ → ℝ) (m : ℕ) (stk : List ℕ) : Prop where
  nonempty : stk ≠ []
  head_eq : stk.head nonempty = m
  last_eq : stk.getLast nonempty = 0
  strictDecr : stk.IsChain (fun a b => b < a)
  slopesIncr : ∀ t ∈ adjTriples stk, segSlope y t.2.2 t.2.1 < segSlope y t.2.1 t.1
  belowAll : ∀ p ∈ adjPairs stk, ∀ x ≤ m, segLine y p.2 p.1 (x : ℝ) ≤ y x

private structure PopInv (y : ℕ → ℝ) (m k : ℕ) (cur : List ℕ) : Prop where
  nonempty : cur ≠ []
  head_le : cur.head nonempty ≤ m
  last_eq : cur.getLast nonempty = 0
  strictDecr : cur.IsChain (fun a b => b < a)
  slopesIncr : ∀ t ∈ adjTriples cur, segSlope y t.2.2 t.2.1 < segSlope y t.2.1 t.1
  belowAll : ∀ p ∈ adjPairs cur, ∀ x ≤ m, segLine y p.2 p.1 (x : ℝ) ≤ y x
  tailBelow : ∀ x ≤ m, cur.head nonempty ≤ x → segLine y (cur.head nonempty) k (x : ℝ) ≤ y x

private lemma popInv_init (y : ℕ → ℝ) {m : ℕ} {stk : List ℕ} (hinv : StackInv y m stk) :
    PopInv y m (m + 1) stk := by
  refine ⟨hinv.nonempty, hinv.head_eq.le, hinv.last_eq, hinv.strictDecr, hinv.slopesIncr,
    hinv.belowAll, ?_⟩
  intro x hxm hhead
  simp only [hinv.head_eq] at hhead ⊢
  have hx : x = m := le_antisymm hxm hhead
  subst hx
  simp [segLine]

private lemma popInv_step (y : ℕ → ℝ) {m : ℕ} (k : ℕ) (hmk : m < k)
    {p i : ℕ} {rest : List ℕ}
    (hcur : PopInv y m k (p :: i :: rest))
    (hbad : segSlope y p k ≤ segSlope y i p) :
    PopInv y m k (i :: rest) := by
  have hpi : i < p := (List.isChain_cons_cons.mp hcur.strictDecr).1
  have hpm : p ≤ m := hcur.head_le
  have hpk : p < k := hpm.trans_lt hmk
  have hmid : segLine y i k (p : ℝ) ≤ y p := popped_above_chord y hpi hpk hbad
  refine ⟨List.cons_ne_nil i rest, hpi.le.trans hpm, by simpa using hcur.last_eq,
    (List.isChain_cons_cons.mp hcur.strictDecr).2,
    fun t ht => hcur.slopesIncr t (adjTriples_cons_subset ht),
    fun q hq x hx => hcur.belowAll q (adjPairs_cons_subset hq) x hx, ?_⟩
  intro x hxm hix
  simp only [List.head_cons] at hix ⊢
  rcases le_or_gt x p with hxp | hpx
  · have h1 : segLine y i k (x : ℝ) ≤ segLine y i p (x : ℝ) :=
      segLine_le_segLine_of_endpoints y (b := (i : ℝ)) (c := (p : ℝ)) (by exact_mod_cast hpi)
        (by rw [segLine_left, segLine_left])
        (by rw [segLine_right y hpi]; exact hmid)
        (by exact_mod_cast hix) (by exact_mod_cast hxp)
    exact h1.trans (hcur.belowAll (p, i) List.mem_cons_self x hxm)
  · have h1 : segLine y i k (x : ℝ) ≤ segLine y p k (x : ℝ) :=
      segLine_le_segLine_of_endpoints y (b := (p : ℝ)) (c := (k : ℝ)) (by exact_mod_cast hpk)
        (by rw [segLine_left]; exact hmid)
        (by rw [segLine_right y (hpi.trans hpk), segLine_right y hpk])
        (by exact_mod_cast hpx.le) (by exact_mod_cast (hxm.trans_lt hmk).le)
    exact h1.trans (hcur.tailBelow x hxm hpx.le)

private lemma popBad_preserves (y : ℕ → ℝ) {m : ℕ} (k : ℕ) (hmk : m < k) :
    ∀ cur : List ℕ, PopInv y m k cur →
      PopInv y m k (popBad y k cur) ∧
        ∀ p i rest, popBad y k cur = p :: i :: rest → segSlope y i p < segSlope y p k
  | [], hcur => absurd rfl hcur.nonempty
  | [_], hcur => ⟨hcur, fun _ _ _ h => by simp [popBad] at h⟩
  | p :: i :: rest, hcur => by
    unfold popBad
    split_ifs with hbad
    · exact popBad_preserves y k hmk (i :: rest) (popInv_step y k hmk hcur hbad)
    · refine ⟨hcur, fun p' i' rest' h => ?_⟩
      cases h
      exact lt_of_not_ge hbad

private lemma chain_segLine_le_head_seg (y : ℕ → ℝ) (k a : ℕ) (l : List ℕ)
    (hchain : (k :: a :: l).IsChain (fun u v => v < u))
    (hslopes : ∀ t ∈ adjTriples (k :: a :: l), segSlope y t.2.2 t.2.1 < segSlope y t.2.1 t.1) :
    ∀ q ∈ adjPairs (k :: a :: l), ∀ x : ℝ, (a : ℝ) ≤ x →
      segLine y q.2 q.1 x ≤ segLine y a k x := by
  induction l generalizing k a with
  | nil =>
    intro q hq x _
    simp only [adjPairs, List.mem_singleton] at hq
    subst hq; exact le_rfl
  | cons b rest ih =>
    intro q hq x hax
    rcases adjPairs_cons_cons.mp hq with rfl | hq'
    · exact le_rfl
    · have hc2 := (List.isChain_cons_cons.mp hchain).2
      have hba : b < a := (List.isChain_cons_cons.mp hc2).1
      have h1 := ih a b hc2 (fun t ht => hslopes t (adjTriples_cons_subset ht)) q hq' x
        ((by exact_mod_cast hba.le : (b : ℝ) ≤ (a : ℝ)).trans hax)
      have hslope : segSlope y b a < segSlope y a k := hslopes (k, a, b) List.mem_cons_self
      exact h1.trans (segLine_le_next_right y hba hslope.le hax)

private lemma stackInv_step (y : ℕ → ℝ) {m : ℕ} {stk : List ℕ} (hinv : StackInv y m stk) :
    StackInv y (m + 1) ((m + 1) :: popBad y (m + 1) stk) := by
  have hk_gt : m < m + 1 := Nat.lt_succ_self m
  obtain ⟨hpop, htop⟩ := popBad_preserves y (m + 1) hk_gt stk (popInv_init y hinv)
  generalize hcur_eq : popBad y (m + 1) stk = cur at hpop htop
  cases cur with
  | nil => exact absurd rfl hpop.nonempty
  | cons a rest =>
    have hhead_lt : a < m + 1 := by
      have hh : a ≤ m := hpop.head_le
      omega
    have hchain' : ((m + 1) :: a :: rest).IsChain (fun u v => v < u) :=
      List.isChain_cons_cons.mpr ⟨hhead_lt, hpop.strictDecr⟩
    have hslopes' : ∀ t ∈ adjTriples ((m + 1) :: a :: rest),
        segSlope y t.2.2 t.2.1 < segSlope y t.2.1 t.1 := by
      intro t ht
      cases rest with
      | nil => simp [adjTriples] at ht
      | cons b rest' =>
        simp only [adjTriples, List.mem_cons] at ht
        rcases ht with rfl | ht'
        · exact htop a b rest' rfl
        · exact hpop.slopesIncr t ht'
    refine ⟨List.cons_ne_nil _ _, rfl, by simpa using hpop.last_eq, hchain', hslopes', ?_⟩
    intro q hq x hx
    rcases adjPairs_cons_cons.mp hq with rfl | hq'
    · rcases Nat.eq_or_lt_of_le hx with rfl | hxm1
      · exact (segLine_right y hhead_lt).le
      · have hxm : x ≤ m := Nat.lt_succ_iff.mp hxm1
        rcases le_or_gt a x with hax | hxa
        · exact hpop.tailBelow x hxm (by simpa using hax)
        · cases rest with
          | nil =>
            have ha0 : a = 0 := by simpa using hpop.last_eq
            omega
          | cons b rest' =>
            have hba : b < a := (List.isChain_cons_cons.mp hpop.strictDecr).1
            have hslope : segSlope y b a < segSlope y a (m + 1) := htop a b rest' rfl
            have h1 := segLine_next_le_left y hba hslope.le
              (by exact_mod_cast hxa.le : (x : ℝ) ≤ (a : ℝ))
            exact h1.trans (hpop.belowAll (a, b) List.mem_cons_self x hxm)
    · rcases Nat.eq_or_lt_of_le hx with rfl | hxm1
      · have hle := chain_segLine_le_head_seg y (m + 1) a rest hchain' hslopes' q
          (adjPairs_cons_subset hq') ((m + 1 : ℕ) : ℝ) (by exact_mod_cast hhead_lt.le)
        exact hle.trans (segLine_right y hhead_lt).le
      · exact hpop.belowAll q hq' x (Nat.lt_succ_iff.mp hxm1)

private lemma lowerHullRev_inv (y : ℕ → ℝ) (N : ℕ) : StackInv y N (lowerHullRev y N) := by
  unfold lowerHullRev
  induction N with
  | zero =>
    simp only [Nat.zero_add, List.range_one, List.foldl_cons, List.foldl_nil, popBad]
    refine ⟨List.cons_ne_nil 0 [], rfl, rfl, List.isChain_singleton 0, ?_, ?_⟩
    · intro t ht; simp [adjTriples] at ht
    · intro p hp; simp [adjPairs] at hp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact stackInv_step y ih

/-! ### Left-to-right `lowerHull` and `hullInterp` properties -/

private lemma lowerHull_props {N : ℕ} (hN : 0 < N) (y : ℕ → ℝ) :
    let stk := lowerHull y N
    2 ≤ stk.length ∧
      stk.head? = some 0 ∧
      stk.getLast? = some N ∧
      stk.IsChain (· < ·) ∧
      (∀ j ∈ stk, j ≤ N) ∧
      (∀ t ∈ adjTriples stk, segSlope y t.1 t.2.1 < segSlope y t.2.1 t.2.2) := by
  have hinv := lowerHullRev_inv y N
  dsimp only [lowerHull]
  have hlen : 2 ≤ (lowerHullRev y N).length := by
    cases hstk : lowerHullRev y N with
    | nil => exact absurd hstk hinv.nonempty
    | cons a rest =>
      cases rest with
      | nil =>
        have ha : a = N := by simpa [hstk] using hinv.head_eq
        have ha0 : a = 0 := by simpa [hstk] using hinv.last_eq
        omega
      | cons b rest' => simp
  have hhead : (lowerHullRev y N).reverse.head? = some 0 := by
    rw [List.head?_reverse, List.getLast?_eq_some_getLast hinv.nonempty, hinv.last_eq]
  have hlast : (lowerHullRev y N).reverse.getLast? = some N := by
    rw [List.getLast?_reverse, List.head?_eq_some_head hinv.nonempty, hinv.head_eq]
  have hchain : (lowerHullRev y N).reverse.IsChain (· < ·) := by
    rw [List.isChain_reverse]
    exact hinv.strictDecr
  have hmem : ∀ j ∈ (lowerHullRev y N).reverse, j ≤ N := by
    intro j hj
    rw [List.mem_reverse] at hj
    have := mem_le_head_of_decr _ hinv.nonempty hinv.strictDecr j hj
    rwa [hinv.head_eq] at this
  have hsl : ∀ t ∈ adjTriples (lowerHullRev y N).reverse,
      segSlope y t.1 t.2.1 < segSlope y t.2.1 t.2.2 := by
    intro t ht
    exact hinv.slopesIncr _ (mem_adjTriples_reverse ht)
  exact ⟨by simpa using hlen, hhead, hlast, hchain, hmem, hsl⟩

private lemma hullInterp_eq_segLine (y : ℕ → ℝ) :
    ∀ (l : List ℕ), l.IsChain (· < ·) →
      ∀ p ∈ adjPairs l, ∀ x : ℝ, (p.1 : ℝ) ≤ x → x ≤ (p.2 : ℝ) →
        hullInterp y l x = segLine y p.1 p.2 x
  | [], _, _, hp, _, _, _ => by simp [adjPairs] at hp
  | [_], _, _, hp, _, _, _ => by simp [adjPairs] at hp
  | i :: e :: rest, hc, p, hp, x, h1, h2 => by
    have hie : i < e := (List.isChain_cons_cons.mp hc).1
    have hc' : (e :: rest).IsChain (· < ·) := (List.isChain_cons_cons.mp hc).2
    rcases adjPairs_cons_cons.mp hp with rfl | hp'
    · simp [hullInterp, h2]
    · cases rest with
      | nil => simp [adjPairs] at hp'
      | cons c rest' =>
        have hep : (e : ℝ) ≤ (p.1 : ℝ) := by
          exact_mod_cast adjPairs_head_le_fst e (c :: rest') hc' p hp'
        by_cases hxe : x ≤ (e : ℝ)
        · have hx_eq : x = (e : ℝ) := le_antisymm hxe (hep.trans h1)
          have hp1_eq : p.1 = e := by
            have : (p.1 : ℝ) = (e : ℝ) := le_antisymm (h1.trans hxe) hep
            exact_mod_cast this
          rw [hullInterp, if_pos (Or.inl hxe), hx_eq, segLine_right y hie, ← hp1_eq, segLine_left]
        · simp only [hullInterp, hxe, List.cons_ne_nil, or_self, ↓reduceIte]
          exact hullInterp_eq_segLine y (e :: c :: rest') hc' p hp' x h1 h2

private lemma hullInterp_exists_segLine (y : ℕ → ℝ) :
    ∀ (l : List ℕ), 2 ≤ l.length → ∀ x : ℝ,
      ∃ p ∈ adjPairs l, hullInterp y l x = segLine y p.1 p.2 x
  | [], h, _ => by simp at h
  | [_], h, _ => by simp at h
  | [i, e], _, x => ⟨(i, e), List.mem_cons_self, by simp [hullInterp]⟩
  | i :: e :: c :: rest, _, x => by
    by_cases hxe : x ≤ (e : ℝ)
    · exact ⟨(i, e), List.mem_cons_self, by simp [hullInterp, hxe]⟩
    · rcases hullInterp_exists_segLine y (e :: c :: rest) (by simp) x with ⟨p, hp, heq⟩
      exact ⟨p, List.mem_cons_of_mem _ hp, by
        rw [hullInterp, if_neg (by simp [hxe]), heq]⟩

private lemma segLine_le_hullInterp (y : ℕ → ℝ) :
    ∀ (l : List ℕ), l.IsChain (· < ·) →
      (∀ t ∈ adjTriples l, segSlope y t.1 t.2.1 ≤ segSlope y t.2.1 t.2.2) →
      ∀ p ∈ adjPairs l, ∀ x : ℝ, segLine y p.1 p.2 x ≤ hullInterp y l x
  | [], _, _, _, hp, _ => by simp [adjPairs] at hp
  | [_], _, _, _, hp, _ => by simp [adjPairs] at hp
  | [i, e], _, _, p, hp, x => by
    simp only [adjPairs, List.mem_singleton] at hp
    subst hp
    simp [hullInterp]
  | i :: e :: c :: rest, hc, hsl, p, hp, x => by
    have hie : i < e := (List.isChain_cons_cons.mp hc).1
    have hc' : (e :: c :: rest).IsChain (· < ·) := (List.isChain_cons_cons.mp hc).2
    have hec : e < c := (List.isChain_cons_cons.mp hc').1
    have hsl' : ∀ t ∈ adjTriples (e :: c :: rest),
        segSlope y t.1 t.2.1 ≤ segSlope y t.2.1 t.2.2 :=
      fun t ht => hsl t (adjTriples_cons_subset ht)
    have hsl_top : segSlope y i e ≤ segSlope y e c := hsl (i, e, c) List.mem_cons_self
    by_cases hxe : x ≤ (e : ℝ)
    · simp only [hullInterp, hxe, true_or, ↓reduceIte]
      rcases adjPairs_cons_cons.mp hp with rfl | hp'
      · exact le_rfl
      · have hxc : x ≤ (c : ℝ) := hxe.trans (by exact_mod_cast hec.le)
        have h1 := segLine_le_hullInterp y (e :: c :: rest) hc' hsl' p hp' x
        have h2 : hullInterp y (e :: c :: rest) x = segLine y e c x := by
          simp [hullInterp, hxc]
        rw [h2] at h1
        exact h1.trans (segLine_next_le_left y hie hsl_top hxe)
    · have hex : (e : ℝ) ≤ x := (lt_of_not_ge hxe).le
      simp only [hullInterp, hxe, List.cons_ne_nil, or_self, ↓reduceIte]
      rcases adjPairs_cons_cons.mp hp with rfl | hp'
      · exact (segLine_le_next_right y hie hsl_top hex).trans
          (segLine_le_hullInterp y (e :: c :: rest) hc' hsl' (e, c) List.mem_cons_self x)
      · exact segLine_le_hullInterp y (e :: c :: rest) hc' hsl' p hp' x

private lemma segLine_le_hullEnv {N : ℕ} (hN : 0 < N) (y : ℕ → ℝ)
    {p : ℕ × ℕ} (hp : p ∈ adjPairs (lowerHull y N)) (x : ℝ) :
    segLine y p.1 p.2 x ≤ hullEnv y N x := by
  obtain ⟨_, _, _, hc, _, hsl⟩ := lowerHull_props hN y
  exact segLine_le_hullInterp y (lowerHull y N) hc (fun t ht => (hsl t ht).le) p hp x

private lemma hullEnv_eq_segLine {N : ℕ} (hN : 0 < N) (y : ℕ → ℝ)
    {p : ℕ × ℕ} (hp : p ∈ adjPairs (lowerHull y N)) {x : ℝ}
    (hx : x ∈ Set.Icc (p.1 : ℝ) (p.2 : ℝ)) :
    hullEnv y N x = segLine y p.1 p.2 x := by
  obtain ⟨_, _, _, hc, _, _⟩ := lowerHull_props hN y
  exact hullInterp_eq_segLine y (lowerHull y N) hc p hp x hx.1 hx.2

private lemma hullEnv_convexOn {N : ℕ} (hN : 0 < N) (y : ℕ → ℝ) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) (N : ℝ)) (hullEnv y N) := by
  obtain ⟨hlen, _, _, hc, _, hsl⟩ := lowerHull_props hN y
  refine ⟨convex_Icc _ _, fun x₁ _ x₂ _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rcases hullInterp_exists_segLine y (lowerHull y N) hlen (a * x₁ + b * x₂) with ⟨p, hp, heq⟩
  change hullInterp y (lowerHull y N) (a * x₁ + b * x₂) ≤ _
  rw [heq, segLine_affine y p.1 p.2 a b x₁ x₂ hab]
  have h1 := segLine_le_hullInterp y (lowerHull y N) hc (fun t ht => (hsl t ht).le) p hp x₁
  have h2 := segLine_le_hullInterp y (lowerHull y N) hc (fun t ht => (hsl t ht).le) p hp x₂
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

private lemma hullEnv_le_mesh {N : ℕ} (hN : 0 < N) (y : ℕ → ℝ) {k : ℕ} (hk : k ≤ N) :
    hullEnv y N (k : ℝ) ≤ y k := by
  have hinv := lowerHullRev_inv y N
  obtain ⟨hlen, _, _, _, _, _⟩ := lowerHull_props hN y
  rcases hullInterp_exists_segLine y (lowerHull y N) hlen (k : ℝ) with ⟨p, hp, heq⟩
  change hullInterp y (lowerHull y N) (k : ℝ) ≤ y k
  rw [heq]
  exact hinv.belowAll (p.2, p.1) (mem_adjPairs_reverse hp) k hk

private lemma hullEnv_eq_of_mem {N : ℕ} (hN : 0 < N) (y : ℕ → ℝ)
    {j : ℕ} (hj : j ∈ lowerHull y N) :
    hullEnv y N (j : ℝ) = y j := by
  obtain ⟨hlen, _, _, hc, _, _⟩ := lowerHull_props hN y
  rcases exists_adjPair_of_mem (lowerHull y N) hlen j hj with ⟨p, hp, rfl | rfl⟩
  · have hlt := adjPairs_lt_of_isChain hc hp
    rw [hullEnv_eq_segLine hN y hp ⟨le_rfl, by exact_mod_cast hlt.le⟩, segLine_left]
  · have hlt := adjPairs_lt_of_isChain hc hp
    rw [hullEnv_eq_segLine hN y hp ⟨by exact_mod_cast hlt.le, le_rfl⟩, segLine_right y hlt]

private lemma le_hullEnv_of_convexOn {N : ℕ} (hN : 0 < N) (y : ℕ → ℝ)
    {h : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) (N : ℝ)) h)
    (hle : ∀ k ≤ N, h (k : ℝ) ≤ y k) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (N : ℝ)) :
    h x ≤ hullEnv y N x := by
  obtain ⟨hlen, hhead, hlast, hc, hmem, _⟩ := lowerHull_props hN y
  rcases adjPairs_cover_real (lowerHull y N) hlen hhead hlast x
    (by simpa using hx.1) hx.2 with ⟨p, hp, h1, h2⟩
  have hlt : p.1 < p.2 := adjPairs_lt_of_isChain hc hp
  have ⟨hm1, hm2⟩ := adjPairs_mem_of_mem hp
  have hp1N : p.1 ≤ N := hmem p.1 hm1
  have hp2N : p.2 ≤ N := hmem p.2 hm2
  have hpos : (0 : ℝ) < (p.2 : ℝ) - (p.1 : ℝ) := sub_pos.mpr (by exact_mod_cast hlt)
  let t := (x - (p.1 : ℝ)) / ((p.2 : ℝ) - (p.1 : ℝ))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h1) hpos.le
  have ht1 : t ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right h2 _) hpos.le
  have hx_eq : (1 - t) * (p.1 : ℝ) + t * (p.2 : ℝ) = x := by
    dsimp [t]; field_simp [hpos.ne']; ring
  have hcv := hconv.2 ⟨Nat.cast_nonneg p.1, by exact_mod_cast hp1N⟩
    ⟨Nat.cast_nonneg p.2, by exact_mod_cast hp2N⟩ (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, hx_eq] at hcv
  have hline : (1 - t) * y p.1 + t * y p.2 = segLine y p.1 p.2 x := by
    rw [← hx_eq, segLine_affine y p.1 p.2 _ _ _ _ (by ring), segLine_left, segLine_right y hlt]
  rw [hullEnv_eq_segLine hN y hp ⟨h1, h2⟩, ← hline]
  exact hcv.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hle p.1 hp1N) (sub_nonneg.mpr ht1))
    (mul_le_mul_of_nonneg_left (hle p.2 hp2N) ht0))

private lemma hullEnv_affine_unit {N : ℕ} (hN : 0 < N) (y : ℕ → ℝ)
    {k : ℕ} (hk : k < N) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    hullEnv y N ((1 - θ) * (k : ℝ) + θ * ((k + 1 : ℕ) : ℝ)) =
      (1 - θ) * hullEnv y N (k : ℝ) + θ * hullEnv y N ((k + 1 : ℕ) : ℝ) := by
  obtain ⟨hlen, hhead, hlast, _, _, _⟩ := lowerHull_props hN y
  rcases adjPairs_cover_nat (lowerHull y N) hlen hhead hlast k (Nat.zero_le k) hk with
    ⟨p, hp, hp1, hp2⟩
  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp2
  have hp1_le : (p.1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp1
  have hkk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hx1 : (p.1 : ℝ) ≤ (1 - θ) * (k : ℝ) + θ * ((k + 1 : ℕ) : ℝ) := by nlinarith
  have hx2 : (1 - θ) * (k : ℝ) + θ * ((k + 1 : ℕ) : ℝ) ≤ (p.2 : ℝ) := by nlinarith
  rw [hullEnv_eq_segLine hN y hp ⟨hx1, hx2⟩,
    hullEnv_eq_segLine hN y hp ⟨hp1_le, hkk1.trans hk1_le⟩,
    hullEnv_eq_segLine hN y hp ⟨hp1_le.trans hkk1, hk1_le⟩,
    segLine_affine y p.1 p.2 _ _ _ _ (by ring)]

private lemma hullEnv_mono {N : ℕ} (hN : 0 < N) {y₁ y₂ : ℕ → ℝ}
    (hle : ∀ k ≤ N, y₁ k ≤ y₂ k) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (N : ℝ)) :
    hullEnv y₁ N x ≤ hullEnv y₂ N x :=
  le_hullEnv_of_convexOn hN y₂ (hullEnv_convexOn hN y₁)
    (fun k hk => (hullEnv_le_mesh hN y₁ hk).trans (hle k hk)) hx

/-! ### Positive scaling invariance of `lowerHull` and `hullEnv` -/

private lemma segSlope_div (y : ℕ → ℝ) (c : ℝ) (i e : ℕ) :
    segSlope (fun k => y k / c) i e = segSlope y i e / c := by
  simp only [segSlope, ← sub_div, div_right_comm]

private lemma segLine_div (y : ℕ → ℝ) (c : ℝ) (i e : ℕ) (x : ℝ) :
    segLine (fun k => y k / c) i e x = segLine y i e x / c := by
  simp only [segLine, segSlope_div]
  ring

private lemma popBad_div (y : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∀ stk : List ℕ, popBad (fun j => y j / c) k stk = popBad y k stk
  | [] => rfl
  | [_] => rfl
  | p :: i :: rest => by
    simp only [popBad, segSlope_div, div_le_div_iff_of_pos_right hc]
    split_ifs
    · exact popBad_div y hc k (i :: rest)
    · rfl

private lemma lowerHull_div (y : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    lowerHull (fun j => y j / c) N = lowerHull y N := by
  simp only [lowerHull, lowerHullRev, popBad_div y hc]

private lemma hullInterp_div (y : ℕ → ℝ) (c : ℝ) :
    ∀ (l : List ℕ) (x : ℝ), hullInterp (fun j => y j / c) l x = hullInterp y l x / c
  | [], _ => by simp [hullInterp]
  | [i], _ => by simp [hullInterp]
  | i :: e :: rest, x => by
    simp only [hullInterp, segLine_div]
    split_ifs
    · rfl
    · exact hullInterp_div y c (e :: rest) x

private lemma hullEnv_div (y : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) (x : ℝ) :
    hullEnv (fun j => y j / c) N x = hullEnv y N x / c := by
  unfold hullEnv
  rw [lowerHull_div y hc N, hullInterp_div]

/-! ### Integer scan and mesh rounding helpers -/

private lemma popBadInt_eq_popBad (v : ℕ → ℤ) (k : ℕ) :
    ∀ stk : List ℕ, stk.IsChain (fun a b => b < a) → (∀ j ∈ stk, j < k) →
      popBadInt v k stk = popBad (fun n => (v n : ℝ)) k stk
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | p :: i :: rest, hc, hlt => by
    have hip : i < p := (List.isChain_cons_cons.mp hc).1
    have hpk : p < k := hlt p List.mem_cons_self
    simp only [popBadInt, popBad, int_cross_iff_slope_le v hip hpk]
    split_ifs
    · exact popBadInt_eq_popBad v k (i :: rest) (List.isChain_cons_cons.mp hc).2
        (fun j hj => hlt j (List.mem_cons_of_mem _ hj))
    · rfl

private lemma lowerHullIntRev_eq (v : ℕ → ℤ) (N : ℕ) :
    lowerHullIntRev v N = lowerHullRev (fun n => (v n : ℝ)) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hinv := lowerHullRev_inv (fun n => (v n : ℝ)) N
    unfold lowerHullIntRev lowerHullRev at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    congr 1
    refine popBadInt_eq_popBad v (N + 1) _ hinv.strictDecr (fun j hj => ?_)
    have hle := mem_le_head_of_decr _ hinv.nonempty hinv.strictDecr j hj
    rw [hinv.head_eq] at hle
    omega

private lemma rounded_seg_int_le {N : ℕ} (hN : 0 < N) (v : ℕ → ℤ)
    {p : ℕ × ℕ} (hp : p ∈ adjPairs (lowerHull (fun n => (v n : ℝ)) N))
    {k : ℕ} (hk1 : p.1 ≤ k) (hk2 : k ≤ p.2) :
    ((v p.1 + ((v p.2 - v p.1) / ((p.2 : ℤ) - (p.1 : ℤ))) * ((k : ℤ) - (p.1 : ℤ)) : ℤ) : ℝ) ≤
      hullEnv (fun n => (v n : ℝ)) N (k : ℝ) := by
  obtain ⟨_, _, _, hc, _, _⟩ := lowerHull_props hN (fun n => (v n : ℝ))
  have hlt : p.1 < p.2 := adjPairs_lt_of_isChain hc hp
  have hposZ : (0 : ℤ) < (p.2 : ℤ) - (p.1 : ℤ) := by omega
  have hs : (((v p.2 - v p.1) / ((p.2 : ℤ) - (p.1 : ℤ)) : ℤ) : ℝ) ≤
      segSlope (fun n => (v n : ℝ)) p.1 p.2 := by
    simpa [segSlope] using int_ediv_cast_le (a := v p.2 - v p.1) hposZ
  have hki : (0 : ℝ) ≤ (k : ℝ) - (p.1 : ℝ) := sub_nonneg.mpr (by exact_mod_cast hk1)
  rw [hullEnv_eq_segLine hN _ hp ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩]
  unfold segLine
  push_cast
  nlinarith

private lemma roundedHullMesh_cases (v : ℕ → ℤ) (k : ℕ) :
    ∀ l : List ℕ,
      (∃ p ∈ adjPairs l, p.1 ≤ k ∧ k < p.2 ∧
        roundedHullMesh v l k =
          v p.1 + ((v p.2 - v p.1) / ((p.2 : ℤ) - (p.1 : ℤ))) * ((k : ℤ) - (p.1 : ℤ))) ∨
      ((∀ p ∈ adjPairs l, ¬ (p.1 ≤ k ∧ k < p.2)) ∧ roundedHullMesh v l k = v k)
  | [] => Or.inr ⟨by simp [adjPairs], rfl⟩
  | [_] => Or.inr ⟨by simp [adjPairs], rfl⟩
  | i :: e :: rest => by
    by_cases h : i ≤ k ∧ k < e
    · exact Or.inl ⟨(i, e), List.mem_cons_self, h.1, h.2, by simp [roundedHullMesh, h]⟩
    · simp only [roundedHullMesh, h, ↓reduceIte]
      rcases roundedHullMesh_cases v k (e :: rest) with ⟨p, hp, h1, h2, heq⟩ | ⟨hnone, heq⟩
      · exact Or.inl ⟨p, List.mem_cons_of_mem _ hp, h1, h2, heq⟩
      · refine Or.inr ⟨fun p hp => ?_, heq⟩
        rcases adjPairs_cons_cons.mp hp with rfl | hp'
        · exact h
        · exact hnone p hp'

private lemma splineSplit_cases (v : ℕ → ℤ) (N k : ℕ) :
    let least := (Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ v
    ∀ l : List ℕ,
      (∃ p ∈ adjPairs l, p.1 ≤ k ∧ k < p.2 ∧
        let r := (v p.2 - v p.1) / ((p.2 : ℤ) - (p.1 : ℤ))
        splineSplitH v N l k =
          (if 0 ≤ r then v p.1 + r * ((k : ℤ) - (p.1 : ℤ)) else least) ∧
        splineSplitG v N l k =
          (if 0 ≤ r then 0 else v p.1 + r * ((k : ℤ) - (p.1 : ℤ)) - least)) ∨
      ((∀ p ∈ adjPairs l, ¬ (p.1 ≤ k ∧ k < p.2)) ∧
        splineSplitH v N l k = v k ∧ splineSplitG v N l k = 0)
  | [] => Or.inr ⟨by simp [adjPairs], rfl, rfl⟩
  | [_] => Or.inr ⟨by simp [adjPairs], rfl, rfl⟩
  | i :: e :: rest => by
    by_cases h : i ≤ k ∧ k < e
    · exact Or.inl ⟨(i, e), List.mem_cons_self, h.1, h.2,
        by simp [splineSplitH, h], by simp [splineSplitG, h]⟩
    · simp only [splineSplitH, splineSplitG, h, ↓reduceIte]
      rcases splineSplit_cases v N k (e :: rest) with ⟨p, hp, h1, h2, hH, hG⟩ | ⟨hnone, hH, hG⟩
      · exact Or.inl ⟨p, List.mem_cons_of_mem _ hp, h1, h2, hH, hG⟩
      · refine Or.inr ⟨fun p hp => ?_, hH, hG⟩
        rcases adjPairs_cons_cons.mp hp with rfl | hp'
        · exact h
        · exact hnone p hp'

/-! ### Convexity and minimizer split helpers (eq. (31)) -/

private lemma convexOn_antitoneOn_left {a b vStar : ℝ} {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc a b) g) (hv : vStar ∈ Set.Icc a b)
    (hmin : IsMinOn g (Set.Icc a b) vStar) :
    AntitoneOn g (Set.Icc a vStar) := by
  intro x hx y hy hxy
  by_cases hxv : x = vStar
  · have : x = y := le_antisymm hxy (hy.2.trans hxv.symm.le)
    rw [this]
  · have hpos : 0 < vStar - x := sub_pos.mpr (lt_of_le_of_ne hx.2 hxv)
    let t := (y - x) / (vStar - x)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxy) hpos.le
    have ht1 : t ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hy.2 x) hpos.le
    have hy_eq : (1 - t) * x + t * vStar = y := by
      dsimp [t]; field_simp [hpos.ne']; ring
    have hx_mem : x ∈ Set.Icc a b := ⟨hx.1, hx.2.trans hv.2⟩
    have hcv := hconv.2 hx_mem hv (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul, hy_eq] at hcv
    have hmv : g vStar ≤ g x := hmin hx_mem
    nlinarith

private lemma convexOn_monotoneOn_right {a b vStar : ℝ} {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc a b) g) (hv : vStar ∈ Set.Icc a b)
    (hmin : IsMinOn g (Set.Icc a b) vStar) :
    MonotoneOn g (Set.Icc vStar b) := by
  intro x hx y hy hxy
  by_cases hvy : vStar = y
  · have : x = y := le_antisymm hxy (hvy.symm.le.trans hx.1)
    rw [this]
  · have hpos : 0 < y - vStar := sub_pos.mpr (lt_of_le_of_ne hy.1 hvy)
    let t := (x - vStar) / (y - vStar)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hpos.le
    have ht1 : t ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hxy vStar) hpos.le
    have hx_eq : (1 - t) * vStar + t * y = x := by
      dsimp [t]; field_simp [hpos.ne']; ring
    have hy_mem : y ∈ Set.Icc a b := ⟨hv.1.trans hy.1, hy.2⟩
    have hcv := hconv.2 hv hy_mem (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul, hx_eq] at hcv
    have hmv : g vStar ≤ g y := hmin hy_mem
    nlinarith

private lemma convexOn_comp_max {a b vStar : ℝ} {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc a b) g) (hv : vStar ∈ Set.Icc a b)
    (hmin : IsMinOn g (Set.Icc a b) vStar) :
    ConvexOn ℝ (Set.Icc a b) (fun x => g (max x vStar)) := by
  have hmono := convexOn_monotoneOn_right hconv hv hmin
  refine ⟨convex_Icc a b, fun x hx y hy p q hp hq hpq => ?_⟩
  simp only [smul_eq_mul]
  have hmx : max x vStar ∈ Set.Icc vStar b := ⟨le_max_right _ _, max_le hx.2 hv.2⟩
  have hmy : max y vStar ∈ Set.Icc vStar b := ⟨le_max_right _ _, max_le hy.2 hv.2⟩
  have hcomb_mem : p * max x vStar + q * max y vStar ∈ Set.Icc vStar b := by
    simpa only [smul_eq_mul] using convex_Icc vStar b hmx hmy hp hq hpq
  have hmax_le : max (p * x + q * y) vStar ≤ p * max x vStar + q * max y vStar := by
    refine max_le ?_ hcomb_mem.1
    nlinarith [le_max_left x vStar, le_max_left y vStar]
  have hmax_mem : max (p * x + q * y) vStar ∈ Set.Icc vStar b :=
    ⟨le_max_right _ _, hmax_le.trans hcomb_mem.2⟩
  have h1 : g (max (p * x + q * y) vStar) ≤ g (p * max x vStar + q * max y vStar) :=
    hmono hmax_mem hcomb_mem hmax_le
  have h2 := hconv.2 ⟨hv.1.trans hmx.1, hmx.2⟩ ⟨hv.1.trans hmy.1, hmy.2⟩ hp hq hpq
  simp only [smul_eq_mul] at h2
  exact h1.trans h2

private lemma convexOn_comp_min {a b vStar : ℝ} {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc a b) g) (hv : vStar ∈ Set.Icc a b)
    (hmin : IsMinOn g (Set.Icc a b) vStar) :
    ConvexOn ℝ (Set.Icc a b) (fun x => g (min x vStar)) := by
  have hanti := convexOn_antitoneOn_left hconv hv hmin
  refine ⟨convex_Icc a b, fun x hx y hy p q hp hq hpq => ?_⟩
  simp only [smul_eq_mul]
  have hmx : min x vStar ∈ Set.Icc a vStar := ⟨le_min hx.1 hv.1, min_le_right _ _⟩
  have hmy : min y vStar ∈ Set.Icc a vStar := ⟨le_min hy.1 hv.1, min_le_right _ _⟩
  have hcomb_mem : p * min x vStar + q * min y vStar ∈ Set.Icc a vStar := by
    simpa only [smul_eq_mul] using convex_Icc a vStar hmx hmy hp hq hpq
  have hle_min : p * min x vStar + q * min y vStar ≤ min (p * x + q * y) vStar := by
    refine le_min ?_ hcomb_mem.2
    nlinarith [min_le_left x vStar, min_le_left y vStar]
  have hmin_mem : min (p * x + q * y) vStar ∈ Set.Icc a vStar :=
    ⟨hcomb_mem.1.trans hle_min, min_le_right _ _⟩
  have h1 : g (min (p * x + q * y) vStar) ≤ g (p * min x vStar + q * min y vStar) :=
    hanti hcomb_mem hmin_mem hle_min
  have h2 := hconv.2 ⟨hmx.1, hmx.2.trans hv.2⟩ ⟨hmy.1, hmy.2.trans hv.2⟩ hp hq hpq
  simp only [smul_eq_mul] at h2
  exact h1.trans h2

private lemma convexOn_split_le {a b vStar X m u : ℝ} {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc a b) g) (hv : vStar ∈ Set.Icc a b)
    (hmin : IsMinOn g (Set.Icc a b) vStar)
    (hX : a ≤ X) (hXm : X ≤ m) (hmu : m ≤ u) (hu : u ≤ b) :
    g (max X vStar) + (g (min u vStar) - g vStar) ≤ g m := by
  have hm_mem : m ∈ Set.Icc a b := ⟨hX.trans hXm, hmu.trans hu⟩
  have hgm : g vStar ≤ g m := hmin hm_mem
  rcases le_total m vStar with hmv | hvm
  · rw [max_eq_right (hXm.trans hmv)]
    rcases le_total u vStar with huv | hvu
    · rw [min_eq_left huv]
      have h := convexOn_antitoneOn_left hconv hv hmin ⟨hm_mem.1, hmv⟩
        ⟨hm_mem.1.trans hmu, huv⟩ hmu
      linarith
    · rw [min_eq_right hvu]
      linarith
  · rw [min_eq_right (hvm.trans hmu)]
    rcases le_total X vStar with hXv | hvX
    · rw [max_eq_right hXv]
      linarith
    · rw [max_eq_left hvX]
      have h := convexOn_monotoneOn_right hconv hv hmin ⟨hvX, (hXm.trans hmu).trans hu⟩
        ⟨hvm, hm_mem.2⟩ hXm
      linarith

private lemma hullEnv_scaled_convexOn {N : ℕ} (hN : 0 < N) (y : ℕ → ℝ) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => hullEnv y N ((N : ℝ) * x)) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hconv := hullEnv_convexOn hN y
  refine ⟨convex_Icc 0 1, fun x hx y' hy' a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hx' : (N : ℝ) * x ∈ Set.Icc (0 : ℝ) (N : ℝ) := ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hy'' : (N : ℝ) * y' ∈ Set.Icc (0 : ℝ) (N : ℝ) :=
    ⟨by nlinarith [hy'.1], by nlinarith [hy'.2]⟩
  have h := hconv.2 hx' hy'' ha hb hab
  simp only [smul_eq_mul] at h
  have heq : (N : ℝ) * (a * x + b * y') = a * ((N : ℝ) * x) + b * ((N : ℝ) * y') := by ring
  rwa [heq]

private lemma hullEnv_max_affine_unit {N : ℕ} (hN : 0 < N) (y : ℕ → ℝ) (j : ℕ)
    {k : ℕ} (hk : k < N) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    hullEnv y N (max ((1 - θ) * (k : ℝ) + θ * ((k + 1 : ℕ) : ℝ)) (j : ℝ)) =
      (1 - θ) * hullEnv y N (max (k : ℝ) (j : ℝ)) +
        θ * hullEnv y N (max ((k + 1 : ℕ) : ℝ) (j : ℝ)) := by
  have hkk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  rcases le_or_gt j k with hjk | hkj
  · have hjkR : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    have hjt : (j : ℝ) ≤ (1 - θ) * (k : ℝ) + θ * ((k + 1 : ℕ) : ℝ) := by nlinarith
    rw [max_eq_left hjt, max_eq_left hjkR, max_eq_left (hjkR.trans hkk1)]
    exact hullEnv_affine_unit hN y hk hθ0 hθ1
  · have hk1jR : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
    have htj : (1 - θ) * (k : ℝ) + θ * ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by nlinarith
    rw [max_eq_right htj, max_eq_right (hkk1.trans hk1jR), max_eq_right hk1jR]
    ring

private lemma hullEnv_min_affine_unit {N : ℕ} (hN : 0 < N) (y : ℕ → ℝ) (j : ℕ)
    {k : ℕ} (hk : k < N) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    hullEnv y N (min ((1 - θ) * (k : ℝ) + θ * ((k + 1 : ℕ) : ℝ)) (j : ℝ)) =
      (1 - θ) * hullEnv y N (min (k : ℝ) (j : ℝ)) +
        θ * hullEnv y N (min ((k + 1 : ℕ) : ℝ) (j : ℝ)) := by
  have hkk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  rcases le_or_gt j k with hjk | hkj
  · have hjkR : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    have hjt : (j : ℝ) ≤ (1 - θ) * (k : ℝ) + θ * ((k + 1 : ℕ) : ℝ) := by nlinarith
    rw [min_eq_right hjt, min_eq_right hjkR, min_eq_right (hjkR.trans hkk1)]
    ring
  · have hk1jR : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
    have htj : (1 - θ) * (k : ℝ) + θ * ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by nlinarith
    rw [min_eq_left htj, min_eq_left (hkk1.trans hk1jR), min_eq_left hk1jR]
    exact hullEnv_affine_unit hN y hk hθ0 hθ1

private lemma splineSplit_le {N : ℕ} (hN : 0 < N) (v : ℕ → ℤ) {jStar : ℕ} (hj : jStar ≤ N)
    (hmin : IsMinOn (hullEnv (fun n => (v n : ℝ)) N) (Set.Icc (0 : ℝ) (N : ℝ)) (jStar : ℝ))
    {k : ℕ} (hk : k ≤ N) :
    let yv : ℕ → ℝ := fun n => (v n : ℝ)
    let stkv := lowerHull yv N
    (splineSplitH v N stkv k : ℝ) ≤ hullEnv yv N (max (k : ℝ) (jStar : ℝ)) ∧
    (splineSplitG v N stkv k : ℝ) ≤
      hullEnv yv N (min (k : ℝ) (jStar : ℝ)) - hullEnv yv N (jStar : ℝ) := by
  dsimp only
  set yv : ℕ → ℝ := fun n => (v n : ℝ)
  set stkv := lowerHull yv N
  let least : ℤ := (Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ v
  have hleast_le_all : ∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ), (least : ℝ) ≤ hullEnv yv N x := by
    intro x hx
    refine le_hullEnv_of_convexOn hN yv (convexOn_const (least : ℝ) (convex_Icc _ _)) ?_ hx
    intro i hi
    have hi' : least ≤ v i := Finset.inf'_le v (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    exact Int.cast_le.mpr hi'
  obtain ⟨m, hm_mem, hm_eq⟩ :=
    Finset.exists_mem_eq_inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ v
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
  have hj_mem : (jStar : ℝ) ∈ Set.Icc (0 : ℝ) (N : ℝ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast hj⟩
  have hk_mem : (k : ℝ) ∈ Set.Icc (0 : ℝ) (N : ℝ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast hk⟩
  have hleast_eq : (least : ℝ) = hullEnv yv N (jStar : ℝ) := by
    apply le_antisymm (hleast_le_all _ hj_mem)
    have h1 : hullEnv yv N (jStar : ℝ) ≤ hullEnv yv N (m : ℝ) :=
      hmin ⟨Nat.cast_nonneg m, by exact_mod_cast hmN⟩
    have h2 : hullEnv yv N (m : ℝ) ≤ (v m : ℝ) := hullEnv_le_mesh hN yv hmN
    have h3 : (v m : ℝ) = (least : ℝ) := by exact_mod_cast hm_eq.symm
    linarith
  have hmax_mem : max (k : ℝ) (jStar : ℝ) ∈ Set.Icc (0 : ℝ) (N : ℝ) :=
    ⟨le_trans hk_mem.1 (le_max_left _ _), max_le hk_mem.2 hj_mem.2⟩
  have hmin_mem : min (k : ℝ) (jStar : ℝ) ∈ Set.Icc (0 : ℝ) (N : ℝ) :=
    ⟨le_min hk_mem.1 hj_mem.1, (min_le_left _ _).trans hk_mem.2⟩
  obtain ⟨hlen, hhead, hlast, hc, _, _⟩ := lowerHull_props hN yv
  rcases splineSplit_cases v N k stkv with ⟨p, hp, hp1, hp2, hH, hG⟩ | ⟨hnone, hH, hG⟩
  · have hlt : p.1 < p.2 := adjPairs_lt_of_isChain hc hp
    have hposZ : (0 : ℤ) < (p.2 : ℤ) - (p.1 : ℤ) := by omega
    have hposR : (0 : ℝ) < (p.2 : ℝ) - (p.1 : ℝ) := by exact_mod_cast hposZ
    have hval_le := rounded_seg_int_le hN v hp hp1 hp2.le
    have henv_k : hullEnv yv N (k : ℝ) = segLine yv p.1 p.2 (k : ℝ) :=
      hullEnv_eq_segLine hN yv hp ⟨by exact_mod_cast hp1, by exact_mod_cast hp2.le⟩
    have hseg_j : segLine yv p.1 p.2 (jStar : ℝ) ≤ hullEnv yv N (jStar : ℝ) :=
      segLine_le_hullEnv hN yv hp (jStar : ℝ)
    set r : ℤ := (v p.2 - v p.1) / ((p.2 : ℤ) - (p.1 : ℤ))
    by_cases hr : 0 ≤ r
    · simp only [hr, ↓reduceIte] at hH hG
      have hv_nonneg : 0 ≤ v p.2 - v p.1 := (int_ediv_nonneg_iff hposZ).mp hr
      have hsl_nonneg : 0 ≤ segSlope yv p.1 p.2 := by
        simp only [segSlope, yv]
        exact div_nonneg (by exact_mod_cast hv_nonneg) hposR.le
      refine ⟨?_, ?_⟩
      · rw [hH]
        refine hval_le.trans ?_
        rcases le_total (jStar : ℝ) (k : ℝ) with hjk | hkj
        · rw [max_eq_left hjk]
        · rw [max_eq_right hkj, henv_k]
          refine le_trans ?_ hseg_j
          unfold segLine
          nlinarith
      · rw [hG, Int.cast_zero]
        exact sub_nonneg.mpr (hmin hmin_mem)
    · simp only [hr, ↓reduceIte] at hH hG
      have hv_neg : v p.2 - v p.1 < 0 := by
        by_contra hge
        push_neg at hge
        exact hr ((int_ediv_nonneg_iff hposZ).mpr hge)
      have hsl_nonpos : segSlope yv p.1 p.2 ≤ 0 := by
        simp only [segSlope, yv]
        exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hv_neg.le) hposR.le
      refine ⟨?_, ?_⟩
      · rw [hH]
        change (least : ℝ) ≤ _
        rw [hleast_eq]
        exact hmin hmax_mem
      · rw [hG, Int.cast_sub]
        change ((v p.1 + r * ((k : ℤ) - (p.1 : ℤ)) : ℤ) : ℝ) - (least : ℝ) ≤ _
        rw [hleast_eq]
        have hk_le_min : hullEnv yv N (k : ℝ) ≤ hullEnv yv N (min (k : ℝ) (jStar : ℝ)) := by
          rcases le_total (k : ℝ) (jStar : ℝ) with hkj | hjk
          · rw [min_eq_left hkj]
          · rw [min_eq_right hjk, henv_k]
            refine le_trans ?_ hseg_j
            unfold segLine
            nlinarith
        linarith
  · have hkN : k = N := by
      by_contra hne
      have hlt : k < N := lt_of_le_of_ne hk hne
      rcases adjPairs_cover_nat stkv hlen hhead hlast k (Nat.zero_le k) hlt with ⟨p, hp, h1, h2⟩
      exact hnone p hp ⟨h1, h2⟩
    subst hkN
    have hN_mem : k ∈ stkv := List.mem_of_getLast? hlast
    have hjk : (jStar : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
    rw [hH, hG, max_eq_left hjk, min_eq_right hjk, hullEnv_eq_of_mem hN yv hN_mem]
    simp [yv]

/-! ### Bernstein basis helpers (eq. (33)) -/

private lemma bernsteinPsi_nonneg (m k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernsteinPsi m k t :=
  mul_nonneg (pow_nonneg ht.1 k) (pow_nonneg (sub_nonneg.mpr ht.2) (m - k))

private lemma bernsteinPsi_mul {m n k i : ℕ} (hk : k ≤ m) (hi : i ≤ n) (t : ℝ) :
    bernsteinPsi m k t * bernsteinPsi n i t = bernsteinPsi (m + n) (k + i) t := by
  unfold bernsteinPsi
  have hsub : m + n - (k + i) = (m - k) + (n - i) := by omega
  rw [hsub, pow_add, pow_add]
  ring

private lemma bernsteinPsi_one_sum (t : ℝ) :
    ∑ i : Fin 2, bernsteinPsi 1 i.val t = 1 := by
  rw [Fin.sum_univ_two]
  simp [bernsteinPsi]

/-! ### Part 1, Part 2, Part 3 assembly -/

private lemma part1 :
    ∀ (N : ℕ), 0 < N → ∀ (y : ℕ → ℝ),
      let stk := lowerHull y N
      let env := hullEnv y N
      (2 ≤ stk.length ∧
        stk.head? = some 0 ∧
        stk.getLast? = some N ∧
        stk.IsChain (· < ·) ∧
        (∀ j ∈ stk, j ≤ N) ∧
        (∀ t ∈ adjTriples stk, segSlope y t.1 t.2.1 < segSlope y t.2.1 t.2.2)) ∧
      (ConvexOn ℝ (Set.Icc (0 : ℝ) (N : ℝ)) env ∧
        (∀ k ≤ N, env (k : ℝ) ≤ y k) ∧
        (∀ j ∈ stk, env (j : ℝ) = y j) ∧
        (∀ p ∈ adjPairs stk,
          ∀ x ∈ Set.Icc (p.1 : ℝ) (p.2 : ℝ), env x = segLine y p.1 p.2 x) ∧
        (∀ h : ℝ → ℝ, ConvexOn ℝ (Set.Icc (0 : ℝ) (N : ℝ)) h → (∀ k ≤ N, h (k : ℝ) ≤ y k) →
          ∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ), h x ≤ env x) ∧
        (∀ p : Fin (N + 1) → ℝ, (∀ k, 0 ≤ p k) → (∑ k : Fin (N + 1), p k = 1) →
          env (∑ k : Fin (N + 1), p k * (k : ℝ)) ≤ ∑ k : Fin (N + 1), p k * y k)) ∧
      (∀ p ∈ adjPairs stk, ∀ s_down : ℝ,
        s_down ≤ segSlope y p.1 p.2 →
        (∀ x ∈ Set.Icc (p.1 : ℝ) (p.2 : ℝ), y p.1 + s_down * (x - (p.1 : ℝ)) ≤ env x) ∧
        (∀ s_unit : ℝ,
          s_unit ≤ (y p.2 - y p.1) / ((p.2 : ℝ) / (N : ℝ) - (p.1 : ℝ) / (N : ℝ)) →
          ∀ u ∈ Set.Icc ((p.1 : ℝ) / (N : ℝ)) ((p.2 : ℝ) / (N : ℝ)),
            y p.1 + s_unit * (u - (p.1 : ℝ) / (N : ℝ)) ≤ env ((N : ℝ) * u))) ∧
      (∀ v : ℕ → ℤ,
        let yv : ℕ → ℝ := fun k => (v k : ℝ)
        let stkv := lowerHull yv N
        let rmesh := roundedHullMesh v stkv
        (lowerHullIntRev v N).reverse = stkv ∧
        (∀ p ∈ adjPairs stkv, ∀ k : ℕ, p.1 ≤ k → k ≤ p.2 →
          ((v p.1 + ((v p.2 - v p.1) / ((p.2 : ℤ) - (p.1 : ℤ))) * ((k : ℤ) - (p.1 : ℤ)) : ℤ) : ℝ) ≤
            hullEnv yv N (k : ℝ)) ∧
        (∀ k ≤ N, (rmesh k : ℝ) ≤ hullEnv yv N (k : ℝ)) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ),
          gridInterp (fun k => (rmesh k : ℝ)) N x ≤ hullEnv yv N x)) := by
  intro N hN y
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hprops := lowerHull_props hN y
  refine ⟨hprops, ?_, ?_, ?_⟩
  · refine ⟨hullEnv_convexOn hN y, fun k hk => hullEnv_le_mesh hN y hk,
      fun j hj => hullEnv_eq_of_mem hN y hj,
      fun p hp x hx => hullEnv_eq_segLine hN y hp hx,
      fun h hconv hle x hx => le_hullEnv_of_convexOn hN y hconv hle hx, ?_⟩
    intro p hp0 hp1
    have hj := (hullEnv_convexOn hN y).map_sum_le (fun k _ => hp0 k) hp1
      (fun k _ => ⟨Nat.cast_nonneg (k : ℕ), Nat.cast_le.mpr (Nat.le_of_lt_succ k.2)⟩)
      (p := fun k : Fin (N + 1) => ((k : ℕ) : ℝ))
    simp only [smul_eq_mul] at hj
    exact hj.trans (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hullEnv_le_mesh hN y (Nat.le_of_lt_succ k.2)) (hp0 k))
  · intro p hp s_down hs
    have hlt : p.1 < p.2 := adjPairs_lt_of_isChain hprops.2.2.2.1 hp
    refine ⟨fun x hx => ?_, fun s_unit hsu u hu => ?_⟩
    · rw [hullEnv_eq_segLine hN y hp hx]
      unfold segLine
      nlinarith [hx.1]
    · have hNu : (N : ℝ) * u ∈ Set.Icc (p.1 : ℝ) (p.2 : ℝ) := by
        constructor
        · have := (div_le_iff₀ hNR).mp hu.1; linarith
        · have := (le_div_iff₀ hNR).mp hu.2; linarith
      rw [hullEnv_eq_segLine hN y hp hNu]
      have hdiff_ne : (p.2 : ℝ) - (p.1 : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
      have h1 : y p.1 + s_unit * (u - (p.1 : ℝ) / (N : ℝ)) ≤
          y p.1 + ((y p.2 - y p.1) / ((p.2 : ℝ) / (N : ℝ) - (p.1 : ℝ) / (N : ℝ))) *
            (u - (p.1 : ℝ) / (N : ℝ)) := by
        nlinarith [hu.1]
      refine h1.trans_eq ?_
      unfold segLine segSlope
      field_simp [hNR.ne', hdiff_ne]
  · intro v
    dsimp only
    set yv : ℕ → ℝ := fun k => (v k : ℝ)
    set stkv := lowerHull yv N
    obtain ⟨hlen, hhead, hlast, _, _, _⟩ := lowerHull_props hN yv
    have hrmesh : ∀ k ≤ N, (roundedHullMesh v stkv k : ℝ) ≤ hullEnv yv N (k : ℝ) := by
      intro k hk
      rcases roundedHullMesh_cases v k stkv with ⟨p, hp, hp1, hp2, heq⟩ | ⟨hnone, heq⟩
      · rw [heq]
        exact rounded_seg_int_le hN v hp hp1 hp2.le
      · have hkN : k = N := by
          by_contra hne
          rcases adjPairs_cover_nat stkv hlen hhead hlast k (Nat.zero_le k)
            (lt_of_le_of_ne hk hne) with ⟨p, hp, h1, h2⟩
          exact hnone p hp ⟨h1, h2⟩
        subst hkN
        rw [heq, hullEnv_eq_of_mem hN yv (List.mem_of_getLast? hlast)]
    refine ⟨by simp [stkv, yv, lowerHull, lowerHullIntRev_eq],
      fun p hp k hk1 hk2 => rounded_seg_int_le hN v hp hk1 hk2,
      hrmesh, ?_⟩
    intro x hx
    unfold gridInterp
    simp only [hN.ne', ↓reduceIte]
    obtain ⟨hk_lt, hθ0, hθ1, _, _, hx_eq⟩ := grid_decomp hN hx
    set k := min (N - 1) (Nat.floor x)
    set θ := x - (k : ℝ)
    have haff := hullEnv_affine_unit hN yv hk_lt hθ0 hθ1
    rw [hx_eq] at haff
    rw [haff]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hrmesh k hk_lt.le) (sub_nonneg.mpr hθ1))
      (mul_le_mul_of_nonneg_left (hrmesh (k + 1) hk_lt) hθ0)

private lemma part2a :
    ∀ (N : ℕ), 0 < N → ∀ (W0 : ℕ), 0 < W0 → ∀ (D : ℤ), 0 < D →
    ∀ {ι : Type*} [Fintype ι] (w : ι → ℕ), ∑ π : ι, w π = W0 →
    ∀ (Y : ι → ℕ → ℝ) (v : ι → ℕ → ℤ),
      (∀ π : ι, ∀ k ≤ N, (v π k : ℝ) / (D : ℝ) ≤ Y π k) →
    ∀ (A₀ A₁ : ℝ) (r₀ r₁ : ℤ),
      (r₀ : ℝ) / (D : ℝ) ≤ A₀ → (r₁ : ℝ) / (D : ℝ) ≤ A₁ →
      let g_v : ι → ℝ → ℝ := fun π x =>
        hullEnv (fun k => (v π k : ℝ) / (D : ℝ)) N ((N : ℝ) * x)
      let g_Y : ι → ℝ → ℝ := fun π x =>
        hullEnv (Y π) N ((N : ℝ) * x)
      let hSplit : ι → ℕ → ℤ := fun π =>
        splineSplitH (v π) N (lowerHull (fun k => (v π k : ℝ)) N)
      let gSplit : ι → ℕ → ℤ := fun π =>
        splineSplitG (v π) N (lowerHull (fun k => (v π k : ℝ)) N)
      let hh : ℕ → ℤ := fun k =>
        (∑ π : ι, (w π : ℤ) * hSplit π k) / (W0 : ℤ) +
          (((N : ℤ) - (k : ℤ)) * r₀ + (k : ℤ) * r₁) / (N : ℤ)
      let gg : ℕ → ℤ := fun k =>
        (∑ π : ι, (w π : ℤ) * gSplit π k) / (W0 : ℤ)
      let hull_hh : ℝ → ℝ := fun x =>
        hullEnv (fun k => (hh k : ℝ) / (D : ℝ)) N ((N : ℝ) * x)
      let hull_gg : ℝ → ℝ := fun x =>
        hullEnv (fun k => (gg k : ℝ) / (D : ℝ)) N ((N : ℝ) * x)
      (∃ j_star : ι → ℕ, ∀ π : ι, j_star π ≤ N ∧
        IsMinOn (g_v π) (Set.Icc (0 : ℝ) 1) ((j_star π : ℝ) / (N : ℝ))) ∧
      (∀ j_star : ι → ℕ,
        (∀ π : ι, j_star π ≤ N ∧
          IsMinOn (g_v π) (Set.Icc (0 : ℝ) 1) ((j_star π : ℝ) / (N : ℝ))) →
        let Gamma1 : ℝ → ℝ := fun X =>
          (∑ π : ι, ((w π : ℝ) / (W0 : ℝ)) * g_v π (max X ((j_star π : ℝ) / (N : ℝ)))) +
            ((1 - X) * A₀ + X * A₁)
        let Gamma2 : ℝ → ℝ := fun u =>
          ∑ π : ι, ((w π : ℝ) / (W0 : ℝ)) *
            (g_v π (min u ((j_star π : ℝ) / (N : ℝ))) - g_v π ((j_star π : ℝ) / (N : ℝ)))
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) Gamma1 ∧
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) Gamma2 ∧
        AntitoneOn Gamma2 (Set.Icc (0 : ℝ) 1) ∧
        (∀ k ≤ N,
          (hh k : ℝ) / (D : ℝ) ≤ Gamma1 ((k : ℝ) / (N : ℝ)) ∧
          (gg k : ℝ) / (D : ℝ) ≤ Gamma2 ((k : ℝ) / (N : ℝ))) ∧
        (∀ X ∈ Set.Icc (0 : ℝ) 1, hull_hh X ≤ Gamma1 X) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1, hull_gg u ≤ Gamma2 u) ∧
        (∀ (α₁ β₁ α₁' β₁' α₂ β₂ α₂' β₂' : ℝ),
          (∀ z ∈ Set.Icc (0 : ℝ) 1, α₁ + β₁ * z ≤ hull_hh z) → α₁' ≤ α₁ → β₁' ≤ β₁ →
          (∀ z ∈ Set.Icc (0 : ℝ) 1, α₂ + β₂ * z ≤ hull_gg z) → α₂' ≤ α₂ → β₂' ≤ β₂ →
          (∀ z ∈ Set.Icc (0 : ℝ) 1, α₁' + β₁' * z ≤ hull_hh z ∧ α₂' + β₂' * z ≤ hull_gg z) ∧
          ∀ l X u₀ u : ℝ, 0 ≤ l → l ≤ X → X ≤ u₀ → u₀ ≤ u → u ≤ 1 →
            let b₁ : ℝ := if 0 ≤ β₁' then β₁' else 0
            let c₁ : ℝ := if 0 ≤ β₁' then 0 else β₁'
            let b₂ : ℝ := if 0 ≤ β₂' then β₂' else 0
            let c₂ : ℝ := if 0 ≤ β₂' then 0 else β₂'
            α₁' + β₁' * X ≤ α₁ + β₁ * X ∧
            α₂' + β₂' * u ≤ α₂ + β₂ * u ∧
            0 ≤ b₁ + b₂ ∧ c₁ + c₂ ≤ 0 ∧
            (α₁' + α₂') + (b₁ + b₂) * l + (c₁ + c₂) * u ≤ Gamma1 X + Gamma2 u₀ ∧
            ∀ m : ι → ℝ, (∀ π : ι, X ≤ m π ∧ m π ≤ u₀) →
              (α₁' + α₂') + (b₁ + b₂) * l + (c₁ + c₂) * u ≤
                (∑ π : ι, ((w π : ℝ) / (W0 : ℝ)) * g_Y π (m π)) +
                  ((1 - X) * A₀ + X * A₁))) := by
  intro N hN W0 hW0 D hD ι _ w _hw Y v hvY A₀ A₁ r₀ r₁ hr₀ hr₁
  dsimp only
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hW0R : (0 : ℝ) < (W0 : ℝ) := by exact_mod_cast hW0
  have hW0Z : (0 : ℤ) < (W0 : ℤ) := by exact_mod_cast hW0
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  set g_v : ι → ℝ → ℝ := fun π x =>
    hullEnv (fun k => (v π k : ℝ) / (D : ℝ)) N ((N : ℝ) * x)
  set g_Y : ι → ℝ → ℝ := fun π x => hullEnv (Y π) N ((N : ℝ) * x)
  set hSplit : ι → ℕ → ℤ := fun π =>
    splineSplitH (v π) N (lowerHull (fun k => (v π k : ℝ)) N)
  set gSplit : ι → ℕ → ℤ := fun π =>
    splineSplitG (v π) N (lowerHull (fun k => (v π k : ℝ)) N)
  set hh : ℕ → ℤ := fun k =>
    (∑ π : ι, (w π : ℤ) * hSplit π k) / (W0 : ℤ) +
      (((N : ℤ) - (k : ℤ)) * r₀ + (k : ℤ) * r₁) / (N : ℤ)
  set gg : ℕ → ℤ := fun k =>
    (∑ π : ι, (w π : ℤ) * gSplit π k) / (W0 : ℤ)
  set hull_hh : ℝ → ℝ := fun x => hullEnv (fun k => (hh k : ℝ) / (D : ℝ)) N ((N : ℝ) * x)
  set hull_gg : ℝ → ℝ := fun x => hullEnv (fun k => (gg k : ℝ) / (D : ℝ)) N ((N : ℝ) * x)
  have hgv_eq : ∀ π x, g_v π x = hullEnv (fun k => (v π k : ℝ)) N ((N : ℝ) * x) / (D : ℝ) :=
    fun π x => hullEnv_div (fun k => (v π k : ℝ)) hDR N ((N : ℝ) * x)
  have hgv_conv : ∀ π, ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (g_v π) :=
    fun π => hullEnv_scaled_convexOn hN _
  have hw_nonneg : ∀ π, 0 ≤ (w π : ℝ) / (W0 : ℝ) :=
    fun π => div_nonneg (Nat.cast_nonneg _) hW0R.le
  constructor
  · have hex : ∀ π : ι, ∃ j : ℕ, j ≤ N ∧
        IsMinOn (g_v π) (Set.Icc (0 : ℝ) 1) ((j : ℝ) / (N : ℝ)) := by
      intro π
      obtain ⟨m, hm_mem, hm_eq⟩ :=
        Finset.exists_mem_eq_inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ (v π)
      have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
      refine ⟨m, hmN, fun x hx => ?_⟩
      simp only [g_v, mul_div_cancel₀ _ hNR.ne']
      have h1 : hullEnv (fun k => (v π k : ℝ) / (D : ℝ)) N (m : ℝ) ≤ (v π m : ℝ) / (D : ℝ) :=
        hullEnv_le_mesh hN _ hmN
      have h2 : (v π m : ℝ) / (D : ℝ) ≤
          hullEnv (fun k => (v π k : ℝ) / (D : ℝ)) N ((N : ℝ) * x) := by
        refine le_hullEnv_of_convexOn hN _ (convexOn_const _ (convex_Icc _ _)) (fun k hk => ?_)
          ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
        apply div_le_div_of_nonneg_right _ hDR.le
        have hle : v π m ≤ v π k := by
          rw [← hm_eq]
          exact Finset.inf'_le (v π) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
        exact_mod_cast hle
      exact h1.trans h2
    exact ⟨fun π => (hex π).choose, fun π => (hex π).choose_spec⟩
  · intro j_star hj_star
    have hmul_max : ∀ a b : ℝ, (N : ℝ) * max a b = max ((N : ℝ) * a) ((N : ℝ) * b) := fun a b => by
      rcases le_total a b with h | h
      · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h hNR.le)]
      · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h hNR.le)]
    have hmul_min : ∀ a b : ℝ, (N : ℝ) * min a b = min ((N : ℝ) * a) ((N : ℝ) * b) := fun a b => by
      rcases le_total a b with h | h
      · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h hNR.le)]
      · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h hNR.le)]
    set Gamma1 : ℝ → ℝ := fun X =>
      (∑ π : ι, ((w π : ℝ) / (W0 : ℝ)) * g_v π (max X ((j_star π : ℝ) / (N : ℝ)))) +
        ((1 - X) * A₀ + X * A₁)
    set Gamma2 : ℝ → ℝ := fun u =>
      ∑ π : ι, ((w π : ℝ) / (W0 : ℝ)) *
        (g_v π (min u ((j_star π : ℝ) / (N : ℝ))) - g_v π ((j_star π : ℝ) / (N : ℝ)))
    have hj_mem : ∀ π, (j_star π : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun π =>
      ⟨div_nonneg (Nat.cast_nonneg _) hNR.le,
        div_le_one_of_le₀ (by exact_mod_cast (hj_star π).1) hNR.le⟩
    have hG1_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) Gamma1 := by
      refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
      simp only [Gamma1, smul_eq_mul]
      have hsum : ∑ π : ι, ((w π : ℝ) / (W0 : ℝ)) *
            g_v π (max (a * x + b * y) ((j_star π : ℝ) / (N : ℝ))) ≤
          a * (∑ π : ι, ((w π : ℝ) / (W0 : ℝ)) * g_v π (max x ((j_star π : ℝ) / (N : ℝ)))) +
          b * (∑ π : ι, ((w π : ℝ) / (W0 : ℝ)) * g_v π (max y ((j_star π : ℝ) / (N : ℝ)))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun π _ => ?_
        have hcv := (convexOn_comp_max (hgv_conv π) (hj_mem π) (hj_star π).2).2 hx hy ha hb hab
        simp only [smul_eq_mul] at hcv
        exact (mul_le_mul_of_nonneg_left hcv (hw_nonneg π)).trans_eq (by ring)
      have haff : (1 - (a * x + b * y)) * A₀ + (a * x + b * y) * A₁ =
          a * ((1 - x) * A₀ + x * A₁) + b * ((1 - y) * A₀ + y * A₁) := by
        have hb' : b = 1 - a := by linarith
        rw [hb']; ring
      linarith
    have hG2_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) Gamma2 := by
      refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
      simp only [Gamma2, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun π _ => ?_
      have hcv := (convexOn_comp_min (hgv_conv π) (hj_mem π) (hj_star π).2).2 hx hy ha hb hab
      simp only [smul_eq_mul] at hcv
      have hab_mul : (a + b) * g_v π ((j_star π : ℝ) / (N : ℝ)) =
          g_v π ((j_star π : ℝ) / (N : ℝ)) := by rw [hab, one_mul]
      have hc : g_v π (min (a * x + b * y) ((j_star π : ℝ) / (N : ℝ))) -
            g_v π ((j_star π : ℝ) / (N : ℝ)) ≤
          a * (g_v π (min x ((j_star π : ℝ) / (N : ℝ))) - g_v π ((j_star π : ℝ) / (N : ℝ))) +
          b * (g_v π (min y ((j_star π : ℝ) / (N : ℝ))) - g_v π ((j_star π : ℝ) / (N : ℝ))) := by
        linarith
      exact (mul_le_mul_of_nonneg_left hc (hw_nonneg π)).trans_eq (by ring)
    have hG2_anti : AntitoneOn Gamma2 (Set.Icc (0 : ℝ) 1) := by
      intro x hx y hy hxy
      simp only [Gamma2]
      refine Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left ?_ (hw_nonneg π)
      have hanti := convexOn_antitoneOn_left (hgv_conv π) (hj_mem π) (hj_star π).2
      have h := hanti ⟨le_min hx.1 (hj_mem π).1, min_le_right _ _⟩
        ⟨le_min hy.1 (hj_mem π).1, min_le_right _ _⟩
        (le_min ((min_le_left _ _).trans hxy) (min_le_right _ _))
      linarith
    have hmesh : ∀ k ≤ N,
        (hh k : ℝ) / (D : ℝ) ≤ Gamma1 ((k : ℝ) / (N : ℝ)) ∧
        (gg k : ℝ) / (D : ℝ) ≤ Gamma2 ((k : ℝ) / (N : ℝ)) := by
      intro k hk
      have hsplit_π : ∀ π : ι,
          (hSplit π k : ℝ) / (D : ℝ) ≤ g_v π (max ((k : ℝ) / (N : ℝ)) ((j_star π : ℝ) / (N : ℝ))) ∧
          (gSplit π k : ℝ) / (D : ℝ) ≤
            g_v π (min ((k : ℝ) / (N : ℝ)) ((j_star π : ℝ) / (N : ℝ))) -
              g_v π ((j_star π : ℝ) / (N : ℝ)) := by
        intro π
        have hmin_raw : IsMinOn (hullEnv (fun n => (v π n : ℝ)) N)
            (Set.Icc (0 : ℝ) (N : ℝ)) (j_star π : ℝ) := by
          intro x hx
          have hx' : x / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hx.1 hNR.le, div_le_one_of_le₀ hx.2 hNR.le⟩
          have hm := (hj_star π).2 hx'
          change g_v π ((j_star π : ℝ) / (N : ℝ)) ≤ g_v π (x / (N : ℝ)) at hm
          rw [hgv_eq, hgv_eq, mul_div_cancel₀ _ hNR.ne', mul_div_cancel₀ _ hNR.ne'] at hm
          exact (div_le_div_iff_of_pos_right hDR).mp hm
        obtain ⟨hH, hG⟩ := splineSplit_le hN (v π) (hj_star π).1 hmin_raw hk
        have hmax_eq : (N : ℝ) * max ((k : ℝ) / (N : ℝ)) ((j_star π : ℝ) / (N : ℝ)) =
            max (k : ℝ) (j_star π : ℝ) := by
          rw [hmul_max, mul_div_cancel₀ _ hNR.ne', mul_div_cancel₀ _ hNR.ne']
        have hmin_eq : (N : ℝ) * min ((k : ℝ) / (N : ℝ)) ((j_star π : ℝ) / (N : ℝ)) =
            min (k : ℝ) (j_star π : ℝ) := by
          rw [hmul_min, mul_div_cancel₀ _ hNR.ne', mul_div_cancel₀ _ hNR.ne']
        constructor
        · rw [hgv_eq, hmax_eq]
          exact div_le_div_of_nonneg_right hH hDR.le
        · rw [hgv_eq, hgv_eq, hmin_eq, mul_div_cancel₀ _ hNR.ne', ← sub_div]
          exact div_le_div_of_nonneg_right hG hDR.le
      constructor
      · have hd1 := int_ediv_cast_le (a := ∑ π : ι, (w π : ℤ) * hSplit π k) hW0Z
        have hd2 := int_ediv_cast_le (a := ((N : ℤ) - (k : ℤ)) * r₀ + (k : ℤ) * r₁) hNZ
        have hhh_le : (hh k : ℝ) ≤
            (∑ π : ι, (w π : ℝ) * (hSplit π k : ℝ)) / (W0 : ℝ) +
              (((N : ℝ) - (k : ℝ)) * (r₀ : ℝ) + (k : ℝ) * (r₁ : ℝ)) / (N : ℝ) := by
          simp only [hh, Int.cast_add]
          simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hd1
          simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hd2
          linarith
        have hdiv := div_le_div_of_nonneg_right hhh_le hDR.le
        have hrew : ((∑ π : ι, (w π : ℝ) * (hSplit π k : ℝ)) / (W0 : ℝ) +
              (((N : ℝ) - (k : ℝ)) * (r₀ : ℝ) + (k : ℝ) * (r₁ : ℝ)) / (N : ℝ)) / (D : ℝ) =
            (∑ π : ι, ((w π : ℝ) / (W0 : ℝ)) * ((hSplit π k : ℝ) / (D : ℝ))) +
              ((1 - (k : ℝ) / (N : ℝ)) * ((r₀ : ℝ) / (D : ℝ)) +
                ((k : ℝ) / (N : ℝ)) * ((r₁ : ℝ) / (D : ℝ))) := by
          rw [add_div, div_div, Finset.sum_div]
          congr 1
          · refine Finset.sum_congr rfl fun π _ => by ring
          · have h1k : 1 - (k : ℝ) / (N : ℝ) = ((N : ℝ) - (k : ℝ)) / (N : ℝ) := by
              rw [sub_div, div_self hNR.ne']
            rw [h1k]; ring
        rw [hrew] at hdiv
        refine hdiv.trans (add_le_add ?_ ?_)
        · exact Finset.sum_le_sum fun π _ =>
            mul_le_mul_of_nonneg_left (hsplit_π π).1 (hw_nonneg π)
        · have hk0 : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) hNR.le
          have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hNR.le
          exact add_le_add (mul_le_mul_of_nonneg_left hr₀ (sub_nonneg.mpr hk1))
            (mul_le_mul_of_nonneg_left hr₁ hk0)
      · have hd1 := int_ediv_cast_le (a := ∑ π : ι, (w π : ℤ) * gSplit π k) hW0Z
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hd1
        have hdiv := div_le_div_of_nonneg_right (show (gg k : ℝ) ≤ _ from hd1) hDR.le
        have hrew : ((∑ π : ι, (w π : ℝ) * (gSplit π k : ℝ)) / (W0 : ℝ)) / (D : ℝ) =
            ∑ π : ι, ((w π : ℝ) / (W0 : ℝ)) * ((gSplit π k : ℝ) / (D : ℝ)) := by
          rw [div_div, Finset.sum_div]
          refine Finset.sum_congr rfl fun π _ => by ring
        rw [hrew] at hdiv
        exact hdiv.trans (Finset.sum_le_sum fun π _ =>
          mul_le_mul_of_nonneg_left (hsplit_π π).2 (hw_nonneg π))
    have hhull_hh : ∀ X ∈ Set.Icc (0 : ℝ) 1, hull_hh X ≤ Gamma1 X := by
      intro X hX
      have hNX : (N : ℝ) * X ∈ Set.Icc (0 : ℝ) (N : ℝ) :=
        ⟨by nlinarith [hX.1], by nlinarith [hX.2]⟩
      obtain ⟨hk_lt, hθ0, hθ1, _, _, hNX_eq⟩ := grid_decomp hN hNX
      set k := min (N - 1) (Nat.floor ((N : ℝ) * X))
      set θ := (N : ℝ) * X - (k : ℝ)
      have hX_eq : X = (1 - θ) * ((k : ℝ) / (N : ℝ)) + θ * (((k + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        calc X = ((N : ℝ) * X) / (N : ℝ) := by rw [mul_comm, mul_div_assoc, div_self hNR.ne', mul_one]
          _ = ((1 - θ) * (k : ℝ) + θ * ((k + 1 : ℕ) : ℝ)) / (N : ℝ) := by rw [hNX_eq]
          _ = _ := by ring
      have h1 : hull_hh X =
          (1 - θ) * hullEnv (fun j => (hh j : ℝ) / (D : ℝ)) N (k : ℝ) +
            θ * hullEnv (fun j => (hh j : ℝ) / (D : ℝ)) N ((k + 1 : ℕ) : ℝ) := by
        have haff := hullEnv_affine_unit hN (fun j => (hh j : ℝ) / (D : ℝ)) hk_lt hθ0 hθ1
        rw [hNX_eq] at haff
        exact haff
      have h2 : (1 - θ) * hullEnv (fun j => (hh j : ℝ) / (D : ℝ)) N (k : ℝ) +
            θ * hullEnv (fun j => (hh j : ℝ) / (D : ℝ)) N ((k + 1 : ℕ) : ℝ) ≤
          (1 - θ) * Gamma1 ((k : ℝ) / (N : ℝ)) + θ * Gamma1 (((k + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        have ha := (hullEnv_le_mesh hN (fun j => (hh j : ℝ) / (D : ℝ)) hk_lt.le).trans
          (hmesh k hk_lt.le).1
        have hb := (hullEnv_le_mesh hN (fun j => (hh j : ℝ) / (D : ℝ)) hk_lt).trans
          (hmesh (k + 1) hk_lt).1
        exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left hb hθ0)
      have h3 : Gamma1 X =
          (1 - θ) * Gamma1 ((k : ℝ) / (N : ℝ)) + θ * Gamma1 (((k + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        simp only [Gamma1, mul_add, Finset.mul_sum]
        have hsum_eq :
            ∑ π : ι, ((w π : ℝ) / (W0 : ℝ)) * g_v π (max X ((j_star π : ℝ) / (N : ℝ))) =
            (∑ π : ι, (1 - θ) * (((w π : ℝ) / (W0 : ℝ)) *
              g_v π (max ((k : ℝ) / (N : ℝ)) ((j_star π : ℝ) / (N : ℝ))))) +
            (∑ π : ι, θ * (((w π : ℝ) / (W0 : ℝ)) *
              g_v π (max (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ((j_star π : ℝ) / (N : ℝ))))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun π _ => ?_
          simp only [g_v, hmul_max, mul_div_cancel₀ _ hNR.ne']
          have hma := hullEnv_max_affine_unit hN (fun j => (v π j : ℝ) / (D : ℝ))
            (j_star π) hk_lt hθ0 hθ1
          rw [hNX_eq] at hma
          rw [hma]
          ring
        have haff_eq : (1 - X) * A₀ + X * A₁ =
            (1 - θ) * ((1 - (k : ℝ) / (N : ℝ)) * A₀ + (k : ℝ) / (N : ℝ) * A₁) +
            θ * ((1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) * A₀ + ((k + 1 : ℕ) : ℝ) / (N : ℝ) * A₁) := by
          rw [hX_eq]; ring
        linarith
      linarith
    have hhull_gg : ∀ u ∈ Set.Icc (0 : ℝ) 1, hull_gg u ≤ Gamma2 u := by
      intro u hu
      have hNu : (N : ℝ) * u ∈ Set.Icc (0 : ℝ) (N : ℝ) :=
        ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      obtain ⟨hk_lt, hθ0, hθ1, _, _, hNu_eq⟩ := grid_decomp hN hNu
      set k := min (N - 1) (Nat.floor ((N : ℝ) * u))
      set θ := (N : ℝ) * u - (k : ℝ)
      have h1 : hull_gg u =
          (1 - θ) * hullEnv (fun j => (gg j : ℝ) / (D : ℝ)) N (k : ℝ) +
            θ * hullEnv (fun j => (gg j : ℝ) / (D : ℝ)) N ((k + 1 : ℕ) : ℝ) := by
        have haff := hullEnv_affine_unit hN (fun j => (gg j : ℝ) / (D : ℝ)) hk_lt hθ0 hθ1
        rw [hNu_eq] at haff
        exact haff
      have h2 : (1 - θ) * hullEnv (fun j => (gg j : ℝ) / (D : ℝ)) N (k : ℝ) +
            θ * hullEnv (fun j => (gg j : ℝ) / (D : ℝ)) N ((k + 1 : ℕ) : ℝ) ≤
          (1 - θ) * Gamma2 ((k : ℝ) / (N : ℝ)) + θ * Gamma2 (((k + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        have ha := (hullEnv_le_mesh hN (fun j => (gg j : ℝ) / (D : ℝ)) hk_lt.le).trans
          (hmesh k hk_lt.le).2
        have hb := (hullEnv_le_mesh hN (fun j => (gg j : ℝ) / (D : ℝ)) hk_lt).trans
          (hmesh (k + 1) hk_lt).2
        exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left hb hθ0)
      have h3 : Gamma2 u =
          (1 - θ) * Gamma2 ((k : ℝ) / (N : ℝ)) + θ * Gamma2 (((k + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        simp only [Gamma2, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun π _ => ?_
        simp only [g_v, hmul_min, mul_div_cancel₀ _ hNR.ne']
        have hma := hullEnv_min_affine_unit hN (fun j => (v π j : ℝ) / (D : ℝ))
          (j_star π) hk_lt hθ0 hθ1
        rw [hNu_eq] at hma
        rw [hma]
        ring
      linarith
    refine ⟨hG1_conv, hG2_conv, hG2_anti, hmesh, hhull_hh, hhull_gg, ?_⟩
    intro α₁ β₁ α₁' β₁' α₂ β₂ α₂' β₂' hs1 hα1 hβ1 hs2 hα2 hβ2
    have hround : ∀ z ∈ Set.Icc (0 : ℝ) 1,
        α₁' + β₁' * z ≤ hull_hh z ∧ α₂' + β₂' * z ≤ hull_gg z := by
      intro z hz
      exact ⟨(add_le_add hα1 (mul_le_mul_of_nonneg_right hβ1 hz.1)).trans (hs1 z hz),
        (add_le_add hα2 (mul_le_mul_of_nonneg_right hβ2 hz.1)).trans (hs2 z hz)⟩
    refine ⟨hround, ?_⟩
    intro l X u₀ u hl0 hlX hXu0 hu0u hu1
    set b₁ : ℝ := if 0 ≤ β₁' then β₁' else 0
    set c₁ : ℝ := if 0 ≤ β₁' then 0 else β₁'
    set b₂ : ℝ := if 0 ≤ β₂' then β₂' else 0
    set c₂ : ℝ := if 0 ≤ β₂' then 0 else β₂'
    have hX_mem : X ∈ Set.Icc (0 : ℝ) 1 := ⟨hl0.trans hlX, (hXu0.trans hu0u).trans hu1⟩
    have hu0_mem : u₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨(hl0.trans hlX).trans hXu0, hu0u.trans hu1⟩
    have hb1 : 0 ≤ b₁ := by dsimp [b₁]; split_ifs with h <;> linarith
    have hc1 : c₁ ≤ 0 := by dsimp [c₁]; split_ifs with h <;> linarith
    have hb2 : 0 ≤ b₂ := by dsimp [b₂]; split_ifs with h <;> linarith
    have hc2 : c₂ ≤ 0 := by dsimp [c₂]; split_ifs with h <;> linarith
    have hbc1 : b₁ * l + c₁ * u ≤ β₁' * X := by
      dsimp [b₁, c₁]; split_ifs with h
      · simp only [zero_mul, add_zero]; exact mul_le_mul_of_nonneg_left hlX h
      · simp only [zero_mul, zero_add]
        exact mul_le_mul_of_nonpos_left (hXu0.trans hu0u) (le_of_not_ge h)
    have hbc2 : b₂ * l + c₂ * u ≤ β₂' * u₀ := by
      dsimp [b₂, c₂]; split_ifs with h
      · simp only [zero_mul, add_zero]; exact mul_le_mul_of_nonneg_left (hlX.trans hXu0) h
      · simp only [zero_mul, zero_add]
        exact mul_le_mul_of_nonpos_left hu0u (le_of_not_ge h)
    have hle_G : (α₁' + α₂') + (b₁ + b₂) * l + (c₁ + c₂) * u ≤ Gamma1 X + Gamma2 u₀ := by
      have h1 := (hround X hX_mem).1.trans (hhull_hh X hX_mem)
      have h2 := (hround u₀ hu0_mem).2.trans (hhull_gg u₀ hu0_mem)
      linarith
    refine ⟨add_le_add hα1 (mul_le_mul_of_nonneg_right hβ1 hX_mem.1),
      add_le_add hα2 (mul_le_mul_of_nonneg_right hβ2 (hu0_mem.1.trans hu0u)),
      by linarith, by linarith, hle_G, ?_⟩
    intro m hm
    refine hle_G.trans ?_
    change Gamma1 X + Gamma2 u₀ ≤
      (∑ π : ι, ((w π : ℝ) / (W0 : ℝ)) * g_Y π (m π)) + ((1 - X) * A₀ + X * A₁)
    have hsum_le :
        (∑ π : ι, ((w π : ℝ) / (W0 : ℝ)) * g_v π (max X ((j_star π : ℝ) / (N : ℝ)))) +
        (∑ π : ι, ((w π : ℝ) / (W0 : ℝ)) *
          (g_v π (min u₀ ((j_star π : ℝ) / (N : ℝ))) - g_v π ((j_star π : ℝ) / (N : ℝ)))) ≤
        ∑ π : ι, ((w π : ℝ) / (W0 : ℝ)) * g_Y π (m π) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun π _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg π)
      have hsp := convexOn_split_le (hgv_conv π) (hj_mem π) (hj_star π).2
        hX_mem.1 (hm π).1 (hm π).2 hu0_mem.2
      have hm_mem : (N : ℝ) * m π ∈ Set.Icc (0 : ℝ) (N : ℝ) :=
        ⟨by nlinarith [hX_mem.1, (hm π).1], by nlinarith [hu0_mem.2, (hm π).2]⟩
      exact hsp.trans (hullEnv_mono hN (hvY π) hm_mem)
    simp only [Gamma1, Gamma2]
    linarith

private lemma part2b :
    ∀ (N : ℕ), 0 < N → ∀ (D : ℤ), 0 < D →
      ∀ (v_arr : ℕ → ℤ) (m : ℕ) (hm : m ≤ N) (hmin : ∀ k ≤ N, v_arr m ≤ v_arr k)
      (l_int u_int : ℤ) (hl0 : 0 ≤ l_int) (hlu : l_int ≤ u_int) (huD : u_int ≤ D),
      let y_arr : ℕ → ℝ := fun k => (v_arr k : ℝ) / (D : ℝ)
      let env_arr : ℝ → ℝ := fun z => hullEnv y_arr N ((N : ℝ) * z)
      let stkv := lowerHull (fun k => (v_arr k : ℝ)) N
      (l_int * (N : ℤ) ≤ (m : ℤ) * D ∧ (m : ℤ) * D ≤ u_int * (N : ℤ) →
        ∀ z ∈ Set.Icc (0 : ℝ) 1, (v_arr m : ℝ) / (D : ℝ) ≤ env_arr z) ∧
      (¬ (l_int * (N : ℤ) ≤ (m : ℤ) * D ∧ (m : ℤ) * D ≤ u_int * (N : ℤ)) →
        let y_bnd : ℤ := if (m : ℤ) * D < l_int * (N : ℤ) then l_int else u_int
        (∃ p ∈ adjPairs stkv,
          (p.1 : ℤ) * D ≤ y_bnd * (N : ℤ) ∧ y_bnd * (N : ℤ) ≤ (p.2 : ℤ) * D ∧
          (if (m : ℤ) * D < l_int * (N : ℤ) then v_arr p.1 ≤ v_arr p.2
            else v_arr p.2 ≤ v_arr p.1)) ∧
        (∀ p ∈ adjPairs stkv,
          (p.1 : ℤ) * D ≤ y_bnd * (N : ℤ) → y_bnd * (N : ℤ) ≤ (p.2 : ℤ) * D →
          (if (m : ℤ) * D < l_int * (N : ℤ) then v_arr p.1 ≤ v_arr p.2
            else v_arr p.2 ≤ v_arr p.1) →
          let aInc : ℤ :=
            ((p.2 : ℤ) * v_arr p.1 - (p.1 : ℤ) * v_arr p.2) / ((p.2 : ℤ) - (p.1 : ℤ))
          let slopeInc : ℤ :=
            ((N : ℤ) * (v_arr p.2 - v_arr p.1)) / ((p.2 : ℤ) - (p.1 : ℤ))
          let d : ℤ × ℤ × ℤ :=
            if (m : ℤ) * D < l_int * (N : ℤ) then (aInc, slopeInc, 0) else (aInc, 0, slopeInc)
          0 ≤ d.2.1 ∧ d.2.2 ≤ 0 ∧
          (aInc : ℝ) / (D : ℝ) ≤
            (((p.2 : ℝ) * (v_arr p.1 : ℝ) - (p.1 : ℝ) * (v_arr p.2 : ℝ)) /
              ((p.2 : ℝ) - (p.1 : ℝ))) / (D : ℝ) ∧
          (slopeInc : ℝ) / (D : ℝ) ≤
            (((N : ℝ) * ((v_arr p.2 : ℝ) - (v_arr p.1 : ℝ))) /
              ((p.2 : ℝ) - (p.1 : ℝ))) / (D : ℝ) ∧
          ∀ z ∈ Set.Icc ((l_int : ℝ) / (D : ℝ)) ((u_int : ℝ) / (D : ℝ)),
            (dualEval D d l_int u_int : ℝ) / (D : ℝ) ≤
              (d.1 : ℝ) / (D : ℝ) +
                ((d.2.1 : ℝ) / (D : ℝ)) * ((l_int : ℝ) / (D : ℝ)) +
                ((d.2.2 : ℝ) / (D : ℝ)) * ((u_int : ℝ) / (D : ℝ)) ∧
            (d.1 : ℝ) / (D : ℝ) +
              ((d.2.1 : ℝ) / (D : ℝ)) * ((l_int : ℝ) / (D : ℝ)) +
              ((d.2.2 : ℝ) / (D : ℝ)) * ((u_int : ℝ) / (D : ℝ)) ≤ env_arr z ∧
            (dualEval D d l_int u_int : ℝ) / (D : ℝ) ≤ env_arr z)) := by
  intro N hN D hD v_arr m hm hmin l_int u_int hl0 hlu huD
  dsimp only
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  set yv : ℕ → ℝ := fun k => (v_arr k : ℝ)
  set stkv := lowerHull yv N
  obtain ⟨hlen, hhead, hlast, hc, hmem, _⟩ := lowerHull_props hN yv
  constructor
  · intro _ z hz
    refine le_hullEnv_of_convexOn hN _ (convexOn_const _ (convex_Icc _ _)) (fun k hk => ?_)
      ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmin k hk) hDR.le
  · intro hnot
    set y_bnd : ℤ := if (m : ℤ) * D < l_int * (N : ℤ) then l_int else u_int
    constructor
    · have hy0 : 0 ≤ y_bnd := by dsimp [y_bnd]; split_ifs <;> omega
      have hyD : y_bnd ≤ D := by dsimp [y_bnd]; split_ifs <;> omega
      have hx0 : ((0 : ℕ) : ℝ) ≤ (y_bnd : ℝ) * (N : ℝ) / (D : ℝ) := by
        simp only [Nat.cast_zero]
        exact div_nonneg (mul_nonneg (by exact_mod_cast hy0) hNR.le) hDR.le
      have hxN : (y_bnd : ℝ) * (N : ℝ) / (D : ℝ) ≤ (N : ℝ) := by
        rw [div_le_iff₀ hDR]
        have : (y_bnd : ℝ) ≤ (D : ℝ) := by exact_mod_cast hyD
        nlinarith
      rcases adjPairs_cover_real stkv hlen hhead hlast
        ((y_bnd : ℝ) * (N : ℝ) / (D : ℝ)) hx0 hxN with ⟨p, hp, hp1R, hp2R⟩
      have hp1Z : (p.1 : ℤ) * D ≤ y_bnd * (N : ℤ) := by
        have h : (((p.1 : ℤ) * D : ℤ) : ℝ) ≤ ((y_bnd * (N : ℤ) : ℤ) : ℝ) := by
          push_cast
          exact (le_div_iff₀ hDR).mp hp1R
        exact Int.cast_le.mp h
      have hp2Z : y_bnd * (N : ℤ) ≤ (p.2 : ℤ) * D := by
        have h : ((y_bnd * (N : ℤ) : ℤ) : ℝ) ≤ (((p.2 : ℤ) * D : ℤ) : ℝ) := by
          push_cast
          exact (div_le_iff₀ hDR).mp hp2R
        exact Int.cast_le.mp h
      have hlt : p.1 < p.2 := adjPairs_lt_of_isChain hc hp
      have hposR : (0 : ℝ) < (p.2 : ℝ) - (p.1 : ℝ) := sub_pos.mpr (by exact_mod_cast hlt)
      have ⟨hm1, hm2⟩ := adjPairs_mem_of_mem hp
      have hseg_m : segLine yv p.1 p.2 (m : ℝ) ≤ (v_arr m : ℝ) :=
        (segLine_le_hullEnv hN yv hp (m : ℝ)).trans (hullEnv_le_mesh hN yv hm)
      refine ⟨p, hp, hp1Z, hp2Z, ?_⟩
      by_cases hcase : (m : ℤ) * D < l_int * (N : ℤ)
      · simp only [hcase, ↓reduceIte]
        have hy_eq : y_bnd = l_int := if_pos hcase
        rw [hy_eq] at hp2Z
        have hmp2 : (m : ℤ) < (p.2 : ℤ) := lt_of_mul_lt_mul_right (hcase.trans_le hp2Z) hD.le
        have hmp2R : (m : ℝ) < (p.2 : ℝ) := Nat.cast_lt.mpr (by omega)
        have hvm_le : (v_arr m : ℝ) ≤ (v_arr p.2 : ℝ) := by exact_mod_cast hmin p.2 (hmem p.2 hm2)
        have hsr : segLine yv p.1 p.2 (p.2 : ℝ) = (v_arr p.2 : ℝ) := segLine_right yv hlt
        have hsl_nn : 0 ≤ segSlope yv p.1 p.2 := by
          simp only [segLine] at hseg_m hsr
          by_contra hneg
          push_neg at hneg
          have := mul_neg_of_neg_of_pos hneg (sub_pos.mpr hmp2R)
          linarith
        have hdiff_nn : 0 ≤ (v_arr p.2 : ℝ) - (v_arr p.1 : ℝ) := by
          simp only [segSlope, yv] at hsl_nn
          exact (div_nonneg_iff.mp hsl_nn).elim (fun h => h.1)
            (fun h => absurd hposR h.2.not_gt)
        exact Int.cast_le.mp (sub_nonneg.mp hdiff_nn)
      · simp only [hcase, ↓reduceIte]
        have hy_eq : y_bnd = u_int := if_neg hcase
        rw [hy_eq] at hp1Z
        have hum : u_int * (N : ℤ) < (m : ℤ) * D := by omega
        have hp1m : (p.1 : ℤ) < (m : ℤ) := lt_of_mul_lt_mul_right (hp1Z.trans_lt hum) hD.le
        have hp1mR : (p.1 : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega)
        have hvm_le : (v_arr m : ℝ) ≤ (v_arr p.1 : ℝ) := by exact_mod_cast hmin p.1 (hmem p.1 hm1)
        have hsl_np : segSlope yv p.1 p.2 ≤ 0 := by
          have hsm : (v_arr p.1 : ℝ) + segSlope yv p.1 p.2 * ((m : ℝ) - (p.1 : ℝ)) ≤
              (v_arr m : ℝ) := hseg_m
          by_contra hpos'
          push_neg at hpos'
          have := mul_pos hpos' (sub_pos.mpr hp1mR)
          linarith
        have hdiff_np : (v_arr p.2 : ℝ) - (v_arr p.1 : ℝ) ≤ 0 := by
          simp only [segSlope, yv] at hsl_np
          exact (div_nonpos_iff.mp hsl_np).elim
            (fun h => absurd hposR h.2.not_gt) (fun h => h.1)
        exact Int.cast_le.mp (sub_nonpos.mp hdiff_np)
    · intro p hp _ _ hsign
      have hlt : p.1 < p.2 := adjPairs_lt_of_isChain hc hp
      have hposZ : (0 : ℤ) < (p.2 : ℤ) - (p.1 : ℤ) := by omega
      have hposR : (0 : ℝ) < (p.2 : ℝ) - (p.1 : ℝ) := by exact_mod_cast hposZ
      set aInc : ℤ := ((p.2 : ℤ) * v_arr p.1 - (p.1 : ℤ) * v_arr p.2) / ((p.2 : ℤ) - (p.1 : ℤ))
      set slopeInc : ℤ := ((N : ℤ) * (v_arr p.2 - v_arr p.1)) / ((p.2 : ℤ) - (p.1 : ℤ))
      set d : ℤ × ℤ × ℤ :=
        if (m : ℤ) * D < l_int * (N : ℤ) then (aInc, slopeInc, 0) else (aInc, 0, slopeInc)
      have ha_le : (aInc : ℝ) / (D : ℝ) ≤
          (((p.2 : ℝ) * (v_arr p.1 : ℝ) - (p.1 : ℝ) * (v_arr p.2 : ℝ)) /
            ((p.2 : ℝ) - (p.1 : ℝ))) / (D : ℝ) := by
        apply div_le_div_of_nonneg_right _ hDR.le
        have h := int_ediv_cast_le
          (a := (p.2 : ℤ) * v_arr p.1 - (p.1 : ℤ) * v_arr p.2) hposZ
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at h
        exact h
      have hs_le : (slopeInc : ℝ) / (D : ℝ) ≤
          (((N : ℝ) * ((v_arr p.2 : ℝ) - (v_arr p.1 : ℝ))) /
            ((p.2 : ℝ) - (p.1 : ℝ))) / (D : ℝ) := by
        apply div_le_div_of_nonneg_right _ hDR.le
        have h := int_ediv_cast_le (a := (N : ℤ) * (v_arr p.2 - v_arr p.1)) hposZ
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at h
        exact h
      have hd_sign : 0 ≤ d.2.1 ∧ d.2.2 ≤ 0 := by
        by_cases hcase : (m : ℤ) * D < l_int * (N : ℤ)
        · simp only [d, hcase, ↓reduceIte, le_refl, and_true]
          simp only [hcase, ↓reduceIte] at hsign
          exact Int.ediv_nonneg (Int.mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr hsign)) hposZ.le
        · simp only [d, hcase, ↓reduceIte, le_refl, true_and]
          simp only [hcase, ↓reduceIte] at hsign
          exact int_ediv_nonpos_of_nonpos hposZ
            (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) (sub_nonpos.mpr hsign))
      refine ⟨hd_sign.1, hd_sign.2, ha_le, hs_le, fun z hz => ?_⟩
      have hdual := dualEval_div_le hD d l_int u_int
      have hz0 : 0 ≤ z := (div_nonneg (by exact_mod_cast hl0) hDR.le).trans hz.1
      have hmid : (d.1 : ℝ) / (D : ℝ) +
            ((d.2.1 : ℝ) / (D : ℝ)) * ((l_int : ℝ) / (D : ℝ)) +
            ((d.2.2 : ℝ) / (D : ℝ)) * ((u_int : ℝ) / (D : ℝ)) ≤
          (aInc : ℝ) / (D : ℝ) + ((slopeInc : ℝ) / (D : ℝ)) * z := by
        by_cases hcase : (m : ℤ) * D < l_int * (N : ℤ)
        · have hs0 : (0 : ℝ) ≤ (slopeInc : ℝ) / (D : ℝ) := by
            apply div_nonneg _ hDR.le
            have : 0 ≤ slopeInc := by simpa [d, hcase] using hd_sign.1
            exact_mod_cast this
          simp only [d, hcase, ↓reduceIte, Int.cast_zero, zero_div, zero_mul, add_zero]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz.1 hs0)
        · have hs0 : (slopeInc : ℝ) / (D : ℝ) ≤ 0 := by
            apply div_nonpos_of_nonpos_of_nonneg _ hDR.le
            have : slopeInc ≤ 0 := by simpa [d, hcase] using hd_sign.2
            exact_mod_cast this
          simp only [d, hcase, ↓reduceIte, Int.cast_zero, zero_div, zero_mul, add_zero]
          exact add_le_add le_rfl (mul_le_mul_of_nonpos_left hz.2 hs0)
      have hline_eq :
          (((p.2 : ℝ) * (v_arr p.1 : ℝ) - (p.1 : ℝ) * (v_arr p.2 : ℝ)) /
              ((p.2 : ℝ) - (p.1 : ℝ))) / (D : ℝ) +
            ((((N : ℝ) * ((v_arr p.2 : ℝ) - (v_arr p.1 : ℝ))) /
              ((p.2 : ℝ) - (p.1 : ℝ))) / (D : ℝ)) * z =
          segLine yv p.1 p.2 ((N : ℝ) * z) / (D : ℝ) := by
        simp only [segLine, segSlope, yv]
        field_simp [hposR.ne', hDR.ne'] <;> ring
      have henv : (aInc : ℝ) / (D : ℝ) + ((slopeInc : ℝ) / (D : ℝ)) * z ≤
          hullEnv (fun k => (v_arr k : ℝ) / (D : ℝ)) N ((N : ℝ) * z) := by
        change _ ≤ hullEnv (fun k => yv k / (D : ℝ)) N ((N : ℝ) * z)
        rw [hullEnv_div yv hDR N ((N : ℝ) * z)]
        have h1 : (aInc : ℝ) / (D : ℝ) + ((slopeInc : ℝ) / (D : ℝ)) * z ≤
            segLine yv p.1 p.2 ((N : ℝ) * z) / (D : ℝ) := by
          rw [← hline_eq]
          exact add_le_add ha_le (mul_le_mul_of_nonneg_right hs_le hz0)
        exact h1.trans (div_le_div_of_nonneg_right
          (segLine_le_hullEnv hN yv hp ((N : ℝ) * z)) hDR.le)
      exact ⟨hdual, hmid.trans henv, hdual.trans (hmid.trans henv)⟩

private lemma part2c :
    ∀ (D : ℤ), 0 < D →
      ∀ (dualD : Fin 4 → Fin 2 → ℤ × ℤ × ℤ) (l_int u_int : Fin 2 → Fin 2 → ℤ),
      (∀ k' : Fin 5, ∀ j' : Fin 3,
        0 ≤ ∑ k : Fin 4, ∑ j : Fin 2, ∑ i : Fin 2, ∑ r : Fin 2,
          if (k : ℕ) + (i : ℕ) = (k' : ℕ) ∧ (j : ℕ) + (r : ℕ) = (j' : ℕ) then
            dualEval D (dualD k j) (l_int i r) (u_int i r)
          else 0) →
      (∀ k' : Fin 5, ∀ j' : Fin 3,
        0 ≤ ∑ k : Fin 4, ∑ j : Fin 2, ∑ i : Fin 2, ∑ r : Fin 2,
          if (k : ℕ) + (i : ℕ) = (k' : ℕ) ∧ (j : ℕ) + (r : ℕ) = (j' : ℕ) then
            ((dualD k j).1 : ℝ) / (D : ℝ) +
              ((dualD k j).2.1 : ℝ) / (D : ℝ) * ((l_int i r : ℝ) / (D : ℝ)) +
              ((dualD k j).2.2 : ℝ) / (D : ℝ) * ((u_int i r : ℝ) / (D : ℝ))
          else 0) ∧
      (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
        let l_cell : ℝ := ∑ i : Fin 2, ∑ r : Fin 2,
          bernsteinPsi 1 i.val lam * bernsteinPsi 1 r.val xi * ((l_int i r : ℝ) / (D : ℝ))
        let u_cell : ℝ := ∑ i : Fin 2, ∑ r : Fin 2,
          bernsteinPsi 1 i.val lam * bernsteinPsi 1 r.val xi * ((u_int i r : ℝ) / (D : ℝ))
        0 ≤ ∑ k : Fin 4, ∑ j : Fin 2,
          bernsteinPsi 3 k.val lam * bernsteinPsi 1 j.val xi *
            (((dualD k j).1 : ℝ) / (D : ℝ) +
              ((dualD k j).2.1 : ℝ) / (D : ℝ) * l_cell +
              ((dualD k j).2.2 : ℝ) / (D : ℝ) * u_cell)) := by
  intro D hD dualD l_int u_int hcheck
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  let E : Fin 4 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun k j i r =>
    ((dualD k j).1 : ℝ) / (D : ℝ) +
      ((dualD k j).2.1 : ℝ) / (D : ℝ) * ((l_int i r : ℝ) / (D : ℝ)) +
      ((dualD k j).2.2 : ℝ) / (D : ℝ) * ((u_int i r : ℝ) / (D : ℝ))
  have hcoeff : ∀ k' : Fin 5, ∀ j' : Fin 3,
      0 ≤ ∑ k : Fin 4, ∑ j : Fin 2, ∑ i : Fin 2, ∑ r : Fin 2,
        if (k : ℕ) + (i : ℕ) = (k' : ℕ) ∧ (j : ℕ) + (r : ℕ) = (j' : ℕ) then E k j i r else 0 := by
    intro k' j'
    have h0 : (0 : ℝ) ≤ ((∑ k : Fin 4, ∑ j : Fin 2, ∑ i : Fin 2, ∑ r : Fin 2,
        if (k : ℕ) + (i : ℕ) = (k' : ℕ) ∧ (j : ℕ) + (r : ℕ) = (j' : ℕ) then
          dualEval D (dualD k j) (l_int i r) (u_int i r)
        else 0 : ℤ) : ℝ) / (D : ℝ) :=
      div_nonneg (by exact_mod_cast hcheck k' j') hDR.le
    refine h0.trans ?_
    simp only [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => ?_
    split_ifs
    · exact dualEval_div_le hD (dualD k j) (l_int i r) (u_int i r)
    · simp
  refine ⟨hcoeff, fun lam hlam xi hxi => ?_⟩
  dsimp only
  have hsum1 : ∑ i : Fin 2, ∑ r : Fin 2, bernsteinPsi 1 i.val lam * bernsteinPsi 1 r.val xi = 1 := by
    simp only [← Finset.mul_sum, bernsteinPsi_one_sum, mul_one]
  have hinner : ∀ (k : Fin 4) (j : Fin 2),
      bernsteinPsi 3 k.val lam * bernsteinPsi 1 j.val xi *
        (((dualD k j).1 : ℝ) / (D : ℝ) +
          ((dualD k j).2.1 : ℝ) / (D : ℝ) *
            (∑ i : Fin 2, ∑ r : Fin 2,
              bernsteinPsi 1 i.val lam * bernsteinPsi 1 r.val xi * ((l_int i r : ℝ) / (D : ℝ))) +
          ((dualD k j).2.2 : ℝ) / (D : ℝ) *
            (∑ i : Fin 2, ∑ r : Fin 2,
              bernsteinPsi 1 i.val lam * bernsteinPsi 1 r.val xi * ((u_int i r : ℝ) / (D : ℝ)))) =
      ∑ i : Fin 2, ∑ r : Fin 2,
        ∑ k' : Fin 5, ∑ j' : Fin 3,
          bernsteinPsi 4 k'.val lam * bernsteinPsi 2 j'.val xi *
            (if (k : ℕ) + (i : ℕ) = (k' : ℕ) ∧ (j : ℕ) + (r : ℕ) = (j' : ℕ)
              then E k j i r else 0) := by
    intro k j
    have ha : ((dualD k j).1 : ℝ) / (D : ℝ) =
        ∑ i : Fin 2, ∑ r : Fin 2,
          bernsteinPsi 1 i.val lam * bernsteinPsi 1 r.val xi * (((dualD k j).1 : ℝ) / (D : ℝ)) := by
      simp only [← Finset.sum_mul, hsum1, one_mul]
    conv_lhs => rw [ha]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
    have hmul_lam := bernsteinPsi_mul (m := 3) (n := 1) (k := k.val) (i := i.val)
      (by omega) (by omega) lam
    have hmul_xi := bernsteinPsi_mul (m := 1) (n := 1) (k := j.val) (i := r.val)
      (by omega) (by omega) xi
    let k0 : Fin 5 := ⟨k.val + i.val, by omega⟩
    let j0 : Fin 3 := ⟨j.val + r.val, by omega⟩
    have hrhs : (∑ k' : Fin 5, ∑ j' : Fin 3,
        bernsteinPsi 4 k'.val lam * bernsteinPsi 2 j'.val xi *
          (if (k : ℕ) + (i : ℕ) = (k' : ℕ) ∧ (j : ℕ) + (r : ℕ) = (j' : ℕ)
            then E k j i r else 0)) =
        bernsteinPsi 4 (k.val + i.val) lam * bernsteinPsi 2 (j.val + r.val) xi * E k j i r := by
      rw [Finset.sum_eq_single k0]
      · rw [Finset.sum_eq_single j0]
        · simp [k0, j0]
        · intro j' _ hj'
          have hne : (j : ℕ) + (r : ℕ) ≠ (j' : ℕ) := fun h => hj' (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k' _ hk'
        have hne : (k : ℕ) + (i : ℕ) ≠ (k' : ℕ) := fun h => hk' (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrhs, ← hmul_lam, ← hmul_xi]
    dsimp only [E]
    ring
  simp_rw [hinner]
  have hswap :
      (∑ k : Fin 4, ∑ j : Fin 2, ∑ i : Fin 2, ∑ r : Fin 2, ∑ k' : Fin 5, ∑ j' : Fin 3,
        bernsteinPsi 4 k'.val lam * bernsteinPsi 2 j'.val xi *
          (if (k : ℕ) + (i : ℕ) = (k' : ℕ) ∧ (j : ℕ) + (r : ℕ) = (j' : ℕ)
            then E k j i r else 0)) =
      ∑ k' : Fin 5, ∑ j' : Fin 3,
        bernsteinPsi 4 k'.val lam * bernsteinPsi 2 j'.val xi *
          (∑ k : Fin 4, ∑ j : Fin 2, ∑ i : Fin 2, ∑ r : Fin 2,
            if (k : ℕ) + (i : ℕ) = (k' : ℕ) ∧ (j : ℕ) + (r : ℕ) = (j' : ℕ)
              then E k j i r else 0) := by
    simp only [Finset.mul_sum]
    conv_lhs =>
      arg 2; ext k; arg 2; ext j; arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext k; arg 2; ext j; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    conv_lhs =>
      arg 2; ext k; arg 2; ext j; arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext k; arg 2; ext j; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_nonneg fun k' _ => Finset.sum_nonneg fun j' _ => ?_
  exact mul_nonneg
    (mul_nonneg (bernsteinPsi_nonneg 4 k'.val hlam) (bernsteinPsi_nonneg 2 j'.val hxi))
    (hcoeff k' j')

private lemma smoothedControl_zero {x η : ℝ} (hx : 0 ≤ x) (hη : 0 ≤ η) (r : ℝ) :
    smoothedControl 0 x η r = 0 := by
  unfold smoothedControl meshInterp
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkN : k ≤ meshN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hNpos : (0 : ℝ) < (meshN : ℝ) := by norm_num [meshN]
  have hmp0 : 0 ≤ meshPoint k := div_nonneg (Nat.cast_nonneg k) hNpos.le
  have hmp1 : meshPoint k ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hkN) hNpos.le
  have hbp : smoothedControlBreakpoint 0 x η (1 - meshPoint k) = 0 := by
    unfold smoothedControlBreakpoint
    simp only [zero_mul, zero_add, sub_sub_cancel]
    have h1 : 0 ≤ x * meshPoint k := mul_nonneg hx hmp0
    have h2 : 0 ≤ x * (1 - meshPoint k) / η := div_nonneg (mul_nonneg hx (sub_nonneg.mpr hmp1)) hη
    split_ifs
    · exact min_eq_left h1
    · exact min_eq_left (le_min h1 h2)
  dsimp only
  rw [hbp, zero_mul]

private lemma part3 :
    (∀ (x η : ℝ), 0 ≤ x → 0 ≤ η → ∀ r : ℝ,
      smoothedControl 0 x η r = 0 ∧ basicControl 0 x r = 0) ∧
    (∀ (x : ℝ) (Z₀ : ℝ → ℝ), IsControl 0 x Z₀ → ∀ r ∈ Set.Icc (0 : ℝ) 1, Z₀ r = 0) ∧
    (∀ (T : CostTable) (τ : Fin 4) (eB : Fin 2) (q : ℝ), q ≤ exposureCap →
      ∀ (X x : ℝ) (Z₀ : ℝ → ℝ), (∀ r ∈ Set.Icc (0 : ℝ) 1, Z₀ r = 0) →
      ∀ (γ f c : ℝ) (F_other v : ℝ), v ∈ Set.Icc (0 : ℝ) 1 →
        let t₀ : ℝ := 0
        let b₀ : ℝ := 0
        let s₀ : ℝ := 1 - b₀
        let q' : ℝ := exposureUpdate q t₀ 1
        let X' : ℝ := indepCoverageUpdate X t₀ 1
        let a₀ : ℝ := T.evalBaseline q
        let a'₀ : ℝ := T.evalBaseline q'
        let F_B : ℝ → ℝ := T.eval τ eB q
        let G_B : ℝ → ℝ := T.eval τ eB q'
        s₀ = 1 ∧
        q' = q ∧
        X' = X ∧
        a'₀ = a₀ ∧
        G_B = F_B ∧
        (0 < x → branchCoverage1 x t₀ Z₀ v = v) ∧
        (x < 1 → branchCoverage0 x t₀ Z₀ 1 v = v) ∧
        posteriorOp x t₀ Z₀ 1 G_B v = F_B v ∧
        (1 - c * t₀ * (1 - t₀)) * F_B v + (c * t₀ * (1 - t₀)) * F_other = F_B v ∧
        Z₀ (1 - v) + F_B v - s₀ * posteriorOp x t₀ Z₀ 1 G_B v = 0 ∧
        -γ * b₀ - a₀ * X + s₀ * a'₀ * (t₀ + (1 - t₀) * X) - f * t₀ * (1 - X) = 0 ∧
        localScoreWithGamma γ T τ eB eB x t₀ Z₀ q X b₀ s₀ 1 v = 0) := by
  refine ⟨fun x η hx hη r => ⟨smoothedControl_zero hx hη r, smoothedControl_zero hx le_rfl r⟩,
    ?_, ?_⟩
  · intro x Z₀ hZ r hr
    obtain ⟨⟨_, hpwl⟩, _, hZ1, hderiv, hge⟩ := hZ
    have hN : 0 < meshN := by norm_num [meshN]
    have hNR : (0 : ℝ) < (meshN : ℝ) := by exact_mod_cast hN
    have hseg_mono : ∀ k < meshN, ∀ r₁ ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)),
        ∀ r₂ ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)), r₁ ≤ r₂ → Z₀ r₁ ≤ Z₀ r₂ := by
      intro k hk r₁ hr₁ r₂ hr₂ h12
      obtain ⟨a, b, hab⟩ := hpwl k hk
      have hmp_lt : meshPoint k < meshPoint (k + 1) := by
        unfold meshPoint
        apply div_lt_div_of_pos_right _ hNR
        exact_mod_cast Nat.lt_succ_self k
      let mid := (meshPoint k + meshPoint (k + 1)) / 2
      have hmid : mid ∈ Set.Ioo (meshPoint k) (meshPoint (k + 1)) := by
        dsimp [mid]; constructor <;> linarith
      have hEq : Z₀ =ᶠ[nhds mid] (fun s : ℝ => a * s + b) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hmid)
          (fun s hs => hab s (Set.Ioo_subset_Icc_self hs))
      have hd : HasDerivAt (fun s : ℝ => a * s + b) a mid := by
        simpa using ((hasDerivAt_id mid).const_mul a).add_const b
      have hda : deriv Z₀ mid = a := hEq.deriv_eq.trans hd.deriv
      have ha0 : 0 ≤ a := hda ▸ (hderiv k hk mid hmid).1
      rw [hab r₁ hr₁, hab r₂ hr₂]
      nlinarith
    have hknot : ∀ d ≤ meshN, Z₀ (meshPoint (meshN - d)) ≤ 0 := by
      intro d
      induction d with
      | zero =>
        intro _
        have hmpN : meshPoint meshN = 1 := by
          unfold meshPoint; exact div_self hNR.ne'
        simp [hmpN, hZ1]
      | succ d ih =>
        intro hd
        have hk : meshN - (d + 1) < meshN := by omega
        have hk1 : meshN - (d + 1) + 1 = meshN - d := by omega
        have hmp_le : meshPoint (meshN - (d + 1)) ≤ meshPoint (meshN - (d + 1) + 1) := by
          unfold meshPoint
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hNR.le
        have hstep := hseg_mono (meshN - (d + 1)) hk _ ⟨le_rfl, hmp_le⟩ _ ⟨hmp_le, le_rfl⟩ hmp_le
        rw [hk1] at hstep
        exact hstep.trans (ih (by omega))
    have hNr : (meshN : ℝ) * r ∈ Set.Icc (0 : ℝ) (meshN : ℝ) :=
      ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
    obtain ⟨hk_lt, _, _, hkr, hrk1, _⟩ := grid_decomp hN hNr
    set k := min (meshN - 1) (Nat.floor ((meshN : ℝ) * r))
    have hr_mem : r ∈ Set.Icc (meshPoint k) (meshPoint (k + 1)) := by
      unfold meshPoint
      exact ⟨(div_le_iff₀ hNR).mpr (by linarith), (le_div_iff₀ hNR).mpr (by linarith)⟩
    have hle : Z₀ r ≤ Z₀ (meshPoint (k + 1)) :=
      hseg_mono k hk_lt r hr_mem _ ⟨hr_mem.1.trans hr_mem.2, le_rfl⟩ hr_mem.2
    have hle0 : Z₀ (meshPoint (k + 1)) ≤ 0 := by
      have := hknot (meshN - (k + 1)) (by omega)
      have heq : meshN - (meshN - (k + 1)) = k + 1 := by omega
      rwa [heq] at this
    have h0le : 0 ≤ Z₀ r := by simpa using hge r hr
    linarith
  · intro T τ eB q hq X x Z₀ hZ₀ γ f c F_other v hv
    dsimp only
    have hZv : Z₀ (1 - v) = 0 := hZ₀ (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hq' : exposureUpdate q 0 1 = q := by
      simp [exposureUpdate, min_eq_right hq]
    have hX' : indepCoverageUpdate X 0 1 = X := by
      simp [indepCoverageUpdate]
    have hbc1 : ∀ hx : x ≠ 0, branchCoverage1 x 0 Z₀ v = v := by
      intro hx
      simp only [branchCoverage1, add_zero, hZv, sub_zero]
      field_simp [hx]
      ring
    have hbc0 : ∀ hx : 1 - x ≠ 0, branchCoverage0 x 0 Z₀ 1 v = v := by
      intro hx
      simp only [branchCoverage0, add_zero, sub_self, zero_mul]
      field_simp [hx]
      ring
    have hpost : posteriorOp x 0 Z₀ 1 (T.eval τ eB (exposureUpdate q 0 1)) v = T.eval τ eB q v := by
      rw [hq']
      unfold posteriorOp
      by_cases hx0 : x = 0
      · subst hx0
        rw [hbc0 (by norm_num)]
        ring
      · by_cases hx1 : 1 - x = 0
        · rw [hbc1 hx0, hx1]
          have : x = 1 := by linarith
          rw [this]; ring
        · rw [hbc1 hx0, hbc0 hx1]
          ring
    refine ⟨by ring, hq', hX', by rw [hq'], by rw [hq'],
      fun hx => hbc1 hx.ne', fun hx => hbc0 (sub_ne_zero.mpr hx.ne'),
      hpost, by ring, ?_, ?_, ?_⟩
    · rw [hZv, hpost]; ring
    · rw [hq']; ring
    · unfold localScoreWithGamma
      dsimp only
      rw [hpost, hq', hX', hZv]
      ring

end Proof_clm_c_lower_hull_rounding_Race2

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_c_lower_hull_rounding (h_lem_4_2 : S_lem_4_2) (h_lem_5_1 : S_lem_5_1) : S_clm_c_lower_hull_rounding := by
  have _ := h_lem_4_2
  have _ := h_lem_5_1
  exact ⟨Proof_clm_c_lower_hull_rounding_Race2.part1,
    ⟨Proof_clm_c_lower_hull_rounding_Race2.part2a,
     Proof_clm_c_lower_hull_rounding_Race2.part2b,
     Proof_clm_c_lower_hull_rounding_Race2.part2c⟩,
    Proof_clm_c_lower_hull_rounding_Race2.part3⟩

end UL
