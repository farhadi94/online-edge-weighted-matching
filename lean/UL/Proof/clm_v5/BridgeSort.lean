import Mathlib
set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-!
# `Array.qsort` returns a sorted permutation

For a comparison `lt x y = decide (f x < f y)` induced by a key `f` into a linear order,
`a.qsort lt` is a permutation of `a` (`qsort_perm_key`) and sorted (`qsort_sorted_key`).
-/

namespace UL.Proof_clm_v5.Sort

open private Array.qpartition.loop Array.qsort.sort from Init.Data.Array.QSort.Basic

variable {α κ : Type} [LinearOrder κ] {n : ℕ}

/-- `bs` is obtained from `as` by permuting positions inside `[lo, hi]`. -/
def RP (lo hi : ℕ) (as bs : Vector α n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), (∀ i : Fin n, (i.val < lo ∨ hi < i.val) → σ i = i) ∧
    ∀ i : Fin n, bs[i.val] = as[(σ i).val]

theorem RP.refl (lo hi : ℕ) (as : Vector α n) : RP lo hi as as :=
  ⟨Equiv.refl _, fun _ _ => rfl, fun _ => rfl⟩

theorem RP.trans {lo hi : ℕ} {as bs cs : Vector α n} (h1 : RP lo hi as bs) (h2 : RP lo hi bs cs) :
    RP lo hi as cs := by
  obtain ⟨s, hs, hs'⟩ := h1
  obtain ⟨t, ht, ht'⟩ := h2
  refine ⟨t.trans s, fun i hi => ?_, fun i => ?_⟩
  · simp [ht i hi, hs i hi]
  · rw [ht' i, hs' (t i)]; rfl

theorem RP.mono {lo hi lo' hi' : ℕ} {as bs : Vector α n} (h : RP lo hi as bs) (h1 : lo' ≤ lo)
    (h2 : hi ≤ hi') : RP lo' hi' as bs := by
  obtain ⟨s, hs, hs'⟩ := h
  exact ⟨s, fun i hi => hs i (by omega), hs'⟩

theorem RP.swap {lo hi i j : ℕ} (as : Vector α n) (hi1 : lo ≤ i) (hi2 : i ≤ hi) (hj1 : lo ≤ j)
    (hj2 : j ≤ hi) (hn : i < n) (hn' : j < n) : RP lo hi as (as.swap i j hn hn') := by
  refine ⟨Equiv.swap ⟨i, hn⟩ ⟨j, hn'⟩, fun k hk => ?_, fun k => ?_⟩
  · apply Equiv.swap_apply_of_ne_of_ne <;> (intro h; have := congrArg Fin.val h; simp at this; omega)
  · rw [Vector.getElem_swap]
    by_cases h1 : k.val = i
    · have : k = ⟨i, hn⟩ := Fin.ext h1
      subst this; simp
    · by_cases h2 : k.val = j
      · have : k = ⟨j, hn'⟩ := Fin.ext h2
        subst this
        simp only [Equiv.swap_apply_right]
        split_ifs <;> simp_all
      · have e := Equiv.swap_apply_of_ne_of_ne (a := (⟨i, hn⟩ : Fin n)) (b := ⟨j, hn'⟩) (x := k)
          (by intro h; exact h1 (congrArg Fin.val h)) (by intro h; exact h2 (congrArg Fin.val h))
        simp [h1, h2, e]

theorem RP.outside {lo hi : ℕ} {as bs : Vector α n} (h : RP lo hi as bs) (i : ℕ) (hn : i < n)
    (hi : i < lo ∨ hi < i) : bs[i] = as[i] := by
  obtain ⟨s, hs, hs'⟩ := h
  have := hs' ⟨i, hn⟩
  simpa [hs ⟨i, hn⟩ hi] using this

/-- A property of all entries in `[lo, hi]` survives a permutation inside `[lo, hi]`. -/
theorem RP.all {lo hi : ℕ} {as bs : Vector α n} (h : RP lo hi as bs) (p : α → Prop)
    (hp : ∀ i (hn : i < n), lo ≤ i → i ≤ hi → p as[i]) :
    ∀ i (hn : i < n), lo ≤ i → i ≤ hi → p bs[i] := by
  obtain ⟨s, hs, hs'⟩ := h
  intro i hn h1 h2
  rw [hs' ⟨i, hn⟩]
  by_cases hc : (s ⟨i, hn⟩).val < lo ∨ hi < (s ⟨i, hn⟩).val
  · have := s.injective (hs _ hc)
    rw [this] at hc
    simp only at hc; omega
  · exact hp _ _ (by omega) (by omega)

theorem RP.perm {lo hi : ℕ} {as bs : Vector α n} (h : RP lo hi as bs) :
    bs.toList.Perm as.toList := by
  obtain ⟨s, -, hs'⟩ := h
  have e1 : bs.toList = List.ofFn (fun i : Fin n => bs[i.val]) := by
    apply List.ext_getElem <;> simp
  have e2 : as.toList = List.ofFn (fun i : Fin n => as[i.val]) := by
    apply List.ext_getElem <;> simp
  rw [e1, e2]
  have : (fun i : Fin n => bs[i.val]) = (fun i : Fin n => as[i.val]) ∘ s := funext hs'
  rw [this]
  exact Equiv.Perm.ofFn_comp_perm s _

/-- The post-condition of a partition step. -/
def PartOK (f : α → κ) (lo hi m : ℕ) (as bs : Vector α n) : Prop :=
  RP lo hi as bs ∧ ∃ hm : m < n, (∀ i (hn : i < n), lo ≤ i → i ≤ m → f bs[i] ≤ f bs[m]) ∧
    (∀ i (hn : i < n), m < i → i ≤ hi → f bs[m] ≤ f bs[i])

theorem loop_spec (f : α → κ) (lt : α → α → Bool) (hlt : ∀ x y, lt x y = decide (f x < f y))
    (lo hi : ℕ) (hhi : hi < n) (pivot : α) :
    ∀ (d : ℕ) (as : Vector α n) (i k : ℕ) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi), hi - k = d →
      as[hi] = pivot →
      (∀ j (hn : j < n), lo ≤ j → j < i → f as[j] < f pivot) →
      (∀ j (hn : j < n), i ≤ j → j < k → f pivot ≤ f as[j]) →
      let r := Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w
      PartOK f lo hi r.1.1 as r.2 ∧
        ((∃ j, ∃ hn : j < n, i ≤ j ∧ j < hi ∧ f pivot ≤ f as[j]) → r.1.1 < hi) := by
  intro d
  induction d with
  | zero =>
    intro as i k ilo ik w hd hp h1 h2
    have hk : k = hi := by omega
    subst hk
    unfold Array.qpartition.loop
    simp only [lt_irrefl, dite_false]
    refine ⟨⟨RP.swap as ilo ik (by omega) le_rfl _ _, by omega, ?_, ?_⟩, ?_⟩
    · intro j hn hj1 hj2
      simp only [Vector.getElem_swap]
      by_cases a1 : j = i
      · subst a1; simp [hp]
      · simp [a1, show ¬ i = j by omega, show ¬ j = k by omega, show ¬ k = j by omega, hp]
        exact (h1 j hn hj1 (by omega)).le
    · intro j hn hj1 hj2
      rw [Vector.getElem_swap, Vector.getElem_swap]
      have : ¬ i = j := by omega
      by_cases hj : k = j
      · subst hj; simp [this, show ¬ k = i by omega, hp]
        exact h2 i (by omega) le_rfl (by omega)
      · simp [this, hj, show ¬ j = i by omega, show ¬ j = k by omega, hp]
        exact h2 j hn (by omega) (by omega)
    · rintro ⟨j, hn, a, b, -⟩; show i < k; omega
  | succ d ih =>
    intro as i k ilo ik w hd hp h1 h2
    have hk : k < hi := by omega
    unfold Array.qpartition.loop
    simp only [hk, dite_true, hlt]
    by_cases hc : f as[k] < f pivot
    · simp only [hc, decide_true, if_true]
      have := ih (as.swap i k (by omega) (by omega)) (i+1) (k+1) (by omega) (by omega) (by omega) (by omega)
        (by rw [Vector.getElem_swap]; simp [show ¬ i = hi by omega, show ¬ k = hi by omega, show ¬ hi = i by omega, show ¬ hi = k by omega, hp])
        (by
          intro j hn a b
          rw [Vector.getElem_swap]
          by_cases e : j = i
          · subst e; simpa using hc
          · simp only [show ¬ i = j by omega, show ¬ k = j by omega, show ¬ j = i by omega, show ¬ j = k by omega, if_false]
            exact h1 j hn a (by omega))
        (by
          intro j hn a b
          rw [Vector.getElem_swap]
          by_cases e : j = k
          · subst e
            simp only [show ¬ i = j by omega, show ¬ j = i by omega, if_false, if_true]
            exact h2 i (by omega) le_rfl (by omega)
          · simp only [show ¬ i = j by omega, show ¬ k = j by omega, show ¬ j = i by omega, show ¬ j = k by omega, if_false]
            exact h2 j hn (by omega) (by omega))
      obtain ⟨⟨r1, r2⟩, r3⟩ := this
      refine ⟨⟨(RP.swap as ilo (by omega) (by omega) (by omega) _ _).trans r1, r2⟩, ?_⟩
      rintro ⟨j, hn, a, b, c⟩
      apply r3
      have hjk : j ≠ k := by rintro rfl; exact absurd hc (not_lt.mpr c)
      by_cases e : j = i
      · subst e
        refine ⟨k, by omega, by omega, hk, ?_⟩
        rw [Vector.getElem_swap]
        simpa [show ¬ j = k by omega, show ¬ k = j by omega] using c
      · refine ⟨j, hn, by omega, b, ?_⟩
        rw [Vector.getElem_swap]
        simpa [show ¬ i = j by omega, show ¬ k = j by omega, show ¬ j = i by omega, show ¬ j = k by omega] using c
    · simp only [hc, decide_false, Bool.false_eq_true, if_false]
      refine ih as i (k+1) ilo (by omega) (by omega) (by omega) hp h1 ?_
      intro j hn a b
      by_cases e : j = k
      · subst e; exact not_lt.mp hc
      · exact h2 j hn a (by omega)

theorem qpartition_spec (f : α → κ) (lt : α → α → Bool) (hlt : ∀ x y, lt x y = decide (f x < f y))
    (as : Vector α n) (lo hi : ℕ) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) (hlh : lo < hi) :
    let r := Array.qpartition as lt lo hi w hlo hhi
    PartOK f lo hi r.1.1 as r.2 ∧ r.1.1 < hi := by
  unfold Array.qpartition
  dsimp only
  set mid := (lo + hi) / 2 with hmid
  have m1 : lo ≤ mid := by omega
  have m2 : mid < hi := by omega
  have R (c : Prop) [Decidable c] (bs : Vector α n) (i j : ℕ) (hi' : i < n) (hj' : j < n)
      (a1 : lo ≤ i) (a2 : i ≤ hi) (a3 : lo ≤ j) (a4 : j ≤ hi) :
      RP lo hi bs (if c then bs.swap i j hi' hj' else bs) := by
    split_ifs
    · exact RP.swap bs a1 a2 a3 a4 _ _
    · exact RP.refl _ _ _
  generalize e1 : (if lt as[mid] as[lo] = true then as.swap lo mid else as) = as1
  have r1 : RP lo hi as as1 := e1 ▸ R _ as lo mid _ _ le_rfl (by omega) (by omega) (by omega)
  generalize e2 : (if lt as1[hi] as1[lo] = true then as1.swap lo hi else as1) = as2
  have r2 : RP lo hi as1 as2 := e2 ▸ R _ as1 lo hi _ _ le_rfl (by omega) (by omega) (by omega)
  generalize e3 : (if lt as2[mid] as2[hi] = true then as2.swap mid hi else as2) = as3
  have r3 : RP lo hi as2 as3 := e3 ▸ R _ as2 mid hi _ _ (by omega) (by omega) (by omega) (by omega)
  have key : f as3[hi] ≤ f as3[mid] := by
    subst e3
    by_cases hc : f as2[mid] < f as2[hi]
    · simp only [hlt, hc, decide_true, if_true, Vector.getElem_swap]
      simpa [show ¬ mid = hi by omega, show ¬ hi = mid by omega] using hc.le
    · simpa only [hlt, hc, decide_false, Bool.false_eq_true, if_false] using not_lt.mp hc
  have := loop_spec f lt hlt lo hi hhi as3[hi] _ as3 lo lo le_rfl le_rfl w rfl rfl
    (by intro j _ a b; omega) (by intro j _ a b; omega)
  obtain ⟨⟨q1, q2⟩, q3⟩ := this
  exact ⟨⟨(r1.trans (r2.trans r3)).trans q1, q2⟩, q3 ⟨mid, by omega, m1, m2, key⟩⟩

theorem combine (f : α → κ) {as bs cs ds : Vector α n} {lo hi m : ℕ} (h1m : lo ≤ m) (hm : m < hi)
    (hmn : m < n) (p1 : RP lo hi as bs)
    (p2 : ∀ i (hn : i < n), lo ≤ i → i ≤ m → f bs[i] ≤ f bs[m])
    (p3 : ∀ i (hn : i < n), m < i → i ≤ hi → f bs[m] ≤ f bs[i])
    (I1 : RP lo m bs cs ∧
      ∀ i j (hi' : i < n) (hj : j < n), lo ≤ i → i ≤ j → j ≤ m → f cs[i] ≤ f cs[j])
    (I2 : RP (m+1) hi cs ds ∧
      ∀ i j (hi' : i < n) (hj : j < n), m+1 ≤ i → i ≤ j → j ≤ hi → f ds[i] ≤ f ds[j]) :
    RP lo hi as ds ∧
      ∀ i j (hi' : i < n) (hj : j < n), lo ≤ i → i ≤ j → j ≤ hi → f ds[i] ≤ f ds[j] := by
  obtain ⟨a1, a2⟩ := I1
  obtain ⟨b1, b2⟩ := I2
  refine ⟨p1.trans ((a1.mono le_rfl hm.le).trans (b1.mono (by omega) le_rfl)), ?_⟩
  have L := a1.all (fun x => f x ≤ f bs[m]) (fun i hn h1 h2 => p2 i hn h1 h2)
  have U := b1.all (fun x => f bs[m] ≤ f x) (fun i hn h1 h2 => by
    rw [a1.outside i hn (by omega)]; exact p3 i hn (by omega) h2)
  intro i j hi' hj h1 h2 h3
  by_cases hj' : j ≤ m
  · rw [b1.outside i hi' (by omega), b1.outside j hj (by omega)]
    exact a2 i j hi' hj h1 h2 hj'
  · by_cases hi'' : i ≤ m
    · rw [b1.outside i hi' (by omega)]
      exact (L i hi' h1 hi'').trans (U j hj (by omega) h3)
    · exact b2 i j hi' hj (by omega) h2 h3

theorem sort_spec (f : α → κ) (lt : α → α → Bool) (hlt : ∀ x y, lt x y = decide (f x < f y)) :
    ∀ (d : ℕ) (as : Vector α n) (lo hi : ℕ) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n),
      hi - lo ≤ d →
      let bs := Array.qsort.sort lt as lo hi w hlo hhi
      RP lo hi as bs ∧
        ∀ i j (hi' : i < n) (hj : j < n), lo ≤ i → i ≤ j → j ≤ hi → f bs[i] ≤ f bs[j] := by
  intro d
  induction d with
  | zero =>
    intro as lo hi w hlo hhi hd
    unfold Array.qsort.sort
    simp only [show ¬ lo < hi by omega, dite_false]
    refine ⟨RP.refl _ _ _, fun i j _ _ a b c => ?_⟩
    have : i = j := by omega
    subst this; exact le_rfl
  | succ d ih =>
    intro as lo hi w hlo hhi hd
    by_cases hlh : lo < hi
    swap
    · exact ih as lo hi w hlo hhi (by omega)
    unfold Array.qsort.sort
    simp only [hlh, dite_true]
    have P := qpartition_spec f lt hlt as lo hi w hlo hhi hlh
    dsimp only at P
    generalize Array.qpartition as lt lo hi w hlo hhi = r at P
    obtain ⟨⟨m, hm⟩, bs⟩ := r
    dsimp only at P ⊢
    obtain ⟨⟨p1, hmn, p2, p3⟩, p4⟩ := P
    simp only [show ¬ m ≥ hi by omega, dite_false]
    have I1 := ih bs lo m hm.1 hlo hmn (by omega)
    dsimp only at I1
    have I2 := ih (Array.qsort.sort lt bs lo m hm.1 hlo hmn) (m+1) hi (by omega) (by omega) hhi (by omega)
    dsimp only at I2
    exact combine f hm.1 p4 hmn p1 p2 p3 I1 I2

theorem qsort_spec (f : α → κ) (lt : α → α → Bool) (hlt : ∀ x y, lt x y = decide (f x < f y))
    (a : Array α) : (a.qsort lt).toList.Perm a.toList ∧
      (a.qsort lt).toList.Pairwise (fun x y => f x ≤ f y) := by
  unfold Array.qsort
  by_cases h : a.size = 0
  · have : a = #[] := Array.eq_empty_of_size_eq_zero h
    subst this; simp
  · simp only [h, dite_false]
    have S := sort_spec f lt hlt (a.size - 1) a.toVector (min 0 (a.size - 1))
      (max (min 0 (a.size - 1)) (min (a.size - 1) (a.size - 1))) (by omega) (by omega) (by omega) (by omega)
    dsimp only at S
    generalize Array.qsort.sort lt a.toVector _ _ _ _ _ = bs at S
    obtain ⟨s1, s2⟩ := S
    refine ⟨by simpa using s1.perm, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp at hi hj
    simpa using s2 i j hi hj (by omega) hij.le (by omega)

/-- `qsort` for a comparison induced by a key into a linear order returns a permutation. -/
theorem qsort_perm_key (f : α → κ) (lt : α → α → Bool) (hlt : ∀ x y, lt x y = decide (f x < f y))
    (a : Array α) : (a.qsort lt).toList.Perm a.toList := (qsort_spec f lt hlt a).1

/-- `qsort` for a comparison induced by a key into a linear order returns a sorted array. -/
theorem qsort_sorted_key (f : α → κ) (lt : α → α → Bool)
    (hlt : ∀ x y, lt x y = decide (f x < f y)) (a : Array α) :
    (a.qsort lt).toList.Pairwise (fun x y => f x ≤ f y) := (qsort_spec f lt hlt a).2

/-- Sortedness, phrased with the comparison itself. -/
theorem qsort_sorted_lt (f : α → κ) (lt : α → α → Bool)
    (hlt : ∀ x y, lt x y = decide (f x < f y)) (a : Array α) :
    (a.qsort lt).toList.Pairwise (fun x y => ¬ lt y x) :=
  (qsort_sorted_key f lt hlt a).imp fun h => by simpa [hlt] using h

/-- Special case: integers with `(· < ·)`. -/
theorem qsort_int_perm (a : Array Int) : (a.qsort (· < ·)).toList.Perm a.toList :=
  qsort_perm_key id _ (fun _ _ => rfl) a

/-- Special case: integers with `(· < ·)`. -/
theorem qsort_int_sorted (a : Array Int) :
    (a.qsort (· < ·)).toList.Pairwise (fun x y => x ≤ y) :=
  qsort_sorted_key id _ (fun _ _ => rfl) a

end UL.Proof_clm_v5.Sort
