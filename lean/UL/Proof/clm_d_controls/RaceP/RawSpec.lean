import UL.Proof.clm_d_controls.RaceP.RawDefs

set_option autoImplicit false

namespace UL.Proof_clm_d_controls.RaceP

open UL UL.ClmDControls

/-! ### Generic list helpers -/

private lemma map_getD_eq {α β : Type*} (l : List α) (f : α → β) (k : ℕ)
    (hk : k < l.length) (dα : α) (dβ : β) :
    (l.map f).getD k dβ = f (l.getD k dα) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
    Option.map_some, Option.getD_some]

private lemma range_map_getD {α : Type*} (l : List α) (d : α) :
    (List.range l.length).map (fun k => l.getD k d) = l := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp [List.getD_eq_getElem?_getD, h2]

private lemma range_map_eq_finRange_map {α : Type*} (m : ℕ) (f : ℕ → α) (g : Fin m → α)
    (hfg : ∀ k : Fin m, f k.1 = g k) :
    (List.range m).map f = (List.finRange m).map g := by
  apply List.ext_getElem
  · simp
  · intro k h1 _
    have hk : k < m := by simpa using h1
    simpa using hfg ⟨k, hk⟩

private lemma range_map_sum_eq_fin_sum (m : ℕ) (f : ℕ → ℚ) :
    ((List.range m).map f).sum = ∑ idx : Fin m, f idx.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

private lemma finRange_map_getD {α : Type*} (m : ℕ) (f : Fin m → α) (k : Fin m) (d : α) :
    ((List.finRange m).map f).getD k.1 d = f k := by
  simp [List.getD_eq_getElem?_getD]

private lemma flatMap_const_len_getD {α β : Type*} (l : List α) (f : α → List β) (m : ℕ)
    (hf : ∀ x ∈ l, (f x).length = m) (pos : ℕ) (hpos : pos < l.length)
    (k : ℕ) (hk : k < m) (d : β) :
    (l.flatMap f).getD (pos * m + k) d = (f l[pos]).getD k d := by
  induction l generalizing pos with
  | nil => simp at hpos
  | cons a t ih =>
    have ha : (f a).length = m := hf a (by simp)
    have ht : ∀ x ∈ t, (f x).length = m := fun x hx => hf x (by simp [hx])
    cases pos with
    | zero =>
      simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero,
        List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    | succ p =>
      have hp : p < t.length := by simpa using hpos
      have hge : (f a).length ≤ (p + 1) * m + k := by
        rw [ha, Nat.add_mul, Nat.one_mul]
        omega
      have hidx : (p + 1) * m + k - (f a).length = p * m + k := by
        rw [ha, Nat.add_mul, Nat.one_mul]
        omega
      have hrec := ih ht p hp
      simp only [List.flatMap_cons, List.getElem_cons_succ, List.getD_eq_getElem?_getD] at hrec ⊢
      rw [List.getElem?_append_right hge, hidx]
      exact hrec

private lemma findSome?_of_mem {γ δ : Type*} (xs : List γ) (f : γ → Option δ)
    (hex : ∃ x ∈ xs, (f x).isSome) :
    ∃ y, xs.findSome? f = some y ∧ ∃ x ∈ xs, f x = some y := by
  induction xs with
  | nil =>
    rcases hex with ⟨x, hx, _⟩
    cases hx
  | cons a t ih =>
    simp only [List.findSome?_cons]
    cases hfa : f a with
    | some y =>
      exact ⟨y, rfl, a, by simp, hfa⟩
    | none =>
      have hex' : ∃ x ∈ t, (f x).isSome := by
        rcases hex with ⟨x, hx, hs⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · simp [hfa] at hs
        · exact ⟨x, hxt, hs⟩
      rcases ih hex' with ⟨y, hy, x, hxt, hfx⟩
      exact ⟨y, hy, x, by simp [hxt], hfx⟩

private lemma mem_zip_map_range_iff {α β : Type*} (l : List α) (sig : α → β) (s : β) (idx : ℕ) :
    (s, idx) ∈ (l.map sig).zip (List.range l.length) ↔
      ∃ h : idx < l.length, sig l[idx] = s := by
  constructor
  · intro hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hkeq⟩
    have hkl : k < l.length := by simpa using hk
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range, Prod.mk.injEq] at hkeq
    rcases hkeq with ⟨hs, rfl⟩
    exact ⟨hkl, hs⟩
  · rintro ⟨h, rfl⟩
    refine List.mem_iff_getElem.mpr ⟨idx, by simp [h], ?_⟩
    simp [List.getElem_zip]

private lemma lookup_zip_spec {α β : Type*} (l : List α) (sig : α → β)
    (hsig : Function.Injective sig) (eqb : β → β → Bool)
    (heqb : ∀ x y, eqb x y = true ↔ x = y) (a : α) (ha : a ∈ l) :
    ∃ h : (((l.map sig).zip (List.range l.length)).findSome? fun e =>
        if eqb e.1 (sig a) then some e.2 else none).getD 0 < l.length,
      l[(((l.map sig).zip (List.range l.length)).findSome? fun e =>
        if eqb e.1 (sig a) then some e.2 else none).getD 0] = a := by
  rcases List.mem_iff_getElem.mp ha with ⟨i, hi, hia⟩
  have hmem : (sig a, i) ∈ (l.map sig).zip (List.range l.length) :=
    (mem_zip_map_range_iff l sig (sig a) i).mpr ⟨hi, by rw [hia]⟩
  have hex : ∃ e ∈ (l.map sig).zip (List.range l.length),
      (if eqb e.1 (sig a) then some e.2 else none).isSome := by
    refine ⟨(sig a, i), hmem, ?_⟩
    simp [(heqb (sig a) (sig a)).mpr rfl]
  rcases findSome?_of_mem _ _ hex with ⟨y, hy, ⟨s, idx⟩, hsmem, hfeq⟩
  by_cases hcond : eqb s (sig a) = true
  · simp only [hcond, ↓reduceIte, Option.some.injEq] at hfeq
    subst hfeq
    have hs_eq : s = sig a := (heqb s (sig a)).mp hcond
    rcases (mem_zip_map_range_iff l sig s idx).mp hsmem with ⟨hidx, hsig_eq⟩
    simp only [hy, Option.getD_some]
    exact ⟨hidx, hsig (hsig_eq.trans hs_eq)⟩
  · simp [hcond] at hfeq

/-! ### Permanent-order enumeration and signature lookup -/

private lemma permanentOrder_eq {V : Type*} [Fintype V] {π1 π2 : PermanentOrder V}
    (hr : π1.rank = π2.rank) (hk : π1.keyClass = π2.keyClass) : π1 = π2 := by
  cases π1
  cases π2
  dsimp at hr hk
  subst hr
  subst hk
  rfl

private lemma triples3_complete (r0 r1 r2 : Fin 3)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2) :
    (r0, r1, r2) ∈ allTriples3 := by
  fin_cases r0 <;> fin_cases r1 <;> fin_cases r2 <;>
    first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12 | decide

private lemma mem_allPermanentOrders1 (π : PermanentOrder (Option Unit)) :
    π ∈ allPermanentOrders1 := by
  let noneFirst : Bool := decide (π.rank none < π.rank (some ()))
  let c0 : KeyClass := π.keyClass none
  let c1 : KeyClass := π.keyClass (some ())
  have hne : π.rank none ≠ π.rank (some ()) := fun h => by
    have := π.rank.injective h
    cases this
  have hc : if noneFirst then c0 ≤ c1 else c1 ≤ c0 := by
    by_cases hlt : π.rank none < π.rank (some ())
    · simp only [noneFirst, decide_eq_true_eq, hlt, ↓reduceIte]
      exact π.mono hlt
    · have hgt : π.rank (some ()) < π.rank none := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      simp only [noneFirst, decide_eq_true_eq, hlt, ↓reduceIte]
      exact π.mono hgt
  have hkc : (mkOrder1 noneFirst c0 c1 hc).keyClass = π.keyClass := by
    funext u
    rcases u with _ | ⟨⟩ <;> rfl
  have hrk : (mkOrder1 noneFirst c0 c1 hc).rank = π.rank := by
    apply Equiv.ext
    intro u
    apply Fin.ext
    have hcard : Fintype.card (Option Unit) = 2 := by simp
    have h0lt : (π.rank none).1 < 2 := hcard ▸ (π.rank none).2
    have h1lt : (π.rank (some ())).1 < 2 := hcard ▸ (π.rank (some ())).2
    have h01ne : (π.rank none).1 ≠ (π.rank (some ())).1 := fun h => hne (Fin.ext h)
    by_cases hlt : π.rank none < π.rank (some ())
    · have hnf : noneFirst = true := decide_eq_true hlt
      have hltv : (π.rank none).1 < (π.rank (some ())).1 := hlt
      have hval0 : (π.rank none).1 = 0 := by omega
      have hval1 : (π.rank (some ())).1 = 1 := by omega
      dsimp [mkOrder1]
      rw [if_pos hnf]
      rcases u with _ | ⟨⟩ <;> simp [hval0, hval1]
    · have hnf : noneFirst = false := decide_eq_false hlt
      have hgtv : (π.rank (some ())).1 < (π.rank none).1 :=
        lt_of_le_of_ne (not_lt.mp hlt) h01ne.symm
      have hval0 : (π.rank none).1 = 1 := by omega
      have hval1 : (π.rank (some ())).1 = 0 := by omega
      dsimp [mkOrder1]
      rw [if_neg (by simp [hnf])]
      rcases u with _ | ⟨⟩ <;> simp [hval0, hval1]
  have hmk : mkOrder1 noneFirst c0 c1 hc = π := permanentOrder_eq hrk hkc
  rw [← hmk]
  simp only [allPermanentOrders1, List.mem_flatMap, List.mem_filterMap]
  refine ⟨noneFirst, by cases noneFirst <;> simp, c0, List.mem_finRange c0, c1,
    List.mem_finRange c1, ?_⟩
  simp [hc]

private lemma mem_allPermanentOrders2 (π : PermanentOrder (Option (Fin 2))) :
    π ∈ allPermanentOrders2 := by
  let cast3 : Fin (Fintype.card (Option (Fin 2))) ≃ Fin 3 := finCongr (by simp)
  let r0 : Fin 3 := cast3 (π.rank none)
  let r1 : Fin 3 := cast3 (π.rank (some 0))
  let r2 : Fin 3 := cast3 (π.rank (some 1))
  let t : Fin 3 × Fin 3 × Fin 3 := (r0, r1, r2)
  have h01 : r0 ≠ r1 := fun h => by
    have := π.rank.injective (cast3.injective h)
    cases this
  have h02 : r0 ≠ r2 := fun h => by
    have := π.rank.injective (cast3.injective h)
    cases this
  have h12 : r1 ≠ r2 := fun h => by
    have := π.rank.injective (cast3.injective h)
    cases (Option.some.inj this)
  have ht : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := ⟨h01, h02, h12⟩
  have htmem : t ∈ allTriples3 := triples3_complete r0 r1 r2 h01 h02 h12
  let c0 : KeyClass := π.keyClass none
  let c1 : KeyClass := π.keyClass (some 0)
  let c2 : KeyClass := π.keyClass (some 1)
  have hr_lt : ∀ {u v : Option (Fin 2)}, cast3 (π.rank u) < cast3 (π.rank v) →
      π.rank u < π.rank v := by
    intro u v h
    simpa [cast3] using h
  have hc : (t.1 < t.2.1 → c0 ≤ c1) ∧ (t.1 < t.2.2 → c0 ≤ c2) ∧
      (t.2.1 < t.1 → c1 ≤ c0) ∧ (t.2.1 < t.2.2 → c1 ≤ c2) ∧
      (t.2.2 < t.1 → c2 ≤ c0) ∧ (t.2.2 < t.2.1 → c2 ≤ c1) :=
    ⟨fun h => π.mono (hr_lt h), fun h => π.mono (hr_lt h),
     fun h => π.mono (hr_lt h), fun h => π.mono (hr_lt h),
     fun h => π.mono (hr_lt h), fun h => π.mono (hr_lt h)⟩
  have hkc : (mkOrder2 t ht c0 c1 c2 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
      hc.2.2.2.2.2).keyClass = π.keyClass := by
    funext u
    rcases u with _ | k
    · rfl
    · fin_cases k <;> rfl
  have hrk : (mkOrder2 t ht c0 c1 c2 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
      hc.2.2.2.2.2).rank = π.rank := by
    apply Equiv.ext
    intro u
    apply Fin.ext
    dsimp [mkOrder2, t, r0, r1, r2, cast3]
    rcases u with _ | k
    · simp
    · fin_cases k <;> simp
  have hmk : mkOrder2 t ht c0 c1 c2 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
      hc.2.2.2.2.2 = π := permanentOrder_eq hrk hkc
  rw [← hmk]
  simp only [allPermanentOrders2, List.mem_flatMap]
  refine ⟨t, htmem, ?_⟩
  rw [dif_pos ht]
  simp only [List.mem_flatMap, List.mem_filterMap]
  refine ⟨c0, List.mem_finRange c0, c1, List.mem_finRange c1, c2, List.mem_finRange c2, ?_⟩
  rw [dif_pos hc]

private lemma sig1Of_inj : Function.Injective sig1Of := by
  intro π1 π2 h
  simp only [sig1Of, Prod.mk.injEq] at h
  rcases h with ⟨hdec, hc0, hc1⟩
  refine permanentOrder_eq ?_ ?_
  · apply Equiv.ext
    intro u
    apply Fin.ext
    have hcard : Fintype.card (Option Unit) = 2 := by simp
    have h10 : (π1.rank none).1 < 2 := hcard ▸ (π1.rank none).2
    have h11 : (π1.rank (some ())).1 < 2 := hcard ▸ (π1.rank (some ())).2
    have h20 : (π2.rank none).1 < 2 := hcard ▸ (π2.rank none).2
    have h21 : (π2.rank (some ())).1 < 2 := hcard ▸ (π2.rank (some ())).2
    have hne1 : (π1.rank none).1 ≠ (π1.rank (some ())).1 := fun he => by
      have := π1.rank.injective (Fin.ext he)
      cases this
    have hne2 : (π2.rank none).1 ≠ (π2.rank (some ())).1 := fun he => by
      have := π2.rank.injective (Fin.ext he)
      cases this
    have hiff : (π1.rank none).1 < (π1.rank (some ())).1 ↔
        (π2.rank none).1 < (π2.rank (some ())).1 := by
      have h1 : (decide (π1.rank none < π1.rank (some ())) = true) ↔
          (decide (π2.rank none < π2.rank (some ())) = true) := by rw [hdec]
      simpa only [decide_eq_true_eq, Fin.lt_def] using h1
    by_cases hlt : (π1.rank none).1 < (π1.rank (some ())).1
    · have hlt2 := hiff.mp hlt
      have heq0 : (π1.rank none).1 = (π2.rank none).1 := by omega
      have heq1 : (π1.rank (some ())).1 = (π2.rank (some ())).1 := by omega
      cases u with
      | none => exact heq0
      | some x => cases x; exact heq1
    · have hlt2 : ¬ (π2.rank none).1 < (π2.rank (some ())).1 := fun h => hlt (hiff.mpr h)
      have heq0 : (π1.rank none).1 = (π2.rank none).1 := by omega
      have heq1 : (π1.rank (some ())).1 = (π2.rank (some ())).1 := by omega
      cases u with
      | none => exact heq0
      | some x => cases x; exact heq1
  · funext u
    rcases u with _ | ⟨⟩
    · exact Fin.ext hc0
    · exact Fin.ext hc1

private lemma sig2Of_inj : Function.Injective sig2Of := by
  intro π1 π2 h
  simp only [sig2Of, Prod.mk.injEq] at h
  rcases h with ⟨⟨hr0, hr1, hr2⟩, ⟨hc0, hc1, hc2⟩⟩
  refine permanentOrder_eq ?_ ?_
  · apply Equiv.ext
    intro u
    apply Fin.ext
    rcases u with _ | k
    · exact hr0
    · fin_cases k
      · exact hr1
      · exact hr2
  · funext u
    rcases u with _ | k
    · exact Fin.ext hc0
    · fin_cases k
      · exact Fin.ext hc1
      · exact Fin.ext hc2

private lemma lookupSig1_spec (π1 : PermanentOrder (Option Unit)) :
    ∃ h : lookupSig1 (sig1Of π1) < allPermanentOrders1.length,
      allPermanentOrders1[lookupSig1 (sig1Of π1)] = π1 := by
  unfold lookupSig1 sig1Table
  refine lookup_zip_spec allPermanentOrders1 sig1Of sig1Of_inj
    (fun x y => x.1 == y.1 && x.2.1 == y.2.1 && x.2.2 == y.2.2) ?_
    π1 (mem_allPermanentOrders1 π1)
  rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  simp [and_assoc]

private lemma lookupSig2_spec (π2 : PermanentOrder (Option (Fin 2))) :
    ∃ h : lookupSig2 (sig2Of π2) < allPermanentOrders2.length,
      allPermanentOrders2[lookupSig2 (sig2Of π2)] = π2 := by
  unfold lookupSig2 sig2Table
  refine lookup_zip_spec allPermanentOrders2 sig2Of sig2Of_inj
    (fun x y => x.1.1 == y.1.1 && x.1.2.1 == y.1.2.1 && x.1.2.2 == y.1.2.2 &&
      x.2.1 == y.2.1 && x.2.2.1 == y.2.2.1 && x.2.2.2 == y.2.2.2) ?_
    π2 (mem_allPermanentOrders2 π2)
  rintro ⟨⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩⟩ ⟨⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩⟩
  simp [and_assoc]

private lemma sig1Of_restrictOrder1 {n : ℕ} (π : PermanentOrder (Option (Fin n)))
    (i j : Option (Fin n)) (hij : j ≠ i) :
    sig1Of (restrictOrder1 π i j hij) =
      (decide ((π.rank i).1 < (π.rank j).1), (π.keyClass i).1, (π.keyClass j).1) := by
  unfold sig1Of restrictOrder1 mkOrder1
  dsimp
  by_cases hlt : π.rank i < π.rank j
  · have hlt' : (π.rank i).1 < (π.rank j).1 := hlt
    simp [hlt, hlt']
  · have hlt' : ¬ (π.rank i).1 < (π.rank j).1 := hlt
    simp [hlt, hlt']

private lemma mkOrder2_rank_val (t : Fin 3 × Fin 3 × Fin 3)
    (ht : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (c0 c1 c2 : KeyClass)
    (hc01 : t.1 < t.2.1 → c0 ≤ c1) (hc02 : t.1 < t.2.2 → c0 ≤ c2)
    (hc10 : t.2.1 < t.1 → c1 ≤ c0) (hc12 : t.2.1 < t.2.2 → c1 ≤ c2)
    (hc20 : t.2.2 < t.1 → c2 ≤ c0) (hc21 : t.2.2 < t.2.1 → c2 ≤ c1)
    (u : Option (Fin 2)) :
    ((mkOrder2 t ht c0 c1 c2 hc01 hc02 hc10 hc12 hc20 hc21).rank u).1 =
      match u with
      | none => t.1.1
      | some k => if k.1 = 0 then t.2.1.1 else t.2.2.1 := by
  rcases t with ⟨r0, r1, r2⟩
  dsimp [mkOrder2]
  rcases u with _ | k
  · simp
  · fin_cases k <;> simp

private lemma sig2Of_restrictOrder2 {n : ℕ} (π : PermanentOrder (Option (Fin n)))
    (i j1 j2 : Option (Fin n)) (h1 : j1 ≠ i) (h2 : j2 ≠ i) (h12 : j1 ≠ j2) :
    sig2Of (restrictOrder2 π i j1 j2 h1 h2 h12) =
      sig2FromOrd ((π.rank i).1, (π.keyClass i).1)
        ((π.rank j1).1, (π.keyClass j1).1)
        ((π.rank j2).1, (π.keyClass j2).1) := by
  unfold sig2Of restrictOrder2
  dsimp only
  simp only [mkOrder2_rank_val]
  simp [mkOrder2, sig2FromOrd, countPred3]

/-! ### Vertex indexing, rival lists, and ordered rival pairs -/

private lemma allVertices_length (n : ℕ) : (allVertices n).length = n + 1 := by
  simp [allVertices]

private lemma mem_allVertices {n : ℕ} (v : Option (Fin n)) : v ∈ allVertices n := by
  cases v <;> simp [allVertices]

private lemma allVertices_nodup (n : ℕ) : (allVertices n).Nodup := by
  simp only [allVertices, List.nodup_cons, List.mem_map, not_exists, not_and]
  refine ⟨?_, (List.nodup_finRange n).map (fun _ _ h => Option.some.inj h)⟩
  intro _ _ h
  cases h

private lemma vertexIdx_lt {n : ℕ} (v : Option (Fin n)) : vertexIdx v < n + 1 := by
  cases v <;> simp [vertexIdx]

private lemma allVertices_getD_vertexIdx {n : ℕ} (v : Option (Fin n)) :
    (allVertices n).getD (vertexIdx v) none = v := by
  cases v with
  | none => rfl
  | some k =>
    simp [allVertices, vertexIdx, List.getD_eq_getElem?_getD, k.2]

private lemma vertexIdx_allVertices_getD {n : ℕ} (k : ℕ) (hk : k < n + 1) :
    vertexIdx ((allVertices n).getD k none) = k := by
  cases k with
  | zero => rfl
  | succ m =>
    have hm : m < n := by omega
    simp [allVertices, vertexIdx, List.getD_eq_getElem?_getD, hm]

private lemma allVertices_getD_eq_iff {n : ℕ} {k : ℕ} (hk : k < n + 1) (v : Option (Fin n)) :
    (allVertices n).getD k none = v ↔ k = vertexIdx v := by
  constructor
  · intro h
    rw [← h, vertexIdx_allVertices_getD k hk]
  · rintro rfl
    exact allVertices_getD_vertexIdx v

private lemma allVertices_map_getD {n : ℕ} {β : Type*} (f : Option (Fin n) → β)
    (k : ℕ) (hk : k < n + 1) (d : β) :
    ((allVertices n).map f).getD k d = f ((allVertices n).getD k none) :=
  map_getD_eq (allVertices n) f k (by simpa [allVertices_length] using hk) none d

private lemma allVertices_map_getD_vertexIdx {n : ℕ} {β : Type*} (f : Option (Fin n) → β)
    (v : Option (Fin n)) (d : β) :
    ((allVertices n).map f).getD (vertexIdx v) d = f v := by
  rw [allVertices_map_getD f _ (vertexIdx_lt v) d, allVertices_getD_vertexIdx]

private lemma range_map_allVertices_getD (n : ℕ) :
    (List.range (n + 1)).map (fun k => (allVertices n).getD k none) = allVertices n := by
  simpa [allVertices_length] using range_map_getD (allVertices n) none

private lemma mem_rivalIdxsRaw_lt {len iIdx k : ℕ} (hk : k ∈ rivalIdxsRaw len iIdx) :
    k < len ∧ k ≠ iIdx := by
  simpa [rivalIdxsRaw] using hk

private lemma rivalIdxsRaw_map_getD (n : ℕ) (i : Option (Fin n)) :
    (rivalIdxsRaw (n + 1) (vertexIdx i)).map (fun k => (allVertices n).getD k none) =
      rivalVertices n i := by
  unfold rivalIdxsRaw rivalVertices
  conv_rhs => rw [← range_map_allVertices_getD n]
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro k hk
  have hlt : k < n + 1 := List.mem_range.mp hk
  change (!(k == vertexIdx i)) = decide ((allVertices n).getD k none ≠ i)
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, ne_eq, allVertices_getD_eq_iff hlt i]
  simp

private lemma offDiagPairsRaw_map_getD {α : Type*} [DecidableEq α] (l : List α)
    (hl : l.Nodup) (d : α) :
    (offDiagPairsRaw l.length).map (fun ab => (l.getD ab.1 d, l.getD ab.2 d)) =
      l.flatMap fun x => (l.filter fun y => decide (x ≠ y)).map fun y => (x, y) := by
  have hrl : (List.range l.length).map (fun k => l.getD k d) = l := range_map_getD l d
  have hrhs :
      l.flatMap (fun x => (l.filter fun y => decide (x ≠ y)).map fun y => (x, y)) =
        ((List.range l.length).map fun k => l.getD k d).flatMap (fun x =>
          (((List.range l.length).map fun k => l.getD k d).filter fun y =>
            decide (x ≠ y)).map fun y => (x, y)) := by
    rw [hrl]
  rw [hrhs, List.flatMap_map]
  unfold offDiagPairsRaw
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro a ha
  have halt : a < l.length := List.mem_range.mp ha
  simp only [List.filter_map, List.map_map]
  congr 1
  apply List.filter_congr
  intro b hb
  have hblt : b < l.length := List.mem_range.mp hb
  have hinj : l.getD a d = l.getD b d ↔ a = b := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem halt,
      List.getElem?_eq_getElem hblt, Option.getD_some]
    exact hl.getElem_inj_iff
  change (!(a == b)) = decide (l.getD a d ≠ l.getD b d)
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, ne_eq, hinj]
  simp

private lemma filter_flatMap_eq {α β : Type*} (l : List α) (p : α → Bool) (f : α → List β) :
    (l.filter p).flatMap f = l.flatMap fun x => if p x then f x else [] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, List.flatMap_cons]
    cases p a <;> simp [ih]

private lemma filter_filter_map_eq_filterMap {α : Type*} [DecidableEq α]
    (l : List α) (i j1 : α) :
    (if decide (j1 ≠ i) then
      ((l.filter fun j2 => decide (j2 ≠ i)).filter fun j2 => decide (j1 ≠ j2)).map
        (fun j2 => (j1, j2))
     else []) =
    l.filterMap fun j2 => if j1 ≠ i ∧ j2 ≠ i ∧ j1 ≠ j2 then some (j1, j2) else none := by
  by_cases h1 : j1 = i
  · subst h1
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, false_and]
    induction l with
    | nil => rfl
    | cons a t ih => simp [ih]
  · simp only [ne_eq, h1, not_false_eq_true, decide_true, ↓reduceIte, true_and]
    induction l with
    | nil => rfl
    | cons a t ih =>
      by_cases h2 : a = i
      · simpa [h2] using ih
      · by_cases h12 : j1 = a
        · subst h12
          simpa [h2] using ih
        · simpa [h2, h12] using ih

private lemma orderedRivalPairs_eq_rivalVertices (n : ℕ) (i : Option (Fin n)) :
    orderedRivalPairs n i =
      (rivalVertices n i).flatMap fun j1 =>
        ((rivalVertices n i).filter fun j2 => decide (j1 ≠ j2)).map fun j2 => (j1, j2) := by
  unfold orderedRivalPairs rivalVertices
  rw [filter_flatMap_eq]
  apply List.flatMap_congr
  intro j1 _
  exact (filter_filter_map_eq_filterMap (allVertices n) i j1).symm

private lemma orderedRivalPairIdxsRaw_map_getD (n : ℕ) (i : Option (Fin n)) :
    (orderedRivalPairIdxsRaw (n + 1) (vertexIdx i)).map
      (fun p => ((allVertices n).getD p.1 none, (allVertices n).getD p.2 none)) =
      orderedRivalPairs n i := by
  set rvs := rivalIdxsRaw (n + 1) (vertexIdx i)
  set g : ℕ → Option (Fin n) := fun k => (allVertices n).getD k none
  have hmap : rvs.map g = rivalVertices n i := rivalIdxsRaw_map_getD n i
  have hlen : rvs.length = (rivalVertices n i).length := by
    simpa using congrArg List.length hmap
  have hnd : (rivalVertices n i).Nodup := (allVertices_nodup n).filter _
  rw [orderedRivalPairs_eq_rivalVertices, ← offDiagPairsRaw_map_getD (rivalVertices n i) hnd none]
  unfold orderedRivalPairIdxsRaw
  change ((offDiagPairsRaw rvs.length).map fun ab => (rvs.getD ab.1 0, rvs.getD ab.2 0)).map
      (fun p => (g p.1, g p.2)) = _
  rw [List.map_map, ← hlen]
  apply List.map_congr_left
  intro ab hab
  have hab_lt : ab.1 < rvs.length ∧ ab.2 < rvs.length := by
    simp only [offDiagPairsRaw, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter] at hab
    rcases hab with ⟨a, ha, b, ⟨hb, _⟩, rfl⟩
    exact ⟨ha, hb⟩
  simp only [Function.comp_apply, ← hmap]
  exact Prod.ext (map_getD_eq rvs g ab.1 hab_lt.1 0 none).symm
    (map_getD_eq rvs g ab.2 hab_lt.2 0 none).symm

private lemma mem_orderedRivalPairIdxsRaw_lt {len iIdx : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ orderedRivalPairIdxsRaw len iIdx) : p.1 < len ∧ p.2 < len := by
  simp only [orderedRivalPairIdxsRaw, offDiagPairsRaw, List.mem_map, List.mem_flatMap,
    List.mem_range, List.mem_filter] at hp
  rcases hp with ⟨ab, ⟨a, ha, b, ⟨hb, _⟩, rfl⟩, rfl⟩
  have h1 : (rivalIdxsRaw len iIdx).getD a 0 ∈ rivalIdxsRaw len iIdx := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
    exact List.getElem_mem ha
  have h2 : (rivalIdxsRaw len iIdx).getD b 0 ∈ rivalIdxsRaw len iIdx := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
    exact List.getElem_mem hb
  exact ⟨(mem_rivalIdxsRaw_lt h1).1, (mem_rivalIdxsRaw_lt h2).1⟩

private lemma mem_orderedRivalPairs_spec {n : ℕ} {i : Option (Fin n)}
    {p : Option (Fin n) × Option (Fin n)} (hp : p ∈ orderedRivalPairs n i) :
    p.1 ≠ i ∧ p.2 ≠ i ∧ p.1 ≠ p.2 := by
  simp only [orderedRivalPairs, List.mem_flatMap, List.mem_filterMap] at hp
  rcases hp with ⟨j1, _, j2, _, h⟩
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  rwa [← h]

/-! ### Correctness of raw evaluators -/

theorem singleRivalWeightsRaw_eq (inp : ClmDControls.SingleRivalWeightsInput) :
    singleRivalWeightsRaw ((ClmDControls.allVertices inp.1.n).map inp.1.d, vertexIdx inp.1.i) =
      ClmDControls.singleRivalWeights inp.1.n inp.1.d inp.1.i := by
  unfold singleRivalWeightsRaw singleRivalWeights
  dsimp only
  rw [List.length_map, allVertices_length, allVertices_map_getD_vertexIdx,
    ← rivalIdxsRaw_map_getD inp.1.n inp.1.i, List.map_map]
  apply List.map_congr_left
  intro j hj
  have hjlt : j < inp.1.n + 1 := (mem_rivalIdxsRaw_lt hj).1
  simp only [Function.comp_apply, allVertices_map_getD inp.1.d j hjlt 0]

theorem avgSingleRivalRaw_eq (inp : ClmDControls.SingleRivalInput) :
    avgSingleRivalRaw
      ((ClmDControls.allVertices inp.base.n).map inp.base.d,
       vertexIdx inp.base.i,
       ClmDControls.allPermanentOrders1.flatMap
         (fun π1 => (List.finRange (meshN + 1)).map (inp.Z1 π1)),
       orderPairs inp.π) =
      ClmDControls.avgSingleRivalList inp := by
  unfold avgSingleRivalRaw avgSingleRivalList avgSingleRivalBreakpoints orderPairs
  dsimp only
  rw [List.length_map, allVertices_length, allVertices_map_getD_vertexIdx,
    allVertices_map_getD_vertexIdx]
  apply range_map_eq_finRange_map
  intro k
  let term : Option (Fin inp.base.n) → ℚ := fun v =>
    if h : v ≠ inp.base.i then
      (inp.base.d v / (1 - inp.base.d inp.base.i)) *
        inp.Z1 (restrictOrder1 inp.π inp.base.i v h) k
    else 0
  have hlist :
      (rivalIdxsRaw (inp.base.n + 1) (vertexIdx inp.base.i)).map (fun j =>
        let oj := ((allVertices inp.base.n).map
          fun v => ((inp.π.rank v).1, (inp.π.keyClass v).1)).getD j (0, 0)
        let pos := lookupSig1
          (decide ((inp.π.rank inp.base.i).1 < oj.1), (inp.π.keyClass inp.base.i).1, oj.2)
        (((allVertices inp.base.n).map inp.base.d).getD j 0 /
          (1 - inp.base.d inp.base.i)) *
          (allPermanentOrders1.flatMap
            (fun π1 => (List.finRange (meshN + 1)).map (inp.Z1 π1))).getD
            (pos * (meshN + 1) + k.1) 0) =
      (rivalVertices inp.base.n inp.base.i).map term := by
    rw [← rivalIdxsRaw_map_getD inp.base.n inp.base.i, List.map_map]
    apply List.map_congr_left
    intro j hj
    rcases mem_rivalIdxsRaw_lt hj with ⟨hjlt, hjne⟩
    have hvne : (allVertices inp.base.n).getD j none ≠ inp.base.i := by
      rwa [ne_eq, allVertices_getD_eq_iff hjlt inp.base.i]
    dsimp only [Function.comp_apply]
    rw [allVertices_map_getD _ j hjlt (0, 0), allVertices_map_getD inp.base.d j hjlt 0]
    dsimp only
    rw [← sig1Of_restrictOrder1 inp.π inp.base.i _ hvne]
    rcases lookupSig1_spec (restrictOrder1 inp.π inp.base.i _ hvne) with ⟨hpos, hget⟩
    rw [flatMap_const_len_getD allPermanentOrders1 _ (meshN + 1) (fun _ _ => by simp)
      _ hpos k.1 k.2 0, hget, finRange_map_getD]
    simp only [term, dif_pos hvne]
  have hrv_nd : (rivalVertices inp.base.n inp.base.i).Nodup :=
    (allVertices_nodup inp.base.n).filter _
  rw [hlist, ← List.sum_toFinset term hrv_nd]
  have hfs : (rivalVertices inp.base.n inp.base.i).toFinset = Finset.univ.erase inp.base.i := by
    ext v
    simp [rivalVertices, mem_allVertices]
  rw [hfs]
  refine (Finset.sum_attach (Finset.univ.erase inp.base.i) term).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [term, dif_pos (Finset.ne_of_mem_erase j.2)]

theorem r0CtrlEvalRaw_eq (inp : ClmDControls.R0EvalInput) :
    r0CtrlEvalRaw
      ((ClmDControls.allVertices inp.lpIn.1.n).map inp.lpIn.1.d,
       vertexIdx inp.lpIn.1.i,
       ClmDControls.allPermanentOrders2.flatMap
         (fun π2 => (List.finRange (meshN + 1)).map (inp.Z2 π2)),
       orderPairs inp.π) =
      r0CtrlEval inp := by
  unfold r0CtrlEvalRaw r0CtrlEval avgR0Breakpoints lpSolve orderPairs
  dsimp only
  rw [List.length_map, allVertices_length, allVertices_map_getD_vertexIdx]
  have hpmap := orderedRivalPairIdxsRaw_map_getD inp.lpIn.1.n inp.lpIn.1.i
  have hplen : (orderedRivalPairIdxsRaw (inp.lpIn.1.n + 1) (vertexIdx inp.lpIn.1.i)).length =
      (orderedRivalPairs inp.lpIn.1.n inp.lpIn.1.i).length := by
    simpa using congrArg List.length hpmap
  apply range_map_eq_finRange_map
  intro k
  rw [hplen, range_map_sum_eq_fin_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  set pairsRaw := orderedRivalPairIdxsRaw (inp.lpIn.1.n + 1) (vertexIdx inp.lpIn.1.i)
  have hidx : idx.1 < pairsRaw.length := hplen.symm ▸ idx.2
  have hpr_eq : pairsRaw.getD idx.1 (0, 0) = pairsRaw[idx.1] := by
    simp [List.getD_eq_getElem?_getD, hidx]
  have hpr_lt : pairsRaw[idx.1].1 < inp.lpIn.1.n + 1 ∧
      pairsRaw[idx.1].2 < inp.lpIn.1.n + 1 :=
    mem_orderedRivalPairIdxsRaw_lt (List.getElem_mem hidx)
  have hp_eq : (orderedRivalPairs inp.lpIn.1.n inp.lpIn.1.i)[idx.1] =
      ((allVertices inp.lpIn.1.n).getD pairsRaw[idx.1].1 none,
       (allVertices inp.lpIn.1.n).getD pairsRaw[idx.1].2 none) := by
    have h := congrArg (fun l => l.getD idx.1 (none, none)) hpmap
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem idx.2,
      Option.map_some, Option.getD_some] at h
    exact h.symm
  have hp_spec := mem_orderedRivalPairs_spec (List.getElem_mem idx.2)
  change _ = if h : (orderedRivalPairs inp.lpIn.1.n inp.lpIn.1.i)[idx.1].1 ≠ inp.lpIn.1.i ∧
      (orderedRivalPairs inp.lpIn.1.n inp.lpIn.1.i)[idx.1].2 ≠ inp.lpIn.1.i ∧
      (orderedRivalPairs inp.lpIn.1.n inp.lpIn.1.i)[idx.1].1 ≠
        (orderedRivalPairs inp.lpIn.1.n inp.lpIn.1.i)[idx.1].2 then _ else 0
  rw [dif_pos hp_spec, hpr_eq,
    allVertices_map_getD _ _ hpr_lt.1 (0, 0),
    allVertices_map_getD _ _ hpr_lt.2 (0, 0)]
  have hp1 : (allVertices inp.lpIn.1.n).getD pairsRaw[idx.1].1 none =
      (orderedRivalPairs inp.lpIn.1.n inp.lpIn.1.i)[idx.1].1 := (congrArg Prod.fst hp_eq).symm
  have hp2 : (allVertices inp.lpIn.1.n).getD pairsRaw[idx.1].2 none =
      (orderedRivalPairs inp.lpIn.1.n inp.lpIn.1.i)[idx.1].2 := (congrArg Prod.snd hp_eq).symm
  rw [hp1, hp2, ← sig2Of_restrictOrder2 inp.π inp.lpIn.1.i _ _ hp_spec.1 hp_spec.2.1 hp_spec.2.2]
  rcases lookupSig2_spec
    (restrictOrder2 inp.π inp.lpIn.1.i _ _ hp_spec.1 hp_spec.2.1 hp_spec.2.2) with ⟨hpos, hget⟩
  rw [flatMap_const_len_getD allPermanentOrders2 _ (meshN + 1) (fun _ _ => by simp)
    _ hpos k.1 k.2 0, hget, finRange_map_getD]
  rfl

theorem zEtaRaw_eq (inp : ClmDControls.ZEtaInput) :
    zEtaRaw
      ((ClmDControls.allVertices inp.base.n).map inp.base.d,
       vertexIdx inp.base.i,
       [inp.η],
       orderPairs inp.π) =
      ClmDControls.zEtaList inp := by
  unfold zEtaRaw zEtaList smoothedBreakpointsQ orderPairs
  dsimp only [List.headD_cons]
  rw [List.length_map, allVertices_length, allVertices_map_getD_vertexIdx,
    allVertices_map_getD_vertexIdx]
  have hx :
      ((List.range (inp.base.n + 1)).map fun u =>
        if (((allVertices inp.base.n).map
              fun v => ((inp.π.rank v).1, (inp.π.keyClass v).1)).getD u (0, 0)).1 <
            (inp.π.rank inp.base.i).1 then
          ((allVertices inp.base.n).map inp.base.d).getD u 0
        else 0).sum =
      predecessorMassRat inp.base.d inp.π inp.base.i := by
    have hmap :
        (List.range (inp.base.n + 1)).map (fun u =>
          if (((allVertices inp.base.n).map
                fun v => ((inp.π.rank v).1, (inp.π.keyClass v).1)).getD u (0, 0)).1 <
              (inp.π.rank inp.base.i).1 then
            ((allVertices inp.base.n).map inp.base.d).getD u 0
          else 0) =
        (allVertices inp.base.n).map (fun v =>
          if inp.π.rank v < inp.π.rank inp.base.i then inp.base.d v else 0) := by
      conv_rhs => rw [← range_map_allVertices_getD inp.base.n]
      rw [List.map_map]
      apply List.map_congr_left
      intro u hu
      have hult : u < inp.base.n + 1 := List.mem_range.mp hu
      simp only [Function.comp_apply, allVertices_map_getD _ u hult (0, 0),
        allVertices_map_getD inp.base.d u hult 0, Fin.lt_def]
    rw [hmap, ← List.sum_toFinset _ (allVertices_nodup inp.base.n)]
    have hfs : (allVertices inp.base.n).toFinset = Finset.univ := by
      ext v
      simp [mem_allVertices]
    rw [hfs]
    rfl
  rw [hx]
  have hfm : ∀ (l : List ℕ),
      l.flatMap (fun a : ℕ => [(a : ℚ)]) = l.map (fun a : ℕ => (a : ℚ)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, ih]
  change List.map (_ : ℚ → ℚ) ((List.range (meshN + 1)).flatMap (fun a : ℕ => [(a : ℚ)])) = _
  rw [hfm, List.map_map]
  apply range_map_eq_finRange_map
  intro k
  rfl

end UL.Proof_clm_d_controls.RaceP
