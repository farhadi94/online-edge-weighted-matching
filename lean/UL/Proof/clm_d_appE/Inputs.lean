import UL.Stmt.clm_d_appE
import UL.Proof.clm_d_main.H2_MeshBridge
import UL.Proof.clm_d_appE.RawIO
set_option autoImplicit false

/-! # The inputs of the Appendix D oracles as values of the cost language

`toSel`, `toCtrl` embed `SimplexInput`, `CtrlInput` into the data types `selInTy`, `ctrlInTy`;
`chkSel`, `chkCtrl` decide their ranges and `strSel`, `strCtrl` print the encodings of
`S_clm_d_main`, all in `Poly`. -/

namespace UL.Proof_clm_d_appE

open Computability Turing UL.CostModel UL.ClmDAppE
open UL.Proof_clm_d_finite_lp UL.Proof_clm_d_finite_lp.Race4 UL.Proof_clm_d_main

/-! ### Benchmark vectors -/

lemma vecToList_eq {n : ℕ} (p : Option (Fin n) → ℚ) : vecToList p = optToList p := by
  simp [vecToList, optToList, List.ofFn_eq_map]

lemma listToVec_eq (n : ℕ) (xs : List ℚ) (h : xs ≠ []) : listToVec n xs = ClmDMain.vecOfList n xs := by
  funext v
  cases v with
  | none => cases xs with
    | nil => exact absurd rfl h
    | cons a l => rfl
  | some i => rfl

lemma optToList_sum {n : ℕ} (p : Option (Fin n) → ℚ) : (optToList p).sum = ∑ v, p v := by
  rw [Fintype.sum_option, ← List.sum_ofFn, List.ofFn_eq_map]
  simp [optToList]

lemma optToList_forall {n : ℕ} (p : Option (Fin n) → ℚ) (P : ℚ → Prop) :
    (∀ q ∈ optToList p, P q) ↔ ∀ v, P (p v) := by
  simp [optToList, Option.forall]

def toSel (c : ClmDMain.SimplexInput) : selInTy.denote := (c.n, vecToList c.p)

/-- Is `xs` a probability vector of length `n + 1`? -/
def chkSel (x : ℕ × List ℚ) : Bool :=
  decide (x.2.length = x.1 + 1) && (x.2.all (fun q => decide (0 ≤ q)) && decide (x.2.sum = 1))

def mkSel (n : ℕ) (xs : List ℚ) (h : chkSel (n, xs) = true) : ClmDMain.SimplexInput :=
  have h' : xs.length = n + 1 ∧ (∀ q ∈ xs, 0 ≤ q) ∧ xs.sum = 1 := by
    simpa [chkSel, and_assoc] using h
  have he : optToList (ClmDMain.vecOfList n xs) = xs := optToList_vecOfList xs h'.1
  { n := n
    p := ClmDMain.vecOfList n xs
    p_nonneg := (optToList_forall _ (0 ≤ ·)).1 (by rw [he]; exact h'.2.1)
    p_sum := by rw [← optToList_sum, he]; exact h'.2.2 }

lemma toSel_mkSel (n : ℕ) (xs : List ℚ) (h : chkSel (n, xs) = true) :
    toSel (mkSel n xs h) = (n, xs) := by
  have h' : xs.length = n + 1 := by
    have : xs.length = n + 1 ∧ (∀ q ∈ xs, 0 ≤ q) ∧ xs.sum = 1 := by
      simpa [chkSel, and_assoc] using h
    exact this.1
  change (n, vecToList (ClmDMain.vecOfList n xs)) = (n, xs)
  rw [vecToList_eq, optToList_vecOfList xs h']

lemma chkSel_toSel (c : ClmDMain.SimplexInput) : chkSel (toSel c) = true := by
  have h2 := (optToList_forall c.p (0 ≤ ·)).2 c.p_nonneg
  have h3 := optToList_sum c.p
  rw [c.p_sum] at h3
  simp only [chkSel, toSel, vecToList_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨optToList_length c.p, h2, h3⟩

lemma chkSel_iff (x : selInTy.denote) : chkSel x = true ↔ ∃ c, toSel c = x :=
  ⟨fun h => ⟨mkSel x.1 x.2 h, toSel_mkSel x.1 x.2 h⟩, by rintro ⟨c, rfl⟩; exact chkSel_toSel c⟩

/-! ### Printing in `Poly` -/

lemma poly_bitSym : Poly (fun b : Bool => Γ'.bit b) :=
  (Poly.ite (β := Γ') (p := fun b : Bool => b) Poly.id (Race4.Poly.const (Γ'.bit true))
    (Race4.Poly.const (Γ'.bit false))).congr fun b => by cases b <;> rfl

lemma poly_natStr {α : Type} [PEnc α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => ClmDMain.encodeNatBits (f a)) :=
  (Race4.Poly.map (β := Bool) (γ := Γ') (f := fun p : α × Bool => Γ'.bit p.2)
    (poly_bitSym.comp Poly.snd)
    (Poly.natToBits.comp hf)).congr fun a => by
      simp [ClmDMain.encodeNatBits, inclusionBoolΓ'_eq]

lemma poly_ratStr {α : Type} [PEnc α] {f : α → ℚ} (hf : Poly f) :
    Poly (fun a => ClmDMain.encodeRat (f a) ++ [Γ'.ket]) := by
  have h1 : Poly (fun a => Γ'.bit (decide (0 ≤ (f a).num))) :=
    poly_bitSym.comp hf.rat_num.int_nonneg
  have h2 := poly_natStr hf.rat_num.int_natAbs
  have h3 := poly_natStr hf.rat_den
  exact (((h1.cons' h2).append' (Race4.Poly.const [Γ'.comma])).append' h3).append'
    (Race4.Poly.const [Γ'.ket])

def strSel (x : ℕ × List ℚ) : List Γ' := ClmDMain.encodeListRat x.2

lemma poly_strSel : Poly strSel :=
  Poly.flatMap (α := ℕ × List ℚ) (β := ℚ) (γ := Γ')
    (f := fun p => ClmDMain.encodeRat p.2 ++ [Γ'.ket]) (poly_ratStr Poly.snd) Poly.snd

lemma poly_chkSel : Poly chkSel :=
  ((Poly.snd.list_length).nat_eq (Poly.fst.nat_add (Race4.Poly.const 1))).bool_and
    ((Poly.all (α := ℕ × List ℚ) (β := ℚ) (p := fun p => decide (0 ≤ p.2))
      ((Race4.Poly.const (0 : ℚ)).rat_le Poly.snd) Poly.snd).bool_and
      (Poly.snd.rat_sum.rat_eq (Race4.Poly.const (1 : ℚ))))

lemma strSel_toSel (c : ClmDMain.SimplexInput) :
    (ClmDMain.finEncodingSimplexInput.encode c).map (cast rfl) = strSel (toSel c) := by
  refine (cast_map _).trans ?_
  change ClmDMain.encodeSimplexInput c = ClmDMain.encodeListRat (vecToList c.p)
  rw [vecToList_eq]
  rfl

/-! ### Control queries -/

/-- A permanent order as a list of `(rank, key class)` pairs. -/
def ordList {n : ℕ} (π : ClmDMain.PermanentOrder (Option (Fin n))) : List (ℕ × ℕ) :=
  orderToList (toULOrder π)

def toCtrl (c : ClmDMain.CtrlInput) : ctrlInTy.denote :=
  (toSel c.simplex, (vertexIndex c.vertex, ordList c.order))

/-- Is `L` the list of a permanent order on `n + 1` vertices? -/
def chkOrd (n : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  decide (L.length = n + 1) &&
    (L.all (fun a => decide (a.1 < n + 1) && decide (a.2 < 4)) &&
      (List.range L.length).all fun i => (List.range L.length).all fun j =>
        decide (i = j) ||
          (!decide ((L.getD i (0, 0)).1 = (L.getD j (0, 0)).1) &&
            (!decide ((L.getD i (0, 0)).1 < (L.getD j (0, 0)).1) ||
              decide ((L.getD i (0, 0)).2 ≤ (L.getD j (0, 0)).2))))

def chkCtrl (x : (ℕ × List ℚ) × (ℕ × List (ℕ × ℕ))) : Bool :=
  chkSel x.1 && (decide (x.2.1 < x.1.1 + 1) && chkOrd x.1.1 x.2.2)

lemma ordList_eq_ofFn {n : ℕ} (π : ClmDMain.PermanentOrder (Option (Fin n))) :
    ordList π = List.ofFn fun k : Fin (n + 1) =>
      ((π.rank ((optFinEquiv n).symm k)).val, (π.keyClass ((optFinEquiv n).symm k)).val) := by
  rw [List.ofFn_succ]
  simp only [ordList, orderToList, List.map_cons, List.map_ofFn, toULOrder]
  congr 1

lemma card_opt (n : ℕ) : Fintype.card (Option (Fin n)) = n + 1 := by simp

lemma chkOrd_spec (n : ℕ) (L : List (ℕ × ℕ)) : chkOrd n L = true ↔
    L.length = n + 1 ∧ (∀ a ∈ L, a.1 < n + 1 ∧ a.2 < 4) ∧
      ∀ i < L.length, ∀ j < L.length, i = j ∨
        ((L.getD i (0, 0)).1 ≠ (L.getD j (0, 0)).1 ∧
          ((L.getD i (0, 0)).1 < (L.getD j (0, 0)).1 →
            (L.getD i (0, 0)).2 ≤ (L.getD j (0, 0)).2)) := by
  simp only [chkOrd, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, imp_iff_not_or]

lemma chkOrd_ordList {n : ℕ} (π : ClmDMain.PermanentOrder (Option (Fin n))) :
    chkOrd n (ordList π) = true := by
  rw [chkOrd_spec, ordList_eq_ofFn]
  refine ⟨by simp, ?_, ?_⟩
  · intro a ha
    rw [List.mem_ofFn] at ha
    obtain ⟨k, rfl⟩ := ha
    exact ⟨lt_of_lt_of_eq (π.rank _).2 (card_opt n), (π.keyClass _).2⟩
  · intro i hi j hj
    simp only [List.length_ofFn] at hi hj
    by_cases hij : i = j
    · exact Or.inl hij
    · right
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hj)]
      simp only [List.getElem_ofFn]
      refine ⟨fun h => hij ?_, fun h => π.mono h⟩
      have h1 := (optFinEquiv n).symm.injective (π.rank.injective (Fin.ext h))
      exact congrArg Fin.val h1

/-- The permanent order of a valid list. -/
noncomputable def mkOrd (n : ℕ) (L : List (ℕ × ℕ)) (h : chkOrd n L = true) :
    ClmDMain.PermanentOrder (Option (Fin n)) :=
  have hs := (chkOrd_spec n L).1 h
  have hmem : ∀ v : Option (Fin n), L.getD (optFinEquiv n v).val (0, 0) ∈ L := fun v => by
    have hl : (optFinEquiv n v).val < L.length := by rw [hs.1]; exact (optFinEquiv n v).2
    rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl
  let r : Option (Fin n) → Fin (Fintype.card (Option (Fin n))) := fun v =>
    ⟨(L.getD (optFinEquiv n v).val (0, 0)).1, by rw [card_opt]; exact (hs.2.1 _ (hmem v)).1⟩
  have hl : ∀ v : Option (Fin n), (optFinEquiv n v).val < L.length := fun v => by
    rw [hs.1]; exact (optFinEquiv n v).2
  have hr : Function.Injective r := fun u v huv => by
    rcases hs.2.2 _ (hl u) _ (hl v) with h1 | h1
    · exact (optFinEquiv n).injective (Fin.ext h1)
    · exact absurd (congrArg Fin.val huv) h1.1
  { rank := Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).2 ⟨hr, by simp⟩)
    keyClass := fun v => ⟨(L.getD (optFinEquiv n v).val (0, 0)).2, (hs.2.1 _ (hmem v)).2⟩
    mono := by
      intro u v huv
      rcases hs.2.2 _ (hl u) _ (hl v) with h1 | h1
      · have : u = v := (optFinEquiv n).injective (Fin.ext h1)
        subst this; exact le_rfl
      · exact h1.2 huv }

lemma ordList_mkOrd (n : ℕ) (L : List (ℕ × ℕ)) (h : chkOrd n L = true) :
    ordList (mkOrd n L h) = L := by
  have hs := (chkOrd_spec n L).1 h
  rw [ordList_eq_ofFn]
  apply List.ext_getElem
  · simp [hs.1]
  · intro k h1 h2
    simp only [List.getElem_ofFn, mkOrd, Equiv.ofBijective_apply, Equiv.apply_symm_apply]
    rw [List.getD_eq_getElem _ _ h2]

lemma vertexIndex_eq {n : ℕ} (v : Option (Fin n)) : vertexIndex v = (optFinEquiv n v).val := by
  cases v <;> rfl

lemma chkCtrl_iff (x : ctrlInTy.denote) : chkCtrl x = true ↔ ∃ c, toCtrl c = x := by
  obtain ⟨⟨n, xs⟩, i, L⟩ := x
  constructor
  · intro h
    simp only [chkCtrl, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨⟨mkSel n xs h1, (optFinEquiv n).symm ⟨i, h2⟩, mkOrd n L h3⟩, ?_⟩
    change (toSel (mkSel n xs h1),
      (vertexIndex ((optFinEquiv n).symm ⟨i, h2⟩), ordList (mkOrd n L h3))) = _
    rw [toSel_mkSel, vertexIndex_eq, Equiv.apply_symm_apply, ordList_mkOrd]
  · rintro ⟨c, hc⟩
    rw [← hc]
    have h1 := chkSel_toSel c.simplex
    have h2 : vertexIndex c.vertex < c.simplex.n + 1 := by
      rw [vertexIndex_eq]; exact (optFinEquiv _ c.vertex).2
    have h3 := chkOrd_ordList c.order
    simp only [chkCtrl, toCtrl, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h1, h2, h3⟩

def strCtrl (x : (ℕ × List ℚ) × (ℕ × List (ℕ × ℕ))) : List Γ' :=
  strSel x.1 ++ [Γ'.blank] ++ ClmDMain.encodeNatBits x.2.1 ++ [Γ'.blank] ++
    x.2.2.flatMap fun a =>
      ClmDMain.encodeNatBits a.1 ++ [Γ'.comma] ++ ClmDMain.encodeNatBits a.2 ++ [Γ'.ket]

lemma poly_strCtrl : Poly strCtrl := by
  have hc : ∀ s : Γ', Poly (fun _ : (ℕ × List ℚ) × (ℕ × List (ℕ × ℕ)) => [s]) :=
    fun s => Race4.Poly.const [s]
  have hd : ∀ s : Γ', Poly (fun _ : ((ℕ × List ℚ) × (ℕ × List (ℕ × ℕ))) × (ℕ × ℕ) => [s]) :=
    fun s => Race4.Poly.const [s]
  have h1 : Poly (fun x : (ℕ × List ℚ) × (ℕ × List (ℕ × ℕ)) => strSel x.1) :=
    poly_strSel.comp Poly.fst
  have h2 := poly_natStr (α := (ℕ × List ℚ) × (ℕ × List (ℕ × ℕ))) Poly.snd.fst'
  have h3 := Poly.flatMap (α := (ℕ × List ℚ) × (ℕ × List (ℕ × ℕ))) (β := ℕ × ℕ) (γ := Γ')
    (f := fun p => ClmDMain.encodeNatBits p.2.1 ++ [Γ'.comma] ++
      ClmDMain.encodeNatBits p.2.2 ++ [Γ'.ket])
    ((((poly_natStr Poly.snd.fst').append' (hd _)).append' (poly_natStr Poly.snd.snd')).append'
      (hd _)) Poly.snd.snd'
  exact (((h1.append' (hc _)).append' h2).append' (hc _)).append' h3

lemma poly_chkOrd {α : Type} [PEnc α] {n : α → ℕ} {L : α → List (ℕ × ℕ)} (hn : Poly n)
    (hL : Poly L) : Poly (fun a => chkOrd (n a) (L a)) := by
  have h1 : Poly (fun a => decide ((L a).length = n a + 1)) :=
    hL.list_length.nat_eq (hn.nat_add (Race4.Poly.const 1))
  have h2 : Poly (fun a => (L a).all (fun b => decide (b.1 < n a + 1) && decide (b.2 < 4))) :=
    Poly.all (α := α) (β := ℕ × ℕ)
      (p := fun p => decide (p.2.1 < n p.1 + 1) && decide (p.2.2 < 4))
      ((Poly.snd.fst'.nat_lt ((hn.comp Poly.fst).nat_add (Race4.Poly.const 1))).bool_and
        (Poly.snd.snd'.nat_lt (Race4.Poly.const 4))) hL
  -- the pair test, on `((a, i), j)`
  have hLi : Poly (fun q : (α × ℕ) × ℕ => (L q.1.1).getD q.1.2 (0, 0)) :=
    Poly.list_getD (hL.comp Poly.fst.fst') Poly.fst.snd' (Race4.Poly.const (0, 0))
  have hLj : Poly (fun q : (α × ℕ) × ℕ => (L q.1.1).getD q.2 (0, 0)) :=
    Poly.list_getD (hL.comp Poly.fst.fst') Poly.snd (Race4.Poly.const (0, 0))
  have h3 : Poly (fun q : (α × ℕ) × ℕ => decide (q.1.2 = q.2) ||
      (!decide (((L q.1.1).getD q.1.2 (0, 0)).1 = ((L q.1.1).getD q.2 (0, 0)).1) &&
        (!decide (((L q.1.1).getD q.1.2 (0, 0)).1 < ((L q.1.1).getD q.2 (0, 0)).1) ||
          decide (((L q.1.1).getD q.1.2 (0, 0)).2 ≤ ((L q.1.1).getD q.2 (0, 0)).2)))) :=
    (Poly.fst.snd'.nat_eq Poly.snd).bool_or
      ((hLi.fst'.nat_eq hLj.fst').bool_not.bool_and
        ((hLi.fst'.nat_lt hLj.fst').bool_not.bool_or (hLi.snd'.nat_le hLj.snd')))
  have h4 := Poly.all h3 (Poly.range_length (hL.comp (Poly.fst (α := α) (β := ℕ))))
  have h5 := Poly.all h4 (Poly.range_length hL)
  exact h1.bool_and (h2.bool_and h5)

lemma poly_chkCtrl : Poly chkCtrl :=
  (poly_chkSel.comp Poly.fst).bool_and
    ((Poly.snd.fst'.nat_lt (Poly.fst.fst'.nat_add (Race4.Poly.const 1))).bool_and
      (poly_chkOrd Poly.fst.fst' Poly.snd.snd'))

lemma strCtrl_toCtrl (c : ClmDMain.CtrlInput) :
    (ClmDMain.finEncodingCtrlInput.encode c).map (cast rfl) = strCtrl (toCtrl c) := by
  refine (cast_map _).trans ?_
  change ClmDMain.encodeCtrlInput c = _
  have h1 : ClmDMain.encodeSimplexInput c.simplex = strSel (toSel c.simplex) :=
    (cast_map _).symm.trans (strSel_toSel c.simplex)
  have h2 : ClmDMain.encodeVertex c.vertex = ClmDMain.encodeNatBits (vertexIndex c.vertex) := by
    cases c.vertex <;> rfl
  have h3 : ClmDMain.encodeOrder c.order = (ordList c.order).flatMap fun a =>
      ClmDMain.encodeNatBits a.1 ++ [Γ'.comma] ++ ClmDMain.encodeNatBits a.2 ++ [Γ'.ket] := by
    simp only [ClmDMain.encodeOrder, ordList, orderToList, List.ofFn_eq_map, List.flatMap_map]
    rfl
  simp only [ClmDMain.encodeCtrlInput, strCtrl, toCtrl, h1, h2, h3]

/-! ### The two oracles -/

/-- The selection oracle of `S_clm_d_main` as a program on `selInTy`. -/
theorem sel_program (g : ClmDMain.SimplexInput → List ℚ)
    (hg : Nonempty (TM2ComputableInPolyTime ClmDMain.finEncodingSimplexInput
      ClmDMain.finEncodingListRat g)) :
    ∃ (p : Prog selInTy (.list .rat)) (f : selInTy.denote → List ℚ) (C k : ℕ),
      p.Computes f (fun s => C * (s + 1) ^ k) ∧ ∀ c, f (toSel c) = g c :=
  ext_total (A := selInTy) ClmDMain.finEncodingSimplexInput rfl toSel strSel chkSel
    strSel_toSel chkSel_iff poly_strSel poly_chkSel g hg

/-- The control oracle of `S_clm_d_main` as a program on `ctrlInTy`. -/
theorem ctrl_program (g : ClmDMain.CtrlInput → List ℚ)
    (hg : Nonempty (TM2ComputableInPolyTime ClmDMain.finEncodingCtrlInput
      ClmDMain.finEncodingListRat g)) :
    ∃ (p : Prog ctrlInTy (.list .rat)) (f : ctrlInTy.denote → List ℚ) (C k : ℕ),
      p.Computes f (fun s => C * (s + 1) ^ k) ∧ ∀ c, f (toCtrl c) = g c :=
  ext_total (A := ctrlInTy) ClmDMain.finEncodingCtrlInput rfl toCtrl strCtrl chkCtrl
    strCtrl_toCtrl chkCtrl_iff poly_strCtrl poly_chkCtrl g hg

end UL.Proof_clm_d_appE
