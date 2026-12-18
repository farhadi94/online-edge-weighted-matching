import Mathlib
import UL.Stmt.clm_d_main
import UL.Stmt.clm_d_finite_lp
import UL.Stmt.clm_d_controls
import UL.Def.def_sec7_constants

set_option autoImplicit false

namespace UL.Proof_clm_d_main

open Computability

/-! ## 1. Canonical indexing of `Option (Fin n)` and counting-rank sort -/

/-- Canonical equivalence `Option (Fin n) ≃ Fin (n + 1)` sending `none ↦ 0` and `some i ↦ i.succ`. -/
def optFinEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun
    | none => 0
    | some i => i.succ
  invFun k :=
    if h : k.1 = 0 then none else some ⟨k.1 - 1, by omega⟩
  left_inv v := by
    cases v with
    | none => simp
    | some i => simp
  right_inv k := by
    by_cases h : k.1 = 0
    · simp [h, Fin.ext_iff]
    · simp [h, Fin.ext_iff]; omega

@[simp] lemma optFinEquiv_none (n : ℕ) : optFinEquiv n none = 0 := rfl
@[simp] lemma optFinEquiv_some (n : ℕ) (i : Fin n) : optFinEquiv n (some i) = i.succ := rfl

/-- List representation `f none :: [f (some 0), ..., f (some (n-1))]`. -/
def optToList {n : ℕ} (f : Option (Fin n) → ℚ) : List ℚ :=
  f none :: (List.finRange n).map fun i => f (some i)

lemma optToList_eq_ofFn {n : ℕ} (f : Option (Fin n) → ℚ) :
    optToList f = List.ofFn (fun k : Fin (n + 1) => f ((optFinEquiv n).symm k)) := by
  apply List.ext_getElem
  · simp [optToList]
  · intro idx h1 h2
    cases idx with
    | zero =>
      simp [optToList, optFinEquiv]
    | succ j =>
      simp only [optToList, List.length_cons, List.length_map, List.length_finRange] at h1
      simp [optToList, optFinEquiv]

lemma optToList_length {n : ℕ} (f : Option (Fin n) → ℚ) : (optToList f).length = n + 1 := by
  simp [optToList]

lemma optToList_eq_allVertices_map {n : ℕ} (f : Option (Fin n) → ℚ) :
    optToList f = (ClmDControls.allVertices n).map f := by
  simp [optToList, ClmDControls.allVertices, List.map_map, Function.comp_def]

lemma optToList_vecOfList {n : ℕ} (xs : List ℚ) (hlen : xs.length = n + 1) :
    optToList (ClmDMain.vecOfList n xs) = xs := by
  apply List.ext_getElem
  · simp [optToList, hlen]
  · intro idx h1 h2
    cases idx with
    | zero =>
      cases xs with
      | nil => simp at hlen
      | cons a t => simp [optToList, ClmDMain.vecOfList]
    | succ j =>
      simp [optToList, ClmDMain.vecOfList, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h2]

lemma vecOfList_ofFn {n : ℕ} (f : Fin (n + 1) → ℚ) (v : Option (Fin n)) :
    ClmDMain.vecOfList n (List.ofFn f) v = f (optFinEquiv n v) := by
  cases v with
  | none =>
    simp [ClmDMain.vecOfList, List.ofFn_succ]
  | some i =>
    simp [ClmDMain.vecOfList, List.getD_eq_getElem?_getD]

/-- View a `SimplexInput` as a vector on `Fin (inp.n + 1)`. -/
def simplexFinVec (inp : ClmDMain.SimplexInput) : Fin (inp.n + 1) → ℚ :=
  fun k => inp.p ((optFinEquiv inp.n).symm k)

/-- Strict tie-broken descending comparison: `j` comes strictly before `i` when
`p i < p j` or (`p i = p j` and `j < i`). -/
def sortBeats {m : ℕ} (p : Fin m → ℚ) (j i : Fin m) : Prop :=
  p i < p j ∨ (p i = p j ∧ j < i)

instance {m : ℕ} (p : Fin m → ℚ) (j i : Fin m) : Decidable (sortBeats p j i) := by
  unfold sortBeats; infer_instance

lemma sortBeats_irrefl {m : ℕ} (p : Fin m → ℚ) (i : Fin m) : ¬ sortBeats p i i := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

lemma sortBeats_trans {m : ℕ} (p : Fin m → ℚ) {a b c : Fin m}
    (hab : sortBeats p a b) (hbc : sortBeats p b c) : sortBeats p a c := by
  rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1 ▸ h2)
  · exact Or.inr ⟨e2.trans e1, lt_trans l1 l2⟩

lemma sortBeats_trichotomy {m : ℕ} (p : Fin m → ℚ) (a b : Fin m) :
    sortBeats p a b ∨ a = b ∨ sortBeats p b a := by
  rcases lt_trichotomy (p b) (p a) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy a b with hl | hl | hl
    · exact Or.inl (Or.inr ⟨h, hl⟩)
    · exact Or.inr (Or.inl hl)
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hl⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Counting-rank of index `i` in the tie-broken descending order of `p`. -/
def sortRankNat {m : ℕ} (p : Fin m → ℚ) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j : Fin m => sortBeats p j i).card

lemma sortRankNat_lt {m : ℕ} (p : Fin m → ℚ) (i : Fin m) : sortRankNat p i < m := by
  have hsub : (Finset.univ.filter fun j : Fin m => sortBeats p j i) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨i, Finset.mem_univ i, by simp [sortBeats_irrefl]⟩
  simpa [sortRankNat] using Finset.card_lt_card hsub

/-- Counting-rank as a `Fin m`. -/
def sortRank {m : ℕ} (p : Fin m → ℚ) (i : Fin m) : Fin m :=
  ⟨sortRankNat p i, sortRankNat_lt p i⟩

lemma sortRank_lt_of_beats {m : ℕ} (p : Fin m → ℚ) {a b : Fin m}
    (h : sortBeats p a b) : sortRank p a < sortRank p b := by
  change sortRankNat p a < sortRankNat p b
  unfold sortRankNat
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩, by simp [sortBeats_irrefl]⟩
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, sortBeats_trans p hw.2 h⟩

lemma sortRank_injective {m : ℕ} (p : Fin m → ℚ) : Function.Injective (sortRank p) := by
  intro a b hab
  rcases sortBeats_trichotomy p a b with h | h | h
  · exact absurd hab (sortRank_lt_of_beats p h).ne
  · exact h
  · exact absurd hab.symm (sortRank_lt_of_beats p h).ne

/-- Permutation sending original index `i` to its sorted position `sortRank p i`. -/
noncomputable def sortPerm {m : ℕ} (p : Fin m → ℚ) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (sortRank p)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨sortRank_injective p, rfl⟩)

@[simp] lemma sortPerm_apply {m : ℕ} (p : Fin m → ℚ) (i : Fin m) :
    sortPerm p i = sortRank p i := rfl

lemma sortPerm_symm_antitone {m : ℕ} (p : Fin m → ℚ) :
    Antitone (fun k : Fin m => p ((sortPerm p).symm k)) := by
  intro k₁ k₂ hk
  by_contra hnot
  have hlt : p ((sortPerm p).symm k₁) < p ((sortPerm p).symm k₂) := lt_of_not_ge hnot
  have hb : sortBeats p ((sortPerm p).symm k₂) ((sortPerm p).symm k₁) := Or.inl hlt
  have hr := sortRank_lt_of_beats p hb
  have e1 : sortRank p ((sortPerm p).symm k₁) = k₁ := (sortPerm p).apply_symm_apply k₁
  have e2 : sortRank p ((sortPerm p).symm k₂) = k₂ := (sortPerm p).apply_symm_apply k₂
  rw [e1, e2] at hr
  exact not_lt_of_ge hk hr

/-- Sort a `ClmDMain.SimplexInput` into a `ClmDFiniteLP.SortedSimplexInput`. -/
noncomputable def sortSimplex (inp : ClmDMain.SimplexInput) :
    ClmDFiniteLP.SortedSimplexInput :=
  let pv := simplexFinVec inp
  let σ := sortPerm pv
  { n := inp.n
    p := fun k => pv (σ.symm k)
    p_nonneg := fun k => inp.p_nonneg _
    p_sum := by
      have h1 : ∑ k : Fin (inp.n + 1), pv (σ.symm k) = ∑ k : Fin (inp.n + 1), pv k :=
        Equiv.sum_comp σ.symm pv
      rw [h1]
      exact Equiv.sum_comp (optFinEquiv inp.n).symm inp.p |>.trans inp.p_sum
    p_anti := sortPerm_symm_antitone pv }

/-- Pair of a sorted selection list `dSorted` of length `inp.n + 1` and the original `inp`. -/
abbrev ValidDSorted : Type :=
  { q : List ℚ × ClmDMain.SimplexInput // q.1.length = q.2.n + 1 }

/-- Unsort `dSorted` back to the original vertex order of `inp`. -/
def unsortVec (q : ValidDSorted) : List ℚ :=
  let pv := simplexFinVec q.1.2
  List.ofFn fun i : Fin (q.1.2.n + 1) => q.1.1.getD (sortRankNat pv i) 0

/-- Selection function built from a sorted-simplex solver `solveFn`. -/
noncomputable def selFnOf (solveFn : ClmDFiniteLP.SortedSimplexInput → List ℚ)
    (inp : ClmDMain.SimplexInput) : List ℚ :=
  let dSorted := solveFn (sortSimplex inp)
  let pv := simplexFinVec inp
  List.ofFn fun i : Fin (inp.n + 1) => dSorted.getD (sortRankNat pv i) 0

lemma selFnOf_length (solveFn : ClmDFiniteLP.SortedSimplexInput → List ℚ)
    (inp : ClmDMain.SimplexInput) : (selFnOf solveFn inp).length = inp.n + 1 := by
  simp [selFnOf]

lemma vecOfList_selFnOf (solveFn : ClmDFiniteLP.SortedSimplexInput → List ℚ)
    (inp : ClmDMain.SimplexInput) (v : Option (Fin inp.n)) :
    ClmDMain.vecOfList inp.n (selFnOf solveFn inp) v =
      (solveFn (sortSimplex inp)).getD (sortRank (simplexFinVec inp) (optFinEquiv inp.n v)).1 0 := by
  rw [selFnOf, vecOfList_ofFn]
  rfl

/-- Combined equivalence `Option (Fin inp.n) ≃ Fin (inp.n + 1)` mapping `v` to its sorted rank. -/
noncomputable def sortOptEquiv (inp : ClmDMain.SimplexInput) :
    Option (Fin inp.n) ≃ Fin (inp.n + 1) :=
  (optFinEquiv inp.n).trans (sortPerm (simplexFinVec inp))

lemma sortSimplex_p_apply (inp : ClmDMain.SimplexInput) (v : Option (Fin inp.n)) :
    (sortSimplex inp).p (sortOptEquiv inp v) = inp.p v := by
  change simplexFinVec inp ((sortPerm (simplexFinVec inp)).symm
    (sortPerm (simplexFinVec inp) (optFinEquiv inp.n v))) = inp.p v
  rw [Equiv.symm_apply_apply]
  simp [simplexFinVec]

lemma selFnOf_simplex_props
    (solveFn : ClmDFiniteLP.SortedSimplexInput → List ℚ)
    (inp : ClmDMain.SimplexInput)
    (hd : (fun k : Fin (inp.n + 1) => (solveFn (sortSimplex inp)).getD k.1 0) ∈
      stdSimplex ℚ (Fin (inp.n + 1))) :
    (∀ v, 0 ≤ ClmDMain.vecOfList inp.n (selFnOf solveFn inp) v) ∧
    (∑ v, ClmDMain.vecOfList inp.n (selFnOf solveFn inp) v = 1) := by
  constructor
  · intro v
    rw [vecOfList_selFnOf]
    exact hd.1 _
  · have h : ∀ v, ClmDMain.vecOfList inp.n (selFnOf solveFn inp) v =
        (fun k : Fin (inp.n + 1) => (solveFn (sortSimplex inp)).getD k.1 0)
          (sortOptEquiv inp v) := by
      intro v; rw [vecOfList_selFnOf]; rfl
    simp_rw [h]
    exact (Equiv.sum_comp (sortOptEquiv inp) _).trans hd.2

/-! ## 2. Rational Section 7.1 table and basic control tables `z1Basic`, `z2Basic` -/

/-- Rational counterpart of `UL.sec7BandOf`. -/
def sec7BandOfQ (t : ℚ) : Fin 8 :=
  if t ≤ (sec7Table 0).hi then 0
  else if t ≤ (sec7Table 1).hi then 1
  else if t ≤ (sec7Table 2).hi then 2
  else if t ≤ (sec7Table 3).hi then 3
  else if t ≤ (sec7Table 4).hi then 4
  else if t ≤ (sec7Table 5).hi then 5
  else if t ≤ (sec7Table 6).hi then 6
  else 7

/-- Rational counterpart of `UL.sec7Kappa`. -/
def sec7KappaQ (t : ℚ) : ℚ := (sec7Table (sec7BandOfQ t)).kappa

/-- Rational counterpart of `UL.sec7Eta`. -/
def sec7EtaQ (t : ℚ) : ℚ := (sec7Table (sec7BandOfQ t)).eta

lemma sec7BandOf_ratCast (t : ℚ) : sec7BandOf (t : ℝ) = sec7BandOfQ t := by
  simp only [sec7BandOf, sec7BandOfQ, Rat.cast_le]

lemma sec7Kappa_ratCast (t : ℚ) : sec7Kappa (t : ℝ) = (sec7KappaQ t : ℝ) := by
  simp [sec7Kappa, sec7KappaQ, sec7BandOf_ratCast]

lemma sec7Eta_ratCast (t : ℚ) : sec7Eta (t : ℝ) = (sec7EtaQ t : ℝ) := by
  simp [sec7Eta, sec7EtaQ, sec7BandOf_ratCast]

lemma sec7EtaQ_nonneg (t : ℚ) : 0 ≤ sec7EtaQ t := by
  unfold sec7EtaQ sec7BandOfQ sec7Table
  split_ifs <;> norm_num

lemma sec7EtaQ_valid (t : ℚ) : 0 < sec7EtaQ t → sec7EtaQ t * t ≤ 1 - t := by
  unfold sec7EtaQ sec7BandOfQ sec7Table
  dsimp only
  split_ifs <;> intro h <;> norm_num at * <;> linarith

lemma sec7EtaQ_eq_cases (t : ℚ) :
    sec7EtaQ t =
      if t ≤ 2 / 100 then 60 / 100
      else if t ≤ 5 / 100 then 45 / 100
      else if t ≤ 8 / 100 then 30 / 100
      else 0 := by
  unfold sec7EtaQ sec7BandOfQ sec7Table
  split_ifs <;> norm_num

lemma sec7KappaQ_bounds (t : ℚ) : sec7DeltaQ ≤ sec7KappaQ t ∧ sec7KappaQ t ≤ 1 / sec7MQ := by
  unfold sec7KappaQ sec7BandOfQ sec7Table sec7DeltaQ sec7MQ
  split_ifs <;> norm_num

lemma sec7BandClosed_bandOf {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ sec7M) :
    sec7BandClosed (sec7BandOf t) t := by
  unfold sec7BandClosed sec7BandOf sec7Table
  unfold sec7M sec7MQ at ht1
  norm_num at ht1 ⊢
  split_ifs <;> norm_num <;> constructor <;> linarith

lemma validSmoothingParam_sec7Eta (t : ℝ) : ValidSmoothingParam t (sec7Eta t) := by
  unfold ValidSmoothingParam sec7Eta sec7BandOf sec7Table
  split_ifs <;> norm_num at * <;> linarith

/-- Closed form for `smoothedBreakpointsQ t x 0 k`. -/
lemma smoothedBreakpointsQ_zero_eq (t x : ℚ) (k : Fin (meshN + 1)) :
    ClmDControls.smoothedBreakpointsQ t x 0 k =
      min t ((t + x) * ((k.1 : ℚ) / 20)) := by
  simp only [ClmDControls.smoothedBreakpointsQ, ClmDControls.smoothedControlBreakpointQ,
    meshN, ↓reduceIte, Nat.cast_ofNat]
  rw [add_min]
  congr 1 <;> ring

/-- The four possible values of `x` in `z1Basic` / `z2Basic`, encoded as a tag `0, 1, 2, 3`:
- `0`: `x = 0` (`t + x = t`)
- `1`: `x = 33/50` (`t + x = t + 33/50`)
- `2`: `x = 17/50 - t` (`t + x = 17/50`)
- `3`: `x = 1 - t` (`t + x = 1`) -/
def tagControlVal (t : ℚ) (tag : ℕ) (k : ℕ) : ℚ :=
  let y : ℚ :=
    if tag = 0 then t
    else if tag = 1 then t + 33 / 50
    else if tag = 2 then 17 / 50
    else 1
  min t (y * ((k : ℚ) / 20))

/-- Rational predecessor mass of `none` under `π1 : PermanentOrder (Option Unit)` for `[1 - t]`. -/
def predMass1Q (t : ℚ) (π1 : UL.PermanentOrder (Option Unit)) : ℚ :=
  if π1.rank (some ()) < π1.rank none then 1 - t else 0

/-- Tag (`0` or `3`) for `π1 : PermanentOrder (Option Unit)`. -/
def z1Tag (π1 : UL.PermanentOrder (Option Unit)) : ℕ :=
  if π1.rank (some ()) < π1.rank none then 3 else 0

/-- Basic control breakpoint table on `Option Unit` for `[1 - t]`. -/
def z1Basic (t : ℚ) (π1 : UL.PermanentOrder (Option Unit)) : Fin (meshN + 1) → ℚ :=
  ClmDControls.smoothedBreakpointsQ t (predMass1Q t π1) 0

/-- Rational predecessor mass of `none` under `π2 : PermanentOrder (Option (Fin 2))` for `r⁰`. -/
def predMass2Q (t : ℚ) (π2 : UL.PermanentOrder (Option (Fin 2))) : ℚ :=
  (if π2.rank (some 0) < π2.rank none then sec7MQ else 0) +
  (if π2.rank (some 1) < π2.rank none then 1 - t - sec7MQ else 0)

/-- Tag (`0, 1, 2, 3`) for `π2 : PermanentOrder (Option (Fin 2))`. -/
def z2Tag (π2 : UL.PermanentOrder (Option (Fin 2))) : ℕ :=
  (if π2.rank (some 0) < π2.rank none then 1 else 0) +
  (if π2.rank (some 1) < π2.rank none then 2 else 0)

/-- Basic control breakpoint table on `Option (Fin 2)` for `r⁰ = (M, 1 - t - M)`. -/
def z2Basic (t : ℚ) (π2 : UL.PermanentOrder (Option (Fin 2))) : Fin (meshN + 1) → ℚ :=
  ClmDControls.smoothedBreakpointsQ t (predMass2Q t π2) 0

def z1Tags : List ℕ := ClmDControls.allPermanentOrders1.map z1Tag
def z2Tags : List ℕ := ClmDControls.allPermanentOrders2.map z2Tag

lemma z1Tag_lt (π1 : UL.PermanentOrder (Option Unit)) : z1Tag π1 < 4 := by
  unfold z1Tag; split_ifs <;> omega

lemma z2Tag_lt (π2 : UL.PermanentOrder (Option (Fin 2))) : z2Tag π2 < 4 := by
  unfold z2Tag; split_ifs <;> omega

lemma z1Basic_eq_tag (t : ℚ) (π1 : UL.PermanentOrder (Option Unit)) (k : Fin (meshN + 1)) :
    z1Basic t π1 k = tagControlVal t (z1Tag π1) k.1 := by
  rw [z1Basic, smoothedBreakpointsQ_zero_eq]
  unfold predMass1Q z1Tag tagControlVal
  by_cases h : π1.rank (some ()) < π1.rank none <;> simp [h]

lemma z2Basic_eq_tag (t : ℚ) (π2 : UL.PermanentOrder (Option (Fin 2))) (k : Fin (meshN + 1)) :
    z2Basic t π2 k = tagControlVal t (z2Tag π2) k.1 := by
  rw [z2Basic, smoothedBreakpointsQ_zero_eq]
  unfold predMass2Q z2Tag tagControlVal sec7MQ
  by_cases h0 : π2.rank (some 0) < π2.rank none <;>
    by_cases h1 : π2.rank (some 1) < π2.rank none <;>
    simp [h0, h1] <;> ring_nf

lemma z1List_eq_tags (t : ℚ) :
    (ClmDControls.allPermanentOrders1.flatMap fun π1 =>
      (List.finRange (meshN + 1)).map (z1Basic t π1)) =
    z1Tags.flatMap fun tag => (List.range 21).map (tagControlVal t tag) := by
  simp only [z1Tags, List.flatMap_map]
  refine List.flatMap_congr fun π1 _ => ?_
  apply List.ext_getElem
  · simp [meshN]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    exact z1Basic_eq_tag t π1 ⟨i, by simpa [meshN] using h1⟩

lemma z2List_eq_tags (t : ℚ) :
    (ClmDControls.allPermanentOrders2.flatMap fun π2 =>
      (List.finRange (meshN + 1)).map (z2Basic t π2)) =
    z2Tags.flatMap fun tag => (List.range 21).map (tagControlVal t tag) := by
  simp only [z2Tags, List.flatMap_map]
  refine List.flatMap_congr fun π2 _ => ?_
  apply List.ext_getElem
  · simp [meshN]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    exact z2Basic_eq_tag t π2 ⟨i, by simpa [meshN] using h1⟩

lemma predMass1Q_cast (t : ℚ) (π1 : UL.PermanentOrder (Option Unit)) :
    (predMass1Q t π1 : ℝ) =
      orderPredecessorMass π1 (ClmDControls.singleRivalProb (t : ℝ) (1 - (t : ℝ))) none := by
  unfold orderPredecessorMass predMass1Q ClmDControls.singleRivalProb PermanentOrder.precedes
  rw [Fintype.sum_option, Fintype.sum_unique]
  simp only [lt_irrefl, ↓reduceIte, zero_add, PUnit.default_eq_unit]
  split_ifs <;> push_cast <;> rfl

lemma predMass2Q_cast (t : ℚ) (π2 : UL.PermanentOrder (Option (Fin 2))) :
    (predMass2Q t π2 : ℝ) =
      orderPredecessorMass π2 (ClmDControls.r0Prob (t : ℝ) (1 - (t : ℝ))) none := by
  unfold orderPredecessorMass predMass2Q ClmDControls.r0Prob PermanentOrder.precedes
  rw [Fintype.sum_option, Fin.sum_univ_two]
  simp only [lt_irrefl, ↓reduceIte, zero_add]
  by_cases h0 : π2.rank (some 0) < π2.rank none <;>
    by_cases h1 : π2.rank (some 1) < π2.rank none <;>
    simp [h0, h1]

lemma predMass1Q_bounds {t : ℚ} (hW : 0 < 1 - t) (π1 : UL.PermanentOrder (Option Unit)) :
    0 ≤ predMass1Q t π1 ∧ predMass1Q t π1 + t ≤ 1 := by
  unfold predMass1Q; split_ifs <;> constructor <;> linarith

lemma predMass2Q_bounds {t : ℚ} (hW : sec7MQ < 1 - t) (π2 : UL.PermanentOrder (Option (Fin 2))) :
    0 ≤ predMass2Q t π2 ∧ predMass2Q t π2 + t ≤ 1 := by
  unfold predMass2Q
  have hM : (0 : ℚ) ≤ sec7MQ := by norm_num [sec7MQ]
  split_ifs <;> constructor <;> linarith

/-- Hypothesis stating that rational `Z_0` breakpoints yield a valid `IsControl`. -/
def BasicControlValid : Prop :=
  ∀ (t x : ℚ), 0 < t → 0 ≤ x → x + t ≤ 1 →
    IsControl (t : ℝ) (x : ℝ)
      (ClmDControls.controlOfRatBreakpoints (ClmDControls.smoothedBreakpointsQ t x 0))

/-! ## 3. Control dispatch and `ctrlFnOf` -/

/-- Convert `ClmDMain.PermanentOrder` to `UL.PermanentOrder`. -/
def liftOrder {V : Type} [Fintype V] (π : ClmDMain.PermanentOrder V) : UL.PermanentOrder V :=
  ⟨π.rank, π.keyClass, π.mono⟩

/-- Valid `(dList, ctrlInput)` pair where `dList` encodes a rational simplex vector of length
`n + 1`. -/
abbrev ValidDCtrl : Type :=
  { q : List ℚ × ClmDMain.CtrlInput //
    q.1.length = q.2.simplex.n + 1 ∧
    (∀ v, 0 ≤ ClmDMain.vecOfList q.2.simplex.n q.1 v) ∧
    (∑ v, ClmDMain.vecOfList q.2.simplex.n q.1 v = 1) }

/-- Four-way tagged dispatch to the control-evaluation subroutines of Claim D.4. -/
abbrev CtrlDispatch : Type :=
  Unit ⊕ (ClmDControls.SingleRivalInput ⊕ (ClmDControls.R0EvalInput ⊕ ClmDControls.ZEtaInput))

/-- Deterministic branch-selection and input-preparation map for `ctrlFn`. -/
def prepareCtrl (hbc : BasicControlValid) (q : ValidDCtrl) : CtrlDispatch :=
  let n := q.1.2.simplex.n
  let p := q.1.2.simplex.p
  let d := ClmDMain.vecOfList n q.1.1
  let v := q.1.2.vertex
  let π := liftOrder q.1.2.order
  let t := d v
  let b := p v
  if ht0 : t = 0 then
    .inl ()
  else
    have ht_pos : 0 < t := lt_of_le_of_ne (q.2.2.1 v) (Ne.symm ht0)
    let base : ClmDControls.SimplexVertexInput := ⟨n, d, q.2.2.1, q.2.2.2, v, ht_pos⟩
    if htriv : v = none ∨ t = 1 then
      .inr (.inr (.inr ⟨base, 0, le_rfl, fun h => absurd h (lt_irrefl 0), π⟩))
    else
      have ht_le1 : t ≤ 1 := by
        have := Finset.single_le_sum (f := d) (fun u _ => q.2.2.1 u) (Finset.mem_univ v)
        linarith [q.2.2.2]
      have ht_ne1 : t ≠ 1 := fun h => htriv (Or.inr h)
      have hW : 0 < 1 - t := by
        have : t < 1 := lt_of_le_of_ne ht_le1 ht_ne1
        linarith
      have hZ1 : ∀ π1 : UL.PermanentOrder (Option Unit),
          IsControl (base.d base.i : ℝ)
            (orderPredecessorMass π1
              (ClmDControls.singleRivalProb (base.d base.i : ℝ) (1 - (base.d base.i : ℝ))) none)
            (ClmDControls.controlOfRatBreakpoints (z1Basic t π1)) := fun π1 => by
        change IsControl (t : ℝ)
          (orderPredecessorMass π1 (ClmDControls.singleRivalProb (t : ℝ) (1 - (t : ℝ))) none)
          (ClmDControls.controlOfRatBreakpoints
            (ClmDControls.smoothedBreakpointsQ t (predMass1Q t π1) 0))
        rw [← predMass1Q_cast]
        have hb := predMass1Q_bounds hW π1
        exact hbc t (predMass1Q t π1) ht_pos hb.1 hb.2
      if hdom : sec7MQ ≤ t ∨ ∃ u : Option (Fin n), sec7MQ < d u then
        .inr (.inl ⟨base, hW, z1Basic t, hZ1, π⟩)
      else if hlo : b ≤ sec7KappaQ t * t then
        if hWle : 1 - t ≤ sec7MQ then
          .inr (.inl ⟨base, hW, z1Basic t, hZ1, π⟩)
        else
          have hWgt : sec7MQ < 1 - t := lt_of_not_ge hWle
          have hd_le : ∀ j : Option (Fin n), j ≠ v → d j ≤ sec7MQ := fun j _ =>
            le_of_not_gt fun hj => hdom (Or.inr ⟨j, hj⟩)
          have hZ2 : ∀ π2 : UL.PermanentOrder (Option (Fin 2)),
              IsControl (base.d base.i : ℝ)
                (orderPredecessorMass π2
                  (ClmDControls.r0Prob (base.d base.i : ℝ) (1 - (base.d base.i : ℝ))) none)
                (ClmDControls.controlOfRatBreakpoints (z2Basic t π2)) := fun π2 => by
            change IsControl (t : ℝ)
              (orderPredecessorMass π2 (ClmDControls.r0Prob (t : ℝ) (1 - (t : ℝ))) none)
              (ClmDControls.controlOfRatBreakpoints
                (ClmDControls.smoothedBreakpointsQ t (predMass2Q t π2) 0))
            rw [← predMass2Q_cast]
            have hb := predMass2Q_bounds hWgt π2
            exact hbc t (predMass2Q t π2) ht_pos hb.1 hb.2
          .inr (.inr (.inl ⟨⟨base, ⟨hWgt, hd_le⟩⟩, z2Basic t, hZ2, π⟩))
      else
        .inr (.inr (.inr ⟨base, sec7EtaQ t, sec7EtaQ_nonneg t, sec7EtaQ_valid t, π⟩))

/-- Evaluate a `CtrlDispatch` using the Claim D.4 control evaluators. -/
def evalCtrlDispatch (r0CtrlEval : ClmDControls.R0EvalInput → List ℚ) :
    CtrlDispatch → List ℚ :=
  Sum.elim (fun _ => List.replicate 21 0)
    (Sum.elim ClmDControls.avgSingleRivalList
      (Sum.elim r0CtrlEval ClmDControls.zEtaList))

/-- Full control function assembled from `solveFn` and `r0CtrlEval`. -/
noncomputable def ctrlFnOf
    (hbc : BasicControlValid)
    (solveFn : ClmDFiniteLP.SortedSimplexInput → List ℚ)
    (hsolve_simp : ∀ s : ClmDFiniteLP.SortedSimplexInput,
      (fun k : Fin (s.n + 1) => (solveFn s).getD k.1 0) ∈ stdSimplex ℚ (Fin (s.n + 1)))
    (r0CtrlEval : ClmDControls.R0EvalInput → List ℚ)
    (c : ClmDMain.CtrlInput) : List ℚ :=
  let dList := selFnOf solveFn c.simplex
  have hsp := selFnOf_simplex_props solveFn c.simplex (hsolve_simp (sortSimplex c.simplex))
  let q : ValidDCtrl := ⟨(dList, c), selFnOf_length solveFn c.simplex, hsp.1, hsp.2⟩
  evalCtrlDispatch r0CtrlEval (prepareCtrl hbc q)

/-! ## 4. Encoding compatibility lemmas and intermediate `FinEncoding`s -/

lemma inclusionBoolΓ'_eq : Computability.inclusionBoolΓ' = Γ'.bit := by
  funext b; rfl

lemma encodeNatBits_eq_finiteLP (m : ℕ) :
    ClmDMain.encodeNatBits m = ClmDFiniteLP.encodeNatΓ' m := by
  simp [ClmDMain.encodeNatBits, ClmDFiniteLP.encodeNatΓ', inclusionBoolΓ'_eq]

lemma encodeNatGamma_eq_finiteLP (m : ℕ) :
    ClmDControls.encodeNatGamma m = ClmDFiniteLP.encodeNatΓ' m := by
  change (Computability.encodeNat m).map Computability.inclusionBoolΓ' = _
  simp [ClmDFiniteLP.encodeNatΓ', inclusionBoolΓ'_eq]

lemma encodeNatBits_eq_controls (m : ℕ) :
    ClmDMain.encodeNatBits m = ClmDControls.encodeNatGamma m := by
  rw [encodeNatBits_eq_finiteLP, encodeNatGamma_eq_finiteLP]

lemma encodeInt_main_eq_finiteLP (z : ℤ) :
    ClmDMain.encodeInt z = ClmDFiniteLP.encodeInt z := by
  simp [ClmDMain.encodeInt, ClmDFiniteLP.encodeInt, encodeNatBits_eq_finiteLP]

lemma encodeInt_controls_eq_finiteLP (z : ℤ) :
    ClmDControls.encodeInt z = ClmDFiniteLP.encodeInt z := by
  simp [ClmDControls.encodeInt, ClmDFiniteLP.encodeInt, encodeNatGamma_eq_finiteLP]

lemma encodeRat_controls_eq_finiteLP (q : ℚ) :
    ClmDControls.encodeRat q = ClmDFiniteLP.encodeRat q := by
  simp [ClmDControls.encodeRat, ClmDControls.encodeRatBody, ClmDFiniteLP.encodeRat,
    encodeInt_controls_eq_finiteLP, encodeNatGamma_eq_finiteLP, List.append_assoc]

lemma encodeRat_finiteLP_eq_bra_main (q : ℚ) :
    ClmDFiniteLP.encodeRat q = Γ'.bra :: (ClmDMain.encodeRat q ++ [Γ'.ket]) := by
  simp [ClmDFiniteLP.encodeRat, ClmDMain.encodeRat, encodeInt_main_eq_finiteLP,
    encodeNatBits_eq_finiteLP, List.append_assoc]

lemma encodeListRat_controls_eq_finiteLP (xs : List ℚ) :
    ClmDControls.encodeListRat xs = ClmDFiniteLP.encodeListRat xs := by
  unfold ClmDControls.encodeListRat ClmDFiniteLP.encodeListRat
  exact List.flatMap_congr fun q _ => encodeRat_controls_eq_finiteLP q

lemma encodeListRat_finiteLP_not_mem_blank (xs : List ℚ) :
    Γ'.blank ∉ ClmDFiniteLP.encodeListRat xs := by
  intro h
  simp only [ClmDFiniteLP.encodeListRat, List.mem_flatMap] at h
  rcases h with ⟨q, _, hq⟩
  rw [encodeRat_finiteLP_eq_bra_main] at hq
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hq
  rcases hq with hc | hq' | hc
  · cases hc
  · exact ClmDMain.encodeRat_not_mem_blank q hq'
  · cases hc

lemma encodeRat_main_not_mem_bra (q : ℚ) : Γ'.bra ∉ ClmDMain.encodeRat q := by
  intro h
  simp only [ClmDMain.encodeRat, List.mem_append, List.mem_singleton] at h
  rcases h with (h | h) | h
  · rcases ClmDMain.encodeInt_mem_bit h with ⟨_, hc⟩; cases hc
  · cases h
  · rcases ClmDMain.encodeNatBits_mem_bit h with ⟨_, hc⟩; cases hc

lemma encodeListRat_controls_filter_bra (xs : List ℚ) :
    (ClmDControls.encodeListRat xs).filter (fun g => decide (g ≠ Γ'.bra)) =
      ClmDMain.encodeListRat xs := by
  rw [encodeListRat_controls_eq_finiteLP]
  induction xs with
  | nil => rfl
  | cons q t ih =>
    simp only [ClmDFiniteLP.encodeListRat, ClmDMain.encodeListRat, List.flatMap_cons,
      List.filter_append, encodeRat_finiteLP_eq_bra_main, List.filter_cons]
    have hbra : decide (Γ'.bra ≠ Γ'.bra) = false := by decide
    have hket : decide (Γ'.ket ≠ Γ'.bra) = true := by decide
    have hq : (ClmDMain.encodeRat q).filter (fun g => decide (g ≠ Γ'.bra)) =
        ClmDMain.encodeRat q := by
      apply List.filter_eq_self.mpr
      intro g hg
      simp only [decide_eq_true_eq]
      intro heq; exact encodeRat_main_not_mem_bra q (heq ▸ hg)
    simp only [hbra, Bool.false_eq_true, ↓reduceIte, hq, hket, List.filter_nil]
    exact congrArg (ClmDMain.encodeRat q ++ [Γ'.ket] ++ ·) ih

lemma encodeVertex_main_eq_controls {n : ℕ} (v : Option (Fin n)) :
    ClmDMain.encodeVertex v = ClmDControls.encodeVertex v := by
  cases v <;> simp [ClmDMain.encodeVertex, ClmDControls.encodeVertex, encodeNatBits_eq_controls]

lemma encodeVertex_main_eq_optFin {n : ℕ} (v : Option (Fin n)) :
    ClmDMain.encodeVertex v = ClmDMain.encodeNatBits (optFinEquiv n v).1 := by
  cases v <;> rfl

lemma encodeSimplexInput_eq_optToList (inp : ClmDMain.SimplexInput) :
    ClmDMain.encodeSimplexInput inp = ClmDMain.encodeListRat (optToList inp.p) := rfl

/-- Insert `Γ'.bra` before every `Γ'.ket`-terminated segment (`atStart = true` at segment start). -/
def addBraAux : Bool → List Γ' → List Γ'
  | _, [] => []
  | true, g :: gs =>
    if g = Γ'.ket then Γ'.bra :: g :: addBraAux true gs
    else Γ'.bra :: g :: addBraAux false gs
  | false, g :: gs =>
    if g = Γ'.ket then g :: addBraAux true gs
    else g :: addBraAux false gs

lemma addBraAux_item_false (a : List Γ') (ha : Γ'.ket ∉ a) (tl : List Γ') :
    addBraAux false (a ++ Γ'.ket :: tl) = a ++ Γ'.ket :: addBraAux true tl := by
  induction a with
  | nil => simp [addBraAux]
  | cons c cs ih =>
    have hc : c ≠ Γ'.ket := fun h => ha (h ▸ List.mem_cons_self)
    have hcs : Γ'.ket ∉ cs := fun h => ha (List.mem_cons_of_mem _ h)
    simp [addBraAux, hc, ih hcs]

lemma addBraAux_item_true (a : List Γ') (ha : Γ'.ket ∉ a) (tl : List Γ') :
    addBraAux true (a ++ Γ'.ket :: tl) = Γ'.bra :: (a ++ Γ'.ket :: addBraAux true tl) := by
  cases a with
  | nil => simp [addBraAux]
  | cons c cs =>
    have hc : c ≠ Γ'.ket := fun h => ha (h ▸ List.mem_cons_self)
    have hcs : Γ'.ket ∉ cs := fun h => ha (List.mem_cons_of_mem _ h)
    simp [addBraAux, hc, addBraAux_item_false cs hcs tl]

lemma addBraAux_flatMap {α : Type*} (f : α → List Γ') (hf : ∀ x, Γ'.ket ∉ f x) (xs : List α) :
    addBraAux true (xs.flatMap fun x => f x ++ [Γ'.ket]) =
      xs.flatMap fun x => [Γ'.bra] ++ f x ++ [Γ'.ket] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [addBraAux_item_true (f x) (hf x), ih]
    simp

lemma addBraAux_encodeOrder {n : ℕ} (π : ClmDMain.PermanentOrder (Option (Fin n))) :
    addBraAux true (ClmDMain.encodeOrder π) = ClmDControls.encodeOrder (liftOrder π) := by
  let f : Option (Fin n) → List Γ' := fun v =>
    ClmDMain.encodeNatBits (π.rank v).1 ++ [Γ'.comma] ++ ClmDMain.encodeNatBits (π.keyClass v).1
  have hf : ∀ v, Γ'.ket ∉ f v := by
    intro v h
    simp only [f, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · rcases ClmDMain.encodeNatBits_mem_bit h with ⟨_, hc⟩; cases hc
    · cases h
    · rcases ClmDMain.encodeNatBits_mem_bit h with ⟨_, hc⟩; cases hc
  have h1 : ClmDMain.encodeOrder π =
      (ClmDControls.allVertices n).flatMap fun v => f v ++ [Γ'.ket] := by
    simp [ClmDMain.encodeOrder, ClmDControls.allVertices, f, List.append_assoc]
  rw [h1, addBraAux_flatMap f hf]
  simp [ClmDControls.encodeOrder, liftOrder, f, encodeNatBits_eq_controls, List.append_assoc]

/-- Encoding of `List ℚ × ClmDMain.SimplexInput` (`ClmDFiniteLP` list, `blank`, `SimplexInput`). -/
def encodeDSortedPair (q : List ℚ × ClmDMain.SimplexInput) : List Γ' :=
  ClmDFiniteLP.encodeListRat q.1 ++ [Γ'.blank] ++ ClmDMain.encodeSimplexInput q.2

lemma encodeDSortedPair_injective : Function.Injective encodeDSortedPair := by
  intro q₁ q₂ h
  simp only [encodeDSortedPair, List.append_assoc, List.cons_append, List.nil_append] at h
  have ⟨h1, h2⟩ := ClmDMain.append_sep_inj
    (encodeListRat_finiteLP_not_mem_blank q₁.1)
    (encodeListRat_finiteLP_not_mem_blank q₂.1) h
  exact Prod.ext
    (ClmDFiniteLP.finEncodingListRat.encode_injective h1)
    (ClmDMain.encodeSimplexInput_injective h2)

noncomputable def finEncDSortedPair : FinEncoding (List ℚ × ClmDMain.SimplexInput) :=
  ClmDMain.finEncodingOfInj encodeDSortedPair encodeDSortedPair_injective

noncomputable def finEncValidDSorted : FinEncoding ValidDSorted :=
  ClmDMain.finEncodingOfInj (fun q => encodeDSortedPair q.1)
    (fun _ _ h => Subtype.ext (encodeDSortedPair_injective h))

/-- Encoding of `List ℚ × ClmDMain.CtrlInput` (`ClmDMain` list, `blank`, `CtrlInput`). -/
def encodeDCtrlPair (q : List ℚ × ClmDMain.CtrlInput) : List Γ' :=
  ClmDMain.encodeListRat q.1 ++ [Γ'.blank] ++ ClmDMain.encodeCtrlInput q.2

lemma encodeDCtrlPair_injective : Function.Injective encodeDCtrlPair := by
  intro q₁ q₂ h
  simp only [encodeDCtrlPair, List.append_assoc, List.cons_append, List.nil_append] at h
  have ⟨h1, h2⟩ := ClmDMain.append_sep_inj
    (ClmDMain.encodeListRat_not_mem_blank q₁.1)
    (ClmDMain.encodeListRat_not_mem_blank q₂.1) h
  exact Prod.ext
    (ClmDMain.encodeListRat_injective h1)
    (ClmDMain.encodeCtrlInput_injective h2)

noncomputable def finEncDCtrlPair : FinEncoding (List ℚ × ClmDMain.CtrlInput) :=
  ClmDMain.finEncodingOfInj encodeDCtrlPair encodeDCtrlPair_injective

noncomputable def finEncValidDCtrl : FinEncoding ValidDCtrl :=
  ClmDMain.finEncodingOfInj (fun q => encodeDCtrlPair q.1)
    (fun _ _ h => Subtype.ext (encodeDCtrlPair_injective h))

/-- Tagged encoding of `CtrlDispatch` over `Γ'`. -/
def encodeCtrlDispatch : CtrlDispatch → List Γ'
  | .inl () => [Γ'.bit false]
  | .inr (.inl s) => Γ'.bit true :: Γ'.bit false :: ClmDControls.encodeSingleRival s
  | .inr (.inr (.inl r)) =>
    Γ'.bit true :: Γ'.bit true :: Γ'.bit false :: ClmDControls.encodeR0Eval r
  | .inr (.inr (.inr z)) =>
    Γ'.bit true :: Γ'.bit true :: Γ'.bit true :: ClmDControls.encodeZEta z

lemma encodeCtrlDispatch_injective : Function.Injective encodeCtrlDispatch := by
  intro x y h
  rcases x with ⟨⟩ | (s1 | (r1 | z1)) <;> rcases y with ⟨⟩ | (s2 | (r2 | z2)) <;>
    simp [encodeCtrlDispatch] at h ⊢
  · exact ClmDControls.finEncSingleRival.encode_injective h
  · exact ClmDControls.finEncR0Eval.encode_injective h
  · exact ClmDControls.finEncZEta.encode_injective h

noncomputable def finEncCtrlDispatch : FinEncoding CtrlDispatch :=
  ClmDMain.finEncodingOfInj encodeCtrlDispatch encodeCtrlDispatch_injective

end UL.Proof_clm_d_main
