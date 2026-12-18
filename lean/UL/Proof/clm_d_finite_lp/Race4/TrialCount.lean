import Mathlib
import UL.Stmt.clm_d_finite_lp
import UL.Stmt.clm_d_sorting

set_option autoImplicit false

namespace UL.Proof_clm_d_finite_lp.Race4

open UL UL.ClmDFiniteLP

lemma enumerateTrials_length_bound (rules : List RegionRule) (n : ℕ) (p : Fin (n + 1) → ℚ) :
    (enumerateTrials rules n p).length ≤
      (1 + 2 * 2 ^ rules.length) * (n + 2) ^ (3 * rules.length) := by
  have hsum_bound : ∀ {α : Type} (l : List α) (B : ℕ) (f : α → ℕ),
      (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B := by
    intro α l B f hf
    calc (l.map f).sum ≤ (l.map (fun _ => B)).sum :=
          List.sum_le_sum (fun x hx => hf x hx)
      _ = l.length * B := by simp
  have henum : ∀ (numVars mIdx : ℕ) (S : List RegionRule),
      (enumRegionConstraints n numVars mIdx S).length ≤ (n + 2) ^ (3 * S.length) := by
    intro numVars mIdx S
    induction S generalizing mIdx with
    | nil => simp [enumRegionConstraints]
    | cons r rest ih =>
      cases r with
      | fixed fb =>
        simp only [enumRegionConstraints, List.length_flatMap]
        refine (hsum_bound _ ((n + 2) * ((n + 2) * (n + 2) ^ (3 * rest.length))) _ fun _ _ => ?_).trans ?_
        · refine (hsum_bound _ ((n + 2) * (n + 2) ^ (3 * rest.length)) _ fun _ _ => ?_).trans ?_
          · refine (hsum_bound _ ((n + 2) ^ (3 * rest.length)) _ fun _ _ => ?_).trans ?_
            · simp only [List.length_map]
              exact ih mIdx
            · rw [List.length_finRange]
          · rw [List.length_finRange]
        · rw [List.length_finRange]
          have hpow : (n + 2) * ((n + 2) * ((n + 2) * (n + 2) ^ (3 * rest.length))) =
              (n + 2) ^ (3 * (List.cons (RegionRule.fixed fb) rest).length) := by
            have heq : 3 * (List.cons (RegionRule.fixed fb) rest).length =
                1 + (1 + (1 + 3 * rest.length)) := by simp; omega
            rw [heq, pow_add, pow_add, pow_add, pow_one]
          exact hpow.le
      | moving mb =>
        simp only [enumRegionConstraints, List.length_flatMap]
        refine (hsum_bound _ ((n + 2) * (n + 2) ^ (3 * rest.length)) _ fun _ _ => ?_).trans ?_
        · refine (hsum_bound _ ((n + 2) ^ (3 * rest.length)) _ fun _ _ => ?_).trans ?_
          · simp only [List.length_map]
            exact ih (mIdx + 1)
          · rw [List.length_finRange]
        · rw [List.length_finRange]
          have hpow1 : (n + 2) * ((n + 2) * (n + 2) ^ (3 * rest.length)) =
              (n + 2) ^ (2 + 3 * rest.length) := by
            have : 2 + 3 * rest.length = 1 + (1 + 3 * rest.length) := by omega
            rw [this, pow_add, pow_add, pow_one]
          rw [hpow1]
          refine Nat.pow_le_pow_right (by omega) ?_
          simp; omega
  have hsub_len : ∀ S ∈ rules.sublists, S.length ≤ rules.length :=
    fun S hS => (List.mem_sublists.mp hS).length_le
  have hsub_count : (rules.sublists.filter (fun S => !S.isEmpty)).length ≤ 2 ^ rules.length := by
    have h1 := List.length_filter_le (fun S => !S.isEmpty) rules.sublists
    have h2 : rules.sublists.length = 2 ^ rules.length := List.length_sublists rules
    omega
  simp only [enumerateTrials, List.length_append, List.length_singleton, List.length_flatMap]
  have hreg_item : ∀ S ∈ rules.sublists.filter (fun S => !S.isEmpty),
      ([false, true].flatMap fun exceptionalTop =>
        let base := simplexAndCurveConstraints n ((n + 1) + 3 * movingCount S) S exceptionalTop p
        (enumRegionConstraints n ((n + 1) + 3 * movingCount S) 0 S).map
          fun cstrs => (⟨(n + 1) + 3 * movingCount S, base ++ cstrs⟩ : RatLP)).length ≤
      2 * (n + 2) ^ (3 * rules.length) := by
    intro S hS
    have hSm : S ∈ rules.sublists := (List.mem_filter.mp hS).1
    have hle : (enumRegionConstraints n ((n + 1) + 3 * movingCount S) 0 S).length ≤
        (n + 2) ^ (3 * rules.length) :=
      (henum _ 0 S).trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 3 (hsub_len S hSm)))
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      List.length_map]
    omega
  have hsum : ((rules.sublists.filter (fun S => !S.isEmpty)).map fun S =>
      ([false, true].flatMap fun exceptionalTop =>
        let base := simplexAndCurveConstraints n ((n + 1) + 3 * movingCount S) S exceptionalTop p
        (enumRegionConstraints n ((n + 1) + 3 * movingCount S) 0 S).map
          fun cstrs => (⟨(n + 1) + 3 * movingCount S, base ++ cstrs⟩ : RatLP)).length).sum ≤
      (rules.sublists.filter (fun S => !S.isEmpty)).length * (2 * (n + 2) ^ (3 * rules.length)) :=
    hsum_bound _ (2 * (n + 2) ^ (3 * rules.length)) _ hreg_item
  have hpow1 : 1 ≤ (n + 2) ^ (3 * rules.length) := Nat.one_le_pow _ _ (by omega)
  have hbound : 1 + (rules.sublists.filter (fun S => !S.isEmpty)).length *
      (2 * (n + 2) ^ (3 * rules.length)) ≤
      (1 + 2 * 2 ^ rules.length) * (n + 2) ^ (3 * rules.length) := by
    calc 1 + (rules.sublists.filter (fun S => !S.isEmpty)).length *
          (2 * (n + 2) ^ (3 * rules.length))
        ≤ (n + 2) ^ (3 * rules.length) +
            2 ^ rules.length * (2 * (n + 2) ^ (3 * rules.length)) :=
          Nat.add_le_add hpow1 (Nat.mul_le_mul_right _ hsub_count)
      _ = (1 + 2 * 2 ^ rules.length) * (n + 2) ^ (3 * rules.length) := by ring
  exact (Nat.add_le_add_left (by simpa only [List.length_flatMap] using hsum) 1).trans hbound

lemma encodePosNum_length (p : PosNum) : (Computability.encodePosNum p).length = (p : ℕ).size := by
  have h : (Computability.encodePosNum p).length = p.natSize := by
    induction p with
    | one => rfl
    | bit0 q ih => simp [Computability.encodePosNum, PosNum.natSize, ih]
    | bit1 q ih => simp [Computability.encodePosNum, PosNum.natSize, ih]
  rw [h, ← PosNum.size_eq_natSize, PosNum.size_to_nat]

lemma encodeNat_length (k : ℕ) : (Computability.encodeNat k).length = k.size := by
  have h : ∀ m : Num, (Computability.encodeNum m).length = (m : ℕ).size := by
    intro m
    cases m with
    | zero => simp [Computability.encodeNum]
    | pos p => simpa [Computability.encodeNum] using encodePosNum_length p
  have hk := h (k : Num)
  rw [Num.to_of_nat] at hk
  exact hk

lemma encodeRat_length (q : ℚ) : (encodeRat q).length = 4 + ratBitLen q := by
  simp only [encodeRat, encodeInt, encodeNatΓ', List.length_append, List.length_cons,
    List.length_nil, List.length_map, encodeNat_length, ratBitLen]
  omega

lemma encodeListRat_length (xs : List ℚ) :
    (encodeListRat xs).length = 3 * xs.length + listRatBitLen xs := by
  induction xs with
  | nil => simp [encodeListRat, listRatBitLen]
  | cons a as ih =>
    simp only [encodeListRat, List.flatMap_cons, List.length_append, encodeRat_length,
      listRatBitLen, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

lemma encodeSortedSimplexInput_length (inp : SortedSimplexInput) :
    (encodeSortedSimplexInput inp).length =
      3 * (inp.n + 1) + listRatBitLen (List.ofFn inp.p) := by
  simpa [encodeSortedSimplexInput] using encodeListRat_length (List.ofFn inp.p)

def toSortingFixedBox (fb : ClmDFiniteLP.FixedBoxRegion) : ClmDSorting.FixedBoxRegion :=
  ⟨fb.h, fb.H_minus, fb.H, fb.l, fb.m, fb.U, fb.V, fb.α, fb.β⟩

def toSortingMovingBox (mb : ClmDFiniteLP.MovingBoxRegion) : ClmDSorting.MovingBoxRegion :=
  ⟨mb.fam, mb.a0, mb.a1, mb.b0, mb.b1, mb.box, mb.L⟩

def toSortingRule : ClmDFiniteLP.RegionRule → ClmDSorting.RegionRule
  | .fixed fb => .fixed (toSortingFixedBox fb)
  | .moving mb => .moving (toSortingMovingBox mb)

lemma toSortingRule_valid (r : ClmDFiniteLP.RegionRule) :
    (toSortingRule r).Valid ↔ r.Valid := by
  cases r <;> rfl

lemma capM_eq_sorting : ClmDFiniteLP.capM = ClmDSorting.capM := by
  norm_num [ClmDFiniteLP.capM, ClmDFiniteLP.capMQ, ClmDSorting.capM]
lemma delta_eq_sorting : ClmDFiniteLP.delta = ClmDSorting.delta := rfl
lemma excess_eq_sorting {ι : Type*} [Fintype ι] (d : ι → ℝ) (c : ℝ) :
    ClmDFiniteLP.excess d c = ClmDSorting.excess d c := rfl
lemma dominantUpperEnd_eq_sorting {n : ℕ} (d : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ClmDFiniteLP.dominantUpperEnd d i = ClmDSorting.dominantUpperEnd d i := by
  simp only [ClmDFiniteLP.dominantUpperEnd, ClmDSorting.dominantUpperEnd,
    capM_eq_sorting, delta_eq_sorting]

lemma toSortingRule_applies {n : ℕ} (r : ClmDFiniteLP.RegionRule) (d : Fin (n + 1) → ℝ) :
    (toSortingRule r).applies d ↔ r.applies d := by
  cases r with
  | fixed fb =>
    simp only [toSortingRule, ClmDSorting.RegionRule.applies, ClmDFiniteLP.RegionRule.applies,
      ClmDSorting.FixedBoxRegion.applies, ClmDFiniteLP.FixedBoxRegion.applies, toSortingFixedBox,
      ← capM_eq_sorting, ← excess_eq_sorting]
  | moving mb =>
    simp only [toSortingRule, ClmDSorting.RegionRule.applies, ClmDFiniteLP.RegionRule.applies,
      ClmDSorting.MovingBoxRegion.applies, ClmDFiniteLP.MovingBoxRegion.applies, toSortingMovingBox,
      ← capM_eq_sorting, ← excess_eq_sorting]

lemma toSortingRule_curve (r : ClmDFiniteLP.RegionRule) (t : ℝ) :
    (toSortingRule r).curve t = r.curve t := by
  cases r <;> rfl

lemma validRegionCollection_to_sorting (rules : List ClmDFiniteLP.RegionRule)
    (h : ClmDFiniteLP.ValidRegionCollection rules) :
    ClmDSorting.ValidRegionCollection (rules.map toSortingRule) := by
  rcases h with ⟨hval, hcov, hbnd⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r' hr'
    rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
    exact (toSortingRule_valid r).mpr (hval r hr)
  · intro n d hd hsmall
    rw [← capM_eq_sorting] at hsmall
    have hsmall' : ∀ i, d i ≤ ClmDFiniteLP.capM := hsmall
    obtain ⟨r, hr, hap⟩ := hcov n d hd hsmall'
    exact ⟨toSortingRule r, List.mem_map_of_mem hr, (toSortingRule_applies r d).mpr hap⟩
  · intro n d hd r' hr' hap'
    rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
    have hap : r.applies d := (toSortingRule_applies r d).mp hap'
    simpa only [toSortingRule_curve, ← delta_eq_sorting, ← capM_eq_sorting] using hbnd n d hd r hr hap

lemma offeredUpperEnds_eq_sorting {n : ℕ} (rules : List ClmDFiniteLP.RegionRule)
    (d : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ClmDFiniteLP.offeredUpperEnds rules d i =
      ClmDSorting.offeredUpperEnds (rules.map toSortingRule) d i := by
  ext y
  simp only [ClmDFiniteLP.offeredUpperEnds, ClmDSorting.offeredUpperEnds, Set.mem_setOf_eq,
    ← capM_eq_sorting, ← dominantUpperEnd_eq_sorting]
  constructor
  · rintro (⟨hdom, rfl⟩ | ⟨r, hr, hap, rfl⟩)
    · exact Or.inl ⟨hdom, rfl⟩
    · exact Or.inr ⟨toSortingRule r, List.mem_map_of_mem hr,
        (toSortingRule_applies r d).mpr hap, (toSortingRule_curve r (d i)).symm⟩
  · rintro (⟨hdom, rfl⟩ | ⟨r', hr', hap', rfl⟩)
    · exact Or.inl ⟨hdom, rfl⟩
    · rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
      exact Or.inr ⟨r, hr, (toSortingRule_applies r d).mp hap', toSortingRule_curve r (d i)⟩

lemma upperEnd_eq_sorting {n : ℕ} (rules : List ClmDFiniteLP.RegionRule)
    (d : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ClmDFiniteLP.upperEnd rules d i =
      ClmDSorting.upperEnd (rules.map toSortingRule) d i := by
  simp only [ClmDFiniteLP.upperEnd, ClmDSorting.upperEnd, offeredUpperEnds_eq_sorting]

lemma exists_sorted_witness (h_clm_d_sorting : S_clm_d_sorting)
    (rules : List ClmDFiniteLP.RegionRule) (hvalid : ClmDFiniteLP.ValidRegionCollection rules)
    (inp : SortedSimplexInput) :
    ∃ dStar ∈ stdSimplex ℝ (Fin (inp.n + 1)), Antitone dStar ∧
      ∀ i : Fin (inp.n + 1),
        ClmDFiniteLP.delta * dStar i ≤ (inp.p i : ℝ) ∧
        (inp.p i : ℝ) ≤ ClmDFiniteLP.upperEnd rules dStar i := by
  have hp_mem : (fun i : Fin (inp.n + 1) => (inp.p i : ℝ)) ∈ stdSimplex ℝ (Fin (inp.n + 1)) := by
    refine ⟨fun i => Rat.cast_nonneg.mpr (inp.p_nonneg i), ?_⟩
    have hsum : (∑ i : Fin (inp.n + 1), (inp.p i : ℝ)) = ((∑ i : Fin (inp.n + 1), inp.p i : ℚ) : ℝ) := by
      push_cast; rfl
    rw [hsum, inp.p_sum, Rat.cast_one]
  have hp_anti : Antitone (fun i : Fin (inp.n + 1) => (inp.p i : ℝ)) :=
    fun i j hij => Rat.cast_le.mpr (inp.p_anti hij)
  obtain ⟨dStar, hd_mem, hd_anti, hbounds⟩ :=
    h_clm_d_sorting.2 (rules.map toSortingRule) (validRegionCollection_to_sorting rules hvalid)
      inp.n (fun i => (inp.p i : ℝ)) hp_mem hp_anti
  refine ⟨dStar, hd_mem, hd_anti, fun i => ?_⟩
  have hbi := hbounds i
  rw [← upperEnd_eq_sorting, ← delta_eq_sorting] at hbi
  exact hbi

end UL.Proof_clm_d_finite_lp.Race4
