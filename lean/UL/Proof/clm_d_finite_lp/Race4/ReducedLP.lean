import Mathlib
import UL.Stmt.clm_d_finite_lp
import UL.Proof.clm_d_finite_lp.Race4.TrialCount
import UL.Proof.clm_d_finite_lp.Race4.Completeness
import UL.Proof.clm_d_finite_lp.Race4.VertexLP

set_option autoImplicit false

namespace UL.Proof_clm_d_finite_lp.Race4.ReducedLP

open UL UL.ClmDFiniteLP UL.Proof_clm_d_finite_lp.Race4

/-! ### Purely `List`-Based Reduced LP Solver (No Dependent `Fin` in Definitions) -/

/-- Closed-form solver for the dominant-vertex trial on a sorted simplex list `ps`. -/
def solveDominant (ps : List ℚ) : Option (List ℚ) :=
  let p0 := ps.getD 0 0
  let d0 := 1 - (1 - p0) / deltaQ
  if decide (capMQ ≤ d0) then some (d0 :: ps.tail.map (fun q => q / deltaQ)) else none

/-- Insert `x` into a sorted list of natural numbers using `filter` and `append`. -/
def insertNat (x : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter (fun y => decide (y ≤ x)) ++ [x] ++ xs.filter (fun y => decide (x < y))

/-- Sort a list of natural numbers in nondecreasing order (keeping duplicates). -/
def sortNats (xs : List ℕ) : List ℕ :=
  xs.foldl (fun acc x => insertNat x acc) []

/-- Total number of threshold cuts required by a region list `S`. -/
def numCuts : List RegionRule → ℕ
  | [] => 0
  | .fixed _ :: r => 3 + numCuts r
  | .moving _ :: r => 2 + numCuts r

/-- Build a dense `(row, rhs)` inequality in `K` variables from sparse `(idx, coeff)` terms. -/
def mkRow (K : ℕ) (terms : List (ℕ × ℚ)) (rhs : ℚ) : List ℚ × ℚ :=
  ((List.range K).map fun j => ((terms.filter fun t => t.1 == j).map Prod.snd).sum, rhs)

/-- Build a pair of inequalities representing `terms = rhs` in `K` variables. -/
def mkEq (K : ℕ) (terms : List (ℕ × ℚ)) (rhs : ℚ) : List (List ℚ × ℚ) :=
  [mkRow K terms rhs, mkRow K (terms.map fun t => (t.1, -t.2)) (-rhs)]

/-- Sparse terms for the sum of block masses `W_t` with `c[t + 1] ≤ k`. -/
def prefWTerms (T : ℕ) (c : List ℕ) (k : ℕ) : List (ℕ × ℚ) :=
  ((List.range T).filter (fun t => decide (c.getD (t + 1) 0 ≤ k))).map
    (fun t => (3 * t + 2, (1 : ℚ)))

/-- Block-level inequalities placing a constant threshold `θ` at cut `k`. -/
def constCutIneqs (T K : ℕ) (c : List ℕ) (k : ℕ) (θ : ℚ) : List (List ℚ × ℚ) :=
  (List.range T).flatMap fun t =>
    let a := c.getD t 0
    let b := c.getD (t + 1) 0
    if a < b then
      (if b ≤ k then [mkRow K [(3 * t, -1)] (-θ)] else []) ++
      (if k ≤ a then [mkRow K [(3 * t + 1, 1)] θ] else [])
    else []

/-- Block-level inequalities placing a variable threshold `g * x[hIdx]` at cut `k`. -/
def varCutIneqs (T K : ℕ) (c : List ℕ) (k hIdx : ℕ) (g : ℚ) : List (List ℚ × ℚ) :=
  (List.range T).flatMap fun t =>
    let a := c.getD t 0
    let b := c.getD (t + 1) 0
    if a < b then
      (if b ≤ k then [mkRow K [(hIdx, g), (3 * t, -1)] 0] else []) ++
      (if k ≤ a then [mkRow K [(3 * t + 1, 1), (hIdx, -g)] 0] else [])
    else []

/-- Reduced-LP region constraints for `S` given sorted cut list `c` and raw `cuts`. -/
def reducedRegionIneqs (T K m : ℕ) (c : List ℕ) :
    ℕ → ℕ → List RegionRule → List ℕ → List (List ℚ × ℚ)
  | _, _, [], _ => []
  | mIdx, cIdx, .fixed fb :: rest, cuts =>
    let kh := cuts.getD cIdx 0
    let khm := cuts.getD (cIdx + 1) 0
    let kH := cuts.getD (cIdx + 2) 0
    let ph := prefWTerms T c kh
    let phNeg := ph.map fun t => (t.1, -t.2)
    let phmNeg := (prefWTerms T c khm).map fun t => (t.1, -t.2)
    let pH := prefWTerms T c kH
    let cutIneqs :=
      constCutIneqs T K c kh fb.h ++
      constCutIneqs T K c khm fb.H_minus ++
      constCutIneqs T K c kH fb.H
    let regBounds :=
      [mkRow K phNeg (-(fb.l + (kh : ℚ) * fb.h)),
       mkRow K ph (fb.U + (kh : ℚ) * fb.h),
       mkRow K pH (fb.V + (kH : ℚ) * fb.H)] ++
      (if 0 < fb.β then [mkRow K phmNeg (-(fb.m + (khm : ℚ) * fb.H_minus))] else [])
    (cutIneqs ++ regBounds) ++ reducedRegionIneqs T K m c mIdx (cIdx + 3) rest cuts
  | mIdx, cIdx, .moving mb :: rest, cuts =>
    let kgH := cuts.getD cIdx 0
    let kH := cuts.getD (cIdx + 1) 0
    let hIdx := 3 * T + 3 * mIdx
    let uIdx := hIdx + 1
    let vIdx := hIdx + 2
    let tr := mb.fam.triple
    let g := tr.g
    let ν := tr.ν
    let wbar := tr.wbar
    let cutGH := varCutIneqs T K c kgH hIdx g
    let cutH := varCutIneqs T K c kH hIdx 1
    let eqU := mkEq K (prefWTerms T c kgH ++ [(hIdx, -((kgH : ℚ) * g)), (uIdx, -1)]) 0
    let eqV := mkEq K (prefWTerms T c kH ++ [(hIdx, -(kH : ℚ)), (vIdx, -1)]) 0
    let eqW := mkEq K [(vIdx, 1), (uIdx, ν)] wbar
    let boxBounds :=
      [mkRow K [(hIdx, -1)] (-mb.box.H0),
       mkRow K [(hIdx, 1)] mb.box.H1,
       mkRow K [(uIdx, -1)] (-mb.box.U0),
       mkRow K [(uIdx, 1)] mb.box.U1]
    let countBounds :=
      [mkRow K [(hIdx, mb.a0 * g), (uIdx, 1)] 1,
       mkRow K [(hIdx, -(mb.a1 * g)), (uIdx, -1)] (-1),
       mkRow K [(hIdx, mb.b0 * (1 - g)), (uIdx, -1), (vIdx, 1)] 0,
       mkRow K [(hIdx, -(mb.b1 * (1 - g))), (uIdx, 1), (vIdx, -1)] 0]
    let secondMax :=
      if decide (mb.b0 < 2) && decide (2 ≤ m) then
        (List.range T).flatMap fun t =>
          let a := c.getD t 0
          let b := c.getD (t + 1) 0
          if decide (a < b) && decide (1 ≤ a) then
            [mkRow K [(3 * t + 1, 1), (hIdx, -1)] 0]
          else []
      else []
    (cutGH ++ cutH ++ eqU ++ eqV ++ eqW ++ boxBounds ++ countBounds ++ secondMax) ++
      reducedRegionIneqs T K m c (mIdx + 1) (cIdx + 2) rest cuts

/-- Fixed-dimension reduced LP inequalities for region list `S`, length `m`, bounds `L, R`,
and threshold cuts `cuts`. -/
def reducedIneqs (S : List RegionRule) (m : ℕ) (L R : List ℚ) (cuts : List ℕ) :
    List (List ℚ × ℚ) :=
  let T := numCuts S + 2
  let K := 3 * T + 3 * movingCount S
  let c := sortNats ([0, 1, m] ++ cuts)
  let box := (List.range K).flatMap fun j =>
    [mkRow K [(j, -1)] 0, mkRow K [(j, 1)] 1]
  let ord1 := (List.range T).map fun t =>
    mkRow K [(3 * t, 1), (3 * t + 1, -1)] 0
  let ord2 := (List.range (T - 1)).map fun t =>
    mkRow K [(3 * (t + 1) + 1, 1), (3 * t, -1)] 0
  let totalSum := mkEq K ((List.range T).map fun t => (3 * t + 2, (1 : ℚ))) 1
  let blockBounds := (List.range T).flatMap fun t =>
    let a := c.getD t 0
    let b := c.getD (t + 1) 0
    (if a < b then
      [mkRow K [(3 * t + 1, -1)] (-(L.getD a 0)),
       mkRow K [(3 * t, 1)] (R.getD (b - 1) 0)]
     else []) ++
    ((List.range (m + 1)).filter (fun q => decide (a ≤ q) && decide (q ≤ b))).flatMap fun q =>
      let prefL := (((List.range m).filter (fun j => decide (a ≤ j) && decide (j < q))).map
        (fun j => L.getD j 0)).sum
      let suffR := (((List.range m).filter (fun j => decide (q ≤ j) && decide (j < b))).map
        (fun j => R.getD j 0)).sum
      [mkRow K [(3 * t, ((b - q : ℕ) : ℚ)), (3 * t + 2, -1)] (-prefL),
       mkRow K [(3 * t + 2, 1), (3 * t + 1, -((q - a : ℕ) : ℚ))] suffR]
  let reg := reducedRegionIneqs T K m c 0 0 S cuts
  box ++ ord1 ++ ord2 ++ totalSum ++ blockBounds ++ reg

/-- Reconstruct a sorted rational vector `d` of length `m` from a reduced-LP solution `xs`. -/
def reconstructD (T m : ℕ) (c : List ℕ) (L R xs : List ℚ) : List ℚ :=
  (List.range T).flatMap fun t =>
    let a := c.getD t 0
    let b := c.getD (t + 1) 0
    let α := xs.getD (3 * t) 0
    let β := xs.getD (3 * t + 1) 0
    let W := xs.getD (3 * t + 2) 0
    let idxs := (List.range m).filter (fun j => decide (a ≤ j) && decide (j < b))
    let sumLo := (idxs.map fun j => max (L.getD j 0) α).sum
    let sumHi := (idxs.map fun j => min (R.getD j 0) β).sum
    let lam := if sumHi == sumLo then 0 else (W - sumLo) / (sumHi - sumLo)
    idxs.map fun j =>
      let lo := max (L.getD j 0) α
      let hi := min (R.getD j 0) β
      lo + lam * (hi - lo)

/-- Pointwise lower bounds `L` on `d` for `(S, exceptionalTop, ps)`. -/
def lowerBounds (S : List RegionRule) (exceptionalTop : Bool) (ps : List ℚ) : List ℚ :=
  (List.range ps.length).map fun j =>
    if exceptionalTop && j == 0 then capMQ else invCurveMax S (ps.getD j 0)

/-- Pointwise upper bounds `R` on `d` for `(exceptionalTop, ps)`. -/
def upperBounds (exceptionalTop : Bool) (ps : List ℚ) : List ℚ :=
  (List.range ps.length).map fun j =>
    if exceptionalTop && j == 0 then capMQ else min capMQ (ps.getD j 0 / deltaQ)

/-- Pre-check for `(S, exceptionalTop, ps)`. -/
def checkPreOk (exceptionalTop : Bool) (ps L R : List ℚ) : Bool :=
  ((!exceptionalTop) || (decide (deltaQ * capMQ ≤ ps.getD 0 0) && decide (ps.getD 0 0 ≤ 1))) &&
  (List.range ps.length).all (fun j => decide (L.getD j 0 ≤ R.getD j 0))

/-- Try all threshold-cut tuples for a fixed `(S, exceptionalTop)`. -/
def solveRegion (S : List RegionRule) (exceptionalTop : Bool) (ps : List ℚ) : Option (List ℚ) :=
  let m := ps.length
  let T := numCuts S + 2
  let K := 3 * T + 3 * movingCount S
  let L := lowerBounds S exceptionalTop ps
  let R := upperBounds exceptionalTop ps
  if checkPreOk exceptionalTop ps L R then
    (VertexLP.allTuples (List.range (m + 1)) (numCuts S)).findSome? fun cuts =>
      match VertexLP.solveBoundedLP K (reducedIneqs S m L R cuts) with
      | none => none
      | some xs => some (reconstructD T m (sortNats ([0, 1, m] ++ cuts)) L R xs)
  else none

/-- Try each region subset `S` in order (both `exceptionalTop = false` and `true`). -/
def solveSubsets : List (List RegionRule) → List ℚ → Option (List ℚ)
  | [], _ => none
  | S :: rest, ps =>
    match solveRegion S false ps with
    | some d => some d
    | none =>
      match solveRegion S true ps with
      | some d => some d
      | none => solveSubsets rest ps

/-- Full `List ℚ → List ℚ` solver for a fixed `rules`. -/
def solveList (rules : List RegionRule) (ps : List ℚ) : List ℚ :=
  match solveDominant ps with
  | some d => d
  | none => (solveSubsets (rules.sublists.filter fun S => !S.isEmpty) ps).getD []

/-- Solver specialized to `SortedSimplexInput`. -/
def solveFn (rules : List RegionRule) (inp : SortedSimplexInput) : List ℚ :=
  solveList rules (List.ofFn inp.p)

/-! ### Section A: Rational/Real Feasibility Bridge and Dominant Trial -/

private lemma feasibleRat_iff_feasibleReal (lp : RatLP) (x : Fin lp.numVars → ℚ) :
    lp.FeasibleRat x ↔ lp.FeasibleReal (fun j => (x j : ℝ)) := by
  constructor
  · intro h c hc
    have hlhs : RatLP.evalLHS (fun q => (q : ℝ)) c lp.numVars (fun j => (x j : ℝ)) =
        ((RatLP.evalLHS id c lp.numVars x : ℚ) : ℝ) := by
      simp only [RatLP.evalLHS, id_eq]; push_cast; rfl
    rw [hlhs]; exact Rat.cast_le.mpr (h c hc)
  · intro h c hc
    have hlhs : RatLP.evalLHS (fun q => (q : ℝ)) c lp.numVars (fun j => (x j : ℝ)) =
        ((RatLP.evalLHS id c lp.numVars x : ℚ) : ℝ) := by
      simp only [RatLP.evalLHS, id_eq]; push_cast; rfl
    have hr := h c hc
    rw [hlhs] at hr
    exact Rat.cast_le.mp hr

private lemma getD_ofFn {α : Type*} {m : ℕ} (g : Fin m → α) (d : α) (i : Fin m) :
    (List.ofFn g).getD i.1 d = g i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.2]), List.getElem_ofFn]
  rfl

private lemma solveDominant_sound (inp : SortedSimplexInput) {dList : List ℚ}
    (hsol : solveDominant (List.ofFn inp.p) = some dList) :
    dList.length = inp.n + 1 ∧
    (dominantTrial inp.n inp.p).FeasibleRat (fun i : Fin (inp.n + 1) => dList.getD i.1 0) := by
  unfold solveDominant at hsol
  dsimp only at hsol
  have hp0 : (List.ofFn inp.p).getD 0 0 = inp.p 0 := getD_ofFn inp.p 0 0
  rw [hp0] at hsol
  split_ifs at hsol with hcap
  simp only [decide_eq_true_eq] at hcap
  simp only [Option.some.injEq] at hsol
  subst hsol
  let d0 : ℚ := 1 - (1 - inp.p 0) / deltaQ
  have htail : (List.ofFn inp.p).tail = List.ofFn (fun i : Fin inp.n => inp.p i.succ) := by
    rw [List.ofFn_succ]; rfl
  rw [htail]
  have hlen : (d0 :: (List.ofFn fun i : Fin inp.n => inp.p i.succ).map (fun q => q / deltaQ)).length =
      inp.n + 1 := by simp
  refine ⟨hlen, ?_⟩
  let d : Fin (inp.n + 1) → ℚ := fun i =>
    (d0 :: (List.ofFn fun j : Fin inp.n => inp.p j.succ).map (fun q => q / deltaQ)).getD i.1 0
  have hd0 : d 0 = d0 := rfl
  have hdsucc : ∀ i : Fin inp.n, d i.succ = inp.p i.succ / deltaQ := by
    intro i
    have hilen : i.1 < (List.ofFn fun j : Fin inp.n => inp.p j.succ).length := by simp [i.2]
    simp only [d, Fin.val_succ, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_map, List.getElem?_eq_getElem hilen,
      List.getElem_ofFn, Option.map_some, Option.getD_some]
  have hpsum_succ : ∑ i : Fin inp.n, inp.p i.succ = 1 - inp.p 0 := by
    have hs := inp.p_sum
    rw [Fin.sum_univ_succ] at hs
    linarith
  have hdelta_ne : deltaQ ≠ 0 := deltaQ_pos.ne'
  have hd_nn : ∀ i : Fin (inp.n + 1), 0 ≤ d i := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · rw [hd0]; exact le_trans capMQ_pos.le hcap
    · rw [hdsucc k]; exact div_nonneg (inp.p_nonneg k.succ) deltaQ_pos.le
  have hd_sum : ∑ i : Fin (inp.n + 1), d i = 1 := by
    rw [Fin.sum_univ_succ, hd0]
    simp_rw [hdsucc, ← Finset.sum_div, hpsum_succ]
    dsimp only [d0]; ring
  have hd_anti : Antitone d := by
    refine Fin.antitone_iff_succ_le.mpr fun k => ?_
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · have hcast : k.castSucc = 0 := Fin.ext hk0
      rw [hcast, hd0]
      have hne : (0 : Fin (inp.n + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
      have hpair : d 0 + d k.succ ≤ ∑ j : Fin (inp.n + 1), d j := by
        calc d 0 + d k.succ = ∑ j ∈ ({0, k.succ} : Finset (Fin (inp.n + 1))), d j :=
              (Finset.sum_pair hne).symm
          _ ≤ ∑ j : Fin (inp.n + 1), d j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hd_nn j
      rw [hd_sum, hd0] at hpair
      have hhalf : (1 : ℚ) / 2 ≤ capMQ := by norm_num [capMQ]
      linarith
    · let k' : Fin inp.n := ⟨k.1 - 1, by omega⟩
      have hcast : k.castSucc = k'.succ := Fin.ext (by simp [k']; omega)
      rw [hcast, hdsucc k, hdsucc k']
      refine div_le_div_of_nonneg_right ?_ deltaQ_pos.le
      exact inp.p_anti (Fin.le_def.mpr (by simp only [Fin.val_succ, k']; omega))
  have htop1 : deltaQ * d 0 ≤ inp.p 0 := by
    rw [hd0]
    dsimp only [d0]
    have hmul : deltaQ * (1 - (1 - inp.p 0) / deltaQ) = deltaQ - (1 - inp.p 0) := by
      field_simp
    have hle1 : deltaQ ≤ 1 := by norm_num [deltaQ, frozenDelta]
    linarith
  have htop2 : inp.p 0 ≤ 1 := by
    calc inp.p 0 ≤ ∑ i : Fin (inp.n + 1), inp.p i :=
          Finset.single_le_sum (fun i _ => inp.p_nonneg i) (Finset.mem_univ 0)
      _ = 1 := inp.p_sum
  rw [feasibleRat_iff_feasibleReal]
  change (dominantTrial inp.n inp.p).FeasibleReal (fun i : Fin (inp.n + 1) => (d i : ℝ))
  rw [dominantTrial_feasibleReal_iff]
  refine ⟨⟨fun i => Rat.cast_nonneg.mpr (hd_nn i), ?_⟩,
    fun i j hij => Rat.cast_le.mpr (hd_anti hij), ?_, ?_, ?_, fun i => ?_⟩
  · dsimp only; exact_mod_cast hd_sum
  · change (capMQ : ℝ) ≤ (d 0 : ℝ); exact Rat.cast_le.mpr (by rw [hd0]; exact hcap)
  · change (deltaQ : ℝ) * (d 0 : ℝ) ≤ (inp.p 0 : ℝ); exact_mod_cast htop1
  · exact_mod_cast htop2
  · change (deltaQ : ℝ) * (d i.succ : ℝ) = (inp.p i.succ : ℝ)
    have hq : deltaQ * d i.succ = inp.p i.succ := by
      rw [hdsucc i, mul_div_cancel₀ _ hdelta_ne]
    exact_mod_cast hq

private lemma solveDominant_complete (inp : SortedSimplexInput) (x : Fin (inp.n + 1) → ℝ)
    (hfeas : (dominantTrial inp.n inp.p).FeasibleReal x) :
    ∃ dList, solveDominant (List.ofFn inp.p) = some dList := by
  obtain ⟨⟨_, hxsum⟩, _, hdm, _, _, hrest⟩ :=
    (dominantTrial_feasibleReal_iff inp.n inp.p x).mp hfeas
  have hpsum_succ : ∑ i : Fin inp.n, (inp.p i.succ : ℝ) = 1 - (inp.p 0 : ℝ) := by
    have hs : ∑ i : Fin (inp.n + 1), (inp.p i : ℝ) = 1 := by exact_mod_cast inp.p_sum
    rw [Fin.sum_univ_succ] at hs
    linarith
  have hxsucc : ∀ i : Fin inp.n, x i.succ = (inp.p i.succ : ℝ) / delta := by
    intro i
    rw [eq_div_iff delta_pos.ne', mul_comm]
    exact hrest i
  have hx0 : x 0 = ((1 - (1 - inp.p 0) / deltaQ : ℚ) : ℝ) := by
    rw [Fin.sum_univ_succ] at hxsum
    simp_rw [hxsucc, ← Finset.sum_div, hpsum_succ] at hxsum
    push_cast
    change x 0 = 1 - (1 - (inp.p 0 : ℝ)) / delta
    linarith
  have hcapQ : capMQ ≤ 1 - (1 - inp.p 0) / deltaQ := by
    have hR : (capMQ : ℝ) ≤ ((1 - (1 - inp.p 0) / deltaQ : ℚ) : ℝ) := by
      rw [← hx0]; exact hdm
    exact Rat.cast_le.mp hR
  unfold solveDominant
  dsimp only
  have hp0 : (List.ofFn inp.p).getD 0 0 = inp.p 0 := getD_ofFn inp.p 0 0
  rw [hp0, if_pos (decide_eq_true hcapQ)]
  exact ⟨_, rfl⟩

/-! ### Section B: Sorting, Cut Partitions, and Interval Sums -/

private lemma insertNat_perm (x : ℕ) (xs : List ℕ) : (insertNat x xs).Perm (x :: xs) := by
  unfold insertNat
  have hfp : ∀ l : List ℕ,
      (l.filter (fun y => decide (y ≤ x)) ++ l.filter (fun y => decide (x < y))).Perm l := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.filter_cons]
      by_cases ha : a ≤ x
      · simp only [ha, not_lt.mpr ha, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.cons_append]
        exact ih.cons a
      · simp only [ha, lt_of_not_ge ha, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        exact List.perm_middle.trans (ih.cons a)
  rw [List.append_assoc, List.singleton_append]
  exact List.perm_middle.trans ((hfp xs).cons x)

private lemma insertNat_pairwise (x : ℕ) {xs : List ℕ} (h : xs.Pairwise (· ≤ ·)) :
    (insertNat x xs).Pairwise (· ≤ ·) := by
  unfold insertNat
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨h.filter _, List.pairwise_singleton _ _, ?_⟩, h.filter _, ?_⟩
  · intro a ha b hb
    rw [List.mem_singleton] at hb; subst hb
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  · intro a ha b hb
    have hxb : x < b := of_decide_eq_true (List.mem_filter.mp hb).2
    rcases List.mem_append.mp ha with ha1 | ha2
    · have hax : a ≤ x := of_decide_eq_true (List.mem_filter.mp ha1).2
      omega
    · rw [List.mem_singleton] at ha2; omega

private lemma sortNats_perm (xs : List ℕ) : (sortNats xs).Perm xs := by
  have haux : ∀ (l acc : List ℕ),
      (l.foldl (fun a x => insertNat x a) acc).Perm (acc ++ l) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      refine (ih (insertNat x acc)).trans ?_
      refine ((insertNat_perm x acc).append_right xs).trans ?_
      simpa [List.cons_append] using (List.perm_middle (l₁ := acc) (a := x) (l₂ := xs)).symm
  simpa [sortNats] using haux xs []

private lemma sortNats_pairwise (xs : List ℕ) : (sortNats xs).Pairwise (· ≤ ·) := by
  have haux : ∀ (l acc : List ℕ), acc.Pairwise (· ≤ ·) →
      (l.foldl (fun a x => insertNat x a) acc).Pairwise (· ≤ ·) := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons x xs ih =>
      intro acc h
      exact ih _ (insertNat_pairwise x h)
  exact haux xs [] List.Pairwise.nil

private lemma sortNats_length (xs : List ℕ) : (sortNats xs).length = xs.length :=
  (sortNats_perm xs).length_eq

private lemma mem_sortNats_iff {x : ℕ} {xs : List ℕ} : x ∈ sortNats xs ↔ x ∈ xs :=
  (sortNats_perm xs).mem_iff

private structure CutPart (T m : ℕ) (c : List ℕ) : Prop where
  len : c.length = T + 1
  sorted : c.Pairwise (· ≤ ·)
  first : c.getD 0 0 = 0
  last : c.getD T 0 = m

private lemma CutPart.mono {T m : ℕ} {c : List ℕ} (hc : CutPart T m c)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ T) : c.getD i 0 ≤ c.getD j 0 := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hcl := hc.len
    have hi' : i < c.length := by omega
    have hj' : j < c.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    exact List.pairwise_iff_getElem.mp hc.sorted i j hi' hj' hlt

private lemma CutPart.le_m {T m : ℕ} {c : List ℕ} (hc : CutPart T m c)
    {i : ℕ} (hi : i ≤ T) : c.getD i 0 ≤ m := by
  rw [← hc.last]; exact hc.mono hi le_rfl

private lemma CutPart.no_split {T m : ℕ} {c : List ℕ} (hc : CutPart T m c)
    {k t : ℕ} (hk : k ∈ c) (ht : t < T) :
    c.getD (t + 1) 0 ≤ k ∨ k ≤ c.getD t 0 := by
  obtain ⟨s, hs, hseq⟩ := List.mem_iff_getElem.mp hk
  have hsT : s ≤ T := by have := hc.len; omega
  have hcs : c.getD s 0 = k := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, hseq]; rfl
  rw [← hcs]
  by_cases hst : s ≤ t
  · exact Or.inr (hc.mono hst (by omega))
  · exact Or.inl (hc.mono (by omega) hsT)

private lemma CutPart.exists_block {T m : ℕ} {c : List ℕ} (hc : CutPart T m c)
    {j : ℕ} (hj : j < m) : ∃ t < T, c.getD t 0 ≤ j ∧ j < c.getD (t + 1) 0 := by
  have haux : ∀ r ≤ T, j < c.getD r 0 → ∃ t < r, c.getD t 0 ≤ j ∧ j < c.getD (t + 1) 0 := by
    intro r
    induction r with
    | zero => intro _ h0; rw [hc.first] at h0; omega
    | succ r ih =>
      intro hr hjr
      by_cases hlt : j < c.getD r 0
      · obtain ⟨t, ht, h1, h2⟩ := ih (by omega) hlt
        exact ⟨t, by omega, h1, h2⟩
      · exact ⟨r, Nat.lt_succ_self r, Nat.le_of_not_lt hlt, hjr⟩
  exact haux T le_rfl (by rw [hc.last]; exact hj)

private lemma cutPart_sortNats {S : List RegionRule} {m : ℕ} (hm : 1 ≤ m)
    {cuts : List ℕ} (hlen : cuts.length = numCuts S) (hcuts : ∀ k ∈ cuts, k ≤ m) :
    CutPart (numCuts S + 2) m (sortNats ([0, 1, m] ++ cuts)) := by
  let c := sortNats ([0, 1, m] ++ cuts)
  have hclen : c.length = (numCuts S + 2) + 1 := by
    simp only [c, sortNats_length, List.length_append, List.length_cons, List.length_nil, hlen]
    omega
  have hcsort : c.Pairwise (· ≤ ·) := sortNats_pairwise _
  have hmono : ∀ i j, i ≤ j → j < c.length → c.getD i 0 ≤ c.getD j 0 := by
    intro i j hij hj
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      exact List.pairwise_iff_getElem.mp hcsort i j (by omega) hj hlt
  have h0mem : 0 ∈ c := mem_sortNats_iff.mpr (by simp)
  have hmmem : m ∈ c := mem_sortNats_iff.mpr (by simp)
  have hall_le : ∀ x ∈ c, x ≤ m := by
    intro x hx
    rw [mem_sortNats_iff] at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hxc
    · omega
    · exact hm
    · exact le_rfl
    · exact hcuts x hxc
  refine ⟨hclen, hcsort, ?_, ?_⟩
  · obtain ⟨s, hs, hseq⟩ := List.mem_iff_getElem.mp h0mem
    have hle := hmono 0 s (Nat.zero_le s) hs
    have hcs : c.getD s 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, hseq]; rfl
    rw [hcs] at hle
    exact le_antisymm hle (Nat.zero_le _)
  · obtain ⟨s, hs, hseq⟩ := List.mem_iff_getElem.mp hmmem
    have hle := hmono s (numCuts S + 2) (by omega) (by omega)
    have hcs : c.getD s 0 = m := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, hseq]; rfl
    rw [hcs] at hle
    have hge : c.getD (numCuts S + 2) 0 ≤ m :=
      hall_le _ (VertexLP.getD_mem_of_lt c 0 (by omega))
    exact le_antisymm hge hle

private lemma CutPart.sum_blocks {F : Type*} [AddCommMonoid F] {T m : ℕ} {c : List ℕ}
    (hc : CutPart T m c) (g : ℕ → F) :
    ∑ t : Fin T, ∑ j ∈ Finset.Ico (c.getD t.1 0) (c.getD (t.1 + 1) 0), g j =
      ∑ j ∈ Finset.Ico 0 m, g j := by
  have haux : ∀ r ≤ T,
      ∑ t ∈ Finset.range r, ∑ j ∈ Finset.Ico (c.getD t 0) (c.getD (t + 1) 0), g j =
        ∑ j ∈ Finset.Ico (c.getD 0 0) (c.getD r 0), g j := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [Finset.sum_range_succ, ih (by omega)]
      exact Finset.sum_Ico_consecutive g (hc.mono (Nat.zero_le r) (by omega))
        (hc.mono (Nat.le_succ r) hr)
  rw [Fin.sum_univ_eq_sum_range (fun t => ∑ j ∈ Finset.Ico (c.getD t 0) (c.getD (t + 1) 0), g j),
    haux T le_rfl, hc.first, hc.last]

private lemma CutPart.sum_blocks_prefix {F : Type*} [AddCommMonoid F] {T m : ℕ} {c : List ℕ}
    (hc : CutPart T m c) {k : ℕ} (hk : k ∈ c) (g : ℕ → F) (W : Fin T → F)
    (hW : ∀ t : Fin T, W t = ∑ j ∈ Finset.Ico (c.getD t.1 0) (c.getD (t.1 + 1) 0), g j) :
    ∑ t : Fin T, (if c.getD (t.1 + 1) 0 ≤ k then W t else 0) =
      ∑ j : Fin m, if j.1 < k then g j.1 else 0 := by
  let g' : ℕ → F := fun j => if j < k then g j else 0
  have hterm : ∀ t : Fin T,
      (if c.getD (t.1 + 1) 0 ≤ k then W t else 0) =
        ∑ j ∈ Finset.Ico (c.getD t.1 0) (c.getD (t.1 + 1) 0), g' j := by
    intro t
    by_cases htk : c.getD (t.1 + 1) 0 ≤ k
    · rw [if_pos htk, hW t]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < k := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 htk
      simp [g', hjlt]
    · rw [if_neg htk]
      have hka : k ≤ c.getD t.1 0 := (hc.no_split hk t.2).resolve_left htk
      symm
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjge : ¬ (j < k) := by have := (Finset.mem_Ico.mp hj).1; omega
      simp [g', hjge]
  rw [Finset.sum_congr rfl fun t _ => hterm t, hc.sum_blocks g',
    Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]

private lemma range'_succ_end (a len : ℕ) :
    List.range' a (len + 1) = List.range' a len ++ [a + len] := by
  induction len generalizing a with
  | zero => simp
  | succ len ih =>
    rw [List.range'_succ, ih (a + 1), List.range'_succ, List.cons_append,
      show a + 1 + len = a + (len + 1) by omega]

private lemma filter_range_Ico {m a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    (List.range m).filter (fun j => decide (a ≤ j) && decide (j < b)) =
      List.range' a (b - a) := by
  induction m generalizing b with
  | zero =>
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    by_cases hbm' : b ≤ m
    · rw [ih hab hbm']
      have hnot : ¬ (m < b) := by omega
      simp [hnot]
    · have hbeq : b = m + 1 := by omega
      subst hbeq
      by_cases ham : a ≤ m
      · have hcongr : (List.range m).filter (fun j => decide (a ≤ j) && decide (j < m + 1)) =
            (List.range m).filter (fun j => decide (a ≤ j) && decide (j < m)) := by
          refine List.filter_congr fun j hj => ?_
          have hjm : j < m := List.mem_range.mp hj
          simp [hjm, Nat.lt_succ_of_lt hjm]
        rw [hcongr, ih ham le_rfl]
        simp only [ham, Nat.lt_succ_self, decide_true, Bool.and_self, ↓reduceIte]
        have h1 : m + 1 - a = (m - a) + 1 := by omega
        have h2 : a + (m - a) = m := by omega
        rw [h1, range'_succ_end, h2]
      · have haeq : a = m + 1 := by omega
        subst haeq
        have hempty : (List.range m).filter (fun j => decide (m + 1 ≤ j) && decide (j < m + 1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro j hj
          have hjm : j < m := List.mem_range.mp hj
          simp [show ¬ (m + 1 ≤ j) by omega]
        rw [hempty]
        simp [show ¬ (m + 1 ≤ m) by omega]

private lemma sum_range'_eq_Ico {F : Type*} [AddCommMonoid F] (a len : ℕ) (g : ℕ → F) :
    ((List.range' a len).map g).sum = ∑ j ∈ Finset.Ico a (a + len), g j := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [range'_succ_end, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, ← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a len)]

private lemma sum_filter_range_Ico {F : Type*} [AddCommMonoid F] {m a b : ℕ}
    (hab : a ≤ b) (hbm : b ≤ m) (g : ℕ → F) :
    (((List.range m).filter (fun j => decide (a ≤ j) && decide (j < b))).map g).sum =
      ∑ j ∈ Finset.Ico a b, g j := by
  rw [filter_range_Ico hab hbm, sum_range'_eq_Ico, Nat.add_sub_cancel' hab]

/-! ### Section C: Evaluation of `mkRow`, `mkEq`, `prefWTerms`, and Cut Inequalities -/

private lemma mkRow_fst_eq_linLe (K : ℕ) (terms : List (ℕ × ℚ)) (rhs : ℚ) :
    (mkRow K terms rhs).1 = (linLe K terms rhs).coeffs := by
  simp only [mkRow, linLe]
  refine List.map_congr_left fun j _ => ?_
  rw [foldl_add_snd, zero_add]
  congr 2

private lemma mkRow_snd (K : ℕ) (terms : List (ℕ × ℚ)) (rhs : ℚ) :
    (mkRow K terms rhs).2 = rhs := rfl

private lemma evalRow_mkRow {F : Type*} [CommRing F] (f : ℚ →+* F) (K : ℕ)
    (terms : List (ℕ × ℚ)) (rhs : ℚ) (y : Fin K → F) :
    VertexLP.evalRow f K (mkRow K terms rhs).1 y =
      (terms.map fun t => if h : t.1 < K then f t.2 * y ⟨t.1, h⟩ else 0).sum := by
  rw [mkRow_fst_eq_linLe]
  exact evalLHS_linLe f K terms rhs y

private lemma evalTerms_neg {F : Type*} [CommRing F] (f : ℚ →+* F) (K : ℕ)
    (terms : List (ℕ × ℚ)) (y : Fin K → F) :
    ((terms.map fun t => (t.1, -t.2)).map
      (fun t => if h : t.1 < K then f t.2 * y ⟨t.1, h⟩ else 0)).sum =
    -(terms.map (fun t => if h : t.1 < K then f t.2 * y ⟨t.1, h⟩ else 0)).sum := by
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    split_ifs <;> simp [map_neg, neg_mul]; ring

private lemma satisfies_mkEq_iff {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    (f : ℚ →+* F) (K : ℕ) (terms : List (ℕ × ℚ)) (rhs : ℚ) (y : Fin K → F) :
    VertexLP.Satisfies f K (mkEq K terms rhs) y ↔
      (terms.map fun t => if h : t.1 < K then f t.2 * y ⟨t.1, h⟩ else 0).sum = f rhs := by
  simp only [VertexLP.Satisfies, mkEq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, evalRow_mkRow, evalTerms_neg]
  change _ ≤ f rhs ∧ _ ≤ f (-rhs) ↔ _
  rw [map_neg]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; exact ⟨by linarith, by linarith⟩

private lemma satisfies_append {F : Type*} [CommRing F] [LE F] (f : ℚ →+* F) (K : ℕ)
    (l₁ l₂ : List (List ℚ × ℚ)) (y : Fin K → F) :
    VertexLP.Satisfies f K (l₁ ++ l₂) y ↔
      VertexLP.Satisfies f K l₁ y ∧ VertexLP.Satisfies f K l₂ y := by
  simp only [VertexLP.Satisfies, List.mem_append, or_imp, forall_and]

private lemma evalTerms_prefWTerms {F : Type*} [CommRing F] (f : ℚ →+* F) {T K : ℕ}
    (hTK : 3 * T ≤ K) (c : List ℕ) (k : ℕ) (y : Fin K → F) :
    ((prefWTerms T c k).map fun t => if h : t.1 < K then f t.2 * y ⟨t.1, h⟩ else 0).sum =
      ∑ t : Fin T, if c.getD (t.1 + 1) 0 ≤ k then y ⟨3 * t.1 + 2, by omega⟩ else 0 := by
  have haux : ∀ l : List ℕ, (∀ t ∈ l, t < T) →
      (((l.filter fun t => decide (c.getD (t + 1) 0 ≤ k)).map (fun t => (3 * t + 2, (1 : ℚ)))).map
        (fun t => if h : t.1 < K then f t.2 * y ⟨t.1, h⟩ else 0)).sum =
      (l.map fun t => if h : t < T then
        (if c.getD (t + 1) 0 ≤ k then y ⟨3 * t + 2, by omega⟩ else 0) else 0).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons t ts ih =>
      have ht : t < T := hl t (by simp)
      have hts : ∀ u ∈ ts, u < T := fun u hu => hl u (by simp [hu])
      have hlt : 3 * t + 2 < K := by omega
      simp only [List.filter_cons, List.map_cons, List.sum_cons, ht, ↓reduceDIte]
      by_cases hck : c.getD (t + 1) 0 ≤ k
      · simp only [hck, decide_true, ↓reduceIte, List.map_cons, List.sum_cons,
          hlt, ↓reduceDIte, map_one, one_mul, ih hts]
      · simp only [hck, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add, ih hts]
  unfold prefWTerms
  rw [haux (List.range T) (fun t ht => List.mem_range.mp ht), VertexLP.sum_range_eq_fin]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [t.2, ↓reduceDIte]

private lemma constCutIneqs_iff {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    (f : ℚ →+* F) {T K : ℕ} (hTK : 3 * T ≤ K) (c : List ℕ) (k : ℕ) (θ : ℚ) (y : Fin K → F) :
    VertexLP.Satisfies f K (constCutIneqs T K c k θ) y ↔
      ∀ t : Fin T, c.getD t.1 0 < c.getD (t.1 + 1) 0 →
        (c.getD (t.1 + 1) 0 ≤ k → f θ ≤ y ⟨3 * t.1, by omega⟩) ∧
        (k ≤ c.getD t.1 0 → y ⟨3 * t.1 + 1, by omega⟩ ≤ f θ) := by
  simp only [VertexLP.Satisfies, constCutIneqs, List.mem_flatMap, List.mem_range]
  constructor
  · intro h t hab
    have h0 : 3 * t.1 < K := by omega
    have h1 : 3 * t.1 + 1 < K := by omega
    refine ⟨fun hbk => ?_, fun hka => ?_⟩
    · have hc := h (mkRow K [(3 * t.1, -1)] (-θ))
        ⟨t.1, t.2, by rw [if_pos hab, if_pos hbk]; exact List.mem_append_left _ (List.mem_singleton_self _)⟩
      rw [evalRow_mkRow] at hc
      change _ ≤ f (-θ) at hc
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        h0, ↓reduceDIte, map_neg, map_one, neg_mul, one_mul] at hc
      linarith
    · have hc := h (mkRow K [(3 * t.1 + 1, 1)] θ)
        ⟨t.1, t.2, by rw [if_pos hab, if_pos hka]; exact List.mem_append_right _ (List.mem_singleton_self _)⟩
      rw [evalRow_mkRow] at hc
      change _ ≤ f θ at hc
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        h1, ↓reduceDIte, map_one, one_mul] at hc
      exact hc
  · rintro h row ⟨t, ht, hrow⟩
    by_cases hab : c.getD t 0 < c.getD (t + 1) 0
    · simp only [hab, ↓reduceIte, List.mem_append] at hrow
      have h0 : 3 * t < K := by omega
      have h1 : 3 * t + 1 < K := by omega
      rcases hrow with hr1 | hr2
      · by_cases hbk : c.getD (t + 1) 0 ≤ k
        · simp only [hbk, ↓reduceIte, List.mem_singleton] at hr1
          subst hr1
          rw [evalRow_mkRow]
          change _ ≤ f (-θ)
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            h0, ↓reduceDIte, map_neg, map_one, neg_mul, one_mul]
          linarith [(h ⟨t, ht⟩ hab).1 hbk]
        · rw [if_neg hbk] at hr1; cases hr1
      · by_cases hka : k ≤ c.getD t 0
        · simp only [hka, ↓reduceIte, List.mem_singleton] at hr2
          subst hr2
          rw [evalRow_mkRow]
          change _ ≤ f θ
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            h1, ↓reduceDIte, map_one, one_mul]
          exact (h ⟨t, ht⟩ hab).2 hka
        · rw [if_neg hka] at hr2; cases hr2
    · rw [if_neg hab] at hrow; cases hrow

private lemma varCutIneqs_iff {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    (f : ℚ →+* F) {T K hIdx : ℕ} (hTK : 3 * T ≤ K) (hh : hIdx < K)
    (c : List ℕ) (k : ℕ) (g : ℚ) (y : Fin K → F) :
    VertexLP.Satisfies f K (varCutIneqs T K c k hIdx g) y ↔
      ∀ t : Fin T, c.getD t.1 0 < c.getD (t.1 + 1) 0 →
        (c.getD (t.1 + 1) 0 ≤ k → f g * y ⟨hIdx, hh⟩ ≤ y ⟨3 * t.1, by omega⟩) ∧
        (k ≤ c.getD t.1 0 → y ⟨3 * t.1 + 1, by omega⟩ ≤ f g * y ⟨hIdx, hh⟩) := by
  simp only [VertexLP.Satisfies, varCutIneqs, List.mem_flatMap, List.mem_range]
  constructor
  · intro h t hab
    have h0 : 3 * t.1 < K := by omega
    have h1 : 3 * t.1 + 1 < K := by omega
    refine ⟨fun hbk => ?_, fun hka => ?_⟩
    · have hc := h (mkRow K [(hIdx, g), (3 * t.1, -1)] 0)
        ⟨t.1, t.2, by rw [if_pos hab, if_pos hbk]; exact List.mem_append_left _ (List.mem_singleton_self _)⟩
      rw [evalRow_mkRow] at hc
      change _ ≤ f 0 at hc
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hh, h0, ↓reduceDIte, map_neg, map_one, neg_mul, one_mul, map_zero] at hc
      linarith
    · have hc := h (mkRow K [(3 * t.1 + 1, 1), (hIdx, -g)] 0)
        ⟨t.1, t.2, by rw [if_pos hab, if_pos hka]; exact List.mem_append_right _ (List.mem_singleton_self _)⟩
      rw [evalRow_mkRow] at hc
      change _ ≤ f 0 at hc
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hh, h1, ↓reduceDIte, map_neg, map_one, neg_mul, one_mul, map_zero] at hc
      linarith
  · rintro h row ⟨t, ht, hrow⟩
    by_cases hab : c.getD t 0 < c.getD (t + 1) 0
    · simp only [hab, ↓reduceIte, List.mem_append] at hrow
      have h0 : 3 * t < K := by omega
      have h1 : 3 * t + 1 < K := by omega
      rcases hrow with hr1 | hr2
      · by_cases hbk : c.getD (t + 1) 0 ≤ k
        · simp only [hbk, ↓reduceIte, List.mem_singleton] at hr1
          subst hr1
          rw [evalRow_mkRow]
          change _ ≤ f 0
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            hh, h0, ↓reduceDIte, map_neg, map_one, neg_mul, one_mul, map_zero]
          linarith [(h ⟨t, ht⟩ hab).1 hbk]
        · rw [if_neg hbk] at hr1; cases hr1
      · by_cases hka : k ≤ c.getD t 0
        · simp only [hka, ↓reduceIte, List.mem_singleton] at hr2
          subst hr2
          rw [evalRow_mkRow]
          change _ ≤ f 0
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            hh, h1, ↓reduceDIte, map_neg, map_one, neg_mul, one_mul, map_zero]
          linarith [(h ⟨t, ht⟩ hab).2 hka]
        · rw [if_neg hka] at hr2; cases hr2
    · rw [if_neg hab] at hrow; cases hrow

/-! ### Section D: Relating `reducedRegionIneqs` and `enumRegionConstraints` -/

private def clampCut (n k : ℕ) : Fin (n + 2) :=
  ⟨min k (n + 1), by omega⟩

private lemma clampCut_val {n k : ℕ} (hk : k ≤ n + 1) : (clampCut n k).1 = k :=
  min_eq_left hk

private def buildRegionConstraints (n numVars : ℕ) :
    ℕ → ℕ → List RegionRule → List ℕ → List RatLinIneq
  | _, _, [], _ => []
  | mIdx, cIdx, .fixed fb :: rest, cuts =>
    fixedBoxConstraints n numVars fb
      (clampCut n (cuts.getD cIdx 0))
      (clampCut n (cuts.getD (cIdx + 1) 0))
      (clampCut n (cuts.getD (cIdx + 2) 0)) ++
    buildRegionConstraints n numVars mIdx (cIdx + 3) rest cuts
  | mIdx, cIdx, .moving mb :: rest, cuts =>
    movingBoxConstraints n numVars mIdx mb
      (clampCut n (cuts.getD cIdx 0))
      (clampCut n (cuts.getD (cIdx + 1) 0)) ++
    buildRegionConstraints n numVars (mIdx + 1) (cIdx + 2) rest cuts

private lemma buildRegionConstraints_mem (n numVars : ℕ) :
    ∀ (S : List RegionRule) (mIdx cIdx : ℕ) (cuts : List ℕ),
      buildRegionConstraints n numVars mIdx cIdx S cuts ∈ enumRegionConstraints n numVars mIdx S := by
  intro S
  induction S with
  | nil => intro _ _ _; simp [buildRegionConstraints, enumRegionConstraints]
  | cons r rest ih =>
    intro mIdx cIdx cuts
    cases r with
    | fixed fb =>
      simp only [buildRegionConstraints, enumRegionConstraints, List.mem_flatMap,
        List.mem_finRange, true_and, List.mem_map]
      exact ⟨_, _, _, _, ih mIdx (cIdx + 3) cuts, rfl⟩
    | moving mb =>
      simp only [buildRegionConstraints, enumRegionConstraints, List.mem_flatMap,
        List.mem_finRange, true_and, List.mem_map]
      exact ⟨_, _, _, ih (mIdx + 1) (cIdx + 2) cuts, rfl⟩

private lemma buildRegionConstraints_shift (n numVars : ℕ) :
    ∀ (S : List RegionRule) (mIdx cIdx : ℕ) (pref cuts : List ℕ),
      buildRegionConstraints n numVars mIdx (pref.length + cIdx) S (pref ++ cuts) =
        buildRegionConstraints n numVars mIdx cIdx S cuts := by
  intro S
  induction S with
  | nil => intro _ _ _ _; rfl
  | cons r rest ih =>
    intro mIdx cIdx pref cuts
    have hget : ∀ d : ℕ, (pref ++ cuts).getD (pref.length + cIdx + d) 0 = cuts.getD (cIdx + d) 0 := by
      intro d
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        show pref.length + cIdx + d - pref.length = cIdx + d by omega, ← List.getD_eq_getElem?_getD]
    cases r with
    | fixed fb =>
      simp only [buildRegionConstraints]
      have h0 : (pref ++ cuts).getD (pref.length + cIdx) 0 = cuts.getD cIdx 0 := by
        simpa using hget 0
      rw [h0, hget 1, hget 2, Nat.add_assoc, ih mIdx (cIdx + 3) pref cuts]
    | moving mb =>
      simp only [buildRegionConstraints]
      have h0 : (pref ++ cuts).getD (pref.length + cIdx) 0 = cuts.getD cIdx 0 := by
        simpa using hget 0
      rw [h0, hget 1, Nat.add_assoc, ih (mIdx + 1) (cIdx + 2) pref cuts]

private lemma exists_cuts_of_mem_enumRegionConstraints (n numVars : ℕ) :
    ∀ (S : List RegionRule) (mIdx : ℕ) {cstrs : List RatLinIneq},
      cstrs ∈ enumRegionConstraints n numVars mIdx S →
      ∃ cuts : List ℕ, cuts.length = numCuts S ∧ (∀ k ∈ cuts, k ≤ n + 1) ∧
        cstrs = buildRegionConstraints n numVars mIdx 0 S cuts := by
  intro S
  induction S with
  | nil =>
    intro mIdx cstrs hc
    simp only [enumRegionConstraints, List.mem_singleton] at hc
    exact ⟨[], rfl, (fun _ h => by cases h), hc⟩
  | cons r rest ih =>
    intro mIdx cstrs hc
    cases r with
    | fixed fb =>
      simp only [enumRegionConstraints, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map] at hc
      rcases hc with ⟨kh, khm, kH, tail, htail, rfl⟩
      obtain ⟨rc, hrclen, hrcle, rfl⟩ := ih mIdx htail
      refine ⟨[kh.1, khm.1, kH.1] ++ rc, by
        simp only [List.length_append, List.length_cons, List.length_nil, numCuts, hrclen],
        ?_, ?_⟩
      · intro k hk
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with (rfl | rfl | rfl) | hkr
        · omega
        · omega
        · omega
        · exact hrcle k hkr
      · simp only [buildRegionConstraints, Nat.zero_add]
        have hsh := buildRegionConstraints_shift n numVars rest mIdx 0 [kh.1, khm.1, kH.1] rc
        simp only [List.length_cons, List.length_nil, Nat.add_zero] at hsh
        rw [hsh]
        congr 1
        have hc0 : clampCut n (([kh.1, khm.1, kH.1] ++ rc).getD 0 0) = kh :=
          Fin.ext (min_eq_left (show kh.1 ≤ n + 1 by omega))
        have hc1 : clampCut n (([kh.1, khm.1, kH.1] ++ rc).getD 1 0) = khm :=
          Fin.ext (min_eq_left (show khm.1 ≤ n + 1 by omega))
        have hc2 : clampCut n (([kh.1, khm.1, kH.1] ++ rc).getD 2 0) = kH :=
          Fin.ext (min_eq_left (show kH.1 ≤ n + 1 by omega))
        rw [hc0, hc1, hc2]
    | moving mb =>
      simp only [enumRegionConstraints, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map] at hc
      rcases hc with ⟨kgH, kH, tail, htail, rfl⟩
      obtain ⟨rc, hrclen, hrcle, rfl⟩ := ih (mIdx + 1) htail
      refine ⟨[kgH.1, kH.1] ++ rc, by
        simp only [List.length_append, List.length_cons, List.length_nil, numCuts, hrclen],
        ?_, ?_⟩
      · intro k hk
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with (rfl | rfl) | hkr
        · omega
        · omega
        · exact hrcle k hkr
      · simp only [buildRegionConstraints, Nat.zero_add]
        have hsh := buildRegionConstraints_shift n numVars rest (mIdx + 1) 0 [kgH.1, kH.1] rc
        simp only [List.length_cons, List.length_nil, Nat.add_zero] at hsh
        rw [hsh]
        congr 1
        have hc0 : clampCut n (([kgH.1, kH.1] ++ rc).getD 0 0) = kgH :=
          Fin.ext (min_eq_left (show kgH.1 ≤ n + 1 by omega))
        have hc1 : clampCut n (([kgH.1, kH.1] ++ rc).getD 1 0) = kH :=
          Fin.ext (min_eq_left (show kH.1 ≤ n + 1 by omega))
        rw [hc0, hc1]

private lemma reducedRegionIneqs_sound
    {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    (f : ℚ →+* F) {n numVars T K : ℕ} {c cuts : List ℕ}
    (hc : CutPart T (n + 1) c) (h1c : 1 ∈ c)
    (hcuts_c : ∀ k ∈ cuts, k ∈ c) (hcuts_le : ∀ k ∈ cuts, k ≤ n + 1)
    (y : Fin K → F) (x : Fin numVars → F)
    (hTK : 3 * T ≤ K) (hnV : n + 1 ≤ numVars)
    (hblock_bnd : ∀ (t : Fin T) (j : Fin (n + 1)),
      c.getD t.1 0 ≤ j.1 → j.1 < c.getD (t.1 + 1) 0 →
      y ⟨3 * t.1, by omega⟩ ≤ x ⟨j.1, by omega⟩ ∧
      x ⟨j.1, by omega⟩ ≤ y ⟨3 * t.1 + 1, by omega⟩)
    (hW : ∀ t : Fin T, y ⟨3 * t.1 + 2, by omega⟩ =
      ∑ j ∈ Finset.Ico (c.getD t.1 0) (c.getD (t.1 + 1) 0),
        if hj : j < n + 1 then x ⟨j, by omega⟩ else 0) :
    ∀ (S : List RegionRule) (mIdx cIdx : ℕ)
      (hK : 3 * T + 3 * (mIdx + movingCount S) ≤ K)
      (hV : n + 1 + 3 * (mIdx + movingCount S) ≤ numVars)
      (hcIdx : cIdx + numCuts S ≤ cuts.length)
      (haux : ∀ r : ℕ, (hr : r < 3 * movingCount S) →
        x ⟨n + 1 + 3 * mIdx + r, by omega⟩ = y ⟨3 * T + 3 * mIdx + r, by omega⟩),
      VertexLP.Satisfies f K (reducedRegionIneqs T K (n + 1) c mIdx cIdx S cuts) y →
      ∀ ineq ∈ buildRegionConstraints n numVars mIdx cIdx S cuts,
        RatLP.evalLHS f ineq numVars x ≤ f ineq.rhs := by
  have hpref : ∀ k ∈ c,
      ((prefWTerms T c k).map fun t => if h : t.1 < K then f t.2 * y ⟨t.1, h⟩ else 0).sum =
        ∑ j : Fin (n + 1), if j.1 < k then x ⟨j.1, lt_of_lt_of_le j.2 hnV⟩ else 0 := by
    intro k hk
    rw [evalTerms_prefWTerms f hTK c k y]
    have hs := hc.sum_blocks_prefix hk
      (fun j => if hj : j < n + 1 then x ⟨j, by omega⟩ else 0)
      (fun t => y ⟨3 * t.1 + 2, by omega⟩) hW
    rw [hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.2]
  have hcut_transfer : ∀ {k : ℕ} (hk : k ∈ c) {θ : F},
      (∀ t : Fin T, c.getD t.1 0 < c.getD (t.1 + 1) 0 →
        (c.getD (t.1 + 1) 0 ≤ k → θ ≤ y ⟨3 * t.1, by omega⟩) ∧
        (k ≤ c.getD t.1 0 → y ⟨3 * t.1 + 1, by omega⟩ ≤ θ)) →
      ∀ j : Fin (n + 1),
        (j.1 < k → θ ≤ x ⟨j.1, lt_of_lt_of_le j.2 hnV⟩) ∧
        (k ≤ j.1 → x ⟨j.1, lt_of_lt_of_le j.2 hnV⟩ ≤ θ) := by
    intro k hk θ ht j
    obtain ⟨t, htT, haj, hjb⟩ := hc.exists_block j.2
    have hab : c.getD t 0 < c.getD (t + 1) 0 := lt_of_le_of_lt haj hjb
    have hbnd := hblock_bnd ⟨t, htT⟩ j haj hjb
    have hns := hc.no_split hk htT
    refine ⟨fun hjk => ?_, fun hkj => ?_⟩
    · have hbk : c.getD (t + 1) 0 ≤ k := hns.resolve_right (by omega)
      exact ((ht ⟨t, htT⟩ hab).1 hbk).trans hbnd.1
    · have hka : k ≤ c.getD t 0 := hns.resolve_left (by omega)
      exact hbnd.2.trans ((ht ⟨t, htT⟩ hab).2 hka)
  intro S
  induction S with
  | nil => intro _ _ _ _ _ _ _ _ h; cases h
  | cons r rest ih =>
    intro mIdx cIdx hK hV hcIdx haux hsat ineq hineq
    cases r with
    | fixed fb =>
      simp only [numCuts] at hcIdx
      simp only [movingCount] at hK hV
      simp only [reducedRegionIneqs] at hsat
      rw [satisfies_append] at hsat
      rcases hsat with ⟨hhere, hrest⟩
      simp only [buildRegionConstraints, List.mem_append] at hineq
      rcases hineq with hfb | htl
      · have hk0_mem : cuts.getD cIdx 0 ∈ cuts := VertexLP.getD_mem_of_lt cuts 0 (by omega)
        have hk1_mem : cuts.getD (cIdx + 1) 0 ∈ cuts := VertexLP.getD_mem_of_lt cuts 0 (by omega)
        have hk2_mem : cuts.getD (cIdx + 2) 0 ∈ cuts := VertexLP.getD_mem_of_lt cuts 0 (by omega)
        have hk0_le := hcuts_le _ hk0_mem
        have hk1_le := hcuts_le _ hk1_mem
        have hk2_le := hcuts_le _ hk2_mem
        rw [satisfies_append, satisfies_append, satisfies_append, satisfies_append] at hhere
        rcases hhere with ⟨⟨⟨hc1, hc2⟩, hc3⟩, hrb, hbeta⟩
        refine (fixedBoxConstraints_iff f n numVars hnV fb _ _ _ x).mpr ?_ ineq hfb
        rw [clampCut_val hk0_le, clampCut_val hk1_le, clampCut_val hk2_le]
        have hp0 := hpref _ (hcuts_c _ hk0_mem)
        have hp1 := hpref _ (hcuts_c _ hk1_mem)
        have hp2 := hpref _ (hcuts_c _ hk2_mem)
        simp only [VertexLP.Satisfies, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, evalRow_mkRow, mkRow_snd, evalTerms_neg] at hrb
        rcases hrb with ⟨hb1, hb2, hb3⟩
        rw [hp0] at hb1 hb2
        rw [hp2] at hb3
        simp only [map_neg, map_add, map_mul, map_natCast] at hb1 hb2 hb3
        refine ⟨hcut_transfer (hcuts_c _ hk0_mem) ((constCutIneqs_iff f hTK _ _ _ y).mp hc1),
          hcut_transfer (hcuts_c _ hk1_mem) ((constCutIneqs_iff f hTK _ _ _ y).mp hc2),
          hcut_transfer (hcuts_c _ hk2_mem) ((constCutIneqs_iff f hTK _ _ _ y).mp hc3),
          by linarith, by linarith, by linarith, fun hβ => ?_⟩
        simp only [hβ, ↓reduceIte, VertexLP.Satisfies, List.mem_singleton, forall_eq,
          evalRow_mkRow, mkRow_snd, evalTerms_neg] at hbeta
        rw [hp1] at hbeta
        simp only [map_neg, map_add, map_mul, map_natCast] at hbeta
        linarith
      · exact ih mIdx (cIdx + 3) hK hV (by omega) haux hrest ineq htl
    | moving mb =>
      simp only [numCuts] at hcIdx
      simp only [movingCount] at hK hV
      simp only [reducedRegionIneqs] at hsat
      rw [satisfies_append] at hsat
      rcases hsat with ⟨hhere, hrest⟩
      simp only [buildRegionConstraints, List.mem_append] at hineq
      rcases hineq with hmb | htl
      · have hk0_mem : cuts.getD cIdx 0 ∈ cuts := VertexLP.getD_mem_of_lt cuts 0 (by omega)
        have hk1_mem : cuts.getD (cIdx + 1) 0 ∈ cuts := VertexLP.getD_mem_of_lt cuts 0 (by omega)
        have hk0_le := hcuts_le _ hk0_mem
        have hk1_le := hcuts_le _ hk1_mem
        have hV1 : n + 1 + 3 * (mIdx + 1) ≤ numVars := by omega
        have hhK : 3 * T + 3 * mIdx < K := by omega
        have huK : 3 * T + 3 * mIdx + 1 < K := by omega
        have hvK : 3 * T + 3 * mIdx + 2 < K := by omega
        have hxH : x ⟨n + 1 + 3 * mIdx, by omega⟩ = y ⟨3 * T + 3 * mIdx, hhK⟩ :=
          haux 0 (by simp only [movingCount]; omega)
        have hxU : x ⟨n + 1 + 3 * mIdx + 1, by omega⟩ = y ⟨3 * T + 3 * mIdx + 1, huK⟩ :=
          haux 1 (by simp only [movingCount]; omega)
        have hxV : x ⟨n + 1 + 3 * mIdx + 2, by omega⟩ = y ⟨3 * T + 3 * mIdx + 2, hvK⟩ :=
          haux 2 (by simp only [movingCount]; omega)
        simp only [satisfies_append] at hhere
        rcases hhere with ⟨⟨⟨⟨⟨⟨⟨hcGH, hcH⟩, heqU⟩, heqV⟩, heqW⟩, hbox⟩, hcnt⟩, hsec⟩
        refine (movingBoxConstraints_iff f n numVars mIdx hV1 mb _ _ x).mpr ?_ ineq hmb
        dsimp only
        rw [clampCut_val hk0_le, clampCut_val hk1_le, hxH, hxU, hxV]
        have hp0 := hpref _ (hcuts_c _ hk0_mem)
        have hp1 := hpref _ (hcuts_c _ hk1_mem)
        rw [satisfies_mkEq_iff, List.map_append, List.sum_append, hp0] at heqU
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hhK, huK, ↓reduceDIte, map_neg, map_mul, map_natCast, map_one, map_zero,
          neg_mul, one_mul, mul_assoc] at heqU
        rw [satisfies_mkEq_iff, List.map_append, List.sum_append, hp1] at heqV
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hhK, hvK, ↓reduceDIte, map_neg, map_natCast, map_one, map_zero,
          neg_mul, one_mul] at heqV
        rw [satisfies_mkEq_iff] at heqW
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hvK, huK, ↓reduceDIte, map_one, one_mul] at heqW
        simp only [VertexLP.Satisfies, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, evalRow_mkRow, mkRow_snd] at hbox hcnt
        rcases hbox with ⟨hb1, hb2, hb3, hb4⟩
        rcases hcnt with ⟨ha0, ha1, hb0, hb1'⟩
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hhK, huK, hvK, ↓reduceDIte, map_neg, map_sub, map_mul, map_one, map_zero,
          neg_mul, one_mul, mul_assoc] at hb1 hb2 hb3 hb4 ha0 ha1 hb0 hb1'
        have hcH' := (varCutIneqs_iff f hTK hhK c _ 1 y).mp hcH
        simp only [map_one, one_mul] at hcH'
        refine ⟨hcut_transfer (hcuts_c _ hk0_mem) ((varCutIneqs_iff f hTK hhK c _ _ y).mp hcGH),
          hcut_transfer (hcuts_c _ hk1_mem) hcH',
          by linarith, by linarith, heqW,
          by linarith, hb2, by linarith, hb4,
          by linarith, by linarith, by linarith, by linarith, ?_⟩
        rintro ⟨hmb0, hn1⟩
        have hcond : (decide (mb.b0 < 2) && decide (2 ≤ n + 1)) = true := by
          simp [hmb0, show 2 ≤ n + 1 by omega]
        rw [if_pos hcond] at hsec
        obtain ⟨t, htT, ha1', h1b⟩ := hc.exists_block (show 1 < n + 1 by omega)
        have hab : c.getD t 0 < c.getD (t + 1) 0 := lt_of_le_of_lt ha1' h1b
        have h1a : 1 ≤ c.getD t 0 := (hc.no_split h1c htT).resolve_left (by omega)
        have hrow := hsec (mkRow K [(3 * t + 1, 1), (3 * T + 3 * mIdx, -1)] 0)
          (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr htT, by
            rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hab, h1a⟩)]
            exact List.mem_singleton_self _⟩)
        rw [evalRow_mkRow] at hrow
        change _ ≤ f 0 at hrow
        have ht1K : 3 * t + 1 < K := by omega
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          ht1K, hhK, ↓reduceDIte, map_one, map_neg, one_mul, neg_mul, map_zero] at hrow
        have hbnd1 := (hblock_bnd ⟨t, htT⟩ ⟨1, by omega⟩ ha1' h1b).2
        linarith
      · refine ih (mIdx + 1) (cIdx + 2) (by omega) (by omega) (by omega) (fun r hr => ?_) hrest ineq htl
        have hr' := haux (3 + r) (by simp only [movingCount]; omega)
        have hi1 : n + 1 + 3 * (mIdx + 1) + r = n + 1 + 3 * mIdx + (3 + r) := by omega
        have hi2 : 3 * T + 3 * (mIdx + 1) + r = 3 * T + 3 * mIdx + (3 + r) := by omega
        simp only [hi1, hi2, hr']

private lemma reducedRegionIneqs_complete
    {n numVars T K : ℕ} {c cuts : List ℕ}
    (hc : CutPart T (n + 1) c)
    (hcuts_c : ∀ k ∈ cuts, k ∈ c) (hcuts_le : ∀ k ∈ cuts, k ≤ n + 1)
    (y : Fin K → ℝ) (x : Fin numVars → ℝ)
    (hTK : 3 * T ≤ K) (hnV : n + 1 ≤ numVars)
    (hanti : Antitone (fun i : Fin (n + 1) => x ⟨i.1, lt_of_lt_of_le i.2 hnV⟩))
    (hα : ∀ (t : Fin T) (hab : c.getD t.1 0 < c.getD (t.1 + 1) 0),
      y ⟨3 * t.1, by omega⟩ =
        x ⟨c.getD (t.1 + 1) 0 - 1, by have := hc.le_m (show t.1 + 1 ≤ T by omega); omega⟩)
    (hβ : ∀ (t : Fin T) (hab : c.getD t.1 0 < c.getD (t.1 + 1) 0),
      y ⟨3 * t.1 + 1, by omega⟩ =
        x ⟨c.getD t.1 0, by have := hc.le_m (show t.1 + 1 ≤ T by omega); omega⟩)
    (hW : ∀ t : Fin T, y ⟨3 * t.1 + 2, by omega⟩ =
      ∑ j ∈ Finset.Ico (c.getD t.1 0) (c.getD (t.1 + 1) 0),
        if hj : j < n + 1 then x ⟨j, by omega⟩ else 0) :
    ∀ (S : List RegionRule) (mIdx cIdx : ℕ)
      (hK : 3 * T + 3 * (mIdx + movingCount S) ≤ K)
      (hV : n + 1 + 3 * (mIdx + movingCount S) ≤ numVars)
      (hcIdx : cIdx + numCuts S ≤ cuts.length)
      (haux : ∀ r : ℕ, (hr : r < 3 * movingCount S) →
        y ⟨3 * T + 3 * mIdx + r, by omega⟩ = x ⟨n + 1 + 3 * mIdx + r, by omega⟩),
      (∀ ineq ∈ buildRegionConstraints n numVars mIdx cIdx S cuts,
        RatLP.evalLHS (Rat.castHom ℝ) ineq numVars x ≤ (Rat.castHom ℝ) ineq.rhs) →
      VertexLP.Satisfies (Rat.castHom ℝ) K
        (reducedRegionIneqs T K (n + 1) c mIdx cIdx S cuts) y := by
  let f : ℚ →+* ℝ := Rat.castHom ℝ
  have hpref : ∀ k ∈ c,
      ((prefWTerms T c k).map fun t => if h : t.1 < K then f t.2 * y ⟨t.1, h⟩ else 0).sum =
        ∑ j : Fin (n + 1), if j.1 < k then x ⟨j.1, lt_of_lt_of_le j.2 hnV⟩ else 0 := by
    intro k hk
    rw [evalTerms_prefWTerms f hTK c k y]
    have hs := hc.sum_blocks_prefix hk
      (fun j => if hj : j < n + 1 then x ⟨j, by omega⟩ else 0)
      (fun t => y ⟨3 * t.1 + 2, by omega⟩) hW
    rw [hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.2]
  have hcut_back : ∀ {k : ℕ} {θ : ℝ},
      (∀ j : Fin (n + 1),
        (j.1 < k → θ ≤ x ⟨j.1, lt_of_lt_of_le j.2 hnV⟩) ∧
        (k ≤ j.1 → x ⟨j.1, lt_of_lt_of_le j.2 hnV⟩ ≤ θ)) →
      ∀ t : Fin T, c.getD t.1 0 < c.getD (t.1 + 1) 0 →
        (c.getD (t.1 + 1) 0 ≤ k → θ ≤ y ⟨3 * t.1, by omega⟩) ∧
        (k ≤ c.getD t.1 0 → y ⟨3 * t.1 + 1, by omega⟩ ≤ θ) := by
    intro k θ hj t hab
    have hbm : c.getD (t.1 + 1) 0 ≤ n + 1 := hc.le_m (by omega)
    refine ⟨fun hbk => ?_, fun hka => ?_⟩
    · rw [hα t hab]
      exact (hj ⟨c.getD (t.1 + 1) 0 - 1, by omega⟩).1 (show c.getD (t.1 + 1) 0 - 1 < k by omega)
    · rw [hβ t hab]
      exact (hj ⟨c.getD t.1 0, by omega⟩).2 hka
  intro S
  induction S with
  | nil => intro _ _ _ _ _ _ _ _ h; cases h
  | cons r rest ih =>
    intro mIdx cIdx hK hV hcIdx haux hsat
    change VertexLP.Satisfies f K (reducedRegionIneqs T K (n + 1) c mIdx cIdx (r :: rest) cuts) y
    cases r with
    | fixed fb =>
      simp only [numCuts] at hcIdx
      simp only [movingCount] at hK hV
      simp only [buildRegionConstraints, List.mem_append] at hsat
      have hfb_sat : ∀ ineq ∈ fixedBoxConstraints n numVars fb
          (clampCut n (cuts.getD cIdx 0)) (clampCut n (cuts.getD (cIdx + 1) 0))
          (clampCut n (cuts.getD (cIdx + 2) 0)),
          RatLP.evalLHS f ineq numVars x ≤ f ineq.rhs :=
        fun ineq hi => hsat ineq (Or.inl hi)
      have hrest_sat := fun ineq hi => hsat ineq (Or.inr hi)
      have hk0_mem : cuts.getD cIdx 0 ∈ cuts := VertexLP.getD_mem_of_lt cuts 0 (by omega)
      have hk1_mem : cuts.getD (cIdx + 1) 0 ∈ cuts := VertexLP.getD_mem_of_lt cuts 0 (by omega)
      have hk2_mem : cuts.getD (cIdx + 2) 0 ∈ cuts := VertexLP.getD_mem_of_lt cuts 0 (by omega)
      have hfb := (fixedBoxConstraints_iff f n numVars hnV fb _ _ _ x).mp hfb_sat
      rw [clampCut_val (hcuts_le _ hk0_mem), clampCut_val (hcuts_le _ hk1_mem),
        clampCut_val (hcuts_le _ hk2_mem)] at hfb
      rcases hfb with ⟨hc1, hc2, hc3, hl, hU, hV', hm'⟩
      simp only [reducedRegionIneqs, satisfies_append]
      refine ⟨⟨⟨⟨(constCutIneqs_iff f hTK _ _ _ y).mpr (hcut_back hc1),
        (constCutIneqs_iff f hTK _ _ _ y).mpr (hcut_back hc2)⟩,
        (constCutIneqs_iff f hTK _ _ _ y).mpr (hcut_back hc3)⟩, ?_, ?_⟩,
        ih mIdx (cIdx + 3) hK hV (by omega) haux hrest_sat⟩
      · simp only [VertexLP.Satisfies, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, evalRow_mkRow, mkRow_snd, evalTerms_neg]
        change _ ≤ f _ ∧ _ ≤ f _ ∧ _ ≤ f _
        rw [hpref _ (hcuts_c _ hk0_mem), hpref _ (hcuts_c _ hk2_mem)]
        simp only [map_neg, map_add, map_mul, map_natCast]
        exact ⟨by linarith, by linarith, by linarith⟩
      · by_cases hβpos : 0 < fb.β
        · simp only [hβpos, ↓reduceIte, VertexLP.Satisfies, List.mem_singleton, forall_eq,
            evalRow_mkRow, mkRow_snd, evalTerms_neg]
          change _ ≤ f _
          rw [hpref _ (hcuts_c _ hk1_mem)]
          simp only [map_neg, map_add, map_mul, map_natCast]
          linarith [hm' hβpos]
        · simp [hβpos, VertexLP.Satisfies]
    | moving mb =>
      simp only [numCuts] at hcIdx
      simp only [movingCount] at hK hV
      simp only [buildRegionConstraints, List.mem_append] at hsat
      have hmb_sat : ∀ ineq ∈ movingBoxConstraints n numVars mIdx mb
          (clampCut n (cuts.getD cIdx 0)) (clampCut n (cuts.getD (cIdx + 1) 0)),
          RatLP.evalLHS f ineq numVars x ≤ f ineq.rhs :=
        fun ineq hi => hsat ineq (Or.inl hi)
      have hrest_sat := fun ineq hi => hsat ineq (Or.inr hi)
      have hk0_mem : cuts.getD cIdx 0 ∈ cuts := VertexLP.getD_mem_of_lt cuts 0 (by omega)
      have hk1_mem : cuts.getD (cIdx + 1) 0 ∈ cuts := VertexLP.getD_mem_of_lt cuts 0 (by omega)
      have hV1 : n + 1 + 3 * (mIdx + 1) ≤ numVars := by omega
      have hhK : 3 * T + 3 * mIdx < K := by omega
      have huK : 3 * T + 3 * mIdx + 1 < K := by omega
      have hvK : 3 * T + 3 * mIdx + 2 < K := by omega
      have hyH : y ⟨3 * T + 3 * mIdx, hhK⟩ = x ⟨n + 1 + 3 * mIdx, by omega⟩ :=
        haux 0 (by simp only [movingCount]; omega)
      have hyU : y ⟨3 * T + 3 * mIdx + 1, huK⟩ = x ⟨n + 1 + 3 * mIdx + 1, by omega⟩ :=
        haux 1 (by simp only [movingCount]; omega)
      have hyV : y ⟨3 * T + 3 * mIdx + 2, hvK⟩ = x ⟨n + 1 + 3 * mIdx + 2, by omega⟩ :=
        haux 2 (by simp only [movingCount]; omega)
      have hmb := (movingBoxConstraints_iff f n numVars mIdx hV1 mb _ _ x).mp hmb_sat
      dsimp only at hmb
      rw [clampCut_val (hcuts_le _ hk0_mem), clampCut_val (hcuts_le _ hk1_mem),
        ← hyH, ← hyU, ← hyV] at hmb
      rcases hmb with ⟨hcGH, hcH, hU, hV', hW', hb1, hb2, hb3, hb4, ha0, ha1, hb0, hb1', hsec⟩
      simp only [reducedRegionIneqs, satisfies_append]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨(varCutIneqs_iff f hTK hhK c _ _ y).mpr (hcut_back hcGH), ?_⟩,
        ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · refine (varCutIneqs_iff f hTK hhK c _ 1 y).mpr ?_
        simpa only [map_one, one_mul] using hcut_back hcH
      · rw [satisfies_mkEq_iff, List.map_append, List.sum_append, hpref _ (hcuts_c _ hk0_mem)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hhK, huK, ↓reduceDIte, map_neg, map_mul, map_natCast, map_one, map_zero,
          neg_mul, one_mul, mul_assoc]
        linarith
      · rw [satisfies_mkEq_iff, List.map_append, List.sum_append, hpref _ (hcuts_c _ hk1_mem)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hhK, hvK, ↓reduceDIte, map_neg, map_natCast, map_one, map_zero,
          neg_mul, one_mul]
        linarith
      · rw [satisfies_mkEq_iff]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hvK, huK, ↓reduceDIte, map_one, one_mul]
        exact hW'
      · simp only [VertexLP.Satisfies, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, evalRow_mkRow, mkRow_snd]
        change _ ≤ f _ ∧ _ ≤ f _ ∧ _ ≤ f _ ∧ _ ≤ f _
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hhK, huK, ↓reduceDIte, map_neg, map_one, neg_mul, one_mul]
        exact ⟨by linarith, hb2, by linarith, hb4⟩
      · simp only [VertexLP.Satisfies, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, evalRow_mkRow, mkRow_snd]
        change _ ≤ f _ ∧ _ ≤ f _ ∧ _ ≤ f _ ∧ _ ≤ f _
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hhK, huK, hvK, ↓reduceDIte, map_neg, map_sub, map_mul, map_one, map_zero,
          neg_mul, one_mul, mul_assoc]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · by_cases hcond : (decide (mb.b0 < 2) && decide (2 ≤ n + 1)) = true
        · rw [if_pos hcond]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hd1 : x ⟨1, by omega⟩ ≤ y ⟨3 * T + 3 * mIdx, hhK⟩ :=
            hsec ⟨hcond.1, by omega⟩
          intro row hrow
          rcases List.mem_flatMap.mp hrow with ⟨t, ht, hrow'⟩
          have htT : t < T := List.mem_range.mp ht
          by_cases htc : (decide (c.getD t 0 < c.getD (t + 1) 0) && decide (1 ≤ c.getD t 0)) = true
          · rw [if_pos htc, List.mem_singleton] at hrow'
            subst hrow'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at htc
            rw [evalRow_mkRow]
            change _ ≤ f 0
            have ht1K : 3 * t + 1 < K := by omega
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              ht1K, hhK, ↓reduceDIte, map_one, map_neg, one_mul, neg_mul, map_zero]
            have hbm : c.getD (t + 1) 0 ≤ n + 1 := hc.le_m (by omega)
            have hβt := hβ ⟨t, htT⟩ htc.1
            have hle1 : x ⟨c.getD t 0, by omega⟩ ≤ x ⟨1, by omega⟩ :=
              hanti (Fin.mk_le_mk.mpr htc.2 : (⟨1, by omega⟩ : Fin (n + 1)) ≤ ⟨c.getD t 0, by omega⟩)
            linarith
          · rw [if_neg htc] at hrow'; cases hrow'
        · rw [if_neg hcond]; intro _ h; cases h
      · refine ih (mIdx + 1) (cIdx + 2) (by omega) (by omega) (by omega) (fun r hr => ?_) hrest_sat
        have hr' := haux (3 + r) (by simp only [movingCount]; omega)
        have hi1 : n + 1 + 3 * (mIdx + 1) + r = n + 1 + 3 * mIdx + (3 + r) := by omega
        have hi2 : 3 * T + 3 * (mIdx + 1) + r = 3 * T + 3 * mIdx + (3 + r) := by omega
        simp only [hi1, hi2, hr']

private lemma frozenGridBox_bounds (b : FrozenGridBox) :
    0 ≤ b.H0 ∧ b.H1 ≤ 1 ∧ 0 ≤ b.U0 ∧ b.U1 ≤ 1 := by
  have hh : (b.hIdx.val : ℚ) + 1 ≤ 910000000 := by exact_mod_cast b.hIdx.isLt
  have hu : (b.uIdx.val : ℚ) + 1 ≤ 1000000000 := by exact_mod_cast b.uIdx.isLt
  have hh0 : (0 : ℚ) ≤ (b.hIdx.val : ℚ) := Nat.cast_nonneg _
  have hu0 : (0 : ℚ) ≤ (b.uIdx.val : ℚ) := Nat.cast_nonneg _
  simp only [FrozenGridBox.H0, FrozenGridBox.H1, FrozenGridBox.U0, FrozenGridBox.U1,
    frozenMinH, frozenGridSpacing]
  constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

private lemma moving_vars_in_unit {n numVars : ℕ} {cuts : List ℕ}
    (x : Fin numVars → ℝ) (hnV : n + 1 ≤ numVars)
    (hd_nn : ∀ i : Fin (n + 1), 0 ≤ x ⟨i.1, lt_of_lt_of_le i.2 hnV⟩)
    (hd_sum : ∑ i : Fin (n + 1), x ⟨i.1, lt_of_lt_of_le i.2 hnV⟩ = 1) :
    ∀ (S : List RegionRule) (mIdx cIdx : ℕ)
      (hV : n + 1 + 3 * (mIdx + movingCount S) ≤ numVars),
      (∀ ineq ∈ buildRegionConstraints n numVars mIdx cIdx S cuts,
        RatLP.evalLHS (Rat.castHom ℝ) ineq numVars x ≤ (Rat.castHom ℝ) ineq.rhs) →
      ∀ r : ℕ, (hr : r < 3 * movingCount S) →
        0 ≤ x ⟨n + 1 + 3 * mIdx + r, by omega⟩ ∧ x ⟨n + 1 + 3 * mIdx + r, by omega⟩ ≤ 1 := by
  intro S
  induction S with
  | nil => intro _ _ _ _ r hr; simp [movingCount] at hr
  | cons hd tl ih =>
    intro mIdx cIdx hV hsat r hr
    cases hd with
    | fixed fb =>
      simp only [movingCount] at hV hr
      exact ih mIdx (cIdx + 3) hV (fun ineq hi => hsat ineq (List.mem_append_right _ hi)) r hr
    | moving mb =>
      simp only [movingCount] at hV hr
      by_cases hr3 : r < 3
      · have hV1 : n + 1 + 3 * (mIdx + 1) ≤ numVars := by omega
        have hmb := (movingBoxConstraints_iff (Rat.castHom ℝ) n numVars mIdx hV1 mb
          (clampCut n (cuts.getD cIdx 0)) (clampCut n (cuts.getD (cIdx + 1) 0)) x).mp
          (fun ineq hi => hsat ineq (List.mem_append_left _ hi))
        dsimp only at hmb
        rcases hmb with ⟨_, hcH, _, hVeq, _, hH0, hH1, hU0, hU1, _⟩
        obtain ⟨gb1, gb2, gb3, gb4⟩ := frozenGridBox_bounds mb.box
        have g1 : (0 : ℝ) ≤ (mb.box.H0 : ℝ) := Rat.cast_nonneg.mpr gb1
        have g2 : (mb.box.H1 : ℝ) ≤ 1 := by exact_mod_cast gb2
        have g3 : (0 : ℝ) ≤ (mb.box.U0 : ℝ) := Rat.cast_nonneg.mpr gb3
        have g4 : (mb.box.U1 : ℝ) ≤ 1 := by exact_mod_cast gb4
        change (mb.box.H0 : ℝ) ≤ _ at hH0
        change _ ≤ (mb.box.H1 : ℝ) at hH1
        change (mb.box.U0 : ℝ) ≤ _ at hU0
        change _ ≤ (mb.box.U1 : ℝ) at hU1
        have hH_nn : 0 ≤ x ⟨n + 1 + 3 * mIdx, by omega⟩ := g1.trans hH0
        have hH_le : x ⟨n + 1 + 3 * mIdx, by omega⟩ ≤ 1 := hH1.trans g2
        have hU_nn : 0 ≤ x ⟨n + 1 + 3 * mIdx + 1, by omega⟩ := g3.trans hU0
        have hU_le : x ⟨n + 1 + 3 * mIdx + 1, by omega⟩ ≤ 1 := hU1.trans g4
        let d : Fin (n + 1) → ℝ := fun i => x ⟨i.1, lt_of_lt_of_le i.2 hnV⟩
        have hex : excess d (x ⟨n + 1 + 3 * mIdx, by omega⟩) =
            x ⟨n + 1 + 3 * mIdx + 2, by omega⟩ := by
          rw [excess_eq_cutSum d _ (clampCut n (cuts.getD (cIdx + 1) 0))
            (fun j hj => (hcH j).1 hj) (fun j hj => (hcH j).2 hj)]
          exact hVeq.symm
        have hV_nn : 0 ≤ x ⟨n + 1 + 3 * mIdx + 2, by omega⟩ := by
          rw [← hex]
          exact Finset.sum_nonneg fun j _ => le_max_right _ _
        have hV_le : x ⟨n + 1 + 3 * mIdx + 2, by omega⟩ ≤ 1 := by
          rw [← hex, ← hd_sum]
          refine Finset.sum_le_sum fun j _ => max_le ?_ (hd_nn j)
          dsimp only [d]; linarith
        interval_cases r
        · exact ⟨hH_nn, hH_le⟩
        · exact ⟨hU_nn, hU_le⟩
        · exact ⟨hV_nn, hV_le⟩
      · have hih := ih (mIdx + 1) (cIdx + 2) (by omega)
          (fun ineq hi => hsat ineq (List.mem_append_right _ hi)) (r - 3) (by omega)
        have hidx : n + 1 + 3 * (mIdx + 1) + (r - 3) = n + 1 + 3 * mIdx + r := by omega
        simpa only [hidx] using hih

/-! ### Section E: Antitone Block Sums and `reconstructD` -/

private lemma exists_split_Ico (g : ℕ → ℚ) {a b : ℕ} (hab : a ≤ b)
    (hanti : ∀ i j, a ≤ i → i ≤ j → j < b → g j ≤ g i) (θ : ℚ) :
    ∃ q, a ≤ q ∧ q ≤ b ∧
      (∀ j, a ≤ j → j < q → θ ≤ g j) ∧
      (∀ j, q ≤ j → j < b → g j ≤ θ) := by
  let s := (Finset.Ico a b).filter fun j => θ < g j
  have hs_le : s.card ≤ b - a := by
    simpa [Nat.card_Ico] using Finset.card_le_card (Finset.filter_subset _ (Finset.Ico a b))
  refine ⟨a + s.card, Nat.le_add_right _ _, by omega, fun j haj hjq => ?_, fun j hqj hjb => ?_⟩
  · by_contra hlt
    push_neg at hlt
    have hsub : s ⊆ Finset.Ico a j := by
      intro i hi
      obtain ⟨hiI, hiθ⟩ := Finset.mem_filter.mp hi
      obtain ⟨hai, hib⟩ := Finset.mem_Ico.mp hiI
      refine Finset.mem_Ico.mpr ⟨hai, ?_⟩
      by_contra hji
      have := hanti j i haj (Nat.le_of_not_lt hji) hib
      linarith
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    omega
  · by_contra hgt
    push_neg at hgt
    have hsub : Finset.Ico a (j + 1) ⊆ s := by
      intro i hi
      obtain ⟨hai, hij⟩ := Finset.mem_Ico.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hai, by omega⟩, ?_⟩
      exact lt_of_lt_of_le hgt (hanti i j hai (by omega) hjb)
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    omega

private def blockVal (m : ℕ) (c : List ℕ) (L R xs : List ℚ) (t j : ℕ) : ℚ :=
  let a := c.getD t 0
  let b := c.getD (t + 1) 0
  let α := xs.getD (3 * t) 0
  let β := xs.getD (3 * t + 1) 0
  let W := xs.getD (3 * t + 2) 0
  let idxs := (List.range m).filter (fun i => decide (a ≤ i) && decide (i < b))
  let sumLo := (idxs.map fun i => max (L.getD i 0) α).sum
  let sumHi := (idxs.map fun i => min (R.getD i 0) β).sum
  let lam := if sumHi == sumLo then 0 else (W - sumLo) / (sumHi - sumLo)
  let lo := max (L.getD j 0) α
  let hi := min (R.getD j 0) β
  lo + lam * (hi - lo)

private lemma reconstructD_spec_index {T m : ℕ} {c : List ℕ} (hc : CutPart T m c)
    (L R xs : List ℚ) :
    (reconstructD T m c L R xs).length = m ∧
    ∀ t < T, ∀ j, c.getD t 0 ≤ j → j < c.getD (t + 1) 0 →
      (reconstructD T m c L R xs).getD j 0 = blockVal m c L R xs t j := by
  let blk : ℕ → List ℚ := fun t =>
    ((List.range m).filter (fun j => decide (c.getD t 0 ≤ j) && decide (j < c.getD (t + 1) 0))).map
      (blockVal m c L R xs t)
  have hblk_eq : reconstructD T m c L R xs = (List.range T).flatMap blk := rfl
  have hblk_len : ∀ t < T, (blk t).length = c.getD (t + 1) 0 - c.getD t 0 := by
    intro t ht
    simp only [blk, List.length_map,
      filter_range_Ico (hc.mono (Nat.le_succ t) (by omega)) (hc.le_m (by omega)),
      List.length_range']
  have haux : ∀ r ≤ T,
      ((List.range r).flatMap blk).length = c.getD r 0 ∧
      ∀ t < r, ∀ j, c.getD t 0 ≤ j → j < c.getD (t + 1) 0 →
        ((List.range r).flatMap blk).getD j 0 = blockVal m c L R xs t j := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨by simp only [List.range_zero, List.flatMap_nil, List.length_nil, hc.first],
        fun _ ht => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨ih_len, ih_get⟩ := ih (by omega)
      have hmono : c.getD r 0 ≤ c.getD (r + 1) 0 := hc.mono (Nat.le_succ r) hr
      have hbm : c.getD (r + 1) 0 ≤ m := hc.le_m hr
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine ⟨by rw [List.length_append, ih_len, hblk_len r (by omega)]; omega, ?_⟩
      intro t ht j haj hjb
      by_cases htr : t < r
      · have hjlt : j < ((List.range r).flatMap blk).length := by
          rw [ih_len]
          exact lt_of_lt_of_le hjb (hc.mono (by omega) (by omega))
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt, ← List.getD_eq_getElem?_getD]
        exact ih_get t htr j haj hjb
      · have hteq : t = r := by omega
        subst hteq
        have hjge : ((List.range t).flatMap blk).length ≤ j := by rw [ih_len]; exact haj
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hjge, ih_len]
        simp only [blk, filter_range_Ico hmono hbm, List.getElem?_map]
        have hidx : j - c.getD t 0 < (List.range' (c.getD t 0) (c.getD (t + 1) 0 - c.getD t 0)).length := by
          rw [List.length_range']; omega
        rw [List.getElem?_eq_getElem hidx, List.getElem_range']
        simp only [Option.map_some, Option.getD_some, Nat.one_mul,
          show c.getD t 0 + (j - c.getD t 0) = j by omega]
  have hres := haux T le_rfl
  rw [hblk_eq]
  exact ⟨hres.1.trans hc.last, hres.2⟩

/-! ### Section F: Properties of `lowerBounds` and `upperBounds` -/

private lemma lowerBounds_getD (S : List RegionRule) (exceptionalTop : Bool) (ps : List ℚ)
    {j : ℕ} (hj : j < ps.length) :
    (lowerBounds S exceptionalTop ps).getD j 0 =
      if exceptionalTop && j == 0 then capMQ else invCurveMax S (ps.getD j 0) := by
  simp only [lowerBounds, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some]

private lemma upperBounds_getD (exceptionalTop : Bool) (ps : List ℚ)
    {j : ℕ} (hj : j < ps.length) :
    (upperBounds exceptionalTop ps).getD j 0 =
      if exceptionalTop && j == 0 then capMQ else min capMQ (ps.getD j 0 / deltaQ) := by
  simp only [upperBounds, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some]

private lemma bounds_props (S : List RegionRule) (hSne : S ≠ []) (hSval : ∀ r ∈ S, r.Valid)
    (exceptionalTop : Bool) (inp : SortedSimplexInput)
    (hLR : ∀ j < inp.n + 1,
      (lowerBounds S exceptionalTop (List.ofFn inp.p)).getD j 0 ≤
      (upperBounds exceptionalTop (List.ofFn inp.p)).getD j 0) :
    let L := lowerBounds S exceptionalTop (List.ofFn inp.p)
    let R := upperBounds exceptionalTop (List.ofFn inp.p)
    (∀ j < inp.n + 1, 0 ≤ L.getD j 0 ∧ R.getD j 0 ≤ capMQ) ∧
    (∀ i j, i ≤ j → j < inp.n + 1 → L.getD j 0 ≤ L.getD i 0) ∧
    (∀ i j, i ≤ j → j < inp.n + 1 → R.getD j 0 ≤ R.getD i 0) := by
  intro L R
  have hplen : (List.ofFn inp.p).length = inp.n + 1 := by simp
  have hpget : ∀ k (hk : k < inp.n + 1), (List.ofFn inp.p).getD k 0 = inp.p ⟨k, hk⟩ :=
    fun k hk => getD_ofFn inp.p 0 ⟨k, hk⟩
  have h0cap : ∀ j < inp.n + 1, 0 ≤ L.getD j 0 ∧ R.getD j 0 ≤ capMQ := by
    intro j hj
    rw [show L = lowerBounds S exceptionalTop (List.ofFn inp.p) from rfl,
      show R = upperBounds exceptionalTop (List.ofFn inp.p) from rfl,
      lowerBounds_getD _ _ _ (by rw [hplen]; exact hj),
      upperBounds_getD _ _ (by rw [hplen]; exact hj),
      hpget j hj]
    split_ifs
    · exact ⟨capMQ_pos.le, le_rfl⟩
    · exact ⟨invCurveMax_nonneg S hSval _ (inp.p_nonneg ⟨j, hj⟩), min_le_left _ _⟩
  refine ⟨h0cap, fun i j hij hj => ?_, fun i j hij hj => ?_⟩
  · have hi : i < inp.n + 1 := lt_of_le_of_lt hij hj
    by_cases htop : exceptionalTop = true ∧ i = 0
    · rcases htop with ⟨rfl, rfl⟩
      have hL0 : L.getD 0 0 = capMQ := by
        simp only [L, lowerBounds_getD _ _ _ (by rw [hplen]; exact hi),
          beq_self_eq_true, Bool.and_self, ↓reduceIte]
      rw [hL0]
      exact (hLR j hj).trans (h0cap j hj).2
    · have hti : (exceptionalTop && i == 0) = false := by
        cases exceptionalTop <;> simp at htop ⊢; exact htop
      have htj : (exceptionalTop && j == 0) = false := by
        cases exceptionalTop <;> simp at htop ⊢; omega
      simp only [L, lowerBounds_getD _ _ _ (by rw [hplen]; exact hi),
        lowerBounds_getD _ _ _ (by rw [hplen]; exact hj),
        hti, htj, Bool.false_eq_true, ↓reduceIte, hpget i hi, hpget j hj]
      exact invCurveMax_mono S hSne hSval (inp.p_nonneg ⟨j, hj⟩)
        (inp.p_anti (Fin.mk_le_mk.mpr hij))
  · have hi : i < inp.n + 1 := lt_of_le_of_lt hij hj
    by_cases htop : exceptionalTop = true ∧ i = 0
    · rcases htop with ⟨rfl, rfl⟩
      have hR0 : R.getD 0 0 = capMQ := by
        simp only [R, upperBounds_getD _ _ (by rw [hplen]; exact hi),
          beq_self_eq_true, Bool.and_self, ↓reduceIte]
      rw [hR0]
      exact (h0cap j hj).2
    · have hti : (exceptionalTop && i == 0) = false := by
        cases exceptionalTop <;> simp at htop ⊢; exact htop
      have htj : (exceptionalTop && j == 0) = false := by
        cases exceptionalTop <;> simp at htop ⊢; omega
      simp only [R, upperBounds_getD _ _ (by rw [hplen]; exact hi),
        upperBounds_getD _ _ (by rw [hplen]; exact hj),
        hti, htj, Bool.false_eq_true, ↓reduceIte, hpget i hi, hpget j hj]
      refine min_le_min_left capMQ ?_
      exact div_le_div_of_nonneg_right (inp.p_anti (Fin.mk_le_mk.mpr hij)) deltaQ_pos.le

/-! ### Section G: Soundness and Completeness of `solveRegion` -/

private lemma reducedIneqs_box (S : List RegionRule) (m : ℕ) (L R : List ℚ) (cuts : List ℕ)
    (y : Fin (3 * (numCuts S + 2) + 3 * movingCount S) → ℝ)
    (hsat : VertexLP.Satisfies (Rat.castHom ℝ) _ (reducedIneqs S m L R cuts) y) :
    ∀ j, 0 ≤ y j ∧ y j ≤ 1 := by
  intro j
  let K := 3 * (numCuts S + 2) + 3 * movingCount S
  simp only [reducedIneqs, satisfies_append] at hsat
  have hbox := hsat.1.1.1.1.1
  have h1 := hbox (mkRow K [(j.1, -1)] 0)
    (List.mem_flatMap.mpr ⟨j.1, List.mem_range.mpr j.2, List.mem_cons_self⟩)
  have h2 := hbox (mkRow K [(j.1, 1)] 1)
    (List.mem_flatMap.mpr ⟨j.1, List.mem_range.mpr j.2,
      List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)
  rw [evalRow_mkRow] at h1 h2
  change _ ≤ (Rat.castHom ℝ) 0 at h1
  change _ ≤ (Rat.castHom ℝ) 1 at h2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    j.2, ↓reduceDIte, map_neg, map_one, map_zero, neg_mul, one_mul] at h1 h2
  exact ⟨by linarith, h2⟩

private lemma solveRegion_sound (S : List RegionRule) (hSne : S ≠ []) (hSval : ∀ r ∈ S, r.Valid)
    (exceptionalTop : Bool) (inp : SortedSimplexInput) {dList : List ℚ}
    (hsol : solveRegion S exceptionalTop (List.ofFn inp.p) = some dList) :
    dList.length = inp.n + 1 ∧
    ∃ cstrs ∈ enumRegionConstraints inp.n (inp.n + 1 + 3 * movingCount S) 0 S,
      ∃ x : Fin (inp.n + 1 + 3 * movingCount S) → ℚ,
        (⟨inp.n + 1 + 3 * movingCount S,
          simplexAndCurveConstraints inp.n (inp.n + 1 + 3 * movingCount S) S exceptionalTop inp.p ++
            cstrs⟩ : RatLP).FeasibleRat x ∧
        ∀ i : Fin (inp.n + 1),
          dList.getD i.1 0 = x ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩ := by
  let ps := List.ofFn inp.p
  let m := inp.n + 1
  let T := numCuts S + 2
  let K := 3 * T + 3 * movingCount S
  let L := lowerBounds S exceptionalTop ps
  let R := upperBounds exceptionalTop ps
  have hplen : ps.length = m := by simp [ps, m]
  have hsol' : (if checkPreOk exceptionalTop ps L R then
      (VertexLP.allTuples (List.range (ps.length + 1)) (numCuts S)).findSome? fun cuts =>
        match VertexLP.solveBoundedLP K (reducedIneqs S ps.length L R cuts) with
        | none => none
        | some xs => some (reconstructD T ps.length (sortNats ([0, 1, ps.length] ++ cuts)) L R xs)
    else none) = some dList := hsol
  rw [hplen] at hsol'
  split_ifs at hsol' with hpre
  simp only [checkPreOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.all_eq_true, List.mem_range, hplen] at hpre
  rcases hpre with ⟨hpre_top, hLR⟩
  obtain ⟨h0cap, hL_anti, hR_anti⟩ := bounds_props S hSne hSval exceptionalTop inp hLR
  obtain ⟨cuts, hcuts_mem, hmatch⟩ := List.exists_of_findSome?_eq_some hsol'
  obtain ⟨hcuts_len, hcuts_range⟩ := (VertexLP.mem_allTuples_iff _ _ _).mp hcuts_mem
  have hcuts_le : ∀ k ∈ cuts, k ≤ m := by
    intro k hk
    have := List.mem_range.mp (hcuts_range k hk)
    omega
  cases hlp : VertexLP.solveBoundedLP K (reducedIneqs S m L R cuts) with
  | none =>
    rw [hlp] at hmatch; cases hmatch
  | some xs =>
    rw [hlp] at hmatch
    simp only [Option.some.injEq] at hmatch
    subst hmatch
    obtain ⟨_, hsat⟩ := VertexLP.solveBoundedLP_sound hlp
    let c := sortNats ([0, 1, m] ++ cuts)
    have hc : CutPart T m c := cutPart_sortNats (by omega) hcuts_len hcuts_le
    have h1c : 1 ∈ c := mem_sortNats_iff.mpr (by simp)
    have hcuts_c : ∀ k ∈ cuts, k ∈ c := fun k hk => mem_sortNats_iff.mpr (by simp [hk])
    let y : Fin K → ℚ := fun j => xs.getD j.1 0
    have hTK : 3 * T ≤ K := Nat.le_add_right _ _
    simp only [reducedIneqs, satisfies_append] at hsat
    simp only [show numCuts S + 2 = T from rfl, show 3 * T + 3 * movingCount S = K from rfl,
      show sortNats ([0, 1, m] ++ cuts) = c from rfl] at hsat
    rcases hsat with ⟨⟨⟨⟨⟨_, hord1⟩, hord2⟩, htot⟩, hblk⟩, hreg⟩
    have hαβ : ∀ t < T, xs.getD (3 * t) 0 ≤ xs.getD (3 * t + 1) 0 := by
      intro t ht
      have hr := hord1 (mkRow K [(3 * t, 1), (3 * t + 1, -1)] 0)
        (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
      rw [evalRow_mkRow] at hr
      change _ ≤ (0 : ℚ) at hr
      have h0 : 3 * t < K := by omega
      have h1 : 3 * t + 1 < K := by omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        h0, h1, ↓reduceDIte, RingHom.id_apply, one_mul, neg_mul] at hr
      linarith
    have hβα_step : ∀ t, t + 1 < T → xs.getD (3 * (t + 1) + 1) 0 ≤ xs.getD (3 * t) 0 := by
      intro t ht
      have hr := hord2 (mkRow K [(3 * (t + 1) + 1, 1), (3 * t, -1)] 0)
        (List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩)
      rw [evalRow_mkRow] at hr
      change _ ≤ (0 : ℚ) at hr
      have h0 : 3 * t < K := by omega
      have h1 : 3 * (t + 1) + 1 < K := by omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        h0, h1, ↓reduceDIte, RingHom.id_apply, one_mul, neg_mul] at hr
      linarith
    have hβα : ∀ t₁ t₂, t₁ < t₂ → t₂ < T →
        xs.getD (3 * t₂ + 1) 0 ≤ xs.getD (3 * t₁) 0 := by
      intro t₁ t₂ h12
      induction t₂ with
      | zero => omega
      | succ t₂ ih =>
        intro ht2
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h12) with rfl | hlt
        · exact hβα_step t₁ ht2
        · exact (hβα_step t₂ ht2).trans ((hαβ t₂ (by omega)).trans (ih hlt (by omega)))
    have hW_sum : ∑ t : Fin T, xs.getD (3 * t.1 + 2) 0 = 1 := by
      rw [satisfies_mkEq_iff] at htot
      have hmap : (((List.range T).map fun t => (3 * t + 2, (1 : ℚ))).map
          (fun t => if h : t.1 < K then (RingHom.id ℚ) t.2 * xs.getD t.1 0 else 0)).sum =
          ((List.range T).map fun t => xs.getD (3 * t + 2) 0).sum := by
        rw [List.map_map]
        congr 1
        refine List.map_congr_left fun t ht => ?_
        have htT : t < T := List.mem_range.mp ht
        have h2 : 3 * t + 2 < K := by omega
        simp only [Function.comp_def, h2, ↓reduceDIte, RingHom.id_apply, one_mul]
      rw [hmap, VertexLP.sum_range_eq_fin] at htot
      simpa using htot
    -- Per-block properties of `blockVal`
    have hblock_props : ∀ t < T,
        let a := c.getD t 0
        let b := c.getD (t + 1) 0
        let α := xs.getD (3 * t) 0
        let β := xs.getD (3 * t + 1) 0
        let W := xs.getD (3 * t + 2) 0
        (∀ j, a ≤ j → j < b →
          L.getD j 0 ≤ blockVal m c L R xs t j ∧
          blockVal m c L R xs t j ≤ R.getD j 0 ∧
          α ≤ blockVal m c L R xs t j ∧
          blockVal m c L R xs t j ≤ β) ∧
        (∀ i j, a ≤ i → i ≤ j → j < b →
          blockVal m c L R xs t j ≤ blockVal m c L R xs t i) ∧
        (∑ j ∈ Finset.Ico a b, blockVal m c L R xs t j = W) := by
      intro t ht a b α β W
      have hab_le : a ≤ b := hc.mono (Nat.le_succ t) (by omega)
      have hbm : b ≤ m := hc.le_m (by omega)
      have h0K : 3 * t < K := by omega
      have h1K : 3 * t + 1 < K := by omega
      have h2K : 3 * t + 2 < K := by omega
      have hq_ineq : ∀ q, a ≤ q → q ≤ b →
          (∑ j ∈ Finset.Ico a q, L.getD j 0) + ((b - q : ℕ) : ℚ) * α ≤ W ∧
          W ≤ ((q - a : ℕ) : ℚ) * β + ∑ j ∈ Finset.Ico q b, R.getD j 0 := by
        intro q haq hqb
        have hqm : q ∈ (List.range (m + 1)).filter (fun q => decide (a ≤ q) && decide (q ≤ b)) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
            by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨haq, hqb⟩⟩
        let prefL := (((List.range m).filter (fun j => decide (a ≤ j) && decide (j < q))).map
          (fun j => L.getD j 0)).sum
        let suffR := (((List.range m).filter (fun j => decide (q ≤ j) && decide (j < b))).map
          (fun j => R.getD j 0)).sum
        have hprefL : prefL = ∑ j ∈ Finset.Ico a q, L.getD j 0 :=
          sum_filter_range_Ico haq (by omega) _
        have hsuffR : suffR = ∑ j ∈ Finset.Ico q b, R.getD j 0 :=
          sum_filter_range_Ico hqb hbm _
        have hr1 := hblk (mkRow K [(3 * t, ((b - q : ℕ) : ℚ)), (3 * t + 2, -1)] (-prefL))
          (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht,
            List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hqm, List.mem_cons_self⟩)⟩)
        have hr2 := hblk (mkRow K [(3 * t + 2, 1), (3 * t + 1, -((q - a : ℕ) : ℚ))] suffR)
          (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht,
            List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hqm,
              List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)⟩)
        rw [evalRow_mkRow] at hr1 hr2
        change _ ≤ -prefL at hr1
        change _ ≤ suffR at hr2
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          h0K, h1K, h2K, ↓reduceDIte, RingHom.id_apply, one_mul, neg_mul] at hr1 hr2
        rw [hprefL] at hr1; rw [hsuffR] at hr2
        exact ⟨by linarith, by linarith⟩
      let lo : ℕ → ℚ := fun j => max (L.getD j 0) α
      let hi : ℕ → ℚ := fun j => min (R.getD j 0) β
      let idxs := (List.range m).filter (fun i => decide (a ≤ i) && decide (i < b))
      let sumLo := (idxs.map lo).sum
      let sumHi := (idxs.map hi).sum
      have hsumLo_eq : sumLo = ∑ j ∈ Finset.Ico a b, lo j :=
        sum_filter_range_Ico hab_le hbm lo
      have hsumHi_eq : sumHi = ∑ j ∈ Finset.Ico a b, hi j :=
        sum_filter_range_Ico hab_le hbm hi
      have hsumLo_le : sumLo ≤ W := by
        obtain ⟨q, haq, hqb, hq1, hq2⟩ := exists_split_Ico (fun j => L.getD j 0) hab_le
          (fun i j _ hij hjb => hL_anti i j hij (lt_of_lt_of_le hjb hbm)) α
        rw [hsumLo_eq, ← Finset.sum_Ico_consecutive lo haq hqb]
        have hs1 : ∑ j ∈ Finset.Ico a q, lo j = ∑ j ∈ Finset.Ico a q, L.getD j 0 :=
          Finset.sum_congr rfl fun j hj =>
            max_eq_left (hq1 j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)
        have hs2 : ∑ j ∈ Finset.Ico q b, lo j = ((b - q : ℕ) : ℚ) * α := by
          calc ∑ j ∈ Finset.Ico q b, lo j = ∑ _j ∈ Finset.Ico q b, α :=
                Finset.sum_congr rfl fun j hj =>
                  max_eq_right (hq2 j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)
            _ = ((b - q : ℕ) : ℚ) * α := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        rw [hs1, hs2]
        exact (hq_ineq q haq hqb).1
      have hW_le_sumHi : W ≤ sumHi := by
        obtain ⟨q, haq, hqb, hq1, hq2⟩ := exists_split_Ico (fun j => R.getD j 0) hab_le
          (fun i j _ hij hjb => hR_anti i j hij (lt_of_lt_of_le hjb hbm)) β
        rw [hsumHi_eq, ← Finset.sum_Ico_consecutive hi haq hqb]
        have hs1 : ∑ j ∈ Finset.Ico a q, hi j = ((q - a : ℕ) : ℚ) * β := by
          calc ∑ j ∈ Finset.Ico a q, hi j = ∑ _j ∈ Finset.Ico a q, β :=
                Finset.sum_congr rfl fun j hj =>
                  min_eq_right (hq1 j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)
            _ = ((q - a : ℕ) : ℚ) * β := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hs2 : ∑ j ∈ Finset.Ico q b, hi j = ∑ j ∈ Finset.Ico q b, R.getD j 0 :=
          Finset.sum_congr rfl fun j hj =>
            min_eq_left (hq2 j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)
        rw [hs1, hs2]
        exact (hq_ineq q haq hqb).2
      let lam : ℚ := if sumHi == sumLo then 0 else (W - sumLo) / (sumHi - sumLo)
      have hlam_nn : 0 ≤ lam := by
        dsimp only [lam]
        split_ifs with heq
        · exact le_rfl
        · have hne : sumHi ≠ sumLo := fun h => heq (beq_iff_eq.mpr h)
          exact div_nonneg (by linarith) (by linarith)
      have hlam_le : lam ≤ 1 := by
        dsimp only [lam]
        split_ifs with heq
        · norm_num
        · have hne : sumHi ≠ sumLo := fun h => heq (beq_iff_eq.mpr h)
          have hpos : 0 < sumHi - sumLo :=
            sub_pos.mpr (lt_of_le_of_ne (hsumLo_le.trans hW_le_sumHi) hne.symm)
          rw [div_le_one hpos]
          linarith
      have hbv : ∀ j, blockVal m c L R xs t j = lo j + lam * (hi j - lo j) := fun _ => rfl
      refine ⟨fun j haj hjb => ?_, fun i j hai hij hjb => ?_, ?_⟩
      · have hab : a < b := lt_of_le_of_lt haj hjb
        have hLa : L.getD a 0 ≤ β := by
          have hr := hblk (mkRow K [(3 * t + 1, -1)] (-(L.getD a 0)))
            (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht,
              List.mem_append_left _ (by
                rw [if_pos (show c.getD t 0 < c.getD (t + 1) 0 from hab)]
                exact List.mem_cons_self)⟩)
          rw [evalRow_mkRow] at hr
          change _ ≤ -(L.getD a 0) at hr
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            h1K, ↓reduceDIte, RingHom.id_apply, neg_mul, one_mul] at hr
          linarith
        have hRb : α ≤ R.getD (b - 1) 0 := by
          have hr := hblk (mkRow K [(3 * t, 1)] (R.getD (b - 1) 0))
            (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht,
              List.mem_append_left _ (by
                rw [if_pos (show c.getD t 0 < c.getD (t + 1) 0 from hab)]
                exact List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩)
          rw [evalRow_mkRow] at hr
          change _ ≤ R.getD (b - 1) 0 at hr
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            h0K, ↓reduceDIte, RingHom.id_apply, one_mul] at hr
          exact hr
        have hjm : j < m := lt_of_lt_of_le hjb hbm
        have hlohi : lo j ≤ hi j :=
          max_le (le_min (hLR j hjm) ((hL_anti a j haj hjm).trans hLa))
            (le_min (hRb.trans (hR_anti j (b - 1) (by omega) (by omega))) (hαβ t ht))
        have hge : lo j ≤ blockVal m c L R xs t j := by
          rw [hbv]; nlinarith
        have hle : blockVal m c L R xs t j ≤ hi j := by
          rw [hbv]; nlinarith
        exact ⟨(le_max_left _ _).trans hge, hle.trans (min_le_left _ _),
          (le_max_right _ _).trans hge, hle.trans (min_le_right _ _)⟩
      · have hjm : j < m := lt_of_lt_of_le hjb hbm
        have hlo_le : lo j ≤ lo i := max_le_max_right α (hL_anti i j hij hjm)
        have hhi_le : hi j ≤ hi i := min_le_min_right β (hR_anti i j hij hjm)
        rw [hbv i, hbv j]
        nlinarith
      · simp_rw [hbv]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          ← hsumLo_eq, ← hsumHi_eq]
        dsimp only [lam]
        split_ifs with heq
        · have h' : sumHi = sumLo := beq_iff_eq.mp heq
          linarith
        · have hne : sumHi - sumLo ≠ 0 := sub_ne_zero.mpr (fun h => heq (beq_iff_eq.mpr h))
          rw [div_mul_cancel₀ _ hne]; ring
    obtain ⟨hd_len, hd_get⟩ := reconstructD_spec_index hc L R xs
    let dList' := reconstructD T m c L R xs
    let numVars := m + 3 * movingCount S
    let x : Fin numVars → ℚ := fun k =>
      if k.1 < m then dList'.getD k.1 0 else xs.getD (3 * T + (k.1 - m)) 0
    have hxd : ∀ i : Fin m, x ⟨i.1, by omega⟩ = dList'.getD i.1 0 := fun i => by
      simp only [x, i.2, ↓reduceIte]
    have hblock_bnd : ∀ (t : Fin T) (j : Fin m),
        c.getD t.1 0 ≤ j.1 → j.1 < c.getD (t.1 + 1) 0 →
        y ⟨3 * t.1, by omega⟩ ≤ x ⟨j.1, by omega⟩ ∧
        x ⟨j.1, by omega⟩ ≤ y ⟨3 * t.1 + 1, by omega⟩ := by
      intro t j haj hjb
      rw [hxd j, hd_get t.1 t.2 j.1 haj hjb]
      have hp := (hblock_props t.1 t.2).1 j.1 haj hjb
      exact ⟨hp.2.2.1, hp.2.2.2⟩
    have hW_eq : ∀ t : Fin T, y ⟨3 * t.1 + 2, by omega⟩ =
        ∑ j ∈ Finset.Ico (c.getD t.1 0) (c.getD (t.1 + 1) 0),
          if hj : j < m then x ⟨j, by omega⟩ else 0 := by
      intro t
      have hbm : c.getD (t.1 + 1) 0 ≤ m := hc.le_m (by omega)
      rw [show y ⟨3 * t.1 + 2, by omega⟩ = xs.getD (3 * t.1 + 2) 0 from rfl,
        ← (hblock_props t.1 t.2).2.2]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨haj, hjb⟩ := Finset.mem_Ico.mp hj
      have hjm : j < m := lt_of_lt_of_le hjb hbm
      simp only [hjm, ↓reduceDIte]
      rw [hxd ⟨j, hjm⟩, hd_get t.1 t.2 j haj hjb]
    have hd_LR : ∀ i : Fin m, L.getD i.1 0 ≤ dList'.getD i.1 0 ∧
        dList'.getD i.1 0 ≤ R.getD i.1 0 := by
      intro i
      obtain ⟨t, ht, hai, hib⟩ := hc.exists_block i.2
      rw [hd_get t ht i.1 hai hib]
      have hp := (hblock_props t ht).1 i.1 hai hib
      exact ⟨hp.1, hp.2.1⟩
    have hd_anti : Antitone (fun i : Fin m => x ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) := by
      intro i j hij
      dsimp only
      rw [hxd i, hxd j]
      obtain ⟨t₁, ht₁, ha₁, hb₁⟩ := hc.exists_block i.2
      obtain ⟨t₂, ht₂, ha₂, hb₂⟩ := hc.exists_block j.2
      rw [hd_get t₁ ht₁ i.1 ha₁ hb₁, hd_get t₂ ht₂ j.1 ha₂ hb₂]
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact ((hblock_props t₂ ht₂).1 j.1 ha₂ hb₂).2.2.2.trans
          ((hβα t₁ t₂ hlt ht₂).trans ((hblock_props t₁ ht₁).1 i.1 ha₁ hb₁).2.2.1)
      · exact (hblock_props t₁ ht₁).2.1 i.1 j.1 ha₁ hij hb₂
      · exfalso
        have : c.getD (t₂ + 1) 0 ≤ c.getD t₁ 0 := hc.mono (by omega) (by omega)
        have : i.1 ≤ j.1 := hij
        omega
    have hd_sum : ∑ i : Fin m, x ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩ = 1 := by
      have hs := hc.sum_blocks (fun j => if hj : j < m then x ⟨j, by omega⟩ else 0)
      have h1 : ∑ t : Fin T, ∑ j ∈ Finset.Ico (c.getD t.1 0) (c.getD (t.1 + 1) 0),
          (if hj : j < m then x ⟨j, by omega⟩ else 0) =
          ∑ t : Fin T, xs.getD (3 * t.1 + 2) 0 :=
        Finset.sum_congr rfl fun t _ => (hW_eq t).symm
      rw [h1, hW_sum, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range] at hs
      exact (Finset.sum_congr rfl fun j _ => by rw [dif_pos j.2]).trans hs.symm
    refine ⟨hd_len, buildRegionConstraints inp.n numVars 0 0 S cuts,
      buildRegionConstraints_mem inp.n numVars S 0 0 cuts, x, ?_, fun i => (hxd i).symm⟩
    intro ineq hineq
    rcases List.mem_append.mp hineq with hbase | hcs
    · refine (simplexAndCurveConstraints_iff (RingHom.id ℚ) inp.n numVars
        (Nat.le_add_right _ _) S exceptionalTop inp.p x).mpr ?_ ineq hbase
      simp only [RingHom.id_apply]
      refine ⟨fun i => by rw [hxd i]; exact (h0cap i.1 i.2).1.trans (hd_LR i).1,
        hd_sum, hd_anti,
        fun i => by rw [hxd i]; exact (hd_LR i).2.trans (h0cap i.1 i.2).2,
        fun i => ?_⟩
      have hLi := lowerBounds_getD S exceptionalTop ps (by rw [hplen]; exact i.2)
      have hRi := upperBounds_getD exceptionalTop ps (by rw [hplen]; exact i.2)
      have hpi : ps.getD i.1 0 = inp.p i := getD_ofFn inp.p 0 i
      have hdi := hd_LR i
      rw [show L.getD i.1 0 = _ from hLi, show R.getD i.1 0 = _ from hRi, hpi] at hdi
      split_ifs at hdi ⊢ with htop
      · simp only [Bool.and_eq_true, beq_iff_eq] at htop
        have hi0 : i = 0 := Fin.ext htop.2
        subst hi0
        have hd0 : dList'.getD 0 0 = capMQ := le_antisymm hdi.2 hdi.1
        have hp0_b : deltaQ * capMQ ≤ inp.p 0 ∧ inp.p 0 ≤ 1 := by
          rcases hpre_top with hf | ht
          · simp [htop.1] at hf
          · rwa [show ps.getD 0 0 = inp.p 0 from getD_ofFn inp.p 0 0] at ht
        have hx0 : x ⟨(0 : Fin (inp.n + 1)).1, lt_of_lt_of_le (0 : Fin (inp.n + 1)).2 (Nat.le_add_right _ _)⟩ = capMQ := by
          rw [hxd 0]; exact hd0
        exact ⟨hx0, by rw [hx0]; exact hp0_b.1, hp0_b.2⟩
      · rw [hxd i]
        refine ⟨?_, hdi.1⟩
        have hle : dList'.getD i.1 0 ≤ inp.p i / deltaQ := hdi.2.trans (min_le_right _ _)
        rw [le_div_iff₀ deltaQ_pos, mul_comm] at hle
        exact hle
    · refine reducedRegionIneqs_sound (RingHom.id ℚ) hc h1c hcuts_c hcuts_le y x hTK
        (Nat.le_add_right _ _) hblock_bnd hW_eq S 0 0 (by simp [K])
        (by simp only [Nat.zero_add]; exact le_rfl)
        (by simp [hcuts_len]) (fun r hr => ?_) hreg ineq hcs
      simp only [Nat.mul_zero, Nat.add_zero, x, y]
      rw [if_neg (show ¬ (m + r < m) by omega), Nat.add_sub_cancel_left]

private lemma solveRegion_complete (S : List RegionRule) (exceptionalTop : Bool)
    (inp : SortedSimplexInput) {cstrs : List RatLinIneq}
    (hcstrs : cstrs ∈ enumRegionConstraints inp.n (inp.n + 1 + 3 * movingCount S) 0 S)
    (x : Fin (inp.n + 1 + 3 * movingCount S) → ℝ)
    (hfeas : (⟨inp.n + 1 + 3 * movingCount S,
      simplexAndCurveConstraints inp.n (inp.n + 1 + 3 * movingCount S) S exceptionalTop inp.p ++
        cstrs⟩ : RatLP).FeasibleReal x) :
    ∃ dList, solveRegion S exceptionalTop (List.ofFn inp.p) = some dList := by
  let ps := List.ofFn inp.p
  let m := inp.n + 1
  let T := numCuts S + 2
  let K := 3 * T + 3 * movingCount S
  let numVars := m + 3 * movingCount S
  let L := lowerBounds S exceptionalTop ps
  let R := upperBounds exceptionalTop ps
  have hplen : ps.length = m := by simp [ps, m]
  have hnV : m ≤ numVars := Nat.le_add_right _ _
  have hTK : 3 * T ≤ K := Nat.le_add_right _ _
  have hbase : ∀ ineq ∈ simplexAndCurveConstraints inp.n numVars S exceptionalTop inp.p,
      RatLP.evalLHS (Rat.castHom ℝ) ineq numVars x ≤ (Rat.castHom ℝ) ineq.rhs :=
    fun ineq hi => hfeas ineq (List.mem_append_left _ hi)
  have hcs_sat : ∀ ineq ∈ cstrs,
      RatLP.evalLHS (Rat.castHom ℝ) ineq numVars x ≤ (Rat.castHom ℝ) ineq.rhs :=
    fun ineq hi => hfeas ineq (List.mem_append_right _ hi)
  obtain ⟨hd_nn, hd_sum, hd_anti, hd_cap, hd_curve⟩ :=
    (simplexAndCurveConstraints_iff (Rat.castHom ℝ) inp.n numVars hnV S exceptionalTop inp.p x).mp hbase
  let d : Fin m → ℝ := fun i => x ⟨i.1, lt_of_lt_of_le i.2 hnV⟩
  have hd_le1 : ∀ i : Fin m, d i ≤ 1 := fun i => by
    calc d i ≤ ∑ j : Fin m, d j := Finset.single_le_sum (fun j _ => hd_nn j) (Finset.mem_univ i)
      _ = 1 := hd_sum
  have hd_LR : ∀ i : Fin m, (L.getD i.1 0 : ℝ) ≤ d i ∧ d i ≤ (R.getD i.1 0 : ℝ) := by
    intro i
    have hLi := lowerBounds_getD S exceptionalTop ps (by rw [hplen]; exact i.2)
    have hRi := upperBounds_getD exceptionalTop ps (by rw [hplen]; exact i.2)
    have hpi : ps.getD i.1 0 = inp.p i := getD_ofFn inp.p 0 i
    rw [show L.getD i.1 0 = _ from hLi, show R.getD i.1 0 = _ from hRi, hpi]
    have hci := hd_curve i
    split_ifs at hci ⊢ with htop
    · simp only [Bool.and_eq_true, beq_iff_eq] at htop
      have hi0 : i = 0 := Fin.ext htop.2
      subst hi0
      have hd0 : d 0 = (capMQ : ℝ) := hci.1
      exact ⟨hd0.ge, hd0.le⟩
    · refine ⟨hci.2, ?_⟩
      rw [Rat.cast_min, Rat.cast_div]
      refine le_min (hd_cap i) ?_
      rw [le_div_iff₀ (show (0 : ℝ) < (deltaQ : ℝ) from delta_pos), mul_comm]
      exact hci.1
  have hpre : checkPreOk exceptionalTop ps L R = true := by
    simp only [checkPreOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, List.all_eq_true, List.mem_range, hplen]
    refine ⟨?_, fun j hj => Rat.cast_le.mp ((hd_LR ⟨j, hj⟩).1.trans (hd_LR ⟨j, hj⟩).2)⟩
    cases he : exceptionalTop with
    | false => exact Or.inl rfl
    | true =>
      right
      have hc0 := hd_curve 0
      simp only [he, Fin.val_zero, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hc0
      rw [show ps.getD 0 0 = inp.p 0 from getD_ofFn inp.p 0 0]
      have h1 : ((deltaQ * capMQ : ℚ) : ℝ) ≤ (inp.p 0 : ℝ) := by
        push_cast; rw [← show d 0 = (capMQ : ℝ) from hc0.1]; exact hc0.2.1
      have h2 : (inp.p 0 : ℝ) ≤ ((1 : ℚ) : ℝ) := by
        rw [Rat.cast_one]; exact hc0.2.2
      exact ⟨Rat.cast_le.mp h1, Rat.cast_le.mp h2⟩
  obtain ⟨cuts, hcuts_len, hcuts_le, rfl⟩ :=
    exists_cuts_of_mem_enumRegionConstraints inp.n numVars S 0 hcstrs
  let c := sortNats ([0, 1, m] ++ cuts)
  have hc : CutPart T m c := cutPart_sortNats (by omega) hcuts_len hcuts_le
  have hcuts_c : ∀ k ∈ cuts, k ∈ c := fun k hk => mem_sortNats_iff.mpr (by simp [hk])
  let dExt : ℕ → ℝ := fun j => if hj : j < m then d ⟨j, hj⟩ else 0
  have hdExt_nn : ∀ j, 0 ≤ dExt j := fun j => by
    dsimp only [dExt]; split_ifs with hj <;> [exact hd_nn ⟨j, hj⟩; exact le_rfl]
  have hdExt_le1 : ∀ j, dExt j ≤ 1 := fun j => by
    dsimp only [dExt]; split_ifs with hj <;> [exact hd_le1 ⟨j, hj⟩; norm_num]
  have hdExt_anti : Antitone dExt := by
    intro i j hij
    dsimp only [dExt]
    split_ifs with hj hi hi
    · exact hd_anti (Fin.mk_le_mk.mpr hij)
    · omega
    · exact hd_nn ⟨i, hi⟩
    · exact le_rfl
  let y : Fin K → ℝ := fun idx =>
    if h : idx.1 < 3 * T then
      let t := idx.1 / 3
      let a := c.getD t 0
      let b := c.getD (t + 1) 0
      if idx.1 % 3 = 0 then (if a < b then dExt (b - 1) else dExt a)
      else if idx.1 % 3 = 1 then dExt a
      else ∑ j ∈ Finset.Ico a b, dExt j
    else
      x ⟨m + (idx.1 - 3 * T), by omega⟩
  have hy0 : ∀ t : Fin T, y ⟨3 * t.1, by omega⟩ =
      if c.getD t.1 0 < c.getD (t.1 + 1) 0 then dExt (c.getD (t.1 + 1) 0 - 1) else dExt (c.getD t.1 0) := by
    intro t
    have hlt : 3 * t.1 < 3 * T := by omega
    have hdiv : 3 * t.1 / 3 = t.1 := by omega
    have hmod : 3 * t.1 % 3 = 0 := by omega
    dsimp only [y]; rw [dif_pos hlt, hdiv, hmod]; rfl
  have hy1 : ∀ t : Fin T, y ⟨3 * t.1 + 1, by omega⟩ = dExt (c.getD t.1 0) := by
    intro t
    have hlt : 3 * t.1 + 1 < 3 * T := by omega
    have hdiv : (3 * t.1 + 1) / 3 = t.1 := by omega
    have hmod : (3 * t.1 + 1) % 3 = 1 := by omega
    dsimp only [y]; rw [dif_pos hlt, hdiv, hmod]; rfl
  have hy2 : ∀ t : Fin T, y ⟨3 * t.1 + 2, by omega⟩ =
      ∑ j ∈ Finset.Ico (c.getD t.1 0) (c.getD (t.1 + 1) 0), dExt j := by
    intro t
    have hlt : 3 * t.1 + 2 < 3 * T := by omega
    have hdiv : (3 * t.1 + 2) / 3 = t.1 := by omega
    have hmod : (3 * t.1 + 2) % 3 = 2 := by omega
    dsimp only [y]; rw [dif_pos hlt, hdiv, hmod]; rfl
  have hy_aux : ∀ r : ℕ, (hr : r < 3 * movingCount S) →
      y ⟨3 * T + r, by omega⟩ = x ⟨m + r, by omega⟩ := by
    intro r hr
    have hnot : ¬ (3 * T + r < 3 * T) := by omega
    dsimp only [y]; rw [dif_neg hnot]; simp only [Nat.add_sub_cancel_left]
  have hdExt_sum : ∑ j ∈ Finset.Ico 0 m, dExt j = 1 := by
    rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    exact (Finset.sum_congr rfl fun j _ => dif_pos j.2).trans hd_sum
  have hmov_unit := moving_vars_in_unit x hnV hd_nn hd_sum S 0 0
    (by simp only [Nat.zero_add]; exact le_rfl) hcs_sat
  have hy_unit : ∀ j : Fin K, 0 ≤ y j ∧ y j ≤ 1 := by
    intro j
    by_cases hj : j.1 < 3 * T
    · let t : Fin T := ⟨j.1 / 3, by omega⟩
      have hmod : j.1 % 3 = 0 ∨ j.1 % 3 = 1 ∨ j.1 % 3 = 2 := by omega
      rcases hmod with hm0 | hm1 | hm2
      · have hjeq : j = ⟨3 * t.1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
        rw [hjeq, hy0 t]; split_ifs <;> exact ⟨hdExt_nn _, hdExt_le1 _⟩
      · have hjeq : j = ⟨3 * t.1 + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
        rw [hjeq, hy1 t]; exact ⟨hdExt_nn _, hdExt_le1 _⟩
      · have hjeq : j = ⟨3 * t.1 + 2, by omega⟩ := Fin.ext (by dsimp [t]; omega)
        rw [hjeq, hy2 t]
        refine ⟨Finset.sum_nonneg fun i _ => hdExt_nn i, ?_⟩
        rw [← hdExt_sum]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hdExt_nn i)
        intro i hi
        obtain ⟨_, hib⟩ := Finset.mem_Ico.mp hi
        exact Finset.mem_Ico.mpr ⟨Nat.zero_le i, lt_of_lt_of_le hib (hc.le_m (by omega))⟩
    · have hjeq : j = ⟨3 * T + (j.1 - 3 * T), by omega⟩ :=
        Fin.ext (show j.1 = 3 * T + (j.1 - 3 * T) by omega)
      rw [hjeq, hy_aux (j.1 - 3 * T) (by omega)]
      simpa only [Nat.mul_zero, Nat.add_zero] using hmov_unit (j.1 - 3 * T) (by omega)
  have hsat : VertexLP.Satisfies (Rat.castHom ℝ) K (reducedIneqs S m L R cuts) y := by
    let f : ℚ →+* ℝ := Rat.castHom ℝ
    change VertexLP.Satisfies f K (reducedIneqs S m L R cuts) y
    simp only [reducedIneqs, satisfies_append]
    simp only [show numCuts S + 2 = T from rfl, show 3 * T + 3 * movingCount S = K from rfl,
      show sortNats ([0, 1, m] ++ cuts) = c from rfl]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · -- box
      intro row hrow
      rcases List.mem_flatMap.mp hrow with ⟨j, hj, hrow'⟩
      have hjK : j < K := List.mem_range.mp hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow'
      rcases hrow' with rfl | rfl
      · rw [evalRow_mkRow]; change _ ≤ f 0
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hjK, ↓reduceDIte, map_neg, map_one, map_zero, neg_mul, one_mul]
        linarith [(hy_unit ⟨j, hjK⟩).1]
      · rw [evalRow_mkRow]; change _ ≤ f 1
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hjK, ↓reduceDIte, map_one, one_mul]
        exact (hy_unit ⟨j, hjK⟩).2
    · -- ord1
      intro row hrow
      rcases List.mem_map.mp hrow with ⟨t, ht, rfl⟩
      have htT : t < T := List.mem_range.mp ht
      rw [evalRow_mkRow]; change _ ≤ f 0
      have h0 : 3 * t < K := by omega
      have h1 : 3 * t + 1 < K := by omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        h0, h1, ↓reduceDIte, map_one, map_neg, map_zero, one_mul, neg_mul]
      rw [hy0 ⟨t, htT⟩, hy1 ⟨t, htT⟩]
      dsimp only
      split_ifs with hab
      · linarith [hdExt_anti (show c.getD t 0 ≤ c.getD (t + 1) 0 - 1 by omega)]
      · linarith
    · -- ord2
      intro row hrow
      rcases List.mem_map.mp hrow with ⟨t, ht, rfl⟩
      have htT : t + 1 < T := by have := List.mem_range.mp ht; omega
      rw [evalRow_mkRow]; change _ ≤ f 0
      have h0 : 3 * t < K := by omega
      have h1 : 3 * (t + 1) + 1 < K := by omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        h0, h1, ↓reduceDIte, map_one, map_neg, map_zero, one_mul, neg_mul]
      rw [hy1 ⟨t + 1, htT⟩, hy0 ⟨t, by omega⟩]
      have hle : c.getD t 0 ≤ c.getD (t + 1) 0 := hc.mono (Nat.le_succ t) (by omega)
      split_ifs with hab
      · linarith [hdExt_anti (show c.getD (t + 1) 0 - 1 ≤ c.getD (t + 1) 0 by omega)]
      · linarith [hdExt_anti hle]
    · -- totalSum
      rw [satisfies_mkEq_iff]
      have hmap : (((List.range T).map fun t => (3 * t + 2, (1 : ℚ))).map
          (fun t => if h : t.1 < K then f t.2 * y ⟨t.1, h⟩ else 0)).sum =
          ((List.range T).map fun t =>
            ∑ j ∈ Finset.Ico (c.getD t 0) (c.getD (t + 1) 0), dExt j).sum := by
        rw [List.map_map]
        congr 1
        refine List.map_congr_left fun t ht => ?_
        have htT : t < T := List.mem_range.mp ht
        have h2 : 3 * t + 2 < K := by omega
        simp only [Function.comp_def, h2, ↓reduceDIte, map_one, one_mul]
        exact hy2 ⟨t, htT⟩
      rw [hmap, VertexLP.sum_range_eq_fin, hc.sum_blocks dExt, hdExt_sum, map_one]
    · -- blockBounds
      intro row hrow
      rcases List.mem_flatMap.mp hrow with ⟨t, ht, hrow'⟩
      have htT : t < T := List.mem_range.mp ht
      have h0 : 3 * t < K := by omega
      have h1 : 3 * t + 1 < K := by omega
      have h2 : 3 * t + 2 < K := by omega
      have hab_le : c.getD t 0 ≤ c.getD (t + 1) 0 := hc.mono (Nat.le_succ t) (by omega)
      have hbm : c.getD (t + 1) 0 ≤ m := hc.le_m (by omega)
      rcases List.mem_append.mp hrow' with hend | hq
      · by_cases hab : c.getD t 0 < c.getD (t + 1) 0
        · simp only [hab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hend
          rcases hend with rfl | rfl
          · rw [evalRow_mkRow, mkRow_snd]; change _ ≤ f _
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              h1, ↓reduceDIte, map_neg, map_one, neg_mul, one_mul]
            rw [hy1 ⟨t, htT⟩]
            have ham : c.getD t 0 < m := lt_of_lt_of_le hab hbm
            have hda : dExt (c.getD t 0) = d ⟨c.getD t 0, ham⟩ := dif_pos ham
            rw [hda]
            have := (hd_LR ⟨c.getD t 0, ham⟩).1
            change (L.getD (c.getD t 0) 0 : ℝ) ≤ _ at this
            change -(d ⟨c.getD t 0, ham⟩) ≤ -(L.getD (c.getD t 0) 0 : ℝ)
            linarith
          · rw [evalRow_mkRow, mkRow_snd]; change _ ≤ f _
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              h0, ↓reduceDIte, map_one, one_mul]
            rw [hy0 ⟨t, htT⟩, if_pos hab]
            have hbm1 : c.getD (t + 1) 0 - 1 < m := by omega
            have hdb : dExt (c.getD (t + 1) 0 - 1) = d ⟨c.getD (t + 1) 0 - 1, hbm1⟩ :=
              dif_pos hbm1
            rw [hdb]
            exact (hd_LR ⟨c.getD (t + 1) 0 - 1, hbm1⟩).2
        · rw [if_neg hab] at hend; cases hend
      · rcases List.mem_flatMap.mp hq with ⟨q, hqm, hrow''⟩
        obtain ⟨_, hqab⟩ := List.mem_filter.mp hqm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hqab
        rcases hqab with ⟨haq, hqb⟩
        have hWsplit : y ⟨3 * t + 2, h2⟩ =
            (∑ j ∈ Finset.Ico (c.getD t 0) q, dExt j) +
            (∑ j ∈ Finset.Ico q (c.getD (t + 1) 0), dExt j) := by
          rw [hy2 ⟨t, htT⟩, Finset.sum_Ico_consecutive dExt haq hqb]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow''
        rcases hrow'' with rfl | rfl
        · rw [evalRow_mkRow, mkRow_snd]; change _ ≤ f _
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            h0, h2, ↓reduceDIte, map_neg, map_one, map_natCast, neg_mul, one_mul]
          rw [sum_filter_range_Ico haq (by omega), map_sum]
          have hs1 : ∑ j ∈ Finset.Ico (c.getD t 0) q, f (L.getD j 0) ≤
              ∑ j ∈ Finset.Ico (c.getD t 0) q, dExt j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjm : j < m := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 (hqb.trans hbm)
            dsimp only [dExt, f]; rw [dif_pos hjm]; exact (hd_LR ⟨j, hjm⟩).1
          have hs2 : ((c.getD (t + 1) 0 - q : ℕ) : ℝ) * y ⟨3 * t, h0⟩ ≤
              ∑ j ∈ Finset.Ico q (c.getD (t + 1) 0), dExt j := by
            calc ((c.getD (t + 1) 0 - q : ℕ) : ℝ) * y ⟨3 * t, h0⟩
                = ∑ _j ∈ Finset.Ico q (c.getD (t + 1) 0), y ⟨3 * t, h0⟩ := by
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              _ ≤ ∑ j ∈ Finset.Ico q (c.getD (t + 1) 0), dExt j := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  obtain ⟨hqj, hjb⟩ := Finset.mem_Ico.mp hj
                  have hab : c.getD t 0 < c.getD (t + 1) 0 := by omega
                  rw [hy0 ⟨t, htT⟩]
                  dsimp only
                  rw [if_pos hab]
                  exact hdExt_anti (show j ≤ c.getD (t + 1) 0 - 1 by omega)
          linarith
        · rw [evalRow_mkRow, mkRow_snd]; change _ ≤ f _
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            h1, h2, ↓reduceDIte, map_neg, map_one, map_natCast, neg_mul, one_mul]
          rw [sum_filter_range_Ico hqb hbm, map_sum]
          have hs1 : ∑ j ∈ Finset.Ico (c.getD t 0) q, dExt j ≤
              ((q - c.getD t 0 : ℕ) : ℝ) * y ⟨3 * t + 1, h1⟩ := by
            calc ∑ j ∈ Finset.Ico (c.getD t 0) q, dExt j
                ≤ ∑ _j ∈ Finset.Ico (c.getD t 0) q, y ⟨3 * t + 1, h1⟩ := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  rw [hy1 ⟨t, htT⟩]
                  exact hdExt_anti (Finset.mem_Ico.mp hj).1
              _ = ((q - c.getD t 0 : ℕ) : ℝ) * y ⟨3 * t + 1, h1⟩ := by
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have hs2 : ∑ j ∈ Finset.Ico q (c.getD (t + 1) 0), dExt j ≤
              ∑ j ∈ Finset.Ico q (c.getD (t + 1) 0), f (R.getD j 0) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjm : j < m := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hbm
            dsimp only [dExt, f]; rw [dif_pos hjm]; exact (hd_LR ⟨j, hjm⟩).2
          linarith
    · -- reg
      refine reducedRegionIneqs_complete hc hcuts_c hcuts_le y x hTK hnV hd_anti
        (fun t hab => ?_) (fun t hab => ?_) (fun t => hy2 t)
        S 0 0 (by simp [K]) (by simp) (by simp [hcuts_len])
        (fun r hr => by simp only [Nat.mul_zero, Nat.add_zero]; exact hy_aux r hr) hcs_sat
      · rw [hy0 t, if_pos hab]
        have hbm1 : c.getD (t.1 + 1) 0 - 1 < m := by
          have := hc.le_m (show t.1 + 1 ≤ T by omega); omega
        exact dif_pos hbm1
      · rw [hy1 t]
        have ham : c.getD t.1 0 < m := by
          have := hc.le_m (show t.1 + 1 ≤ T by omega); omega
        exact dif_pos ham
  obtain ⟨xs, hxs⟩ := VertexLP.solveBoundedLP_complete
    (reducedIneqs_box S m L R cuts) ⟨y, hsat⟩
  have hcuts_mem : cuts ∈ VertexLP.allTuples (List.range (m + 1)) (numCuts S) :=
    (VertexLP.mem_allTuples_iff _ _ _).mpr
      ⟨hcuts_len, fun k hk => List.mem_range.mpr (Nat.lt_succ_of_le (hcuts_le k hk))⟩
  have hfind : ∀ {α β : Type} (l : List α) (g : α → Option β),
      (∃ a ∈ l, ∃ b, g a = some b) → ∃ res, l.findSome? g = some res := by
    intro α β l g ⟨a, ha, b, hb⟩
    induction l with
    | nil => cases ha
    | cons u us ih =>
      rw [List.findSome?_cons]
      cases hu : g u with
      | some v => exact ⟨v, rfl⟩
      | none =>
        rcases List.mem_cons.mp ha with rfl | hus
        · rw [hb] at hu; cases hu
        · exact ih hus
  change ∃ dList, (if checkPreOk exceptionalTop ps L R then
      (VertexLP.allTuples (List.range (ps.length + 1)) (numCuts S)).findSome? fun cuts =>
        match VertexLP.solveBoundedLP K (reducedIneqs S ps.length L R cuts) with
        | none => none
        | some xs => some (reconstructD T ps.length (sortNats ([0, 1, ps.length] ++ cuts)) L R xs)
    else none) = some dList
  rw [if_pos hpre, hplen]
  let stepFn : List ℕ → Option (List ℚ) := fun cuts =>
    match VertexLP.solveBoundedLP K (reducedIneqs S m L R cuts) with
    | none => none
    | some xs => some (reconstructD T m (sortNats ([0, 1, m] ++ cuts)) L R xs)
  change VertexLP.solveBoundedLP K (reducedIneqs S m L R cuts) = some xs at hxs
  exact hfind _ stepFn ⟨cuts, hcuts_mem, reconstructD T m c L R xs, by
    dsimp only [stepFn]; rw [hxs]⟩

/-! ### Section H: `solveSubsets` and Main Theorem `solveFn_spec` -/

private lemma solveSubsets_sound (Ss : List (List RegionRule)) (ps : List ℚ) {dList : List ℚ}
    (h : solveSubsets Ss ps = some dList) :
    ∃ S ∈ Ss, ∃ exceptionalTop : Bool, solveRegion S exceptionalTop ps = some dList := by
  induction Ss with
  | nil => simp [solveSubsets] at h
  | cons S rest ih =>
    simp only [solveSubsets] at h
    cases hf : solveRegion S false ps with
    | some d =>
      rw [hf] at h; simp only [Option.some.injEq] at h; subst h
      exact ⟨S, by simp, false, hf⟩
    | none =>
      rw [hf] at h
      cases ht : solveRegion S true ps with
      | some d =>
        rw [ht] at h; simp only [Option.some.injEq] at h; subst h
        exact ⟨S, by simp, true, ht⟩
      | none =>
        rw [ht] at h
        obtain ⟨S', hS', et, hsol⟩ := ih h
        exact ⟨S', by simp [hS'], et, hsol⟩

private lemma solveSubsets_complete (Ss : List (List RegionRule)) (ps : List ℚ)
    {S : List RegionRule} (hS : S ∈ Ss) (exceptionalTop : Bool) {dList : List ℚ}
    (hsol : solveRegion S exceptionalTop ps = some dList) :
    ∃ res, solveSubsets Ss ps = some res := by
  induction Ss with
  | nil => cases hS
  | cons S₀ rest ih =>
    simp only [solveSubsets]
    cases hf : solveRegion S₀ false ps with
    | some d => exact ⟨d, rfl⟩
    | none =>
      cases ht : solveRegion S₀ true ps with
      | some d => exact ⟨d, rfl⟩
      | none =>
        rcases List.mem_cons.mp hS with rfl | hrest
        · cases exceptionalTop
          · rw [hsol] at hf; cases hf
          · rw [hsol] at ht; cases ht
        · exact ih hrest

/-- Correctness of `solveFn`: produces a sorted rational simplex vector of length `inp.n + 1`
that is feasible for some trial in `enumerateTrials` and satisfies the affordable-interval
bounds of Claim D.3. -/
theorem solveFn_spec (h_clm_d_sorting : S_clm_d_sorting)
    (rules : List RegionRule) (hvalid : ValidRegionCollection rules)
    (inp : SortedSimplexInput) :
    let dList := solveFn rules inp
    let d : Fin (inp.n + 1) → ℚ := fun i => dList.getD i.1 0
    dList.length = inp.n + 1 ∧
    d ∈ stdSimplex ℚ (Fin (inp.n + 1)) ∧
    Antitone d ∧
    (∃ lp ∈ enumerateTrials rules inp.n inp.p,
      ∃ x : Fin lp.numVars → ℚ,
        lp.FeasibleRat x ∧
        ∃ hlen : inp.n + 1 ≤ lp.numVars,
          ∀ i : Fin (inp.n + 1), d i = x ⟨i.1, lt_of_lt_of_le i.2 hlen⟩) ∧
    (∀ i : Fin (inp.n + 1),
      delta * (d i : ℝ) ≤ (inp.p i : ℝ) ∧
      (inp.p i : ℝ) ≤ upperEnd rules (fun j => (d j : ℝ)) i) := by
  dsimp only
  let ps := List.ofFn inp.p
  have hmain : (solveFn rules inp).length = inp.n + 1 ∧
      ∃ lp ∈ enumerateTrials rules inp.n inp.p,
        ∃ x : Fin lp.numVars → ℚ,
          lp.FeasibleRat x ∧
          ∃ hlen : inp.n + 1 ≤ lp.numVars,
            ∀ i : Fin (inp.n + 1),
              (solveFn rules inp).getD i.1 0 = x ⟨i.1, lt_of_lt_of_le i.2 hlen⟩ := by
    have hsf : solveFn rules inp = solveList rules ps := rfl
    rw [hsf]
    unfold solveList
    cases hdom : solveDominant ps with
    | some dList =>
      obtain ⟨hlen, hfeas⟩ := solveDominant_sound inp hdom
      exact ⟨hlen, dominantTrial inp.n inp.p, by simp [enumerateTrials],
        fun i => dList.getD i.1 0, hfeas, le_rfl, fun _ => rfl⟩
    | none =>
      let Ss := rules.sublists.filter fun S => !S.isEmpty
      have hex_sub : ∃ dList, solveSubsets Ss ps = some dList := by
        obtain ⟨dStar, hd_mem, hd_anti, hd_bnd⟩ :=
          exists_sorted_witness h_clm_d_sorting rules hvalid inp
        obtain ⟨lp, hlp, x, hfeas, _⟩ :=
          part1_completeness rules hvalid inp dStar hd_mem hd_anti hd_bnd
        simp only [enumerateTrials, List.mem_append, List.mem_flatMap,
          List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hlp
        rcases hlp with rfl | ⟨S, hS, et, _, cstrs, hcstrs, rfl⟩
        · obtain ⟨d0, hd0⟩ := solveDominant_complete inp x hfeas
          rw [hd0] at hdom; cases hdom
        · obtain ⟨d1, hd1⟩ := solveRegion_complete S et inp hcstrs x hfeas
          exact solveSubsets_complete Ss ps hS et hd1
      obtain ⟨dList, hdList⟩ := hex_sub
      dsimp only
      change ((solveSubsets Ss ps).getD []).length = inp.n + 1 ∧
        ∃ lp ∈ enumerateTrials rules inp.n inp.p,
          ∃ x : Fin lp.numVars → ℚ,
            lp.FeasibleRat x ∧
            ∃ hlen : inp.n + 1 ≤ lp.numVars,
              ∀ i : Fin (inp.n + 1),
                ((solveSubsets Ss ps).getD []).getD i.1 0 = x ⟨i.1, lt_of_lt_of_le i.2 hlen⟩
      rw [hdList]
      dsimp only [Option.getD_some]
      obtain ⟨S, hS, et, hreg⟩ := solveSubsets_sound Ss ps hdList
      obtain ⟨hSsub, hSne_b⟩ := List.mem_filter.mp hS
      have hSne : S ≠ [] := by intro h; subst h; simp at hSne_b
      have hSval : ∀ r ∈ S, r.Valid := fun r hr =>
        hvalid.1 r ((List.mem_sublists.mp hSsub).subset hr)
      obtain ⟨hlen, cstrs, hcstrs, x, hfeas, hdx⟩ :=
        solveRegion_sound S hSne hSval et inp hreg
      refine ⟨hlen, ⟨inp.n + 1 + 3 * movingCount S,
        simplexAndCurveConstraints inp.n (inp.n + 1 + 3 * movingCount S) S et inp.p ++ cstrs⟩,
        ?_, x, hfeas, Nat.le_add_right _ _, hdx⟩
      simp only [enumerateTrials, List.mem_append, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map]
      right
      exact ⟨S, hS, et, by cases et <;> simp, cstrs, hcstrs, rfl⟩
  rcases hmain with ⟨hdlen, lp, hlp, x, hfeas, hlen, hdx⟩
  obtain ⟨hlen', hmem, hanti, hbnd⟩ :=
    trial_feasibleRat_sound rules hvalid inp lp hlp x hfeas
  have hdeq : (fun i : Fin (inp.n + 1) => (solveFn rules inp).getD i.1 0) =
      (fun i : Fin (inp.n + 1) => x ⟨i.1, lt_of_lt_of_le i.2 hlen'⟩) :=
    funext fun i => hdx i
  refine ⟨hdlen, ?_, ?_, ⟨lp, hlp, x, hfeas, hlen, hdx⟩, ?_⟩
  · rw [hdeq]; exact hmem
  · rw [hdeq]; exact hanti
  · intro i
    simpa only [hdx] using hbnd i

end UL.Proof_clm_d_finite_lp.Race4.ReducedLP
