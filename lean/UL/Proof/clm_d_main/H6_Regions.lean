import Mathlib
import UL.Def.def_d_frozen_price
import UL.Def.def_fixed_box
import UL.Def.def_fixed_box_worst_rival
import UL.Def.def_adaptive_layer
import UL.Def.def_count_region
import UL.Def.def_count_rounding
import UL.Def.def_rounded_thresholds
import UL.Def.def_worst_case_list_rstar
import UL.Def.def_prices_allowances
import UL.Def.def_psi
import UL.Def.def_rival_list
import UL.Def.def_t2_majorization
import UL.Stmt.clm_d_frozen_price
import UL.Stmt.clm_d_finite_lp
import UL.Stmt.clm_v1
import UL.Stmt.clm_v3
import UL.Stmt.clm_v4
import UL.Stmt.clm_fixed_box_props
import UL.Stmt.clm_adaptive_layer_props
import UL.Stmt.clm_bank_small_ranges
import UL.Stmt.clm_rstar_majorizes
import UL.Stmt.lem_8_1
import UL.Stmt.lem_8_2

set_option autoImplicit false

namespace UL.Proof_clm_d_main

open MeasureTheory

/-! ## 1. Abstract interface for `(V5)` (decoupled from `UL.Stmt.clm_v5` encoding) -/

/-- Convert a `ClmV3.FixedBox` to `UL.FixedBox`. -/
noncomputable def v3ToFixedBox (box : ClmV3.FixedBox) : FixedBox where
  h := (box.h : ℝ)
  H_minus := (box.H_minus : ℝ)
  H := (box.H : ℝ)
  l := (box.l : ℝ)
  m := (box.m : ℝ)
  U := (box.U : ℝ)
  V := (box.V : ℝ)
  α := (box.alpha : ℝ)
  β := (box.beta : ℝ)

/-- Zero-stripped fixed-box marked continuation test for all 284 fixed boxes of `(V3)`. -/
def FixedBoxPassesPos : Prop :=
  ∀ box ∈ ClmV3.tailBoxes ++ ClmV3.bridgeBoxes,
    let fb : FixedBox := v3ToFixedBox box
    ∀ t : ℝ, 0 < t → t ≤ min sec7M (min (fb.h + fb.U) (fb.H + fb.V)) →
      let rPos : List ℝ := open Classical in (fb.worstRivalList t).filter (fun x => decide (0 < x))
      let b : ℝ := fb.priceCurve t
      let d : Option (Fin rPos.length) → ℝ := fun
        | none => t
        | some j => rPos[j]
      meshTestPasses paperCostTable none d
        (fun π => smoothedControl t (alg1PredMass d π none) (sec7Eta t))
        b (1 - b) 1

/-- Allowance inequality (23) for every auxiliary-list segment in `ClmV4.segsOf fam`. -/
def V4AuxSegsPass : Prop :=
  ∀ (fam : ClmV4.Family), ∀ seg ∈ ClmV4.segsOf fam,
    ∀ t ∈ Set.Icc seg.tLoReal seg.tHiReal, 0 < t →
      AuxListTestPassesWithEta paperCostTable (sec7Eta seg.tHiReal) t
        (seg.priceAt t) seg.feeReal
        (roundedRList fam.triple.g fam.triple.ν fam.triple.wbar seg.roundedCase seg.kPair t)

/-- Universe-0 form of Lemma 7.1(a) (derived from universe-polymorphic `S_lem_7_1` in
`H7_ControlsCorrect` via `meshTestPasses_equiv` and `ULift`). -/
def Lem71Marked0 : Prop :=
  ∀ (T : CostTable), T.Valid →
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (d : V → ℝ), d ∈ stdSimplex ℝ V →
    ∀ (i : V), 0 < d i →
    ∀ (rStar : List ℝ),
      IsRivalList (1 - d i) (rStar : Multiset ℝ) →
      (∀ {m : ℕ} (a : Fin m → ℝ), (List.ofFn a : Multiset ℝ) = rivalList d i →
        Majorizes (fun k : Fin rStar.length => rStar[k]) a) →
      let rStarPos : List ℝ := open Classical in rStar.filter (fun x => decide (0 < x))
      let dStar : Option (Fin rStarPos.length) → ℝ := fun
        | none => d i
        | some k => rStarPos[k]
      ∀ (η : ℝ), ValidSmoothingParam (d i) η →
        ∀ (b s : ℝ), ValidBenchmarkCoeffs b s →
          meshTestPasses T none dStar
            (fun πStar => smoothedControl (d i) (predecessorMass dStar πStar.precedes none) η)
            b s 1 →
          meshTestPasses T i d
            (fun π => smoothedControl (d i) (predecessorMass d π.precedes i) η)
            b s 1

/-! ## 2. Concrete finite region-rule collection `paperRules` -/

/-- All `910_000_000 × 1_000_000_000` frozen grid boxes covering `[0.09, 1] × [0, 1]`. -/
def allFrozenBoxes : List FrozenGridBox :=
  (List.finRange 910000000).flatMap fun hi =>
    (List.finRange 1000000000).map fun ui => ⟨hi, ui⟩

lemma mem_allFrozenBoxes (b : FrozenGridBox) : b ∈ allFrozenBoxes := by
  simp only [allFrozenBoxes, List.mem_flatMap, List.mem_map]
  exact ⟨b.hIdx, List.mem_finRange _, b.uIdx, List.mem_finRange _, rfl⟩

lemma exists_frozenBox_mem {H U : ℝ}
    (hH0 : (9 / 100 : ℝ) ≤ H) (hH1 : H ≤ 1) (hU0 : 0 ≤ U) (hU1 : U ≤ 1) :
    ∃ b : FrozenGridBox, b.mem H U := by
  let S : ℝ := (10 ^ 9 : ℝ)
  have hS : (0 : ℝ) < S := by norm_num [S]
  let hk : ℕ := min 909999999 (Nat.floor ((H - 9 / 100) * S))
  let uk : ℕ := min 999999999 (Nat.floor (U * S))
  have hhk : hk < 910000000 := by dsimp [hk]; omega
  have huk : uk < 1000000000 := by dsimp [uk]; omega
  refine ⟨⟨⟨hk, hhk⟩, ⟨uk, huk⟩⟩, ?_, ?_, ?_, ?_⟩
  · simp only [FrozenGridBox.H0, frozenMinH, frozenGridSpacing]
    push_cast
    have hle : (hk : ℝ) ≤ (H - 9 / 100) * S := by
      have h1 : (hk : ℝ) ≤ (Nat.floor ((H - 9 / 100) * S) : ℝ) := by
        exact_mod_cast Nat.min_le_right _ _
      exact h1.trans (Nat.floor_le (mul_nonneg (by linarith) hS.le))
    dsimp [S] at hle
    linarith
  · simp only [FrozenGridBox.H1, FrozenGridBox.H0, frozenMinH, frozenGridSpacing]
    push_cast
    by_cases hfl : Nat.floor ((H - 9 / 100) * S) ≤ 909999999
    · have hkeq : hk = Nat.floor ((H - 9 / 100) * S) := Nat.min_eq_right hfl
      have hlt : (H - 9 / 100) * S < (hk : ℝ) + 1 := by
        rw [hkeq]; exact Nat.lt_floor_add_one _
      dsimp [S] at hlt
      linarith
    · have hkeq : hk = 909999999 := Nat.min_eq_left (by omega)
      rw [hkeq]; norm_num; linarith
  · simp only [FrozenGridBox.U0, frozenGridSpacing]
    push_cast
    have hle : (uk : ℝ) ≤ U * S := by
      have h1 : (uk : ℝ) ≤ (Nat.floor (U * S) : ℝ) := by
        exact_mod_cast Nat.min_le_right _ _
      exact h1.trans (Nat.floor_le (mul_nonneg hU0 hS.le))
    dsimp [S] at hle
    linarith
  · simp only [FrozenGridBox.U1, FrozenGridBox.U0, frozenGridSpacing]
    push_cast
    by_cases hfl : Nat.floor (U * S) ≤ 999999999
    · have hueq : uk = Nat.floor (U * S) := Nat.min_eq_right hfl
      have hlt : U * S < (uk : ℝ) + 1 := by
        rw [hueq]; exact Nat.lt_floor_add_one _
      dsimp [S] at hlt
      linarith
    · have hueq : uk = 999999999 := Nat.min_eq_left (by omega)
      rw [hueq]; norm_num; linarith

/-- Convert a `ClmV3.FixedBox` to a `ClmDFiniteLP.FixedBoxRegion`. -/
def toFixedBoxRegion (b : ClmV3.FixedBox) : ClmDFiniteLP.FixedBoxRegion where
  h := b.h
  H_minus := b.H_minus
  H := b.H
  l := b.l
  m := b.m
  U := b.U
  V := b.V
  α := b.alpha
  β := b.beta

/-- Convert `ClmV4.Family` to `FrozenFamily`. -/
def toFrozenFamily : ClmV4.Family → FrozenFamily
  | .bank => .bank
  | .small => .small

/-- Convert `ClmV4.CellRow` affine coefficients to `FrozenAffineL ℚ`. -/
def toFrozenAffineL (cell : ClmV4.CellRow) : FrozenAffineL ℚ where
  α₀ := (cell.c0 : ℚ) / (ClmV4.coeffDenom : ℚ)
  αH := (cell.h0 : ℚ) / (ClmV4.coeffDenom : ℚ)
  αU := (cell.u0 : ℚ) / (ClmV4.coeffDenom : ℚ)
  β₀ := (cell.c1 : ℚ) / (ClmV4.coeffDenom : ℚ)
  βH := (cell.h1 : ℚ) / (ClmV4.coeffDenom : ℚ)
  βU := (cell.u1 : ℚ) / (ClmV4.coeffDenom : ℚ)

/-- Convert `(fam, cell, box)` to a `ClmDFiniteLP.MovingBoxRegion`. -/
def toMovingBoxRegion (fam : ClmV4.Family) (cell : ClmV4.CellRow) (box : FrozenGridBox) :
    ClmDFiniteLP.MovingBoxRegion where
  fam := toFrozenFamily fam
  a0 := (cell.a : ℚ) / (ClmV4.countDenom : ℚ)
  a1 := ((cell.a + cell.h : ℕ) : ℚ) / (ClmV4.countDenom : ℚ)
  b0 := (cell.b : ℚ) / (ClmV4.countDenom : ℚ)
  b1 := ((cell.b + cell.sideB : ℕ) : ℚ) / (ClmV4.countDenom : ℚ)
  box := box
  L := toFrozenAffineL cell

/-- The finite list of all fixed-box and frozen moving-threshold region rules of the paper. -/
def paperRules : List ClmDFiniteLP.RegionRule :=
  (ClmV3.tailBoxes ++ ClmV3.bridgeBoxes).map (fun b => .fixed (toFixedBoxRegion b)) ++
  [ClmV4.Family.bank, ClmV4.Family.small].flatMap fun fam =>
    (ClmV4.cellsOf fam).flatMap fun cell =>
      allFrozenBoxes.map fun box => .moving (toMovingBoxRegion fam cell box)

/-! ## 3. Small algebraic / constant compatibility lemmas -/

private lemma capM_eq_sec7M : ClmDFiniteLP.capM = sec7M := by
  simp [ClmDFiniteLP.capM, ClmDFiniteLP.capMQ, sec7M, sec7MQ]

private lemma capM_eq_v3M : ClmDFiniteLP.capM = ClmV3.M := by
  norm_num [ClmDFiniteLP.capM, ClmDFiniteLP.capMQ, ClmV3.M]

private lemma capM_eq_frozenM : ClmDFiniteLP.capM = ClmDFrozenPrice.capM := by
  norm_num [ClmDFiniteLP.capM, ClmDFiniteLP.capMQ, ClmDFrozenPrice.capM]

private lemma delta_eq_sec7Delta : ClmDFiniteLP.delta = sec7Delta := by
  simp [ClmDFiniteLP.delta, ClmDFiniteLP.deltaQ, frozenDelta, sec7Delta, sec7DeltaQ]

private lemma delta_eq_v3Delta : ClmDFiniteLP.delta = ClmV3.delta := by
  norm_num [ClmDFiniteLP.delta, ClmDFiniteLP.deltaQ, frozenDelta, ClmV3.delta]

private lemma sec7M_pos : 0 < sec7M := by norm_num [sec7M, sec7MQ]

private lemma sec7Delta_le_sec7Kappa (t : ℝ) : sec7Delta ≤ sec7Kappa t := by
  unfold sec7Delta sec7DeltaQ sec7Kappa sec7BandOf sec7Table
  split_ifs <;> norm_num

private lemma validSmoothingParam_sec7Eta' (t : ℝ) : ValidSmoothingParam t (sec7Eta t) := by
  unfold ValidSmoothingParam sec7Eta sec7BandOf sec7Table
  split_ifs <;> norm_num at * <;> linarith

private lemma alg1PredMass_eq_pred {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (π : PermanentOrder V) (i : V) :
    alg1PredMass d π i = predecessorMass d π.precedes i := by
  classical
  unfold alg1PredMass predecessorMass PermanentOrder.precedes
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [lt_irrefl, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> rfl

private lemma fam_triple_casts (fam : ClmV4.Family) :
    ((toFrozenFamily fam).triple.g : ℝ) = fam.triple.g ∧
    ((toFrozenFamily fam).triple.ν : ℝ) = fam.triple.ν ∧
    ((toFrozenFamily fam).triple.wbar : ℝ) = fam.triple.wbar := by
  cases fam <;> norm_num [toFrozenFamily, FrozenFamily.triple, ClmV4.Family.triple,
    bankTriple, smallTriple]

private lemma fam_triple_valid (fam : ClmV4.Family) :
    fam.triple.Valid ∧ fam.triple.g * sec7M < 1 - sec7M := by
  cases fam <;> norm_num [ClmV4.Family.triple, bankTriple, smallTriple, LayerTriple.Valid,
    sec7M, sec7MQ]

private lemma fam_frozen_bounds (fam : ClmV4.Family) :
    0 ≤ (toFrozenFamily fam).triple.g ∧
    0 ≤ (toFrozenFamily fam).triple.ν ∧
    (toFrozenFamily fam).triple.ν ≤ 1 ∧
    (toFrozenFamily fam).triple.ν ≤ (toFrozenFamily fam).triple.wbar ∧
    (toFrozenFamily fam).triple.wbar ≤ 1 := by
  cases fam <;> norm_num [toFrozenFamily, FrozenFamily.triple]

private lemma toFrozenAffineL_eval (cell : ClmV4.CellRow) (z : ℝ × ℝ) :
    (toFrozenAffineL cell).toReal.eval z = cell.toCountRegion.L z := by
  simp only [toFrozenAffineL, FrozenAffineL.toReal, FrozenAffineL.eval,
    ClmV4.CellRow.toCountRegion, CountRegion.L, ClmV4.mkAffineCoeff, AffineMap.coe_mk]
  push_cast
  ext <;> ring

private lemma toFrozenAffineL_l1Norm (cell : ClmV4.CellRow) :
    (toFrozenAffineL cell).toReal.l1Norm = cell.coeffL1Norm := by
  have hD : (0 : ℝ) < (ClmV4.coeffDenom : ℝ) := by norm_num [ClmV4.coeffDenom]
  simp only [toFrozenAffineL, FrozenAffineL.toReal, FrozenAffineL.l1Norm,
    ClmV4.CellRow.coeffL1Norm]
  push_cast
  simp only [abs_div, abs_of_pos hD]
  ring

private lemma toFixedBoxRegion_curve_eq_v3 (b : ClmV3.FixedBox) (t : ℝ) :
    (toFixedBoxRegion b).curve t = ClmV3.priceCurve b t := by
  simp only [ClmDFiniteLP.FixedBoxRegion.curve, toFixedBoxRegion, movingPriceEval, movingPriceD,
    ClmV3.priceCurve, frozenDelta, ClmV3.delta]
  push_cast
  congr 1
  ring

private lemma toFixedBoxRegion_curve_eq_fb (b : ClmV3.FixedBox) (t : ℝ) :
    (toFixedBoxRegion b).curve t = (v3ToFixedBox b).priceCurve t := by
  simp only [ClmDFiniteLP.FixedBoxRegion.curve, toFixedBoxRegion, movingPriceEval, movingPriceD,
    FixedBox.priceCurve, v3ToFixedBox, frozenDelta, sec7Delta, sec7DeltaQ]
  push_cast
  congr 1
  ring

private lemma totalExcess_bounds {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (hd : d ∈ stdSimplex ℝ ι) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ totalExcess d c ∧ totalExcess d c ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun j _ => le_max_right _ _
  · calc totalExcess d c = ∑ j : ι, max (d j - c) 0 := rfl
      _ ≤ ∑ j : ι, d j := Finset.sum_le_sum fun j _ => max_le (by linarith) (hd.1 j)
      _ = 1 := hd.2

private lemma layerH_spec {ι : Type*} [Fintype ι] {tr : LayerTriple} {d : ι → ℝ}
    (hex : ∃! H' : ℝ, IsLayerThreshold tr d H') :
    IsLayerThreshold tr d (layerH tr d) ∧
    ∀ H' : ℝ, IsLayerThreshold tr d H' → H' = layerH tr d := by
  have he : ∃ H : ℝ, IsLayerThreshold tr d H := hex.exists
  have hspec : IsLayerThreshold tr d (layerH tr d) := by
    unfold layerH
    rw [dif_pos he]
    exact Classical.choose_spec he
  exact ⟨hspec, fun H' hH' => hex.unique hH' hspec⟩

/-! ## 4. Common-grid smoothing parameter invariance -/

private lemma commonGridPairs_no_cross :
    ∀ p ∈ ClmV4.commonGridPairs,
      p.2 ≤ 2000000 ∨
      (2000000 ≤ p.1 ∧ p.2 ≤ 5000000) ∨
      (5000000 ≤ p.1 ∧ p.2 ≤ 8000000) ∨
      8000000 ≤ p.1 := by
  decide

lemma sec7Eta_eq_of_commonGridSeg {t0 t1 : ℕ} (hseg : ClmV4.IsCommonGridSeg t0 t1)
    {t : ℝ} (_ht0 : (t0 : ℝ) / (ClmV4.spendDenom : ℝ) ≤ t)
    (ht1 : t ≤ (t1 : ℝ) / (ClmV4.spendDenom : ℝ))
    (hstrict : (t0 : ℝ) / (ClmV4.spendDenom : ℝ) < t ∨ (9 / 100 : ℝ) < t) :
    sec7Eta ((t1 : ℝ) / (ClmV4.spendDenom : ℝ)) = sec7Eta t := by
  have hnc := commonGridPairs_no_cross (t0, t1) hseg
  have hE : (ClmV4.spendDenom : ℝ) = 100000000 := by norm_num [ClmV4.spendDenom]
  rw [hE] at ht1 hstrict ⊢
  have heta : ∀ x : ℝ, sec7Eta x =
      if x ≤ 2 / 100 then 60 / 100
      else if x ≤ 5 / 100 then 45 / 100
      else if x ≤ 8 / 100 then 30 / 100
      else 0 := by
    intro x
    unfold sec7Eta sec7BandOf sec7Table
    norm_num
    split_ifs <;> norm_num
  rw [heta, heta]
  rcases hnc with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · have h' : (t1 : ℝ) ≤ 2000000 := by exact_mod_cast h
    have a1 : (t1 : ℝ) / 100000000 ≤ 2 / 100 := by linarith
    have a2 : t ≤ 2 / 100 := by linarith
    simp [a1, a2]
  · have h1' : (2000000 : ℝ) ≤ (t0 : ℝ) := by exact_mod_cast h1
    have h2' : (t1 : ℝ) ≤ 5000000 := by exact_mod_cast h2
    have hgt : (2 / 100 : ℝ) < t := by rcases hstrict with hs | hs <;> linarith
    have a1 : ¬ (t1 : ℝ) / 100000000 ≤ 2 / 100 := by linarith
    have a2 : (t1 : ℝ) / 100000000 ≤ 5 / 100 := by linarith
    have b1 : ¬ t ≤ 2 / 100 := by linarith
    have b2 : t ≤ 5 / 100 := by linarith
    simp [a1, a2, b1, b2]
  · have h1' : (5000000 : ℝ) ≤ (t0 : ℝ) := by exact_mod_cast h1
    have h2' : (t1 : ℝ) ≤ 8000000 := by exact_mod_cast h2
    have hgt : (5 / 100 : ℝ) < t := by rcases hstrict with hs | hs <;> linarith
    have a1 : ¬ (t1 : ℝ) / 100000000 ≤ 2 / 100 := by linarith
    have a2 : ¬ (t1 : ℝ) / 100000000 ≤ 5 / 100 := by linarith
    have a3 : (t1 : ℝ) / 100000000 ≤ 8 / 100 := by linarith
    have b1 : ¬ t ≤ 2 / 100 := by linarith
    have b2 : ¬ t ≤ 5 / 100 := by linarith
    have b3 : t ≤ 8 / 100 := by linarith
    simp [a1, a2, a3, b1, b2, b3]
  · have h' : (8000000 : ℝ) ≤ (t0 : ℝ) := by exact_mod_cast h
    have hgt : (8 / 100 : ℝ) < t := by rcases hstrict with hs | hs <;> linarith
    have a1 : ¬ (t1 : ℝ) / 100000000 ≤ 2 / 100 := by linarith
    have a2 : ¬ (t1 : ℝ) / 100000000 ≤ 5 / 100 := by linarith
    have a3 : ¬ (t1 : ℝ) / 100000000 ≤ 8 / 100 := by linarith
    have b1 : ¬ t ≤ 2 / 100 := by linarith
    have b2 : ¬ t ≤ 5 / 100 := by linarith
    have b3 : ¬ t ≤ 8 / 100 := by linarith
    simp [a1, a2, a3, b1, b2, b3]

/-! ## 5. Matching `roundCountSupport` with Lemma 8.1's `K` and bounding `⌈k⌉₊` -/

private lemma roundCountProb_eq_volume_Ico (ω y₀ y₁ : ℝ) (k : ℝ × ℝ) (a b : ℝ)
    (hset : Set.Ico (0 : ℝ) 1 ∩ {ϑ : ℝ | roundCountPair ω y₀ y₁ ϑ = k} = Set.Ico a b) :
    roundCountProb ω y₀ y₁ k = max (b - a) 0 := by
  unfold roundCountProb roundUniformMeasure
  rw [Measure.restrict_apply' measurableSet_Ico, Set.inter_comm, hset, Real.volume_Ico,
    ENNReal.toReal_ofReal']

private lemma roundCountSupport_eq_K {ω : ℝ} {m : ℕ} (hω_pos : 0 < ω)
    (hω_inv : 1 / ω = (2 : ℝ) ^ m) (y₀ y₁ : ℝ) :
    open Classical in
    let ωInv : ℝ := (2 ^ m : ℝ)
    let q₀ : ℤ := ⌊y₀ * ωInv⌋
    let q₁ : ℤ := ⌊y₁ * ωInv⌋
    let f₀ : ℝ := y₀ * ωInv - (q₀ : ℝ)
    let f₁ : ℝ := y₁ * ωInv - (q₁ : ℝ)
    let lo₀ : ℝ := (q₀ : ℝ) / ωInv
    let hi₀ : ℝ := ((q₀ + 1 : ℤ) : ℝ) / ωInv
    let lo₁ : ℝ := (q₁ : ℝ) / ωInv
    let hi₁ : ℝ := ((q₁ + 1 : ℤ) : ℝ) / ωInv
    let pDown : ℝ × ℝ := (lo₀, lo₁)
    let pMid : ℝ × ℝ := if f₀ ≤ f₁ then (lo₀, hi₁) else (hi₀, lo₁)
    let pUp : ℝ × ℝ := (hi₀, hi₁)
    let K : Finset (ℝ × ℝ) :=
      {pDown} ∪ (if f₀ ≠ f₁ then {pMid} else ∅) ∪ (if 0 < min f₀ f₁ then {pUp} else ∅)
    roundCountSupport ω y₀ y₁ = K := by
  classical
  intro ωInv q₀ q₁ f₀ f₁ lo₀ hi₀ lo₁ hi₁ pDown pMid pUp K
  have hωInv_eq : ωInv = ω⁻¹ := by
    dsimp [ωInv]; rw [← hω_inv, one_div]
  have hdiv_eq : ∀ x : ℝ, x / ω = x * ωInv := fun x => by rw [div_eq_mul_inv, hωInv_eq]
  have hmul_eq : ∀ x : ℝ, x * ω = x / ωInv := fun x => by rw [hωInv_eq, div_inv_eq_mul]
  have hf₀_eq : Int.fract (y₀ / ω) = f₀ := by rw [hdiv_eq, Int.fract]
  have hf₁_eq : Int.fract (y₁ / ω) = f₁ := by rw [hdiv_eq, Int.fract]
  have hf₀_0 : 0 ≤ f₀ := hf₀_eq ▸ Int.fract_nonneg _
  have hf₀_1 : f₀ < 1 := hf₀_eq ▸ Int.fract_lt_one _
  have hf₁_0 : 0 ≤ f₁ := hf₁_eq ▸ Int.fract_nonneg _
  have hf₁_1 : f₁ < 1 := hf₁_eq ▸ Int.fract_lt_one _
  have hne₀ : lo₀ ≠ hi₀ := by
    dsimp [lo₀, hi₀]; rw [← hmul_eq, ← hmul_eq]; push_cast; intro h; nlinarith
  have hne₁ : lo₁ ≠ hi₁ := by
    dsimp [lo₁, hi₁]; rw [← hmul_eq, ← hmul_eq]; push_cast; intro h; nlinarith
  have hpair : ∀ ϑ : ℝ, roundCountPair ω y₀ y₁ ϑ =
      (if ϑ < f₀ then hi₀ else lo₀, if ϑ < f₁ then hi₁ else lo₁) := by
    intro ϑ
    simp only [roundCountPair, roundCountCoord, hf₀_eq, hf₁_eq]
    simp only [hdiv_eq, hmul_eq]
    refine Prod.ext ?_ ?_ <;> split_ifs <;> simp [lo₀, hi₀, lo₁, hi₁, q₀, q₁]
  have hp_ll : roundCountProb ω y₀ y₁ (lo₀, lo₁) = max (1 - max f₀ f₁) 0 := by
    apply roundCountProb_eq_volume_Ico
    ext ϑ
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_setOf_eq, hpair, Prod.mk.injEq, max_le_iff]
    constructor
    · rintro ⟨⟨_, h1⟩, h2, h3⟩
      refine ⟨⟨?_, ?_⟩, h1⟩
      · by_contra hc; push_neg at hc; simp [hc, hne₀.symm] at h2
      · by_contra hc; push_neg at hc; simp [hc, hne₁.symm] at h3
    · rintro ⟨⟨h2, h3⟩, h1⟩
      exact ⟨⟨by linarith, h1⟩, by simp [not_lt.mpr h2], by simp [not_lt.mpr h3]⟩
  have hp_hh : roundCountProb ω y₀ y₁ (hi₀, hi₁) = max (min f₀ f₁ - 0) 0 := by
    apply roundCountProb_eq_volume_Ico
    ext ϑ
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_setOf_eq, hpair, Prod.mk.injEq, lt_min_iff]
    constructor
    · rintro ⟨⟨h0, _⟩, h2, h3⟩
      refine ⟨h0, ?_, ?_⟩
      · by_contra hc; simp [hc, hne₀] at h2
      · by_contra hc; simp [hc, hne₁] at h3
    · rintro ⟨h0, h2, h3⟩
      exact ⟨⟨h0, by linarith⟩, by simp [h2], by simp [h3]⟩
  have hp_lh : roundCountProb ω y₀ y₁ (lo₀, hi₁) = max (f₁ - f₀) 0 := by
    apply roundCountProb_eq_volume_Ico
    ext ϑ
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_setOf_eq, hpair, Prod.mk.injEq]
    constructor
    · rintro ⟨_, h2, h3⟩
      refine ⟨?_, ?_⟩
      · by_contra hc; push_neg at hc; simp [hc, hne₀.symm] at h2
      · by_contra hc; simp [hc, hne₁] at h3
    · rintro ⟨h2, h3⟩
      exact ⟨⟨by linarith, by linarith⟩, by simp [not_lt.mpr h2], by simp [h3]⟩
  have hp_hl : roundCountProb ω y₀ y₁ (hi₀, lo₁) = max (f₀ - f₁) 0 := by
    apply roundCountProb_eq_volume_Ico
    ext ϑ
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_setOf_eq, hpair, Prod.mk.injEq]
    constructor
    · rintro ⟨_, h2, h3⟩
      refine ⟨?_, ?_⟩
      · by_contra hc; push_neg at hc; simp [hc, hne₁.symm] at h3
      · by_contra hc; simp [hc, hne₀] at h2
    · rintro ⟨h2, h3⟩
      exact ⟨⟨by linarith, by linarith⟩, by simp [h3], by simp [not_lt.mpr h2]⟩
  ext k
  unfold roundCountSupport
  simp only [hdiv_eq, hmul_eq, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, and_assoc]
  change ((k.1 = lo₀ ∨ k.1 = hi₀) ∧ (k.2 = lo₁ ∨ k.2 = hi₁) ∧
      0 < roundCountProb ω y₀ y₁ k) ↔ k ∈ K
  have hmax_lt : max f₀ f₁ < 1 := max_lt hf₀_1 hf₁_1
  dsimp only [K, pDown, pMid, pUp]
  constructor
  · rintro ⟨hk1, hk2, hpos⟩
    rcases k with ⟨a, b⟩
    dsimp only at hk1 hk2
    rcases hk1 with rfl | rfl <;> rcases hk2 with rfl | rfl
    · simp
    · rw [hp_lh, lt_max_iff] at hpos
      have hlt : f₀ < f₁ := by rcases hpos with h | h <;> linarith
      simp [hlt.ne, hlt.le]
    · rw [hp_hl, lt_max_iff] at hpos
      have hlt : f₁ < f₀ := by rcases hpos with h | h <;> linarith
      simp [hlt.ne', not_le.mpr hlt]
    · rw [hp_hh, sub_zero, lt_max_iff] at hpos
      have hlt : 0 < min f₀ f₁ := by rcases hpos with h | h <;> linarith
      simp [hlt]
  · intro hk
    simp only [Finset.mem_union, Finset.mem_singleton] at hk
    rcases hk with (rfl | hmid) | hup
    · refine ⟨Or.inl rfl, Or.inl rfl, ?_⟩
      rw [hp_ll]; exact lt_max_of_lt_left (by linarith)
    · by_cases hne : f₀ ≠ f₁
      · simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte, Finset.mem_singleton] at hmid
        subst hmid
        by_cases hle : f₀ ≤ f₁
        · have hlt : f₀ < f₁ := lt_of_le_of_ne hle hne
          simp only [hle, ↓reduceIte]
          exact ⟨Or.inl trivial, Or.inr trivial, by rw [hp_lh]; exact lt_max_of_lt_left (by linarith)⟩
        · have hlt : f₁ < f₀ := lt_of_not_ge hle
          simp only [hle, ↓reduceIte]
          exact ⟨Or.inr trivial, Or.inl trivial, by rw [hp_hl]; exact lt_max_of_lt_left (by linarith)⟩
      · simp [hne] at hmid
    · by_cases hmin : 0 < min f₀ f₁
      · simp only [hmin, ↓reduceIte, Finset.mem_singleton] at hup
        subst hup
        exact ⟨Or.inr rfl, Or.inr rfl, by rw [hp_hh, sub_zero]; exact lt_max_of_lt_left hmin⟩
      · simp [hmin] at hup

private lemma ceil_round_le {y : ℝ} (m : ℕ) (_hy : 0 ≤ y) :
    let ωInv : ℝ := (2 ^ m : ℝ)
    let q : ℤ := ⌊y * ωInv⌋
    (q : ℝ) / ωInv ≤ (Nat.ceil y : ℝ) ∧
    (0 < y * ωInv - (q : ℝ) → ((q + 1 : ℤ) : ℝ) / ωInv ≤ (Nat.ceil y : ℝ)) := by
  intro ωInv q
  have hpos : (0 : ℝ) < ωInv := by positivity
  have hC : y ≤ (Nat.ceil y : ℝ) := Nat.le_ceil y
  have hmul : y * ωInv ≤ ((Nat.ceil y * 2 ^ m : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right hC hpos.le
  constructor
  · rw [div_le_iff₀ hpos]
    have hq : (q : ℝ) ≤ y * ωInv := Int.floor_le _
    linarith [show ((Nat.ceil y * 2 ^ m : ℕ) : ℝ) = (Nat.ceil y : ℝ) * ωInv by
      dsimp [ωInv]; push_cast; rfl]
  · intro hf
    rw [div_le_iff₀ hpos]
    have hq_lt : (q : ℝ) < ((Nat.ceil y * 2 ^ m : ℕ) : ℝ) := by linarith
    have hq_int : q < ((Nat.ceil y * 2 ^ m : ℕ) : ℤ) := by exact_mod_cast hq_lt
    have hq1 : q + 1 ≤ ((Nat.ceil y * 2 ^ m : ℕ) : ℤ) := by omega
    have hq1R : ((q + 1 : ℤ) : ℝ) ≤ ((Nat.ceil y * 2 ^ m : ℕ) : ℝ) := by exact_mod_cast hq1
    simpa [ωInv, Nat.cast_mul, Nat.cast_pow] using hq1R

/-! ## 6. Auxiliary list sum and `getD` lemmas -/

private lemma sum_roundedPhi (y : ℝ) (hy : 0 ≤ y) :
    ∀ N : ℕ, ∑ idx ∈ Finset.range N, roundedPhi (idx + 1) y = min (N : ℝ) y
  | 0 => by simp [hy]
  | N + 1 => by
    rw [Finset.sum_range_succ, sum_roundedPhi y hy N]
    simp only [roundedPhi, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    have h1 : y - ((N : ℝ) + 1) + 1 = y - (N : ℝ) := by ring
    rw [h1]
    by_cases hA : y ≤ (N : ℝ)
    · rw [min_eq_right hA, max_eq_right (by linarith), min_eq_right (by norm_num),
        min_eq_right (by linarith), add_zero]
    · by_cases hB : y ≤ (N : ℝ) + 1
      · rw [min_eq_left (by linarith), max_eq_left (by linarith), min_eq_right (by linarith),
          min_eq_right hB]; ring
      · rw [min_eq_left (by linarith), max_eq_left (by linarith), min_eq_left (by linarith),
          min_eq_left (by linarith)]

private lemma list_range_map_sum (f : ℕ → ℝ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ idx ∈ Finset.range N, f idx := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma roundedRList_sum {g ν wbar t : ℝ} {c : RoundedCase} {k : ℝ × ℝ}
    (hg0 : 0 < g) (hg1 : g < 1) (hν : 0 ≤ ν) (hk0 : 0 < k.1) (hk1 : 0 ≤ k.2) :
    (roundedRList g ν wbar c k t).sum = 1 - t := by
  let N := max 1 (max (Nat.ceil k.1) (Nat.ceil k.2))
  have hN1 : 1 ≤ N := le_max_left _ _
  have hNk0 : k.1 ≤ (N : ℝ) :=
    (Nat.le_ceil k.1).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 1 _))
  have hNk1 : k.2 ≤ (N : ℝ) :=
    (Nat.le_ceil k.2).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right 1 _))
  have hsum : (roundedRList g ν wbar c k t).sum =
      ∑ idx ∈ Finset.range N, roundedREntry g ν wbar c k t (idx + 1) :=
    list_range_map_sum (fun idx => roundedREntry g ν wbar c k t (idx + 1)) N
  rw [hsum]
  have hsplit : ∑ idx ∈ Finset.range N, roundedREntry g ν wbar c k t (idx + 1) =
      roundedExcess g ν wbar c k t +
        roundedH g ν wbar c k t * (g * k.1 + (1 - g) * k.2) := by
    simp only [roundedREntry, Nat.succ_ne_zero, ↓reduceIte, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have hfirst : (∑ x ∈ Finset.range N, if x + 1 = 1 then roundedExcess g ν wbar c k t else 0) =
        roundedExcess g ν wbar c k t := by
      have : ∀ x : ℕ, (if x + 1 = 1 then roundedExcess g ν wbar c k t else 0) =
          if x = 0 then roundedExcess g ν wbar c k t else 0 := fun x => by
        simp [Nat.add_eq_right]
      simp_rw [this]
      rw [Finset.sum_ite_eq']
      simp [show 0 < N by omega]
    rw [hfirst, sum_roundedPhi k.1 hk0.le N, sum_roundedPhi k.2 hk1 N,
      min_eq_right hNk0, min_eq_right hNk1]
  rw [hsplit]
  have hu_pos : 0 < roundedUk g ν k := by
    unfold roundedUk
    have h1 : 0 < (1 + ν) * g * k.1 := mul_pos (mul_pos (by linarith) hg0) hk0
    have h2 : 0 ≤ (1 - g) * k.2 := mul_nonneg (by linarith) hk1
    linarith
  have hgk_pos : 0 < g * k.1 + (1 - g) * k.2 := by nlinarith
  cases c with
  | case0 =>
    simp only [roundedExcess, roundedV, roundedU, roundedJ0, roundedJ1]
    set Hk := roundedH g ν wbar .case0 k t
    have hHk : Hk * ((1 + ν) * g * k.1 + (1 - g) * k.2) = 1 + ν - wbar - (1 + ν) * t := by
      change (roundedDStar ν wbar - (1 + ν) * t) / roundedUk g ν k * roundedUk g ν k = _
      rw [div_mul_cancel₀ _ hu_pos.ne']; rfl
    linear_combination hHk
  | case1 =>
    simp only [roundedExcess, roundedV, roundedU, roundedJ0, roundedJ1]
    have hne : roundedUk g ν k + ν * g ≠ 0 := by nlinarith
    set Hk := roundedH g ν wbar .case1 k t
    have hHk : Hk * ((1 + ν) * g * k.1 + (1 - g) * k.2 + ν * g) = 1 + ν - wbar - t := by
      change (roundedDStar ν wbar - t) / (roundedUk g ν k + ν * g) * (roundedUk g ν k + ν * g) = _
      rw [div_mul_cancel₀ _ hne]; rfl
    linear_combination hHk
  | case2 =>
    simp only [roundedExcess, roundedV, roundedU, roundedJ0, roundedJ1]
    have hne : roundedUk g ν k + 1 + ν * g ≠ 0 := by nlinarith
    set Hk := roundedH g ν wbar .case2 k t
    have hHk : Hk * ((1 + ν) * g * k.1 + (1 - g) * k.2 + 1 + ν * g) = 1 + ν - wbar := by
      change roundedDStar ν wbar / (roundedUk g ν k + 1 + ν * g) *
        (roundedUk g ν k + 1 + ν * g) = _
      rw [div_mul_cancel₀ _ hne]; rfl
    linear_combination hHk
  | case3 =>
    simp only [roundedExcess, roundedH]
    have hne : g * k.1 + (1 - g) * k.2 ≠ 0 := hgk_pos.ne'
    rw [zero_add, div_mul_cancel₀ _ hne]

private lemma roundedRList_getD (g ν wbar : ℝ) (c : RoundedCase) (k : ℝ × ℝ) (t : ℝ) (l : ℕ) :
    (roundedRList g ν wbar c k t).getD l 0 = roundedREntry g ν wbar c k t (l + 1) := by
  let N := max 1 (max (Nat.ceil k.1) (Nat.ceil k.2))
  by_cases hl : l < N
  · simp [roundedRList, N, List.getD_eq_getElem?_getD, hl]
  · have hge : N ≤ l := not_lt.mp hl
    have hl1 : l + 1 ≠ 1 := by
      have : 1 ≤ N := le_max_left _ _
      omega
    have hk0 : k.1 ≤ (l : ℝ) :=
      (Nat.le_ceil k.1).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right 1 _)).trans hge)
    have hk1 : k.2 ≤ (l : ℝ) :=
      (Nat.le_ceil k.2).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right 1 _)).trans hge)
    have hget : (roundedRList g ν wbar c k t).getD l 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa [roundedRList, N] using hge)]
      rfl
    rw [hget]
    simp only [roundedREntry, Nat.succ_ne_zero, ↓reduceIte, hl1, roundedPhi, Nat.cast_add,
      Nat.cast_one]
    rw [max_eq_right (by linarith), max_eq_right (by linarith),
      min_eq_right (by norm_num)]
    ring

private lemma rstarList_getD (E_star H g y₀ y₁ : ℝ) (l : ℕ) :
    (rstarList E_star H g y₀ y₁).getD l 0 = rstarEntry E_star H g y₀ y₁ (l + 1) := by
  let N := max 1 (max (Nat.ceil y₀) (Nat.ceil y₁))
  by_cases hl : l < N
  · simp [rstarList, N, List.getD_eq_getElem?_getD, hl]
  · have hge : N ≤ l := not_lt.mp hl
    have hl1 : l + 1 ≠ 1 := by
      have : 1 ≤ N := le_max_left _ _
      omega
    have hy0 : y₀ ≤ (l : ℝ) :=
      (Nat.le_ceil y₀).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right 1 _)).trans hge)
    have hy1 : y₁ ≤ (l : ℝ) :=
      (Nat.le_ceil y₁).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right 1 _)).trans hge)
    have hget : (rstarList E_star H g y₀ y₁).getD l 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa [rstarList, N] using hge)]
      rfl
    rw [hget]
    simp only [rstarEntry, Nat.succ_ne_zero, ↓reduceIte, hl1, rstarPhi, Nat.cast_add,
      Nat.cast_one]
    rw [max_eq_right (by linarith), max_eq_right (by linarith),
      min_eq_right (by norm_num)]
    ring

/-! ## 7. Majorization helpers (permutation invariance + fixed-box worst-case list) -/

private lemma sortDesc_antitone {k : ℕ} (v : Fin k → ℝ) : Antitone (sortDesc v) := by
  intro i j hij
  have hm := Tuple.monotone_sort (OrderDual.toDual ∘ v) hij
  exact hm

private lemma coe_ofFn_eq_univ_map {α : Type*} {k : ℕ} (f : Fin k → α) :
    (List.ofFn f : Multiset α) = (Finset.univ : Finset (Fin k)).val.map f := by
  rw [List.ofFn_eq_map, ← Multiset.map_coe]
  congr 1

private lemma ofFn_sortDesc_perm {k : ℕ} (v : Fin k → ℝ) :
    (List.ofFn (sortDesc v)).Perm (List.ofFn v) := by
  rw [← Multiset.coe_eq_coe, coe_ofFn_eq_univ_map, coe_ofFn_eq_univ_map]
  unfold sortDesc
  rw [← Multiset.map_map]
  congr 1
  change (Finset.univ.map (Tuple.sort (OrderDual.toDual ∘ v)).toEmbedding).val = Finset.univ.val
  congr 1
  ext x; simp

private lemma sortDesc_eq_of_perm {k : ℕ} {u v : Fin k → ℝ}
    (hp : (List.ofFn u).Perm (List.ofFn v)) : sortDesc u = sortDesc v := by
  have hperm : (List.ofFn (sortDesc u)).Perm (List.ofFn (sortDesc v)) :=
    (ofFn_sortDesc_perm u).trans (hp.trans (ofFn_sortDesc_perm v).symm)
  have hpw : ∀ w : Fin k → ℝ, (List.ofFn (sortDesc w)).Pairwise (· ≥ ·) := fun w => by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact sortDesc_antitone w hij.le
  have heq : List.ofFn (sortDesc u) = List.ofFn (sortDesc v) :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) (hpw u) (hpw v) hperm
  exact List.ofFn_injective heq

private lemma sortDesc_eq_self_of_antitone {k : ℕ} {v : Fin k → ℝ} (hv : Antitone v) :
    sortDesc v = v := by
  have hpw1 : (List.ofFn (sortDesc v)).Pairwise (· ≥ ·) := by
    rw [List.pairwise_ofFn]; exact fun i j hij => sortDesc_antitone v hij.le
  have hpw2 : (List.ofFn v).Pairwise (· ≥ ·) := by
    rw [List.pairwise_ofFn]; exact fun i j hij => hv hij.le
  exact List.ofFn_injective
    (List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hpw1 hpw2
      (ofFn_sortDesc_perm v))

private lemma ofFn_padZeros_eq {m k : ℕ} (hmk : m ≤ k) (v : Fin m → ℝ) :
    List.ofFn (padZeros k v) = List.ofFn v ++ List.replicate (k - m) 0 := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn, padZeros]
    by_cases him : i < m
    · rw [dif_pos him, List.getElem_append_left (by simpa using him), List.getElem_ofFn]
    · rw [dif_neg him, List.getElem_append_right (by simpa using not_lt.mp him),
        List.getElem_replicate]

private lemma majorizes_of_multiset_eq {n m₁ m₂ : ℕ} {b : Fin n → ℝ}
    {a₁ : Fin m₁ → ℝ} {a₂ : Fin m₂ → ℝ}
    (hmaj : Majorizes b a₁)
    (heq : (List.ofFn a₁ : Multiset ℝ) = (List.ofFn a₂ : Multiset ℝ)) :
    Majorizes b a₂ := by
  have hlen : m₁ = m₂ := by
    have := congrArg Multiset.card heq
    simpa using this
  subst hlen
  have hperm : (List.ofFn a₁).Perm (List.ofFn a₂) := Multiset.coe_eq_coe.mp heq
  refine ⟨?_, hmaj.2.1, ?_, ?_⟩
  · intro i
    have hmem : a₂ i ∈ List.ofFn a₁ := hperm.mem_iff.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rcases List.mem_ofFn.mp hmem with ⟨j, hj⟩
    exact hj ▸ hmaj.1 j
  · have hs := hperm.sum_eq
    simp only [List.sum_ofFn] at hs
    exact hs.symm.trans hmaj.2.2.1
  · dsimp only
    intro p hp1 hpk
    have hpad : (List.ofFn (padZeros (max m₁ n) a₁)).Perm
        (List.ofFn (padZeros (max m₁ n) a₂)) := by
      rw [ofFn_padZeros_eq (le_max_left _ _), ofFn_padZeros_eq (le_max_left _ _)]
      exact hperm.append_right _
    rw [← sortDesc_eq_of_perm hpad]
    exact hmaj.2.2.2 p hp1 hpk

private lemma majorizes_rivalList_of_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} {i : ι} {n : ℕ} {b : Fin n → ℝ}
    (h : ∀ {m : ℕ} (e : Fin m ≃ {j : ι // j ≠ i}), Majorizes b (fun j => d (e j).1))
    {m : ℕ} (a : Fin m → ℝ) (ha : (List.ofFn a : Multiset ℝ) = rivalList d i) :
    Majorizes b a := by
  let e : Fin (Fintype.card {j : ι // j ≠ i}) ≃ {j : ι // j ≠ i} := (Fintype.equivFin _).symm
  refine majorizes_of_multiset_eq (h e) ?_
  rw [ha, rivalList]
  have h2 : (List.ofFn (fun j => d (e j).1) : Multiset ℝ) =
      ((Finset.univ : Finset {j : ι // j ≠ i}).val.map Subtype.val).map d := by
    rw [coe_ofFn_eq_univ_map, Multiset.map_map]
    have hm : (Finset.univ : Finset (Fin (Fintype.card {j : ι // j ≠ i}))).val.map e =
        (Finset.univ : Finset {j : ι // j ≠ i}).val := by
      change (Finset.univ.map e.toEmbedding).val = Finset.univ.val
      congr 1
      ext x; simp
    rw [← hm, Multiset.map_map]
    rfl
  rw [h2]
  congr 1
  change (Finset.univ.map ⟨Subtype.val, Subtype.val_injective⟩).val =
    (Finset.univ.erase i).val
  congr 1
  ext x
  simp

private lemma fixedBox_worstRival_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    (box : FixedBox) (hbox : box.Valid) (hh : 0 < box.h)
    (d : ι → ℝ) (hd : d ∈ box.region ι) (i : ι) (hi : 0 < d i) :
    let t := d i
    let rBox := box.worstRivalList t
    IsRivalList (1 - t) (rBox : Multiset ℝ) ∧
    (∀ {m : ℕ} (a : Fin m → ℝ), (List.ofFn a : Multiset ℝ) = rivalList d i →
      Majorizes (fun idx : Fin rBox.length => rBox[idx]) a) := by
  intro t rBox
  rcases hd with ⟨hd_simp, hd_leM, _, hAh_le, hAH_le, _⟩
  rcases hbox with ⟨_, hh_Hm, hHm_H, _, _⟩
  have hH : 0 < box.H := lt_of_lt_of_le hh (hh_Hm.trans hHm_H)
  have ht_le1 : t ≤ 1 := by
    have := Finset.single_le_sum (f := d) (fun j _ => hd_simp.1 j) (Finset.mem_univ i)
    linarith [hd_simp.2]
  let u' : ℝ := box.U - max (t - box.h) 0
  let v' : ℝ := box.V - max (t - box.H) 0
  have hsum_erase_h : ∑ j ∈ Finset.univ.erase i, max (d j - box.h) 0 ≤ u' := by
    have h1 := Finset.add_sum_erase Finset.univ (fun j => max (d j - box.h) 0) (Finset.mem_univ i)
    change totalExcess d box.h ≤ box.U at hAh_le
    unfold totalExcess at hAh_le
    dsimp [u', t]; linarith
  have hsum_erase_H : ∑ j ∈ Finset.univ.erase i, max (d j - box.H) 0 ≤ v' := by
    have h1 := Finset.add_sum_erase Finset.univ (fun j => max (d j - box.H) 0) (Finset.mem_univ i)
    change totalExcess d box.H ≤ box.V at hAH_le
    unfold totalExcess at hAH_le
    dsimp [v', t]; linarith
  have hu' : 0 ≤ u' :=
    (Finset.sum_nonneg fun j _ => le_max_right _ _).trans hsum_erase_h
  have hv' : 0 ≤ v' :=
    (Finset.sum_nonneg fun j _ => le_max_right _ _).trans hsum_erase_H
  have hU0 : 0 ≤ box.U := by dsimp [u'] at hu'; linarith [le_max_right (t - box.h) 0]
  have hV0 : 0 ≤ box.V := by dsimp [v'] at hv'; linarith [le_max_right (t - box.H) 0]
  let F : ℕ → ℝ := fun k => min (1 - t) (min ((k : ℝ) * box.h + u') ((k : ℝ) * box.H + v'))
  let D : ℕ → ℝ := box.worstRivalPrefix t
  have hD0 : D 0 = 0 := by simp [D, FixedBox.worstRivalPrefix]
  have hDpos : ∀ k : ℕ, 0 < k → D k = F k := by
    intro k hk
    simp only [D, FixedBox.worstRivalPrefix, hk.ne', ↓reduceIte, F, u', v']
    congr 2 <;> ring
  have hD_le_F : ∀ k : ℕ, D k ≤ F k := by
    intro k
    cases k with
    | zero =>
      rw [hD0]; simp only [F, Nat.cast_zero, zero_mul, zero_add]
      exact le_min (by linarith) (le_min hu' hv')
    | succ k => exact (hDpos (k + 1) (Nat.succ_pos _)).le
  have hD_mono : Monotone D := by
    refine monotone_nat_of_le_succ fun k => ?_
    rw [hDpos (k + 1) (Nat.succ_pos _)]
    refine (hD_le_F k).trans ?_
    simp only [F, Nat.cast_add, Nat.cast_one]
    exact min_le_min le_rfl (min_le_min (by nlinarith) (by nlinarith))
  have hD_conc : ∀ k : ℕ, D (k + 2) - D (k + 1) ≤ D (k + 1) - D k := by
    intro k
    have h1 := hD_le_F k
    have h2 := hD_le_F (k + 2)
    rw [hDpos (k + 1) (Nat.succ_pos _)]
    have hF : F k + F (k + 2) ≤ 2 * F (k + 1) := by
      simp only [F, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      have a1 : min (1 - t) (min ((k : ℝ) * box.h + u') ((k : ℝ) * box.H + v')) ≤ 1 - t :=
        min_le_left _ _
      have a2 : min (1 - t) (min ((k : ℝ) * box.h + u') ((k : ℝ) * box.H + v')) ≤
          (k : ℝ) * box.h + u' := (min_le_right _ _).trans (min_le_left _ _)
      have a3 : min (1 - t) (min ((k : ℝ) * box.h + u') ((k : ℝ) * box.H + v')) ≤
          (k : ℝ) * box.H + v' := (min_le_right _ _).trans (min_le_right _ _)
      have b1 : min (1 - t) (min (((k : ℝ) + 2) * box.h + u') (((k : ℝ) + 2) * box.H + v')) ≤
          1 - t := min_le_left _ _
      have b2 : min (1 - t) (min (((k : ℝ) + 2) * box.h + u') (((k : ℝ) + 2) * box.H + v')) ≤
          ((k : ℝ) + 2) * box.h + u' := (min_le_right _ _).trans (min_le_left _ _)
      have b3 : min (1 - t) (min (((k : ℝ) + 2) * box.h + u') (((k : ℝ) + 2) * box.H + v')) ≤
          ((k : ℝ) + 2) * box.H + v' := (min_le_right _ _).trans (min_le_right _ _)
      have : (F k + F (k + 2)) / 2 ≤ F (k + 1) := by
        simp only [F, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        exact le_min (by linarith) (le_min (by linarith) (by linarith))
      simp only [F, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at this
      linarith
    linarith
  let K := box.worstRivalLength
  have hK_pos : 1 ≤ K := le_max_left _ _
  have hD_stab : ∀ k : ℕ, K ≤ k → D k = 1 - t := by
    intro k hk
    rw [hDpos k (by omega)]
    have hK_eq : K = max 1 (max (Nat.ceil (1 / box.h)) (Nat.ceil (1 / box.H))) := by
      simp only [K, FixedBox.worstRivalLength, min_eq_left (le_min hU0 hV0),
        min_eq_left hV0, sub_zero]
    have hkh : 1 / box.h ≤ (k : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast ((le_max_left _ _).trans (le_max_right 1 _)).trans (hK_eq ▸ hk)
    have hkH : 1 / box.H ≤ (k : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast ((le_max_right _ _).trans (le_max_right 1 _)).trans (hK_eq ▸ hk)
    have h1 : 1 ≤ (k : ℝ) * box.h := (div_le_iff₀ hh).mp hkh
    have h2 : 1 ≤ (k : ℝ) * box.H := (div_le_iff₀ hH).mp hkH
    dsimp [F]
    exact min_eq_left (le_min (by linarith) (by linarith))
  have hr_len : rBox.length = K := by simp [rBox, FixedBox.worstRivalList, K]
  have hr_get : ∀ (idx : ℕ) (hidx : idx < rBox.length), rBox[idx] = D (idx + 1) - D idx := by
    intro idx hidx
    simp [rBox, FixedBox.worstRivalList, FixedBox.worstRivalEntry, D]
  have hr_nn : ∀ x ∈ rBox, 0 ≤ x := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
    rw [hr_get idx hidx]
    exact sub_nonneg.mpr (hD_mono (Nat.le_succ idx))
  have htele : ∀ p : ℕ, ∑ idx ∈ Finset.range p, (D (idx + 1) - D idx) = D p := by
    intro p
    induction p with
    | zero => simp [hD0]
    | succ p ih => rw [Finset.sum_range_succ, ih]; ring
  have hr_sum : rBox.sum = 1 - t := by
    have : rBox.sum = ∑ idx ∈ Finset.range K, (D (idx + 1) - D idx) := by
      rw [show rBox = (List.range K).map (fun idx => D (idx + 1) - D idx) by
        apply List.ext_getElem
        · simp [hr_len]
        · intro idx h1 h2; simpa using hr_get idx h1]
      exact list_range_map_sum (fun idx => D (idx + 1) - D idx) K
    rw [this, htele K, hD_stab K le_rfl]
  refine ⟨⟨fun x hx => hr_nn x hx, by simpa using hr_sum⟩, ?_⟩
  apply majorizes_rivalList_of_equiv
  intro m e
  have hsum_erase : ∑ j ∈ Finset.univ.erase i, d j = 1 - t := by
    have := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)
    dsimp [t]; linarith [hd_simp.2]
  have ha_sum : ∑ j : Fin m, d (e j).1 = 1 - t := by
    rw [Equiv.sum_comp e (fun x : {j : ι // j ≠ i} => d x.1), ← hsum_erase]
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x _; exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩
    · intro x _ y _ h; exact Subtype.ext h
    · intro x hx; exact ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩
  have hb_sum : ∑ idx : Fin rBox.length, rBox[idx] = 1 - t := by
    rw [← List.sum_ofFn]
    have : List.ofFn (fun idx : Fin rBox.length => rBox[idx]) = rBox := List.ofFn_getElem rBox
    rw [this, hr_sum]
  refine ⟨fun j => hd_simp.1 _, fun idx => hr_nn _ (List.getElem_mem _), ha_sum.trans hb_sum.symm, ?_⟩
  dsimp only
  intro p hp1 hpk
  set k := max m rBox.length
  let bFn : Fin rBox.length → ℝ := fun idx => rBox[idx]
  have hb_pad_eq : ∀ j : Fin k, padZeros k bFn j = D (j.1 + 1) - D j.1 := by
    intro j
    simp only [padZeros, bFn]
    by_cases hj : j.1 < rBox.length
    · rw [dif_pos hj]; exact hr_get j.1 hj
    · rw [dif_neg hj, hD_stab j.1 (by omega), hD_stab (j.1 + 1) (by omega), sub_self]
  have hb_anti : Antitone (padZeros k bFn) := by
    intro j₁ j₂ hj
    rw [hb_pad_eq, hb_pad_eq]
    have hanti : Antitone (fun n : ℕ => D (n + 1) - D n) :=
      antitone_nat_of_succ_le hD_conc
    exact hanti hj
  have hb_pref : prefixSum (sortDesc (padZeros k bFn)) p = D p := by
    rw [sortDesc_eq_self_of_antitone hb_anti]
    unfold prefixSum
    simp_rw [hb_pad_eq]
    rw [← Finset.sum_filter]
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < p), (D (j.1 + 1) - D j.1) =
        ∑ idx ∈ Finset.range p, (D (idx + 1) - D idx) := by
      refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro idx hidx
        have hip : idx < p := Finset.mem_range.mp hidx
        exact ⟨⟨idx, lt_of_lt_of_le hip hpk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hip⟩, rfl⟩
    rw [hbij, htele p]
  let aFn : Fin m → ℝ := fun j => d (e j).1
  change prefixSum (sortDesc (padZeros k aFn)) p ≤ prefixSum (sortDesc (padZeros k bFn)) p
  rw [hb_pref, hDpos p (by omega)]
  -- Bound `prefixSum (sortDesc (padZeros k a)) p` by summing `d` over a subset `S ⊆ univ.erase i` of card `≤ p`.
  let σ : Equiv.Perm (Fin k) := Tuple.sort (OrderDual.toDual ∘ padZeros k aFn)
  let P : Finset (Fin k) := (Finset.univ.filter fun j : Fin k => j.1 < p).map σ.toEmbedding
  let Sm : Finset (Fin m) := Finset.univ.filter fun j : Fin m => (⟨j.1, lt_of_lt_of_le j.2 (le_max_left _ _)⟩ : Fin k) ∈ P
  let S : Finset ι := Sm.map (e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩)
  have hS_sub : S ⊆ Finset.univ.erase i := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨(e j).2, Finset.mem_univ _⟩
  have hP_card : P.card ≤ p := by
    dsimp only [P]
    rw [Finset.card_map]
    have : (Finset.univ.filter fun j : Fin k => j.1 < p).card = p := by
      have h1 : (Finset.univ.filter fun j : Fin k => j.1 < p).map
          ⟨Fin.val, Fin.val_injective⟩ = Finset.range p := by
        ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_range]
        exact ⟨fun ⟨j, hj, hx⟩ => hx ▸ hj, fun hx => ⟨⟨x, lt_of_lt_of_le hx hpk⟩, hx, rfl⟩⟩
      have h2 := congrArg Finset.card h1
      simpa only [Finset.card_map, Finset.card_range] using h2
    omega
  have hS_card : S.card ≤ p := by
    dsimp only [S]
    rw [Finset.card_map]
    refine le_trans ?_ hP_card
    let emb : Fin m ↪ Fin k :=
      ⟨fun j => ⟨j.1, lt_of_lt_of_le j.2 (le_max_left _ _)⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
    have : Sm.map emb ⊆ P := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    simpa using Finset.card_le_card this
  have ha_pref : prefixSum (sortDesc (padZeros k aFn)) p = ∑ x ∈ S, d x := by
    have h1 : prefixSum (sortDesc (padZeros k aFn)) p = ∑ x ∈ P, padZeros k aFn x := by
      unfold prefixSum sortDesc
      dsimp only [P]
      rw [← Finset.sum_filter, Finset.sum_map]
      rfl
    rw [h1]
    have h2 : ∑ x ∈ P, padZeros k aFn x = ∑ j ∈ Sm, aFn j := by
      rw [← Finset.sum_filter_add_sum_filter_not P (fun x : Fin k => x.1 < m)]
      have hzero : ∑ x ∈ P.filter (fun x : Fin k => ¬ x.1 < m), padZeros k aFn x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp [padZeros, (Finset.mem_filter.mp hx).2]
      rw [hzero, add_zero]
      symm
      refine Finset.sum_bij
        (fun (j : Fin m) _ => (⟨j.1, lt_of_lt_of_le j.2 (le_max_left _ _)⟩ : Fin k))
        ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxP, hxm⟩
        exact ⟨⟨x.1, hxm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxP⟩, rfl⟩
      · intro j _; simp [padZeros, j.2]
    dsimp only [S]
    rw [h2, Finset.sum_map]
    rfl
  rw [ha_pref]
  have hSc : (S.card : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS_card
  dsimp [F]
  refine le_min ?_ (le_min ?_ ?_)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun x _ _ => hd_simp.1 x).trans hsum_erase.le
  · calc ∑ x ∈ S, d x ≤ ∑ x ∈ S, (box.h + max (d x - box.h) 0) :=
          Finset.sum_le_sum fun x _ => by linarith [le_max_left (d x - box.h) 0]
      _ = (S.card : ℝ) * box.h + ∑ x ∈ S, max (d x - box.h) 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) * box.h + u' := by
          have := (Finset.sum_le_sum_of_subset_of_nonneg hS_sub
            fun x _ _ => le_max_right _ _).trans hsum_erase_h
          nlinarith
  · calc ∑ x ∈ S, d x ≤ ∑ x ∈ S, (box.H + max (d x - box.H) 0) :=
          Finset.sum_le_sum fun x _ => by linarith [le_max_left (d x - box.H) 0]
      _ = (S.card : ℝ) * box.H + ∑ x ∈ S, max (d x - box.H) 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) * box.H + v' := by
          have := (Finset.sum_le_sum_of_subset_of_nonneg hS_sub
            fun x _ _ => le_max_right _ _).trans hsum_erase_H
          nlinarith

/-! ## 7b. Universe-lowering helpers via `ULift` -/

private lemma sum_ulift.{u} {ι : Type} [Fintype ι] (f : ι → ℝ) :
    (∑ x : ULift.{u} ι, f x.down) = ∑ j : ι, f j :=
  Equiv.sum_comp Equiv.ulift f

private lemma stdSimplex_ulift.{u} {ι : Type} [Fintype ι] {d : ι → ℝ}
    (hd : d ∈ stdSimplex ℝ ι) :
    (fun x : ULift.{u} ι => d x.down) ∈ stdSimplex ℝ (ULift.{u} ι) :=
  ⟨fun x => hd.1 x.down, (sum_ulift.{u} d).trans hd.2⟩

private lemma totalExcess_ulift.{u} {ι : Type} [Fintype ι] (d : ι → ℝ) (c : ℝ) :
    totalExcess (fun x : ULift.{u} ι => d x.down) c = totalExcess d c :=
  sum_ulift.{u} (fun j => max (d j - c) 0)

private lemma isLayerThreshold_ulift.{u} {ι : Type} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) :
    IsLayerThreshold tr (fun x : ULift.{u} ι => d x.down) = IsLayerThreshold tr d := by
  funext H
  simp only [IsLayerThreshold, totalExcess_ulift]

private lemma layerH_ulift.{u} {ι : Type} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) :
    layerH tr (fun x : ULift.{u} ι => d x.down) = layerH tr d := by
  have hP : ∀ P Q : ℝ → Prop, P = Q →
      (open Classical in if h : ∃ H, P H then Classical.choose h else 0) =
      (open Classical in if h : ∃ H, Q H then Classical.choose h else 0) := by
    rintro P _ rfl; rfl
  exact hP _ _ (isLayerThreshold_ulift.{u} tr d)

private lemma layerLowerH_ulift.{u} {ι : Type} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) :
    layerLowerH tr (fun x : ULift.{u} ι => d x.down) = layerLowerH tr d := by
  simp only [layerLowerH, layerH_ulift]

private lemma layerU_ulift.{u} {ι : Type} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) :
    layerU tr (fun x : ULift.{u} ι => d x.down) = layerU tr d := by
  simp only [layerU, layerLowerH_ulift, totalExcess_ulift]

private lemma layerV_ulift.{u} {ι : Type} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) :
    layerV tr (fun x : ULift.{u} ι => d x.down) = layerV tr d := by
  simp only [layerV, layerH_ulift, totalExcess_ulift]

private lemma layerN0_ulift.{u} {ι : Type} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) :
    layerN0 tr (fun x : ULift.{u} ι => d x.down) = layerN0 tr d := by
  simp only [layerN0, layerU_ulift, layerH_ulift]

private lemma layerN1_ulift.{u} {ι : Type} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ) :
    layerN1 tr (fun x : ULift.{u} ι => d x.down) = layerN1 tr d := by
  simp only [layerN1, layerU_ulift, layerV_ulift, layerH_ulift]

private lemma layerRStarList_ulift.{u} {ι : Type} [Fintype ι] (tr : LayerTriple) (d : ι → ℝ)
    (t : ℝ) :
    layerRStarList tr (fun x : ULift.{u} ι => d x.down) t = layerRStarList tr d t := by
  simp only [layerRStarList, layerRivalExcess, layerRivalY0, layerRivalY1,
    layerH_ulift, layerLowerH_ulift, layerV_ulift, layerN0_ulift, layerN1_ulift]

private lemma frozen_down.{u₁, u₂} (h : S_clm_d_frozen_price.{u₁, u₂}) :
    S_clm_d_frozen_price.{0, 0} := by
  refine ⟨?_, h.2.1, ?_, h.2.2.2⟩
  · intro ι _ tr b L d H U V hg hν hd hU hV hW hb
    have hU' : U = ClmDFrozenPrice.excess (fun x : ULift.{u₁} ι => d x.down) ((tr.g : ℝ) * H) :=
      hU.trans (sum_ulift.{u₁} (fun j => max (d j - (tr.g : ℝ) * H) 0)).symm
    have hV' : V = ClmDFrozenPrice.excess (fun x : ULift.{u₁} ι => d x.down) H :=
      hV.trans (sum_ulift.{u₁} (fun j => max (d j - H) 0)).symm
    have hres := h.1 tr b L (fun x : ULift.{u₁} ι => d x.down) H U V hg hν
      (stdSimplex_ulift.{u₁} hd) hU' hV' hW hb
    rwa [sum_ulift.{u₁} (fun j => frozenPriceCurve tr b L (d j))] at hres
  · intro tr b L H U hg hν0 hν1 hνw hw1 hb hl1 hL1 hL2 t ht
    have h3 := h.2.2.1 tr b L H U hg hν0 hν1 hνw hw1 hb hl1 hL1 hL2 t ht
    refine ⟨h3.1, h3.2.1, ?_⟩
    intro K s lam z Dk p hlam0 hlam1 hz1 hz2 hD1 hD2 hp hpair
    let emb : K ↪ ULift.{u₂} K := Equiv.ulift.symm.toEmbedding
    let s' : Finset (ULift.{u₂} K) := s.map emb
    have hmem : ∀ x ∈ s', x.down ∈ s := fun x hx => by
      rcases Finset.mem_map.mp hx with ⟨k, hk, rfl⟩; exact hk
    have hsum : ∀ f : K → ℝ, ∑ x ∈ s', f x.down = ∑ k ∈ s, f k := fun f => by
      dsimp only [s']; rw [Finset.sum_map]; rfl
    have hres := h3.2.2 s' (fun x => lam x.down) (fun x => z x.down)
      (fun x => Dk x.down) (fun x => p x.down)
      (fun x hx => hlam0 x.down (hmem x hx))
      (by rw [hsum]; exact hlam1)
      (by rw [hsum (fun k => lam k * (z k).1)]; exact hz1)
      (by rw [hsum (fun k => lam k * (z k).2)]; exact hz2)
      (by rw [hsum (fun k => lam k * (Dk k).1)]; exact hD1)
      (by rw [hsum (fun k => lam k * (Dk k).2)]; exact hD2)
      (fun x hx => hp x.down (hmem x hx))
      (fun x hx y hy => hpair x.down (hmem x hx) y.down (hmem y hy))
    dsimp only at hres ⊢
    rwa [hsum (fun k => lam k * p k)] at hres

private lemma fb_props_down.{u} (h : S_clm_fixed_box_props.{u}) :
    S_clm_fixed_box_props.{0} := by
  intro box hbox
  refine ⟨?_, (h box hbox).2⟩
  intro ι _ d hd
  have hd' : (fun x : ULift.{u} ι => d x.down) ∈ box.region (ULift.{u} ι) := by
    refine ⟨stdSimplex_ulift.{u} hd.1, fun x => hd.2.1 x.down, ?_, ?_, ?_, ?_⟩
    · rw [totalExcess_ulift]; exact hd.2.2.1
    · rw [totalExcess_ulift]; exact hd.2.2.2.1
    · rw [totalExcess_ulift]; exact hd.2.2.2.2.1
    · intro hβ; rw [totalExcess_ulift]; exact hd.2.2.2.2.2 hβ
  have hres := (h box hbox).1 (fun x : ULift.{u} ι => d x.down) hd'
  exact ⟨by simpa [sum_ulift.{u} (fun j => box.priceCurve (d j))] using hres.1,
    fun j => hres.2 (ULift.up j)⟩

private lemma adapt_down.{u} (h : S_clm_adaptive_layer_props.{u}) :
    S_clm_adaptive_layer_props.{0} := by
  intro ι _ d hd hdM tr htr htrM
  have hres := h (fun x : ULift.{u} ι => d x.down) (stdSimplex_ulift.{u} hd)
    (fun x => hdM x.down) tr htr htrM
  dsimp only at hres ⊢
  rcases hres with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  rw [isLayerThreshold_ulift] at h1
  rw [layerH_ulift, totalExcess_ulift] at h3
  rw [layerH_ulift] at h4
  rw [layerN0_ulift, layerLowerH_ulift,
    sum_ulift.{u} (fun j => layerDelta0 (layerLowerH tr d) (d j))] at h5
  rw [layerN1_ulift, layerLowerH_ulift, layerH_ulift,
    sum_ulift.{u} (fun j => layerDelta1 (layerLowerH tr d) (layerH tr d) (d j))] at h6
  rw [layerN0_ulift, layerN1_ulift] at h7
  rw [layerN1_ulift] at h8
  rw [layerN0_ulift] at h9
  rw [layerH_ulift, layerN0_ulift, layerN1_ulift] at h10
  rw [layerU_ulift, layerH_ulift, layerN0_ulift] at h11
  refine ⟨h1, ?_, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hcomp : Continuous (fun (d' : ι → ℝ) (x : ULift.{u} ι) => d' x.down) :=
    continuous_pi fun x => continuous_apply x.down
  have hmaps : Set.MapsTo (fun (d' : ι → ℝ) (x : ULift.{u} ι) => d' x.down)
      {d' | d' ∈ stdSimplex ℝ ι ∧ ∀ j : ι, d' j ≤ sec7M}
      {d' | d' ∈ stdSimplex ℝ (ULift.{u} ι) ∧ ∀ j : ULift.{u} ι, d' j ≤ sec7M} :=
    fun d' hd' => ⟨stdSimplex_ulift.{u} hd'.1, fun x => hd'.2 x.down⟩
  have h2' := h2.comp hcomp.continuousOn hmaps
  exact h2'.congr fun d' _ => (layerH_ulift.{u} tr d').symm

private lemma ranges_down.{u} (h : S_clm_bank_small_ranges.{u}) :
    S_clm_bank_small_ranges.{0} := by
  intro ι _ d hd hpsi hdM
  have hpsi' : (28 / 100 : ℝ) ≤ psi (fun x : ULift.{u} ι => d x.down) (9 / 100) := by
    simpa only [psi, totalExcess_ulift] using hpsi
  have hres := h (fun x : ULift.{u} ι => d x.down) (stdSimplex_ulift.{u} hd) hpsi'
    (fun x => hdM x.down)
  dsimp only at hres ⊢
  simpa only [layerH_ulift, layerN0_ulift] using hres

private lemma rstar_down_use.{u} (h : S_clm_rstar_majorizes.{u})
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (tr : LayerTriple) (htr : tr.Valid) (d : ι → ℝ) (hd : d ∈ stdSimplex ℝ ι)
    (i : ι) (hi : 0 < d i) :
    (layerRStarList tr d (d i)).sum = 1 - d i ∧
    ∀ {m : ℕ} (e : Fin m ≃ {j : ι // j ≠ i}),
      Majorizes (fun idx : Fin (layerRStarList tr d (d i)).length =>
        (layerRStarList tr d (d i))[idx]) (fun j : Fin m => d (e j).1) := by
  have hres := h tr htr (fun x : ULift.{u} ι => d x.down) (stdSimplex_ulift.{u} hd)
    (ULift.up i) hi
  have heq : layerRStarList tr (fun x : ULift.{u} ι => d x.down) (d i) =
      layerRStarList tr d (d i) := layerRStarList_ulift.{u} tr d (d i)
  refine ⟨heq ▸ hres.2.2.2.2.1, ?_⟩
  intro m e
  let e' : Fin m ≃ {x : ULift.{u} ι // x ≠ ULift.up i} :=
    e.trans (Equiv.subtypeEquiv Equiv.ulift.symm fun j =>
      ⟨fun h he => h (congrArg ULift.down he), fun h he => h (ULift.ext _ _ he)⟩)
  have hm := hres.2.2.2.2.2.1 e'
  have hcast : ∀ (l₁ l₂ : List ℝ), l₁ = l₂ →
      Majorizes (fun idx : Fin l₁.length => l₁[idx]) (fun j : Fin m => d (e j).1) →
      Majorizes (fun idx : Fin l₂.length => l₂[idx]) (fun j : Fin m => d (e j).1) := by
    rintro _ _ rfl hx; exact hx
  exact hcast _ _ heq hm

private lemma lem81_down.{u} (h : S_lem_8_1.{u}) : S_lem_8_1.{0} := by
  intro ι _ _ d hd_nn hd_sum hd_le i hi g ν wbar H hg0 hg1 hν0 hνw hH0 hroot hgH c hc m
  let d' : ULift.{u} ι → ℝ := fun x => d x.down
  have hU : (∑ x : ULift.{u} ι, max (d' x - g * H) 0) = ∑ j : ι, max (d j - g * H) 0 :=
    sum_ulift.{u} (fun j => max (d j - g * H) 0)
  have hV : (∑ x : ULift.{u} ι, max (d' x - H) 0) = ∑ j : ι, max (d j - H) 0 :=
    sum_ulift.{u} (fun j => max (d j - H) 0)
  have hsec_eq : (∀ x : ULift.{u} ι, x ≠ ULift.up i → d' x ≤ H) =
      (∀ j : ι, j ≠ i → d j ≤ H) := by
    apply propext
    constructor
    · intro hx j hj; exact hx (ULift.up j) (fun he => hj (congrArg ULift.down he))
    · intro hj x hx; exact hj x.down (fun he => hx (ULift.ext _ _ he))
  have hres := h d' (fun x => hd_nn x.down) ((sum_ulift.{u} d).trans hd_sum)
    (fun x => hd_le x.down) (ULift.up i) hi g ν wbar H hg0 hg1 hν0 hνw hH0
    (by rw [hV, hU]; exact hroot) hgH c (by rw [hU, hV, hsec_eq]; exact hc) m
  dsimp only at hres ⊢
  simp only [hU, hV] at hres
  exact hres

private lemma lem82_down.{u} (h : S_lem_8_2.{u}) : S_lem_8_2.{0} := by
  intro T hT t ht0 htM η hη K s hcard r rStar lam p f hr_nn hr_sum hlam_nn hlam_sum
    hrStar hp hf htest hfee
  let emb : K ↪ ULift.{u} K := Equiv.ulift.symm.toEmbedding
  let s' : Finset (ULift.{u} K) := s.map emb
  have hmem : ∀ x ∈ s', x.down ∈ s := fun x hx => by
    rcases Finset.mem_map.mp hx with ⟨k, hk, rfl⟩; exact hk
  have hsum : ∀ g : K → ℝ, ∑ x ∈ s', g x.down = ∑ k ∈ s, g k := fun g => by
    dsimp only [s']; rw [Finset.sum_map]; rfl
  obtain ⟨pStar, hle, hpv, hpass⟩ := h T hT t ht0 htM η hη s'
    (by simpa [s'] using hcard)
    (fun x => r x.down) rStar (fun x => lam x.down) (fun x => p x.down) (fun x => f x.down)
    (fun x hx => hr_nn x.down (hmem x hx))
    (fun x hx => hr_sum x.down (hmem x hx))
    (fun x hx => hlam_nn x.down (hmem x hx))
    (by rw [hsum]; exact hlam_sum)
    (fun l => by rw [hsum (fun k => lam k * (r k).getD l 0)]; exact hrStar l)
    (fun x hx => hp x.down (hmem x hx))
    (fun x hx => hf x.down (hmem x hx))
    (fun x hx => htest x.down (hmem x hx))
    (fun x hx y hy hne => hfee x.down (hmem x hx) y.down (hmem y hy)
      (fun he => hne (ULift.ext _ _ he)))
  refine ⟨pStar, ?_, hpv, fun m hm hrm => hpass m hm (fun x hx => hrm x.down (hmem x hx))⟩
  simpa only [avgPrice, hsum (fun k => lam k * p k)] using hle

/-! ## 8. Core moving-box analysis (used for both `ValidRegionCollection` and `meshTestPasses`) -/

set_option maxHeartbeats 1600000 in
private lemma movingBox_vertex_analysis
    (h_frozen : S_clm_d_frozen_price.{0, 0})
    (h_v4 : S_clm_v4)
    (h_adapt : S_clm_adaptive_layer_props.{0})
    (h_lem81 : S_lem_8_1.{0})
    {n : ℕ} {d : Fin (n + 1) → ℝ} (hd : d ∈ stdSimplex ℝ (Fin (n + 1)))
    {fam : ClmV4.Family} {cell : ClmV4.CellRow} (hcell : cell ∈ ClmV4.cellsOf fam)
    {box : FrozenGridBox}
    (happ : (toMovingBoxRegion fam cell box).applies d)
    (i : Fin (n + 1)) (hi : 0 < d i) :
    let mb := toMovingBoxRegion fam cell box
    let t := d i
    ClmDFiniteLP.delta * t ≤ mb.curve t ∧
    mb.curve t ≤ t / ClmDFiniteLP.capM ∧
    (S_clm_v1 → S_lem_8_2.{0} → Lem71Marked0 → S_clm_rstar_majorizes → V4AuxSegsPass →
      sec7Kappa t * t < mb.curve t →
      ∃ bUpper ∈ Set.Icc (mb.curve t) 1,
        meshTestPasses paperCostTable i d
          (fun π => sec7Control t (predecessorMass d π.precedes i))
          bUpper (1 - bUpper) 1) := by
  classical
  intro mb t
  rcases happ with ⟨hdM, H, U, V, hH_pos, hU_eq, hV_eq, hW_eq, hbox_mem, ha0, ha1, hb0, hb1, hsec⟩
  have hdM' : ∀ j, d j ≤ sec7M := fun j => capM_eq_sec7M ▸ hdM j
  have hdM66 : ∀ j, d j ≤ 66 / 100 := fun j => by
    have := hdM' j; norm_num [sec7M, sec7MQ] at this; linarith
  obtain ⟨hg_cast, hν_cast, hw_cast⟩ := fam_triple_casts fam
  obtain ⟨htr_valid, htr_gM⟩ := fam_triple_valid fam
  obtain ⟨hfg, hfν0, hfν1, hfνw, hfw1⟩ := fam_frozen_bounds fam
  have htr_g0 : 0 < fam.triple.g := htr_valid.1
  have htr_g1 : fam.triple.g < 1 := htr_valid.2.1
  have htr_ν0 : 0 ≤ fam.triple.ν := htr_valid.2.2.1
  have htr_νw : fam.triple.ν < fam.triple.wbar := htr_valid.2.2.2.1
  have hU_tot : U = totalExcess d (fam.triple.g * H) := by
    simpa [ClmDFiniteLP.excess, totalExcess, toMovingBoxRegion, hg_cast] using hU_eq
  have hV_tot : V = totalExcess d H := by
    simpa [ClmDFiniteLP.excess, totalExcess] using hV_eq
  have hW_tot : V + fam.triple.ν * U = fam.triple.wbar := by
    simpa [toMovingBoxRegion, hν_cast, hw_cast] using hW_eq
  have hH_thresh : IsLayerThreshold fam.triple d H :=
    ⟨hH_pos, by rw [← hV_tot, ← hU_tot, hW_tot]⟩
  have had := h_adapt d hd hdM' fam.triple htr_valid htr_gM
  have ⟨_, hH_uniq⟩ := layerH_spec had.1
  have hH_eq : H = layerH fam.triple d := hH_uniq H hH_thresh
  have hH_lt_M : H < sec7M := hH_eq ▸ had.2.2.2.1
  have hH_ge : (9 / 100 : ℝ) ≤ H := by
    have h1 := hbox_mem.1
    simp only [toMovingBoxRegion, FrozenGridBox.H0, frozenMinH, frozenGridSpacing] at h1
    push_cast at h1
    have : (0 : ℝ) ≤ (box.hIdx.val : ℝ) * (1 / 10 ^ 9) := by positivity
    linarith
  have hgH_pos : 0 < fam.triple.g * H := mul_pos htr_g0 hH_pos
  have h1gH_pos : 0 < (1 - fam.triple.g) * H := mul_pos (by linarith) hH_pos
  have hgH_lt : fam.triple.g * H < 34 / 100 := by
    have hM : sec7M = 66 / 100 := by norm_num [sec7M, sec7MQ]
    have : fam.triple.g * H < fam.triple.g * sec7M := mul_lt_mul_of_pos_left hH_lt_M htr_g0
    linarith
  set n0 : ℝ := (1 - U) / (fam.triple.g * H)
  set n1 : ℝ := (U - V) / ((1 - fam.triple.g) * H)
  have hrect_mem : (n0, n1) ∈ cell.toCountRegion.rect := by
    simp only [CountRegion.rect, Set.mem_prod, Set.mem_Icc, ClmV4.CellRow.toCountRegion]
    simp only [toMovingBoxRegion, hg_cast] at ha0 ha1 hb0 hb1
    push_cast at ha0 ha1 hb0 hb1 ⊢
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact (le_div_iff₀ hgH_pos).mpr ha0
    · exact (div_le_iff₀ hgH_pos).mpr ha1
    · exact (le_div_iff₀ h1gH_pos).mpr hb0
    · exact (div_le_iff₀ h1gH_pos).mpr hb1
  have hsec_v4 : cell.b < 2 * ClmV4.countDenom →
      ∀ x1 x2 : Fin (n + 1), H < d x1 → H < d x2 → x1 = x2 := by
    intro hb x1 x2 hx1 hx2
    have hbQ : (toMovingBoxRegion fam cell box).b0 < 2 := by
      simp only [toMovingBoxRegion, ClmV4.countDenom]
      have : (cell.b : ℚ) < 64 := by
        simp only [ClmV4.countDenom] at hb; exact_mod_cast hb
      linarith
    by_contra hne
    exact not_lt_of_ge (hsec hbQ x1 x2 hne hx1) hx2
  have hcovers : ClmV4.cellCovers cell fam.triple d H := by
    simp only [ClmV4.cellCovers, ← hU_tot, ← hV_tot]
    exact ⟨hrect_mem, hsec_v4⟩
  obtain ⟨hcell_rect, hcell_valid, hcell_l1⟩ := h_v4.2.1 fam cell hcell
  obtain ⟨hω_pos, ⟨m, hω_inv⟩, _, ⟨ib, hib⟩, _, hbHi_eq⟩ := hcell_rect
  -- Nonnegativity of `L(H, U)`
  have hn0_eq : n0 = layerN0 fam.triple d := by
    simp [n0, layerN0, layerU, layerLowerH, ← hH_eq, hU_tot]
  have hn1_eq : n1 = layerN1 fam.triple d := by
    simp [n1, layerN1, layerU, layerV, layerLowerH, ← hH_eq, hU_tot, hV_tot]
  have hU_layer : layerU fam.triple d = U := by
    simp [layerU, layerLowerH, ← hH_eq, hU_tot]
  have hz_eq : countRegionZ fam.triple n0 n1 = (H, U) := by
    have hHeq := had.2.2.2.2.2.2.2.2.2.1
    have hUeq := had.2.2.2.2.2.2.2.2.2.2
    rw [← hH_eq, ← hn0_eq, ← hn1_eq] at hHeq
    rw [hU_layer, ← hH_eq, ← hn0_eq] at hUeq
    simp only [countRegionZ, countRegionH, countRegionDenom, countRegionU]
    rw [← hHeq, ← hUeq]
  have hL_nn : 0 ≤ ((toFrozenAffineL cell).toReal.eval (H, U)).1 ∧
      0 ≤ ((toFrozenAffineL cell).toReal.eval (H, U)).2 := by
    rw [toFrozenAffineL_eval, ← hz_eq]
    exact hcell_valid.2.2.2 (n0, n1) hrect_mem
  have hL_l1 : (toFrozenAffineL cell).toReal.l1Norm ≤ 40 := by
    rw [toFrozenAffineL_l1Norm]; exact hcell_l1
  -- Choose occurring `RoundedCase`
  let secProp : Prop := ∀ x1 x2 : Fin (n + 1), H < d x1 → H < d x2 → x1 = x2
  let c : RoundedCase :=
    if t ≤ fam.triple.g * H then .case0
    else if t ≤ H then .case1
    else if 2 * ClmV4.countDenom ≤ cell.b then .case2
    else .case3
  have hocc : ClmV4.occCase cell fam.triple H t secProp c := by
    dsimp only [c]
    split_ifs with h1 h2 h3
    · exact ⟨hi, h1⟩
    · exact ⟨lt_of_not_ge h1, h2⟩
    · exact ⟨lt_of_not_ge h2, h3⟩
    · exact ⟨lt_of_not_ge h2, Nat.lt_of_not_ge h3, hsec_v4 (Nat.lt_of_not_ge h3)⟩
  have hcaseCond : roundedCaseCond fam.triple.g H n1 t (∀ j, j ≠ i → d j ≤ H) c := by
    dsimp only [c]
    split_ifs with h1 h2 h3
    · exact ⟨hi, h1⟩
    · exact ⟨lt_of_not_ge h1, h2⟩
    · refine ⟨lt_of_not_ge h2, ?_⟩
      have hb_ge : (2 : ℝ) ≤ cell.toCountRegion.n1Lo := by
        simp only [ClmV4.CellRow.toCountRegion, ClmV4.countDenom]
        have : (64 : ℝ) ≤ (cell.b : ℝ) := by
          simp only [ClmV4.countDenom] at h3; exact_mod_cast h3
        linarith
      exact hb_ge.trans hrect_mem.2.1
    · have hblt : cell.b < 2 * ClmV4.countDenom := Nat.lt_of_not_ge h3
      have hHt : H < t := lt_of_not_ge h2
      have hsec_i : ∀ j, j ≠ i → d j ≤ H := fun j hji =>
        le_of_not_gt fun hj => hji (hsec_v4 hblt j i hj hHt)
      have hn1_le2 : n1 ≤ 2 := by
        have hlo_lt : cell.toCountRegion.n1Lo < 2 := by
          simp only [ClmV4.CellRow.toCountRegion, ClmV4.countDenom]
          have : (cell.b : ℝ) < 64 := by
            simp only [ClmV4.countDenom] at hblt; exact_mod_cast hblt
          linarith
        have hω_mul : cell.omega * (2 : ℝ) ^ m = 1 := by
          rw [← hω_inv, mul_one_div_cancel hω_pos.ne']
        have hib_lt : (ib : ℝ) < ((2 * 2 ^ m : ℕ) : ℝ) := by
          have : (ib : ℝ) * cell.omega < 2 := hib ▸ hlo_lt
          have h2 : (ib : ℝ) * (cell.omega * (2 : ℝ) ^ m) < 2 * (2 : ℝ) ^ m := by
            rw [← mul_assoc]; exact mul_lt_mul_of_pos_right this (by positivity)
          rw [hω_mul, mul_one] at h2
          simpa [Nat.cast_mul, Nat.cast_pow] using h2
        have hib_le : ib + 1 ≤ ((2 * 2 ^ m : ℕ) : ℤ) := by
          have : ib < ((2 * 2 ^ m : ℕ) : ℤ) := by exact_mod_cast hib_lt
          omega
        have hhi_le : cell.toCountRegion.n1Lo + cell.omega ≤ 2 := by
          rw [hib]
          have h1 : ((ib + 1 : ℤ) : ℝ) * cell.omega ≤ ((2 * 2 ^ m : ℕ) : ℝ) * cell.omega :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hib_le) hω_pos.le
          have h2 : ((2 * 2 ^ m : ℕ) : ℝ) * cell.omega = 2 := by
            push_cast; rw [mul_assoc, mul_comm ((2 : ℝ) ^ m), hω_mul, mul_one]
          push_cast at h1
          linarith
        have hn1Hi : cell.toCountRegion.n1Hi ≤ cell.toCountRegion.n1Lo + cell.omega := by
          rcases hbHi_eq with h | h <;> linarith
        exact hrect_mem.2.2.trans (hn1Hi.trans hhi_le)
      refine ⟨hHt, ?_⟩
      rcases lt_or_eq_of_le hn1_le2 with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hsec_i⟩
  -- Apply Lemma 8.1
  have h81 := h_lem81 d hd.1 hd.2 hdM66 i hi fam.triple.g fam.triple.ν fam.triple.wbar H
    htr_g0 htr_g1 htr_ν0 htr_νw hH_pos
    (by rw [show (∑ j, max (d j - H) 0) = V from hV_tot.symm,
            show (∑ j, max (d j - fam.triple.g * H) 0) = U from hU_tot.symm]; exact hW_tot)
    hgH_lt c (by simpa [n1, hU_tot, hV_tot, totalExcess] using hcaseCond) m
  set y0 : ℝ := n0 - layerDelta0 (fam.triple.g * H) t
  set y1 : ℝ := n1 - layerDelta1 (fam.triple.g * H) H t
  have hΔ1_eq : layerDelta1 (fam.triple.g * H) H t =
      min 1 (max (t - fam.triple.g * H) 0 / ((1 - fam.triple.g) * H)) := by
    simp only [layerDelta1]; congr 2; ring
  set ωInv : ℝ := (2 ^ m : ℝ)
  set q0 : ℤ := ⌊y0 * ωInv⌋
  set q1 : ℤ := ⌊y1 * ωInv⌋
  set f0 : ℝ := y0 * ωInv - (q0 : ℝ)
  set f1 : ℝ := y1 * ωInv - (q1 : ℝ)
  set lo0 : ℝ := (q0 : ℝ) / ωInv
  set hi0 : ℝ := ((q0 + 1 : ℤ) : ℝ) / ωInv
  set lo1 : ℝ := (q1 : ℝ) / ωInv
  set hi1 : ℝ := ((q1 + 1 : ℤ) : ℝ) / ωInv
  set pDown : ℝ × ℝ := (lo0, lo1)
  set pMid : ℝ × ℝ := if f0 ≤ f1 then (lo0, hi1) else (hi0, lo1)
  set pUp : ℝ × ℝ := (hi0, hi1)
  let K : Finset (ℝ × ℝ) :=
    {pDown} ∪ (if f0 ≠ f1 then {pMid} else ∅) ∪ (if 0 < min f0 f1 then {pUp} else ∅)
  let ρ : ℝ × ℝ → ℝ := fun k =>
    (if k = pDown then 1 - max f0 f1 else 0) +
    (if f0 ≠ f1 ∧ k = pMid then |f0 - f1| else 0) +
    (if 0 < min f0 f1 ∧ k = pUp then min f0 f1 else 0)
  let lam : ℝ × ℝ → ℝ := fun k =>
    ρ k * H / roundedH fam.triple.g fam.triple.ν fam.triple.wbar c k t
  have h81' :
      (∀ k ∈ K, 0 < roundedH fam.triple.g fam.triple.ν fam.triple.wbar c k t) ∧
      ∑ k ∈ K, lam k = 1 ∧
      ∑ k ∈ K, lam k • roundedZ fam.triple.g fam.triple.ν fam.triple.wbar c k t = (H, U) ∧
      ∑ k ∈ K, lam k • roundedD fam.triple.g fam.triple.ν fam.triple.wbar c k t =
        (max (t - fam.triple.g * H) 0 - t * U, max (t - H) 0 - t * V) ∧
      ∀ l : ℕ, 1 ≤ l →
        ∑ k ∈ K, lam k * roundedREntry fam.triple.g fam.triple.ν fam.triple.wbar c k t l =
          (if l = 1 then V - max (t - H) 0 else 0) +
            H * (fam.triple.g * roundedPhi l y0 + (1 - fam.triple.g) * roundedPhi l y1) := by
    have hU' : (∑ j, max (d j - fam.triple.g * H) 0) = U := hU_tot.symm
    have hV' : (∑ j, max (d j - H) 0) = V := hV_tot.symm
    have hy0' : (1 - U) / (fam.triple.g * H) - min 1 (t / (fam.triple.g * H)) = y0 := rfl
    have hy1' : (U - V) / ((1 - fam.triple.g) * H) -
        min 1 (max (t - fam.triple.g * H) 0 / ((1 - fam.triple.g) * H)) = y1 := by
      simp [y1, n1, hΔ1_eq]
    dsimp only at h81
    simp only [hU', hV'] at h81
    simp only [show d i = t from rfl] at h81
    simp only [hy0', hy1'] at h81
    dsimp only [K, ρ, lam, pDown, pMid, pUp, lo0, hi0, lo1, hi1, f0, f1, q0, q1, ωInv]
    convert h81
  obtain ⟨hHk_pos, hlam_sum, hlam_z, hlam_D, hlam_r⟩ := h81'
  have hK_eq : roundCountSupport cell.omega y0 y1 = K :=
    roundCountSupport_eq_K hω_pos hω_inv y0 y1
  have hlam_nn : ∀ k ∈ K, 0 ≤ lam k := by
    intro k hk
    have hf0_1 : f0 < 1 := by
      dsimp only [f0, q0]; linarith [Int.lt_floor_add_one (y0 * ωInv)]
    have hf1_1 : f1 < 1 := by
      dsimp only [f1, q1]; linarith [Int.lt_floor_add_one (y1 * ωInv)]
    have hρ : 0 ≤ ρ k := by
      dsimp only [ρ]
      refine add_nonneg (add_nonneg ?_ ?_) ?_
      · split_ifs
        · linarith [max_lt hf0_1 hf1_1]
        · rfl
      · split_ifs
        · exact abs_nonneg _
        · rfl
      · split_ifs with h
        · exact h.1.le
        · rfl
    exact div_nonneg (mul_nonneg hρ hH_pos.le) (hHk_pos k hk).le
  -- Apply `(V4)` part (4)
  have hv4_4 := h_v4.2.2.2.2.2 fam cell hcell d H hd hdM' hH_thresh hH_ge hcovers i hi c hocc
  simp only [← hU_tot, ← hV_tot] at hv4_4
  obtain ⟨t0, t1, hgrid, ht0, ht1, hstrict, hex_seg, hpair_ineq⟩ := hv4_4
  have hex_seg' : ∀ kp ∈ K, ∃ seg ∈ ClmV4.segsOf fam, seg.matchesKey cell.h c kp t0 t1 := by
    intro kp hkp; exact hex_seg kp (hK_eq.symm ▸ hkp)
  let segOf : ℝ × ℝ → ClmV4.SegRow := fun kp =>
    if h : kp ∈ K then Classical.choose (hex_seg' kp h) else ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have hseg_mem : ∀ kp ∈ K, segOf kp ∈ ClmV4.segsOf fam := fun kp h => by
    simp only [segOf, dif_pos h]; exact (Classical.choose_spec (hex_seg' kp h)).1
  have hseg_key : ∀ kp ∈ K, (segOf kp).matchesKey cell.h c kp t0 t1 := fun kp h => by
    simp only [segOf, dif_pos h]; exact (Classical.choose_spec (hex_seg' kp h)).2
  let pFn : ℝ × ℝ → ℝ := fun kp => (segOf kp).priceAt t
  let fFn : ℝ × ℝ → ℝ := fun kp => (segOf kp).feeReal
  have ht_in_seg : ∀ kp ∈ K, t ∈ Set.Icc (segOf kp).tLoReal (segOf kp).tHiReal := fun kp h => by
    have hk := hseg_key kp h
    simp only [Set.mem_Icc, ClmV4.SegRow.tLoReal, ClmV4.SegRow.tHiReal, hk.2.2.2.2.1,
      hk.2.2.2.2.2]
    exact ⟨ht0, ht1⟩
  have hp_valid : ∀ kp ∈ K, ValidAuxPrice t (pFn kp) := fun kp h =>
    (h_v4.2.2.1 fam (segOf kp) (hseg_mem kp h)).2.2.2.2.2.2.2 t (ht_in_seg kp h) |>.2.1
  have hf_valid : ∀ kp ∈ K, ValidAuxAllowance (fFn kp) := fun kp h =>
    (h_v4.2.2.1 fam (segOf kp) (hseg_mem kp h)).2.2.1
  -- Apply Claim D.1 part (3)
  have hfr3 := h_frozen.2.2.1 (toFrozenFamily fam).triple box (toFrozenAffineL cell).toReal H U
    hfg hfν0 hfν1 hfνw hfw1 hbox_mem hL_l1 hL_nn.1 hL_nn.2 t hi
  have hlam_z1 : ∑ k ∈ K, lam k * (roundedZ fam.triple.g fam.triple.ν fam.triple.wbar c k t).1 = H := by
    have := congrArg Prod.fst hlam_z
    simpa [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] using this
  have hlam_z2 : ∑ k ∈ K, lam k * (roundedZ fam.triple.g fam.triple.ν fam.triple.wbar c k t).2 = U := by
    have := congrArg Prod.snd hlam_z
    simpa [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using this
  have hlam_D1 : ∑ k ∈ K, lam k * (roundedD fam.triple.g fam.triple.ν fam.triple.wbar c k t).1 =
      (unfrozenD (toFrozenFamily fam).triple H U t).1 := by
    have := congrArg Prod.fst hlam_D
    simpa [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, unfrozenD, movingPriceD, hg_cast] using this
  have hlam_D2 : ∑ k ∈ K, lam k * (roundedD fam.triple.g fam.triple.ν fam.triple.wbar c k t).2 =
      (unfrozenD (toFrozenFamily fam).triple H U t).2 := by
    have := congrArg Prod.snd hlam_D
    have hV_sub : V = fam.triple.wbar - fam.triple.ν * U := by linarith
    simpa [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, unfrozenD, movingPriceD, hν_cast, hw_cast,
      hV_sub] using this
  have hfr_app := hfr3.2.2 K lam
    (fun k => roundedZ fam.triple.g fam.triple.ν fam.triple.wbar c k t)
    (fun k => roundedD fam.triple.g fam.triple.ν fam.triple.wbar c k t)
    pFn hlam_nn hlam_sum hlam_z1 hlam_z2 hlam_D1 hlam_D2
    (fun k hk => by
      have := (hp_valid k hk).2
      rwa [← capM_eq_sec7M, capM_eq_frozenM] at this)
    (fun k1 hk1 k2 hk2 => by
      have hpi := (hpair_ineq k1 (hK_eq.symm ▸ hk1) (segOf k1) (hseg_mem k1 hk1)
        (hseg_key k1 hk1) k2 (hK_eq.symm ▸ hk2) (segOf k2) (hseg_mem k2 hk2)
        (hseg_key k2 hk2)).1
      simpa [ClmV4.RoundedPriceIneqWithMargin, ClmDFrozenPrice.dot, pairDot,
        toFrozenAffineL_eval, pFn] using hpi)
  have hB_lo : ClmDFiniteLP.delta * t ≤ mb.curve t := hfr_app.2.2.2.1
  have hB_hi : mb.curve t ≤ t / ClmDFiniteLP.capM := by
    rw [capM_eq_frozenM]; exact hfr_app.2.2.2.2.1
  refine ⟨hB_lo, hB_hi, ?_⟩
  intro h_v1 h_lem82 h_lem71 h_rstar h_v5aux hκ_lt
  -- Now obtain `pStar ≥ pbar` from Lemma 8.2 and `h_v5aux`
  have hK_card : K.card ≤ 3 := by
    have c1 : ({pDown} : Finset (ℝ × ℝ)).card ≤ 1 := by simp
    have c2 : (if f0 ≠ f1 then ({pMid} : Finset (ℝ × ℝ)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have c3 : (if 0 < min f0 f1 then ({pUp} : Finset (ℝ × ℝ)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    calc K.card
        ≤ (({pDown} ∪ if f0 ≠ f1 then ({pMid} : Finset (ℝ × ℝ)) else ∅) : Finset (ℝ × ℝ)).card +
            ((if 0 < min f0 f1 then ({pUp} : Finset (ℝ × ℝ)) else ∅) : Finset (ℝ × ℝ)).card :=
          Finset.card_union_le _ _
      _ ≤ ({pDown} : Finset (ℝ × ℝ)).card +
            (if f0 ≠ f1 then ({pMid} : Finset (ℝ × ℝ)) else ∅).card +
            (if 0 < min f0 f1 then ({pUp} : Finset (ℝ × ℝ)) else ∅).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 3 := by omega
  let rFn : ℝ × ℝ → List ℝ := fun k =>
    roundedRList fam.triple.g fam.triple.ν fam.triple.wbar c k t
  let rStar : List ℝ := layerRStarList fam.triple d t
  have hr_nn : ∀ k ∈ K, ∀ w ∈ rFn k, 0 ≤ w := fun k hk => by
    have hkey := hseg_key k hk
    have hv := (h_v4.2.2.1 fam (segOf k) (hseg_mem k hk)).2.2.2.2.2.2.2 t (ht_in_seg k hk) |>.2.2
    rwa [hkey.2.2.1, hkey.2.2.2.1] at hv
  have hr_sum : ∀ k ∈ K, (rFn k).sum = 1 - t := fun k hk => by
    have hkey := hseg_key k hk
    have hv := h_v4.2.2.1 fam (segOf k) (hseg_mem k hk)
    have hk0 : 0 < k.1 := by
      rw [← hkey.2.2.2.1]
      simp only [ClmV4.SegRow.kPair]
      have hi32 : 32 ≤ (segOf k).i := hv.2.2.2.2.1
      simp only [ClmV4.countDenom]
      exact div_pos (by exact_mod_cast (show 0 < (segOf k).i by omega)) (by norm_num)
    have hk1 : 0 ≤ k.2 := by
      rw [← hkey.2.2.2.1]; simp only [ClmV4.SegRow.kPair]; positivity
    exact roundedRList_sum htr_g0 htr_g1 htr_ν0 hk0 hk1
  have hy0_eq : layerRivalY0 fam.triple d t = y0 := by
    simp [layerRivalY0, rstarY0, layerLowerH, ← hH_eq, ← hn0_eq, y0]
  have hy1_eq : layerRivalY1 fam.triple d t = y1 := by
    simp [layerRivalY1, rstarY1, layerLowerH, ← hH_eq, ← hn1_eq, y1]
  have hE_eq : layerRivalExcess fam.triple d t = V - max (t - H) 0 := by
    simp [layerRivalExcess, rstarExcess, layerV, ← hH_eq, hV_tot]
  have hrStar_eq : ∀ l : ℕ, ∑ k ∈ K, lam k * (rFn k).getD l 0 = rStar.getD l 0 := by
    intro l
    simp_rw [rFn, roundedRList_getD]
    rw [hlam_r (l + 1) (Nat.succ_pos l)]
    change _ = (rstarList (layerRivalExcess fam.triple d t) (layerH fam.triple d)
      fam.triple.g (layerRivalY0 fam.triple d t) (layerRivalY1 fam.triple d t)).getD l 0
    rw [rstarList_getD, hE_eq, ← hH_eq, hy0_eq, hy1_eq]
    simp [rstarEntry, rstarPhi, roundedPhi]
  have hstrict' : (t0 : ℝ) / (ClmV4.spendDenom : ℝ) < t ∨ (9 / 100 : ℝ) < t := by
    by_cases hc3 : c = .case3
    · right
      rw [hc3] at hocc
      linarith [hocc.1]
    · exact Or.inl (hstrict hc3)
  have heta_eq : sec7Eta ((t1 : ℝ) / (ClmV4.spendDenom : ℝ)) = sec7Eta t :=
    sec7Eta_eq_of_commonGridSeg hgrid ht0 ht1 hstrict'
  have htest : ∀ k ∈ K, AuxListTestPassesWithEta paperCostTable (sec7Eta t) t
      (pFn k) (fFn k) (rFn k) := fun k hk => by
    have hkey := hseg_key k hk
    have hp := h_v5aux fam (segOf k) (hseg_mem k hk) t (ht_in_seg k hk) hi
    have ht1_eq : (segOf k).tHiReal = (t1 : ℝ) / (ClmV4.spendDenom : ℝ) := by
      simp [ClmV4.SegRow.tHiReal, hkey.2.2.2.2.2]
    rw [ht1_eq, heta_eq, hkey.2.2.1, hkey.2.2.2.1] at hp
    exact hp
  have hfee : ∀ k1 ∈ K, ∀ k2 ∈ K, k1 ≠ k2 →
      FeeIneq t (rFn k1) (rFn k2) (pFn k1) (pFn k2) (fFn k1) (fFn k2) := by
    intro k1 hk1 k2 hk2 hne
    exact (hpair_ineq k1 (hK_eq.symm ▸ hk1) (segOf k1) (hseg_mem k1 hk1) (hseg_key k1 hk1)
      k2 (hK_eq.symm ▸ hk2) (segOf k2) (hseg_mem k2 hk2) (hseg_key k2 hk2)).2.2 hne
  obtain ⟨pStar, hpbar_le, hpStar_valid, hpStar_pass⟩ :=
    h_lem82 paperCostTable h_v1 t hi (hdM' i) (sec7Eta t) (validSmoothingParam_sec7Eta' t)
      K hK_card rFn rStar lam pFn fFn hr_nn hr_sum hlam_nn hlam_sum hrStar_eq
      hp_valid hf_valid htest hfee
  -- Show `y0 ≥ 1`, `0 ≤ y1 ≤ y0`, every entry of `rStar` is `> 0`, and `(rFn k).length ≤ rStar.length`.
  have hn0_sum : n0 = ∑ j, layerDelta0 (fam.triple.g * H) (d j) := by
    simpa [hn0_eq, layerLowerH, ← hH_eq] using had.2.2.2.2.1
  have hn1_sum : n1 = ∑ j, layerDelta1 (fam.triple.g * H) H (d j) := by
    simpa [hn1_eq, layerLowerH, ← hH_eq] using had.2.2.2.2.2.1
  have hn0_ge2 : 2 ≤ n0 := hn0_eq ▸ had.2.2.2.2.2.2.2.2.1
  have hy0_ge1 : 1 ≤ y0 := by
    have : layerDelta0 (fam.triple.g * H) t ≤ 1 := min_le_left _ _
    dsimp [y0]; linarith
  have hy1_nn : 0 ≤ y1 := by
    have h1 := Finset.add_sum_erase Finset.univ
      (fun j => layerDelta1 (fam.triple.g * H) H (d j)) (Finset.mem_univ i)
    have h2 : y1 = ∑ j ∈ Finset.univ.erase i, layerDelta1 (fam.triple.g * H) H (d j) := by
      dsimp [y1, t]; linarith
    rw [h2]
    refine Finset.sum_nonneg fun j _ => le_min (by norm_num) ?_
    exact div_nonneg (le_max_right _ _) (by linarith)
  have hy1_le_y0 : y1 ≤ y0 := by
    have h0 := Finset.add_sum_erase Finset.univ
      (fun j => layerDelta0 (fam.triple.g * H) (d j)) (Finset.mem_univ i)
    have h1 := Finset.add_sum_erase Finset.univ
      (fun j => layerDelta1 (fam.triple.g * H) H (d j)) (Finset.mem_univ i)
    have hy0s : y0 = ∑ j ∈ Finset.univ.erase i, layerDelta0 (fam.triple.g * H) (d j) := by
      dsimp [y0, t]; linarith
    have hy1s : y1 = ∑ j ∈ Finset.univ.erase i, layerDelta1 (fam.triple.g * H) H (d j) := by
      dsimp [y1, t]; linarith
    rw [hy0s, hy1s]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : d j ≤ fam.triple.g * H
    · simp only [layerDelta1, layerDelta0, max_eq_right (by linarith : d j - fam.triple.g * H ≤ 0),
        zero_div, min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
      exact le_min (by norm_num) (div_nonneg (hd.1 j) hgH_pos.le)
    · have hge1 : 1 ≤ d j / (fam.triple.g * H) := (one_le_div hgH_pos).mpr (by linarith)
      simp only [layerDelta0, min_eq_left hge1, layerDelta1]
      exact min_le_left _ _
  have hceil_y0_ge1 : 1 ≤ Nat.ceil y0 := Nat.one_le_iff_ne_zero.mpr fun h => by
    have := Nat.le_ceil y0; rw [h] at this; norm_num at this; linarith
  have hceil_y1_le : Nat.ceil y1 ≤ Nat.ceil y0 := Nat.ceil_mono hy1_le_y0
  have hrStar_len : rStar.length = Nat.ceil y0 := by
    simp only [rStar, layerRStarList, rstarList, List.length_map, List.length_range,
      hy0_eq, hy1_eq]
    omega
  have hrFn_len : ∀ k ∈ K, (rFn k).length ≤ rStar.length := by
    intro k hk
    rw [hrStar_len]
    simp only [rFn, roundedRList, List.length_map, List.length_range]
    obtain ⟨hlo0, hhi0⟩ := ceil_round_le m (by linarith : 0 ≤ y0)
    obtain ⟨hlo1, hhi1⟩ := ceil_round_le m hy1_nn
    have hf0_0 : 0 ≤ f0 := sub_nonneg.mpr (Int.floor_le _)
    have hf1_0 : 0 ≤ f1 := sub_nonneg.mpr (Int.floor_le _)
    have hk_le : k.1 ≤ (Nat.ceil y0 : ℝ) ∧ k.2 ≤ (Nat.ceil y1 : ℝ) := by
      simp only [K, Finset.mem_union, Finset.mem_singleton] at hk
      rcases hk with (rfl | hmid) | hup
      · exact ⟨hlo0, hlo1⟩
      · by_cases hne : f0 ≠ f1
        · simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte, Finset.mem_singleton] at hmid
          subst hmid
          dsimp [pMid]
          split_ifs with hle
          · exact ⟨hlo0, hhi1 (by have := lt_of_le_of_ne hle hne; linarith)⟩
          · exact ⟨hhi0 (by linarith), hlo1⟩
        · simp [hne] at hmid
      · by_cases hmin : 0 < min f0 f1
        · simp only [hmin, ↓reduceIte, Finset.mem_singleton] at hup
          subst hup
          exact ⟨hhi0 (lt_of_lt_of_le hmin (min_le_left _ _)),
            hhi1 (lt_of_lt_of_le hmin (min_le_right _ _))⟩
        · simp [hmin] at hup
    have hc0 : Nat.ceil k.1 ≤ Nat.ceil y0 := Nat.ceil_le.mpr hk_le.1
    have hc1 : Nat.ceil k.2 ≤ Nat.ceil y1 := Nat.ceil_le.mpr hk_le.2
    omega
  have hE_nn : 0 ≤ V - max (t - H) 0 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun j => max (d j - H) 0) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase i, max (d j - H) 0 :=
      Finset.sum_nonneg fun j _ => le_max_right _ _
    rw [hV_tot]; unfold totalExcess; dsimp only [t]; linarith only [h1, h2]
  have hrStar_pos : ∀ x ∈ rStar, 0 < x := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
    have hidx' : idx < Nat.ceil y0 := hrStar_len ▸ hidx
    have hlt_y0 : (idx : ℝ) < y0 := by
      by_contra hge
      exact not_le_of_gt hidx' (Nat.ceil_le.mpr (not_lt.mp hge))
    have hget : rStar[idx] = rstarEntry (V - max (t - H) 0) H fam.triple.g y0 y1 (idx + 1) := by
      have := rstarList_getD (V - max (t - H) 0) H fam.triple.g y0 y1 idx
      have hr_eq : rStar = rstarList (V - max (t - H) 0) H fam.triple.g y0 y1 := by
        simp [rStar, layerRStarList, hE_eq, ← hH_eq, hy0_eq, hy1_eq]
      rw [← this, ← hr_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
    rw [hget]
    simp only [rstarEntry, Nat.succ_ne_zero, ↓reduceIte, rstarPhi, Nat.cast_add, Nat.cast_one]
    have hphi0 : 0 < min 1 (max (y0 - ((idx : ℝ) + 1) + 1) 0) :=
      lt_min (by norm_num) (lt_max_of_lt_left (by linarith only [hlt_y0]))
    have hphi1 : 0 ≤ min 1 (max (y1 - ((idx : ℝ) + 1) + 1) 0) :=
      le_min (by norm_num) (le_max_right _ _)
    have hE' : 0 ≤ (if idx + 1 = 1 then V - max (t - H) 0 else 0) := by
      split_ifs; exact hE_nn; rfl
    have hterm : 0 < H * (fam.triple.g * min 1 (max (y0 - ((idx : ℝ) + 1) + 1) 0) +
        (1 - fam.triple.g) * min 1 (max (y1 - ((idx : ℝ) + 1) + 1) 0)) := by
      apply mul_pos hH_pos
      exact add_pos_of_pos_of_nonneg (mul_pos htr_g0 hphi0)
        (mul_nonneg (sub_nonneg.mpr htr_g1.le) hphi1)
    linarith only [hE', hterm]
  have hpass_rStar := hpStar_pass rStar.length le_rfl hrFn_len
  -- Transfer from `rStar` to `d` via `S_lem_7_1` (a)
  have hrs := rstar_down_use h_rstar fam.triple htr_valid d hd i hi
  have hrStar_isRival : IsRivalList (1 - t) (rStar : Multiset ℝ) :=
    ⟨fun x hx => (hrStar_pos x (Multiset.mem_coe.mp hx)).le, by simpa [rStar] using hrs.1⟩
  have hrStar_maj : ∀ {m' : ℕ} (a : Fin m' → ℝ), (List.ofFn a : Multiset ℝ) = rivalList d i →
      Majorizes (fun idx : Fin rStar.length => rStar[idx]) a :=
    majorizes_rivalList_of_equiv hrs.2
  have hpStar_le1 : pStar ≤ 1 := by
    have h1 := hpStar_valid.2
    have h2 : t / sec7M ≤ 1 := (div_le_one sec7M_pos).mpr (hdM' i)
    linarith only [h1, h2]
  have hB_le_pStar : mb.curve t ≤ pStar := by
    have hδ_lt : (frozenDelta : ℝ) * t < mb.curve t := by
      have hδκ : (frozenDelta : ℝ) ≤ sec7Kappa t := by
        simpa [sec7Delta, sec7DeltaQ, frozenDelta] using sec7Delta_le_sec7Kappa t
      have ht_pos : 0 < t := hi
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hδκ ht_pos.le) hκ_lt
    exact (hfr_app.2.2.2.2.2.1 hδ_lt).trans hpbar_le
  refine ⟨pStar, ⟨hB_le_pStar, hpStar_le1⟩, ?_⟩
  have h71 := h_lem71 paperCostTable h_v1 d hd i hi rStar hrStar_isRival hrStar_maj
    (sec7Eta t) (validSmoothingParam_sec7Eta' t) pStar (1 - pStar)
    ⟨hpStar_valid.1, hpStar_le1, by linarith only [hpStar_le1], le_rfl⟩
  have hpass_pos : ∀ (l : List ℝ), l = rStar →
      let dS : Option (Fin l.length) → ℝ := fun | none => t | some k => l[k]
      meshTestPasses paperCostTable none dS
        (fun π => smoothedControl t (predecessorMass dS π.precedes none) (sec7Eta t))
        pStar (1 - pStar) 1 := by
    rintro _ rfl
    have hd_eq : (fun x : Option (Fin rStar.length) =>
        match x with | none => t | some k => rStar[k]) = rivalProfile t rStar rStar.length := by
      funext x; cases x with
      | none => rfl
      | some k => simp [rivalProfile, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2]
    dsimp only
    rw [hd_eq]
    have hZ_eq : (fun π : PermanentOrder (Option (Fin rStar.length)) =>
        smoothedControl t (predecessorMass (rivalProfile t rStar rStar.length) π.precedes none)
          (sec7Eta t)) =
        (fun π => smoothedControl t (alg1PredMass (rivalProfile t rStar rStar.length) π none)
          (sec7Eta t)) := by
      funext π; rw [alg1PredMass_eq_pred]
    rw [hZ_eq]
    exact hpass_rStar
  apply h71
  exact hpass_pos _ (List.filter_eq_self.mpr fun x hx => by simp [hrStar_pos x hx])

/-! ## 9. Main theorems: `paperRules_valid` and `paperRules_marked_cont` -/

theorem paperRules_valid
    (h_frozen : S_clm_d_frozen_price)
    (h_v3 : S_clm_v3)
    (h_v4 : S_clm_v4)
    (h_fb_props : S_clm_fixed_box_props)
    (h_adapt : S_clm_adaptive_layer_props)
    (h_ranges : S_clm_bank_small_ranges)
    (h_lem81 : S_lem_8_1) :
    ClmDFiniteLP.ValidRegionCollection paperRules := by
  have h_frozen0 := frozen_down h_frozen
  have h_fb0 := fb_props_down h_fb_props
  have h_adapt0 : S_clm_adaptive_layer_props.{0} := @adapt_down (@h_adapt)
  have h_ranges0 : S_clm_bank_small_ranges.{0} := @ranges_down (@h_ranges)
  have h_lem81_0 : S_lem_8_1.{0} := @lem81_down (@h_lem81)
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Every rule is valid
    intro r hr
    simp only [paperRules, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨b, hb, rfl⟩ | ⟨fam, _, cell, hcell, box, _, rfl⟩
    · have hv := h_v3.1 b (List.mem_append.mpr hb)
      exact hv
    · have hv := (h_v4.2.1 fam cell hcell).2.1
      obtain ⟨hg_cast, hν_cast, _⟩ := fam_triple_casts fam
      simp only [ClmDFiniteLP.RegionRule.Valid, ClmDFiniteLP.MovingBoxRegion.Valid,
        toMovingBoxRegion]
      have hD : (0 : ℚ) < (ClmV4.countDenom : ℚ) := by norm_num [ClmV4.countDenom]
      refine ⟨by positivity, ?_, by positivity, ?_, ?_⟩
      · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _) hD.le
      · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _) hD.le
      · have hpos := hv.2.2.1 (cell.toCountRegion.n0Lo, cell.toCountRegion.n1Lo)
          ⟨⟨le_rfl, hv.1⟩, ⟨le_rfl, hv.2.1⟩⟩
        simp only [countRegionDenom, ClmV4.CellRow.toCountRegion] at hpos
        have hposR : (0 : ℝ) <
            (((1 + (toFrozenFamily fam).triple.ν) * (toFrozenFamily fam).triple.g *
              ((cell.a : ℚ) / (ClmV4.countDenom : ℚ)) +
            (1 - (toFrozenFamily fam).triple.g) *
              ((cell.b : ℚ) / (ClmV4.countDenom : ℚ)) : ℚ) : ℝ) := by
          push_cast
          rw [hg_cast, hν_cast]
          exact hpos
        exact_mod_cast hposR
  · -- (2) Coverage of `{d ∈ Δ | ∀ i, d i ≤ M}`
    intro n d hd hdM
    have hdM_v3 : ∀ j, d j ≤ ClmV3.M := fun j => capM_eq_v3M ▸ hdM j
    have hdM_s7 : ∀ j, d j ≤ sec7M := fun j => capM_eq_sec7M ▸ hdM j
    by_cases hdisp : ClmV3.excess d (9 / 100) ≤ 145 / 1000
    · obtain ⟨b, hb, hin⟩ := h_v3.2.1 d hd.1 hd.2 hdM_v3 hdisp
      refine ⟨.fixed (toFixedBoxRegion b), ?_, hdM, hin⟩
      simp only [paperRules, List.mem_append, List.mem_map]
      exact Or.inl ⟨b, Or.inl hb, rfl⟩
    · by_cases htrans : ClmV3.psi d (9 / 100) ≤ 28 / 100
      · obtain ⟨b, hb, hin⟩ := h_v3.2.2.1 d hd.1 hd.2 hdM_v3 (le_of_not_ge hdisp) htrans
        refine ⟨.fixed (toFixedBoxRegion b), ?_, hdM, hin⟩
        simp only [paperRules, List.mem_append, List.mem_map]
        exact Or.inl ⟨b, Or.inr hb, rfl⟩
      · have hpsi : (28 / 100 : ℝ) ≤ psi d (9 / 100) := le_of_not_ge htrans
        have hrg := h_ranges0 d hd hpsi hdM_s7
        have mkMoving : ∀ (fam : ClmV4.Family) (H : ℝ),
            IsLayerThreshold fam.triple d H → (9 / 100 : ℝ) ≤ H → H ≤ 1 →
            ∀ cell ∈ ClmV4.cellsOf fam, ClmV4.cellCovers cell fam.triple d H →
            ∃ r ∈ paperRules, r.applies d := by
          intro fam H hHth hH0 hH1 cell hcell hcov
          obtain ⟨hg_cast, hν_cast, hw_cast⟩ := fam_triple_casts fam
          obtain ⟨htr_v, _⟩ := fam_triple_valid fam
          let U := totalExcess d (fam.triple.g * H)
          let V := totalExcess d H
          have hU_bd := totalExcess_bounds hd (mul_nonneg htr_v.1.le hHth.1.le)
          obtain ⟨box, hbox⟩ := exists_frozenBox_mem hH0 hH1 hU_bd.1 hU_bd.2
          refine ⟨.moving (toMovingBoxRegion fam cell box), ?_, ?_⟩
          · simp only [paperRules, List.mem_append, List.mem_flatMap, List.mem_map,
              List.mem_cons, List.not_mem_nil, or_false]
            exact Or.inr ⟨fam, by cases fam <;> simp, cell, hcell, box,
              mem_allFrozenBoxes box, rfl⟩
          · refine ⟨hdM, H, U, V, hHth.1, ?_, rfl, ?_, hbox, ?_, ?_, ?_, ?_, ?_⟩
            · simp [U, ClmDFiniteLP.excess, totalExcess, toMovingBoxRegion, hg_cast]
            · simpa [U, V, toMovingBoxRegion, hν_cast, hw_cast] using hHth.2
            · have hgH : 0 < fam.triple.g * H := mul_pos htr_v.1 hHth.1
              have h1 := (le_div_iff₀ hgH).mp hcov.1.1.1
              simpa [toMovingBoxRegion, hg_cast, ClmV4.CellRow.toCountRegion, U] using h1
            · have hgH : 0 < fam.triple.g * H := mul_pos htr_v.1 hHth.1
              have h1 := (div_le_iff₀ hgH).mp hcov.1.1.2
              simpa [toMovingBoxRegion, hg_cast, ClmV4.CellRow.toCountRegion, U] using h1
            · have h1gH : 0 < (1 - fam.triple.g) * H := mul_pos (by linarith [htr_v.2.1]) hHth.1
              have h1 := (le_div_iff₀ h1gH).mp hcov.1.2.1
              simpa [toMovingBoxRegion, hg_cast, ClmV4.CellRow.toCountRegion, U, V] using h1
            · have h1gH : 0 < (1 - fam.triple.g) * H := mul_pos (by linarith [htr_v.2.1]) hHth.1
              have h1 := (div_le_iff₀ h1gH).mp hcov.1.2.2
              simpa [toMovingBoxRegion, hg_cast, ClmV4.CellRow.toCountRegion, U, V] using h1
            · intro hb0 j₁ j₂ hne hj₁
              have hblt : cell.b < 2 * ClmV4.countDenom := by
                simp only [toMovingBoxRegion, ClmV4.countDenom] at hb0 ⊢
                have : (cell.b : ℚ) < 64 := by linarith
                exact_mod_cast this
              exact le_of_not_gt fun hj₂ => hne (hcov.2 hblt j₁ j₂ hj₁ hj₂)
        by_cases hn0 : 6 ≤ layerN0 bankTriple d
        · have hadB := h_adapt0 d hd hdM_s7 bankTriple
            (fam_triple_valid .bank).1 (fam_triple_valid .bank).2
          have hHth := (layerH_spec hadB.1).1
          have hH1 : layerH bankTriple d ≤ 1 := by
            have := hadB.2.2.2.1; norm_num [sec7M, sec7MQ] at this; linarith
          obtain ⟨cell, hcell, hcov⟩ := h_v4.2.2.2.1 d (layerH bankTriple d) hd hdM_s7 hHth hrg.1 hn0
          exact mkMoving .bank (layerH bankTriple d) hHth hrg.1 hH1 cell hcell hcov
        · have hsm := hrg.2 (le_of_not_ge hn0)
          have hadS := h_adapt0 d hd hdM_s7 smallTriple
            (fam_triple_valid .small).1 (fam_triple_valid .small).2
          have hHth := (layerH_spec hadS.1).1
          have hH0 : (9 / 100 : ℝ) ≤ layerH smallTriple d := by linarith [hsm.1, hsm.2.1, hsm.2.2.1]
          have hH1 : layerH smallTriple d ≤ 1 := by
            have := hadS.2.2.2.1; norm_num [sec7M, sec7MQ] at this; linarith
          obtain ⟨cell, hcell, hcov⟩ :=
            h_v4.2.2.2.2.1 d (layerH smallTriple d) hd hdM_s7 hHth hH0 hsm.2.2.2
          exact mkMoving .small (layerH smallTriple d) hHth hH0 hH1 cell hcell hcov
  · -- (3) Valid upper offers on every applicable rule
    intro n d hd r hr happ
    simp only [paperRules, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨b, hb, rfl⟩ | ⟨fam, _, cell, hcell, box, _, rfl⟩
    · have hb' : b ∈ ClmV3.tailBoxes ++ ClmV3.bridgeBoxes := List.mem_append.mpr hb
      have hbv := h_v3.1 b hb'
      have hfbv : (v3ToFixedBox b).Valid := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [v3ToFixedBox]
        · exact_mod_cast hbv.1.le
        · exact_mod_cast hbv.2.1
        · exact_mod_cast hbv.2.2.1
        · exact_mod_cast hbv.2.2.2.2.2.2.2.2.2.1
        · exact_mod_cast hbv.2.2.2.2.2.2.2.2.2.2
      have hd_reg : d ∈ (v3ToFixedBox b).region (Fin (n + 1)) := by
        refine ⟨hd, fun j => capM_eq_sec7M ▸ happ.1 j, happ.2.1, happ.2.2.1, happ.2.2.2.1, ?_⟩
        intro hβ
        have hβQ : 0 < b.beta := by
          simp only [v3ToFixedBox] at hβ; exact_mod_cast hβ
        exact happ.2.2.2.2 hβQ
      obtain ⟨hsum, htop⟩ := (h_fb0 (v3ToFixedBox b) hfbv).1 d hd_reg
      refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
      · change ClmDFiniteLP.delta * d i ≤ (toFixedBoxRegion b).curve (d i)
        rw [toFixedBoxRegion_curve_eq_v3, delta_eq_v3Delta]
        exact le_max_left _ _
      · change (toFixedBoxRegion b).curve (d i) ≤ d i / ClmDFiniteLP.capM
        rw [toFixedBoxRegion_curve_eq_v3, capM_eq_v3M]
        refine h_v3.2.2.2 b hb' (d i) (hd.1 i) ?_
        have hti := htop i
        simpa [v3ToFixedBox, ← capM_eq_sec7M, capM_eq_v3M] using hti
      · change 1 ≤ ∑ i, (toFixedBoxRegion b).curve (d i)
        simpa [toFixedBoxRegion_curve_eq_fb] using hsum
    · refine ⟨fun i => ?_, ?_⟩
      · rcases eq_or_lt_of_le (hd.1 i) with hi0 | hi_pos
        · have hc0 : (toMovingBoxRegion fam cell box).curve 0 = 0 := by
            have hg0 : (0 : ℝ) ≤ ((toFrozenFamily fam).triple.g : ℝ) := by
              exact_mod_cast (fam_frozen_bounds fam).1
            have hH0 : (0 : ℝ) ≤ (box.H0 : ℝ) := by
              simp only [FrozenGridBox.H0, frozenMinH, frozenGridSpacing]
              push_cast; positivity
            have hgH0 : (0 : ℝ) ≤ ((toFrozenFamily fam).triple.g : ℝ) * (box.H0 : ℝ) :=
              mul_nonneg hg0 hH0
            simp only [ClmDFiniteLP.MovingBoxRegion.curve, toMovingBoxRegion, frozenPriceCurve,
              movingPriceEval, frozenD, movingPriceD, mul_zero, zero_mul, zero_sub, neg_zero,
              zero_add, max_eq_right (neg_nonpos.mpr hgH0), max_eq_right (neg_nonpos.mpr hH0),
              max_self]
          change ClmDFiniteLP.delta * d i ≤ (toMovingBoxRegion fam cell box).curve (d i) ∧
            (toMovingBoxRegion fam cell box).curve (d i) ≤ d i / ClmDFiniteLP.capM
          rw [← hi0, hc0]; simp
        · have hres := movingBox_vertex_analysis.{0} h_frozen0 h_v4 h_adapt0 h_lem81_0 hd hcell happ i hi_pos
          exact ⟨hres.1, hres.2.1⟩
      · rcases happ with ⟨_, H, U, V, _, hU, hV, hW, hbox, _⟩
        dsimp only [toMovingBoxRegion] at hU hV hW hbox
        obtain ⟨hfg, hfν0, _, _, _⟩ := fam_frozen_bounds fam
        exact h_frozen0.1 (toFrozenFamily fam).triple box (toFrozenAffineL cell).toReal.eval
          d H U V hfg hfν0 hd hU hV (by linarith) hbox

theorem paperRules_marked_cont
    (h_frozen : S_clm_d_frozen_price)
    (h_v1 : S_clm_v1)
    (h_v3 : S_clm_v3)
    (h_v4 : S_clm_v4)
    (h_fb_props : S_clm_fixed_box_props)
    (h_adapt : S_clm_adaptive_layer_props)
    (h_rstar : S_clm_rstar_majorizes)
    (h_lem71 : Lem71Marked0)
    (h_lem81 : S_lem_8_1)
    (h_lem82 : S_lem_8_2)
    (h_v5_fb : FixedBoxPassesPos)
    (h_v5_aux : V4AuxSegsPass)
    {n : ℕ} {d : Fin (n + 1) → ℝ} (hd : d ∈ stdSimplex ℝ (Fin (n + 1)))
    {r : ClmDFiniteLP.RegionRule} (hr : r ∈ paperRules) (happ : r.applies d)
    (i : Fin (n + 1)) (hi : 0 < d i)
    (hκ : sec7Kappa (d i) * d i < r.curve (d i)) :
    ∃ bUpper ∈ Set.Icc (r.curve (d i)) 1,
      meshTestPasses paperCostTable i d
        (fun π => sec7Control (d i) (predecessorMass d π.precedes i))
        bUpper (1 - bUpper) 1 := by
  simp only [paperRules, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨b, hb, rfl⟩ | ⟨fam, _, cell, hcell, box, _, rfl⟩
  · have hb' : b ∈ ClmV3.tailBoxes ++ ClmV3.bridgeBoxes := List.mem_append.mpr hb
    have hbv := h_v3.1 b hb'
    have hfbv : (v3ToFixedBox b).Valid := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [v3ToFixedBox]
      · exact_mod_cast hbv.1.le
      · exact_mod_cast hbv.2.1
      · exact_mod_cast hbv.2.2.1
      · exact_mod_cast hbv.2.2.2.2.2.2.2.2.2.1
      · exact_mod_cast hbv.2.2.2.2.2.2.2.2.2.2
    have hh_pos : 0 < (v3ToFixedBox b).h := by
      simp only [v3ToFixedBox]; exact_mod_cast hbv.1
    have hd_reg : d ∈ (v3ToFixedBox b).region (Fin (n + 1)) := by
      refine ⟨hd, fun j => capM_eq_sec7M ▸ happ.1 j, happ.2.1, happ.2.2.1, happ.2.2.2.1, ?_⟩
      intro hβ
      have hβQ : 0 < b.beta := by simp only [v3ToFixedBox] at hβ; exact_mod_cast hβ
      exact happ.2.2.2.2 hβQ
    have htop := (fb_props_down h_fb_props (v3ToFixedBox b) hfbv).1 d hd_reg |>.2 i
    set fb := v3ToFixedBox b
    set t := d i
    set bU := fb.priceCurve t
    have hbU_eq : (ClmDFiniteLP.RegionRule.fixed (toFixedBoxRegion b)).curve t = bU :=
      toFixedBoxRegion_curve_eq_fb b t
    have hbU_nn : 0 ≤ bU := by
      have : sec7Delta * t ≤ bU := le_max_left _ _
      have : 0 ≤ sec7Delta := by norm_num [sec7Delta, sec7DeltaQ]
      nlinarith
    have hbU_le1 : bU ≤ 1 := by
      have h1 : bU = ClmV3.priceCurve b t := by
        rw [← hbU_eq]; exact toFixedBoxRegion_curve_eq_v3 b t
      have h2 := h_v3.2.2.2 b hb' t hi.le (by
        simpa [fb, v3ToFixedBox, ← capM_eq_sec7M, capM_eq_v3M] using htop)
      have h3 : t ≤ ClmV3.M := capM_eq_v3M ▸ happ.1 i
      have hM : 0 < ClmV3.M := by norm_num [ClmV3.M]
      rw [h1]
      exact h2.trans ((div_le_one hM).mpr h3)
    refine ⟨bU, ⟨hbU_eq.le, hbU_le1⟩, ?_⟩
    obtain ⟨hr_rival, hr_maj⟩ := fixedBox_worstRival_props fb hfbv hh_pos d hd_reg i hi
    have h71 := h_lem71 paperCostTable h_v1 d hd i hi (fb.worstRivalList t) hr_rival hr_maj
      (sec7Eta t) (validSmoothingParam_sec7Eta' t) bU (1 - bU)
      ⟨hbU_nn, hbU_le1, by linarith, le_rfl⟩
    have hv5 := h_v5_fb b hb' t hi htop
    dsimp only at hv5
    have hZ_eq : ∀ (l : List ℝ) (dS : Option (Fin l.length) → ℝ),
        (fun π : PermanentOrder (Option (Fin l.length)) =>
          smoothedControl t (alg1PredMass dS π none) (sec7Eta t)) =
        (fun π => smoothedControl t (predecessorMass dS π.precedes none) (sec7Eta t)) := by
      intro l dS; funext π; rw [alg1PredMass_eq_pred]
    rw [hZ_eq] at hv5
    exact h71 hv5
  · exact (movingBox_vertex_analysis (frozen_down h_frozen) h_v4 (adapt_down h_adapt)
      (lem81_down h_lem81) hd hcell happ i hi).2.2
      h_v1 (lem82_down h_lem82) h_lem71 h_rstar h_v5_aux hκ

end UL.Proof_clm_d_main
