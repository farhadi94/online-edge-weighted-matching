import Mathlib
import UL.Def.def_4_1
import UL.Def.def_4_1_order
import UL.Def.def_4_1_selection_masses
import UL.Def.def_5_1_exposure
import UL.Def.def_5_2
import UL.Def.def_5_2_rivals
import UL.Def.def_sec7_constants
set_option autoImplicit false

namespace UL

namespace ClmDControls

/-- Piecewise linear control on `[0, 1]` determined by rational values at the mesh breakpoints
`{0, 1/N, ..., 1}` via `UL.meshInterp`. -/
noncomputable def controlOfRatBreakpoints (vals : Fin (meshN + 1) → ℚ) : ℝ → ℝ :=
  meshInterp (fun k => if h : k < meshN + 1 then (vals ⟨k, h⟩ : ℝ) else 0)

/-- Rational version of `UL.smoothedControlBreakpoint` (Definition 4.1, eq. (4), p. 13). -/
def smoothedControlBreakpointQ (t x η v : ℚ) : ℚ :=
  t * (1 - v) +
    if η = 0 then min (t * v) (x * (1 - v))
    else min (t * v) (min (x * (1 - v)) (x * v / η))

/-- Rational breakpoint vector of `Z_η` at `{0, 1/N, ..., 1}`. -/
def smoothedBreakpointsQ (t x η : ℚ) : Fin (meshN + 1) → ℚ :=
  fun k => smoothedControlBreakpointQ t x η (1 - (k.1 : ℚ) / (meshN : ℚ))

/-- Construct a `PermanentOrder V` from an injective natural-number key compatible with `τ`. -/
noncomputable def orderOfInj {V : Type*} [Fintype V] [DecidableEq V]
    (key : V → ℕ) (hkey : Function.Injective key)
    (τ : V → KeyClass) (hmono : ∀ {u v : V}, key u < key v → τ u ≤ τ v) :
    PermanentOrder V :=
  let r : V → Fin (Fintype.card V) := fun v =>
    ⟨(Finset.univ.filter fun u : V => key u < key v).card, by
      have hsub : (Finset.univ.filter fun u : V => key u < key v) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨v, Finset.mem_univ v, by simp⟩
      exact Finset.card_lt_card hsub⟩
  have hr_lt : ∀ {u v : V}, key u < key v → r u < r v := by
    intro u v huv
    change (Finset.univ.filter fun w : V => key w < key u).card <
      (Finset.univ.filter fun w : V => key w < key v).card
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩, by simp⟩
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, lt_trans hw.2 huv⟩
  have hr_inj : Function.Injective r := by
    intro u v huv
    by_contra hne
    rcases lt_trichotomy (key u) (key v) with hlt | heq | hgt
    · exact (hr_lt hlt).ne huv
    · exact hne (hkey heq)
    · exact (hr_lt hgt).ne huv.symm
  let rk : V ≃ Fin (Fintype.card V) :=
    Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨hr_inj, by simp⟩)
  { rank := rk
    keyClass := τ
    mono := by
      intro j i hji
      by_contra hnot
      have htau : τ i < τ j := lt_of_not_ge hnot
      have hkey_lt : key i < key j := by
        by_contra hle
        rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
        · exact absurd (hmono hlt) (not_le_of_gt htau)
        · rw [hkey heq] at htau; exact lt_irrefl _ htau
      exact absurd (hr_lt hkey_lt) (not_lt_of_ge hji.le) }

/-- Build a `PermanentOrder V` from key classes `τ` and permutation `σ`. -/
noncomputable def orderOfClassPerm {V : Type*} [Fintype V] [DecidableEq V]
    (τ : V → KeyClass) (σ : Equiv.Perm V) : PermanentOrder V :=
  let e := Fintype.equivFin V
  let key : V → ℕ := fun u => (τ u).1 * Fintype.card V + (e (σ u)).1
  have hkey : Function.Injective key := by
    intro u v huv
    have h1 : (e (σ u)).1 < Fintype.card V := (e (σ u)).2
    have h2 : (e (σ v)).1 < Fintype.card V := (e (σ v)).2
    have heq_e : (e (σ u)).1 = (e (σ v)).1 := by
      dsimp [key] at huv
      have hmod := congrArg (· % Fintype.card V) huv
      simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using hmod
    exact σ.injective (e.injective (Fin.ext heq_e))
  have hmono : ∀ {u v : V}, key u < key v → τ u ≤ τ v := by
    intro u v huv
    have h1 : (e (σ u)).1 < Fintype.card V := (e (σ u)).2
    have h2 : (e (σ v)).1 < Fintype.card V := (e (σ v)).2
    dsimp [key] at huv
    change (τ u).1 ≤ (τ v).1
    by_contra hnot
    have hgt : (τ v).1 + 1 ≤ (τ u).1 := Nat.lt_of_not_ge hnot
    have hmul : ((τ v).1 + 1) * Fintype.card V ≤ (τ u).1 * Fintype.card V :=
      Nat.mul_le_mul_right (Fintype.card V) hgt
    rw [Nat.add_mul, one_mul] at hmul
    omega
  orderOfInj key hkey τ hmono

/-- Restrict a permanent order on `WithPhantom K` (dropping the phantom `.phantom`) to `K`. -/
noncomputable def restrictOrder {K : Type*} [Fintype K] [DecidableEq K]
    (π : PermanentOrder (WithPhantom K)) : PermanentOrder K :=
  let key : K → ℕ := fun u => (π.rank (.base u)).1
  have hkey : Function.Injective key := fun _ _ huv =>
    WithPhantom.base.inj (π.rank.injective (Fin.ext huv))
  have hmono : ∀ {u v : K}, key u < key v → π.keyClass (.base u) ≤ π.keyClass (.base v) :=
    fun huv => π.mono huv
  orderOfInj key hkey (fun u => π.keyClass (.base u)) hmono

/-- Rational predecessor mass `x = ∑_{u ≺ v} d u` for vertex `v` under `π`. -/
def predecessorMassRat {n : ℕ} (d : Option (Fin n) → ℚ)
    (π : PermanentOrder (Option (Fin n))) (v : Option (Fin n)) : ℚ :=
  ∑ u : Option (Fin n), if π.rank u < π.rank v then d u else 0

/-- Mesh test `(b, s, σ)` with target ratio `γ` (Definitions 5.4 and 5.7, pp. 16–18) for a finite
vertex set `K` (extended by `.phantom`) with selection weights `prob`, tested vertex `self`, and
controls `Z : PermanentOrder K → ℝ → ℝ`. -/
noncomputable def passesMeshTestsOn {K : Type*} [Fintype K] [DecidableEq K]
    (γ : ℝ) (prob : K → ℝ) (self : K) (Z : PermanentOrder K → ℝ → ℝ)
    (b s : ℝ) (σ : Bool) : Prop :=
  let t : ℝ := prob self
  let V := WithPhantom K
  let selfV : V := .base self
  let wt : (V → KeyClass) → ℝ := fun τ =>
    (∏ u : V, keyClassProb (τ u)) / ((Nat.factorial (Fintype.card V) : ℕ) : ℝ)
  ∀ (q : ℝ), 0 ≤ q → q ≤ exposureCap →
  ∀ (X : ℝ), exposureLower q ≤ X → X ≤ exposureUpper q →
  ∀ (ν : PermanentOrder V → Fin (meshN + 1) → ℝ),
    (∀ π k, 0 ≤ ν π k) →
    (∀ π, ∑ k : Fin (meshN + 1), ν π k = 1) →
    (∀ π, X ≤ (∑ k : Fin (meshN + 1), ν π k * meshPoint k.1) ∧
          (∑ k : Fin (meshN + 1), ν π k * meshPoint k.1) ≤ exposureUpper q) →
    let σr : ℝ := if σ then 1 else 0
    let q1 : ℝ := exposureUpdate q t σr
    let X1 : ℝ := indepCoverageUpdate X t σr
    let E_gain : ℝ :=
      if σ then
        ∑ τ : V → KeyClass, ∑ σ_ord : Equiv.Perm V,
          wt τ * ∑ k : Fin (meshN + 1),
            let π := orderOfClassPerm τ σ_ord
            ν π k * Z (restrictOrder π) (1 - meshPoint k.1)
      else 0
    let E_old : WithPhantom K → ℝ := fun A =>
      ∑ τ : V → KeyClass, ∑ σ_ord : Equiv.Perm V,
        wt τ * ∑ k : Fin (meshN + 1),
          let π := orderOfClassPerm τ σ_ord
          let eA : Fin 2 := if π.rank A < π.rank selfV then 1 else 0
          ν π k * paperCostTable.eval (π.keyClass selfV) eA q (meshPoint k.1)
    let oldPot : ℝ :=
      (rivalsOf self).sup'
        ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
        E_old - paperCostTable.evalBaseline q * X
    ∀ B ∈ rivalsOf self,
      let E_new : ℝ :=
        ∑ τ : V → KeyClass, ∑ σ_ord : Equiv.Perm V,
          wt τ * ∑ k : Fin (meshN + 1),
            let π := orderOfClassPerm τ σ_ord
            let x : ℝ := orderPredecessorMass (restrictOrder π) prob self
            let y : ℝ := x + t
            let r : ℝ := 1 - meshPoint k.1
            let Zπr : ℝ := Z (restrictOrder π) r
            let v1 : ℝ := if x = 0 then 0 else 1 - (y * r - Zπr) / x
            let v0 : ℝ :=
              if 1 - x = 0 then 0
              else 1 - ((1 - y) * r + (if σ then 0 else Zπr)) / (1 - x)
            let eB : Fin 2 := if π.rank B < π.rank selfV then 1 else 0
            let c_i : KeyClass := π.keyClass selfV
            ν π k * (x * paperCostTable.eval c_i eB q1 v1 +
              (1 - x) * paperCostTable.eval c_i eB q1 v0)
      let newPot : ℝ := E_new - paperCostTable.evalBaseline q1 * X1
      0 ≤ (if σ then E_gain - γ * b else 0) + (b + s) * oldPot - s * newPot

/-- Selection profile on the single-rival list `[W]` (`Option Unit`: `none` = tested vertex with
probability `t`, `some ()` = single rival with probability `W`). -/
def singleRivalProb (t W : ℝ) : Option Unit → ℝ
  | none => t
  | some () => W

/-- Selection profile on the two-rival list `r⁰ = (M, W - M)` (`Option (Fin 2)`: `none` = tested
vertex with probability `t`, `some 0` has probability `M`, `some 1` has probability `W - M`). -/
noncomputable def r0Prob (t W : ℝ) : Option (Fin 2) → ℝ
  | none => t
  | some ⟨0, _⟩ => (sec7MQ : ℝ)
  | some ⟨1, _⟩ => W - (sec7MQ : ℝ)

/-- Canonical constructor for `PermanentOrder (Option Unit)`. -/
def mkOrder1 (noneFirst : Bool) (c0 c1 : KeyClass)
    (hc : if noneFirst then c0 ≤ c1 else c1 ≤ c0) :
    PermanentOrder (Option Unit) where
  rank :=
    let e : Option Unit ≃ Fin 2 :=
      if noneFirst then
        { toFun := fun | none => ⟨0, by decide⟩ | some () => ⟨1, by decide⟩
          invFun := fun k => if k.1 = 0 then none else some ()
          left_inv := by rintro (_ | ⟨⟩) <;> rfl
          right_inv := by intro k; fin_cases k <;> rfl }
      else
        { toFun := fun | none => ⟨1, by decide⟩ | some () => ⟨0, by decide⟩
          invFun := fun k => if k.1 = 0 then some () else none
          left_inv := by rintro (_ | ⟨⟩) <;> rfl
          right_inv := by intro k; fin_cases k <;> rfl }
    e.trans (finCongr (by simp))
  keyClass
    | none => c0
    | some () => c1
  mono := by
    intro a b hab
    simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_lt_cast] at hab
    cases noneFirst <;> rcases a with _ | ⟨⟩ <;> rcases b with _ | ⟨⟩ <;> simp at hab hc ⊢
    all_goals exact hc

/-- Restrict a permanent order `π` on `Option (Fin n)` to `Option Unit` along `none ↦ i`,
`some () ↦ j` (where `j ≠ i`). -/
def restrictOrder1 {n : ℕ} (π : PermanentOrder (Option (Fin n)))
    (i j : Option (Fin n)) (hij : j ≠ i) : PermanentOrder (Option Unit) :=
  mkOrder1 (decide (π.rank i < π.rank j)) (π.keyClass i) (π.keyClass j) (by
    have hne : π.rank i ≠ π.rank j := fun h => hij (π.rank.injective h).symm
    by_cases hlt : π.rank i < π.rank j
    · simp only [decide_eq_true_eq, hlt, ↓reduceIte]
      exact π.mono hlt
    · have hgt : π.rank j < π.rank i := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      simp only [decide_eq_true_eq, hlt, ↓reduceIte]
      exact π.mono hgt)

/-- Canonical list of all `PermanentOrder (Option Unit)` values. -/
def allPermanentOrders1 : List (PermanentOrder (Option Unit)) :=
  [false, true].flatMap fun noneFirst =>
    (List.finRange 4).flatMap fun c0 =>
      (List.finRange 4).filterMap fun c1 =>
        if h : (if noneFirst then c0 ≤ c1 else c1 ≤ c0) then
          some (mkOrder1 noneFirst c0 c1 h)
        else none

/-- All 6 permutations of `Fin 3` represented as triples `(rank none, rank 0, rank 1)`. -/
def allTriples3 : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

/-- Canonical constructor for `PermanentOrder (Option (Fin 2))` from pairwise-distinct ranks
`(r0, r1, r2)` in `Fin 3` and monotone key classes `(c0, c1, c2)`. -/
def mkOrder2 (t : Fin 3 × Fin 3 × Fin 3)
    (ht : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (c0 c1 c2 : KeyClass)
    (hc01 : t.1 < t.2.1 → c0 ≤ c1) (hc02 : t.1 < t.2.2 → c0 ≤ c2)
    (hc10 : t.2.1 < t.1 → c1 ≤ c0) (hc12 : t.2.1 < t.2.2 → c1 ≤ c2)
    (hc20 : t.2.2 < t.1 → c2 ≤ c0) (hc21 : t.2.2 < t.2.1 → c2 ≤ c1) :
    PermanentOrder (Option (Fin 2)) where
  rank :=
    let e : Option (Fin 2) ≃ Fin 3 :=
      { toFun := fun
          | none => t.1
          | some k => if k.1 = 0 then t.2.1 else t.2.2
        invFun := fun k =>
          if k = t.1 then none else if k = t.2.1 then some 0 else some 1
        left_inv := by
          intro u
          rcases u with _ | k
          · simp
          · fin_cases k <;> simp [ht.1.symm, ht.2.1.symm, ht.2.2.symm]
        right_inv := by
          intro k
          dsimp
          split_ifs with hk1 hk2
          · exact hk1.symm
          · simp [hk2]
          · rcases ht with ⟨h12, h13, h23⟩
            have hk3 : k = t.2.2 := by omega
            simp [hk3] }
    e.trans (finCongr (by simp))
  keyClass
    | none => c0
    | some k => if k.1 = 0 then c1 else c2
  mono := by
    intro a b hab
    simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_lt_cast] at hab
    rcases a with _ | i <;> rcases b with _ | j
    · exact absurd hab (lt_irrefl _)
    · fin_cases j <;> simp only [↓reduceIte, Nat.one_ne_zero] at hab ⊢
      · exact hc01 hab
      · exact hc02 hab
    · fin_cases i <;> simp only [↓reduceIte, Nat.one_ne_zero] at hab ⊢
      · exact hc10 hab
      · exact hc20 hab
    · fin_cases i <;> fin_cases j <;>
        simp only [↓reduceIte, Nat.one_ne_zero] at hab ⊢
      · exact absurd hab (lt_irrefl _)
      · exact hc12 hab
      · exact hc21 hab
      · exact absurd hab (lt_irrefl _)

private lemma rank3_lt_iff (a0 a1 a2 : ℕ) :
    let f : Fin 3 → ℕ := fun | 0 => a0 | 1 => a1 | 2 => a2
    let countPred : Fin 3 → ℕ := fun u =>
      (if f 0 < f u then 1 else 0) + (if f 1 < f u then 1 else 0) +
        (if f 2 < f u then 1 else 0)
    (∀ u : Fin 3, countPred u < 3) ∧
      ∀ u v : Fin 3, countPred u < countPred v ↔ f u < f v := by
  intro f countPred
  constructor
  · intro u
    fin_cases u <;> simp [countPred, f] <;> split_ifs <;> omega
  · intro u v
    fin_cases u <;> fin_cases v <;> dsimp [countPred, f] <;>
      split_ifs <;> simp_all <;> omega

/-- Restrict a permanent order `π` on `Option (Fin n)` to `Option (Fin 2)` along `none ↦ i`,
`some 0 ↦ j1`, `some 1 ↦ j2` (where `j1 ≠ i`, `j2 ≠ i`, `j1 ≠ j2`). -/
def restrictOrder2 {n : ℕ} (π : PermanentOrder (Option (Fin n)))
    (i j1 j2 : Option (Fin n)) (h1 : j1 ≠ i) (h2 : j2 ≠ i) (h12 : j1 ≠ j2) :
    PermanentOrder (Option (Fin 2)) :=
  let a0 : ℕ := (π.rank i).1
  let a1 : ℕ := (π.rank j1).1
  let a2 : ℕ := (π.rank j2).1
  have ha01 : a0 ≠ a1 := fun h => h1 (π.rank.injective (Fin.ext h)).symm
  have ha02 : a0 ≠ a2 := fun h => h2 (π.rank.injective (Fin.ext h)).symm
  have ha12 : a1 ≠ a2 := fun h => h12 (π.rank.injective (Fin.ext h))
  let f : Fin 3 → ℕ := fun | 0 => a0 | 1 => a1 | 2 => a2
  let countPred : Fin 3 → ℕ := fun u =>
    (if f 0 < f u then 1 else 0) + (if f 1 < f u then 1 else 0) +
      (if f 2 < f u then 1 else 0)
  have hspec := rank3_lt_iff a0 a1 a2
  let r0 : Fin 3 := ⟨countPred 0, hspec.1 0⟩
  let r1 : Fin 3 := ⟨countPred 1, hspec.1 1⟩
  let r2 : Fin 3 := ⟨countPred 2, hspec.1 2⟩
  have h01 : r0 < r1 ↔ π.rank i < π.rank j1 := hspec.2 0 1
  have h02 : r0 < r2 ↔ π.rank i < π.rank j2 := hspec.2 0 2
  have h10 : r1 < r0 ↔ π.rank j1 < π.rank i := hspec.2 1 0
  have h12_iff : r1 < r2 ↔ π.rank j1 < π.rank j2 := hspec.2 1 2
  have h20 : r2 < r0 ↔ π.rank j2 < π.rank i := hspec.2 2 0
  have h21 : r2 < r1 ↔ π.rank j2 < π.rank j1 := hspec.2 2 1
  have ht : r0 ≠ r1 ∧ r0 ≠ r2 ∧ r1 ≠ r2 := by
    refine ⟨?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne ha01 with hlt | hgt
      · exact (h01.mpr hlt).ne
      · exact (h10.mpr hgt).ne.symm
    · rcases lt_or_gt_of_ne ha02 with hlt | hgt
      · exact (h02.mpr hlt).ne
      · exact (h20.mpr hgt).ne.symm
    · rcases lt_or_gt_of_ne ha12 with hlt | hgt
      · exact (h12_iff.mpr hlt).ne
      · exact (h21.mpr hgt).ne.symm
  mkOrder2 (r0, r1, r2) ht (π.keyClass i) (π.keyClass j1) (π.keyClass j2)
    (fun h => π.mono (h01.mp h)) (fun h => π.mono (h02.mp h))
    (fun h => π.mono (h10.mp h)) (fun h => π.mono (h12_iff.mp h))
    (fun h => π.mono (h20.mp h)) (fun h => π.mono (h21.mp h))

/-- Canonical list of all `PermanentOrder (Option (Fin 2))` values. -/
def allPermanentOrders2 : List (PermanentOrder (Option (Fin 2))) :=
  allTriples3.flatMap fun t =>
    if ht : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 then
      (List.finRange 4).flatMap fun c0 =>
        (List.finRange 4).flatMap fun c1 =>
          (List.finRange 4).filterMap fun c2 =>
            if hc : (t.1 < t.2.1 → c0 ≤ c1) ∧ (t.1 < t.2.2 → c0 ≤ c2) ∧
                    (t.2.1 < t.1 → c1 ≤ c0) ∧ (t.2.1 < t.2.2 → c1 ≤ c2) ∧
                    (t.2.2 < t.1 → c2 ≤ c0) ∧ (t.2.2 < t.2.1 → c2 ≤ c1) then
              some (mkOrder2 t ht c0 c1 c2 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2)
            else none
    else []

/-- Canonical list of all vertices in `Option (Fin n)` (`L ∪ {0}`). -/
def allVertices (n : ℕ) : List (Option (Fin n)) :=
  none :: (List.finRange n).map some

/-- Canonical list of rival vertices (`j ≠ i`) in `Option (Fin n)`. -/
def rivalVertices (n : ℕ) (i : Option (Fin n)) : List (Option (Fin n)) :=
  (allVertices n).filter fun j => decide (j ≠ i)

/-- Canonical list of ordered pairs `(j1, j2)` of distinct rivals (`j1 ≠ i`, `j2 ≠ i`, `j1 ≠ j2`). -/
def orderedRivalPairs (n : ℕ) (i : Option (Fin n)) :
    List (Option (Fin n) × Option (Fin n)) :=
  (allVertices n).flatMap fun j1 =>
    (allVertices n).filterMap fun j2 =>
      if j1 ≠ i ∧ j2 ≠ i ∧ j1 ≠ j2 then some (j1, j2) else none

/-- Rational proportional rival weights `w_j = d_j / (1 - d_i)` for `j ≠ i`. -/
def singleRivalWeights (n : ℕ) (d : Option (Fin n) → ℚ) (i : Option (Fin n)) : List ℚ :=
  let W : ℚ := 1 - d i
  (rivalVertices n i).map fun j => d j / W

/-- Feasibility predicate for the rational linear program over ordered pairs of rival positions for
`r⁰ = (M, W - M)` (Claim D.4, p. 42): nonnegative mixture weights summing to `1` whose induced
marginal probabilities match `(d j)_{j ≠ i}`. -/
def IsR0LPFeasibleSolution (n : ℕ) (d : Option (Fin n) → ℚ) (i : Option (Fin n))
    (weights : List ℚ) : Prop :=
  let pairs := orderedRivalPairs n i
  let W : ℚ := 1 - d i
  weights.length = pairs.length ∧
  (∀ w ∈ weights, 0 ≤ w) ∧
  weights.sum = 1 ∧
  ∀ j : Option (Fin n), j ≠ i →
    (∑ idx : Fin pairs.length,
      let p := pairs[idx]
      (if p.1 = j then sec7MQ else if p.2 = j then W - sec7MQ else 0) *
        weights.getD idx.1 0) = d j

/-- Breakpoint values of the control averaged from `[W]` with probabilities `d j / (1 - d i)`
along restricted permanent orders. -/
def avgSingleRivalBreakpoints (n : ℕ) (d : Option (Fin n) → ℚ) (i : Option (Fin n))
    (Z1 : PermanentOrder (Option Unit) → Fin (meshN + 1) → ℚ)
    (π : PermanentOrder (Option (Fin n))) :
    Fin (meshN + 1) → ℚ :=
  fun k =>
    let W : ℚ := 1 - d i
    ∑ j ∈ (Finset.univ.erase i).attach,
      (d j.1 / W) * Z1 (restrictOrder1 π i j.1 (Finset.ne_of_mem_erase j.2)) k

/-- Breakpoint values of the control averaged from `r⁰` using mixture weights `weights` over
`orderedRivalPairs n i` along restricted permanent orders. -/
def avgR0Breakpoints (n : ℕ) (i : Option (Fin n)) (weights : List ℚ)
    (Z2 : PermanentOrder (Option (Fin 2)) → Fin (meshN + 1) → ℚ)
    (π : PermanentOrder (Option (Fin n))) :
    Fin (meshN + 1) → ℚ :=
  fun k =>
    let pairs := orderedRivalPairs n i
    ∑ idx : Fin pairs.length,
      let p := pairs[idx]
      if h : p.1 ≠ i ∧ p.2 ≠ i ∧ p.1 ≠ p.2 then
        weights.getD idx.1 0 * Z2 (restrictOrder2 π i p.1 p.2 h.1 h.2.1 h.2.2) k
      else 0

/-- Convert a list of `meshN + 1` rationals to mesh breakpoint values `Fin (meshN + 1) → ℚ`. -/
def ctrlOfList (xs : List ℚ) : Fin (meshN + 1) → ℚ :=
  fun k => xs.getD k.1 0

/-- Base input: a rational selection vector `d ∈ Δ` on `Option (Fin n)` and active vertex `i`
with `d i > 0`. -/
structure SimplexVertexInput where
  n : ℕ
  d : Option (Fin n) → ℚ
  d_nonneg : ∀ v, 0 ≤ d v
  d_sum : ∑ v, d v = 1
  i : Option (Fin n)
  hi_pos : 0 < d i

/-- Input for computing proportional weights for `[W]` (`W = 1 - d i > 0`). -/
abbrev SingleRivalWeightsInput : Type :=
  { b : SimplexVertexInput // 0 < 1 - b.d b.i }

/-- Input for evaluating controls averaged from `[W]` at order `π` without sampling a permutation. -/
structure SingleRivalInput where
  base : SimplexVertexInput
  hW : 0 < 1 - base.d base.i
  Z1 : PermanentOrder (Option Unit) → Fin (meshN + 1) → ℚ
  hZ1 : ∀ π1 : PermanentOrder (Option Unit),
    IsControl (base.d base.i : ℝ)
      (orderPredecessorMass π1
        (singleRivalProb (base.d base.i : ℝ) (1 - base.d base.i : ℝ)) none)
      (controlOfRatBreakpoints (Z1 π1))
  π : PermanentOrder (Option (Fin base.n))

/-- Input for the `r⁰` rational linear program when `r⁰ = (M, W - M)` has two positive entries
(`W > M` and all rival probabilities `≤ M`). -/
abbrev R0LPInput : Type :=
  { b : SimplexVertexInput // sec7MQ < 1 - b.d b.i ∧ ∀ j, j ≠ b.i → b.d j ≤ sec7MQ }

/-- Input for evaluating controls averaged from `r⁰` at order `π` without sampling a permutation. -/
structure R0EvalInput where
  lpIn : R0LPInput
  Z2 : PermanentOrder (Option (Fin 2)) → Fin (meshN + 1) → ℚ
  hZ2 : ∀ π2 : PermanentOrder (Option (Fin 2)),
    IsControl (lpIn.1.d lpIn.1.i : ℝ)
      (orderPredecessorMass π2
        (r0Prob (lpIn.1.d lpIn.1.i : ℝ) (1 - lpIn.1.d lpIn.1.i : ℝ)) none)
      (controlOfRatBreakpoints (Z2 π2))
  π : PermanentOrder (Option (Fin lpIn.1.n))

/-- Input for evaluating the explicit smoothed control `Z_η` at rational breakpoints. -/
structure ZEtaInput where
  base : SimplexVertexInput
  η : ℚ
  hη0 : 0 ≤ η
  hη_valid : 0 < η → η * base.d base.i ≤ 1 - base.d base.i
  π : PermanentOrder (Option (Fin base.n))

/-- Binary encoding of a natural number in `Computability.Γ'`. -/
def encodeNatGamma (n : ℕ) : List Computability.Γ' :=
  Computability.finEncodingNatΓ'.encode n

/-- Encode an integer in `Computability.Γ'` with a sign bit followed by binary magnitude bits. -/
def encodeInt (z : ℤ) : List Computability.Γ' :=
  Computability.Γ'.bit (decide (0 ≤ z)) :: encodeNatGamma z.natAbs

/-- Body of `encodeRat` (`num, den`) before bracketing. -/
def encodeRatBody (q : ℚ) : List Computability.Γ' :=
  encodeInt q.num ++ [Computability.Γ'.comma] ++ encodeNatGamma q.den

/-- Encode a rational `q` in `Computability.Γ'` using `[bra, num, comma, den, ket]`. -/
def encodeRat (q : ℚ) : List Computability.Γ' :=
  [Computability.Γ'.bra] ++ encodeRatBody q ++ [Computability.Γ'.ket]

/-- Encode a list of rationals in `Computability.Γ'`. -/
def encodeListRat (xs : List ℚ) : List Computability.Γ' :=
  xs.flatMap encodeRat

/-- Encode a vertex `v ∈ Option (Fin n)` in binary. -/
def encodeVertex {n : ℕ} : Option (Fin n) → List Computability.Γ'
  | none => encodeNatGamma 0
  | some i => encodeNatGamma (i.1 + 1)

/-- Encode a permanent order `π` on `Option (Fin n)` in binary (`O(n log n)` bits). -/
def encodeOrder {n : ℕ} (π : PermanentOrder (Option (Fin n))) : List Computability.Γ' :=
  (allVertices n).flatMap fun v =>
    [Computability.Γ'.bra] ++ (encodeNatGamma (π.rank v).1 ++
      [Computability.Γ'.comma] ++ encodeNatGamma (π.keyClass v).1) ++
      [Computability.Γ'.ket]

/-- Encode `(d, i)` in binary (`length = Θ(n + bitLength(d))`). -/
def encodeSimplexVertex (inp : SimplexVertexInput) : List Computability.Γ' :=
  encodeListRat ((allVertices inp.n).map inp.d) ++ [Computability.Γ'.blank] ++ encodeVertex inp.i

/-- Encode `SingleRivalWeightsInput` in binary. -/
def encodeSingleRivalWeights (inp : SingleRivalWeightsInput) : List Computability.Γ' :=
  encodeSimplexVertex inp.1

/-- Encode `SingleRivalInput` in binary. -/
def encodeSingleRival (inp : SingleRivalInput) : List Computability.Γ' :=
  let zList : List ℚ :=
    allPermanentOrders1.flatMap fun π1 => (List.finRange (meshN + 1)).map (inp.Z1 π1)
  encodeSimplexVertex inp.base ++ [Computability.Γ'.blank] ++
    encodeListRat zList ++ [Computability.Γ'.blank] ++ encodeOrder inp.π

/-- Encode `R0LPInput` in binary (`length = Θ(n + bitLength(d))`). -/
def encodeR0LP (inp : R0LPInput) : List Computability.Γ' :=
  encodeSimplexVertex inp.1

/-- Encode `R0EvalInput` in binary. -/
def encodeR0Eval (inp : R0EvalInput) : List Computability.Γ' :=
  let zList : List ℚ :=
    allPermanentOrders2.flatMap fun π2 => (List.finRange (meshN + 1)).map (inp.Z2 π2)
  encodeR0LP inp.lpIn ++ [Computability.Γ'.blank] ++
    encodeListRat zList ++ [Computability.Γ'.blank] ++ encodeOrder inp.π

/-- Encode `ZEtaInput` in binary. -/
def encodeZEta (inp : ZEtaInput) : List Computability.Γ' :=
  encodeSimplexVertex inp.base ++ [Computability.Γ'.blank] ++
    encodeRat inp.η ++ [Computability.Γ'.blank] ++ encodeOrder inp.π

private lemma sep_append_inj {α : Type*} [DecidableEq α] (sep : α)
    {a1 a2 b1 b2 : List α} (ha1 : sep ∉ a1) (ha2 : sep ∉ a2)
    (h : a1 ++ [sep] ++ b1 = a2 ++ [sep] ++ b2) :
    a1 = a2 ∧ b1 = b2 := by
  have ht : ∀ (xs ys : List α), sep ∉ xs →
      List.takeWhile (fun c => decide (c ≠ sep)) (xs ++ [sep] ++ ys) = xs := by
    intro xs ys hxs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx : x ≠ sep := fun hEq => hxs (by simp [hEq])
      have hxs1 : sep ∉ xs := fun hMem => hxs (by simp [hMem])
      simpa [hx] using ih hxs1
  have ha : a1 = a2 := by
    have h1 := congrArg (List.takeWhile fun c => decide (c ≠ sep)) h
    rwa [ht a1 b1 ha1, ht a2 b2 ha2] at h1
  subst ha
  simp only [List.append_assoc, List.append_cancel_left_eq] at h
  exact ⟨rfl, h⟩

private lemma bracketed_flatMap_inj {α β : Type*} [DecidableEq α] (bra ket : α)
    (f : β → List α) (hf_inj : Function.Injective f)
    (hf_ket : ∀ b, ket ∉ f b) :
    Function.Injective (fun xs : List β => xs.flatMap fun b => [bra] ++ f b ++ [ket]) := by
  intro xs1 xs2 h
  induction xs1 generalizing xs2 with
  | nil =>
    cases xs2 with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs1 ih =>
    cases xs2 with
    | nil => simp at h
    | cons y ys =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc] at h
      have h1 := (List.cons.inj h).2
      have hsep := sep_append_inj ket (hf_ket x) (hf_ket y) (by simpa [List.append_assoc] using h1)
      have hxy : x = y := hf_inj hsep.1
      subst hxy
      exact congrArg (List.cons x) (ih hsep.2)

private lemma eq_on_mem_of_map_eq {α β : Type*} {f g : α → β} {l : List α}
    (h : l.map f = l.map g) : ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    intro x hx
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact ih h.2 x hxt

private lemma eq_on_mem_of_flatMap_eq_const_len {α β : Type*} (m : ℕ)
    {l : List α} {f g : α → List β}
    (hf : ∀ x ∈ l, (f x).length = m) (hg : ∀ x ∈ l, (g x).length = m)
    (h : l.flatMap f = l.flatMap g) : ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    intro x hx
    simp only [List.flatMap_cons] at h
    have hlen : (f a).length = (g a).length := by
      rw [hf a (by simp), hg a (by simp)]
    have hsplit := List.append_inj h hlen
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hsplit.1
    · exact ih (fun y hy => hf y (by simp [hy])) (fun y hy => hg y (by simp [hy])) hsplit.2 x hxt

private lemma mem_allVertices {n : ℕ} (v : Option (Fin n)) : v ∈ allVertices n := by
  cases v with
  | none => simp [allVertices]
  | some i => simp [allVertices]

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

private lemma encodeNatGamma_inj : Function.Injective encodeNatGamma :=
  Computability.finEncodingNatΓ'.encode_injective

private lemma encodeNatGamma_mem_is_bit (n : ℕ) :
    ∀ c ∈ encodeNatGamma n, ∃ b : Bool, c = Computability.Γ'.bit b := by
  intro c hc
  change c ∈ List.map Computability.inclusionBoolΓ' (Computability.encodeNat n) at hc
  rcases List.mem_map.mp hc with ⟨b, _, rfl⟩
  exact ⟨b, rfl⟩

private lemma not_mem_encodeNatGamma (n : ℕ) {c : Computability.Γ'}
    (hc : ∀ b : Bool, c ≠ Computability.Γ'.bit b) : c ∉ encodeNatGamma n := by
  intro hmem
  rcases encodeNatGamma_mem_is_bit n c hmem with ⟨b, rfl⟩
  exact hc b rfl

private lemma encodeInt_mem_is_bit (z : ℤ) :
    ∀ c ∈ encodeInt z, ∃ b : Bool, c = Computability.Γ'.bit b := by
  intro c hc
  simp only [encodeInt, List.mem_cons] at hc
  rcases hc with rfl | hc1
  · exact ⟨_, rfl⟩
  · exact encodeNatGamma_mem_is_bit z.natAbs c hc1

private lemma not_mem_encodeInt (z : ℤ) {c : Computability.Γ'}
    (hc : ∀ b : Bool, c ≠ Computability.Γ'.bit b) : c ∉ encodeInt z := by
  intro hmem
  rcases encodeInt_mem_is_bit z c hmem with ⟨b, rfl⟩
  exact hc b rfl

private lemma encodeInt_inj : Function.Injective encodeInt := by
  intro z1 z2 h
  simp only [encodeInt, List.cons.injEq] at h
  have hsign : decide (0 ≤ z1) = decide (0 ≤ z2) := Computability.Γ'.bit.inj h.1
  have hnat : z1.natAbs = z2.natAbs := encodeNatGamma_inj h.2
  have hiff : 0 ≤ z1 ↔ 0 ≤ z2 := by
    constructor <;> intro hz
    · exact of_decide_eq_true (hsign ▸ decide_eq_true hz)
    · exact of_decide_eq_true (hsign.symm ▸ decide_eq_true hz)
  rcases Int.natAbs_eq z1 with h1 | h1 <;> rcases Int.natAbs_eq z2 with h2 | h2 <;> omega

private lemma encodeRatBody_inj : Function.Injective encodeRatBody := by
  intro q1 q2 h
  have hc1 : Computability.Γ'.comma ∉ encodeInt q1.num :=
    not_mem_encodeInt q1.num (by intro b h; cases h)
  have hc2 : Computability.Γ'.comma ∉ encodeInt q2.num :=
    not_mem_encodeInt q2.num (by intro b h; cases h)
  have hsep := sep_append_inj Computability.Γ'.comma hc1 hc2 h
  have hnum : q1.num = q2.num := encodeInt_inj hsep.1
  have hden : q1.den = q2.den := encodeNatGamma_inj hsep.2
  exact Rat.ext hnum hden

private lemma ket_not_mem_encodeRatBody (q : ℚ) : Computability.Γ'.ket ∉ encodeRatBody q := by
  simp only [encodeRatBody, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro ((h | h) | h)
  · exact not_mem_encodeInt q.num (by intro b h; cases h) h
  · cases h
  · exact not_mem_encodeNatGamma q.den (by intro b h; cases h) h

private lemma blank_not_mem_encodeRat (q : ℚ) : Computability.Γ'.blank ∉ encodeRat q := by
  have h1 : Computability.Γ'.blank ∉ encodeInt q.num :=
    not_mem_encodeInt q.num (by intro b h; cases h)
  have h2 : Computability.Γ'.blank ∉ encodeNatGamma q.den :=
    not_mem_encodeNatGamma q.den (by intro b h; cases h)
  have h3 : Computability.Γ'.blank ≠ Computability.Γ'.bra := by intro h; cases h
  have h4 : Computability.Γ'.blank ≠ Computability.Γ'.comma := by intro h; cases h
  have h5 : Computability.Γ'.blank ≠ Computability.Γ'.ket := by intro h; cases h
  simp [encodeRat, encodeRatBody, h1, h2, h3, h4, h5]

private lemma encodeRat_inj : Function.Injective encodeRat := by
  intro q1 q2 h
  simp only [encodeRat, List.cons_append, List.nil_append, List.cons.injEq] at h
  exact encodeRatBody_inj (List.append_cancel_right h.2)

private lemma encodeListRat_inj : Function.Injective encodeListRat := by
  unfold encodeListRat encodeRat
  exact bracketed_flatMap_inj Computability.Γ'.bra Computability.Γ'.ket
    encodeRatBody encodeRatBody_inj ket_not_mem_encodeRatBody

private lemma blank_not_mem_encodeListRat (xs : List ℚ) :
    Computability.Γ'.blank ∉ encodeListRat xs := by
  simp only [encodeListRat, List.mem_flatMap]
  rintro ⟨q, _, hq⟩
  exact blank_not_mem_encodeRat q hq

private lemma encodeVertex_inj {n : ℕ} : Function.Injective (@encodeVertex n) := by
  intro v1 v2 h
  cases v1 with
  | none =>
    cases v2 with
    | none => rfl
    | some j =>
      have h0 : (0 : ℕ) = j.1 + 1 := encodeNatGamma_inj h
      omega
  | some i =>
    cases v2 with
    | none =>
      have h0 : i.1 + 1 = 0 := encodeNatGamma_inj h
      omega
    | some j =>
      have hij : i.1 + 1 = j.1 + 1 := encodeNatGamma_inj h
      exact congrArg some (Fin.ext (by omega))

private lemma blank_not_mem_encodeVertex {n : ℕ} (v : Option (Fin n)) :
    Computability.Γ'.blank ∉ encodeVertex v := by
  cases v with
  | none => exact not_mem_encodeNatGamma 0 (by intro b h; cases h)
  | some i => exact not_mem_encodeNatGamma (i.1 + 1) (by intro b h; cases h)

private lemma encodeOrder_inj {n : ℕ} : Function.Injective (@encodeOrder n) := by
  intro π1 π2 h
  let f : ℕ × ℕ → List Computability.Γ' := fun p =>
    encodeNatGamma p.1 ++ [Computability.Γ'.comma] ++ encodeNatGamma p.2
  have hf_inj : Function.Injective f := by
    intro p1 p2 hp
    have hc1 : Computability.Γ'.comma ∉ encodeNatGamma p1.1 :=
      not_mem_encodeNatGamma p1.1 (by intro b h; cases h)
    have hc2 : Computability.Γ'.comma ∉ encodeNatGamma p2.1 :=
      not_mem_encodeNatGamma p2.1 (by intro b h; cases h)
    have hsep := sep_append_inj Computability.Γ'.comma hc1 hc2 hp
    exact Prod.ext (encodeNatGamma_inj hsep.1) (encodeNatGamma_inj hsep.2)
  have hf_ket : ∀ p, Computability.Γ'.ket ∉ f p := by
    intro p
    simp only [f, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro ((hp | hp) | hp)
    · exact not_mem_encodeNatGamma p.1 (by intro b h; cases h) hp
    · cases hp
    · exact not_mem_encodeNatGamma p.2 (by intro b h; cases h) hp
  let g : PermanentOrder (Option (Fin n)) → Option (Fin n) → ℕ × ℕ :=
    fun π v => ((π.rank v).1, (π.keyClass v).1)
  have hmap : ((allVertices n).map (g π1)) = ((allVertices n).map (g π2)) := by
    apply bracketed_flatMap_inj Computability.Γ'.bra Computability.Γ'.ket f hf_inj hf_ket
    simpa [encodeOrder, f, g, List.flatMap_map] using h
  have hmem := eq_on_mem_of_map_eq hmap
  exact permanentOrder_eq
    (Equiv.ext fun v => Fin.ext (Prod.ext_iff.mp (hmem v (mem_allVertices v))).1)
    (funext fun v => Fin.ext (Prod.ext_iff.mp (hmem v (mem_allVertices v))).2)

private lemma simplexVertex_parts_inj {b1 b2 : SimplexVertexInput}
    (ha : encodeListRat ((allVertices b1.n).map b1.d) =
          encodeListRat ((allVertices b2.n).map b2.d))
    (hb : encodeVertex b1.i = encodeVertex b2.i) :
    b1 = b2 := by
  have hmap0 : (allVertices b1.n).map b1.d = (allVertices b2.n).map b2.d :=
    encodeListRat_inj ha
  have hn : b1.n = b2.n := by
    have hlen := congrArg List.length hmap0
    simpa [allVertices] using hlen
  have aux : ∀ {n1 n2 : ℕ}, n1 = n2 →
      ∀ (d1 : Option (Fin n1) → ℚ) (d2 : Option (Fin n2) → ℚ)
        (i1 : Option (Fin n1)) (i2 : Option (Fin n2))
        (hn1 : ∀ v, 0 ≤ d1 v) (hs1 : ∑ v, d1 v = 1) (hp1 : 0 < d1 i1)
        (hn2 : ∀ v, 0 ≤ d2 v) (hs2 : ∑ v, d2 v = 1) (hp2 : 0 < d2 i2),
        (allVertices n1).map d1 = (allVertices n2).map d2 →
        encodeVertex i1 = encodeVertex i2 →
        SimplexVertexInput.mk n1 d1 hn1 hs1 i1 hp1 =
          SimplexVertexInput.mk n2 d2 hn2 hs2 i2 hp2 := by
    rintro n _ rfl d1 d2 i1 i2 hn1 hs1 hp1 hn2 hs2 hp2 ha1 hb1
    have hd : d1 = d2 := by
      funext v
      exact eq_on_mem_of_map_eq ha1 v (mem_allVertices v)
    have hi : i1 = i2 := encodeVertex_inj hb1
    subst hd
    subst hi
    rfl
  cases b1
  cases b2
  exact aux hn _ _ _ _ _ _ _ _ _ _ hmap0 hb

private lemma encodeSimplexVertex_inj : Function.Injective encodeSimplexVertex := by
  intro b1 b2 h
  have hsep := sep_append_inj Computability.Γ'.blank
    (blank_not_mem_encodeListRat _) (blank_not_mem_encodeListRat _) h
  exact simplexVertex_parts_inj hsep.1 hsep.2

private lemma encodeSingleRivalWeights_inj : Function.Injective encodeSingleRivalWeights :=
  fun _ _ h => Subtype.ext (encodeSimplexVertex_inj h)

private lemma encodeR0LP_inj : Function.Injective encodeR0LP :=
  fun _ _ h => Subtype.ext (encodeSimplexVertex_inj h)

private lemma zList1_inj {Z1 Z2 : PermanentOrder (Option Unit) → Fin (meshN + 1) → ℚ}
    (h : (allPermanentOrders1.flatMap fun π1 => (List.finRange (meshN + 1)).map (Z1 π1)) =
         (allPermanentOrders1.flatMap fun π1 => (List.finRange (meshN + 1)).map (Z2 π1))) :
    Z1 = Z2 := by
  have hblocks := eq_on_mem_of_flatMap_eq_const_len (meshN + 1)
    (fun π1 _ => by simp) (fun π1 _ => by simp) h
  funext π1 k
  exact eq_on_mem_of_map_eq (hblocks π1 (mem_allPermanentOrders1 π1)) k (List.mem_finRange k)

private lemma zList2_inj {Z1 Z2 : PermanentOrder (Option (Fin 2)) → Fin (meshN + 1) → ℚ}
    (h : (allPermanentOrders2.flatMap fun π2 => (List.finRange (meshN + 1)).map (Z1 π2)) =
         (allPermanentOrders2.flatMap fun π2 => (List.finRange (meshN + 1)).map (Z2 π2))) :
    Z1 = Z2 := by
  have hblocks := eq_on_mem_of_flatMap_eq_const_len (meshN + 1)
    (fun π2 _ => by simp) (fun π2 _ => by simp) h
  funext π2 k
  exact eq_on_mem_of_map_eq (hblocks π2 (mem_allPermanentOrders2 π2)) k (List.mem_finRange k)

private lemma encodeSingleRival_inj : Function.Injective encodeSingleRival := by
  intro inp1 inp2 h
  unfold encodeSingleRival encodeSimplexVertex at h
  simp only [List.append_assoc] at h
  have h1 := sep_append_inj Computability.Γ'.blank
    (blank_not_mem_encodeListRat _) (blank_not_mem_encodeListRat _)
    (by simpa [List.append_assoc] using h)
  have h2 := sep_append_inj Computability.Γ'.blank
    (blank_not_mem_encodeVertex _) (blank_not_mem_encodeVertex _)
    (by simpa [List.append_assoc] using h1.2)
  have h3 := sep_append_inj Computability.Γ'.blank
    (blank_not_mem_encodeListRat _) (blank_not_mem_encodeListRat _)
    (by simpa [List.append_assoc] using h2.2)
  have hbase : inp1.base = inp2.base := simplexVertex_parts_inj h1.1 h2.1
  have hZ : inp1.Z1 = inp2.Z1 := zList1_inj (encodeListRat_inj h3.1)
  have aux : ∀ {b1 b2 : SimplexVertexInput}, b1 = b2 →
      ∀ (hW1 : 0 < 1 - b1.d b1.i)
        (Z11 : PermanentOrder (Option Unit) → Fin (meshN + 1) → ℚ)
        (hZ11 : ∀ π1 : PermanentOrder (Option Unit),
          IsControl (b1.d b1.i : ℝ)
            (orderPredecessorMass π1 (singleRivalProb (b1.d b1.i : ℝ) (1 - b1.d b1.i : ℝ)) none)
            (controlOfRatBreakpoints (Z11 π1)))
        (π1 : PermanentOrder (Option (Fin b1.n)))
        (hW2 : 0 < 1 - b2.d b2.i)
        (Z12 : PermanentOrder (Option Unit) → Fin (meshN + 1) → ℚ)
        (hZ12 : ∀ π1 : PermanentOrder (Option Unit),
          IsControl (b2.d b2.i : ℝ)
            (orderPredecessorMass π1 (singleRivalProb (b2.d b2.i : ℝ) (1 - b2.d b2.i : ℝ)) none)
            (controlOfRatBreakpoints (Z12 π1)))
        (π2 : PermanentOrder (Option (Fin b2.n))),
        Z11 = Z12 → encodeOrder π1 = encodeOrder π2 →
        SingleRivalInput.mk b1 hW1 Z11 hZ11 π1 =
          SingleRivalInput.mk b2 hW2 Z12 hZ12 π2 := by
    rintro b _ rfl hW1 Z11 hZ11 π1 hW2 Z12 hZ12 π2 hZeq hπeq
    subst hZeq
    have hπ : π1 = π2 := encodeOrder_inj hπeq
    subst hπ
    rfl
  cases inp1
  cases inp2
  exact aux hbase _ _ _ _ _ _ _ _ hZ h3.2

private lemma encodeR0Eval_inj : Function.Injective encodeR0Eval := by
  intro inp1 inp2 h
  unfold encodeR0Eval encodeR0LP encodeSimplexVertex at h
  simp only [List.append_assoc] at h
  have h1 := sep_append_inj Computability.Γ'.blank
    (blank_not_mem_encodeListRat _) (blank_not_mem_encodeListRat _)
    (by simpa [List.append_assoc] using h)
  have h2 := sep_append_inj Computability.Γ'.blank
    (blank_not_mem_encodeVertex _) (blank_not_mem_encodeVertex _)
    (by simpa [List.append_assoc] using h1.2)
  have h3 := sep_append_inj Computability.Γ'.blank
    (blank_not_mem_encodeListRat _) (blank_not_mem_encodeListRat _)
    (by simpa [List.append_assoc] using h2.2)
  have hlp : inp1.lpIn = inp2.lpIn := Subtype.ext (simplexVertex_parts_inj h1.1 h2.1)
  have hZ : inp1.Z2 = inp2.Z2 := zList2_inj (encodeListRat_inj h3.1)
  have aux : ∀ {lp1 lp2 : R0LPInput}, lp1 = lp2 →
      ∀ (Z21 : PermanentOrder (Option (Fin 2)) → Fin (meshN + 1) → ℚ)
        (hZ21 : ∀ π2 : PermanentOrder (Option (Fin 2)),
          IsControl (lp1.1.d lp1.1.i : ℝ)
            (orderPredecessorMass π2
              (r0Prob (lp1.1.d lp1.1.i : ℝ) (1 - lp1.1.d lp1.1.i : ℝ)) none)
            (controlOfRatBreakpoints (Z21 π2)))
        (π1 : PermanentOrder (Option (Fin lp1.1.n)))
        (Z22 : PermanentOrder (Option (Fin 2)) → Fin (meshN + 1) → ℚ)
        (hZ22 : ∀ π2 : PermanentOrder (Option (Fin 2)),
          IsControl (lp2.1.d lp2.1.i : ℝ)
            (orderPredecessorMass π2
              (r0Prob (lp2.1.d lp2.1.i : ℝ) (1 - lp2.1.d lp2.1.i : ℝ)) none)
            (controlOfRatBreakpoints (Z22 π2)))
        (π2 : PermanentOrder (Option (Fin lp2.1.n))),
        Z21 = Z22 → encodeOrder π1 = encodeOrder π2 →
        R0EvalInput.mk lp1 Z21 hZ21 π1 = R0EvalInput.mk lp2 Z22 hZ22 π2 := by
    rintro lp _ rfl Z21 hZ21 π1 Z22 hZ22 π2 hZeq hπeq
    subst hZeq
    have hπ : π1 = π2 := encodeOrder_inj hπeq
    subst hπ
    rfl
  cases inp1
  cases inp2
  exact aux hlp _ _ _ _ _ _ hZ h3.2

private lemma encodeZEta_inj : Function.Injective encodeZEta := by
  intro inp1 inp2 h
  unfold encodeZEta encodeSimplexVertex at h
  simp only [List.append_assoc] at h
  have h1 := sep_append_inj Computability.Γ'.blank
    (blank_not_mem_encodeListRat _) (blank_not_mem_encodeListRat _)
    (by simpa [List.append_assoc] using h)
  have h2 := sep_append_inj Computability.Γ'.blank
    (blank_not_mem_encodeVertex _) (blank_not_mem_encodeVertex _)
    (by simpa [List.append_assoc] using h1.2)
  have h3 := sep_append_inj Computability.Γ'.blank
    (blank_not_mem_encodeRat _) (blank_not_mem_encodeRat _)
    (by simpa [List.append_assoc] using h2.2)
  have hbase : inp1.base = inp2.base := simplexVertex_parts_inj h1.1 h2.1
  have hη : inp1.η = inp2.η := encodeRat_inj h3.1
  have aux : ∀ {b1 b2 : SimplexVertexInput}, b1 = b2 →
      ∀ (η1 : ℚ) (hη01 : 0 ≤ η1) (hηv1 : 0 < η1 → η1 * b1.d b1.i ≤ 1 - b1.d b1.i)
        (π1 : PermanentOrder (Option (Fin b1.n)))
        (η2 : ℚ) (hη02 : 0 ≤ η2) (hηv2 : 0 < η2 → η2 * b2.d b2.i ≤ 1 - b2.d b2.i)
        (π2 : PermanentOrder (Option (Fin b2.n))),
        η1 = η2 → encodeOrder π1 = encodeOrder π2 →
        ZEtaInput.mk b1 η1 hη01 hηv1 π1 = ZEtaInput.mk b2 η2 hη02 hηv2 π2 := by
    rintro b _ rfl η1 h01 hv1 π1 η2 h02 hv2 π2 hηeq hπeq
    subst hηeq
    have hπ : π1 = π2 := encodeOrder_inj hπeq
    subst hπ
    rfl
  cases inp1
  cases inp2
  exact aux hbase _ _ _ _ _ _ _ _ hη h3.2

/-- Construct a `Computability.FinEncoding α` over `Computability.Γ'` from an injective encoder. -/
noncomputable def finEncodingOfInj {α : Type} (enc : α → List Computability.Γ')
    (henc : Function.Injective enc) : Computability.FinEncoding α := by
  classical
  exact
    { toEncoding :=
        { Γ := Computability.Γ'
          encode := enc
          decode := fun s =>
            if h : ∃ a : α, enc a = s then some (Classical.choose h) else none
          decode_encode := fun a => by
            have h : ∃ b : α, enc b = enc a := ⟨a, rfl⟩
            rw [dif_pos h]
            exact congrArg some (henc (Classical.choose_spec h)) }
      ΓFin := inferInstance }

noncomputable def finEncListRat : Computability.FinEncoding (List ℚ) :=
  finEncodingOfInj encodeListRat encodeListRat_inj

noncomputable def finEncSingleRivalWeights : Computability.FinEncoding SingleRivalWeightsInput :=
  finEncodingOfInj encodeSingleRivalWeights encodeSingleRivalWeights_inj

noncomputable def finEncSingleRival : Computability.FinEncoding SingleRivalInput :=
  finEncodingOfInj encodeSingleRival encodeSingleRival_inj

noncomputable def finEncR0LP : Computability.FinEncoding R0LPInput :=
  finEncodingOfInj encodeR0LP encodeR0LP_inj

noncomputable def finEncR0Eval : Computability.FinEncoding R0EvalInput :=
  finEncodingOfInj encodeR0Eval encodeR0Eval_inj

noncomputable def finEncZEta : Computability.FinEncoding ZEtaInput :=
  finEncodingOfInj encodeZEta encodeZEta_inj

/-- Evaluate `[W]`-averaged rational breakpoints as a list of length `meshN + 1`. -/
def avgSingleRivalList (inp : SingleRivalInput) : List ℚ :=
  (List.finRange (meshN + 1)).map
    (avgSingleRivalBreakpoints inp.base.n inp.base.d inp.base.i inp.Z1 inp.π)

/-- Evaluate `Z_η` rational breakpoints as a list of length `meshN + 1`. -/
def zEtaList (inp : ZEtaInput) : List ℚ :=
  (List.finRange (meshN + 1)).map
    (smoothedBreakpointsQ (inp.base.d inp.base.i)
      (predecessorMassRat inp.base.d inp.π inp.base.i) inp.η)

end ClmDControls

/-- Claim D.4 (paper p.42). Exactly the paper's statement, as a Prop. -/
def S_clm_d_controls : Prop :=
  -- (1) Averaging controls from `[W]` (`W > 0`): polynomial-time weights and averaged evaluation
  -- without sampling a permutation, preserving control validity and all passed mesh tests.
  (Nonempty (Turing.TM2ComputableInPolyTime
      ClmDControls.finEncSingleRivalWeights ClmDControls.finEncListRat
      (fun inp : ClmDControls.SingleRivalWeightsInput =>
        ClmDControls.singleRivalWeights inp.1.n inp.1.d inp.1.i)) ∧
   Nonempty (Turing.TM2ComputableInPolyTime
      ClmDControls.finEncSingleRival ClmDControls.finEncListRat
      ClmDControls.avgSingleRivalList) ∧
   (∀ inp : ClmDControls.SingleRivalWeightsInput,
     let ws := ClmDControls.singleRivalWeights inp.1.n inp.1.d inp.1.i
     ws.length = inp.1.n ∧ (∀ w ∈ ws, 0 ≤ w) ∧ ws.sum = 1) ∧
   (∀ (base : ClmDControls.SimplexVertexInput)
      (Z1 : PermanentOrder (Option Unit) → Fin (meshN + 1) → ℚ),
     0 < 1 - base.d base.i →
     (∀ π1 : PermanentOrder (Option Unit),
       IsControl (base.d base.i : ℝ)
         (orderPredecessorMass π1
           (ClmDControls.singleRivalProb (base.d base.i : ℝ) (1 - base.d base.i : ℝ)) none)
         (ClmDControls.controlOfRatBreakpoints (Z1 π1))) →
     (∀ π : PermanentOrder (Option (Fin base.n)),
       IsControl (base.d base.i : ℝ)
         (ClmDControls.predecessorMassRat base.d π base.i : ℝ)
         (ClmDControls.controlOfRatBreakpoints
           (ClmDControls.avgSingleRivalBreakpoints base.n base.d base.i Z1 π))) ∧
     (∀ γ b s : ℝ, 0 ≤ b → b ≤ 1 → 0 ≤ s → s ≤ 1 - b → ∀ σ : Bool,
       ClmDControls.passesMeshTestsOn γ
         (ClmDControls.singleRivalProb (base.d base.i : ℝ) (1 - base.d base.i : ℝ)) none
         (fun π1 => ClmDControls.controlOfRatBreakpoints (Z1 π1))
         b s σ →
       ClmDControls.passesMeshTestsOn γ
         (fun v => (base.d v : ℝ)) base.i
         (fun π => ClmDControls.controlOfRatBreakpoints
           (ClmDControls.avgSingleRivalBreakpoints base.n base.d base.i Z1 π))
         b s σ))) ∧
  -- (2) Averaging controls from `r⁰ = (M, W - M)` when both entries are positive (`W > M`):
  -- solving the polynomial-size rational LP over ordered pairs of rival positions (feasible by
  -- Lemma 7.1) and evaluating the averaged control in polynomial time without permutation sampling.
  (∃ (lpSolve : ClmDControls.R0LPInput → List ℚ)
     (r0CtrlEval : ClmDControls.R0EvalInput → List ℚ),
    Nonempty (Turing.TM2ComputableInPolyTime
      ClmDControls.finEncR0LP ClmDControls.finEncListRat lpSolve) ∧
    Nonempty (Turing.TM2ComputableInPolyTime
      ClmDControls.finEncR0Eval ClmDControls.finEncListRat r0CtrlEval) ∧
    (∀ inp : ClmDControls.R0LPInput,
      ClmDControls.IsR0LPFeasibleSolution inp.1.n inp.1.d inp.1.i (lpSolve inp)) ∧
    (∀ inp : ClmDControls.R0EvalInput,
      r0CtrlEval inp =
        (List.finRange (meshN + 1)).map
          (ClmDControls.avgR0Breakpoints inp.lpIn.1.n inp.lpIn.1.i
            (lpSolve inp.lpIn) inp.Z2 inp.π)) ∧
    (∀ (lpIn : ClmDControls.R0LPInput) (weights : List ℚ)
       (Z2 : PermanentOrder (Option (Fin 2)) → Fin (meshN + 1) → ℚ),
      (∀ π2 : PermanentOrder (Option (Fin 2)),
        IsControl (lpIn.1.d lpIn.1.i : ℝ)
          (orderPredecessorMass π2
            (ClmDControls.r0Prob (lpIn.1.d lpIn.1.i : ℝ) (1 - lpIn.1.d lpIn.1.i : ℝ)) none)
          (ClmDControls.controlOfRatBreakpoints (Z2 π2))) →
      ClmDControls.IsR0LPFeasibleSolution lpIn.1.n lpIn.1.d lpIn.1.i weights →
      (∀ π : PermanentOrder (Option (Fin lpIn.1.n)),
        IsControl (lpIn.1.d lpIn.1.i : ℝ)
          (ClmDControls.predecessorMassRat lpIn.1.d π lpIn.1.i : ℝ)
          (ClmDControls.controlOfRatBreakpoints
            (ClmDControls.avgR0Breakpoints lpIn.1.n lpIn.1.i weights Z2 π))) ∧
      (∀ γ b s : ℝ, 0 ≤ b → b ≤ 1 → 0 ≤ s → s ≤ 1 - b → ∀ σ : Bool,
        ClmDControls.passesMeshTestsOn γ
          (ClmDControls.r0Prob (lpIn.1.d lpIn.1.i : ℝ) (1 - lpIn.1.d lpIn.1.i : ℝ)) none
          (fun π2 => ClmDControls.controlOfRatBreakpoints (Z2 π2))
          b s σ →
        ClmDControls.passesMeshTestsOn γ
          (fun v => (lpIn.1.d v : ℝ)) lpIn.1.i
          (fun π => ClmDControls.controlOfRatBreakpoints
            (ClmDControls.avgR0Breakpoints lpIn.1.n lpIn.1.i weights Z2 π))
          b s σ))) ∧
  -- (3) When `W = 0` (`d_i = 1`), no decomposition is needed: `Z_0` is rational and passes directly.
  (∀ base : ClmDControls.SimplexVertexInput,
    1 - base.d base.i = 0 →
    base.d base.i = 1 ∧
    (∀ j : Option (Fin base.n), j ≠ base.i → base.d j = 0) ∧
    (∀ π : PermanentOrder (Option (Fin base.n)),
      ClmDControls.predecessorMassRat base.d π base.i = 0) ∧
    IsControl (base.d base.i : ℝ) 0 (basicControl (base.d base.i : ℝ) 0) ∧
    basicControl (base.d base.i : ℝ) 0 =
      ClmDControls.controlOfRatBreakpoints (ClmDControls.smoothedBreakpointsQ (base.d base.i) 0 0) ∧
    (∀ γ b s : ℝ, 0 ≤ b → b ≤ 1 → 0 ≤ s → s ≤ 1 - b → ∀ σ : Bool,
      ClmDControls.passesMeshTestsOn γ (fun _ : Unit => (base.d base.i : ℝ)) ()
        (fun _ => basicControl (base.d base.i : ℝ) 0) b s σ →
      ClmDControls.passesMeshTestsOn γ (fun v => (base.d v : ℝ)) base.i
        (fun _ => basicControl (base.d base.i : ℝ) 0) b s σ)) ∧
  -- (4) Smoothed control `Z_η` on the actual profile: explicit rational breakpoint values
  -- computable in polynomial time for rational `d` and valid rational `η`.
  (Nonempty (Turing.TM2ComputableInPolyTime
      ClmDControls.finEncZEta ClmDControls.finEncListRat ClmDControls.zEtaList) ∧
   ∀ inp : ClmDControls.ZEtaInput,
     let x : ℚ := ClmDControls.predecessorMassRat inp.base.d inp.π inp.base.i
     (ClmDControls.zEtaList inp).length = meshN + 1 ∧
     smoothedControl (inp.base.d inp.base.i : ℝ) (x : ℝ) (inp.η : ℝ) =
       ClmDControls.controlOfRatBreakpoints (ClmDControls.ctrlOfList (ClmDControls.zEtaList inp)) ∧
     IsControl (inp.base.d inp.base.i : ℝ) (x : ℝ)
       (smoothedControl (inp.base.d inp.base.i : ℝ) (x : ℝ) (inp.η : ℝ)))

end UL
