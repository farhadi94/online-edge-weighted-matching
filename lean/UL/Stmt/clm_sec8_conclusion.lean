import Mathlib
import UL.Def.def_4_1
import UL.Def.def_4_1_order
import UL.Def.def_excess_ac
import UL.Def.def_rival_list
import UL.Def.def_rounded_thresholds
import UL.Def.def_sec7_constants
import UL.Def.def_t2_majorization
set_option autoImplicit false

namespace UL

namespace ClmSec8Conclusion

/-- Competitive target `γ = 0.6` (Definition 5.4, p. 16). -/
noncomputable def gammaConst : ℝ := 6 / 10

/-- Selection-probability cap `M = 0.66` (Section 7.1, p. 20). -/
noncomputable def capM : ℝ := 66 / 100

/-- Lower benchmark ratio `δ = 0.49` (Section 7.1, p. 20). -/
noncomputable def deltaConst : ℝ := 49 / 100

/-- Maximum exposure `Q = 3.5` (Section 5.1, p. 15). -/
noncomputable def exposureQ : ℝ := 35 / 10

/-- The 12 exposure knots from Definition 5.2 (p. 16). -/
noncomputable def exposureKnots : Fin 12 → ℝ
  | 0 => 0
  | 1 => 86 / 1000
  | 2 => 18 / 100
  | 3 => 30 / 100
  | 4 => 43 / 100
  | 5 => 59 / 100
  | 6 => 785 / 1000
  | 7 => 1
  | 8 => 132 / 100
  | 9 => 180 / 100
  | 10 => 248 / 100
  | 11 => 35 / 10

/-- Lower mean bound `ℓ(q) = 1 - exp (-q)` (Lemma 5.1, eq. (9), p. 15). -/
noncomputable def ellBound (q : ℝ) : ℝ :=
  1 - Real.exp (-q)

/-- Upper mean bound `u(q) = min 1 q` (Lemma 5.1, eq. (9), p. 15). -/
noncomputable def uBound (q : ℝ) : ℝ :=
  min 1 q

/-- Bridge ratio `κ(t)` from the Section 7.1 table (p. 20). -/
noncomputable def bridgeRatio (t : ℝ) : ℝ :=
  if t ≤ 2 / 100 then 630 / 1000
  else if t ≤ 5 / 100 then 670 / 1000
  else if t ≤ 8 / 100 then 700 / 1000
  else if t ≤ 11 / 100 then 735 / 1000
  else if t ≤ 15 / 100 then 755 / 1000
  else if t ≤ 20 / 100 then 770 / 1000
  else if t ≤ 245 / 1000 then 790 / 1000
  else 800 / 1000

/-- Smoothing parameter `η(t)` from the Section 7.1 table (p. 20). -/
noncomputable def smoothingEta (t : ℝ) : ℝ :=
  if t ≤ 2 / 100 then 60 / 100
  else if t ≤ 5 / 100 then 45 / 100
  else if t ≤ 8 / 100 then 30 / 100
  else 0

/-- Concentration function `Ψ(H) = A_H + 0.23 A_{0.23 H}` (Section 8.2, p. 24). -/
noncomputable def psiFn {V : Type} [Fintype V] (d : V → ℝ) (H : ℝ) : ℝ :=
  totalExcess d H + (23 / 100 : ℝ) * totalExcess d ((23 / 100 : ℝ) * H)

/-- The two moving-threshold parameter families (`bank` and `small`) from Section 8.3 (p. 25). -/
inductive Sec8Family : Type
  | bank
  | small
  deriving DecidableEq

/-- Parameter `g` of a moving-threshold family (`0.23` for `bank`, `0.30` for `small`). -/
noncomputable def Sec8Family.g : Sec8Family → ℝ
  | .bank => 23 / 100
  | .small => 30 / 100

/-- Parameter `ν` of a moving-threshold family (`0.23` for `bank`, `0` for `small`). -/
noncomputable def Sec8Family.nu : Sec8Family → ℝ
  | .bank => 23 / 100
  | .small => 0

/-- Parameter `wbar` of a moving-threshold family (`0.28` for `bank`, `0.13` for `small`). -/
noncomputable def Sec8Family.wbar : Sec8Family → ℝ
  | .bank => 28 / 100
  | .small => 13 / 100

/-- Cost table data at the 12 exposure knots and 21 mesh points (Definition 5.2, p. 16). -/
structure CostTable where
  aKnot : Fin 12 → ℝ
  fKnot : KeyClass → Fin 2 → Fin 12 → Fin 21 → ℝ

/-- Linear interpolation on `[q0, q1]`. -/
noncomputable def interpSeg (q0 q1 y0 y1 q : ℝ) : ℝ :=
  ((q1 - q) / (q1 - q0)) * y0 + ((q - q0) / (q1 - q0)) * y1

/-- Linear interpolation in `v ∈ [0, 1]` between adjacent mesh points `v_k = k / 20`. -/
noncomputable def interpOnMesh (vals : Fin 21 → ℝ) (v : ℝ) : ℝ :=
  if v ≤ 0 then vals 0
  else if 1 ≤ v then vals ⟨20, by omega⟩
  else
    let k : ℕ := min 19 (Nat.floor (20 * v))
    interpSeg (meshPoint k) (meshPoint (k + 1)) (vals ⟨k, by omega⟩) (vals ⟨k + 1, by omega⟩) v

/-- Linear interpolation in `q ∈ [0, Q]` between adjacent exposure knots. -/
noncomputable def interpOnKnots (vals : Fin 12 → ℝ) (q : ℝ) : ℝ :=
  if q ≤ exposureKnots 0 then vals 0
  else if q ≤ exposureKnots 1 then interpSeg (exposureKnots 0) (exposureKnots 1) (vals 0) (vals 1) q
  else if q ≤ exposureKnots 2 then interpSeg (exposureKnots 1) (exposureKnots 2) (vals 1) (vals 2) q
  else if q ≤ exposureKnots 3 then interpSeg (exposureKnots 2) (exposureKnots 3) (vals 2) (vals 3) q
  else if q ≤ exposureKnots 4 then interpSeg (exposureKnots 3) (exposureKnots 4) (vals 3) (vals 4) q
  else if q ≤ exposureKnots 5 then interpSeg (exposureKnots 4) (exposureKnots 5) (vals 4) (vals 5) q
  else if q ≤ exposureKnots 6 then interpSeg (exposureKnots 5) (exposureKnots 6) (vals 5) (vals 6) q
  else if q ≤ exposureKnots 7 then interpSeg (exposureKnots 6) (exposureKnots 7) (vals 6) (vals 7) q
  else if q ≤ exposureKnots 8 then interpSeg (exposureKnots 7) (exposureKnots 8) (vals 7) (vals 8) q
  else if q ≤ exposureKnots 9 then interpSeg (exposureKnots 8) (exposureKnots 9) (vals 8) (vals 9) q
  else if q ≤ exposureKnots 10 then interpSeg (exposureKnots 9) (exposureKnots 10) (vals 9) (vals 10) q
  else if q ≤ exposureKnots 11 then interpSeg (exposureKnots 10) (exposureKnots 11) (vals 10) (vals 11) q
  else vals 11

/-- Interpolated phase baseline `a_q` (Definition 5.2, p. 16). -/
noncomputable def tableA (ct : CostTable) (q : ℝ) : ℝ :=
  interpOnKnots ct.aKnot q

/-- Interpolated cost entry `F_{τ, e, q}(v)`, obtained by linear interpolation first in `v` and
then in `q` (Definition 5.2, p. 16). -/
noncomputable def tableF (ct : CostTable) (τ : KeyClass) (e : Fin 2) (q v : ℝ) : ℝ :=
  interpOnKnots (fun j => interpOnMesh (ct.fKnot τ e j) v) q

/-- `(V1)`: cost table properties of Definition 5.2 (p. 16, p. 28). -/
def V1 (ct : CostTable) : Prop :=
  (∀ τ : KeyClass, ∀ e : Fin 2, tableF ct τ e 0 0 = 0) ∧
  (∀ q ∈ Set.Icc (0 : ℝ) exposureQ, 0 ≤ tableA ct q ∧ tableA ct q ≤ 1) ∧
  (∀ τ : KeyClass, ∀ e : Fin 2, ∀ q ∈ Set.Icc (0 : ℝ) exposureQ, ∀ v ∈ Set.Icc (0 : ℝ) 1,
    0 ≤ tableA ct q * v ∧ tableA ct q * v ≤ tableF ct τ e q v ∧ tableF ct τ e q v ≤ 1) ∧
  (∀ τ : KeyClass, ∀ e : Fin 2, ∀ q ∈ Set.Icc (0 : ℝ) exposureQ,
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (tableF ct τ e q) ∧
    ∀ v₁ ∈ Set.Icc (0 : ℝ) 1, ∀ v₂ ∈ Set.Icc (0 : ℝ) 1, v₁ ≤ v₂ →
      0 ≤ tableF ct τ e q v₂ - tableF ct τ e q v₁ ∧
      tableF ct τ e q v₂ - tableF ct τ e q v₁ ≤ v₂ - v₁)

/-- Local test value `T_B(b, s)` (Definition 5.4, p. 16) for a finite key-bearing vertex set `K`
with selection probabilities `prob : K → ℝ`, tested vertex `self : K`, control `Z`, exposure `q`,
statistic `X`, `π`-indexed mesh laws `ν`, benchmark `(b, s)`, relevance `σ`, and new rival `B`. -/
noncomputable def testValueTB (ct : CostTable) {K : Type} [Fintype K] [DecidableEq K]
    (prob : K → ℝ) (self : K) (Z : PermanentOrder K → ℝ → ℝ)
    (q X : ℝ) (ν : PermanentOrder K → Fin (meshN + 1) → ℝ)
    (b s : ℝ) (σ : Fin 2) (B : {B : K // B ≠ self}) : ℝ :=
  let t : ℝ := prob self
  let q' : ℝ := min exposureQ (q + (σ : ℝ) * t)
  let X' : ℝ := X + (σ : ℝ) * t * (1 - X)
  let expect : (PermanentOrder K → Fin (meshN + 1) → ℝ) → ℝ := fun g =>
    ∑ π : PermanentOrder K, (permanentOrderPMF K π).toReal *
      ∑ k : Fin (meshN + 1), ν π k * g π k
  let oldPot : ℝ :=
    (Finset.univ : Finset {A : K // A ≠ self}).sup' ⟨B, Finset.mem_univ B⟩
      (fun A => expect (fun π k =>
        tableF ct (π.keyClass self) (if π.rank A.1 < π.rank self then 1 else 0) q (meshPoint k))) -
      tableA ct q * X
  let newPot : ℝ :=
    expect (fun π k =>
      let x : ℝ := predecessorMass prob π.precedes self
      let v : ℝ := meshPoint k
      let r : ℝ := 1 - v
      let v₁ : ℝ := if x = 0 then 1 else 1 - ((x + t) * r - Z π r) / x
      let v₀ : ℝ := 1 - ((1 - x - t) * r + (1 - (σ : ℝ)) * Z π r) / (1 - x)
      let eB : Fin 2 := if π.rank B.1 < π.rank self then 1 else 0
      x * tableF ct (π.keyClass self) eB q' v₁ +
        (1 - x) * tableF ct (π.keyClass self) eB q' v₀) -
      tableA ct q' * X'
  (σ : ℝ) * (expect (fun π k => Z π (1 - meshPoint k)) - gammaConst * b) +
    (b + s) * oldPot - s * newPot

/-- Mesh test `(b, s, σ)` with allowance surplus `surplus X` (Definitions 5.4 and 5.7, eq. (23)). -/
def MeshTestWithSurplus (ct : CostTable) {K : Type} [Fintype K] [DecidableEq K]
    (prob : K → ℝ) (self : K) (Z : PermanentOrder K → ℝ → ℝ)
    (b s : ℝ) (σ : Fin 2) (surplus : ℝ → ℝ) : Prop :=
  ∀ q ∈ Set.Icc (0 : ℝ) exposureQ,
  ∀ X ∈ Set.Icc (ellBound q) (uBound q),
  ∀ ν : PermanentOrder K → Fin (meshN + 1) → ℝ,
    (∀ π k, 0 ≤ ν π k) →
    (∀ π, ∑ k : Fin (meshN + 1), ν π k = 1) →
    (∀ π, (∑ k : Fin (meshN + 1), ν π k * meshPoint k) ∈ Set.Icc X (uBound q)) →
    ∀ B : {B : K // B ≠ self},
      surplus X ≤ testValueTB ct prob self Z q X ν b s σ B

/-- Mesh test `(b, s, σ)` passing (Definition 5.7, p. 18). -/
def MeshTestPasses (ct : CostTable) {K : Type} [Fintype K] [DecidableEq K]
    (prob : K → ℝ) (self : K) (Z : PermanentOrder K → ℝ → ℝ)
    (b s : ℝ) (σ : Fin 2) : Prop :=
  MeshTestWithSurplus ct prob self Z b s σ (fun _ => 0)

/-- Embed a profile `d : V → ℝ` into `Option V` by assigning probability `0` to the phantom
(`none`). -/
def profileProb {V : Type} (d : V → ℝ) : Option V → ℝ
  | none => 0
  | some v => d v

/-- Restrict an extended permanent order on `Option V` (with `none` as the phantom vertex)
to `V` by dropping `none` while preserving relative precedence and key classes. -/
noncomputable def forgetPhantom {V : Type*} [Fintype V] [DecidableEq V]
    (π : PermanentOrder (Option V)) : PermanentOrder V :=
  let r : V → Fin (Fintype.card V) := fun v =>
    ⟨(Finset.univ.filter fun u : V => π.rank (some u) < π.rank (some v)).card, by
      have hsub : (Finset.univ.filter fun u : V => π.rank (some u) < π.rank (some v)) ⊂
          Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨v, Finset.mem_univ v, by simp⟩
      exact Finset.card_lt_card hsub⟩
  have hr_lt : ∀ {u v : V}, π.rank (some u) < π.rank (some v) → r u < r v := by
    intro u v huv
    change (Finset.univ.filter fun w : V => π.rank (some w) < π.rank (some u)).card <
      (Finset.univ.filter fun w : V => π.rank (some w) < π.rank (some v)).card
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩, by simp⟩
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, lt_trans hw.2 huv⟩
  have hr_inj : Function.Injective r := by
    intro u v huv
    by_contra hne
    have hrank_ne : π.rank (some u) ≠ π.rank (some v) := fun h =>
      hne (Option.some.inj (π.rank.injective h))
    rcases lt_or_gt_of_ne hrank_ne with hlt | hgt
    · exact (hr_lt hlt).ne huv
    · exact (hr_lt hgt).ne huv.symm
  let rk : V ≃ Fin (Fintype.card V) :=
    Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨hr_inj, by simp⟩)
  { rank := rk
    keyClass := fun v => π.keyClass (some v)
    mono := by
      intro j i hji
      have hr_j_i : r j < r i := hji
      by_contra hnot
      have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ hr_j_i
      have hrank_ne : π.rank (some j) ≠ π.rank (some i) := fun h =>
        hne (Option.some.inj (π.rank.injective h))
      rcases lt_or_gt_of_ne hrank_ne with hlt | hgt
      · exact hnot (π.mono hlt)
      · exact absurd (hr_lt hgt) (not_lt_of_ge hr_j_i.le) }

/-- Positive entries of a rival list `r`, filtering out zero entries so that zero padding does
not create extra independent zero-mass old rivals beyond the single phantom vertex (matching
`UL.Stmt.lem_7_1`, `UL.Stmt.clm_e2`, and `UL.Stmt.clm_v2`). -/
noncomputable def posRivals (r : List ℝ) : List ℝ :=
  open Classical in r.filter (fun x => decide (0 < x))

/-- Embed the positive entries of a rival list `r : List ℝ` (of total `1 - t`), the tested vertex
(`none`, weight `t`), and the single phantom (`some none`, weight `0`) into
`Option (Option (Fin (posRivals r).length))`. -/
noncomputable def rivalListProb (t : ℝ) (r : List ℝ) :
    Option (Option (Fin (posRivals r).length)) → ℝ
  | none => t
  | some none => 0
  | some (some j) => (posRivals r)[j]

/-- Single-rival list `[1 - t]` (Section 7.2, p. 21). -/
def singleRivalList (t : ℝ) : List ℝ :=
  [1 - t]

/-- Two-rival list `r⁰ = [min M (1 - t), (1 - t - M)_+]` (Section 7.2, p. 21). -/
noncomputable def rZeroList (t : ℝ) : List ℝ :=
  [min capM (1 - t), max ((1 - t) - capM) 0]

/-- `(V2)`: the three interval-test families `(E1)–(E3)` (Section 7.3, p. 21; Section 9, p. 28). -/
def V2 (ct : CostTable) : Prop :=
  -- (E1)
  (∀ t : ℝ, 0 < t → t ≤ 1 →
    let rW := singleRivalList t
    ∀ s ∈ ({0, 1 - deltaConst * t} : Set ℝ), ∀ σ : Fin 2,
      MeshTestPasses ct (rivalListProb t rW) none
        (fun π => basicControl t (predecessorMass (rivalListProb t rW) π.precedes none))
        (deltaConst * t) s σ) ∧
  MeshTestPasses ct (rivalListProb capM (singleRivalList capM)) none
    (fun π => basicControl capM
      (predecessorMass (rivalListProb capM (singleRivalList capM)) π.precedes none))
    1 0 1 ∧
  -- (E2)
  (∀ t : ℝ, 0 < t → t ≤ capM →
    let r0 := rZeroList t
    MeshTestPasses ct (rivalListProb t r0) none
      (fun π => basicControl t (predecessorMass (rivalListProb t r0) π.precedes none))
      (deltaConst * t) (1 - deltaConst * t) 0 ∧
    ∀ k : Fin 8, sec7BandClosed k t →
      let κ : ℝ := ((sec7Table k).kappa : ℝ)
      MeshTestPasses ct (rivalListProb t r0) none
        (fun π => basicControl t (predecessorMass (rivalListProb t r0) π.precedes none))
        (κ * t) (1 - κ * t) 1) ∧
  -- (E3)
  (∀ {V : Type} [Fintype V] [DecidableEq V] (d : V → ℝ),
    (∀ j, 0 ≤ d j) → (∑ j, d j = 1) → (∀ j, d j ≤ capM) →
    ∀ i : V, 0 < d i →
      ∀ k : Fin 8, sec7BandClosed k (d i) →
        let κ : ℝ := ((sec7Table k).kappa : ℝ)
        let η : ℝ := ((sec7Table k).eta : ℝ)
        MeshTestPasses ct (profileProb d) (some i)
          (fun π => smoothedControl (d i) (predecessorMass (profileProb d) π.precedes (some i)) η)
          (κ * d i) (1 - κ * d i) 0)

/-- Fixed box parameters `(h, H, H_-, l, m, U, V, α, β)` (Section 8.2, p. 23). -/
structure FixedBox where
  h : ℝ
  H : ℝ
  H_minus : ℝ
  l : ℝ
  m : ℝ
  U : ℝ
  V : ℝ
  alpha : ℝ
  beta : ℝ

/-- Validity of fixed-box parameters (Section 8.2, p. 23). -/
def FixedBox.Valid (box : FixedBox) : Prop :=
  0 < box.h ∧ box.h ≤ box.H_minus ∧ box.H_minus ≤ box.H ∧
  0 ≤ box.alpha ∧ 0 ≤ box.beta

/-- Fixed-box region membership (eq. (15), Section 8.2, p. 23). -/
def inFixedBox {V : Type} [Fintype V] (box : FixedBox) (d : V → ℝ) : Prop :=
  box.l ≤ totalExcess d box.h ∧
  totalExcess d box.h ≤ box.U ∧
  totalExcess d box.H ≤ box.V ∧
  (0 < box.beta → box.m ≤ totalExcess d box.H_minus)

/-- Fixed-box price curve `B(t)` (eq. (16), Section 8.2, p. 23). -/
noncomputable def fixedBoxPrice (box : FixedBox) (t : ℝ) : ℝ :=
  max (deltaConst * t)
    (t + box.alpha * (max (t - box.h) 0 - box.l * t) +
      box.beta * (max (t - box.H_minus) 0 - box.m * t))

/-- Prefix sum `D_k(t)` of the fixed-box worst-case rival list (eq. (17), Section 8.2, p. 23). -/
noncomputable def fixedBoxPrefixD (box : FixedBox) (t : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else min (1 - t)
    (min ((k : ℝ) * box.h + box.U - max (t - box.h) 0)
         ((k : ℝ) * box.H + box.V - max (t - box.H) 0))

/-- Fixed-box worst-case rival list of eq. (17) (Section 8.2, p. 23). -/
noncomputable def fixedBoxWorstList (box : FixedBox) (t : ℝ) : List ℝ :=
  let Kmax : ℕ := Nat.ceil (1 / box.h) + 1
  (List.range Kmax).map (fun k => fixedBoxPrefixD box t (k + 1) - fixedBoxPrefixD box t k)

/-- `(V3)`: covers of the dispersed and transition regions by fixed boxes and the bounds
`B(t) ≤ t / M` (Section 8.2, pp. 23–24; Section 9, p. 28). -/
def V3 (tailBoxes bridgeBoxes : List FixedBox) : Prop :=
  (∀ box ∈ tailBoxes ++ bridgeBoxes, FixedBox.Valid box) ∧
  (∀ {V : Type} [Fintype V] [DecidableEq V] (d : V → ℝ),
    (∀ j, 0 ≤ d j) → (∑ j, d j = 1) → (∀ j, d j ≤ capM) →
    totalExcess d (9 / 100) ≤ 145 / 1000 →
    ∃ box ∈ tailBoxes, inFixedBox box d) ∧
  (∀ {V : Type} [Fintype V] [DecidableEq V] (d : V → ℝ),
    (∀ j, 0 ≤ d j) → (∑ j, d j = 1) → (∀ j, d j ≤ capM) →
    145 / 1000 ≤ totalExcess d (9 / 100) →
    psiFn d (9 / 100) ≤ 28 / 100 →
    ∃ box ∈ bridgeBoxes, inFixedBox box d) ∧
  (∀ box ∈ tailBoxes ++ bridgeBoxes, ∀ t : ℝ,
    0 ≤ t → t ≤ min capM (min (box.h + box.U) (box.H + box.V)) →
    fixedBoxPrice box t ≤ t / capM)

/-- Denominator `(1 + ν) g n₀ + (1 - g) n₁` in eq. (20) (Section 8.3, p. 24). -/
noncomputable def famDenom (fam : Sec8Family) (n0 n1 : ℝ) : ℝ :=
  (1 + fam.nu) * fam.g * n0 + (1 - fam.g) * n1

/-- `z = (H, U)` recovered from counts `(n₀, n₁)` via eq. (20) (Section 8.3, p. 24). -/
noncomputable def famZ (fam : Sec8Family) (n0 n1 : ℝ) : ℝ × ℝ :=
  let H : ℝ := (1 + fam.nu - fam.wbar) / famDenom fam n0 n1
  (H, 1 - fam.g * H * n0)

/-- Count region: closed rectangle `[a₀, a₁] × [b₀, b₁]` with grid step `ω` and affine
functions `α(z), β(z)` of `z = (H, U)` (Sections 8.3–8.4, pp. 25–26). -/
structure CountRegion where
  a0 : ℝ
  a1 : ℝ
  b0 : ℝ
  b1 : ℝ
  ω : ℝ
  alpha : (ℝ × ℝ) →ᵃ[ℝ] ℝ
  beta : (ℝ × ℝ) →ᵃ[ℝ] ℝ

/-- Validity of a count region for family `fam`: dyadic step `ω = 2^{-m}`, grid-aligned
rectangle `[a₀, a₀ + ω] × [b₀, b₁]` (`b₁ ∈ {b₀, b₀ + ω}`, `b₀ < 2 → b₁ ≤ 2`), positive denominator,
and nonnegative `α(z), β(z)` on the rectangle (Sections 8.3–8.4, pp. 25–26). -/
def CountRegion.Valid (fam : Sec8Family) (reg : CountRegion) : Prop :=
  0 < reg.ω ∧
  (∃ m : ℕ, reg.ω = 1 / (2 : ℝ) ^ m) ∧
  (∃ ia ib : ℤ, reg.a0 = (ia : ℝ) * reg.ω ∧ reg.b0 = (ib : ℝ) * reg.ω) ∧
  reg.a1 = reg.a0 + reg.ω ∧
  (reg.b1 = reg.b0 + reg.ω ∨ reg.b1 = reg.b0) ∧
  (reg.b0 < 2 → reg.b1 ≤ 2) ∧
  ∀ n0 ∈ Set.Icc reg.a0 reg.a1, ∀ n1 ∈ Set.Icc reg.b0 reg.b1,
    0 < famDenom fam n0 n1 ∧
    0 ≤ reg.alpha (famZ fam n0 n1) ∧ 0 ≤ reg.beta (famZ fam n0 n1)

/-- Coverage of a profile `d` by count region `reg`, enforcing the `n₁ = 2` boundary convention
that rectangles starting below `n₁ = 2` require the second largest selection probability `≤ H`
(Section 8.4, p. 26). -/
def CountRegion.Covers {V : Type} (reg : CountRegion) (d : V → ℝ) (H n0 n1 : ℝ) : Prop :=
  reg.a0 ≤ n0 ∧ n0 ≤ reg.a1 ∧ reg.b0 ≤ n1 ∧ n1 ≤ reg.b1 ∧
  (reg.b0 < 2 → ∀ j₁ j₂ : V, H < d j₁ → H < d j₂ → j₁ = j₂)

/-- Case assignment on a count region respecting the `n₁ = 2` boundary convention: rectangles
starting at `n₁ = 2` use case 2, while rectangles starting below `n₁ = 2` require `secondLeH` and
use case 3 (Section 8.4, p. 26). -/
def OccurringCase (fam : Sec8Family) (reg : CountRegion) (H t : ℝ) (secondLeH : Prop) :
    RoundedCase → Prop
  | .case0 => 0 < t ∧ t ≤ fam.g * H
  | .case1 => fam.g * H < t ∧ t ≤ H
  | .case2 => H < t ∧ 2 ≤ reg.b0
  | .case3 => H < t ∧ reg.b0 < 2 ∧ secondLeH

/-- Count-region price curve `B(t)` of eq. (21) (Section 8.3, p. 25). -/
noncomputable def countRegionPrice (fam : Sec8Family) (reg : CountRegion) (H U V_ex t : ℝ) : ℝ :=
  let Lz : ℝ × ℝ := (reg.alpha (H, U), reg.beta (H, U))
  let Dtz : ℝ × ℝ := (max (t - fam.g * H) 0 - t * U, max (t - H) 0 - t * V_ex)
  max (deltaConst * t) (t + Lz.1 * Dtz.1 + Lz.2 * Dtz.2)

/-- Rounding probabilities `ρ` for the common-uniform rounding of `(y₀, y₁)` at step `ω`
(Section 8.4, pp. 25–26). -/
noncomputable def roundWeights (ω y0 y1 : ℝ) : Fin 3 → ℝ :=
  let f0 := Int.fract (y0 / ω)
  let f1 := Int.fract (y1 / ω)
  fun m => match m with
    | 0 => min f0 f1
    | 1 => |f0 - f1|
    | 2 => 1 - max f0 f1

/-- Rounding support pairs `k = (k₀, k₁)` for `(y₀, y₁)` at step `ω` (Section 8.4, pp. 25–26). -/
noncomputable def roundPairs (ω y0 y1 : ℝ) : Fin 3 → ℝ × ℝ :=
  let f0 := Int.fract (y0 / ω)
  let f1 := Int.fract (y1 / ω)
  let a0 := ((Int.floor (y0 / ω) : ℤ) : ℝ) * ω
  let a1 := ((Int.floor (y1 / ω) : ℤ) : ℝ) * ω
  fun m => match m with
    | 0 => (a0 + ω, a1 + ω)
    | 1 => (a0 + (if f1 < f0 then ω else 0), a1 + (if f0 < f1 then ω else 0))
    | 2 => (a0, a1)

/-- `ℓ₁` distance `‖r₁ - r₂‖₁` between two rival lists after padding the shorter list with zeros
(Section 8.4, p. 27). -/
noncomputable def listL1Dist (r₁ r₂ : List ℝ) : ℝ :=
  ∑ l ∈ Finset.range (max r₁.length r₂.length), |r₁.getD l 0 - r₂.getD l 0|

/-- Certificate data for the concentrated regime (`bank` and `small` count regions plus auxiliary
list prices `p_k(t)` and allowances `f_k`) (Sections 8.3–8.4, pp. 25–27). -/
structure CountCert where
  bankRegions : List CountRegion
  smallRegions : List CountRegion
  price : Sec8Family → CountRegion → RoundedCase → ℝ → ℝ × ℝ → ℝ
  allow : Sec8Family → CountRegion → RoundedCase → ℝ → ℝ × ℝ → ℝ

/-- Regions of `cert` for family `fam`. -/
def CountCert.regions (cert : CountCert) : Sec8Family → List CountRegion
  | .bank => cert.bankRegions
  | .small => cert.smallRegions

/-- `(V4)`: cover of the count plane by count regions, nonnegativity of `α, β` and auxiliary list
entries, and the price and fee inequalities (24) and (26) (Section 9, p. 28). -/
def V4 (cert : CountCert) : Prop :=
  (∀ fam : Sec8Family, ∀ reg ∈ cert.regions fam, CountRegion.Valid fam reg) ∧
  (∀ {V : Type} [Fintype V] [DecidableEq V] (d : V → ℝ) (H : ℝ),
    (∀ j, 0 ≤ d j) → (∑ j, d j = 1) → (∀ j, d j ≤ capM) →
    0 < H →
    totalExcess d H + Sec8Family.bank.nu * totalExcess d (Sec8Family.bank.g * H) =
      Sec8Family.bank.wbar →
    let U := totalExcess d (Sec8Family.bank.g * H)
    let V_ex := totalExcess d H
    let n0 := (1 - U) / (Sec8Family.bank.g * H)
    let n1 := (U - V_ex) / ((1 - Sec8Family.bank.g) * H)
    9 / 100 ≤ H → 6 ≤ n0 →
    ∃ reg ∈ cert.bankRegions, CountRegion.Covers reg d H n0 n1) ∧
  (∀ {V : Type} [Fintype V] [DecidableEq V] (d : V → ℝ) (H : ℝ),
    (∀ j, 0 ≤ d j) → (∑ j, d j = 1) → (∀ j, d j ≤ capM) →
    0 < H →
    totalExcess d H + Sec8Family.small.nu * totalExcess d (Sec8Family.small.g * H) =
      Sec8Family.small.wbar →
    let U := totalExcess d (Sec8Family.small.g * H)
    let V_ex := totalExcess d H
    let n0 := (1 - U) / (Sec8Family.small.g * H)
    let n1 := (U - V_ex) / ((1 - Sec8Family.small.g) * H)
    9 / 100 ≤ H → n0 ≤ 6 →
    ∃ reg ∈ cert.smallRegions, CountRegion.Covers reg d H n0 n1) ∧
  (∀ fam : Sec8Family, ∀ reg ∈ cert.regions fam,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (d : V → ℝ) (H : ℝ),
      (∀ j, 0 ≤ d j) → (∑ j, d j = 1) → (∀ j, d j ≤ capM) →
      0 < H →
      totalExcess d H + fam.nu * totalExcess d (fam.g * H) = fam.wbar →
      let U := totalExcess d (fam.g * H)
      let V_ex := totalExcess d H
      let n0 := (1 - U) / (fam.g * H)
      let n1 := (U - V_ex) / ((1 - fam.g) * H)
      9 / 100 ≤ H →
      CountRegion.Covers reg d H n0 n1 →
      ∀ i : V, 0 < d i →
        let t := d i
        ∀ c : RoundedCase,
          OccurringCase fam reg H t (∀ j₁ j₂ : V, H < d j₁ → H < d j₂ → j₁ = j₂) c →
          let y0 := n0 - min 1 (t / (fam.g * H))
          let y1 := n1 - min 1 (max (t - fam.g * H) 0 / (H - fam.g * H))
          let rw := roundWeights reg.ω y0 y1
          let rp := roundPairs reg.ω y0 y1
          (∀ m : Fin 3, 0 < rw m →
            let k := rp m
            let pk := cert.price fam reg c t k
            let fk := cert.allow fam reg c t k
            0 ≤ pk ∧ pk ≤ t / capM ∧ 0 ≤ fk ∧
            ∀ w ∈ roundedRList fam.g fam.nu fam.wbar c k t, 0 ≤ w) ∧
          (∀ m₁ m₂ : Fin 3, 0 < rw m₁ → 0 < rw m₂ →
            let k₁ := rp m₁
            let k₂ := rp m₂
            let z₁ := roundedZ fam.g fam.nu fam.wbar c k₁ t
            let z₂ := roundedZ fam.g fam.nu fam.wbar c k₂ t
            let D₁ := roundedD fam.g fam.nu fam.wbar c k₁ t
            let D₂ := roundedD fam.g fam.nu fam.wbar c k₂ t
            2 * t + (reg.alpha z₁ * D₂.1 + reg.beta z₁ * D₂.2) +
              (reg.alpha z₂ * D₁.1 + reg.beta z₂ * D₁.2) ≤
              cert.price fam reg c t k₁ + cert.price fam reg c t k₂) ∧
          (∀ m₁ m₂ : Fin 3, 0 < rw m₁ → 0 < rw m₂ → rp m₁ ≠ rp m₂ →
            let k₁ := rp m₁
            let k₂ := rp m₂
            let r₁ := roundedRList fam.g fam.nu fam.wbar c k₁ t
            let r₂ := roundedRList fam.g fam.nu fam.wbar c k₂ t
            let p₁ := cert.price fam reg c t k₁
            let p₂ := cert.price fam reg c t k₂
            let f₁ := cert.allow fam reg c t k₁
            let f₂ := cert.allow fam reg c t k₂
            (listL1Dist r₁ r₂ / 12) * |p₁ / t - p₂ / t| ≤
              3 * min f₁ f₂ * max (1 / 2 : ℝ) (1 - t / capM)))

/-- `(V5)`: the marked continuation test on the worst-case lists of all fixed boxes, and the
allowance inequality (23) on all auxiliary lists (Section 9, p. 28). -/
def V5 (ct : CostTable) (tailBoxes bridgeBoxes : List FixedBox) (cert : CountCert) : Prop :=
  (∀ box ∈ tailBoxes ++ bridgeBoxes, ∀ t : ℝ,
    0 < t → t ≤ min capM (min (box.h + box.U) (box.H + box.V)) →
    let rBox := fixedBoxWorstList box t
    let B := fixedBoxPrice box t
    MeshTestPasses ct (rivalListProb t rBox) none
      (fun π => smoothedControl t (predecessorMass (rivalListProb t rBox) π.precedes none)
        (smoothingEta t))
      B (1 - B) 1) ∧
  (∀ fam : Sec8Family, ∀ reg ∈ cert.regions fam,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (d : V → ℝ) (H : ℝ),
      (∀ j, 0 ≤ d j) → (∑ j, d j = 1) → (∀ j, d j ≤ capM) →
      0 < H →
      totalExcess d H + fam.nu * totalExcess d (fam.g * H) = fam.wbar →
      let U := totalExcess d (fam.g * H)
      let V_ex := totalExcess d H
      let n0 := (1 - U) / (fam.g * H)
      let n1 := (U - V_ex) / ((1 - fam.g) * H)
      9 / 100 ≤ H →
      CountRegion.Covers reg d H n0 n1 →
      ∀ i : V, 0 < d i →
        let t := d i
        ∀ c : RoundedCase,
          OccurringCase fam reg H t (∀ j₁ j₂ : V, H < d j₁ → H < d j₂ → j₁ = j₂) c →
          let y0 := n0 - min 1 (t / (fam.g * H))
          let y1 := n1 - min 1 (max (t - fam.g * H) 0 / (H - fam.g * H))
          let rw := roundWeights reg.ω y0 y1
          let rp := roundPairs reg.ω y0 y1
          ∀ m : Fin 3, 0 < rw m →
            let k := rp m
            let rk := roundedRList fam.g fam.nu fam.wbar c k t
            let pk := cert.price fam reg c t k
            let fk := cert.allow fam reg c t k
            MeshTestWithSurplus ct (rivalListProb t rk) none
              (fun π => smoothedControl t
                (predecessorMass (rivalListProb t rk) π.precedes none) (smoothingEta t))
              pk (1 - pk) 1 (fun X => fk * t * (1 - X)))

end ClmSec8Conclusion

/-- Conclusion of Section 8 (Upper offers and Proposition 6.1 modulo (V1)-(V5)) (paper p.28).
Exactly the revised statement (recorded via `ul.py revise`), as a Prop. -/
def S_clm_sec8_conclusion : Prop :=
  -- Part 1 (p.28 Conclusion, sentences 1–2, revised): on a concentrated profile covered by a count
  -- region with `p_k ∈ [0, t/M]` (Section 8.4, p. 26), Lemma 7.1(a) transfers the marked
  -- continuation test at `b = p⋆` (`p̄ ≤ p⋆ ≤ t/M`) from `r^*` to the actual rivals, interpolation
  -- with `κ t` covers every `b` between `κ t` and `p⋆`, and by (25) we obtain
  -- `t + L(z)·D(t, z) ≤ p̄ ≤ p⋆`, so the upper offer `B(t) = max (δ t) (t + L(z)·D(t, z))` of (21)
  -- satisfies `δ t ≤ B(t) ≤ max (δ t) p̄ ≤ t/M`, `B(t) ≤ p̄` whenever `δ t ≤ p̄`, and `B(t) ≤ p⋆`
  -- whenever `κ(t) t < B(t)` (since `δ = 0.49 < 0.63 ≤ κ(t)`), proving (13).
  (∀ (ct : ClmSec8Conclusion.CostTable) (fam : ClmSec8Conclusion.Sec8Family)
      (reg : ClmSec8Conclusion.CountRegion)
      {V : Type} [Fintype V] [DecidableEq V] (d : V → ℝ) (i : V) (H : ℝ)
      (c : RoundedCase) (p f : ℝ × ℝ → ℝ),
    ClmSec8Conclusion.V1 ct →
    (∀ j, 0 ≤ d j) → (∑ j, d j = 1) → (∀ j, d j ≤ ClmSec8Conclusion.capM) →
    0 < d i →
    0 < H →
    totalExcess d H + fam.nu * totalExcess d (fam.g * H) = fam.wbar →
    ClmSec8Conclusion.CountRegion.Valid fam reg →
    let t := d i
    let U := totalExcess d (fam.g * H)
    let V_ex := totalExcess d H
    let n0 := (1 - U) / (fam.g * H)
    let n1 := (U - V_ex) / ((1 - fam.g) * H)
    ClmSec8Conclusion.CountRegion.Covers reg d H n0 n1 →
    ClmSec8Conclusion.OccurringCase fam reg H t
      (∀ j₁ j₂ : V, H < d j₁ → H < d j₂ → j₁ = j₂) c →
    let y0 := n0 - min 1 (t / (fam.g * H))
    let y1 := n1 - min 1 (max (t - fam.g * H) 0 / (H - fam.g * H))
    let rw := ClmSec8Conclusion.roundWeights reg.ω y0 y1
    let rp := ClmSec8Conclusion.roundPairs reg.ω y0 y1
    (∀ m : Fin 3, 0 < rw m →
      let k := rp m
      0 ≤ p k ∧ p k ≤ t / ClmSec8Conclusion.capM ∧ 0 ≤ f k ∧
      (∀ w ∈ roundedRList fam.g fam.nu fam.wbar c k t, 0 ≤ w) ∧
      ClmSec8Conclusion.MeshTestWithSurplus ct
        (ClmSec8Conclusion.rivalListProb t (roundedRList fam.g fam.nu fam.wbar c k t)) none
        (fun π => smoothedControl t
          (predecessorMass
            (ClmSec8Conclusion.rivalListProb t (roundedRList fam.g fam.nu fam.wbar c k t))
            π.precedes none)
          (ClmSec8Conclusion.smoothingEta t))
        (p k) (1 - p k) 1 (fun X => f k * t * (1 - X))) →
    (∀ m₁ m₂ : Fin 3, 0 < rw m₁ → 0 < rw m₂ →
      let k₁ := rp m₁
      let k₂ := rp m₂
      let z₁ := roundedZ fam.g fam.nu fam.wbar c k₁ t
      let z₂ := roundedZ fam.g fam.nu fam.wbar c k₂ t
      let D₁ := roundedD fam.g fam.nu fam.wbar c k₁ t
      let D₂ := roundedD fam.g fam.nu fam.wbar c k₂ t
      2 * t + (reg.alpha z₁ * D₂.1 + reg.beta z₁ * D₂.2) +
        (reg.alpha z₂ * D₁.1 + reg.beta z₂ * D₁.2) ≤ p k₁ + p k₂) →
    (∀ m₁ m₂ : Fin 3, 0 < rw m₁ → 0 < rw m₂ → rp m₁ ≠ rp m₂ →
      let k₁ := rp m₁
      let k₂ := rp m₂
      (ClmSec8Conclusion.listL1Dist
          (roundedRList fam.g fam.nu fam.wbar c k₁ t)
          (roundedRList fam.g fam.nu fam.wbar c k₂ t) / 12) *
        |p k₁ / t - p k₂ / t| ≤
        3 * min (f k₁) (f k₂) * max (1 / 2 : ℝ) (1 - t / ClmSec8Conclusion.capM)) →
    ClmSec8Conclusion.MeshTestPasses ct
      (ClmSec8Conclusion.rivalListProb t (ClmSec8Conclusion.rZeroList t)) none
      (fun π => basicControl t
        (predecessorMass
          (ClmSec8Conclusion.rivalListProb t (ClmSec8Conclusion.rZeroList t))
          π.precedes none))
      (ClmSec8Conclusion.bridgeRatio t * t) (1 - ClmSec8Conclusion.bridgeRatio t * t) 1 →
    let lam : Fin 3 → ℝ := fun m =>
      rw m * H / roundedH fam.g fam.nu fam.wbar c (rp m) t
    let pbar := ∑ m : Fin 3, lam m * p (rp m)
    let Bt := ClmSec8Conclusion.countRegionPrice fam reg H U V_ex t
    let actZ := fun π => smoothedControl t
      (predecessorMass (ClmSec8Conclusion.profileProb d) π.precedes (some i))
      (ClmSec8Conclusion.smoothingEta t)
    ∃ pStar : ℝ,
      pbar ≤ pStar ∧ pStar ≤ t / ClmSec8Conclusion.capM ∧
      ClmSec8Conclusion.MeshTestPasses ct
        (ClmSec8Conclusion.profileProb d) (some i) actZ pStar (1 - pStar) 1 ∧
      (∀ b ∈ Set.Icc
          (min (ClmSec8Conclusion.bridgeRatio t * t) pStar)
          (max (ClmSec8Conclusion.bridgeRatio t * t) pStar),
        ClmSec8Conclusion.MeshTestPasses ct
          (ClmSec8Conclusion.profileProb d) (some i) actZ b (1 - b) 1) ∧
      t + (reg.alpha (H, U) * (max (t - fam.g * H) 0 - t * U) +
        reg.beta (H, U) * (max (t - H) 0 - t * V_ex)) ≤ pbar ∧
      Bt ≤ max (ClmSec8Conclusion.deltaConst * t) pbar ∧
      (ClmSec8Conclusion.deltaConst * t ≤ pbar → Bt ≤ pbar) ∧
      (ClmSec8Conclusion.bridgeRatio t * t < Bt → Bt ≤ pStar) ∧
      ClmSec8Conclusion.deltaConst * t ≤ Bt ∧
      Bt ≤ t / ClmSec8Conclusion.capM ∧
      (ClmSec8Conclusion.bridgeRatio t * t < Bt →
        ClmSec8Conclusion.MeshTestPasses ct
          (ClmSec8Conclusion.profileProb d) (some i) actZ Bt (1 - Bt) 1)) ∧
  -- Part 2 (p.28 Conclusion, sentence 3a): together with the fixed boxes, every profile with all
  -- probabilities at most `M` admits upper offers satisfying (13) and (14), subject to (V1)–(V5).
  (∀ (ct : ClmSec8Conclusion.CostTable) (tailBoxes bridgeBoxes : List ClmSec8Conclusion.FixedBox)
      (cert : ClmSec8Conclusion.CountCert),
    ClmSec8Conclusion.V1 ct →
    ClmSec8Conclusion.V2 ct →
    ClmSec8Conclusion.V3 tailBoxes bridgeBoxes →
    ClmSec8Conclusion.V4 cert →
    ClmSec8Conclusion.V5 ct tailBoxes bridgeBoxes cert →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (d : V → ℝ),
      (∀ j, 0 ≤ d j) → (∑ j, d j = 1) → (∀ j, d j ≤ ClmSec8Conclusion.capM) →
      ∃ B : V → ℝ,
        (∀ i : V, d i = 0 → B i = 0) ∧
        (∀ i : V, 0 < d i →
          ClmSec8Conclusion.deltaConst * d i ≤ B i ∧
          B i ≤ d i / ClmSec8Conclusion.capM ∧
          (ClmSec8Conclusion.bridgeRatio (d i) * d i < B i →
            ClmSec8Conclusion.MeshTestPasses ct (ClmSec8Conclusion.profileProb d) (some i)
              (fun π => smoothedControl (d i)
                (predecessorMass (ClmSec8Conclusion.profileProb d) π.precedes (some i))
                (ClmSec8Conclusion.smoothingEta (d i)))
              (B i) (1 - B i) 1)) ∧
        1 ≤ ∑ i : V, B i) ∧
  -- Part 3 (p.28 Conclusion, sentence 3b): completes the proof of Proposition 6.1, subject to
  -- the finite checks (V1)–(V5).
  (∀ (ct : ClmSec8Conclusion.CostTable) (tailBoxes bridgeBoxes : List ClmSec8Conclusion.FixedBox)
      (cert : ClmSec8Conclusion.CountCert),
    ClmSec8Conclusion.V1 ct →
    ClmSec8Conclusion.V2 ct →
    ClmSec8Conclusion.V3 tailBoxes bridgeBoxes →
    ClmSec8Conclusion.V4 cert →
    ClmSec8Conclusion.V5 ct tailBoxes bridgeBoxes cert →
    ∀ {L : Type} [Fintype L] [DecidableEq L] (p : Option L → ℝ),
      (∀ v, 0 ≤ p v) → (∑ v, p v = 1) →
      ∃ (d : Option L → ℝ) (Z : Option L → PermanentOrder (Option L) → ℝ → ℝ),
        (∀ v, 0 ≤ d v) ∧ (∑ v, d v = 1) ∧
        (∀ v : Option L, 0 < d v → ∀ π : PermanentOrder (Option L),
          IsControl (d v) (predecessorMass d π.precedes v) (Z v π)) ∧
        ∀ i : L,
          (d (some i) = 0 → p (some i) = 0) ∧
          (0 < d (some i) →
            ∀ s ∈ ({0, 1 - p (some i)} : Set ℝ), ∀ σ : Fin 2,
              ClmSec8Conclusion.MeshTestPasses ct
                (ClmSec8Conclusion.profileProb d) (some (some i))
                (fun π => Z (some i) (ClmSec8Conclusion.forgetPhantom π))
                (p (some i)) s σ))

end UL
