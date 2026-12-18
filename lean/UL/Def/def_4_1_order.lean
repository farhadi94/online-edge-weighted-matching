import Mathlib
set_option autoImplicit false

/-! Permanent order (paper p.12). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- The four key classes `τ(i) ∈ {1, 2, 3, 4}` (0-indexed as `Fin 4`: `0, 1, 2, 3`). -/
abbrev KeyClass : Type := Fin 4

/-- The cut points `0, 0.09, 0.24, 0.50, 1` defining the key class bins. -/
noncomputable def keyCutPoint : Fin 5 → ℝ
  | 0 => 0
  | 1 => 9 / 100
  | 2 => 24 / 100
  | 3 => 1 / 2
  | 4 => 1

/-- The four key-class bins `[0, 0.09)`, `[0.09, 0.24)`, `[0.24, 0.50)`, `[0.50, 1]`. -/
def keyBin : KeyClass → Set ℝ
  | 0 => Set.Ico 0 (9 / 100)
  | 1 => Set.Ico (9 / 100) (24 / 100)
  | 2 => Set.Ico (24 / 100) (1 / 2)
  | 3 => Set.Icc (1 / 2) 1

/-- Key class `τ(i)` assigned to a key `θ ∈ ℝ` by the cut points `0.09, 0.24, 0.50`.
For `θ ∈ [0, 1]`, `keyClassOfKey θ = c` iff `θ ∈ keyBin c`. -/
noncomputable def keyClassOfKey (θ : ℝ) : KeyClass :=
  if θ < 9 / 100 then 0
  else if θ < 24 / 100 then 1
  else if θ < 1 / 2 then 2
  else 3

/-- The probabilities `(0.09, 0.15, 0.26, 0.50)` of the four key classes. -/
noncomputable def keyClassProb : KeyClass → ℝ
  | 0 => 9 / 100
  | 1 => 15 / 100
  | 2 => 26 / 100
  | 3 => 1 / 2

/-- The discrete distribution of a single key class `τ(i) ∈ {1, 2, 3, 4}` with probabilities
`(0.09, 0.15, 0.26, 0.50)`. -/
noncomputable def keyClassPMF : PMF KeyClass :=
  PMF.ofFintype (fun c => ENNReal.ofReal (keyClassProb c)) (by
    rw [Fin.sum_univ_four]
    norm_num [keyClassProb, ← ENNReal.ofReal_add])

/-- The uniform probability measure on `[0, 1]` in `ℝ`. -/
noncomputable def uniformUnitMeasure : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.cond MeasureTheory.volume (Set.Icc (0 : ℝ) 1)

/-- The product measure of i.i.d. `Uniform([0, 1])` keys `θ : V → ℝ` over a finite vertex set `V`
(instantiated in the paper as `L ∪ {0}`, or `L ∪ {0, phantom}`). -/
noncomputable def keyMeasure (V : Type*) [Fintype V] : MeasureTheory.Measure (V → ℝ) :=
  MeasureTheory.Measure.pi (fun _ => uniformUnitMeasure)

/-- The precedence relation `j ≺ i` ("`j` is scanned before `i`") determined by keys `θ`. -/
def keyPrecedes {V : Type*} (θ : V → ℝ) (j i : V) : Prop :=
  θ j < θ i

/-- The key-class assignment `τ(i)` determined by keys `θ`. -/
noncomputable def keyClassOfKeys {V : Type*} (θ : V → ℝ) (i : V) : KeyClass :=
  keyClassOfKey (θ i)

/-- The finite data `π` of a permanent order on a finite vertex set `V` together with all key
classes: a scan-position bijection `rank : V ≃ Fin (Fintype.card V)` (`j ≺ i` iff
`rank j < rank i`), a key class `keyClass i` for each vertex, and compatibility requiring that
vertices scanned earlier have no larger key class (equivalently, lower classes come before higher
classes). -/
structure PermanentOrder (V : Type*) [Fintype V] where
  rank : V ≃ Fin (Fintype.card V)
  keyClass : V → KeyClass
  mono : ∀ {j i : V}, rank j < rank i → keyClass j ≤ keyClass i

/-- The precedence relation `j ≺ i` ("`j` is scanned before `i`") in `π`. -/
def PermanentOrder.precedes {V : Type*} [Fintype V] (π : PermanentOrder V) (j i : V) : Prop :=
  π.rank j < π.rank i

/-- The list of vertices in `V` in increasing scan order under `π`. -/
def PermanentOrder.scanOrder {V : Type*} [Fintype V] (π : PermanentOrder V) : List V :=
  List.ofFn π.rank.symm

/-- Equivalence between `PermanentOrder V` and the corresponding subtype of pairs `(rank, τ)`. -/
def PermanentOrder.equivSubtype (V : Type*) [Fintype V] :
    PermanentOrder V ≃
      { p : (V ≃ Fin (Fintype.card V)) × (V → KeyClass) //
        ∀ j i : V, p.1 j < p.1 i → p.2 j ≤ p.2 i } where
  toFun π := ⟨(π.rank, π.keyClass), fun _ _ h => π.mono h⟩
  invFun p := ⟨p.1.1, p.1.2, fun h => p.2 _ _ h⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (V : Type*) [Fintype V] [DecidableEq V] : DecidableEq (PermanentOrder V) :=
  fun a b => decidable_of_iff
    (PermanentOrder.equivSubtype V a = PermanentOrder.equivSubtype V b)
    (PermanentOrder.equivSubtype V).injective.eq_iff

instance (V : Type*) [Fintype V] [DecidableEq V] : Fintype (PermanentOrder V) :=
  Fintype.ofEquiv _ (PermanentOrder.equivSubtype V).symm

instance (V : Type*) [Fintype V] : Finite (PermanentOrder V) :=
  letI := Classical.decEq V
  Finite.of_equiv _ (PermanentOrder.equivSubtype V).symm

instance (V : Type*) [Fintype V] : Nonempty (PermanentOrder V) :=
  ⟨⟨Fintype.equivFin V, fun _ => 0, fun _ => le_rfl⟩⟩

instance (V : Type*) [Fintype V] : MeasurableSpace (PermanentOrder V) := ⊤

instance (V : Type*) [Fintype V] : DiscreteMeasurableSpace (PermanentOrder V) := inferInstance

/-- Predicate expressing that key vector `θ` realizes the permanent order and key classes `π`. -/
def HasPermanentOrder {V : Type*} [Fintype V] (θ : V → ℝ) (π : PermanentOrder V) : Prop :=
  (∀ j i : V, π.precedes j i ↔ keyPrecedes θ j i) ∧
    (∀ i : V, π.keyClass i = keyClassOfKeys θ i)

/-- The `PermanentOrder V` induced by a key vector `θ : V → ℝ` (breaking probability-zero ties
using a fixed arbitrary enumeration of `V`; satisfies `HasPermanentOrder θ` whenever `θ` is
injective). -/
noncomputable def permanentOrderOfKeys {V : Type*} [Fintype V] (θ : V → ℝ) : PermanentOrder V :=
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : V → Lex (ℝ × Fin (Fintype.card V)) := fun v => toLex (θ v, e₀ v)
  let h_inj : Function.Injective f := fun a b hab => by
    have h1 : (θ a, e₀ a) = (θ b, e₀ b) := ofLex.injective hab
    exact e₀.injective (Prod.ext_iff.mp h1).2
  letI : LinearOrder V := LinearOrder.lift' f h_inj
  let iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
  let rk : V ≃ Fin (Fintype.card V) := iso.toEquiv.symm
  { rank := rk
    keyClass := keyClassOfKeys θ
    mono := by
      intro j i hji
      have hjile : j ≤ i := by
        simpa [rk] using iso.monotone hji.le
      have hθ : θ j ≤ θ i := by
        change f j ≤ f i at hjile
        rcases (Prod.Lex.le_iff.mp hjile) with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.le
      dsimp [keyClassOfKeys, keyClassOfKey]
      split_ifs <;> first | decide | linarith }

/-- Independent draw of key classes `τ : V → KeyClass` from `keyClassPMF`. -/
noncomputable def classAssignmentPMF (V : Type*) [Fintype V] : PMF (V → KeyClass) :=
  letI := Classical.decEq V
  PMF.ofFintype (fun τ : V → KeyClass => ∏ i : V, keyClassPMF (τ i)) (by
    rw [← Fintype.prod_sum (fun (_ : V) (c : KeyClass) => keyClassPMF c)]
    refine Fintype.prod_eq_one _ fun _ => ?_
    simpa [tsum_fintype] using keyClassPMF.tsum_coe)

/-- Uniform independent orderings of the vertices within each key class for a fixed `τ`. -/
noncomputable def withinClassOrderPMF {V : Type*} [Fintype V] (τ : V → KeyClass) :
    PMF ((c : KeyClass) → {i : V // τ i = c} ≃ Fin (Fintype.card {i : V // τ i = c})) :=
  letI := Classical.decEq V
  letI : Nonempty ((c : KeyClass) → {i : V // τ i = c} ≃ Fin (Fintype.card {i : V // τ i = c})) :=
    ⟨fun c => Fintype.equivFin {i : V // τ i = c}⟩
  PMF.uniformOfFintype _

/-- Combines a key-class assignment `τ` and per-class orderings `σ` (class 0 before 1 before 2
before 3) into a `PermanentOrder V`. -/
def orderOfClassRank {V : Type*} [Fintype V] (τ : V → KeyClass)
    (σ : (c : KeyClass) → {i : V // τ i = c} ≃ Fin (Fintype.card {i : V // τ i = c})) :
    PermanentOrder V :=
  let n : KeyClass → ℕ := fun c => Fintype.card {i : V // τ i = c}
  let hsum : (∑ c : KeyClass, n c) = Fintype.card V := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv τ)
  let rk : V ≃ Fin (Fintype.card V) :=
    (Equiv.sigmaFiberEquiv τ).symm.trans
      ((Equiv.sigmaCongrRight σ).trans (finSigmaFinEquiv.trans (finCongr hsum)))
  { rank := rk
    keyClass := τ
    mono := by
      intro j i hji
      by_contra hlt
      have hij_cls : τ i < τ j := lt_of_not_ge hlt
      have key : ∀ (c1 c2 : Fin 4) (k1 : Fin (n c1)) (k2 : Fin (n c2)),
          c1 < c2 → (finSigmaFinEquiv ⟨c1, k1⟩ : ℕ) < finSigmaFinEquiv ⟨c2, k2⟩ := by
        intro c1 c2 k1 k2 h12
        have hk1 : (k1 : ℕ) < n c1 := k1.isLt
        fin_cases c1 <;> fin_cases c2 <;>
          simp_all [finSigmaFinEquiv_apply, Fin.sum_univ_zero, Fin.sum_univ_one,
            Fin.sum_univ_two, Fin.sum_univ_three] <;>
          omega
      have hlt_val : (rk i).val < (rk j).val :=
        key (τ i) (τ j) (σ (τ i) ⟨i, rfl⟩) (σ (τ j) ⟨j, rfl⟩) hij_cls
      exact absurd hji (not_lt_of_ge hlt_val.le) }

/-- The equivalent discrete distribution on `PermanentOrder V`: draw independent key classes
`τ(i)` from `keyClassPMF`, then order vertices uniformly at random within each class. -/
noncomputable def permanentOrderPMF (V : Type*) [Fintype V] : PMF (PermanentOrder V) :=
  (classAssignmentPMF V).bind fun τ => (withinClassOrderPMF τ).map (orderOfClassRank τ)

end UL
