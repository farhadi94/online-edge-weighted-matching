import Mathlib
import UL.Def.alg_1
set_option autoImplicit false

/-! Section 5.2 (paper p.16). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

open MeasureTheory

/-- The vertex set `V` extended by one additional phantom vertex (Section 5.2, p. 16).
When `V = Option (Fin n)` represents `L ∪ {0}`, `WithPhantom V` represents
`L ∪ {0, phantom}`. -/
inductive WithPhantom (V : Type*) where
  | base (v : V) : WithPhantom V
  | phantom : WithPhantom V

/-- Equivalence between `WithPhantom V` and `Option V`, sending `base v` to `some v` and
`phantom` to `none`. -/
def WithPhantom.equivOption (V : Type*) : WithPhantom V ≃ Option V where
  toFun
    | .base v => some v
    | .phantom => none
  invFun
    | some v => .base v
    | none => .phantom
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance (V : Type*) [DecidableEq V] : DecidableEq (WithPhantom V) :=
  fun a b => decidable_of_iff
    (WithPhantom.equivOption V a = WithPhantom.equivOption V b)
    (WithPhantom.equivOption V).injective.eq_iff

instance (V : Type*) [Fintype V] : Fintype (WithPhantom V) :=
  Fintype.ofEquiv (Option V) (WithPhantom.equivOption V).symm

instance (V : Type*) [Finite V] : Finite (WithPhantom V) :=
  Finite.of_equiv (Option V) (WithPhantom.equivOption V).symm

instance (V : Type*) : Nonempty (WithPhantom V) :=
  ⟨.phantom⟩

instance (V : Type*) : MeasurableSpace (WithPhantom V) := ⊤

instance (V : Type*) : DiscreteMeasurableSpace (WithPhantom V) := inferInstance

/-- Offline vertex set `L ∪ {0, phantom}` for `L = Fin n`: `base (some i)` is offline vertex
`i ∈ L`, `base none` is the dummy `0`, and `phantom` is the non-competing phantom vertex
(Section 5.2, p. 16). -/
abbrev OfflineWithPhantom (n : ℕ) : Type :=
  WithPhantom (Option (Fin n))

/-- The finite set `(V ∪ {phantom}) \ {i}` of rivals `B ≠ i` for a fixed vertex `i : V`
(Section 5.2, p. 16). When `V = Option (Fin n)`, this is `(L ∪ {0, phantom}) \ {i}`, which
always contains `.phantom` and is therefore nonempty. -/
def rivalsOf {V : Type*} [Fintype V] [DecidableEq V] (i : V) : Finset (WithPhantom V) :=
  Finset.univ.erase (.base i)

/-- Predicate expressing that `B : WithPhantom V` is a rival of `i : V` (`B ≠ i`). -/
def IsRivalOf {V : Type*} (i : V) (B : WithPhantom V) : Prop :=
  B ≠ .base i

/-- The rival bit `I_B = 1[B ≺ i]` as a `Fin 2` index (`1` when `prec B i` holds and `0`
otherwise), matching the rival-bit index `e : Fin 2` of `CostTable` in Definition 5.2 (p. 16). -/
noncomputable def rivalIndicator {W : Type*} (prec : W → W → Prop) (B i : W) : Fin 2 :=
  open Classical in
  if prec B i then 1 else 0

/-- Extend a key assignment `θ : V → ℝ` to `WithPhantom V` by adjoining the phantom key
`θ_ph : ℝ` (Section 5.2, p. 16). -/
def extendKeysWithPhantom {V : Type*} (θ : V → ℝ) (θ_ph : ℝ) : WithPhantom V → ℝ
  | .base v => θ v
  | .phantom => θ_ph

/-- Extend a selection-probability vector `d : V → ℝ` to `WithPhantom V` by assigning the
phantom vertex selection probability `d_ph = 0` so it never enters or competes in Algorithm 1
(Section 5.2, p. 16). -/
def extendSelectionWithPhantom {V : Type*} (d : V → ℝ) : WithPhantom V → ℝ
  | .base v => d v
  | .phantom => 0

/-- Extend arrival weights from `L ∪ {0}` (`Option (Fin n)`) to `L ∪ {0, phantom}` by
assigning weight `0` to the phantom vertex on every arrival (Section 5.2, p. 16). -/
def vertexWeightWithPhantom {n : ℕ} (a : Arrival n) : WithPhantom (Option (Fin n)) → ℝ
  | .base i => vertexWeight a i
  | .phantom => 0

/-- Extend current vertex values `R : V → ℝ` to `WithPhantom V` with `R_ph = 0` (the phantom
never enters or receives weight in Algorithm 1). -/
def extendValuesWithPhantom {V : Type*} (R : V → ℝ) : WithPhantom V → ℝ
  | .base v => R v
  | .phantom => 0

/-- Predicate expressing that `π_ext : PermanentOrder (WithPhantom V)` extends
`π : PermanentOrder V` by adjoining the phantom's position and class while preserving the relative
precedence order and key classes of all vertices in `V` (Section 5.2, p. 16). -/
def ExtendsPermanentOrder {V : Type*} [Fintype V]
    (π : PermanentOrder V) (π_ext : PermanentOrder (WithPhantom V)) : Prop :=
  (∀ j i : V, π_ext.precedes (.base j) (.base i) ↔ π.precedes j i) ∧
    (∀ i : V, π_ext.keyClass (.base i) = π.keyClass i)

/-- The extended permanent order and key classes on `WithPhantom V` induced by base keys
`θ : V → ℝ` together with the phantom key `θ_ph : ℝ`; its key class at `.phantom` is
`keyClassOfKey θ_ph` for the cut points `0, 0.09, 0.24, 0.50, 1` (Section 5.2, p. 16). -/
noncomputable def extendedPermanentOrder {V : Type*} [Fintype V]
    (θ : V → ℝ) (θ_ph : ℝ) : PermanentOrder (WithPhantom V) :=
  permanentOrderOfKeys (extendKeysWithPhantom θ θ_ph)

/-- Precedence `B ≺ i` relative to base permanent order `π : PermanentOrder V`, base keys
`θ : V → ℝ`, and phantom key `θ_ph : ℝ`: vertices `B = base j` use `π.precedes j i`, while the
phantom precedes `i` iff `θ_ph < θ i` (Section 5.2, p. 16). -/
def rivalPrecedes {V : Type*} [Fintype V] (π : PermanentOrder V) (θ : V → ℝ)
    (θ_ph : ℝ) (B : WithPhantom V) (i : V) : Prop :=
  match B with
  | .base j => π.precedes j i
  | .phantom => θ_ph < θ i

/-- Product measure `(keyMeasure V).prod uniformUnitMeasure` on `(V → ℝ) × ℝ`, drawing i.i.d.
`Uniform([0, 1])` keys for `V` together with an independent `Uniform([0, 1])` key `θ_ph` for
the phantom vertex (Section 5.2, p. 16). -/
noncomputable def keyMeasureWithPhantom (V : Type*) [Fintype V] :
    Measure ((V → ℝ) × ℝ) :=
  (keyMeasure V).prod uniformUnitMeasure

/-- Probability space `(st.Ω × ℝ, st.μ.prod uniformUnitMeasure)` adjoining an independent
`Uniform([0, 1])` phantom key `θ_ph` to a selection-layer state `st : SelectionState n`;
selection-layer records `st.record ω i` and values `st.value ω i` depend only on `ω : st.Ω`
and are independent of `θ_ph` (Section 5.2, p. 16). -/
noncomputable def SelectionState.withPhantomMeasure {n : ℕ} (st : SelectionState n) :
    @Measure (st.Ω × ℝ) (@Prod.instMeasurableSpace _ _ st.instMeasurableSpace _) :=
  letI := st.instMeasurableSpace
  st.μ.prod uniformUnitMeasure

/-- Rival bit `I_B = 1[B ≺ i] ∈ Fin 2` in a selection-layer state `st : SelectionState n`
extended by phantom key `θ_ph`, evaluated at sample `(ω, θ_ph) : st.Ω × ℝ`
(Section 5.2, p. 16). -/
noncomputable def SelectionState.rivalIndicator {n : ℕ} (st : SelectionState n)
    (i : Option (Fin n)) (B : WithPhantom (Option (Fin n))) (p : st.Ω × ℝ) : Fin 2 :=
  open Classical in
  if rivalPrecedes (st.order p.1) (st.keys p.1) p.2 B i then 1 else 0

end UL
