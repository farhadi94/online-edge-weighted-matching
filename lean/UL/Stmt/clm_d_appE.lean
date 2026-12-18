import Mathlib
import UL.Stmt.clm_d_main
import UL.Def.def_e_q_game
import UL.Def.def_e_grad_est
import UL.Def.def_5_7
import UL.Def.def_cost_model
set_option autoImplicit false

namespace UL

namespace ClmDAppE

open CostModel

/-- Input type of the selection oracle: `(n, [p_0, p_1, …, p_n])` with the dummy first. -/
abbrev selInTy : Ty := .prod .nat (.list .rat)

/-- Input type of the control oracle: `((n, p), (vertex index, permanent order))`, the order given
as the list of `(rank, key class)` pairs in vertex-index order. -/
abbrev ctrlInTy : Ty := .prod selInTy (.prod .nat (.list (.prod .nat .nat)))

/-- Benchmark vector as a list, dummy first. -/
def vecToList {n : ℕ} (p : Option (Fin n) → ℚ) : List ℚ :=
  p none :: List.ofFn fun i => p (some i)

/-- Read a vector from a list, dummy first (missing entries are `0`). -/
def listToVec (n : ℕ) (xs : List ℚ) : Option (Fin n) → ℚ
  | none => xs.getD 0 0
  | some i => xs.getD (i.val + 1) 0

/-- Vertex index: dummy `0`, vertex `i` is `i + 1`. -/
def vertexIndex {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some i => i.val + 1

/-- A permanent order as the list of `(rank, key class)` pairs in vertex-index order. -/
def orderToList {n : ℕ} (π : PermanentOrder (Option (Fin n))) : List (ℕ × ℕ) :=
  (none :: List.ofFn fun i : Fin n => some i).map fun v =>
    ((π.rank v).val, (π.keyClass v).val)

/-- Selection vector returned by the selection oracle at benchmark vector `p`. -/
def oracleD (selFn : selInTy.denote → List ℚ) {n : ℕ} (p : Option (Fin n) → ℚ) :
    Option (Fin n) → ℝ :=
  fun v => (listToVec n (selFn (n, vecToList p)) v : ℝ)

/-- Controls returned by the control oracle at benchmark vector `p`: rational values at the
21 mesh breakpoints, extended piecewise linearly. -/
noncomputable def oracleZ (ctrlFn : ctrlInTy.denote → List ℚ) {n : ℕ}
    (p : Option (Fin n) → ℚ) :
    Option (Fin n) → PermanentOrder (Option (Fin n)) → ℝ → ℝ :=
  fun v π r => ClmDMain.evalRationalControl
    (ClmDMain.ctrlOfList (ctrlFn ((n, vecToList p), (vertexIndex v, orderToList π)))) r

/-- Appendix D at `γ = 0.60001` for one benchmark vector `p ∈ Δ`, selection vector `d` and
controls `Z`: `d ∈ Δ`, every control with `d_v > 0` is a valid control, `d_i = 0` only if
`p_i = 0`, and for `d_i > 0` all four mesh tests `(p_i, s, σ)`, `s ∈ {0, 1 - p_i}`,
`σ ∈ {0, 1}` of Proposition 6.1 pass with `γ = 0.60001`. -/
def AppDSpec {n : ℕ} (p d : Option (Fin n) → ℝ)
    (Z : Option (Fin n) → PermanentOrder (Option (Fin n)) → ℝ → ℝ) : Prop :=
  d ∈ stdSimplex ℝ (Option (Fin n)) ∧
  (∀ (v : Option (Fin n)) (π : PermanentOrder (Option (Fin n))),
    0 < d v → IsControl (d v) (alg1PredMass d π v) (Z v π)) ∧
  ∀ i : Fin n,
    (d (some i) = 0 → p (some i) = 0) ∧
    (0 < d (some i) →
      ∀ s ∈ ({0, 1 - p (some i)} : Set ℝ), ∀ σ ∈ ({0, 1} : Set ℝ),
        meshTestPassesWithGamma appEGamma paperCostTable (some i) d (Z (some i))
          (p (some i)) s σ)

/-- The oracle specification: at every rational benchmark vector in the simplex, the oracle's
output satisfies Appendix D at `γ = 0.60001`. -/
def OracleSpec (selFn : selInTy.denote → List ℚ) (ctrlFn : ctrlInTy.denote → List ℚ) : Prop :=
  ∀ (n : ℕ) (p : Option (Fin n) → ℚ), (∀ v, 0 ≤ p v) → ∑ v, p v = 1 →
    AppDSpec (fun v => (p v : ℝ)) (oracleD selFn p) (oracleZ ctrlFn p)

/-- The selection-layer action computed by the oracle at a rational benchmark vector `y`
(the all-dummy action if the specification fails at `y`). -/
noncomputable def oracleAction (selFn : selInTy.denote → List ℚ)
    (ctrlFn : ctrlInTy.denote → List ℚ) {n : ℕ} (y : Option (Fin n) → ℚ) :
    SelectionAction n :=
  open Classical in
  if h : AppDSpec (fun v => (y v : ℝ)) (oracleD selFn y) (oracleZ ctrlFn y) then
    { d := oracleD selFn y
      d_mem_simplex := h.1
      Z := oracleZ ctrlFn y
      isControl := h.2.1 }
  else allDummyAction

end ClmDAppE

/-- Appendix D at the certified value `γ = 0.60001` (paper p.41-42, with Appendix E, p. 42:
"Throughout it, γ = 0.60001, the value for which the verifier certifies all tests"): a rational
selection vector and rational mesh controls passing all four mesh tests of Proposition 6.1 at
`γ = 0.60001` are computable, for every rational `p ∈ Δ`, by deterministic programs of the cost
language with cost polynomial in the input size. This is `S_clm_d_main` with `γ = 0.6` replaced by
`γ = 0.60001`, stated with the mesh tests of Definition 5.7 and the cost model of
`UL.Def.def_cost_model` (which may call Turing-machine-certified subroutines). -/
def S_clm_d_appE : Prop :=
  ∃ (sel : CostModel.Prog ClmDAppE.selInTy (.list .rat))
    (ctrl : CostModel.Prog ClmDAppE.ctrlInTy (.list .rat))
    (selFn : ClmDAppE.selInTy.denote → List ℚ) (ctrlFn : ClmDAppE.ctrlInTy.denote → List ℚ)
    (C k : ℕ),
    sel.Computes selFn (fun s => C * (s + 1) ^ k) ∧
    ctrl.Computes ctrlFn (fun s => C * (s + 1) ^ k) ∧
    ClmDAppE.OracleSpec selFn ctrlFn

end UL
