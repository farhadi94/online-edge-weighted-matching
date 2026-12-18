import Mathlib
import UL.Def.def_4_1
import UL.Def.alg_1
import UL.Def.def_5_2
import UL.Def.def_5_4
import UL.Def.def_5_7
import UL.Def.def_sec7_constants
import UL.Def.def_special_lists
set_option autoImplicit false

namespace UL

namespace ClmV2

/-- Positive entries of a rival list `r`, matching the zero-stripping in `S_lem_7_1` so that
trailing zeros in `r^0` (on `t ∈ [1 - M, M]`) and `[W]` (at `t = 1`) do not create extra
independent zero-mass old rivals alongside `phantom` (Section 7.2–7.3, p. 21). -/
noncomputable def posRivals (r : List ℝ) : List ℝ :=
  open Classical in r.filter (fun x => decide (0 < x))

/-- Selection vector on `Option (Fin (posRivals r).length)` assigning `t` to the tested vertex
`none` and `(posRivals r)[j]` to each positive listed rival `some j` (Section 7.2–7.3, p. 21). -/
noncomputable def listProfile (t : ℝ) (r : List ℝ) : Option (Fin (posRivals r).length) → ℝ
  | none => t
  | some j => (posRivals r)[j]

end ClmV2

/-- (V2) (paper p.28): the interval tests (E1)–(E3) (Section 7.3, p. 21) for the concrete cost
table `paperCostTable` (`posterior-opponent.txt`, Definition 5.2) at `γ = targetGamma = 0.6`
(Definitions 5.4 and 5.7), checking both endpoints of each Section 7.1 range (`sec7BandClosed`).
Exactly the paper's statement, as a Prop. -/
def S_clm_v2 : Prop :=
  -- (E1): On the single-rival list `[W]` (`W = 1 - t`), the basic control `Z_0` passes all mesh
  -- tests at `b = δ * t` (`s ∈ [0, 1 - δ * t]`, `σ ∈ {0, 1}`) for every `t ∈ (0, 1]`, and the
  -- marked terminal test also passes at `t = M`, `b = 1` (`s = 0`, `σ = 1`).
  ((∀ t : ℝ, 0 < t → t ≤ 1 →
      let dW := ClmV2.listProfile t (singleRivalList (1 - t))
      ∀ s ∈ Set.Icc (0 : ℝ) (1 - sec7Delta * t),
        ∀ σ : ℝ, IsRelevanceBit σ →
          meshTestPasses paperCostTable none dW
            (fun π => basicControl t (alg1PredMass dW π none))
            (sec7Delta * t) s σ) ∧
    (let dM := ClmV2.listProfile sec7M (singleRivalList (1 - sec7M))
     meshTestPasses paperCostTable none dM
       (fun π => basicControl sec7M (alg1PredMass dM π none))
       1 0 1)) ∧
  -- (E2): For `t ∈ (0, M]`, on `r^0 = [min(M, W), (W - M)_+]` (`W = 1 - t`), the basic control
  -- `Z_0` passes the unmarked continuation test at `b = δ * t` and the marked continuation test
  -- at `b = κ * t` (for every closed Section 7.1 range `[lo, hi]` containing `t`).
  (∀ t : ℝ, 0 < t → t ≤ sec7M →
    let dZero := ClmV2.listProfile t (rZeroList (1 - t))
    meshTestPasses paperCostTable none dZero
      (fun π => basicControl t (alg1PredMass dZero π none))
      (sec7Delta * t) (1 - sec7Delta * t) 0 ∧
    (∀ k : Fin 8, sec7BandClosed k t →
      let κ : ℝ := ((sec7Table k).kappa : ℝ)
      meshTestPasses paperCostTable none dZero
        (fun π => basicControl t (alg1PredMass dZero π none))
        (κ * t) (1 - κ * t) 1)) ∧
  -- (E3): If all selection probabilities are at most `M`, then `Z_η` (with `κ, η` from
  -- Section 7.1) passes the unmarked continuation test at `b = κ * t` on the actual rival list
  -- (for every closed Section 7.1 range `[lo, hi]` containing `t = d i`).
  (∀ {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℝ),
    d ∈ stdSimplex ℝ V →
    (∀ j : V, d j ≤ sec7M) →
    ∀ i : V, 0 < d i →
      ∀ k : Fin 8, sec7BandClosed k (d i) →
        let κ : ℝ := ((sec7Table k).kappa : ℝ)
        let η : ℝ := ((sec7Table k).eta : ℝ)
        meshTestPasses paperCostTable i d
          (fun π => smoothedControl (d i) (alg1PredMass d π i) η)
          (κ * d i) (1 - κ * d i) 0)

end UL
