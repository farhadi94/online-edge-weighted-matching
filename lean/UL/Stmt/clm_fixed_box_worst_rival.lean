import Mathlib
import UL.Def.def_4_1
import UL.Def.def_5_2
import UL.Def.def_5_7
import UL.Def.def_fixed_box
import UL.Def.def_fixed_box_worst_rival
import UL.Def.def_rival_list
import UL.Def.def_sec7_constants
import UL.Def.def_special_lists
import UL.Def.def_t2_majorization
set_option autoImplicit false

namespace UL

/-- Fixed-box worst-case rival list majorization (paper p.23). Exactly the paper's statement, as a Prop.
Zero entries of `rBox` and `rZeroList (1 - t)` are filtered out before forming `dBox` and `d0` so
that zero-padding does not create extra independent zero-mass old rivals beyond the active rivals
and the single phantom vertex (matching `UL.Stmt.lem_7_1` and `UL.Stmt.clm_e2`). -/
def S_clm_fixed_box_worst_rival : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (box : FixedBox) (hbox : box.Valid) (hh : 0 < box.h)
    (d : ι → ℝ) (hd : d ∈ box.region ι)
    (i : ι) (hi : 0 < d i),
    let t : ℝ := d i
    let D : ℕ → ℝ := box.worstRivalPrefix t
    let rBox : List ℝ := box.worstRivalList t
    D 0 = 0 ∧
    0 ≤ min (1 - t) (min (box.U - max (t - box.h) 0) (box.V - max (t - box.H) 0)) ∧
    Monotone D ∧
    (∀ k : ℕ, D (k + 2) - D (k + 1) ≤ D (k + 1) - D k) ∧
    (∀ k : ℕ, 0 ≤ box.worstRivalEntry t k) ∧
    Antitone (fun k : ℕ => box.worstRivalEntry t (k + 1)) ∧
    (∀ k : ℕ, box.worstRivalLength ≤ k → D k = 1 - t) ∧
    (∀ k : ℕ, box.worstRivalLength < k → box.worstRivalEntry t k = 0) ∧
    (∀ x ∈ rBox, 0 ≤ x) ∧
    rBox.Pairwise (· ≥ ·) ∧
    rBox.sum = 1 - t ∧
    (∀ {m : ℕ} (e : Fin m ≃ {j : ι // j ≠ i}),
      Majorizes (fun idx : Fin rBox.length => rBox[idx]) (fun j : Fin m => d (e j).1)) ∧
    ∀ (T : CostTable), T.Valid →
      let rBoxPos : List ℝ := open Classical in rBox.filter (fun x => decide (0 < x))
      let dBox : Option (Fin rBoxPos.length) → ℝ := fun
        | none => t
        | some idx => rBoxPos[idx]
      (∀ b : ℝ, box.priceCurve t ≤ b → b ≤ 1 →
        meshTestPasses T (none : Option (Fin rBoxPos.length)) dBox
          (fun π => sec7Control t (predecessorMass dBox π.precedes none))
          b (1 - b) 1 →
        meshTestPasses T i d
          (fun π => sec7Control t (predecessorMass d π.precedes i))
          b (1 - b) 1) ∧
      (let r0 : List ℝ := rZeroList (1 - t)
       let r0Pos : List ℝ := open Classical in r0.filter (fun x => decide (0 < x))
       let d0 : Option (Fin r0Pos.length) → ℝ := fun
         | none => t
         | some idx => r0Pos[idx]
       meshTestPasses T (none : Option (Fin r0Pos.length)) d0
         (fun π => basicControl t (predecessorMass d0 π.precedes none))
         (sec7Kappa t * t) (1 - sec7Kappa t * t) 1 →
       sec7Kappa t * t ≤ box.priceCurve t →
       ∀ b : ℝ, box.priceCurve t ≤ b → b ≤ 1 →
         meshTestPasses T (none : Option (Fin rBoxPos.length)) dBox
           (fun π => sec7Control t (predecessorMass dBox π.precedes none))
           b (1 - b) 1 →
         ∀ bMid ∈ Set.Icc (sec7Kappa t * t) b,
           meshTestPasses T i d
             (fun π => sec7Control t (predecessorMass d π.precedes i))
             bMid (1 - bMid) 1)

end UL
