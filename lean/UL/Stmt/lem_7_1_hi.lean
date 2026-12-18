import Mathlib
import UL.Def.def_e_q_game
import UL.Def.def_4_1
import UL.Def.def_5_2
import UL.Def.def_5_4
import UL.Def.def_5_7
import UL.Def.def_rival_list
import UL.Def.def_t2_majorization
set_option autoImplicit false

namespace UL

/-- Lemma 7.1 at `γ = appEGamma = 0.60001` (Appendix E works at `0.60001`, the value
for which the paper's verifier certifies all tests). This is `S_lem_7_1` with every mesh test taken at
`appEGamma` instead of `targetGamma = 0.6`. -/
def S_lem_7_1_hi : Prop :=
  ∀ (T : CostTable), T.Valid →
  ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (hd : d ∈ stdSimplex ℝ V)
    (i : V) (hi : 0 < d i)
    (rStar : List ℝ),
    IsRivalList (1 - d i) (rStar : Multiset ℝ) →
    (∀ {m : ℕ} (a : Fin m → ℝ), (List.ofFn a : Multiset ℝ) = rivalList d i →
      Majorizes (fun k : Fin rStar.length => rStar[k]) a) →
    let rStarPos : List ℝ := open Classical in rStar.filter (fun x => decide (0 < x))
    let dStar : Option (Fin rStarPos.length) → ℝ := fun
      | none => d i
      | some k => rStarPos[k]
    let iStar : Option (Fin rStarPos.length) := none
    (∀ (η : ℝ), ValidSmoothingParam (d i) η →
      ∀ (b s : ℝ), ValidBenchmarkCoeffs b s →
        meshTestPassesWithGamma appEGamma T iStar dStar
          (fun πStar => smoothedControl (d i) (predecessorMass dStar πStar.precedes iStar) η)
          b s 1 →
        meshTestPassesWithGamma appEGamma T i d
          (fun π => smoothedControl (d i) (predecessorMass d π.precedes i) η)
          b s 1) ∧
    (∀ (tests : Set (ℝ × ℝ × ℝ)),
      (∀ p ∈ tests, ValidBenchmarkCoeffs p.1 p.2.1 ∧ IsRelevanceBit p.2.2) →
      ∀ (ZStar : PermanentOrder (Option (Fin rStarPos.length)) → ℝ → ℝ),
        (∀ πStar : PermanentOrder (Option (Fin rStarPos.length)),
          IsControl (d i) (predecessorMass dStar πStar.precedes iStar) (ZStar πStar)) →
        (∀ p ∈ tests, meshTestPassesWithGamma appEGamma T iStar dStar ZStar p.1 p.2.1 p.2.2) →
        ∃ (w : PermanentOrder V → PermanentOrder (Option (Fin rStarPos.length)) → ℝ),
          (∀ π πStar, 0 ≤ w π πStar) ∧
          (∀ π, ∑ πStar : PermanentOrder (Option (Fin rStarPos.length)), w π πStar = 1) ∧
          let Z : PermanentOrder V → ℝ → ℝ := fun π r =>
            ∑ πStar : PermanentOrder (Option (Fin rStarPos.length)), w π πStar * ZStar πStar r
          (∀ π : PermanentOrder V,
            IsControl (d i) (predecessorMass d π.precedes i) (Z π)) ∧
          (∀ p ∈ tests, meshTestPassesWithGamma appEGamma T i d Z p.1 p.2.1 p.2.2))

end UL
