import UL.Stmt.clm_e3
import UL.Proof.clm_e3.Prob
import UL.Proof.clm_e3.Soundness
import UL.Proof.clm_e3.BandCover
set_option autoImplicit false

namespace UL

open UL.Proof_clm_e3

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_e3 : S_clm_e3 := by
  intro V _ _ d hd hdM i hi
  dsimp only
  have hdM' : ∀ j : V, d j ≤ (66 : ℝ) / 100 := fun j => sec7M_eq ▸ hdM j
  have hclosed := sec7BandOf_closed hi.le (hdM i)
  obtain ⟨kNum, etaNum, wNum, alR, beR, t0n, t0d, t1n, t1d, sc, hκ, hη, ht0, ht1, hsc⟩ :=
    seg_of_band (sec7BandOf (d i)) hclosed
  have hκ_eq : sec7Kappa (d i) = (kNum : ℝ) / 1000 := hκ
  have hη_eq : sec7Eta (d i) = (etaNum : ℝ) / 1000 := hη
  simp only [sec7Control, hκ_eq, hη_eq]
  refine meshTestPasses_of_minorant paperCostTable_valid d hd hdM' i hi
    ((kNum : ℝ) / 1000) ((etaNum : ℝ) / 1000) (by positivity) (by positivity) ?_
  intro q hq μ hμ0 hμ1
  exact checkSeg_sound hsc hi ht0 ht1 hq hμ0 hμ1

end UL
