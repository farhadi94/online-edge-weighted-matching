import UL.Proof.clm_e1.CertAll
import UL.Proof.clm_e1.FastSound
import UL.Proof.clm_e1.Surplus
set_option autoImplicit false
set_option maxRecDepth 8192

/-! Certificates for the marked part of (E1) at `γ = 0.60001` (`g = 10⁴`, `γ = 3/5 + g / 10⁹`):
the edges certified at `0.6` are reused, and only the covering check is repeated with the lowered
supporting lines. -/

namespace UL.Proof_clm_e1

theorem checkTermHi_ok : checkTermHi 10000 termBetas = true := by decide +kernel

theorem mk0_0_hi : checkTSegChain 0 (Mk0_0.sums.map (lowerEdge 10000 false)) 0 Mk0_0.segs = true := by
  decide +kernel
theorem mk0_1_hi : checkTSegChain 1 (Mk0_1.sums.map (lowerEdge 10000 false)) 0 Mk0_1.segs = true := by
  decide +kernel
theorem mk0_2_hi : checkTSegChain 2 (Mk0_2.sums.map (lowerEdge 10000 false)) 0 Mk0_2.segs = true := by
  decide +kernel
theorem mk0_3_hi : checkTSegChain 3 (Mk0_3.sums.map (lowerEdge 10000 false)) 0 Mk0_3.segs = true := by
  decide +kernel
theorem mk0_4_hi : checkTSegChain 4 (Mk0_4.sums.map (lowerEdge 10000 false)) 0 Mk0_4.segs = true := by
  decide +kernel
theorem mk0_5_hi : checkTSegChain 5 (Mk0_5.sums.map (lowerEdge 10000 false)) 0 Mk0_5.segs = true := by
  decide +kernel
theorem mk0_6_hi : checkTSegChain 6 (Mk0_6.sums.map (lowerEdge 10000 false)) 0 Mk0_6.segs = true := by
  decide +kernel
theorem mk0_7_hi : checkTSegChain 7 (Mk0_7.sums.map (lowerEdge 10000 false)) 0 Mk0_7.segs = true := by
  decide +kernel
theorem mk0_8_hi : checkTSegChain 8 (Mk0_8.sums.map (lowerEdge 10000 false)) 0 Mk0_8.segs = true := by
  decide +kernel
theorem mk0_9_hi : checkTSegChain 9 (Mk0_9.sums.map (lowerEdge 10000 false)) 0 Mk0_9.segs = true := by
  decide +kernel
theorem mk0_10_hi : checkTSegChain 10 (Mk0_10.sums.map (lowerEdge 10000 false)) 0 Mk0_10.segs = true := by
  decide +kernel

theorem all_mk0_hi : ∀ j : Fin 11, ∃ sums segs,
    AllEdgeValid (gammaOf 10000) false sums ∧ checkTSegChain j.val sums 0 segs = true := by
  intro ⟨j, hj⟩
  match j with
  | 0 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk0_0.sums_ok)), mk0_0_hi⟩
  | 1 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk0_1.sums_ok)), mk0_1_hi⟩
  | 2 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk0_2.sums_ok)), mk0_2_hi⟩
  | 3 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk0_3.sums_ok)), mk0_3_hi⟩
  | 4 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk0_4.sums_ok)), mk0_4_hi⟩
  | 5 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk0_5.sums_ok)), mk0_5_hi⟩
  | 6 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk0_6.sums_ok)), mk0_6_hi⟩
  | 7 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk0_7.sums_ok)), mk0_7_hi⟩
  | 8 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk0_8.sums_ok)), mk0_8_hi⟩
  | 9 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk0_9.sums_ok)), mk0_9_hi⟩
  | 10 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk0_10.sums_ok)), mk0_10_hi⟩
  | _ + 11 => omega

theorem mk1_0_hi : checkTSegChain 0 (Mk1_0.sums.map (lowerEdge 10000 true)) 0 Mk1_0.segs = true := by
  decide +kernel
theorem mk1_1_hi : checkTSegChain 1 (Mk1_1.sums.map (lowerEdge 10000 true)) 0 Mk1_1.segs = true := by
  decide +kernel
theorem mk1_2_hi : checkTSegChain 2 (Mk1_2.sums.map (lowerEdge 10000 true)) 0 Mk1_2.segs = true := by
  decide +kernel
theorem mk1_3_hi : checkTSegChain 3 (Mk1_3.sums.map (lowerEdge 10000 true)) 0 Mk1_3.segs = true := by
  decide +kernel
theorem mk1_4_hi : checkTSegChain 4 (Mk1_4.sums.map (lowerEdge 10000 true)) 0 Mk1_4.segs = true := by
  decide +kernel
theorem mk1_5_hi : checkTSegChain 5 (Mk1_5.sums.map (lowerEdge 10000 true)) 0 Mk1_5.segs = true := by
  decide +kernel
theorem mk1_6_hi : checkTSegChain 6 (Mk1_6.sums.map (lowerEdge 10000 true)) 0 Mk1_6.segs = true := by
  decide +kernel
theorem mk1_7_hi : checkTSegChain 7 (Mk1_7.sums.map (lowerEdge 10000 true)) 0 Mk1_7.segs = true := by
  decide +kernel
theorem mk1_8_hi : checkTSegChain 8 (Mk1_8.sums.map (lowerEdge 10000 true)) 0 Mk1_8.segs = true := by
  decide +kernel
theorem mk1_9_hi : checkTSegChain 9 (Mk1_9.sums.map (lowerEdge 10000 true)) 0 Mk1_9.segs = true := by
  decide +kernel
theorem mk1_10_hi : checkTSegChain 10 (Mk1_10.sums.map (lowerEdge 10000 true)) 0 Mk1_10.segs = true := by
  decide +kernel

theorem all_mk1_hi : ∀ j : Fin 11, ∃ sums segs,
    AllEdgeValid (gammaOf 10000) true sums ∧ checkTSegChain j.val sums 0 segs = true := by
  intro ⟨j, hj⟩
  match j with
  | 0 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk1_0.sums_ok)), mk1_0_hi⟩
  | 1 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk1_1.sums_ok)), mk1_1_hi⟩
  | 2 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk1_2.sums_ok)), mk1_2_hi⟩
  | 3 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk1_3.sums_ok)), mk1_3_hi⟩
  | 4 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk1_4.sums_ok)), mk1_4_hi⟩
  | 5 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk1_5.sums_ok)), mk1_5_hi⟩
  | 6 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk1_6.sums_ok)), mk1_6_hi⟩
  | 7 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk1_7.sums_ok)), mk1_7_hi⟩
  | 8 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk1_8.sums_ok)), mk1_8_hi⟩
  | 9 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk1_9.sums_ok)), mk1_9_hi⟩
  | 10 => exact ⟨_, _, allEdgeValid_lower (allEdgeValid_of_checked (fAllEdgeChecked_sound Mk1_10.sums_ok)), mk1_10_hi⟩
  | _ + 11 => omega

end UL.Proof_clm_e1
