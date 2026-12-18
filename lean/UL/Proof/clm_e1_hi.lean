import UL.Stmt.clm_e1_hi
import UL.Proof.clm_e1.Base
import UL.Proof.clm_e1.Measure
import UL.Proof.clm_e1.SoundTermUnm
import UL.Proof.clm_e1.SoundMk
import UL.Proof.clm_e1.FastSound
import UL.Proof.clm_e1.CertAll
import UL.Proof.clm_e1.CertHi
set_option autoImplicit false

namespace UL

/-- (E1) at `γ = 0.60001`. -/
theorem P_clm_e1_hi : S_clm_e1_hi := by
  have h := Proof_clm_e1.e1At_of_disc
    Proof_clm_e1.paperCostTable_valid
    (Proof_clm_e1.discTerminalG_of_check Proof_clm_e1.checkTermHi_ok)
    (Proof_clm_e1.discUnmarked0_of_check fun m =>
      let ⟨_, h⟩ := Proof_clm_e1.all_unm0_ok m
      ⟨_, Proof_clm_e1.fCheckUnmSeg_sound h⟩)
    (Proof_clm_e1.discUnmarked1_of_check fun m =>
      let ⟨_, h⟩ := Proof_clm_e1.all_unm1_ok m
      ⟨_, Proof_clm_e1.fCheckUnmSeg_sound h⟩)
    (Proof_clm_e1.discMarked0G_of_valid Proof_clm_e1.all_mk0_hi)
    (Proof_clm_e1.discMarked1G_of_valid Proof_clm_e1.all_mk1_hi)
  have hγ : Proof_clm_e1.gammaOf 10000 = appEGamma := by
    norm_num [appEGamma, appEGammaQ, Proof_clm_e1.gammaOf]
  rw [hγ] at h
  exact h

end UL
