import UL.Stmt.clm_e1
import UL.Proof.clm_e1.Base
import UL.Proof.clm_e1.Measure
import UL.Proof.clm_e1.SoundTermUnm
import UL.Proof.clm_e1.SoundMk
import UL.Proof.clm_e1.FastSound
import UL.Proof.clm_e1.CertAll
set_option autoImplicit false

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_e1 : S_clm_e1 :=
  Proof_clm_e1.s_clm_e1_of_disc
    Proof_clm_e1.paperCostTable_valid
    (Proof_clm_e1.discTerminal_of_check Proof_clm_e1.checkTerm_ok)
    (Proof_clm_e1.discUnmarked0_of_check fun m =>
      let ⟨_, h⟩ := Proof_clm_e1.all_unm0_ok m
      ⟨_, Proof_clm_e1.fCheckUnmSeg_sound h⟩)
    (Proof_clm_e1.discUnmarked1_of_check fun m =>
      let ⟨_, h⟩ := Proof_clm_e1.all_unm1_ok m
      ⟨_, Proof_clm_e1.fCheckUnmSeg_sound h⟩)
    (Proof_clm_e1.discMarked0_of_check fun j =>
      let ⟨sums, segs, hs, hc⟩ := Proof_clm_e1.all_mk0_ok j
      ⟨sums, segs, Proof_clm_e1.fAllEdgeChecked_sound hs, hc⟩)
    (Proof_clm_e1.discMarked1_of_check fun j =>
      let ⟨sums, segs, hs, hc⟩ := Proof_clm_e1.all_mk1_ok j
      ⟨sums, segs, Proof_clm_e1.fAllEdgeChecked_sound hs, hc⟩)

end UL
