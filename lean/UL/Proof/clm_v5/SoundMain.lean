import UL.Proof.clm_v5.SoundAux
import UL.Proof.clm_v5.SoundBox
import UL.Proof.clm_v5.SoundCell
import UL.Stmt.clm_v3
set_option autoImplicit false

/-!
# Assembly of (V5) from the certificate

`v5_of_cert` derives `S_clm_v5` from `V5Cert` (the checker's certificate) and the box validity
part of `S_clm_v3`, via the per-law soundness `coreConclusion_of_lawCert`
(`LawCert γ₀ ⇒ CoreConclusion γ₀`, `SoundCell.lean`), `auxSegPasses_of_core` (`SoundAux.lean`) and
`fixedBoxPasses_of_core` (`SoundBox.lean`).
-/

namespace UL.Proof_clm_v5

open UL

/-- **(V5) from the certificate.** -/
theorem v5_of_cert (h3 : S_clm_v3) (hc : V5Cert) : S_clm_v5 := by
  have hcore : ∀ L : LawQ, L.WellFormed → LawCert gammaChk paperCostTable L →
      CoreConclusion gammaChk L := fun _ hW hC => coreConclusion_of_lawCert hW hC
  obtain ⟨hbox, hbank, hsmall⟩ := hc
  refine ⟨?_, ?_, ?_⟩
  · intro box hmem
    exact fixedBoxPasses_of_core box (h3.1 box hmem) fun L hL =>
      let ⟨hW, hS, hC⟩ := hbox box hmem L hL
      ⟨hW, hS, hcore L hW hC⟩
  · intro line hline
    obtain ⟨seg, hp, hrow, hW, hC⟩ := hbank line hline
    exact ⟨seg, hp, by
      simpa using auxSegPasses_of_core false seg line hp hrow hW (hcore _ hW hC)⟩
  · intro line hline
    obtain ⟨seg, hp, hrow, hW, hC⟩ := hsmall line hline
    exact ⟨seg, hp, by
      simpa using auxSegPasses_of_core true seg line hp hrow hW (hcore _ hW hC)⟩

end UL.Proof_clm_v5
