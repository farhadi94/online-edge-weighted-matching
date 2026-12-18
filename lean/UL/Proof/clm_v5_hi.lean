import UL.Proof.clm_v5_hi.SoundBoxHi
set_option autoImplicit false

namespace UL

/-- (V5) at `γ = 0.60001`.  `h_cert` is the output of the checker run of `UL/Proof/clm_v5`
(the same certificate that gives `S_clm_v5`). -/
theorem P_clm_v5_hi (h_clm_v1 : S_clm_v1) (h_clm_v3 : S_clm_v3) (h_clm_e1_hi : S_clm_e1_hi)
    (h_lem_7_1_hi : S_lem_7_1_hi) (h_clm_z_eta_coincides_z0 : S_clm_z_eta_coincides_z0)
    (h_clm_special_lists_majorize : S_clm_special_lists_majorize)
    (h_cert : Proof_clm_v5.V5Cert) : S_clm_v5_hi :=
  Proof_clm_v5.v5_hi_of_cert h_clm_v1 h_clm_v3 h_clm_e1_hi h_lem_7_1_hi
    h_clm_z_eta_coincides_z0 h_clm_special_lists_majorize h_cert

end UL
