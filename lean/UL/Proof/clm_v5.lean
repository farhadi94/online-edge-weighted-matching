import UL.Stmt.clm_v5
import UL.Stmt.clm_v1
import UL.Stmt.clm_v3
import UL.Stmt.clm_v4
import UL.Stmt.lem_5_1
import UL.Proof.clm_v5.SoundBridgeMain
import UL.Proof.clm_v5.CheckerAll
set_option autoImplicit false

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_v5 (h_clm_v1 : S_clm_v1) (h_clm_v3 : S_clm_v3) (h_clm_v4 : S_clm_v4) (h_lem_5_1 : S_lem_5_1) : S_clm_v5 := by
  -- `checkV5_ok` is the `native_decide` evaluation of the checker (`CheckerAll.lean`);
  -- `v5_of_check` is its soundness (`SoundBridgeMain.lean`).
  exact Proof_clm_v5.v5_of_check h_clm_v3 ClmV5Check.checkV5_ok

end UL
