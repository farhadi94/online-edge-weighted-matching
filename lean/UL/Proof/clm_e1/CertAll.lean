import UL.Proof.clm_e1.CertTerm
import UL.Proof.clm_e1.CertUnm0a
import UL.Proof.clm_e1.CertUnm0b
import UL.Proof.clm_e1.CertUnm1a
import UL.Proof.clm_e1.CertUnm1b
import UL.Proof.clm_e1.CertMk0_0
import UL.Proof.clm_e1.CertMk0_1
import UL.Proof.clm_e1.CertMk0_2
import UL.Proof.clm_e1.CertMk0_3
import UL.Proof.clm_e1.CertMk0_4
import UL.Proof.clm_e1.CertMk0_5
import UL.Proof.clm_e1.CertMk0_6
import UL.Proof.clm_e1.CertMk0_7
import UL.Proof.clm_e1.CertMk0_8
import UL.Proof.clm_e1.CertMk0_9
import UL.Proof.clm_e1.CertMk0_10
import UL.Proof.clm_e1.CertMk1_0
import UL.Proof.clm_e1.CertMk1_1
import UL.Proof.clm_e1.CertMk1_2
import UL.Proof.clm_e1.CertMk1_3
import UL.Proof.clm_e1.CertMk1_4
import UL.Proof.clm_e1.CertMk1_5
import UL.Proof.clm_e1.CertMk1_6
import UL.Proof.clm_e1.CertMk1_7
import UL.Proof.clm_e1.CertMk1_8
import UL.Proof.clm_e1.CertMk1_9
import UL.Proof.clm_e1.CertMk1_10
set_option autoImplicit false

namespace UL.Proof_clm_e1

theorem all_unm0_ok : ∀ m : Fin 20, ∃ ws, fCheckUnmSeg false m.val ws = true := by
  intro ⟨m, hm⟩
  match m with
  | 0 => exact ⟨_, checkUnm0_0_ok⟩
  | 1 => exact ⟨_, checkUnm0_1_ok⟩
  | 2 => exact ⟨_, checkUnm0_2_ok⟩
  | 3 => exact ⟨_, checkUnm0_3_ok⟩
  | 4 => exact ⟨_, checkUnm0_4_ok⟩
  | 5 => exact ⟨_, checkUnm0_5_ok⟩
  | 6 => exact ⟨_, checkUnm0_6_ok⟩
  | 7 => exact ⟨_, checkUnm0_7_ok⟩
  | 8 => exact ⟨_, checkUnm0_8_ok⟩
  | 9 => exact ⟨_, checkUnm0_9_ok⟩
  | 10 => exact ⟨_, checkUnm0_10_ok⟩
  | 11 => exact ⟨_, checkUnm0_11_ok⟩
  | 12 => exact ⟨_, checkUnm0_12_ok⟩
  | 13 => exact ⟨_, checkUnm0_13_ok⟩
  | 14 => exact ⟨_, checkUnm0_14_ok⟩
  | 15 => exact ⟨_, checkUnm0_15_ok⟩
  | 16 => exact ⟨_, checkUnm0_16_ok⟩
  | 17 => exact ⟨_, checkUnm0_17_ok⟩
  | 18 => exact ⟨_, checkUnm0_18_ok⟩
  | 19 => exact ⟨_, checkUnm0_19_ok⟩
  | _ + 20 => omega

theorem all_unm1_ok : ∀ m : Fin 20, ∃ ws, fCheckUnmSeg true m.val ws = true := by
  intro ⟨m, hm⟩
  match m with
  | 0 => exact ⟨_, checkUnm1_0_ok⟩
  | 1 => exact ⟨_, checkUnm1_1_ok⟩
  | 2 => exact ⟨_, checkUnm1_2_ok⟩
  | 3 => exact ⟨_, checkUnm1_3_ok⟩
  | 4 => exact ⟨_, checkUnm1_4_ok⟩
  | 5 => exact ⟨_, checkUnm1_5_ok⟩
  | 6 => exact ⟨_, checkUnm1_6_ok⟩
  | 7 => exact ⟨_, checkUnm1_7_ok⟩
  | 8 => exact ⟨_, checkUnm1_8_ok⟩
  | 9 => exact ⟨_, checkUnm1_9_ok⟩
  | 10 => exact ⟨_, checkUnm1_10_ok⟩
  | 11 => exact ⟨_, checkUnm1_11_ok⟩
  | 12 => exact ⟨_, checkUnm1_12_ok⟩
  | 13 => exact ⟨_, checkUnm1_13_ok⟩
  | 14 => exact ⟨_, checkUnm1_14_ok⟩
  | 15 => exact ⟨_, checkUnm1_15_ok⟩
  | 16 => exact ⟨_, checkUnm1_16_ok⟩
  | 17 => exact ⟨_, checkUnm1_17_ok⟩
  | 18 => exact ⟨_, checkUnm1_18_ok⟩
  | 19 => exact ⟨_, checkUnm1_19_ok⟩
  | _ + 20 => omega

theorem all_mk0_ok : ∀ j : Fin 11,
    ∃ sums segs, FAllEdgeChecked false j.val sums ∧ checkTSegChain j.val sums 0 segs = true := by
  intro ⟨j, hj⟩
  match j with
  | 0 => exact ⟨_, _, Mk0_0.sums_ok, Mk0_0.cover_ok⟩
  | 1 => exact ⟨_, _, Mk0_1.sums_ok, Mk0_1.cover_ok⟩
  | 2 => exact ⟨_, _, Mk0_2.sums_ok, Mk0_2.cover_ok⟩
  | 3 => exact ⟨_, _, Mk0_3.sums_ok, Mk0_3.cover_ok⟩
  | 4 => exact ⟨_, _, Mk0_4.sums_ok, Mk0_4.cover_ok⟩
  | 5 => exact ⟨_, _, Mk0_5.sums_ok, Mk0_5.cover_ok⟩
  | 6 => exact ⟨_, _, Mk0_6.sums_ok, Mk0_6.cover_ok⟩
  | 7 => exact ⟨_, _, Mk0_7.sums_ok, Mk0_7.cover_ok⟩
  | 8 => exact ⟨_, _, Mk0_8.sums_ok, Mk0_8.cover_ok⟩
  | 9 => exact ⟨_, _, Mk0_9.sums_ok, Mk0_9.cover_ok⟩
  | 10 => exact ⟨_, _, Mk0_10.sums_ok, Mk0_10.cover_ok⟩
  | _ + 11 => omega

theorem all_mk1_ok : ∀ j : Fin 11,
    ∃ sums segs, FAllEdgeChecked true j.val sums ∧ checkTSegChain j.val sums 0 segs = true := by
  intro ⟨j, hj⟩
  match j with
  | 0 => exact ⟨_, _, Mk1_0.sums_ok, Mk1_0.cover_ok⟩
  | 1 => exact ⟨_, _, Mk1_1.sums_ok, Mk1_1.cover_ok⟩
  | 2 => exact ⟨_, _, Mk1_2.sums_ok, Mk1_2.cover_ok⟩
  | 3 => exact ⟨_, _, Mk1_3.sums_ok, Mk1_3.cover_ok⟩
  | 4 => exact ⟨_, _, Mk1_4.sums_ok, Mk1_4.cover_ok⟩
  | 5 => exact ⟨_, _, Mk1_5.sums_ok, Mk1_5.cover_ok⟩
  | 6 => exact ⟨_, _, Mk1_6.sums_ok, Mk1_6.cover_ok⟩
  | 7 => exact ⟨_, _, Mk1_7.sums_ok, Mk1_7.cover_ok⟩
  | 8 => exact ⟨_, _, Mk1_8.sums_ok, Mk1_8.cover_ok⟩
  | 9 => exact ⟨_, _, Mk1_9.sums_ok, Mk1_9.cover_ok⟩
  | 10 => exact ⟨_, _, Mk1_10.sums_ok, Mk1_10.cover_ok⟩
  | _ + 11 => omega

end UL.Proof_clm_e1
