import UL.Stmt.clm_e2
import UL.Stmt.clm_e2_hi
import UL.Proof.clm_e2.MeasureRed
import UL.Proof.clm_e2.CertHi
set_option autoImplicit false

namespace UL

section ClmE2HiGlue

open UL.Proof_clm_e2

/-- The surplus `g = 10⁴`, i.e. `γ = 3/5 + 10⁻⁵`. -/
private noncomputable abbrev G : ℝ := Proof_clm_e2.gammaOf 10000

private theorem range_two_br0 : DiscreteRangeOKG G true true ((126 : ℝ) / 200) 0 (1 / 50) := by
  have h0 : DiscreteRangeOKG G true true ((126 : ℝ) / 200) 0 (1 / 50) :=
    markedSegHi_range CertTwoBr0.seg0_ok CertHi.CertTwoBr0_seg0_hi CertTwoBr0.seg0_hdr (by norm_num) (by norm_num) (by norm_num)
  exact h0

private theorem range_two_br1 : DiscreteRangeOKG G true true ((134 : ℝ) / 200) (1 / 50) (1 / 20) := by
  have h0 : DiscreteRangeOKG G true true ((134 : ℝ) / 200) (1 / 50) (1 / 20) :=
    markedSegHi_range CertTwoBr1.seg0_ok CertHi.CertTwoBr1_seg0_hi CertTwoBr1.seg0_hdr (by norm_num) (by norm_num) (by norm_num)
  exact h0

private theorem range_two_br2 : DiscreteRangeOKG G true true ((140 : ℝ) / 200) (1 / 20) (2 / 25) := by
  have h0 : DiscreteRangeOKG G true true ((140 : ℝ) / 200) (1 / 20) (2 / 25) :=
    markedSegHi_range CertHi.seg2_ok CertHi.seg2_hi CertHi.seg2_hdr (by norm_num) (by norm_num) (by norm_num)
  exact h0

private theorem range_two_br3 : DiscreteRangeOKG G true true ((147 : ℝ) / 200) (2 / 25) (11 / 100) := by
  have h0 : DiscreteRangeOKG G true true ((147 : ℝ) / 200) (2 / 25) (43 / 500) :=
    markedSegHi_range CertHi.seg3_ok CertHi.seg3_hi CertHi.seg3_hdr (by norm_num) (by norm_num) (by norm_num)
  have h1 : DiscreteRangeOKG G true true ((147 : ℝ) / 200) (43 / 500) (47 / 500) :=
    markedSegHi_range CertTwoBr3.seg1_ok CertHi.CertTwoBr3_seg1_hi CertTwoBr3.seg1_hdr (by norm_num) (by norm_num) (by norm_num)
  have h2 : DiscreteRangeOKG G true true ((147 : ℝ) / 200) (47 / 500) (11 / 100) :=
    markedSegHi_range CertTwoBr3.seg2_ok CertHi.CertTwoBr3_seg2_hi CertTwoBr3.seg2_hdr (by norm_num) (by norm_num) (by norm_num)
  exact discreteRangeOK_trans (discreteRangeOK_trans (h0) h1) h2

private theorem range_two_br4 : DiscreteRangeOKG G true true ((151 : ℝ) / 200) (11 / 100) (3 / 20) := by
  have h0 : DiscreteRangeOKG G true true ((151 : ℝ) / 200) (11 / 100) (3 / 25) :=
    markedSegHi_range CertTwoBr4.seg0_ok CertHi.CertTwoBr4_seg0_hi CertTwoBr4.seg0_hdr (by norm_num) (by norm_num) (by norm_num)
  have h1 : DiscreteRangeOKG G true true ((151 : ℝ) / 200) (3 / 25) (13 / 100) :=
    markedSegHi_range CertTwoBr4.seg1_ok CertHi.CertTwoBr4_seg1_hi CertTwoBr4.seg1_hdr (by norm_num) (by norm_num) (by norm_num)
  have h2 : DiscreteRangeOKG G true true ((151 : ℝ) / 200) (13 / 100) (3 / 20) :=
    markedSegHi_range CertTwoBr4.seg2_ok CertHi.CertTwoBr4_seg2_hi CertTwoBr4.seg2_hdr (by norm_num) (by norm_num) (by norm_num)
  exact discreteRangeOK_trans (discreteRangeOK_trans (h0) h1) h2

private theorem range_two_br5 : DiscreteRangeOKG G true true ((154 : ℝ) / 200) (3 / 20) (1 / 5) := by
  have h0 : DiscreteRangeOKG G true true ((154 : ℝ) / 200) (3 / 20) (4 / 25) :=
    markedSegHi_range CertTwoBr5.seg0_ok CertHi.CertTwoBr5_seg0_hi CertTwoBr5.seg0_hdr (by norm_num) (by norm_num) (by norm_num)
  have h1 : DiscreteRangeOKG G true true ((154 : ℝ) / 200) (4 / 25) (9 / 50) :=
    markedSegHi_range CertTwoBr5.seg1_ok CertHi.CertTwoBr5_seg1_hi CertTwoBr5.seg1_hdr (by norm_num) (by norm_num) (by norm_num)
  have h2 : DiscreteRangeOKG G true true ((154 : ℝ) / 200) (9 / 50) (39 / 200) :=
    markedSegHi_range CertTwoBr5.seg2_ok CertHi.CertTwoBr5_seg2_hi CertTwoBr5.seg2_hdr (by norm_num) (by norm_num) (by norm_num)
  have h3 : DiscreteRangeOKG G true true ((154 : ℝ) / 200) (39 / 200) (1 / 5) :=
    markedSegHi_range CertTwoBr5.seg3_ok CertHi.CertTwoBr5_seg3_hi CertTwoBr5.seg3_hdr (by norm_num) (by norm_num) (by norm_num)
  exact discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (h0) h1) h2) h3

private theorem range_two_br6 : DiscreteRangeOKG G true true ((158 : ℝ) / 200) (1 / 5) (49 / 200) := by
  have h0 : DiscreteRangeOKG G true true ((158 : ℝ) / 200) (1 / 5) (107 / 500) :=
    markedSegHi_range CertTwoBr6.seg0_ok CertHi.CertTwoBr6_seg0_hi CertTwoBr6.seg0_hdr (by norm_num) (by norm_num) (by norm_num)
  have h1 : DiscreteRangeOKG G true true ((158 : ℝ) / 200) (107 / 500) (43 / 200) :=
    markedSegHi_range CertTwoBr6.seg1_ok CertHi.CertTwoBr6_seg1_hi CertTwoBr6.seg1_hdr (by norm_num) (by norm_num) (by norm_num)
  have h2 : DiscreteRangeOKG G true true ((158 : ℝ) / 200) (43 / 200) (49 / 200) :=
    markedSegHi_range CertTwoBr6.seg2_ok CertHi.CertTwoBr6_seg2_hi CertTwoBr6.seg2_hdr (by norm_num) (by norm_num) (by norm_num)
  exact discreteRangeOK_trans (discreteRangeOK_trans (h0) h1) h2

private theorem range_two_br7 : DiscreteRangeOKG G true true ((160 : ℝ) / 200) (49 / 200) (17 / 50) := by
  have h0 : DiscreteRangeOKG G true true ((160 : ℝ) / 200) (49 / 200) (1 / 4) :=
    markedSegHi_range CertTwoBr7.seg0_ok CertHi.CertTwoBr7_seg0_hi CertTwoBr7.seg0_hdr (by norm_num) (by norm_num) (by norm_num)
  have h1 : DiscreteRangeOKG G true true ((160 : ℝ) / 200) (1 / 4) (29 / 100) :=
    markedSegHi_range CertTwoBr7.seg1_ok CertHi.CertTwoBr7_seg1_hi CertTwoBr7.seg1_hdr (by norm_num) (by norm_num) (by norm_num)
  have h2 : DiscreteRangeOKG G true true ((160 : ℝ) / 200) (29 / 100) (3 / 10) :=
    markedSegHi_range CertTwoBr7.seg2_ok CertHi.CertTwoBr7_seg2_hi CertTwoBr7.seg2_hdr (by norm_num) (by norm_num) (by norm_num)
  have h3 : DiscreteRangeOKG G true true ((160 : ℝ) / 200) (3 / 10) (8 / 25) :=
    markedSegHi_range CertTwoBr7.seg3_ok CertHi.CertTwoBr7_seg3_hi CertTwoBr7.seg3_hdr (by norm_num) (by norm_num) (by norm_num)
  have h4 : DiscreteRangeOKG G true true ((160 : ℝ) / 200) (8 / 25) (17 / 50) :=
    markedSegHi_range CertTwoBr7.seg4_ok CertHi.CertTwoBr7_seg4_hi CertTwoBr7.seg4_hdr (by norm_num) (by norm_num) (by norm_num)
  exact discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (h0) h1) h2) h3) h4

set_option maxHeartbeats 800000 in
private theorem range_single_br7 : DiscreteRangeOKG G false true ((160 : ℝ) / 200) (17 / 50) (33 / 50) := by
  have h0 : DiscreteRangeOKG G false true ((160 : ℝ) / 200) (17 / 50) (43 / 125) :=
    markedSegHi_range CertSingleBr7a.seg0_ok CertHi.CertSingleBr7a_seg0_hi CertSingleBr7a.seg0_hdr (by norm_num) (by norm_num) (by norm_num)
  have h1 : DiscreteRangeOKG G false true ((160 : ℝ) / 200) (43 / 125) (71 / 200) :=
    markedSegHi_range CertSingleBr7a.seg1_ok CertHi.CertSingleBr7a_seg1_hi CertSingleBr7a.seg1_hdr (by norm_num) (by norm_num) (by norm_num)
  have h2 : DiscreteRangeOKG G false true ((160 : ℝ) / 200) (71 / 200) (41 / 100) :=
    markedSegHi_range CertSingleBr7a.seg2_ok CertHi.CertSingleBr7a_seg2_hi CertSingleBr7a.seg2_hdr (by norm_num) (by norm_num) (by norm_num)
  have h3 : DiscreteRangeOKG G false true ((160 : ℝ) / 200) (41 / 100) (43 / 100) :=
    markedSegHi_range CertSingleBr7a.seg3_ok CertHi.CertSingleBr7a_seg3_hi CertSingleBr7a.seg3_hdr (by norm_num) (by norm_num) (by norm_num)
  have h4 : DiscreteRangeOKG G false true ((160 : ℝ) / 200) (43 / 100) (12 / 25) :=
    markedSegHi_range CertSingleBr7a.seg4_ok CertHi.CertSingleBr7a_seg4_hi CertSingleBr7a.seg4_hdr (by norm_num) (by norm_num) (by norm_num)
  have h5 : DiscreteRangeOKG G false true ((160 : ℝ) / 200) (12 / 25) (97 / 200) :=
    markedSegHi_range CertSingleBr7a.seg5_ok CertHi.CertSingleBr7a_seg5_hi CertSingleBr7a.seg5_hdr (by norm_num) (by norm_num) (by norm_num)
  have h6 : DiscreteRangeOKG G false true ((160 : ℝ) / 200) (97 / 200) (63 / 125) :=
    markedSegHi_range CertSingleBr7b.seg6_ok CertHi.CertSingleBr7b_seg6_hi CertSingleBr7b.seg6_hdr (by norm_num) (by norm_num) (by norm_num)
  have h7 : DiscreteRangeOKG G false true ((160 : ℝ) / 200) (63 / 125) (107 / 200) :=
    markedSegHi_range CertSingleBr7b.seg7_ok CertHi.CertSingleBr7b_seg7_hi CertSingleBr7b.seg7_hdr (by norm_num) (by norm_num) (by norm_num)
  have h8 : DiscreteRangeOKG G false true ((160 : ℝ) / 200) (107 / 200) (57 / 100) :=
    markedSegHi_range CertSingleBr7b.seg8_ok CertHi.CertSingleBr7b_seg8_hi CertSingleBr7b.seg8_hdr (by norm_num) (by norm_num) (by norm_num)
  have h9 : DiscreteRangeOKG G false true ((160 : ℝ) / 200) (57 / 100) (59 / 100) :=
    markedSegHi_range CertSingleBr7b.seg9_ok CertHi.CertSingleBr7b_seg9_hi CertSingleBr7b.seg9_hdr (by norm_num) (by norm_num) (by norm_num)
  have h10 : DiscreteRangeOKG G false true ((160 : ℝ) / 200) (59 / 100) (121 / 200) :=
    markedSegHi_range CertSingleBr7b.seg10_ok CertHi.CertSingleBr7b_seg10_hi CertSingleBr7b.seg10_hdr (by norm_num) (by norm_num) (by norm_num)
  have h11 : DiscreteRangeOKG G false true ((160 : ℝ) / 200) (121 / 200) (33 / 50) :=
    markedSegHi_range CertSingleBr7b.seg11_ok CertHi.CertSingleBr7b_seg11_hi CertSingleBr7b.seg11_hdr (by norm_num) (by norm_num) (by norm_num)
  exact discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11

private theorem gamma_eq : appEGamma = G := by
  norm_num [appEGamma, appEGammaQ, Proof_clm_e2.gammaOf]

end ClmE2HiGlue

/-- (E2) at `γ = 0.60001`.  The unmarked test does not involve `γ`, so it is taken from (E2) at
`0.6`; the marked tests are certified again with the surplus `10⁻⁵ b`. -/
theorem P_clm_e2_hi.{u} (h_clm_e2 : S_clm_e2.{u}) : S_clm_e2_hi.{u} := by
  intro t ht0 htM V _ _ d i hd hdi hriv
  dsimp only
  have htM' : t ≤ 33 / 50 := by
    have : sec7M = 33 / 50 := by norm_num [sec7M, sec7MQ]
    linarith
  constructor
  · intro q hq X hX ν hν B hB
    have h := (h_clm_e2 t ht0 htM d i hd hdi hriv).1 q hq X hX ν hν B hB
    simpa only [lawTestValueWithGamma, testValueFromExpWithGamma, zero_mul] using h
  · rw [gamma_eq]
    intro j hj
    unfold sec7BandClosed at hj
    fin_cases j
    · simp only [sec7Table] at hj ⊢
      norm_num at hj
      rw [show (((630 / 1000 : ℚ) : ℝ)) = (126 : ℝ) / 200 by norm_num]
      exact Proof_clm_e2.meshTestPassesWithGamma_of_discrete t ht0 htM d i hd hdi hriv true ((126 : ℝ) / 200)
        (fun _ q hq => range_two_br0 t ⟨by linarith, by linarith⟩ q hq)
        (fun hge => by linarith)
    · simp only [sec7Table] at hj ⊢
      norm_num at hj
      rw [show (((670 / 1000 : ℚ) : ℝ)) = (134 : ℝ) / 200 by norm_num]
      exact Proof_clm_e2.meshTestPassesWithGamma_of_discrete t ht0 htM d i hd hdi hriv true ((134 : ℝ) / 200)
        (fun _ q hq => range_two_br1 t ⟨by linarith, by linarith⟩ q hq)
        (fun hge => by linarith)
    · simp only [sec7Table] at hj ⊢
      norm_num at hj
      rw [show (((700 / 1000 : ℚ) : ℝ)) = (140 : ℝ) / 200 by norm_num]
      exact Proof_clm_e2.meshTestPassesWithGamma_of_discrete t ht0 htM d i hd hdi hriv true ((140 : ℝ) / 200)
        (fun _ q hq => range_two_br2 t ⟨by linarith, by linarith⟩ q hq)
        (fun hge => by linarith)
    · simp only [sec7Table] at hj ⊢
      norm_num at hj
      rw [show (((735 / 1000 : ℚ) : ℝ)) = (147 : ℝ) / 200 by norm_num]
      exact Proof_clm_e2.meshTestPassesWithGamma_of_discrete t ht0 htM d i hd hdi hriv true ((147 : ℝ) / 200)
        (fun _ q hq => range_two_br3 t ⟨by linarith, by linarith⟩ q hq)
        (fun hge => by linarith)
    · simp only [sec7Table] at hj ⊢
      norm_num at hj
      rw [show (((755 / 1000 : ℚ) : ℝ)) = (151 : ℝ) / 200 by norm_num]
      exact Proof_clm_e2.meshTestPassesWithGamma_of_discrete t ht0 htM d i hd hdi hriv true ((151 : ℝ) / 200)
        (fun _ q hq => range_two_br4 t ⟨by linarith, by linarith⟩ q hq)
        (fun hge => by linarith)
    · simp only [sec7Table] at hj ⊢
      norm_num at hj
      rw [show (((770 / 1000 : ℚ) : ℝ)) = (154 : ℝ) / 200 by norm_num]
      exact Proof_clm_e2.meshTestPassesWithGamma_of_discrete t ht0 htM d i hd hdi hriv true ((154 : ℝ) / 200)
        (fun _ q hq => range_two_br5 t ⟨by linarith, by linarith⟩ q hq)
        (fun hge => by linarith)
    · simp only [sec7Table] at hj ⊢
      norm_num at hj
      rw [show (((790 / 1000 : ℚ) : ℝ)) = (158 : ℝ) / 200 by norm_num]
      exact Proof_clm_e2.meshTestPassesWithGamma_of_discrete t ht0 htM d i hd hdi hriv true ((158 : ℝ) / 200)
        (fun _ q hq => range_two_br6 t ⟨by linarith, by linarith⟩ q hq)
        (fun hge => by linarith)
    · simp only [sec7Table] at hj ⊢
      norm_num at hj
      rw [show (((800 / 1000 : ℚ) : ℝ)) = (160 : ℝ) / 200 by norm_num]
      exact Proof_clm_e2.meshTestPassesWithGamma_of_discrete t ht0 htM d i hd hdi hriv true ((160 : ℝ) / 200)
        (fun hlt q hq => range_two_br7 t ⟨by linarith, hlt.le⟩ q hq)
        (fun hge q hq => range_single_br7 t ⟨hge, htM'⟩ q hq)

end UL
