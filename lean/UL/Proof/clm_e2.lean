import UL.Stmt.clm_e2
import UL.Proof.clm_e2.MeasureRed
import UL.Proof.clm_e2.SwarSound
import UL.Proof.clm_e2.CertAll
set_option autoImplicit false

namespace UL

section ClmE2Glue

open UL.Proof_clm_e2

set_option maxHeartbeats 800000 in
private theorem range_two_unm : DiscreteRangeOK true false ((98 : ℝ) / 200) 0 (17 / 50) := by
  have h0 : DiscreteRangeOK true false ((98 : ℝ) / 200) 0 (17 / 1000) :=
    unmSeg_range CertTwoUnm0.seg0_ok CertTwoUnm0.seg0_hdr (by norm_num) (by norm_num) (by norm_num)
  have h1 : DiscreteRangeOK true false ((98 : ℝ) / 200) (17 / 1000) (17 / 500) :=
    unmSeg_range CertTwoUnm0.seg1_ok CertTwoUnm0.seg1_hdr (by norm_num) (by norm_num) (by norm_num)
  have h2 : DiscreteRangeOK true false ((98 : ℝ) / 200) (17 / 500) (33 / 950) :=
    unmSeg_range CertTwoUnm0.seg2_ok CertTwoUnm0.seg2_hdr (by norm_num) (by norm_num) (by norm_num)
  have h3 : DiscreteRangeOK true false ((98 : ℝ) / 200) (33 / 950) (1 / 20) :=
    unmSeg_range CertTwoUnm0.seg3_ok CertTwoUnm0.seg3_hdr (by norm_num) (by norm_num) (by norm_num)
  have h4 : DiscreteRangeOK true false ((98 : ℝ) / 200) (1 / 20) (51 / 1000) :=
    unmSeg_range CertTwoUnm0.seg4_ok CertTwoUnm0.seg4_hdr (by norm_num) (by norm_num) (by norm_num)
  have h5 : DiscreteRangeOK true false ((98 : ℝ) / 200) (51 / 1000) (17 / 250) :=
    unmSeg_range CertTwoUnm0.seg5_ok CertTwoUnm0.seg5_hdr (by norm_num) (by norm_num) (by norm_num)
  have h6 : DiscreteRangeOK true false ((98 : ℝ) / 200) (17 / 250) (11 / 150) :=
    unmSeg_range CertTwoUnm0.seg6_ok CertTwoUnm0.seg6_hdr (by norm_num) (by norm_num) (by norm_num)
  have h7 : DiscreteRangeOK true false ((98 : ℝ) / 200) (11 / 150) (17 / 200) :=
    unmSeg_range CertTwoUnm0.seg7_ok CertTwoUnm0.seg7_hdr (by norm_num) (by norm_num) (by norm_num)
  have h8 : DiscreteRangeOK true false ((98 : ℝ) / 200) (17 / 200) (1 / 10) :=
    unmSeg_range CertTwoUnm1.seg8_ok CertTwoUnm1.seg8_hdr (by norm_num) (by norm_num) (by norm_num)
  have h9 : DiscreteRangeOK true false ((98 : ℝ) / 200) (1 / 10) (51 / 500) :=
    unmSeg_range CertTwoUnm1.seg9_ok CertTwoUnm1.seg9_hdr (by norm_num) (by norm_num) (by norm_num)
  have h10 : DiscreteRangeOK true false ((98 : ℝ) / 200) (51 / 500) (99 / 850) :=
    unmSeg_range CertTwoUnm1.seg10_ok CertTwoUnm1.seg10_hdr (by norm_num) (by norm_num) (by norm_num)
  have h11 : DiscreteRangeOK true false ((98 : ℝ) / 200) (99 / 850) (119 / 1000) :=
    unmSeg_range CertTwoUnm1.seg11_ok CertTwoUnm1.seg11_hdr (by norm_num) (by norm_num) (by norm_num)
  have h12 : DiscreteRangeOK true false ((98 : ℝ) / 200) (119 / 1000) (17 / 125) :=
    unmSeg_range CertTwoUnm1.seg12_ok CertTwoUnm1.seg12_hdr (by norm_num) (by norm_num) (by norm_num)
  have h13 : DiscreteRangeOK true false ((98 : ℝ) / 200) (17 / 125) (3 / 20) :=
    unmSeg_range CertTwoUnm1.seg13_ok CertTwoUnm1.seg13_hdr (by norm_num) (by norm_num) (by norm_num)
  have h14 : DiscreteRangeOK true false ((98 : ℝ) / 200) (3 / 20) (153 / 1000) :=
    unmSeg_range CertTwoUnm1.seg14_ok CertTwoUnm1.seg14_hdr (by norm_num) (by norm_num) (by norm_num)
  have h15 : DiscreteRangeOK true false ((98 : ℝ) / 200) (153 / 1000) (33 / 200) :=
    unmSeg_range CertTwoUnm1.seg15_ok CertTwoUnm1.seg15_hdr (by norm_num) (by norm_num) (by norm_num)
  have h16 : DiscreteRangeOK true false ((98 : ℝ) / 200) (33 / 200) (17 / 100) :=
    unmSeg_range CertTwoUnm2.seg16_ok CertTwoUnm2.seg16_hdr (by norm_num) (by norm_num) (by norm_num)
  have h17 : DiscreteRangeOK true false ((98 : ℝ) / 200) (17 / 100) (187 / 1000) :=
    unmSeg_range CertTwoUnm2.seg17_ok CertTwoUnm2.seg17_hdr (by norm_num) (by norm_num) (by norm_num)
  have h18 : DiscreteRangeOK true false ((98 : ℝ) / 200) (187 / 1000) (1 / 5) :=
    unmSeg_range CertTwoUnm2.seg18_ok CertTwoUnm2.seg18_hdr (by norm_num) (by norm_num) (by norm_num)
  have h19 : DiscreteRangeOK true false ((98 : ℝ) / 200) (1 / 5) (51 / 250) :=
    unmSeg_range CertTwoUnm2.seg19_ok CertTwoUnm2.seg19_hdr (by norm_num) (by norm_num) (by norm_num)
  have h20 : DiscreteRangeOK true false ((98 : ℝ) / 200) (51 / 250) (11 / 50) :=
    unmSeg_range CertTwoUnm2.seg20_ok CertTwoUnm2.seg20_hdr (by norm_num) (by norm_num) (by norm_num)
  have h21 : DiscreteRangeOK true false ((98 : ℝ) / 200) (11 / 50) (221 / 1000) :=
    unmSeg_range CertTwoUnm2.seg21_ok CertTwoUnm2.seg21_hdr (by norm_num) (by norm_num) (by norm_num)
  have h22 : DiscreteRangeOK true false ((98 : ℝ) / 200) (221 / 1000) (119 / 500) :=
    unmSeg_range CertTwoUnm2.seg22_ok CertTwoUnm2.seg22_hdr (by norm_num) (by norm_num) (by norm_num)
  have h23 : DiscreteRangeOK true false ((98 : ℝ) / 200) (119 / 500) (1 / 4) :=
    unmSeg_range CertTwoUnm2.seg23_ok CertTwoUnm2.seg23_hdr (by norm_num) (by norm_num) (by norm_num)
  have h24 : DiscreteRangeOK true false ((98 : ℝ) / 200) (1 / 4) (51 / 200) :=
    unmSeg_range CertTwoUnm3.seg24_ok CertTwoUnm3.seg24_hdr (by norm_num) (by norm_num) (by norm_num)
  have h25 : DiscreteRangeOK true false ((98 : ℝ) / 200) (51 / 200) (34 / 125) :=
    unmSeg_range CertTwoUnm3.seg25_ok CertTwoUnm3.seg25_hdr (by norm_num) (by norm_num) (by norm_num)
  have h26 : DiscreteRangeOK true false ((98 : ℝ) / 200) (34 / 125) (99 / 350) :=
    unmSeg_range CertTwoUnm3.seg26_ok CertTwoUnm3.seg26_hdr (by norm_num) (by norm_num) (by norm_num)
  have h27 : DiscreteRangeOK true false ((98 : ℝ) / 200) (99 / 350) (289 / 1000) :=
    unmSeg_range CertTwoUnm3.seg27_ok CertTwoUnm3.seg27_hdr (by norm_num) (by norm_num) (by norm_num)
  have h28 : DiscreteRangeOK true false ((98 : ℝ) / 200) (289 / 1000) (3 / 10) :=
    unmSeg_range CertTwoUnm3.seg28_ok CertTwoUnm3.seg28_hdr (by norm_num) (by norm_num) (by norm_num)
  have h29 : DiscreteRangeOK true false ((98 : ℝ) / 200) (3 / 10) (153 / 500) :=
    unmSeg_range CertTwoUnm3.seg29_ok CertTwoUnm3.seg29_hdr (by norm_num) (by norm_num) (by norm_num)
  have h30 : DiscreteRangeOK true false ((98 : ℝ) / 200) (153 / 500) (323 / 1000) :=
    unmSeg_range CertTwoUnm3.seg30_ok CertTwoUnm3.seg30_hdr (by norm_num) (by norm_num) (by norm_num)
  have h31 : DiscreteRangeOK true false ((98 : ℝ) / 200) (323 / 1000) (17 / 50) :=
    unmSeg_range CertTwoUnm3.seg31_ok CertTwoUnm3.seg31_hdr (by norm_num) (by norm_num) (by norm_num)
  exact discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15) h16) h17) h18) h19) h20) h21) h22) h23) h24) h25) h26) h27) h28) h29) h30) h31

private theorem range_single_unm : DiscreteRangeOK false false ((98 : ℝ) / 200) (17 / 50) (33 / 50) := by
  have h0 : DiscreteRangeOK false false ((98 : ℝ) / 200) (17 / 50) (7 / 20) :=
    unmSeg_range CertSingleUnm.seg0_ok CertSingleUnm.seg0_hdr (by norm_num) (by norm_num) (by norm_num)
  have h1 : DiscreteRangeOK false false ((98 : ℝ) / 200) (7 / 20) (2 / 5) :=
    unmSeg_range CertSingleUnm.seg1_ok CertSingleUnm.seg1_hdr (by norm_num) (by norm_num) (by norm_num)
  have h2 : DiscreteRangeOK false false ((98 : ℝ) / 200) (2 / 5) (9 / 20) :=
    unmSeg_range CertSingleUnm.seg2_ok CertSingleUnm.seg2_hdr (by norm_num) (by norm_num) (by norm_num)
  have h3 : DiscreteRangeOK false false ((98 : ℝ) / 200) (9 / 20) (1 / 2) :=
    unmSeg_range CertSingleUnm.seg3_ok CertSingleUnm.seg3_hdr (by norm_num) (by norm_num) (by norm_num)
  have h4 : DiscreteRangeOK false false ((98 : ℝ) / 200) (1 / 2) (11 / 20) :=
    unmSeg_range CertSingleUnm.seg4_ok CertSingleUnm.seg4_hdr (by norm_num) (by norm_num) (by norm_num)
  have h5 : DiscreteRangeOK false false ((98 : ℝ) / 200) (11 / 20) (3 / 5) :=
    unmSeg_range CertSingleUnm.seg5_ok CertSingleUnm.seg5_hdr (by norm_num) (by norm_num) (by norm_num)
  have h6 : DiscreteRangeOK false false ((98 : ℝ) / 200) (3 / 5) (13 / 20) :=
    unmSeg_range CertSingleUnm.seg6_ok CertSingleUnm.seg6_hdr (by norm_num) (by norm_num) (by norm_num)
  have h7 : DiscreteRangeOK false false ((98 : ℝ) / 200) (13 / 20) (33 / 50) :=
    unmSeg_range CertSingleUnm.seg7_ok CertSingleUnm.seg7_hdr (by norm_num) (by norm_num) (by norm_num)
  exact discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (h0) h1) h2) h3) h4) h5) h6) h7

private theorem range_two_br0 : DiscreteRangeOK true true ((126 : ℝ) / 200) 0 (1 / 50) := by
  have h0 : DiscreteRangeOK true true ((126 : ℝ) / 200) 0 (1 / 50) :=
    markedSeg_range CertTwoBr0.seg0_ok CertTwoBr0.seg0_hdr (by norm_num) (by norm_num) (by norm_num)
  exact h0

private theorem range_two_br1 : DiscreteRangeOK true true ((134 : ℝ) / 200) (1 / 50) (1 / 20) := by
  have h0 : DiscreteRangeOK true true ((134 : ℝ) / 200) (1 / 50) (1 / 20) :=
    markedSeg_range CertTwoBr1.seg0_ok CertTwoBr1.seg0_hdr (by norm_num) (by norm_num) (by norm_num)
  exact h0

private theorem range_two_br2 : DiscreteRangeOK true true ((140 : ℝ) / 200) (1 / 20) (2 / 25) := by
  have h0 : DiscreteRangeOK true true ((140 : ℝ) / 200) (1 / 20) (2 / 25) :=
    markedSeg_range CertTwoBr2.seg0_ok CertTwoBr2.seg0_hdr (by norm_num) (by norm_num) (by norm_num)
  exact h0

private theorem range_two_br3 : DiscreteRangeOK true true ((147 : ℝ) / 200) (2 / 25) (11 / 100) := by
  have h0 : DiscreteRangeOK true true ((147 : ℝ) / 200) (2 / 25) (43 / 500) :=
    markedSeg_range CertTwoBr3.seg0_ok CertTwoBr3.seg0_hdr (by norm_num) (by norm_num) (by norm_num)
  have h1 : DiscreteRangeOK true true ((147 : ℝ) / 200) (43 / 500) (47 / 500) :=
    markedSeg_range CertTwoBr3.seg1_ok CertTwoBr3.seg1_hdr (by norm_num) (by norm_num) (by norm_num)
  have h2 : DiscreteRangeOK true true ((147 : ℝ) / 200) (47 / 500) (11 / 100) :=
    markedSeg_range CertTwoBr3.seg2_ok CertTwoBr3.seg2_hdr (by norm_num) (by norm_num) (by norm_num)
  exact discreteRangeOK_trans (discreteRangeOK_trans (h0) h1) h2

private theorem range_two_br4 : DiscreteRangeOK true true ((151 : ℝ) / 200) (11 / 100) (3 / 20) := by
  have h0 : DiscreteRangeOK true true ((151 : ℝ) / 200) (11 / 100) (3 / 25) :=
    markedSeg_range CertTwoBr4.seg0_ok CertTwoBr4.seg0_hdr (by norm_num) (by norm_num) (by norm_num)
  have h1 : DiscreteRangeOK true true ((151 : ℝ) / 200) (3 / 25) (13 / 100) :=
    markedSeg_range CertTwoBr4.seg1_ok CertTwoBr4.seg1_hdr (by norm_num) (by norm_num) (by norm_num)
  have h2 : DiscreteRangeOK true true ((151 : ℝ) / 200) (13 / 100) (3 / 20) :=
    markedSeg_range CertTwoBr4.seg2_ok CertTwoBr4.seg2_hdr (by norm_num) (by norm_num) (by norm_num)
  exact discreteRangeOK_trans (discreteRangeOK_trans (h0) h1) h2

private theorem range_two_br5 : DiscreteRangeOK true true ((154 : ℝ) / 200) (3 / 20) (1 / 5) := by
  have h0 : DiscreteRangeOK true true ((154 : ℝ) / 200) (3 / 20) (4 / 25) :=
    markedSeg_range CertTwoBr5.seg0_ok CertTwoBr5.seg0_hdr (by norm_num) (by norm_num) (by norm_num)
  have h1 : DiscreteRangeOK true true ((154 : ℝ) / 200) (4 / 25) (9 / 50) :=
    markedSeg_range CertTwoBr5.seg1_ok CertTwoBr5.seg1_hdr (by norm_num) (by norm_num) (by norm_num)
  have h2 : DiscreteRangeOK true true ((154 : ℝ) / 200) (9 / 50) (39 / 200) :=
    markedSeg_range CertTwoBr5.seg2_ok CertTwoBr5.seg2_hdr (by norm_num) (by norm_num) (by norm_num)
  have h3 : DiscreteRangeOK true true ((154 : ℝ) / 200) (39 / 200) (1 / 5) :=
    markedSeg_range CertTwoBr5.seg3_ok CertTwoBr5.seg3_hdr (by norm_num) (by norm_num) (by norm_num)
  exact discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (h0) h1) h2) h3

private theorem range_two_br6 : DiscreteRangeOK true true ((158 : ℝ) / 200) (1 / 5) (49 / 200) := by
  have h0 : DiscreteRangeOK true true ((158 : ℝ) / 200) (1 / 5) (107 / 500) :=
    markedSeg_range CertTwoBr6.seg0_ok CertTwoBr6.seg0_hdr (by norm_num) (by norm_num) (by norm_num)
  have h1 : DiscreteRangeOK true true ((158 : ℝ) / 200) (107 / 500) (43 / 200) :=
    markedSeg_range CertTwoBr6.seg1_ok CertTwoBr6.seg1_hdr (by norm_num) (by norm_num) (by norm_num)
  have h2 : DiscreteRangeOK true true ((158 : ℝ) / 200) (43 / 200) (49 / 200) :=
    markedSeg_range CertTwoBr6.seg2_ok CertTwoBr6.seg2_hdr (by norm_num) (by norm_num) (by norm_num)
  exact discreteRangeOK_trans (discreteRangeOK_trans (h0) h1) h2

private theorem range_two_br7 : DiscreteRangeOK true true ((160 : ℝ) / 200) (49 / 200) (17 / 50) := by
  have h0 : DiscreteRangeOK true true ((160 : ℝ) / 200) (49 / 200) (1 / 4) :=
    markedSeg_range CertTwoBr7.seg0_ok CertTwoBr7.seg0_hdr (by norm_num) (by norm_num) (by norm_num)
  have h1 : DiscreteRangeOK true true ((160 : ℝ) / 200) (1 / 4) (29 / 100) :=
    markedSeg_range CertTwoBr7.seg1_ok CertTwoBr7.seg1_hdr (by norm_num) (by norm_num) (by norm_num)
  have h2 : DiscreteRangeOK true true ((160 : ℝ) / 200) (29 / 100) (3 / 10) :=
    markedSeg_range CertTwoBr7.seg2_ok CertTwoBr7.seg2_hdr (by norm_num) (by norm_num) (by norm_num)
  have h3 : DiscreteRangeOK true true ((160 : ℝ) / 200) (3 / 10) (8 / 25) :=
    markedSeg_range CertTwoBr7.seg3_ok CertTwoBr7.seg3_hdr (by norm_num) (by norm_num) (by norm_num)
  have h4 : DiscreteRangeOK true true ((160 : ℝ) / 200) (8 / 25) (17 / 50) :=
    markedSeg_range CertTwoBr7.seg4_ok CertTwoBr7.seg4_hdr (by norm_num) (by norm_num) (by norm_num)
  exact discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (h0) h1) h2) h3) h4

set_option maxHeartbeats 800000 in
private theorem range_single_br7 : DiscreteRangeOK false true ((160 : ℝ) / 200) (17 / 50) (33 / 50) := by
  have h0 : DiscreteRangeOK false true ((160 : ℝ) / 200) (17 / 50) (43 / 125) :=
    markedSeg_range CertSingleBr7a.seg0_ok CertSingleBr7a.seg0_hdr (by norm_num) (by norm_num) (by norm_num)
  have h1 : DiscreteRangeOK false true ((160 : ℝ) / 200) (43 / 125) (71 / 200) :=
    markedSeg_range CertSingleBr7a.seg1_ok CertSingleBr7a.seg1_hdr (by norm_num) (by norm_num) (by norm_num)
  have h2 : DiscreteRangeOK false true ((160 : ℝ) / 200) (71 / 200) (41 / 100) :=
    markedSeg_range CertSingleBr7a.seg2_ok CertSingleBr7a.seg2_hdr (by norm_num) (by norm_num) (by norm_num)
  have h3 : DiscreteRangeOK false true ((160 : ℝ) / 200) (41 / 100) (43 / 100) :=
    markedSeg_range CertSingleBr7a.seg3_ok CertSingleBr7a.seg3_hdr (by norm_num) (by norm_num) (by norm_num)
  have h4 : DiscreteRangeOK false true ((160 : ℝ) / 200) (43 / 100) (12 / 25) :=
    markedSeg_range CertSingleBr7a.seg4_ok CertSingleBr7a.seg4_hdr (by norm_num) (by norm_num) (by norm_num)
  have h5 : DiscreteRangeOK false true ((160 : ℝ) / 200) (12 / 25) (97 / 200) :=
    markedSeg_range CertSingleBr7a.seg5_ok CertSingleBr7a.seg5_hdr (by norm_num) (by norm_num) (by norm_num)
  have h6 : DiscreteRangeOK false true ((160 : ℝ) / 200) (97 / 200) (63 / 125) :=
    markedSeg_range CertSingleBr7b.seg6_ok CertSingleBr7b.seg6_hdr (by norm_num) (by norm_num) (by norm_num)
  have h7 : DiscreteRangeOK false true ((160 : ℝ) / 200) (63 / 125) (107 / 200) :=
    markedSeg_range CertSingleBr7b.seg7_ok CertSingleBr7b.seg7_hdr (by norm_num) (by norm_num) (by norm_num)
  have h8 : DiscreteRangeOK false true ((160 : ℝ) / 200) (107 / 200) (57 / 100) :=
    markedSeg_range CertSingleBr7b.seg8_ok CertSingleBr7b.seg8_hdr (by norm_num) (by norm_num) (by norm_num)
  have h9 : DiscreteRangeOK false true ((160 : ℝ) / 200) (57 / 100) (59 / 100) :=
    markedSeg_range CertSingleBr7b.seg9_ok CertSingleBr7b.seg9_hdr (by norm_num) (by norm_num) (by norm_num)
  have h10 : DiscreteRangeOK false true ((160 : ℝ) / 200) (59 / 100) (121 / 200) :=
    markedSeg_range CertSingleBr7b.seg10_ok CertSingleBr7b.seg10_hdr (by norm_num) (by norm_num) (by norm_num)
  have h11 : DiscreteRangeOK false true ((160 : ℝ) / 200) (121 / 200) (33 / 50) :=
    markedSeg_range CertSingleBr7b.seg11_ok CertSingleBr7b.seg11_hdr (by norm_num) (by norm_num) (by norm_num)
  exact discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (discreteRangeOK_trans (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11

end ClmE2Glue

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_e2 : S_clm_e2 := by
  intro t ht0 htM V _ _ d i hd hdi hriv
  dsimp only
  have htM' : t ≤ 33 / 50 := by
    have : sec7M = 33 / 50 := by norm_num [sec7M, sec7MQ]
    linarith
  constructor
  · have hdel : sec7Delta = (98 : ℝ) / 200 := by
      norm_num [sec7Delta, sec7DeltaQ]
    rw [hdel]
    exact Proof_clm_e2.meshTestPasses_of_discrete t ht0 htM d i hd hdi hriv false ((98 : ℝ) / 200)
      (fun hlt q hq => range_two_unm t ⟨ht0.le, hlt.le⟩ q hq)
      (fun hge q hq => range_single_unm t ⟨hge, htM'⟩ q hq)
  · intro j hj
    unfold sec7BandClosed at hj
    fin_cases j
    · simp only [sec7Table] at hj ⊢
      norm_num at hj
      rw [show (((630 / 1000 : ℚ) : ℝ)) = (126 : ℝ) / 200 by norm_num]
      exact Proof_clm_e2.meshTestPasses_of_discrete t ht0 htM d i hd hdi hriv true ((126 : ℝ) / 200)
        (fun _ q hq => range_two_br0 t ⟨by linarith, by linarith⟩ q hq)
        (fun hge => by linarith)
    · simp only [sec7Table] at hj ⊢
      norm_num at hj
      rw [show (((670 / 1000 : ℚ) : ℝ)) = (134 : ℝ) / 200 by norm_num]
      exact Proof_clm_e2.meshTestPasses_of_discrete t ht0 htM d i hd hdi hriv true ((134 : ℝ) / 200)
        (fun _ q hq => range_two_br1 t ⟨by linarith, by linarith⟩ q hq)
        (fun hge => by linarith)
    · simp only [sec7Table] at hj ⊢
      norm_num at hj
      rw [show (((700 / 1000 : ℚ) : ℝ)) = (140 : ℝ) / 200 by norm_num]
      exact Proof_clm_e2.meshTestPasses_of_discrete t ht0 htM d i hd hdi hriv true ((140 : ℝ) / 200)
        (fun _ q hq => range_two_br2 t ⟨by linarith, by linarith⟩ q hq)
        (fun hge => by linarith)
    · simp only [sec7Table] at hj ⊢
      norm_num at hj
      rw [show (((735 / 1000 : ℚ) : ℝ)) = (147 : ℝ) / 200 by norm_num]
      exact Proof_clm_e2.meshTestPasses_of_discrete t ht0 htM d i hd hdi hriv true ((147 : ℝ) / 200)
        (fun _ q hq => range_two_br3 t ⟨by linarith, by linarith⟩ q hq)
        (fun hge => by linarith)
    · simp only [sec7Table] at hj ⊢
      norm_num at hj
      rw [show (((755 / 1000 : ℚ) : ℝ)) = (151 : ℝ) / 200 by norm_num]
      exact Proof_clm_e2.meshTestPasses_of_discrete t ht0 htM d i hd hdi hriv true ((151 : ℝ) / 200)
        (fun _ q hq => range_two_br4 t ⟨by linarith, by linarith⟩ q hq)
        (fun hge => by linarith)
    · simp only [sec7Table] at hj ⊢
      norm_num at hj
      rw [show (((770 / 1000 : ℚ) : ℝ)) = (154 : ℝ) / 200 by norm_num]
      exact Proof_clm_e2.meshTestPasses_of_discrete t ht0 htM d i hd hdi hriv true ((154 : ℝ) / 200)
        (fun _ q hq => range_two_br5 t ⟨by linarith, by linarith⟩ q hq)
        (fun hge => by linarith)
    · simp only [sec7Table] at hj ⊢
      norm_num at hj
      rw [show (((790 / 1000 : ℚ) : ℝ)) = (158 : ℝ) / 200 by norm_num]
      exact Proof_clm_e2.meshTestPasses_of_discrete t ht0 htM d i hd hdi hriv true ((158 : ℝ) / 200)
        (fun _ q hq => range_two_br6 t ⟨by linarith, by linarith⟩ q hq)
        (fun hge => by linarith)
    · simp only [sec7Table] at hj ⊢
      norm_num at hj
      rw [show (((800 / 1000 : ℚ) : ℝ)) = (160 : ℝ) / 200 by norm_num]
      exact Proof_clm_e2.meshTestPasses_of_discrete t ht0 htM d i hd hdi hriv true ((160 : ℝ) / 200)
        (fun hlt q hq => range_two_br7 t ⟨by linarith, hlt.le⟩ q hq)
        (fun hge q hq => range_single_br7 t ⟨hge, htM'⟩ q hq)

end UL
