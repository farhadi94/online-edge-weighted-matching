import UL.Def.def_sec7_constants
import UL.Proof.clm_e3.CertAll
set_option autoImplicit false

namespace UL.Proof_clm_e3

set_option maxHeartbeats 800000 in
lemma seg_of_band (bi : Fin 8) {t : ℝ} (ht_mem : sec7BandClosed bi t) :
    ∃ (kNum etaNum wNum alR beR t0n t0d t1n t1d : Nat) (sc : SegCert),
      ((sec7Table bi).kappa : ℝ) = (kNum : ℝ) / 1000 ∧
      ((sec7Table bi).eta : ℝ) = (etaNum : ℝ) / 1000 ∧
      (t0n : ℝ) / (t0d : ℝ) ≤ t ∧ t ≤ (t1n : ℝ) / (t1d : ℝ) ∧
      checkSeg kNum etaNum wNum alR beR t0n t0d t1n t1d sc = true := by
  rcases ht_mem with ⟨hlo, hhi⟩
  fin_cases bi
  · simp only [sec7Table] at hlo hhi ⊢
    norm_num at hlo hhi
    by_cases hc0 : t ≤ (8 : ℝ) / (483 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_0_0
      exact ⟨630, 600, 320, bandAlR0, bandBeR0, 0, 1, 8, 483, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    · obtain ⟨sc, hsc⟩ := ok_0_1
      exact ⟨630, 600, 320, bandAlR0, bandBeR0, 8, 483, 1, 50, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
  · simp only [sec7Table] at hlo hhi ⊢
    norm_num at hlo hhi
    by_cases hc0 : t ≤ (1 : ℝ) / (31 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_1_0
      exact ⟨670, 450, 300, bandAlR1, bandBeR1, 1, 50, 1, 31, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc1 : t ≤ (7 : ℝ) / (197 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_1_1
      exact ⟨670, 450, 300, bandAlR1, bandBeR1, 1, 31, 7, 197, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc2 : t ≤ (1 : ℝ) / (25 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_1_2
      exact ⟨670, 450, 300, bandAlR1, bandBeR1, 7, 197, 1, 25, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc3 : t ≤ (9 : ℝ) / (200 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_1_3
      exact ⟨670, 450, 300, bandAlR1, bandBeR1, 1, 25, 9, 200, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc4 : t ≤ (6 : ℝ) / (125 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_1_4
      exact ⟨670, 450, 300, bandAlR1, bandBeR1, 9, 200, 6, 125, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    · obtain ⟨sc, hsc⟩ := ok_1_5
      exact ⟨670, 450, 300, bandAlR1, bandBeR1, 6, 125, 1, 20, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
  · simp only [sec7Table] at hlo hhi ⊢
    norm_num at hlo hhi
    by_cases hc0 : t ≤ (7 : ℝ) / (107 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_2_0
      exact ⟨700, 300, 280, bandAlR2, bandBeR2, 1, 20, 7, 107, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc1 : t ≤ (2 : ℝ) / (27 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_2_1
      exact ⟨700, 300, 280, bandAlR2, bandBeR2, 7, 107, 2, 27, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    · obtain ⟨sc, hsc⟩ := ok_2_2
      exact ⟨700, 300, 280, bandAlR2, bandBeR2, 2, 27, 2, 25, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
  · simp only [sec7Table] at hlo hhi ⊢
    norm_num at hlo hhi
    by_cases hc0 : t ≤ (17 : ℝ) / (200 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_3_0
      exact ⟨735, 0, 250, bandAlR3, bandBeR3, 2, 25, 17, 200, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc1 : t ≤ (9 : ℝ) / (100 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_3_1
      exact ⟨735, 0, 250, bandAlR3, bandBeR3, 17, 200, 9, 100, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc2 : t ≤ (19 : ℝ) / (200 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_3_2
      exact ⟨735, 0, 250, bandAlR3, bandBeR3, 9, 100, 19, 200, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc3 : t ≤ (3 : ℝ) / (31 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_3_3
      exact ⟨735, 0, 250, bandAlR3, bandBeR3, 19, 200, 3, 31, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc4 : t ≤ (1 : ℝ) / (10 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_3_4
      exact ⟨735, 0, 250, bandAlR3, bandBeR3, 3, 31, 1, 10, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    · obtain ⟨sc, hsc⟩ := ok_3_5
      exact ⟨735, 0, 250, bandAlR3, bandBeR3, 1, 10, 11, 100, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
  · simp only [sec7Table] at hlo hhi ⊢
    norm_num at hlo hhi
    by_cases hc0 : t ≤ (237 : ℝ) / (1937 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_4_0
      exact ⟨755, 0, 210, bandAlR4, bandBeR4, 11, 100, 237, 1937, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc1 : t ≤ (7 : ℝ) / (57 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_4_1
      exact ⟨755, 0, 210, bandAlR4, bandBeR4, 237, 1937, 7, 57, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc2 : t ≤ (13 : ℝ) / (100 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_4_2
      exact ⟨755, 0, 210, bandAlR4, bandBeR4, 7, 57, 13, 100, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc3 : t ≤ (7 : ℝ) / (50 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_4_3
      exact ⟨755, 0, 210, bandAlR4, bandBeR4, 13, 100, 7, 50, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc4 : t ≤ (189 : ℝ) / (1289 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_4_4
      exact ⟨755, 0, 210, bandAlR4, bandBeR4, 7, 50, 189, 1289, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    · obtain ⟨sc, hsc⟩ := ok_4_5
      exact ⟨755, 0, 210, bandAlR4, bandBeR4, 189, 1289, 3, 20, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
  · simp only [sec7Table] at hlo hhi ⊢
    norm_num at hlo hhi
    by_cases hc0 : t ≤ (83 : ℝ) / (483 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_5_0
      exact ⟨770, 0, 170, bandAlR5, bandBeR5, 3, 20, 83, 483, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc1 : t ≤ (187 : ℝ) / (1087 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_5_1
      exact ⟨770, 0, 170, bandAlR5, bandBeR5, 83, 483, 187, 1087, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc2 : t ≤ (9 : ℝ) / (50 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_5_2
      exact ⟨770, 0, 170, bandAlR5, bandBeR5, 187, 1087, 9, 50, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc3 : t ≤ (19 : ℝ) / (100 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_5_3
      exact ⟨770, 0, 170, bandAlR5, bandBeR5, 9, 50, 19, 100, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc4 : t ≤ (39 : ℝ) / (200 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_5_4
      exact ⟨770, 0, 170, bandAlR5, bandBeR5, 19, 100, 39, 200, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    · obtain ⟨sc, hsc⟩ := ok_5_5
      exact ⟨770, 0, 170, bandAlR5, bandBeR5, 39, 200, 1, 5, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
  · simp only [sec7Table] at hlo hhi ⊢
    norm_num at hlo hhi
    by_cases hc0 : t ≤ (7 : ℝ) / (32 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_6_0
      exact ⟨790, 0, 120, bandAlR6, bandBeR6, 1, 5, 7, 32, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc1 : t ≤ (22 : ℝ) / (97 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_6_1
      exact ⟨790, 0, 120, bandAlR6, bandBeR6, 7, 32, 22, 97, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc2 : t ≤ (6 : ℝ) / (25 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_6_2
      exact ⟨790, 0, 120, bandAlR6, bandBeR6, 22, 97, 6, 25, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    · obtain ⟨sc, hsc⟩ := ok_6_3
      exact ⟨790, 0, 120, bandAlR6, bandBeR6, 6, 25, 49, 200, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
  · simp only [sec7Table] at hlo hhi ⊢
    norm_num at hlo hhi
    by_cases hc0 : t ≤ (1 : ℝ) / (4 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_7_0
      exact ⟨800, 0, 0, bandAlR7, bandBeR7, 49, 200, 1, 4, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc1 : t ≤ (3 : ℝ) / (10 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_7_1
      exact ⟨800, 0, 0, bandAlR7, bandBeR7, 1, 4, 3, 10, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc2 : t ≤ (7 : ℝ) / (20 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_7_2
      exact ⟨800, 0, 0, bandAlR7, bandBeR7, 3, 10, 7, 20, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc3 : t ≤ (2 : ℝ) / (5 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_7_3
      exact ⟨800, 0, 0, bandAlR7, bandBeR7, 7, 20, 2, 5, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc4 : t ≤ (9 : ℝ) / (20 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_7_4
      exact ⟨800, 0, 0, bandAlR7, bandBeR7, 2, 5, 9, 20, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc5 : t ≤ (1 : ℝ) / (2 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_7_5
      exact ⟨800, 0, 0, bandAlR7, bandBeR7, 9, 20, 1, 2, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc6 : t ≤ (11 : ℝ) / (20 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_7_6
      exact ⟨800, 0, 0, bandAlR7, bandBeR7, 1, 2, 11, 20, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc7 : t ≤ (3 : ℝ) / (5 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_7_7
      exact ⟨800, 0, 0, bandAlR7, bandBeR7, 11, 20, 3, 5, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    by_cases hc8 : t ≤ (13 : ℝ) / (20 : ℝ)
    · obtain ⟨sc, hsc⟩ := ok_7_8
      exact ⟨800, 0, 0, bandAlR7, bandBeR7, 3, 5, 13, 20, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩
    · obtain ⟨sc, hsc⟩ := ok_7_9
      exact ⟨800, 0, 0, bandAlR7, bandBeR7, 13, 20, 33, 50, sc, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith, hsc⟩

lemma sec7M_eq : sec7M = (66 : ℝ) / 100 := by
  norm_num [sec7M, sec7MQ]

lemma sec7BandOf_closed {t : ℝ} (ht0 : 0 ≤ t) (htM : t ≤ sec7M) :
    sec7BandClosed (sec7BandOf t) t := by
  rw [sec7M_eq] at htM
  unfold sec7BandClosed sec7BandOf
  split_ifs <;> simp only [sec7Table] at * <;> norm_num at * <;> exact ⟨by linarith, by linarith⟩

end UL.Proof_clm_e3
