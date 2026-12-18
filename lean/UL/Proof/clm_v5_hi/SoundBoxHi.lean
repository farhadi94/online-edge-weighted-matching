import UL.Stmt.clm_v5_hi
import UL.Stmt.clm_e1_hi
import UL.Stmt.lem_7_1_hi
import UL.Stmt.clm_z_eta_coincides_z0
import UL.Stmt.clm_special_lists_majorize
import UL.Proof.clm_v5.SoundBox
import UL.Proof.clm_v5.SoundAux
import UL.Proof.clm_v5.SoundCell
import UL.Stmt.clm_v3
import UL.Proof.clm_d_appE.Transfer
set_option autoImplicit false

/-! # (V5) at exactly `γ = 0.60001` from the checker's certificate

The checker verifies the fixed boxes at the price `p ≥ B(t)` given by the chord of `B` rounded up.
At `γ = 0.6` the gap `0.60001 - 0.6` pays for lowering `p` to `B(t)` (`price_margin`).  Here we use
convexity instead (Remark 5.5): the marked continuation test at `δ t` passes by (E1), transferred
from the single-rival list to the worst-case list by Lemma 7.1(a), and `δ t ≤ B(t) ≤ p`. -/

namespace UL.Proof_clm_v5

open UL MeasureTheory Proof_clm_d_main

theorem appEGamma_eq_gammaChk : gammaChk = appEGamma := rfl

lemma rivalProfile_mem_simplex {t : ℝ} (ht0 : 0 < t) {r : List ℝ} (hr : ∀ x ∈ r, 0 < x)
    (hsum : r.sum = 1 - t) {m : ℕ} (hm : r.length ≤ m) :
    rivalProfile t r m ∈ stdSimplex ℝ (Option (Fin m)) := by
  constructor
  · intro v
    cases v with
    | none => exact ht0.le
    | some v =>
      simp only [rivalProfile]
      by_cases hvl : v.1 < r.length
      · rw [List.getD_eq_getElem _ _ hvl]; exact (hr _ (List.getElem_mem _)).le
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hvl)]
  · rw [Fintype.sum_option]
    simp only [rivalProfile]
    rw [Fin.sum_univ_eq_sum_range (fun j => r.getD j 0) m, SB.sum_getD_range r m hm, hsum]
    ring

/-- The marked continuation test at the benchmark `δ t`, on every rival list. -/
theorem delta_passes (h_clm_v1 : S_clm_v1) (h_clm_e1_hi : S_clm_e1_hi)
    (h_lem_7_1_hi : S_lem_7_1_hi) (h_zeta : S_clm_z_eta_coincides_z0)
    (h_spec : S_clm_special_lists_majorize)
    {t : ℝ} (ht0 : 0 < t) (htM : t ≤ sec7M) {m : ℕ} (d : Option (Fin m) → ℝ)
    (hd : d ∈ stdSimplex ℝ (Option (Fin m))) (hdt : d none = t) :
    meshTestPassesWithGamma appEGamma paperCostTable none d
      (fun π => smoothedControl t (predecessorMass d π.precedes none) (sec7Eta t))
      (sec7Delta * t) (1 - sec7Delta * t) 1 := by
  have hM1 : sec7M < 1 := by norm_num [sec7M, sec7MQ]
  have ht1 : t ≤ 1 := by linarith
  have hδ0 : 0 ≤ sec7Delta * t := mul_nonneg (by norm_num [sec7Delta, sec7DeltaQ]) ht0.le
  have hδ1 : sec7Delta * t ≤ 1 := by
    have : sec7Delta ≤ 1 := by norm_num [sec7Delta, sec7DeltaQ]
    nlinarith
  have hW : 0 ≤ 1 - t := by linarith
  subst hdt
  have hsr := isRivalList_singleRivalList hW
  have h71 := AppE.Proof_clm_d_main.lem71_marked_down h_lem_7_1_hi paperCostTable h_clm_v1
    d hd none ht0 (singleRivalList (1 - d none)) hsr
    ((h_spec (1 - d none) hW).1 (rivalList d none) (isRivalList_of_simplex hd none))
    (sec7Eta (d none)) (validSmoothingParam_sec7Eta _)
    (sec7Delta * d none) (1 - sec7Delta * d none) ⟨hδ0, hδ1, by linarith, le_rfl⟩
  obtain ⟨hdStar, hfiltStar⟩ := dStar_pos_props ht0.le (singleRivalList (1 - d none)) hsr
  apply h71
  have he := (AppE.Proof_clm_d_main.e1_down h_clm_e1_hi).1 (d none) ht0 ht1 _ none hdStar rfl
    hfiltStar (1 - sec7Delta * d none) (by simp) 1 (by simp)
  refine (AppE.Proof_clm_d_main.meshTestPasses_congr_Z (fun πStar r' _ => ?_)).mp he
  exact (zeta_single_down h_zeta ht0 htM _ none πStar hfiltStar).symm ▸ rfl

/-- The fixed-box test at one `t` from one law whose widths are all positive at `t`, at the
checker's own target. -/
theorem law_passes_hi (h_clm_v1 : S_clm_v1) (h_clm_e1_hi : S_clm_e1_hi)
    (h_lem_7_1_hi : S_lem_7_1_hi) (h_zeta : S_clm_z_eta_coincides_z0)
    (h_spec : S_clm_special_lists_majorize)
    (box : ClmV3.FixedBox) (hv : box.Valid) (a b : ℚ)
    (hcons : (a, b) ∈ (boxCuts box).zip (boxCuts box).tail)
    (hWF : (boxLawQ box a b).WellFormed) (hseg : BoxSegOK box (boxLawQ box a b))
    (hcore : CoreConclusion gammaChk (boxLawQ box a b))
    (t : ℝ) (hta : (a : ℝ) ≤ t) (htb : t ≤ b) (ht0 : 0 < t)
    (hpos : ∀ w ∈ (boxLawQ box a b).widths, 0 < (boxLawQ box a b).interp w t)
    (heta : sec7Eta t = sec7Eta b) :
    ∀ m : ℕ, (SB.rPosOf box t).length ≤ m →
      meshTestPassesWithGamma appEGamma paperCostTable none (rivalProfile t (SB.rPosOf box t) m)
        (fun π => smoothedControl t (alg1PredMass (rivalProfile t (SB.rPosOf box t) m) π none)
          (sec7Eta t))
        ((SB.fbx box).priceCurve t) (1 - (SB.fbx box).priceCurve t) 1 := by
  intro m hm
  set L := boxLawQ box a b with hL
  have hab : a < b := hWF.2.1
  have hperm : (L.listAt t).Perm (SB.rPosOf box t) :=
    SB.listAt_perm box hv a b hcons hWF t hta htb ht0 hpos
  obtain ⟨ι, hι, hprof⟩ := SB.lawProfile_eq L (SB.rPosOf box t) t hperm m hm
  have hc := hcore t hta htb ht0 m ι hι
  have hetaL : ((L.eta : ℚ) : ℝ) = sec7Eta t := by
    rw [heta]; exact SB.etaOfHi_cast' b
  rw [hprof, hetaL] at hc
  -- the chord price lies above the price curve
  have hg := SB.boxCuts_pairwise box
  have hbtop : b ≤ boxTop box := (SB.boxCuts_bounds box hv b (SB.zip_mem_snd hcons)).2
  have hkink : ∀ c : ℚ, 0 < c → (c < boxTop box → c ∈ boxCuts box) → c ≤ a ∨ b ≤ c := by
    intro c hc0 hcm
    by_cases hct : c < boxTop box
    · exact SB.zip_between _ hg _ hcons c (hcm hct)
    · right; push_neg at hct; exact hbtop.trans hct
  have hvh : 0 < box.h := hv.1
  have hh := hkink box.h hvh
    (fun h => (SB.mem_boxCuts box _).2 (Or.inr (Or.inr ⟨by simp, hvh, h⟩)))
  have hH := hkink box.H_minus (lt_of_lt_of_le hvh hv.2.1)
    (fun h => (SB.mem_boxCuts box _).2
      (Or.inr (Or.inr ⟨by simp, lt_of_lt_of_le hvh hv.2.1, h⟩)))
  have hBp : (SB.fbx box).priceCurve t ≤ L.price t :=
    (SB.price_margin box hv a b hab hseg hh hH t hta htb ht0).1
  have hδB : sec7Delta * t ≤ (SB.fbx box).priceCurve t := by
    rw [SB.priceCurve_eq]
    have : sec7Delta = 49 / 100 := by norm_num [sec7Delta, sec7DeltaQ]
    rw [this]; exact le_max_left _ _
  -- the profile is a probability vector
  have hrpos : ∀ x ∈ SB.rPosOf box t, 0 < x := by
    intro x hx
    unfold SB.rPosOf at hx
    simpa using (List.mem_filter.1 hx).2
  have hsum : (SB.rPosOf box t).sum = 1 - t := by
    rw [← hperm.sum_eq]; exact SB.listAt_sum L hWF t
  have hbR : (b : ℝ) ≤ 66 / 100 := by
    have h := (Rat.cast_le (K := ℝ)).2 hWF.2.2.1; push_cast at h; exact h
  have htM : t ≤ sec7M := by
    have : sec7M = 66 / 100 := by norm_num [sec7M, sec7MQ]
    rw [this]; linarith
  have hfee : ((L.fee : ℚ) : ℝ) = 0 := by simp [hL, boxLawQ]
  have h1 : meshTestPassesWithGamma appEGamma paperCostTable none
      (rivalProfile t (SB.rPosOf box t) m)
      (fun π => smoothedControl t (alg1PredMass (rivalProfile t (SB.rPosOf box t) m) π none)
        (sec7Eta t)) (L.price t) (1 - L.price t) 1 := by
    rw [← appEGamma_eq_gammaChk]
    refine meshTestPassesWithGamma_of_surplus_zero _ _ _ _ ?_
    simpa only [hfee, zero_mul] using hc
  have h0 := delta_passes h_clm_v1 h_clm_e1_hi h_lem_7_1_hi h_zeta h_spec ht0 htM
    (rivalProfile t (SB.rPosOf box t) m) (rivalProfile_mem_simplex ht0 hrpos hsum hm) rfl
  simp only [← alg1PredMass_eq_predecessorMass] at h0
  exact AppE.Proof_clm_d_main.meshTestPasses_segment_cont hδB hBp h0 h1

theorem fixedBoxPassesHi_of_core (h_clm_v1 : S_clm_v1) (h_clm_e1_hi : S_clm_e1_hi)
    (h_lem_7_1_hi : S_lem_7_1_hi) (h_zeta : S_clm_z_eta_coincides_z0)
    (h_spec : S_clm_special_lists_majorize)
    (box : ClmV3.FixedBox) (hvalid : box.Valid)
    (hlaws : ∀ L ∈ boxLawsQ box, L.WellFormed ∧ BoxSegOK box L ∧ CoreConclusion gammaChk L) :
    ClmV5.fixedBoxPassesHi box := by
  have LP := law_passes_hi h_clm_v1 h_clm_e1_hi h_lem_7_1_hi h_zeta h_spec box hvalid
  unfold ClmV5.fixedBoxPassesHi
  intro fb t ht0 httop
  have htop : t ≤ (boxTop box : ℝ) := by
    unfold boxTop; push_cast
    simpa [fb, sec7M, sec7MQ, ClmV5.toFixedBox] using httop
  show ∀ m : ℕ, (SB.rPosOf box t).length ≤ m → _
  set g := boxCuts box with hgdef
  have hg := SB.boxCuts_pairwise box
  have h0 : (0 : ℚ) ∈ g := (SB.mem_boxCuts box 0).2 (Or.inl rfl)
  have htopm : boxTop box ∈ g := (SB.mem_boxCuts box _).2 (Or.inr (Or.inl rfl))
  have hlawmem : ∀ a b : ℚ, (a, b) ∈ g.zip g.tail → boxLawQ box a b ∈ boxLawsQ box :=
    fun a b h => List.mem_map_of_mem (f := fun p : ℚ × ℚ => boxLawQ box p.1 p.2) h
  obtain ⟨⟨a, b⟩, hcons, hat, htb⟩ :=
    SB.chain_exists g hg 0 (boxTop box) h0 htopm t (by simpa using ht0) htop
  simp only at hat htb
  obtain ⟨hWF, hseg, hcore⟩ := hlaws _ (hlawmem a b hcons)
  have hab : a < b := hWF.2.1
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have hband := (SB.consecutive_structure box hvalid a b hcons hab).1
  have heta := SB.eta_band a b t hband hat.le htb (Or.inl hat)
  by_cases hlt : t < b
  · -- `t` inside `(a, b)`: every listed width is positive
    refine LP a b hcons hWF hseg hcore t hat.le htb ht0 ?_ heta
    intro w hw
    have hnn := hWF.2.2.2.1 w hw
    exact SB.interp_pos_interior _ w t hat hlt hnn.1 hnn.2 (SB.mem_boxWidths box a b w hw).2
  have htb' : t = b := le_antisymm htb (not_lt.1 hlt)
  by_cases hall : ∀ w ∈ (boxLawQ box a b).widths, 0 < w.2
  · -- `t = b` and every width is positive at `b`
    refine LP a b hcons hWF hseg hcore t hat.le htb ht0 ?_ heta
    intro w hw
    rw [htb']
    have := SB.interp_hi (boxLawQ box a b) habR w
    simp only [boxLawQ] at this ⊢
    rw [this]
    exact_mod_cast hall w hw
  · -- some width vanishes at `b`: `b` is neither `top` nor a smoothing breakpoint,
    -- and we use the next law `[b, b']`
    have hnb : ¬ (b = boxTop box ∨ b = 2 / 100 ∨ b = 5 / 100 ∨ b = 8 / 100) :=
      fun h => hall (hseg.1 h)
    have hbtop : b < boxTop box :=
      lt_of_le_of_ne (SB.boxCuts_bounds box hvalid b (SB.zip_mem_snd hcons)).2
        (fun h => hnb (Or.inl h))
    obtain ⟨b', hcons'⟩ :=
      SB.zip_next g hg b (boxTop box) (SB.zip_mem_snd hcons) htopm hbtop
    obtain ⟨hWF', hseg', hcore'⟩ := hlaws _ (hlawmem b b' hcons')
    have hbb : b < b' := hWF'.2.1
    have hbbR : (b : ℝ) < b' := by exact_mod_cast hbb
    have hband' := (SB.consecutive_structure box hvalid b b' hcons' hbb).1
    have hcast : ∀ c : ℚ, (b : ℝ) = (c : ℝ) → b = c := fun c h => by exact_mod_cast h
    have hnbR : (b : ℝ) ≠ 2 / 100 ∧ (b : ℝ) ≠ 5 / 100 ∧ (b : ℝ) ≠ 8 / 100 := by
      refine ⟨fun h => hnb (Or.inr (Or.inl (hcast _ (by rw [h]; norm_num)))),
        fun h => hnb (Or.inr (Or.inr (Or.inl (hcast _ (by rw [h]; norm_num))))),
        fun h => hnb (Or.inr (Or.inr (Or.inr (hcast _ (by rw [h]; norm_num)))))⟩
    have heta' := SB.eta_band b b' t hband' htb'.ge (htb'.le.trans hbbR.le) (Or.inr hnbR)
    refine LP b b' hcons' hWF' hseg' hcore' t htb'.ge
      (htb'.le.trans hbbR.le) ht0 ?_ heta'
    intro w hw
    rw [htb']
    have := SB.interp_lo (boxLawQ box b b') w
    simp only [boxLawQ] at this ⊢
    rw [this]
    exact_mod_cast SB.widths_pos_lo box hvalid b b' hcons' hbb hWF' w hw

theorem auxSegPassesHi_of_core (small : Bool) (seg : ClmV5.AuxSeg) (line : String)
    (hparse : ClmV5.parseLine line = some seg) (hrow : AuxRowOK seg)
    (hW : (auxLawQ small seg).WellFormed)
    (hcore : CoreConclusion gammaChk (auxLawQ small seg)) :
    ClmV5.auxSegPassesHi (if small then smallTriple else bankTriple) seg := by
  have _hp := parseLine_spec hparse
  set L := auxLawQ small seg with hL
  have hlhQ : L.lo < L.hi := hW.2.1
  have hlh : (L.lo : ℝ) < L.hi := by exact_mod_cast hlhQ
  intro t ht htpos
  have hlo : (L.lo : ℝ) ≤ t := by rw [hL, auxLawQ_lo_cast]; exact ht.1
  have hhi : t ≤ (L.hi : ℝ) := by rw [hL, auxLawQ_hi_cast]; exact ht.2
  have hlist : L.listAt t = rlist small seg t := listAt_auxLawQ small seg hrow hlh t
  show AuxListTestPassesWithEtaHi paperCostTable (ClmV5.segEta seg) t (ClmV5.segPriceAt seg t)
    (ClmV5.segAllowance seg) (rlist small seg t)
  rw [← hlist]
  intro m hm
  have hn : L.n ≤ m := by simpa [LawQ.listAt, LawQ.n] using hm
  have hc := hcore t hlo hhi htpos m (Fin.castLE hn) (Fin.castLE_injective hn)
  rw [lawProfile_castLE L m hn t, auxLawQ_price small seg hlh t, auxLawQ_fee_cast small seg,
    auxLawQ_eta_cast small seg] at hc
  exact hc

/-- **(V5) at `0.60001` from the certificate.** -/
theorem v5_hi_of_cert (h_clm_v1 : S_clm_v1) (h_clm_v3 : S_clm_v3) (h_clm_e1_hi : S_clm_e1_hi)
    (h_lem_7_1_hi : S_lem_7_1_hi) (h_zeta : S_clm_z_eta_coincides_z0)
    (h_spec : S_clm_special_lists_majorize) (hc : V5Cert) : S_clm_v5_hi := by
  obtain ⟨hbox, hbank, hsmall⟩ := hc
  refine ⟨?_, ?_, ?_⟩
  · intro box hmem
    exact fixedBoxPassesHi_of_core h_clm_v1 h_clm_e1_hi h_lem_7_1_hi h_zeta h_spec box
      (h_clm_v3.1 box hmem) fun L hL =>
        let ⟨hW, hS, hC⟩ := hbox box hmem L hL
        ⟨hW, hS, coreConclusion_of_lawCert hW hC⟩
  · intro line hline
    obtain ⟨seg, hp, hrow, hW, hC⟩ := hbank line hline
    exact ⟨seg, hp, by
      simpa using auxSegPassesHi_of_core false seg line hp hrow hW (coreConclusion_of_lawCert hW hC)⟩
  · intro line hline
    obtain ⟨seg, hp, hrow, hW, hC⟩ := hsmall line hline
    exact ⟨seg, hp, by
      simpa using auxSegPassesHi_of_core true seg line hp hrow hW (coreConclusion_of_lawCert hW hC)⟩

end UL.Proof_clm_v5
