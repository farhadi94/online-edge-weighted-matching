import UL.Proof.clm_d_main.H5_FmtCore
import UL.Proof.clm_d_main.H5_Bank00
import UL.Proof.clm_d_main.H5_Bank01
import UL.Proof.clm_d_main.H5_Bank02
import UL.Proof.clm_d_main.H5_Bank03
import UL.Proof.clm_d_main.H5_Bank04
import UL.Proof.clm_d_main.H5_Bank05
import UL.Proof.clm_d_main.H5_Bank06
import UL.Proof.clm_d_main.H5_Bank07
import UL.Proof.clm_d_main.H5_Bank08
import UL.Proof.clm_d_main.H5_Bank09
import UL.Proof.clm_d_main.H5_Bank10
import UL.Proof.clm_d_main.H5_Bank11
import UL.Proof.clm_d_main.H5_Bank12
import UL.Proof.clm_d_main.H5_Bank13
import UL.Proof.clm_d_main.H5_Bank14
import UL.Proof.clm_d_main.H5_Bank15
import UL.Proof.clm_d_main.H5_Bank16
import UL.Proof.clm_d_main.H5_Bank17
import UL.Proof.clm_d_main.H5_Bank18
import UL.Proof.clm_d_main.H5_Bank19
import UL.Proof.clm_d_main.H5_Bank20
import UL.Proof.clm_d_main.H5_Bank21
import UL.Proof.clm_d_main.H5_Bank22
import UL.Proof.clm_d_main.H5_Bank23
import UL.Proof.clm_d_main.H5_Bank24
import UL.Proof.clm_d_main.H5_Small00
import UL.Proof.clm_d_main.H5_Small01
import UL.Proof.clm_d_main.H5_Small02
import UL.Proof.clm_d_main.H5_Small03
import UL.Proof.clm_d_main.H5_Small04
import UL.Proof.clm_d_main.H5_Small05
import UL.Proof.clm_d_main.H5_Small06
import UL.Proof.clm_d_main.H5_Small07
import UL.Proof.clm_d_main.H5_Small08
import UL.Proof.clm_d_main.H5_Small09
import UL.Proof.clm_d_main.H5_Small10
import UL.Proof.clm_d_main.H5_Small11
import UL.Proof.clm_d_main.H5_Small12

set_option autoImplicit false

namespace UL.Proof_clm_d_main

open UL.Proof_clm_d_main.V4V5

private lemma step52 {l0 l1 l2 l3 l4 : List String} {lr : List (List String)}
    {c0 c1 : List Nat} {cr : List (List Nat)}
    (h : l0 ++ l1 ++ l2 ++ l3 ++ l4 = c0.map fmtStr ++ c1.map fmtStr)
    (hr : lr.flatten = cr.flatten.map fmtStr) :
    (l0 :: l1 :: l2 :: l3 :: l4 :: lr).flatten = (c0 :: c1 :: cr).flatten.map fmtStr := by
  simp only [List.flatten_cons, List.map_append]
  have h1 : (l0 ++ l1 ++ l2 ++ l3 ++ l4) ++ lr.flatten =
      (c0.map fmtStr ++ c1.map fmtStr) ++ cr.flatten.map fmtStr := by
    rw [h, hr]
  simpa only [List.append_assoc] using h1

private lemma step11 {l0 : List String} {c0 : List Nat}
    (h : l0 = c0.map fmtStr) :
    ([l0] : List (List String)).flatten = ([c0] : List (List Nat)).flatten.map fmtStr := by
  simpa using h

private lemma bd_step2 {c0 c1 : List Nat} {cr : List (List Nat)}
    (h0 : allBounded c0 = true) (h1 : allBounded c1 = true)
    (hr : ∀ c ∈ cr.flatten, c ≤ maxCode) :
    ∀ c ∈ (c0 :: c1 :: cr).flatten, c ≤ maxCode := by
  intro c hc
  simp only [List.flatten_cons, List.mem_append] at hc
  rcases hc with hc | hc | hc
  · exact allBounded_iff c0 h0 c hc
  · exact allBounded_iff c1 h1 c hc
  · exact hr c hc

private lemma bd_step1 {c0 : List Nat} (h0 : allBounded c0 = true) :
    ∀ c ∈ ([c0] : List (List Nat)).flatten, c ≤ maxCode := by
  intro c hc
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hc
  exact allBounded_iff c0 h0 c hc

theorem bankLines_eq_fmt :
    ClmV5.bankLines = ClmV4.bankSegChunks.flatten.map fmtStr := by
  unfold ClmV5.bankLines ClmV4.bankSegChunks
  exact step52 bankGroup00_eq (step52 bankGroup01_eq (step52 bankGroup02_eq (step52 bankGroup03_eq (step52 bankGroup04_eq (step52 bankGroup05_eq (step52 bankGroup06_eq (step52 bankGroup07_eq (step52 bankGroup08_eq (step52 bankGroup09_eq (step52 bankGroup10_eq (step52 bankGroup11_eq (step52 bankGroup12_eq (step52 bankGroup13_eq (step52 bankGroup14_eq (step52 bankGroup15_eq (step52 bankGroup16_eq (step52 bankGroup17_eq (step52 bankGroup18_eq (step52 bankGroup19_eq (step52 bankGroup20_eq (step52 bankGroup21_eq (step52 bankGroup22_eq (step52 bankGroup23_eq (step52 bankGroup24_eq (rfl)))))))))))))))))))))))))

theorem smallLines_eq_fmt :
    ClmV5.smallLines = ClmV4.smallSegChunks.flatten.map fmtStr := by
  unfold ClmV5.smallLines ClmV4.smallSegChunks
  exact step52 smallGroup00_eq (step52 smallGroup01_eq (step52 smallGroup02_eq (step52 smallGroup03_eq (step52 smallGroup04_eq (step52 smallGroup05_eq (step52 smallGroup06_eq (step52 smallGroup07_eq (step52 smallGroup08_eq (step52 smallGroup09_eq (step52 smallGroup10_eq (step52 smallGroup11_eq (step11 smallGroup12_eq))))))))))))

theorem bankSegChunks_bounded :
    ∀ c ∈ ClmV4.bankSegChunks.flatten, c ≤ maxCode := by
  unfold ClmV4.bankSegChunks
  exact bd_step2 bankGroup00_bd0 bankGroup00_bd1 (bd_step2 bankGroup01_bd0 bankGroup01_bd1 (bd_step2 bankGroup02_bd0 bankGroup02_bd1 (bd_step2 bankGroup03_bd0 bankGroup03_bd1 (bd_step2 bankGroup04_bd0 bankGroup04_bd1 (bd_step2 bankGroup05_bd0 bankGroup05_bd1 (bd_step2 bankGroup06_bd0 bankGroup06_bd1 (bd_step2 bankGroup07_bd0 bankGroup07_bd1 (bd_step2 bankGroup08_bd0 bankGroup08_bd1 (bd_step2 bankGroup09_bd0 bankGroup09_bd1 (bd_step2 bankGroup10_bd0 bankGroup10_bd1 (bd_step2 bankGroup11_bd0 bankGroup11_bd1 (bd_step2 bankGroup12_bd0 bankGroup12_bd1 (bd_step2 bankGroup13_bd0 bankGroup13_bd1 (bd_step2 bankGroup14_bd0 bankGroup14_bd1 (bd_step2 bankGroup15_bd0 bankGroup15_bd1 (bd_step2 bankGroup16_bd0 bankGroup16_bd1 (bd_step2 bankGroup17_bd0 bankGroup17_bd1 (bd_step2 bankGroup18_bd0 bankGroup18_bd1 (bd_step2 bankGroup19_bd0 bankGroup19_bd1 (bd_step2 bankGroup20_bd0 bankGroup20_bd1 (bd_step2 bankGroup21_bd0 bankGroup21_bd1 (bd_step2 bankGroup22_bd0 bankGroup22_bd1 (bd_step2 bankGroup23_bd0 bankGroup23_bd1 (bd_step2 bankGroup24_bd0 bankGroup24_bd1 ((fun _ h => by simp at h))))))))))))))))))))))))))

theorem smallSegChunks_bounded :
    ∀ c ∈ ClmV4.smallSegChunks.flatten, c ≤ maxCode := by
  unfold ClmV4.smallSegChunks
  exact bd_step2 smallGroup00_bd0 smallGroup00_bd1 (bd_step2 smallGroup01_bd0 smallGroup01_bd1 (bd_step2 smallGroup02_bd0 smallGroup02_bd1 (bd_step2 smallGroup03_bd0 smallGroup03_bd1 (bd_step2 smallGroup04_bd0 smallGroup04_bd1 (bd_step2 smallGroup05_bd0 smallGroup05_bd1 (bd_step2 smallGroup06_bd0 smallGroup06_bd1 (bd_step2 smallGroup07_bd0 smallGroup07_bd1 (bd_step2 smallGroup08_bd0 smallGroup08_bd1 (bd_step2 smallGroup09_bd0 smallGroup09_bd1 (bd_step2 smallGroup10_bd0 smallGroup10_bd1 (bd_step2 smallGroup11_bd0 smallGroup11_bd1 (bd_step1 smallGroup12_bd0))))))))))))

theorem v5_fixedBoxPassesPos (hv5 : S_clm_v5) :
    ∀ box ∈ ClmV3.tailBoxes ++ ClmV3.bridgeBoxes,
      let fb : FixedBox := ClmV5.toFixedBox box
      ∀ t : ℝ, 0 < t → t ≤ min sec7M (min (fb.h + fb.U) (fb.H + fb.V)) →
        let rPos : List ℝ := open Classical in (fb.worstRivalList t).filter (fun x => decide (0 < x))
        let b : ℝ := fb.priceCurve t
        let d : Option (Fin rPos.length) → ℝ := fun
          | none => t
          | some j => rPos[j]
        meshTestPasses paperCostTable none d
          (fun π => smoothedControl t (alg1PredMass d π none) (sec7Eta t))
          b (1 - b) 1 := by
  intro box hbox fb t ht0 ht1 rPos b d
  have h := hv5.1 box hbox t ht0 ht1 rPos.length le_rfl
  dsimp only at h
  have hd : rivalProfile t rPos rPos.length = d := by
    funext u
    cases u with
    | none => rfl
    | some j =>
      simp [rivalProfile, d, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]
  have h' : meshTestPasses paperCostTable none (rivalProfile t rPos rPos.length)
      (fun π => smoothedControl t (alg1PredMass (rivalProfile t rPos rPos.length) π none)
        (sec7Eta t)) b (1 - b) 1 := h
  rwa [hd] at h'

theorem v5_auxSegsPass (hv5 : S_clm_v5) :
    ∀ (fam : ClmV4.Family), ∀ seg ∈ ClmV4.segsOf fam,
      ∀ t ∈ Set.Icc seg.tLoReal seg.tHiReal, 0 < t →
        AuxListTestPassesWithEta paperCostTable (sec7Eta seg.tHiReal) t
          (seg.priceAt t) seg.feeReal
          (roundedRList fam.triple.g fam.triple.ν fam.triple.wbar seg.roundedCase seg.kPair t) := by
  intro fam seg hseg
  cases fam with
  | bank =>
    simp only [ClmV4.segsOf, ClmV4.bankSegs, List.mem_map] at hseg
    rcases hseg with ⟨code, hcode, rfl⟩
    have hmem : fmtStr code ∈ ClmV5.bankLines := by
      rw [bankLines_eq_fmt]
      exact List.mem_map_of_mem hcode
    obtain ⟨aseg, hp, hpass⟩ := hv5.2.1 (fmtStr code) hmem
    exact auxSegPasses_of_fmtStr (bankSegChunks_bounded code hcode) hp hpass
  | small =>
    simp only [ClmV4.segsOf, ClmV4.smallSegs, List.mem_map] at hseg
    rcases hseg with ⟨code, hcode, rfl⟩
    have hmem : fmtStr code ∈ ClmV5.smallLines := by
      rw [smallLines_eq_fmt]
      exact List.mem_map_of_mem hcode
    obtain ⟨aseg, hp, hpass⟩ := hv5.2.2 (fmtStr code) hmem
    exact auxSegPasses_of_fmtStr (smallSegChunks_bounded code hcode) hp hpass

end UL.Proof_clm_d_main
