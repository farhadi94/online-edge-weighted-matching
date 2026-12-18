import UL.Proof.clm_v5.BridgeProb
import UL.Proof.clm_v5.BridgeBuild
import UL.Proof.clm_v5.BridgeVals
import UL.Proof.clm_v5.BridgeEval
import UL.Proof.clm_v5.BridgeVerify
import UL.Proof.clm_v5.BridgeData
import UL.Proof.clm_v5.BridgeSide
import UL.Proof.clm_v5.SoundMain
set_option autoImplicit false

/-!
# `checkV5_sound`: the port of `marked.cpp` establishes the certificate `V5Cert`

`checkV5` is the reference checker of `Checker.lean` (integer port in `CheckerCore.lean`).
Together with `v5_of_cert` (`SoundMain.lean`) this gives `S_clm_v5` from `checkV5 = true`.
-/

namespace UL.Proof_clm_v5

open UL UL.ClmV5Check

/-- The value-layer statements used by `evaluate_sound` hold. -/
theorem valsOK : ValsOK := ⟨@expStats_sound, @arcVals_sound, @constTerms_sound⟩

/-- A law that is built and verified by the port is well formed and certified at `γ₀`. -/
theorem law_sound {a b K pa pb fee tilt : Int} {grid : Nat} {r : Array (Int × Int)} {law : Law}
    (hb : buildLaw paperCtx a b K pa pb fee tilt r grid = some law)
    (hv : verifyLaw paperCtx law = true) :
    (lawQ law r.toList).WellFormed ∧ LawCert gammaChk paperCostTable (lawQ law r.toList) := by
  have hF : LawFacts law r.toList := (buildLaw_sound probAt_sound hb).1
  refine ⟨hF.wellFormed, lawCert_of_buildLaw probAt_sound hb ?_⟩
  exact verifyLaw_sound hF
    (fun _ _ _ _ h1 h2 h3 h4 => evaluate_sound valsOK hF h1 h2 h3 h4) hv

theorem record_sound (small : Bool) (seg : ClmV5.AuxSeg) (grid : Nat)
    (h : checkRecord paperCtx (toRecord seg) grid small = true) :
    AuxRowOK seg ∧ (auxLawQ small seg).WellFormed ∧
      LawCert gammaChk paperCostTable (auxLawQ small seg) := by
  obtain ⟨hrow, law, hb, hv, heq⟩ := checkRecord_data small seg grid h
  obtain ⟨hF, h1, h2, h3, h4, h5, h6, h7, _⟩ := buildLaw_sound probAt_sound hb
  rw [← heq h1 h2 h3 h4 h5 h6 h7 hF.eta_eq]
  exact ⟨hrow, law_sound hb hv⟩

theorem box_sound (b : ClmV3.FixedBox) (h : checkFixedBox b = true) :
    ∀ L ∈ boxLawsQ b, L.WellFormed ∧ LawCert gammaChk paperCostTable L := by
  intro L hL
  obtain ⟨law, r, a, c, K, pa, pb, fee, tilt, grid, hb, hv, heq⟩ := checkFixedBox_data b h L hL
  obtain ⟨hF, h1, h2, h3, h4, h5, h6, h7, _⟩ := buildLaw_sound probAt_sound hb
  rw [← heq h1 h2 h3 h4 h5 h6 h7 hF.eta_eq]
  exact law_sound hb hv

/-- **Soundness of the checker**: the reference port of `marked.cpp` establishes `V5Cert`. -/
theorem checkV5_sound (h : checkV5 = true) : V5Cert := by
  simp only [checkV5, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨_, htail⟩, hbridge⟩, hbank⟩, hsmall⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro box hbox L hL
    have hc : checkFixedBox box = true := by
      rcases List.mem_append.mp hbox with hm | hm
      · exact htail box hm
      · exact hbridge box hm
    obtain ⟨hW, hC⟩ := box_sound box hc L hL
    exact ⟨hW, boxSegOK_all box hbox L hL, hC⟩
  · intro line hline
    have hc := hbank line hline
    unfold checkBankLine at hc
    split at hc
    · next seg hp => exact ⟨seg, hp, record_sound false seg 70 hc⟩
    · simp at hc
  · intro line hline
    have hc := hsmall line hline
    unfold checkSmallLine at hc
    split at hc
    · next seg hp => exact ⟨seg, hp, record_sound true seg 0 hc⟩
    · simp at hc

/-- (V5) from a successful run of the checker. -/
theorem v5_of_check (h3 : S_clm_v3) (h : checkV5 = true) : S_clm_v5 :=
  v5_of_cert h3 (checkV5_sound h)

end UL.Proof_clm_v5
