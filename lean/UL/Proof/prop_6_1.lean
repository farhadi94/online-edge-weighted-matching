import UL.Stmt.clm_v5
import UL.Stmt.clm_price_averaging
import UL.Stmt.clm_rstar_majorizes
import UL.Stmt.clm_count_region_props
import UL.Stmt.clm_bank_small_ranges
import UL.Stmt.clm_adaptive_layer_props
import UL.Stmt.clm_fixed_box_props
import UL.Stmt.clm_finite_rules_closed_graph
import UL.Stmt.clm_all_vertices_small
import UL.Stmt.clm_dominant_vertex
import UL.Stmt.clm_v4
import UL.Stmt.clm_v3
import UL.Stmt.clm_v1
import UL.Stmt.prop_6_1
import UL.Stmt.rem_4_3
import UL.Stmt.rem_5_5
import UL.Stmt.clm_5_3_automatic
import UL.Stmt.lem_7_1
import UL.Stmt.lem_7_2
import UL.Stmt.lem_8_1
import UL.Stmt.lem_8_2
import UL.Proof.prop_6_1.RaceP.Basics
import UL.Proof.prop_6_1.RaceP.Universe
import UL.Proof.prop_6_1.RaceP.FixedBox
import UL.Proof.prop_6_1.RaceP.CountRegion
import UL.Proof.prop_6_1.RaceP.BridgeFmt
import UL.Proof.prop_6_1.RaceP.BridgeCore
import UL.Proof.prop_6_1.RaceP.BridgeB0
import UL.Proof.prop_6_1.RaceP.BridgeB1
import UL.Proof.prop_6_1.RaceP.BridgeB2
import UL.Proof.prop_6_1.RaceP.BridgeB3
import UL.Proof.prop_6_1.RaceP.BridgeB4
import UL.Proof.prop_6_1.RaceP.BridgeS0
import UL.Proof.prop_6_1.RaceP.BridgeS2
set_option autoImplicit false

namespace UL

namespace Proof_prop_6_1_RaceP

abbrev allBoxes : List ClmV3.FixedBox := ClmV3.tailBoxes ++ ClmV3.bridgeBoxes

inductive RuleIdx (n : ℕ) : Type
  | dom (v₀ : Option (Fin n))
  | box (idx : Fin allBoxes.length)
  | bank (idx : Fin ClmV4.bankCells.length)
  | small (idx : Fin ClmV4.smallCells.length)

def RuleIdx.equivSum (n : ℕ) :
    RuleIdx n ≃
      Option (Fin n) ⊕ (Fin allBoxes.length ⊕
        (Fin ClmV4.bankCells.length ⊕ Fin ClmV4.smallCells.length)) where
  toFun
    | .dom v₀ => Sum.inl v₀
    | .box idx => Sum.inr (Sum.inl idx)
    | .bank idx => Sum.inr (Sum.inr (Sum.inl idx))
    | .small idx => Sum.inr (Sum.inr (Sum.inr idx))
  invFun
    | Sum.inl v₀ => .dom v₀
    | Sum.inr (Sum.inl idx) => .box idx
    | Sum.inr (Sum.inr (Sum.inl idx)) => .bank idx
    | Sum.inr (Sum.inr (Sum.inr idx)) => .small idx
  left_inv r := by cases r <;> rfl
  right_inv s := by
    rcases s with v | (i | (i | i)) <;> rfl

noncomputable instance (n : ℕ) : Fintype (RuleIdx n) :=
  Fintype.ofEquiv _ (RuleIdx.equivSum n).symm

noncomputable def ruleDomain (n : ℕ) : RuleIdx n → Set (Option (Fin n) → ℝ)
  | .dom v₀ => {d | d ∈ stdSimplex ℝ (Option (Fin n)) ∧ sec7M ≤ d v₀}
  | .box idx => (ClmV5.toFixedBox allBoxes[idx]).region (Option (Fin n))
  | .bank idx => countRegionSet (Option (Fin n)) .bank ClmV4.bankCells[idx]
  | .small idx => countRegionSet (Option (Fin n)) .small ClmV4.smallCells[idx]

noncomputable def ruleUpper (n : ℕ) :
    RuleIdx n → (Option (Fin n) → ℝ) → Option (Fin n) → ℝ
  | .dom v₀, d, k => if k = v₀ then 1 else sec7Delta * d k
  | .box idx, d, k => (ClmV5.toFixedBox allBoxes[idx]).priceCurve (d k)
  | .bank idx, d, k =>
      ClmV4.bankCells[idx].toCountRegion.priceCurve bankTriple
        (layerH bankTriple d, layerU bankTriple d) (d k)
  | .small idx, d, k =>
      ClmV4.smallCells[idx].toCountRegion.priceCurve smallTriple
        (layerH smallTriple d, layerU smallTriple d) (d k)

lemma clmV3_psi_eq {ι : Type} [Fintype ι] (d : ι → ℝ) (H : ℝ) :
    ClmV3.psi d H = psi d H := rfl


section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
attribute [local irreducible] String.ofList Char.ofNat

private theorem small_pair_04_0 : fmtList (ClmV4.smallSegChunk08.take 100) = ClmV5.smallLines20 := by rfl
private theorem small_pair_04_1 : fmtList ((ClmV4.smallSegChunk08.drop 100).take 100) = ClmV5.smallLines21 := by rfl
private theorem small_pair_04_2 : fmtList (ClmV4.smallSegChunk08.drop 200 ++ ClmV4.smallSegChunk09.take 50) = ClmV5.smallLines22 := by rfl
private theorem small_pair_04_3 : fmtList ((ClmV4.smallSegChunk09.drop 50).take 100) = ClmV5.smallLines23 := by rfl
private theorem small_pair_04_4 : fmtList (ClmV4.smallSegChunk09.drop 150) = ClmV5.smallLines24 := by rfl
theorem small_pair_04 : fmtList ClmV4.smallSegChunk08 ++ fmtList ClmV4.smallSegChunk09 = ClmV5.smallLines20 ++ (ClmV5.smallLines21 ++ (ClmV5.smallLines22 ++ (ClmV5.smallLines23 ++ ClmV5.smallLines24))) :=
  fmtList_pair small_pair_04_0 small_pair_04_1 small_pair_04_2 small_pair_04_3 small_pair_04_4

private theorem small_pair_05_0 : fmtList (ClmV4.smallSegChunk10.take 100) = ClmV5.smallLines25 := by rfl
private theorem small_pair_05_1 : fmtList ((ClmV4.smallSegChunk10.drop 100).take 100) = ClmV5.smallLines26 := by rfl
private theorem small_pair_05_2 : fmtList (ClmV4.smallSegChunk10.drop 200 ++ ClmV4.smallSegChunk11.take 50) = ClmV5.smallLines27 := by rfl
private theorem small_pair_05_3 : fmtList ((ClmV4.smallSegChunk11.drop 50).take 100) = ClmV5.smallLines28 := by rfl
private theorem small_pair_05_4 : fmtList (ClmV4.smallSegChunk11.drop 150) = ClmV5.smallLines29 := by rfl
theorem small_pair_05 : fmtList ClmV4.smallSegChunk10 ++ fmtList ClmV4.smallSegChunk11 = ClmV5.smallLines25 ++ (ClmV5.smallLines26 ++ (ClmV5.smallLines27 ++ (ClmV5.smallLines28 ++ ClmV5.smallLines29))) :=
  fmtList_pair small_pair_05_0 small_pair_05_1 small_pair_05_2 small_pair_05_3 small_pair_05_4

private theorem small_pair_06_0 : fmtList (ClmV4.smallSegChunk12.take 100) = ClmV5.smallLines30 := by rfl
private theorem small_pair_06_1 : fmtList ((ClmV4.smallSegChunk12.drop 100).take 100) = ClmV5.smallLines31 := by rfl
private theorem small_pair_06_2 : fmtList (ClmV4.smallSegChunk12.drop 200 ++ ClmV4.smallSegChunk13.take 50) = ClmV5.smallLines32 := by rfl
private theorem small_pair_06_3 : fmtList ((ClmV4.smallSegChunk13.drop 50).take 100) = ClmV5.smallLines33 := by rfl
private theorem small_pair_06_4 : fmtList (ClmV4.smallSegChunk13.drop 150) = ClmV5.smallLines34 := by rfl
theorem small_pair_06 : fmtList ClmV4.smallSegChunk12 ++ fmtList ClmV4.smallSegChunk13 = ClmV5.smallLines30 ++ (ClmV5.smallLines31 ++ (ClmV5.smallLines32 ++ (ClmV5.smallLines33 ++ ClmV5.smallLines34))) :=
  fmtList_pair small_pair_06_0 small_pair_06_1 small_pair_06_2 small_pair_06_3 small_pair_06_4

private theorem small_pair_07_0 : fmtList (ClmV4.smallSegChunk14.take 100) = ClmV5.smallLines35 := by rfl
private theorem small_pair_07_1 : fmtList ((ClmV4.smallSegChunk14.drop 100).take 100) = ClmV5.smallLines36 := by rfl
private theorem small_pair_07_2 : fmtList (ClmV4.smallSegChunk14.drop 200 ++ ClmV4.smallSegChunk15.take 50) = ClmV5.smallLines37 := by rfl
private theorem small_pair_07_3 : fmtList ((ClmV4.smallSegChunk15.drop 50).take 100) = ClmV5.smallLines38 := by rfl
private theorem small_pair_07_4 : fmtList (ClmV4.smallSegChunk15.drop 150) = ClmV5.smallLines39 := by rfl
theorem small_pair_07 : fmtList ClmV4.smallSegChunk14 ++ fmtList ClmV4.smallSegChunk15 = ClmV5.smallLines35 ++ (ClmV5.smallLines36 ++ (ClmV5.smallLines37 ++ (ClmV5.smallLines38 ++ ClmV5.smallLines39))) :=
  fmtList_pair small_pair_07_0 small_pair_07_1 small_pair_07_2 small_pair_07_3 small_pair_07_4
end

theorem bank_fmt_eq : fmtList ClmV4.bankSegChunks.flatten = ClmV5.bankLines := by
  unfold ClmV4.bankSegChunks ClmV5.bankLines
  exact fmtList_flatten_step2 bank_pair_00 (fmtList_flatten_step2 bank_pair_01 (fmtList_flatten_step2 bank_pair_02 (fmtList_flatten_step2 bank_pair_03 (fmtList_flatten_step2 bank_pair_04 (fmtList_flatten_step2 bank_pair_05 (fmtList_flatten_step2 bank_pair_06 (fmtList_flatten_step2 bank_pair_07 (fmtList_flatten_step2 bank_pair_08 (fmtList_flatten_step2 bank_pair_09 (fmtList_flatten_step2 bank_pair_10 (fmtList_flatten_step2 bank_pair_11 (fmtList_flatten_step2 bank_pair_12 (fmtList_flatten_step2 bank_pair_13 (fmtList_flatten_step2 bank_pair_14 (fmtList_flatten_step2 bank_pair_15 (fmtList_flatten_step2 bank_pair_16 (fmtList_flatten_step2 bank_pair_17 (fmtList_flatten_step2 bank_pair_18 (fmtList_flatten_step2 bank_pair_19 (fmtList_flatten_step2 bank_pair_20 (fmtList_flatten_step2 bank_pair_21 (fmtList_flatten_step2 bank_pair_22 (fmtList_flatten_step2 bank_pair_23 (fmtList_flatten_step2 bank_pair_24 (fmtList_flatten_nil)))))))))))))))))))))))))

theorem small_fmt_eq : fmtList ClmV4.smallSegChunks.flatten = ClmV5.smallLines := by
  unfold ClmV4.smallSegChunks ClmV5.smallLines
  exact fmtList_flatten_step2 small_pair_00 (fmtList_flatten_step2 small_pair_01 (fmtList_flatten_step2 small_pair_02 (fmtList_flatten_step2 small_pair_03 (fmtList_flatten_step2 small_pair_04 (fmtList_flatten_step2 small_pair_05 (fmtList_flatten_step2 small_pair_06 (fmtList_flatten_step2 small_pair_07 (fmtList_flatten_step2 small_pair_08 (fmtList_flatten_step2 small_pair_09 (fmtList_flatten_step2 small_pair_10 (fmtList_flatten_step2 small_pair_11 (fmtList_flatten_step1 small_last))))))))))))

theorem v4v5Bridge (h_clm_v5 : S_clm_v5) : V4V5Bridge := by
  intro fam seg hseg
  cases fam with
  | bank =>
    simp only [ClmV4.segsOf, ClmV4.bankSegs, List.mem_map] at hseg
    rcases hseg with ⟨c, hc, rfl⟩
    have hmem : fmtFlat c ∈ ClmV5.bankLines := by
      rw [← bank_fmt_eq, fmtList_eq_map]
      exact List.mem_map.mpr ⟨c, hc, rfl⟩
    obtain ⟨a, hpa, hpass⟩ := h_clm_v5.2.1 (fmtFlat c) hmem
    have ha : a = segToAux (ClmV4.unpackSeg c) := parseLine_fmtFlat_eq hpa
    rw [ha] at hpass
    exact hpass
  | small =>
    simp only [ClmV4.segsOf, ClmV4.smallSegs, List.mem_map] at hseg
    rcases hseg with ⟨c, hc, rfl⟩
    have hmem : fmtFlat c ∈ ClmV5.smallLines := by
      rw [← small_fmt_eq, fmtList_eq_map]
      exact List.mem_map.mpr ⟨c, hc, rfl⟩
    obtain ⟨a, hpa, hpass⟩ := h_clm_v5.2.2 (fmtFlat c) hmem
    have ha : a = segToAux (ClmV4.unpackSeg c) := parseLine_fmtFlat_eq hpa
    rw [ha] at hpass
    exact hpass


end Proof_prop_6_1_RaceP

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_prop_6_1 (h_rem_4_3 : S_rem_4_3) (h_rem_5_5 : S_rem_5_5) (h_clm_5_3_automatic : S_clm_5_3_automatic) (h_lem_7_1 : S_lem_7_1) (h_lem_7_2 : S_lem_7_2) (h_lem_8_1 : S_lem_8_1) (h_lem_8_2 : S_lem_8_2) (h_clm_v1 : S_clm_v1) (h_clm_v3 : S_clm_v3) (h_clm_v4 : S_clm_v4) (h_clm_dominant_vertex : S_clm_dominant_vertex) (h_clm_all_vertices_small : S_clm_all_vertices_small) (h_clm_finite_rules_closed_graph : S_clm_finite_rules_closed_graph) (h_clm_fixed_box_props : S_clm_fixed_box_props) (h_clm_adaptive_layer_props : S_clm_adaptive_layer_props) (h_clm_bank_small_ranges : S_clm_bank_small_ranges) (h_clm_count_region_props : S_clm_count_region_props) (h_clm_rstar_majorizes : S_clm_rstar_majorizes) (h_clm_price_averaging : S_clm_price_averaging) (h_clm_v5 : S_clm_v5) : S_prop_6_1 := by
  have h_bridge : Proof_prop_6_1_RaceP.V4V5Bridge := Proof_prop_6_1_RaceP.v4v5Bridge h_clm_v5
  have h_lem_7_1 : S_lem_7_1.{0} := @Proof_prop_6_1_RaceP.lower_lem_7_1 @h_lem_7_1
  have h_lem_8_1 : S_lem_8_1.{0} := @Proof_prop_6_1_RaceP.lower_lem_8_1 @h_lem_8_1
  have h_lem_8_2 : S_lem_8_2.{0} := @Proof_prop_6_1_RaceP.lower_lem_8_2 @h_lem_8_2
  have h_clm_dominant_vertex : S_clm_dominant_vertex.{0} :=
    @Proof_prop_6_1_RaceP.lower_dominant_vertex @h_clm_dominant_vertex
  have h_clm_all_vertices_small : S_clm_all_vertices_small.{0} :=
    @Proof_prop_6_1_RaceP.lower_all_vertices_small @h_clm_all_vertices_small
  have h_clm_fixed_box_props : S_clm_fixed_box_props.{0} :=
    @Proof_prop_6_1_RaceP.lower_fixed_box_props @h_clm_fixed_box_props
  have h_clm_adaptive_layer_props : S_clm_adaptive_layer_props.{0} :=
    @Proof_prop_6_1_RaceP.lower_adaptive_layer_props @h_clm_adaptive_layer_props
  have h_clm_bank_small_ranges : S_clm_bank_small_ranges.{0} :=
    @Proof_prop_6_1_RaceP.lower_bank_small_ranges @h_clm_bank_small_ranges
  have h_clm_count_region_props : S_clm_count_region_props.{0} :=
    @Proof_prop_6_1_RaceP.lower_count_region_props @h_clm_count_region_props
  have h_clm_rstar_majorizes : S_clm_rstar_majorizes.{0} :=
    @Proof_prop_6_1_RaceP.lower_rstar_majorizes @h_clm_rstar_majorizes
  have h_clm_price_averaging : S_clm_price_averaging.{0} :=
    @Proof_prop_6_1_RaceP.lower_price_averaging @h_clm_price_averaging
  intro n p hp
  obtain ⟨d, hd, Z, hpos_imp, hZ⟩ :=
    Proof_prop_6_1_RaceP.finite_rules_apply h_clm_finite_rules_closed_graph
      (ι := Option (Fin n)) paperCostTable
      (Proof_prop_6_1_RaceP.ruleDomain n) (Proof_prop_6_1_RaceP.ruleUpper n)
      (by
        intro r
        cases r with
        | dom v₀ => exact fun _ h => h.1
        | box idx => exact fun _ h => h.1
        | bank idx => exact fun _ h => h.1.1
        | small idx => exact fun _ h => h.1.1)
      (by
        intro r
        cases r with
        | dom v₀ =>
          exact (isClosed_stdSimplex (Option (Fin n))).inter
            (isClosed_le continuous_const (continuous_apply v₀))
        | box idx =>
          exact Proof_prop_6_1_RaceP.isClosed_fixedBox_region _ _
        | bank idx =>
          exact Proof_prop_6_1_RaceP.isClosed_countRegionSet _ h_clm_adaptive_layer_props .bank _
        | small idx =>
          exact Proof_prop_6_1_RaceP.isClosed_countRegionSet _ h_clm_adaptive_layer_props .small _)
      (by
        intro d hd
        rw [Set.mem_iUnion]
        by_cases hdom : ∃ v₀ : Option (Fin n), sec7M ≤ d v₀
        · rcases hdom with ⟨v₀, hv₀⟩
          exact ⟨.dom v₀, hd, hv₀⟩
        · push_neg at hdom
          have hle : ∀ j : Option (Fin n), d j ≤ sec7M := fun j => (hdom j).le
          have hle3 : ∀ j : Option (Fin n), d j ≤ ClmV3.M := fun j => by
            rw [Proof_prop_6_1_RaceP.clmV3_M_eq]; exact hle j
          by_cases htail : ClmV3.excess d (9 / 100) ≤ 145 / 1000
          · obtain ⟨b, hb, hin⟩ := h_clm_v3.2.1 d hd.1 hd.2 hle3 htail
            have hb' : b ∈ Proof_prop_6_1_RaceP.allBoxes := List.mem_append_left _ hb
            obtain ⟨idx, hidx, hbe⟩ := List.mem_iff_getElem.mp hb'
            subst hbe
            exact ⟨.box ⟨idx, hidx⟩,
              Proof_prop_6_1_RaceP.mem_toFixedBox_region_of_inRegion hd hle hin⟩
          · have hgt : (145 / 1000 : ℝ) ≤ ClmV3.excess d (9 / 100) := le_of_not_ge htail
            by_cases hpsi : ClmV3.psi d (9 / 100) ≤ 28 / 100
            · obtain ⟨b, hb, hin⟩ := h_clm_v3.2.2.1 d hd.1 hd.2 hle3 hgt hpsi
              have hb' : b ∈ Proof_prop_6_1_RaceP.allBoxes := List.mem_append_right _ hb
              obtain ⟨idx, hidx, hbe⟩ := List.mem_iff_getElem.mp hb'
              subst hbe
              exact ⟨.box ⟨idx, hidx⟩,
                Proof_prop_6_1_RaceP.mem_toFixedBox_region_of_inRegion hd hle hin⟩
            · have hpsi' : (28 / 100 : ℝ) ≤ psi d (9 / 100) := by
                rw [← Proof_prop_6_1_RaceP.clmV3_psi_eq]; exact le_of_not_ge hpsi
              obtain ⟨hHb, hsmall_imp⟩ := h_clm_bank_small_ranges d hd hpsi' hle
              by_cases hn0 : (6 : ℝ) ≤ layerN0 bankTriple d
              · have hthr := Proof_prop_6_1_RaceP.layerH_isLayerThreshold
                  h_clm_adaptive_layer_props bankTriple
                  (Proof_prop_6_1_RaceP.family_triple_valid .bank)
                  (Proof_prop_6_1_RaceP.family_triple_g_mul_M_lt .bank) ⟨hd, hle⟩
                obtain ⟨cell, hcell, hcov⟩ :=
                  h_clm_v4.2.2.2.1 d (layerH bankTriple d) hd hle hthr hHb hn0
                obtain ⟨idx, hidx, hce⟩ := List.mem_iff_getElem.mp hcell
                subst hce
                exact ⟨.bank ⟨idx, hidx⟩, ⟨hd, hle⟩, hHb, hcov⟩
              · have hn0' : layerN0 bankTriple d ≤ 6 := le_of_not_ge hn0
                obtain ⟨h1, h2, h3, hn0s⟩ := hsmall_imp hn0'
                have hHs : (9 / 100 : ℝ) ≤ layerH smallTriple d :=
                  le_of_lt (lt_trans (lt_of_lt_of_le h3 h2) h1)
                have hthr := Proof_prop_6_1_RaceP.layerH_isLayerThreshold
                  h_clm_adaptive_layer_props smallTriple
                  (Proof_prop_6_1_RaceP.family_triple_valid .small)
                  (Proof_prop_6_1_RaceP.family_triple_g_mul_M_lt .small) ⟨hd, hle⟩
                obtain ⟨cell, hcell, hcov⟩ :=
                  h_clm_v4.2.2.2.2.1 d (layerH smallTriple d) hd hle hthr hHs hn0s
                obtain ⟨idx, hidx, hce⟩ := List.mem_iff_getElem.mp hcell
                subst hce
                exact ⟨.small ⟨idx, hidx⟩, ⟨hd, hle⟩, hHs, hcov⟩)
      (by
        intro r k
        cases r with
        | dom v₀ =>
          simp only [Proof_prop_6_1_RaceP.ruleUpper]
          by_cases hk : k = v₀
          · simp only [hk, ↓reduceIte]; exact continuousOn_const
          · simp only [hk, ↓reduceIte]
            exact ContinuousOn.mul continuousOn_const (continuous_apply k).continuousOn
        | box idx =>
          exact ((Proof_prop_6_1_RaceP.continuous_fixedBox_priceCurve _).comp
            (continuous_apply k)).continuousOn
        | bank idx =>
          exact Proof_prop_6_1_RaceP.continuousOn_countRegion_priceCurve _
            h_clm_adaptive_layer_props .bank _ k
        | small idx =>
          exact Proof_prop_6_1_RaceP.continuousOn_countRegion_priceCurve _
            h_clm_adaptive_layer_props .small _ k)
      (by
        intro r d hd
        cases r with
        | dom v₀ =>
          rcases hd with ⟨hdS, hv₀⟩
          have hdv := (h_clm_dominant_vertex d hdS v₀ hv₀).2
          refine ⟨fun k => ?_, hdv.2.2.2.2⟩
          simp only [Proof_prop_6_1_RaceP.ruleUpper]
          by_cases hk : k = v₀
          · subst hk
            simp only [↓reduceIte]
            refine ⟨hdv.1, ?_⟩
            exact (one_le_div Proof_prop_6_1_RaceP.sec7M_pos).mpr hv₀
          · simp only [hk, ↓reduceIte]
            exact ⟨le_rfl, Proof_prop_6_1_RaceP.sec7Delta_mul_le_div_sec7M (hdS.1 k)⟩
        | box idx =>
          exact Proof_prop_6_1_RaceP.fixedBox_bounds h_clm_v3 h_clm_fixed_box_props
            (List.getElem_mem idx.isLt) hd
        | bank idx =>
          exact Proof_prop_6_1_RaceP.countRegion_bounds h_clm_v1 h_clm_v4 h_bridge
            h_lem_7_1 h_lem_8_1 h_lem_8_2 h_clm_adaptive_layer_props h_clm_count_region_props
            h_clm_rstar_majorizes h_clm_price_averaging .bank (List.getElem_mem idx.isLt) hd
        | small idx =>
          exact Proof_prop_6_1_RaceP.countRegion_bounds h_clm_v1 h_clm_v4 h_bridge
            h_lem_7_1 h_lem_8_1 h_lem_8_2 h_clm_adaptive_layer_props h_clm_count_region_props
            h_clm_rstar_majorizes h_clm_price_averaging .small (List.getElem_mem idx.isLt) hd)
      (by
        intro r d hd k hk b hb hb1
        cases r with
        | dom v₀ =>
          rcases hd with ⟨hdS, hv₀⟩
          have hdv := (h_clm_dominant_vertex d hdS v₀ hv₀).2
          rcases hdv with ⟨_, hZctrl, hdom_pass, hoth_pass, _⟩
          let Zfun : Option (Fin n) → PermanentOrder (Option (Fin n)) → ℝ → ℝ := fun j π =>
            let dk := d j
            let W := 1 - dk
            let x := predecessorMass d π.precedes j
            if W = 0 then basicControl dk 0
            else fun r => (1 - x / W) * basicControl dk 0 r + (x / W) * basicControl dk W r
          refine ⟨Zfun k, fun π => ?_, ?_⟩
          · rw [← Proof_prop_6_1_RaceP.predecessorMass_eq_alg1PredMass]
            exact hZctrl k hk π
          · intro s hs σ hσ
            have hσ' : IsRelevanceBit σ := by
              simpa [IsRelevanceBit] using hσ
            by_cases hkv : k = v₀
            · subst hkv
              simp only [Proof_prop_6_1_RaceP.ruleUpper, ↓reduceIte] at hb
              have hs' : s ∈ Set.Icc (0 : ℝ) (1 - b) := by
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
                rcases hs with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
              exact hdom_pass b hb s hs' σ hσ'
            · simp only [Proof_prop_6_1_RaceP.ruleUpper, hkv, ↓reduceIte, Set.mem_Icc] at hb
              have hbeq : b = sec7Delta * d k := le_antisymm hb.2 hb.1
              subst hbeq
              have hs' : s = 0 ∨ s = 1 - sec7Delta * d k := by
                simpa using hs
              exact hoth_pass k hkv hk s hs' σ hσ'
        | box idx =>
          exact Proof_prop_6_1_RaceP.fixedBox_feasible h_clm_v1 h_clm_v3 h_clm_v5
            h_clm_fixed_box_props h_lem_7_1 h_clm_all_vertices_small
            (List.getElem_mem idx.isLt) hd k hk b hb
        | bank idx =>
          exact Proof_prop_6_1_RaceP.countRegion_feasible h_clm_v1 h_clm_v4 h_bridge
            h_lem_7_1 h_lem_8_1 h_lem_8_2 h_clm_adaptive_layer_props
            h_clm_rstar_majorizes h_clm_price_averaging h_clm_all_vertices_small
            .bank (List.getElem_mem idx.isLt) hd k hk b hb
        | small idx =>
          exact Proof_prop_6_1_RaceP.countRegion_feasible h_clm_v1 h_clm_v4 h_bridge
            h_lem_7_1 h_lem_8_1 h_lem_8_2 h_clm_adaptive_layer_props
            h_clm_rstar_majorizes h_clm_price_averaging h_clm_all_vertices_small
            .small (List.getElem_mem idx.isLt) hd k hk b hb)
      p hp
  refine ⟨⟨d, hd, Z, fun i π hi => (hZ i hi).1 π⟩, fun i => ⟨?_, ?_⟩⟩
  · intro hd0
    dsimp only at hd0
    rcases eq_or_lt_of_le (hp.1 (some i)) with hp0 | hp_pos
    · exact hp0.symm
    · obtain ⟨h1, h2⟩ := hpos_imp (some i) hp_pos
      linarith
  · intro hdi
    exact (hZ (some i) hdi).2

end UL
