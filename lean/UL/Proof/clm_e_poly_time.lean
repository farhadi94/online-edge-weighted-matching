import UL.Stmt.clm_e_poly_time
import UL.Stmt.clm_v1
import UL.Stmt.clm_5_4_mesh
import UL.Stmt.clm_e_payoff_bound
import UL.Stmt.clm_d_appE
import UL.Stmt.clm_e_impl
import UL.Proof.clm_e_poly_time.Ratio
set_option autoImplicit false

namespace UL

namespace Proof_clm_e_poly_time

/-- At a rational benchmark vector in the simplex, the oracle action has the oracle's selection
vector and controls. -/
lemma oracleAction_eq {selFn : ClmDAppE.selInTy.denote → List ℚ}
    {ctrlFn : ClmDAppE.ctrlInTy.denote → List ℚ}
    (hspec : ClmDAppE.OracleSpec selFn ctrlFn)
    {n : ℕ} (y : Option (Fin n) → ℚ) (hnn : ∀ v, 0 ≤ y v) (hsum : ∑ v, y v = 1) :
    (ClmDAppE.oracleAction selFn ctrlFn y).d = ClmDAppE.oracleD selFn y ∧
    (ClmDAppE.oracleAction selFn ctrlFn y).Z = ClmDAppE.oracleZ ctrlFn y := by
  unfold ClmDAppE.oracleAction
  rw [dif_pos (hspec n y hnn hsum)]
  exact ⟨rfl, rfl⟩

/-- Mesh tests at `γ = 0.60001` (Appendix D) imply the endpoint state tests required by the
payoff bound of Claim E.5 (via Claim 5.4, mesh version). -/
lemma oracleAction_state_tests (h_clm_v1 : S_clm_v1) (h_clm_5_4_mesh : S_clm_5_4_mesh)
    {selFn : ClmDAppE.selInTy.denote → List ℚ} {ctrlFn : ClmDAppE.ctrlInTy.denote → List ℚ}
    (hspec : ClmDAppE.OracleSpec selFn ctrlFn)
    {n : ℕ} (hist : List (Arrival n × SelectionAction n)) (a : Arrival n)
    (y : Option (Fin n) → ℚ) (hnn : ∀ v, 0 ≤ y v) (hsum : ∑ v, y v = 1) (i : Fin n) :
    ((ClmDAppE.oracleAction selFn ctrlFn y).d (some i) = 0 → y (some i) = 0) ∧
    (0 < (ClmDAppE.oracleAction selFn ctrlFn y).d (some i) →
      ∀ w : ℝ, 0 < w → ∀ sb : ℝ, (sb = 0 ∨ sb = 1 - (y (some i) : ℝ)) →
        stateTestPassesWithGamma appEGamma paperCostTable (alg1Run n hist)
          (exposure hist (some i) w) (indepCoverage hist (some i) w)
          (some i) w (ClmDAppE.oracleAction selFn ctrlFn y).d
          ((ClmDAppE.oracleAction selFn ctrlFn y).Z (some i))
          (y (some i) : ℝ) sb (relevanceBit a (some i) w)) := by
  obtain ⟨hd, hZ⟩ := oracleAction_eq hspec y hnn hsum
  obtain ⟨hsimp, hctl, htests⟩ := hspec n y hnn hsum
  rw [hd, hZ]
  refine ⟨fun h0 => ?_, fun hpos w hw sb hsb => ?_⟩
  · have h1 : (y (some i) : ℝ) = 0 := (htests i).1 h0
    exact_mod_cast h1
  have hmesh3 := (h_clm_5_4_mesh paperCostTable h_clm_v1).2.2
  have hb0 : (0 : ℝ) ≤ (y (some i) : ℝ) := by exact_mod_cast hnn (some i)
  have hb1 : (y (some i) : ℝ) ≤ 1 := by
    have h1 : y (some i) ≤ ∑ v, y v :=
      Finset.single_le_sum (fun v _ => hnn v) (Finset.mem_univ _)
    rw [hsum] at h1
    exact_mod_cast h1
  have hbench : ValidBenchmarkCoeffs (y (some i) : ℝ) sb := by
    rcases hsb with rfl | rfl
    · exact ⟨hb0, hb1, le_rfl, by linarith⟩
    · exact ⟨hb0, hb1, by linarith, le_rfl⟩
  have hσ : IsRelevanceBit (relevanceBit a (some i) w) := by
    unfold IsRelevanceBit relevanceBit
    split_ifs <;> simp
  refine hmesh3 n hist (some i) w hw _ _ hsimp hpos (fun π => hctl (some i) π hpos)
    appEGamma (y (some i) : ℝ) sb (relevanceBit a (some i) w) hbench hσ ?_
  refine (htests i).2 hpos sb ?_ (relevanceBit a (some i) w) ?_
  · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hsb
  · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hσ

end Proof_clm_e_poly_time

-- [UL:SIGNATURE] hypotheses = statements used: (V1) validity of the cost table, Claim 5.4 (mesh
-- tests imply state tests), Claim E.5 (payoff bound), Appendix D at γ = 0.60001 with
-- polynomial-time computability, and the implementation/bit-complexity half of Appendix E.
theorem P_clm_e_poly_time (h_clm_v1 : S_clm_v1) (h_clm_5_4_mesh : S_clm_5_4_mesh) (h_clm_e_payoff_bound : S_clm_e_payoff_bound) (h_clm_d_appE : S_clm_d_appE) (h_clm_e_impl : S_clm_e_impl) : S_clm_e_poly_time := by
  obtain ⟨sel, ctrl, selFn, ctrlFn, Cd, kd, hsel, hctrl, hspec⟩ := h_clm_d_appE
  obtain ⟨C, k, himpl⟩ := h_clm_e_impl sel ctrl selFn ctrlFn Cd kd hsel hctrl hspec
  refine ⟨C, k, fun ε hε => ?_⟩
  have hm : 0 < Nat.ceil (1 / ε) := Nat.ceil_pos.mpr (one_div_pos.mpr hε)
  obtain ⟨P, hcost, hval⟩ := himpl (Nat.ceil (1 / ε)) hm
  refine ⟨P, hcost, fun n input => ?_⟩
  rw [hval n input]
  have hmR : (0 : ℝ) < ((Nat.ceil (1 / ε) : ℕ) : ℝ) := Nat.cast_pos.mpr hm
  have hratio := Proof_clm_e_poly_time.Ratio.appEMeasAlg_ratio h_clm_e_payoff_bound
    (1 / ((Nat.ceil (1 / ε) : ℕ) : ℝ)) (one_div_pos.mpr hmR)
    (ClmDAppE.oracleAction selFn ctrlFn)
    (fun hist a y hnn hsum i =>
      Proof_clm_e_poly_time.oracleAction_state_tests h_clm_v1 h_clm_5_4_mesh hspec
        hist a y hnn hsum i)
    (input.map CostModel.RatArrival.toArrival)
  -- `1/⌈1/ε⌉ ≤ ε`
  have hle : 1 / ((Nat.ceil (1 / ε) : ℕ) : ℝ) ≤ (ε : ℝ) := by
    have h1 : (1 / ε : ℚ) ≤ ((Nat.ceil (1 / ε) : ℕ) : ℚ) := Nat.le_ceil _
    have h2 : (1 : ℝ) / (ε : ℝ) ≤ ((Nat.ceil (1 / ε) : ℕ) : ℝ) := by exact_mod_cast h1
    have hεR : (0 : ℝ) < (ε : ℝ) := Rat.cast_pos.mpr hε
    rw [div_le_iff₀ hεR] at h2
    rw [div_le_iff₀ hmR]
    linarith [mul_comm ((Nat.ceil (1 / ε) : ℕ) : ℝ) (ε : ℝ)]
  have hopt := Proof_clm_e_poly_time.Ratio.optValue_nonneg
    (input.map CostModel.RatArrival.toArrival)
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hopt) hratio

end UL
