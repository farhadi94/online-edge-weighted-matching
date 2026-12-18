import UL.Stmt.clm_e_poly_time
import UL.Stmt.clm_sec10_polytime
import UL.Stmt.clm_v1
import UL.Stmt.clm_v2
import UL.Stmt.clm_v3
import UL.Stmt.clm_v4
import UL.Stmt.clm_v5
import UL.Stmt.clm_price_averaging
import UL.Stmt.lem_4_2
import UL.Stmt.lem_5_6
import UL.Stmt.lem_7_1
import UL.Stmt.lem_7_2
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped ENNReal

namespace UL

namespace Proof_clm_sec10_polytime

open scoped ENNReal

/-- For a fixed `ε`, the bound `C (s + m)^k` with `m = ⌈1/ε⌉` is a polynomial in the input size
`s ≥ 1` alone. -/
lemma cost_bound_fixed_eps (C k m s : ℕ) (hs : 1 ≤ s) :
    C * (s + m) ^ k ≤ (C * (1 + m) ^ k) * s ^ k := by
  have h : s + m ≤ (1 + m) * s := by nlinarith
  calc C * (s + m) ^ k ≤ C * ((1 + m) * s) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)
    _ = (C * (1 + m) ^ k) * s ^ k := by rw [mul_pow]; ring

lemma inputBitSize_pos (n : ℕ) (input : List (CostModel.RatArrival n)) :
    1 ≤ CostModel.inputBitSize n input := by
  unfold CostModel.inputBitSize; omega

end Proof_clm_sec10_polytime

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_sec10_polytime (h_clm_v1 : S_clm_v1) (h_clm_v2 : S_clm_v2) (h_clm_v3 : S_clm_v3) (h_clm_v4 : S_clm_v4) (h_clm_v5 : S_clm_v5) (h_clm_price_averaging : S_clm_price_averaging) (h_lem_4_2 : S_lem_4_2) (h_lem_5_6 : S_lem_5_6) (h_lem_7_1 : S_lem_7_1) (h_lem_7_2 : S_lem_7_2) (h_clm_e_poly_time : S_clm_e_poly_time) : S_clm_sec10_polytime := by
  obtain ⟨C, k, hCk⟩ := h_clm_e_poly_time
  have h_forall : ∀ (ε : ℚ), 0 < ε →
      ∃ (P : CostModel.OnlineProg) (C' k' : ℕ),
        (∀ (n : ℕ) (input : List (CostModel.RatArrival n)),
          P.expectedCost n input ≤ ((C' * (CostModel.inputBitSize n input) ^ k' : ℕ) : ℝ≥0∞)) ∧
        (∀ (n : ℕ) (input : List (CostModel.RatArrival n)),
          expectedAlgValue (P.toAlg n) (input.map CostModel.RatArrival.toArrival) ≥
            ((60001 / 100000 : ℝ) - (ε : ℝ)) *
              optValue (input.map CostModel.RatArrival.toArrival)) := by
    intro ε hε
    obtain ⟨P, hcost, hratio⟩ := hCk ε hε
    refine ⟨P, C * (1 + Nat.ceil (1 / ε)) ^ k, k, fun n input => ?_, fun n input => ?_⟩
    · refine (hcost n input).trans ?_
      exact_mod_cast Proof_clm_sec10_polytime.cost_bound_fixed_eps C k (Nat.ceil (1 / ε))
        (CostModel.inputBitSize n input) (Proof_clm_sec10_polytime.inputBitSize_pos n input)
    · have hγ : appEGamma = (60001 / 100000 : ℝ) := by
        simp [appEGamma, appEGammaQ]
      simpa [hγ] using hratio n input
  refine ⟨h_forall, ?_⟩
  obtain ⟨P, C', k', hcost, hratio⟩ := h_forall (1 / 100000 : ℚ) (by norm_num)
  refine ⟨P, C', k', hcost, fun n input => ?_⟩
  have hcoeff : ((60001 / 100000 : ℝ) - ((1 / 100000 : ℚ) : ℝ)) = (6 / 10 : ℝ) := by norm_num
  have h := hratio n input
  rw [hcoeff] at h
  exact h

end UL
