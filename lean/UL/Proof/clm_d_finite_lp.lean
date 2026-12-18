import UL.Stmt.clm_d_finite_lp
import UL.Stmt.clm_d_frozen_price
import UL.Stmt.clm_d_sorting
import UL.Stmt.lem_7_2
import UL.Proof.clm_d_finite_lp.Race4.TrialCount
import UL.Proof.clm_d_finite_lp.Race4.Completeness
import UL.Proof.clm_d_finite_lp.Race4.ReducedLP
import UL.Proof.clm_d_finite_lp.Race4.PolyCore
import UL.Proof.clm_d_finite_lp.Race4.PolyEnum
import UL.Proof.clm_d_finite_lp.Race4.PolySolve
set_option autoImplicit false
set_option linter.unusedVariables false

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_d_finite_lp (h_clm_d_frozen_price : S_clm_d_frozen_price) (h_clm_d_sorting : S_clm_d_sorting) (h_lem_7_2 : S_lem_7_2) : S_clm_d_finite_lp := by
  intro rules hvalid
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨1 + 2 * 2 ^ rules.length, 3 * rules.length, fun inp =>
      Proof_clm_d_finite_lp.Race4.enumerateTrials_length_bound rules inp.n inp.p⟩
  · intro inp dStar hd hanti hbnd
    exact Proof_clm_d_finite_lp.Race4.part1_completeness rules hvalid inp dStar hd hanti hbnd
  · exact Proof_clm_d_finite_lp.Race4.enumerateTrials_tm2 rules
  · have hpoly : Proof_clm_d_finite_lp.Race4.Poly
        (Proof_clm_d_finite_lp.Race4.ReducedLP.solveList rules) :=
      Proof_clm_d_finite_lp.Race4.poly_solveList rules
    obtain ⟨Q, hQ⟩ := hpoly.size_bound
    let P : Polynomial ℕ := Q.comp (Polynomial.C (3 : ℕ) * Polynomial.X + Polynomial.C (2 : ℕ))
    have htm := Proof_clm_d_finite_lp.Race4.Poly.toTM2_listRat
      (Proof_clm_d_finite_lp.Race4.ReducedLP.solveList rules) hpoly
    refine ⟨Proof_clm_d_finite_lp.Race4.ReducedLP.solveFn rules, P, htm, fun inp => ?_⟩
    obtain ⟨hlen, hmem, hanti, htrial, hbnd⟩ :=
      Proof_clm_d_finite_lp.Race4.ReducedLP.solveFn_spec h_clm_d_sorting rules hvalid inp
    refine ⟨hlen, hmem, hanti, htrial, hbnd, ?_⟩
    let ps := List.ofFn inp.p
    let dList := Proof_clm_d_finite_lp.Race4.ReducedLP.solveList rules ps
    have hout : ClmDFiniteLP.listRatBitLen dList ≤
        (Proof_clm_d_finite_lp.Race4.PEnc.enc dList).length := by
      rw [Proof_clm_d_finite_lp.Race4.enc_listRat_eq]
      have hl := Proof_clm_d_finite_lp.Race4.encodeListRat_length dList
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have hin : (Proof_clm_d_finite_lp.Race4.PEnc.enc ps).length ≤
        3 * (inp.n + 1 + ClmDFiniteLP.listRatBitLen ps) + 2 := by
      rw [Proof_clm_d_finite_lp.Race4.enc_listRat_eq]
      have hl := Proof_clm_d_finite_lp.Race4.encodeListRat_length ps
      have hps : ps.length = inp.n + 1 := by simp [ps]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have h1 := hout.trans (hQ ps)
    have h2 := Proof_clm_d_finite_lp.Race4.poly_eval_mono Q hin
    have hP : P.eval (inp.n + 1 + ClmDFiniteLP.listRatBitLen ps) =
        Q.eval (3 * (inp.n + 1 + ClmDFiniteLP.listRatBitLen ps) + 2) := by
      simp [P, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
    exact le_of_le_of_eq (le_trans h1 h2) hP.symm

end UL
