import UL.Stmt.clm_v1
import UL.Proof.clm_v1.H1
import UL.Proof.clm_v1.H2

set_option autoImplicit false

namespace UL

private lemma evalAtKnot_valid (τ : Fin 4) (e : Fin 2) (j : Fin 12) :
    (0 ≤ paperCostTable.a j ∧ paperCostTable.a j ≤ 1) ∧
    (∀ v ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ paperCostTable.a j * v ∧
      paperCostTable.a j * v ≤ paperCostTable.evalAtKnot τ e j v ∧
      paperCostTable.evalAtKnot τ e j v ≤ 1) ∧
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun v => paperCostTable.evalAtKnot τ e j v) ∧
    (∀ ⦃v v' : ℝ⦄, 0 ≤ v → v ≤ v' → v' ≤ 1 →
      0 ≤ paperCostTable.evalAtKnot τ e j v' - paperCostTable.evalAtKnot τ e j v ∧
        paperCostTable.evalAtKnot τ e j v' - paperCostTable.evalAtKnot τ e j v ≤ v' - v) := by
  have ha := Proof_clm_v1.paperCostTable_a_bounds j
  refine ⟨ha, fun v hv => ?_, ?_, fun v v' hv0 hvv' hv'1 => ?_⟩
  · exact Proof_clm_v1.meshInterp_bounds_of_discrete (Proof_clm_v1.knotFn τ e j)
      (paperCostTable.a j) ha.1 (Proof_clm_v1.knotFn_low τ e j)
      (Proof_clm_v1.knotFn_up τ e j) hv.1 hv.2
  · exact Proof_clm_v1.meshInterp_convexOn_of_convex (Proof_clm_v1.knotFn τ e j)
      (Proof_clm_v1.knotFn_convex τ e j)
  · exact Proof_clm_v1.meshInterp_slopes_of_convex (Proof_clm_v1.knotFn τ e j)
      (Proof_clm_v1.knotFn_slope_nonneg τ e j) (Proof_clm_v1.knotFn_slope_le_one τ e j)
      (Proof_clm_v1.knotFn_convex τ e j) hv0 hvv' hv'1

private lemma eval_valid_at_q (τ : Fin 4) (e : Fin 2) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) maxExposure) :
    (0 ≤ paperCostTable.evalBaseline q ∧ paperCostTable.evalBaseline q ≤ 1) ∧
    (∀ v ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ paperCostTable.evalBaseline q * v ∧
      paperCostTable.evalBaseline q * v ≤ paperCostTable.eval τ e q v ∧
      paperCostTable.eval τ e q v ≤ 1) ∧
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun v => paperCostTable.eval τ e q v) ∧
    (∀ v v' : ℝ, 0 ≤ v → v ≤ v' → v' ≤ 1 →
      0 ≤ paperCostTable.eval τ e q v' - paperCostTable.eval τ e q v ∧
        paperCostTable.eval τ e q v' - paperCostTable.eval τ e q v ≤ v' - v) := by
  rcases Proof_clm_v1.exposureInterp_cases Proof_clm_v1.exposureKnot_strictMono
      Proof_clm_v1.exposureKnot_zero Proof_clm_v1.exposureKnot_last hq with
    ⟨_, hfun⟩ | ⟨_, hfun⟩ | ⟨j, t, ht0, ht1, hfun⟩
  · have hbase : paperCostTable.evalBaseline q = paperCostTable.a 0 := hfun paperCostTable.a
    have heval : ∀ v, paperCostTable.eval τ e q v = paperCostTable.evalAtKnot τ e 0 v :=
      fun v => hfun _
    simp only [hbase, heval]
    obtain ⟨ha, hb, hc, hs⟩ := evalAtKnot_valid τ e 0
    exact ⟨ha, hb, hc, fun v v' => @hs v v'⟩
  · have hbase : paperCostTable.evalBaseline q = paperCostTable.a 11 := hfun paperCostTable.a
    have heval : ∀ v, paperCostTable.eval τ e q v = paperCostTable.evalAtKnot τ e 11 v :=
      fun v => hfun _
    simp only [hbase, heval]
    obtain ⟨ha, hb, hc, hs⟩ := evalAtKnot_valid τ e 11
    exact ⟨ha, hb, hc, fun v v' => @hs v v'⟩
  · have hbase : paperCostTable.evalBaseline q =
        (1 - t) * paperCostTable.a j.castSucc + t * paperCostTable.a j.succ := hfun paperCostTable.a
    have heval : ∀ v, paperCostTable.eval τ e q v =
        (1 - t) * paperCostTable.evalAtKnot τ e j.castSucc v +
          t * paperCostTable.evalAtKnot τ e j.succ v := fun v => hfun _
    simp only [hbase, heval]
    obtain ⟨ha0, hb0, hc0, hs0⟩ := evalAtKnot_valid τ e j.castSucc
    obtain ⟨ha1, hb1, hc1, hs1⟩ := evalAtKnot_valid τ e j.succ
    obtain ⟨ha, hb, hc, hs⟩ := Proof_clm_v1.qInterp_preserves_def52 ht0 ht1 ha0 ha1 hb0 hb1 hc0 hc1 hs0 hs1
    dsimp only at hb
    exact ⟨ha, hb, hc, fun v v' => @hs v v'⟩

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_v1 : S_clm_v1 := by
  unfold S_clm_v1 CostTable.Valid
  refine ⟨fun τ e => Proof_clm_v1.paperCostTable_F_zero τ e, fun q hq => ?_, fun τ e q hq => ?_⟩
  · exact (eval_valid_at_q 0 0 hq).1
  · exact (eval_valid_at_q τ e hq).2

end UL
