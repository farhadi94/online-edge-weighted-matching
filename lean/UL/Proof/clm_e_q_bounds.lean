import UL.Stmt.clm_e_q_bounds
import UL.Stmt.lem_5_6
import UL.Stmt.clm_d_main
import UL.Proof.clm_e_q_bounds.Basic
set_option autoImplicit false

namespace UL

open MeasureTheory UL.Proof_clm_e_q_bounds

private lemma clm_e_q_bounds_p_le_one {n : ℕ} {p : Option (Fin n) → ℝ}
    (hp : p ∈ stdSimplex ℝ (Option (Fin n))) (i : Option (Fin n)) : p i ≤ 1 :=
  hp.2 ▸ Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)

/-- Part 1 of Claim E.2: `Q(ξ, p)` is the minimum of (12) over level-wise `s_i(w) ∈ [0, 1 - p_i]`. -/
private lemma clm_e_q_bounds_isLeast {n : ℕ} (history : List (Arrival n × SelectionAction n))
    (a : Arrival n) (ξ : SelectionAction n) (p : Option (Fin n) → ℝ)
    (hp : p ∈ stdSimplex ℝ (Option (Fin n))) :
    IsLeast
      { val : ℝ | ∃ s : Fin n → ℝ → ℝ,
        (∀ i : Fin n,
          MeasureTheory.AEStronglyMeasurable (s i) (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))) ∧
        (∀ i : Fin n, ∀ w ∈ Set.Ioi (0 : ℝ), 0 ≤ s i w ∧ s i w ≤ 1 - p (some i)) ∧
        val =
          expectedGain history a ξ +
            ∑ i : Fin n,
              (p (some i) *
                  (qGamePotential paperCostTable history (some i) - appEGamma * a.weight i) +
                ∫ w in Set.Ioi (0 : ℝ),
                  s i w *
                    (levelPotentialIntegrand paperCostTable history (some i) w -
                      postLevelPotentialIntegrand paperCostTable history a ξ (some i) w)) }
      (appEQGamePayoff paperCostTable history a ξ p) := by
  refine ⟨⟨fun i => sStar history a ξ p i, fun i => aestronglyMeasurable_sStar history a ξ p i,
    fun i w _ => ?_, ?_⟩, ?_⟩
  · have h1 := clm_e_q_bounds_p_le_one hp (some i)
    show 0 ≤ sStar history a ξ p i w ∧ sStar history a ξ p i w ≤ 1 - p (some i)
    rcases sStar_mem history a ξ p i w with h | h <;> rw [h] <;> constructor <;> linarith
  · rw [appEQGamePayoff_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_sStar]
  · rintro val ⟨s, hs_meas, hs_bd, rfl⟩
    rw [appEQGamePayoff_eq]
    gcongr with i _
    exact integral_ge_sStar history a ξ p i (hp.1 (some i)) (s i) (hs_meas i) (hs_bd i)

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_clm_e_q_bounds (h_lem_5_6 : S_lem_5_6) (h_clm_d_main : S_clm_d_main) : S_clm_e_q_bounds := by
  unfold S_clm_e_q_bounds
  unfold S_lem_5_6 at h_lem_5_6
  unfold S_clm_d_main at h_clm_d_main
  refine ⟨fun n history a ξ p hp => ⟨clm_e_q_bounds_isLeast history a ξ p hp, fun s hs => ?_⟩,
    fun n history a p ξ hp htests => ?_⟩
  · -- Part 1b: `P(ξ, p, s) ≥ Q(ξ, p)` for every feasible `(p, s) ∈ 𝒟`.
    have hbd : ∀ i : Fin n, ∀ w ∈ Set.Ioi (0 : ℝ), 0 ≤ s i ∧ s i ≤ 1 - p (some i) := by
      intro i w _
      have h1 := hs.2.2.2 i
      simp only at h1
      exact ⟨hs.2.1 i, by linarith⟩
    have hmem : rowGamePayoffWith paperCostTable appEGamma history a ξ (fun i => p (some i)) s =
        expectedGain history a ξ +
          ∑ i : Fin n,
            (p (some i) *
                (qGamePotential paperCostTable history (some i) - appEGamma * a.weight i) +
              ∫ w in Set.Ioi (0 : ℝ),
                s i * (levelPotentialIntegrand paperCostTable history (some i) w -
                    postLevelPotentialIntegrand paperCostTable history a ξ (some i) w)) := by
      have hgain : rowGameGain history a ξ = expectedGain history a ξ := rfl
      unfold rowGamePayoffWith
      rw [hgain]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul,
        integral_sub (integrableOn_c history a ξ i) (integrableOn_c' history a ξ i)]
      rfl
    exact (clm_e_q_bounds_isLeast history a ξ p hp).2
      ⟨fun i _ => s i, fun i => aestronglyMeasurable_const, hbd, hmem⟩
  · -- Part 2: passing both endpoint tests at every level (γ = 0.60001) gives `Q(ξ, p) ≥ 0`.
    have hvertex : ∀ i : Fin n,
        let st := alg1Run n history
        let st' := alg1Step st a ξ
        letI := st'.instMeasurableSpace
        0 ≤ (∫ q : st'.Ω, (st'.value q (some i) - st.value q.1 (some i)) ∂st'.μ) +
          (p (some i) *
              (qGamePotential paperCostTable history (some i) - appEGamma * a.weight i) +
            ∫ w in Set.Ioi (0 : ℝ), sStar history a ξ p i w *
              (levelPotentialIntegrand paperCostTable history (some i) w -
                postLevelPotentialIntegrand paperCostTable history a ξ (some i) w)) := by
      intro i
      have hp0 := hp.1 (some i)
      have hp1 := clm_e_q_bounds_p_le_one hp (some i)
      have hcases : (0 < ξ.d (some i) ∧
          ∀ w : ℝ, 0 < w →
            stateTestPassesWithGamma appEGamma paperCostTable (alg1Run n history)
              (exposure history (some i) w) (indepCoverage history (some i) w) (some i) w ξ.d
              (ξ.Z (some i)) (p (some i)) (sStar history a ξ p i w)
              (relevanceBit a (some i) w)) ∨
          (ξ.d (some i) = 0 ∧ p (some i) = 0) := by
        by_cases hd : ξ.d (some i) = 0
        · exact Or.inr ⟨hd, (htests i).1 hd⟩
        · have hpos : 0 < ξ.d (some i) :=
            lt_of_le_of_ne (ξ.d_mem_simplex.1 (some i)) (Ne.symm hd)
          exact Or.inl ⟨hpos, fun w hw =>
            (htests i).2 hpos w hw _ (sStar_mem history a ξ p i w)⟩
      have h := h_lem_5_6.2 paperCostTable paperValid appEGamma n history a ξ (some i)
        (p (some i)) (sStar history a ξ p i) (aestronglyMeasurable_sStar history a ξ p i)
        (fun w _ => by
          unfold ValidBenchmarkCoeffs
          refine ⟨hp0, hp1, ?_, ?_⟩ <;>
            rcases sStar_mem history a ξ p i w with h | h <;> rw [h] <;> linarith)
        hcases
      dsimp only at h ⊢
      rw [← add_assoc]
      exact h
    have hG := expectedGain_eq_sum history a ξ
    dsimp only at hG
    rw [appEQGamePayoff_eq, hG, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [← integral_sStar history a ξ p i]
    have h := hvertex i
    dsimp only at h
    exact h

end UL
