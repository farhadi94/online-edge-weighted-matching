import UL.Stmt.cit_caratheodory
set_option autoImplicit false

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_cit_caratheodory : S_cit_caratheodory := by
  intro n S x hx
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨T, hTS, hind, hxT⟩ := hx
  rw [Finset.mem_convexHull'] at hxT
  obtain ⟨w, hw0, hw1, hwx⟩ := hxT
  have hcard : T.card ≤ n + 2 := by
    have h1 := hind.card_le_finrank_succ
    rw [Fintype.card_coe] at h1
    have h2 :
        Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : T → Fin (n + 1) → ℝ))) ≤ n + 1 := by
      simpa [Module.finrank_pi, Fintype.card_fin] using
        (Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : T → Fin (n + 1) → ℝ))))
    omega
  exact ⟨T, w, hTS, hcard, hind, hw0, hw1, hwx⟩

end UL
