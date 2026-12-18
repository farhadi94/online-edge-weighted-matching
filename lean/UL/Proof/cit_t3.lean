import UL.Stmt.cit_t3
import Vendor.FixedPointTheorems.kakutani
set_option autoImplicit false

namespace UL

-- [UL:SIGNATURE] fixed by ul.py: keep this header exactly (name, hypotheses, type).
theorem P_cit_t3 : S_cit_t3 := by
  intro k K hKne hKcmp hKcvx Γ hΓ hclosed
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hKcmp
  let f : K → Set (Fin k → ℝ) := fun x => Γ x.1
  have hf_cg : closedGraph f := by
    unfold closedGraph
    let g : K × K → K × (Fin k → ℝ) := fun p => (p.1, p.2.1)
    have hg_cont : Continuous g :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have himg : g '' {p : K × K | (p.2 : Fin k → ℝ) ∈ Γ (p.1 : Fin k → ℝ)} =
        {z : K × (Fin k → ℝ) | z.2 ∈ f z.1} := by
      ext ⟨x, y⟩
      simp only [Set.mem_image, Set.mem_setOf_eq, Prod.ext_iff, f, g]
      constructor
      · rintro ⟨⟨a, b⟩, hab, rfl, rfl⟩
        exact hab
      · intro hy
        have hyK : y ∈ K := (hΓ x.1 x.2).2.2 hy
        exact ⟨(x, ⟨y, hyK⟩), hy, rfl, rfl⟩
    rw [← himg]
    exact (hclosed.isCompact.image hg_cont).isClosed
  have hf_props : ∀ x : K, f x ⊆ K ∧ Convex ℝ (f x) ∧ (f x).Nonempty := by
    intro x
    obtain ⟨hne, hcvx, hsub⟩ := hΓ x.1 x.2
    exact ⟨hsub, hcvx, hne⟩
  obtain ⟨x, hx⟩ := kakutani_fixed_point K hKcvx hKcmp hKne f hf_cg hf_props
  exact ⟨x.1, x.2, hx⟩

end UL
