import Mathlib
set_option autoImplicit false

/-! Expectations of real functions under finitely supported PMFs. -/

namespace UL.Proof_clm_e_impl

/-- Finite support. -/
def FinSupp {α : Type*} (p : PMF α) : Prop := p.support.Finite

/-- Expectation. -/
noncomputable def E {α : Type*} (p : PMF α) (F : α → ℝ) : ℝ := ∑' x, (p x).toReal * F x

lemma FinSupp.pure {α : Type*} (a : α) : FinSupp (PMF.pure a) := by
  unfold FinSupp; rw [PMF.support_pure]; exact Set.finite_singleton a

lemma FinSupp.bind {α β : Type*} {p : PMF α} {f : α → PMF β} (hp : FinSupp p)
    (hf : ∀ a ∈ p.support, FinSupp (f a)) : FinSupp (p.bind f) := by
  unfold FinSupp; rw [PMF.support_bind]; exact hp.biUnion hf

lemma FinSupp.map {α β : Type*} {p : PMF α} (f : α → β) (hp : FinSupp p) :
    FinSupp (p.map f) := by
  unfold FinSupp; rw [PMF.support_map]; exact hp.image f

lemma FinSupp.of_finite {α : Type*} [Finite α] (p : PMF α) : FinSupp p := Set.toFinite _

lemma E_eq_sum {α : Type*} {p : PMF α} (s : Finset α) (hs : ∀ x ∈ p.support, x ∈ s)
    (F : α → ℝ) : E p F = ∑ x ∈ s, (p x).toReal * F x := by
  refine tsum_eq_sum fun x hx => ?_
  have : p x = 0 := by
    by_contra h; exact hx (hs x ((PMF.mem_support_iff _ _).2 h))
  simp [this]

lemma E_congr {α : Type*} {p : PMF α} {F G : α → ℝ} (h : ∀ x ∈ p.support, F x = G x) :
    E p F = E p G := by
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · rw [PMF.apply_eq_zero_iff _ _ |>.2 hx]; simp

@[simp] lemma E_pure {α : Type*} (a : α) (F : α → ℝ) : E (PMF.pure a) F = F a := by
  classical
  rw [E_eq_sum {a} (by simp) F]; simp

lemma E_bind {α β : Type*} {p : PMF α} {f : α → PMF β} (hp : FinSupp p)
    (hf : ∀ a ∈ p.support, FinSupp (f a)) (F : β → ℝ) :
    E (p.bind f) F = E p fun a => E (f a) F := by
  classical
  have hb : FinSupp (p.bind f) := hp.bind hf
  set s := hp.toFinset
  set t := hb.toFinset
  have hs : ∀ x ∈ p.support, x ∈ s := fun x hx => hp.mem_toFinset.2 hx
  have ht : ∀ x ∈ (p.bind f).support, x ∈ t := fun x hx => hb.mem_toFinset.2 hx
  have ht' : ∀ a ∈ p.support, ∀ x ∈ (f a).support, x ∈ t := fun a ha x hx =>
    ht x ((PMF.mem_support_bind_iff _ _ _).2 ⟨a, ha, hx⟩)
  rw [E_eq_sum t ht, E_eq_sum s hs]
  have h1 : ∀ b, ((p.bind f) b).toReal = ∑ a ∈ s, (p a).toReal * (f a b).toReal := by
    intro b
    rw [PMF.bind_apply, tsum_eq_sum (s := s), ENNReal.toReal_sum]
    · simp [ENNReal.toReal_mul]
    · exact fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    · intro a ha
      have : p a = 0 := by
        by_contra h; exact ha (hs a ((PMF.mem_support_iff _ _).2 h))
      simp [this]
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [E_eq_sum t (ht' a (hp.mem_toFinset.1 ha)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma E_map {α β : Type*} {p : PMF α} (hp : FinSupp p) (f : α → β) (F : β → ℝ) :
    E (p.map f) F = E p fun a => F (f a) := by
  have h := E_bind (f := fun a => PMF.pure (f a)) hp (fun a _ => FinSupp.pure _) F
  simp only [E_pure] at h
  rw [← h]; rfl

end UL.Proof_clm_e_impl
