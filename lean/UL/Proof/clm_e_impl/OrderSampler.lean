import UL.Proof.clm_e_impl.SimStep
set_option autoImplicit false

/-! Sampling the permanent order: draw classes independently, and insert each vertex at a uniform
position among the earlier vertices of its class. -/

namespace UL.Proof_clm_e_impl

open scoped ENNReal

/-- Class of a uniform draw from `{0, …, 99}`. -/
def clsOf (x : ℕ) : ℕ := if x < 9 then 0 else if x < 24 then 1 else if x < 50 then 2 else 3

/-- Number of entries of class `c`. -/
def cnt (c : ℕ) (S : List (ℕ × ℕ)) : ℕ := (S.filter fun x => decide (x.1 = c)).length

/-- Make room at position `i` of class `c`. -/
def bump (c i : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := if x.1 = c ∧ i ≤ x.2 then (x.1, x.2 + 1) else x

def unbump (c i : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := if x.1 = c ∧ i < x.2 then (x.1, x.2 - 1) else x

/-- One insertion; entries are `(class, position within the class)`. -/
noncomputable def ordK (S : List (ℕ × ℕ)) (_ : Unit) : PMF (List (ℕ × ℕ)) :=
  (CostModel.uniformNat 100).bind fun x =>
    (CostModel.uniformNat (cnt (clsOf x) S + 1)).map fun i =>
      S.map (bump (clsOf x) i) ++ [(clsOf x, i)]

/-- Law after `N` insertions. -/
noncomputable def ordPMF : ℕ → PMF (List (ℕ × ℕ))
  | 0 => PMF.pure []
  | N + 1 => (ordPMF N).bind fun S => ordK S ()

/-- Class probabilities. -/
noncomputable def qCls (c : ℕ) : ℝ≥0∞ := ((CostModel.uniformNat 100).map clsOf) c

/-- Probability of a valid list. -/
noncomputable def ordF (S : List (ℕ × ℕ)) : ℝ≥0∞ :=
  (S.map fun x => qCls x.1).prod * ∏ c ∈ Finset.range 4, ((cnt c S).factorial : ℝ≥0∞)⁻¹

/-- Within each class the positions are distinct and below the class size. -/
def OrdValid (S : List (ℕ × ℕ)) : Prop :=
  S.Nodup ∧ ∀ x ∈ S, x.1 < 4 ∧ x.2 < cnt x.1 S

lemma unbump_fst (c i : ℕ) (x : ℕ × ℕ) : (unbump c i x).1 = x.1 := by unfold unbump; split_ifs <;> rfl

lemma cnt_unbump (c i d : ℕ) (S : List (ℕ × ℕ)) : cnt d (S.map (unbump c i)) = cnt d S := by
  unfold cnt; rw [List.filter_map, List.length_map]
  congr 2; funext x; simp [unbump_fst]

lemma cnt_append_single (d : ℕ) (S : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    cnt d (S ++ [x]) = cnt d S + if x.1 = d then 1 else 0 := by
  unfold cnt; rw [List.filter_append, List.length_append]
  by_cases h : x.1 = d <;> simp [h]

lemma bump_unbump {c i : ℕ} {x : ℕ × ℕ} (h : x ≠ (c, i)) : bump c i (unbump c i x) = x := by
  obtain ⟨a, r⟩ := x
  unfold bump unbump
  by_cases ha : a = c
  · subst ha
    have hr : r ≠ i := fun hr => h (by rw [hr])
    by_cases h1 : i < r
    · simp only [h1, and_self, if_true]; rw [if_pos ⟨trivial, by omega⟩]
      exact Prod.ext rfl (by simp; omega)
    · simp only [h1, and_false, if_false]; rw [if_neg (by omega)]
  · simp [ha]

lemma ord_lower : ∀ (N : ℕ) (S : List (ℕ × ℕ)), S.length = N → OrdValid S → ordF S ≤ ordPMF N S
  | 0, S, hl, _ => by
      have : S = [] := List.length_eq_zero_iff.1 hl
      subst this; simp [ordF, ordPMF, cnt]
  | N + 1, S, hl, hv => by
      rcases List.eq_nil_or_concat S with rfl | ⟨T, ⟨c, i⟩, rfl⟩
      · simp at hl
      rw [List.concat_eq_append] at hl hv ⊢
      obtain ⟨hnd, hb⟩ := hv
      have hTlen : T.length = N := by simpa using hl
      have hnot : (c, i) ∉ T := by
        have := List.nodup_append.1 hnd
        intro h; exact this.2.2 _ h _ (by simp) rfl
      have hci := hb (c, i) (by simp)
      rw [cnt_append_single] at hci; simp only [if_true] at hci
      set T' := T.map (unbump c i) with hT'
      have hback : T'.map (bump c i) = T := by
        rw [hT', List.map_map]
        conv_rhs => rw [← List.map_id T]
        exact List.map_congr_left fun x hx => bump_unbump fun h => hnot (h ▸ hx)
      have hv' : OrdValid T' := by
        refine ⟨?_, ?_⟩
        · exact List.Nodup.of_map (bump c i) (hback ▸ (List.nodup_append.1 hnd).1)
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
          have h1 := hb x (by simp [hx])
          rw [cnt_append_single] at h1
          rw [unbump_fst, hT', cnt_unbump]
          refine ⟨h1.1, ?_⟩
          have hne : x ≠ (c, i) := fun h => hnot (h ▸ hx)
          obtain ⟨a, r⟩ := x
          simp only at h1 ⊢
          unfold unbump
          by_cases ha : a = c
          · subst ha
            simp only [if_true] at h1
            have hr : r ≠ i := fun hr => hne (by rw [hr])
            by_cases h2 : i < r
            · simp only [h2, and_self, if_true]; omega
            · simp only [h2, and_false, if_false]; omega
          · simp only [ha, false_and, if_false]
            have : ¬ c = a := fun h => ha h.symm
            simp only [this, if_false] at h1; omega
      have ih := ord_lower N T' (by rw [hT', List.length_map, hTlen]) hv'
      have hF : ordF (T ++ [(c, i)]) = ordF T' * (qCls c * ((cnt c T : ℕ) + 1 : ℝ≥0∞)⁻¹) := by
        unfold ordF
        have e1 : (T'.map fun x => qCls x.1) = T.map fun x => qCls x.1 := by
          rw [hT', List.map_map]; exact List.map_congr_left fun x _ => by simp [unbump_fst]
        have e2 : ∏ d ∈ Finset.range 4, ((cnt d (T ++ [(c, i)])).factorial : ℝ≥0∞)⁻¹ =
            (∏ d ∈ Finset.range 4, ((cnt d T).factorial : ℝ≥0∞)⁻¹) *
              ((cnt c T : ℕ) + 1 : ℝ≥0∞)⁻¹ := by
          have hmem : c ∈ Finset.range 4 := Finset.mem_range.2 hci.1
          rw [← Finset.mul_prod_erase _ _ hmem,
            ← Finset.mul_prod_erase _ (fun d => ((cnt d T).factorial : ℝ≥0∞)⁻¹) hmem]
          have e3 : ∏ d ∈ (Finset.range 4).erase c, ((cnt d (T ++ [(c, i)])).factorial : ℝ≥0∞)⁻¹ =
              ∏ d ∈ (Finset.range 4).erase c, ((cnt d T).factorial : ℝ≥0∞)⁻¹ := by
            refine Finset.prod_congr rfl fun d hd => ?_
            rw [cnt_append_single, if_neg (Finset.ne_of_mem_erase hd).symm, add_zero]
          rw [e3, cnt_append_single, if_pos rfl, Nat.factorial_succ, Nat.cast_mul,
            ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (ENNReal.natCast_ne_top _))]
          push_cast; ring
        rw [e1, e2, List.map_append, List.prod_append]
        simp only [hT', cnt_unbump, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one]
        ring
      rw [hF, ordPMF, PMF.bind_apply]
      refine le_trans (mul_le_mul_left ih _) (le_trans (mul_le_mul_right ?_ _)
        (ENNReal.le_tsum T'))
      unfold ordK qCls
      rw [PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun x => ?_
      by_cases hx : c = clsOf x
      · rw [if_pos hx]
        refine mul_le_mul_right ?_ _
        rw [PMF.map_apply]
        refine le_trans ?_ (ENNReal.le_tsum i)
        rw [← hx, if_pos (by rw [hback]), hT', cnt_unbump, uniformNat_apply (by omega),
          if_pos hci.2]
        push_cast; exact le_rfl
      · rw [if_neg hx, zero_mul]; exact zero_le _

/-- A PMF dominating the pushforward of another along an injection is that pushforward. -/
lemma eq_map_of_le {α β : Type*} {p : PMF β} {q : PMF α} {g : α → β} (hg : Function.Injective g)
    (h : ∀ x, q x ≤ p (g x)) : p = q.map g := by
  classical
  have hle : ∀ y, (q.map g) y ≤ p y := by
    intro y
    rw [PMF.map_apply]
    by_cases hy : ∃ x, y = g x
    · obtain ⟨x, rfl⟩ := hy
      rw [tsum_eq_single x fun x' hx' => if_neg fun he => hx' (hg he).symm, if_pos rfl]
      exact h x
    · rw [ENNReal.tsum_eq_zero.2 fun x => if_neg fun he => hy ⟨x, he⟩]; exact zero_le _
  refine PMF.ext fun y => le_antisymm ?_ (hle y)
  by_contra hlt; push_neg at hlt
  have := ENNReal.tsum_lt_tsum (f := q.map g) (g := p) (by rw [PMF.tsum_coe]; simp) hle hlt
  rw [PMF.tsum_coe, PMF.tsum_coe] at this
  exact lt_irrefl _ this

end UL.Proof_clm_e_impl
