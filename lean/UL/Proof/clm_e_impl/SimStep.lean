import UL.Proof.clm_e_impl.SimData
import UL.Proof.clm_e_impl.Levels
set_option autoImplicit false

/-! The random part of one selection-layer step on lists: scanning the vertices with exact rational
entry probabilities drawn from uniform integers. -/

namespace UL.Proof_clm_e_impl

open UL.ClmETrajectory
open UL.Proof_clm_e_trajectory_Race2
open scoped ENNReal

/-- A Bernoulli draw with rational parameter from one uniform integer. -/
lemma bernoulli_uniform {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (CostModel.uniformNat p.den).map (fun r => decide (r < p.num.toNat)) =
      bernoulliOfReal (p : ℝ) := by
  classical
  have hd : 0 < p.den := p.den_pos
  have hdR : (0 : ℝ) < p.den := by exact_mod_cast hd
  have hnum : ((p.num.toNat : ℕ) : ℝ) = (p : ℝ) * p.den := by
    have e1 : ((p.num.toNat : ℕ) : ℤ) = p.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 h0)
    have e2 : (p : ℝ) * p.den = (p.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num p
    rw [e2]; exact_mod_cast e1
  have hle : p.num.toNat ≤ p.den := by
    have : ((p.num.toNat : ℕ) : ℝ) ≤ p.den := by
      rw [hnum]; have : (p : ℝ) ≤ 1 := by exact_mod_cast h1
      nlinarith
    exact_mod_cast this
  have htrue : ((CostModel.uniformNat p.den).map (fun r => decide (r < p.num.toNat))) true =
      ENNReal.ofReal (p : ℝ) := by
    rw [PMF.map_apply, tsum_eq_sum (s := Finset.range p.num.toNat)]
    · have hsum := Finset.sum_congr (s₁ := Finset.range p.num.toNat) rfl
        (g := fun _ => (p.den : ℝ≥0∞)⁻¹)
        (f := fun r => if true = decide (r < p.num.toNat) then CostModel.uniformNat p.den r else 0)
        fun r hr => by
          have hr := Finset.mem_range.1 hr
          beta_reduce
          rw [if_pos (by simp [hr]), uniformNat_apply hd, if_pos (by omega)]
      refine Eq.trans ?_ (hsum.trans ?_)
      · exact Finset.sum_congr rfl fun r _ => by congr
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast p.den, ← ENNReal.ofReal_inv_of_pos hdR,
        ← ENNReal.ofReal_mul (by positivity), hnum]
      congr 1; field_simp
    · intro r hr
      rw [if_neg]; simpa using hr
  have hboth : ∀ q q' : PMF Bool, q true = q' true → q = q' := by
    intro q q' h
    refine PMF.ext fun b => ?_
    cases b with
    | true => exact h
    | false =>
      have e1 := q.tsum_coe; have e2 := q'.tsum_coe
      rw [tsum_bool] at e1 e2
      have e3 : q false + q' true = q' false + q' true := by rw [← h, e1, h, e2]
      exact (ENNReal.add_left_inj (PMF.apply_ne_top _ _)).1 e3
  refine hboth _ _ ?_
  rw [htrue, P12.bernoulliOfReal_true_of_mem (by exact_mod_cast h0) (by exact_mod_cast h1)]

/-- One entry draw: `e = (index, probability)`. -/
noncomputable def drawK (cur : ℕ) (e : ℕ × ℚ) : PMF ℕ :=
  (CostModel.uniformNat e.2.den).map fun r => if r < e.2.num.toNat then e.1 + 1 else cur

/-- Rows in scan order, with their entry probabilities. -/
def scanL (rows : List Row) : List (ℕ × ℚ) :=
  (List.range rows.length).flatMap fun k =>
    (rows.filter fun r => decide (rrL rows r = k)).map fun r => (r.ix, probL rows r)

lemma filter_single {α : Type} [DecidableEq α] : ∀ (l : List α) (x : α) (p : α → Bool), l.Nodup →
    x ∈ l → (∀ y ∈ l, p y = true ↔ y = x) → l.filter p = [x]
  | [], _, _, _, hx, _ => by simp at hx
  | a :: l, x, p, hnd, hx, hp => by
      obtain ⟨hna, hnd⟩ := List.nodup_cons.1 hnd
      by_cases ha : a = x
      · subst ha
        rw [List.filter_cons_of_pos ((hp a (by simp)).2 rfl)]
        congr 1
        rw [List.filter_eq_nil_iff]
        intro y hy hpy
        have := (hp y (by simp [hy])).1 hpy; subst this; exact hna hy
      · rw [List.filter_cons_of_neg (fun h => ha ((hp a (by simp)).1 h))]
        exact filter_single l x p hnd ((List.mem_cons.1 hx).resolve_left (Ne.symm ha))
          fun y hy => hp y (by simp [hy])

lemma scanL_eq {n : ℕ} {s : SimState n} (hg : GoodState s) (w : Option (Fin n) → ℚ)
    (act : RatAction n) : scanL ((verts n).map (rowOf s w act)) =
      (restrictOrder s.order).scanOrder.map fun v => (vix v, simEntryProb s act v) := by
  classical
  set π := restrictOrder s.order
  unfold scanL PermanentOrder.scanOrder
  rw [List.length_map, verts_length, List.map_ofFn]
  have hcard : Fintype.card (Option (Fin n)) = n + 1 := by simp
  have hstep : ∀ k, ∀ hk : k < n + 1, ((((verts n).map (rowOf s w act)).filter fun r =>
      decide (rrL ((verts n).map (rowOf s w act)) r = k)).map fun r =>
        (r.ix, probL ((verts n).map (rowOf s w act)) r)) =
      [(vix (π.rank.symm ⟨k, hcard.symm ▸ hk⟩), simEntryProb s act (π.rank.symm ⟨k, hcard.symm ▸ hk⟩))] := by
    intro k hk
    rw [List.filter_map, filter_single (verts n) (π.rank.symm ⟨k, hcard.symm ▸ hk⟩) _ (verts_nodup n)
      (mem_verts _)]
    · simp only [List.map_cons, List.map_nil, probL_eq hg]; rfl
    · intro y _
      simp only [Function.comp, decide_eq_true_eq, rrL_eq]
      rw [Equiv.eq_symm_apply, Fin.ext_iff]
  have hflat : ∀ (N : ℕ) (f : ℕ → List (ℕ × ℚ)) (g : Fin N → ℕ × ℚ),
      (∀ k (hk : k < N), f k = [g ⟨k, hk⟩]) → (List.range N).flatMap f = List.ofFn g := by
    intro N
    induction N with
    | zero => intro f g _; simp
    | succ N ih =>
      intro f g hfg
      rw [List.range_succ, List.flatMap_append, ih f (fun i => g i.castSucc)
        fun k hk => hfg k (by omega), List.ofFn_succ_last]
      simp [hfg N (by omega)]; rfl
  rw [hflat (n + 1) _ (fun i => (vix (π.rank.symm ⟨i.val, hcard.symm ▸ i.isLt⟩),
    simEntryProb s act (π.rank.symm ⟨i.val, hcard.symm ▸ i.isLt⟩))) hstep]
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp only [List.getElem_ofFn, Function.comp]

lemma entryProb_mem {n : ℕ} {h : List (RatArrival n × RatAction n)} {s : SimState n}
    (hs : s ∈ (simRun n h).support) (act : RatAction n) (v : Option (Fin n)) :
    0 ≤ simEntryProb s act v ∧ simEntryProb s act v ≤ 1 :=
  (P3.part3 n h s hs v).2.2.2.2.2.2.2.2.2.2.2.2.1 act

/-- The list scan has the law of the winner. -/
theorem scan_law {n : ℕ} {h : List (RatArrival n × RatAction n)} {s : SimState n}
    (hs : s ∈ (simRun n h).support) (w : Option (Fin n) → ℚ) (act : RatAction n) :
    foldK drawK 0 (scanL ((verts n).map (rowOf s w act))) = (simSampleWinner s act).map encW := by
  rw [scanL_eq (goodState_of_supp hs)]
  unfold simSampleWinner
  have key : ∀ (l : List (Option (Fin n))) (m : PMF (Option (Option (Fin n)))),
      (l.foldl (fun m_cur i => m_cur.bind fun cur =>
        (simEntryCoin s act i).map fun b => if b then some i else cur) m).map encW =
      m.bind fun cur => foldK drawK (encW cur) (l.map fun v => (vix v, simEntryProb s act v)) := by
    intro l
    induction l with
    | nil =>
      intro m; simp only [List.foldl_nil, List.map_nil, foldK]
      rw [← PMF.bind_pure_comp]; rfl
    | cons v l ih =>
      intro m
      rw [List.foldl_cons, ih, PMF.bind_bind]
      congr 1; funext cur
      simp only [List.map_cons, foldK]
      obtain ⟨h0, h1⟩ := entryProb_mem hs act v
      unfold simEntryCoin drawK
      rw [← bernoulli_uniform h0 h1, PMF.map_comp, PMF.bind_map, PMF.bind_map]
      congr 1; funext r
      simp only [Function.comp]
      by_cases hr : r < (simEntryProb s act v).num.toNat <;> simp [hr, encW]
  have := key (restrictOrder s.order).scanOrder (PMF.pure none)
  rw [PMF.pure_bind] at this
  exact this.symm

/-- All vertices after the winner is known. -/
def updAll (rows : List Row) (J : ℕ) : List VertD := rows.map fun r => updL rows J r

end UL.Proof_clm_e_impl
