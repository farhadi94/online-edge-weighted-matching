import UL.Def.def_cost_model
import UL.Stmt.clm_e_trajectory
import UL.Proof.clm_e_trajectory.Race2.P3
set_option autoImplicit false

/-! The common-denominator argument of Appendix E (p. 44): along a simulated trajectory every
posterior tail of a vertex has a common denominator that grows at each arrival by at most the
common denominator `M` of that arrival's action, so bit lengths grow additively. -/

namespace UL.Proof_clm_e_impl

open UL.ClmETrajectory

/-- `N * x` is an integer. -/
def Clears (N : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, (N : ℚ) * x = z

namespace Clears

lemma zero (N : ℕ) : Clears N 0 := ⟨0, by simp⟩
lemma one (N : ℕ) : Clears N 1 := ⟨N, by simp⟩
lemma add {N : ℕ} {x y : ℚ} : Clears N x → Clears N y → Clears N (x + y)
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, by push_cast; rw [mul_add, ha, hb]⟩
lemma sub {N : ℕ} {x y : ℚ} : Clears N x → Clears N y → Clears N (x - y)
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a - b, by push_cast; rw [mul_sub, ha, hb]⟩
lemma mul {N M : ℕ} {x y : ℚ} : Clears N x → Clears M y → Clears (N * M) (x * y)
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a * b, by push_cast; rw [← ha, ← hb]; ring⟩
lemma mul_right {N : ℕ} {x : ℚ} (M : ℕ) : Clears N x → Clears (N * M) x
  | ⟨a, ha⟩ => ⟨a * M, by push_cast; rw [← ha]; ring⟩
lemma int_mul {N : ℕ} {x : ℚ} (c : ℤ) : Clears N x → Clears N (c * x)
  | ⟨a, ha⟩ => ⟨c * a, by push_cast; rw [← ha]; ring⟩
lemma intCast (N : ℕ) (c : ℤ) : Clears N c := ⟨N * c, by push_cast; ring⟩
lemma max {N : ℕ} {x y : ℚ} (hx : Clears N x) (hy : Clears N y) : Clears N (max x y) := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption
lemma min {N : ℕ} {x y : ℚ} (hx : Clears N x) (hy : Clears N y) : Clears N (min x y) := by
  rcases min_choice x y with h | h <;> rw [h] <;> assumption
lemma abs {N : ℕ} {x : ℚ} (hx : Clears N x) : Clears N |x| := by
  rcases abs_choice x with h | h <;> rw [h]
  · exact hx
  · simpa using (zero N).sub hx
lemma sum {ι : Type*} {N : ℕ} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, Clears N (f i)) :
    Clears N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero N
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

end Clears

/-- A rational in `[0, 1]` with denominator dividing `N` has at most `2 log₂ N + 2` bits. -/
lemma ratBits_le {N : ℕ} (hN : 0 < N) {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h : Clears N x) :
    CostModel.ratBits x ≤ 2 * Nat.log2 N + 2 := by
  obtain ⟨z, hz⟩ := h
  have hden : x.den ≤ N := by
    have hx : x = (z : ℚ) / ((N : ℤ) : ℚ) := by
      rw [eq_div_iff (by exact_mod_cast hN.ne')]; push_cast; rw [mul_comm]; exact hz
    have hdvd : (x.den : ℤ) ∣ (N : ℤ) := by
      rw [hx, ← Rat.divInt_eq_div]; exact Rat.den_dvd z N
    exact Nat.le_of_dvd hN (by exact_mod_cast hdvd)
  have hnum : x.num.natAbs ≤ x.den := by
    have h2 : x.num ≤ x.den := by
      have hd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
      have h4 : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
      have h5 : (x.num : ℚ) ≤ x.den := by rw [h4]; nlinarith
      exact_mod_cast h5
    have h3 : 0 ≤ x.num := Rat.num_nonneg.2 h0
    omega
  have hmono : ∀ {a b : ℕ}, a ≤ b → Nat.log2 a ≤ Nat.log2 b := fun h => by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right h
  have := hmono (hnum.trans hden)
  have := hmono hden
  unfold CostModel.ratBits; omega

/-- Evaluating a mesh control multiplies denominators. -/
lemma Clears.evalRatControl {D M : ℕ} {z : Fin (meshN + 1) → ℚ} {r : ℚ} (hz : ∀ k, Clears M (z k))
    (hr : Clears D r) : Clears (D * M) (evalRatControl z r) := by
  unfold ClmETrajectory.evalRatControl
  refine Clears.sum _ _ fun k _ => ?_
  rw [mul_comm D M]
  refine Clears.mul ?_ ?_
  · split_ifs
    · exact hz _
    · exact Clears.zero _
  · refine (Clears.zero D).max ((Clears.one D).sub (Clears.abs (Clears.sub ?_ ?_)))
    · simpa using hr.int_mul (meshN : ℤ)
    · simpa using Clears.intCast D (k : ℤ)

lemma Clears.of_dvd {N N' : ℕ} {x : ℚ} (h : N ∣ N') (hx : Clears N x) : Clears N' x := by
  obtain ⟨k, rfl⟩ := h; exact hx.mul_right k

/-- `M` is a common denominator of the selection vector and of the control breakpoints of an
action at the permanent order `π`. -/
def ActionDen {n : ℕ} (act : RatAction n) (π : PermanentOrder (Option (Fin n))) (M : ℕ) : Prop :=
  0 < M ∧ (∀ i, Clears M (act.d i)) ∧ ∀ i k, Clears M (act.Z i π k)

/-- Bin invariant: `D` clears all tails, `E` (even) clears all exposures and independent
coverages. -/
def BinsClear (D E : ℕ) (bins : List LevelBin) : Prop :=
  ∀ b ∈ bins, Clears D b.v ∧ Clears E b.q ∧ Clears E b.X

lemma BinsClear.split {D E : ℕ} (w : ℚ) : ∀ {bins : List LevelBin}, BinsClear D E bins →
    BinsClear D E (splitBins w bins)
  | [], _ => by
      unfold splitBins
      split_ifs
      · intro b hb
        simp only [List.mem_singleton] at hb
        subst hb; exact ⟨Clears.zero _, Clears.zero _, Clears.zero _⟩
      · intro b hb; simp at hb
  | b :: rest, h => by
      have hb := h b (by simp)
      have hrest : BinsClear D E rest := fun c hc => h c (by simp [hc])
      unfold splitBins
      split_ifs
      · exact h
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hb
        · exact h c hc
      · exact h
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hb
        · exact BinsClear.split w hrest c hc

/-- One arrival: the common denominators grow by a factor at most `M`. -/
theorem BinsClear.update {n : ℕ} {act : RatAction n} {π : PermanentOrder (Option (Fin n))}
    {M : ℕ} (hM : ActionDen act π M) (J : Option (Option (Fin n))) (i : Option (Fin n)) (w : ℚ)
    {vst : VertexSimState} {D E : ℕ} (hD : 0 < D) (hE : 2 ∣ E) (h : BinsClear D E vst.bins) :
    ∃ D' : ℕ, 0 < D' ∧ D' ≤ D * M ∧
      BinsClear D' (E * M) (updateVertexSimState act π J i w vst).bins := by
  classical
  obtain ⟨hM0, hd, hz⟩ := hM
  have hs := h.split w
  have hDM : D ≤ D * M := Nat.le_mul_of_pos_right D hM0
  unfold updateVertexSimState
  by_cases hdi : act.d i ≤ 0
  · refine ⟨D, hD, hDM, ?_⟩
    simp only [hdi, if_true]
    exact fun b hb => ⟨(hs b hb).1, (hs b hb).2.1.mul_right M, (hs b hb).2.2.mul_right M⟩
  simp only [hdi, if_false]
  set x : ℚ := ∑ j : Option (Fin n), if π.rank j < π.rank i then act.d j else 0 with hxdef
  have hx0 : 0 ≤ x := Finset.sum_nonneg fun j _ => by
    split_ifs
    · exact act.d_nonneg j
    · exact le_rfl
  have hxc : Clears M x := Clears.sum _ _ fun j _ => by
    split_ifs
    · exact hd j
    · exact Clears.zero _
  have hx1 : x < 1 := by
    have hlt : x + act.d i ≤ ∑ j, act.d j := by
      rw [hxdef, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ act.d (Finset.mem_univ i)]
      simp only [lt_irrefl, if_false, zero_add]
      rw [add_comm]
      refine add_le_add_right (Finset.sum_le_sum fun j _ => ?_) _
      split_ifs
      · exact le_rfl
      · exact act.d_nonneg j
    rw [act.d_sum] at hlt; push_neg at hdi; linarith
  -- the statistics, common to all branches
  have hstat : ∀ b ∈ splitBins w vst.bins, ∀ σ : ℚ, (σ = 1 ∨ σ = 0) →
      Clears (E * M) (min (7 / 2 : ℚ) (b.q + σ * act.d i)) ∧
      Clears (E * M) (b.X + σ * act.d i * (1 - b.X)) := by
    intro b hb σ hσ
    have hσc : Clears 1 σ := by rcases hσ with rfl | rfl; exacts [Clears.one _, Clears.zero _]
    have hσd : Clears M (σ * act.d i) := by simpa using hσc.mul (hd i)
    obtain ⟨-, hq, hX⟩ := hs b hb
    constructor
    · refine Clears.min ?_ ((hq.mul_right M).add ?_)
      · refine Clears.mul_right M (Clears.of_dvd hE ⟨7, by norm_num⟩)
      · rw [mul_comm E M]; exact hσd.mul_right E
    · refine (hX.mul_right M).add ?_
      rw [mul_comm E M]; exact hσd.mul ((Clears.one E).sub hX)
  -- a uniform denominator for the tails in the realized branch
  set won : Bool := (match J with
    | none => false
    | some j => decide (π.rank j < π.rank i)) with hwon
  have hr : ∀ b ∈ splitBins w vst.bins, Clears D (1 - b.v) :=
    fun b hb => (Clears.one D).sub (hs b hb).1
  have hzr : ∀ b ∈ splitBins w vst.bins, Clears (D * M) (evalRatControl (act.Z i π) (1 - b.v)) :=
    fun b hb => Clears.evalRatControl (hz i) (hr b hb)
  have key : ∃ D' : ℕ, 0 < D' ∧ D' ≤ D * M ∧ ∀ b ∈ splitBins w vst.bins,
      ∀ σ : ℚ, (σ = 1 ∨ σ = 0) →
      Clears D' (if won then
          if x = 0 then b.v
          else 1 - ((x + act.d i) * (1 - b.v) - evalRatControl (act.Z i π) (1 - b.v)) / x
        else 1 - ((1 - (x + act.d i)) * (1 - b.v) +
          (1 - σ) * evalRatControl (act.Z i π) (1 - b.v)) / (1 - x)) := by
    have hdiv : ∀ c : ℚ, Clears M c → 0 < c → c ≤ 1 → ∃ D' : ℕ, 0 < D' ∧ D' ≤ D * M ∧
        ∀ u : ℚ, Clears (D * M) u → Clears D' (u / c) := by
      intro c hc hc0 hc1
      obtain ⟨e, he⟩ := hc
      have hMQ : (0 : ℚ) < M := by exact_mod_cast hM0
      have he0 : 0 < e := by
        have : (0 : ℚ) < e := he ▸ mul_pos hMQ hc0
        exact_mod_cast this
      have heM : e ≤ M := by
        have : (e : ℚ) ≤ (M : ℤ) := by rw [← he]; push_cast; nlinarith
        exact_mod_cast this
      obtain ⟨e', rfl⟩ := Int.eq_ofNat_of_zero_le he0.le
      refine ⟨D * e', Nat.mul_pos hD (by exact_mod_cast he0),
        Nat.mul_le_mul_left D (by exact_mod_cast heM), ?_⟩
      rintro u ⟨a, ha⟩
      refine ⟨a, ?_⟩
      push_cast at he ha ⊢
      rw [← ha, ← he]; field_simp
    have hyc : Clears M (x + act.d i) := hxc.add (hd i)
    cases won with
    | true =>
      by_cases hxz : x = 0
      · exact ⟨D, hD, hDM, fun b hb σ _ => by simpa [hxz] using (hs b hb).1⟩
      · obtain ⟨D', h1, h2, h3⟩ := hdiv x hxc (lt_of_le_of_ne hx0 (Ne.symm hxz)) hx1.le
        refine ⟨D', h1, h2, fun b hb σ _ => ?_⟩
        simp only [if_true, hxz, if_false]
        refine (Clears.one _).sub (h3 _ (Clears.sub ?_ (hzr b hb)))
        rw [mul_comm D M]; exact hyc.mul (hr b hb)
    | false =>
      obtain ⟨D', h1, h2, h3⟩ := hdiv (1 - x) ((Clears.one M).sub hxc) (by linarith) (by linarith)
      refine ⟨D', h1, h2, fun b hb σ hσ => ?_⟩
      simp only [Bool.false_eq_true, if_false]
      refine (Clears.one _).sub (h3 _ (Clears.add ?_ ?_))
      · rw [mul_comm D M]; exact ((Clears.one M).sub hyc).mul (hr b hb)
      · rcases hσ with rfl | rfl
        · simpa using Clears.zero (D * M)
        · simpa using hzr b hb
  obtain ⟨D', h1, h2, h3⟩ := key
  refine ⟨D', h1, h2, ?_⟩
  intro b' hb'
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
  have hσ : ((if b.upper ≤ w then 1 else 0 : ℚ) = 1) ∨ ((if b.upper ≤ w then 1 else 0 : ℚ) = 0) := by
    split_ifs <;> simp
  exact ⟨h3 b hb _ hσ, hstat b hb _ hσ⟩

/-- Along every possible trajectory, the tails of each vertex have a common denominator at most
`∏ M_t`, and exposures and independent coverages have common denominator `2 ∏ M_t`. -/
theorem simRun_binsClear (n : ℕ) (Mseq : RatArrival n × RatAction n → ℕ) :
    ∀ (history : List (RatArrival n × RatAction n)) (st : SimState n),
      st ∈ (simRun n history).support →
      (∀ p ∈ history, ActionDen p.2 (restrictOrder st.order) (Mseq p)) →
      ∀ i, ∃ D : ℕ, 0 < D ∧ D ≤ (history.map Mseq).prod ∧
        BinsClear D (2 * (history.map Mseq).prod) (st.vertex i).bins := by
  intro history
  induction history using List.reverseRecOn with
  | nil =>
    intro st hst _ i
    simp only [simRun, List.foldl_nil, simInit, PMF.mem_support_map_iff] at hst
    obtain ⟨π, -, rfl⟩ := hst
    exact ⟨1, one_pos, by simp, fun b hb => by simp [simInitOfOrder] at hb⟩
  | append_singleton hist p ih =>
    intro st hst hden i
    simp only [simRun, List.foldl_append, List.foldl_cons, List.foldl_nil,
      PMF.mem_support_bind_iff, simStep, PMF.mem_support_map_iff] at hst
    obtain ⟨st0, hst0, J, -, rfl⟩ := hst
    have hord : (simUpdateState st0 p.1 p.2 J).order = st0.order := rfl
    rw [hord] at hden
    obtain ⟨D, hD, hDle, hcl⟩ := ih st0 hst0 (fun q hq => hden q (by simp [hq])) i
    obtain ⟨D', h1, h2, h3⟩ := BinsClear.update (hden p (by simp)) J i (ratVertexWeight p.1 i)
      hD (Dvd.intro _ rfl) hcl
    refine ⟨D', h1, ?_, ?_⟩
    · rw [List.map_append, List.prod_append]
      simpa using h2.trans (Nat.mul_le_mul_right _ hDle)
    · rw [List.map_append, List.prod_append]
      simpa [mul_assoc] using h3

/-- Bit-length bound for the posterior tails of a simulated trajectory: at most
`2 log₂ (∏ M_t) + 2`, i.e. additive in the bit lengths of the action denominators. -/
theorem simRun_tail_bits (n : ℕ) (Mseq : RatArrival n × RatAction n → ℕ)
    (history : List (RatArrival n × RatAction n)) (st : SimState n)
    (hst : st ∈ (simRun n history).support)
    (hden : ∀ p ∈ history, ActionDen p.2 (restrictOrder st.order) (Mseq p))
    (i : Option (Fin n)) : ∀ b ∈ (st.vertex i).bins,
      CostModel.ratBits b.v ≤ 2 * Nat.log2 (history.map Mseq).prod + 2 := by
  intro b hb
  obtain ⟨D, hD, hDle, hcl⟩ := simRun_binsClear n Mseq history st hst hden i
  have h3 := (Proof_clm_e_trajectory_Race2.P3.part3 n history st hst i).2.2.2.1 b hb
  refine (ratBits_le hD h3.2.1 h3.2.2.1 (hcl b hb).1).trans ?_
  have : Nat.log2 D ≤ Nat.log2 (history.map Mseq).prod := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right hDle
  omega

end UL.Proof_clm_e_impl
