import UL.Proof.clm_e_impl.StepLaw
import UL.Proof.clm_e_impl.BitLength
set_option autoImplicit false

/-! Size of encoded simulated states: polynomial in the size of the encoded history. -/

namespace UL.Proof_clm_e_impl

open UL.CostModel
open UL.ClmETrajectory
open UL.Proof_clm_d_finite_lp.Race4

/-- Encoded history. -/
noncomputable def encH (selFn : SelFn) (ctrlFn : CtrlFn) {n : ℕ} (h : CHist n) : List tArr.denote :=
  h.map (encA selFn ctrlFn)

/-- Histories whose choices the planner can make. -/
def ValidHist {n : ℕ} (h : CHist n) : Prop := ∀ p ∈ h, ValidChoice p.2

/-- Size of `(n, history)` with `n` in unary. -/
noncomputable def hsize (selFn : SelFn) (ctrlFn : CtrlFn) {n : ℕ} (h : CHist n) : ℕ :=
  n + (Ty.list tArr).size (encH selFn ctrlFn h)

lemma log2_mono' {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right h

lemma log2_mul_le (a b : ℕ) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have h1 : a < 2 ^ (Nat.log2 a + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) a
  have h2 : b < 2 ^ (Nat.log2 b + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) b
  have h3 : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 1 + 1) := by
    calc a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) := Nat.mul_lt_mul'' h1 h2
      _ = _ := by rw [← pow_add]; congr 1; omega
  have h4 := Nat.log_lt_of_lt_pow (b := 2) (Nat.mul_pos ha hb).ne' h3
  rw [Nat.log2_eq_log_two]; omega

lemma log2_prod_le {α : Type} (f : α → ℕ) : ∀ l : List α,
    Nat.log2 (l.map f).prod ≤ (l.map fun x => Nat.log2 (f x) + 1).sum
  | [] => by change Nat.log2 1 ≤ 0; decide
  | x :: l => by
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
      have := log2_mul_le (f x) (l.map f).prod
      have := log2_prod_le f l
      omega

lemma log2_den_le (q : ℚ) : Nat.log2 q.den + 2 ≤ ratBits q := by unfold ratBits; omega

/-- Bits of a rational in `[0, 4]` with a cleared denominator. -/
lemma ratBits_le4 {N : ℕ} (hN : 0 < N) {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 4) (h : Clears N x) :
    ratBits x ≤ 2 * Nat.log2 N + 5 := by
  obtain ⟨z, hz⟩ := h
  have hden : x.den ≤ N := by
    have hx : x = (z : ℚ) / ((N : ℤ) : ℚ) := by
      rw [eq_div_iff (by exact_mod_cast hN.ne')]; push_cast; rw [mul_comm]; exact hz
    have hdvd : (x.den : ℤ) ∣ (N : ℤ) := by rw [hx, ← Rat.divInt_eq_div]; exact Rat.den_dvd z N
    exact Nat.le_of_dvd hN (by exact_mod_cast hdvd)
  have hnum : x.num.natAbs ≤ 4 * x.den := by
    have hd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
    have h4 : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have h5 : (x.num : ℚ) ≤ 4 * x.den := by rw [h4]; nlinarith
    have h6 : x.num ≤ 4 * x.den := by exact_mod_cast h5
    have h3 : 0 ≤ x.num := Rat.num_nonneg.2 h0
    omega
  have e1 := log2_mono' (hnum.trans (Nat.mul_le_mul_left 4 hden))
  have e2 := log2_mul_le 4 N
  have e3 : Nat.log2 4 = 2 := by decide
  have e4 := log2_mono' hden
  unfold ratBits; omega

section
variable (selFn : SelFn) (ctrlFn : CtrlFn) {n : ℕ}

/-- Common denominator of an action at an order. -/
noncomputable def actDen (π : PermanentOrder (Option (Fin n))) (act : RatAction n) : ℕ :=
  ((verts n).map fun v => (act.d v).den *
    ((List.ofFn (act.Z v π)).map Rat.den).prod).prod

lemma clears_of_den_dvd {N : ℕ} {x : ℚ} (h : x.den ∣ N) : Clears N x :=
  Clears.of_dvd h ⟨x.num, Rat.den_mul_eq_num x⟩

lemma actDen_spec (π : PermanentOrder (Option (Fin n))) (act : RatAction n) :
    ActionDen act π (actDen π act) := by
  have hdvd : ∀ v, (act.d v).den * ((List.ofFn (act.Z v π)).map Rat.den).prod ∣ actDen π act :=
    fun v => List.dvd_prod (List.mem_map_of_mem (f := fun v => (act.d v).den *
      ((List.ofFn (act.Z v π)).map Rat.den).prod) (mem_verts v))
  refine ⟨List.prod_pos fun x hx => ?_, fun v => clears_of_den_dvd ((Dvd.intro _ rfl).trans (hdvd v)),
    fun v k => clears_of_den_dvd (Dvd.dvd.trans ?_ (hdvd v))⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
    refine Nat.mul_pos (act.d v).den_pos (List.prod_pos fun y hy => ?_)
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hy; exact q.den_pos
  · exact Dvd.dvd.mul_left (List.dvd_prod (List.mem_map_of_mem (List.mem_ofFn.2 ⟨k, rfl⟩))) _

lemma sum_map_le {α : Type} (l : List α) (f : α → ℕ) (B : ℕ) (h : ∀ x ∈ l, f x ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  have := List.sum_le_card_nsmul (l.map f) B (by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact h x hx)
  simpa using this

lemma actDen_log (π : PermanentOrder (Option (Fin n))) (act : RatAction n) (B : ℕ)
    (hd : ∀ v, ratBits (act.d v) ≤ B) (hz : ∀ v k, ratBits (act.Z v π k) ≤ B) :
    Nat.log2 (actDen π act) ≤ (n + 1) * (23 * (B + 1)) := by
  unfold actDen
  refine (log2_prod_le _ _).trans ?_
  have := sum_map_le (verts n) (fun v => Nat.log2 ((act.d v).den *
    ((List.ofFn (act.Z v π)).map Rat.den).prod) + 1) (23 * (B + 1)) fun v _ => ?_
  · rwa [verts_length] at this
  · have h1 := log2_mul_le (act.d v).den ((List.ofFn (act.Z v π)).map Rat.den).prod
    have h2 := log2_prod_le Rat.den (List.ofFn (act.Z v π))
    have h3 := sum_map_le (List.ofFn (act.Z v π)) (fun q => Nat.log2 q.den + 1) (B + 1)
      fun q hq => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hq
        have e1 := log2_den_le (act.Z v π k); have e2 := hz v k
        change Nat.log2 (act.Z v π k).den + 1 ≤ B + 1; omega
    rw [List.length_ofFn] at h3
    have h4 := log2_den_le (act.d v); have h5 := hd v
    have h6 : (meshN + 1) * (B + 1) = 21 * (B + 1) := rfl
    change Nat.log2 ((act.d v).den * ((List.ofFn (act.Z v π)).map Rat.den).prod) + 1 ≤ _
    omega

/-- Size of one control table, in terms of the order data and the choice. -/
lemma zOf_size {ctrl : Prog ClmDAppE.ctrlInTy (.list .rat)} {Cd kd : ℕ}
    (hctrl : ctrl.Computes ctrlFn fun s => Cd * (s + 1) ^ kd) :
    ∃ C k, ∀ (x : tStepIn.denote) (v : ℕ),
      tL.size (zOf ctrlFn x v) ≤ pb C k (tStepIn.size x + v) := by
  have hzp : Poly fun q : (tStepIn.denote × ℕ) × List ℚ =>
      if q.1.1.2.2.1.isEmpty then dummyZ q.1.2 else pad21 q.2 :=
    Poly.fst.fst'.snd'.snd'.fst'.isEmpty'.ite (poly_dummyZ Poly.fst.snd') (poly_pad21 Poly.snd)
  obtain ⟨C₂, k₂, h₂⟩ := Poly.size_pb (a := .prod (.prod tStepIn .nat) tL) (b := tL) hzp
  have hargp : Poly fun q : tStepIn.denote × ℕ => ctrlArg q.1 q.2 :=
    (Poly.fst.fst'.fst'.prod_mk Poly.fst.snd'.snd'.fst').prod_mk
      (Poly.snd.prod_mk (poly_restO Poly.fst.fst'.fst' Poly.fst.fst'.snd'.fst'))
  obtain ⟨C₃, k₃, h₃⟩ := Poly.size_pb (a := .prod tStepIn .nat) (b := ClmDAppE.ctrlInTy) hargp
  obtain ⟨C₄, k₄, h₄⟩ := pb_comp C₃ k₃ Cd kd
  obtain ⟨C₅, k₅, h₅⟩ := pb_comp (1 + C₄) (1 + k₄) C₂ k₂
  obtain ⟨C₆, k₆, h₆⟩ := pb_comp 1 1 C₅ k₅
  refine ⟨C₆, k₆, fun x v => ?_⟩
  set N := (Ty.prod tStepIn .nat).size (x, v)
  have hN : N ≤ pb 1 1 (tStepIn.size x + v) := by
    have h2 : Nat.size v ≤ v := Nat.size_le.2 (Nat.lt_two_pow_self)
    change tStepIn.size x + (Nat.size v + 1) ≤ 1 * (_ + 1) ^ 1
    rw [pow_one, one_mul]; omega
  obtain ⟨_, -, -, hout⟩ := hctrl (ctrlArg x v)
  have e1 : tL.size (ctrlFn (ctrlArg x v)) ≤ pb C₄ k₄ N :=
    (hout.trans (pb_mono le_rfl le_rfl (h₃ (x, v)))).trans (h₄ N)
  have e2 : tL.size (zOf ctrlFn x v) ≤ pb C₂ k₂ (N + pb C₄ k₄ N) :=
    (h₂ ((x, v), ctrlFn (ctrlArg x v))).trans (pb_mono le_rfl le_rfl (Nat.add_le_add_left e1 _))
  have e3 : N + pb C₄ k₄ N ≤ pb (1 + C₄) (1 + k₄) N :=
    (Nat.add_le_add_right (le_pb N) _).trans (pb_add 1 1 C₄ k₄ N)
  exact e2.trans ((pb_mono le_rfl le_rfl e3).trans ((h₅ N).trans
    ((pb_mono le_rfl le_rfl hN).trans (h₆ _))))

lemma encO_size (π : PermanentOrder (OfflineWithPhantom n)) :
    tOrd.size (encO π) ≤ (n + 2) * (n + 10) + 1 := by
  have h := size_list_le (.prod .nat .nat) (encO π) (n + 9) fun x hx => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
    have h1 := (π.rank v).isLt
    have hc : Fintype.card (OfflineWithPhantom n) = n + 2 := by
      rw [Fintype.card_congr (WithPhantom.equivOption (Option (Fin n)))]; simp
    have h2 : Nat.size (π.rank v).val ≤ (π.rank v).val := Nat.size_le.2 Nat.lt_two_pow_self
    have h3 : Nat.size (π.keyClass v).val ≤ (π.keyClass v).val := Nat.size_le.2 Nat.lt_two_pow_self
    have h4 := (π.keyClass v).isLt
    change (Nat.size (π.rank v).val + 1) + (Nat.size (π.keyClass v).val + 1) ≤ n + 9
    omega
  have hl : (encO π).length = n + 2 := by simp [encO, vertsP, verts_length]
  rw [hl] at h; exact h

set_option maxHeartbeats 2000000 in
/-- Polynomial size of reachable encoded states. -/
theorem encS_size (hspec : ClmDAppE.OracleSpec selFn ctrlFn)
    {ctrl : Prog ClmDAppE.ctrlInTy (.list .rat)} {Cd kd : ℕ}
    (hctrl : ctrl.Computes ctrlFn fun s => Cd * (s + 1) ^ kd) :
    ∃ C k, ∀ (n : ℕ) (h : CHist n), ValidHist h →
      ∀ s ∈ (simRun n (ratH selFn ctrlFn h)).support,
        tSim.size (encS s) ≤ pb C k (hsize selFn ctrlFn h) := by
  obtain ⟨C₁, k₁, h₁⟩ := zOf_size ctrlFn hctrl
  obtain ⟨C₂, k₂, h₂⟩ := pb_comp 30 2 C₁ k₁
  refine ⟨1000 * (C₂ + 1), k₂ + 6, fun n h hval s hs => ?_⟩
  set N := hsize selFn ctrlFn h with hN
  have hnN : n ≤ N := by rw [hN]; unfold hsize; omega
  have hlistN : (Ty.list tArr).size (encH selFn ctrlFn h) ≤ N := by rw [hN]; unfold hsize; omega
  have hlen : h.length ≤ N := by
    have := length_le_size tArr (encH selFn ctrlFn h)
    unfold encH at this hlistN; rw [List.length_map] at this; omega
  have harr : ∀ p ∈ h, tArr.size (encA selFn ctrlFn p) ≤ N := fun p hp => by
    have := size_mem_le tArr (List.mem_map_of_mem (f := encA selFn ctrlFn) hp)
    unfold encH at hlistN; omega
  -- bits of weights, selection values, control values
  have hwt : ∀ p ∈ h, ∀ v, ratBits (ratVertexWeight p.1 v) ≤ N := fun p hp v => by
    have h1 := size_mem_le .rat (List.mem_map_of_mem (f := ratVertexWeight p.1) (mem_verts v))
    have h2 := harr p hp
    simp only [encA, Ty.size] at h2 h1
    change ratBits _ + 1 ≤ _ at h1
    have h3 : (((verts n).map (ratVertexWeight p.1)).map ratBits).sum +
      ((verts n).map (ratVertexWeight p.1)).length + 1 ≤ N := le_trans (by
        change _ ≤ (((wsL p.1)).map Ty.rat.size).sum + (wsL p.1).length + 1 + _
        exact Nat.le_add_right _ _) h2
    exact (Nat.le_succ _).trans (h1.trans h3)
  set B := pb C₂ k₂ N + N with hB
  have hdb : ∀ p ∈ h, ∀ v, ratBits ((ratAct selFn ctrlFn p.2).d v) ≤ B := fun p hp v => by
    have h1 := size_mem_le .rat
      (List.mem_map_of_mem (f := (ratAct selFn ctrlFn p.2).d) (mem_verts v))
    have h2 : tL.size (dL selFn ctrlFn p.2) ≤ tArr.size (encA selFn ctrlFn p) := by
      change _ ≤ tL.size (wsL p.1) + (tL.size (yL p.2) + tL.size (dL selFn ctrlFn p.2)); omega
    have h3 := harr p hp
    change ratBits _ + 1 ≤ tL.size (dL selFn ctrlFn p.2) at h1
    omega
  have hzb : ∀ p ∈ h, ∀ v k,
      ratBits ((ratAct selFn ctrlFn p.2).Z v (restrictOrder s.order) k) ≤ B := fun p hp v k => by
    let x : tStepIn.denote := ((n, ((encS s).1, [])), encA selFn ctrlFn p)
    have hz : zOf ctrlFn x (vix v) =
        List.ofFn ((ratAct selFn ctrlFn p.2).Z v (restrictOrder s.order)) := by
      have h0 := zsOf_eq selFn ctrlFn hspec s p.1 (hval p hp)
      unfold zsOf at h0
      have hl : (encS s).2.length = n + 1 := by simp [encS, verts_length]
      change (List.range (encS s).2.length).map _ = _ at h0
      rw [hl, range_verts, List.map_map] at h0
      exact List.map_inj_left.1 h0 v (mem_verts v)
    have h1 := h₁ x (vix v)
    rw [hz] at h1
    have h2 := size_mem_le .rat (List.mem_ofFn.2 ⟨k, rfl⟩ :
      (ratAct selFn ctrlFn p.2).Z v (restrictOrder s.order) k ∈
        List.ofFn ((ratAct selFn ctrlFn p.2).Z v (restrictOrder s.order)))
    have h3 : tStepIn.size x + vix v ≤ pb 30 2 N := by
      have a1 := encO_size s.order
      have a2 := harr p hp
      have a3 := vix_lt v
      have a4 : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
      change (Nat.size n + 1) + (tOrd.size (encO s.order) + (0 + 0 + 1)) +
        tArr.size (encA selFn ctrlFn p) + vix v ≤ 30 * (N + 1) ^ 2
      have a5 : (n + 2) * (n + 10) ≤ (N + 2) * (N + 10) := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have h4 := h1.trans ((pb_mono le_rfl le_rfl h3).trans (h₂ N))
    have h5 : ratBits ((ratAct selFn ctrlFn p.2).Z v (restrictOrder s.order) k) + 1 ≤
      tL.size (List.ofFn ((ratAct selFn ctrlFn p.2).Z v (restrictOrder s.order))) := h2
    have h6 := h5.trans h4
    omega
  -- denominators along the trajectory
  let Mseq : ClmETrajectory.RatArrival n × RatAction n → ℕ := fun p => actDen (restrictOrder s.order) p.2
  have hden : ∀ p ∈ ratH selFn ctrlFn h, ActionDen p.2 (restrictOrder s.order) (Mseq p) :=
    fun p _ => actDen_spec _ _
  set Q := ((ratH selFn ctrlFn h).map Mseq).prod with hQ
  have hQpos : 0 < Q := List.prod_pos fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact (hden p hp).1
  set LQ := (N + 1) * (24 * (N + 1) * (B + 1)) with hLQ
  have hQlog : Nat.log2 Q ≤ LQ := by
    refine (log2_prod_le _ _).trans ?_
    have := sum_map_le (ratH selFn ctrlFn h) (fun p => Nat.log2 (Mseq p) + 1)
      (24 * (N + 1) * (B + 1)) fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        have h1 := actDen_log (restrictOrder s.order) (ratAct selFn ctrlFn q.2) B
          (hdb q hq) (hzb q hq)
        have h2 : (n + 1) * (23 * (B + 1)) ≤ (N + 1) * (23 * (B + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        have h3 : 1 ≤ (N + 1) * (B + 1) := Nat.mul_pos (by omega) (by omega)
        change Nat.log2 (actDen _ _) + 1 ≤ _
        nlinarith
    refine this.trans (Nat.mul_le_mul_right _ ?_)
    unfold ratH; rw [List.length_map]; omega
  have hp3 := fun i => Proof_clm_e_trajectory_Race2.P3.part3 n _ s hs i
  have hupper : ∀ i, ∀ u ∈ (s.vertex i).bins.map LevelBin.upper, ratBits u ≤ N := fun i u hu => by
    rw [(hp3 i).2.2.1] at hu
    obtain ⟨-, p, hp, rfl⟩ := (Proof_clm_e_trajectory_Race2.P3.mem_historyPosCuts_iff _ i u).1 hu
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hwt q hq i
  have hbin : ∀ i, ∀ b ∈ (s.vertex i).bins, tBin.size (encB b) ≤ N + 6 * LQ + 30 := fun i b hb => by
    obtain ⟨D, hD, hDle, hcl⟩ := simRun_binsClear n Mseq _ s hs hden i
    obtain ⟨c1, c2, c3⟩ := hcl b hb
    obtain ⟨-, v0, v1, q0, q1, X0, X1⟩ := (hp3 i).2.2.2.1 b hb
    have e1 := hupper i b.upper (List.mem_map_of_mem hb)
    have e2 := ratBits_le4 hD v0 (by linarith) c1
    have e3 := ratBits_le4 (N := 2 * Q) (by omega) q0 (by linarith) c2
    have e4 := ratBits_le4 (N := 2 * Q) (by omega) X0 (by linarith) c3
    have e5 : Nat.log2 D ≤ Nat.log2 Q := log2_mono' hDle
    have e6 := log2_mul_le 2 Q
    have e7 : Nat.log2 2 = 1 := by decide
    change ratBits b.upper + (ratBits b.v + (ratBits b.q + ratBits b.X)) ≤ _
    omega
  have hvert : ∀ i, tVert.size (encV (s.vertex i)) ≤ (N + 1) * (N + 6 * LQ + 32) + 2 := fun i => by
    have h1 : ratBits (s.vertex i).value ≤ N + 2 := by
      rcases (goodState_of_supp hs).val i with h0 | h0
      · rw [h0]; have : ratBits 0 = 2 := by decide
        omega
      · have := hupper i _ h0; omega
    have h2 := size_list_le tBin ((s.vertex i).bins.map encB) (N + 6 * LQ + 30) fun x hx => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx; exact hbin i b hb
    have h3 : ((s.vertex i).bins.map encB).length ≤ N := by
      rw [List.length_map]
      refine (hp3 i).1.trans ?_
      unfold ratH; rw [List.length_map]; exact hlen
    have h4 : ((s.vertex i).bins.map encB).length * (N + 6 * LQ + 30 + 1) ≤
        N * (N + 6 * LQ + 30 + 1) := Nat.mul_le_mul_right _ h3
    change ratBits (s.vertex i).value + (Ty.list tBin).size ((s.vertex i).bins.map encB) ≤ _
    nlinarith
  have hfin := size_list_le tVert (encS s).2 _ fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact hvert i
  have hl : (encS s).2.length = n + 1 := by simp [encS, verts_length]
  rw [hl] at hfin
  have hO := encO_size s.order
  -- arithmetic
  set M := N + 1 with hM
  have hM1 : 1 ≤ M := by omega
  have hBM : B + 1 ≤ (C₂ + 1) * M ^ (k₂ + 1) := by
    have a1 : pb C₂ k₂ N ≤ C₂ * M ^ (k₂ + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have a2 : M ≤ M ^ (k₂ + 1) := by
      calc M = M ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hB, add_mul, one_mul]; omega
  set R := (C₂ + 1) * M ^ (k₂ + 1) with hR
  have hR1 : 1 ≤ R := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hLQR : LQ ≤ 24 * (M * M * R) := by
    rw [hLQ]
    calc M * (24 * M * (B + 1)) ≤ M * (24 * M * R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hBM)
      _ = _ := by ring
  have hMMR : 1 ≤ M * M * R := Nat.mul_pos (Nat.mul_pos hM1 hM1) hR1
  have hMle : M ≤ M * M * R := by
    calc M = M * 1 * 1 := by ring
      _ ≤ M * M * R := Nat.mul_le_mul (Nat.mul_le_mul_left _ hM1) hR1
  have hV : M * (N + 6 * LQ + 32) + 2 + 1 ≤ 200 * (M * (M * M * R)) := by
    have b1 : N + 6 * LQ + 32 ≤ 180 * (M * M * R) := by omega
    have b2 : M * (N + 6 * LQ + 32) ≤ M * (180 * (M * M * R)) := Nat.mul_le_mul_left _ b1
    have b3 : 1 ≤ M * (M * M * R) := Nat.mul_pos hM1 hMMR
    have b4 : M * (180 * (M * M * R)) = 180 * (M * (M * M * R)) := by ring
    omega
  have hT : (n + 1) * (M * (N + 6 * LQ + 32) + 2 + 1) ≤ M * (200 * (M * (M * M * R))) :=
    Nat.mul_le_mul (by omega) hV
  have hO2 : (n + 2) * (n + 10) + 1 ≤ 30 * (M * (M * (M * M * R))) := by
    have b1 : (n + 2) * (n + 10) + 1 ≤ 21 * (M * M) := by nlinarith
    have b2 : M * M * 1 ≤ M * M * (M * M * R) := Nat.mul_le_mul_left _ hMMR
    have b3 : M * (M * (M * M * R)) = M * M * (M * M * R) := by ring
    omega
  have hfinal : pb (1000 * (C₂ + 1)) (k₂ + 6) N = 1000 * (M * (M * (M * M * R))) * M := by
    rw [hR]; change 1000 * (C₂ + 1) * M ^ (k₂ + 6) = _; ring
  have hlast : 1000 * (M * (M * (M * M * R))) ≤ 1000 * (M * (M * (M * M * R))) * M :=
    Nat.le_mul_of_pos_right _ hM1
  have hpos : 1 ≤ M * (M * (M * M * R)) := Nat.mul_pos hM1 (Nat.mul_pos hM1 hMMR)
  have e0 : M * (200 * (M * (M * M * R))) = 200 * (M * (M * (M * M * R))) := by ring
  rw [hfinal]
  change tOrd.size (encO s.order) + (Ty.list tVert).size (encS s).2 ≤ _
  omega

end

end UL.Proof_clm_e_impl
