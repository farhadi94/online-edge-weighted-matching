import UL.Proof.clm_e_impl.OnlineCost
set_option autoImplicit false

/-! Reachable configurations and the size of their encodings. -/

namespace UL.Proof_clm_e_impl

open UL.CostModel hiding RatArrival
open UL.ClmETrajectory (SimState RatArrival RatAction ratVertexWeight simRun simStep simInit
  simSampleWinner simUpdateState)
open UL.Proof_clm_d_finite_lp.Race4

/-! ### Reachable configurations -/

lemma OkChoice.mono {n m N N' : ℕ} (hN : N ≤ N') {c : Choice n} (h : OkChoice m N c) :
    OkChoice m N' c := by
  cases c with
  | none => trivial
  | some y => obtain ⟨j, h1, h2, h3⟩ := h; exact ⟨j, h1, h2.trans hN, h3⟩

section
variable (selFn : SelFn) (ctrlFn : CtrlFn)

theorem chain_inv {n : ℕ} (m : ℕ) (as : List (RatArrival n)) :
    ∀ x ∈ (chain selFn ctrlFn m as).support, x.1.map Prod.fst = as ∧
      (∀ p ∈ x.1, OkChoice m as.length p.2) ∧
        x.2 ∈ (simRun n (ratH selFn ctrlFn x.1)).support := by
  induction as using List.reverseRecOn with
  | nil =>
    intro x hx
    simp only [chain, chainFrom, PMF.bind_pure, initPMF, PMF.mem_support_map_iff] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    exact ⟨rfl, fun p hp => absurd hp List.not_mem_nil, hs⟩
  | append_singleton as a ih =>
    intro x hx
    rw [chain_append_singleton, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    obtain ⟨i1, i2, i3⟩ := ih y hy
    unfold stepPMF at hr
    rw [PMF.mem_support_bind_iff] at hr
    obtain ⟨c, hc, hr⟩ := hr
    obtain ⟨J, hJ, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    have hl : y.1.length = as.length := by rw [← i1, List.length_map]
    have hc' := planPMF_ok selFn ctrlFn m hc
    rw [hl] at hc'
    refine ⟨by simp [i1], fun p hp => ?_, ?_⟩
    · rw [List.length_append, List.length_singleton]
      rcases List.mem_append.1 hp with hp | hp
      · exact (i2 p hp).mono (Nat.le_succ _)
      · rw [List.mem_singleton.1 hp]; exact hc'
    · show _ ∈ (simRun n (ratH selFn ctrlFn (y.1 ++ [(a, c)]))).support
      rw [ratH_append, simRun_append, PMF.mem_support_bind_iff]
      exact ⟨y.2, i3, (PMF.mem_support_map_iff _ _ _).2 ⟨J, hJ, rfl⟩⟩

end

/-! ### Sizes -/

lemma log2_le_self' (N : ℕ) : Nat.log2 N ≤ N := by
  rw [Nat.log2_eq_log_two]; exact Nat.log_le_self 2 N

lemma yOf_bits' {n B : ℕ} (hB : 0 < B) {Wt : Option (Fin n) → ℚ} (hW : ∀ v, 0 < Wt v)
    (v : Option (Fin n)) : ratBits (yOf B Wt v) ≤ 2 * (n * B) + 5 := by
  obtain ⟨hp1, hp2⟩ := yOf_valid (n := n) hB hW
  have h1 : yOf B Wt v ≤ 1 := by
    rw [← hp2]; exact Finset.single_le_sum (fun v _ => hp1 v) (Finset.mem_univ v)
  have hnone : yOf B Wt none = 1 - ∑ i, yOf B Wt (some i) := by unfold yOf mwRoundVecQ; rfl
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have h4 : yOf B Wt v = 1 := by
      cases v with
      | some i => exact absurd i.isLt (by omega)
      | none =>
        rw [hnone, Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega), sub_zero]
    have h5 : ratBits 1 = 2 := by decide
    rw [h4, h5]; omega
  · have hN : 0 < n * B := Nat.mul_pos hn hB
    have hent : ∀ i : Fin n, Clears (n * B) (yOf B Wt (some i)) := by
      intro i
      refine ⟨(Nat.floor (((n : ℝ) * (B : ℝ)) *
        mwNormalize (fun i => (Wt i : ℝ)) (some i)) : ℕ), ?_⟩
      have hnB : ((n : ℚ) * (B : ℚ)) ≠ 0 := by
        have h1 : (0 : ℚ) < n := by exact_mod_cast hn
        have h2 : (0 : ℚ) < B := by exact_mod_cast hB
        positivity
      unfold yOf mwRoundVecQ; push_cast
      rw [← mul_div_assoc]; exact mul_div_cancel_left₀ _ hnB
    have hc : Clears (n * B) (yOf B Wt v) := by
      cases v with
      | some i => exact hent i
      | none => rw [hnone]; exact (Clears.one _).sub (Clears.sum _ _ fun i _ => hent i)
    have h4 := ratBits_le4 hN (hp1 v) (by linarith) hc
    have h5 := log2_le_self' (n * B)
    omega

section
variable {selFn : SelFn} {ctrlFn : CtrlFn}

lemma dL_some (hspec : ClmDAppE.OracleSpec selFn ctrlFn) {n : ℕ} {y : Option (Fin n) → ℚ}
    (hy : ValidChoice (some y)) :
    dL selFn ctrlFn (some y) = dVec n (selFn (n, yL (some y))) := by
  have e1 : dL selFn ctrlFn (some y) = gL (ratOracle selFn ctrlFn y).d := rfl
  rw [dVec_eq, e1, (ratOracle_Z selFn ctrlFn hspec hy).2]; rfl

/-- One history entry with size parameters. -/
structure EX where
  n : ℕ
  m : ℕ
  N : ℕ
  S : ℕ
  a : RatArrival n
  c : Choice n
  hm : 0 < m
  hmS : m ≤ S
  hnS : n ≤ S
  hNS : N ≤ S
  ha : ∀ i, ratBits (a.weight i) ≤ S
  hc : OkChoice m N c

lemma Bm_le {m j S : ℕ} (hm : m ≤ S) (hj : j ≤ S) :
    Bm m j ≤ 12 * S * ((1 + S) * (1 + S)) * S := by
  unfold Bm
  rw [pow_two]
  have h : Nat.log 2 j ≤ S := (Nat.log_le_self 2 j).trans hj
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hj)
    (Nat.mul_le_mul (by omega) (by omega))) hm

lemma entry_size (hspec : ClmDAppE.OracleSpec selFn ctrlFn)
    {sel : Prog ClmDAppE.selInTy (.list .rat)} {Cd kd : ℕ}
    (hsel : sel.Computes selFn fun s => Cd * (s + 1) ^ kd) :
    PB EX.S fun X => tArr.size (encA selFn ctrlFn (X.a, X.c)) := by
  have hS : PB EX.S EX.S := PB.self
  have hw : PB EX.S fun X => tL.size (wsL X.a) := by
    refine PB.mono (g := fun X => (X.S + 1) * ((X.S + 2) + 1) + 1)
      (((hS.add (PB.const 1)).mul ((hS.add (PB.const 2)).add (PB.const 1))).add (PB.const 1))
      fun X => ?_
    have h1 := gL_bits_size (ratVertexWeight X.a) (X.S + 2) fun v => by
      cases v with
      | none =>
        have h0 : ratBits 0 = 2 := by decide
        show ratBits 0 ≤ _
        omega
      | some i => exact (X.ha i).trans (Nat.le_add_right _ _)
    exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ X.hnS)) 1)
  have hB : PB EX.S fun X => 2 * (X.S * (12 * X.S * ((1 + X.S) * (1 + X.S)) * X.S)) + 5 :=
    ((PB.const 2).mul (hS.mul ((((PB.const 12).mul hS).mul
      (((PB.const 1).add hS).mul ((PB.const 1).add hS))).mul hS))).add (PB.const 5)
  have hy : PB EX.S fun X => tL.size (yL X.c) := by
    refine PB.mono (((hS.add (PB.const 1)).mul (hB.add (PB.const 1))).add (PB.const 1)) fun X => ?_
    have hc := X.hc
    revert hc
    cases X.c with
    | none => intro _; exact Nat.le_add_left 1 _
    | some y =>
      rintro ⟨j, hj1, hj2, Wt, hWt, rfl⟩
      have h1 : yL (some (yOf (Bm X.m j) Wt)) = gL (yOf (Bm X.m j) Wt) := vecToList_eq _
      rw [h1]
      refine (gL_bits_size _ _ fun v => (yOf_bits' (Bm_pos X.hm hj1) hWt v).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul X.hnS
          (Bm_le X.hmS (hj2.trans X.hNS)))) 5)).trans ?_
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ X.hnS)) 1
  have hin : PB EX.S fun X => ClmDAppE.selInTy.size (X.n, yL X.c) := by
    refine PB.mono ((hS.add (PB.const 1)).add hy) fun X => ?_
    have h1 : Nat.size X.n ≤ X.n := Nat.size_le.2 Nat.lt_two_pow_self
    exact Nat.add_le_add_right (Nat.add_le_add_right (h1.trans X.hnS) 1) _
  have hds : PB EX.S fun X => tL.size (selFn (X.n, yL X.c)) :=
    hin.comp (C := Cd) (k := kd) fun X => by
      obtain ⟨_, -, -, h⟩ := hsel (X.n, yL X.c); exact h
  have hdp : Poly fun q : List Unit × List ℚ => dVec q.1.length q.2 := poly_dVec Poly.fst Poly.snd
  obtain ⟨C, k, hC⟩ := Poly.size_pb (a := .prod tU tL) (b := tL) hdp
  have hdv : PB EX.S fun X => tL.size (dVec X.n (selFn (X.n, yL X.c))) := by
    refine PB.comp (C := C) (k := k) ((((PB.const 2).mul hS).add (PB.const 1)).add hds) fun X => ?_
    have h1 := hC (units X.n, selFn (X.n, yL X.c))
    have h2 : List.length (α := Unit) (units X.n) = X.n := List.length_replicate
    rw [show ((units X.n, selFn (X.n, yL X.c)) : List Unit × List ℚ).1.length = X.n from h2] at h1
    refine h1.trans (pb_mono le_rfl le_rfl (Nat.add_le_add_right ?_ _))
    rw [size_units]; have := X.hnS; omega
  have hd : PB EX.S fun X => tL.size (dL selFn ctrlFn X.c) := by
    refine PB.mono (((((hS.add (PB.const 1)).mul (PB.const 3)).add (PB.const 1))).add hdv) fun X => ?_
    have hc := X.hc
    revert hc
    generalize X.c = c
    intro hc
    cases c with
    | none =>
      have h1 := gL_bits_size (ratAct selFn ctrlFn (none : Choice X.n)).d 2 fun v => by
        cases v with
        | none => show ratBits 1 ≤ 2; decide
        | some i => show ratBits 0 ≤ 2; decide
      exact (h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
        (Nat.succ_le_succ X.hnS)) 1)).trans (Nat.le_add_right _ _)
    | some y =>
      rw [dL_some hspec (hc.valid X.hm)]
      exact Nat.le_add_left _ _
  exact hw.add (hy.add hd)

/-- A reachable step input with size parameter `S`. -/
structure CX (selFn : SelFn) (ctrlFn : CtrlFn) where
  n : ℕ
  m : ℕ
  S : ℕ
  x : Cfg n
  a : CostModel.RatArrival n
  hm : 0 < m
  hmS : m ≤ S
  hnS : n ≤ S
  hlS : x.1.length ≤ S
  hh : ∀ p ∈ x.1, (∀ i, ratBits (p.1.weight i) ≤ S) ∧ OkChoice m x.1.length p.2
  ha : ∀ i, ratBits (a.weight i) ≤ S
  hs : x.2 ∈ (simRun n (ratH selFn ctrlFn x.1)).support

lemma CX.valid (X : CX selFn ctrlFn) : ValidHist X.x.1 := fun p hp => (X.hh p hp).2.valid X.hm

theorem input_size (hspec : ClmDAppE.OracleSpec selFn ctrlFn)
    {sel : Prog ClmDAppE.selInTy (.list .rat)} {ctrl : Prog ClmDAppE.ctrlInTy (.list .rat)}
    {Cd kd : ℕ} (hsel : sel.Computes selFn fun s => Cd * (s + 1) ^ kd)
    (hctrl : ctrl.Computes ctrlFn fun s => Cd * (s + 1) ^ kd) :
    PB (CX.S (selFn := selFn) (ctrlFn := ctrlFn))
      fun X => tOn.size (inC selFn ctrlFn X.m X.x X.a) := by
  have hS : PB (CX.S (selFn := selFn) (ctrlFn := ctrlFn)) CX.S := PB.self
  obtain ⟨C₁, k₁, h₁⟩ := entry_size hspec hsel (ctrlFn := ctrlFn)
  have he : PB (CX.S (selFn := selFn) (ctrlFn := ctrlFn)) fun X => pb C₁ k₁ X.S :=
    ⟨C₁, k₁, fun _ => le_rfl⟩
  have hH : PB (CX.S (selFn := selFn) (ctrlFn := ctrlFn))
      fun X => (Ty.list tArr).size (encH selFn ctrlFn X.x.1) := by
    refine PB.mono ((hS.mul (he.add (PB.const 1))).add (PB.const 1)) fun X => ?_
    have h1 := size_list_le tArr (encH selFn ctrlFn X.x.1) (pb C₁ k₁ X.S) fun z hz => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      exact h₁ ⟨X.n, X.m, X.x.1.length, X.S, p.1, p.2, X.hm, X.hmS, X.hnS, X.hlS,
        (X.hh p hp).1, (X.hh p hp).2⟩
    have h2 : (encH selFn ctrlFn X.x.1).length = X.x.1.length := by unfold encH; simp
    rw [h2] at h1
    exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ X.hlS) 1)
  obtain ⟨C₂, k₂, h₂⟩ := encS_size selFn ctrlFn hspec hctrl
  have hst : PB (CX.S (selFn := selFn) (ctrlFn := ctrlFn)) fun X => tSim.size (encS X.x.2) := by
    refine PB.comp (C := C₂) (k := k₂) (hS.add hH) fun X => ?_
    exact (h₂ X.n X.x.1 X.valid X.x.2 X.hs).trans
      (pb_mono le_rfl le_rfl (Nat.add_le_add_right X.hnS _))
  have hw : PB (CX.S (selFn := selFn) (ctrlFn := ctrlFn)) fun X => tL.size X.a.weights := by
    refine PB.mono ((hS.mul (hS.add (PB.const 1))).add (PB.const 1)) fun X => ?_
    have h1 := size_list_le .rat X.a.weights X.S fun q hq => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq; exact X.ha i
    have h2 : X.a.weights.length = X.n := List.length_ofFn
    rw [h2] at h1
    exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ X.hnS) 1)
  have hu := ((PB.const (s := CX.S (selFn := selFn) (ctrlFn := ctrlFn)) 2).mul hS).add (PB.const 1)
  refine PB.mono ((hu.add (hu.add (hst.add hH))).add hw) fun X => ?_
  have e1 := size_units X.m; have e2 := size_units X.n
  have e3 := X.hmS; have e4 := X.hnS
  show (tU.size (units X.m) + (tU.size (units X.n) + (tSim.size (encS X.x.2) +
    (Ty.list tArr).size (encH selFn ctrlFn X.x.1)))) + tL.size X.a.weights ≤ _
  omega

end

end UL.Proof_clm_e_impl
