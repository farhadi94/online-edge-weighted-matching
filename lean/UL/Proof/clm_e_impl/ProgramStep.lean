import UL.Proof.clm_e_impl.OnlineSize
set_option autoImplicit false

/-! The online program: initialization, uniform constants, and the statement `ProgramStep`. -/

namespace UL.Proof_clm_e_impl

open UL.CostModel hiding RatArrival
open UL.ClmETrajectory (simRun simInit)
open UL.Proof_clm_d_finite_lp.Race4

/-! ### Initialization -/

/-- Prepend a unit. -/
def pushP : Prog tU tU := .comp (.pair (.const (b := .unit) ()) .id) .cons

lemma push_run : ∃ K : ℕ, ∀ st : tU.denote, pushP.run st = PMF.pure (() :: st, K) := by
  refine ⟨?_, fun st => ?_⟩
  swap
  · simp only [pushP, Prog.run, CostDist.bind, CostDist.ret, CostDist.charge, PMF.pure_bind,
      PMF.pure_map, id]
    rfl

lemma push_iter {K : ℕ} (hK : ∀ st : tU.denote, pushP.run st = PMF.pure (() :: st, K)) :
    ∀ (k : ℕ) (st : List Unit), ∃ c ≤ k * (K + 1) + 1,
      runIter (fun y => pushP.run y) st k = PMF.pure (units k ++ st, c)
  | 0, st => ⟨1, by omega, rfl⟩
  | k + 1, st => by
      obtain ⟨c, hc, h⟩ := push_iter hK k (() :: st)
      refine ⟨K + (1 + c), by rw [add_mul, one_mul]; omega, ?_⟩
      have e : units k ++ (() :: st) = units (k + 1) ++ st := by
        rw [units, units, List.replicate_succ', List.append_assoc]; rfl
      have h1 : runIter (fun y => pushP.run y) st (k + 1) =
          CostDist.bind (pushP.run st) fun st' =>
            CostDist.charge 1 (runIter (fun y => pushP.run y) st' k) id := rfl
      rw [h1, hK st]
      simp only [CostDist.bind, CostDist.charge, PMF.pure_bind]
      rw [h, PMF.pure_map, PMF.pure_map, e]
      rfl

/-- `n` in unary. -/
def unaryP : Prog .nat tU := .comp (.pair (.const (b := tU) []) .id) (.iter pushP)

lemma unaryP_run : ∃ K : ℕ, ∀ n : ℕ, ∃ c ≤ K * (n + 1),
    unaryP.run n = PMF.pure (units n, c) := by
  obtain ⟨K, hK⟩ := push_run
  refine ⟨K + 10, fun n => ?_⟩
  obtain ⟨c, hc, h⟩ := push_iter hK n []
  rw [List.append_nil] at h
  have h1 : unaryP.run n = CostDist.bind
      (CostDist.bind (CostDist.ret ([] : List Unit) (tU.size [] + 1)) fun y =>
        CostDist.charge 1 (CostDist.ret n 1) fun z => (y, z)) fun y =>
        CostDist.charge 1 (runIter (fun y => pushP.run y) y.1 y.2) _root_.id := rfl
  have h2 : tU.size [] = 1 := rfl
  refine ⟨(1 + 1 + (1 + 1)) + (1 + c), ?_, ?_⟩
  · have : (K + 10) * (n + 1) = n * (K + 1) + (9 * n + K + 10) := by ring
    omega
  · rw [h1, h2]
    simp only [CostDist.bind, CostDist.ret, CostDist.charge, PMF.pure_bind, PMF.pure_map]
    rw [h, PMF.pure_map, PMF.pure_map]
    rfl

abbrev tRest : Ty := .prod tU (.prod tSim (.list tArr))

lemma rp_rest : RP (a := tU) (b := tRest) (fun _ => True)
    fun u => (initD u).map fun s => (u, (s, [])) :=
  RP.mapC (a := tU) (b := tSim) (c := tRest) rp_initD
    (f := fun q => (q.1, (q.2, []))) (Poly.fst.prod_mk (Poly.snd.prod_mk (pconst [])))

/-- Initialization program: `m` is hard-wired in unary. -/
def initP (m : ℕ) (p : Prog tU tRest) : Prog .nat tMem :=
  .pair (.const (b := tU) (units m)) (.comp unaryP p)

lemma initP_spec {p : Prog tU tRest} {C k : ℕ}
    (hp : Realizes p (fun _ => True) (fun u => (initD u).map fun s => (u, (s, []))) C k) :
    ∃ C' k', ∀ m n S : ℕ, m ≤ S → n ≤ S →
      ((initP m p).run n).law = (initD (units n)).map (fun s => (units m, (units n, (s, [])))) ∧
      Bnd ((initP m p).run n) (pb C' k' S) fun _ => True := by
  obtain ⟨K, hK⟩ := unaryP_run
  have hP : PB (X := ℕ) (fun s => s) fun s =>
      ((2 * s + 1) + 1) + (1 + (K * (s + 1) + (1 + pb C k (2 * s + 1)))) := by
    have hS : PB (X := ℕ) (fun s => s) fun s => s := PB.self
    have h2 := ((PB.const (s := fun s : ℕ => s) 2).mul hS).add (PB.const 1)
    exact (h2.add (PB.const 1)).add ((PB.const 1).add (((PB.const K).mul (hS.add (PB.const 1))).add
      ((PB.const 1).add (h2.comp (C := C) (k := k) fun _ => le_rfl))))
  obtain ⟨C', k', h'⟩ := hP
  refine ⟨C', k', fun m n S hm hn => ?_⟩
  obtain ⟨c, hc, hrun⟩ := hK n
  obtain ⟨hl, hb⟩ := hp (units n) trivial
  have hdef : (initP m p).run n = CostDist.bind (CostDist.ret (units m) (tU.size (units m) + 1))
      fun y => CostDist.charge 1 (CostDist.bind (unaryP.run n) fun u =>
        CostDist.charge 1 (p.run u) _root_.id) fun z => (y, z) := rfl
  constructor
  · have hu : (unaryP.run n).law = PMF.pure (units n) := by
      rw [hrun]; unfold CostDist.law; rw [PMF.pure_map]
    have hr : (CostDist.ret (units m) (tU.size (units m) + 1)).law = PMF.pure (units m) :=
      law_ret _ _
    rw [hdef, law_bind, hr, PMF.pure_bind, law_charge, law_bind, hu, PMF.pure_bind, law_charge,
      hl, PMF.map_id, PMF.map_comp]
    rfl
  · refine Bnd.mono (K := (tU.size (units m) + 1) + (1 + (c + (1 + pb C k (tU.size (units n))))))
      (Q := fun _ => True) ?_ ?_ fun _ _ => trivial
    · rw [hdef]
      refine Bnd.bind (Q := fun _ => True) (Bnd.ret le_rfl trivial) fun y _ => ?_
      refine Bnd.charge (Q := fun _ => True) ?_
      refine Bnd.bind (Q := fun u => u = units n) ?_ ?_
      · rw [hrun]; exact Bnd.ret (a := units n) le_rfl rfl
      · rintro u rfl
        exact Bnd.charge (Q := fun _ => True) (hb.mono le_rfl fun _ _ => trivial)
    · refine le_trans ?_ (h' S)
      have e1 := size_units m; have e2 := size_units n
      have e3 : pb C k (tU.size (units n)) ≤ pb C k (2 * S + 1) :=
        pb_mono le_rfl le_rfl (by omega)
      have e4 : K * (n + 1) ≤ K * (S + 1) := Nat.mul_le_mul_left _ (by omega)
      show _ ≤ ((2 * S + 1) + 1) + (1 + (K * (S + 1) + (1 + pb C k (2 * S + 1))))
      omega

/-! ### Assembly -/

lemma pb_le_pow {C k C' k' S : ℕ} (hS : 1 ≤ S) (hC : C * 2 ^ k ≤ C') (hk : k ≤ k') :
    pb C k S ≤ C' * S ^ k' := by
  unfold pb
  calc C * (S + 1) ^ k ≤ C * (2 * S) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = C * 2 ^ k * S ^ k := by rw [mul_pow, mul_assoc]
    _ ≤ C' * S ^ k' := Nat.mul_le_mul hC (Nat.pow_le_pow_right hS hk)

lemma mem_inputBitSize {n : ℕ} {input : List (CostModel.RatArrival n)} {a : CostModel.RatArrival n}
    (ha : a ∈ input) (i : Fin n) : ratBits (a.weight i) ≤ inputBitSize n input := by
  have h1 : ratBits (a.weight i) ≤ ∑ i : Fin n, ratBits (a.weight i) :=
    Finset.single_le_sum (f := fun i => ratBits (a.weight i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have h2 : ∑ i : Fin n, ratBits (a.weight i) ≤
      (input.map fun a => ∑ i : Fin n, ratBits (a.weight i)).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (f := fun a : CostModel.RatArrival n => ∑ i : Fin n, ratBits (a.weight i)) ha)
  unfold inputBitSize
  omega

lemma ibs_n {n : ℕ} (input : List (CostModel.RatArrival n)) : n ≤ inputBitSize n input := by
  unfold inputBitSize; omega

lemma ibs_len {n : ℕ} (input : List (CostModel.RatArrival n)) :
    input.length ≤ inputBitSize n input := by unfold inputBitSize; omega

section Laws
variable (selFn : SelFn) (ctrlFn : CtrlFn) (m : ℕ) {n : ℕ}

lemma progD_law (hspec : ClmDAppE.OracleSpec selFn ctrlFn) (hm : 0 < m) (x : Cfg n)
    (a : CostModel.RatArrival n) (hv : ValidHist x.1)
    (hs : x.2 ∈ (simRun n (ratH selFn ctrlFn x.1)).support) :
    progD selFn ctrlFn (encC selFn ctrlFn m x, a.weights) =
      (stepPMF selFn ctrlFn m x (toT a)).map
        fun r => (toDec (encW r.1), encC selFn ctrlFn m r.2) := by
  have h := congrArg (PMF.map fun q : ℕ × tMem.denote => (toDec q.1, q.2))
    (onlineD_law selFn ctrlFn m x a hspec hm hv hs)
  rw [PMF.map_comp] at h
  exact h

lemma init_law : (initD (units n)).map (fun s => ((units m, (units n, (s, []))) : tMem.denote)) =
    (initPMF n).map (encC selFn ctrlFn m) := by
  rw [initD_law, PMF.map_comp]
  unfold initPMF
  rw [PMF.map_comp]
  rfl

end Laws

attribute [local irreducible] progD stepPMF encC initD chain initPMF initP inputBitSize

set_option maxHeartbeats 2000000 in
theorem programStep : ProgramStep := by
  intro sel ctrl selFn ctrlFn Cd kd hsel hctrl hspec
  obtain ⟨pS, C₁, k₁, hS⟩ := rp_progD hspec hsel hctrl
  obtain ⟨pI, C₂, k₂, hI⟩ := rp_rest
  obtain ⟨C₃, k₃, hinit⟩ := initP_spec hI
  obtain ⟨C₄, k₄, hsz⟩ := (input_size hspec hsel hctrl).comp (C := C₁) (k := k₁)
    (f := fun X => pb C₁ k₁ (tOn.size (inC selFn ctrlFn X.m X.x X.a))) fun _ => le_rfl
  refine ⟨C₃ * 2 ^ k₃ + C₄ * 2 ^ k₄, k₃ + k₄, fun m hm =>
    ⟨⟨tMem, initP m pI, pS⟩, fun n => ⟨encC selFn ctrlFn m, fun J => toDec (encW J),
      toDec_encW, ?_, fun input => ⟨?_, ?_⟩⟩⟩⟩
  · exact ((hinit m n (m + n) (by omega) (by omega)).1).trans (init_law selFn ctrlFn m)
  · have hS1 : 1 ≤ inputBitSize n input + m := by omega
    have hn := ibs_n input
    exact (hinit m n (inputBitSize n input + m) (by omega) (by omega)).2.mono
      (pb_le_pow hS1 (Nat.le_add_right _ _) (Nat.le_add_right _ _)) fun _ h => h
  · intro pre a post hin x hx
    have hS1 : 1 ≤ inputBitSize n input + m := by omega
    obtain ⟨i1, i2, i3⟩ := chain_inv selFn ctrlFn m (pre.map toT) x hx
    have hlen : x.1.length = pre.length := by
      have := congrArg List.length i1; simpa using this
    have hil := ibs_len input
    have hn := ibs_n input
    have hpl : pre.length ≤ input.length := by rw [hin, List.length_append]; omega
    let X : CX selFn ctrlFn :=
      { n := n, m := m, S := inputBitSize n input + m, x := x, a := a, hm := hm
        hmS := by omega
        hnS := by omega
        hlS := by omega
        hh := fun p hp => by
          refine ⟨fun i => ?_, ?_⟩
          · have h1 : p.1 ∈ pre.map toT := by rw [← i1]; exact List.mem_map_of_mem hp
            obtain ⟨b, hb, hb2⟩ := List.mem_map.1 h1
            rw [← hb2]
            have h2 := mem_inputBitSize (input := input) (a := b) (by rw [hin]; simp [hb]) i
            exact h2.trans (Nat.le_add_right _ _)
          · have h1 := i2 p hp
            rw [List.length_map, ← hlen] at h1; exact h1
        ha := fun i => (mem_inputBitSize (input := input) (a := a) (by rw [hin]; simp) i).trans
          (Nat.le_add_right _ _)
        hs := i3 }
    have hv : ValidHist x.1 := X.valid
    have hdom : OnDom selFn ctrlFn (encC selFn ctrlFn m x, a.weights) := ⟨n, m, x, a, hm, hv, rfl⟩
    obtain ⟨hl, hb⟩ := hS (encC selFn ctrlFn m x, a.weights) hdom
    have hc : pb C₁ k₁ (tOn.size (encC selFn ctrlFn m x, a.weights)) ≤
        pb C₄ k₄ (inputBitSize n input + m) := hsz X
    exact ⟨hl.trans (progD_law selFn ctrlFn m hspec hm x a hv i3),
      hb.mono (hc.trans (pb_le_pow hS1 (Nat.le_add_left _ _) (Nat.le_add_left _ _)))
        fun _ _ => trivial⟩

end UL.Proof_clm_e_impl
