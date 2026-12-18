import UL.Proof.clm_e_impl.OnlineKernel
set_option autoImplicit false

/-! The online step, with its decision, as a polynomial-cost kernel. -/

namespace UL.Proof_clm_e_impl

open UL.CostModel hiding RatArrival
open UL.Proof_clm_d_finite_lp.Race4

/-! ### Decisions -/

/-- Decision of an encoded winner: `0` nobody, `1` the dummy, `i + 2` vertex `i`. -/
def toDec (j : ℕ) : decisionTy.denote := if j ≤ 1 then Sum.inl () else Sum.inr (j - 2)

lemma toDec_encW {n : ℕ} (J : Option (Option (Fin n))) :
    decodeDecision n (toDec (encW J)) = J.join := by
  cases J with
  | none => rfl
  | some v =>
    cases v with
    | none => rfl
    | some i =>
      have h1 : encW (some (some i)) = i.val + 2 := by
        simp [encW, vix, ClmDAppE.vertexIndex]
      unfold toDec
      rw [h1, if_neg (by omega)]
      simp [decodeDecision]

lemma rp_inr : RP (a := .nat) (b := decisionTy) (fun _ => True)
    fun x => PMF.pure (Sum.inr x) := by
  refine RP.of_computes (p := Prog.inr) (f := fun x : ℕ => (Sum.inr x : decisionTy.denote))
    (C := 2) (k := 1) (fun x => ⟨1, rfl, ?_, ?_⟩) _
  · show 1 ≤ 2 * (_ + 1) ^ 1
    rw [pow_one]; omega
  · show (Nat.size x + 1) + 1 ≤ 2 * ((Nat.size x + 1) + 1) ^ 1
    rw [pow_one]; omega

lemma rp_inl : RP (a := .nat) (b := decisionTy) (fun _ => True)
    fun _ => PMF.pure (Sum.inl ()) := by
  refine RP.of_computes (a := .nat) (b := decisionTy)
    (p := Prog.const (a := .nat) (b := decisionTy) (Sum.inl ()))
    (f := fun _ => (Sum.inl () : decisionTy.denote))
    (C := 5) (k := 0) (fun x => ⟨decisionTy.size (Sum.inl ()) + 1, rfl, ?_, ?_⟩) _
  · show (1 + 1) + 1 ≤ 5 * (_ + 1) ^ 0
    rw [pow_zero]; omega
  · show 1 + 1 ≤ 5 * (_ + 1) ^ 0
    rw [pow_zero]; omega

lemma rp_toDec : RP (a := .nat) (b := decisionTy) (fun _ => True)
    fun j => PMF.pure (toDec j) := by
  have h1 : Poly fun j : ℕ => j - 2 := Poly.id.nat_sub (pconst 2)
  have h2 : Poly fun j : ℕ => decide (j ≤ 1) := Poly.id.nat_le (pconst 1)
  refine ((RP.cond (a := .nat) (b := decisionTy) h2 rp_inl
    (rp_inr.pre (a := .nat) (b := .nat) h1)).mono fun j _ => by split_ifs <;> trivial).congr
      fun j _ => ?_
  unfold toDec
  by_cases h : j ≤ 1 <;> simp [h]

lemma rp_swap {a b c : Ty} : RP (a := .prod (.prod a b) c) (b := .prod c b) (fun _ => True)
    fun x => PMF.pure (x.2, x.1.2) := by
  refine RP.of_computes (p := Prog.pair .snd (.comp .fst .snd))
    (f := fun x : (a.denote × b.denote) × c.denote => (x.2, x.1.2))
    (C := 5) (k := 1) (fun x => ⟨5, ?_, ?_, ?_⟩) _
  · simp [Prog.run, CostDist.bind, CostDist.ret, CostDist.charge, PMF.pure_bind, PMF.pure_map]
  · show 5 ≤ 5 * (_ + 1) ^ 1
    rw [pow_one]; omega
  · show c.size x.2 + b.size x.1.2 ≤ 5 * (((a.size x.1.1 + b.size x.1.2) + c.size x.2) + 1) ^ 1
    rw [pow_one]; omega

/-- Replace the encoded winner by the decision. -/
lemma rp_decide {t : Ty} [PEnc t.denote] [Aligned t] :
    RP (a := .prod .nat t) (b := .prod decisionTy t) (fun _ => True)
      fun q => PMF.pure (toDec q.1, q.2) := by
  have h1 : RP (a := .prod .nat t) (b := decisionTy) (fun _ => True)
      fun q => PMF.pure (toDec q.1) := rp_toDec.pre (a := .prod .nat t) (b := .nat) Poly.fst
  refine (h1.keep.comp rp_swap fun _ _ _ _ => trivial).congr fun q _ => ?_
  rw [PMF.pure_map, PMF.pure_bind]

/-! ### The online step -/

section
variable {selFn : SelFn} {ctrlFn : CtrlFn} {sel : Prog ClmDAppE.selInTy (.list .rat)}
  {ctrl : Prog ClmDAppE.ctrlInTy (.list .rat)} {Cd kd : ℕ}

/-- Encoded step inputs. -/
def OnDom (selFn : SelFn) (ctrlFn : CtrlFn) (q : tOn.denote) : Prop :=
  ∃ (n m : ℕ) (x : Cfg n) (a : CostModel.RatArrival n), 0 < m ∧ ValidHist x.1 ∧
    q = inC selFn ctrlFn m x a

lemma poly_ones {α : Type} [PEnc α] {x : α → tOn.denote} (hx : Poly x) :
    Poly fun a => (x a).1.2.2.2.map fun _ => () :=
  pmapL (f := fun _ : α × tArr.denote => ()) (pconst ()) hx.fst'.snd'.snd'.snd'

lemma poly_bOf : Poly bOf := by
  have hj : Poly jOf := (Poly.id.fst'.snd'.snd'.snd'.list_length).nat_add (pconst 1)
  have hl := (pconst (α := tOn.denote) 1).nat_add ((Poly.p_size hj).nat_sub (pconst 1))
  exact (((pconst 12).nat_mul hj).nat_mul (hl.nat_mul hl)).nat_mul Poly.id.fst'.fst'.list_length

lemma poly_ubOf : Poly ubOf := by
  have h1 := poly_ones (Poly.id (α := tOn.denote))
  have h2 := (pconst (α := tOn.denote) ()).cons' h1
  have h3 := (pconst (α := tOn.denote) ()).cons' h2
  exact poly_umul (poly_umul (poly_umul (pconst (units 12)) h2) (poly_umul h3 h3)) Poly.id.fst'.fst'

lemma poly_uhOf : Poly uhOf :=
  (poly_umul (pconst (units 4)) Poly.id.fst'.snd'.fst').append' (pconst (units 10))

lemma poly_wOf : Poly wOf :=
  poly_umul (pconst (units 32)) (poly_umul (poly_umul poly_uhOf (poly_umul poly_uhOf poly_uhOf))
    (poly_umul (poly_umul poly_ubOf poly_ubOf) (poly_umul poly_ubOf poly_ubOf)))

lemma poly_plIn : Poly plIn :=
  ((Poly.id.fst'.snd'.fst'.prod_mk Poly.id.fst'.snd'.snd'.snd').prod_mk
    ((pconst (0 : ℚ)).cons' Poly.id.snd')).prod_mk (poly_bOf.prod_mk poly_wOf)

lemma poly_vOf : Poly vOf :=
  poly_VL.comp ((Poly.id.fst'.snd'.fst'.prod_mk Poly.id.fst'.snd'.snd'.snd').prod_mk
    (((pconst (0 : ℚ)).cons' Poly.id.snd').prod_mk
      (pconst ((([] : List ℚ), ([] : List ℚ)) : List ℚ × List ℚ))))

lemma poly_arrOf : Poly fun q : (tOn.denote × List ℚ) × List ℚ => arrOf q.1.1 q.1.2 q.2 := by
  have hu : Poly fun q : (tOn.denote × List ℚ) × List ℚ => q.1.1.1.2.1 :=
    Poly.fst.fst'.fst'.snd'.fst'
  have h1 := pmapL (f := fun p : ((tOn.denote × List ℚ) × List ℚ) × ℕ =>
    if p.2 = 0 then (1 : ℚ) else 0)
    (Poly.ite_prop (Poly.snd.nat_eq (pconst 0)) (pconst 1) (pconst 0)) (Poly.range_add_const hu 1)
  exact ((pconst (0 : ℚ)).cons' Poly.fst.fst'.snd').prod_mk (Poly.fst.snd'.prod_mk
    (Poly.fst.snd'.isEmpty'.ite h1 (poly_dVec hu Poly.snd)))

attribute [local irreducible] planD plIn vOf arrOf stepD

lemma rp_choiceD (hspec : ClmDAppE.OracleSpec selFn ctrlFn)
    (hsel : sel.Computes selFn fun s => Cd * (s + 1) ^ kd)
    (hctrl : ctrl.Computes ctrlFn fun s => Cd * (s + 1) ^ kd) :
    RP (a := tOn) (b := tL) (OnDom selFn ctrlFn) (choiceD selFn ctrlFn) := by
  have h1 : Poly fun x : tOn.denote => decide (0 < vOf x) := (pconst (0 : ℚ)).rat_lt poly_vOf
  have h2 : RP (a := tOn) (b := tL) (fun x => PlDom selFn ctrlFn (plIn x))
      fun x => planD selFn ctrlFn (plIn x) :=
    (rp_planD hspec hsel hctrl).pre (a := tOn) (b := tPl) poly_plIn
  have h3 : RP (a := tOn) (b := tL) (fun _ => True) fun _ => PMF.pure ([] : List ℚ) :=
    RP.det (a := tOn) (b := tL) (pconst []) _
  refine (RP.cond (a := tOn) (b := tL) h1 h2 h3).mono ?_
  rintro q ⟨n, m, x, a, hm, hv, rfl⟩
  split_ifs with h
  · obtain ⟨b1, b2, b3⟩ := w_bounds selFn ctrlFn m x a hm
    have hV := of_decide_eq_true h
    rw [vOf_eq] at hV
    exact ⟨n, x.1, toT a, _, _, hv, b3, hV, b1, b2, plIn_eq selFn ctrlFn m x a⟩

/-- The online step with its decision. -/
noncomputable def progD (selFn : SelFn) (ctrlFn : CtrlFn) (x : tOn.denote) :
    PMF (decisionTy.denote × tMem.denote) :=
  (onlineD selFn ctrlFn x).map fun q => (toDec q.1, q.2)

theorem rp_progD (hspec : ClmDAppE.OracleSpec selFn ctrlFn)
    (hsel : sel.Computes selFn fun s => Cd * (s + 1) ^ kd)
    (hctrl : ctrl.Computes ctrlFn fun s => Cd * (s + 1) ^ kd) :
    RP (a := tOn) (b := .prod decisionTy tMem) (OnDom selFn ctrlFn) (progD selFn ctrlFn) := by
  let tY : Ty := .prod tOn tL
  let tZ : Ty := .prod tY tL
  have h2 : RP (a := tY) (b := tL) (fun _ => True)
      fun q => PMF.pure (selFn (q.1.1.2.1.length, q.2)) :=
    (RP.of_computes hsel fun _ => True).pre (a := tY) (b := ClmDAppE.selInTy)
      (f := fun q => (q.1.1.2.1.length, q.2))
      (Poly.fst.fst'.snd'.fst'.list_length.prod_mk Poly.snd)
  have h3 : RP (a := tZ) (b := .prod .nat tSim) (fun _ => True)
      fun q => stepD ctrlFn ((q.1.1.1.2.1.length, q.1.1.1.2.2.1), arrOf q.1.1 q.1.2 q.2) :=
    (rp_stepD hctrl).pre (a := tZ) (b := tStepIn)
      (f := fun q => ((q.1.1.1.2.1.length, q.1.1.1.2.2.1), arrOf q.1.1 q.1.2 q.2))
      ((Poly.fst.fst'.fst'.snd'.fst'.list_length.prod_mk Poly.fst.fst'.fst'.snd'.snd'.fst').prod_mk
        poly_arrOf)
  have hout : Poly fun p : tZ.denote × (ℕ × SimD) =>
      (p.2.1, (p.1.1.1.1.1, (p.1.1.1.1.2.1, (p.2.2,
        p.1.1.1.1.2.2.2 ++ [arrOf p.1.1.1 p.1.1.2 p.1.2])))) :=
    Poly.snd.fst'.prod_mk (Poly.fst.fst'.fst'.fst'.fst'.prod_mk
      (Poly.fst.fst'.fst'.fst'.snd'.fst'.prod_mk (Poly.snd.snd'.prod_mk
        (Poly.fst.fst'.fst'.fst'.snd'.snd'.snd'.append' (poly_arrOf.comp Poly.fst).singleton))))
  have h4 := RP.mapC (a := tZ) (b := .prod .nat tSim) (c := .prod .nat tMem) h3 hout
  have h5 := RP.bindC (a := tY) (b := tL) (c := .prod .nat tMem) h2 h4 fun _ _ _ _ => trivial
  have h6 := RP.bindC (a := tOn) (b := tL) (c := .prod .nat tMem)
    (rp_choiceD hspec hsel hctrl) h5 fun _ _ _ _ => trivial
  refine (h6.comp (rp_decide (t := tMem)) fun _ _ _ _ => trivial).congr fun x _ => ?_
  unfold progD onlineD
  rw [← PMF.bind_pure_comp]
  refine congrArg (fun p => PMF.bind p _) ?_
  refine congrArg (fun f => PMF.bind (choiceD selFn ctrlFn x) f) ?_
  funext y
  rw [PMF.pure_bind]; rfl

end

end UL.Proof_clm_e_impl
