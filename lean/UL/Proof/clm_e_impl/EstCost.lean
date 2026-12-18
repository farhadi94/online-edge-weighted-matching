import UL.Proof.clm_e_impl.EstKernel
set_option autoImplicit false

/-! The gradient estimator is a polynomial-cost kernel. -/

namespace UL.Proof_clm_e_impl

open UL.CostModel hiding RatArrival
open UL.Proof_clm_d_finite_lp.Race4

attribute [local irreducible] YL repN levL levN VL LN unary pairD

/-- Coordinate `i` of the estimator. -/
def ghatC (x : tG.denote) (u : ℚ) (r : ℕ) (l : List (SimD × SimD)) (i : ℕ) : ℚ :=
  (if repN x r = 1 then YL x.1 u (l.take 1) i
    else YL x.1 u (l.take (repN x r)) i - YL x.1 u (l.take (repN x r / 2)) i) /
    (if r = 0 then 1 / (repN x r : ℚ) else 1 / ((2 * repN x r : ℕ) : ℚ))

section
variable {α : Type} [PEnc α] {x : α → tG.denote} {u : α → ℚ} {r : α → ℕ}
  {l : α → List (SimD × SimD)} {i : α → ℕ}

lemma poly_repN' (hx : Poly x) (hr : Poly r) : Poly fun a => repN (x a) (r a) :=
  poly_repN.comp (hx.prod_mk hr)

lemma poly_ghatC (hx : Poly x) (hu : Poly u) (hr : Poly r) (hl : Poly l) (hi : Poly i) :
    Poly fun a => ghatC (x a) (u a) (r a) (l a) (i a) := by
  have hN := poly_repN' hx hr
  have y1 := poly_YL hx.fst' hu (poly_take hl (pconst 1)) hi
  have y2 := poly_YL hx.fst' hu (poly_take hl hN) hi
  have y3 := poly_YL hx.fst' hu (poly_take hl (hN.nat_div (pconst 2))) hi
  have hnum := Poly.ite_prop (hN.nat_eq (pconst 1)) y1 (y2.rat_sub y3)
  have hden := Poly.ite_prop (hr.nat_eq (pconst 0)) ((pconst (1 : ℚ)).rat_div hN.rat_ofNat)
    ((pconst (1 : ℚ)).rat_div ((pconst 2).nat_mul hN).rat_ofNat)
  exact hnum.rat_div hden

lemma poly_ghatL (hx : Poly x) (hu : Poly u) (hr : Poly r) (hl : Poly l) :
    Poly fun a => ghatL (x a) (u a) (r a) (l a) := by
  have hc : Poly fun p : α × ℕ => ghatC (x p.1) (u p.1) (r p.1) (l p.1) p.2 :=
    poly_ghatC (hx.comp Poly.fst) (hu.comp Poly.fst) (hr.comp Poly.fst) (hl.comp Poly.fst) Poly.snd
  have hlen : Poly fun a => (x a).1.1.1 := hx.fst'.fst'.fst'
  exact (pmapL hc (Poly.range_add_const hlen 1)).congr fun a => rfl

end

/-- `((input, level), draw)`. -/
abbrev tG2 : Ty := .prod (.prod tG .rat) .nat

variable {selFn : SelFn} {ctrlFn : CtrlFn} {ctrl : Prog ClmDAppE.ctrlInTy (.list .rat)} {Cd kd : ℕ}

lemma poly_ghatOut : Poly fun q : tG2.denote × List (SimD × SimD) =>
    ghatL q.1.1.1 q.1.1.2 q.1.2 q.2 :=
  poly_ghatL (x := fun q : tG2.denote × List (SimD × SimD) => q.1.1.1) Poly.fst.fst'.fst'
    Poly.fst.fst'.snd' Poly.fst.snd' Poly.snd

attribute [local irreducible] ghatL

lemma rp_level : RP (a := tG) (b := .rat) (fun x => TrDom ctrlFn selFn x.1)
    fun x => (CostModel.uniformNat (levN x.1)).map fun r => levL x.1 r := by
  have h1 : Poly fun x : tG.denote => levN x.1 := poly_levN.comp Poly.fst
  have h2 : Poly fun q : tG.denote × ℕ => levL q.1.1 q.2 :=
    poly_levL.comp (Poly.fst.fst'.prod_mk Poly.snd)
  exact RP.unif (a := tG) (c := .rat) h1 h2 _

lemma rp_trunc : RP (a := .prod tG .rat) (b := .nat) (fun x => TrDom ctrlFn selFn x.1.1)
    fun q => CostModel.uniformNat (2 ^ (LN q.1.1.1.1.length q.1.2.1).size) := by
  have h1 : Poly fun q : (Ty.prod tG .rat).denote => 2 ^ (LN q.1.1.1.1.length q.1.2.1).size :=
    Poly.p_twoPowSize (poly_LN Poly.fst.fst'.fst'.fst'.list_length Poly.fst.snd'.fst')
  exact (RP.uniform.pre (a := .prod tG .rat) (b := .nat) h1).mono fun _ _ => trivial

lemma rp_reps (hspec : ClmDAppE.OracleSpec selFn ctrlFn)
    (hctrl : ctrl.Computes ctrlFn fun s => Cd * (s + 1) ^ kd) :
    RP (a := tG2) (b := .list tPair) (fun x => TrDom ctrlFn selFn x.1.1.1)
      fun q => iidList (pairD ctrlFn q.1.1.1) (unary q.1.1.2.2 (repN q.1.1 q.2)).length := by
  have h1 : Poly fun q : tG2.denote => (unary q.1.1.2.2 (repN q.1.1 q.2), q.1.1.1) :=
    (poly_unary Poly.fst.fst'.snd'.snd' (poly_repN' Poly.fst.fst' Poly.snd)).prod_mk
      Poly.fst.fst'.fst'
  exact (RP.iid (rp_pairD hspec hctrl)).pre (a := tG2) (b := .prod tU tTr) h1

theorem rp_estD (hspec : ClmDAppE.OracleSpec selFn ctrlFn)
    (hctrl : ctrl.Computes ctrlFn fun s => Cd * (s + 1) ^ kd) :
    RP (a := tG) (b := tL) (fun x => TrDom ctrlFn selFn x.1) (estD ctrlFn) := by
  have h4 := RP.mapC (a := tG2) (b := .list tPair) (c := tL) (rp_reps hspec hctrl) poly_ghatOut
  have h5 := RP.bindC (a := .prod tG .rat) (b := .nat) (c := tL) rp_trunc h4 fun _ hx _ _ => hx
  exact RP.bindC (a := tG) (b := .rat) (c := tL) rp_level h5 fun _ hx _ _ => hx

end UL.Proof_clm_e_impl
