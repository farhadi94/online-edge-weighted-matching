import UL.Proof.clm_e_impl.PlanCost
set_option autoImplicit false

/-! The planner as a polynomial-cost kernel. -/

namespace UL.Proof_clm_e_impl

open UL.CostModel hiding RatArrival
open UL.ClmETrajectory (SimState RatArrival ratVertexWeight simRun simStep)
open UL.Proof_clm_d_finite_lp.Race4

attribute [local irreducible] estD yLst updN dVec LN CN HN unary

section
variable {selFn : SelFn} {ctrlFn : CtrlFn} {sel : Prog ClmDAppE.selInTy (.list .rat)}
  {ctrl : Prog ClmDAppE.ctrlInTy (.list .rat)} {Cd kd : ℕ}

/-- `(planner input, weights)`. -/
abbrev tRd : Ty := .prod tPl tL

/-- Reachable round inputs. -/
def RdDom (selFn : SelFn) (ctrlFn : CtrlFn) (q : tRd.denote) : Prop :=
  ∃ X : PlX selFn ctrlFn, q = (X.x, gL X.Wt)

lemma poly_yCur : Poly fun q : tRd.denote => yCur q.1 q.2 :=
  poly_yLst (Poly.fst.fst'.fst'.fst'.list_length.nat_mul Poly.fst.snd'.fst') Poly.snd

lemma poly_mkTrial : Poly fun q : tRd.denote × List ℚ => mkTrial q.1.1 (yCur q.1.1 q.1.2) q.2 :=
  (Poly.fst.fst'.fst'.fst'.prod_mk (Poly.fst.fst'.fst'.snd'.prod_mk
    ((poly_yCur.comp Poly.fst).prod_mk
      (poly_dVec Poly.fst.fst'.fst'.fst'.fst' Poly.snd)))).prod_mk Poly.fst.fst'.snd'

lemma x_len (X : PlX selFn ctrlFn) : List.length (α := Unit) X.x.1.1.1 = X.n :=
  List.length_replicate

lemma rp_roundD (hspec : ClmDAppE.OracleSpec selFn ctrlFn)
    (hsel : sel.Computes selFn fun s => Cd * (s + 1) ^ kd)
    (hctrl : ctrl.Computes ctrlFn fun s => Cd * (s + 1) ^ kd) :
    RP (a := tRd) (b := tL) (RdDom selFn ctrlFn) fun q => roundD selFn ctrlFn q.1 q.2 := by
  have hin : Poly fun q : tRd.denote => ((q.1.1.1.1.length, yCur q.1 q.2) : ℕ × List ℚ) :=
    Poly.fst.fst'.fst'.fst'.list_length.prod_mk poly_yCur
  have h1 : RP (a := tRd) (b := tL) (fun _ => True)
      fun q => PMF.pure (selFn (q.1.1.1.1.length, yCur q.1 q.2)) :=
    (RP.of_computes hsel fun _ => True).pre (a := tRd) (b := ClmDAppE.selInTy) hin
  have h2 : RP (a := .prod tRd tL) (b := tL)
      (fun q => TrDom ctrlFn selFn (mkTrial q.1.1 (yCur q.1.1 q.1.2) q.2).1)
      fun q => estD ctrlFn (mkTrial q.1.1 (yCur q.1.1 q.1.2) q.2) :=
    (rp_estD hspec hctrl).pre (a := .prod tRd tL) (b := tG) poly_mkTrial
  have hup : Poly fun q : (Ty.prod tRd tL).denote × List ℚ =>
      updN q.1.1.1.1.1.1.length q.1.1.1.2.1 q.1.1.2 q.2 :=
    poly_updN Poly.fst.fst'.fst'.fst'.fst'.fst'.list_length Poly.fst.fst'.fst'.snd'.fst'
      Poly.fst.fst'.snd' Poly.snd
  have h3 := RP.mapC (a := .prod tRd tL) (b := tL) (c := tL) h2 hup
  refine (RP.bindC (a := tRd) (b := tL) (c := tL) (h1.mono fun _ _ => trivial) h3 ?_).congr
    fun q _ => ?_
  · rintro q ⟨X, rfl⟩ ds hds
    rw [PMF.support_pure, Set.mem_singleton_iff] at hds
    subst hds
    obtain ⟨e1, e2⟩ := mkTrial_eq selFn ctrlFn hspec X.h X.a X.hB X.W X.pos
    have e3 : mkTrial X.x (yCur X.x (gL X.Wt))
        (selFn (List.length (α := Unit) X.x.1.1.1, yCur X.x (gL X.Wt))) =
        encG selFn ctrlFn X.h X.a (some (yOf X.B X.Wt)) X.B X.W := by
      rw [x_len X]; unfold PlX.x; rw [e1, e2]
    have e4 := congrArg Prod.fst e3
    exact ⟨X.n, X.h, X.a, _, X.hv, yOf_valid X.hB X.pos, e4⟩
  · rw [PMF.pure_bind]; rfl

lemma gL_bits_size {n : ℕ} (Wt : Option (Fin n) → ℚ) (B : ℕ) (h : ∀ v, ratBits (Wt v) ≤ B) :
    tL.size (gL Wt) ≤ (n + 1) * (B + 1) + 1 := by
  have h1 := size_list_le .rat (gL Wt) B fun q hq => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hq; exact h v
  have h2 : (gL Wt).length = n + 1 := by simp [gL, verts_length]
  rw [h2] at h1; exact h1

/-- The weights after `t` rounds. -/
noncomputable def loopD (selFn : SelFn) (ctrlFn : CtrlFn) (x : tPl.denote) (t : ℕ) : PMF (List ℚ) :=
  foldK (fun Wt (_ : Unit) => roundD selFn ctrlFn x Wt)
    ((List.range (x.1.1.1.length + 1)).map fun _ => 1) (unary x.2.2 t)

lemma rp_loopD (hspec : ClmDAppE.OracleSpec selFn ctrlFn)
    (hsel : sel.Computes selFn fun s => Cd * (s + 1) ^ kd)
    (hctrl : ctrl.Computes ctrlFn fun s => Cd * (s + 1) ^ kd) :
    RP (a := .prod tPl .nat) (b := tL) (fun q => PlDom selFn ctrlFn q.1)
      fun q => loopD selFn ctrlFn q.1 q.2 := by
  let tA : Ty := .prod tPl .nat
  let tE : Ty := .prod (.prod tA tL) .unit
  have hbody : RP (a := tE) (b := tL) (fun q => RdDom selFn ctrlFn (q.1.1.1, q.1.2))
      fun q => roundD selFn ctrlFn q.1.1.1 q.1.2 :=
    (rp_roundD hspec hsel hctrl).pre (a := tE) (b := tRd) (Poly.fst.fst'.fst'.prod_mk Poly.fst.snd')
  obtain ⟨C, k, hfac⟩ := factor_bits (sel := sel) hspec hsel hctrl
  have hpbs : PB (X := ℕ) (fun s => s) fun s =>
      (s + 1) * ((2 + s * pb C k s) + 1) + 1 :=
    ((PB.self.add (PB.const 1)).mul (((PB.const 2).add (PB.self.mul
      (PB.self.comp (C := C) (k := k) fun _ => le_rfl))).add (PB.const 1))).add (PB.const 1)
  obtain ⟨C', k', hC'⟩ := hpbs
  refine RP.foldC (a := tA) (s := tL) (e := .unit) hbody
    (s₀ := fun q => (List.range (q.1.1.1.1.length + 1)).map fun _ => 1)
    (l := fun q => unary q.1.2.2 q.2)
    (pmapL (f := fun _ : tA.denote × ℕ => (1 : ℚ)) (pconst 1)
      (Poly.range_add_const Poly.fst.fst'.fst'.fst' 1))
    (poly_unary Poly.fst.snd'.snd' Poly.snd) _
    (fun q ys st => ∃ X : PlX selFn ctrlFn, q.1 = X.x ∧ st = gL X.Wt ∧
      X.t + List.length (α := Unit) ys ≤ X.W.length) ?_ ?_ ⟨C', k', ?_⟩
  · rintro q ⟨n, h, a, B, W, hv, hB, hV, hL, hT, hq⟩
    refine ⟨⟨n, h, a, B, W, 0, fun _ => 1, hv, hB, hV, hL, hT, by simp [weightsPMF]⟩, hq, ?_, ?_⟩
    · have e4 : List.length (α := Unit) q.1.1.1.1 = n := by rw [hq]; exact List.length_replicate
      change (List.range (List.length (α := Unit) q.1.1.1.1 + 1)).map _ = _
      rw [e4, range_verts, List.map_map]; rfl
    · have e5 : q.1.2.2 = W := by rw [hq]; rfl
      change 0 + (unary q.1.2.2 q.2).length ≤ W.length
      rw [e5, zero_add]; exact unary_length_le W q.2
  · rintro q - y ys st ⟨X, hq, rfl, ht⟩
    refine ⟨⟨X, by rw [hq]⟩, fun st' hst' => ?_⟩
    have hst2 : st' ∈ (roundD selFn ctrlFn X.x (gL X.Wt)).support := by rw [← hq]; exact hst'
    have hlaw := roundD_law selFn ctrlFn hspec X.hv X.a X.hV X.hB X.hL X.pos
    rw [show X.x = encPl selFn ctrlFn X.h X.a X.B X.W from rfl, hlaw, PMF.mem_support_map_iff] at hst2
    obtain ⟨Wt', hWt', rfl⟩ := hst2
    refine ⟨⟨X.n, X.h, X.a, X.B, X.W, X.t + 1, Wt', X.hv, X.hB, X.hV, X.hL, X.hT, ?_⟩, hq, rfl, ?_⟩
    · rw [weightsPMF, PMF.mem_support_bind_iff]; exact ⟨X.Wt, X.hWt, hWt'⟩
    · have : X.t + (List.length (α := Unit) ys + 1) ≤ X.W.length := ht
      change X.t + 1 + List.length (α := Unit) ys ≤ X.W.length
      omega
  · rintro q - ys st ⟨X, hq, rfl, ht⟩
    have hb := weights_bits hfac X.hv X.hB X.hV X.hL X.hT X.t X.Wt X.hWt
    have h1 := gL_bits_size X.Wt _ hb
    have h2 : X.s ≤ tA.size q := by
      have : X.s = tPl.size q.1 := by rw [hq]; rfl
      rw [this]; exact Nat.le_add_right _ _
    obtain ⟨p1, -, p3⟩ := X.parts
    have h3 : X.t * pb C k X.s ≤ X.s * pb C k X.s := Nat.mul_le_mul_right _ (by omega)
    have h4 : (X.n + 1) * ((2 + X.t * pb C k X.s) + 1) + 1 ≤
        (X.s + 1) * ((2 + X.s * pb C k X.s) + 1) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
    exact h1.trans (h4.trans ((hC' X.s).trans (pb_mono le_rfl le_rfl h2)))

/-- The planner is a polynomial-cost kernel. -/
theorem rp_planD (hspec : ClmDAppE.OracleSpec selFn ctrlFn)
    (hsel : sel.Computes selFn fun s => Cd * (s + 1) ^ kd)
    (hctrl : ctrl.Computes ctrlFn fun s => Cd * (s + 1) ^ kd) :
    RP (a := tPl) (b := tL) (PlDom selFn ctrlFn) (planD selFn ctrlFn) := by
  have hT : Poly fun x : tPl.denote => TN x :=
    ((poly_HN Poly.fst.fst'.fst'.list_length).nat_mul
      (poly_CN Poly.fst.fst'.fst'.list_length Poly.snd.fst')).nat_mul
        (Poly.snd.fst'.nat_mul Poly.snd.fst')
  have h1 : RP (a := tPl) (b := .nat) (PlDom selFn ctrlFn) fun x => CostModel.uniformNat (TN x) :=
    (RP.uniform.pre (a := tPl) (b := .nat) hT).mono fun _ _ => trivial
  have hy : Poly fun q : (Ty.prod tPl .nat).denote × List ℚ => yCur q.1.1 q.2 :=
    poly_yCur.comp (Poly.fst.fst'.prod_mk Poly.snd)
  have h2 := RP.mapC (a := .prod tPl .nat) (b := tL) (c := tL) (rp_loopD hspec hsel hctrl) hy
  exact RP.bindC (a := tPl) (b := .nat) (c := tL) h1 h2 fun _ hx _ _ => hx

end

end UL.Proof_clm_e_impl
