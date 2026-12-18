import UL.Proof.clm_e_impl.PolySim
import UL.Proof.clm_e_impl.KernelTools
set_option autoImplicit false

/-! Data-level kernel of one selection-layer step, with control values from the oracle. -/

namespace UL.Proof_clm_e_impl

open UL.CostModel
open UL.Proof_clm_d_finite_lp.Race4

/-! ### Data types -/

abbrev tOrd : Ty := .list (.prod .nat .nat)
abbrev tBin : Ty := .prod .rat (.prod .rat (.prod .rat .rat))
abbrev tVert : Ty := .prod .rat (.list tBin)
abbrev tSim : Ty := .prod tOrd (.list tVert)
abbrev tL : Ty := .list .rat
/-- One arrival: weights (dummy first), choice (`[]` for the dummy action), selection vector. -/
abbrev tArr : Ty := .prod tL (.prod tL tL)
/-- Input of a step: `((n, state), arrival)`. -/
abbrev tStepIn : Ty := .prod (.prod .nat tSim) tArr

/-- Restricted order data for the control oracle. -/
def restO (n : ℕ) (o : OrdD) : List (ℕ × ℕ) :=
  (o.take (n + 1)).map fun x =>
    (((o.take (n + 1)).filter fun y => decide (y.1 < x.1)).length, x.2)

/-- First 21 entries, padded by zeros. -/
def pad21 (l : List ℚ) : List ℚ := (List.range 21).map fun k => l.getD k 0

/-- Controls of the dummy action. -/
def dummyZ (v : ℕ) : List ℚ :=
  if v = 0 then (List.range 21).map fun k : ℕ => (k : ℚ) / 20
  else (List.range 21).map fun _ : ℕ => 0

/-- Input of the control oracle for vertex `v`. -/
def ctrlArg (x : tStepIn.denote) (v : ℕ) : ClmDAppE.ctrlInTy.denote :=
  ((x.1.1, x.2.2.1), (v, restO x.1.1 x.1.2.1))

/-- Control values of vertex `v`. -/
def zOf (ctrlFn : ClmDAppE.ctrlInTy.denote → List ℚ) (x : tStepIn.denote) (v : ℕ) : List ℚ :=
  if x.2.2.1.isEmpty then dummyZ v else pad21 (ctrlFn (ctrlArg x v))

/-- All control values. -/
def zsOf (ctrlFn : ClmDAppE.ctrlInTy.denote → List ℚ) (x : tStepIn.denote) : List (List ℚ) :=
  (List.range (x.1.2.2.length)).map (zOf ctrlFn x)

/-- Rows of a step. -/
def rowsD (ctrlFn : ClmDAppE.ctrlInTy.denote → List ℚ) (x : tStepIn.denote) : List Row :=
  mkRows x.1.2 x.2.1 x.2.2.2 (zsOf ctrlFn x)

/-- One selection-layer step on data: winner and new state. -/
noncomputable def stepD (ctrlFn : ClmDAppE.ctrlInTy.denote → List ℚ) (x : tStepIn.denote) :
    PMF (ℕ × SimD) :=
  (foldK drawK 0 (scanL (rowsD ctrlFn x))).map fun J => (J, (x.1.2.1, updAll (rowsD ctrlFn x) J))

/-! ### Computability -/

lemma poly_restO {α : Type} [PEnc α] {n : α → ℕ} {o : α → OrdD} (hn : Poly n) (ho : Poly o) :
    Poly fun a => restO (n a) (o a) := by
  have htake : Poly fun a => (o a).take (n a + 1) := by
    have h1 := Poly.filter (p := fun p : α × ((ℕ × ℕ) × ℕ) => decide (p.2.2 < n p.1 + 1))
      (Poly.snd.snd'.nat_lt ((hn.comp Poly.fst).nat_add (pconst 1)))
      (ho.zip (Poly.range_length ho))
    refine (pmapL (f := fun p : α × ((ℕ × ℕ) × ℕ) => p.2.1) Poly.snd.fst' h1).congr
      fun a => ?_
    dsimp only
    generalize o a = l
    generalize n a + 1 = k
    have key : ∀ (l : List (ℕ × ℕ)) (i : ℕ),
        ((l.zip (List.range' i l.length)).filter fun p => decide (p.2 < i + k)).map Prod.fst =
          l.take k := by
      intro l
      induction l generalizing k with
      | nil => intro i; simp
      | cons x l ih =>
        intro i
        rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.filter_cons]
        cases k with
        | zero =>
          simp only [add_zero, lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.take_zero]
          rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
          rintro ⟨p, j⟩ hp
          have := List.of_mem_zip hp
          have := List.mem_range'_1.1 this.2
          simp; omega
        | succ k =>
          have : i < i + (k + 1) := by omega
          simp only [this, decide_true, if_true, List.map_cons, List.take_succ_cons]
          congr 1
          have := ih (k := k) (i + 1)
          rw [← this]; congr 2; funext p; congr 1; apply propext; omega
    have := key l 0
    rw [← List.range_eq_range'] at this
    simp only [zero_add] at this
    exact this
  have hf : Poly fun p : α × (ℕ × ℕ) =>
      ((((o p.1).take (n p.1 + 1)).filter fun y => decide (y.1 < p.2.1)).length, p.2.2) :=
    (Poly.filter (p := fun q : (α × (ℕ × ℕ)) × (ℕ × ℕ) => decide (q.2.1 < q.1.2.1))
      (Poly.snd.fst'.nat_lt Poly.fst.snd'.fst') (htake.comp Poly.fst)).list_length.prod_mk
      Poly.snd.snd'
  exact pmapL hf htake

lemma poly_pad21 {α : Type} [PEnc α] {l : α → List ℚ} (hl : Poly l) :
    Poly fun a => pad21 (l a) :=
  pmapL (f := fun p : α × ℕ => (l p.1).getD p.2 0)
    ((hl.comp Poly.fst).list_getD Poly.snd (pconst 0)) (pconst (List.range 21))

lemma poly_dummyZ {α : Type} [PEnc α] {v : α → ℕ} (hv : Poly v) : Poly fun a => dummyZ (v a) :=
  Poly.ite_prop (hv.nat_eq (pconst 0)) (pconst _) (pconst _)

variable {ctrl : Prog ClmDAppE.ctrlInTy (.list .rat)}
  {ctrlFn : ClmDAppE.ctrlInTy.denote → List ℚ} {Cd kd : ℕ}

/-- The control values are computed by one oracle call per vertex. -/
lemma rp_zsOf (hctrl : ctrl.Computes ctrlFn fun s => Cd * (s + 1) ^ kd) :
    RP (a := tStepIn) (b := .list tL) (fun _ => True) fun x => PMF.pure (zsOf ctrlFn x) := by
  let tE : Ty := .prod (.prod tStepIn (.list tL)) .nat
  have harg : Poly fun q : tE.denote => ctrlArg q.1.1 q.2 :=
    (Poly.fst.fst'.fst'.fst'.prod_mk Poly.fst.fst'.snd'.snd'.fst').prod_mk
      (Poly.snd.prod_mk (poly_restO Poly.fst.fst'.fst'.fst' Poly.fst.fst'.fst'.snd'.fst'))
  have hcall : RP (a := tE) (b := tL) (fun _ => True)
      fun q => PMF.pure (ctrlFn (ctrlArg q.1.1 q.2)) :=
    (RP.of_computes hctrl fun _ => True).pre (a := tE) (b := ClmDAppE.ctrlInTy) harg
  have hfin : Poly fun q : tE.denote × List ℚ =>
      q.1.1.2 ++ [if q.1.1.1.2.2.1.isEmpty then dummyZ q.1.2 else pad21 q.2] :=
    Poly.fst.fst'.snd'.append' ((Poly.fst.fst'.fst'.snd'.snd'.fst'.isEmpty'.ite
      (poly_dummyZ Poly.fst.snd') (poly_pad21 Poly.snd)).singleton)
  have hbody := RP.mapC (a := tE) (b := tL) (c := .list tL) hcall hfin
  -- size of one table
  obtain ⟨C₁, k₁, hsz⟩ : ∃ C k, ∀ (x : tStepIn.denote) (v : ℕ), v < x.1.2.2.length →
      tL.size (zOf ctrlFn x v) ≤ pb C k (tStepIn.size x) := by
    have hzp : Poly fun q : (tStepIn.denote × ℕ) × List ℚ =>
        if q.1.1.2.2.1.isEmpty then dummyZ q.1.2 else pad21 q.2 :=
      Poly.fst.fst'.snd'.snd'.fst'.isEmpty'.ite (poly_dummyZ Poly.fst.snd') (poly_pad21 Poly.snd)
    obtain ⟨C₂, k₂, h₂⟩ := Poly.size_pb (a := .prod (.prod tStepIn .nat) tL) (b := tL) hzp
    have hargp : Poly fun q : tStepIn.denote × ℕ => ctrlArg q.1 q.2 :=
      (Poly.fst.fst'.fst'.prod_mk Poly.fst.snd'.snd'.fst').prod_mk
        (Poly.snd.prod_mk (poly_restO Poly.fst.fst'.fst' Poly.fst.fst'.snd'.fst'))
    obtain ⟨C₃, k₃, h₃⟩ := Poly.size_pb (a := .prod tStepIn .nat) (b := ClmDAppE.ctrlInTy) hargp
    obtain ⟨C₄, k₄, h₄⟩ := pb_comp C₃ k₃ Cd kd
    obtain ⟨C₅, k₅, h₅⟩ := pb_comp (C₄ + 3) (k₄ + 1) C₂ k₂
    obtain ⟨C₆, k₆, h₆⟩ := pb_comp 3 1 C₅ k₅
    refine ⟨C₆, k₆, fun x v hv => ?_⟩
    have hvs : (Ty.prod tStepIn .nat).size (x, v) ≤ 3 * (tStepIn.size x + 1) := by
      have h1 : x.1.2.2.length ≤ tStepIn.size x := by simp only [Ty.size]; omega
      have h2 : Nat.size v ≤ v := Nat.size_le.2 (Nat.lt_two_pow_self)
      change tStepIn.size x + (Nat.size v + 1) ≤ _
      omega
    set N := (Ty.prod tStepIn .nat).size (x, v)
    obtain ⟨_, -, -, hout⟩ := hctrl (ctrlArg x v)
    have e1 : tL.size (ctrlFn (ctrlArg x v)) ≤ pb C₄ k₄ N :=
      (hout.trans (pb_mono le_rfl le_rfl (h₃ (x, v)))).trans (h₄ N)
    have e2 : tL.size (zOf ctrlFn x v) ≤ pb C₂ k₂ (N + pb C₄ k₄ N) :=
      (h₂ ((x, v), ctrlFn (ctrlArg x v))).trans (pb_mono le_rfl le_rfl (Nat.add_le_add_left e1 _))
    have e3 : N + pb C₄ k₄ N ≤ pb (C₄ + 3) (k₄ + 1) N := by
      have a1 : pb C₄ k₄ N ≤ pb C₄ (k₄ + 1) N := pb_mono le_rfl (by omega) le_rfl
      have a2 : N + 1 ≤ (N + 1) ^ (k₄ + 1) := by
        calc N + 1 = (N + 1) ^ 1 := (pow_one _).symm
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
      have a3 : pb (C₄ + 3) (k₄ + 1) N = pb C₄ (k₄ + 1) N + 3 * (N + 1) ^ (k₄ + 1) := by
        unfold pb; ring
      omega
    have e4 : N ≤ pb 3 1 (tStepIn.size x) := by unfold pb; rw [pow_one]; exact hvs
    exact e2.trans ((pb_mono le_rfl le_rfl e3).trans ((h₅ N).trans
      ((pb_mono le_rfl le_rfl e4).trans (h₆ _))))
  have hfold := RP.foldC (a := tStepIn) (s := .list tL) (e := .nat) hbody
    (s₀ := fun _ => []) (l := fun x => List.range x.1.2.2.length) (pconst [])
    (Poly.range_length Poly.fst.snd'.snd') (fun _ => True)
    (fun x ys st => ∃ j, List.range x.1.2.2.length = List.range j ++ ys ∧
      st = (List.range j).map (zOf ctrlFn x))
    (fun x _ => ⟨0, by simp, by simp⟩)
    (fun x _ y ys st hst => by
      refine ⟨trivial, fun st' hst' => ?_⟩
      obtain ⟨j, hj, rfl⟩ := hst
      simp only [PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hst'
      have hy : y = j := by
        have := congrArg (fun l => l[j]?) hj
        simp only [List.getElem?_append_right (by simp : (List.range j).length ≤ j)] at this
        simp only [List.length_range, Nat.sub_self, List.getElem?_cons_zero] at this
        obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.1 this
        simpa using h.symm
      subst hy
      refine ⟨y + 1, by rw [List.range_succ]; simpa using hj, ?_⟩
      rw [hst', List.range_succ, List.map_append]; rfl)
    (by
      refine ⟨C₁ + 2, k₁ + 1, fun x _ ys st hst => ?_⟩
      obtain ⟨j, hj, rfl⟩ := hst
      have hjl : j ≤ x.1.2.2.length := by
        have := congrArg List.length hj; simp at this; omega
      have hlen : x.1.2.2.length ≤ tStepIn.size x := by simp only [Ty.size]; omega
      refine (size_list_le tL _ (pb C₁ k₁ (tStepIn.size x)) fun z hz => ?_).trans ?_
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
        exact hsz x v (by have := List.mem_range.1 hv; omega)
      · rw [List.length_map, List.length_range]
        set M := tStepIn.size x + 1
        have b1 : 1 ≤ M ^ k₁ := Nat.one_le_pow _ _ (by omega)
        have b2 : j * (pb C₁ k₁ (tStepIn.size x) + 1) ≤ M * ((C₁ + 1) * M ^ k₁) := by
          refine Nat.mul_le_mul (by omega) ?_
          change C₁ * M ^ k₁ + 1 ≤ _; rw [add_mul]; omega
        have b3 : pb (C₁ + 2) (k₁ + 1) (tStepIn.size x) =
            M * ((C₁ + 1) * M ^ k₁) + M * M ^ k₁ := by
          change (C₁ + 2) * M ^ (k₁ + 1) = _; ring
        have b4 : 1 ≤ M * M ^ k₁ := Nat.mul_pos (by omega) b1
        omega)
  refine hfold.congr fun x _ => ?_
  have hdet : ∀ (l : List ℕ) (st : List (List ℚ)),
      foldK (fun st y => (PMF.pure (ctrlFn (ctrlArg x y))).map fun z =>
        st ++ [if x.2.2.1.isEmpty then dummyZ y else pad21 z]) st l =
        PMF.pure (st ++ l.map (zOf ctrlFn x)) := by
    intro l
    induction l with
    | nil => intro st; simp [foldK]
    | cons y l ih =>
      intro st
      rw [foldK, PMF.pure_map, PMF.pure_bind, ih]; simp [zOf]
  exact (hdet _ []).trans (by simp [zsOf])

/-- The entry scan is a polynomial-cost kernel. -/
lemma rp_drawFold : RP (a := .list (.prod .nat .rat)) (b := .nat) (fun _ => True)
    fun l => foldK drawK 0 l := by
  let tE : Ty := .prod (.prod (.list (.prod .nat .rat)) .nat) (.prod .nat .rat)
  have hbody : RP (a := tE) (b := .nat) (fun _ => True) fun q => drawK q.1.2 q.2 :=
    RP.unif (a := tE) (c := .nat) (N := fun q => q.2.2.den)
      (f := fun q => if q.2 < q.1.2.2.num.toNat then q.1.2.1 + 1 else q.1.1.2)
      Poly.snd.snd'.rat_den
      (Poly.ite_prop (Poly.snd.nat_lt (by
          refine (Poly.ite_prop (Poly.int_nonneg Poly.fst.snd'.snd'.rat_num)
            (Poly.int_natAbs Poly.fst.snd'.snd'.rat_num) (pconst 0)).congr fun q => ?_
          split_ifs with h <;> omega))
        (Poly.fst.snd'.fst'.nat_add (pconst 1)) Poly.fst.fst'.snd') (fun _ => True)
  refine RP.foldC (a := .list (.prod .nat .rat)) (s := .nat) (e := .prod .nat .rat) hbody
    (s₀ := fun _ => 0) (l := fun l => l) (pconst 0) Poly.id (fun _ => True)
    (fun l ys st => (∃ pre, l = pre ++ ys) ∧ (st = 0 ∨ ∃ z ∈ l, st = z.1 + 1))
    (fun l _ => ⟨⟨[], rfl⟩, Or.inl rfl⟩) (fun l _ y ys st hst => ⟨trivial, fun st' hst' => ?_⟩)
    ⟨2, 1, fun l _ ys st hst => ?_⟩
  · obtain ⟨⟨pre, rfl⟩, hst⟩ := hst
    refine ⟨⟨pre ++ [y], by simp⟩, ?_⟩
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hst'
    split_ifs
    · exact Or.inr ⟨y, by simp, rfl⟩
    · exact hst
  · rcases hst.2 with rfl | ⟨z, hz, rfl⟩
    · change Nat.size 0 + 1 ≤ 2 * (_ + 1) ^ 1
      rw [pow_one, Nat.size_zero]; omega
    · have h1 := size_mem_le (.prod .nat .rat) hz
      have h2 : Nat.size (z.1 + 1) ≤ Nat.size z.1 + 1 := by
        rw [Nat.size_le]
        have := Nat.lt_size_self z.1
        rw [pow_succ]; omega
      simp only [Ty.size] at h1 ⊢
      unfold pb; rw [pow_one]; omega

/-- One selection-layer step is a polynomial-cost kernel on all data. -/
theorem rp_stepD (hctrl : ctrl.Computes ctrlFn fun s => Cd * (s + 1) ^ kd) :
    RP (a := tStepIn) (b := .prod .nat tSim) (fun _ => True) (stepD ctrlFn) := by
  let tM : Ty := .prod tStepIn (.list tL)
  have hrows : Poly fun q : tM.denote => mkRows q.1.1.2 q.1.2.1 q.1.2.2.2 q.2 :=
    Poly.p_mkRows Poly.fst.fst'.snd' Poly.fst.snd'.fst' Poly.fst.snd'.snd'.snd' Poly.snd
  have hscan : RP (a := tM) (b := .nat) (fun _ => True)
      fun q => foldK drawK 0 (scanL (mkRows q.1.1.2 q.1.2.1 q.1.2.2.2 q.2)) :=
    rp_drawFold.pre (a := tM) (b := .list (.prod .nat .rat)) (Poly.p_scanL hrows)
  have hout := RP.mapC (a := tM) (b := .nat) (c := .prod .nat tSim) hscan
    (f := fun q => (q.2, (q.1.1.1.2.1,
      updAll (mkRows q.1.1.1.2 q.1.1.2.1 q.1.1.2.2.2 q.1.2) q.2)))
    (Poly.snd.prod_mk (Poly.fst.fst'.fst'.snd'.fst'.prod_mk
      (Poly.p_updAll (hrows.comp Poly.fst) Poly.snd)))
  refine (RP.bindC (a := tStepIn) (b := .list tL) (c := .prod .nat tSim) (rp_zsOf hctrl) hout
    fun _ _ _ _ => trivial).congr fun x _ => ?_
  rw [PMF.pure_bind]; rfl

end UL.Proof_clm_e_impl
