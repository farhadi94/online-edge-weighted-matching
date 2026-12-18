import UL.Proof.clm_e_impl.PlanKernel
set_option autoImplicit false

/-! The planner is a polynomial-cost kernel: the multiplicative weights grow in bit length by a
bounded amount per round. -/

namespace UL.Proof_clm_e_impl

open UL.CostModel hiding RatArrival
open UL.ClmETrajectory (SimState RatArrival ratVertexWeight simRun simStep)
open UL.Proof_clm_d_finite_lp.Race4

/-! ### Polynomially bounded quantities over an index type -/

/-- `f ≤ C (s + 1)^k` uniformly. -/
def PB {X : Type} (s f : X → ℕ) : Prop := ∃ C k, ∀ x, f x ≤ pb C k (s x)

namespace PB
variable {X : Type} {s f g : X → ℕ}

lemma self : PB s s := ⟨1, 1, fun x => le_pb _⟩
lemma const (c : ℕ) : PB s fun _ => c := ⟨c, 0, fun _ => const_le_pb _ _⟩
lemma mono (h : PB s g) (hf : ∀ x, f x ≤ g x) : PB s f := by
  obtain ⟨C, k, h⟩ := h; exact ⟨C, k, fun x => (hf x).trans (h x)⟩
lemma add (hf : PB s f) (hg : PB s g) : PB s fun x => f x + g x := by
  obtain ⟨C, k, h⟩ := hf; obtain ⟨C', k', h'⟩ := hg
  exact ⟨C + C', k + k', fun x => (Nat.add_le_add (h x) (h' x)).trans (pb_add _ _ _ _ _)⟩
lemma mul (hf : PB s f) (hg : PB s g) : PB s fun x => f x * g x := by
  obtain ⟨C, k, h⟩ := hf; obtain ⟨C', k', h'⟩ := hg
  exact ⟨C * C', k + k', fun x => (Nat.mul_le_mul (h x) (h' x)).trans (pb_mul _ _ _ _ _).le⟩
lemma comp {C k : ℕ} (hg : PB s g) (hf : ∀ x, f x ≤ pb C k (g x)) : PB s f := by
  obtain ⟨C', k', h⟩ := hg
  obtain ⟨C₂, k₂, h₂⟩ := pb_comp C' k' C k
  exact ⟨C₂, k₂, fun x => (hf x).trans ((pb_mono le_rfl le_rfl (h x)).trans (h₂ _))⟩
end PB

attribute [local irreducible] estD yLst updN dVec LN CN HN unary

section
variable {selFn : SelFn} {ctrlFn : CtrlFn} {sel : Prog ClmDAppE.selInTy (.list .rat)}
  {ctrl : Prog ClmDAppE.ctrlInTy (.list .rat)} {Cd kd : ℕ}

/-- A planner input together with reachable weights. -/
structure PlX (selFn : SelFn) (ctrlFn : CtrlFn) where
  n : ℕ
  h : CHist n
  a : RatArrival n
  B : ℕ
  W : List Unit
  t : ℕ
  Wt : Option (Fin n) → ℚ
  hv : ValidHist h
  hB : 0 < B
  hV : 0 < VQ h a
  hL : 2 ^ gradEstL n B ≤ W.length
  hT : mwSteps n B ≤ W.length
  hWt : Wt ∈ (weightsPMF selFn ctrlFn h a B t).support

namespace PlX
variable (X : PlX selFn ctrlFn)
/-- Encoded planner input. -/
noncomputable def x : tPl.denote := encPl selFn ctrlFn X.h X.a X.B X.W
/-- Size of the planner input. -/
noncomputable def s : ℕ := tPl.size X.x

lemma pos : ∀ v, 0 < X.Wt v := weights_pos selFn ctrlFn X.h X.a X.B X.t X.Wt X.hWt

lemma parts : X.n ≤ X.s ∧ Nat.size X.B ≤ X.s ∧ X.W.length ≤ X.s := by
  have e : X.s = ((tU.size (units X.n) + (Ty.list tArr).size (encH selFn ctrlFn X.h)) +
      tL.size (wsL X.a)) + ((Nat.size X.B + 1) + tU.size X.W) := rfl
  have h1 := size_units X.n; have h2 := len_tU X.W
  omega
end PlX

lemma yOf_bits (X : PlX selFn ctrlFn) (v : Option (Fin X.n)) :
    ratBits (yOf X.B X.Wt v) ≤ 4 * X.s + 10 := by
  obtain ⟨hp1, hp2⟩ := yOf_valid (n := X.n) X.hB X.pos
  have h1 : yOf X.B X.Wt v ≤ 1 := by
    rw [← hp2]; exact Finset.single_le_sum (fun v _ => hp1 v) (Finset.mem_univ v)
  have hc : ∀ N : ℕ, (X.n * X.B) ∣ N → 0 < N → Clears N (yOf X.B X.Wt v) := by
    intro N hdvd hN
    have hent : ∀ i : Fin X.n, Clears N (yOf X.B X.Wt (some i)) := by
      intro i
      refine Clears.of_dvd hdvd ⟨(Nat.floor (((X.n : ℝ) * (X.B : ℝ)) *
        mwNormalize (fun i => (X.Wt i : ℝ)) (some i)) : ℕ), ?_⟩
      have hnB : ((X.n : ℚ) * (X.B : ℚ)) ≠ 0 := by
        have h1 : (0 : ℚ) < X.n := by exact_mod_cast Fin.pos i
        have h2 : (0 : ℚ) < X.B := by exact_mod_cast X.hB
        positivity
      unfold yOf mwRoundVecQ; push_cast
      rw [← mul_div_assoc]; exact mul_div_cancel_left₀ _ hnB
    cases v with
    | some i => exact hent i
    | none =>
      have : yOf X.B X.Wt none = 1 - ∑ i, yOf X.B X.Wt (some i) := by unfold yOf mwRoundVecQ; rfl
      rw [this]
      exact (Clears.one N).sub (Clears.sum _ _ fun i _ => hent i)
  obtain ⟨h2, h3, -⟩ := X.parts
  by_cases hn : X.n = 0
  · have h4 : yOf X.B X.Wt v = 1 := by
      cases v with
      | some i => exact absurd i.isLt (by omega)
      | none =>
        have : yOf X.B X.Wt none = 1 - ∑ i, yOf X.B X.Wt (some i) := by unfold yOf mwRoundVecQ; rfl
        rw [this, Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega), sub_zero]
    have h5 : ratBits 1 = 2 := by decide
    rw [h4, h5]; omega
  · have hN : 0 < X.n * X.B := Nat.mul_pos (Nat.pos_of_ne_zero hn) X.hB
    have h4 := ratBits_le4 hN (hp1 v) (by linarith) (hc _ dvd_rfl hN)
    have h5 := log2_mul_le X.n X.B
    have h6 := log2_le_size X.n; have h7 := log2_le_size X.B
    have h8 : Nat.size X.n ≤ X.n := Nat.size_le.2 Nat.lt_two_pow_self
    omega

/-- Trial input of one round. -/
noncomputable def PlX.g (X : PlX selFn ctrlFn) : tG.denote :=
  mkTrial X.x (gL (yOf X.B X.Wt)) (selFn (X.n, gL (yOf X.B X.Wt)))

lemma trial_size (hsel : sel.Computes selFn fun s => Cd * (s + 1) ^ kd) :
    PB (PlX.s (selFn := selFn) (ctrlFn := ctrlFn)) fun X => tG.size X.g := by
  have hy : PB (PlX.s (selFn := selFn) (ctrlFn := ctrlFn)) fun X => tL.size (gL (yOf X.B X.Wt)) := by
    refine PB.mono (g := fun X => (X.s + 1) * (4 * X.s + 10 + 1) + 1)
      (((PB.self.add (PB.const 1)).mul ((((PB.const 4).mul PB.self).add (PB.const 10)).add
        (PB.const 1))).add (PB.const 1)) fun X => ?_
    have h1 := size_list_le .rat (gL (yOf X.B X.Wt)) (4 * X.s + 10) fun q hq => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hq; exact yOf_bits X v
    have h2 : (gL (yOf X.B X.Wt)).length = X.n + 1 := by simp [gL, verts_length]
    rw [h2] at h1
    exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.add_le_add_right X.parts.1 1)) 1)
  have hin : PB (PlX.s (selFn := selFn) (ctrlFn := ctrlFn))
      fun X => ClmDAppE.selInTy.size (X.n, gL (yOf X.B X.Wt)) := by
    refine PB.mono (g := fun X => (X.s + 1) + tL.size (gL (yOf X.B X.Wt)))
      ((PB.self.add (PB.const 1)).add hy) fun X => ?_
    have h1 : Nat.size X.n ≤ X.n := Nat.size_le.2 Nat.lt_two_pow_self
    have h2 := X.parts.1
    exact Nat.add_le_add_right (Nat.add_le_add_right (h1.trans h2) 1) _
  have hds : PB (PlX.s (selFn := selFn) (ctrlFn := ctrlFn))
      fun X => tL.size (selFn (X.n, gL (yOf X.B X.Wt))) :=
    hin.comp (C := Cd) (k := kd) fun X => by
      obtain ⟨_, -, -, h⟩ := hsel (X.n, gL (yOf X.B X.Wt)); exact h
  have hp : Poly fun q : (tPl.denote × List ℚ) × List ℚ => mkTrial q.1.1 q.1.2 q.2 :=
    (Poly.fst.fst'.fst'.fst'.prod_mk (Poly.fst.fst'.fst'.snd'.prod_mk (Poly.fst.snd'.prod_mk
      (poly_dVec Poly.fst.fst'.fst'.fst'.fst' Poly.snd)))).prod_mk Poly.fst.fst'.snd'
  obtain ⟨C, k, hC⟩ := Poly.size_pb (a := .prod (.prod tPl tL) tL) (b := tG) hp
  exact PB.comp (C := C) (k := k) ((PB.self.add hy).add hds) fun X =>
    hC ((X.x, gL (yOf X.B X.Wt)), selFn (X.n, gL (yOf X.B X.Wt)))

/-- Bits of one update factor. -/
lemma factor_bits (hspec : ClmDAppE.OracleSpec selFn ctrlFn)
    (hsel : sel.Computes selFn fun s => Cd * (s + 1) ^ kd)
    (hctrl : ctrl.Computes ctrlFn fun s => Cd * (s + 1) ^ kd) :
    ∃ C k, ∀ (X : PlX selFn ctrlFn),
      ∀ g ∈ (ghatPMF selFn ctrlFn X.h X.a X.B (some (yOf X.B X.Wt))).support, ∀ v,
        ratBits (facQ X.n X.B (g v)) ≤ pb C k X.s := by
  obtain ⟨p, C₁, k₁, hp⟩ := rp_estD hspec hctrl
  have hg : PB (PlX.s (selFn := selFn) (ctrlFn := ctrlFn)) fun X => pb C₁ k₁ (tG.size X.g) :=
    (trial_size hsel).comp (C := C₁) (k := k₁) fun _ => le_rfl
  have hf : Poly fun q : (ℕ × ℕ) × ℚ => facN q.1.1 q.1.2 q.2 :=
    poly_facN Poly.fst.fst' Poly.fst.snd' Poly.snd
  obtain ⟨C₂, k₂, hC₂⟩ := Poly.size_pb (a := .prod (.prod .nat .nat) .rat) (b := .rat) hf
  have htot : PB (PlX.s (selFn := selFn) (ctrlFn := ctrlFn)) fun X =>
      pb C₂ k₂ ((X.s + 1 + (X.s + 1)) + pb C₁ k₁ (tG.size X.g)) :=
    PB.comp (C := C₂) (k := k₂) (((PB.self.add (PB.const 1)).add (PB.self.add (PB.const 1))).add hg)
      fun _ => le_rfl
  obtain ⟨C, k, hC⟩ := htot
  refine ⟨C, k, fun X g hgs v => ?_⟩
  obtain ⟨-, h2⟩ := mkTrial_eq selFn ctrlFn hspec X.h X.a X.hB X.W X.pos
  have hgG : X.g = encG selFn ctrlFn X.h X.a (some (yOf X.B X.Wt)) X.B X.W := h2
  have hdom : TrDom ctrlFn selFn X.g.1 := by
    rw [hgG]; exact ⟨X.n, X.h, X.a, _, X.hv, yOf_valid X.hB X.pos, rfl⟩
  obtain ⟨hl, hb⟩ := hp X.g hdom
  have hmem : gL g ∈ (estD ctrlFn X.g).support := by
    rw [hgG, estD_law ctrlFn selFn hspec X.hv X.a (yOf_valid X.hB X.pos) X.hV X.hB X.hL,
      PMF.mem_support_map_iff]
    exact ⟨g, hgs, rfl⟩
  rw [← hl] at hmem
  obtain ⟨o, ho, ho2⟩ := (PMF.mem_support_map_iff _ _ _).1 hmem
  have hsz : tL.size (gL g) ≤ pb C₁ k₁ (tG.size X.g) := by rw [← ho2]; exact (hb o ho).2
  have h3 := size_mem_le .rat (List.mem_map_of_mem (f := g) (mem_verts v))
  have h4 : ratBits (g v) ≤ pb C₁ k₁ (tG.size X.g) := (Nat.le_succ _).trans (h3.trans hsz)
  have h5 := hC₂ ((X.n, X.B), g v)
  have h6 : Nat.size X.n ≤ X.n := Nat.size_le.2 Nat.lt_two_pow_self
  obtain ⟨h7, h8, -⟩ := X.parts
  rw [← facN_eq X.n X.hB]
  refine h5.trans ((pb_mono le_rfl le_rfl ?_).trans (hC X))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (h6.trans h7) 1)
    (Nat.add_le_add_right h8 1)) h4

/-- Weights grow additively in bit length. -/
lemma weights_bits {C k : ℕ} (hfac : ∀ (X : PlX selFn ctrlFn),
      ∀ g ∈ (ghatPMF selFn ctrlFn X.h X.a X.B (some (yOf X.B X.Wt))).support, ∀ v,
        ratBits (facQ X.n X.B (g v)) ≤ pb C k X.s)
    {n : ℕ} {h : CHist n} {a : RatArrival n} {B : ℕ} {W : List Unit} (hv : ValidHist h)
    (hB : 0 < B) (hV : 0 < VQ h a) (hL : 2 ^ gradEstL n B ≤ W.length)
    (hT : mwSteps n B ≤ W.length) : ∀ t, ∀ Wt ∈ (weightsPMF selFn ctrlFn h a B t).support, ∀ v,
      ratBits (Wt v) ≤ 2 + t * pb C k (tPl.size (encPl selFn ctrlFn h a B W))
  | 0, Wt, hWt, v => by
      simp only [weightsPMF, PMF.support_pure, Set.mem_singleton_iff] at hWt; subst hWt
      have h0 : ratBits 1 = 2 := by decide
      change ratBits 1 ≤ _
      rw [h0]; omega
  | t + 1, Wt, hWt, v => by
      simp only [weightsPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hWt
      obtain ⟨Wt0, h0, g, hg, rfl⟩ := hWt
      have ih := weights_bits hfac hv hB hV hL hT t Wt0 h0 v
      have h1 := hfac ⟨n, h, a, B, W, t, Wt0, hv, hB, hV, hL, hT, h0⟩ g hg v
      have h2 := ratBits_mul_le (Wt0 v) (facQ n B (g v))
      have h3 : updQ B Wt0 g v = Wt0 v * facQ n B (g v) := rfl
      have h4 : ratBits (facQ n B (g v)) ≤ pb C k (tPl.size (encPl selFn ctrlFn h a B W)) := h1
      rw [h3, add_mul, one_mul]; omega

end

end UL.Proof_clm_e_impl
