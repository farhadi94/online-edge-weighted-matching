import UL.Proof.clm_e1.SoundMk
import UL.Proof.clm_e1.SoundTermUnm
set_option autoImplicit false

/-! # The marked (E1) certificate at a larger target `γ = 3/5 + g / 10⁹`

Raising `γ` lowers the marked score by the constant `(γ - 3/5) b`.  The supporting lines of the
certificate at `3/5` therefore stay valid after their intercept is lowered by `(γ - 3/5) b`
(rounded up); only the final nonnegativity checks (`checkTSegChain`, `checkAllKnots`) have to be
repeated with the lowered intercepts. -/

namespace UL.Proof_clm_e1

/-- The target certified by the surplus `g`. -/
noncomputable def gammaOf (g : Nat) : ℝ := 3 / 5 + (g : ℝ) / 1000000000

/-! ### Marked continuation tests -/

def arcDen (opp1 : Bool) : Nat := cond opp1 3000000 20000

/-- `⌈den · g · (49 / 100) · (n / D)⌉`. -/
def surplusNat (g D n den : Nat) : Nat :=
  (den * g * 49 * n + (100 * D - 1)) / (100 * D)

def lowerLine (a : Nat) (L : Line3) : Line3 := ⟨L.A - Int.ofNat a, L.Sl, L.Su⟩

/-- Lower the four supporting lines of an edge; `t` contributes `t₀, 2t₀+t₁, t₀+2t₁, t₁`. -/
def lowerEdge (g : Nat) (opp1 : Bool) (s : EdgeSummary) : EdgeSummary :=
  ⟨s.D, s.T0, s.T1, s.q0, s.q1,
   ⟨lowerLine (surplusNat g s.D s.T0 (arcDen opp1)) s.lines.L0,
    lowerLine (surplusNat g s.D (2 * s.T0 + s.T1) (arcDen opp1)) s.lines.L1,
    lowerLine (surplusNat g s.D (s.T0 + 2 * s.T1) (arcDen opp1)) s.lines.L2,
    lowerLine (surplusNat g s.D s.T1 (arcDen opp1)) s.lines.L3⟩,
   s.l0, s.u0, s.l1, s.u1⟩

def tMixN (T0 T1 : Nat) : Fin 4 → Nat
  | 0 => T0
  | 1 => 2 * T0 + T1
  | 2 => T0 + 2 * T1
  | 3 => T1

noncomputable def tMixR (t0 t1 : ℝ) : Fin 4 → ℝ
  | 0 => t0
  | 1 => 2 * t0 + t1
  | 2 => t0 + 2 * t1
  | 3 => t1

lemma lowerEdge_get (g : Nat) (opp1 : Bool) (s : EdgeSummary) (r : Fin 4) :
    (lowerEdge g opp1 s).lines.get r =
      lowerLine (surplusNat g s.D (tMixN s.T0 s.T1 r) (arcDen opp1)) (s.lines.get r) := by
  fin_cases r <;> rfl

lemma le_ceilDiv_mul (a k : Nat) (hk : 0 < k) : a ≤ (a + (k - 1)) / k * k := by
  have h := Nat.div_add_mod (a + (k - 1)) k
  have h2 := Nat.mod_lt (a + (k - 1)) hk
  rw [Nat.mul_comm] at h
  omega

lemma surplusNat_ge (g D n den : Nat) (hD : 0 < D) :
    1000000000 * ((den : ℝ) * ((gammaOf g - 3 / 5) * (49 / 100 * ((n : ℝ) / D)))) ≤
      (surplusNat g D n den : ℝ) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hk : 0 < 100 * D := by omega
  have hN : den * g * 49 * n ≤ surplusNat g D n den * (100 * D) := le_ceilDiv_mul _ _ hk
  have hR : (den : ℝ) * g * 49 * n ≤ (surplusNat g D n den : ℝ) * (100 * D) := by
    exact_mod_cast hN
  have e : 1000000000 * ((den : ℝ) * ((gammaOf g - 3 / 5) * (49 / 100 * ((n : ℝ) / D)))) =
      ((den : ℝ) * g * 49 * n) / (100 * D) := by
    unfold gammaOf; field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  exact hR

lemma mkYG_shift (γ : ℝ) (opp1 : Bool) (t0 t1 q0 q1 : ℝ) (τ : Fin 4) (eB pos : Fin 2) (v : ℝ)
    (r : Fin 4) :
    mkYG γ opp1 t0 t1 q0 q1 τ eB pos v r =
      mkYG (3 / 5) opp1 t0 t1 q0 q1 τ eB pos v r - (γ - 3 / 5) * (49 / 100 * tMixR t0 t1 r) := by
  fin_cases r <;> simp only [mkYG, tMixR] <;> ring

lemma mkEdgeSumG_shift (γ : ℝ) (opp1 : Bool) (t0 t1 q0 q1 X u : ℝ)
    (p : Fin 4 → Fin 2 → Fin 2 → Fin 21 → ℝ) (hp : ∀ τ eB pos, IsMeshVec X u (p τ eB pos))
    (r : Fin 4) :
    mkEdgeSumG γ opp1 t0 t1 q0 q1 X p r =
      mkEdgeSumG (3 / 5) opp1 t0 t1 q0 q1 X p r -
        (arcDen opp1 : ℝ) * ((γ - 3 / 5) * (49 / 100 * tMixR t0 t1 r)) := by
  set κ := (γ - 3 / 5) * (49 / 100 * tMixR t0 t1 r) with hκ
  have hin : ∀ (o : Bool) (τ : Fin 4) (eB pos : Fin 2),
      ∑ k : Fin 21, p τ eB pos k *
        (mkYG γ o t0 t1 q0 q1 τ eB pos (UL.meshPoint k.val) r + mkC t0 t1 q0 q1 X r) =
      (∑ k : Fin 21, p τ eB pos k *
        (mkYG (3 / 5) o t0 t1 q0 q1 τ eB pos (UL.meshPoint k.val) r + mkC t0 t1 q0 q1 X r)) -
        κ := by
    intro o τ eB pos
    have h1 : κ = ∑ k : Fin 21, p τ eB pos k * κ := by
      rw [← Finset.sum_mul, (hp τ eB pos).2.1, one_mul]
    conv_rhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mkYG_shift γ o]
    ring
  cases opp1 with
  | false =>
    simp only [mkEdgeSumG, Bool.false_eq_true, ↓reduceIte, arcDen, cond_false]
    simp_rw [hin, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hw : (∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ)) = 20000 := by
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, arcW0]; norm_num
    rw [hw]; norm_num
  | true =>
    simp only [mkEdgeSumG, ↓reduceIte, arcDen, cond_true]
    simp_rw [hin, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hw : (∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, (arcW1 τ eB pos : ℝ)) = 3000000 := by
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, arcW1]; norm_num
    rw [hw]; norm_num

lemma edgeValid_lower {g : Nat} {opp1 : Bool} {s : EdgeSummary}
    (h : EdgeValidG (3 / 5) opp1 s) : EdgeValidG (gammaOf g) opp1 (lowerEdge g opp1 s) := by
  obtain ⟨hD, h01, h1D, hl0, hu0, hl1, hu1, hmain⟩ := h
  refine ⟨hD, h01, h1D, hl0, hu0, hl1, hu1, fun r => ?_⟩
  obtain ⟨hSl, hSu, hb⟩ := hmain r
  rw [lowerEdge_get]
  refine ⟨hSl, hSu, fun {l X u} hl hlX hXu p hp => ?_⟩
  have h0 := hb hl hlX hXu p hp
  have hs := surplusNat_ge g s.D (tMixN s.T0 s.T1 r) (arcDen opp1) hD
  have hmix : ((tMixN s.T0 s.T1 r : Nat) : ℝ) / s.D =
      tMixR ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D) r := by
    fin_cases r <;> simp only [tMixN, tMixR] <;> push_cast <;> ring
  rw [hmix] at hs
  have e := mkEdgeSumG_shift (gammaOf g) opp1 ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D)
    ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) X u p hp r
  change ((((s.lines.get r).A - Int.ofNat (surplusNat g s.D (tMixN s.T0 s.T1 r)
    (arcDen opp1)) : Int)) : ℝ) + ((s.lines.get r).Sl : ℝ) * (20 * l) +
    ((s.lines.get r).Su : ℝ) * (20 * u) ≤ 1000000000 * mkEdgeSumG (gammaOf g) opp1
      ((s.T0 : ℝ) / s.D) ((s.T1 : ℝ) / s.D) ((s.q0 : ℝ) / s.D) ((s.q1 : ℝ) / s.D) X p r
  rw [e, Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast]
  linarith

lemma allEdgeValid_lower {g : Nat} {opp1 : Bool} {es : List EdgeSummary}
    (h : AllEdgeValid (3 / 5) opp1 es) :
    AllEdgeValid (gammaOf g) opp1 (es.map (lowerEdge g opp1)) := by
  intro idx e he
  rw [List.getElem?_map, Option.map_eq_some_iff] at he
  obtain ⟨e0, he0, rfl⟩ := he
  exact edgeValid_lower (h idx e0 he0)

/-! ### Terminal test -/

def checkTermHi (g : Nat) (allBetas : List (List Int)) : Bool :=
  checkAllKnots (fun j => lowerLine (20000 * g) (termKnotLine j (allBetas.getD j [])))

theorem discTerminalG_of_check {g : Nat} {bs : List (List Int)}
    (hchk : checkTermHi g bs = true) : DiscTerminalG (gammaOf g) := by
  intro q hq X hX p hp
  obtain ⟨j, hj⟩ := exposureKnot_cover hq
  have hl0 : 0 ≤ UL.exposureLower q := exposureLower_nonneg hq.1
  let S0 : Fin 12 → ℝ := fun i =>
    1000000000 * ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
      ∑ k : Fin 21, p τ e k *
        (z0Val (33 / 50) e (UL.meshPoint k.val) - 3 / 5 +
          UL.paperCostTable.evalAtKnot τ e i (UL.meshPoint k.val) -
          UL.paperCostTable.a i * X)
  let S : Fin 12 → ℝ := fun i => S0 i - 20000 * (g : ℝ)
  have hq0 := knot_seg_quad
    (lineAt := fun i => lowerLine (20000 * g) (termKnotLine i (bs.getD i [])))
    (S := S) hchk j hj (fun i => by
      have h := termKnotLine_sound i (bs.getD i.val []) hl0 hX.1 hX.2 p hp
      refine ⟨h.1, h.2.1, ?_⟩
      have h2 := h.2.2
      simp only [lowerLine, S, S0, Int.ofNat_eq_natCast]
      push_cast
      linarith)
  dsimp only at hq0
  set xi := (q - UL.exposureKnot j.castSucc) /
    (UL.exposureKnot j.succ - UL.exposureKnot j.castSucc)
  have hlin : (1 - xi) * S0 j.castSucc + xi * S0 j.succ =
      1000000000 * ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
        ∑ k : Fin 21, p τ e k * termScoreG (3 / 5) τ e q X (UL.meshPoint k.val) := by
    simp only [S0, termScoreG]
    have hb : UL.paperCostTable.evalBaseline q =
        (1 - xi) * UL.paperCostTable.a j.castSucc + xi * UL.paperCostTable.a j.succ :=
      exposureInterp_eq_on_seg _ j hj.1 hj.2
    have he : ∀ τ e k, UL.paperCostTable.eval τ e q (UL.meshPoint k) =
        (1 - xi) * UL.paperCostTable.evalAtKnot τ e j.castSucc (UL.meshPoint k) +
          xi * UL.paperCostTable.evalAtKnot τ e j.succ (UL.meshPoint k) :=
      fun τ e k => exposureInterp_eq_on_seg _ j hj.1 hj.2
    simp_rw [hb, he, ← mul_assoc, mul_comm (1 - xi) 1000000000, mul_comm xi 1000000000,
      mul_assoc, ← mul_add]
    congr 1
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hshift : ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
        ∑ k : Fin 21, p τ e k * termScoreG (gammaOf g) τ e q X (UL.meshPoint k.val) =
      (∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
        ∑ k : Fin 21, p τ e k * termScoreG (3 / 5) τ e q X (UL.meshPoint k.val)) -
        20000 * ((g : ℝ) / 1000000000) := by
    have hin : ∀ τ e, ∑ k : Fin 21, p τ e k * termScoreG (gammaOf g) τ e q X (UL.meshPoint k.val) =
        (∑ k : Fin 21, p τ e k * termScoreG (3 / 5) τ e q X (UL.meshPoint k.val)) -
          (g : ℝ) / 1000000000 := by
      intro τ e
      have h1 : (g : ℝ) / 1000000000 = ∑ k : Fin 21, p τ e k * ((g : ℝ) / 1000000000) := by
        rw [← Finset.sum_mul, (hp τ e).2.1, one_mul]
      conv_rhs => rw [h1]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [termScoreG, gammaOf]
      ring
    simp_rw [hin, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hw : (∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ)) = 20000 := by
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, arcW0]; norm_num
    rw [hw]
  rw [hshift]
  have hS : (1 - xi) * S j.castSucc + xi * S j.succ =
      ((1 - xi) * S0 j.castSucc + xi * S0 j.succ) - 20000 * (g : ℝ) := by
    simp only [S]; ring
  rw [hS, hlin] at hq0
  linarith

end UL.Proof_clm_e1
