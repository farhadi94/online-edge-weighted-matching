import UL.Proof.clm_e2.Spec
import UL.Proof.clm_v1.H1
import UL.Proof.clm_v1.H2

set_option autoImplicit false

/-! Real-analytic soundness of the regrouped Bernstein + single-slope dual certificate
for `clm_e2` (both marked and unmarked continuation tests). -/

namespace UL.Proof_clm_e2

variable {γ : ℝ}

/-- Affine lower bound `A + Bl * l + Bu * u` (scaled by `S * arcDen`, with `l, u` in `[0, 20]`). -/
structure AffBound where
  A : ℝ
  Bl : ℝ
  Bu : ℝ

/-- Evaluate an `AffBound` at `(l, u)`. -/
def AffBound.eval (d : AffBound) (l u : ℝ) : ℝ :=
  d.A + d.Bl * l + d.Bu * u

/-- `d` is a valid monotone affine lower bound (at scale `S > 0`) on the arc-weighted
expected score `Y` plus reserve term `C(X)` over all mesh probability vectors with mean
in `[X, u]`. -/
def IsEdgeSupport (two : Bool) (opp : Fin 3)
    (Y : Fin 32 → Fin 21 → ℝ) (C : ℝ → ℝ) (S : ℝ) (d : AffBound) : Prop :=
  0 ≤ d.Bl ∧ d.Bu ≤ 0 ∧
  ∀ (X u : ℝ), 0 ≤ X → X ≤ u → u ≤ 1 →
    ∀ p : Fin 32 → Fin 21 → ℝ, (∀ a : Fin 32, IsMeshProbVec X u (p a)) →
      d.eval (20 * X) (20 * u) ≤
        S * ((∑ a : Fin 32, (arcWeight two opp a : ℝ) * ∑ j : Fin 21, p a j * Y a j) +
             (arcDen two opp : ℝ) * C X)

/-- One `(i, a, c) ∈ {0, 1}³` term of the Appendix B.1 regrouped marked score on an
exposure edge `(ts, qs)`. -/
noncomputable def markedYTripleG (γ : ℝ) (two : Bool) (ratio : ℝ) (ts qs : Fin 2 → ℝ)
    (i a c : Fin 2) (arc : Fin 32) (j : Fin 21) : ℝ :=
  let ti := ts i
  let bi := ratio * ti
  let sc := 1 - ratio * ts c
  let xi := posMass two ti (arcPos arc)
  let v := (j.val : ℝ) / 20
  let zi := gainVal ti xi j
  let τ := arcTau arc
  let e := arcBit arc
  let qpi := min (7 / 2) (qs i + ti)
  let qpa := min (7 / 2) (qs a + ts a)
  let Fi := paperCostTable.eval τ e (qs i) v
  let Gi := paperCostTable.eval τ e qpi v
  let Fa := paperCostTable.eval τ e (qs a) v
  let Ga : ℝ → ℝ := fun u => paperCostTable.eval τ e qpa u
  let Fdiffa := paperCostTable.eval τ 1 (qs a) v - paperCostTable.eval τ 0 (qs a) v
  let tilt := (33 / 10 : ℝ) * ti * (xi - (1 - ti) * (e.val : ℝ))
  (zi - γ * bi) + bi * Fa -
    sc * ((Gi - Fi) + (postVal xi ti zi 1 v Ga - Ga v)) +
    tilt * Fdiffa

/-- One `(i, a, c) ∈ {0, 1}³` term of the Appendix B.1 regrouped marked reserve term on
an exposure edge `(ts, qs)`. -/
noncomputable def markedCTriple (ratio : ℝ) (ts qs : Fin 2 → ℝ)
    (i a c : Fin 2) (X : ℝ) : ℝ :=
  let ti := ts i
  let bi := ratio * ti
  let sc := 1 - ratio * ts c
  let ai := paperCostTable.evalBaseline (qs i)
  let api := paperCostTable.evalBaseline (min (7 / 2) (qs i + ti))
  let aa := paperCostTable.evalBaseline (qs a)
  let apa := paperCostTable.evalBaseline (min (7 / 2) (qs a + ts a))
  sc * ((api - ai) * X + ti * apa * (1 - X)) - bi * aa * X

/-- Degree-3 unnormalized Bernstein coefficient `m ∈ Fin 4` of the marked score on `(ts, qs)`. -/
noncomputable def markedYMG (γ : ℝ) (two : Bool) (ratio : ℝ) (ts qs : Fin 2 → ℝ)
    (m : Fin 4) (arc : Fin 32) (j : Fin 21) : ℝ :=
  ∑ i : Fin 2, ∑ a : Fin 2, ∑ c : Fin 2,
    if i.val + a.val + c.val = m.val then markedYTripleG γ two ratio ts qs i a c arc j else 0

/-- Degree-3 unnormalized Bernstein coefficient `m ∈ Fin 4` of the marked reserve term. -/
noncomputable def markedCM (ratio : ℝ) (ts qs : Fin 2 → ℝ)
    (m : Fin 4) (X : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ a : Fin 2, ∑ c : Fin 2,
    if i.val + a.val + c.val = m.val then markedCTriple ratio ts qs i a c X else 0

/-- Endpoint `ti` unmarked score (using `s ≤ 1 - ratio * t₀` via Jensen on `P₀ F - F ≥ 0`)
at constant exposure `q`. -/
noncomputable def unmarkedYI (two : Bool) (ratio t₀ ti q : ℝ)
    (arc : Fin 32) (j : Fin 21) : ℝ :=
  let bi := ratio * ti
  let s0 := 1 - ratio * t₀
  let xi := posMass two ti (arcPos arc)
  let v := (j.val : ℝ) / 20
  let zi := gainVal ti xi j
  let τ := arcTau arc
  let e := arcBit arc
  let F : ℝ → ℝ := fun u => paperCostTable.eval τ e q u
  bi * F v - s0 * (postVal xi ti zi 0 v F - F v)

/-- Endpoint `ti` unmarked reserve term at constant exposure `q`. -/
noncomputable def unmarkedCI (ratio ti q X : ℝ) : ℝ :=
  -(ratio * ti) * paperCostTable.evalBaseline q * X

/-- Valid `t` range for mode `two`. -/
def ValidT (two : Bool) (t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ (if two then 17 / 50 else 1)

/-- All 4 corners of a trapezoid lie in the single exposure-knot interval `m : Fin 11`. -/
def InKnotInterval (m : Fin 11) (q : ℝ) : Prop :=
  exposureKnot m.castSucc ≤ q ∧ q ≤ exposureKnot m.succ

/-- Post-exposure `q + t` lies in a single knot interval `m : Fin 11` (when `m < 11`),
or is `≥ 7/2` (when `m = 11`). -/
def InPostInterval (m : Fin 12) (qt : ℝ) : Prop :=
  if hm : m.val < 11 then
    exposureKnot ⟨m.val, by omega⟩ ≤ qt ∧ qt ≤ exposureKnot ⟨m.val + 1, by omega⟩
  else
    (7 / 2 : ℝ) ≤ qt

/-- `gainVal t (posMass two t pos) j` does not switch branches of `min` between `t₀` and `t₁`. -/
def GainSameBranch (two : Bool) (t₀ t₁ : ℝ) : Prop :=
  ∀ (pos : Fin 4) (j : Fin 21),
    let x₀ := posMass two t₀ pos
    let x₁ := posMass two t₁ pos
    let jR : ℝ := j.val
    (t₀ * jR ≤ x₀ * (20 - jR) ∧ t₁ * jR ≤ x₁ * (20 - jR)) ∨
    (x₀ * (20 - jR) ≤ t₀ * jR ∧ x₁ * (20 - jR) ≤ t₁ * jR)

/-- `DiscretePointOK` (or `DiscreteOppOK`) on a trapezoid
`{(t(λ), q(λ, ξ)) | λ, ξ ∈ [0, 1]}` where `t(λ) = (1-λ) t₀ + λ t₁`,
`q_s(λ) = (1-λ) qs s 0 + λ qs s 1`, `q(λ, ξ) = (1-ξ) q_0(λ) + ξ q_1(λ)`. -/
def TrapOKG (γ : ℝ) (two mark : Bool) (ratio t₀ t₁ q00 q01 q10 q11 : ℝ) : Prop :=
  ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
    let t := (1 - lam) * t₀ + lam * t₁
    let q := (1 - xi) * ((1 - lam) * q00 + lam * q01) +
             xi * ((1 - lam) * q10 + lam * q11)
    DiscretePointOKG γ two mark ratio t q

private lemma evalAtKnot_valid (τ : Fin 4) (e : Fin 2) (j : Fin 12) :
    (0 ≤ paperCostTable.a j ∧ paperCostTable.a j ≤ 1) ∧
    (∀ v ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ paperCostTable.a j * v ∧
      paperCostTable.a j * v ≤ paperCostTable.evalAtKnot τ e j v ∧
      paperCostTable.evalAtKnot τ e j v ≤ 1) ∧
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun v => paperCostTable.evalAtKnot τ e j v) ∧
    (∀ ⦃v v' : ℝ⦄, 0 ≤ v → v ≤ v' → v' ≤ 1 →
      0 ≤ paperCostTable.evalAtKnot τ e j v' - paperCostTable.evalAtKnot τ e j v ∧
        paperCostTable.evalAtKnot τ e j v' - paperCostTable.evalAtKnot τ e j v ≤ v' - v) := by
  have ha := Proof_clm_v1.paperCostTable_a_bounds j
  refine ⟨ha, fun v hv => ?_, ?_, fun v v' hv0 hvv' hv'1 => ?_⟩
  · exact Proof_clm_v1.meshInterp_bounds_of_discrete (Proof_clm_v1.knotFn τ e j)
      (paperCostTable.a j) ha.1 (Proof_clm_v1.knotFn_low τ e j)
      (Proof_clm_v1.knotFn_up τ e j) hv.1 hv.2
  · exact Proof_clm_v1.meshInterp_convexOn_of_convex (Proof_clm_v1.knotFn τ e j)
      (Proof_clm_v1.knotFn_convex τ e j)
  · exact Proof_clm_v1.meshInterp_slopes_of_convex (Proof_clm_v1.knotFn τ e j)
      (Proof_clm_v1.knotFn_slope_nonneg τ e j) (Proof_clm_v1.knotFn_slope_le_one τ e j)
      (Proof_clm_v1.knotFn_convex τ e j) hv0 hvv' hv'1

private lemma eval_valid_at_q (τ : Fin 4) (e : Fin 2) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) maxExposure) :
    (0 ≤ paperCostTable.evalBaseline q ∧ paperCostTable.evalBaseline q ≤ 1) ∧
    (∀ v ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ paperCostTable.evalBaseline q * v ∧
      paperCostTable.evalBaseline q * v ≤ paperCostTable.eval τ e q v ∧
      paperCostTable.eval τ e q v ≤ 1) ∧
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun v => paperCostTable.eval τ e q v) ∧
    (∀ v v' : ℝ, 0 ≤ v → v ≤ v' → v' ≤ 1 →
      0 ≤ paperCostTable.eval τ e q v' - paperCostTable.eval τ e q v ∧
        paperCostTable.eval τ e q v' - paperCostTable.eval τ e q v ≤ v' - v) := by
  rcases Proof_clm_v1.exposureInterp_cases Proof_clm_v1.exposureKnot_strictMono
      Proof_clm_v1.exposureKnot_zero Proof_clm_v1.exposureKnot_last hq with
    ⟨_, hfun⟩ | ⟨_, hfun⟩ | ⟨j, t, ht0, ht1, hfun⟩
  · have hbase : paperCostTable.evalBaseline q = paperCostTable.a 0 := hfun paperCostTable.a
    have heval : ∀ v, paperCostTable.eval τ e q v = paperCostTable.evalAtKnot τ e 0 v :=
      fun v => hfun _
    simp only [hbase, heval]
    obtain ⟨ha, hb, hc, hs⟩ := evalAtKnot_valid τ e 0
    exact ⟨ha, hb, hc, fun v v' => @hs v v'⟩
  · have hbase : paperCostTable.evalBaseline q = paperCostTable.a 11 := hfun paperCostTable.a
    have heval : ∀ v, paperCostTable.eval τ e q v = paperCostTable.evalAtKnot τ e 11 v :=
      fun v => hfun _
    simp only [hbase, heval]
    obtain ⟨ha, hb, hc, hs⟩ := evalAtKnot_valid τ e 11
    exact ⟨ha, hb, hc, fun v v' => @hs v v'⟩
  · have hbase : paperCostTable.evalBaseline q =
        (1 - t) * paperCostTable.a j.castSucc + t * paperCostTable.a j.succ := hfun paperCostTable.a
    have heval : ∀ v, paperCostTable.eval τ e q v =
        (1 - t) * paperCostTable.evalAtKnot τ e j.castSucc v +
          t * paperCostTable.evalAtKnot τ e j.succ v := fun v => hfun _
    simp only [hbase, heval]
    obtain ⟨ha0, hb0, hc0, hs0⟩ := evalAtKnot_valid τ e j.castSucc
    obtain ⟨ha1, hb1, hc1, hs1⟩ := evalAtKnot_valid τ e j.succ
    obtain ⟨ha, hb, hc, hs⟩ :=
      Proof_clm_v1.qInterp_preserves_def52 ht0 ht1 ha0 ha1 hb0 hb1 hc0 hc1 hs0 hs1
    dsimp only at hb
    exact ⟨ha, hb, hc, fun v v' => @hs v v'⟩

/-- `paperCostTable` satisfies Definition 5.2 (proved from `UL.Proof.clm_v1.H1`/`H2`). -/
theorem paperCostTable_valid : paperCostTable.Valid := by
  unfold CostTable.Valid
  refine ⟨fun τ e => Proof_clm_v1.paperCostTable_F_zero τ e, fun q hq => ?_, fun τ e q hq => ?_⟩
  · exact (eval_valid_at_q 0 0 hq).1
  · exact (eval_valid_at_q τ e hq).2

private lemma maxExposure_eq : maxExposure = (7 / 2 : ℝ) := by
  norm_num [maxExposure, maxExposureQ, exposureKnotsQ]

private lemma exposureKnot_eleven : exposureKnot 11 = (7 / 2 : ℝ) := by
  rw [Proof_clm_v1.exposureKnot_last, maxExposure_eq]

private lemma exposureKnot_seven : exposureKnot 7 = (1 : ℝ) := by
  norm_num [exposureKnot, exposureKnotsQ]

private lemma knot_halfOpen_uniq {q : ℝ} {i j : Fin 11}
    (hi : exposureKnot i.castSucc ≤ q ∧ q < exposureKnot i.succ)
    (hj : exposureKnot j.castSucc ≤ q ∧ q < exposureKnot j.succ) : i = j := by
  have hmono := Proof_clm_v1.exposureKnot_strictMono
  by_contra hne
  rcases lt_or_gt_of_ne hne with hilt | hjlt
  · have hle := hmono.monotone (Fin.succ_le_castSucc_iff.mpr hilt)
    linarith
  · have hle := hmono.monotone (Fin.succ_le_castSucc_iff.mpr hjlt)
    linarith

/-- Exact affine formula for `exposureInterp` on a single closed knot interval. -/
theorem exposureInterp_eq_on_knot (m : Fin 11) (g : Fin 12 → ℝ) {q : ℝ}
    (hq : InKnotInterval m q) :
    let w := (q - exposureKnot m.castSucc) /
      (exposureKnot m.succ - exposureKnot m.castSucc)
    exposureInterp g q = (1 - w) * g m.castSucc + w * g m.succ := by
  dsimp only
  have hmono := Proof_clm_v1.exposureKnot_strictMono
  have hden : 0 < exposureKnot m.succ - exposureKnot m.castSucc :=
    sub_pos.mpr (hmono Fin.castSucc_lt_succ)
  by_cases hq0 : q ≤ exposureKnot 0
  · have hm0_le : m.castSucc ≤ (0 : Fin 12) := hmono.le_iff_le.mp (hq.1.trans hq0)
    have hm0 : m.castSucc = 0 := le_antisymm hm0_le (Fin.zero_le _)
    have hqeq : q = exposureKnot m.castSucc := le_antisymm (by rwa [hm0]) hq.1
    simp [exposureInterp, hqeq, hm0]
  · by_cases hq11 : exposureKnot 11 ≤ q
    · have hm11_le : (11 : Fin 12) ≤ m.succ := hmono.le_iff_le.mp (hq11.trans hq.2)
      have hm11 : m.succ = 11 := by
        ext
        have h1 : 11 ≤ m.succ.val := hm11_le
        have h2 := m.succ.isLt
        change m.succ.val = 11
        omega
      have hqeq : q = exposureKnot m.succ := le_antisymm hq.2 (by rwa [hm11])
      simp only [exposureInterp, hq0, ↓reduceIte, hq11]
      rw [hqeq, div_self hden.ne', hm11]
      ring
    · simp only [exposureInterp, hq0, ↓reduceIte, hq11]
      by_cases hqlt : q < exposureKnot m.succ
      · rw [Finset.sum_eq_single m]
        · simp only [hq.1, hqlt, and_self, ↓reduceIte]
        · intro i _ hine
          have hcond : ¬ (exposureKnot i.castSucc ≤ q ∧ q < exposureKnot i.succ) :=
            fun hc => hine (knot_halfOpen_uniq hc ⟨hq.1, hqlt⟩)
          simp [hcond]
        · intro habs
          exact absurd (Finset.mem_univ m) habs
      · have hqeq : q = exposureKnot m.succ := le_antisymm hq.2 (not_lt.mp hqlt)
        have hq11_lt : q < exposureKnot 11 := lt_of_not_ge hq11
        have hms_lt : m.succ < (11 : Fin 12) := hmono.lt_iff_lt.mp (by rwa [← hqeq])
        have hm1_lt : m.val + 1 < 11 := hms_lt
        let m' : Fin 11 := ⟨m.val + 1, hm1_lt⟩
        have hm'_cast : m'.castSucc = m.succ := Fin.ext rfl
        have hm'_le : exposureKnot m'.castSucc ≤ q := by rw [hm'_cast, hqeq]
        have hm'_lt : q < exposureKnot m'.succ := by
          rw [hqeq, ← hm'_cast]
          exact hmono Fin.castSucc_lt_succ
        rw [Finset.sum_eq_single m']
        · simp only [hm'_le, hm'_lt, and_self, ↓reduceIte]
          rw [hqeq, div_self hden.ne', hm'_cast, sub_self, zero_div]
          ring
        · intro i _ hine
          have hcond : ¬ (exposureKnot i.castSucc ≤ q ∧ q < exposureKnot i.succ) :=
            fun hc => hine (knot_halfOpen_uniq hc ⟨hm'_le, hm'_lt⟩)
          simp [hcond]
        · intro habs
          exact absurd (Finset.mem_univ m') habs

/-- `exposureInterp` at `q = 7/2` equals `g 11`. -/
theorem exposureInterp_at_cap (g : Fin 12 → ℝ) {q : ℝ} (hq : (7 / 2 : ℝ) ≤ q) :
    exposureInterp g q = g 11 := by
  have h0 : ¬ q ≤ exposureKnot 0 := by
    rw [Proof_clm_v1.exposureKnot_zero]
    linarith
  have h11 : exposureKnot 11 ≤ q := by
    rw [exposureKnot_eleven]
    exact hq
  simp [exposureInterp, h0, h11]

/-- Single-slope dual supporting-line lemma (replaces convex-hull construction). -/
theorem isEdgeSupport_of_single_slope
    (two : Bool) (opp : Fin 3)
    (Y : Fin 32 → Fin 21 → ℝ) (C : ℝ → ℝ) (S : ℝ)
    (hC_aff : ∀ X : ℝ, C X = (1 - X) * C 0 + X * C 1)
    (c bp bn : Fin 32 → ℝ) (c0 c1 : ℝ)
    (hbp : ∀ a, 0 ≤ bp a) (hbn : ∀ a, 0 ≤ bn a)
    (hY : ∀ a : Fin 32, arcWeight two opp a ≠ 0 →
      ∀ j : Fin 21, c a + (bp a - bn a) * (j.val : ℝ) ≤ S * Y a j)
    (hc0 : c0 ≤ S * C 0) (hc1 : c0 + 20 * c1 ≤ S * C 1) :
    let den : ℝ := arcDen two opp
    let A : ℝ := (∑ a : Fin 32, (arcWeight two opp a : ℝ) * c a) + den * c0
    let BX : ℝ := (∑ a : Fin 32, (arcWeight two opp a : ℝ) * bp a) + den * c1
    let BN : ℝ := ∑ a : Fin 32, (arcWeight two opp a : ℝ) * bn a
    IsEdgeSupport two opp Y C S ⟨A, max BX 0, min BX 0 - BN⟩ := by
  intro den A BX BN
  have hBN : 0 ≤ BN := Finset.sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _) (hbn a)
  refine ⟨le_max_right _ _, sub_nonpos.mpr ((min_le_right _ _).trans hBN), ?_⟩
  intro X u hX0 hXu hu1 p hp
  have hX1 : X ≤ 1 := hXu.trans hu1
  have harc : ∀ a : Fin 32,
      (arcWeight two opp a : ℝ) * (c a + bp a * (20 * X) - bn a * (20 * u)) ≤
        S * ((arcWeight two opp a : ℝ) * ∑ j : Fin 21, p a j * Y a j) := by
    intro a
    by_cases hw : arcWeight two opp a = 0
    · simp [hw]
    · obtain ⟨hp0, hpsum, hplo, hphi⟩ := hp a
      have hmean : ∑ j : Fin 21, p a j * (j.val : ℝ) =
          20 * ∑ j : Fin 21, p a j * ((j.val : ℝ) / 20) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hmlo : 20 * X ≤ ∑ j : Fin 21, p a j * (j.val : ℝ) := by linarith
      have hmhi : ∑ j : Fin 21, p a j * (j.val : ℝ) ≤ 20 * u := by linarith
      have hinner : c a + bp a * (20 * X) - bn a * (20 * u) ≤
          S * ∑ j : Fin 21, p a j * Y a j := by
        calc c a + bp a * (20 * X) - bn a * (20 * u)
            ≤ c a + bp a * (∑ j : Fin 21, p a j * (j.val : ℝ)) -
                bn a * (∑ j : Fin 21, p a j * (j.val : ℝ)) := by
              nlinarith [hbp a, hbn a]
          _ = c a * (∑ j : Fin 21, p a j) +
                (bp a - bn a) * (∑ j : Fin 21, p a j * (j.val : ℝ)) := by
              rw [hpsum]; ring
          _ = ∑ j : Fin 21, p a j * (c a + (bp a - bn a) * (j.val : ℝ)) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ j : Fin 21, p a j * (S * Y a j) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hY a hw j) (hp0 j)
          _ = S * ∑ j : Fin 21, p a j * Y a j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
      have hmul := mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg (arcWeight two opp a))
      linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 32))) fun a _ => harc a
  have hsum_lhs :
      (∑ a : Fin 32, (arcWeight two opp a : ℝ) * (c a + bp a * (20 * X) - bn a * (20 * u))) =
        (∑ a : Fin 32, (arcWeight two opp a : ℝ) * c a) +
        (∑ a : Fin 32, (arcWeight two opp a : ℝ) * bp a) * (20 * X) -
        BN * (20 * u) := by
    simp only [BN, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hsum_rhs :
      (∑ a : Fin 32, S * ((arcWeight two opp a : ℝ) * ∑ j : Fin 21, p a j * Y a j)) =
        S * ∑ a : Fin 32, (arcWeight two opp a : ℝ) * ∑ j : Fin 21, p a j * Y a j := by
    rw [Finset.mul_sum]
  rw [hsum_lhs, hsum_rhs] at hsum
  have hC : c0 + c1 * (20 * X) ≤ S * C X := by
    rw [hC_aff X]
    nlinarith
  have hden0 : 0 ≤ den := Nat.cast_nonneg _
  have hCden : den * (c0 + c1 * (20 * X)) ≤ S * (den * C X) := by
    have := mul_le_mul_of_nonneg_left hC hden0
    linarith
  have hBX : max BX 0 * (20 * X) + min BX 0 * (20 * u) ≤ BX * (20 * X) := by
    rcases le_total 0 BX with hpos | hneg
    · rw [max_eq_left hpos, min_eq_right hpos]; ring_nf; exact le_rfl
    · rw [max_eq_right hneg, min_eq_left hneg]; nlinarith
  simp only [AffBound.eval]
  have hA_eq : A + max BX 0 * (20 * X) + (min BX 0 - BN) * (20 * u) ≤
      A + BX * (20 * X) - BN * (20 * u) := by linarith
  have hcomb : A + BX * (20 * X) - BN * (20 * u) =
      ((∑ a : Fin 32, (arcWeight two opp a : ℝ) * c a) +
        (∑ a : Fin 32, (arcWeight two opp a : ℝ) * bp a) * (20 * X) -
        BN * (20 * u)) + den * (c0 + c1 * (20 * X)) := by
    simp only [A, BX]; ring
  linarith

/-- `markedCM` is affine in `X`. -/
theorem markedCM_affine (ratio : ℝ) (ts qs : Fin 2 → ℝ) (m : Fin 4) (X : ℝ) :
    markedCM ratio ts qs m X =
      (1 - X) * markedCM ratio ts qs m 0 + X * markedCM ratio ts qs m 1 := by
  simp only [markedCM, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · simp only [markedCTriple]; ring
  · ring

/-- `unmarkedCI` is affine in `X`. -/
theorem unmarkedCI_affine (ratio ti q X : ℝ) :
    unmarkedCI ratio ti q X =
      (1 - X) * unmarkedCI ratio ti q 0 + X * unmarkedCI ratio ti q 1 := by
  simp only [unmarkedCI]
  ring

private lemma expHornerAux_le (K qn qd : Nat) (k : Nat) :
    ∀ acc : Nat, K ≤ acc →
      let q : ℝ := (qn : ℝ) / (qd : ℝ)
      K ≤ expHornerAux K qn qd k acc ∧
        (expHornerAux K qn qd k acc : ℝ) ≤
          (K : ℝ) * (∑ i ∈ Finset.range k, q ^ i / (Nat.factorial i : ℝ)) +
            (acc : ℝ) * q ^ k / (Nat.factorial k : ℝ) := by
  induction k with
  | zero =>
    intro acc hacc
    refine ⟨hacc, ?_⟩
    simp [expHornerAux]
  | succ k ih =>
    intro acc _
    dsimp only
    set q : ℝ := (qn : ℝ) / (qd : ℝ)
    set acc' : Nat := K + acc * qn / ((k + 1) * qd)
    have hstep : expHornerAux K qn qd (k + 1) acc = expHornerAux K qn qd k acc' := rfl
    rw [hstep]
    have hK' : K ≤ acc' := Nat.le_add_right K _
    obtain ⟨hlo, hhi⟩ := ih acc' hK'
    refine ⟨hlo, ?_⟩
    have hdiv : ((acc * qn / ((k + 1) * qd) : Nat) : ℝ) ≤
        (acc : ℝ) * q / ((k + 1 : Nat) : ℝ) := by
      calc ((acc * qn / ((k + 1) * qd) : Nat) : ℝ)
          ≤ ((acc * qn : Nat) : ℝ) / (((k + 1) * qd : Nat) : ℝ) := Nat.cast_div_le
        _ = (acc : ℝ) * q / ((k + 1 : Nat) : ℝ) := by
            simp only [q, Nat.cast_mul]; ring
    have hacc' : (acc' : ℝ) ≤ (K : ℝ) + (acc : ℝ) * q / ((k + 1 : Nat) : ℝ) := by
      rw [show (acc' : ℝ) = (K : ℝ) + ((acc * qn / ((k + 1) * qd) : Nat) : ℝ) from
        Nat.cast_add _ _]
      exact add_le_add le_rfl hdiv
    have hq0 : 0 ≤ q := by positivity
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by
      exact_mod_cast Nat.factorial_pos k
    have hterm : (acc' : ℝ) * q ^ k / (Nat.factorial k : ℝ) ≤
        ((K : ℝ) + (acc : ℝ) * q / ((k + 1 : Nat) : ℝ)) * q ^ k / (Nat.factorial k : ℝ) := by
      apply div_le_div_of_nonneg_right _ hfac_pos.le
      exact mul_le_mul_of_nonneg_right hacc' (pow_nonneg hq0 k)
    have halg : ((K : ℝ) + (acc : ℝ) * q / ((k + 1 : Nat) : ℝ)) * q ^ k / (Nat.factorial k : ℝ) =
        (K : ℝ) * (q ^ k / (Nat.factorial k : ℝ)) +
          (acc : ℝ) * q ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-- Integer Horner-Taylor lower bound for `20 * (1 - exp (-qn / qd))`. -/
theorem expHornerAux_bound (K qn qd n C : Nat) (hK : 0 < K) (hqd : 0 < qd) (hC : 0 < C) :
    let v := expHornerAux K qn qd n K
    ((20 * C * (v - K) / v : Nat) : ℝ) / (C : ℝ) ≤
      20 * (1 - Real.exp (-((qn : ℝ) / (qd : ℝ)))) := by
  intro v
  set q : ℝ := (qn : ℝ) / (qd : ℝ)
  have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have _ := hqd
  obtain ⟨hKv, hv_le⟩ := expHornerAux_le K qn qd n K le_rfl
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast lt_of_lt_of_le hK hKv
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hv_sum : (v : ℝ) ≤
      (K : ℝ) * ∑ i ∈ Finset.range (n + 1), q ^ i / (Nat.factorial i : ℝ) := by
    rw [Finset.sum_range_succ, mul_add]
    have : (K : ℝ) * (q ^ n / (Nat.factorial n : ℝ)) =
        (K : ℝ) * q ^ n / (Nat.factorial n : ℝ) := by ring
    linarith
  have hv_exp : (v : ℝ) ≤ (K : ℝ) * Real.exp q :=
    hv_sum.trans (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hq0 (n + 1))
      (Nat.cast_nonneg K))
  have hfloor : ((20 * C * (v - K) / v : Nat) : ℝ) / (C : ℝ) ≤
      20 * (1 - (K : ℝ) / (v : ℝ)) := by
    calc ((20 * C * (v - K) / v : Nat) : ℝ) / (C : ℝ)
        ≤ (((20 * C * (v - K) : Nat) : ℝ) / (v : ℝ)) / (C : ℝ) :=
          div_le_div_of_nonneg_right Nat.cast_div_le hC_pos.le
      _ = 20 * (1 - (K : ℝ) / (v : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hKv]
          push_cast
          field_simp [hv_pos.ne', hC_pos.ne']
          rfl
  have hexp_le : Real.exp (-q) ≤ (K : ℝ) / (v : ℝ) := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos q) hv_pos]
    linarith
  linarith

/-! ### Private helpers for cell soundness -/

private lemma inKnotInterval_Icc {m : Fin 11} {q : ℝ} (hq : InKnotInterval m q) :
    0 ≤ q ∧ q ≤ 7 / 2 := by
  have hmono := Proof_clm_v1.exposureKnot_strictMono.monotone
  have h0 : exposureKnot 0 ≤ exposureKnot m.castSucc := hmono (Fin.zero_le _)
  have h11 : exposureKnot m.succ ≤ exposureKnot 11 := hmono (by
    change m.succ.val ≤ 11; have := m.succ.isLt; omega)
  rw [Proof_clm_v1.exposureKnot_zero] at h0
  rw [exposureKnot_eleven] at h11
  exact ⟨h0.trans hq.1, hq.2.trans h11⟩

private lemma inKnotInterval_convex {m : Fin 11} {q0 q1 α : ℝ}
    (h0 : InKnotInterval m q0) (h1 : InKnotInterval m q1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    InKnotInterval m ((1 - α) * q0 + α * q1) :=
  ⟨by nlinarith [h0.1, h1.1], by nlinarith [h0.2, h1.2]⟩

private lemma exposureInterp_affine_on_knot {m : Fin 11} (g : Fin 12 → ℝ) {q0 q1 α : ℝ}
    (h0 : InKnotInterval m q0) (h1 : InKnotInterval m q1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    exposureInterp g ((1 - α) * q0 + α * q1) =
      (1 - α) * exposureInterp g q0 + α * exposureInterp g q1 := by
  have h := inKnotInterval_convex h0 h1 hα0 hα1
  rw [exposureInterp_eq_on_knot m g h, exposureInterp_eq_on_knot m g h0,
    exposureInterp_eq_on_knot m g h1]
  ring

private lemma inPostInterval_convex {m : Fin 12} {x0 x1 α : ℝ}
    (h0 : InPostInterval m x0) (h1 : InPostInterval m x1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    InPostInterval m ((1 - α) * x0 + α * x1) := by
  unfold InPostInterval at h0 h1 ⊢
  split_ifs at h0 h1 ⊢ with hm
  · exact ⟨by nlinarith [h0.1, h1.1], by nlinarith [h0.2, h1.2]⟩
  · nlinarith

private lemma exposureInterp_min_affine_on_post {m : Fin 12} (g : Fin 12 → ℝ) {x0 x1 α : ℝ}
    (h0 : InPostInterval m x0) (h1 : InPostInterval m x1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    exposureInterp g (min (7 / 2) ((1 - α) * x0 + α * x1)) =
      (1 - α) * exposureInterp g (min (7 / 2) x0) +
        α * exposureInterp g (min (7 / 2) x1) := by
  have hx := inPostInterval_convex h0 h1 hα0 hα1
  unfold InPostInterval at h0 h1 hx
  split_ifs at h0 h1 hx with hm
  · let m' : Fin 11 := ⟨m.val, hm⟩
    have h0' : InKnotInterval m' x0 := h0
    have h1' : InKnotInterval m' x1 := h1
    have hx' : InKnotInterval m' ((1 - α) * x0 + α * x1) := hx
    rw [min_eq_right (inKnotInterval_Icc hx').2,
      min_eq_right (inKnotInterval_Icc h0').2,
      min_eq_right (inKnotInterval_Icc h1').2]
    exact exposureInterp_affine_on_knot g h0' h1' hα0 hα1
  · rw [min_eq_left hx, min_eq_left h0, min_eq_left h1]
    ring

private lemma min_one_affine_on_knot {m : Fin 11} {q0 q1 α : ℝ}
    (h0 : InKnotInterval m q0) (h1 : InKnotInterval m q1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    min 1 ((1 - α) * q0 + α * q1) = (1 - α) * min 1 q0 + α * min 1 q1 := by
  have hmono := Proof_clm_v1.exposureKnot_strictMono.monotone
  have hx := inKnotInterval_convex h0 h1 hα0 hα1
  by_cases hm : m.val < 7
  · have hle : exposureKnot m.succ ≤ 1 := by
      rw [← exposureKnot_seven]
      exact hmono (by change m.val + 1 ≤ 7; omega)
    rw [min_eq_right (hx.2.trans hle), min_eq_right (h0.2.trans hle),
      min_eq_right (h1.2.trans hle)]
  · have hge : (1 : ℝ) ≤ exposureKnot m.castSucc := by
      rw [← exposureKnot_seven]
      exact hmono (by change 7 ≤ m.val; omega)
    rw [min_eq_left (hge.trans hx.1), min_eq_left (hge.trans h0.1),
      min_eq_left (hge.trans h1.1)]
    ring

private lemma one_sub_exp_neg_concave {q0 q1 α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 - α) * (1 - Real.exp (-q0)) + α * (1 - Real.exp (-q1)) ≤
      1 - Real.exp (-((1 - α) * q0 + α * q1)) := by
  have hc := convexOn_exp.2 (Set.mem_univ (-q0)) (Set.mem_univ (-q1))
    (by linarith : 0 ≤ 1 - α) hα0 (by ring)
  simp only [smul_eq_mul] at hc
  rw [show (1 - α) * -q0 + α * -q1 = -((1 - α) * q0 + α * q1) by ring] at hc
  linarith

private lemma eval_affine_on_knot {m : Fin 11} (τ : Fin 4) (e : Fin 2) (v : ℝ) {q0 q1 α : ℝ}
    (h0 : InKnotInterval m q0) (h1 : InKnotInterval m q1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    paperCostTable.eval τ e ((1 - α) * q0 + α * q1) v =
      (1 - α) * paperCostTable.eval τ e q0 v + α * paperCostTable.eval τ e q1 v :=
  exposureInterp_affine_on_knot _ h0 h1 hα0 hα1

private lemma evalBaseline_affine_on_knot {m : Fin 11} {q0 q1 α : ℝ}
    (h0 : InKnotInterval m q0) (h1 : InKnotInterval m q1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    paperCostTable.evalBaseline ((1 - α) * q0 + α * q1) =
      (1 - α) * paperCostTable.evalBaseline q0 + α * paperCostTable.evalBaseline q1 :=
  exposureInterp_affine_on_knot _ h0 h1 hα0 hα1

private lemma eval_min_affine_on_post {m : Fin 12} (τ : Fin 4) (e : Fin 2) (v : ℝ) {x0 x1 α : ℝ}
    (h0 : InPostInterval m x0) (h1 : InPostInterval m x1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    paperCostTable.eval τ e (min (7 / 2) ((1 - α) * x0 + α * x1)) v =
      (1 - α) * paperCostTable.eval τ e (min (7 / 2) x0) v +
        α * paperCostTable.eval τ e (min (7 / 2) x1) v :=
  exposureInterp_min_affine_on_post _ h0 h1 hα0 hα1

private lemma evalBaseline_min_affine_on_post {m : Fin 12} {x0 x1 α : ℝ}
    (h0 : InPostInterval m x0) (h1 : InPostInterval m x1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    paperCostTable.evalBaseline (min (7 / 2) ((1 - α) * x0 + α * x1)) =
      (1 - α) * paperCostTable.evalBaseline (min (7 / 2) x0) +
        α * paperCostTable.evalBaseline (min (7 / 2) x1) :=
  exposureInterp_min_affine_on_post _ h0 h1 hα0 hα1

private lemma conv_le {a0 a1 b0 b1 α : ℝ} (h0 : a0 ≤ b0) (h1 : a1 ≤ b1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 - α) * a0 + α * a1 ≤ (1 - α) * b0 + α * b1 :=
  add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hα1))
    (mul_le_mul_of_nonneg_left h1 hα0)

private lemma conv_nonneg {a0 a1 α : ℝ} (h0 : 0 ≤ a0) (h1 : 0 ≤ a1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 ≤ (1 - α) * a0 + α * a1 :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hα1) h0) (mul_nonneg hα0 h1)

private lemma validT_convex {two : Bool} {t0 t1 α : ℝ}
    (h0 : ValidT two t0) (h1 : ValidT two t1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ValidT two ((1 - α) * t0 + α * t1) :=
  ⟨by nlinarith [h0.1, h1.1], by nlinarith [h0.2, h1.2]⟩

private lemma posMass_affine (two : Bool) (t0 t1 α : ℝ) (pos : Fin 4) :
    posMass two ((1 - α) * t0 + α * t1) pos =
      (1 - α) * posMass two t0 pos + α * posMass two t1 pos := by
  cases two <;> fin_cases pos <;> simp [posMass] <;> ring

private lemma posMass_bounds {two : Bool} {t : ℝ} (ht : ValidT two t) (pos : Fin 4) :
    0 ≤ posMass two t pos ∧ posMass two t pos + t ≤ 1 := by
  cases two <;> fin_cases pos <;>
    simp only [ValidT, posMass, ↓reduceIte, Bool.false_eq_true] at ht ⊢ <;>
    constructor <;> linarith

private lemma rivalWidth0_nonneg {two : Bool} {t : ℝ} (ht : ValidT two t) :
    0 ≤ rivalWidth0 two t := by
  cases two <;> simp only [ValidT, rivalWidth0, ↓reduceIte, Bool.false_eq_true] at ht ⊢ <;>
    linarith

private lemma rivalWidth1_nonneg {two : Bool} {t : ℝ} (ht : ValidT two t) :
    0 ≤ rivalWidth1 two t := by
  cases two <;> simp only [ValidT, rivalWidth1, ↓reduceIte, Bool.false_eq_true] at ht ⊢ <;>
    linarith

private lemma mesh_v_bounds (j : Fin 21) : 0 ≤ (j.val : ℝ) / 20 ∧ (j.val : ℝ) / 20 ≤ 1 := by
  have hj : (j.val : ℝ) ≤ 20 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j.val]

private lemma gainVal_bounds {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (j : Fin 21) :
    t * (1 - (j.val : ℝ) / 20) ≤ gainVal t x j ∧
      gainVal t x j ≤ t ∧
      gainVal t x j ≤ (x + t) * (1 - (j.val : ℝ) / 20) := by
  obtain ⟨hv0, hv1⟩ := mesh_v_bounds j
  refine ⟨le_min (by nlinarith) (by nlinarith), min_le_left _ _, min_le_right _ _⟩

private lemma perspective_convex {G : ℝ → ℝ} (hG : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) G)
    {m0 m1 u0 u1 lam : ℝ} (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1)
    (hu0 : 0 ≤ u0 ∧ u0 ≤ m0) (hu1 : 0 ≤ u1 ∧ u1 ≤ m1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    let m := (1 - lam) * m0 + lam * m1
    let u := (1 - lam) * u0 + lam * u1
    m * G (u / m) ≤ (1 - lam) * (m0 * G (u0 / m0)) + lam * (m1 * G (u1 / m1)) := by
  intro m u
  rcases eq_or_lt_of_le hm0 with rfl | hm0p
  · have hu0z : u0 = 0 := le_antisymm hu0.2 hu0.1
    subst hu0z
    by_cases hl : lam = 0
    · simp [m, u, hl]
    · have hm_eq : m = lam * m1 := by simp [m]
      have hu_eq : u = lam * u1 := by simp [u]
      rw [hm_eq, hu_eq, mul_div_mul_left _ _ hl]
      linarith
  · rcases eq_or_lt_of_le hm1 with rfl | hm1p
    · have hu1z : u1 = 0 := le_antisymm hu1.2 hu1.1
      subst hu1z
      by_cases hl : 1 - lam = 0
      · simp [m, u, hl]
      · have hm_eq : m = (1 - lam) * m0 := by simp [m]
        have hu_eq : u = (1 - lam) * u0 := by simp [u]
        rw [hm_eq, hu_eq, mul_div_mul_left _ _ hl]
        linarith
    · have hmp : 0 < m := by
        dsimp only [m]
        rcases eq_or_lt_of_le hlam0 with rfl | hlp
        · linarith
        · have h1 : 0 ≤ (1 - lam) * m0 := mul_nonneg (sub_nonneg.mpr hlam1) hm0p.le
          have h2 : 0 < lam * m1 := mul_pos hlp hm1p
          linarith
      have hx0 : u0 / m0 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hu0.1 hm0p.le, (div_le_one hm0p).mpr hu0.2⟩
      have hx1 : u1 / m1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hu1.1 hm1p.le, (div_le_one hm1p).mpr hu1.2⟩
      let a := (1 - lam) * m0 / m
      let b := lam * m1 / m
      have ha : 0 ≤ a := div_nonneg (mul_nonneg (by linarith) hm0p.le) hmp.le
      have hb : 0 ≤ b := div_nonneg (mul_nonneg hlam0 hm1p.le) hmp.le
      have hab : a + b = 1 := by
        simp only [a, b, ← add_div]
        exact div_self hmp.ne'
      have harg : a * (u0 / m0) + b * (u1 / m1) = u / m := by
        simp only [a, b, u]
        field_simp [hmp.ne', hm0p.ne', hm1p.ne']
      have hc := hG.2 hx0 hx1 ha hb hab
      simp only [smul_eq_mul, harg] at hc
      have hmul := mul_le_mul_of_nonneg_left hc hmp.le
      have hrhs : m * (a * G (u0 / m0) + b * G (u1 / m1)) =
          (1 - lam) * (m0 * G (u0 / m0)) + lam * (m1 * G (u1 / m1)) := by
        simp only [a, b]
        field_simp [hmp.ne']
      linarith

private lemma postVal_eq_persp (x t z σ v : ℝ) (G : ℝ → ℝ) :
    postVal x t z σ v G =
      x * G ((x * v + z - t * (1 - v)) / x) +
        (1 - x) * G (((1 - x) * v + t * (1 - v) - (1 - σ) * z) / (1 - x)) := by
  unfold postVal
  dsimp only
  congr 1
  · by_cases hx : x = 0
    · simp [hx]
    · congr 2; field_simp [hx]; ring
  · by_cases hx : 1 - x = 0
    · simp [hx]
    · congr 2; field_simp [hx]; ring

private lemma postVal_num_bounds {x t z σ v : ℝ}
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hxt : x + t ≤ 1)
    (hv : 0 ≤ v ∧ v ≤ 1) (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (hz0 : t * (1 - v) ≤ z) (hzt : z ≤ t) (hz1 : z ≤ (x + t) * (1 - v)) :
    (0 ≤ x * v + z - t * (1 - v) ∧ x * v + z - t * (1 - v) ≤ x) ∧
    (0 ≤ (1 - x) * v + t * (1 - v) - (1 - σ) * z ∧
      (1 - x) * v + t * (1 - v) - (1 - σ) * z ≤ 1 - x) := by
  have hz_nn : 0 ≤ z := le_trans (mul_nonneg ht (by linarith)) hz0
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨?_, ?_⟩⟩
  · have h1 : (1 - σ) * z ≤ z := by nlinarith
    have h2 : 0 ≤ (1 - x - t) * v := mul_nonneg (by linarith) hv.1
    linarith
  · have h1 : 0 ≤ (1 - σ) * z := mul_nonneg (by linarith) hz_nn
    have h2 : t * (1 - v) ≤ (1 - x) * (1 - v) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

private lemma postVal_convex {G : ℝ → ℝ} (hG : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) G)
    {x0 t0 z0 x1 t1 z1 σ v lam : ℝ}
    (hx0 : 0 ≤ x0) (ht0 : 0 ≤ t0) (hxt0 : x0 + t0 ≤ 1)
    (hx1 : 0 ≤ x1) (ht1 : 0 ≤ t1) (hxt1 : x1 + t1 ≤ 1)
    (hv : 0 ≤ v ∧ v ≤ 1) (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (hz0 : t0 * (1 - v) ≤ z0 ∧ z0 ≤ t0 ∧ z0 ≤ (x0 + t0) * (1 - v))
    (hz1 : t1 * (1 - v) ≤ z1 ∧ z1 ≤ t1 ∧ z1 ≤ (x1 + t1) * (1 - v))
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    postVal ((1 - lam) * x0 + lam * x1) ((1 - lam) * t0 + lam * t1)
        ((1 - lam) * z0 + lam * z1) σ v G ≤
      (1 - lam) * postVal x0 t0 z0 σ v G + lam * postVal x1 t1 z1 σ v G := by
  rw [postVal_eq_persp, postVal_eq_persp, postVal_eq_persp]
  obtain ⟨hb0a, hb0b⟩ := postVal_num_bounds hx0 ht0 hxt0 hv hσ hz0.1 hz0.2.1 hz0.2.2
  obtain ⟨hb1a, hb1b⟩ := postVal_num_bounds hx1 ht1 hxt1 hv hσ hz1.1 hz1.2.1 hz1.2.2
  have hp1 := perspective_convex hG hx0 hx1 hb0a hb1a hlam0 hlam1
  have hp2 := perspective_convex hG (by linarith : 0 ≤ 1 - x0) (by linarith : 0 ≤ 1 - x1)
    hb0b hb1b hlam0 hlam1
  dsimp only at hp1 hp2
  have he1 : ((1 - lam) * x0 + lam * x1) * v + ((1 - lam) * z0 + lam * z1) -
      ((1 - lam) * t0 + lam * t1) * (1 - v) =
      (1 - lam) * (x0 * v + z0 - t0 * (1 - v)) + lam * (x1 * v + z1 - t1 * (1 - v)) := by ring
  have he2 : 1 - ((1 - lam) * x0 + lam * x1) = (1 - lam) * (1 - x0) + lam * (1 - x1) := by ring
  have he3 : (1 - ((1 - lam) * x0 + lam * x1)) * v +
      ((1 - lam) * t0 + lam * t1) * (1 - v) - (1 - σ) * ((1 - lam) * z0 + lam * z1) =
      (1 - lam) * ((1 - x0) * v + t0 * (1 - v) - (1 - σ) * z0) +
        lam * ((1 - x1) * v + t1 * (1 - v) - (1 - σ) * z1) := by ring
  rw [he1, he3, he2]
  linarith

private lemma postVal_marked_mono_z {G : ℝ → ℝ}
    (hslope : ∀ v v' : ℝ, 0 ≤ v → v ≤ v' → v' ≤ 1 → G v' - G v ≤ v' - v)
    {x t z1 z2 s v : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v ∧ v ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hz1 : t * (1 - v) ≤ z1) (hz12 : z1 ≤ z2) (hz2 : z2 ≤ (x + t) * (1 - v)) :
    z1 - s * postVal x t z1 1 v G ≤ z2 - s * postVal x t z2 1 v G := by
  have hdiff : postVal x t z2 1 v G - postVal x t z1 1 v G ≤ z2 - z1 := by
    simp only [postVal, sub_self, zero_mul, add_zero]
    rcases eq_or_lt_of_le hx with rfl | hxp
    · simp; linarith
    · set u1 := 1 - ((x + t) * (1 - v) - z1) / x
      set u2 := 1 - ((x + t) * (1 - v) - z2) / x
      have hu1 : 0 ≤ u1 := by
        simp only [u1, sub_nonneg]
        rw [div_le_one hxp]
        nlinarith
      have hu12 : u1 ≤ u2 := by
        simp only [u1, u2]
        have : ((x + t) * (1 - v) - z2) / x ≤ ((x + t) * (1 - v) - z1) / x :=
          div_le_div_of_nonneg_right (by linarith) hxp.le
        linarith
      have hu2 : u2 ≤ 1 := by
        simp only [u2]
        have : 0 ≤ ((x + t) * (1 - v) - z2) / x := div_nonneg (by linarith) hxp.le
        linarith
      have hsG := hslope u1 u2 hu1 hu12 hu2
      have hmul := mul_le_mul_of_nonneg_left hsG hxp.le
      have hdu : x * (u2 - u1) = z2 - z1 := by
        simp only [u1, u2]
        field_simp [hxp.ne']
        ring
      linarith
  nlinarith

private lemma postVal_zero_jensen {F : ℝ → ℝ} (hF : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) F)
    {x t z v : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hxt : x + t ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hz : t * (1 - v) ≤ z ∧ z ≤ t ∧ z ≤ (x + t) * (1 - v)) :
    F v ≤ postVal x t z 0 v F := by
  rw [postVal_eq_persp]
  obtain ⟨hb1, hb0⟩ := postVal_num_bounds hx ht hxt hv (by norm_num : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1)
    hz.1 hz.2.1 hz.2.2
  set u1 := x * v + z - t * (1 - v)
  set u0 := (1 - x) * v + t * (1 - v) - (1 - 0) * z
  have husum : u1 + u0 = v := by simp only [u1, u0]; ring
  rcases eq_or_lt_of_le hx with rfl | hxp
  · have hu1z : u1 = 0 := le_antisymm hb1.2 hb1.1
    have hu0v : u0 = v := by linarith
    simp [hu0v]
  · rcases eq_or_lt_of_le (by linarith : 0 ≤ 1 - x) with hx1 | hx1p
    · have hu0z : u0 = 0 := le_antisymm (by linarith [hb0.2]) hb0.1
      have hu1v : u1 = v := by linarith
      have hxe : x = 1 := by linarith
      simp [hxe, hu1v]
    · have h1 : u1 / x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hb1.1 hxp.le, (div_le_one hxp).mpr hb1.2⟩
      have h0 : u0 / (1 - x) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hb0.1 hx1p.le, (div_le_one hx1p).mpr hb0.2⟩
      have hc := hF.2 h1 h0 hxp.le hx1p.le (by ring)
      simp only [smul_eq_mul] at hc
      have harg : x * (u1 / x) + (1 - x) * (u0 / (1 - x)) = v := by
        rw [mul_div_cancel₀ _ hxp.ne', mul_div_cancel₀ _ hx1p.ne', husum]
      rwa [harg] at hc

private lemma postVal_affine_fn (x t z σ v α : ℝ) (G G0 G1 : ℝ → ℝ)
    (hG : ∀ u, G u = (1 - α) * G0 u + α * G1 u) :
    postVal x t z σ v G = (1 - α) * postVal x t z σ v G0 + α * postVal x t z σ v G1 := by
  simp only [postVal, hG]
  ring

private lemma affBound_eval_mono {d : AffBound} (hBl : 0 ≤ d.Bl) (hBu : d.Bu ≤ 0)
    {l1 l2 u1 u2 : ℝ} (hl : l1 ≤ l2) (hu : u2 ≤ u1) :
    d.eval l1 u1 ≤ d.eval l2 u2 := by
  simp only [AffBound.eval]
  nlinarith

private lemma affBound_eval_affine (d : AffBound) (α l0 l1 u0 u1 : ℝ) :
    d.eval ((1 - α) * l0 + α * l1) ((1 - α) * u0 + α * u1) =
      (1 - α) * d.eval l0 u0 + α * d.eval l1 u1 := by
  simp only [AffBound.eval]
  ring

private lemma bern3_collect (lam : ℝ) (f : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    (∑ m : Fin 4, lam ^ m.val * (1 - lam) ^ (3 - m.val) *
      ∑ i : Fin 2, ∑ a : Fin 2, ∑ c : Fin 2,
        if i.val + a.val + c.val = m.val then f i a c else 0) =
    ∑ i : Fin 2, ∑ a : Fin 2, ∑ c : Fin 2,
      (if i = 0 then 1 - lam else lam) *
      (if a = 0 then 1 - lam else lam) *
      (if c = 0 then 1 - lam else lam) * f i a c := by
  simp [Fin.sum_univ_four, Fin.sum_univ_two]
  ring

private lemma triple_expand_Y (γ lam : ℝ)
    (z b s F G Fdiff tilt : Fin 2 → ℝ) (P : Fin 2 → Fin 2 → ℝ) :
    (∑ i : Fin 2, ∑ a : Fin 2, ∑ c : Fin 2,
      (if i = 0 then 1 - lam else lam) *
      (if a = 0 then 1 - lam else lam) *
      (if c = 0 then 1 - lam else lam) *
      ((z i - γ * b i) + b i * F a -
        s c * ((G i - F i) + (P i a - G a)) + tilt i * Fdiff a)) =
    (((1 - lam) * z 0 + lam * z 1) - γ * ((1 - lam) * b 0 + lam * b 1)) +
      (((1 - lam) * b 0 + lam * b 1) + ((1 - lam) * s 0 + lam * s 1)) *
        ((1 - lam) * F 0 + lam * F 1) -
      ((1 - lam) * s 0 + lam * s 1) *
        ((1 - lam) * ((1 - lam) * P 0 0 + lam * P 0 1) +
          lam * ((1 - lam) * P 1 0 + lam * P 1 1)) +
      ((1 - lam) * tilt 0 + lam * tilt 1) * ((1 - lam) * Fdiff 0 + lam * Fdiff 1) := by
  simp only [Fin.sum_univ_two, ↓reduceIte, one_ne_zero]
  ring

private lemma triple_expand_C (lam X : ℝ) (t b s a ap : Fin 2 → ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ c : Fin 2,
      (if i = 0 then 1 - lam else lam) *
      (if j = 0 then 1 - lam else lam) *
      (if c = 0 then 1 - lam else lam) *
      (s c * ((ap i - a i) * X + t i * ap j * (1 - X)) - b i * a j * X)) =
    ((1 - lam) * s 0 + lam * s 1) * ((1 - lam) * ap 0 + lam * ap 1) *
        (X + ((1 - lam) * t 0 + lam * t 1) * (1 - X)) -
      (((1 - lam) * b 0 + lam * b 1) + ((1 - lam) * s 0 + lam * s 1)) *
        ((1 - lam) * a 0 + lam * a 1) * X := by
  simp only [Fin.sum_univ_two, ↓reduceIte, one_ne_zero]
  ring

private lemma bern_collect_42 (lam xi : ℝ) (f : Fin 2 → Fin 2 → Fin 4 → Fin 2 → ℝ) :
    (∑ s : Fin 2, ∑ m : Fin 4,
      (xi ^ s.val * (1 - xi) ^ (1 - s.val)) * (lam ^ m.val * (1 - lam) ^ (3 - m.val)) *
        ∑ r : Fin 2, ∑ e : Fin 2,
          (xi ^ r.val * (1 - xi) ^ (1 - r.val)) * (lam ^ e.val * (1 - lam) ^ (1 - e.val)) *
            f s r m e) =
    ∑ kp : Fin 5, ∑ jp : Fin 3,
      (lam ^ kp.val * (1 - lam) ^ (4 - kp.val)) * (xi ^ jp.val * (1 - xi) ^ (2 - jp.val)) *
        ∑ s : Fin 2, ∑ r : Fin 2, ∑ m : Fin 4, ∑ e : Fin 2,
          if m.val + e.val = kp.val ∧ s.val + r.val = jp.val then f s r m e else 0 := by
  let g : Fin 5 × Fin 3 → (Fin 2 × Fin 2) × (Fin 4 × Fin 2) → ℝ := fun p q =>
    if q.2.1.val + q.2.2.val = p.1.val ∧ q.1.1.val + q.1.2.val = p.2.val then
      (lam ^ p.1.val * (1 - lam) ^ (4 - p.1.val)) *
        (xi ^ p.2.val * (1 - xi) ^ (2 - p.2.val)) *
        f q.1.1 q.1.2 q.2.1 q.2.2
    else 0
  have hrhs :
      (∑ kp : Fin 5, ∑ jp : Fin 3,
        (lam ^ kp.val * (1 - lam) ^ (4 - kp.val)) * (xi ^ jp.val * (1 - xi) ^ (2 - jp.val)) *
          ∑ s : Fin 2, ∑ r : Fin 2, ∑ m : Fin 4, ∑ e : Fin 2,
            if m.val + e.val = kp.val ∧ s.val + r.val = jp.val then f s r m e else 0) =
      ∑ p : Fin 5 × Fin 3, ∑ q : (Fin 2 × Fin 2) × (Fin 4 × Fin 2), g p q := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero, g]
  rw [hrhs]
  conv_rhs => rw [Finset.sum_comm]
  have hcollapse : ∀ q : (Fin 2 × Fin 2) × (Fin 4 × Fin 2),
      (∑ p : Fin 5 × Fin 3, g p q) =
        (xi ^ q.1.1.val * (1 - xi) ^ (1 - q.1.1.val)) *
          (lam ^ q.2.1.val * (1 - lam) ^ (3 - q.2.1.val)) *
          ((xi ^ q.1.2.val * (1 - xi) ^ (1 - q.1.2.val)) *
            (lam ^ q.2.2.val * (1 - lam) ^ (1 - q.2.2.val)) *
            f q.1.1 q.1.2 q.2.1 q.2.2) := by
    rintro ⟨⟨s, r⟩, ⟨m, e⟩⟩
    let p0 : Fin 5 × Fin 3 := (⟨m.val + e.val, by omega⟩, ⟨s.val + r.val, by omega⟩)
    rw [Finset.sum_eq_single p0]
    · simp only [g, p0, and_self, ↓reduceIte]
      have h4 : 4 - (m.val + e.val) = (3 - m.val) + (1 - e.val) := by omega
      have h2 : 2 - (s.val + r.val) = (1 - s.val) + (1 - r.val) := by omega
      rw [h4, h2, pow_add, pow_add, pow_add, pow_add]
      ring
    · rintro ⟨kp, jp⟩ _ hne
      simp only [g]
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply hne
      exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
    · intro habs
      exact absurd (Finset.mem_univ p0) habs
  simp_rw [hcollapse]
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Finset.sum_comm

private lemma bern_collect_2 (xi : ℝ) (f : Fin 2 → Fin 2 → ℝ) :
    (∑ s : Fin 2, xi ^ s.val * (1 - xi) ^ (1 - s.val) *
      ∑ r : Fin 2, xi ^ r.val * (1 - xi) ^ (1 - r.val) * f s r) =
    ∑ jp : Fin 3, xi ^ jp.val * (1 - xi) ^ (2 - jp.val) *
      ∑ s : Fin 2, ∑ r : Fin 2,
        if s.val + r.val = jp.val then f s r else 0 := by
  simp [Fin.sum_univ_three, Fin.sum_univ_two]
  ring

private lemma discrete_ineq_of_scaled (two : Bool) (opp : Fin 3) {S R : ℝ} (hS : 0 < S)
    (T : Fin 32 → ℝ)
    (h : 0 ≤ S * ((∑ a : Fin 32, (arcWeight two opp a : ℝ) * T a) + (arcDen two opp : ℝ) * R)) :
    0 ≤ (∑ a : Fin 32, ((arcWeight two opp a : ℝ) / (arcDen two opp : ℝ)) * T a) + R := by
  have hden : (0 : ℝ) < (arcDen two opp : ℝ) := by exact_mod_cast arcDen_pos two opp
  have h1 : 0 ≤ (∑ a : Fin 32, (arcWeight two opp a : ℝ) * T a) + (arcDen two opp : ℝ) * R :=
    nonneg_of_mul_nonneg_right h hS
  have heq : (∑ a : Fin 32, ((arcWeight two opp a : ℝ) / (arcDen two opp : ℝ)) * T a) + R =
      ((∑ a : Fin 32, (arcWeight two opp a : ℝ) * T a) + (arcDen two opp : ℝ) * R) /
        (arcDen two opp : ℝ) := by
    rw [add_div, Finset.sum_div, mul_div_cancel_left₀ _ hden.ne']
    congr 1
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [heq]
  exact div_nonneg h1 hden.le

private lemma edge_sum_affine (two : Bool) (opp : Fin 3) (p : Fin 32 → Fin 21 → ℝ)
    (α : ℝ) (Y Y0 Y1 : Fin 32 → Fin 21 → ℝ) (C C0 C1 : ℝ)
    (hY : ∀ a j, Y a j = (1 - α) * Y0 a j + α * Y1 a j)
    (hC : C = (1 - α) * C0 + α * C1) :
    (∑ a : Fin 32, (arcWeight two opp a : ℝ) * ∑ j : Fin 21, p a j * Y a j) +
      (arcDen two opp : ℝ) * C =
    (1 - α) * ((∑ a : Fin 32, (arcWeight two opp a : ℝ) * ∑ j : Fin 21, p a j * Y0 a j) +
      (arcDen two opp : ℝ) * C0) +
    α * ((∑ a : Fin 32, (arcWeight two opp a : ℝ) * ∑ j : Fin 21, p a j * Y1 a j) +
      (arcDen two opp : ℝ) * C1) := by
  have hsum : (∑ a : Fin 32, (arcWeight two opp a : ℝ) * ∑ j : Fin 21, p a j * Y a j) =
      (1 - α) * (∑ a : Fin 32, (arcWeight two opp a : ℝ) * ∑ j : Fin 21, p a j * Y0 a j) +
      α * (∑ a : Fin 32, (arcWeight two opp a : ℝ) * ∑ j : Fin 21, p a j * Y1 a j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hY, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, hC]
  ring

private lemma markedYTriple_affine_xi (two : Bool) (ratio : ℝ) (ts : Fin 2 → ℝ)
    (qs : Fin 2 → Fin 2 → ℝ) {m0 : Fin 11} {m1 : Fin 12}
    (hm0 : ∀ s e : Fin 2, InKnotInterval m0 (qs s e))
    (hm1 : ∀ s e : Fin 2, InPostInterval m1 (qs s e + ts e))
    {xi : ℝ} (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (i a c : Fin 2) (arc : Fin 32) (j : Fin 21) :
    markedYTripleG γ two ratio ts (fun e => (1 - xi) * qs 0 e + xi * qs 1 e) i a c arc j =
      (1 - xi) * markedYTripleG γ two ratio ts (qs 0) i a c arc j +
        xi * markedYTripleG γ two ratio ts (qs 1) i a c arc j := by
  have hqt : ∀ k : Fin 2, ((1 - xi) * qs 0 k + xi * qs 1 k) + ts k =
      (1 - xi) * (qs 0 k + ts k) + xi * (qs 1 k + ts k) := fun k => by ring
  have hFi := eval_affine_on_knot (arcTau arc) (arcBit arc) ((j.val : ℝ) / 20)
    (hm0 0 i) (hm0 1 i) hxi0 hxi1
  have hFa := eval_affine_on_knot (arcTau arc) (arcBit arc) ((j.val : ℝ) / 20)
    (hm0 0 a) (hm0 1 a) hxi0 hxi1
  have hF1a := eval_affine_on_knot (arcTau arc) 1 ((j.val : ℝ) / 20)
    (hm0 0 a) (hm0 1 a) hxi0 hxi1
  have hF0a := eval_affine_on_knot (arcTau arc) 0 ((j.val : ℝ) / 20)
    (hm0 0 a) (hm0 1 a) hxi0 hxi1
  have hGi : paperCostTable.eval (arcTau arc) (arcBit arc)
      (min (7 / 2) (((1 - xi) * qs 0 i + xi * qs 1 i) + ts i)) ((j.val : ℝ) / 20) =
      (1 - xi) * paperCostTable.eval (arcTau arc) (arcBit arc)
        (min (7 / 2) (qs 0 i + ts i)) ((j.val : ℝ) / 20) +
      xi * paperCostTable.eval (arcTau arc) (arcBit arc)
        (min (7 / 2) (qs 1 i + ts i)) ((j.val : ℝ) / 20) := by
    rw [hqt i]
    exact eval_min_affine_on_post _ _ _ (hm1 0 i) (hm1 1 i) hxi0 hxi1
  have hGa : ∀ u : ℝ, paperCostTable.eval (arcTau arc) (arcBit arc)
      (min (7 / 2) (((1 - xi) * qs 0 a + xi * qs 1 a) + ts a)) u =
      (1 - xi) * paperCostTable.eval (arcTau arc) (arcBit arc)
        (min (7 / 2) (qs 0 a + ts a)) u +
      xi * paperCostTable.eval (arcTau arc) (arcBit arc)
        (min (7 / 2) (qs 1 a + ts a)) u := fun u => by
    rw [hqt a]
    exact eval_min_affine_on_post _ _ _ (hm1 0 a) (hm1 1 a) hxi0 hxi1
  simp only [markedYTripleG]
  rw [hFi, hFa, hF1a, hF0a, hGi, hGa ((j.val : ℝ) / 20),
    postVal_affine_fn _ _ _ _ _ xi _ _ _ hGa]
  ring

private lemma markedCTriple_affine_xi (ratio : ℝ) (ts : Fin 2 → ℝ)
    (qs : Fin 2 → Fin 2 → ℝ) {m0 : Fin 11} {m1 : Fin 12}
    (hm0 : ∀ s e : Fin 2, InKnotInterval m0 (qs s e))
    (hm1 : ∀ s e : Fin 2, InPostInterval m1 (qs s e + ts e))
    {xi : ℝ} (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (i a c : Fin 2) (X : ℝ) :
    markedCTriple ratio ts (fun e => (1 - xi) * qs 0 e + xi * qs 1 e) i a c X =
      (1 - xi) * markedCTriple ratio ts (qs 0) i a c X +
        xi * markedCTriple ratio ts (qs 1) i a c X := by
  have hqt : ∀ k : Fin 2, ((1 - xi) * qs 0 k + xi * qs 1 k) + ts k =
      (1 - xi) * (qs 0 k + ts k) + xi * (qs 1 k + ts k) := fun k => by ring
  have hai := evalBaseline_affine_on_knot (hm0 0 i) (hm0 1 i) hxi0 hxi1
  have haa := evalBaseline_affine_on_knot (hm0 0 a) (hm0 1 a) hxi0 hxi1
  have hapi : paperCostTable.evalBaseline
      (min (7 / 2) (((1 - xi) * qs 0 i + xi * qs 1 i) + ts i)) =
      (1 - xi) * paperCostTable.evalBaseline (min (7 / 2) (qs 0 i + ts i)) +
        xi * paperCostTable.evalBaseline (min (7 / 2) (qs 1 i + ts i)) := by
    rw [hqt i]
    exact evalBaseline_min_affine_on_post (hm1 0 i) (hm1 1 i) hxi0 hxi1
  have hapa : paperCostTable.evalBaseline
      (min (7 / 2) (((1 - xi) * qs 0 a + xi * qs 1 a) + ts a)) =
      (1 - xi) * paperCostTable.evalBaseline (min (7 / 2) (qs 0 a + ts a)) +
        xi * paperCostTable.evalBaseline (min (7 / 2) (qs 1 a + ts a)) := by
    rw [hqt a]
    exact evalBaseline_min_affine_on_post (hm1 0 a) (hm1 1 a) hxi0 hxi1
  simp only [markedCTriple]
  rw [hai, haa, hapi, hapa]
  ring

private lemma marked_score_ge_bern (two : Bool) (ratio : ℝ) (ts qE : Fin 2 → ℝ)
    (ht0 : ValidT two (ts 0)) (ht1 : ValidT two (ts 1)) (htle : ts 0 ≤ ts 1)
    (hr0 : 0 ≤ ratio) (hr1 : ratio * ts 1 ≤ 1)
    {m0 : Fin 11} (hm0 : ∀ e : Fin 2, InKnotInterval m0 (qE e))
    {m1 : Fin 12} (hm1 : ∀ e : Fin 2, InPostInterval m1 (qE e + ts e))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (arc : Fin 32) (j : Fin 21) :
    let t := (1 - lam) * ts 0 + lam * ts 1
    let q := (1 - lam) * qE 0 + lam * qE 1
    let β₀ := (1 - lam) * ((33 / 10) * ts 0 * rivalWidth0 two (ts 0)) +
              lam * ((33 / 10) * ts 1 * rivalWidth0 two (ts 1))
    let β₁ := (1 - lam) * ((33 / 10) * ts 0 * rivalWidth1 two (ts 0)) +
              lam * ((33 / 10) * ts 1 * rivalWidth1 two (ts 1))
    (∑ m : Fin 4, lam ^ m.val * (1 - lam) ^ (3 - m.val) *
      markedYMG γ two ratio ts qE m arc j) ≤
      tiltedScoreG γ two true ratio t q β₀ β₁ arc j := by
  intro t q β₀ β₁
  have ht_val : ValidT two t := validT_convex ht0 ht1 hlam0 hlam1
  have ht_le1 : t ≤ ts 1 := by dsimp only [t]; nlinarith
  have hb0 : 0 ≤ ratio * t := mul_nonneg hr0 ht_val.1
  have hb1 : ratio * t ≤ 1 := (mul_le_mul_of_nonneg_left ht_le1 hr0).trans hr1
  have hs0 : 0 ≤ 1 - ratio * t := by linarith
  have hs1 : 1 - ratio * t ≤ 1 := by linarith
  have hq_in : InKnotInterval m0 q := inKnotInterval_convex (hm0 0) (hm0 1) hlam0 hlam1
  have hq_Icc := inKnotInterval_Icc hq_in
  have hqt_eq : q + t = (1 - lam) * (qE 0 + ts 0) + lam * (qE 1 + ts 1) := by
    dsimp only [q, t]; ring
  set q' := min (7 / 2 : ℝ) (q + t)
  have hq'_Icc : q' ∈ Set.Icc (0 : ℝ) maxExposure := by
    rw [maxExposure_eq]
    exact ⟨le_min (by norm_num) (by linarith [hq_Icc.1, ht_val.1]), min_le_left _ _⟩
  set τ := arcTau arc
  set e := arcBit arc
  set pos := arcPos arc
  set v := (j.val : ℝ) / 20
  have hv := mesh_v_bounds j
  obtain ⟨_, hG_conv, hG_slope⟩ := paperCostTable_valid.2.2 τ e q' hq'_Icc
  set x0 := posMass two (ts 0) pos
  set x1 := posMass two (ts 1) pos
  set x := posMass two t pos
  have hx_eq : x = (1 - lam) * x0 + lam * x1 := posMass_affine two (ts 0) (ts 1) lam pos
  obtain ⟨hx0_nn, hxt0⟩ := posMass_bounds ht0 pos
  obtain ⟨hx1_nn, hxt1⟩ := posMass_bounds ht1 pos
  obtain ⟨hx_nn, _⟩ := posMass_bounds ht_val pos
  set z0 := gainVal (ts 0) x0 j
  set z1 := gainVal (ts 1) x1 j
  set z := gainVal t x j
  set zbar := (1 - lam) * z0 + lam * z1
  have hz0 := gainVal_bounds ht0.1 hx0_nn j
  have hz1 := gainVal_bounds ht1.1 hx1_nn j
  have hz := gainVal_bounds ht_val.1 hx_nn j
  have hzbar_lo : t * (1 - v) ≤ zbar := by
    have : t * (1 - v) = (1 - lam) * (ts 0 * (1 - v)) + lam * (ts 1 * (1 - v)) := by
      dsimp only [t]; ring
    rw [this]
    exact conv_le hz0.1 hz1.1 hlam0 hlam1
  have hzbar_le_z : zbar ≤ z := by
    apply le_min
    · exact conv_le hz0.2.1 hz1.2.1 hlam0 hlam1
    · have : (x + t) * (1 - v) =
          (1 - lam) * ((x0 + ts 0) * (1 - v)) + lam * ((x1 + ts 1) * (1 - v)) := by
        rw [hx_eq]; dsimp only [t]; ring
      change zbar ≤ (x + t) * (1 - v)
      rw [this]
      exact conv_le hz0.2.2 hz1.2.2 hlam0 hlam1
  set G : ℝ → ℝ := fun u => paperCostTable.eval τ e q' u
  have hmono_z := postVal_marked_mono_z (G := G)
    (fun a b ha hab hb => (hG_slope a b ha hab hb).2)
    hx_nn hv hs0 hs1 hzbar_lo hzbar_le_z hz.2.2
  have hconv_p : postVal x t zbar 1 v G ≤
      (1 - lam) * postVal x0 (ts 0) z0 1 v G + lam * postVal x1 (ts 1) z1 1 v G := by
    rw [hx_eq]
    exact postVal_convex hG_conv hx0_nn ht0.1 hxt0 hx1_nn ht1.1 hxt1 hv
      (by norm_num) hz0 hz1 hlam0 hlam1
  have hF_aff : paperCostTable.eval τ e q v =
      (1 - lam) * paperCostTable.eval τ e (qE 0) v +
        lam * paperCostTable.eval τ e (qE 1) v :=
    eval_affine_on_knot τ e v (hm0 0) (hm0 1) hlam0 hlam1
  have hF1_aff := eval_affine_on_knot τ 1 v (hm0 0) (hm0 1) hlam0 hlam1
  have hF0_aff := eval_affine_on_knot τ 0 v (hm0 0) (hm0 1) hlam0 hlam1
  have hG_aff : ∀ u : ℝ, G u =
      (1 - lam) * paperCostTable.eval τ e (min (7 / 2) (qE 0 + ts 0)) u +
        lam * paperCostTable.eval τ e (min (7 / 2) (qE 1 + ts 1)) u := fun u => by
    simp only [G, q', hqt_eq]
    exact eval_min_affine_on_post τ e u (hm1 0) (hm1 1) hlam0 hlam1
  have hP0_aff := postVal_affine_fn x0 (ts 0) z0 1 v lam G _ _ hG_aff
  have hP1_aff := postVal_affine_fn x1 (ts 1) z1 1 v lam G _ _ hG_aff
  have htilt_eq :
      β₀ * ((posBit0Nat two pos : ℝ) - (e.val : ℝ)) +
        β₁ * ((posBit1Nat two pos : ℝ) - (e.val : ℝ)) =
      (1 - lam) * ((33 / 10 : ℝ) * ts 0 * (x0 - (1 - ts 0) * (e.val : ℝ))) +
        lam * ((33 / 10 : ℝ) * ts 1 * (x1 - (1 - ts 1) * (e.val : ℝ))) := by
    have hx0b : x0 = rivalWidth0 two (ts 0) * (posBit0Nat two pos : ℝ) +
        rivalWidth1 two (ts 0) * (posBit1Nat two pos : ℝ) := posMass_eq_bits two (ts 0) pos
    have hx1b : x1 = rivalWidth0 two (ts 1) * (posBit0Nat two pos : ℝ) +
        rivalWidth1 two (ts 1) * (posBit1Nat two pos : ℝ) := posMass_eq_bits two (ts 1) pos
    have hrw0 := rivalWidth_sum two (ts 0)
    have hrw1 := rivalWidth_sum two (ts 1)
    dsimp only [β₀, β₁]
    rw [hx0b, hx1b, ← hrw0, ← hrw1]
    ring
  have hlhs :
      (∑ m : Fin 4, lam ^ m.val * (1 - lam) ^ (3 - m.val) *
        markedYMG γ two ratio ts qE m arc j) =
      (zbar - γ * (ratio * t)) + paperCostTable.eval τ e q v -
        (1 - ratio * t) *
          ((1 - lam) * postVal x0 (ts 0) z0 1 v G + lam * postVal x1 (ts 1) z1 1 v G) +
        (β₀ * ((posBit0Nat two pos : ℝ) - (e.val : ℝ)) +
          β₁ * ((posBit1Nat two pos : ℝ) - (e.val : ℝ))) *
          (paperCostTable.eval τ 1 q v - paperCostTable.eval τ 0 q v) := by
    simp only [markedYMG]
    rw [bern3_collect]
    have hexp := triple_expand_Y γ lam
      (fun i => gainVal (ts i) (posMass two (ts i) pos) j)
      (fun i => ratio * ts i)
      (fun c => 1 - ratio * ts c)
      (fun k => paperCostTable.eval τ e (qE k) v)
      (fun k => paperCostTable.eval τ e (min (7 / 2) (qE k + ts k)) v)
      (fun k => paperCostTable.eval τ 1 (qE k) v - paperCostTable.eval τ 0 (qE k) v)
      (fun i => (33 / 10 : ℝ) * ts i * (posMass two (ts i) pos - (1 - ts i) * (e.val : ℝ)))
      (fun i a => postVal (posMass two (ts i) pos) (ts i)
        (gainVal (ts i) (posMass two (ts i) pos) j) 1 v
        (fun u => paperCostTable.eval τ e (min (7 / 2) (qE a + ts a)) u))
    change (∑ i : Fin 2, ∑ a : Fin 2, ∑ c : Fin 2,
      (if i = 0 then 1 - lam else lam) *
      (if a = 0 then 1 - lam else lam) *
      (if c = 0 then 1 - lam else lam) *
      markedYTripleG γ two ratio ts qE i a c arc j) = _
    simp only [markedYTripleG]
    rw [hexp, ← hP0_aff, ← hP1_aff, ← hF_aff, htilt_eq]
    have hFdiff : paperCostTable.eval τ 1 q v - paperCostTable.eval τ 0 q v =
        (1 - lam) * (paperCostTable.eval τ 1 (qE 0) v - paperCostTable.eval τ 0 (qE 0) v) +
          lam * (paperCostTable.eval τ 1 (qE 1) v - paperCostTable.eval τ 0 (qE 1) v) := by
      dsimp only [q]
      rw [hF1_aff, hF0_aff]; ring
    rw [hFdiff]
    dsimp only [zbar, z0, z1, x0, x1, t]
    ring
  rw [hlhs]
  simp only [tiltedScoreG, ↓reduceIte, one_mul]
  change _ ≤ (z - γ * (ratio * t)) + paperCostTable.eval τ e q v +
      (β₀ * ((posBit0Nat two pos : ℝ) - (e.val : ℝ)) +
        β₁ * ((posBit1Nat two pos : ℝ) - (e.val : ℝ))) *
        (paperCostTable.eval τ 1 q v - paperCostTable.eval τ 0 q v) -
      (1 - ratio * t) * postVal x t z 1 v G
  have hsmul := mul_le_mul_of_nonneg_left hconv_p hs0
  linarith

private lemma marked_reserve_eq_bern (ratio : ℝ) (ts qE : Fin 2 → ℝ)
    {m0 : Fin 11} (hm0 : ∀ e : Fin 2, InKnotInterval m0 (qE e))
    {m1 : Fin 12} (hm1 : ∀ e : Fin 2, InPostInterval m1 (qE e + ts e))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (X : ℝ) :
    let t := (1 - lam) * ts 0 + lam * ts 1
    let q := (1 - lam) * qE 0 + lam * qE 1
    (∑ m : Fin 4, lam ^ m.val * (1 - lam) ^ (3 - m.val) *
      markedCM ratio ts qE m X) =
      reserveTerm true ratio t q X := by
  intro t q
  have hqt_eq : q + t = (1 - lam) * (qE 0 + ts 0) + lam * (qE 1 + ts 1) := by
    dsimp only [q, t]; ring
  have ha_aff : paperCostTable.evalBaseline q =
      (1 - lam) * paperCostTable.evalBaseline (qE 0) +
        lam * paperCostTable.evalBaseline (qE 1) :=
    evalBaseline_affine_on_knot (hm0 0) (hm0 1) hlam0 hlam1
  have hap_aff : paperCostTable.evalBaseline (min (7 / 2) (q + t)) =
      (1 - lam) * paperCostTable.evalBaseline (min (7 / 2) (qE 0 + ts 0)) +
        lam * paperCostTable.evalBaseline (min (7 / 2) (qE 1 + ts 1)) := by
    rw [hqt_eq]
    exact evalBaseline_min_affine_on_post (hm1 0) (hm1 1) hlam0 hlam1
  simp only [markedCM, reserveTerm, ↓reduceIte, one_mul]
  rw [bern3_collect]
  simp only [markedCTriple]
  rw [triple_expand_C lam X ts (fun i => ratio * ts i) (fun c => 1 - ratio * ts c)
    (fun k => paperCostTable.evalBaseline (qE k))
    (fun k => paperCostTable.evalBaseline (min (7 / 2) (qE k + ts k)))]
  rw [← ha_aff, ← hap_aff]
  dsimp only [t]
  ring

/-- Marked `(4, 2)`-Bernstein trapezoid cell soundness (for a single `opp`). -/
theorem marked_cell_opp_sound
    (two : Bool) (opp : Fin 3) (ratio S : ℝ) (hS : 0 < S)
    (ts : Fin 2 → ℝ) (qs : Fin 2 → Fin 2 → ℝ)
    (ht0 : ValidT two (ts 0)) (ht1 : ValidT two (ts 1)) (htle : ts 0 ≤ ts 1)
    (hr0 : 0 ≤ ratio) (hr1 : ratio * ts 1 ≤ 1)
    (m0 : Fin 11) (hm0 : ∀ s e : Fin 2, InKnotInterval m0 (qs s e))
    (m1 : Fin 12) (hm1 : ∀ s e : Fin 2, InPostInterval m1 (qs s e + ts e))
    (l u : Fin 2 → Fin 2 → ℝ)
    (hl : ∀ s e : Fin 2, l s e ≤ 20 * (1 - Real.exp (-(qs s e))))
    (hu : ∀ s e : Fin 2, 20 * min 1 (qs s e) ≤ u s e)
    (d : Fin 2 → Fin 4 → AffBound)
    (hd : ∀ (s : Fin 2) (m : Fin 4),
      IsEdgeSupport two opp (markedYMG γ two ratio ts (qs s) m) (markedCM ratio ts (qs s) m) S (d s m))
    (hbern : ∀ (kp : Fin 5) (jp : Fin 3),
      0 ≤ ∑ s : Fin 2, ∑ r : Fin 2, ∑ m : Fin 4, ∑ e : Fin 2,
        if m.val + e.val = kp.val ∧ s.val + r.val = jp.val then
          (d s m).eval (l r e) (u r e)
        else 0) :
    ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
      let t := (1 - lam) * ts 0 + lam * ts 1
      let q := (1 - xi) * ((1 - lam) * qs 0 0 + lam * qs 0 1) +
               xi * ((1 - lam) * qs 1 0 + lam * qs 1 1)
      DiscreteOppOKG γ two true opp ratio t q := by
  intro lam ⟨hlam0, hlam1⟩ xi ⟨hxi0, hxi1⟩ t q
  let β₀ := (1 - lam) * ((33 / 10) * ts 0 * rivalWidth0 two (ts 0)) +
            lam * ((33 / 10) * ts 1 * rivalWidth0 two (ts 1))
  let β₁ := (1 - lam) * ((33 / 10) * ts 0 * rivalWidth1 two (ts 0)) +
            lam * ((33 / 10) * ts 1 * rivalWidth1 two (ts 1))
  have hβ0 : 0 ≤ β₀ :=
    conv_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) ht0.1) (rivalWidth0_nonneg ht0))
      (mul_nonneg (mul_nonneg (by norm_num) ht1.1) (rivalWidth0_nonneg ht1))
      hlam0 hlam1
  have hβ1 : 0 ≤ β₁ :=
    conv_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) ht0.1) (rivalWidth1_nonneg ht0))
      (mul_nonneg (mul_nonneg (by norm_num) ht1.1) (rivalWidth1_nonneg ht1))
      hlam0 hlam1
  have hβsum : β₀ + β₁ ≤ 1 := by
    have hs0 : (33 / 10 : ℝ) * ts 0 * (1 - ts 0) ≤ 1 := by
      nlinarith only [sq_nonneg (ts 0 - 1 / 2)]
    have hs1 : (33 / 10 : ℝ) * ts 1 * (1 - ts 1) ≤ 1 := by
      nlinarith only [sq_nonneg (ts 1 - 1 / 2)]
    have heq : β₀ + β₁ =
        (1 - lam) * ((33 / 10) * ts 0 * (1 - ts 0)) +
          lam * ((33 / 10) * ts 1 * (1 - ts 1)) := by
      dsimp only [β₀, β₁]
      rw [← rivalWidth_sum two (ts 0), ← rivalWidth_sum two (ts 1)]
      ring
    rw [heq]
    exact (conv_le hs0 hs1 hlam0 hlam1).trans_eq (by ring)
  have hβ1_false : two = false → β₁ = 0 := by
    intro hf; simp [β₁, rivalWidth1, hf]
  refine ⟨β₀, β₁, hβ0, hβ1, hβsum, hβ1_false, ?_⟩
  intro X hX p hp
  let qE : Fin 2 → ℝ := fun e => (1 - xi) * qs 0 e + xi * qs 1 e
  have hq_eq : q = (1 - lam) * qE 0 + lam * qE 1 := by dsimp only [q, qE]; ring
  have hqE0 : ∀ e : Fin 2, InKnotInterval m0 (qE e) :=
    fun e => inKnotInterval_convex (hm0 0 e) (hm0 1 e) hxi0 hxi1
  have hqE1 : ∀ e : Fin 2, InPostInterval m1 (qE e + ts e) := fun e => by
    rw [show qE e + ts e = (1 - xi) * (qs 0 e + ts e) + xi * (qs 1 e + ts e) by
      dsimp only [qE]; ring]
    exact inPostInterval_convex (hm1 0 e) (hm1 1 e) hxi0 hxi1
  have hq_in : InKnotInterval m0 q := by
    rw [hq_eq]; exact inKnotInterval_convex (hqE0 0) (hqE0 1) hlam0 hlam1
  have hq_nn : 0 ≤ q := (inKnotInterval_Icc hq_in).1
  have hX0 : 0 ≤ X := by
    have hexp : Real.exp (-q) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq_nn)
    linarith only [hexp, hX.1]
  have hXu : X ≤ min 1 q := hX.2
  have hu1 : min 1 q ≤ 1 := min_le_left _ _
  -- Bilinear bounds on `20 * X` and `20 * min 1 q`.
  let lb : ℝ := (1 - xi) * ((1 - lam) * l 0 0 + lam * l 0 1) +
                xi * ((1 - lam) * l 1 0 + lam * l 1 1)
  let ub : ℝ := (1 - xi) * ((1 - lam) * u 0 0 + lam * u 0 1) +
                xi * ((1 - lam) * u 1 0 + lam * u 1 1)
  have hlb : lb ≤ 20 * X := by
    have hc0 := one_sub_exp_neg_concave (q0 := qs 0 0) (q1 := qs 0 1) hlam0 hlam1
    have hc1 := one_sub_exp_neg_concave (q0 := qs 1 0) (q1 := qs 1 1) hlam0 hlam1
    have hc := one_sub_exp_neg_concave
      (q0 := (1 - lam) * qs 0 0 + lam * qs 0 1)
      (q1 := (1 - lam) * qs 1 0 + lam * qs 1 1) hxi0 hxi1
    have h0 : (1 - lam) * l 0 0 + lam * l 0 1 ≤
        20 * (1 - Real.exp (-((1 - lam) * qs 0 0 + lam * qs 0 1))) := by
      have h' := conv_le (hl 0 0) (hl 0 1) hlam0 hlam1
      linarith only [h', hc0]
    have h1 : (1 - lam) * l 1 0 + lam * l 1 1 ≤
        20 * (1 - Real.exp (-((1 - lam) * qs 1 0 + lam * qs 1 1))) := by
      have h' := conv_le (hl 1 0) (hl 1 1) hlam0 hlam1
      linarith only [h', hc1]
    have hq_exp : lb ≤ 20 * (1 - Real.exp (-q)) := by
      have h' := conv_le h0 h1 hxi0 hxi1
      dsimp only [lb, q]
      linarith only [h', hc]
    linarith only [hq_exp, hX.1]
  have hub : 20 * min 1 q ≤ ub := by
    have hq0_in := inKnotInterval_convex (hm0 0 0) (hm0 0 1) hlam0 hlam1
    have hq1_in := inKnotInterval_convex (hm0 1 0) (hm0 1 1) hlam0 hlam1
    have hm_xi := min_one_affine_on_knot hq0_in hq1_in hxi0 hxi1
    have hm_0 := min_one_affine_on_knot (hm0 0 0) (hm0 0 1) hlam0 hlam1
    have hm_1 := min_one_affine_on_knot (hm0 1 0) (hm0 1 1) hlam0 hlam1
    have h0 : 20 * min 1 ((1 - lam) * qs 0 0 + lam * qs 0 1) ≤
        (1 - lam) * u 0 0 + lam * u 0 1 := by
      rw [hm_0]
      have h' := conv_le (hu 0 0) (hu 0 1) hlam0 hlam1
      linarith only [h']
    have h1 : 20 * min 1 ((1 - lam) * qs 1 0 + lam * qs 1 1) ≤
        (1 - lam) * u 1 0 + lam * u 1 1 := by
      rw [hm_1]
      have h' := conv_le (hu 1 0) (hu 1 1) hlam0 hlam1
      linarith only [h']
    change 20 * min 1 ((1 - xi) * ((1 - lam) * qs 0 0 + lam * qs 0 1) +
      xi * ((1 - lam) * qs 1 0 + lam * qs 1 1)) ≤ ub
    rw [hm_xi]
    have h' := conv_le h0 h1 hxi0 hxi1
    dsimp only [ub]
    linarith only [h']
  -- Step 1: Bernstein sum of `d s m` evaluated at `(lb, ub)` is `≥ 0`.
  have heval_exp : ∀ (s : Fin 2) (m : Fin 4),
      (d s m).eval lb ub =
        ∑ r : Fin 2, ∑ e : Fin 2,
          (xi ^ r.val * (1 - xi) ^ (1 - r.val)) * (lam ^ e.val * (1 - lam) ^ (1 - e.val)) *
            (d s m).eval (l r e) (u r e) := by
    intro s m
    dsimp only [lb, ub]
    rw [affBound_eval_affine, affBound_eval_affine, affBound_eval_affine]
    simp [Fin.sum_univ_two]
    ring
  have hbern_nn : 0 ≤ ∑ s : Fin 2, ∑ m : Fin 4,
      (xi ^ s.val * (1 - xi) ^ (1 - s.val)) * (lam ^ m.val * (1 - lam) ^ (3 - m.val)) *
        (d s m).eval lb ub := by
    simp_rw [heval_exp]
    have hbc := bern_collect_42 lam xi (fun s r m e => (d s m).eval (l r e) (u r e))
    refine le_of_le_of_eq ?_ hbc.symm
    refine Finset.sum_nonneg fun kp _ => Finset.sum_nonneg fun jp _ => ?_
    have hw : 0 ≤ (lam ^ kp.val * (1 - lam) ^ (4 - kp.val)) *
        (xi ^ jp.val * (1 - xi) ^ (2 - jp.val)) :=
      mul_nonneg (mul_nonneg (pow_nonneg hlam0 _) (pow_nonneg (sub_nonneg.mpr hlam1) _))
        (mul_nonneg (pow_nonneg hxi0 _) (pow_nonneg (sub_nonneg.mpr hxi1) _))
    exact mul_nonneg hw (hbern kp jp)
  -- Step 2: Apply `hd s m` and monotonicity of `AffBound.eval`.
  let edgeVal : Fin 2 → Fin 4 → ℝ := fun s m =>
    (∑ a : Fin 32, (arcWeight two opp a : ℝ) *
      ∑ j : Fin 21, p a j * markedYMG γ two ratio ts (qs s) m a j) +
    (arcDen two opp : ℝ) * markedCM ratio ts (qs s) m X
  have hstep2 :
      (∑ s : Fin 2, ∑ m : Fin 4,
        (xi ^ s.val * (1 - xi) ^ (1 - s.val)) * (lam ^ m.val * (1 - lam) ^ (3 - m.val)) *
          (d s m).eval lb ub) ≤
      ∑ s : Fin 2, ∑ m : Fin 4,
        (xi ^ s.val * (1 - xi) ^ (1 - s.val)) * (lam ^ m.val * (1 - lam) ^ (3 - m.val)) *
          (S * edgeVal s m) := by
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun m _ => ?_
    have hw : 0 ≤ (xi ^ s.val * (1 - xi) ^ (1 - s.val)) *
        (lam ^ m.val * (1 - lam) ^ (3 - m.val)) :=
      mul_nonneg (mul_nonneg (pow_nonneg hxi0 _) (pow_nonneg (sub_nonneg.mpr hxi1) _))
        (mul_nonneg (pow_nonneg hlam0 _) (pow_nonneg (sub_nonneg.mpr hlam1) _))
    obtain ⟨hBl, hBu, hsup⟩ := hd s m
    exact mul_le_mul_of_nonneg_left
      ((affBound_eval_mono hBl hBu hlb hub).trans (hsup X (min 1 q) hX0 hXu hu1 p hp)) hw
  -- Step 3: Collapse `s` via `xi`-affinity and `m` into `qE`-Bernstein sum.
  have hYM_xi : ∀ (m : Fin 4) (arc : Fin 32) (j : Fin 21),
      (1 - xi) * markedYMG γ two ratio ts (qs 0) m arc j +
        xi * markedYMG γ two ratio ts (qs 1) m arc j =
      markedYMG γ two ratio ts qE m arc j := by
    intro m arc j
    simp only [markedYMG, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · exact (markedYTriple_affine_xi two ratio ts qs hm0 hm1 hxi0 hxi1 i a c arc j).symm
    · ring
  have hCM_xi : ∀ (m : Fin 4),
      (1 - xi) * markedCM ratio ts (qs 0) m X +
        xi * markedCM ratio ts (qs 1) m X =
      markedCM ratio ts qE m X := by
    intro m
    simp only [markedCM, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · exact (markedCTriple_affine_xi ratio ts qs hm0 hm1 hxi0 hxi1 i a c X).symm
    · ring
  have hcollapse :
      (∑ s : Fin 2, ∑ m : Fin 4,
        (xi ^ s.val * (1 - xi) ^ (1 - s.val)) * (lam ^ m.val * (1 - lam) ^ (3 - m.val)) *
          (S * edgeVal s m)) =
      S * ((∑ a : Fin 32, (arcWeight two opp a : ℝ) *
              ∑ j : Fin 21, p a j *
                ∑ m : Fin 4, lam ^ m.val * (1 - lam) ^ (3 - m.val) *
                  markedYMG γ two ratio ts qE m a j) +
           (arcDen two opp : ℝ) *
             ∑ m : Fin 4, lam ^ m.val * (1 - lam) ^ (3 - m.val) *
               markedCM ratio ts qE m X) := by
    have hedge_xi : ∀ m : Fin 4,
        (1 - xi) * edgeVal 0 m + xi * edgeVal 1 m =
          (∑ a : Fin 32, (arcWeight two opp a : ℝ) *
            ∑ j : Fin 21, p a j * markedYMG γ two ratio ts qE m a j) +
          (arcDen two opp : ℝ) * markedCM ratio ts qE m X := fun m =>
      (edge_sum_affine two opp p xi
        (markedYMG γ two ratio ts qE m)
        (markedYMG γ two ratio ts (qs 0) m)
        (markedYMG γ two ratio ts (qs 1) m)
        (markedCM ratio ts qE m X)
        (markedCM ratio ts (qs 0) m X)
        (markedCM ratio ts (qs 1) m X)
        (fun a j => (hYM_xi m a j).symm) (hCM_xi m).symm).symm
    conv_lhs => rw [Finset.sum_comm]
    have hinner : ∀ m : Fin 4,
        (∑ s : Fin 2, (xi ^ s.val * (1 - xi) ^ (1 - s.val)) *
          (lam ^ m.val * (1 - lam) ^ (3 - m.val)) * (S * edgeVal s m)) =
        S * (lam ^ m.val * (1 - lam) ^ (3 - m.val) *
          ((1 - xi) * edgeVal 0 m + xi * edgeVal 1 m)) := by
      intro m
      simp [Fin.sum_univ_two]
      ring
    simp_rw [hinner, hedge_xi]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    · simp only [Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
  -- Step 4: Bound by `tiltedScore` and `reserveTerm`.
  have hY_le :
      (∑ a : Fin 32, (arcWeight two opp a : ℝ) *
        ∑ j : Fin 21, p a j *
          ∑ m : Fin 4, lam ^ m.val * (1 - lam) ^ (3 - m.val) *
            markedYMG γ two ratio ts qE m a j) ≤
      ∑ a : Fin 32, (arcWeight two opp a : ℝ) *
        ∑ j : Fin 21, p a j * tiltedScoreG γ two true ratio t q β₀ β₁ a j := by
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ ((hp a).1 j)
    have h := marked_score_ge_bern (γ := γ) two ratio ts qE ht0 ht1 htle hr0 hr1 hqE0 hqE1 hlam0 hlam1 a j
    dsimp only at h
    rwa [← hq_eq] at h
  have hC_eq :
      (∑ m : Fin 4, lam ^ m.val * (1 - lam) ^ (3 - m.val) * markedCM ratio ts qE m X) =
        reserveTerm true ratio t q X := by
    have h := marked_reserve_eq_bern ratio ts qE hqE0 hqE1 hlam0 hlam1 X
    dsimp only at h
    rwa [← hq_eq] at h
  apply discrete_ineq_of_scaled two opp hS
  have hscaled : 0 ≤ S * ((∑ a : Fin 32, (arcWeight two opp a : ℝ) *
        ∑ j : Fin 21, p a j *
          ∑ m : Fin 4, lam ^ m.val * (1 - lam) ^ (3 - m.val) *
            markedYMG γ two ratio ts qE m a j) +
      (arcDen two opp : ℝ) *
        ∑ m : Fin 4, lam ^ m.val * (1 - lam) ^ (3 - m.val) *
          markedCM ratio ts qE m X) :=
    hcollapse ▸ (hbern_nn.trans hstep2)
  rw [hC_eq] at hscaled
  exact hscaled.trans (mul_le_mul_of_nonneg_left (add_le_add hY_le le_rfl) hS.le)

/-- Unmarked `(1, 2)`-Bernstein rectangle cell soundness (for a single `opp`),
with constant-in-`t` exposure edges `q0, q1`. -/
theorem unmarked_cell_opp_sound
    (two : Bool) (opp : Fin 3) (ratio S : ℝ) (hS : 0 < S)
    (ts : Fin 2 → ℝ) (qEdge : Fin 2 → ℝ)
    (ht0 : ValidT two (ts 0)) (ht1 : ValidT two (ts 1)) (htle : ts 0 ≤ ts 1)
    (hr0 : 0 ≤ ratio) (hr1 : ratio * ts 1 ≤ 1)
    (hgain : GainSameBranch two (ts 0) (ts 1))
    (m0 : Fin 11) (hm0 : ∀ s : Fin 2, InKnotInterval m0 (qEdge s))
    (l u : Fin 2 → ℝ)
    (hl : ∀ s : Fin 2, l s ≤ 20 * (1 - Real.exp (-(qEdge s))))
    (hu : ∀ s : Fin 2, 20 * min 1 (qEdge s) ≤ u s)
    (d : Fin 2 → Fin 2 → AffBound)
    (hd : ∀ (s i : Fin 2),
      IsEdgeSupport two opp
        (unmarkedYI two ratio (ts 0) (ts i) (qEdge s))
        (unmarkedCI ratio (ts i) (qEdge s)) S (d s i))
    (hbern : ∀ (i : Fin 2) (jp : Fin 3),
      0 ≤ ∑ s : Fin 2, ∑ r : Fin 2,
        if s.val + r.val = jp.val then (d s i).eval (l r) (u r) else 0) :
    ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
      let t := (1 - lam) * ts 0 + lam * ts 1
      let q := (1 - xi) * qEdge 0 + xi * qEdge 1
      DiscreteOppOKG γ two false opp ratio t q := by
  intro lam ⟨hlam0, hlam1⟩ xi ⟨hxi0, hxi1⟩ t q
  refine ⟨0, 0, le_rfl, le_rfl, by norm_num, fun _ => rfl, ?_⟩
  intro X hX p hp
  have hq_in : InKnotInterval m0 q := inKnotInterval_convex (hm0 0) (hm0 1) hxi0 hxi1
  have hq_Icc := inKnotInterval_Icc hq_in
  have hq_max : q ∈ Set.Icc (0 : ℝ) maxExposure := by rwa [maxExposure_eq]
  have hX0 : 0 ≤ X := by
    have hexp : Real.exp (-q) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq_Icc.1)
    linarith only [hexp, hX.1]
  have hXu : X ≤ min 1 q := hX.2
  have hu1 : min 1 q ≤ 1 := min_le_left _ _
  let ll : ℝ := (1 - xi) * l 0 + xi * l 1
  let ul : ℝ := (1 - xi) * u 0 + xi * u 1
  have hll : ll ≤ 20 * X := by
    have hc := one_sub_exp_neg_concave (q0 := qEdge 0) (q1 := qEdge 1) hxi0 hxi1
    have h' := conv_le (hl 0) (hl 1) hxi0 hxi1
    have hq_exp : ll ≤ 20 * (1 - Real.exp (-q)) := by
      dsimp only [ll, q]; linarith only [h', hc]
    linarith only [hq_exp, hX.1]
  have hul : 20 * min 1 q ≤ ul := by
    have hm := min_one_affine_on_knot (hm0 0) (hm0 1) hxi0 hxi1
    have h' := conv_le (hu 0) (hu 1) hxi0 hxi1
    dsimp only [ul, q]; rw [hm]; linarith only [h']
  -- Each `t`-endpoint `i : Fin 2` is nonnegative at `q` by `xi`-affinity and `hbern`.
  have hi_nn : ∀ i : Fin 2,
      0 ≤ S * ((∑ a : Fin 32, (arcWeight two opp a : ℝ) *
            ∑ j : Fin 21, p a j * unmarkedYI two ratio (ts 0) (ts i) q a j) +
          (arcDen two opp : ℝ) * unmarkedCI ratio (ts i) q X) := by
    intro i
    have hYI_xi : ∀ (a : Fin 32) (j : Fin 21),
        unmarkedYI two ratio (ts 0) (ts i) q a j =
          (1 - xi) * unmarkedYI two ratio (ts 0) (ts i) (qEdge 0) a j +
            xi * unmarkedYI two ratio (ts 0) (ts i) (qEdge 1) a j := by
      intro a j
      have hF : ∀ u : ℝ, paperCostTable.eval (arcTau a) (arcBit a) q u =
          (1 - xi) * paperCostTable.eval (arcTau a) (arcBit a) (qEdge 0) u +
            xi * paperCostTable.eval (arcTau a) (arcBit a) (qEdge 1) u :=
        fun u => eval_affine_on_knot _ _ u (hm0 0) (hm0 1) hxi0 hxi1
      simp only [unmarkedYI]
      rw [hF ((j.val : ℝ) / 20), postVal_affine_fn _ _ _ _ _ xi _ _ _ hF]
      ring
    have hCI_xi : unmarkedCI ratio (ts i) q X =
        (1 - xi) * unmarkedCI ratio (ts i) (qEdge 0) X +
          xi * unmarkedCI ratio (ts i) (qEdge 1) X := by
      have ha := evalBaseline_affine_on_knot (hm0 0) (hm0 1) hxi0 hxi1
      simp only [unmarkedCI, q, ha]
      ring
    have hb_nn : 0 ≤ (1 - xi) * (d 0 i).eval ll ul + xi * (d 1 i).eval ll ul := by
      have heq : (1 - xi) * (d 0 i).eval ll ul + xi * (d 1 i).eval ll ul =
          ∑ s : Fin 2, xi ^ s.val * (1 - xi) ^ (1 - s.val) *
            ∑ r : Fin 2, xi ^ r.val * (1 - xi) ^ (1 - r.val) * (d s i).eval (l r) (u r) := by
        dsimp only [ll, ul]
        rw [affBound_eval_affine, affBound_eval_affine]
        simp [Fin.sum_univ_two]
      have hbc := bern_collect_2 xi (fun s r => (d s i).eval (l r) (u r))
      refine le_of_le_of_eq ?_ (heq.trans hbc).symm
      refine Finset.sum_nonneg fun jp _ =>
        mul_nonneg (mul_nonneg (pow_nonneg hxi0 _) (pow_nonneg (sub_nonneg.mpr hxi1) _))
          (hbern i jp)
    obtain ⟨hBl0, hBu0, hsup0⟩ := hd 0 i
    obtain ⟨hBl1, hBu1, hsup1⟩ := hd 1 i
    have hs0 := (affBound_eval_mono hBl0 hBu0 hll hul).trans (hsup0 X (min 1 q) hX0 hXu hu1 p hp)
    have hs1 := (affBound_eval_mono hBl1 hBu1 hll hul).trans (hsup1 X (min 1 q) hX0 hXu hu1 p hp)
    have hcomb := edge_sum_affine two opp p xi
      (unmarkedYI two ratio (ts 0) (ts i) q)
      (unmarkedYI two ratio (ts 0) (ts i) (qEdge 0))
      (unmarkedYI two ratio (ts 0) (ts i) (qEdge 1))
      (unmarkedCI ratio (ts i) q X)
      (unmarkedCI ratio (ts i) (qEdge 0) X)
      (unmarkedCI ratio (ts i) (qEdge 1) X)
      hYI_xi hCI_xi
    rw [hcomb]
    exact (hb_nn.trans (conv_le hs0 hs1 hxi0 hxi1)).trans_eq (by ring)
  -- Pointwise lower bound on `tiltedScore` by convex combination of `unmarkedYI` at `ts 0, ts 1`.
  have ht_val : ValidT two t := validT_convex ht0 ht1 hlam0 hlam1
  have ht_ge0 : ts 0 ≤ t := by
    dsimp only [t]; linarith only [mul_le_mul_of_nonneg_left htle hlam0]
  have hs_le_s0 : 1 - ratio * t ≤ 1 - ratio * ts 0 := by
    linarith only [mul_le_mul_of_nonneg_left ht_ge0 hr0]
  have hs0_nn : 0 ≤ 1 - ratio * ts 0 := by
    linarith only [mul_le_mul_of_nonneg_left htle hr0, hr1]
  have hscore : ∀ (a : Fin 32) (j : Fin 21),
      (1 - lam) * unmarkedYI two ratio (ts 0) (ts 0) q a j +
        lam * unmarkedYI two ratio (ts 0) (ts 1) q a j ≤
      tiltedScoreG γ two false ratio t q 0 0 a j := by
    intro a j
    set τ := arcTau a
    set e := arcBit a
    set pos := arcPos a
    set v := (j.val : ℝ) / 20
    have hv := mesh_v_bounds j
    set F : ℝ → ℝ := fun u => paperCostTable.eval τ e q u
    have hF_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) F :=
      (paperCostTable_valid.2.2 τ e q hq_max).2.1
    set x0 := posMass two (ts 0) pos
    set x1 := posMass two (ts 1) pos
    set x := posMass two t pos
    have hx_eq : x = (1 - lam) * x0 + lam * x1 := posMass_affine two (ts 0) (ts 1) lam pos
    obtain ⟨hx0_nn, hxt0⟩ := posMass_bounds ht0 pos
    obtain ⟨hx1_nn, hxt1⟩ := posMass_bounds ht1 pos
    obtain ⟨hx_nn, hxt⟩ := posMass_bounds ht_val pos
    set z0 := gainVal (ts 0) x0 j
    set z1 := gainVal (ts 1) x1 j
    set z := gainVal t x j
    have hz0 := gainVal_bounds ht0.1 hx0_nn j
    have hz1 := gainVal_bounds ht1.1 hx1_nn j
    have hz := gainVal_bounds ht_val.1 hx_nn j
    have hz_eq : z = (1 - lam) * z0 + lam * z1 := by
      have hg := hgain pos j
      dsimp only at hg
      have hxt_aff : (x + t) * (1 - (j.val : ℝ) / 20) =
          (1 - lam) * ((x0 + ts 0) * (1 - (j.val : ℝ) / 20)) +
            lam * ((x1 + ts 1) * (1 - (j.val : ℝ) / 20)) := by
        rw [hx_eq]; dsimp only [t]; ring
      rcases hg with ⟨hg0, hg1⟩ | ⟨hg0, hg1⟩
      · have h0 : ts 0 ≤ (x0 + ts 0) * (1 - (j.val : ℝ) / 20) := by
          dsimp only [x0]; linarith only [hg0]
        have h1 : ts 1 ≤ (x1 + ts 1) * (1 - (j.val : ℝ) / 20) := by
          dsimp only [x1]; linarith only [hg1]
        have ht' : t ≤ (x + t) * (1 - (j.val : ℝ) / 20) := by
          rw [hxt_aff]; exact conv_le h0 h1 hlam0 hlam1
        simp only [z, z0, z1, gainVal, min_eq_left h0, min_eq_left h1, min_eq_left ht', t]
      · have h0 : (x0 + ts 0) * (1 - (j.val : ℝ) / 20) ≤ ts 0 := by
          dsimp only [x0]; linarith only [hg0]
        have h1 : (x1 + ts 1) * (1 - (j.val : ℝ) / 20) ≤ ts 1 := by
          dsimp only [x1]; linarith only [hg1]
        have ht' : (x + t) * (1 - (j.val : ℝ) / 20) ≤ t := by
          rw [hxt_aff]; exact conv_le h0 h1 hlam0 hlam1
        simp only [z, z0, z1, gainVal, min_eq_right h0, min_eq_right h1, min_eq_right ht']
        exact hxt_aff
    have hjens : F v ≤ postVal x t z 0 v F :=
      postVal_zero_jensen hF_conv hx_nn ht_val.1 hxt hv hz
    have hconv : postVal x t z 0 v F ≤
        (1 - lam) * postVal x0 (ts 0) z0 0 v F + lam * postVal x1 (ts 1) z1 0 v F := by
      rw [hx_eq, hz_eq]
      exact postVal_convex hF_conv hx0_nn ht0.1 hxt0 hx1_nn ht1.1 hxt1 hv
        (by norm_num) hz0 hz1 hlam0 hlam1
    have hq_min : min (7 / 2 : ℝ) q = q := min_eq_right hq_Icc.2
    simp only [unmarkedYI, tiltedScoreG, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero,
      zero_add, hq_min]
    change (1 - lam) * (ratio * ts 0 * F v - (1 - ratio * ts 0) * (postVal x0 (ts 0) z0 0 v F - F v)) +
        lam * (ratio * ts 1 * F v - (1 - ratio * ts 0) * (postVal x1 (ts 1) z1 0 v F - F v)) ≤
      F v - (1 - ratio * t) * postVal x t z 0 v F
    have hb_eq : ratio * t = (1 - lam) * (ratio * ts 0) + lam * (ratio * ts 1) := by
      dsimp only [t]; ring
    have h1 : (1 - ratio * t) * (postVal x t z 0 v F - F v) ≤
        (1 - ratio * ts 0) * (postVal x t z 0 v F - F v) :=
      mul_le_mul_of_nonneg_right hs_le_s0 (sub_nonneg.mpr hjens)
    have h2 : (1 - ratio * ts 0) * postVal x t z 0 v F ≤
        (1 - ratio * ts 0) *
          ((1 - lam) * postVal x0 (ts 0) z0 0 v F + lam * postVal x1 (ts 1) z1 0 v F) :=
      mul_le_mul_of_nonneg_left hconv hs0_nn
    rw [hb_eq] at h1 ⊢
    linarith only [h1, h2]
  have hres : (1 - lam) * unmarkedCI ratio (ts 0) q X +
      lam * unmarkedCI ratio (ts 1) q X = reserveTerm false ratio t q X := by
    simp only [unmarkedCI, reserveTerm, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero,
      min_eq_right hq_Icc.2, t]
    ring
  have h0 := nonneg_of_mul_nonneg_right (hi_nn 0) hS
  have h1 := nonneg_of_mul_nonneg_right (hi_nn 1) hS
  have hcomb_lam := edge_sum_affine two opp p lam
    (fun a j => (1 - lam) * unmarkedYI two ratio (ts 0) (ts 0) q a j +
      lam * unmarkedYI two ratio (ts 0) (ts 1) q a j)
    (unmarkedYI two ratio (ts 0) (ts 0) q)
    (unmarkedYI two ratio (ts 0) (ts 1) q)
    (reserveTerm false ratio t q X)
    (unmarkedCI ratio (ts 0) q X)
    (unmarkedCI ratio (ts 1) q X)
    (fun _ _ => rfl) hres.symm
  have hnn : 0 ≤ (∑ a : Fin 32, (arcWeight two opp a : ℝ) *
        ∑ j : Fin 21, p a j *
          ((1 - lam) * unmarkedYI two ratio (ts 0) (ts 0) q a j +
            lam * unmarkedYI two ratio (ts 0) (ts 1) q a j)) +
      (arcDen two opp : ℝ) * reserveTerm false ratio t q X := by
    exact (conv_nonneg h0 h1 hlam0 hlam1).trans_eq hcomb_lam.symm
  have hY_le :
      (∑ a : Fin 32, (arcWeight two opp a : ℝ) *
        ∑ j : Fin 21, p a j *
          ((1 - lam) * unmarkedYI two ratio (ts 0) (ts 0) q a j +
            lam * unmarkedYI two ratio (ts 0) (ts 1) q a j)) ≤
      ∑ a : Fin 32, (arcWeight two opp a : ℝ) *
        ∑ j : Fin 21, p a j * tiltedScoreG γ two false ratio t q 0 0 a j :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hscore a j) ((hp a).1 j))
      (Nat.cast_nonneg _)
  exact discrete_ineq_of_scaled two opp hS _
    (mul_nonneg hS.le (hnn.trans (add_le_add hY_le le_rfl)))

/-- Splitting a trapezoid in `ξ` (at an arbitrary intermediate affine edge `(qm0, qm1)`
with `q00 ≤ qm0 ≤ q10` and `q01 ≤ qm1 ≤ q11`). -/
theorem trapOK_split_q {two mark : Bool} {ratio t₀ t₁ q00 q01 qm0 qm1 q10 q11 : ℝ}
    (h0 : q00 ≤ qm0) (h1 : qm0 ≤ q10) (h2 : q01 ≤ qm1) (h3 : qm1 ≤ q11)
    (hL : TrapOKG γ two mark ratio t₀ t₁ q00 q01 qm0 qm1)
    (hR : TrapOKG γ two mark ratio t₀ t₁ qm0 qm1 q10 q11) :
    TrapOKG γ two mark ratio t₀ t₁ q00 q01 q10 q11 := by
  intro lam hlam xi hxi
  dsimp only
  set qL := (1 - lam) * q00 + lam * q01
  set qM := (1 - lam) * qm0 + lam * qm1
  set qR := (1 - lam) * q10 + lam * q11
  set q := (1 - xi) * qL + xi * qR
  have hLM : qL ≤ qM := by dsimp only [qL, qM]; nlinarith [hlam.1, hlam.2]
  have hMR : qM ≤ qR := by dsimp only [qM, qR]; nlinarith [hlam.1, hlam.2]
  have hqL : qL ≤ q := by dsimp only [q]; nlinarith [hxi.1, hxi.2]
  have hqR : q ≤ qR := by dsimp only [q]; nlinarith [hxi.1, hxi.2]
  by_cases hqM : q ≤ qM
  · by_cases heq : qL = qM
    · have h := hL lam hlam 0 (by norm_num)
      dsimp only at h
      have hqe : (1 - (0 : ℝ)) * qL + 0 * qM = q := by linarith
      rwa [hqe] at h
    · have hpos : 0 < qM - qL := sub_pos.mpr (lt_of_le_of_ne hLM heq)
      let xi' := (q - qL) / (qM - qL)
      have hxi' : xi' ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
      have h := hL lam hlam xi' hxi'
      dsimp only at h
      have hqe : (1 - xi') * qL + xi' * qM = q := by
        dsimp only [xi']; field_simp [hpos.ne']; ring
      rwa [hqe] at h
  · have hpos : 0 < qR - qM := by linarith
    let xi' := (q - qM) / (qR - qM)
    have hxi' : xi' ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    have h := hR lam hlam xi' hxi'
    dsimp only at h
    have hqe : (1 - xi') * qM + xi' * qR = q := by
      dsimp only [xi']; field_simp [hpos.ne']; ring
    rwa [hqe] at h

/-- Splitting a trapezoid in `λ` at midpoint `tm = (t₀ + t₁) / 2`. -/
theorem trapOK_split_t_mid {two mark : Bool} {ratio t₀ t₁ q00 q01 q10 q11 : ℝ}
    (hL : TrapOKG γ two mark ratio t₀ ((t₀ + t₁) / 2) q00 ((q00 + q01) / 2) q10 ((q10 + q11) / 2))
    (hR : TrapOKG γ two mark ratio ((t₀ + t₁) / 2) t₁ ((q00 + q01) / 2) q01 ((q10 + q11) / 2) q11) :
    TrapOKG γ two mark ratio t₀ t₁ q00 q01 q10 q11 := by
  intro lam hlam xi hxi
  dsimp only
  by_cases hmid : lam ≤ 1 / 2
  · have h := hL (2 * lam) ⟨by linarith [hlam.1], by linarith⟩ xi hxi
    dsimp only at h
    convert h using 1 <;> ring
  · have h := hR (2 * lam - 1) ⟨by linarith, by linarith [hlam.2]⟩ xi hxi
    dsimp only at h
    convert h using 1 <;> ring

/-- A rectangle trapezoid covering `[t₀, t₁] × [0, 7/2]` gives `DiscreteRangeOK`. -/
theorem discreteRangeOK_of_trapOK {two mark : Bool} {ratio t₀ t₁ : ℝ}
    (h : TrapOKG γ two mark ratio t₀ t₁ 0 0 (7 / 2) (7 / 2)) :
    DiscreteRangeOKG γ two mark ratio t₀ t₁ := by
  intro t ht q hq
  let xi := q / (7 / 2)
  have hxi : xi ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp only [xi]; linarith [hq.1],
    by dsimp only [xi]; linarith [hq.2]⟩
  by_cases heq : t₀ = t₁
  · have h0 := h 0 (by norm_num) xi hxi
    dsimp only at h0
    have hte : t = t₀ := le_antisymm (heq ▸ ht.2) ht.1
    convert h0 using 1
    · linarith
    · dsimp only [xi]; ring
  · have hpos : 0 < t₁ - t₀ := sub_pos.mpr (lt_of_le_of_ne (ht.1.trans ht.2) heq)
    let lam := (t - t₀) / (t₁ - t₀)
    have hlam : lam ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [ht.1]) hpos.le, (div_le_one hpos).mpr (by linarith [ht.2])⟩
    have h0 := h lam hlam xi hxi
    dsimp only at h0
    convert h0 using 1
    · dsimp only [lam]; field_simp [hpos.ne']; ring
    · dsimp only [xi]; ring

/-- Concatenating adjacent `DiscreteRangeOK` intervals. -/
theorem discreteRangeOK_trans {two mark : Bool} {ratio t₀ tm t₁ : ℝ}
    (hL : DiscreteRangeOKG γ two mark ratio t₀ tm)
    (hR : DiscreteRangeOKG γ two mark ratio tm t₁) :
    DiscreteRangeOKG γ two mark ratio t₀ t₁ := by
  intro t ht q hq
  by_cases h : t ≤ tm
  · exact hL t ⟨ht.1, h⟩ q hq
  · exact hR t ⟨le_of_not_ge h, ht.2⟩ q hq

/-- Exact integer `blend` formula for `paperCostTable.evalAtKnot`:
for `mass, idx : Nat` with `idx ≤ 20 * mass`,
`(mass : ℝ) * paperCostTable.evalAtKnot τ e m ((idx : ℝ) / (20 * mass))` equals
`((mass - r) * row[k] + (if r = 0 then 0 else r * row[k+1])) / 10^9` where `k = idx / mass`,
`r = idx % mass` (and `0` when `mass = 0`). -/
theorem evalAtKnot_blend (τ : Fin 4) (e : Fin 2) (m : Fin 12) (mass idx : Nat)
    (hidx : idx ≤ 20 * mass) (row : Nat → Nat)
    (hrow : ∀ k : Fin 21,
      paperCostTable.F τ e m k = (row k.val : ℝ) / (10 ^ 9 : ℝ)) :
    (mass : ℝ) * paperCostTable.evalAtKnot τ e m ((idx : ℝ) / (20 * (mass : ℝ))) =
      ((if mass = 0 then 0
        else
          let k := idx / mass
          let r := idx % mass
          (mass - r) * row k + (if r = 0 then 0 else r * row (k + 1)) : Nat) : ℝ) /
        (10 ^ 9 : ℝ) := by
  by_cases hm0 : mass = 0
  · simp [hm0]
  · have hmpos : 0 < mass := Nat.pos_of_ne_zero hm0
    have hmR : (0 : ℝ) < (mass : ℝ) := by exact_mod_cast hmpos
    simp only [hm0, ↓reduceIte]
    set k := idx / mass
    set r := idx % mass
    have hdm : mass * k + r = idx := Nat.div_add_mod idx mass
    have hrlt : r < mass := Nat.mod_lt idx hmpos
    have hk20 : k ≤ 20 := by
      apply Nat.le_of_mul_le_mul_left _ hmpos
      linarith
    have hdmR : (idx : ℝ) = (mass : ℝ) * (k : ℝ) + (r : ℝ) := by
      exact_mod_cast hdm.symm
    let f : ℕ → ℝ := fun i => if hi : i < 21 then paperCostTable.F τ e m ⟨i, hi⟩ else 0
    change (mass : ℝ) * meshInterp f ((idx : ℝ) / (20 * (mass : ℝ))) = _
    by_cases hkeq : k = 20
    · have hr0 : r = 0 := by
        rw [hkeq] at hdm
        omega
      have hidxR : (idx : ℝ) / (20 * (mass : ℝ)) = 1 := by
        rw [hdmR, hkeq, hr0]
        push_cast
        field_simp [hmR.ne']
        ring
      rw [hidxR, Proof_clm_v1.meshInterp_eq_segLine f (m := 19)
        (by norm_num [meshN]) (by norm_num [meshPoint, meshN]) (by norm_num [meshPoint, meshN])]
      have hf20 : f 20 = (row 20 : ℝ) / (10 ^ 9 : ℝ) := by
        simp only [f, show (20 : ℕ) < 21 by omega, ↓reduceDIte]
        exact hrow ⟨20, by omega⟩
      simp only [Proof_clm_v1.segLine, meshPoint, meshN, hkeq, hr0, ↓reduceIte,
        Nat.sub_zero, add_zero, Nat.cast_mul]
      push_cast
      rw [hf20]
      ring
    · have hklt : k < 20 := lt_of_le_of_ne hk20 hkeq
      have hlo : meshPoint k ≤ (idx : ℝ) / (20 * (mass : ℝ)) := by
        simp only [meshPoint, meshN]
        push_cast
        rw [div_le_div_iff₀ (by norm_num) (by positivity), hdmR]
        have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
        linarith
      have hhi : (idx : ℝ) / (20 * (mass : ℝ)) ≤ meshPoint (k + 1) := by
        simp only [meshPoint, meshN]
        push_cast
        rw [div_le_div_iff₀ (by positivity) (by norm_num), hdmR]
        have : (r : ℝ) ≤ (mass : ℝ) := by exact_mod_cast hrlt.le
        linarith
      rw [Proof_clm_v1.meshInterp_eq_segLine f (m := k) (by simpa [meshN] using hklt) hlo hhi]
      have hfk : f k = (row k : ℝ) / (10 ^ 9 : ℝ) := by
        simp only [f, show k < 21 by omega, ↓reduceDIte]
        exact hrow ⟨k, by omega⟩
      have hfk1 : f (k + 1) = (row (k + 1) : ℝ) / (10 ^ 9 : ℝ) := by
        simp only [f, show k + 1 < 21 by omega, ↓reduceDIte]
        exact hrow ⟨k + 1, by omega⟩
      have hrhs_eq : (if r = 0 then 0 else r * row (k + 1)) = r * row (k + 1) := by
        split_ifs with hr0 <;> simp [hr0]
      rw [hrhs_eq]
      simp only [Proof_clm_v1.segLine, meshPoint, meshN, hfk, hfk1,
        Nat.cast_add, Nat.cast_mul, Nat.cast_sub hrlt.le]
      push_cast
      rw [hdmR]
      field_simp [hmR.ne']
      ring

end UL.Proof_clm_e2
