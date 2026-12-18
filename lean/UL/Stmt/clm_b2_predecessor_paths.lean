import Mathlib
import UL.Def.def_4_1
set_option autoImplicit false

namespace UL

namespace ClmB2PredecessorPaths

/-- Upper bound `M = 0.66` on selection probabilities from Section 7.1 (paper p.20). -/
noncomputable def M : ℝ := 66 / 100

/-- Key class `τ ∈ {0, 1, 2, 3}` corresponding to the cut points `0, 0.09, 0.24, 0.50, 1`. -/
noncomputable def keyClassOfKey (θ : ℝ) : Fin 4 :=
  if θ < 9 / 100 then 0
  else if θ < 24 / 100 then 1
  else if θ < 1 / 2 then 2
  else 3

/-- Left tail hinge `L(z) = (a_hat - z)_+` (Appendix B.2, eq. (35), p.37). -/
noncomputable def tailL (a_hat z : ℝ) : ℝ :=
  max (a_hat - z) 0

/-- Right tail hinge `D(z) = (z - 1 + a_hat)_+` (Appendix B.2, eq. (35), p.37). -/
noncomputable def tailD (a_hat z : ℝ) : ℝ :=
  max (z - 1 + a_hat) 0

/-- Conditional upper bound on `𝔼[L(z) | θ, e]` from (35) (paper p.37). -/
noncomputable def tailBoundL (a_hat μ θ : ℝ) (e : Bool) : ℝ :=
  let r := min a_hat μ
  (a_hat - r) * (1 - θ) ^ 2 + r * (if e then 0 else 1) * (1 - θ)

/-- Conditional upper bound on `𝔼[D(z) | θ, e]` from (35) (paper p.37). -/
noncomputable def tailBoundD (a_hat μ θ : ℝ) (e : Bool) : ℝ :=
  let r := min a_hat μ
  (a_hat - r) * θ ^ 2 + r * (if e then 1 else 0) * θ

/-- Unmarked posterior operator `P_0 J(v) = x J(v₁) + (1 - x) J(v₀)` from Lemma 4.2 with `σ = 0`,
omitting zero-probability branches. -/
noncomputable def unmarkedPosteriorOp (J : ℝ → ℝ) (t x Z v : ℝ) : ℝ :=
  if x = 0 then J (v - (Z - t * (1 - v)))
  else if x = 1 then J (v + (Z - t * (1 - v)))
  else
    x * J (v + (Z - t * (1 - v)) / x) +
      (1 - x) * J (v - (Z - t * (1 - v)) / (1 - x))

/-- Unmarked reduced score expression (34) at `b = κ t` with control `Z_η` (paper p.37). -/
noncomputable def score34 (κ η : ℝ) (J : ℝ → ℝ) (t x v : ℝ) : ℝ :=
  let Z := smoothedControl t x η (1 - v)
  κ * J v - (1 - κ * t) * ((unmarkedPosteriorOp J t x Z v - J v) / t)

/-- Candidate predecessor masses at fixed `t` (Appendix B.2, p.38):
`0, W, η t, a_hat W, (1 - a_hat) W`, and `t v_j / (1 - v_j)` for `0 < j < N` with `η t < x ≤ W`. -/
def candPos (t η a_hat : ℝ) : Set ℝ :=
  {0, 1 - t, η * t, a_hat * (1 - t), (1 - a_hat) * (1 - t)} ∪
    { x : ℝ | ∃ j : ℕ, 0 < j ∧ j < meshN ∧
      x = t * meshPoint j / (1 - meshPoint j) ∧ η * t < x ∧ x ≤ 1 - t }

/-- Interior cuts of `t` at `v_j` and `c₀(1 - v_j) / (v_j + c₀(1 - v_j))` for `c₀ ∈ {a_hat, 1 - a_hat}`
and `0 < j < N` (Appendix B.2, p.38). -/
def tCuts (a_hat : ℝ) : Set ℝ :=
  { c : ℝ | ∃ j : ℕ, 0 < j ∧ j < meshN ∧
    let vj := meshPoint j
    c = vj ∨
      c = a_hat * (1 - vj) / (vj + a_hat * (1 - vj)) ∨
      c = (1 - a_hat) * (1 - vj) / (vj + (1 - a_hat) * (1 - vj)) }

/-- Index of the candidate predecessor-mass path formulas as functions of `t`. -/
inductive PathKind
  | zero
  | whole
  | eta
  | width
  | oneSubWidth
  | mesh (j : ℕ)

/-- Value of candidate predecessor path `pk` at `t`. -/
noncomputable def pathFn (η a_hat : ℝ) : PathKind → ℝ → ℝ
  | .zero => fun _ => 0
  | .whole => fun t => 1 - t
  | .eta => fun t => η * t
  | .width => fun t => a_hat * (1 - t)
  | .oneSubWidth => fun t => (1 - a_hat) * (1 - t)
  | .mesh j => fun t => t * meshPoint j / (1 - meshPoint j)

/-- Predicate expressing that candidate path `pk` is active at `t`. -/
def isActivePath (t η : ℝ) : PathKind → Prop
  | .mesh j =>
    0 < j ∧ j < meshN ∧
      η * t < t * meshPoint j / (1 - meshPoint j) ∧
      t * meshPoint j / (1 - meshPoint j) ≤ 1 - t
  | _ => True

/-- Outward rounding down in units of `10⁻¹⁰` (Appendix C). -/
noncomputable def roundOutwardLeft (x : ℝ) : ℝ :=
  (⌊x * (10 : ℝ) ^ 10⌋ : ℝ) / (10 : ℝ) ^ 10

/-- Outward rounding up in units of `10⁻¹⁰` (Appendix C). -/
noncomputable def roundOutwardRight (x : ℝ) : ℝ :=
  (⌈x * (10 : ℝ) ^ 10⌉ : ℝ) / (10 : ℝ) ^ 10

end ClmB2PredecessorPaths

/-- Claim B.2.3 (paper p.38). Exactly the paper's statement, as a Prop. -/
def S_clm_b2_predecessor_paths : Prop :=
  ∀ (t_lo t_hi κ η a_hat : ℝ)
    (ht_lo : 0 ≤ t_lo) (ht_lt : t_lo < t_hi) (ht_hi : t_hi ≤ ClmB2PredecessorPaths.M)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hη0 : 0 ≤ η) (ha0 : 0 ≤ a_hat) (ha_half : a_hat ≤ 1 / 2)
    (hη_lt : 0 < η → η * t_hi < a_hat * (1 - t_hi))
    (ha_upper : 0 < a_hat → a_hat ≤ 1 - ClmB2PredecessorPaths.M / (1 - t_hi))
    (ha_grid : ∃ n : ℤ, a_hat = (n : ℝ) / (10 : ℝ) ^ 10),
    -- (1) Tail-multiplier lower bound per class and bit
    (∀ (t : ℝ) (ht_mem : t ∈ Set.Icc t_lo t_hi) (ht_pos : 0 < t)
      (m : ℕ) (d : Fin m → ℝ)
      (hd_nonneg : ∀ j : Fin m, 0 ≤ d j)
      (hd_le : ∀ j : Fin m, d j ≤ ClmB2PredecessorPaths.M)
      (hd_sum : ∑ j : Fin m, d j = 1 - t)
      (B : Option (Fin m))
      (J : ℝ → ℝ) (hJ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) J)
      (hJ_cont : ContinuousOn J (Set.Icc (0 : ℝ) 1))
      {Ω_aux : Type*} [MeasurableSpace Ω_aux]
      (P_aux : MeasureTheory.Measure Ω_aux) [MeasureTheory.IsProbabilityMeasure P_aux]
      (v : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ)
      (hv_meas : Measurable v) (hv_mem : ∀ ω, v ω ∈ Set.Icc (0 : ℝ) 1),
      let W : ℝ := 1 - t
      let d_B : ℝ := match B with | some j => d j | none => 0
      let μ : ℝ := d_B / W
      let P_base : MeasureTheory.Measure (ℝ × (Option (Fin m) → ℝ) × Ω_aux) :=
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          ((MeasureTheory.Measure.pi (fun _ : Option (Fin m) =>
            MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))).prod P_aux)
      let x : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ := fun ω =>
        ∑ j : Fin m, if ω.2.1 (some j) < ω.1 then d j else 0
      let z : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ := fun ω => x ω / W
      let bit : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → Bool := fun ω =>
        match B with
        | some j => decide (ω.2.1 (some j) < ω.1)
        | none => decide (ω.2.1 none < ω.1)
      let τ : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → Fin 4 := fun ω =>
        ClmB2PredecessorPaths.keyClassOfKey ω.1
      let s34 := fun ω => ClmB2PredecessorPaths.score34 κ η J t (x ω) (v ω)
      (∀ (α β : Fin 4 → Bool → ℝ),
        (∀ c e, 0 ≤ α c e ∧ 0 ≤ β c e) →
        ∀ (c : Fin 4) (e : Bool),
          let P_ce := ProbabilityTheory.cond P_base {ω | τ ω = c ∧ bit ω = e}
          (∫ ω, (s34 ω + α c e * ClmB2PredecessorPaths.tailL a_hat (z ω) +
              β c e * ClmB2PredecessorPaths.tailD a_hat (z ω)) ∂P_ce) -
            (α c e * ∫ ω, ClmB2PredecessorPaths.tailBoundL a_hat μ ω.1 e ∂P_ce +
             β c e * ∫ ω, ClmB2PredecessorPaths.tailBoundD a_hat μ ω.1 e ∂P_ce) ≤
            ∫ ω, s34 ω ∂P_ce) ∧
      (∀ (q : ℝ) (hq : 0 ≤ q) (c_L c_D : Fin 4 → Bool → ℕ),
        let α : Fin 4 → Bool → ℝ := fun c e =>
          if a_hat = 0 then 0 else (c_L c e : ℝ) * (10 : ℝ)⁻¹ ^ 4 * min q (18 / 100)
        let β : Fin 4 → Bool → ℝ := fun c e =>
          if a_hat = 0 then 0 else (c_D c e : ℝ) * (10 : ℝ)⁻¹ ^ 4 * min q (18 / 100)
        (∀ c e, 0 ≤ α c e ∧ 0 ≤ β c e) ∧
        (a_hat = 0 → ∀ c e, α c e = 0 ∧ β c e = 0) ∧
        ∀ (c : Fin 4) (e : Bool),
          let P_ce := ProbabilityTheory.cond P_base {ω | τ ω = c ∧ bit ω = e}
          (∫ ω, (s34 ω + α c e * ClmB2PredecessorPaths.tailL a_hat (z ω) +
              β c e * ClmB2PredecessorPaths.tailD a_hat (z ω)) ∂P_ce) -
            (α c e * ∫ ω, ClmB2PredecessorPaths.tailBoundL a_hat μ ω.1 e ∂P_ce +
             β c e * ∫ ω, ClmB2PredecessorPaths.tailBoundD a_hat μ ω.1 e ∂P_ce) ≤
            ∫ ω, s34 ω ∂P_ce)) ∧
    -- (2) Candidate positions at fixed `t`, concavity between consecutive positions, and `Z_η = Z_0`
    (∀ (t : ℝ), t ∈ Set.Icc t_lo t_hi → 0 < t →
      let W : ℝ := 1 - t
      let pos := ClmB2PredecessorPaths.candPos t η a_hat
      (∀ x ∈ pos, x ∈ Set.Icc (0 : ℝ) W) ∧
      (∀ x_a x_b : ℝ, x_a ∈ pos → x_b ∈ pos → x_a < x_b →
        (∀ p ∈ pos, p ≤ x_a ∨ x_b ≤ p) →
        (∀ v ∈ Set.Icc (0 : ℝ) 1,
          ∃ c₀ c₁ : ℝ, ∀ x ∈ Set.Icc x_a x_b,
            smoothedControl t x η (1 - v) = c₀ * x + c₁) ∧
        (∃ aL bL : ℝ, ∀ x ∈ Set.Icc x_a x_b,
          ClmB2PredecessorPaths.tailL a_hat (x / W) = aL * x + bL) ∧
        (∃ aD bD : ℝ, ∀ x ∈ Set.Icc x_a x_b,
          ClmB2PredecessorPaths.tailD a_hat (x / W) = aD * x + bD) ∧
        (∀ (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1)
          (J : ℝ → ℝ) (hJ : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) J)
          (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β),
          ConcaveOn ℝ (Set.Icc x_a x_b) (fun x =>
            ClmB2PredecessorPaths.score34 κ η J t x v +
              α * ClmB2PredecessorPaths.tailL a_hat (x / W) +
              β * ClmB2PredecessorPaths.tailD a_hat (x / W)))) ∧
      (∀ x ∈ pos, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        smoothedControl t x η r = basicControl t x r)) ∧
    -- (3) Cuts of `t` keep all formulas fixed on each piece `[t₀, t₁]`
    (∀ (t₀ t₁ : ℝ), t_lo ≤ t₀ → t₀ < t₁ → t₁ ≤ t_hi →
      Disjoint (Set.Ioo t₀ t₁) (ClmB2PredecessorPaths.tCuts a_hat) →
      (∀ t ∈ Set.Ioc t₀ t₁, ∀ j : ℕ, 0 < j → j < meshN →
        ((η * t < t * meshPoint j / (1 - meshPoint j) ∧
            t * meshPoint j / (1 - meshPoint j) ≤ 1 - t) ↔
          (η * t₁ < t₁ * meshPoint j / (1 - meshPoint j) ∧
            t₁ * meshPoint j / (1 - meshPoint j) ≤ 1 - t₁))) ∧
      (∀ pk₁ pk₂ : ClmB2PredecessorPaths.PathKind,
        ClmB2PredecessorPaths.isActivePath t₁ η pk₁ →
        ClmB2PredecessorPaths.isActivePath t₁ η pk₂ →
        (∀ t ∈ Set.Icc t₀ t₁,
          ClmB2PredecessorPaths.pathFn η a_hat pk₁ t ≤
            ClmB2PredecessorPaths.pathFn η a_hat pk₂ t) ∨
        (∀ t ∈ Set.Icc t₀ t₁,
          ClmB2PredecessorPaths.pathFn η a_hat pk₂ t ≤
            ClmB2PredecessorPaths.pathFn η a_hat pk₁ t)) ∧
      (∀ pk : ClmB2PredecessorPaths.PathKind,
        ClmB2PredecessorPaths.isActivePath t₁ η pk →
        let p := ClmB2PredecessorPaths.pathFn η a_hat pk
        (∀ v ∈ Set.Icc (0 : ℝ) 1, ∃ a₀ b₀ : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
          smoothedControl t (p t) η (1 - v) = a₀ * t + b₀) ∧
        ((∀ t ∈ Set.Icc t₀ t₁, p t / (1 - t) ≤ a_hat) ∨
          (∀ t ∈ Set.Icc t₀ t₁, a_hat ≤ p t / (1 - t))) ∧
        ((∀ t ∈ Set.Icc t₀ t₁, p t / (1 - t) ≤ 1 - a_hat) ∨
          (∀ t ∈ Set.Icc t₀ t₁, 1 - a_hat ≤ p t / (1 - t))))) ∧
    -- (4) Convexity of Jensen gap, endpoint ratio bounds, `1 - κ t` bound, and `x/W` outward rounding
    (∀ (t₀ t₁ : ℝ), t_lo ≤ t₀ → t₀ < t₁ → t₁ ≤ t_hi →
      ∀ (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1)
        (J : ℝ → ℝ) (hJ : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) J)
        (x Z : ℝ → ℝ)
        (hx_aff : ∃ aₓ bₓ : ℝ, ∀ t ∈ Set.Icc t₀ t₁, x t = aₓ * t + bₓ)
        (hZ_aff : ∃ a_Z b_Z : ℝ, ∀ t ∈ Set.Icc t₀ t₁, Z t = a_Z * t + b_Z)
        (h_x_bounds : ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ x t ∧ x t ≤ 1 - t)
        (h_Z_bounds : ∀ t ∈ Set.Icc t₀ t₁,
          t * (1 - v) ≤ Z t ∧ Z t ≤ min t ((x t + t) * (1 - v))),
        let gap : ℝ → ℝ := fun t => ClmB2PredecessorPaths.unmarkedPosteriorOp J t (x t) (Z t) v - J v
        let z : ℝ → ℝ := fun t => x t / (1 - t)
        let zMin : ℝ := min (z t₀) (z t₁)
        let zMax : ℝ := max (z t₀) (z t₁)
        let zL : ℝ := ClmB2PredecessorPaths.roundOutwardLeft zMin
        let zR : ℝ := ClmB2PredecessorPaths.roundOutwardRight zMax
        ConvexOn ℝ (Set.Icc t₀ t₁) gap ∧
        (∀ t ∈ Set.Icc t₀ t₁, 0 ≤ gap t) ∧
        (t₀ = 0 → gap 0 = 0 ∧ ∀ t ∈ Set.Ioc t₀ t₁, gap t / t ≤ gap t₁ / t₁) ∧
        (0 < t₀ → ∀ t ∈ Set.Icc t₀ t₁, gap t / t ≤ max (gap t₀ / t₀) (gap t₁ / t₁)) ∧
        (∀ t ∈ Set.Icc t₀ t₁, 1 - κ * t ≤ 1 - κ * t₀) ∧
        (MonotoneOn z (Set.Icc t₀ t₁) ∨ AntitoneOn z (Set.Icc t₀ t₁)) ∧
        (∀ t ∈ Set.Icc t₀ t₁, zMin ≤ z t ∧ z t ≤ zMax) ∧
        zL ≤ zMin ∧ zMax ≤ zR ∧
        (∀ bp ∈ ({a_hat, 1 - a_hat} : Set ℝ),
          ((∀ t ∈ Set.Icc t₀ t₁, z t ≤ bp) → zR ≤ bp) ∧
          ((∀ t ∈ Set.Icc t₀ t₁, bp ≤ z t) → bp ≤ zL)))

end UL
