import Mathlib
import UL.Def.def_4_1
import UL.Def.def_4_1_order
import UL.Def.def_5_2
import UL.Def.def_sec7_constants
set_option autoImplicit false

namespace UL

namespace ClmB1Cuts

/-- Uniform probability measure on `[0, 1]`. -/
noncomputable def u01 : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Rival weights for the single-rival list `[W]` with `W = 1 - t`. -/
def oneRivalWeights (t : ℝ) : Fin 1 → ℝ :=
  fun _ => 1 - t

/-- Rival weights for the two-rival list `r₀ = [min(M, W), (W - M)_+]` with `W = 1 - t`. -/
noncomputable def twoRivalWeights (t : ℝ) : Fin 2 → ℝ :=
  ![min sec7M (1 - t), max ((1 - t) - sec7M) 0]

/-- Exact rational integral `∫ θ in a..b, θ^k * (1 - θ)^m` via binomial expansion
(Appendix B.1, p. 37). -/
noncomputable def classPolyIntegral (a b : ℝ) (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    (-1 : ℝ) ^ j * (m.choose j : ℝ) * (b ^ (k + j + 1) - a ^ (k + j + 1)) /
      ((k + j + 1 : ℕ) : ℝ)

/-- An exposure-strip edge for marked continuation: either a constant exposure knot `q_m`
(`exposureKnot m`) or a clamped shifted exposure knot `max 0 (q_m - t)`
(Appendix A.2, p. 34; Appendix B.1, p. 37). -/
inductive MarkedStripEdge where
  | knot (m : Fin 12) : MarkedStripEdge
  | shifted (m : Fin 12) : MarkedStripEdge
  deriving DecidableEq

/-- Value of a marked exposure-strip edge at selection probability `t`. -/
noncomputable def MarkedStripEdge.eval : MarkedStripEdge → ℝ → ℝ
  | .knot m, _ => exposureKnot m
  | .shifted m, t => max 0 (exposureKnot m - t)

/-- Interior knot-difference cuts in `(0, Q)` for marked continuation exposure strips:
`q_j - q_i` for `0 ≤ i < j ≤ 11` (Appendix A.2, p. 34; Appendix B.1, p. 37). -/
def markedExposureCuts : Set ℝ :=
  { c ∈ Set.Ioo (0 : ℝ) maxExposure |
    ∃ i j : Fin 12, i < j ∧ c = exposureKnot j - exposureKnot i }

/-- A function `f : ℝ → ℝ → ℝ` is bilinear (biaffine) in `(λ, ξ)` on `[0, 1]²`:
`f(λ, ξ) = c₀₀ + c₁₀ λ + c₀₁ ξ + c₁₁ λ ξ` for all `λ, ξ ∈ [0, 1]`. -/
def IsBilinearOnUnitSquare (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ c₀₀ c₁₀ c₀₁ c₁₁ : ℝ,
    ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
      f lam xi = c₀₀ + c₁₀ * lam + c₀₁ * xi + c₁₁ * lam * xi

/-- Interior `t`-cuts on `(0, 1)` for one rival `[W]`: `{v_j | 0 < j < N}` (Appendix B.1, p. 37). -/
def unmarkedSingleCuts : Set ℝ :=
  { c ∈ Set.Ioo (0 : ℝ) 1 | ∃ j : ℕ, 0 < j ∧ j < meshN ∧ c = meshPoint j }

/-- Interior `t`-cuts on `(0, 1 - M)` for two rivals `r₀`:
`v_j`, `M(1 - v_j)/v_j`, and `(1 - M)v_j` for `0 < j < N` (Appendix B.1, p. 37). -/
def unmarkedTwoCuts : Set ℝ :=
  { c ∈ Set.Ioo (0 : ℝ) (1 - sec7M) |
    ∃ j : ℕ, 0 < j ∧ j < meshN ∧
      (c = meshPoint j ∨ c = sec7M * (1 - meshPoint j) / meshPoint j ∨
        c = (1 - sec7M) * meshPoint j) }

/-- The marked terminal test at `(t, b) = (M, 1)` on the single-rival list `[1 - M]`
with basic control `Z₀`, target ratio `γ`, and the listed rival serving as the old rival
(Section 7.3, p. 21; Appendix B.1, p. 37). -/
def singleTerminalM1Passes (γ : ℝ) (T : CostTable) (q X : ℝ) : Prop :=
  ∀ p : Fin 4 → Fin 2 → Fin (meshN + 1) → ℝ,
    (∀ τ e k, 0 ≤ p τ e k) →
    (∀ τ e, ∑ k : Fin (meshN + 1), p τ e k = 1) →
    (∀ τ e, ∑ k : Fin (meshN + 1), p τ e k * meshPoint k.val ∈ Set.Icc X (min 1 q)) →
    0 ≤ ∑ τ : Fin 4, ∑ e : Fin 2,
      classPolyIntegral (keyCutPoint τ.castSucc) (keyCutPoint τ.succ)
        (if e = 1 then 1 else 0) (if e = 1 then 0 else 1) *
        ∑ k : Fin (meshN + 1), p τ e k *
          (basicControl sec7M (if e = 1 then 1 - sec7M else 0) (1 - meshPoint k.val) - γ +
            (T.eval τ e q (meshPoint k.val) - T.evalBaseline q * X))

end ClmB1Cuts

/-- Claim B.1.1 (paper p.37). Exactly the paper's statement, as a Prop. -/
def S_clm_b1_cuts : Prop :=
  -- (1) Exact joint law by conditioning on `θ` and integrating subset probabilities over key classes
  -- (applying in particular to `[W]` (`n = 1`) and `r₀` (`n = 2`))
  (∀ (n : ℕ) (w : Fin n → ℝ),
    let P_n : MeasureTheory.Measure (ℝ × (Fin n → ℝ)) :=
      ClmB1Cuts.u01.prod (MeasureTheory.Measure.pi (fun _ : Fin n => ClmB1Cuts.u01))
    let P_ext : MeasureTheory.Measure (ℝ × (Fin (n + 1) → ℝ)) :=
      ClmB1Cuts.u01.prod (MeasureTheory.Measure.pi (fun _ : Fin (n + 1) => ClmB1Cuts.u01))
    -- Conditional independence given `θ ∈ [0, 1]`
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ S : Finset (Fin n),
      (MeasureTheory.Measure.pi (fun _ : Fin n => ClmB1Cuts.u01)).real
        { φ : Fin n → ℝ | ∀ r : Fin n, φ r < θ ↔ r ∈ S } =
        θ ^ S.card * (1 - θ) ^ (n - S.card)) ∧
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ S : Finset (Fin n), ∀ e : Bool,
      (MeasureTheory.Measure.pi (fun _ : Fin (n + 1) => ClmB1Cuts.u01)).real
        { φ : Fin (n + 1) → ℝ |
          (∀ r : Fin n, φ r.castSucc < θ ↔ r ∈ S) ∧ (φ (Fin.last n) < θ ↔ e = true) } =
        θ ^ (S.card + if e then 1 else 0) * (1 - θ) ^ (n - S.card + if e then 0 else 1)) ∧
    -- Exact class-integrated subset probabilities (listed rivals vs extra independent rival)
    (∀ c : Fin 4, ∀ S : Finset (Fin n),
      let a := keyCutPoint c.castSucc
      let b := keyCutPoint c.succ
      P_n.real { p : ℝ × (Fin n → ℝ) |
        keyClassOfKey p.1 = c ∧ (∀ r : Fin n, p.2 r < p.1 ↔ r ∈ S) } =
        ∫ θ in a..b, θ ^ S.card * (1 - θ) ^ (n - S.card) ∧
      (∫ θ in a..b, θ ^ S.card * (1 - θ) ^ (n - S.card)) =
        ClmB1Cuts.classPolyIntegral a b S.card (n - S.card)) ∧
    (∀ c : Fin 4, ∀ S : Finset (Fin n), ∀ e : Bool,
      let a := keyCutPoint c.castSucc
      let b := keyCutPoint c.succ
      P_ext.real { p : ℝ × (Fin (n + 1) → ℝ) |
        keyClassOfKey p.1 = c ∧
        (∀ r : Fin n, p.2 r.castSucc < p.1 ↔ r ∈ S) ∧
        (p.2 (Fin.last n) < p.1 ↔ e = true) } =
        ∫ θ in a..b,
          θ ^ (S.card + if e then 1 else 0) * (1 - θ) ^ (n - S.card + if e then 0 else 1) ∧
      (∫ θ in a..b,
        θ ^ (S.card + if e then 1 else 0) * (1 - θ) ^ (n - S.card + if e then 0 else 1)) =
        ClmB1Cuts.classPolyIntegral a b
          (S.card + if e then 1 else 0) (n - S.card + if e then 0 else 1)) ∧
    -- Exact joint law expectations over `(τ, x, I_B)` by subset enumeration
    (∀ (r₀ : Fin n) (g : Fin 4 → ℝ → Fin 2 → ℝ),
      ∫ p : ℝ × (Fin n → ℝ),
        g (keyClassOfKey p.1)
          (∑ r : Fin n, if p.2 r < p.1 then w r else 0)
          (if p.2 r₀ < p.1 then (1 : Fin 2) else 0) ∂P_n =
      ∑ c : Fin 4, ∑ S : Finset (Fin n),
        ClmB1Cuts.classPolyIntegral (keyCutPoint c.castSucc)
          (keyCutPoint c.succ) S.card (n - S.card) *
          g c (∑ r ∈ S, w r) (if r₀ ∈ S then 1 else 0)) ∧
    (∀ (g : Fin 4 → ℝ → Fin 2 → ℝ),
      ∫ p : ℝ × (Fin (n + 1) → ℝ),
        g (keyClassOfKey p.1)
          (∑ r : Fin n, if p.2 r.castSucc < p.1 then w r else 0)
          (if p.2 (Fin.last n) < p.1 then (1 : Fin 2) else 0) ∂P_ext =
      ∑ c : Fin 4, ∑ S : Finset (Fin n), ∑ e : Bool,
        ClmB1Cuts.classPolyIntegral (keyCutPoint c.castSucc)
          (keyCutPoint c.succ)
          (S.card + if e then 1 else 0) (n - S.card + if e then 0 else 1) *
          g c (∑ r ∈ S, w r) (if e then 1 else 0))) ∧
  -- Subset predecessor masses for `[W]` and `r₀`
  (∀ t : ℝ,
    { x : ℝ | ∃ S : Finset (Fin 1), x = ∑ r ∈ S, ClmB1Cuts.oneRivalWeights t r } = {0, 1 - t} ∧
    (∑ r ∈ (∅ : Finset (Fin 2)), ClmB1Cuts.twoRivalWeights t r = 0) ∧
    (∑ r ∈ (Finset.univ : Finset (Fin 2)), ClmB1Cuts.twoRivalWeights t r = 1 - t) ∧
    (∑ r ∈ ({0} : Finset (Fin 2)), ClmB1Cuts.twoRivalWeights t r = min sec7M (1 - t)) ∧
    (∑ r ∈ ({1} : Finset (Fin 2)), ClmB1Cuts.twoRivalWeights t r =
      max (1 - t - sec7M) 0) ∧
    (t ≤ 1 - sec7M →
      { x : ℝ | ∃ S : Finset (Fin 2), x = ∑ r ∈ S, ClmB1Cuts.twoRivalWeights t r } =
        {0, 1 - t, sec7M, 1 - t - sec7M}) ∧
    (1 - sec7M ≤ t →
      { x : ℝ | ∃ S : Finset (Fin 2), x = ∑ r ∈ S, ClmB1Cuts.twoRivalWeights t r } =
        {0, 1 - t})) ∧
  -- (2a) Marked continuation: exposure strips as in Appendix A (`{q_j} ∪ {max 0 (q_j - t)}`)
  ((∃ (K₀ : ℕ) (tPts : Fin (K₀ + 1) → ℝ),
     StrictMono tPts ∧ tPts 0 = 0 ∧ tPts (Fin.last K₀) = maxExposure ∧
     (∀ c : ℝ, c ∈ ClmB1Cuts.markedExposureCuts ↔
       ∃ k : Fin (K₀ + 1), 0 < (k : ℕ) ∧ (k : ℕ) < K₀ ∧ tPts k = c) ∧
     (∀ k : Fin K₀,
       Disjoint (Set.Ioo (tPts k.castSucc) (tPts k.succ)) ClmB1Cuts.markedExposureCuts)) ∧
   (∀ t₀ t₁ : ℝ, 0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ maxExposure →
     Disjoint (Set.Ioo t₀ t₁) ClmB1Cuts.markedExposureCuts →
     (∀ e : ClmB1Cuts.MarkedStripEdge,
       (∃ α β : ℝ, ∀ t ∈ Set.Icc t₀ t₁, e.eval t = α * t + β) ∧
       (∀ t ∈ Set.Icc t₀ t₁, e.eval t ∈ Set.Icc (0 : ℝ) maxExposure)) ∧
     (∀ e₁ e₂ : ClmB1Cuts.MarkedStripEdge,
       (∀ t ∈ Set.Icc t₀ t₁, e₁.eval t ≤ e₂.eval t) ∨
       (∀ t ∈ Set.Icc t₀ t₁, e₂.eval t ≤ e₁.eval t)) ∧
     (∃ (K : ℕ) (edges : Fin (K + 1) → ClmB1Cuts.MarkedStripEdge),
       0 < K ∧
       (∀ t ∈ Set.Icc t₀ t₁, (edges 0).eval t = 0) ∧
       (∀ t ∈ Set.Icc t₀ t₁, (edges (Fin.last K)).eval t = maxExposure) ∧
       (∀ k : Fin K,
         (∀ t ∈ Set.Icc t₀ t₁, (edges k.castSucc).eval t ≤ (edges k.succ).eval t) ∧
         ((edges k.castSucc).eval ((t₀ + t₁) / 2) < (edges k.succ).eval ((t₀ + t₁) / 2))) ∧
       (∀ e : ClmB1Cuts.MarkedStripEdge,
         ∃ k : Fin (K + 1), ∀ t ∈ Set.Icc t₀ t₁, e.eval t = (edges k).eval t) ∧
       (∀ t ∈ Set.Icc t₀ t₁, ∀ q ∈ Set.Icc (0 : ℝ) maxExposure,
         ∃ k : Fin K, q ∈ Set.Icc ((edges k.castSucc).eval t) ((edges k.succ).eval t)) ∧
       (0 < t₁ → ∃ k : Fin K,
         ∀ t ∈ Set.Icc t₀ t₁, maxExposure - t ≤ (edges k.castSucc).eval t)) ∧
     (∀ q₀ q₁ : ClmB1Cuts.MarkedStripEdge,
       (∀ t ∈ Set.Icc t₀ t₁, q₀.eval t ≤ q₁.eval t) →
       (∀ e : ClmB1Cuts.MarkedStripEdge,
         (∀ t ∈ Set.Icc t₀ t₁, e.eval t ≤ q₀.eval t) ∨
         (∀ t ∈ Set.Icc t₀ t₁, q₁.eval t ≤ e.eval t)) →
       let t_interp : ℝ → ℝ := fun lam => (1 - lam) * t₀ + lam * t₁
       let q_interp : ℝ → ℝ → ℝ := fun lam xi =>
         (1 - xi) * q₀.eval (t_interp lam) + xi * q₁.eval (t_interp lam)
       let q_next : ℝ → ℝ → ℝ := fun lam xi =>
         min maxExposure (q_interp lam xi + t_interp lam)
       (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
         q_interp lam xi ∈ Set.Icc (0 : ℝ) maxExposure ∧
         q_next lam xi ∈ Set.Icc (0 : ℝ) maxExposure) ∧
       (∃ m₀ : Fin 11, ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
         q_interp lam xi ∈ Set.Icc (exposureKnot m₀.castSucc) (exposureKnot m₀.succ)) ∧
       (∃ m₁ : Fin 11, ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
         q_next lam xi ∈ Set.Icc (exposureKnot m₁.castSucc) (exposureKnot m₁.succ)) ∧
       ClmB1Cuts.IsBilinearOnUnitSquare q_interp ∧
       ClmB1Cuts.IsBilinearOnUnitSquare q_next ∧
       ((∀ t_val ∈ Set.Icc t₀ t₁, maxExposure - t_val ≤ q₀.eval t_val) →
         ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1, q_next lam xi = maxExposure) ∧
       (∀ (T : CostTable) (τ : Fin 4) (e : Fin 2) (v : ℝ),
         ClmB1Cuts.IsBilinearOnUnitSquare (fun lam xi => T.eval τ e (q_interp lam xi) v) ∧
         ClmB1Cuts.IsBilinearOnUnitSquare (fun lam xi => T.eval τ e (q_next lam xi) v) ∧
         ClmB1Cuts.IsBilinearOnUnitSquare (fun lam xi => T.evalBaseline (q_interp lam xi)) ∧
         ClmB1Cuts.IsBilinearOnUnitSquare (fun lam xi => T.evalBaseline (q_next lam xi)))))) ∧
  -- (2b) Unmarked tests: splitting only at exposure knots and interior `t`-cuts
  -- Unmarked exposure update leaves `q` fixed and table entries affine on each knot interval
  ((∀ q ∈ Set.Icc (0 : ℝ) maxExposure, ∀ t : ℝ, min maxExposure (q + 0 * t) = q) ∧
   (∀ q ∈ Set.Icc (0 : ℝ) maxExposure,
     ∃ m : Fin 11, q ∈ Set.Icc (exposureKnot m.castSucc) (exposureKnot m.succ)) ∧
   (∀ (m : Fin 11) (T : CostTable) (τ : Fin 4) (e : Fin 2) (v : ℝ),
     let q : ℝ → ℝ := fun xi => (1 - xi) * exposureKnot m.castSucc + xi * exposureKnot m.succ
     (∃ aF bF : ℝ, ∀ xi ∈ Set.Icc (0 : ℝ) 1, T.eval τ e (q xi) v = aF + bF * xi) ∧
     (∃ aa ba : ℝ, ∀ xi ∈ Set.Icc (0 : ℝ) 1, T.evalBaseline (q xi) = aa + ba * xi))) ∧
  -- Partition of `[0, 1]` and `[0, 1 - M]` by interior `t`-cuts
  (∃ (K₁ : ℕ) (pts₁ : Fin (K₁ + 1) → ℝ),
    StrictMono pts₁ ∧ pts₁ 0 = 0 ∧ pts₁ (Fin.last K₁) = 1 ∧
    (∀ c : ℝ, c ∈ ClmB1Cuts.unmarkedSingleCuts ↔
      ∃ k : Fin (K₁ + 1), 0 < (k : ℕ) ∧ (k : ℕ) < K₁ ∧ pts₁ k = c) ∧
    (∀ k : Fin K₁, Disjoint (Set.Ioo (pts₁ k.castSucc) (pts₁ k.succ)) ClmB1Cuts.unmarkedSingleCuts)) ∧
  (∃ (K₂ : ℕ) (pts₂ : Fin (K₂ + 1) → ℝ),
    StrictMono pts₂ ∧ pts₂ 0 = 0 ∧ pts₂ (Fin.last K₂) = 1 - sec7M ∧
    (∀ c : ℝ, c ∈ ClmB1Cuts.unmarkedTwoCuts ↔
      ∃ k : Fin (K₂ + 1), 0 < (k : ℕ) ∧ (k : ℕ) < K₂ ∧ pts₂ k = c) ∧
    (∀ k : Fin K₂, Disjoint (Set.Ioo (pts₂ k.castSucc) (pts₂ k.succ)) ClmB1Cuts.unmarkedTwoCuts)) ∧
  -- On every cut-free segment of `t`, every breakpoint value (and `Z₀`) is affine in `t`
  (∀ t₀ t₁ : ℝ, 0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ 1 →
    Disjoint (Set.Ioo t₀ t₁) ClmB1Cuts.unmarkedSingleCuts →
    ∀ x ∈ ({fun _ : ℝ => (0 : ℝ), fun t : ℝ => 1 - t} : Set (ℝ → ℝ)),
      (∀ k : Fin (meshN + 1), ∃ α β : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
        basicControl t (x t) (1 - meshPoint k.val) = α * t + β) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ∃ α β : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
        basicControl t (x t) r = α * t + β)) ∧
  (∀ t₀ t₁ : ℝ, 0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ 1 - sec7M →
    Disjoint (Set.Ioo t₀ t₁) ClmB1Cuts.unmarkedTwoCuts →
    ∀ x ∈ ({fun _ : ℝ => (0 : ℝ), fun t : ℝ => 1 - t,
            fun _ : ℝ => sec7M, fun t : ℝ => 1 - t - sec7M} : Set (ℝ → ℝ)),
      (∀ k : Fin (meshN + 1), ∃ α β : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
        basicControl t (x t) (1 - meshPoint k.val) = α * t + β) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1, ∃ α β : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
        basicControl t (x t) r = α * t + β)) ∧
  -- (3) Terminal test: listed rival as old rival and sufficiency of `t = M, b = 1`
  (∀ (T : CostTable), T.Valid →
    ∀ (q : ℝ), q ∈ Set.Icc (0 : ℝ) maxExposure →
    ∀ (X : ℝ), X ∈ Set.Icc (1 - Real.exp (-q)) (min 1 q) →
      -- Unmarked terminal test (`σ = 0, s = 0`) holds unconditionally
      (∀ (b : ℝ), 0 ≤ b →
        ∀ (m : ℕ) (d : Fin m → ℝ),
          (∀ j : Fin m, 0 ≤ d j) →
          ∀ {Ω_aux : Type*} [MeasurableSpace Ω_aux]
            (P_aux : MeasureTheory.Measure Ω_aux) [MeasureTheory.IsProbabilityMeasure P_aux]
            (v : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ),
            Measurable v →
            (∀ ω, ∃ k : Fin (meshN + 1), v ω = meshPoint k.val) →
            (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ φ : Option (Fin m) → ℝ,
              (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) →
              ∫ ω_aux, v (θ, φ, ω_aux) ∂P_aux ∈ Set.Icc X (min 1 q)) →
            let P : MeasureTheory.Measure (ℝ × (Option (Fin m) → ℝ) × Ω_aux) :=
              ClmB1Cuts.u01.prod ((MeasureTheory.Measure.pi (fun _ : Option (Fin m) => ClmB1Cuts.u01)).prod P_aux)
            0 ≤ b * (Finset.univ.sup' Finset.univ_nonempty (fun A : Option (Fin m) =>
              ∫ ω, T.eval (keyClassOfKey ω.1)
                (if ω.2.1 A < ω.1 then 1 else 0) q (v ω) ∂P) -
              T.evalBaseline q * X)) ∧
      -- Marked terminal test (`σ = 1, s = 0`) at `(t, b) = (M, 1)` on `[1 - M]` with listed old rival
      -- implies the marked terminal test for all `γ : ℝ`, `t ∈ (0, 1]`, `b ∈ [0, min(1, t/M)]`,
      -- rival lists, and controls
      (∀ (γ : ℝ), ClmB1Cuts.singleTerminalM1Passes γ T q X →
        ∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
        ∀ (b : ℝ), b ∈ Set.Icc (0 : ℝ) (min 1 (t / sec7M)) →
        ∀ (m : ℕ) (d : Fin m → ℝ),
          (∀ j : Fin m, 0 ≤ d j) →
          (∑ j : Fin m, d j = 1 - t) →
          ∀ (Z : ℝ → (Option (Fin m) → ℝ) → ℝ → ℝ),
            let x : ℝ → (Option (Fin m) → ℝ) → ℝ := fun θ φ =>
              ∑ j : Fin m, if φ (some j) < θ then d j else 0
            (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ φ : Option (Fin m) → ℝ,
              (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) → IsControl t (x θ φ) (Z θ φ)) →
            (∀ k : Fin (meshN + 1),
              Measurable (fun p : ℝ × (Option (Fin m) → ℝ) => Z p.1 p.2 (1 - meshPoint k.val))) →
            (0 < 1 - t →
              ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ φ : Option (Fin m) → ℝ,
              (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) →
              ∀ k : Fin (meshN + 1),
                (1 - x θ φ / (1 - t)) * basicControl t 0 (1 - meshPoint k.val) +
                (x θ φ / (1 - t)) * basicControl t (1 - t) (1 - meshPoint k.val) ≤
                  Z θ φ (1 - meshPoint k.val)) →
            ∀ {Ω_aux : Type*} [MeasurableSpace Ω_aux]
              (P_aux : MeasureTheory.Measure Ω_aux) [MeasureTheory.IsProbabilityMeasure P_aux]
              (v : (ℝ × (Option (Fin m) → ℝ) × Ω_aux) → ℝ),
              Measurable v →
              (∀ ω, ∃ k : Fin (meshN + 1), v ω = meshPoint k.val) →
              (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ φ : Option (Fin m) → ℝ,
                (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) →
                ∫ ω_aux, v (θ, φ, ω_aux) ∂P_aux ∈ Set.Icc X (min 1 q)) →
              let P : MeasureTheory.Measure (ℝ × (Option (Fin m) → ℝ) × Ω_aux) :=
                ClmB1Cuts.u01.prod ((MeasureTheory.Measure.pi (fun _ : Option (Fin m) => ClmB1Cuts.u01)).prod P_aux)
              0 ≤ (∫ ω, Z ω.1 ω.2.1 (1 - v ω) ∂P - γ * b) +
                b * (Finset.univ.sup' Finset.univ_nonempty (fun A : Option (Fin m) =>
                  ∫ ω, T.eval (keyClassOfKey ω.1)
                    (if ω.2.1 A < ω.1 then 1 else 0) q (v ω) ∂P) -
                  T.evalBaseline q * X)))

end UL
