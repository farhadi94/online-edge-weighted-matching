import UL.Stmt.clm_e1
set_option autoImplicit false

namespace UL.Proof_clm_e1

/-- Exact numerator (over `arcDen0 = 20000`) of `ℙ(τ(i) = τ ∧ I_B = e)` for two i.i.d.
`Uniform([0, 1])` keys `θ_i, θ_B`. -/
def arcW0 : Fin 4 → Fin 2 → ℕ
  | 0, 0 => 1719
  | 0, 1 => 81
  | 1, 0 => 2505
  | 1, 1 => 495
  | 2, 0 => 3276
  | 2, 1 => 1924
  | 3, 0 => 2500
  | 3, 1 => 7500

def arcDen0 : ℕ := 20000

/-- Exact numerator (over `arcDen1 = 3000000`) of `ℙ(τ(i) = τ ∧ I_B = eB ∧ I_{r₁} = pos)`
for three i.i.d. `Uniform([0, 1])` keys `θ_i, θ_B, θ_{r₁}`. -/
def arcW1 : Fin 4 → Fin 2 → Fin 2 → ℕ
  | 0, 0, 0 => 246429
  | 0, 1, 0 => 11421
  | 0, 0, 1 => 11421
  | 0, 1, 1 => 729
  | 1, 0, 0 => 314595
  | 1, 1, 0 => 61155
  | 1, 0, 1 => 61155
  | 1, 1, 1 => 13095
  | 2, 0, 0 => 313976
  | 2, 1, 0 => 177424
  | 2, 0, 1 => 177424
  | 2, 1, 1 => 111176
  | 3, 0, 0 => 125000
  | 3, 1, 0 => 250000
  | 3, 0, 1 => 250000
  | 3, 1, 1 => 875000

def arcDen1 : ℕ := 3000000

/-- A discrete probability vector on `Fin 21` (representing `meshPoint 0, ..., meshPoint 20`)
whose mean lies in `[X, u]`. -/
def IsMeshVec (X u : ℝ) (p : Fin 21 → ℝ) : Prop :=
  (∀ k : Fin 21, 0 ≤ p k) ∧
  (∑ k : Fin 21, p k = 1) ∧
  X ≤ ∑ k : Fin 21, p k * UL.meshPoint k.val ∧
  ∑ k : Fin 21, p k * UL.meshPoint k.val ≤ u

/-- Predecessor mass on the single-rival list `[1 - t]`: `0` if `pos = 0`, `1 - t` if `pos = 1`. -/
def posMass (t : ℝ) (pos : Fin 2) : ℝ :=
  if pos = 0 then 0 else 1 - t

/-- Value of `basicControl t (posMass t pos) (1 - v)` at a mesh point `v ∈ [0, 1]`. -/
noncomputable def z0Val (t : ℝ) (pos : Fin 2) (v : ℝ) : ℝ :=
  if pos = 0 then t * (1 - v) else min t (1 - v)

/-- Simplified unmarked (`σ = 0`) posterior operator for `basicControl t (posMass t pos)`
at a mesh point `v ∈ [0, 1]`. -/
noncomputable def post0 (t : ℝ) (pos : Fin 2) (G : ℝ → ℝ) (v : ℝ) : ℝ :=
  if pos = 0 then G v
  else (1 - t) * G (min v (1 - t) / (1 - t)) + t * G (max 0 (t + v - 1) / t)

/-- Simplified marked (`σ = 1`) posterior operator for `basicControl t (posMass t pos)`
at a mesh point `v ∈ [0, 1]`. -/
noncomputable def post1 (t : ℝ) (pos : Fin 2) (G : ℝ → ℝ) (v : ℝ) : ℝ :=
  if pos = 0 then G (v + t * (1 - v))
  else (1 - t) * G (min v (1 - t) / (1 - t)) + t * G 1

/-- Pointwise score for the marked terminal test at `(t, b) = (33/50, 1)` and target `γ`. -/
noncomputable def termScoreG (γ : ℝ) (τ : Fin 4) (e : Fin 2) (q X v : ℝ) : ℝ :=
  z0Val (33 / 50) e v - γ + UL.paperCostTable.eval τ e q v -
    UL.paperCostTable.evalBaseline q * X

/-- Pointwise score for the unmarked continuation test at `b = (49/100) * t`, `s = 1 - b`, `A = B`. -/
noncomputable def unmScore (τ : Fin 4) (eB pos : Fin 2) (t q X v : ℝ) : ℝ :=
  (49 / 100 * t) * (UL.paperCostTable.eval τ eB q v - UL.paperCostTable.evalBaseline q * X) -
    (1 - 49 / 100 * t) *
      (post0 t pos (UL.paperCostTable.eval τ eB q) v - UL.paperCostTable.eval τ eB q v)

/-- Pointwise score for the marked continuation test at `b = (49/100) * t`, `s = 1 - b`, target `γ`,
with old rival mixture `(1 - α) * B + α * r₁`. -/
noncomputable def mkScoreG (γ : ℝ) (τ : Fin 4) (eB pos : Fin 2) (t q X α v : ℝ) : ℝ :=
  let q' := min (7 / 2 : ℝ) (q + t)
  let X' := X + t * (1 - X)
  z0Val t pos v - γ * (49 / 100 * t) +
    ((1 - α) * UL.paperCostTable.eval τ eB q v + α * UL.paperCostTable.eval τ pos q v -
      UL.paperCostTable.evalBaseline q * X) -
    (1 - 49 / 100 * t) *
      (post1 t pos (UL.paperCostTable.eval τ eB q') v -
        UL.paperCostTable.evalBaseline q' * X')

def DiscTerminalG (γ : ℝ) : Prop :=
  ∀ q ∈ Set.Icc (0 : ℝ) (7 / 2),
    ∀ X ∈ Set.Icc (UL.exposureLower q) (UL.exposureUpper q),
      ∀ p : Fin 4 → Fin 2 → Fin 21 → ℝ,
        (∀ τ e, IsMeshVec X (UL.exposureUpper q) (p τ e)) →
        0 ≤ ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
          ∑ k : Fin 21, p τ e k * termScoreG γ τ e q X (UL.meshPoint k.val)

def DiscUnmarked0 : Prop :=
  ∀ t ∈ Set.Ioc (0 : ℝ) 1,
    ∀ q ∈ Set.Icc (0 : ℝ) (7 / 2),
      ∀ X ∈ Set.Icc (UL.exposureLower q) (UL.exposureUpper q),
        ∀ p : Fin 4 → Fin 2 → Fin 21 → ℝ,
          (∀ τ e, IsMeshVec X (UL.exposureUpper q) (p τ e)) →
          0 ≤ ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
            ∑ k : Fin 21, p τ e k * unmScore τ e e t q X (UL.meshPoint k.val)

def DiscUnmarked1 : Prop :=
  ∀ t ∈ Set.Ioc (0 : ℝ) 1,
    ∀ q ∈ Set.Icc (0 : ℝ) (7 / 2),
      ∀ X ∈ Set.Icc (UL.exposureLower q) (UL.exposureUpper q),
        ∀ p : Fin 4 → Fin 2 → Fin 2 → Fin 21 → ℝ,
          (∀ τ eB pos, IsMeshVec X (UL.exposureUpper q) (p τ eB pos)) →
          0 ≤ ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, (arcW1 τ eB pos : ℝ) *
            ∑ k : Fin 21, p τ eB pos k * unmScore τ eB pos t q X (UL.meshPoint k.val)

def DiscMarked0G (γ : ℝ) : Prop :=
  ∀ t ∈ Set.Ioc (0 : ℝ) 1,
    ∀ q ∈ Set.Icc (0 : ℝ) (7 / 2),
      ∀ X ∈ Set.Icc (UL.exposureLower q) (UL.exposureUpper q),
        ∀ p : Fin 4 → Fin 2 → Fin 21 → ℝ,
          (∀ τ e, IsMeshVec X (UL.exposureUpper q) (p τ e)) →
          0 ≤ ∑ τ : Fin 4, ∑ e : Fin 2, (arcW0 τ e : ℝ) *
            ∑ k : Fin 21, p τ e k * mkScoreG γ τ e e t q X 0 (UL.meshPoint k.val)

def DiscMarked1G (γ : ℝ) : Prop :=
  ∀ t ∈ Set.Ioc (0 : ℝ) 1,
    ∀ q ∈ Set.Icc (0 : ℝ) (7 / 2),
      ∃ α ∈ Set.Icc (0 : ℝ) 1,
        ∀ X ∈ Set.Icc (UL.exposureLower q) (UL.exposureUpper q),
          ∀ p : Fin 4 → Fin 2 → Fin 2 → Fin 21 → ℝ,
            (∀ τ eB pos, IsMeshVec X (UL.exposureUpper q) (p τ eB pos)) →
            0 ≤ ∑ τ : Fin 4, ∑ eB : Fin 2, ∑ pos : Fin 2, (arcW1 τ eB pos : ℝ) *
              ∑ k : Fin 21, p τ eB pos k * mkScoreG γ τ eB pos t q X α (UL.meshPoint k.val)

/-! The same predicates at the paper's target `γ = 3/5`. -/

abbrev DiscTerminal : Prop := DiscTerminalG (3 / 5)
abbrev DiscMarked0 : Prop := DiscMarked0G (3 / 5)
abbrev DiscMarked1 : Prop := DiscMarked1G (3 / 5)

end UL.Proof_clm_e1
