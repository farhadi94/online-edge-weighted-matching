import Mathlib
import UL.Def.def_c_pos_mass
import UL.Def.def_4_1
import UL.Def.def_5_2
import UL.Def.def_5_4
set_option autoImplicit false

namespace UL

namespace ClmCDropPaths

/-- Endpoint predecessor-mass path `(x₀, x₁)` paired with key class `τ` and new-rival bit
`bit` (Appendix C, "Fewer positions", p. 40). -/
@[ext]
structure PathClassBit where
  x₀ : ℝ
  x₁ : ℝ
  cls : Fin 4
  bit : Fin 2

/-- Endpoint predecessor mass `x_i` (`i = 0, 1`) of a `PathClassBit`. -/
def PathClassBit.mass (c : PathClassBit) (i : Fin 2) : ℝ :=
  if i = 0 then c.x₀ else c.x₁

/-- Canonical `(path, class, bit)` representative of a path `π`. -/
def signature {Path : Type*} (x : Path → Fin 2 → ℝ) (τ : Path → Fin 4)
    (bit : Path → Fin 2) (π : Path) : PathClassBit :=
  ⟨x π 0, x π 1, τ π, bit π⟩

/-- Combined path-class-bit representatives appearing among `Path`. -/
noncomputable def combinedSet {Path : Type*} [Fintype Path]
    (x : Path → Fin 2 → ℝ) (τ : Path → Fin 4) (bit : Path → Fin 2) :
    Finset PathClassBit :=
  open Classical in
  Finset.univ.image (signature x τ bit)

/-- Combined probability mass `∑_{π ↦ c} p ν π` of equal paths with the same class and bit. -/
noncomputable def combinedProb {Path Rival : Type*} [Fintype Path]
    (x : Path → Fin 2 → ℝ) (τ : Path → Fin 4) (bit : Path → Fin 2)
    (p : Rival → Path → ℝ) (ν : Rival) (c : PathClassBit) : ℝ :=
  open Classical in
  ∑ π ∈ Finset.univ.filter (fun π => signature x τ bit π = c), p ν π

/-- Subset of combined paths retained after dropping paths whose lower weight is strictly
below `64 / W0` for every new rival `ν` (Appendix C, p. 40). -/
noncomputable def keptSet {Path Rival : Type*} [Fintype Path] [Fintype Rival]
    (x : Path → Fin 2 → ℝ) (τ : Path → Fin 4) (bit : Path → Fin 2)
    (wKept : PathClassBit → Rival → ℝ) : Finset PathClassBit :=
  open Classical in
  (combinedSet x τ bit).filter (fun c => ¬ ∀ ν : Rival, wKept c ν < (64 : ℝ) / (W0 : ℝ))

/-- Missing mass `δ_miss(ν) = 1 - ∑_{c ∈ K} w_kept(c, ν)` for new rival `ν` (Appendix C, p. 40). -/
noncomputable def missingMass {Path Rival : Type*} [Fintype Path] [Fintype Rival]
    (x : Path → Fin 2 → ℝ) (τ : Path → Fin 4) (bit : Path → Fin 2)
    (wKept : PathClassBit → Rival → ℝ) (ν : Rival) : ℝ :=
  1 - ∑ c ∈ keptSet x τ bit wKept, wKept c ν

/-- Score term `Y_{ijr}(v) = Z_i(1 - v) + 𝔼_{A_i}[F_{A_i, j}(v)] - s_r P_i G_{B, j}(v)` from
eq. (30) (Appendix A.2, p. 34), with `s_r = 1 - b_r` and marked posterior `σ = 1`. -/
noncomputable def termY (T : CostTable) (t q q' b : Fin 2 → ℝ)
    (Z : PathClassBit → Fin 2 → ℝ → ℝ)
    (wA : PathClassBit → Fin 2 → Fin 2 → ℝ)
    (c : PathClassBit) (i j r : Fin 2) (v : ℝ) : ℝ :=
  let Z_i := Z c i;
  let expF := ∑ eA : Fin 2, wA c i eA * T.eval c.cls eA (q j) v;
  let postG := posteriorOp (c.mass i) (t i) Z_i 1 (fun u => T.eval c.cls c.bit (q' j) u) v;
  Z_i (1 - v) + expF - (1 - b r) * postG

/-- Sum `Y_k(v) = ∑_{i + j + r = k} Y_{ijr}(v)` for `k ∈ {0, 1, 2, 3}` (eq. (30), p. 34). -/
noncomputable def sumY (T : CostTable) (t q q' b : Fin 2 → ℝ)
    (Z : PathClassBit → Fin 2 → ℝ → ℝ)
    (wA : PathClassBit → Fin 2 → Fin 2 → ℝ)
    (c : PathClassBit) (k : Fin 4) (v : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2,
    if (i : ℕ) + (j : ℕ) + (r : ℕ) = (k : ℕ) then
      termY T t q q' b Z wA c i j r v
    else 0

/-- Affine term `A_{ijr}(X) = -γ b_r - a_j X + s_r a'_j (t_i + (1 - t_i) X) - f t_i (1 - X)`
from eq. (30) (Appendix A.2, p. 34). -/
noncomputable def termA (γ : ℝ) (T : CostTable) (t q q' b : Fin 2 → ℝ)
    (f X : ℝ) (i j r : Fin 2) : ℝ :=
  let a := T.evalBaseline (q j);
  let a' := T.evalBaseline (q' j);
  -(γ * b r) - a * X + (1 - b r) * a' * (t i + (1 - t i) * X) - f * t i * (1 - X)

/-- Affine sum `A_k(X) = ∑_{i + j + r = k} A_{ijr}(X)` for `k ∈ {0, 1, 2, 3}` (eq. (30), p. 34). -/
noncomputable def sumA (γ : ℝ) (T : CostTable) (t q q' b : Fin 2 → ℝ)
    (f X : ℝ) (k : Fin 4) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2,
    if (i : ℕ) + (j : ℕ) + (r : ℕ) = (k : ℕ) then
      termA γ T t q q' b f X i j r
    else 0

end ClmCDropPaths

/-- Claim C.6 (paper p.40). Exactly the paper's statement, as a Prop. -/
def S_clm_c_drop_paths : Prop :=
  ∀ (T : CostTable) (hT : T.Valid)
    (t q q' b : Fin 2 → ℝ)
    (ht : ∀ i : Fin 2, 0 ≤ t i ∧ t i ≤ 1)
    (hq : ∀ j : Fin 2, q j ∈ Set.Icc (0 : ℝ) maxExposure)
    (hq' : ∀ j : Fin 2, q' j ∈ Set.Icc (0 : ℝ) maxExposure)
    (hb : ∀ r : Fin 2, b r ∈ Set.Icc (0 : ℝ) 1)
    (γ f X : ℝ)
    (Z : ClmCDropPaths.PathClassBit → Fin 2 → ℝ → ℝ)
    (hZ : ∀ c : ClmCDropPaths.PathClassBit, ∀ i : Fin 2,
      0 ≤ c.mass i → c.mass i + t i ≤ 1 →
      IsControl (t i) (c.mass i) (Z c i))
    (wA : ClmCDropPaths.PathClassBit → Fin 2 → Fin 2 → ℝ)
    (hwA : ∀ c : ClmCDropPaths.PathClassBit, ∀ i : Fin 2,
      0 ≤ c.mass i → c.mass i + t i ≤ 1 →
      wA c i ∈ stdSimplex ℝ (Fin 2))
    {Path Rival : Type*} [Fintype Path] [Fintype Rival]
    (x : Path → Fin 2 → ℝ)
    (τ : Path → Fin 4)
    (bit : Path → Fin 2)
    (hx : ∀ (π : Path) (i : Fin 2), 0 ≤ x π i ∧ x π i + t i ≤ 1)
    (p : Rival → Path → ℝ)
    (hp0 : ∀ (ν : Rival) (π : Path), 0 ≤ p ν π)
    (hp1 : ∀ ν : Rival, ∑ π : Path, p ν π = 1)
    (wKept : ClmCDropPaths.PathClassBit → Rival → ℝ)
    (hwKept : ∀ c ∈ ClmCDropPaths.combinedSet x τ bit, ∀ ν : Rival,
      0 ≤ wKept c ν ∧ wKept c ν ≤ ClmCDropPaths.combinedProb x τ bit p ν c),
    let sig := ClmCDropPaths.signature x τ bit
    let C := ClmCDropPaths.combinedSet x τ bit
    let pComb := ClmCDropPaths.combinedProb x τ bit p
    let K := ClmCDropPaths.keptSet x τ bit wKept
    let δ_miss := ClmCDropPaths.missingMass x τ bit wKept
    let Y_term := ClmCDropPaths.termY T t q q' b Z wA
    let Y := ClmCDropPaths.sumY T t q q' b Z wA
    let A := ClmCDropPaths.sumA γ T t q q' b f X
    (∀ c : ClmCDropPaths.PathClassBit, (∀ i : Fin 2, 0 ≤ c.mass i ∧ c.mass i + t i ≤ 1) →
      ∀ (i j r : Fin 2) (v : ℝ), v ∈ Set.Icc (0 : ℝ) 1 → -1 ≤ Y_term c i j r v) ∧
    (∀ k : Fin 4,
      (Finset.univ.filter (fun p : Fin 2 × Fin 2 × Fin 2 =>
        (p.1 : ℕ) + (p.2.1 : ℕ) + (p.2.2 : ℕ) = (k : ℕ))).card ≤ 3) ∧
    (∀ c : ClmCDropPaths.PathClassBit, (∀ i : Fin 2, 0 ≤ c.mass i ∧ c.mass i + t i ≤ 1) →
      ∀ (k : Fin 4) (v : ℝ), v ∈ Set.Icc (0 : ℝ) 1 → -3 ≤ Y c k v) ∧
    (∀ (ν₀ : Rival) (k : Fin 4) (v : ℝ),
      (∑ π : Path, p ν₀ π * (Y (sig π) k v + A k)) =
        (∑ c ∈ C, pComb ν₀ c * Y c k v) + A k) ∧
    (∀ ν₀ : Rival,
      0 ≤ δ_miss ν₀ ∧
      (∀ (k : Fin 4) (v : ℝ), v ∈ Set.Icc (0 : ℝ) 1 →
        (∑ c ∈ K, wKept c ν₀ * Y c k v - 3 * δ_miss ν₀) + A k ≤
          ∑ π : Path, p ν₀ π * (Y (sig π) k v + A k)) ∧
      (∀ (k : Fin 4) (μ_v : Path → MeasureTheory.Measure ℝ),
        (∀ π : Path, MeasureTheory.IsProbabilityMeasure (μ_v π)) →
        (∀ π : Path, ∀ᵐ v ∂(μ_v π), v ∈ Set.Icc (0 : ℝ) 1) →
        ∀ (L : ClmCDropPaths.PathClassBit → ℝ),
          (∀ π : Path, sig π ∈ K → L (sig π) ≤ ∫ v : ℝ, Y (sig π) k v ∂(μ_v π)) →
          (∑ c ∈ K, wKept c ν₀ * L c - 3 * δ_miss ν₀) + A k ≤
            ∑ π : Path, p ν₀ π * ∫ v : ℝ, (Y (sig π) k v + A k) ∂(μ_v π)))

end UL
