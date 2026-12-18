import Mathlib
import UL.Def.def_4_1
import UL.Def.def_5_2
import UL.Def.def_5_4
set_option autoImplicit false

namespace UL

namespace ClmCLowerHullRounding

/-- Secant slope between mesh indices `i` and `e` for mesh values `y : ℕ → ℝ`. -/
noncomputable def segSlope (y : ℕ → ℝ) (i e : ℕ) : ℝ :=
  (y e - y i) / ((e : ℝ) - (i : ℝ))

/-- Affine line passing through `(i, y i)` and `(e, y e)`. -/
noncomputable def segLine (y : ℕ → ℝ) (i e : ℕ) (x : ℝ) : ℝ :=
  y i + segSlope y i e * (x - (i : ℝ))

/-- Pop middle points from the reversed stack `stk` (head = rightmost) while consecutive slopes
fail to strictly increase (`segSlope y p k ≤ segSlope y i p`). -/
noncomputable def popBad (y : ℕ → ℝ) (k : ℕ) : List ℕ → List ℕ
  | p :: i :: rest =>
    if segSlope y p k ≤ segSlope y i p then popBad y k (i :: rest)
    else p :: i :: rest
  | stk => stk

/-- Left-to-right monotone-chain scan over `0, 1, ..., N`, returning the surviving hull vertices
in reversed (right-to-left) order. -/
noncomputable def lowerHullRev (y : ℕ → ℝ) (N : ℕ) : List ℕ :=
  (List.range (N + 1)).foldl (fun stk k => k :: popBad y k stk) []

/-- Surviving hull vertices from `0` to `N` in left-to-right order. -/
noncomputable def lowerHull (y : ℕ → ℝ) (N : ℕ) : List ℕ :=
  (lowerHullRev y N).reverse

/-- Integer cross-product pop step for integer mesh values `v : ℕ → ℤ`, removing the middle
point `p` whenever `(v k - v p) * (p - i) ≤ (v p - v i) * (k - p)`. -/
def popBadInt (v : ℕ → ℤ) (k : ℕ) : List ℕ → List ℕ
  | p :: i :: rest =>
    if (v k - v p) * ((p : ℤ) - (i : ℤ)) ≤ (v p - v i) * ((k : ℤ) - (p : ℤ)) then
      popBadInt v k (i :: rest)
    else p :: i :: rest
  | stk => stk

/-- Integer left-to-right monotone-chain scan over `0, 1, ..., N` (in reversed order). -/
def lowerHullIntRev (v : ℕ → ℤ) (N : ℕ) : List ℕ :=
  (List.range (N + 1)).foldl (fun stk k => k :: popBadInt v k stk) []

/-- Consecutive pairs `(a, b)` of a list. -/
def adjPairs {α : Type*} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: adjPairs (b :: rest)
  | _ => []

/-- Consecutive triples `(a, b, c)` of a list. -/
def adjTriples {α : Type*} : List α → List (α × α × α)
  | a :: b :: c :: rest => (a, b, c) :: adjTriples (b :: c :: rest)
  | _ => []

/-- Piecewise-linear lower hull formed by linearly interpolating each surviving segment `[i, e]`
of the list `hull` (extended linearly past the endpoints outside `[0, N]`). -/
noncomputable def hullInterp (y : ℕ → ℝ) : List ℕ → ℝ → ℝ
  | i :: e :: rest, x =>
    if x ≤ (e : ℝ) ∨ rest = [] then segLine y i e x
    else hullInterp y (e :: rest) x
  | [i], _ => y i
  | [], _ => 0

/-- Lower convex envelope `hullEnv y N` computed by the left-to-right scan `lowerHull y N`
and linear interpolation across surviving segments. -/
noncomputable def hullEnv (y : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  hullInterp y (lowerHull y N) x

/-- Mesh values obtained by interpolating each surviving segment `[i, e]` of `hull` (left-to-right)
from its left value `v i` with the integer floor-rounded slope `(v e - v i) / (e - i)` on
`i ≤ k < e`, and `v N` at `k = N`. -/
def roundedHullMesh (v : ℕ → ℤ) : List ℕ → ℕ → ℤ
  | i :: e :: rest, k =>
    if i ≤ k ∧ k < e then
      v i + ((v e - v i) / ((e : ℤ) - (i : ℤ))) * ((k : ℤ) - (i : ℤ))
    else roundedHullMesh v (e :: rest) k
  | _, k => v k

/-- Piecewise-linear interpolation of mesh values `f : ℕ → ℝ` on `[0, N]` across unit grid
intervals `[k, k + 1]` for `0 ≤ k < N`. -/
noncomputable def gridInterp (f : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  if N = 0 then f 0
  else
    let k := min (N - 1) (Nat.floor x)
    let θ := x - (k : ℝ)
    (1 - θ) * f k + θ * f (k + 1)

/-- `h`-component of the eq. (31) split on rounded integer mesh values `v : ℕ → ℤ` along
left-to-right hull `hull`: stores `val = v i + r * (k - i)` when `r ≥ 0`, `least = min_{0..N} v`
when `r < 0`, and `v N` at `k = N`. -/
def splineSplitH (v : ℕ → ℤ) (N : ℕ) : List ℕ → ℕ → ℤ
  | i :: e :: rest, k =>
    if i ≤ k ∧ k < e then
      let r := (v e - v i) / ((e : ℤ) - (i : ℤ))
      if 0 ≤ r then v i + r * ((k : ℤ) - (i : ℤ))
      else (Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ v
    else splineSplitH v N (e :: rest) k
  | _, k => v k

/-- `g`-component of the eq. (31) split on rounded integer mesh values `v : ℕ → ℤ` along
left-to-right hull `hull`: stores `0` when `r ≥ 0` or `k = N`, and `val - least` when `r < 0`. -/
def splineSplitG (v : ℕ → ℤ) (N : ℕ) : List ℕ → ℕ → ℤ
  | i :: e :: rest, k =>
    if i ≤ k ∧ k < e then
      let r := (v e - v i) / ((e : ℤ) - (i : ℤ))
      if 0 ≤ r then 0
      else v i + r * ((k : ℤ) - (i : ℤ)) -
        (Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ v
    else splineSplitG v N (e :: rest) k
  | _, _ => 0

/-- Evaluate a dual affine bound `(a, b, c)` in integer units of `1 / D` at integer bounds `(l, u)`
(in units of `1 / D`), rounding products down. -/
def dualEval (D : ℤ) (d : ℤ × ℤ × ℤ) (l u : ℤ) : ℤ :=
  d.1 + (d.2.1 * l) / D + (d.2.2 * u) / D

/-- Unnormalized Bernstein basis polynomial `ψ_{m,k}(t) = t^k (1 - t)^{m - k}`. -/
def bernsteinPsi (m k : ℕ) (t : ℝ) : ℝ :=
  t ^ k * (1 - t) ^ (m - k)

end ClmCLowerHullRounding

/-- Claim C.10 (paper p.41). Exactly the paper's statement, as a Prop. -/
def S_clm_c_lower_hull_rounding : Prop :=
  -- (1) Monotone-chain lower convex envelope scan & downward slope rounding on surviving segments
  (∀ (N : ℕ), 0 < N → ∀ (y : ℕ → ℝ),
    let stk := ClmCLowerHullRounding.lowerHull y N
    let env := ClmCLowerHullRounding.hullEnv y N
    -- (1a) Scan invariant: strictly increasing vertices from 0 to N with strictly increasing slopes
    (2 ≤ stk.length ∧
      stk.head? = some 0 ∧
      stk.getLast? = some N ∧
      stk.IsChain (· < ·) ∧
      (∀ j ∈ stk, j ≤ N) ∧
      (∀ t ∈ ClmCLowerHullRounding.adjTriples stk,
        ClmCLowerHullRounding.segSlope y t.1 t.2.1 <
          ClmCLowerHullRounding.segSlope y t.2.1 t.2.2)) ∧
    -- (1b) Exact lower convex envelope characterization & interpolation on surviving segments
    (ConvexOn ℝ (Set.Icc (0 : ℝ) (N : ℝ)) env ∧
      (∀ k ≤ N, env (k : ℝ) ≤ y k) ∧
      (∀ j ∈ stk, env (j : ℝ) = y j) ∧
      (∀ p ∈ ClmCLowerHullRounding.adjPairs stk,
        ∀ x ∈ Set.Icc (p.1 : ℝ) (p.2 : ℝ), env x = ClmCLowerHullRounding.segLine y p.1 p.2 x) ∧
      (∀ h : ℝ → ℝ, ConvexOn ℝ (Set.Icc (0 : ℝ) (N : ℝ)) h → (∀ k ≤ N, h (k : ℝ) ≤ y k) →
        ∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ), h x ≤ env x) ∧
      (∀ p : Fin (N + 1) → ℝ, (∀ k, 0 ≤ p k) → (∑ k : Fin (N + 1), p k = 1) →
        env (∑ k : Fin (N + 1), p k * (k : ℝ)) ≤ ∑ k : Fin (N + 1), p k * y k)) ∧
    -- (1c) Downward slope rounding on each surviving segment gives a lower bound on the envelope
    (∀ p ∈ ClmCLowerHullRounding.adjPairs stk, ∀ s_down : ℝ,
      s_down ≤ ClmCLowerHullRounding.segSlope y p.1 p.2 →
      (∀ x ∈ Set.Icc (p.1 : ℝ) (p.2 : ℝ), y p.1 + s_down * (x - (p.1 : ℝ)) ≤ env x) ∧
      (∀ s_unit : ℝ,
        s_unit ≤ (y p.2 - y p.1) / ((p.2 : ℝ) / (N : ℝ) - (p.1 : ℝ) / (N : ℝ)) →
        ∀ u ∈ Set.Icc ((p.1 : ℝ) / (N : ℝ)) ((p.2 : ℝ) / (N : ℝ)),
          y p.1 + s_unit * (u - (p.1 : ℝ) / (N : ℝ)) ≤ env ((N : ℝ) * u))) ∧
    -- (1d) Integer cross-product scan agrees and integer downward slope rounding bounds the envelope
    (∀ v : ℕ → ℤ,
      let yv : ℕ → ℝ := fun k => (v k : ℝ)
      let stkv := ClmCLowerHullRounding.lowerHull yv N
      let rmesh := ClmCLowerHullRounding.roundedHullMesh v stkv
      (ClmCLowerHullRounding.lowerHullIntRev v N).reverse = stkv ∧
      (∀ p ∈ ClmCLowerHullRounding.adjPairs stkv, ∀ k : ℕ, p.1 ≤ k → k ≤ p.2 →
        ((v p.1 + ((v p.2 - v p.1) / ((p.2 : ℤ) - (p.1 : ℤ))) * ((k : ℤ) - (p.1 : ℤ)) : ℤ) : ℝ) ≤
          ClmCLowerHullRounding.hullEnv yv N (k : ℝ)) ∧
      (∀ k ≤ N, (rmesh k : ℝ) ≤ ClmCLowerHullRounding.hullEnv yv N (k : ℝ)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (N : ℝ),
        ClmCLowerHullRounding.gridInterp (fun k => (rmesh k : ℝ)) N x ≤
          ClmCLowerHullRounding.hullEnv yv N x))) ∧
  -- (2) Accumulating (31) divided by W0 rounding down + affine bounds; rounding hull supports down
  --     on nonnegative arguments; evaluating (33) by integer addition
  ((∀ (N : ℕ), 0 < N → ∀ (W0 : ℕ), 0 < W0 → ∀ (D : ℤ), 0 < D →
    ∀ {ι : Type*} [Fintype ι] (w : ι → ℕ), ∑ π : ι, w π = W0 →
    ∀ (Y : ι → ℕ → ℝ) (v : ι → ℕ → ℤ),
      (∀ π : ι, ∀ k ≤ N, (v π k : ℝ) / (D : ℝ) ≤ Y π k) →
    ∀ (A₀ A₁ : ℝ) (r₀ r₁ : ℤ),
      (r₀ : ℝ) / (D : ℝ) ≤ A₀ → (r₁ : ℝ) / (D : ℝ) ≤ A₁ →
      let g_v : ι → ℝ → ℝ := fun π x =>
        ClmCLowerHullRounding.hullEnv (fun k => (v π k : ℝ) / (D : ℝ)) N ((N : ℝ) * x)
      let g_Y : ι → ℝ → ℝ := fun π x =>
        ClmCLowerHullRounding.hullEnv (Y π) N ((N : ℝ) * x)
      let hSplit : ι → ℕ → ℤ := fun π =>
        ClmCLowerHullRounding.splineSplitH (v π) N
          (ClmCLowerHullRounding.lowerHull (fun k => (v π k : ℝ)) N)
      let gSplit : ι → ℕ → ℤ := fun π =>
        ClmCLowerHullRounding.splineSplitG (v π) N
          (ClmCLowerHullRounding.lowerHull (fun k => (v π k : ℝ)) N)
      let hh : ℕ → ℤ := fun k =>
        (∑ π : ι, (w π : ℤ) * hSplit π k) / (W0 : ℤ) +
          (((N : ℤ) - (k : ℤ)) * r₀ + (k : ℤ) * r₁) / (N : ℤ)
      let gg : ℕ → ℤ := fun k =>
        (∑ π : ι, (w π : ℤ) * gSplit π k) / (W0 : ℤ)
      let hull_hh : ℝ → ℝ := fun x =>
        ClmCLowerHullRounding.hullEnv (fun k => (hh k : ℝ) / (D : ℝ)) N ((N : ℝ) * x)
      let hull_gg : ℝ → ℝ := fun x =>
        ClmCLowerHullRounding.hullEnv (fun k => (gg k : ℝ) / (D : ℝ)) N ((N : ℝ) * x)
      (∃ j_star : ι → ℕ, ∀ π : ι, j_star π ≤ N ∧
        IsMinOn (g_v π) (Set.Icc (0 : ℝ) 1) ((j_star π : ℝ) / (N : ℝ))) ∧
      (∀ j_star : ι → ℕ,
        (∀ π : ι, j_star π ≤ N ∧
          IsMinOn (g_v π) (Set.Icc (0 : ℝ) 1) ((j_star π : ℝ) / (N : ℝ))) →
        let Gamma1 : ℝ → ℝ := fun X =>
          (∑ π : ι, ((w π : ℝ) / (W0 : ℝ)) * g_v π (max X ((j_star π : ℝ) / (N : ℝ)))) +
            ((1 - X) * A₀ + X * A₁)
        let Gamma2 : ℝ → ℝ := fun u =>
          ∑ π : ι, ((w π : ℝ) / (W0 : ℝ)) *
            (g_v π (min u ((j_star π : ℝ) / (N : ℝ))) - g_v π ((j_star π : ℝ) / (N : ℝ)))
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) Gamma1 ∧
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) Gamma2 ∧
        AntitoneOn Gamma2 (Set.Icc (0 : ℝ) 1) ∧
        (∀ k ≤ N,
          (hh k : ℝ) / (D : ℝ) ≤ Gamma1 ((k : ℝ) / (N : ℝ)) ∧
          (gg k : ℝ) / (D : ℝ) ≤ Gamma2 ((k : ℝ) / (N : ℝ))) ∧
        (∀ X ∈ Set.Icc (0 : ℝ) 1, hull_hh X ≤ Gamma1 X) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1, hull_gg u ≤ Gamma2 u) ∧
        (∀ (α₁ β₁ α₁' β₁' α₂ β₂ α₂' β₂' : ℝ),
          (∀ z ∈ Set.Icc (0 : ℝ) 1, α₁ + β₁ * z ≤ hull_hh z) → α₁' ≤ α₁ → β₁' ≤ β₁ →
          (∀ z ∈ Set.Icc (0 : ℝ) 1, α₂ + β₂ * z ≤ hull_gg z) → α₂' ≤ α₂ → β₂' ≤ β₂ →
          (∀ z ∈ Set.Icc (0 : ℝ) 1, α₁' + β₁' * z ≤ hull_hh z ∧ α₂' + β₂' * z ≤ hull_gg z) ∧
          ∀ l X u₀ u : ℝ, 0 ≤ l → l ≤ X → X ≤ u₀ → u₀ ≤ u → u ≤ 1 →
            let b₁ : ℝ := if 0 ≤ β₁' then β₁' else 0
            let c₁ : ℝ := if 0 ≤ β₁' then 0 else β₁'
            let b₂ : ℝ := if 0 ≤ β₂' then β₂' else 0
            let c₂ : ℝ := if 0 ≤ β₂' then 0 else β₂'
            α₁' + β₁' * X ≤ α₁ + β₁ * X ∧
            α₂' + β₂' * u ≤ α₂ + β₂ * u ∧
            0 ≤ b₁ + b₂ ∧ c₁ + c₂ ≤ 0 ∧
            (α₁' + α₂') + (b₁ + b₂) * l + (c₁ + c₂) * u ≤ Gamma1 X + Gamma2 u₀ ∧
            ∀ m : ι → ℝ, (∀ π : ι, X ≤ m π ∧ m π ≤ u₀) →
              (α₁' + α₂') + (b₁ + b₂) * l + (c₁ + c₂) * u ≤
                (∑ π : ι, ((w π : ℝ) / (W0 : ℝ)) * g_Y π (m π)) + ((1 - X) * A₀ + X * A₁)))) ∧
    -- Concrete integer lower-hull support rounding (Dual::support) and eq. (33) integer addition
    (∀ (N : ℕ), 0 < N → ∀ (D : ℤ), 0 < D →
      ∀ (v_arr : ℕ → ℤ) (m : ℕ) (hm : m ≤ N) (hmin : ∀ k ≤ N, v_arr m ≤ v_arr k)
      (l_int u_int : ℤ) (hl0 : 0 ≤ l_int) (hlu : l_int ≤ u_int) (huD : u_int ≤ D),
      let y_arr : ℕ → ℝ := fun k => (v_arr k : ℝ) / (D : ℝ)
      let env_arr : ℝ → ℝ := fun z => ClmCLowerHullRounding.hullEnv y_arr N ((N : ℝ) * z)
      let stkv := ClmCLowerHullRounding.lowerHull (fun k => (v_arr k : ℝ)) N
      (l_int * (N : ℤ) ≤ (m : ℤ) * D ∧ (m : ℤ) * D ≤ u_int * (N : ℤ) →
        ∀ z ∈ Set.Icc (0 : ℝ) 1, (v_arr m : ℝ) / (D : ℝ) ≤ env_arr z) ∧
      (¬ (l_int * (N : ℤ) ≤ (m : ℤ) * D ∧ (m : ℤ) * D ≤ u_int * (N : ℤ)) →
        let y_bnd : ℤ := if (m : ℤ) * D < l_int * (N : ℤ) then l_int else u_int
        (∃ p ∈ ClmCLowerHullRounding.adjPairs stkv,
          (p.1 : ℤ) * D ≤ y_bnd * (N : ℤ) ∧ y_bnd * (N : ℤ) ≤ (p.2 : ℤ) * D ∧
          (if (m : ℤ) * D < l_int * (N : ℤ) then v_arr p.1 ≤ v_arr p.2 else v_arr p.2 ≤ v_arr p.1)) ∧
        (∀ p ∈ ClmCLowerHullRounding.adjPairs stkv,
          (p.1 : ℤ) * D ≤ y_bnd * (N : ℤ) → y_bnd * (N : ℤ) ≤ (p.2 : ℤ) * D →
          (if (m : ℤ) * D < l_int * (N : ℤ) then v_arr p.1 ≤ v_arr p.2 else v_arr p.2 ≤ v_arr p.1) →
          let aInc : ℤ :=
            ((p.2 : ℤ) * v_arr p.1 - (p.1 : ℤ) * v_arr p.2) / ((p.2 : ℤ) - (p.1 : ℤ))
          let slopeInc : ℤ :=
            ((N : ℤ) * (v_arr p.2 - v_arr p.1)) / ((p.2 : ℤ) - (p.1 : ℤ))
          let d : ℤ × ℤ × ℤ :=
            if (m : ℤ) * D < l_int * (N : ℤ) then (aInc, slopeInc, 0) else (aInc, 0, slopeInc)
          0 ≤ d.2.1 ∧ d.2.2 ≤ 0 ∧
          (aInc : ℝ) / (D : ℝ) ≤
            (((p.2 : ℝ) * (v_arr p.1 : ℝ) - (p.1 : ℝ) * (v_arr p.2 : ℝ)) /
              ((p.2 : ℝ) - (p.1 : ℝ))) / (D : ℝ) ∧
          (slopeInc : ℝ) / (D : ℝ) ≤
            (((N : ℝ) * ((v_arr p.2 : ℝ) - (v_arr p.1 : ℝ))) /
              ((p.2 : ℝ) - (p.1 : ℝ))) / (D : ℝ) ∧
          ∀ z ∈ Set.Icc ((l_int : ℝ) / (D : ℝ)) ((u_int : ℝ) / (D : ℝ)),
            (ClmCLowerHullRounding.dualEval D d l_int u_int : ℝ) / (D : ℝ) ≤
              (d.1 : ℝ) / (D : ℝ) +
                ((d.2.1 : ℝ) / (D : ℝ)) * ((l_int : ℝ) / (D : ℝ)) +
                ((d.2.2 : ℝ) / (D : ℝ)) * ((u_int : ℝ) / (D : ℝ)) ∧
            (d.1 : ℝ) / (D : ℝ) +
              ((d.2.1 : ℝ) / (D : ℝ)) * ((l_int : ℝ) / (D : ℝ)) +
              ((d.2.2 : ℝ) / (D : ℝ)) * ((u_int : ℝ) / (D : ℝ)) ≤ env_arr z ∧
            (ClmCLowerHullRounding.dualEval D d l_int u_int : ℝ) / (D : ℝ) ≤ env_arr z))) ∧
    (∀ (D : ℤ), 0 < D →
      ∀ (dualD : Fin 4 → Fin 2 → ℤ × ℤ × ℤ) (l_int u_int : Fin 2 → Fin 2 → ℤ),
      (∀ k' : Fin 5, ∀ j' : Fin 3,
        0 ≤ ∑ k : Fin 4, ∑ j : Fin 2, ∑ i : Fin 2, ∑ r : Fin 2,
          if (k : ℕ) + (i : ℕ) = (k' : ℕ) ∧ (j : ℕ) + (r : ℕ) = (j' : ℕ) then
            ClmCLowerHullRounding.dualEval D (dualD k j) (l_int i r) (u_int i r)
          else 0) →
      (∀ k' : Fin 5, ∀ j' : Fin 3,
        0 ≤ ∑ k : Fin 4, ∑ j : Fin 2, ∑ i : Fin 2, ∑ r : Fin 2,
          if (k : ℕ) + (i : ℕ) = (k' : ℕ) ∧ (j : ℕ) + (r : ℕ) = (j' : ℕ) then
            ((dualD k j).1 : ℝ) / (D : ℝ) +
              ((dualD k j).2.1 : ℝ) / (D : ℝ) * ((l_int i r : ℝ) / (D : ℝ)) +
              ((dualD k j).2.2 : ℝ) / (D : ℝ) * ((u_int i r : ℝ) / (D : ℝ))
          else 0) ∧
      (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ xi ∈ Set.Icc (0 : ℝ) 1,
        let l_cell : ℝ := ∑ i : Fin 2, ∑ r : Fin 2,
          ClmCLowerHullRounding.bernsteinPsi 1 i.val lam *
            ClmCLowerHullRounding.bernsteinPsi 1 r.val xi * ((l_int i r : ℝ) / (D : ℝ))
        let u_cell : ℝ := ∑ i : Fin 2, ∑ r : Fin 2,
          ClmCLowerHullRounding.bernsteinPsi 1 i.val lam *
            ClmCLowerHullRounding.bernsteinPsi 1 r.val xi * ((u_int i r : ℝ) / (D : ℝ))
        0 ≤ ∑ k : Fin 4, ∑ j : Fin 2,
          ClmCLowerHullRounding.bernsteinPsi 3 k.val lam *
            ClmCLowerHullRounding.bernsteinPsi 1 j.val xi *
              (((dualD k j).1 : ℝ) / (D : ℝ) +
                ((dualD k j).2.1 : ℝ) / (D : ℝ) * l_cell +
                ((dualD k j).2.2 : ℝ) / (D : ℝ) * u_cell)))) ∧
  -- (3) At t₀ = 0, the pure left coefficient is identically zero
  ((∀ (x η : ℝ), 0 ≤ x → 0 ≤ η → ∀ r : ℝ,
      smoothedControl 0 x η r = 0 ∧ basicControl 0 x r = 0) ∧
   (∀ (x : ℝ) (Z₀ : ℝ → ℝ), IsControl 0 x Z₀ → ∀ r ∈ Set.Icc (0 : ℝ) 1, Z₀ r = 0) ∧
   (∀ (T : CostTable) (τ : Fin 4) (eB : Fin 2) (q : ℝ), q ≤ exposureCap →
     ∀ (X x : ℝ) (Z₀ : ℝ → ℝ), (∀ r ∈ Set.Icc (0 : ℝ) 1, Z₀ r = 0) →
     ∀ (γ f c : ℝ) (F_other v : ℝ), v ∈ Set.Icc (0 : ℝ) 1 →
       let t₀ : ℝ := 0
       let b₀ : ℝ := 0
       let s₀ : ℝ := 1 - b₀
       let q' : ℝ := exposureUpdate q t₀ 1
       let X' : ℝ := indepCoverageUpdate X t₀ 1
       let a₀ : ℝ := T.evalBaseline q
       let a'₀ : ℝ := T.evalBaseline q'
       let F_B : ℝ → ℝ := T.eval τ eB q
       let G_B : ℝ → ℝ := T.eval τ eB q'
       s₀ = 1 ∧
       q' = q ∧
       X' = X ∧
       a'₀ = a₀ ∧
       G_B = F_B ∧
       (0 < x → branchCoverage1 x t₀ Z₀ v = v) ∧
       (x < 1 → branchCoverage0 x t₀ Z₀ 1 v = v) ∧
       posteriorOp x t₀ Z₀ 1 G_B v = F_B v ∧
       (1 - c * t₀ * (1 - t₀)) * F_B v + (c * t₀ * (1 - t₀)) * F_other = F_B v ∧
       Z₀ (1 - v) + F_B v - s₀ * posteriorOp x t₀ Z₀ 1 G_B v = 0 ∧
       -γ * b₀ - a₀ * X + s₀ * a'₀ * (t₀ + (1 - t₀) * X) - f * t₀ * (1 - X) = 0 ∧
       localScoreWithGamma γ T τ eB eB x t₀ Z₀ q X b₀ s₀ 1 v = 0))

end UL
