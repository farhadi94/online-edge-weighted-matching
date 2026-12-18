import Mathlib
set_option autoImplicit false

namespace UL

namespace ClmA4CountPlaneCover

/-- Parameters `(g, ν, wbar)` of a moving-threshold family from Section 8.3 (pp. 24–25). -/
structure Family where
  g : ℝ
  nu : ℝ
  wbar : ℝ

/-- The `bank` moving-threshold family `(g, ν, wbar) = (0.23, 0.23, 0.28)` (Section 8.3, p. 25). -/
noncomputable def bankFamily : Family := ⟨23 / 100, 23 / 100, 28 / 100⟩

/-- The `small` moving-threshold family `(g, ν, wbar) = (0.30, 0, 0.13)` (Section 8.3, p. 25). -/
noncomputable def smallFamily : Family := ⟨30 / 100, 0, 13 / 100⟩

/-- Upper bound `M = 0.66` on selection probabilities (Section 7.1, p. 20). -/
noncomputable def M_bound : ℝ := 66 / 100

/-- Lower threshold `0.09` on `H` for moving-threshold families (Section 8.3, p. 25). -/
noncomputable def H_min : ℝ := 9 / 100

/-- Total excess `A_c = ∑ j, (d j - c)_+` of a profile `d` above threshold `c` (Section 8, p. 22). -/
noncomputable def excess {ι : Type} [Fintype ι] (d : ι → ℝ) (c : ℝ) : ℝ :=
  ∑ j : ι, max (d j - c) 0

/-- Affine denominator `(1 + ν) g n₀ + (1 - g) n₁` in equation (20) (p. 24). -/
noncomputable def denom (fam : Family) (n0 n1 : ℝ) : ℝ :=
  (1 + fam.nu) * fam.g * n0 + (1 - fam.g) * n1

/-- Threshold `H` determined by counts `(n₀, n₁)` via equation (20) (p. 24). -/
noncomputable def H_of (fam : Family) (n0 n1 : ℝ) : ℝ :=
  (1 + fam.nu - fam.wbar) / denom fam n0 n1

/-- Excess `U = 1 - g H n₀` from equation (20) (p. 24). -/
noncomputable def U_of (fam : Family) (n0 n1 : ℝ) : ℝ :=
  1 - fam.g * H_of fam n0 n1 * n0

/-- Excess `V = wbar - ν U` from equation (19) (p. 24). -/
noncomputable def V_of (fam : Family) (n0 n1 : ℝ) : ℝ :=
  fam.wbar - fam.nu * U_of fam n0 n1

/-- Closed axis-aligned cell `[a0, a1] × [b0, b1]` in the `(n₀, n₁)`-plane
    (possibly degenerate in the second coordinate when `b0 = b1`). -/
structure Cell where
  a0 : ℝ
  a1 : ℝ
  b0 : ℝ
  b1 : ℝ

/-- Membership of `(n₀, n₁)` in the closed rectangle `c`. -/
def inCell (c : Cell) (p : ℝ × ℝ) : Prop :=
  c.a0 ≤ p.1 ∧ p.1 ≤ c.a1 ∧ c.b0 ≤ p.2 ∧ p.2 ≤ c.b1

/-- The four corners `(a_i, b_j)` of `c`. -/
def corners (c : Cell) : List (ℝ × ℝ) :=
  [(c.a0, c.b0), (c.a0, c.b1), (c.a1, c.b0), (c.a1, c.b1)]

/-- Bisect every positive side of `c`, returning 2 subcells when one side is degenerate
    and 4 subcells when both sides have positive length. -/
noncomputable def bisectPositive (c : Cell) : List Cell :=
  let aParts : List (ℝ × ℝ) :=
    if c.a0 < c.a1 then [(c.a0, (c.a0 + c.a1) / 2), ((c.a0 + c.a1) / 2, c.a1)]
    else [(c.a0, c.a1)]
  let bParts : List (ℝ × ℝ) :=
    if c.b0 < c.b1 then [(c.b0, (c.b0 + c.b1) / 2), ((c.b0 + c.b1) / 2, c.b1)]
    else [(c.b0, c.b1)]
  aParts.flatMap fun ap => bParts.map fun bp => ⟨ap.1, ap.2, bp.1, bp.2⟩

/-- Starting unit cells for `bank` (`H ≥ 0.09, n₀ ≥ 6`, with `n₀ < 40, n₁ < 11`):
    strips `m = 1..10`, first count `a` at least `max 6 (m + 1)` and `< 40`;
    strip `m = 1` includes `n₁ = 1`, `m = 2` starts at `n₁ = 2`, and integers `n₁ ≥ 3`
    lie in the preceding strip. -/
def isBankStartCell (c : Cell) : Prop :=
  ∃ m a : ℕ, 1 ≤ m ∧ m ≤ 10 ∧
    max 6 (m + 1) ≤ a ∧ a < 40 ∧
    c = ⟨(a : ℝ), (a : ℝ) + 1, (m : ℝ), (m : ℝ) + 1⟩

/-- Starting unit cells for `small` (`H ≥ 0.09, n₀ ≤ 6`):
    strips `m = 1..5`; strip `m = 1` includes `n₁ = 1`, strip `m = 2` starts at `n₁ = 2`
    with a degenerate second side `[a, a + 1] × [2, 2]` when `2 ≤ n₀ ≤ 3` (`a = 2`),
    integers `n₁ ≥ 3` use the preceding strip, and `[6, 7] × [5, 6]` covers the last
    possible line `n₀ = 6, n₁ ∈ [5, 6]`. -/
def isSmallStartCell (c : Cell) : Prop :=
  ∃ m a : ℕ, 1 ≤ m ∧ m ≤ 5 ∧
    (if m = 2 then 2 else max 2 (m + 1)) ≤ a ∧
    a < (if m < 5 then 6 else 7) ∧
    c = ⟨(a : ℝ), (a : ℝ) + 1, (m : ℝ), (m : ℝ) + (if m = 2 ∧ a < 3 then 0 else 1)⟩

/-- Finite recursive covering: starting from a cell `c`, recursively keep supplied cells (`kept`),
    omit excluded cells (`omitted`), or bisect every positive side via `bisectPositive`. -/
inductive CellCover (kept omitted : Cell → Prop) : Cell → Prop
  | keep (c : Cell) : kept c → CellCover kept omitted c
  | omit (c : Cell) : omitted c → CellCover kept omitted c
  | bisect (c : Cell) :
      (c.a0 < c.a1 ∨ c.b0 < c.b1) →
      (∀ c' ∈ bisectPositive c, CellCover kept omitted c') →
      CellCover kept omitted c

/-- Valid omission condition for a cell `c` under family `fam`: either `H < 0.09` throughout `c`,
    or `c` starts below `n₁ = 2` (which by Section 8.4, p. 26 requires the second-largest
    selection probability to be at most `H`, making `H + V` the unique largest selection probability)
    and `H + V > M` throughout `c`. -/
def OmittedValid (fam : Family) (c : Cell) : Prop :=
  (∀ p : ℝ × ℝ, inCell c p → H_of fam p.1 p.2 < H_min) ∨
  (c.b0 < 2 ∧ ∀ p : ℝ × ℝ, inCell c p → M_bound < H_of fam p.1 p.2 + V_of fam p.1 p.2)

/-- Coverage of a profile `d` (with threshold `H` and counts `(n₀, n₁)`) by a cell `c`:
    `(n₀, n₁) ∈ c`, and if `c` starts below `n₁ = 2` then at most one vertex exceeds `H`
    (the second-largest selection probability is at most `H`, Section 8.4, p. 26). -/
def CellCoversProfile {ι : Type} (c : Cell) (d : ι → ℝ) (H n0 n1 : ℝ) : Prop :=
  inCell c (n0, n1) ∧ (c.b0 < 2 → ∀ j₁ j₂ : ι, H < d j₁ → H < d j₂ → j₁ = j₂)

end ClmA4CountPlaneCover

/-- Claim A.4.1 (paper p. 36). Covering the count plane for the moving-threshold families
    `bank` and `small` of Section 8.3. -/
def S_clm_a4_count_plane_cover : Prop :=
  -- 1. For `bank`, `n₀ < 40` and `n₁ < 11` follow from (20), `n₀ ≥ n₁` (with `n₁ ≥ 0`), and `H ≥ 0.09`.
  (∀ n0 n1 : ℝ, 0 ≤ n1 → n1 ≤ n0 →
      0 < ClmA4CountPlaneCover.denom ClmA4CountPlaneCover.bankFamily n0 n1 →
      ClmA4CountPlaneCover.H_min ≤ ClmA4CountPlaneCover.H_of ClmA4CountPlaneCover.bankFamily n0 n1 →
      n0 < 40 ∧ n1 < 11) ∧
  -- 2. Recursive cover for `bank` on the required region (`H ≥ 0.09`, `n₀ ≥ 6`, `d_j ≤ M`).
  (∀ kept omitted : ClmA4CountPlaneCover.Cell → Prop,
      (∀ c₀, ClmA4CountPlaneCover.isBankStartCell c₀ →
        ClmA4CountPlaneCover.CellCover kept omitted c₀) →
      (∀ c, omitted c → ClmA4CountPlaneCover.OmittedValid ClmA4CountPlaneCover.bankFamily c) →
      ∀ {ι : Type} [Fintype ι] (d : ι → ℝ) (H : ℝ),
        (∀ j, 0 ≤ d j) → (∑ j, d j = 1) → (∀ j, d j ≤ ClmA4CountPlaneCover.M_bound) →
        0 < H →
        ClmA4CountPlaneCover.excess d H +
          ClmA4CountPlaneCover.bankFamily.nu *
            ClmA4CountPlaneCover.excess d (ClmA4CountPlaneCover.bankFamily.g * H) =
          ClmA4CountPlaneCover.bankFamily.wbar →
        let U := ClmA4CountPlaneCover.excess d (ClmA4CountPlaneCover.bankFamily.g * H)
        let V := ClmA4CountPlaneCover.excess d H
        let n0 := (1 - U) / (ClmA4CountPlaneCover.bankFamily.g * H)
        let n1 := (U - V) / ((1 - ClmA4CountPlaneCover.bankFamily.g) * H)
        ClmA4CountPlaneCover.H_min ≤ H → 6 ≤ n0 →
        ∃ c, kept c ∧ ClmA4CountPlaneCover.CellCoversProfile c d H n0 n1) ∧
  -- 3. Recursive cover for `small` on the required region (`H ≥ 0.09`, `n₀ ≤ 6`, `d_j ≤ M`).
  (∀ kept omitted : ClmA4CountPlaneCover.Cell → Prop,
      (∀ c₀, ClmA4CountPlaneCover.isSmallStartCell c₀ →
        ClmA4CountPlaneCover.CellCover kept omitted c₀) →
      (∀ c, omitted c → ClmA4CountPlaneCover.OmittedValid ClmA4CountPlaneCover.smallFamily c) →
      ∀ {ι : Type} [Fintype ι] (d : ι → ℝ) (H : ℝ),
        (∀ j, 0 ≤ d j) → (∑ j, d j = 1) → (∀ j, d j ≤ ClmA4CountPlaneCover.M_bound) →
        0 < H →
        ClmA4CountPlaneCover.excess d H +
          ClmA4CountPlaneCover.smallFamily.nu *
            ClmA4CountPlaneCover.excess d (ClmA4CountPlaneCover.smallFamily.g * H) =
          ClmA4CountPlaneCover.smallFamily.wbar →
        let U := ClmA4CountPlaneCover.excess d (ClmA4CountPlaneCover.smallFamily.g * H)
        let V := ClmA4CountPlaneCover.excess d H
        let n0 := (1 - U) / (ClmA4CountPlaneCover.smallFamily.g * H)
        let n1 := (U - V) / ((1 - ClmA4CountPlaneCover.smallFamily.g) * H)
        ClmA4CountPlaneCover.H_min ≤ H → n0 ≤ 6 →
        ∃ c, kept c ∧ ClmA4CountPlaneCover.CellCoversProfile c d H n0 n1) ∧
  -- 4. Outward-rounded corner bounds for `H` and `H + V` hold throughout any cell with
  --    positive affine denominator at its corners, and suffice for the two exclusions.
  (∀ fam : ClmA4CountPlaneCover.Family,
      (fam = ClmA4CountPlaneCover.bankFamily ∨ fam = ClmA4CountPlaneCover.smallFamily) →
      ∀ c : ClmA4CountPlaneCover.Cell, c.a0 ≤ c.a1 → c.b0 ≤ c.b1 →
      (∀ q ∈ ClmA4CountPlaneCover.corners c, 0 < ClmA4CountPlaneCover.denom fam q.1 q.2) →
      ∀ H_lo H_hi HV_lo HV_hi : ℝ × ℝ → ℝ,
        (∀ q ∈ ClmA4CountPlaneCover.corners c,
          H_lo q ≤ ClmA4CountPlaneCover.H_of fam q.1 q.2 ∧
          ClmA4CountPlaneCover.H_of fam q.1 q.2 ≤ H_hi q) →
        (∀ q ∈ ClmA4CountPlaneCover.corners c,
          HV_lo q ≤ ClmA4CountPlaneCover.H_of fam q.1 q.2 + ClmA4CountPlaneCover.V_of fam q.1 q.2 ∧
          ClmA4CountPlaneCover.H_of fam q.1 q.2 + ClmA4CountPlaneCover.V_of fam q.1 q.2 ≤ HV_hi q) →
        (∀ p : ℝ × ℝ, ClmA4CountPlaneCover.inCell c p →
          0 < ClmA4CountPlaneCover.denom fam p.1 p.2 ∧
          (∃ q₁ ∈ ClmA4CountPlaneCover.corners c, H_lo q₁ ≤ ClmA4CountPlaneCover.H_of fam p.1 p.2) ∧
          (∃ q₂ ∈ ClmA4CountPlaneCover.corners c, ClmA4CountPlaneCover.H_of fam p.1 p.2 ≤ H_hi q₂) ∧
          (∃ q₃ ∈ ClmA4CountPlaneCover.corners c,
            HV_lo q₃ ≤ ClmA4CountPlaneCover.H_of fam p.1 p.2 + ClmA4CountPlaneCover.V_of fam p.1 p.2) ∧
          (∃ q₄ ∈ ClmA4CountPlaneCover.corners c,
            ClmA4CountPlaneCover.H_of fam p.1 p.2 + ClmA4CountPlaneCover.V_of fam p.1 p.2 ≤ HV_hi q₄)) ∧
        ((∀ q ∈ ClmA4CountPlaneCover.corners c, H_hi q < ClmA4CountPlaneCover.H_min) →
          (∀ p : ℝ × ℝ, ClmA4CountPlaneCover.inCell c p →
            ClmA4CountPlaneCover.H_of fam p.1 p.2 < ClmA4CountPlaneCover.H_min) ∧
          ClmA4CountPlaneCover.OmittedValid fam c) ∧
        ((∀ q ∈ ClmA4CountPlaneCover.corners c, ClmA4CountPlaneCover.M_bound < HV_lo q) →
          (∀ p : ℝ × ℝ, ClmA4CountPlaneCover.inCell c p →
            ClmA4CountPlaneCover.M_bound <
              ClmA4CountPlaneCover.H_of fam p.1 p.2 + ClmA4CountPlaneCover.V_of fam p.1 p.2) ∧
          (c.b0 < 2 → ClmA4CountPlaneCover.OmittedValid fam c)))

end UL
