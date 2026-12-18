import Mathlib
set_option autoImplicit false

/-! Definition C.3 (paper p.40). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- Denominator `W₀ = 2 ^ 54` used for rounding probability divisions down in Appendix C. -/
def groupCompW0 : ℕ := 2 ^ 54

/-- Round `x` down in units of `1 / W₀`. -/
def roundDownW0 {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [FloorRing F]
    (W0 : ℕ) (x : F) : F :=
  (⌊x * (W0 : F)⌋ : F) / (W0 : F)

/-- Group listed rivals of equal width along the whole path into `(width, size)` pairs,
keeping the first rival separate as its own group of size `1`. -/
def groupRivals {α : Type*} [DecidableEq α] : List α → List (α × ℕ)
  | [] => []
  | w₀ :: rest => (w₀, 1) :: rest.dedup.map (fun w => (w, rest.count w))

/-- Group sizes `m_l` produced by `groupRivals`, summing to `n'`. -/
def groupRivalSizes {α : Type*} [DecidableEq α] (r : List α) :
    Fin (groupRivals r).length → ℕ :=
  fun l => ((groupRivals r)[l]).2

/-- Conditional composition probability `H(k)` parameterized by a per-division rounding map
`round`, defined recursively for group sizes `m` (summing to `n'`) and predecessor counts `k`
(summing to `j`): `H(0) = 1` and
`H(k) = ∑_{l : k_l > 0} round (H(k - e_l) * (m_l - k_l + 1) / (n' - j + 1))`. -/
def groupCompWith {ι : Type*} [Fintype ι] [DecidableEq ι]
    (round : ℚ → ℚ) (m k : ι → ℕ) : ℚ :=
  if k = 0 then 1
  else
    let n' : ℚ := ∑ l, (m l : ℚ)
    let j : ℚ := ∑ l, (k l : ℚ)
    ∑ l : ι,
      if hkl : 0 < k l then
        round (groupCompWith round m (k - Pi.single l 1) *
          (((m l : ℚ) - (k l : ℚ) + 1) / (n' - j + 1)))
      else 0
termination_by ∑ l, k l
decreasing_by
  refine Finset.sum_lt_sum (fun i _ => Nat.sub_le _ _) ⟨l, Finset.mem_univ l, ?_⟩
  simp only [Pi.sub_apply, Pi.single_eq_same]
  exact Nat.sub_lt hkl Nat.zero_lt_one

/-- Exact conditional composition probability `H(k)` (`round = id`). -/
def groupComp {ι : Type*} [Fintype ι] [DecidableEq ι] (m k : ι → ℕ) : ℚ :=
  groupCompWith id m k

/-- Rounded conditional composition probability `H(k)` in the checker, rounding each division
down in units of `1 / groupCompW0`. -/
def groupCompRounded {ι : Type*} [Fintype ι] [DecidableEq ι] (m k : ι → ℕ) : ℚ :=
  groupCompWith (roundDownW0 groupCompW0) m k

/-- Multiply a composition probability `H` by a position-class probability `P`, round down in
units of `1 / groupCompW0`, then multiply by `ratio` and round down again in units of
`1 / groupCompW0`. -/
def scaleMassRounded {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [FloorRing F]
    (H P ratio : F) : F :=
  roundDownW0 groupCompW0 (roundDownW0 groupCompW0 (H * P) * ratio)

/-- Rounded joint mass for bit `1` (`I_B = 1`) of a new rival in group `l`, given position-class
probability `P = P_{n', j}`, dividing `H(k) * P` by `k_l / m_l`. -/
def groupBit1MassRounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [FloorRing F]
    (m k : ι → ℕ) (l : ι) (P : F) : F :=
  scaleMassRounded (groupCompRounded m k : F) P ((k l : F) / (m l : F))

/-- Rounded joint mass for bit `0` (`I_B = 0`) of a new rival in group `l`, given position-class
probability `P = P_{n', j}`, dividing `H(k) * P` by `1 - k_l / m_l`. -/
def groupBit0MassRounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [FloorRing F]
    (m k : ι → ℕ) (l : ι) (P : F) : F :=
  scaleMassRounded (groupCompRounded m k : F) P (((m l : F) - (k l : F)) / (m l : F))

/-- Rounded joint mass for bit `1` (`I_B = 1`) of a new rival outside the list, given
`P₁ = P_{n'+1, j+1}`, multiplying `H(k) * P₁` by `(j + 1) / (n' + 1)`. -/
def outsideBit1MassRounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [FloorRing F]
    (m k : ι → ℕ) (P₁ : F) : F :=
  let n' : F := ∑ l, (m l : F)
  let j : F := ∑ l, (k l : F)
  scaleMassRounded (groupCompRounded m k : F) P₁ ((j + 1) / (n' + 1))

/-- Rounded joint mass for bit `0` (`I_B = 0`) of a new rival outside the list, given
`P₀ = P_{n'+1, j}`, multiplying `H(k) * P₀` by `(n' - j + 1) / (n' + 1)`. -/
def outsideBit0MassRounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [FloorRing F]
    (m k : ι → ℕ) (P₀ : F) : F :=
  let n' : F := ∑ l, (m l : F)
  let j : F := ∑ l, (k l : F)
  scaleMassRounded (groupCompRounded m k : F) P₀ ((n' - j + 1) / (n' + 1))

end UL
