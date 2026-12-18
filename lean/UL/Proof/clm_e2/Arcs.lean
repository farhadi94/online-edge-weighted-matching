set_option autoImplicit false

/-! Exact integer arc weights for the 1-rival and 2-rival order-statistic distributions
of `clm_e2` (Mathlib-free so certificate modules stay fast to import). -/

namespace UL.Proof_clm_e2

/-- Denominator of the exact arc probability table for `(two, opp)`.
For `two = false`, only `opp = 0, 1` are used (`opp = 2` duplicates `opp = 1`). -/
def arcDen : Bool → Fin 3 → Nat
  | false, 0 => 20000
  | false, 1 => 3000000
  | false, 2 => 3000000
  | true, 0 => 3000000
  | true, 1 => 3000000
  | true, 2 => 1200000000

/-- Exact integer arc-weight numerators (length 32), indexed by `a = pos * 8 + τ * 2 + e`,
where `pos ∈ {0, 1, 2, 3}` corresponds to predecessor subsets `∅, {0,1}, {0}, {1}` (for `two = true`)
and `∅, {0}` (for `two = false`, with `pos = 2, 3` having weight `0`), `τ ∈ Fin 4` is the key class
of the tested vertex, and `e ∈ Fin 2` is the rival bit `I_B = 1[B ≺ i]`. -/
def arcWeightList : Bool → Fin 3 → List Nat
  | false, 0 =>
    [1719, 0, 2505, 0, 3276, 0, 2500, 0,
     0, 81, 0, 495, 0, 1924, 0, 7500,
     0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0]
  | false, 1 =>
    [246429, 11421, 314595, 61155, 313976, 177424, 125000, 250000,
     11421, 729, 61155, 13095, 177424, 111176, 250000, 875000,
     0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0]
  | false, 2 =>
    [246429, 11421, 314595, 61155, 313976, 177424, 125000, 250000,
     11421, 729, 61155, 13095, 177424, 111176, 250000, 875000,
     0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0]
  | true, 0 =>
    [246429, 0, 314595, 0, 313976, 0, 125000, 0,
     0, 729, 0, 13095, 0, 111176, 0, 875000,
     0, 11421, 0, 61155, 0, 177424, 0, 250000,
     11421, 0, 61155, 0, 177424, 0, 250000, 0]
  | true, 1 =>
    [246429, 0, 314595, 0, 313976, 0, 125000, 0,
     0, 729, 0, 13095, 0, 111176, 0, 875000,
     11421, 0, 61155, 0, 177424, 0, 250000, 0,
     0, 11421, 0, 61155, 0, 177424, 0, 250000]
  | true, 2 =>
    [94275117, 4296483, 105638355, 20199645, 81336528, 44253872, 18750000, 31250000,
     271917, 19683, 4262355, 975645, 26715728, 17754672, 68750000, 281250000,
     4296483, 271917, 20199645, 4262355, 44253872, 26715728, 31250000, 68750000,
     4296483, 271917, 20199645, 4262355, 44253872, 26715728, 31250000, 68750000]

/-- Exact integer arc-weight numerator for arc `a : Fin 32`. -/
def arcWeight (two : Bool) (opp : Fin 3) (a : Fin 32) : Nat :=
  (arcWeightList two opp).getD a.val 0

/-- Predecessor-position index `pos ∈ Fin 4` of arc `a = pos * 8 + τ * 2 + e`. -/
def arcPos (a : Fin 32) : Fin 4 := ⟨a.val / 8, by omega⟩

/-- Combined `(τ, e)` tag index `tag = τ * 2 + e ∈ Fin 8` of arc `a`. -/
def arcTag (a : Fin 32) : Fin 8 := ⟨a.val % 8, by omega⟩

/-- Key class `τ ∈ Fin 4` of arc `a`. -/
def arcTau (a : Fin 32) : Fin 4 := ⟨(a.val % 8) / 2, by omega⟩

/-- Rival bit `e ∈ Fin 2` of arc `a`. -/
def arcBit (a : Fin 32) : Fin 2 := ⟨a.val % 2, by omega⟩

/-- Whether listed rival 0 precedes `i` at position `pos` (with `pos = 2, 3` zeroed when `¬two`). -/
def posBit0Nat (two : Bool) : Fin 4 → Nat
  | 0 => 0
  | 1 => 1
  | 2 => if two then 1 else 0
  | 3 => 0

/-- Whether listed rival 1 precedes `i` at position `pos` (always `0` when `¬two`). -/
def posBit1Nat (two : Bool) : Fin 4 → Nat
  | 0 => 0
  | 1 => if two then 1 else 0
  | 2 => 0
  | 3 => if two then 1 else 0

/-- Integer Horner-Taylor lower-bound accumulator for `K * exp (qn / qd)`. -/
def expHornerAux (K qn qd : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    expHornerAux K qn qd k (Nat.add K (Nat.div (Nat.mul acc qn) (Nat.mul (Nat.add k 1) qd)))

end UL.Proof_clm_e2
