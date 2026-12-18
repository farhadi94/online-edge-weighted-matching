import Mathlib
import UL.Def.def_fixed_box
set_option autoImplicit false

/-! Fixed-box worst-case rival list D_k(t) (paper p.23). Definitions only: no theorems, no notation, no axioms.
Prefer Mathlib's own notions; define something here only when Mathlib lacks it. -/

namespace UL

/-- Prefix sum `D_k(t)` of the fixed-box worst-case rival list for a fixed box `box` and
tested selection probability `t` (eq. (17), Section 8.2, p. 23): `D_0(t) = 0` and
`D_k(t) = min {1 - t, k * h + U - (t - h)_+, k * H + V - (t - H)_+}` for `k ≥ 1`. -/
noncomputable def FixedBox.worstRivalPrefix (box : FixedBox) (t : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else
    min (1 - t)
      (min ((k : ℝ) * box.h + box.U - max (t - box.h) 0)
        ((k : ℝ) * box.H + box.V - max (t - box.H) 0))

/-- The `k`-th increment `D_k(t) - D_{k-1}(t)` (`k ≥ 1`, and `0` at the sentinel index `k = 0`)
forming the worst-case rival sequence of a fixed box `box` at tested selection probability `t`
(Section 8.2, p. 23). -/
noncomputable def FixedBox.worstRivalEntry (box : FixedBox) (t : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else box.worstRivalPrefix t k - box.worstRivalPrefix t (k - 1)

/-- Truncation length `K ≥ 1` sufficient for `D_k(t)` to stabilize for all `k ≥ K`
whenever `0 ≤ box.h ≤ box.H` and `0 ≤ t`: when `0 < box.h ≤ box.H` and `box.U, box.V ≥ 0`,
this equals `max 1 ⌈1 / box.h⌉₊`, and `D_k(t) = 1 - t` for all `k ≥ K` (as well as when
`box.h = 0 < box.H` and `1 ≤ box.U`). -/
noncomputable def FixedBox.worstRivalLength (box : FixedBox) : ℕ :=
  max 1
    (max (Nat.ceil ((1 - min 0 (min box.U box.V)) / box.h))
      (Nat.ceil ((1 - min 0 box.V) / box.H)))

/-- Finite worst-case rival list `[D_1(t) - D_0(t), ..., D_K(t) - D_{K-1}(t)]` of a fixed box
`box` at tested selection probability `t` (eq. (17), Section 8.2, p. 23), with `K = box.worstRivalLength`. -/
noncomputable def FixedBox.worstRivalList (box : FixedBox) (t : ℝ) : List ℝ :=
  (List.range box.worstRivalLength).map fun idx =>
    box.worstRivalEntry t (idx + 1)

end UL
