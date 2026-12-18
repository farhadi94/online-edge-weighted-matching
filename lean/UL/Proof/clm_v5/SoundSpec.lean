import UL.Stmt.clm_v5
set_option autoImplicit false

/-!
# Interface between the `marked.cpp` port (`Checker*.lean`) and the soundness proof of (V5)

This file fixes the **real/rational-valued certificate conditions** that the computable checker
(a faithful Lean port of `certificate/scan/opponent/marked.cpp`) establishes, and that the
soundness files `Sound*.lean` turn into `S_clm_v5`.

All data are **rationals** (`ℚ`), so that the checker's integers (in the units of Appendix C:
selection probabilities and widths in units `1/E` resp. `1/(E K)`, prices in `1/P` resp. `1/D`,
weights in `1/W₀`) can be cast exactly: an integer `n` in units `1/U` is the rational `n / U`.

## Overview of the chain

* A **law** (`LawQ`) is the C++ `Law`: one segment `[lo, hi]` of selection probabilities with
  the endpoint prices `p0, p1` (chord), allowance rate `fee`, tilt `c`, smoothing `η`, and the
  list of rival **widths** `(w(lo), w(hi))` (affine in `t` on the segment), first entry
  exceptional (as in `Law::build`).  `auxLawQ` and `boxLawsQ` below give the laws that
  `Record::check` and `checkBox` build (normalized widths: the C++ integer width divided by `E K`).
* A **path** of the tested vertex is the pair of endpoint predecessor masses `(x(lo), x(hi))`;
  an **arc** (`ArcQ`) is a (compressed) path together with key class `cls`, new-rival bit `bit`
  and one lower weight per new-rival class (`wt`), exactly as the C++ `Arc` after division by
  `W₀ = 2^54`.  `ArcsValid` says that the arcs are a lower compression of the exact joint law
  of (predecessor set, class, bit), see below.
* A **face** (`FaceQ`) is the C++ `Face` for one new-rival class at one exposure edge (phase) of
  a cell `[a, b] × [phase_lo, phase_hi]`: four duals `D_k(X, u) = a_k + b_k X + c_k u`
  (`k = 0..3`, the Bernstein index in `λ`) and outward mean bounds `l_i, u_i` at the two
  endpoints `t_0 = a`, `t_1 = b`.  `FaceValid` is the real-valued meaning of
  `evaluate(law, a, b, phase)`: each dual is a lower bound of the exact arc-weighted score
  `∑_g ŵ_g 𝔼_{p_g}[Y_k] - 3·missing + A_k(X)` for every family of mesh laws with means in `[X, u]`.
* `CellPass` is `facePass(x) ∧ crossPass(x, y) ∧ facePass(y)` (eq. (33)).
* `LawCert` says: arcs valid, and every `(t, q) ∈ [lo, hi] × [0, Q]` lies in a cell whose strip
  satisfies `StripOK` and whose faces (for every new-rival class) are valid and pass.
  This is exactly what `verifyLaw(law) == true` establishes (the recursion in `verify`/`good`
  produces such a cover; each `facePass`/`crossPass` is the integer check of `CellPass` after
  scaling by `D`, using that the integer `Dual::value` rounds down).
* `V5Cert` collects `LawCert` for every law of every fixed box (`tail.txt`, `bridge.txt`) and of
  every `bank.txt`/`small.txt` row, together with the parse condition of `v5Spec`.

The soundness theorem (`Sound*.lean`) is `v5_of_cert : V5Cert → S_clm_v5`.
The checker side must provide `checkV5_sound : checkV5 ... = true → V5Cert` (see the doc comment
of `V5Cert` for what each conjunct corresponds to in `marked.cpp`).
-/

namespace UL.Proof_clm_v5

open UL

/-! ## Constants -/

/-- The checker's target ratio `γ₀ = 0.60001` (`gamma0 = 60001000 / E` in `marked.cpp`). -/
def gammaChkQ : ℚ := 60001 / 100000

/-- `γ₀ = 0.60001` as a real number. -/
noncomputable def gammaChk : ℝ := (gammaChkQ : ℝ)

/-- `E = 10^8`. -/
def EQ : ℚ := 100000000

/-- `P = 10^12`. -/
def PQ : ℚ := 1000000000000

/-- A mesh vector on `Fin 21` (the law of `v` on the mesh `v_k = k/20`) with mean in `[X, u]`. -/
def IsMeshVec (X u : ℝ) (p : Fin 21 → ℝ) : Prop :=
  (∀ k : Fin 21, 0 ≤ p k) ∧
  (∑ k : Fin 21, p k = 1) ∧
  X ≤ ∑ k : Fin 21, p k * meshPoint k.val ∧
  ∑ k : Fin 21, p k * meshPoint k.val ≤ u

/-! ## Laws -/

/-- One checker law (C++ `Law`): a segment `[lo, hi]` of selection probabilities, the chord
prices `p0 = p(lo)`, `p1 = p(hi)`, the allowance rate `fee` (`f`), the tilt coefficient `tilt`
(`c`, `= c_num / 100`), the smoothing parameter `eta` (`η ∈ {0.6, 0.45, 0.3, 0}`), and the rival
widths `(w(lo), w(hi))`, normalized so that `∑ w(lo) = 1 - lo`, `∑ w(hi) = 1 - hi`.
The first width is the exceptional one (the remainder in `Record::check`, the varying width in
`checkBox`). -/
structure LawQ where
  lo : ℚ
  hi : ℚ
  p0 : ℚ
  p1 : ℚ
  fee : ℚ
  tilt : ℚ
  eta : ℚ
  widths : List (ℚ × ℚ)

namespace LawQ

/-- Number `n'` of listed rivals. -/
def n (L : LawQ) : ℕ := L.widths.length

/-- Affine interpolation at `t` of a pair of endpoint values `(w(lo), w(hi))`. -/
noncomputable def interp (L : LawQ) (w : ℚ × ℚ) (t : ℝ) : ℝ :=
  (w.1 : ℝ) + (t - (L.lo : ℝ)) / ((L.hi : ℝ) - (L.lo : ℝ)) * ((w.2 : ℝ) - (w.1 : ℝ))

/-- The chord price `p(t)` of the law. -/
noncomputable def price (L : LawQ) (t : ℝ) : ℝ := L.interp (L.p0, L.p1) t

/-- The `j`-th rival width at `t`. -/
noncomputable def widthAt (L : LawQ) (j : Fin L.n) (t : ℝ) : ℝ :=
  L.interp (L.widths.get j) t

/-- The rival list at `t` (in the law's order). -/
noncomputable def listAt (L : LawQ) (t : ℝ) : List ℝ :=
  L.widths.map (fun w => L.interp w t)

/-- Endpoint predecessor masses `(∑_{j ∈ S} w_j(lo), ∑_{j ∈ S} w_j(hi))` of a predecessor set `S`. -/
def pathOf (L : LawQ) (S : Finset (Fin L.n)) : ℚ × ℚ :=
  (∑ j ∈ S, (L.widths.get j).1, ∑ j ∈ S, (L.widths.get j).2)

/-- Structural conditions on a law (all decidable on rationals; checked by asserts in
`Law::build`): `0 ≤ lo < hi ≤ 0.66`, nonnegative widths with the right totals, `0 ≤ c ≤ 4`,
`f ≥ 0`, prices in `[0, 1]` with `p0 = 0` at `lo = 0`, and an admissible smoothing parameter
`η ∈ {0, 0.3, 0.45, 0.6}` with `η * hi ≤ 1 - hi` (Definition 4.1). -/
def WellFormed (L : LawQ) : Prop :=
  0 ≤ L.lo ∧ L.lo < L.hi ∧ L.hi ≤ 66 / 100 ∧
  (∀ w ∈ L.widths, 0 ≤ w.1 ∧ 0 ≤ w.2) ∧
  (L.widths.map Prod.fst).sum = 1 - L.lo ∧
  (L.widths.map Prod.snd).sum = 1 - L.hi ∧
  0 ≤ L.tilt ∧ L.tilt ≤ 4 ∧ 0 ≤ L.fee ∧
  0 ≤ L.p0 ∧ L.p0 ≤ 1 ∧ 0 ≤ L.p1 ∧ L.p1 ≤ 1 ∧
  (L.lo = 0 → L.p0 = 0) ∧
  (L.eta = 0 ∨ L.eta = 3 / 10 ∨ L.eta = 9 / 20 ∨ L.eta = 3 / 5) ∧
  L.eta * L.hi ≤ 1 - L.hi

end LawQ

/-! ## Exact position masses -/

/-- Bit factor of the new rival `β` (`some j`: the `j`-th listed rival; `none`: a rival outside
the list, i.e. a zero-width vertex or the phantom, whose key is an independent uniform) given the
predecessor set `S` of listed rivals, its bit `e`, and the tested key `θ`. -/
noncomputable def bitFactor {n : ℕ} (β : Option (Fin n)) (S : Finset (Fin n)) (e : Fin 2)
    (θ : ℝ) : ℝ :=
  match β with
  | some j => if e = (if j ∈ S then 1 else 0) then 1 else 0
  | none => if e = 1 then θ else 1 - θ

/-- Exact probability that, for `n` listed rivals with i.i.d. uniform keys, the tested vertex has
key class `τ`, the set of listed rivals preceding it is exactly `S`, and the new rival `β` has
bit `e`:
`∫_{class τ} θ^{|S|} (1 - θ)^{n - |S|} · bitFactor β S e θ dθ`. -/
noncomputable def trueMass (n : ℕ) (β : Option (Fin n)) (S : Finset (Fin n)) (τ : Fin 4)
    (e : Fin 2) : ℝ :=
  ∫ θ in keyCutPoint τ.castSucc..keyCutPoint τ.succ,
    θ ^ S.card * (1 - θ) ^ (n - S.card) * bitFactor β S e θ

/-! ## Arcs -/

/-- One (compressed) path with class and bit, and its lower weight for each new-rival class
(C++ `Arc` with `wt[l] / W₀`; `x, y` are the C++ integers divided by `E K`). -/
structure ArcQ where
  x : ℚ
  y : ℚ
  cls : Fin 4
  bit : Fin 2
  wt : List ℚ

/-- The new-rival class of `β`: `classOf j` for a listed rival `j`, and `outCls` outside the
list (C++: `l` for group `l`, and `g` = number of groups for the outside rival). -/
def rivalClass {n : ℕ} (classOf : Fin n → ℕ) (outCls : ℕ) : Option (Fin n) → ℕ
  | some j => classOf j
  | none => outCls

/-- `ArcsValid L arcs classOf outCls missing`: for every new rival `β`, with class
`c = rivalClass classOf outCls β`, the arc weights `ŵ_g = arcs[g].wt[c]` are nonnegative, the
missing mass is at least `1 - ∑_g ŵ_g`, every arc path is admissible
(`0 ≤ x ≤ 1 - lo`, `0 ≤ y ≤ 1 - hi`; C++ asserts `0 ≤ x, x + d ≤ total`), and the exact joint law of (predecessor set `S`,
class `τ`, bit `e`) can be transported onto the arcs: there is `ρ(S, τ, e, g) ≥ 0`, only onto
arcs with the same class and bit, of total at most `trueMass` for each atom, preserving the
barycenter of the endpoint predecessor masses (`∑_g ρ · path_g = (∑_g ρ) · path(S)`, the
path compression of "Fewer positions" in Appendix C), and such that each arc receives at least
its weight `ŵ_g`.  (Rounded-down position masses `P_{n',j} H(k) k_l/m_l` etc., the grid
bracketing with rounded-down interpolation weights, merging of equal paths and dropping of light
paths all satisfy this.) -/
def ArcsValid (L : LawQ) (arcs : List ArcQ) (classOf : Fin L.n → ℕ) (outCls : ℕ)
    (missing : List ℚ) : Prop :=
  ∀ β : Option (Fin L.n),
    let c := rivalClass classOf outCls β
    (∀ g : Fin arcs.length, 0 ≤ (arcs.get g).x ∧ (arcs.get g).x ≤ 1 - L.lo ∧
      0 ≤ (arcs.get g).y ∧ (arcs.get g).y ≤ 1 - L.hi) ∧
    (∀ g : Fin arcs.length, 0 ≤ (arcs.get g).wt.getD c 0) ∧
    1 - ∑ g : Fin arcs.length, (arcs.get g).wt.getD c 0 ≤ missing.getD c 0 ∧
    ∃ ρ : Finset (Fin L.n) → Fin 4 → Fin 2 → Fin arcs.length → ℝ,
      (∀ S τ e g, 0 ≤ ρ S τ e g) ∧
      (∀ S τ e g, ρ S τ e g ≠ 0 → (arcs.get g).cls = τ ∧ (arcs.get g).bit = e) ∧
      (∀ S τ e, ∑ g, ρ S τ e g ≤ trueMass L.n β S τ e) ∧
      (∀ S τ e, ∑ g, ρ S τ e g * ((arcs.get g).x : ℝ) =
        (∑ g, ρ S τ e g) * ((L.pathOf S).1 : ℝ)) ∧
      (∀ S τ e, ∑ g, ρ S τ e g * ((arcs.get g).y : ℝ) =
        (∑ g, ρ S τ e g) * ((L.pathOf S).2 : ℝ)) ∧
      (∀ g, (((arcs.get g).wt.getD c 0 : ℚ) : ℝ) ≤ ∑ S, ∑ τ, ∑ e, ρ S τ e g)

/-! ## Cells, exposure edges, and the lower polynomial of eq. (30) -/

/-- An exposure edge (C++ `Phase`): `q(t) = base - rate * t` (in exposure units, `t` the
selection probability; C++ `rate ∈ {0, 1024}` corresponds to `rate ∈ {0, 1}` here). -/
structure PhaseQ where
  base : ℚ
  rate : ℚ

/-- Evaluate an exposure edge at `t`. -/
noncomputable def PhaseQ.eval (φ : PhaseQ) (t : ℝ) : ℝ := (φ.base : ℝ) - (φ.rate : ℝ) * t

/-- Rational evaluation of an exposure edge. -/
def PhaseQ.evalQ (φ : PhaseQ) (t : ℚ) : ℚ := φ.base - φ.rate * t

/-- A cell: sub-segment `[a, b]` of the law's segment and two exposure edges `lo ≤ hi`. -/
structure CellQ where
  a : ℚ
  b : ℚ
  lo : PhaseQ
  hi : PhaseQ

/-- Endpoint `t_i` of a cell (`t_0 = a`, `t_1 = b`). -/
def CellQ.tEnd (C : CellQ) (i : Fin 2) : ℚ := if i = 0 then C.a else C.b

/-- The edge of a cell: `lo` for `r = 0`, `hi` for `r = 1`. -/
def CellQ.edge (C : CellQ) (r : Fin 2) : PhaseQ := if r = 0 then C.lo else C.hi

/-- Exposure corner `q_{i r} = edge_r(t_i)` (rational). -/
def CellQ.qCorner (C : CellQ) (i r : Fin 2) : ℚ := (C.edge r).evalQ (C.tEnd i)

/-- The strip conditions of Claim A.3.2 (decidable on rationals): the four exposure corners lie
in one knot interval and are in `[0, Q]` with `lo ≤ hi` at both endpoints, the four updated
corners `min(Q, q + t_i)` lie in one knot interval, and all `q + t_i` are on one side of `Q`;
plus `lo < b`-type sanity `a < b`.  (Between adjacent phases of `verifyLaw` on a grid segment of
`t` this always holds.) -/
def StripOK (C : CellQ) : Prop :=
  C.a < C.b ∧
  (∀ i : Fin 2, C.lo.evalQ (C.tEnd i) ≤ C.hi.evalQ (C.tEnd i)) ∧
  (∀ i r : Fin 2, 0 ≤ C.qCorner i r ∧ C.qCorner i r ≤ 7 / 2) ∧
  (∃ m : Fin 11, ∀ i r : Fin 2,
    exposureKnotsQ m.castSucc ≤ C.qCorner i r ∧ C.qCorner i r ≤ exposureKnotsQ m.succ) ∧
  (∃ m : Fin 11, ∀ i r : Fin 2,
    exposureKnotsQ m.castSucc ≤ min (7 / 2) (C.qCorner i r + C.tEnd i) ∧
      min (7 / 2) (C.qCorner i r + C.tEnd i) ≤ exposureKnotsQ m.succ) ∧
  ((∀ i r : Fin 2, C.qCorner i r + C.tEnd i ≤ 7 / 2) ∨
    (∀ i r : Fin 2, 7 / 2 ≤ C.qCorner i r + C.tEnd i))

/-- The predecessor mass at `t` of a path with endpoint masses `(x, y)` at the law's `(lo, hi)`. -/
noncomputable def pathAt (L : LawQ) (x y : ℚ) (t : ℝ) : ℝ := L.interp (x, y) t

/-- The tilted old cost at endpoint `t` (eq. (29)): the old rival is drawn from the list with
probability `c t w_j(t)` and equals `B` with the remaining probability `1 - c t (1 - t)`, so at a
fixed order with predecessor mass `x` its expected cost is
`(1 - c t (1-t)) F_{τ,e} + c t x F_{τ,1} + c t (1 - t - x) F_{τ,0}`. -/
noncomputable def tiltedOld (T : CostTable) (c t x : ℝ) (τ : Fin 4) (e : Fin 2) (q v : ℝ) : ℝ :=
  (1 - c * t * (1 - t)) * T.eval τ e q v + c * t * x * T.eval τ 1 q v +
    c * t * (1 - t - x) * T.eval τ 0 q v

/-- The term `Y_{ijr}(v)` of eq. (30) for an arc with endpoint masses `(x, y)`, class `τ`,
bit `e`, in the cell `[a, b]` along the exposure edge `φ`: `i` indexes the endpoint of the gain,
posterior and old-rival distribution, `j` the endpoint of the table data along the edge, `r` the
endpoint of the price. -/
noncomputable def yTerm (T : CostTable) (L : LawQ) (C : CellQ) (φ : PhaseQ) (x y : ℚ)
    (τ : Fin 4) (e : Fin 2) (i j r : Fin 2) (v : ℝ) : ℝ :=
  let tᵢ : ℝ := (C.tEnd i : ℝ)
  let tⱼ : ℝ := (C.tEnd j : ℝ)
  let xᵢ : ℝ := pathAt L x y tᵢ
  let Zᵢ : ℝ → ℝ := smoothedControl tᵢ xᵢ (L.eta : ℝ)
  let qⱼ : ℝ := φ.eval tⱼ
  let q'ⱼ : ℝ := exposureUpdate qⱼ tⱼ 1
  Zᵢ (1 - v) + tiltedOld T (L.tilt : ℝ) tᵢ xᵢ τ e qⱼ v -
    (1 - L.price (C.tEnd r : ℝ)) * posteriorOp xᵢ tᵢ Zᵢ 1 (T.eval τ e q'ⱼ) v

/-- The affine term `A_{ijr}(X)` of eq. (30) with target `γ`. -/
noncomputable def aTerm (γ : ℝ) (T : CostTable) (L : LawQ) (C : CellQ) (φ : PhaseQ)
    (i j r : Fin 2) (X : ℝ) : ℝ :=
  let tᵢ : ℝ := (C.tEnd i : ℝ)
  let tⱼ : ℝ := (C.tEnd j : ℝ)
  let bᵣ : ℝ := L.price (C.tEnd r : ℝ)
  let qⱼ : ℝ := φ.eval tⱼ
  let q'ⱼ : ℝ := exposureUpdate qⱼ tⱼ 1
  (1 - bᵣ) * T.evalBaseline q'ⱼ * (tᵢ + (1 - tᵢ) * X) - γ * bᵣ - T.evalBaseline qⱼ * X -
    (L.fee : ℝ) * tᵢ * (1 - X)

/-- Sum over triples `(i, j, r)` with `i + j + r = k` (binomial factors included). -/
noncomputable def tripleSum (k : Fin 4) (f : Fin 2 → Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2,
    if (i : ℕ) + (j : ℕ) + (r : ℕ) = (k : ℕ) then f i j r else 0

/-- `Y_k(v)` for an arc. -/
noncomputable def yK (T : CostTable) (L : LawQ) (C : CellQ) (φ : PhaseQ) (x y : ℚ) (τ : Fin 4)
    (e : Fin 2) (k : Fin 4) (v : ℝ) : ℝ :=
  tripleSum k (fun i j r => yTerm T L C φ x y τ e i j r v)

/-- `A_k(X)`. -/
noncomputable def aK (γ : ℝ) (T : CostTable) (L : LawQ) (C : CellQ) (φ : PhaseQ) (k : Fin 4)
    (X : ℝ) : ℝ :=
  tripleSum k (fun i j r => aTerm γ T L C φ i j r X)

/-! ## Faces -/

/-- A face (C++ `Face` for one new-rival class at one exposure edge): duals
`D_k(X, u) = (dual k).1 + (dual k).2.1 * X + (dual k).2.2 * u` for `k = 0..3` and outward mean
bounds `l i ≤ ℓ(q(t_i))`, `u i ≥ u(q(t_i))` at the two cell endpoints. -/
structure FaceQ where
  dual : Fin 4 → ℚ × ℚ × ℚ
  l : Fin 2 → ℚ
  u : Fin 2 → ℚ

/-- Value of a dual at `(X, u)`. -/
def dualVal (d : ℚ × ℚ × ℚ) (X u : ℚ) : ℚ := d.1 + d.2.1 * X + d.2.2 * u

/-- Real value of a dual at `(X, u)`. -/
noncomputable def dualValR (d : ℚ × ℚ × ℚ) (X u : ℝ) : ℝ :=
  (d.1 : ℝ) + (d.2.1 : ℝ) * X + (d.2.2 : ℝ) * u

/-- `FaceValid γ T L arcs missing c C φ F`: the face `F` of new-rival class `c` at exposure
edge `φ` of cell `C` is valid:
* the mean bounds are outward: `F.l i ≤ ℓ(φ(t_i))` and `u(φ(t_i)) ≤ F.u i`;
* each dual has `b_k ≥ 0`, `c_k ≤ 0`;
* at a left endpoint `a = 0` the `k = 0` dual is zero (the pure left coefficient is exactly zero;
  C++ skips `k = 0` when `a = 0`);
* otherwise, for all `0 ≤ X ≤ u ≤ 1` and all mesh vectors `p_g` with means in `[X, u]` (one per
  arc), `D_k(X, u) ≤ ∑_g ŵ_g ∑_m p_g(m) Y_k^g(v_m) - 3·missing + A_k(X)` (this is the content
  of `evaluate`: lower hulls, the split (31), the supports (32), with all roundings directed). -/
def FaceValid (γ : ℝ) (T : CostTable) (L : LawQ) (arcs : List ArcQ) (missing : List ℚ)
    (c : ℕ) (C : CellQ) (φ : PhaseQ) (F : FaceQ) : Prop :=
  (∀ i : Fin 2, ((F.l i : ℚ) : ℝ) ≤ exposureLower (φ.eval (C.tEnd i : ℝ)) ∧
    exposureUpper (φ.eval (C.tEnd i : ℝ)) ≤ ((F.u i : ℚ) : ℝ)) ∧
  (∀ k : Fin 4, 0 ≤ (F.dual k).2.1 ∧ (F.dual k).2.2 ≤ 0) ∧
  (C.a = 0 → F.dual 0 = (0, 0, 0)) ∧
  (∀ k : Fin 4, ¬ (C.a = 0 ∧ k = 0) →
    ∀ X u : ℝ, 0 ≤ X → X ≤ u → u ≤ 1 →
      ∀ p : Fin arcs.length → Fin 21 → ℝ, (∀ g, IsMeshVec X u (p g)) →
        dualValR (F.dual k) X u ≤
          (∑ g : Fin arcs.length, (((arcs.get g).wt.getD c 0 : ℚ) : ℝ) *
            ∑ m : Fin 21, p g m *
              yK T L C φ (arcs.get g).x (arcs.get g).y (arcs.get g).cls (arcs.get g).bit k
                (meshPoint m.val)) -
          3 * ((missing.getD c 0 : ℚ) : ℝ) + aK γ T L C φ k X)

/-- The Bernstein coefficient check (33) of a cell: with `F0` the face at the lower edge and
`F1` at the upper edge, the coefficient of `λ^{k'} (1-λ)^{4-k'} ξ^{j'} (1-ξ)^{2-j'}` is
`∑_{k + i = k', j + r = j'} D^{F_j}_k(l^{F_r}_i, u^{F_r}_i)`; all `5 × 3` must be `≥ 0`
(`facePass(F0)`, `crossPass(F0, F1)`, `facePass(F1)` in `marked.cpp`). -/
def CellPass (F0 F1 : FaceQ) : Prop :=
  let face : Fin 2 → FaceQ := fun r => if r = 0 then F0 else F1
  ∀ k' : Fin 5, ∀ j' : Fin 3,
    0 ≤ ∑ k : Fin 4, ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2,
      if (k : ℕ) + (i : ℕ) = (k' : ℕ) ∧ (j : ℕ) + (r : ℕ) = (j' : ℕ) then
        dualVal ((face j).dual k) ((face r).l i) ((face r).u i)
      else 0

/-! ## The certificate of one law -/

/-- `LawCert γ T L`: the law `L` passes the marked continuation test certificate at target `γ`
(the meaning of `verifyLaw(law) == true` after `Law::build`):
there are arcs with class map and missing masses satisfying `ArcsValid`, and every
`(t, q) ∈ [lo, hi] × [0, Q]` lies in a cell `C ⊆ [lo, hi] × [0, Q]` with `StripOK C`, such that
for every new-rival class the faces at the two edges are valid and pass. -/
def LawCert (γ : ℝ) (T : CostTable) (L : LawQ) : Prop :=
  ∃ (arcs : List ArcQ) (classOf : Fin L.n → ℕ) (outCls : ℕ) (missing : List ℚ),
    ArcsValid L arcs classOf outCls missing ∧
    ∀ t : ℝ, (L.lo : ℝ) ≤ t → t ≤ (L.hi : ℝ) →
      ∀ q : ℝ, 0 ≤ q → q ≤ 7 / 2 →
        ∃ C : CellQ, L.lo ≤ C.a ∧ C.b ≤ L.hi ∧ StripOK C ∧
          (C.a : ℝ) ≤ t ∧ t ≤ (C.b : ℝ) ∧ C.lo.eval t ≤ q ∧ q ≤ C.hi.eval t ∧
          ∀ β : Option (Fin L.n),
            ∃ F0 F1 : FaceQ,
              FaceValid γ T L arcs missing (rivalClass classOf outCls β) C C.lo F0 ∧
              FaceValid γ T L arcs missing (rivalClass classOf outCls β) C C.hi F1 ∧
              CellPass F0 F1

/-! ## The laws built by `Record::check` (auxiliary lists) -/

/-- Smoothing parameter of a segment with right endpoint `hi` (C++: `eta` from `b`). -/
def etaOfHi (hi : ℚ) : ℚ :=
  if hi ≤ 2 / 100 then 3 / 5 else if hi ≤ 5 / 100 then 9 / 20 else if hi ≤ 8 / 100 then 3 / 10
  else 0

/-- Integer `K` of `Record::check` (Appendix C, "Integer widths"). -/
def auxK (small : Bool) (j i k : ℕ) : ℕ :=
  if j = 3 then (if small then 30 else 23) * i + (100 - (if small then 30 else 23)) * k
  else if small then 3000 * i + 7000 * k + (if j = 2 then 10000 * 32 else 0)
  else 2829 * i + 7700 * k + (if j = 1 then 529 * 32 else if j = 2 then 10529 * 32 else 0)

/-- Scalar `D₀(T)` of `Record::check`, as a rational function of `t = T / E` divided by `E`. -/
def auxScalar (small : Bool) (j : ℕ) (t : ℚ) : ℚ :=
  if j = 3 then 1 - t
  else if small then 87 - (if j = 2 then 0 else 100) * t
  else 95 - (if j = 0 then 123 else if j = 1 then 100 else 0) * t

/-- Multiplicity of the `l`-th slot (`l = 32, 64, ...` below `i`) in `Record::check`. -/
def auxMult (small : Bool) (i k l : ℕ) : ℕ :=
  (if small then 30 else 23) * min 32 (i - l) + (100 - (if small then 30 else 23)) * min 32 (k - l)

/-- The non-leading normalized widths of `Record::check` (slots `l = 32, 64, ..., < i`):
`mult * D₀(t) / K` at `t = lo, hi`. -/
def auxTailWidths (small : Bool) (j i k : ℕ) (lo hi : ℚ) : List (ℚ × ℚ) :=
  ((List.range (i / 32 + 1)).filter (fun s => 1 ≤ s ∧ 32 * s < i)).map fun s =>
    ((auxMult small i k (32 * s) : ℚ) * auxScalar small j lo / (auxK small j i k : ℚ),
     (auxMult small i k (32 * s) : ℚ) * auxScalar small j hi / (auxK small j i k : ℚ))

/-- The law built by `Record::check` for an auxiliary-list row (`small = true` for `small.txt`):
leading width = remainder `(1 - t) - ∑ others`, prices `p/P`, fee `f/E`, tilt `c/100`. -/
def auxLawQ (small : Bool) (seg : ClmV5.AuxSeg) : LawQ :=
  let j : ℕ := match seg.case with
    | .case0 => 0 | .case1 => 1 | .case2 => 2 | .case3 => 3
  let lo : ℚ := (seg.t0Num : ℚ) / EQ
  let hi : ℚ := (seg.t1Num : ℚ) / EQ
  let tailW := auxTailWidths small j seg.k0Num seg.k1Num lo hi
  { lo := lo
    hi := hi
    p0 := (seg.p0Num : ℚ) / PQ
    p1 := (seg.p1Num : ℚ) / PQ
    fee := (seg.feeNum : ℚ) / EQ
    tilt := (seg.tiltNum : ℚ) / 100
    eta := etaOfHi hi
    widths := ((1 - lo) - (tailW.map Prod.fst).sum, (1 - hi) - (tailW.map Prod.snd).sum) :: tailW }

/-! ## The laws built by `checkBox` (fixed boxes) -/

/-- Fixed-box price curve `B(t)` (eq. (16)) on rationals. -/
def boxPriceQ (b : ClmV3.FixedBox) (t : ℚ) : ℚ :=
  max (49 / 100 * t) (t + b.alpha * (max (t - b.h) 0 - b.l * t) + b.beta * (max (t - b.H_minus) 0 - b.m * t))

/-- Rounding up to a multiple of `10^{-12}` (C++ `up(b * P, E^3)`). -/
def roundUp12Q (x : ℚ) : ℚ := (⌈x * PQ⌉ : ℚ) / PQ

/-- `top = min(M, h + U, H + V)`. -/
def boxTop (b : ClmV3.FixedBox) : ℚ := min (66 / 100) (min (b.h + b.U) (b.H + b.V))

/-- `D_k(t)` of eq. (17) on rationals. -/
def boxPartial (b : ClmV3.FixedBox) (t : ℚ) (k : ℕ) : ℚ :=
  if k = 0 then 0 else min (1 - t) (min (k * b.h + b.U - max (t - b.h) 0) (k * b.H + b.V - max (t - b.H) 0))

/-- The candidate cuts of `checkBox` strictly inside `(0, top)`, together with `0` and `top`,
sorted and deduplicated. -/
def boxCuts (b : ClmV3.FixedBox) : List ℚ :=
  let top := boxTop b
  let nj : ℕ := Nat.ceil (1 / b.h)
  let cand : List ℚ :=
    [b.h, b.H, b.H_minus, 2 / 100, 5 / 100, 8 / 100] ++
      ((List.range (nj + 1)).filter (fun j => 1 ≤ j ∧ (j : ℚ) * b.h < 1)).flatMap fun j =>
        [1 - j * b.h - b.U, 1 - j * b.H - b.V, (j + 1) * b.h + b.U - j * b.H - b.V]
  ((0 :: top :: cand.filter (fun x => 0 < x ∧ x < top)).mergeSort (· ≤ ·)).dedup

/-- The rival widths of `checkBox` on `[a, b]`: the increments of `D_k` at `a` and `b`
(`k = 1, 2, ...` up to `370`), keeping the varying increment first and dropping increments that
vanish at both endpoints. -/
def boxWidths (bx : ClmV3.FixedBox) (a b : ℚ) : List (ℚ × ℚ) :=
  let incs : List (ℚ × ℚ) := (List.range 370).map fun k =>
    (boxPartial bx a (k + 1) - boxPartial bx a k, boxPartial bx b (k + 1) - boxPartial bx b k)
  incs.filter (fun w => w.1 ≠ w.2) ++ incs.filter (fun w => w.1 = w.2 ∧ w.1 ≠ 0)

/-- The law of `checkBox` on the segment `[a, b]` (tilt `3.3`, no allowance, prices rounded up
to `10^{-12}`). -/
def boxLawQ (bx : ClmV3.FixedBox) (a b : ℚ) : LawQ :=
  { lo := a, hi := b, p0 := roundUp12Q (boxPriceQ bx a), p1 := roundUp12Q (boxPriceQ bx b),
    fee := 0, tilt := 33 / 10, eta := etaOfHi b, widths := boxWidths bx a b }

/-- All laws of a fixed box, one per consecutive pair of `boxCuts`. -/
def boxLawsQ (bx : ClmV3.FixedBox) : List LawQ :=
  let g := boxCuts bx
  (g.zip g.tail).map fun p => boxLawQ bx p.1 p.2

/-- Decidable side conditions on the laws of a fixed box, checked on rationals (all hold for the
boxes of `tail.txt` and `bridge.txt`; they let the soundness proof pick, for each `t`, a law whose
widths are all positive at `t`, and control the rounding of the price chord):
* at a right endpoint that is `top` or a smoothing breakpoint `0.02, 0.05, 0.08`, every width of
  the law is positive (elsewhere, a width vanishing at `hi` is handled by the next law);
* the price curve `B` has no kink of `max(δ t, ·)` strictly inside a law
  (`δ lo ≤ B₂(lo) ∧ δ hi ≤ B₂(hi)` or the reverse, `B₂` the second branch of (16));
* `lo = 0` or `lo ≥ 10^{-6}`, and `hi ≥ 10^{-6}`. -/
def BoxSegOK (bx : ClmV3.FixedBox) (L : LawQ) : Prop :=
  let sec : ℚ → ℚ := fun t =>
    t + bx.alpha * (max (t - bx.h) 0 - bx.l * t) + bx.beta * (max (t - bx.H_minus) 0 - bx.m * t)
  ((L.hi = boxTop bx ∨ L.hi = 2 / 100 ∨ L.hi = 5 / 100 ∨ L.hi = 8 / 100) →
    ∀ w ∈ L.widths, 0 < w.2) ∧
  ((49 / 100 * L.lo ≤ sec L.lo ∧ 49 / 100 * L.hi ≤ sec L.hi) ∨
    (sec L.lo ≤ 49 / 100 * L.lo ∧ sec L.hi ≤ 49 / 100 * L.hi)) ∧
  (L.lo = 0 ∨ 1 / 1000000 ≤ L.lo) ∧ 1 / 1000000 ≤ L.hi

/-- Decidable side conditions on an auxiliary-list row (asserted in `Record::check`):
`32 ≤ i ≤ 40·32`, `k ≤ i`, `k ≤ 12·32`, and `k ≥ 32` outside case 3. -/
def AuxRowOK (seg : ClmV5.AuxSeg) : Prop :=
  32 ≤ seg.k0Num ∧ seg.k0Num ≤ 1280 ∧ seg.k1Num ≤ seg.k0Num ∧ seg.k1Num ≤ 384 ∧
  (seg.case ≠ .case3 → 32 ≤ seg.k1Num)

/-! ## The full certificate -/

/-- The (V5) certificate (target `γ₀ = 0.60001`, cost table `paperCostTable`):
* every law of every fixed box in `tail.txt ++ bridge.txt` is well formed, satisfies the
  decidable side conditions `BoxSegOK`, and is certified (`checkBox(box, 80)` returns true);
* every row of `bank.txt` (resp. `small.txt`) parses, satisfies `AuxRowOK`, its law is well
  formed and certified (`Record::check(70, false)` resp. `Record::check(0, true)` returns true).

The checker side provides `checkV5_sound : checkV5 = true → V5Cert`. -/
def V5Cert : Prop :=
  (∀ box ∈ ClmV3.tailBoxes ++ ClmV3.bridgeBoxes,
    ∀ L ∈ boxLawsQ box, L.WellFormed ∧ BoxSegOK box L ∧ LawCert gammaChk paperCostTable L) ∧
  (∀ line ∈ ClmV5.bankLines, ∃ seg : ClmV5.AuxSeg, ClmV5.parseLine line = some seg ∧
    AuxRowOK seg ∧ (auxLawQ false seg).WellFormed ∧
    LawCert gammaChk paperCostTable (auxLawQ false seg)) ∧
  (∀ line ∈ ClmV5.smallLines, ∃ seg : ClmV5.AuxSeg, ClmV5.parseLine line = some seg ∧
    AuxRowOK seg ∧ (auxLawQ true seg).WellFormed ∧
    LawCert gammaChk paperCostTable (auxLawQ true seg))

end UL.Proof_clm_v5
