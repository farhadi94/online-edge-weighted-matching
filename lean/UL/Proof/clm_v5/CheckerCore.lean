import Std.Data.HashMap
set_option autoImplicit false

/-!
# Computable port of `certificate/scan/opponent/marked.cpp` (claim (V5))

This file is a step-by-step port of the C++ verifier `marked.cpp` to Lean, using unbounded `Int`
arithmetic.  It deliberately imports no Mathlib, so that it can be compiled into a small native
executable (`V5Main.lean`) and evaluated quickly by `native_decide`.

Conventions (Appendix C):
* spend coordinates `t` have scale `E = 10^8`; phases `q` have scale `R = 1024 E`;
* scores and probabilities have scale `D = 2^44` and `W = 2^54`;
* comparison prices have scale `P = 10^12`.

Rounding.  Every C++ division in `marked.cpp` is applied to a nonnegative numerator and a positive
denominator (or is exact), so C++ truncation agrees with Lean's `Int` division `/` (`Int.ediv`, which
is floor division for positive divisors).  `up a b` is ceiling division, `down a b` is floor
division, `mul a b = ⌊a b / D⌋` (C++ `B(a)*b >> 44`) and `mulup a b = ⌈a b / D⌉`.
Because `Int` is unbounded, the 128-bit overflow guards of the C++ code are unnecessary; all other
`assert`s that constrain the data are kept and make the check fail (`none` / `false`).
-/

namespace UL.ClmV5Check

/-! ## Constants (`marked.cpp`, lines 20–26) -/

/-- Spend scale `E = 10^8`. -/
def E : Int := 100000000
/-- Phase scale `R = 1024 E`. -/
def R : Int := 102400000000
/-- Score scale `D = 2^44`. -/
def D : Int := 17592186044416
/-- Probability scale `W = 2^54`. -/
def W : Int := 18014398509481984
/-- Comparison-price scale `P = 10^12`. -/
def P : Int := 1000000000000
/-- Largest number of rivals in a law (`NB`). -/
def NB : Nat := 370
/-- Number of occupancy mesh intervals `N = 20` (mesh points `0..N`). -/
def N : Nat := 20
/-- Number of exposure-knot intervals `L = 11`. -/
def L : Nat := 11
/-- Number of (key class, rival bit) columns `T = 8`. -/
def TT : Nat := 8
/-- Largest number of width groups plus one (`GG`). -/
def GG : Nat := 9
/-- Spend cap `M = 0.66`. -/
def M : Int := 66000000
/-- Lower price slope `δ = 0.49`. -/
def low : Int := 49000000
/-- Target ratio `γ₀ = 0.60001`. -/
def gamma0 : Int := 60001000

/-! ## Rounded arithmetic (`up`, `down`, `mul`, `mulup`, `disp`) -/

/-- Ceiling division `⌈a / b⌉ = ⌊(a + b - 1) / b⌋` for `b > 0` (C++ `up`). -/
@[inline] def up (a b : Int) : Int := (a + (b - 1)) / b
/-- Floor division `⌊a / b⌋` for `b > 0` (C++ `down`). -/
@[inline] def down (a b : Int) : Int := a / b
/-- `⌊a b / D⌋` (C++ `mul`, an arithmetic shift by 44). -/
@[inline] def mul (a b : Int) : Int := (a * b) / D
/-- `⌈a b / D⌉` (C++ `mulup a b = -mul(a, -b)`). -/
@[inline] def mulup (a b : Int) : Int := (a * b + (D - 1)) / D
/-- Positive part `max 0 v` (C++ `disp`). -/
@[inline] def disp (v : Int) : Int := max 0 v

/-- Bounded `Array` read with default `0`. -/
@[inline] def rd (a : Array Int) (i : Nat) : Int := a.getD i 0

/-! ## The cost table and the binomial table (`init`) -/

/-- Raw input of `init`: the file `posterior-opponent.txt`.
`knots` are the 12 exposure knots in units of `1/10000`, `cuts` the 5 priority cuts in units of
`1/10000`, `reserve` the 12 baselines (scale `10^9`) and `cost` the `12 × 8` rows of 21 cost values
(scale `10^9`), row `8 i + k` for knot `i` and column `k = 2 τ + e`. -/
structure TableData where
  knots : Array Int
  cuts : Array Int
  reserve : Array Int
  cost : Array (Array Int)

/-- Precomputed context: scaled knots, cost table and the binomial table `prob`. -/
structure Ctx where
  /-- Exposure knots in phase units `R` (`knots[i] *= R / 10000`). -/
  knots : Array Int
  reserve : Array Int
  cost : Array (Array Int)
  /-- `prob[n][j][k]`, flattened as `(n * (NB+1) + j) * 4 + k`. -/
  prob : Array Int

/-- Flat index of `prob[n][j][k]`. -/
@[inline] def probIdx (n j k : Nat) : Nat := (n * (NB + 1) + j) * 4 + k

/-- One step of the rounded-down binomial recursion: row `i - 1` to row `i` of the pmf of
`Bin(i, p / 10000)`, updating `w[j]` for `j = i, i-1, …, 0` (C++ inner loop of `init`). -/
def binomStep (p : Int) (i : Nat) (w : Array Int) : Array Int :=
  (List.range (i + 1)).foldl (fun w jj =>
    let j := i - jj
    let prev : Int := if j > 0 then p * rd w (j - 1) else 0
    w.set! j (((10000 - p) * rd w j + prev) / 10000)) w

/-- The binomial table `prob` of `init` (before and after normalization).  For each adjacent pair
of priority cuts `k` and direction `dir`, the binomial tails (rounded down) are accumulated; then
`prob[n][j][k] = max(0, prob[n][j][k] - W) / (n + 1)`. -/
def mkProb (cuts : Array Int) : Array Int := Id.run do
  let mut prob : Array Int := Array.replicate ((NB + 1) * (NB + 1) * 4) 0
  for k in [0:4] do
    for dir in [0:2] do
      let p : Int := if dir == 1 then 10000 - rd cuts k else rd cuts (k + 1)
      let mut w : Array Int := (Array.replicate (NB + 2) (0 : Int)).set! 0 W
      for i in [1:NB + 2] do
        w := binomStep p i w
        let mut s : Int := 0
        for jj in [0:i] do
          let j := i - jj
          s := s + rd w j
          let col := if dir == 1 then i - j else j - 1
          let idx := probIdx (i - 1) col k
          prob := prob.set! idx (rd prob idx + s)
  for n in [0:NB + 1] do
    for j in [0:n + 1] do
      for k in [0:4] do
        let idx := probIdx n j k
        prob := prob.set! idx (disp (rd prob idx - W) / ((n : Int) + 1))
  return prob

/-- Input assertions of `init` on the cost table. -/
def TableData.ok (t : TableData) : Bool :=
  t.knots.size == L + 1 && t.cuts.size == 5 && t.reserve.size == L + 1 &&
  t.cost.size == (L + 1) * TT && t.cost.all (fun r => r.size == N + 1) &&
  rd t.knots 0 == 0 && rd t.knots L ≤ 50000 && t.knots.contains 10000 &&
  (List.range L).all (fun i => rd t.knots i < rd t.knots (i + 1)) &&
  rd t.cuts 0 == 0 && rd t.cuts 4 == 10000 &&
  (List.range 4).all (fun i => rd t.cuts i < rd t.cuts (i + 1)) &&
  t.reserve.all (fun r => 0 ≤ r && r ≤ 1000000000) &&
  (List.range ((L + 1) * TT)).all (fun row =>
    let c := t.cost.getD row #[]
    (row ≥ TT || rd c 0 == 0) &&
    (List.range (N + 1)).all (fun v =>
      let y := rd c v
      0 ≤ y && y ≤ 1000000000 &&
      (v == 0 ||
        (let dx := y - rd c (v - 1)
         0 ≤ dx && (N : Int) * dx ≤ 1000000000 &&
         (v == 1 || dx ≥ rd c (v - 1) - rd c (v - 2))))))

/-- Build the context (C++ `init`). -/
def mkCtx (t : TableData) : Ctx where
  knots := t.knots.map (· * (R / 10000))
  reserve := t.reserve
  cost := t.cost
  prob := mkProb t.cuts

/-- `prob[n][j][k]`. -/
@[inline] def Ctx.probAt (c : Ctx) (n j k : Nat) : Int := rd c.prob (probIdx n j k)
/-- Largest phase knot `knots[L]`. -/
@[inline] def Ctx.top (c : Ctx) : Int := rd c.knots L
/-- `cost[i][k][v]`. -/
@[inline] def Ctx.costAt (c : Ctx) (i k v : Nat) : Int := rd (c.cost.getD (i * TT + k) #[]) v

/-! ## Interpolated cost values (`Values::load`) -/

/-- Cost rows at one phase, scaled by `D`: `f[k][i]` flattened as `k * (N+1) + i`, and the
baseline `a`. -/
structure Values where
  f : Array Int
  a : Int
  deriving Inhabited

/-- Index of the knot segment containing `q`: the number of `i ∈ [1, L)` with `knots[i] < q`
(C++ `while (j + 1 < L && knots[j + 1] < q) j++`; knots are increasing). -/
def segIndex (c : Ctx) (q : Int) : Nat :=
  ((List.range (L - 1)).filter (fun i => decide (rd c.knots (i + 1) < q))).length

/-- Linear interpolation `((x r + y s) D) / ((r + s) 10^9)`, rounded up if `above`, else down
(C++ lambda `ler`). -/
@[inline] def ler (x y r s : Int) (above : Bool) : Int :=
  let b := (x * r + y * s) * D
  let e := (r + s) * 1000000000
  (b + (if above then e - 1 else 0)) / e

/-- `Values::load(q, post)`: interpolate the cost table at phase `min(q, knots[L])`; rows rounded
up iff `post`, the baseline rounded the other way. -/
def loadValues (c : Ctx) (q0 : Int) (post : Bool) : Values :=
  let q := min q0 c.top
  let j := segIndex c q
  let r := rd c.knots (j + 1) - q
  let s := q - rd c.knots j
  { f := Id.run do
      let mut f : Array Int := Array.mkEmpty (TT * (N + 1))
      for k in [0:TT] do
        for i in [0:N + 1] do
          f := f.push (ler (c.costAt j k i) (c.costAt (j + 1) k i) r s post)
      return f
    a := ler (rd c.reserve j) (rd c.reserve (j + 1)) r s (!post) }

/-- `f[k][i]`. -/
@[inline] def Values.at (v : Values) (k i : Nat) : Int := rd v.f (k * (N + 1) + i)

/-! ## Laws: compressed position masses (`Law::build`) -/

/-- A width pair `(x, y)`: the rival's mass at spend `a` and at spend `b` (scale `E K`). -/
abbrev Width := Int × Int

/-- The arcs at one position: positions `(x, y)` at the two ends of the spend interval, and for
each kept column `tag = 2 τ + e` the weights `wt[l]` for each group `l < J` (scale `W`).
(C++ keeps a flat list of arcs `{x, y, wt, tag}`; arcs at the same position are consecutive.) -/
structure ArcGroup where
  x : Int
  y : Int
  arcs : Array (Nat × Array Int)
  deriving Inhabited

/-- A compressed law on the spend interval `[lo, hi]` (C++ `Law`). -/
structure Law where
  lo : Int
  hi : Int
  K : Int
  p0 : Int
  p1 : Int
  rate : Int
  eta : Int
  tilt : Int
  missing : Array Int
  arcs : Array ArcGroup
  J : Nat
  /-- Rival count `n` (used only for diagnostics). -/
  n : Nat := 0

/-- Linear position of an arc at spend `t` (C++ `Law::pos`); `none` if `(b - a) ∤ (hi - lo)`. -/
@[inline] def Law.pos (law : Law) (a b t : Int) : Option Int :=
  if (b - a) % (law.hi - law.lo) == 0 then
    some (a + (t - law.lo) * ((b - a) / (law.hi - law.lo)))
  else none

/-- The chord of the two comparison prices at `t`, rounded down and up, in units of `D`
(C++ `Law::price`). -/
@[inline] def Law.price (law : Law) (t : Int) : Int × Int :=
  let num := (law.p0 * (law.hi - t) + law.p1 * (t - law.lo)) * D
  let den := P * (law.hi - law.lo)
  (num / den, up num den)

/-- Smoothing parameter `η` (in units of `1/100`... as in C++: 15, 20, 30 or 0) by right
endpoint `b`. -/
def etaOf (b : Int) : Int :=
  if b ≤ 2000000 then 15 else if b ≤ 5000000 then 20 else if b ≤ 8000000 then 30 else 0

/-- Insert a width into a sorted association list of (width, multiplicity). -/
def addGroup : List (Width × Nat) → Width → List (Width × Nat)
  | [], w => [(w, 1)]
  | (v, k) :: rest, w =>
    if v == w then (v, k + 1) :: rest
    else if w.1 < v.1 || (w.1 == v.1 && w.2 < v.2) then (w, 1) :: (v, k) :: rest
    else (v, k) :: addGroup rest w

/-- Compression knots `knots0` on `[0, common]` (quadratic spacing towards both ends). -/
def compressKnots (grid : Nat) (common : Int) : Array Int := Id.run do
  let g : Int := grid
  let mut out : Array Int := #[]
  for i in [0:grid + 1] do
    let mi : Int := min (i : Int) (g - i)
    let p := 2 * mi * mi * common / (g * g)
    let z := if 2 * (i : Int) ≤ g then p else common - p
    if out.isEmpty || z > out.back! then out := out.push z
  return out

/-- `upper_bound(knots0.begin() + 1, knots0.end() - 1, v)` as an index into `knots0`:
the first index `i ∈ [1, size-1)` with `knots0[i] > v`, or `size - 1`. Binary search. -/
def upperIdx (ks : Array Int) (v : Int) : Nat := Id.run do
  let mut lo := 1
  let mut hi := ks.size - 1
  -- invariant: answer in [lo, hi]
  for _ in [0:64] do
    if lo < hi then
      let mid := (lo + hi) / 2
      if rd ks mid > v then hi := mid else lo := mid + 1
  return lo

/-- Weights of one composition (C++ `WT weight`), flattened as `h * J + l`, for `h < T` and
`l < J = g + 1`. `u = prob[n][j][h] sum / W`; group `l < g` contributes
`u (m_l - k_l) / m_l` (not yet placed) and `u k_l / m_l` (placed); the new rival (`l = g`) uses
`prob[n+1]`. -/
def compWeights (c : Ctx) (n j g J : Nat) (m ks : Array Nat) (sum : Int) : Array Int := Id.run do
  let mut wt : Array Int := Array.replicate (TT * J) 0
  for h in [0:TT / 2] do
    let u := c.probAt n j h * sum / W
    for l in [0:g] do
      let ml : Int := m.getD l 1
      let kl : Int := ks.getD l 0
      wt := wt.set! ((2 * h) * J + l) (u * (ml - kl) / ml)
      wt := wt.set! ((2 * h + 1) * J + l) (u * kl / ml)
    wt := wt.set! ((2 * h) * J + g)
      (c.probAt (n + 1) j h * sum / W * ((n : Int) - j + 1) / ((n : Int) + 1))
    wt := wt.set! ((2 * h + 1) * J + g)
      (c.probAt (n + 1) (j + 1) h * sum / W * ((j : Int) + 1) / ((n : Int) + 1))
  return wt

/-- Accumulator for `byMass`: a key index and the accumulated `T × J` weights per key. -/
structure MassMap where
  index : Std.HashMap Width Nat := {}
  keys : Array Width := #[]
  vals : Array (Array Int) := #[]

/-- `deposit(v, u, num, den)`: add `weight * num / den` to the bucket of position `(v, u)`. -/
def MassMap.deposit (mm : MassMap) (TJ : Nat) (wt : Array Int) (key : Width)
    (num den : Int) : MassMap :=
  if num == 0 then mm else
  match mm.index.get? key with
  | some i =>
    { mm with vals := mm.vals.modify i (fun z => Id.run do
        let mut z := z
        for h in [0:TJ] do
          z := z.set! h (rd z h + rd wt h * num / den)
        return z) }
  | none =>
    let z := Id.run do
      let mut z : Array Int := Array.replicate TJ 0
      for h in [0:TJ] do
        z := z.set! h (rd wt h * num / den)
      return z
    { index := mm.index.insert key mm.vals.size, keys := mm.keys.push key,
      vals := mm.vals.push z }

/-- `Law::build`: position masses of the rivals by binomial convolution over group compositions
`H(k)` (uniform random order of the rivals), compression of positions onto the knots `knots0`,
and dropping light paths (weights `< 64` units of `W`), whose mass is recorded in `missing`. -/
def buildLaw (c : Ctx) (a b unit pa pb fee tilt : Int) (r : Array Width) (grid : Nat) :
    Option Law := do
  let K := unit
  unless 0 ≤ a && a < b && b ≤ M && 0 < K && K ≤ 6000000 do none
  unless pa ≥ 0 && pb ≥ 0 && pa ≤ P && pb ≤ P && (a != 0 || pa == 0) do none
  unless 0 ≤ fee && fee ≤ E / 100 && 0 ≤ tilt && tilt ≤ 400 do none
  let eta := etaOf b
  unless [2000000, 5000000, 8000000].all (fun e : Int => e ≤ a || b ≤ e) do none
  let n := r.size
  unless 0 < n && n < NB do none
  unless r.all (fun (x, y) => 0 ≤ x && x ≤ K * E && 0 ≤ y && y ≤ K * E) do none
  let ex0 := r.foldl (fun s w => s + w.1) 0
  let ey0 := r.foldl (fun s w => s + w.2) 0
  unless ex0 == K * (E - a) && ey0 == K * (E - b) do none
  -- The first width is exceptional; all others vary proportionally along [a, b].
  let (x0, y0) := r[0]!
  let ex := ex0 - x0
  let ey := ey0 - y0
  unless (List.range (n - 1)).all (fun i =>
      let (x, y) := r[i + 1]!
      ex * y == ey * x) do none
  let groups := (List.range (n - 1)).foldl (fun gs i => addGroup gs r[i + 1]!) []
  let w : Array Width := #[(x0, y0)] ++ (groups.map (·.1)).toArray
  let m : Array Nat := #[1] ++ (groups.map (·.2)).toArray
  -- `step[l]` is the mixed-radix place value of group `l`; `sz` the number of compositions.
  let mut step : Array Nat := #[1]
  let mut sz : Nat := 2
  for (_, k) in groups do
    step := step.push sz
    unless sz ≤ 3000000 / (k + 1) do none
    sz := sz * (k + 1)
  let g := m.size
  let J := g + 1
  unless J ≤ GG && grid ≤ 1000 do none
  unless (ex - ey) % (b - a) == 0 do none
  let common : Int := Int.ofNat (Nat.gcd (Nat.gcd ex.natAbs ey.natAbs) ((ex - ey) / (b - a)).natAbs)
  let knots0 : Array Int :=
    if grid != 0 && common > grid && (sz : Int) > grid then compressKnots grid common else #[]
  unless knots0.isEmpty || (rd knots0 0 == 0 && knots0.back! == common) do none
  let TJ := TT * J
  let mut comp : Array Int := Array.mkEmpty sz
  let mut mm : MassMap := {}
  for index in [0:sz] do
    -- Decode the composition `k` and its total `j`, positions `x`, `y`.
    let mut ks : Array Nat := Array.mkEmpty g
    let mut j : Nat := 0
    let mut x : Int := 0
    let mut y : Int := 0
    for l in [0:g] do
      let kl := (index / step[l]!) % (m[l]! + 1)
      ks := ks.push kl
      j := j + kl
      x := x + kl * w[l]!.1
      y := y + kl * w[l]!.2
    -- Conditional distribution of the first `j` positions of a uniform permutation of the
    -- rivals: probability (scale `W`) that the composition of the first `j` is `ks`.
    let mut sum : Int := if index == 0 then W else 0
    for l in [0:g] do
      if ks[l]! != 0 then
        sum := sum + rd comp (index - step[l]!) * ((m[l]! : Int) - ks[l]! + 1) /
          ((n : Int) - j + 1)
    unless 0 ≤ sum && sum ≤ W do none
    comp := comp.push sum
    let wt := compWeights c n j g J m ks sum
    if knots0.isEmpty then
      mm := mm.deposit TJ wt (x, y) 1 1
    else
      let f := ex / common
      let d := ey / common
      let k0 : Int := ks[0]!
      let v := if f != 0 then (x - x0 * k0) / f else (y - y0 * k0) / d
      unless 0 ≤ v && v ≤ common && x == x0 * k0 + f * v && y == y0 * k0 + d * v do none
      let it := upperIdx knots0 v
      let lk := rd knots0 (it - 1)
      let hk := rd knots0 it
      mm := mm.deposit TJ wt (x0 * k0 + f * lk, y0 * k0 + d * lk) (hk - v) (hk - lk)
      mm := mm.deposit TJ wt (x0 * k0 + f * hk, y0 * k0 + d * hk) (v - lk) (hk - lk)
  -- Drop light paths; their mass goes to `missing`.
  let mut missing : Array Int := Array.replicate J W
  let mut arcs : Array ArcGroup := #[]
  for i in [0:mm.keys.size] do
    let (px, py) := mm.keys[i]!
    let items := mm.vals[i]!
    let mut grp : Array (Nat × Array Int) := #[]
    for k in [0:TT] do
      let v := (List.range J).map (fun l => rd items (k * J + l))
      if v.foldl max (rd items (k * J)) < 64 then continue
      grp := grp.push (k, v.toArray)
      for l in [0:J] do
        missing := missing.set! l (rd missing l - rd items (k * J + l))
    if !grp.isEmpty then arcs := arcs.push { x := px, y := py, arcs := grp }
  unless missing.all (fun v => 0 ≤ v && v ≤ 1000000000) do none
  return { lo := a, hi := b, K := K, p0 := pa, p1 := pb, rate := fee, eta := eta, tilt := tilt,
           missing := missing, arcs := arcs, J := J, n := n }

/-! ## Lower hulls, the split, and supporting lines (`Spline`, `Dual`) -/

/-- Pop the last hull vertex while it is not strictly below the chord to `k` (C++ `while`). -/
def hullPop (v : Array Int) (k : Nat) : Nat → Array Nat → Array Nat
  | 0, st => st
  | fuel + 1, st =>
    if st.size ≥ 2 then
      let i := st[st.size - 2]!
      let p := st[st.size - 1]!
      if (rd v p - rd v i) * ((k : Int) - p) < (rd v k - rd v p) * ((p : Int) - i) then st
      else hullPop v k fuel st.pop
    else st

/-- Vertices of the lower convex hull of `(k, v[k])`, `k = 0..N`. -/
def lowerHull (v : Array Int) : Array Nat :=
  (List.range (N + 1)).foldl (fun st k => (hullPop v k st.size st).push k) #[]

/-- Minimum of `v[0..N]`. -/
def minVal (v : Array Int) : Int := (List.range (N + 1)).foldl (fun m k => min m (rd v k)) (rd v 0)

/-- Accumulators of the split (eq. split): the minimum of the lower hull on `[X, u]` separates as
`h(X) + g(u)`.  `h[k][l]`, `g[k][l]` flattened as `k * J + l`. -/
structure Spline where
  h : Array Int
  g : Array Int
  deriving Inhabited

/-- Empty spline accumulators for `J` groups. -/
def Spline.empty (J : Nat) : Spline :=
  { h := Array.replicate ((N + 1) * J) 0, g := Array.replicate ((N + 1) * J) 0 }

/-- `Spline::add`: add the weighted lower envelope of `v`.  On a nondecreasing hull segment the
envelope value goes to `h`; on a decreasing segment `h` gets `least` and `g` gets the excess. -/
def Spline.add (sp : Spline) (v : Array Int) (wt : Array Int) (J : Nat) : Spline := Id.run do
  let least := minVal v
  let hull := lowerHull v
  let mut h := sp.h
  let mut g := sp.g
  for b in [1:hull.size] do
    let i := hull[b - 1]!
    let e := hull[b]!
    let r := down (rd v e - rd v i) ((e : Int) - i)
    for k in [i:e] do
      let val := rd v i + r * ((k : Int) - i)
      if r ≥ 0 then
        for l in [0:J] do
          h := h.set! (k * J + l) (rd h (k * J + l) + rd wt l * val)
      else
        for l in [0:J] do
          h := h.set! (k * J + l) (rd h (k * J + l) + rd wt l * least)
          g := g.set! (k * J + l) (rd g (k * J + l) + rd wt l * (val - least))
  for l in [0:J] do
    h := h.set! (N * J + l) (rd h (N * J + l) + rd wt l * rd v N)
  return { h := h, g := g }

/-- A linear lower bound `a + b ℓ + c u` (scale `D`) in the two exposure statistics. -/
structure Dual where
  a : Int := 0
  b : Int := 0
  c : Int := 0
  deriving Inhabited

/-- Value `a + ⌊b ℓ / D⌋ + ⌊c u / D⌋`. -/
@[inline] def Dual.value (z : Dual) (l u : Int) : Int := z.a + mul z.b l + mul z.c u

/-- First index of the minimum of `v[0..N]`. -/
def argMin (v : Array Int) : Nat :=
  (List.range (N + 1)).foldl (fun m k => if rd v k < rd v m then k else m) 0

/-- `Dual::support(v, l, u)`: add a supporting line of the lower convex envelope of `v` valid on
occupancies in `[l N / D, u N / D]`.  If the minimiser lies in the range, add the constant
minimum; otherwise take the hull edge through the nearest endpoint `y`.  `none` if no such edge
exists (C++ `assert(false)`). -/
def Dual.support (z : Dual) (v : Array Int) (l u : Int) : Option Dual :=
  let m := argMin v
  let Ni : Int := N
  if (m : Int) * D ≥ l * Ni && (m : Int) * D ≤ u * Ni then
    some { z with a := z.a + rd v m }
  else
    let right := (m : Int) * D < l * Ni
    let y := if right then l else u
    let hull := lowerHull v
    let edges := (List.range (hull.size - 1)).map (fun h => (hull[h]!, hull[h + 1]!))
    let skip := fun (e : Nat × Nat) =>
      y * Ni > D * (e.2 : Int) || (right && rd v e.2 < rd v e.1)
    match edges.find? (fun e => !skip e) with
    | none => none
    | some (i, p) =>
      if !right && rd v p > rd v i then none
      else if !(D * (i : Int) ≤ y * Ni) then none
      else
        let a := down ((p : Int) * rd v i - (i : Int) * rd v p) ((p : Int) - i)
        let slope := down (Ni * (rd v p - rd v i)) ((p : Int) - i)
        if right then some { z with a := z.a + a, b := z.b + slope }
        else some { z with a := z.a + a, c := z.c + slope }

/-! ## Evaluation of one face (`evaluate`) -/

/-- A phase line `q(t) = base - rate t` (scale `R`; `t` in units of `E`). -/
structure Phase where
  base : Int
  rate : Int
  deriving BEq, Inhabited

/-- `q(t)`. -/
@[inline] def Phase.at (ph : Phase) (t : Int) : Int := ph.base - ph.rate * t

/-- A face: the four Bernstein-coefficient lower bounds `z[k]` (spend degree 3, `k = 0..3`) and the
exposure statistics `ℓ`, `u` at both ends of the spend interval. -/
structure Face where
  z : Array Dual
  l0 : Int
  l1 : Int
  u0 : Int
  u1 : Int
  deriving Inhabited

/-- `ℓ` at end `i` (0 or 1). -/
@[inline] def Face.lAt (f : Face) (i : Nat) : Int := if i == 0 then f.l0 else f.l1
/-- `u` at end `i` (0 or 1). -/
@[inline] def Face.uAt (f : Face) (i : Nat) : Int := if i == 0 then f.u0 else f.u1

/-- Lower bound on `D exp(q / R)` by the degree-28 Horner scheme, rounded down. -/
def expLower (q : Int) : Int :=
  (List.range 28).foldl (fun v jj => D + v * q / (R * ((28 - jj : Nat) : Int))) D

/-- `ℓ = D - ⌈D² / v⌉` (lower bound on `D (1 - e^{-q})`) and `u = min(D, ⌈D q / R⌉)`. -/
def expStats (q : Int) : Int × Int :=
  let v := expLower q
  (D - up (D * D) v, min D (up (D * q) R))

/-- Branch of the occupancy interpolation (C++ `Branch`): `index = w j + r` with
`j = min(N - 1, index / w)` (`j = 0` if `w = 0`). -/
structure Branch where
  w : Int
  r : Int
  j : Nat
  /-- `w - r` (cached). -/
  wr : Int
  deriving Inhabited

/-- `Branch(mass, index)`; `none` unless `0 ≤ r ≤ w` (C++ assertion). -/
@[inline] def mkBranch (mass index : Int) : Option Branch :=
  let j : Int := if mass != 0 then min ((N : Int) - 1) (index / mass) else 0
  let r := index - mass * j
  if 0 ≤ r && r ≤ mass then some ⟨mass, r, j.toNat, mass - r⟩ else none

/-- `Branch::value(f)`: `(w - r) f[j] + r f[j+1]` for the cost row `k` of `vals`; this is `w` times
the piecewise-linear interpolation of the row at `index / w` (mesh units). -/
@[inline] def Branch.value (br : Branch) (vals : Values) (k : Nat) : Int :=
  br.wr * vals.at k br.j + br.r * vals.at k (br.j + 1)

/-- Per-endpoint data of a face evaluation. -/
structure EndData where
  t : Int
  pl : Int
  pu : Int
  /-- `D - pl` (cached). -/
  dpl : Int
  F : Values
  G : Values
  deriving Inhabited

/-- Tag-independent data of an arc position at mesh point `v` and one end: the control term `Z`
and the two branches `A` (the arc's own mass `x`) and `B` (the rest, `total - x`). -/
structure MeshEnd where
  Z : Int
  A : Branch
  B : Branch
  deriving Inhabited

/-- `MeshEnd` for position `x`, spend mass `d = t K` and mesh point `v` (inner loop of
`evaluate`, the part not depending on the column `k`). -/
def meshEnd (law : Law) (x d : Int) (v : Nat) : Option MeshEnd := do
  let total := E * law.K
  let den := 9 * total
  let Ni : Int := N
  let vi : Int := v
  let extra0 := 9 * min (x * (Ni - vi)) (d * vi)
  let extra := if law.eta != 0 then min extra0 (law.eta * x * vi) else extra0
  let Z := D * (9 * d * (Ni - vi) + extra) / (den * Ni)
  let A ← mkBranch (9 * x) (9 * x * vi + extra)
  let B ← mkBranch (9 * (total - x)) (9 * ((total - x) * vi + d * (Ni - vi)))
  return ⟨Z, A, B⟩

/-- The four polynomial-coefficient values `val[0..3][v]` of one arc (column `k`) at occupancy
mesh point `v` (the lower polynomial in cubic Bernstein form in spend), with the tilted old rival.
`P1[i][j] = ⌈(A.value(G[j]) + B.value(G[j])) / den⌉`; `old[i][j]` is the old rival's cost with the
opponent bit flipped with probability `angle[i] / D`. -/
def arcVals (e0 e1 : EndData) (den1 den : Int) (k : Nat) (m0 m1 : MeshEnd) (ang0 ang1 : Int)
    (v : Nat) : Int × Int × Int × Int :=
  -- `P1[i][j] = up(A + B, den)`, written as `⌊(A + B + den - 1) / den⌋` with `den1 = den - 1`.
  let p1 := fun (m : MeshEnd) (G : Values) => (m.A.value G k + m.B.value G k + den1) / den
  -- `old[i][j] = raw + mul(angle[i] + (slope < 0), slope)` with `raw = F[j].f[k][v]`,
  -- `slope = F[j].f[k^1][v] - raw`.
  let raw0 := e0.F.at k v
  let raw1 := e1.F.at k v
  let slope0 := e0.F.at (k ^^^ 1) v - raw0
  let slope1 := e1.F.at (k ^^^ 1) v - raw1
  let bump0 : Int := if slope0 < 0 then 1 else 0
  let bump1 : Int := if slope1 < 0 then 1 else 0
  let p00 := p1 m0 e0.G
  let p01 := p1 m0 e1.G
  let p10 := p1 m1 e0.G
  let p11 := p1 m1 e1.G
  let o00 := raw0 + mul (ang0 + bump0) slope0
  let o01 := raw1 + mul (ang0 + bump1) slope1
  let o10 := raw0 + mul (ang1 + bump0) slope0
  let o11 := raw1 + mul (ang1 + bump1) slope1
  let cross := p01 + p10
  let sum := o01 + o10
  let Z0 := m0.Z
  let Z1 := m1.Z
  let v0 := Z0 + o00 - mulup e0.dpl p00
  let v3 := Z1 + o11 - mulup e1.dpl p11
  let v1 := 2 * Z0 + Z1 + o00 + sum - mulup e1.dpl p00 - mulup e0.dpl cross
  let v2 := 2 * Z1 + Z0 + o11 + sum - mulup e0.dpl p11 - mulup e1.dpl cross
  (v0, v1, v2, v3)

/-- Endpoint data at spend `t` for phase `ph`; `none` unless `0 ≤ q(t) ≤ knots[L]`. -/
def endData (c : Ctx) (law : Law) (ph : Phase) (t : Int) : Option EndData :=
  let (pl, pu) := law.price t
  let q := ph.at t
  if 0 ≤ q && q ≤ c.top then
    some { t := t, pl := pl, pu := pu, dpl := D - pl, F := loadValues c q false,
           G := loadValues c (q + t * 1024) true }
  else none

/-- The constant terms `r0[i+j+k]`, `r1[i+j+k]` (sums over the three binary indices, so the
binomial coefficients of the Bernstein basis are included). -/
def constTerms (law : Law) (e : Array EndData) : Array Int × Array Int := Id.run do
  let mut r0 : Array Int := #[0, 0, 0, 0]
  let mut r1 : Array Int := #[0, 0, 0, 0]
  let goal := up (gamma0 * D) E
  for i in [0:2] do
    for j in [0:2] do
      for k in [0:2] do
        let ek := e[k]!
        let ej := e[j]!
        let ti := e[i]!.t
        let s := mul (D - ek.pu) ej.G.a
        let tax := mulup goal ek.pu
        let fee := up (law.rate * D * ti) (E * E)
        r0 := r0.set! (i + j + k) (rd r0 (i + j + k) + (s * ti / E - tax - fee))
        r1 := r1.set! (i + j + k) (rd r1 (i + j + k) + (s - ej.F.a - tax))
  return (r0, r1)

/-- Process all arcs at one position `(x, y)` (C++ loop body of `evaluate`, with the
column-independent work shared between the columns): positions at both ends, then for each arc
its tilt angles, the four value rows, and their addition to the splines. -/
def addArcGroup (law : Law) (e0 e1 : EndData) (first : Nat) (arr : Array Spline)
    (grp : ArcGroup) : Option (Array Spline) := do
  let total := E * law.K
  let den := 9 * total
  let den1 := den - 1
  let x0 ← law.pos grp.x grp.y e0.t
  let x1 ← law.pos grp.x grp.y e1.t
  let d0 := e0.t * law.K
  let d1 := e1.t * law.K
  unless 0 ≤ x0 && x0 + d0 ≤ total && 0 ≤ x1 && x1 + d1 ≤ total do none
  let mut ms0 : Array MeshEnd := Array.mkEmpty (N + 1)
  let mut ms1 : Array MeshEnd := Array.mkEmpty (N + 1)
  for v in [0:N + 1] do
    ms0 := ms0.push (← meshEnd law x0 d0 v)
    ms1 := ms1.push (← meshEnd law x1 d1 v)
  let mut arr := arr
  for (k, wt) in grp.arcs do
    let mass0 := if k % 2 == 1 then total - x0 - d0 else x0
    let mass1 := if k % 2 == 1 then total - x1 - d1 else x1
    -- Flip the opponent bit under the pre-opponent mixture.
    let ang0 := law.tilt * D * e0.t * mass0 / (100 * E * total)
    let ang1 := law.tilt * D * e1.t * mass1 / (100 * E * total)
    unless 0 ≤ ang0 && ang0 ≤ D && 0 ≤ ang1 && ang1 ≤ D do none
    let mut r0 : Array Int := Array.mkEmpty (N + 1)
    let mut r1 : Array Int := Array.mkEmpty (N + 1)
    let mut r2 : Array Int := Array.mkEmpty (N + 1)
    let mut r3 : Array Int := Array.mkEmpty (N + 1)
    for v in [0:N + 1] do
      let (a0, a1, a2, a3) := arcVals e0 e1 den1 den k ms0[v]! ms1[v]! ang0 ang1 v
      r0 := r0.push a0
      r1 := r1.push a1
      r2 := r2.push a2
      r3 := r3.push a3
    let rows := #[r0, r1, r2, r3]
    for i in [first:4] do
      arr := arr.modify i (fun sp => sp.add rows[i]! wt law.J)
  return arr

/-- `evaluate(law, a, b, phase)`: the faces (one per group `h < J`) of the spend strip `[a, b]` at
phase line `ph`.  `none` on a failed assertion. -/
def evaluate (c : Ctx) (law : Law) (a b : Int) (ph : Phase) : Option (Array Face) := do
  let e0 ← endData c law ph a
  let e1 ← endData c law ph b
  let (l0, u0) := expStats (ph.at a)
  let (l1, u1) := expStats (ph.at b)
  let (r0, r1) := constTerms law #[e0, e1]
  let first := if a == 0 then 1 else 0
  let mut arr : Array Spline := Array.replicate 4 (Spline.empty law.J)
  for grp in law.arcs do
    arr ← addArcGroup law e0 e1 first arr grp
  let mut out : Array Face := Array.mkEmpty law.J
  let Ni : Int := N
  for h in [0:law.J] do
    let mut zs : Array Dual := #[{}, {}, {}, {}]
    for k in [first:4] do
      let sp := arr[k]!
      let hh := (List.range (N + 1)).toArray.map (fun j =>
        (rd sp.h (j * law.J + h) - 3 * D * rd law.missing h) / W +
          down ((Ni - j) * rd r0 k + (j : Int) * rd r1 k) Ni)
      let gg := (List.range (N + 1)).toArray.map (fun j => rd sp.g (j * law.J + h) / W)
      let kk : Int := k
      let l := ((3 - kk) * l0 + kk * l1) / 3
      let u := ((3 - kk) * u0 + kk * u1) / 3
      let z1 ← (zs[k]!).support hh l u
      let z2 ← z1.support gg u u
      zs := zs.set! k z2
    out := out.push { z := zs, l0 := l0, l1 := l1, u0 := u0, u1 := u1 }
  return out

/-! ## Final Bernstein coefficient tests (`facePass`, `crossPass`) -/

/-- The five coefficients of a polynomial in spend interpolation (degree 4) and phase (degree 2)
are all nonnegative: `c[k + j] = Σ z[k].value(ℓ_j, u_j)`. -/
def facePass (x : Face) : Bool := Id.run do
  let mut c : Array Int := #[0, 0, 0, 0, 0]
  for k in [0:4] do
    for j in [0:2] do
      c := c.set! (k + j) (rd c (k + j) + (x.z[k]!).value (x.lAt j) (x.uAt j))
  return c.all (· ≥ 0)

/-- Cross coefficients between two phase lines `x`, `y`. -/
def crossPass (x y : Face) : Bool := Id.run do
  let mut c : Array Int := #[0, 0, 0, 0, 0]
  for k in [0:4] do
    for j in [0:2] do
      c := c.set! (k + j) (rd c (k + j) + (x.z[k]!).value (y.lAt j) (y.uAt j) +
        (y.z[k]!).value (x.lAt j) (x.uAt j))
  return c.all (· ≥ 0)

/-! ## Phase and spend subdivision (`verify`, `verifyLaw`) -/

/-- A band between two phase lines. -/
abbrev Band := Phase × Phase

/-- The `good` lambda of `verify`: the band `[l, h]` with faces `x`, `y` passes, subdividing the
phase at most `fuel` more times. `none` on a failed assertion. -/
def good (c : Ctx) (law : Law) (a b : Int) : Nat → Phase → Phase → Array Face → Array Face →
    Option Bool
  | fuel, l, h, x, y => do
    let mut pass := true
    for d in [0:law.J] do
      if !facePass x[d]! || !facePass y[d]! then return false
      if !crossPass x[d]! y[d]! then pass := false
    if pass then return true
    match fuel with
    | 0 => return false
    | fuel + 1 =>
      unless (l.base + h.base) % 2 == 0 && (l.rate + h.rate) % 2 == 0 do none
      let m : Phase := ⟨(l.base + h.base) / 2, (l.rate + h.rate) / 2⟩
      let z ← evaluate c law a b m
      let r1 ← good c law a b fuel l m x z
      if !r1 then return false
      good c law a b fuel m h z y

/-- The bands of `rows` that fail on the strip `[a, b]`. -/
def badBands (c : Ctx) (law : Law) (a b : Int) (rows : Array Band) : Option (Array Band) := do
  let mut bad : Array Band := #[]
  let mut prev : Phase := ⟨-1, 0⟩
  let mut last : Array Face := #[]
  for (l, h) in rows do
    let x ← if l == prev then pure last else evaluate c law a b l
    last ← evaluate c law a b h
    prev := h
    let ok ← good c law a b 10 l h x last
    if !ok then bad := bad.push (l, h)
  return bad

/-- `verify(law, a, b, rows)`: every band passes on `[a, b]`, bisecting the spend strip (at most
`fuel` times) for the failing bands. -/
def verify (c : Ctx) (law : Law) : Nat → Int → Int → Array Band → Bool
  | fuel, a, b, rows =>
    match badBands c law a b rows with
    | none => false
    | some bad =>
      if bad.isEmpty then true
      else if b - a ≤ 1 then false
      else match fuel with
        | 0 => false
        | fuel + 1 =>
          let m := (a + b) / 2
          verify c law fuel a m bad && verify c law fuel m b bad

/-- Spend breakpoints `t = (knots[j] - knots[i]) / 1024` strictly inside `(lo, hi)`, plus the ends,
sorted. -/
def strips (c : Ctx) (lo hi : Int) : Array Int := Id.run do
  let mut g : Array Int := #[lo, hi]
  for i in [0:L] do
    for j in [i + 1:L + 1] do
      let t := (rd c.knots j - rd c.knots i) / 1024
      if lo < t && t < hi then g := g.push t
  return g.qsort (· < ·)

/-- The phase bands of a spend strip `[a, b]`: lines `{knots[j], 0}` and, where
`knots[j] ≥ 1024 b`, `{knots[j], 1024}`, sorted by `q(a) + q(b)`. -/
def phaseRows (c : Ctx) (a b : Int) : Array Band := Id.run do
  let mut ps : Array Phase := #[]
  for j in [0:L + 1] do
    ps := ps.push ⟨rd c.knots j, 0⟩
    if rd c.knots j ≥ 1024 * b then ps := ps.push ⟨rd c.knots j, 1024⟩
  let sorted := ps.qsort (fun l h => l.at a + l.at b < h.at a + h.at b)
  let mut rows : Array Band := #[]
  for k in [1:sorted.size] do
    rows := rows.push (sorted[k - 1]!, sorted[k]!)
  return rows

/-- `verifyLaw`: every spend strip of the law passes. -/
def verifyLaw (c : Ctx) (law : Law) : Bool :=
  let g := strips c law.lo law.hi
  (List.range (g.size - 1)).all (fun i =>
    let a := g[i]!
    let b := g[i + 1]!
    a == b || verify c law 64 a b (phaseRows c a b))

/-! ## Fixed boxes (`Box`, `checkBox`) -/

/-- Fixed box parameters `(h, H, H₋, l, m, U, V, α, β)` in units of `E`. -/
structure Box where
  h : Int
  H : Int
  Hlo : Int
  l : Int
  m : Int
  U : Int
  V : Int
  al : Int
  be : Int
  deriving Inhabited

/-- `min(M, h + U, H + V)`. -/
def Box.top (bx : Box) : Int := min M (min (bx.h + bx.U) (bx.H + bx.V))

/-- Total mass of the first `j` rivals of the worst-case list (17) at spend `t`. -/
def Box.partial (bx : Box) (t : Int) (j : Int) : Int :=
  min (E - t) (min (j * bx.h + bx.U - disp (t - bx.h)) (j * bx.H + bx.V - disp (t - bx.H)))

/-- Upper comparison price `p(t)` (scale `P`) from the price curve (16), rounded up; `none` if
the assertion `b M ≤ t E³` fails. -/
def Box.p (bx : Box) (t : Int) : Option Int :=
  let b0 := t * E * E + bx.al * (disp (t - bx.h) * E - bx.l * t) +
    bx.be * (disp (t - bx.Hlo) * E - bx.m * t)
  let b := max b0 (t * low * E)
  if b * M ≤ t * E * E * E then some (up (b * P) (E * E * E)) else none

/-- Width pairs of the worst-case list on the strip `[a, b]`: `r[0]` is the exceptional first
rival, the others are the increments of `partial`. -/
def boxWidths (bx : Box) (a b : Int) : Nat → Int → Int → Int → Array Width → Option (Array Width)
  | 0, _, _, _, _ => none
  | fuel + 1, j, x, y, r =>
    if x == E - a && y == E - b then some r
    else if j ≥ (NB : Int) then none
    else
      let s := bx.partial a j
      let t := bx.partial b j
      let p := s - x
      let q := t - y
      if !(p ≥ q && q ≥ 0) then none
      else if p != q then
        if r[0]!.1 == 0 && p - q == b - a then boxWidths bx a b fuel (j + 1) s t (r.set! 0 (p, q))
        else none
      else if p != 0 then boxWidths bx a b fuel (j + 1) s t (r.push (p, q))
      else boxWidths bx a b fuel (j + 1) s t r

/-- Spend breakpoints of a fixed box. -/
def boxGrid (bx : Box) : Array Int := Id.run do
  let top := bx.top
  let mut g : Array Int := #[0, top]
  let add := fun (g : Array Int) (v : Int) => if 0 < v && v < top then g.push v else g
  g := add g bx.h
  g := add g bx.H
  g := add g bx.Hlo
  g := add g 2000000
  g := add g 5000000
  g := add g 8000000
  for jj in [1:NB + 1] do
    let j : Int := jj
    if j * bx.h < E then
      g := add g (E - j * bx.h - bx.U)
      g := add g (E - j * bx.H - bx.V)
      g := add g ((j + 1) * bx.h + bx.U - j * bx.H - bx.V)
  let sorted := g.qsort (· < ·)
  -- `unique`
  let mut out : Array Int := #[]
  for v in sorted do
    if out.isEmpty || out.back! != v then out := out.push v
  return out

/-- Box input assertions. -/
def Box.ok (bx : Box) : Bool :=
  bx.h ≥ 300000 && bx.h ≤ bx.Hlo && bx.Hlo ≤ bx.H && bx.H < E &&
  bx.l ≥ 0 && bx.l ≤ bx.U && bx.U ≤ E && bx.m ≥ 0 && bx.m ≤ bx.V && bx.V ≤ E &&
  bx.al ≥ 0 && bx.be ≥ 0 && bx.al ≤ 3 * E && bx.be ≤ 3 * E

/-- One spend strip `[a, b]` of a fixed box: build its law (tilt `3.30`, no fee) and verify. -/
def checkBoxStrip (c : Ctx) (bx : Box) (grid : Nat) (a b : Int) : Bool :=
  match boxWidths bx a b (NB + 2) 1 0 0 #[(0, 0)] with
  | none => false
  | some r =>
    r[0]!.1 != 0 &&
    match bx.p a, bx.p b with
    | some pa, some pb =>
      match buildLaw c a b 1 pa pb 0 330 r grid with
      | some law => verifyLaw c law
      | none => false
    | _, _ => false

/-- `checkBox`: the marked continuation test for every spend strip of a fixed box. -/
def checkBox (c : Ctx) (bx : Box) (grid : Nat) : Bool :=
  bx.ok &&
  let g := boxGrid bx
  (List.range (g.size - 1)).all (fun i => checkBoxStrip c bx grid g[i]! g[i + 1]!)

/-! ## Auxiliary-list records (`Record::check`) -/

/-- A row of `bank.txt` / `small.txt` (`h j i k a b pa pb fee c`); counts in units of `1/32`. -/
structure Record where
  h : Int
  j : Int
  i : Int
  k : Int
  a : Int
  b : Int
  pa : Int
  pb : Int
  fee : Int
  c : Int
  deriving Inhabited

/-- Record input assertions. -/
def Record.ok (r : Record) : Bool :=
  let n : Int := 32
  0 < r.h && r.h ≤ n && 0 ≤ r.j && r.j ≤ 3 &&
  r.i ≥ n && r.i ≤ n * 40 && r.i ≥ r.k && r.k ≥ (if r.j < 3 then n else 0) && r.k ≤ n * 12 &&
  0 ≤ r.a && r.a < r.b && r.b ≤ M

/-- Total mass scale `K` of the auxiliary list. -/
def Record.unitK (r : Record) (small : Bool) : Int :=
  let n : Int := 32
  let H : Int := if small then 30 else 23
  let K0 := 2829 * r.i + 7700 * r.k
  let K1 := if r.j == 1 then K0 + 529 * n else if r.j == 2 then K0 + 10529 * n else K0
  let K2 := if small then 3000 * r.i + 7000 * r.k + (if r.j == 2 then 10000 * n else 0) else K1
  if r.j == 3 then H * r.i + (100 - H) * r.k else K2

/-- Rival mass rate `scalar(t)` of the auxiliary list. -/
def Record.scalar (r : Record) (small : Bool) (t : Int) : Int :=
  if r.j == 3 then E - t
  else if small then 87 * E - (if r.j == 2 then 0 else 100) * t
  else 95 * E - (if r.j == 0 then 123 else if r.j == 1 then 100 else 0) * t

/-- Widths of the auxiliary list (`r^k(t)`) on `[a, b]`. -/
def Record.widths (r : Record) (small : Bool) : Array Width := Id.run do
  let n : Int := 32
  let H : Int := if small then 30 else 23
  let K := r.unitK small
  let mut ws : Array Width := #[((E - r.a) * K, (E - r.b) * K)]
  let cnt := (r.i - 1) / n   -- number of `l = n, 2n, … < i`
  for ll in [1:cnt.toNat + 1] do
    let l : Int := n * ll
    let mult := H * min n (disp (r.i - l)) + (100 - H) * min n (disp (r.k - l))
    let x := mult * r.scalar small r.a
    let y := mult * r.scalar small r.b
    ws := ws.set! 0 (ws[0]!.1 - x, ws[0]!.2 - y)
    ws := ws.push (x, y)
  return ws

/-- `Record::check`. -/
def checkRecord (c : Ctx) (r : Record) (grid : Nat) (small : Bool) : Bool :=
  r.ok && r.unitK small ≤ 6000000 &&
  match buildLaw c r.a r.b (r.unitK small) r.pa r.pb r.fee r.c (r.widths small) grid with
  | some law => verifyLaw c law
  | none => false

end UL.ClmV5Check
