import UL.Proof.clm_v5.CheckerCore
set_option autoImplicit false

/-!
# Fast exact evaluation of the (V5) checker

`CheckerCore.lean` is the reference port of `marked.cpp`; its inner loops spend nearly all their
time in multi-precision `Int` arithmetic.  This file recomputes the arc loop of `evaluate`
(`fastArcs`) in small-limb `Nat` arithmetic: Lean's `Nat` is *exact*, a machine word below `2^63`
and a big integer above, so on the actual data no big integers occur in the inner loops, while
correctness is plain algebra (there is no overflow to rule out).  Signed row values are stored with
the offset `OFF = 2^47`, excesses with the offset `32`; since `Nat` subtraction truncates at `0`,
a row is accepted only if its minimum is positive.

If any check of the fast path fails, `arcsX` falls back to the reference loop, so that
`CheckerFastSound.lean` proves plain equalities `checkBoxX = checkBox`, `checkRecordX = checkRecord`.
-/

namespace UL.ClmV5Check

/-- Array read with default `0`. -/
@[inline] def nd (a : Array Nat) (i : Nat) : Nat := a.getD i 0

/-- Offset of the row values. -/
def OFF : Nat := 140737488355328

/-! ## Limb arithmetic -/

/-- `⌊a b / 2^44⌋`, limbs `15 + 15 + 14` of `b`. -/
@[inline] def mulDn (a b : Nat) : Nat :=
  ((a * (b % 32768) / 32768 + a * (b / 32768 % 32768)) / 32768 + a * (b / 1073741824)) / 16384

/-- `⌈a b / 2^44⌉`, limbs `15 + 15 + 14` of `b`. -/
@[inline] def mulUp (a b : Nat) : Nat :=
  (((a * (b % 32768) + 32767) / 32768 + a * (b / 32768 % 32768) + 32767) / 32768 +
    a * (b / 1073741824) + 16383) / 16384

/-- A cost table split into limbs (entry `k * 21 + i`): either base `2^30` in `l0, l1`
(`wide = true`, for denominators below `2^32`), or base `2^9` in `l0, …, l4`. -/
structure Limbs where
  wide : Bool
  l0 : Array Nat
  l1 : Array Nat
  l2 : Array Nat
  l3 : Array Nat
  l4 : Array Nat

/-- Split the entries of `f`. -/
def mkLimbs (wide : Bool) (f : Array Nat) : Limbs :=
  if wide then
    { wide := true, l0 := f.map (· % 1073741824), l1 := f.map (· / 1073741824),
      l2 := #[], l3 := #[], l4 := #[] }
  else
    { wide := false, l0 := f.map (· % 512), l1 := f.map (· / 512 % 512),
      l2 := f.map (· / 262144 % 512), l3 := f.map (· / 134217728 % 512),
      l4 := f.map (· / 68719476736) }

/-- `c₁ a[i] + c₂ a[i+1] + c₃ a[j] + c₄ a[j+1]`. -/
@[inline] def comb4 (a : Array Nat) (c1 c2 c3 c4 i j : Nat) : Nat :=
  c1 * nd a i + c2 * nd a (i + 1) + c3 * nd a j + c4 * nd a (j + 1)

/-- `⌈(c₁ f[i] + c₂ f[i+1] + c₃ f[j] + c₄ f[j+1]) / den⌉` by long division over the limbs. -/
@[inline] def avgUp (t : Limbs) (den c1 c2 c3 c4 i j : Nat) : Nat :=
  if t.wide then
    let s1 := comb4 t.l1 c1 c2 c3 c4 i j
    let s0 := s1 % den * 1073741824 + comb4 t.l0 c1 c2 c3 c4 i j + (den - 1)
    s1 / den * 1073741824 + s0 / den
  else
    let s4 := comb4 t.l4 c1 c2 c3 c4 i j
    let s3 := s4 % den * 512 + comb4 t.l3 c1 c2 c3 c4 i j
    let s2 := s3 % den * 512 + comb4 t.l2 c1 c2 c3 c4 i j
    let s1 := s2 % den * 512 + comb4 t.l1 c1 c2 c3 c4 i j
    let s0 := s1 % den * 512 + comb4 t.l0 c1 c2 c3 c4 i j + (den - 1)
    (((s4 / den * 512 + s3 / den) * 512 + s2 / den) * 512 + s1 / den) * 512 + s0 / den

/-- `raw + ⌊(ang + [slope < 0]) slope / D⌋` with `slope = flip - raw` (tilted old rival). -/
@[inline] def tiltOld (ang raw flip : Nat) : Nat :=
  if raw ≤ flip then raw + mulDn ang (flip - raw) else raw - mulUp (ang + 1) (raw - flip)

/-! ## Mesh data of a position -/

/-- Column-independent data of a position at one mesh point and one end: the control term `Z` and
the interpolation branches `A = (a1, a2, ja)` of the arc's own mass and `B = (b1, b2, jb)`. -/
structure Mesh where
  Z : Nat
  a1 : Nat
  a2 : Nat
  ja : Nat
  b1 : Nat
  b2 : Nat
  jb : Nat
  deriving Inhabited

/-- `Branch(mass, index)` as `(w - r, r, j)`. -/
@[inline] def branchN (mass index : Nat) : Nat × Nat × Nat :=
  let j := if mass = 0 then 0 else min 19 (index / mass)
  let r := index - mass * j
  (mass - r, r, j)

/-- Mesh data for position `x`, spend mass `d`, total `tot` at mesh point `v`. -/
def mkMesh (eta tot x d v : Nat) : Mesh :=
  let e0 := 9 * min (x * (20 - v)) (d * v)
  let e := if eta = 0 then e0 else min e0 (eta * x * v)
  let (a1, a2, ja) := branchN (9 * x) (9 * x * v + e)
  let (b1, b2, jb) := branchN (9 * (tot - x)) (9 * ((tot - x) * v + d * (20 - v)))
  { Z := 17592186044416 * (9 * d * (20 - v) + e) / (9 * tot * 20), a1, a2, ja, b1, b2, jb }

/-! ## Lower hulls on a stack -/

/-- A stack of points `(k, v)`, last point on top. -/
inductive Stk where
  | nil : Stk
  | cons (k v : Nat) (t : Stk) : Stk

/-- Drop the top vertices that do not lie strictly below the chord to the new point `(k, x)`. -/
def Stk.popTo (k x : Nat) : Stk → Stk
  | .cons p vp (.cons i vi t) =>
    if vp * (k - i) < x * (p - i) + vi * (k - p) then .cons p vp (.cons i vi t)
    else popTo k x (.cons i vi t)
  | s => s

/-- Push a point on the lower hull. -/
@[inline] def Stk.push (s : Stk) (k x : Nat) : Stk := .cons k x (s.popTo k x)

/-! ## Rows: the split envelopes `h`, `g` (eq. split), emitted for `k = N, N-1, …, 0` -/

/-- The two output matrices of one Bernstein index. -/
structure Rows where
  h : Array Nat
  g : Array Nat

/-- Emit `cnt` values of a nondecreasing hull edge: `h = vi + r m`, `m = cnt-1, …, 0`, `g = 32`. -/
def emitUp (vi r : Nat) : Nat → Rows → Rows
  | 0, o => o
  | m + 1, ⟨h, g⟩ => emitUp vi r m ⟨h.push (vi + r * m), g.push 32⟩

/-- Emit `cnt` values of a decreasing edge: `h = least`, `g = 32 + (vi - r m) - least`. -/
def emitDn (least vi r : Nat) : Nat → Rows → Rows
  | 0, o => o
  | m + 1, ⟨h, g⟩ => emitDn least vi r m ⟨h.push least, g.push (vi + 32 - (r * m + least))⟩

/-- Emit the edges of the hull from right to left (all points except the last). -/
def emitHull (least : Nat) : Stk → Rows → Rows
  | .cons e ve (.cons i vi t), o =>
    emitHull least (.cons i vi t)
      (if vi ≤ ve then emitUp vi ((ve - vi) / (e - i)) (e - i) o
       else emitDn least vi ((vi - ve + (e - i - 1)) / (e - i)) (e - i) o)
  | _, o => o

/-- Emit a whole row. -/
@[inline] def emitRow (least : Nat) (s : Stk) (o : Rows) : Rows :=
  match s with
  | .nil => o
  | .cons _ ve _ => let ⟨h, g⟩ := o; emitHull least s ⟨h.push ve, g.push 32⟩

/-! ## The inner loop over the occupancy mesh -/

/-- Data of a face evaluation shared by all arcs. -/
structure FaceData where
  F0 : Array Nat
  F1 : Array Nat
  G0 : Limbs
  G1 : Limbs
  /-- `D - ⌊price⌋` at the two ends. -/
  dpl0 : Nat
  dpl1 : Nat
  den : Nat

/-- State of the loop over `v`: four hull stacks and four minima. -/
structure RowSt where
  s0 : Stk
  s1 : Stk
  s2 : Stk
  s3 : Stk
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat

/-- One mesh point of one arc (column `k`, tilt angles `g0, g1`): compute the four coefficient
values `val[0..3][v]` (plus `OFF`) and push them on the hulls. -/
@[inline] def rowStep (fd : FaceData) (ms0 ms1 : Mesh) (k g0 g1 v : Nat) (st : RowSt) : RowSt :=
  let c := k * 21
  let c' := (k ^^^ 1) * 21
  let p00 := avgUp fd.G0 fd.den ms0.a1 ms0.a2 ms0.b1 ms0.b2 (c + ms0.ja) (c + ms0.jb)
  let p01 := avgUp fd.G1 fd.den ms0.a1 ms0.a2 ms0.b1 ms0.b2 (c + ms0.ja) (c + ms0.jb)
  let p10 := avgUp fd.G0 fd.den ms1.a1 ms1.a2 ms1.b1 ms1.b2 (c + ms1.ja) (c + ms1.jb)
  let p11 := avgUp fd.G1 fd.den ms1.a1 ms1.a2 ms1.b1 ms1.b2 (c + ms1.ja) (c + ms1.jb)
  let raw0 := nd fd.F0 (c + v)
  let raw1 := nd fd.F1 (c + v)
  let fl0 := nd fd.F0 (c' + v)
  let fl1 := nd fd.F1 (c' + v)
  let o00 := tiltOld g0 raw0 fl0
  let o01 := tiltOld g0 raw1 fl1
  let o10 := tiltOld g1 raw0 fl0
  let o11 := tiltOld g1 raw1 fl1
  let cross := p01 + p10
  let sum := o01 + o10
  let Z0 := ms0.Z
  let Z1 := ms1.Z
  let v0 := OFF + Z0 + o00 - mulUp fd.dpl0 p00
  let v1 := OFF + 2 * Z0 + Z1 + o00 + sum - (mulUp fd.dpl1 p00 + mulUp fd.dpl0 cross)
  let v2 := OFF + 2 * Z1 + Z0 + o11 + sum - (mulUp fd.dpl0 p11 + mulUp fd.dpl1 cross)
  let v3 := OFF + Z1 + o11 - mulUp fd.dpl1 p11
  let ⟨s0, s1, s2, s3, m0, m1, m2, m3⟩ := st
  ⟨s0.push v v0, s1.push v v1, s2.push v v2, s3.push v v3,
    min m0 v0, min m1 v1, min m2 v2, min m3 v3⟩

/-- Loop over `v = 21 - n, …, 20`. -/
def rowLoop (fd : FaceData) (ms0 ms1 : Array Mesh) (k g0 g1 : Nat) : Nat → RowSt → RowSt
  | 0, st => st
  | n + 1, st =>
    rowLoop fd ms0 ms1 k g0 g1 n (rowStep fd (ms0.getD (20 - n) default)
      (ms1.getD (20 - n) default) k g0 g1 (20 - n) st)

/-- Output of the arc loop: the four pairs of matrices (one row of 21 reversed entries per arc),
and whether all checks passed. -/
structure Mats where
  r0 : Rows
  r1 : Rows
  r2 : Rows
  r3 : Rows
  ok : Bool

/-- Start value of the row minima (a machine word larger than every row value). -/
def BIG : Nat := 4611686018427387904

/-- Process one arc. -/
@[inline] def arcStep (fd : FaceData) (ms0 ms1 : Array Mesh) (k g0 g1 : Nat) (o : Mats) : Mats :=
  let ⟨s0, s1, s2, s3, m0, m1, m2, m3⟩ :=
    rowLoop fd ms0 ms1 k g0 g1 21 ⟨.nil, .nil, .nil, .nil, BIG, BIG, BIG, BIG⟩
  let ⟨r0, r1, r2, r3, ok⟩ := o
  ⟨emitRow m0 s0 r0, emitRow m1 s1 r1, emitRow m2 s2 r2, emitRow m3 s3 r3,
    ok && 0 < m0 && 0 < m1 && 0 < m2 && 0 < m3 && m0 < BIG && m1 < BIG && m2 < BIG && m3 < BIG⟩

/-! ## Weighted sums over the arcs -/

/-- `Σ_g (w1[g] 2^27 + w0[g]) · es[21 g + p]` with four machine-word accumulators. -/
def dotLoop (w1 w0 es : Array Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, a, b, c, d =>
    a * 2251799813685248 + b * 134217728 + c * 16777216 + d
  | n + 1, g, p, a, b, c, d =>
    let e := nd es p
    let e1 := e / 16777216
    let e0 := e % 16777216
    let x1 := nd w1 g
    let x0 := nd w0 g
    dotLoop w1 w0 es n (g + 1) (p + 21) (a + x1 * e1) (b + x1 * e0) (c + x0 * e1) (d + x0 * e0)

/-- A law with the arc weights transposed (`w1[l][g] 2^27 + w0[l][g]` is the weight of arc `g` for
group `l`) and their sums; `ok` records that all weights are nonnegative. -/
structure FLaw where
  nArcs : Nat
  w1 : Array (Array Nat)
  w0 : Array (Array Nat)
  sumW : Array Nat
  ok : Bool

/-- All arc weight vectors of a law, in order. -/
def flatWts (gs : List ArcGroup) : List (Array Int) := gs.flatMap fun g => g.arcs.toList.map (·.2)

/-- Prepare a law for `fastArcs`. -/
def mkFLaw (law : Law) : FLaw :=
  let flat := (flatWts law.arcs.toList).toArray
  let col := fun l => flat.map (fun wt => (rd wt l).toNat)
  { nArcs := flat.size
    w1 := (Array.range law.J).map (fun l => (col l).map (· / 134217728))
    w0 := (Array.range law.J).map (fun l => (col l).map (· % 134217728))
    sumW := (Array.range law.J).map (fun l => (col l).foldl (· + ·) 0)
    ok := 0 < law.J && flat.all (fun wt => wt.all (0 ≤ ·)) }

/-! ## The arc loop -/

/-- Natural-number copy of a table of nonnegative integers. -/
def toNats (a : Array Int) : Array Nat := a.map Int.toNat

/-- Tilt angle of the reference loop. -/
@[inline] def angI (law : Law) (t mass : Int) : Int :=
  law.tilt * D * t * mass / (100 * E * (E * law.K))

/-- The arcs of one position. -/
def groupStep (law : Law) (fd : FaceData) (t0 t1 : Int) (o : Mats) (grp : ArcGroup) : Mats :=
  match law.pos grp.x grp.y t0, law.pos grp.x grp.y t1 with
  | some x0, some x1 =>
    let total := E * law.K
    let d0 := t0 * law.K
    let d1 := t1 * law.K
    let g00 := angI law t0 x0
    let g01 := angI law t0 (total - x0 - d0)
    let g10 := angI law t1 x1
    let g11 := angI law t1 (total - x1 - d1)
    let ok := 0 ≤ x0 && x0 + d0 ≤ total && 0 ≤ x1 && x1 + d1 ≤ total &&
      0 ≤ g00 && g00 < D && 0 ≤ g01 && g01 < D && 0 ≤ g10 && g10 < D && 0 ≤ g11 && g11 < D
    let eta := law.eta.toNat
    let tot := total.toNat
    let ms0 := (Array.range 21).map (mkMesh eta tot x0.toNat d0.toNat)
    let ms1 := (Array.range 21).map (mkMesh eta tot x1.toNat d1.toNat)
    grp.arcs.toList.foldl (fun o a =>
      if a.1 % 2 == 1 then arcStep fd ms0 ms1 a.1 g01.toNat g11.toNat o
      else arcStep fd ms0 ms1 a.1 g00.toNat g10.toNat o) { o with ok := o.ok && ok }
  | _, _ => { o with ok := false }

/-- The spline accumulators of Bernstein index `i` from its row matrices. -/
def mkSpline (fl : FLaw) (J : Nat) (rw : Rows) : Spline :=
  let col := fun (m : Array Nat) (off : Nat) (i : Nat) =>
    ((dotLoop (fl.w1.getD (i % J) #[]) (fl.w0.getD (i % J) #[]) m fl.nArcs 0 (20 - i / J) 0 0 0 0
      : Nat) : Int) - ((off * nd fl.sumW (i % J) : Nat) : Int)
  { h := (Array.range (21 * J)).map (col rw.h OFF), g := (Array.range (21 * J)).map (col rw.g 32) }

/-- The arc loop of `evaluate`, fast version; `none` if a check fails. -/
def fastArcs (law : Law) (fl : FLaw) (e0 e1 : EndData) (first : Nat) : Option (Array Spline) :=
  if fl.ok && 0 < law.K && 0 ≤ law.eta && 0 ≤ e0.t && 0 ≤ e1.t &&
      e0.dpl == D - e0.pl && e1.dpl == D - e1.pl && 0 ≤ e0.dpl && 0 ≤ e1.dpl &&
      e0.F.f.all (0 ≤ ·) && e1.F.f.all (0 ≤ ·) && e0.G.f.all (0 ≤ ·) && e1.G.f.all (0 ≤ ·) then
    let den := 9 * (E * law.K).toNat
    let wide := decide (den < 4294967296)
    let fd : FaceData :=
      { F0 := toNats e0.F.f, F1 := toNats e1.F.f, G0 := mkLimbs wide (toNats e0.G.f),
        G1 := mkLimbs wide (toNats e1.G.f), dpl0 := e0.dpl.toNat, dpl1 := e1.dpl.toNat, den := den }
    let cap := fl.nArcs * 21
    let em := fun (_ : Unit) => (⟨Array.mkEmpty cap, Array.mkEmpty cap⟩ : Rows)
    let ms := law.arcs.toList.foldl (groupStep law fd e0.t e1.t) ⟨em (), em (), em (), em (), true⟩
    if ms.ok then
      some #[if first = 0 then mkSpline fl law.J ms.r0 else Spline.empty law.J,
        mkSpline fl law.J ms.r1, mkSpline fl law.J ms.r2, mkSpline fl law.J ms.r3]
    else none
  else none

/-- The arc loop of the reference `evaluate`. -/
def arcsSlow (law : Law) (e0 e1 : EndData) (first : Nat) : Option (Array Spline) := do
  let mut arr : Array Spline := Array.replicate 4 (Spline.empty law.J)
  for grp in law.arcs do
    arr ← addArcGroup law e0 e1 first arr grp
  return arr

/-- The arc loop: fast, with the reference loop as fallback. -/
def arcsX (law : Law) (fl : FLaw) (e0 e1 : EndData) (first : Nat) : Option (Array Spline) :=
  match fastArcs law fl e0 e1 first with
  | some arr => some arr
  | none => arcsSlow law e0 e1 first

/-! ## Copies of the reference driver with the fast arc loop -/

/-- `evaluate(law, a, b, phase)`: the faces (one per group `h < J`) of the spend strip `[a, b]` at
phase line `ph`.  `none` on a failed assertion. -/
def evaluateX (c : Ctx) (law : Law) (fl : FLaw) (a b : Int) (ph : Phase) : Option (Array Face) := do
  let e0 ← endData c law ph a
  let e1 ← endData c law ph b
  let (l0, u0) := expStats (ph.at a)
  let (l1, u1) := expStats (ph.at b)
  let (r0, r1) := constTerms law #[e0, e1]
  let first := if a == 0 then 1 else 0
  let arr ← arcsX law fl e0 e1 first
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

/-- The `good` lambda of `verify`: the band `[l, h]` with faces `x`, `y` passes, subdividing the
phase at most `fuel` more times. `none` on a failed assertion. -/
def goodX (c : Ctx) (law : Law) (fl : FLaw) (a b : Int) : Nat → Phase → Phase → Array Face → Array Face →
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
      let z ← evaluateX c law fl a b m
      let r1 ← goodX c law fl a b fuel l m x z
      if !r1 then return false
      goodX c law fl a b fuel m h z y

/-- The bands of `rows` that fail on the strip `[a, b]`. -/
def badBandsX (c : Ctx) (law : Law) (fl : FLaw) (a b : Int) (rows : Array Band) : Option (Array Band) := do
  let mut bad : Array Band := #[]
  let mut prev : Phase := ⟨-1, 0⟩
  let mut last : Array Face := #[]
  for (l, h) in rows do
    let x ← if l == prev then pure last else evaluateX c law fl a b l
    last ← evaluateX c law fl a b h
    prev := h
    let ok ← goodX c law fl a b 10 l h x last
    if !ok then bad := bad.push (l, h)
  return bad

/-- `verify(law, a, b, rows)`: every band passes on `[a, b]`, bisecting the spend strip (at most
`fuel` times) for the failing bands. -/
def verifyX (c : Ctx) (law : Law) (fl : FLaw) : Nat → Int → Int → Array Band → Bool
  | fuel, a, b, rows =>
    match badBandsX c law fl a b rows with
    | none => false
    | some bad =>
      if bad.isEmpty then true
      else if b - a ≤ 1 then false
      else match fuel with
        | 0 => false
        | fuel + 1 =>
          let m := (a + b) / 2
          verifyX c law fl fuel a m bad && verifyX c law fl fuel m b bad

/-- `verifyLaw`: every spend strip of the law passes. -/
def verifyLawX (c : Ctx) (law : Law) : Bool :=
  let fl := mkFLaw law
  let g := strips c law.lo law.hi
  (List.range (g.size - 1)).all (fun i =>
    let a := g[i]!
    let b := g[i + 1]!
    a == b || verifyX c law fl 64 a b (phaseRows c a b))

/-- One spend strip `[a, b]` of a fixed box: build its law (tilt `3.30`, no fee) and verify. -/
def checkBoxStripX (c : Ctx) (bx : Box) (grid : Nat) (a b : Int) : Bool :=
  match boxWidths bx a b (NB + 2) 1 0 0 #[(0, 0)] with
  | none => false
  | some r =>
    r[0]!.1 != 0 &&
    match bx.p a, bx.p b with
    | some pa, some pb =>
      match buildLaw c a b 1 pa pb 0 330 r grid with
      | some law => verifyLawX c law
      | none => false
    | _, _ => false

/-- `checkBox`: the marked continuation test for every spend strip of a fixed box. -/
def checkBoxX (c : Ctx) (bx : Box) (grid : Nat) : Bool :=
  bx.ok &&
  let g := boxGrid bx
  (List.range (g.size - 1)).all (fun i => checkBoxStripX c bx grid g[i]! g[i + 1]!)

/-- `Record::check`. -/
def checkRecordX (c : Ctx) (r : Record) (grid : Nat) (small : Bool) : Bool :=
  r.ok && r.unitK small ≤ 6000000 &&
  match buildLaw c r.a r.b (r.unitK small) r.pa r.pb r.fee r.c (r.widths small) grid with
  | some law => verifyLawX c law
  | none => false

end UL.ClmV5Check
