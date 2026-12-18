set_option autoImplicit false

/-! Pure-`Init` (no Mathlib) definitions and boolean checkers for `clm_v4`.
Uses raw `Nat` primitives and `nat_lit` literals for fast pure-kernel reduction
via `decide +kernel`, with 128-bit SWAR lanes over the 67 common-grid segments
and mod-`2^128` two's-complement arithmetic for cubic price polynomials. -/

namespace UL.Proof_clm_v4

/-- Family integer parameters `(e, s, c) = (100 g, 100 ν, 100 w̄)`. -/
structure FamP where
  e : Nat
  s : Nat
  c : Nat

def bankP : FamP := ⟨nat_lit 23, nat_lit 23, nat_lit 28⟩
def smallP : FamP := ⟨nat_lit 30, nat_lit 0, nat_lit 13⟩

/-- `2^128`. -/
def M128 : Nat := nat_lit 0x100000000000000000000000000000000
/-- `2^128 - 1`. -/
def MASK128 : Nat := nat_lit 0xffffffffffffffffffffffffffffffff
/-- `2^95` bias for cubic polynomial coefficients `q_0..q_3`. -/
def BQ : Nat := nat_lit 0x800000000000000000000000
/-- `67 * 128 = 8576` bits per 67-lane vector. -/
def STRIDE67 : Nat := nat_lit 8576

/-- Raw `Nat` helpers avoiding typeclass unfolding in the kernel. -/
def nmin (a b : Nat) : Nat := if Nat.ble a b then a else b
def nmax (a b : Nat) : Nat := if Nat.ble a b then b else a
def ndiff (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)
def divUp (x y : Nat) : Nat := Nat.div (Nat.sub (Nat.add x y) (nat_lit 1)) y

/-- Convert `x : Int` (with `|x| < 2^128`) to its representative mod `2^128`. -/
def intToMod : Int → Nat
  | Int.ofNat n => Nat.land n MASK128
  | Int.negSucc n => Nat.sub M128 (Nat.add n (nat_lit 1))

/-- Negate a `Nat` modulo `2^128`. -/
def mneg (x : Nat) : Nat := Nat.sub M128 (Nat.land x MASK128)

/-- Subtract modulo `2^128` (result in `[0, 2^128)`). -/
def msub (x y : Nat) : Nat := Nat.land (Nat.add x (mneg y)) MASK128

/-- Reduce modulo `2^128`. -/
def mred (x : Nat) : Nat := Nat.land x MASK128

/-- Nonnegativity of `c0 * z0 + c1 * z1 + c2 * z2` for `Int` coefficients and `Nat` values. -/
def intPos : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc _ => nat_lit 0

def intNeg : Int → Nat
  | Int.ofNat _ => nat_lit 0
  | Int.negSucc n => Nat.add n (nat_lit 1)

def dot3Nonneg (c0 c1 c2 : Int) (z0 z1 z2 : Nat) : Bool :=
  let pos := Nat.add (Nat.add (Nat.mul (intPos c0) z0) (Nat.mul (intPos c1) z1))
                     (Nat.mul (intPos c2) z2)
  let neg := Nat.add (Nat.add (Nat.mul (intNeg c0) z0) (Nat.mul (intNeg c1) z1))
                     (Nat.mul (intNeg c2) z2)
  Nat.ble neg pos

/-- Common grid point `m` (`0 ≤ m ≤ 67`) in units of `1 / 200` (so `t_E = 500000 * gridTau m`). -/
def gridTau (m : Nat) : Nat :=
  if Nat.ble m (nat_lit 12) then Nat.add m m
  else if Nat.beq m (nat_lit 13) then nat_lit 25
  else Nat.sub (Nat.add m m) (nat_lit 2)

/-- `bisect_right(grid, left) - 1` for `left < 66000000`. -/
def bisectLo (left : Nat) : Nat :=
  if Nat.blt left (nat_lit 12500000) then Nat.div left (nat_lit 1000000)
  else if Nat.blt left (nat_lit 13000000) then nat_lit 13
  else Nat.add (Nat.div left (nat_lit 1000000)) (nat_lit 1)

/-- `bisect_left(grid, right)` for `0 < right ≤ 66000000`. -/
def bisectHi (right : Nat) : Nat :=
  if Nat.ble right (nat_lit 12000000) then
    Nat.div (Nat.add right (nat_lit 999999)) (nat_lit 1000000)
  else if Nat.ble right (nat_lit 12500000) then nat_lit 13
  else if Nat.ble right (nat_lit 13000000) then nat_lit 14
  else Nat.add (Nat.div (Nat.add right (nat_lit 999999)) (nat_lit 1000000)) (nat_lit 1)

/-- `max(66, 132 - tau1)` = `132 * max(1/2, 1 - t1 / M)`. -/
def s2Tau (tau1 : Nat) : Nat :=
  nmax (nat_lit 66) (Nat.sub (nat_lit 132) tau1)

/-- Pack `n` lanes `f 0, ..., f (n-1)` at 128-bit stride. -/
def packN (f : Nat → Nat) : Nat → Nat
  | 0 => nat_lit 0
  | Nat.succ n => Nat.add (packN f n) (Nat.shiftLeft (f n) (Nat.mul n (nat_lit 128)))

/-- Extract the 128-bit lane at bit offset `sh` (`= m * 128`). -/
def laneAt (x sh : Nat) : Nat := Nat.land (Nat.shiftRight x sh) MASK128

/-- Extract the `m`-th 128-bit lane. -/
def lane (x m : Nat) : Nat := laneAt x (Nat.mul m (nat_lit 128))

/-- Precomputed SWAR constant bundle (populated as `nat_lit`s in `Consts.lean`). -/
structure SwarConsts where
  sign67 : Nat
  mask40 : Nat
  mask56 : Nat
  vTau0P : Nat
  vTau1P : Nat
  vb0 : Nat
  vb1 : Nat
  vb2 : Nat
  vb3 : Nat
  vBiasSign : Nat

/-- Specification of the 4 Bernstein basis vectors across 268 = 4 * 67 lanes. -/
def vb0Fn (idx : Nat) : Nat :=
  let b := Nat.div idx (nat_lit 67)
  if Nat.beq b (nat_lit 0) then nat_lit 8000000
  else if Nat.beq b (nat_lit 3) then nat_lit 8000000
  else nat_lit 24000000

def vb1Fn (idx : Nat) : Nat :=
  let b := Nat.div idx (nat_lit 67)
  let m := Nat.mod idx (nat_lit 67)
  let t0 := gridTau m
  let t1 := gridTau (Nat.add m (nat_lit 1))
  let w :=
    if Nat.beq b (nat_lit 0) then t0
    else if Nat.beq b (nat_lit 1) then Nat.add (Nat.add t0 t0) t1
    else if Nat.beq b (nat_lit 2) then Nat.add t0 (Nat.add t1 t1)
    else t1
  Nat.mul (nat_lit 40000) w

def vb2Fn (idx : Nat) : Nat :=
  let b := Nat.div idx (nat_lit 67)
  let m := Nat.mod idx (nat_lit 67)
  let t0 := gridTau m
  let t1 := gridTau (Nat.add m (nat_lit 1))
  let w :=
    if Nat.beq b (nat_lit 0) then Nat.mul t0 t0
    else if Nat.beq b (nat_lit 1) then Nat.mul t0 (Nat.add t0 (Nat.add t1 t1))
    else if Nat.beq b (nat_lit 2) then Nat.mul t1 (Nat.add (Nat.add t0 t0) t1)
    else Nat.mul t1 t1
  Nat.mul (nat_lit 200) w

def vb3Fn (idx : Nat) : Nat :=
  let b := Nat.div idx (nat_lit 67)
  let m := Nat.mod idx (nat_lit 67)
  let t0 := gridTau m
  let t1 := gridTau (Nat.add m (nat_lit 1))
  if Nat.beq b (nat_lit 0) then Nat.mul (Nat.mul t0 t0) t0
  else if Nat.beq b (nat_lit 1) then Nat.mul (nat_lit 3) (Nat.mul (Nat.mul t0 t0) t1)
  else if Nat.beq b (nat_lit 2) then Nat.mul (nat_lit 3) (Nat.mul t0 (Nat.mul t1 t1))
  else Nat.mul (Nat.mul t1 t1) t1

/-- Sign-bit mask covering lanes `[gLo, gHi)` (`0 ≤ gLo ≤ gHi ≤ 67`). -/
def rangeSign (sign67 gLo gHi : Nat) : Nat :=
  Nat.sub
    (Nat.shiftRight sign67 (Nat.mul (Nat.sub (nat_lit 67) gHi) (nat_lit 128)))
    (Nat.shiftRight sign67 (Nat.mul (Nat.sub (nat_lit 67) gLo) (nat_lit 128)))

/-- Integer denominator `K` for `(j, i, k)`. -/
def kOf (fp : FamP) (j i k : Nat) : Nat :=
  if Nat.beq j (nat_lit 3) then
    Nat.add (Nat.mul fp.e i) (Nat.mul (Nat.sub (nat_lit 100) fp.e) k)
  else
    let base := Nat.add
      (Nat.mul (Nat.mul (Nat.add (nat_lit 100) fp.s) fp.e) i)
      (Nat.mul (Nat.mul (nat_lit 100) (Nat.sub (nat_lit 100) fp.e)) k)
    if Nat.beq j (nat_lit 0) then base
    else
      let b1 := Nat.add base (Nat.mul (Nat.mul fp.s fp.e) (nat_lit 32))
      if Nat.beq j (nat_lit 1) then b1
      else Nat.add b1 (nat_lit 320000)

/-- Constant coefficient `d0` of `D(t) = d0 - d1 * t`. -/
def d0Of (fp : FamP) (j : Nat) : Nat :=
  if Nat.beq j (nat_lit 3) then nat_lit 1
  else Nat.sub (Nat.add (nat_lit 100) fp.s) fp.c

/-- Linear coefficient `d1` of `D(t) = d0 - d1 * t`. -/
def d1Of (fp : FamP) (j : Nat) : Nat :=
  if Nat.beq j (nat_lit 0) then Nat.add (nat_lit 100) fp.s
  else if Nat.beq j (nat_lit 1) then nat_lit 100
  else if Nat.beq j (nat_lit 2) then nat_lit 0
  else nat_lit 1

/-- `200 * D(tau / 200)`. -/
def dTau (fp : FamP) (j tau : Nat) : Nat :=
  Nat.sub (Nat.mul (d0Of fp j) (nat_lit 200)) (Nat.mul (d1Of fp j) tau)

/-- Sum of `w(i, k, m)` over `m ≥ 1` (i.e. `l ≥ 2`). -/
def wRest (fp : FamP) (i k : Nat) : Nat :=
  Nat.add (Nat.mul fp.e (Nat.sub i (nat_lit 32)))
          (Nat.mul (Nat.sub (nat_lit 100) fp.e) (Nat.sub k (nat_lit 32)))

/-- Packed `(h, j, i, k)` key matching `code / 10^49`. -/
def mkHjik (h j i k : Nat) : Nat :=
  Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul h (nat_lit 10)) j) (nat_lit 10000)) i)
                   (nat_lit 1000)) k

/-- One contiguous `(h, j, i, k)` series of segments `[gLo, gHi)` with 128-bit SWAR vectors. -/
structure Series where
  h : Nat
  j : Nat
  i : Nat
  k : Nat
  gLo : Nat
  gHi : Nat
  p0v : Nat
  p1v : Nat
  dp0v : Nat
  dp1v : Nat
  f0v : Nat
  f1v : Nat

/-- Construct a `Series` from vectors shifted to start at `gLo` (keeps hex literals compact). -/
def mkSeries (h j i k gLo gHi p0 p1 dp0 dp1 f0 f1 : Nat) : Series :=
  let sh := Nat.mul gLo (nat_lit 128)
  ⟨h, j, i, k, gLo, gHi,
   Nat.shiftLeft p0 sh, Nat.shiftLeft p1 sh,
   Nat.shiftLeft dp0 sh, Nat.shiftLeft dp1 sh,
   Nat.shiftLeft f0 sh, Nat.shiftLeft f1 sh⟩

def Series.hjik (s : Series) : Nat := mkHjik s.h s.j s.i s.k

/-- Fixed-depth MSB-indexed binary tree (keeps lookup and traversal depth ≤ 11). -/
inductive BTree (α : Type) where
  | empty : BTree α
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

def BTree.getAt {α : Type} : Nat → BTree α → Nat → Option α
  | 0, .leaf x, idx => if Nat.beq idx (nat_lit 0) then some x else none
  | Nat.succ d, .node l r, idx =>
    let half := Nat.shiftLeft (nat_lit 1) d
    if Nat.ble half idx then BTree.getAt d r (Nat.sub idx half)
    else BTree.getAt d l idx
  | _, _, _ => none

/-- Check all leaves of a `BTree Series` satisfy `pred` and have strictly increasing `hjik`.
Threads `minNext` (1 + previous `hjik`, initially `0`). -/
def checkSeriesTree (pred : Series → Bool) : BTree Series → Nat → Option Nat
  | .empty, prev => some prev
  | .leaf s, prev =>
    let key := s.hjik
    if Bool.and (Nat.ble prev key) (pred s) then some (Nat.add key (nat_lit 1))
    else none
  | .node l r, prev =>
    match checkSeriesTree pred l prev with
    | none => none
    | some mid => checkSeriesTree pred r mid

/-- Bitset of all active `(sid, gi)` slots (`bit = sid * 67 + gi`) in a depth-`d` `BTree Series`. -/
def treeMask : Nat → BTree Series → Nat
  | 0, .leaf s =>
    Nat.sub (Nat.shiftLeft (nat_lit 1) s.gHi) (Nat.shiftLeft (nat_lit 1) s.gLo)
  | Nat.succ d, .node l r =>
    Nat.lor (treeMask d l)
            (Nat.shiftLeft (treeMask d r) (Nat.mul (Nat.shiftLeft (nat_lit 1) d) (nat_lit 67)))
  | _, _ => nat_lit 0

/-- Self-validity of a `Series` (covers Conjunct (2) and all SWAR lane-width preconditions). -/
def checkSeries (sc : SwarConsts) (fp : FamP) (s : Series) : Bool :=
  let K := kOf fp s.j s.i s.k
  let wr := wRest fp s.i s.k
  let tLo := gridTau s.gLo
  let tHi := gridTau s.gHi
  let rm := rangeSign sc.sign67 s.gLo s.gHi
  let z0 := Nat.sub (Nat.add sc.vTau0P sc.sign67) (Nat.mul (nat_lit 132) s.p0v)
  let z1 := Nat.sub (Nat.add sc.vTau1P sc.sign67) (Nat.mul (nat_lit 132) s.p1v)
  Bool.and (Nat.blt s.j (nat_lit 4))
  (Bool.and (Nat.blt s.gLo s.gHi)
  (Bool.and (Nat.ble s.gHi (nat_lit 67))
  (Bool.and (Nat.ble (nat_lit 32) s.i)
  (Bool.and (Nat.ble s.i (nat_lit 1200))
  (Bool.and (Nat.ble s.k (nat_lit 400))
  (Bool.and (Nat.ble K (nat_lit 4000000))
  (Bool.and (Bool.or (Nat.beq s.j (nat_lit 3)) (Nat.ble (nat_lit 32) s.k))
  (Bool.and (Nat.ble (Nat.mul (Nat.div (Nat.add s.k (nat_lit 31)) (nat_lit 32)) (nat_lit 32)) s.i)
  (Bool.and (Bool.or (Bool.not (Nat.beq s.gLo (nat_lit 0)))
                     (Bool.and (Nat.beq s.j (nat_lit 0))
                               (Nat.beq (Nat.land s.p0v MASK128) (nat_lit 0))))
  (Bool.and (Nat.beq (Nat.land s.p0v sc.mask40) s.p0v)
  (Bool.and (Nat.beq (Nat.land s.p1v sc.mask40) s.p1v)
  (Bool.and (Nat.beq (Nat.land s.dp0v sc.mask56) s.dp0v)
  (Bool.and (Nat.beq (Nat.land s.dp1v sc.mask56) s.dp1v)
  (Bool.and (Nat.beq (Nat.land s.f0v sc.mask40) s.f0v)
  (Bool.and (Nat.beq (Nat.land s.f1v sc.mask40) s.f1v)
  (Bool.and (Nat.ble (Nat.mul (dTau fp s.j tLo) wr) (Nat.mul (Nat.sub (nat_lit 200) tLo) K))
  (Bool.and (Nat.ble (Nat.mul (dTau fp s.j tHi) wr) (Nat.mul (Nat.sub (nat_lit 200) tHi) K))
            (Nat.beq (Nat.land (Nat.land z0 z1) rm) rm))))))))))))))))))

/-! ### Segment-chunk linking against `BTree Series` -/

/-- Check one decimal-packed segment `code` against series `s` and accumulate its `gi` bit. -/
def checkRow (fp : FamP) (s : Series) (hjik code runMask : Nat) : Option Nat :=
  let c1 := Nat.div code (nat_lit 1000)
  let fee := Nat.mod c1 (nat_lit 1000000)
  let c2 := Nat.div c1 (nat_lit 1000000)
  let p1 := Nat.mod c2 (nat_lit 1000000000000)
  let c3 := Nat.div c2 (nat_lit 1000000000000)
  let p0 := Nat.mod c3 (nat_lit 1000000000000)
  let c4 := Nat.div c3 (nat_lit 1000000000000)
  let t1 := Nat.mod c4 (nat_lit 100000000)
  let c5 := Nat.div c4 (nat_lit 100000000)
  let t0 := Nat.mod c5 (nat_lit 100000000)
  let c6 := Nat.div c5 (nat_lit 100000000)
  let gi := bisectLo t0
  let tau0 := gridTau gi
  let tau1 := gridTau (Nat.add gi (nat_lit 1))
  let sh := Nat.mul gi (nat_lit 128)
  let dt := dTau fp s.j tau0
  let s2 := s2Tau tau1
  let bit := Nat.shiftLeft (nat_lit 1) gi
  if Bool.and (Nat.beq c6 hjik)
    (Bool.and (Nat.blt gi (nat_lit 67))
    (Bool.and (Nat.beq t0 (Nat.mul tau0 (nat_lit 500000)))
    (Bool.and (Nat.beq t1 (Nat.mul tau1 (nat_lit 500000)))
    (Bool.and (Nat.ble s.gLo gi)
    (Bool.and (Nat.blt gi s.gHi)
    (Bool.and (Nat.beq (Nat.land runMask bit) (nat_lit 0))
    (Bool.and (Nat.beq (laneAt s.p0v sh) p0)
    (Bool.and (Nat.beq (laneAt s.p1v sh) p1)
    (Bool.and (Nat.beq (laneAt s.dp0v sh) (Nat.mul dt p0))
    (Bool.and (Nat.beq (laneAt s.dp1v sh) (Nat.mul dt p1))
    (Bool.and (Nat.beq (laneAt s.f0v sh) (Nat.mul (Nat.mul s2 tau0) fee))
              (Nat.beq (laneAt s.f1v sh) (Nat.mul (Nat.mul s2 tau1) fee)))))))))))))
  then some (Nat.lor runMask bit)
  else none

def checkRun (fp : FamP) (s : Series) (hjik : Nat) :
    Nat → List Nat → Nat → Option (List Nat × Nat)
  | 0, codes, rm => some (codes, rm)
  | Nat.succ n, code :: codes, rm =>
    match checkRow fp s hjik code rm with
    | some rm' => checkRun fp s hjik n codes rm'
    | none => none
  | Nat.succ _, [], _ => none

/-- A run witness `(sid, count, expectedRunMask)`. -/
structure RunW where
  sid : Nat
  cnt : Nat
  rm : Nat

/-- Verify a whole chunk of decimal-packed codes against its run-length witnesses. -/
def checkChunkRuns (d : Nat) (tree : BTree Series) (fp : FamP) :
    List RunW → List Nat → Bool
  | [], [] => true
  | r :: rs, codes =>
    match BTree.getAt d tree r.sid with
    | none => false
    | some s =>
      match checkRun fp s s.hjik r.cnt codes (nat_lit 0) with
      | none => false
      | some (rest, rm) =>
        if Nat.beq rm r.rm then checkChunkRuns d tree fp rs rest else false
  | _, _ => false

/-- Disjointly combine a list of `RunW` masks into a global `sid * 67 + gi` bitset. -/
def foldRunMasks : List RunW → Nat → Option Nat
  | [], acc => some acc
  | r :: rs, acc =>
    let sh := Nat.shiftLeft r.rm (Nat.mul r.sid (nat_lit 67))
    if Nat.beq (Nat.land acc sh) (nat_lit 0) then
      foldRunMasks rs (Nat.lor acc sh)
    else none

/-- Disjointly combine a list of chunk `RunW` lists. -/
def foldChunkMasks : List (List RunW) → Nat → Option Nat
  | [], acc => some acc
  | rs :: rss, acc =>
    match foldRunMasks rs (nat_lit 0) with
    | none => none
    | some m =>
      if Nat.beq (Nat.land acc m) (nat_lit 0) then
        foldChunkMasks rss (Nat.lor acc m)
      else none

/-- Check that `foldChunkMasks` equals `some target`. -/
def checkAllMasks (rss : List (List RunW)) (target : Nat) : Bool :=
  match foldChunkMasks rss (nat_lit 0) with
  | some m => Nat.beq m target
  | none => false

/-! ### Raw count regions, ranges, and quadtree cover -/

structure RawCell where
  a : Nat
  b : Nat
  h : Nat
  c0 : Int
  c1 : Int
  h0 : Int
  h1 : Int
  u0 : Int
  u1 : Int

def sideBOf (a b h : Nat) : Nat :=
  if Bool.and (Nat.beq b (nat_lit 64)) (Nat.blt a (nat_lit 96)) then nat_lit 0 else h

def cellKeyNat (a b h : Nat) : Nat :=
  Nat.add (Nat.add (Nat.mul a (nat_lit 1000000)) (Nat.mul b (nat_lit 1000))) h

def checkCellsSorted : List RawCell → Nat → Bool
  | [], _ => true
  | r :: rs, prev =>
    let k := cellKeyNat r.a r.b r.h
    Bool.and (Nat.ble prev k) (checkCellsSorted rs (Nat.add k (nat_lit 1)))

structure CellRanges where
  w : Nat
  rm : Nat
  rx : Nat
  tm : Nat
  tx : Nat

/-- Corner `(rLo, rHi, tLo, tHi)` in units of `10^-8` for `(i, k)`. -/
def cornerRange (fp : FamP) (i k : Nat) : Nat × Nat × Nat × Nat :=
  let den := Nat.add
    (Nat.mul (Nat.mul (Nat.add (nat_lit 100) fp.s) fp.e) i)
    (Nat.mul (Nat.mul (nat_lit 100) (Nat.sub (nat_lit 100) fp.e)) k)
  let num := Nat.mul (Nat.sub (Nat.add (nat_lit 100) fp.s) fp.c) (nat_lit 320000000000)
  let rLo := Nat.div num den
  let rHi := divUp num den
  let x := Nat.add
    (Nat.mul (Nat.mul den (Nat.sub fp.c fp.s)) (nat_lit 320000000000))
    (Nat.mul (Nat.add (nat_lit 320000) (Nat.mul (Nat.mul fp.s fp.e) i)) num)
  let y := Nat.mul (nat_lit 320000) den
  (rLo, rHi, Nat.div x y, divUp x y)

def rangesOf (fp : FamP) (a b h : Nat) : Option CellRanges :=
  let w := sideBOf a b h
  let (rl0, rh0, tl0, th0) := cornerRange fp a b
  let (rl1, rh1, tl1, th1) := cornerRange fp a (Nat.add b w)
  let (rl2, rh2, tl2, th2) := cornerRange fp (Nat.add a h) b
  let (rl3, rh3, tl3, th3) := cornerRange fp (Nat.add a h) (Nat.add b w)
  let rmin := nmin (nmin rl0 rl1) (nmin rl2 rl3)
  let rmax := nmax (nmax rh0 rh1) (nmax rh2 rh3)
  let tmin := nmin (nmin tl0 tl1) (nmin tl2 tl3)
  let tmax := nmax (nmax th0 th1) (nmax th2 th3)
  if Bool.or (Nat.blt rmax (nat_lit 9000000))
             (Bool.and (Nat.blt b (nat_lit 64)) (Nat.blt (nat_lit 66000000) tmin))
  then none
  else some ⟨w, nmax (nat_lit 9000000) rmin, rmax, tmin, nmin tmax (nat_lit 66000000)⟩

/-- Check whether `(a, b, h)` is in a sorted `BTree Nat` of `cellKeyNat` (actually a BST!). -/
inductive NatBST where
  | empty : NatBST
  | node : Nat → NatBST → NatBST → NatBST

def NatBST.mem (x : Nat) : NatBST → Bool
  | .empty => false
  | .node k l r =>
    if Nat.blt x k then l.mem x
    else if Nat.blt k x then r.mem x
    else true

/-- Check every key in `t` appears in `xs` (by checking `t` is built from `xs` via exact list). -/
def NatBST.toListAcc : NatBST → List Nat → List Nat
  | .empty, acc => acc
  | .node k l r, acc => l.toListAcc (k :: r.toListAcc acc)

def listNatEq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Bool.and (Nat.beq x y) (listNatEq xs ys)
  | _, _ => false

/-- Bounded-depth quadtree cover check matching `layers.py`'s `visit`. -/
def visitCell (fp : FamP) (bst : NatBST) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | Nat.succ fuel, a, b, h =>
    match rangesOf fp a b h with
    | none => true
    | some _ =>
      if bst.mem (cellKeyNat a b h) then true
      else
        let d := Nat.div h (nat_lit 2)
        if Bool.and (Nat.blt (nat_lit 0) d) (Nat.beq h (Nat.add d d)) then
          if Bool.and (Nat.beq b (nat_lit 64)) (Nat.blt a (nat_lit 96)) then
            Bool.and (visitCell fp bst fuel a b d)
                     (visitCell fp bst fuel (Nat.add a d) b d)
          else
            Bool.and
              (Bool.and (visitCell fp bst fuel a b d)
                        (visitCell fp bst fuel a (Nat.add b d) d))
              (Bool.and (visitCell fp bst fuel (Nat.add a d) b d)
                        (visitCell fp bst fuel (Nat.add a d) (Nat.add b d) d))
        else false

def checkRangeAll (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | Nat.succ n, start => Bool.and (f start) (checkRangeAll f n (Nat.add start (nat_lit 1)))

def checkBankCover (bst : NatBST) : Bool :=
  checkRangeAll (fun m =>
    let lo := nmax (nat_lit 6) (Nat.add m (nat_lit 1))
    checkRangeAll (fun a =>
      visitCell bankP bst (nat_lit 6)
        (Nat.mul a (nat_lit 32)) (Nat.mul m (nat_lit 32)) (nat_lit 32))
      (Nat.sub (nat_lit 40) lo) lo)
    (nat_lit 10) (nat_lit 1)

def checkSmallCover (bst : NatBST) : Bool :=
  checkRangeAll (fun m =>
    let lo := if Nat.beq m (nat_lit 2) then nat_lit 2 else nmax (nat_lit 2) (Nat.add m (nat_lit 1))
    let hi := if Nat.blt m (nat_lit 5) then nat_lit 6 else nat_lit 7
    checkRangeAll (fun a =>
      visitCell smallP bst (nat_lit 6)
        (Nat.mul a (nat_lit 32)) (Nat.mul m (nat_lit 32)) (nat_lit 32))
      (Nat.sub hi lo) lo)
    (nat_lit 5) (nat_lit 1)

/-! ### Cell validity, candidate enumeration, and SWAR pair checks -/

def checkCornerAlpha (fp : FamP) (rc : RawCell) (i k : Nat) : Bool :=
  let den := Nat.add
    (Nat.mul (Nat.mul (Nat.add (nat_lit 100) fp.s) fp.e) i)
    (Nat.mul (Nat.mul (nat_lit 100) (Nat.sub (nat_lit 100) fp.e)) k)
  let D := Nat.sub (Nat.add (nat_lit 100) fp.s) fp.c
  let z1 := Nat.mul (nat_lit 3200) D
  let eDi := Nat.mul (Nat.mul fp.e D) i
  let z2 := Nat.sub den eDi
  Bool.and (Nat.ble eDi den)
    (Bool.and (dot3Nonneg rc.c0 rc.h0 rc.u0 den z1 z2)
              (dot3Nonneg rc.c1 rc.h1 rc.u1 den z1 z2))

def isValidH (h : Nat) : Bool :=
  Bool.or (Nat.beq h (nat_lit 4))
    (Bool.or (Nat.beq h (nat_lit 8))
      (Bool.or (Nat.beq h (nat_lit 16)) (Nat.beq h (nat_lit 32))))

def checkCellBasic (fp : FamP) (rc : RawCell) : Bool :=
  let w := sideBOf rc.a rc.b rc.h
  let l1 := Nat.add
    (Nat.add (Nat.add rc.c0.natAbs rc.c1.natAbs) (Nat.add rc.h0.natAbs rc.h1.natAbs))
    (Nat.add rc.u0.natAbs rc.u1.natAbs)
  Bool.and (isValidH rc.h)
  (Bool.and (Nat.beq (Nat.mod rc.a rc.h) (nat_lit 0))
  (Bool.and (Nat.beq (Nat.mod rc.b rc.h) (nat_lit 0))
  (Bool.and (Nat.ble (nat_lit 64) rc.a)
  (Bool.and (Nat.ble (nat_lit 32) rc.b)
  (Bool.and (Nat.blt rc.b (nat_lit 1000))
  (Bool.and (Nat.ble l1 (nat_lit 40000000000))
  (Bool.and (checkCornerAlpha fp rc rc.a rc.b)
  (Bool.and (checkCornerAlpha fp rc rc.a (Nat.add rc.b w))
  (Bool.and (checkCornerAlpha fp rc (Nat.add rc.a rc.h) rc.b)
            (checkCornerAlpha fp rc (Nat.add rc.a rc.h) (Nat.add rc.b w)))))))))))

/-- `start, start + step, ..., start + (cnt - 1) * step`. -/
def stepList : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | Nat.succ n, start, step => start :: stepList n (Nat.add start step) step

structure Cand where
  i : Nat
  k : Nat
  lo : Nat
  hi : Nat

/-- Evaluate candidate `(i, k)` in case `j` (exact `Nat` form of `layers.py` `candidates`). -/
def mkCand (fp : FamP) (a b h : Nat) (rg : CellRanges) (j i k : Nat) : Option Cand :=
  let kMin := if Nat.beq j (nat_lit 3) then nat_lit 0 else nat_lit 32
  let iMin := nmax (nat_lit 32) (Nat.mul (divUp k (nat_lit 32)) (nat_lit 32))
  if Bool.or (Nat.blt k kMin) (Nat.blt i iMin) then none
  else
    let lohi : Option (Nat × Nat) :=
      if Nat.beq j (nat_lit 0) then
        if Bool.or (Nat.ble (Nat.add (Nat.add i h) (nat_lit 32)) a)
                   (Nat.ble (Nat.add (Nat.add a h) h) i) then none
        else
          let left := Nat.sub a (Nat.add i h)
          let right := nmin (nat_lit 32) (Nat.sub (Nat.add (Nat.add a h) h) i)
          let lo := Nat.div (Nat.mul (Nat.mul fp.e left) rg.rm) (nat_lit 3200)
          let hi := divUp (Nat.mul (Nat.mul fp.e right) rg.rx) (nat_lit 3200)
          some (lo, hi)
      else if Nat.beq j (nat_lit 1) then
        if Bool.or (Nat.ble (Nat.add (Nat.add k h) (nat_lit 32)) b)
                   (Nat.ble (Nat.add (Nat.add b rg.w) h) k) then none
        else
          let left := Nat.sub b (Nat.add k h)
          let right := nmin (nat_lit 32) (Nat.sub (Nat.add (Nat.add b rg.w) h) k)
          let sz := Nat.sub (nat_lit 100) fp.e
          let bs := Nat.mul fp.e (nat_lit 32)
          let lo := Nat.div (Nat.mul (Nat.add bs (Nat.mul sz left)) rg.rm) (nat_lit 3200)
          let hi := divUp (Nat.mul (Nat.add bs (Nat.mul sz right)) rg.rx) (nat_lit 3200)
          some (lo, hi)
      else if Nat.beq j (nat_lit 2) then
        some (rg.rm, rg.tx)
      else
        some (rg.tm, rg.tx)
    match lohi with
    | none => none
    | some (lo, hi0) =>
      let hi := nmin hi0 (nat_lit 66000000)
      if Nat.ble lo hi then
        some ⟨i, k, nmin lo (nat_lit 65999999),
              nmin (nat_lit 66000000) (nmax hi (Nat.add lo (nat_lit 1)))⟩
      else none

def candIList (a h j : Nat) : List Nat :=
  let start := Nat.sub a (nat_lit 32)
  let cnt := if Nat.beq j (nat_lit 0) then Nat.add (Nat.div (nat_lit 32) h) (nat_lit 2)
             else nat_lit 2
  stepList cnt start h

def candKList (b h w j : Nat) : List Nat :=
  let start := if Nat.beq j (nat_lit 0) then b else Nat.sub b (nat_lit 32)
  let stop := if Nat.ble (nat_lit 2) j then Nat.add (Nat.sub b (nat_lit 32)) w else Nat.add b w
  let cnt := Nat.add (Nat.div (Nat.sub stop start) h) (nat_lit 1)
  stepList cnt start h

def filterCandsK (fp : FamP) (a b h : Nat) (rg : CellRanges) (j i : Nat) :
    List Nat → List Cand → List Cand
  | [], acc => acc
  | k :: ks, acc =>
    match mkCand fp a b h rg j i k with
    | none => filterCandsK fp a b h rg j i ks acc
    | some cd => cd :: filterCandsK fp a b h rg j i ks acc

def filterCandsI (fp : FamP) (a b h : Nat) (rg : CellRanges) (j : Nat) (ks : List Nat) :
    List Nat → List Cand
  | [] => []
  | i :: is => filterCandsK fp a b h rg j i ks (filterCandsI fp a b h rg j ks is)

def candidatesOf (fp : FamP) (a b h : Nat) (rg : CellRanges) (j : Nat) : List Cand :=
  filterCandsI fp a b h rg j (candKList b h rg.w j) (candIList a h j)

/-- Mod-`2^128` cell affine coefficients. -/
structure VecMod where
  c0 : Nat
  c1 : Nat
  h0 : Nat
  h1 : Nat
  u0 : Nat
  u1 : Nat

def RawCell.toVecMod (rc : RawCell) : VecMod :=
  ⟨intToMod rc.c0, intToMod rc.c1, intToMod rc.h0,
   intToMod rc.h1, intToMod rc.u0, intToMod rc.u1⟩

/-- Candidate enriched with its looked-up `Series` and precomputed mod-`2^128` polynomials. -/
structure LoadedCand where
  s : Series
  i : Nat
  k : Nat
  lo : Nat
  hi : Nat
  K : Nat
  wr : Nat
  l0a : Nat
  l0b : Nat
  l1a : Nat
  l1b : Nat
  d0a : Nat
  d0b : Nat
  d0c : Nat
  d1a : Nat
  d1b : Nat
  d1c : Nat

def mkLoaded (fp : FamP) (vm : VecMod) (j : Nat) (cd : Cand) (s : Series) : LoadedCand :=
  let K := kOf fp j cd.i cd.k
  let wr := wRest fp cd.i cd.k
  let d0 := d0Of fp j
  let d1 := d1Of fp j
  let is0 := Nat.beq j (nat_lit 0)
  let ge2 := Nat.ble (nat_lit 2) j
  let ip := if is0 then cd.i else Nat.add cd.i (nat_lit 32)
  let ua := msub K (Nat.mul (Nat.mul fp.e d0) ip)
  let ub := if is0 then msub (Nat.mul (Nat.mul fp.e d1) ip) K
            else mred (Nat.mul (Nat.mul fp.e d1) ip)
  let hd0 := Nat.mul (nat_lit 3200) d0
  let hd1 := Nat.mul (nat_lit 3200) d1
  let l0a := mred (Nat.add (Nat.add (Nat.mul vm.c0 K) (Nat.mul vm.h0 hd0)) (Nat.mul vm.u0 ua))
  let l0b := msub (Nat.mul vm.u0 ub) (Nat.mul vm.h0 hd1)
  let l1a := mred (Nat.add (Nat.add (Nat.mul vm.c1 K) (Nat.mul vm.h1 hd0)) (Nat.mul vm.u1 ua))
  let l1b := msub (Nat.mul vm.u1 ub) (Nat.mul vm.h1 hd1)
  let ja0 := if is0 then nat_lit 0 else mneg (Nat.mul (Nat.mul (nat_lit 32) fp.e) d0)
  let jb0 := if is0 then nat_lit 0 else Nat.add K (Nat.mul (Nat.mul (nat_lit 32) fp.e) d1)
  let ja1 := if ge2 then mneg hd0 else nat_lit 0
  let jb1 := if ge2 then Nat.add K hd1 else nat_lit 0
  let va := msub (Nat.mul fp.c K) (Nat.mul fp.s ua)
  let negVb := mred (Nat.mul fp.s ub)
  let d0a := mred (Nat.mul (nat_lit 100) ja0)
  let d0b := mred (Nat.mul (nat_lit 100) (msub jb0 ua))
  let d0c := mred (Nat.mul (nat_lit 100) (mneg ub))
  let d1a := mred (Nat.mul (nat_lit 100) ja1)
  let d1b := msub (Nat.mul (nat_lit 100) jb1) va
  let d1c := negVb
  ⟨s, cd.i, cd.k, cd.lo, cd.hi, K, wr, l0a, l0b, l1a, l1b, d0a, d0b, d0c, d1a, d1b, d1c⟩

def loadCands (d : Nat) (tree : BTree Series) (fp : FamP) (vm : VecMod) (h j : Nat) :
    List Cand → List Nat → Option (List LoadedCand)
  | [], [] => some []
  | cd :: cds, sid :: sids =>
    match BTree.getAt d tree sid with
    | none => none
    | some s =>
      let gLo := bisectLo cd.lo
      let gHi := bisectHi cd.hi
      if Bool.and (Nat.beq s.h h)
        (Bool.and (Nat.beq s.j j)
        (Bool.and (Nat.beq s.i cd.i)
        (Bool.and (Nat.beq s.k cd.k)
        (Bool.and (Nat.ble s.gLo gLo)
                  (Nat.ble gHi s.gHi)))))
      then
        match loadCands d tree fp vm h j cds sids with
        | none => none
        | some rest => some (mkLoaded fp vm j cd s :: rest)
      else none
  | _, _ => none

/-- 268-lane SWAR check of all 4 weighted cubic Bernstein coefficients on `[gLo, gHi)`. -/
def checkPricePair (sc : SwarConsts) (x y : LoadedCand) (K12 rm : Nat) : Bool :=
  let q0 := Nat.add
    (Nat.add (Nat.mul x.l0a y.d0a) (Nat.mul x.l1a y.d1a))
    (Nat.add (Nat.mul y.l0a x.d0a) (Nat.mul y.l1a x.d1a))
  let q1 := Nat.add
    (Nat.add
      (Nat.add (Nat.add (Nat.mul x.l0a y.d0b) (Nat.mul x.l0b y.d0a))
               (Nat.add (Nat.mul x.l1a y.d1b) (Nat.mul x.l1b y.d1a)))
      (Nat.add (Nat.add (Nat.mul y.l0a x.d0b) (Nat.mul y.l0b x.d0a))
               (Nat.add (Nat.mul y.l1a x.d1b) (Nat.mul y.l1b x.d1a))))
    (Nat.mul (nat_lit 200000200000) K12)
  let q2 := Nat.add
    (Nat.add (Nat.add (Nat.mul x.l0a y.d0c) (Nat.mul x.l0b y.d0b))
             (Nat.add (Nat.mul x.l1a y.d1c) (Nat.mul x.l1b y.d1b)))
    (Nat.add (Nat.add (Nat.mul y.l0a x.d0c) (Nat.mul y.l0b x.d0b))
             (Nat.add (Nat.mul y.l1a x.d1c) (Nat.mul y.l1b x.d1b)))
  let q3 := Nat.add
    (Nat.add (Nat.mul x.l0b y.d0c) (Nat.mul x.l1b y.d1c))
    (Nat.add (Nat.mul y.l0b x.d0c) (Nat.mul y.l1b x.d1c))
  let u0 := mred (Nat.add q0 BQ)
  let u1 := mred (Nat.add q1 BQ)
  let u2 := mred (Nat.add q2 BQ)
  let u3 := mred (Nat.add q3 BQ)
  let fac := Nat.mul (nat_lit 800000) K12
  let r0 := Nat.mul fac (Nat.add x.s.p0v y.s.p0v)
  let r1 := Nat.mul fac (Nat.add x.s.p1v y.s.p1v)
  let r268 := Nat.add
    (Nat.add r0 (Nat.shiftLeft (Nat.add (Nat.add r0 r0) r1) (nat_lit 8576)))
    (Nat.add (Nat.shiftLeft (Nat.add r0 (Nat.add r1 r1)) (nat_lit 17152))
             (Nat.shiftLeft r1 (nat_lit 25728)))
  let lhs := Nat.add
    (Nat.add (Nat.mul u0 sc.vb0) (Nat.mul u1 sc.vb1))
    (Nat.add (Nat.mul u2 sc.vb2) (Nat.mul u3 sc.vb3))
  let z := Nat.sub (Nat.add r268 sc.vBiasSign) lhs
  let z0 := Nat.land z (Nat.shiftRight z (nat_lit 17152))
  let z1 := Nat.land z0 (Nat.shiftRight z0 (nat_lit 8576))
  Nat.beq (Nat.land z1 rm) rm

/-- `O(1)` slot occupancy `min 32 (x - 32 * m)` for `m = l - 1`. -/
def phiNat (x m : Nat) : Nat := nmin (nat_lit 32) (Nat.sub x (Nat.mul m (nat_lit 32)))

/-- Single-slot scaled difference `|w(i1, k1, m) * K2 - w(i2, k2, m) * K1|` for `m ≥ 1`. -/
def distTerm (e e' i1 k1 K1 i2 k2 K2 m : Nat) : Nat :=
  if Nat.beq m (nat_lit 0) then nat_lit 0
  else
    let w1 := Nat.add (Nat.mul e (phiNat i1 m)) (Nat.mul e' (phiNat k1 m))
    let w2 := Nat.add (Nat.mul e (phiNat i2 m)) (Nat.mul e' (phiNat k2 m))
    ndiff (Nat.mul w1 K2) (Nat.mul w2 K1)

/-- `O(1)` exact factored `ℓ₁` distance constant (for `i2 ≤ i1 ≤ i2+32`, `k2 ≤ k1 ≤ k2+32`,
`k2 ≤ i2`, `k1 ≤ i1`, `32 ≤ i2`). -/
def distConst (fp : FamP) (i1 k1 K1 wr1 i2 k2 K2 wr2 : Nat) : Nat :=
  let e := fp.e
  let e' := Nat.sub (nat_lit 100) e
  let qk2 := Nat.div k2 (nat_lit 32)
  let qi2 := Nat.div i2 (nat_lit 32)
  let dK := ndiff K1 K2
  let cBoth := Nat.sub qk2 (nat_lit 1)
  let cLow := Nat.sub qi2 (Nat.add qk2 (nat_lit 2))
  let base := Nat.add (ndiff (Nat.mul wr1 K2) (Nat.mul wr2 K1))
    (Nat.add (Nat.mul (Nat.mul cBoth (nat_lit 3200)) dK)
             (Nat.mul (Nat.mul cLow (Nat.mul e (nat_lit 32))) dK))
  let t0 := distTerm e e' i1 k1 K1 i2 k2 K2 qk2
  let t1 := distTerm e e' i1 k1 K1 i2 k2 K2 (Nat.add qk2 (nat_lit 1))
  let t2 := if Nat.blt (Nat.add qk2 (nat_lit 1)) qi2
            then distTerm e e' i1 k1 K1 i2 k2 K2 qi2 else nat_lit 0
  let t3 := if Nat.blt qk2 qi2
            then distTerm e e' i1 k1 K1 i2 k2 K2 (Nat.add qi2 (nat_lit 1)) else nat_lit 0
  Nat.add (Nat.add base (Nat.add t0 t1)) (Nat.add t2 t3)

/-- 67-lane SWAR check of `cD * |dp1 - dp2| ≤ cK * min(f1, f2)` on `rm`. -/
def checkFeeEnd (sign67 cD cK dp1 dp2 f1 f2 rm : Nat) : Bool :=
  let a := Nat.mul cD dp1
  let b := Nat.mul cD dp2
  let c1 := Nat.mul cK f1
  let c2 := Nat.mul cK f2
  let z1 := Nat.sub (Nat.add (Nat.add b c1) sign67) a
  let z2 := Nat.sub (Nat.add (Nat.add a c1) sign67) b
  let z3 := Nat.sub (Nat.add (Nat.add b c2) sign67) a
  let z4 := Nat.sub (Nat.add (Nat.add a c2) sign67) b
  Nat.beq (Nat.land (Nat.land (Nat.land z1 z2) (Nat.land z3 z4)) rm) rm

/-- 67-lane SWAR check of the fee inequality (26) on `[gLo, gHi)`. -/
def checkFeePair (sc : SwarConsts) (fp : FamP) (x y : LoadedCand) (K12 rm : Nat) : Bool :=
  let dc := distConst fp x.i x.k x.K x.wr y.i y.k y.K y.wr
  let cD := Nat.mul (nat_lit 11) dc
  let cK := Nat.mul (nat_lit 30000) K12
  Bool.and (Nat.ble dc (nat_lit 0x10000000000))
    (Bool.and (checkFeeEnd sc.sign67 cD cK x.s.dp0v y.s.dp0v x.s.f0v y.s.f0v rm)
              (checkFeeEnd sc.sign67 cD cK x.s.dp1v y.s.dp1v x.s.f1v y.s.f1v rm))

def checkOnePair (sc : SwarConsts) (fp : FamP) (h : Nat) (x y : LoadedCand) : Bool :=
  if Bool.and (Nat.ble y.i x.i)
    (Bool.and (Nat.ble (Nat.sub x.i y.i) h)
    (Bool.and (Nat.ble y.k x.k)
              (Nat.ble (Nat.sub x.k y.k) h)))
  then
    let left := nmax x.lo y.lo
    let right := nmin x.hi y.hi
    if Nat.blt left right then
      let gLo := bisectLo left
      let gHi := bisectHi right
      let rm := rangeSign sc.sign67 gLo gHi
      let K12 := Nat.mul x.K y.K
      if Bool.and (Nat.beq x.i y.i) (Nat.beq x.k y.k) then
        checkPricePair sc x y K12 rm
      else
        Bool.and (checkPricePair sc x y K12 rm) (checkFeePair sc fp x y K12 rm)
    else true
  else true

def checkPairsWith (sc : SwarConsts) (fp : FamP) (h : Nat) (x : LoadedCand) :
    List LoadedCand → Bool
  | [] => true
  | y :: ys => Bool.and (checkOnePair sc fp h x y) (checkPairsWith sc fp h x ys)

def checkAllPairs (sc : SwarConsts) (fp : FamP) (h : Nat) (all : List LoadedCand) :
    List LoadedCand → Bool
  | [] => true
  | x :: xs => Bool.and (checkPairsWith sc fp h x all) (checkAllPairs sc fp h all xs)

def checkCellCase (sc : SwarConsts) (d : Nat) (tree : BTree Series) (fp : FamP)
    (vm : VecMod) (a b h : Nat) (rg : CellRanges) (j : Nat) (sids : List Nat) : Bool :=
  match loadCands d tree fp vm h j (candidatesOf fp a b h rg j) sids with
  | none => false
  | some loaded => checkAllPairs sc fp h loaded loaded

structure CellW where
  s0 : List Nat
  s1 : List Nat
  s2 : List Nat

def checkCell (sc : SwarConsts) (d : Nat) (tree : BTree Series) (fp : FamP)
    (rc : RawCell) (cw : CellW) : Bool :=
  if checkCellBasic fp rc then
    match rangesOf fp rc.a rc.b rc.h with
    | none => false
    | some rg =>
      let vm := rc.toVecMod
      let j2 := if Nat.ble (nat_lit 64) rc.b then nat_lit 2 else nat_lit 3
      Bool.and (checkCellCase sc d tree fp vm rc.a rc.b rc.h rg (nat_lit 0) cw.s0)
        (Bool.and (checkCellCase sc d tree fp vm rc.a rc.b rc.h rg (nat_lit 1) cw.s1)
                  (checkCellCase sc d tree fp vm rc.a rc.b rc.h rg j2 cw.s2))
  else false

def checkCellList (sc : SwarConsts) (d : Nat) (tree : BTree Series) (fp : FamP) :
    List RawCell → List CellW → Bool
  | [], [] => true
  | rc :: rcs, cw :: cws =>
    Bool.and (checkCell sc d tree fp rc cw) (checkCellList sc d tree fp rcs cws)
  | _, _ => false

end UL.Proof_clm_v4
