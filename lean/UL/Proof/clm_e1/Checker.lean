import UL.Proof.clm_e1.Table
set_option autoImplicit false

namespace UL.Proof_clm_e1

def COORD : Nat := 1000000
def KEXP : Nat := 1000000000000

def intNonneg : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

def intMin (a b : Int) : Int :=
  cond (intNonneg (b - a)) a b

def intEq : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.beq m n
  | .negSucc m, .negSucc n => Nat.beq m n
  | _, _ => false

/-- Degree-`n` downward-rounded Horner evaluation of `KEXP * exp(pn / pd)`. -/
def hornerExp (pn pd : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => hornerExp pn pd k (KEXP + acc * pn / (pd * (k + 1)))

/-- Lower bound on `COORD * 20 * (1 - exp(-(pn / pd)))`. -/
def meanLo (pn pd : Nat) : Nat :=
  let acc := hornerExp pn pd 16 KEXP
  20 * COORD * (acc - KEXP) / acc

/-- Upper bound on `COORD * 20 * min 1 (pn / pd)`. -/
def meanHi (pn pd : Nat) : Nat :=
  cond (Nat.ble pd pn) (20 * COORD) ((20 * COORD * pn + pd - 1) / pd)

/-- `mass` times the piecewise-linear interpolation of `r` at `idx / (20 * mass)`. -/
def blendNat (r : Row21) (mass idx : Nat) : Nat :=
  cond (Nat.beq mass 0) 0
    (let q := idx / mass
     let rem := idx % mass
     cond (Nat.beq rem 0) (mass * r.get q)
       ((mass - rem) * r.get q + rem * r.get (q + 1)))

def inKnotSeg (j qn qd : Nat) : Bool :=
  Nat.ble (j + 1) 11 &&
    Nat.ble (knotNum j * qd) (1000 * qn) &&
    Nat.ble (1000 * qn) (knotNum (j + 1) * qd)

def inPostSeg (jp qn qd : Nat) : Bool :=
  cond (Nat.beq jp 11) (Nat.ble (3500 * qd) (1000 * qn)) (inKnotSeg jp qn qd)

/-- Downward-rounded phase interpolation of `10^9 * (F_q, a_q)` for `q = qn / qd` in segment `j`. -/
def interpPhase (j qn qd : Nat) : Phase8 :=
  let k0 := knotNum j
  let k1 := knotNum (j + 1)
  let wp := 1000 * qn - k0 * qd
  let wr := (k1 - k0) * qd
  cond (Nat.beq wp 0) (getPhase j)
    (cond (Nat.beq wp wr) (getPhase (j + 1))
      (Phase8.mix (wr - wp) wp wr (getPhase j) (getPhase (j + 1))))

/-- Downward-rounded phase interpolation of `10^9 * (F_{q'}, a_{q'})` where `q' = min (7/2) (qn/qd)`. -/
def interpPost (jp qn qd : Nat) : Phase8 :=
  cond (Nat.beq jp 11) phase11 (interpPhase jp qn qd)

structure Line3 where
  A : Int
  Sl : Int
  Su : Int

def Line3.eval (L : Line3) (l u : Nat) : Int :=
  L.A * 1000000 + L.Sl * Int.ofNat l + L.Su * Int.ofNat u

def Line3.beq (x y : Line3) : Bool :=
  intEq x.A y.A && intEq x.Sl y.Sl && intEq x.Su y.Su

def Line3.fromAcc (acc : Line3) : Line3 :=
  cond (intNonneg acc.Sl) acc ⟨acc.A, 0, acc.Su + acc.Sl⟩

def addArc (acc : Line3) (w : Nat) (alpha beta : Int) : Line3 :=
  let wi := Int.ofNat w
  cond (intNonneg beta)
    ⟨acc.A + wi * alpha, acc.Sl + wi * beta, acc.Su⟩
    ⟨acc.A + wi * alpha, acc.Sl, acc.Su + wi * beta⟩

def checkQuad (L0 L1 : Line3) (l0 u0 l1 u1 : Nat) : Bool :=
  intNonneg (L0.eval l0 u0) &&
    intNonneg (L0.eval l1 u1 + L1.eval l0 u0) &&
    intNonneg (L1.eval l1 u1)

/-- `(tag, pos, weight)` for `opp = 0` (`tag = 2*τ + e`, `pos = e`, denom `20000`). -/
def arcs0 : List (Nat × Nat × Nat) :=
  [(0, 0, 1719), (1, 1, 81), (2, 0, 2505), (3, 1, 495),
   (4, 0, 3276), (5, 1, 1924), (6, 0, 2500), (7, 1, 7500)]

/-- `(tag, pos, weight)` for `opp = 1` (`tag = 2*τ + eB`, `pos = pos`, denom `3000000`). -/
def arcs1 : List (Nat × Nat × Nat) :=
  [(0, 0, 246429), (1, 0, 11421), (0, 1, 11421), (1, 1, 729),
   (2, 0, 314595), (3, 0, 61155), (2, 1, 61155), (3, 1, 13095),
   (4, 0, 313976), (5, 0, 177424), (4, 1, 177424), (5, 1, 111176),
   (6, 0, 125000), (7, 0, 250000), (6, 1, 250000), (7, 1, 875000)]

def minLoop (f : Nat → Int) : Nat → Int → Int
  | 0, acc => acc
  | k + 1, acc => minLoop f k (intMin acc (f (k + 1)))

def min21 (f : Nat → Int) : Int :=
  minLoop f 20 (f 0)

def foldArcs (f : Nat → Nat → Int → Int) :
    List (Nat × Nat × Nat) → List Int → Line3 → Line3
  | [], _, acc => acc
  | (tag, pos, w) :: as, bs, acc =>
    let b := match bs with | [] => 0 | b :: _ => b
    let bs' := match bs with | [] => [] | _ :: t => t
    foldArcs f as bs' (addArc acc w (f tag pos b) b)

def checkKnotChain (lineAt : Nat → Line3) :
    Nat → Nat → Line3 → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | rem + 1, j, L0, l0, u0 =>
    let j1 := j + 1
    let L1 := lineAt j1
    let l1 := meanLo (knotNum j1) 1000
    let u1 := meanHi (knotNum j1) 1000
    checkQuad L0 L1 l0 u0 l1 u1 && checkKnotChain lineAt rem j1 L1 l1 u1

def checkAllKnots (lineAt : Nat → Line3) : Bool :=
  checkKnotChain lineAt 11 0 (lineAt 0) (meanLo 0 1000) (meanHi 0 1000)

/-! ### Terminal checker (`t = 33/50, b = 1, s = 0, σ = 1`) -/

def termValZ (r : Row21) (pos k : Nat) : Int :=
  let zn := cond (Nat.beq pos 0) (33 * (20 - k)) (Nat.min 660 (50 * (20 - k)))
  Int.ofNat (1000000 * zn + r.get k) - 600000000

def termKnotLine (j : Nat) (betas : List Int) : Line3 :=
  let ph := getPhase j
  let c1 : Int := (-(Int.ofNat ph.base)) / 20
  let f := fun tag pos b =>
    let r := ph.get tag
    min21 (fun k => termValZ r pos k - b * Int.ofNat k)
  Line3.fromAcc (foldArcs f arcs0 betas ⟨0, 20000 * c1, 0⟩)

def checkTerm (allBetas : List (List Int)) : Bool :=
  checkAllKnots (fun j => termKnotLine j (allBetas.getD j []))

/-! ### Unmarked continuation checker (B.2 reduction, `t ∈ [m/20, (m+1)/20]`) -/

def unmInc (r : Row21) (T k : Nat) : Int :=
  let X := 20 - T
  Int.ofNat (blendNat r X (20 * Nat.min k X) + blendNat r T (20 * (T + k - 20))) -
    Int.ofNat (20 * r.get k)

def unmValAt (r : Row21) (base m T k : Nat) : Int :=
  let jv : Int := Int.ofNat (20 * r.get k) - Int.ofNat (k * base)
  (49 * jv * Int.ofNat T - Int.ofNat (2000 - 49 * m) * unmInc r T k) /
    Int.ofNat (2000 * T)

def unmScoreZ (r : Row21) (base m pos k : Nat) : Int :=
  cond (Nat.beq pos 0)
    ((49 * (Int.ofNat (20 * r.get k) - Int.ofNat (k * base))) / 2000)
    (cond (Nat.beq m 0)
      (unmValAt r base 0 1 k)
      (intMin (unmValAt r base m m k) (unmValAt r base m (m + 1) k)))

def unmKnotLine (opp1 : Bool) (m j : Nat) (betas : List Int) : Line3 :=
  let ph := getPhase j
  let arcs := cond opp1 arcs1 arcs0
  let f := fun tag pos b =>
    let r := ph.get tag
    min21 (fun k => unmScoreZ r ph.base m pos k - b * Int.ofNat k)
  Line3.fromAcc (foldArcs f arcs betas ⟨0, 0, 0⟩)

def checkUnmSeg (opp1 : Bool) (m : Nat) (allBetas : List (List Int)) : Bool :=
  checkAllKnots (fun j => unmKnotLine opp1 m j (allBetas.getD j []))

/-! ### Marked continuation checker (direct degree-3 Bernstein expansion, eq. (30)) -/

structure Int4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int

def Int4.min (a b : Int4) : Int4 :=
  ⟨intMin a.x0 b.x0, intMin a.x1 b.x1, intMin a.x2 b.x2, intMin a.x3 b.x3⟩

def minLoop4 (f : Nat → Int4) : Nat → Int4 → Int4
  | 0, acc => acc
  | k + 1, acc => minLoop4 f k (Int4.min acc (f (k + 1)))

def min21_4 (f : Nat → Int4) : Int4 :=
  minLoop4 f 20 (f 0)

structure EdgeLines where
  L0 : Line3
  L1 : Line3
  L2 : Line3
  L3 : Line3

def EdgeLines.beq (a b : EdgeLines) : Bool :=
  a.L0.beq b.L0 && a.L1.beq b.L1 && a.L2.beq b.L2 && a.L3.beq b.L3

def EdgeLines.fromAcc (a : EdgeLines) : EdgeLines :=
  ⟨a.L0.fromAcc, a.L1.fromAcc, a.L2.fromAcc, a.L3.fromAcc⟩

def addArc4 (acc : EdgeLines) (w : Nat) (al b : Int4) : EdgeLines :=
  ⟨addArc acc.L0 w al.x0 b.x0,
   addArc acc.L1 w al.x1 b.x1,
   addArc acc.L2 w al.x2 b.x2,
   addArc acc.L3 w al.x3 b.x3⟩

def foldArcs4 (f : Nat → Nat → Int4 → Int4) :
    List (Nat × Nat × Nat) → List Int4 → EdgeLines → EdgeLines
  | [], _, acc => acc
  | (tag, pos, w) :: as, bs, acc =>
    let b := match bs with | [] => ⟨0, 0, 0, 0⟩ | b :: _ => b
    let bs' := match bs with | [] => [] | _ :: t => t
    foldArcs4 f as bs' (addArc4 acc w (f tag pos b) b)

def mkPostHi (g : Row21) (D T X pos m : Nat) : Nat :=
  cond (Nat.beq pos 0)
    (blendNat g D (D * m + T * (20 - m)) + D)
    (blendNat g X (Nat.min (D * m) (20 * X)) + T * g.v20 + D)

def mkGainRaw (D T pos m : Nat) : Int :=
  let zn := cond (Nat.beq pos 0) (T * (20 - m)) (Nat.min (T * 20) (D * (20 - m)))
  Int.ofNat (200000000 * D) * (Int.ofNat (25 * zn) - Int.ofNat (147 * T))

/-- Raw (scaled by `100 * D * D * 10^9`) lower bounds on `(Y_0, Y_1, Y_2, Y_3)` minus `b * m * DD100`. -/
def mkArcAt (D T0 T1 X0 X1 s0 s1 al0 al1 DD100 : Nat)
    (f0 f1 ft0 ft1 g0 g1 : Row21) (pos : Nat) (b : Int4) (m : Nat) : Int4 :=
  let gv0 := mkGainRaw D T0 pos m
  let gv1 := mkGainRaw D T1 pos m
  let f0m := f0.get m
  let f1m := f1.get m
  let ft0m := ft0.get m
  let ft1m := ft1.get m
  let c0 := DD100 - al0
  let c1 := DD100 - al1
  let H00 := c0 * f0m + al0 * ft0m
  let H01 := c0 * f1m + al0 * ft1m
  let H10 := c1 * f0m + al1 * ft0m
  let H11 := c1 * f1m + al1 * ft1m
  let P00 := mkPostHi g0 D T0 X0 pos m
  let P01 := mkPostHi g1 D T0 X0 pos m
  let P10 := mkPostHi g0 D T1 X1 pos m
  let P11 := mkPostHi g1 D T1 X1 pos m
  let Pm := P01 + P10
  let ddm : Int := Int.ofNat (DD100 * m)
  let r0 : Int :=
    cond (Nat.beq T0 0) 0
      (gv0 + Int.ofNat H00 - Int.ofNat (s0 * P00) - b.x0 * ddm)
  let r1 : Int :=
    2 * gv0 + gv1 + Int.ofNat (H00 + H01 + H10) -
      Int.ofNat (s0 * Pm + s1 * P00) - b.x1 * ddm
  let r2 : Int :=
    gv0 + 2 * gv1 + Int.ofNat (H01 + H10 + H11) -
      Int.ofNat (s0 * P11 + s1 * Pm) - b.x2 * ddm
  let r3 : Int :=
    gv1 + Int.ofNat H11 - Int.ofNat (s1 * P11) - b.x3 * ddm
  ⟨r0, r1, r2, r3⟩

def mkConstInit (den D T0 T1 X0 X1 s0 s1 DD100 a0 a1 ap0 ap1 : Nat) : EdgeLines :=
  let di : Int := Int.ofNat den
  let dd : Int := Int.ofNat DD100
  let dd20 : Int := Int.ofNat (20 * DD100)
  let ah0 := DD100 * (a0 + 1)
  let ah1 := DD100 * (a1 + 1)
  let c00 : Int := cond (Nat.beq T0 0) 0 (Int.ofNat (s0 * ap0 * T0 / DD100))
  let c01 : Int := Int.ofNat ((s1 * ap0 * T0 + s0 * ap1 * T0 + s0 * ap0 * T1) / DD100)
  let c02 : Int := Int.ofNat ((s1 * ap1 * T0 + s1 * ap0 * T1 + s0 * ap1 * T1) / DD100)
  let c03 : Int := Int.ofNat (s1 * ap1 * T1 / DD100)
  let c10 : Int := cond (Nat.beq T0 0) 0 ((Int.ofNat (s0 * ap0 * X0) - Int.ofNat ah0) / dd20)
  let c11 : Int :=
    (Int.ofNat (s1 * ap0 * X0 + s0 * ap1 * X0 + s0 * ap0 * X1) - Int.ofNat (2 * ah0 + ah1)) / dd20
  let c12 : Int :=
    (Int.ofNat (s1 * ap1 * X0 + s1 * ap0 * X1 + s0 * ap1 * X1) - Int.ofNat (ah0 + 2 * ah1)) / dd20
  let c13 : Int := (Int.ofNat (s1 * ap1 * X1) - Int.ofNat ah1) / dd20
  let _ := dd
  let _ := D
  ⟨⟨di * c00, di * c10, 0⟩, ⟨di * c01, di * c11, 0⟩,
   ⟨di * c02, di * c12, 0⟩, ⟨di * c03, di * c13, 0⟩⟩

def computeMkEdge (opp1 : Bool) (j jp D T0 T1 q0 q1 : Nat) (betas : List Int4) : EdgeLines :=
  let F0 := interpPhase j q0 D
  let F1 := interpPhase j q1 D
  let G0 := interpPost jp (q0 + T0) D
  let G1 := interpPost jp (q1 + T1) D
  let X0 := D - T0
  let X1 := D - T1
  let s0 := 100 * D - 49 * T0
  let s1 := 100 * D - 49 * T1
  let DD100 := 100 * D * D
  let dd : Int := Int.ofNat DD100
  let al0 := cond opp1 (330 * T0 * X0) 0
  let al1 := cond opp1 (330 * T1 * X1) 0
  let den := cond opp1 3000000 20000
  let arcs := cond opp1 arcs1 arcs0
  let init := mkConstInit den D T0 T1 X0 X1 s0 s1 DD100 F0.base F1.base G0.base G1.base
  let f := fun tag pos b =>
    let tagPos := 2 * (tag / 2) + pos
    let mn := min21_4 (mkArcAt D T0 T1 X0 X1 s0 s1 al0 al1 DD100
      (F0.get tag) (F1.get tag) (F0.get tagPos) (F1.get tagPos)
      (G0.get tag) (G1.get tag) pos b)
    ⟨cond (Nat.beq T0 0) 0 (mn.x0 / dd), mn.x1 / dd, mn.x2 / dd, mn.x3 / dd⟩
  let res := EdgeLines.fromAcc (foldArcs4 f arcs betas init)
  cond (Nat.beq T0 0) ⟨⟨0, 0, 0⟩, res.L1, res.L2, res.L3⟩ res

structure EdgeSummary where
  D : Nat
  T0 : Nat
  T1 : Nat
  q0 : Nat
  q1 : Nat
  lines : EdgeLines
  l0 : Nat
  u0 : Nat
  l1 : Nat
  u1 : Nat

def checkMkEdge (opp1 : Bool) (j : Nat) (s : EdgeSummary) (jp : Nat) (betas : List Int4) : Bool :=
  Nat.ble 1 s.D &&
    Nat.ble s.T0 s.T1 &&
    Nat.ble s.T1 s.D &&
    inKnotSeg j s.q0 s.D &&
    inKnotSeg j s.q1 s.D &&
    inPostSeg jp (s.q0 + s.T0) s.D &&
    inPostSeg jp (s.q1 + s.T1) s.D &&
    Nat.beq (meanLo s.q0 s.D) s.l0 &&
    Nat.beq (meanHi s.q0 s.D) s.u0 &&
    Nat.beq (meanLo s.q1 s.D) s.l1 &&
    Nat.beq (meanHi s.q1 s.D) s.u1 &&
    EdgeLines.beq (computeMkEdge opp1 j jp s.D s.T0 s.T1 s.q0 s.q1 betas) s.lines

def EdgeChecked (opp1 : Bool) (j : Nat) (s : EdgeSummary) : Prop :=
  ∃ jp bs, checkMkEdge opp1 j s jp bs = true

def AllEdgeChecked (opp1 : Bool) (j : Nat) : List EdgeSummary → Prop
  | [] => True
  | s :: ss => EdgeChecked opp1 j s ∧ AllEdgeChecked opp1 j ss

structure Int5 where
  v0 : Int
  v1 : Int
  v2 : Int
  v3 : Int
  v4 : Int

def Int5.nonneg (x : Int5) : Bool :=
  intNonneg x.v0 && intNonneg x.v1 && intNonneg x.v2 && intNonneg x.v3 && intNonneg x.v4

def Int5.addNonneg (x y : Int5) : Bool :=
  intNonneg (x.v0 + y.v0) && intNonneg (x.v1 + y.v1) && intNonneg (x.v2 + y.v2) &&
    intNonneg (x.v3 + y.v3) && intNonneg (x.v4 + y.v4)

def evalSide (el : EdgeLines) (l0 u0 l1 u1 : Nat) : Int5 :=
  ⟨el.L0.eval l0 u0,
   el.L0.eval l1 u1 + el.L1.eval l0 u0,
   el.L1.eval l1 u1 + el.L2.eval l0 u0,
   el.L2.eval l1 u1 + el.L3.eval l0 u0,
   el.L3.eval l1 u1⟩

def checkBernstein42 (eL eR : EdgeSummary) : Bool :=
  (evalSide eL.lines eL.l0 eL.u0 eL.l1 eL.u1).nonneg &&
    Int5.addNonneg
      (evalSide eL.lines eR.l0 eR.u0 eR.l1 eR.u1)
      (evalSide eR.lines eL.l0 eL.u0 eL.l1 eL.u1) &&
    (evalSide eR.lines eR.l0 eR.u0 eR.l1 eR.u1).nonneg

def edgeMatches (e : EdgeSummary) (D T0 T1 q0 q1 : Nat) : Bool :=
  Nat.beq (e.T0 * D) (T0 * e.D) &&
    Nat.beq (e.T1 * D) (T1 * e.D) &&
    Nat.beq (e.q0 * D) (q0 * e.D) &&
    Nat.beq (e.q1 * D) (q1 * e.D)

inductive CellTree where
  | leaf (jp idxL idxR : Nat)
  | splitQ (lo hi : CellTree)
  | splitT (lo hi : CellTree)

def checkCell (j : Nat) (edges : List EdgeSummary)
    (D T0 T1 q00 q10 q01 q11 : Nat) : CellTree → Bool
  | .leaf jp idxL idxR =>
    match edges[idxL]?, edges[idxR]? with
    | some eL, some eR =>
      inKnotSeg j q00 D && inKnotSeg j q10 D &&
        inKnotSeg j q01 D && inKnotSeg j q11 D &&
        inPostSeg jp (q00 + T0) D && inPostSeg jp (q10 + T1) D &&
        inPostSeg jp (q01 + T0) D && inPostSeg jp (q11 + T1) D &&
        edgeMatches eL D T0 T1 q00 q10 &&
        edgeMatches eR D T0 T1 q01 q11 &&
        checkBernstein42 eL eR
    | _, _ => false
  | .splitQ lo hi =>
    checkCell j edges (2 * D) (2 * T0) (2 * T1) (2 * q00) (2 * q10) (q00 + q01) (q10 + q11) lo &&
      checkCell j edges (2 * D) (2 * T0) (2 * T1) (q00 + q01) (q10 + q11) (2 * q01) (2 * q11) hi
  | .splitT lo hi =>
    checkCell j edges (2 * D) (2 * T0) (T0 + T1) (2 * q00) (q00 + q10) (2 * q01) (q01 + q11) lo &&
      checkCell j edges (2 * D) (T0 + T1) (2 * T1) (q00 + q10) (2 * q10) (q01 + q11) (2 * q11) hi

def checkStripChain (j : Nat) (edges : List EdgeSummary)
    (D T0 T1 cur0 cur1 end0 end1 : Nat) : List (Nat × Nat × CellTree) → Bool
  | [] => Nat.beq cur0 end0 && Nat.beq cur1 end1
  | (nxt0, nxt1, tr) :: rest =>
    Nat.ble cur0 nxt0 && Nat.ble cur1 nxt1 &&
      checkCell j edges D T0 T1 cur0 cur1 nxt0 nxt1 tr &&
      checkStripChain j edges D T0 T1 nxt0 nxt1 end0 end1 rest

def checkTSegChain (j : Nat) (edges : List EdgeSummary)
    (curT : Nat) : List (Nat × List (Nat × Nat × CellTree)) → Bool
  | [] => Nat.beq curT 1000
  | (nxtT, strips) :: rest =>
    Nat.ble (curT + 1) nxtT &&
      checkStripChain j edges 1000 curT nxtT
        (knotNum j) (knotNum j) (knotNum (j + 1)) (knotNum (j + 1)) strips &&
      checkTSegChain j edges nxtT rest

end UL.Proof_clm_e1
