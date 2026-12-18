import UL.Proof.clm_e2.Arcs
import UL.Proof.clm_e2.CostData

set_option autoImplicit false

/-! Mathlib-free 672-lane (`21 × 32`, 128 bits/lane) `Nat` SWAR certificate checker
for `clm_e2`. Uses only kernel-primitive `Nat` operations and `Bool` `cond`. -/

namespace UL.Proof_clm_e2

def swarW : Nat := 128
def swarB : Nat := Nat.shiftLeft 1 128
def swarH : Nat := Nat.shiftLeft 1 127
def swarBM1 : Nat := Nat.sub swarB 1
def swarB8 : Nat := Nat.shiftLeft 1 1024
def swarB32 : Nat := Nat.shiftLeft 1 4096
def swarB672 : Nat := Nat.mul (Nat.shiftLeft 1 43008) (Nat.shiftLeft 1 43008)
def swarM672All : Nat := Nat.sub swarB672 1

def swarSCALE : Nat := 268435456          -- 2^28
def swarCB : Nat := 2147483648            -- 2^31
def swarCOORD : Nat := 16777216           -- 2^24
def swarEXPK : Nat := 281474976710656     -- 2^48
def swarEXPN : Nat := 24
def swarDataUnit : Nat := 1000000000      -- 10^9
def swarMaxScale : Nat := Nat.shiftLeft 1 89

/-- `∑_{k < n} x * stride ^ k`. -/
def repNat (x stride : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.add x (Nat.mul (repNat x stride n) stride)

/-- `∑_{k < n} k * stride ^ k`. -/
def rampNat (stride : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.mul (Nat.add (rampNat stride n) (repNat 1 stride n)) stride

def ones8 : Nat := repNat 1 swarB 8
def rep4 : Nat := repNat 1 swarB8 4
def ones32 : Nat := repNat 1 swarB 32
def ones21 : Nat := repNat 1 swarB32 21
def ones672 : Nat := Nat.mul ones32 ones21
def mask672 : Nat := Nat.mul swarH ones672
def ramp21 : Nat := rampNat swarB32 21
def mask32Low : Nat := repNat 4294967295 swarB 32
def maskEven : Nat := Nat.mul (repNat swarBM1 (Nat.mul swarB swarB) 4) ones21

/-- Pack `f 0, ..., f (n - 1)` in base `stride`: `∑_{k < n} f k * stride ^ k`. -/
def packFn (stride : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.add (packFn stride f n) (Nat.mul (f n) (Nat.pow stride n))

/-- Horner-form packing `∑_{k < n} f k * stride ^ k` (avoids `Nat.pow` in kernel). -/
def packHorner (stride : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => packHorner stride f k (Nat.add (f k) (Nat.mul acc stride))

/-- Reversed arc-weight vector `∑_{a < 32} arcWeight two opp (31 - a) * B ^ a`. -/
def mkWRev (two : Bool) (opp : Fin 3) : Nat :=
  packHorner swarB (fun a => (arcWeightList two opp).getD (Nat.sub 31 a) 0) 32 0

def wRevF0 : Nat := mkWRev false 0
def wRevF1 : Nat := mkWRev false 1
def wRevT0 : Nat := mkWRev true 0
def wRevT1 : Nat := mkWRev true 1
def wRevT2 : Nat := mkWRev true 2

/-- Pack all 12 exposure knots' 8-tag slice at mesh point `j` with stride `B^672`. -/
def mkCostAllSlice (j : Nat) : Nat :=
  packHorner swarB672 (fun m => costSlice m j) 12 0

def costAllSlice0 : Nat := mkCostAllSlice 0
def costAllSlice1 : Nat := mkCostAllSlice 1
def costAllSlice2 : Nat := mkCostAllSlice 2
def costAllSlice3 : Nat := mkCostAllSlice 3
def costAllSlice4 : Nat := mkCostAllSlice 4
def costAllSlice5 : Nat := mkCostAllSlice 5
def costAllSlice6 : Nat := mkCostAllSlice 6
def costAllSlice7 : Nat := mkCostAllSlice 7
def costAllSlice8 : Nat := mkCostAllSlice 8
def costAllSlice9 : Nat := mkCostAllSlice 9
def costAllSlice10 : Nat := mkCostAllSlice 10
def costAllSlice11 : Nat := mkCostAllSlice 11
def costAllSlice12 : Nat := mkCostAllSlice 12
def costAllSlice13 : Nat := mkCostAllSlice 13
def costAllSlice14 : Nat := mkCostAllSlice 14
def costAllSlice15 : Nat := mkCostAllSlice 15
def costAllSlice16 : Nat := mkCostAllSlice 16
def costAllSlice17 : Nat := mkCostAllSlice 17
def costAllSlice18 : Nat := mkCostAllSlice 18
def costAllSlice19 : Nat := mkCostAllSlice 19
def costAllSlice20 : Nat := mkCostAllSlice 20

/-- Balanced dispatch to `costAllSlice0 .. costAllSlice20`. -/
def costAllSlice (j : Nat) : Nat :=
  cond (Nat.ble j 10)
    (cond (Nat.ble j 5)
      (cond (Nat.ble j 2)
        (cond (Nat.ble j 0) costAllSlice0 (cond (Nat.ble j 1) costAllSlice1 costAllSlice2))
        (cond (Nat.ble j 3) costAllSlice3 (cond (Nat.ble j 4) costAllSlice4 costAllSlice5)))
      (cond (Nat.ble j 7)
        (cond (Nat.ble j 6) costAllSlice6 costAllSlice7)
        (cond (Nat.ble j 8) costAllSlice8 (cond (Nat.ble j 9) costAllSlice9 costAllSlice10))))
    (cond (Nat.ble j 15)
      (cond (Nat.ble j 12)
        (cond (Nat.ble j 11) costAllSlice11 costAllSlice12)
        (cond (Nat.ble j 13) costAllSlice13 (cond (Nat.ble j 14) costAllSlice14 costAllSlice15)))
      (cond (Nat.ble j 17)
        (cond (Nat.ble j 16) costAllSlice16 costAllSlice17)
        (cond (Nat.ble j 18) costAllSlice18 (cond (Nat.ble j 19) costAllSlice19
          (cond (Nat.ble j 20) costAllSlice20 0)))))

/-- `pos = 0` column of knot `m`: `∑_{j < 21} costSlice m j * B^(32 * j)`. -/
def mkCostCol (m : Nat) : Nat :=
  packHorner swarB32 (fun j => costSlice m j) 21 0

def costCol0 : Nat := mkCostCol 0
def costCol1 : Nat := mkCostCol 1
def costCol2 : Nat := mkCostCol 2
def costCol3 : Nat := mkCostCol 3
def costCol4 : Nat := mkCostCol 4
def costCol5 : Nat := mkCostCol 5
def costCol6 : Nat := mkCostCol 6
def costCol7 : Nat := mkCostCol 7
def costCol8 : Nat := mkCostCol 8
def costCol9 : Nat := mkCostCol 9
def costCol10 : Nat := mkCostCol 10
def costCol11 : Nat := mkCostCol 11

def costFull0 : Nat := Nat.mul costCol0 rep4
def costFull1 : Nat := Nat.mul costCol1 rep4
def costFull2 : Nat := Nat.mul costCol2 rep4
def costFull3 : Nat := Nat.mul costCol3 rep4
def costFull4 : Nat := Nat.mul costCol4 rep4
def costFull5 : Nat := Nat.mul costCol5 rep4
def costFull6 : Nat := Nat.mul costCol6 rep4
def costFull7 : Nat := Nat.mul costCol7 rep4
def costFull8 : Nat := Nat.mul costCol8 rep4
def costFull9 : Nat := Nat.mul costCol9 rep4
def costFull10 : Nat := Nat.mul costCol10 rep4
def costFull11 : Nat := Nat.mul costCol11 rep4

def costEven0 : Nat := Nat.land costCol0 maskEven
def costEven1 : Nat := Nat.land costCol1 maskEven
def costEven2 : Nat := Nat.land costCol2 maskEven
def costEven3 : Nat := Nat.land costCol3 maskEven
def costEven4 : Nat := Nat.land costCol4 maskEven
def costEven5 : Nat := Nat.land costCol5 maskEven
def costEven6 : Nat := Nat.land costCol6 maskEven
def costEven7 : Nat := Nat.land costCol7 maskEven
def costEven8 : Nat := Nat.land costCol8 maskEven
def costEven9 : Nat := Nat.land costCol9 maskEven
def costEven10 : Nat := Nat.land costCol10 maskEven
def costEven11 : Nat := Nat.land costCol11 maskEven

def costOdd0 : Nat := Nat.land (Nat.shiftRight costCol0 128) maskEven
def costOdd1 : Nat := Nat.land (Nat.shiftRight costCol1 128) maskEven
def costOdd2 : Nat := Nat.land (Nat.shiftRight costCol2 128) maskEven
def costOdd3 : Nat := Nat.land (Nat.shiftRight costCol3 128) maskEven
def costOdd4 : Nat := Nat.land (Nat.shiftRight costCol4 128) maskEven
def costOdd5 : Nat := Nat.land (Nat.shiftRight costCol5 128) maskEven
def costOdd6 : Nat := Nat.land (Nat.shiftRight costCol6 128) maskEven
def costOdd7 : Nat := Nat.land (Nat.shiftRight costCol7 128) maskEven
def costOdd8 : Nat := Nat.land (Nat.shiftRight costCol8 128) maskEven
def costOdd9 : Nat := Nat.land (Nat.shiftRight costCol9 128) maskEven
def costOdd10 : Nat := Nat.land (Nat.shiftRight costCol10 128) maskEven
def costOdd11 : Nat := Nat.land (Nat.shiftRight costCol11 128) maskEven

def costFull (m : Nat) : Nat :=
  cond (Nat.ble m 5)
    (cond (Nat.ble m 2)
      (cond (Nat.ble m 0) costFull0 (cond (Nat.ble m 1) costFull1 costFull2))
      (cond (Nat.ble m 3) costFull3 (cond (Nat.ble m 4) costFull4 costFull5)))
    (cond (Nat.ble m 8)
      (cond (Nat.ble m 6) costFull6 (cond (Nat.ble m 7) costFull7 costFull8))
      (cond (Nat.ble m 9) costFull9 (cond (Nat.ble m 10) costFull10
        (cond (Nat.ble m 11) costFull11 0))))

def costEven (m : Nat) : Nat :=
  cond (Nat.ble m 5)
    (cond (Nat.ble m 2)
      (cond (Nat.ble m 0) costEven0 (cond (Nat.ble m 1) costEven1 costEven2))
      (cond (Nat.ble m 3) costEven3 (cond (Nat.ble m 4) costEven4 costEven5)))
    (cond (Nat.ble m 8)
      (cond (Nat.ble m 6) costEven6 (cond (Nat.ble m 7) costEven7 costEven8))
      (cond (Nat.ble m 9) costEven9 (cond (Nat.ble m 10) costEven10
        (cond (Nat.ble m 11) costEven11 0))))

def costOdd (m : Nat) : Nat :=
  cond (Nat.ble m 5)
    (cond (Nat.ble m 2)
      (cond (Nat.ble m 0) costOdd0 (cond (Nat.ble m 1) costOdd1 costOdd2))
      (cond (Nat.ble m 3) costOdd3 (cond (Nat.ble m 4) costOdd4 costOdd5)))
    (cond (Nat.ble m 8)
      (cond (Nat.ble m 6) costOdd6 (cond (Nat.ble m 7) costOdd7 costOdd8))
      (cond (Nat.ble m 9) costOdd9 (cond (Nat.ble m 10) costOdd10
        (cond (Nat.ble m 11) costOdd11 0))))

/-- Weighted blend of two adjacent 12-knot × 8-tag slices. -/
def blendAll (mass idx : Nat) : Nat :=
  cond (Nat.beq mass 0) 0
    (let k := Nat.div idx mass
     let r := Nat.mod idx mass
     cond (Nat.beq r 0) (Nat.mul mass (costAllSlice k))
       (Nat.add (Nat.mul (Nat.sub mass r) (costAllSlice k))
                (Nat.mul r (costAllSlice (Nat.add k 1)))))

/-- Posterior operator across all 12 knots and 8 tags for a single `(pos, j)`. -/
def postPosJ (mark : Bool) (D T x j : Nat) : Nat :=
  let rj := Nat.sub 20 j
  let tj := Nat.mul T j
  let xrj := Nat.mul x rj
  let g := cond (Nat.ble tj xrj) tj xrj
  let lf := Nat.add (Nat.mul x j) g
  let dmx := Nat.sub D x
  let rt := cond mark (Nat.add (Nat.mul dmx j) (Nat.mul T rj)) (Nat.sub (Nat.mul dmx j) g)
  Nat.add (blendAll x lf) (blendAll dmx rt)

/-- Posterior operator across all 12 knots and 32 arcs for a single mesh point `j`. -/
def postJ (two mark : Bool) (D T x0 x1 x2 x3 j : Nat) : Nat :=
  let p0 := postPosJ mark D T x0 j
  let p1 := postPosJ mark D T x1 j
  let p2 := cond two (postPosJ mark D T x2 j) p0
  let p3 := cond two (postPosJ mark D T x3 j) p0
  Nat.add (Nat.add p0 (Nat.shiftLeft p1 1024))
          (Nat.add (Nat.shiftLeft p2 2048) (Nat.shiftLeft p3 3072))

/-- Horner-shift accumulator for `∑_{j ≤ n} f j * 2^(4096 * j)`. -/
def pack21Shift (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => Nat.add acc (f 0)
  | j + 1, acc => pack21Shift f j (Nat.shiftLeft (Nat.add acc (f (j + 1))) 4096)

/-- Packed 12-knot × 672-lane posterior table at `t = T / D`. -/
def postAll (two mark : Bool) (D T x0 x1 x2 x3 : Nat) : Nat :=
  pack21Shift (postJ two mark D T x0 x1 x2 x3) 20 0

/-- Extract the 672-lane block for knot `m` from a 12-knot packed `Nat`. -/
def extractKnot (pa m : Nat) : Nat :=
  Nat.land (Nat.shiftRight pa (Nat.mul m 86016)) swarM672All

/-- Integer gain `20 * D * gainVal (T/D) (x/D) j` at mesh point `j`. -/
def gainNat (T x j : Nat) : Nat :=
  let rj := Nat.sub 20 j
  let tj := Nat.mul T j
  let xrj := Nat.mul x rj
  Nat.add (Nat.mul T rj) (cond (Nat.ble tj xrj) tj xrj)

/-- Packed 32-arc gain vector at mesh point `j`. -/
def gainJ (T x0 x1 x2 x3 j : Nat) : Nat :=
  let z0 := gainNat T x0 j
  let z1 := gainNat T x1 j
  let z2 := gainNat T x2 j
  let z3 := gainNat T x3 j
  Nat.mul ones8
    (Nat.add (Nat.add z0 (Nat.shiftLeft z1 1024))
             (Nat.add (Nat.shiftLeft z2 2048) (Nat.shiftLeft z3 3072)))

/-- Packed 672-lane gain vector `20 * D * gainVal` at `t = T / D`. -/
def gainVec (T x0 x1 x2 x3 : Nat) : Nat :=
  pack21Shift (gainJ T x0 x1 x2 x3) 20 0

/-- Tilt multiplier vectors `(tx, ty)` for `13200 * T * (x - (D - T) * e)`. -/
def mkTiltTx (T x0 x1 x2 x3 : Nat) : Nat :=
  Nat.mul (Nat.mul 13200 T)
    (Nat.add (Nat.add x0 (Nat.shiftLeft x1 1024))
             (Nat.add (Nat.shiftLeft x2 2048) (Nat.shiftLeft x3 3072)))

def mkTiltTy (D T x0 x1 x2 x3 : Nat) : Nat :=
  let w := Nat.sub D T
  Nat.shiftLeft
    (Nat.mul (Nat.mul 13200 T)
      (Nat.add (Nat.add (Nat.sub w x0) (Nat.shiftLeft (Nat.sub w x1) 1024))
               (Nat.add (Nat.shiftLeft (Nat.sub w x2) 2048)
                        (Nat.shiftLeft (Nat.sub w x3) 3072))))
    128

/-- Linear combination `w0 * x0 + w1 * x1`, skipping zero weights. -/
def mix2 (w0 w1 x0 x1 : Nat) : Nat :=
  cond (Nat.beq w1 0) (Nat.mul w0 x0)
    (cond (Nat.beq w0 0) (Nat.mul w1 x1)
      (Nat.add (Nat.mul w0 x0) (Nat.mul w1 x1)))

/-- Outward integer bounds `(l, u)` (in units of `1 / swarCOORD`) on `[20 * (1 - e^{-q}), 20 * min 1 q]`
for `q = qn / qd`. -/
def meanBounds (qn qd : Nat) : Nat × Nat :=
  let v := expHornerAux swarEXPK qn qd swarEXPN swarEXPK
  let c20 := Nat.mul 20 swarCOORD
  let l := Nat.div (Nat.mul c20 (Nat.sub v swarEXPK)) v
  let uRaw := Nat.div (Nat.add (Nat.mul c20 qn) (Nat.sub qd 1)) qd
  let u := cond (Nat.ble c20 uRaw) c20 uRaw
  (l, u)

/-- Unpack the 32-bit biased intercept `c'` and nonnegative slopes `bp, bn` from a 4096-bit `Nat`. -/
def unpackC (p : Nat) : Nat := Nat.land p mask32Low
def unpackBp (p : Nat) : Nat := Nat.land (Nat.shiftRight p 32) mask32Low
def unpackBn (p : Nat) : Nat := Nat.land (Nat.shiftRight p 64) mask32Low

/-- Exact 32-lane dot product `∑_{a < 32} v_a * w_a` using reversed weight vector `wr`. -/
def dot32 (v wr : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.mul v wr) 3968) swarBM1

/-- 672-lane SWAR check that `c_a + (bp_a - bn_a) * j ≤ SCALE * (yPos - yNeg) / scale`
for all `a < 32, j < 21`, where `c_a = c'_a - CB`. -/
def checkSwarLe (scale yPos yNeg p : Nat) : Bool :=
  let cp := unpackC p
  let bp := unpackBp p
  let bn := unpackBn p
  let lhs := Nat.add (Nat.mul scale (Nat.add (Nat.mul cp ones21) (Nat.mul bp ramp21)))
                     (Nat.mul swarSCALE yNeg)
  let rhs := Nat.add (Nat.mul scale (Nat.add (Nat.mul swarCB ones672) (Nat.mul bn ramp21)))
                     (Nat.mul swarSCALE yPos)
  Nat.beq (Nat.land (Nat.sub (Nat.add rhs mask672) lhs) mask672) mask672

def intNonneg : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

structure AffZ where
  A : Int
  Bl : Int
  Bu : Int

def mkAffZ (den wr : Nat) (c0 c1 : Int) (p : Nat) : AffZ :=
  let sc : Int := Int.ofNat (dot32 (unpackC p) wr) - Int.ofNat (Nat.mul den swarCB)
  let sbp : Int := Int.ofNat (dot32 (unpackBp p) wr)
  let sbn : Int := Int.ofNat (dot32 (unpackBn p) wr)
  let d : Int := Int.ofNat den
  let A : Int := sc + d * c0
  let BX : Int := sbp + d * c1
  let pos := intNonneg BX
  ⟨A, cond pos BX 0, cond pos 0 BX - sbn⟩

def evalAffZ (d : AffZ) (l u : Nat) : Int :=
  d.A * Int.ofNat swarCOORD + d.Bl * Int.ofNat l + d.Bu * Int.ofNat u

/-- Witness for one Bernstein coefficient on an edge: either shared across all opponents
or specified per opponent (`p2` is ignored when `two = false`). -/
inductive SupWit where
  | shared (p : Nat)
  | perOpp (p0 p1 p2 : Nat)

structure OppAff where
  o0 : AffZ
  o1 : AffZ
  o2 : AffZ

def checkSupWit (two : Bool) (scale yPos yNeg : Nat) (w : SupWit) : Bool :=
  match w with
  | .shared p => checkSwarLe scale yPos yNeg p
  | .perOpp p0 p1 p2 =>
    checkSwarLe scale yPos yNeg p0 &&
    checkSwarLe scale yPos yNeg p1 &&
    (cond two (checkSwarLe scale yPos yNeg p2) true)

def mkOppAff (two : Bool) (c0 c1 : Int) (w : SupWit) : OppAff :=
  let (p0, p1, p2) := match w with
    | .shared p => (p, p, p)
    | .perOpp a b c => (a, b, c)
  cond two
    ⟨mkAffZ 3000000 wRevT0 c0 c1 p0,
     mkAffZ 3000000 wRevT1 c0 c1 p1,
     mkAffZ 1200000000 wRevT2 c0 c1 p2⟩
    ⟨mkAffZ 20000 wRevF0 c0 c1 p0,
     mkAffZ 3000000 wRevF1 c0 c1 p1,
     ⟨0, 0, 0⟩⟩

/-- Check knot-interval interpolation witness `(m, w0, w1)` for `q = qn / (1000 * qMul)`
with common denominator `Ufac`. -/
def checkKnotWit (qMul Ufac qn m w0 w1 : Nat) : Bool :=
  let k0 := Nat.mul (knot1000 m) qMul
  let k1 := Nat.mul (knot1000 (Nat.add m 1)) qMul
  Nat.ble m 10 &&
  Nat.ble k0 qn &&
  Nat.ble qn k1 &&
  Nat.beq (Nat.add w0 w1) Ufac &&
  Nat.beq (Nat.mul w1 (Nat.sub k1 k0)) (Nat.mul Ufac (Nat.sub qn k0))

/-- Check post-exposure interpolation witness `(mp, wp0, wp1)` for `q + t = qt / (1000 * qMul)`. -/
def checkPostWit (qMul Ufac qt mp wp0 wp1 : Nat) : Bool :=
  cond (Nat.beq mp 11)
    (Nat.ble (Nat.mul 3500 qMul) qt && Nat.beq wp0 Ufac && Nat.beq wp1 0)
    (checkKnotWit qMul Ufac qt mp wp0 wp1)

def inKnotNat (qMul m qn : Nat) : Bool :=
  Nat.ble (Nat.mul (knot1000 m) qMul) qn &&
  Nat.ble qn (Nat.mul (knot1000 (Nat.add m 1)) qMul)

def inPostNat (qMul m qt : Nat) : Bool :=
  cond (Nat.beq m 11) (Nat.ble (Nat.mul 3500 qMul) qt) (inKnotNat qMul m qt)

/-- Precomputed per-endpoint data for a marked `t`-segment. -/
structure MarkedEnd where
  T : Nat
  b : Nat
  s : Nat
  pa : Nat
  zv : Nat
  tx : Nat
  ty : Nat

def mkMarkedEnd (two : Bool) (R D T : Nat) : MarkedEnd :=
  let mD := Nat.mul 33 (Nat.div D 50)
  let x0 := 0
  let x1 := Nat.sub D T
  let x2 := cond two mD 0
  let x3 := cond two (Nat.sub x1 mD) 0
  let Bd := Nat.mul 200 D
  let b := Nat.mul R T
  ⟨T, b, Nat.sub Bd b,
   postAll two true D T x0 x1 x2 x3,
   gainVec T x0 x1 x2 x3,
   mkTiltTx T x0 x1 x2 x3,
   mkTiltTy D T x0 x1 x2 x3⟩

/-- Certificate for one marked exposure edge `(qn0, qn1)` (over `1000 * qMul`). -/
structure MarkedEdge where
  qn0 : Nat
  qn1 : Nat
  Ufac : Nat
  mq0 : Nat
  wq00 : Nat
  wq01 : Nat
  mq1 : Nat
  wq10 : Nat
  wq11 : Nat
  mp0 : Nat
  wp00 : Nat
  wp01 : Nat
  mp1 : Nat
  wp10 : Nat
  wp11 : Nat
  w0 : SupWit
  w1 : SupWit
  w2 : SupWit
  w3 : SupWit

structure MarkedEdgeOut where
  qn0 : Nat
  qn1 : Nat
  l0 : Nat
  u0 : Nat
  l1 : Nat
  u1 : Nat
  d0 : OppAff
  d1 : OppAff
  d2 : OppAff
  d3 : OppAff

def addPair (x y : Nat × Nat) : Nat × Nat :=
  (Nat.add x.1 y.1, Nat.add x.2 y.2)

/-- One `(i, a, c)` signed 672-lane contribution `(pos, neg)` to `scale * markedYTriple`. -/
def mkTripleY (D U Bd : Nat)
    (bi zv_i fi gi : Nat)
    (fa ga pg_ia tp_ia tn_ia : Nat)
    (sc : Nat) : Nat × Nat :=
  let s20 := Nat.mul 20 sc
  let s20D := Nat.mul s20 D
  let pos :=
    Nat.add
      (Nat.add (Nat.mul (Nat.mul U Bd) zv_i)
               (Nat.mul (Nat.mul (Nat.mul 20 D) bi) fa))
      (Nat.add (Nat.mul s20D (Nat.add fi ga)) tp_ia)
  let neg :=
    Nat.add
      (Nat.add (Nat.mul (Nat.mul (Nat.mul 12 U) (Nat.mul D bi)) ones672)
               (Nat.mul s20D gi))
      (Nat.add (Nat.mul s20 pg_ia) tn_ia)
  (pos, neg)

/-- One `(i, a, c)` integer contribution `(raw0, raw1)` to `scale * markedCTriple` at `X = 0, 1`. -/
def mkTripleC (D Ti bi ai api aa apa sc : Nat) : Int × Int :=
  let r0 : Int := Int.ofNat (Nat.mul (Nat.mul sc Ti) (Nat.mul apa 20))
  let r1 : Int :=
    (Int.ofNat sc * (Int.ofNat api - Int.ofNat ai) - Int.ofNat bi * Int.ofNat aa) *
      Int.ofNat (Nat.mul 20 D)
  (r0, r1)

def addIntPair (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)

def mkC01 (scale : Nat) (rc : Int × Int) : Int × Int :=
  let scZ : Int := Int.ofNat scale
  let SZ : Int := Int.ofNat swarSCALE
  let c0 : Int := (SZ * rc.1) / scZ
  let cN : Int := (SZ * rc.2) / scZ
  (c0, (cN - c0) / 20)

/-- Verify a marked edge and return `(ok, out)`. -/
def evalMarkedEdge (two : Bool) (D qMul tq0 tq1 : Nat) (e0 e1 : MarkedEnd)
    (ed : MarkedEdge) : Bool × MarkedEdgeOut :=
  let Ufac := ed.Ufac
  let U := Nat.mul Ufac swarDataUnit
  let Bd := Nat.mul 200 D
  let scale := Nat.mul (Nat.mul 20 D) (Nat.mul U Bd)
  let qd := Nat.mul 1000 qMul
  let okW :=
    Nat.ble 1 Ufac &&
    Nat.ble scale swarMaxScale &&
    checkKnotWit qMul Ufac ed.qn0 ed.mq0 ed.wq00 ed.wq01 &&
    checkKnotWit qMul Ufac ed.qn1 ed.mq1 ed.wq10 ed.wq11 &&
    checkPostWit qMul Ufac (Nat.add ed.qn0 tq0) ed.mp0 ed.wp00 ed.wp01 &&
    checkPostWit qMul Ufac (Nat.add ed.qn1 tq1) ed.mp1 ed.wp10 ed.wp11
  let f0 := mix2 ed.wq00 ed.wq01 (costFull ed.mq0) (costFull (Nat.add ed.mq0 1))
  let f1 := mix2 ed.wq10 ed.wq11 (costFull ed.mq1) (costFull (Nat.add ed.mq1 1))
  let g0 := mix2 ed.wp00 ed.wp01 (costFull ed.mp0) (costFull (Nat.add ed.mp0 1))
  let g1 := mix2 ed.wp10 ed.wp11 (costFull ed.mp1) (costFull (Nat.add ed.mp1 1))
  let ev0 := mix2 ed.wq00 ed.wq01 (costEven ed.mq0) (costEven (Nat.add ed.mq0 1))
  let od0 := mix2 ed.wq00 ed.wq01 (costOdd ed.mq0) (costOdd (Nat.add ed.mq0 1))
  let ev1 := mix2 ed.wq10 ed.wq11 (costEven ed.mq1) (costEven (Nat.add ed.mq1 1))
  let od1 := mix2 ed.wq10 ed.wq11 (costOdd ed.mq1) (costOdd (Nat.add ed.mq1 1))
  let a0 := mix2 ed.wq00 ed.wq01 (baseNum ed.mq0) (baseNum (Nat.add ed.mq0 1))
  let a1 := mix2 ed.wq10 ed.wq11 (baseNum ed.mq1) (baseNum (Nat.add ed.mq1 1))
  let ap0 := mix2 ed.wp00 ed.wp01 (baseNum ed.mp0) (baseNum (Nat.add ed.mp0 1))
  let ap1 := mix2 ed.wp10 ed.wp11 (baseNum ed.mp1) (baseNum (Nat.add ed.mp1 1))
  let pg00 := mix2 ed.wp00 ed.wp01 (extractKnot e0.pa ed.mp0) (extractKnot e0.pa (Nat.add ed.mp0 1))
  let pg01 := mix2 ed.wp10 ed.wp11 (extractKnot e0.pa ed.mp1) (extractKnot e0.pa (Nat.add ed.mp1 1))
  let pg10 := mix2 ed.wp00 ed.wp01 (extractKnot e1.pa ed.mp0) (extractKnot e1.pa (Nat.add ed.mp0 1))
  let pg11 := mix2 ed.wp10 ed.wp11 (extractKnot e1.pa ed.mp1) (extractKnot e1.pa (Nat.add ed.mp1 1))
  let tp00 := Nat.add (Nat.mul od0 e0.tx) (Nat.mul ev0 e0.ty)
  let tn00 := Nat.add (Nat.mul ev0 e0.tx) (Nat.mul od0 e0.ty)
  let tp01 := Nat.add (Nat.mul od1 e0.tx) (Nat.mul ev1 e0.ty)
  let tn01 := Nat.add (Nat.mul ev1 e0.tx) (Nat.mul od1 e0.ty)
  let tp10 := Nat.add (Nat.mul od0 e1.tx) (Nat.mul ev0 e1.ty)
  let tn10 := Nat.add (Nat.mul ev0 e1.tx) (Nat.mul od0 e1.ty)
  let tp11 := Nat.add (Nat.mul od1 e1.tx) (Nat.mul ev1 e1.ty)
  let tn11 := Nat.add (Nat.mul ev1 e1.tx) (Nat.mul od1 e1.ty)
  let y0 := mkTripleY D U Bd e0.b e0.zv f0 g0 f0 g0 pg00 tp00 tn00 e0.s
  let y1 := addPair (mkTripleY D U Bd e0.b e0.zv f0 g0 f0 g0 pg00 tp00 tn00 e1.s)
              (addPair (mkTripleY D U Bd e0.b e0.zv f0 g0 f1 g1 pg01 tp01 tn01 e0.s)
                       (mkTripleY D U Bd e1.b e1.zv f1 g1 f0 g0 pg10 tp10 tn10 e0.s))
  let y2 := addPair (mkTripleY D U Bd e0.b e0.zv f0 g0 f1 g1 pg01 tp01 tn01 e1.s)
              (addPair (mkTripleY D U Bd e1.b e1.zv f1 g1 f0 g0 pg10 tp10 tn10 e1.s)
                       (mkTripleY D U Bd e1.b e1.zv f1 g1 f1 g1 pg11 tp11 tn11 e0.s))
  let y3 := mkTripleY D U Bd e1.b e1.zv f1 g1 f1 g1 pg11 tp11 tn11 e1.s
  let okY :=
    checkSupWit two scale y0.1 y0.2 ed.w0 &&
    checkSupWit two scale y1.1 y1.2 ed.w1 &&
    checkSupWit two scale y2.1 y2.2 ed.w2 &&
    checkSupWit two scale y3.1 y3.2 ed.w3
  let c0 := mkC01 scale (mkTripleC D e0.T e0.b a0 ap0 a0 ap0 e0.s)
  let c1 := mkC01 scale (addIntPair (mkTripleC D e0.T e0.b a0 ap0 a0 ap0 e1.s)
              (addIntPair (mkTripleC D e0.T e0.b a0 ap0 a1 ap1 e0.s)
                          (mkTripleC D e1.T e1.b a1 ap1 a0 ap0 e0.s)))
  let c2 := mkC01 scale (addIntPair (mkTripleC D e0.T e0.b a0 ap0 a1 ap1 e1.s)
              (addIntPair (mkTripleC D e1.T e1.b a1 ap1 a0 ap0 e1.s)
                          (mkTripleC D e1.T e1.b a1 ap1 a1 ap1 e0.s)))
  let c3 := mkC01 scale (mkTripleC D e1.T e1.b a1 ap1 a1 ap1 e1.s)
  let lu0 := meanBounds ed.qn0 qd
  let lu1 := meanBounds ed.qn1 qd
  (okW && okY,
   ⟨ed.qn0, ed.qn1, lu0.1, lu0.2, lu1.1, lu1.2,
    mkOppAff two c0.1 c0.2 ed.w0,
    mkOppAff two c1.1 c1.2 ed.w1,
    mkOppAff two c2.1 c2.2 ed.w2,
    mkOppAff two c3.1 c3.2 ed.w3⟩)

/-- Check the 5 Bernstein coefficients along `λ` for a single `ξ`-index (`j' = 0` or `2`). -/
def checkBern5 (d0 d1 d2 d3 : AffZ) (l0 u0 l1 u1 : Nat) : Bool :=
  intNonneg (evalAffZ d0 l0 u0) &&
  intNonneg (evalAffZ d0 l1 u1 + evalAffZ d1 l0 u0) &&
  intNonneg (evalAffZ d1 l1 u1 + evalAffZ d2 l0 u0) &&
  intNonneg (evalAffZ d2 l1 u1 + evalAffZ d3 l0 u0) &&
  intNonneg (evalAffZ d3 l1 u1)

/-- Check the 5 crossed Bernstein coefficients along `λ` for `j' = 1`. -/
def checkBern5Cross (a0 a1 a2 a3 b0 b1 b2 b3 : AffZ)
    (la0 ua0 la1 ua1 lb0 ub0 lb1 ub1 : Nat) : Bool :=
  intNonneg (evalAffZ a0 lb0 ub0 + evalAffZ b0 la0 ua0) &&
  intNonneg (evalAffZ a0 lb1 ub1 + evalAffZ a1 lb0 ub0 +
             evalAffZ b0 la1 ua1 + evalAffZ b1 la0 ua0) &&
  intNonneg (evalAffZ a1 lb1 ub1 + evalAffZ a2 lb0 ub0 +
             evalAffZ b1 la1 ua1 + evalAffZ b2 la0 ua0) &&
  intNonneg (evalAffZ a2 lb1 ub1 + evalAffZ a3 lb0 ub0 +
             evalAffZ b2 la1 ua1 + evalAffZ b3 la0 ua0) &&
  intNonneg (evalAffZ a3 lb1 ub1 + evalAffZ b3 la1 ua1)

def checkMarkedCellOpp (L R : MarkedEdgeOut) (sel : OppAff → AffZ) : Bool :=
  let a0 := sel L.d0; let a1 := sel L.d1; let a2 := sel L.d2; let a3 := sel L.d3
  let b0 := sel R.d0; let b1 := sel R.d1; let b2 := sel R.d2; let b3 := sel R.d3
  checkBern5 a0 a1 a2 a3 L.l0 L.u0 L.l1 L.u1 &&
  checkBern5Cross a0 a1 a2 a3 b0 b1 b2 b3 L.l0 L.u0 L.l1 L.u1 R.l0 R.u0 R.l1 R.u1 &&
  checkBern5 b0 b1 b2 b3 R.l0 R.u0 R.l1 R.u1

def checkMarkedCell (two : Bool) (qMul tq0 tq1 m0 m1 : Nat)
    (L R : MarkedEdgeOut) : Bool :=
  Nat.ble L.qn0 R.qn0 &&
  Nat.ble L.qn1 R.qn1 &&
  Nat.ble m0 10 &&
  inKnotNat qMul m0 L.qn0 && inKnotNat qMul m0 L.qn1 &&
  inKnotNat qMul m0 R.qn0 && inKnotNat qMul m0 R.qn1 &&
  Nat.ble m1 11 &&
  inPostNat qMul m1 (Nat.add L.qn0 tq0) && inPostNat qMul m1 (Nat.add L.qn1 tq1) &&
  inPostNat qMul m1 (Nat.add R.qn0 tq0) && inPostNat qMul m1 (Nat.add R.qn1 tq1) &&
  checkMarkedCellOpp L R OppAff.o0 &&
  checkMarkedCellOpp L R OppAff.o1 &&
  (cond two (checkMarkedCellOpp L R OppAff.o2) true)

/-- Step of a marked edge chain: `(m0, m1, nextEdge)`. -/
structure MarkedStep where
  m0 : Nat
  m1 : Nat
  edge : MarkedEdge

def checkMarkedChain (two : Bool) (D qMul tq0 tq1 : Nat) (e0 e1 : MarkedEnd)
    (prev : MarkedEdgeOut) : List MarkedStep → Bool
  | [] =>
    Nat.beq prev.qn0 (Nat.mul 3500 qMul) && Nat.beq prev.qn1 (Nat.mul 3500 qMul)
  | st :: rest =>
    let res := evalMarkedEdge two D qMul tq0 tq1 e0 e1 st.edge
    res.1 &&
    checkMarkedCell two qMul tq0 tq1 st.m0 st.m1 prev res.2 &&
    checkMarkedChain two D qMul tq0 tq1 e0 e1 res.2 rest

structure MarkedSeg where
  D : Nat
  T0 : Nat
  T1 : Nat
  qMul : Nat
  first : MarkedEdge
  steps : List MarkedStep

def checkMarkedSeg (two : Bool) (R : Nat) (seg : MarkedSeg) : Bool :=
  let D := seg.D; let T0 := seg.T0; let T1 := seg.T1; let qMul := seg.qMul
  let qd := Nat.mul 1000 qMul
  let tMax := cond two (Nat.mul 17 (Nat.div D 50)) D
  let okHdr :=
    Nat.ble 1 D &&
    Nat.beq (Nat.mod D 50) 0 &&
    Nat.ble 1 qMul &&
    Nat.beq (Nat.mod qd D) 0 &&
    Nat.ble T0 T1 &&
    Nat.ble T1 tMax &&
    Nat.ble R 200 &&
    Nat.ble (Nat.mul R T1) (Nat.mul 200 D)
  let qf := Nat.div qd D
  let tq0 := Nat.mul T0 qf
  let tq1 := Nat.mul T1 qf
  let e0 := mkMarkedEnd two R D T0
  let e1 := mkMarkedEnd two R D T1
  let r0 := evalMarkedEdge two D qMul tq0 tq1 e0 e1 seg.first
  okHdr &&
  Nat.beq r0.2.qn0 0 && Nat.beq r0.2.qn1 0 &&
  r0.1 &&
  checkMarkedChain two D qMul tq0 tq1 e0 e1 r0.2 seg.steps

/-! ### Unmarked checker -/

def checkGainPos (T0 T1 x0 x1 : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let rj := Nat.sub 20 j
    let a0 := Nat.mul T0 j; let b0 := Nat.mul x0 rj
    let a1 := Nat.mul T1 j; let b1 := Nat.mul x1 rj
    ((Nat.ble a0 b0 && Nat.ble a1 b1) || (Nat.ble b0 a0 && Nat.ble b1 a1)) &&
      checkGainPos T0 T1 x0 x1 j

structure UnmEdge where
  qn : Nat
  Ufac : Nat
  mq : Nat
  wq0 : Nat
  wq1 : Nat
  w0 : SupWit
  w1 : SupWit

structure UnmEdgeOut where
  qn : Nat
  l : Nat
  u : Nat
  d0 : OppAff
  d1 : OppAff

def evalUnmEdge (two : Bool) (D qMul b0 b1 s0 pa0 pa1 : Nat)
    (ed : UnmEdge) : Bool × UnmEdgeOut :=
  let Ufac := ed.Ufac
  let U := Nat.mul Ufac swarDataUnit
  let Bd := Nat.mul 200 D
  let scale := Nat.mul D (Nat.mul U Bd)
  let qd := Nat.mul 1000 qMul
  let okW :=
    Nat.ble 1 Ufac &&
    Nat.ble scale swarMaxScale &&
    checkKnotWit qMul Ufac ed.qn ed.mq ed.wq0 ed.wq1
  let f := mix2 ed.wq0 ed.wq1 (costFull ed.mq) (costFull (Nat.add ed.mq 1))
  let aq := mix2 ed.wq0 ed.wq1 (baseNum ed.mq) (baseNum (Nat.add ed.mq 1))
  let pg0 := mix2 ed.wq0 ed.wq1 (extractKnot pa0 ed.mq) (extractKnot pa0 (Nat.add ed.mq 1))
  let pg1 := mix2 ed.wq0 ed.wq1 (extractKnot pa1 ed.mq) (extractKnot pa1 (Nat.add ed.mq 1))
  let y0p := Nat.mul (Nat.mul (Nat.add b0 s0) D) f
  let y0n := Nat.mul s0 pg0
  let y1p := Nat.mul (Nat.mul (Nat.add b1 s0) D) f
  let y1n := Nat.mul s0 pg1
  let okY :=
    checkSupWit two scale y0p y0n ed.w0 &&
    checkSupWit two scale y1p y1n ed.w1
  let den20 : Int := Int.ofNat (Nat.mul 20 scale)
  let SZ : Int := Int.ofNat swarSCALE
  let c1_0 : Int := (-(SZ * Int.ofNat (Nat.mul (Nat.mul b0 D) aq))) / den20
  let c1_1 : Int := (-(SZ * Int.ofNat (Nat.mul (Nat.mul b1 D) aq))) / den20
  let lu := meanBounds ed.qn qd
  (okW && okY,
   ⟨ed.qn, lu.1, lu.2,
    mkOppAff two 0 c1_0 ed.w0,
    mkOppAff two 0 c1_1 ed.w1⟩)

def checkUnmCellOpp (L R : UnmEdgeOut) (sel : OppAff → AffZ) : Bool :=
  let a0 := sel L.d0; let a1 := sel L.d1
  let b0 := sel R.d0; let b1 := sel R.d1
  intNonneg (evalAffZ a0 L.l L.u) &&
  intNonneg (evalAffZ a0 R.l R.u + evalAffZ b0 L.l L.u) &&
  intNonneg (evalAffZ b0 R.l R.u) &&
  intNonneg (evalAffZ a1 L.l L.u) &&
  intNonneg (evalAffZ a1 R.l R.u + evalAffZ b1 L.l L.u) &&
  intNonneg (evalAffZ b1 R.l R.u)

def checkUnmCell (two : Bool) (qMul m0 : Nat) (L R : UnmEdgeOut) : Bool :=
  Nat.ble L.qn R.qn &&
  Nat.ble m0 10 &&
  inKnotNat qMul m0 L.qn &&
  inKnotNat qMul m0 R.qn &&
  checkUnmCellOpp L R OppAff.o0 &&
  checkUnmCellOpp L R OppAff.o1 &&
  (cond two (checkUnmCellOpp L R OppAff.o2) true)

structure UnmStep where
  m0 : Nat
  edge : UnmEdge

def checkUnmChain (two : Bool) (D qMul b0 b1 s0 pa0 pa1 : Nat)
    (prev : UnmEdgeOut) : List UnmStep → Bool
  | [] => Nat.beq prev.qn (Nat.mul 3500 qMul)
  | st :: rest =>
    let res := evalUnmEdge two D qMul b0 b1 s0 pa0 pa1 st.edge
    res.1 &&
    checkUnmCell two qMul st.m0 prev res.2 &&
    checkUnmChain two D qMul b0 b1 s0 pa0 pa1 res.2 rest

structure UnmSeg where
  D : Nat
  T0 : Nat
  T1 : Nat
  qMul : Nat
  first : UnmEdge
  steps : List UnmStep

def checkUnmSeg (two : Bool) (R : Nat) (seg : UnmSeg) : Bool :=
  let D := seg.D; let T0 := seg.T0; let T1 := seg.T1; let qMul := seg.qMul
  let mD := Nat.mul 33 (Nat.div D 50)
  let tMax := cond two (Nat.mul 17 (Nat.div D 50)) D
  let x00 := 0; let x01 := Nat.sub D T0
  let x02 := cond two mD 0; let x03 := cond two (Nat.sub x01 mD) 0
  let x10 := 0; let x11 := Nat.sub D T1
  let x12 := cond two mD 0; let x13 := cond two (Nat.sub x11 mD) 0
  let okHdr :=
    Nat.ble 1 D &&
    Nat.beq (Nat.mod D 50) 0 &&
    Nat.ble 1 qMul &&
    Nat.ble T0 T1 &&
    Nat.ble T1 tMax &&
    Nat.ble R 200 &&
    Nat.ble (Nat.mul R T1) (Nat.mul 200 D) &&
    checkGainPos T0 T1 x00 x10 21 &&
    checkGainPos T0 T1 x01 x11 21 &&
    checkGainPos T0 T1 x02 x12 21 &&
    checkGainPos T0 T1 x03 x13 21
  let Bd := Nat.mul 200 D
  let b0 := Nat.mul R T0
  let b1 := Nat.mul R T1
  let s0 := Nat.sub Bd b0
  let pa0 := postAll two false D T0 x00 x01 x02 x03
  let pa1 := postAll two false D T1 x10 x11 x12 x13
  let r0 := evalUnmEdge two D qMul b0 b1 s0 pa0 pa1 seg.first
  okHdr &&
  Nat.beq r0.2.qn 0 &&
  r0.1 &&
  checkUnmChain two D qMul b0 b1 s0 pa0 pa1 r0.2 seg.steps

end UL.Proof_clm_e2
