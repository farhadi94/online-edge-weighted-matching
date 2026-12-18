import UL.Proof.clm_e1.Checker
set_option autoImplicit false

namespace UL.Proof_clm_e1

noncomputable section

/-! Fast pure-`Nat` kernel-friendly witness checkers using direct `Nat.*` primitives and
`Bool.rec` (avoiding `cond`, `HAdd`/`HMul`/`HSub`, `Int` inside inner loops, and nested `intMin`). -/

def nmin (a b : Nat) : Nat :=
  Bool.rec b a (Nat.ble a b)

/-- Fast `Row21.get` using `Bool.rec` instead of `cond`. -/
def fget (r : Row21) (k : Nat) : Nat :=
  Bool.rec
    (Bool.rec
      (Bool.rec
        (Bool.rec r.v20 r.v19 (Nat.ble k 19))
        (Bool.rec (Bool.rec r.v18 r.v17 (Nat.ble k 17)) r.v16 (Nat.ble k 16))
        (Nat.ble k 18))
      (Bool.rec
        (Bool.rec r.v15 r.v14 (Nat.ble k 14))
        (Bool.rec (Bool.rec r.v13 r.v12 (Nat.ble k 12)) r.v11 (Nat.ble k 11))
        (Nat.ble k 13))
      (Nat.ble k 15))
    (Bool.rec
      (Bool.rec
        (Bool.rec r.v10 r.v9 (Nat.ble k 9))
        (Bool.rec (Bool.rec r.v8 r.v7 (Nat.ble k 7)) r.v6 (Nat.ble k 6))
        (Nat.ble k 8))
      (Bool.rec
        (Bool.rec (Bool.rec r.v5 r.v4 (Nat.ble k 4)) r.v3 (Nat.ble k 3))
        (Bool.rec (Bool.rec r.v2 r.v1 (Nat.ble k 1)) r.v0 (Nat.ble k 0))
        (Nat.ble k 2))
      (Nat.ble k 5))
    (Nat.ble k 10)

/-- Fast `(r.get k, r.get (k+1))` for `k < 20` in a single depth-5 `Bool.rec` tree,
directly computing `w0 * r.get k + w1 * r.get (k+1)`. -/
def fseg (r : Row21) (w0 w1 k : Nat) : Nat :=
  Bool.rec
    (Bool.rec
      (Bool.rec
        (Bool.rec
          (Nat.add (Nat.mul w0 r.v19) (Nat.mul w1 r.v20))
          (Nat.add (Nat.mul w0 r.v18) (Nat.mul w1 r.v19))
          (Nat.ble k 18))
        (Bool.rec
          (Bool.rec
            (Nat.add (Nat.mul w0 r.v17) (Nat.mul w1 r.v18))
            (Nat.add (Nat.mul w0 r.v16) (Nat.mul w1 r.v17))
            (Nat.ble k 16))
          (Nat.add (Nat.mul w0 r.v15) (Nat.mul w1 r.v16))
          (Nat.ble k 15))
        (Nat.ble k 17))
      (Bool.rec
        (Bool.rec
          (Nat.add (Nat.mul w0 r.v14) (Nat.mul w1 r.v15))
          (Nat.add (Nat.mul w0 r.v13) (Nat.mul w1 r.v14))
          (Nat.ble k 13))
        (Bool.rec
          (Bool.rec
            (Nat.add (Nat.mul w0 r.v12) (Nat.mul w1 r.v13))
            (Nat.add (Nat.mul w0 r.v11) (Nat.mul w1 r.v12))
            (Nat.ble k 11))
          (Nat.add (Nat.mul w0 r.v10) (Nat.mul w1 r.v11))
          (Nat.ble k 10))
        (Nat.ble k 12))
      (Nat.ble k 14))
    (Bool.rec
      (Bool.rec
        (Bool.rec
          (Nat.add (Nat.mul w0 r.v9) (Nat.mul w1 r.v10))
          (Nat.add (Nat.mul w0 r.v8) (Nat.mul w1 r.v9))
          (Nat.ble k 8))
        (Bool.rec
          (Bool.rec
            (Nat.add (Nat.mul w0 r.v7) (Nat.mul w1 r.v8))
            (Nat.add (Nat.mul w0 r.v6) (Nat.mul w1 r.v7))
            (Nat.ble k 6))
          (Nat.add (Nat.mul w0 r.v5) (Nat.mul w1 r.v6))
          (Nat.ble k 5))
        (Nat.ble k 7))
      (Bool.rec
        (Bool.rec
          (Nat.add (Nat.mul w0 r.v4) (Nat.mul w1 r.v5))
          (Nat.add (Nat.mul w0 r.v3) (Nat.mul w1 r.v4))
          (Nat.ble k 3))
        (Bool.rec
          (Bool.rec
            (Nat.add (Nat.mul w0 r.v2) (Nat.mul w1 r.v3))
            (Nat.add (Nat.mul w0 r.v1) (Nat.mul w1 r.v2))
            (Nat.ble k 1))
          (Nat.add (Nat.mul w0 r.v0) (Nat.mul w1 r.v1))
          (Nat.ble k 0))
        (Nat.ble k 2))
      (Nat.ble k 4))
    (Nat.ble k 9)

def fblend (r : Row21) (mass idx : Nat) : Nat :=
  Bool.rec
    (let q := Nat.div idx mass
     let rem := Nat.mod idx mass
     Bool.rec
       (fseg r (Nat.sub mass rem) rem q)
       (Nat.mul mass (fget r q))
       (Nat.beq rem 0))
    0
    (Nat.beq mass 0)

def fmixRow (w0 w1 wr : Nat) (a b : Row21) : Row21 :=
  ⟨Nat.div (Nat.add (Nat.mul w0 a.v0) (Nat.mul w1 b.v0)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v1) (Nat.mul w1 b.v1)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v2) (Nat.mul w1 b.v2)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v3) (Nat.mul w1 b.v3)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v4) (Nat.mul w1 b.v4)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v5) (Nat.mul w1 b.v5)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v6) (Nat.mul w1 b.v6)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v7) (Nat.mul w1 b.v7)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v8) (Nat.mul w1 b.v8)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v9) (Nat.mul w1 b.v9)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v10) (Nat.mul w1 b.v10)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v11) (Nat.mul w1 b.v11)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v12) (Nat.mul w1 b.v12)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v13) (Nat.mul w1 b.v13)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v14) (Nat.mul w1 b.v14)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v15) (Nat.mul w1 b.v15)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v16) (Nat.mul w1 b.v16)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v17) (Nat.mul w1 b.v17)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v18) (Nat.mul w1 b.v18)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v19) (Nat.mul w1 b.v19)) wr,
   Nat.div (Nat.add (Nat.mul w0 a.v20) (Nat.mul w1 b.v20)) wr⟩

def fmixPhase (w0 w1 wr : Nat) (a b : Phase8) : Phase8 :=
  ⟨Nat.div (Nat.add (Nat.mul w0 a.base) (Nat.mul w1 b.base)) wr,
   fmixRow w0 w1 wr a.r0 b.r0, fmixRow w0 w1 wr a.r1 b.r1,
   fmixRow w0 w1 wr a.r2 b.r2, fmixRow w0 w1 wr a.r3 b.r3,
   fmixRow w0 w1 wr a.r4 b.r4, fmixRow w0 w1 wr a.r5 b.r5,
   fmixRow w0 w1 wr a.r6 b.r6, fmixRow w0 w1 wr a.r7 b.r7⟩

def finterpPhase (j qn qd : Nat) : Phase8 :=
  let k0 := knotNum j
  let k1 := knotNum (Nat.add j 1)
  let wp := Nat.sub (Nat.mul 1000 qn) (Nat.mul k0 qd)
  let wr := Nat.mul (Nat.sub k1 k0) qd
  Bool.rec
    (Bool.rec
      (fmixPhase (Nat.sub wr wp) wp wr (getPhase j) (getPhase (Nat.add j 1)))
      (getPhase (Nat.add j 1))
      (Nat.beq wp wr))
    (getPhase j)
    (Nat.beq wp 0)

def finterpPost (jp qn qd : Nat) : Phase8 :=
  Bool.rec (finterpPhase jp qn qd) phase11 (Nat.beq jp 11)

def intPos : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0

def intNeg : Int → Nat
  | .ofNat _ => 0
  | .negSucc n => Nat.succ n

/-- Check `(alP - alN) + (bP - bN) * m ≤ rP - rN` using pure `Nat`. -/
def leSigned (alP alN bP bN m rP rN : Nat) : Bool :=
  Nat.ble
    (Nat.add rN (Nat.add alP (Nat.mul bP m)))
    (Nat.add rP (Nat.add alN (Nat.mul bN m)))

/-- Check `rP - rN < (alP - alN) + d + (bP - bN) * m` using pure `Nat`. -/
def ltSigned (alP alN d bP bN m rP rN : Nat) : Bool :=
  Nat.ble
    (Nat.add (Nat.add rP (Nat.add alN (Nat.mul bN m))) 1)
    (Nat.add rN (Nat.add (Nat.add alP d) (Nat.mul bP m)))

def all21 (f : Nat → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 &&
  f 7 && f 8 && f 9 && f 10 && f 11 && f 12 && f 13 &&
  f 14 && f 15 && f 16 && f 17 && f 18 && f 19 && f 20

/-! ### Fast Unmarked witness checker -/

structure UnmWit where
  al : Int
  b : Int
  ks : Nat

def fUnmIncP (r : Row21) (T X k : Nat) : Nat :=
  Nat.add
    (fblend r X (Nat.mul 20 (nmin k X)))
    (fblend r T (Nat.mul 20 (Nat.sub (Nat.add T k) 20)))

/-- Checks `al + b * k ≤ unmScoreZ r base m pos k` for all `k ≤ 20`, AND
`unmScoreZ r base m pos ks < al + b * ks + 1` for `ks ≤ 20`. -/
def fCheckUnmArc (r : Row21) (base m pos : Nat) (w : UnmWit) : Bool :=
  let alP := intPos w.al
  let alN := intNeg w.al
  let bP := intPos w.b
  let bN := intNeg w.b
  let ks := w.ks
  Nat.ble ks 20 &&
  Bool.rec
    (let c := Nat.sub 2000 (Nat.mul 49 m)
     let chkT := fun (T : Nat) =>
       let X := Nat.sub 20 T
       let d := Nat.mul 2000 T
       let aPd := Nat.mul alP d; let aNd := Nat.mul alN d
       let bPd := Nat.mul bP d; let bNd := Nat.mul bN d
       let c49T := Nat.mul 49 T
       let c20 := Nat.add (Nat.mul c49T 20) (Nat.mul c 20)
       let cbase := Nat.mul c49T base
       let step := fun (k rk : Nat) =>
         let rP := Nat.mul c20 rk
         let rN := Nat.add (Nat.mul cbase k) (Nat.mul c (fUnmIncP r T X k))
         leSigned aPd aNd bPd bNd k rP rN
       step 0 r.v0 && step 1 r.v1 && step 2 r.v2 && step 3 r.v3 && step 4 r.v4 &&
       step 5 r.v5 && step 6 r.v6 && step 7 r.v7 && step 8 r.v8 && step 9 r.v9 &&
       step 10 r.v10 && step 11 r.v11 && step 12 r.v12 && step 13 r.v13 && step 14 r.v14 &&
       step 15 r.v15 && step 16 r.v16 && step 17 r.v17 && step 18 r.v18 && step 19 r.v19 &&
       step 20 r.v20
     let tightT := fun (T : Nat) =>
       let X := Nat.sub 20 T
       let d := Nat.mul 2000 T
       let c49T := Nat.mul 49 T
       let rP := Nat.mul (Nat.add (Nat.mul c49T 20) (Nat.mul c 20)) (fget r ks)
       let rN := Nat.add (Nat.mul (Nat.mul c49T base) ks) (Nat.mul c (fUnmIncP r T X ks))
       ltSigned (Nat.mul alP d) (Nat.mul alN d) d (Nat.mul bP d) (Nat.mul bN d) ks rP rN
     Bool.rec
       (chkT m && chkT (Nat.add m 1) && (tightT m || tightT (Nat.add m 1)))
       (chkT 1 && tightT 1)
       (Nat.beq m 0))
    (let aPd := Nat.mul alP 2000; let aNd := Nat.mul alN 2000
     let bPd := Nat.mul bP 2000; let bNd := Nat.mul bN 2000
     let cbase := Nat.mul 49 base
     let step := fun (k rk : Nat) =>
       leSigned aPd aNd bPd bNd k (Nat.mul 980 rk) (Nat.mul cbase k)
     step 0 r.v0 && step 1 r.v1 && step 2 r.v2 && step 3 r.v3 && step 4 r.v4 &&
     step 5 r.v5 && step 6 r.v6 && step 7 r.v7 && step 8 r.v8 && step 9 r.v9 &&
     step 10 r.v10 && step 11 r.v11 && step 12 r.v12 && step 13 r.v13 && step 14 r.v14 &&
     step 15 r.v15 && step 16 r.v16 && step 17 r.v17 && step 18 r.v18 && step 19 r.v19 &&
     step 20 r.v20 &&
     ltSigned aPd aNd 2000 bPd bNd ks (Nat.mul 980 (fget r ks)) (Nat.mul cbase ks))
    (Nat.beq pos 0)

def fCheckUnmArcs (ph : Phase8) (m : Nat) :
    List (Nat × Nat × Nat) → List UnmWit → Bool
  | [], [] => true
  | (tag, pos, _) :: as, w :: ws =>
    fCheckUnmArc (ph.get tag) ph.base m pos w && fCheckUnmArcs ph m as ws
  | _, _ => false

def fFoldUnmArcs : List (Nat × Nat × Nat) → List UnmWit → Line3 → Line3
  | [], _, acc => acc
  | (_, _, wt) :: as, w :: ws, acc => fFoldUnmArcs as ws (addArc acc wt w.al w.b)
  | _, [], acc => acc

def fCheckUnmKnot (opp1 : Bool) (m j : Nat) (ws : List UnmWit) : Bool :=
  fCheckUnmArcs (getPhase j) m (cond opp1 arcs1 arcs0) ws

def fUnmKnotLine (opp1 : Bool) (ws : List UnmWit) : Line3 :=
  Line3.fromAcc (fFoldUnmArcs (cond opp1 arcs1 arcs0) ws ⟨0, 0, 0⟩)

def fCheckUnmSeg (opp1 : Bool) (m : Nat) (allWs : List (List UnmWit)) : Bool :=
  fCheckUnmKnot opp1 m 0 (allWs.getD 0 []) &&
  fCheckUnmKnot opp1 m 1 (allWs.getD 1 []) &&
  fCheckUnmKnot opp1 m 2 (allWs.getD 2 []) &&
  fCheckUnmKnot opp1 m 3 (allWs.getD 3 []) &&
  fCheckUnmKnot opp1 m 4 (allWs.getD 4 []) &&
  fCheckUnmKnot opp1 m 5 (allWs.getD 5 []) &&
  fCheckUnmKnot opp1 m 6 (allWs.getD 6 []) &&
  fCheckUnmKnot opp1 m 7 (allWs.getD 7 []) &&
  fCheckUnmKnot opp1 m 8 (allWs.getD 8 []) &&
  fCheckUnmKnot opp1 m 9 (allWs.getD 9 []) &&
  fCheckUnmKnot opp1 m 10 (allWs.getD 10 []) &&
  fCheckUnmKnot opp1 m 11 (allWs.getD 11 []) &&
  checkAllKnots (fun j => fUnmKnotLine opp1 (allWs.getD j []))

/-! ### Fast Marked witness checker -/

structure MkWit where
  al0 : Int
  al1 : Int
  al2 : Int
  al3 : Int
  b0 : Int
  b1 : Int
  b2 : Int
  b3 : Int
  k0 : Nat
  k1 : Nat
  k2 : Nat
  k3 : Nat

def fPostHi (g : Row21) (D T X pos m : Nat) : Nat :=
  Bool.rec
    (Nat.add (Nat.add (fblend g X (nmin (Nat.mul D m) (Nat.mul 20 X))) (Nat.mul T g.v20)) D)
    (Nat.add (fblend g D (Nat.add (Nat.mul D m) (Nat.mul T (Nat.sub 20 m)))) D)
    (Nat.beq pos 0)

def fGainP (D5e9 D T pos m : Nat) : Nat :=
  let rem := Nat.sub 20 m
  let zn := Bool.rec (nmin (Nat.mul T 20) (Nat.mul D rem)) (Nat.mul T rem) (Nat.beq pos 0)
  Nat.mul D5e9 zn

def fCheckMkArc (D T0 T1 X0 X1 s0 s1 al0 al1 c0 c1 DD D5e9 gvN0 gvN1 : Nat)
    (f0 f1 ft0 ft1 g0 g1 : Row21) (pos : Nat) (w : MkWit) : Bool :=
  let t0z := Nat.beq T0 0
  let a0P := Nat.mul (intPos w.al0) DD; let a0N := Nat.mul (intNeg w.al0) DD
  let a1P := Nat.mul (intPos w.al1) DD; let a1N := Nat.mul (intNeg w.al1) DD
  let a2P := Nat.mul (intPos w.al2) DD; let a2N := Nat.mul (intNeg w.al2) DD
  let a3P := Nat.mul (intPos w.al3) DD; let a3N := Nat.mul (intNeg w.al3) DD
  let b0P := Nat.mul (intPos w.b0) DD; let b0N := Nat.mul (intNeg w.b0) DD
  let b1P := Nat.mul (intPos w.b1) DD; let b1N := Nat.mul (intNeg w.b1) DD
  let b2P := Nat.mul (intPos w.b2) DD; let b2N := Nat.mul (intNeg w.b2) DD
  let b3P := Nat.mul (intPos w.b3) DD; let b3N := Nat.mul (intNeg w.b3) DD
  let gvN1' := Nat.add (Nat.mul 2 gvN0) gvN1
  let gvN2' := Nat.add gvN0 (Nat.mul 2 gvN1)
  let step := fun (m f0m f1m ft0m ft1m : Nat) =>
    let gP0 := fGainP D5e9 D T0 pos m
    let gP1 := fGainP D5e9 D T1 pos m
    let H00 := Nat.add (Nat.mul c0 f0m) (Nat.mul al0 ft0m)
    let H01 := Nat.add (Nat.mul c0 f1m) (Nat.mul al0 ft1m)
    let H10 := Nat.add (Nat.mul c1 f0m) (Nat.mul al1 ft0m)
    let H11 := Nat.add (Nat.mul c1 f1m) (Nat.mul al1 ft1m)
    let P00 := fPostHi g0 D T0 X0 pos m
    let P01 := fPostHi g1 D T0 X0 pos m
    let P10 := fPostHi g0 D T1 X1 pos m
    let P11 := fPostHi g1 D T1 X1 pos m
    let Pm := Nat.add P01 P10
    let ok0 := Bool.rec
      (leSigned a0P a0N b0P b0N m (Nat.add gP0 H00) (Nat.add gvN0 (Nat.mul s0 P00)))
      true t0z
    let ok1 := leSigned a1P a1N b1P b1N m
      (Nat.add (Nat.add (Nat.mul 2 gP0) gP1) (Nat.add (Nat.add H00 H01) H10))
      (Nat.add gvN1' (Nat.add (Nat.mul s0 Pm) (Nat.mul s1 P00)))
    let ok2 := leSigned a2P a2N b2P b2N m
      (Nat.add (Nat.add gP0 (Nat.mul 2 gP1)) (Nat.add (Nat.add H01 H10) H11))
      (Nat.add gvN2' (Nat.add (Nat.mul s0 P11) (Nat.mul s1 Pm)))
    let ok3 := leSigned a3P a3N b3P b3N m
      (Nat.add gP1 H11) (Nat.add gvN1 (Nat.mul s1 P11))
    ok0 && ok1 && ok2 && ok3
  let tight0 := Bool.rec
    (let m := w.k0
     Nat.ble m 20 &&
     ltSigned a0P a0N DD b0P b0N m
       (Nat.add (fGainP D5e9 D T0 pos m)
         (Nat.add (Nat.mul c0 (fget f0 m)) (Nat.mul al0 (fget ft0 m))))
       (Nat.add gvN0 (Nat.mul s0 (fPostHi g0 D T0 X0 pos m))))
    (intEq w.al0 0) t0z
  let tight1 :=
    let m := w.k1
    let H00 := Nat.add (Nat.mul c0 (fget f0 m)) (Nat.mul al0 (fget ft0 m))
    let H01 := Nat.add (Nat.mul c0 (fget f1 m)) (Nat.mul al0 (fget ft1 m))
    let H10 := Nat.add (Nat.mul c1 (fget f0 m)) (Nat.mul al1 (fget ft0 m))
    let Pm := Nat.add (fPostHi g1 D T0 X0 pos m) (fPostHi g0 D T1 X1 pos m)
    Nat.ble m 20 &&
    ltSigned a1P a1N DD b1P b1N m
      (Nat.add (Nat.add (Nat.mul 2 (fGainP D5e9 D T0 pos m)) (fGainP D5e9 D T1 pos m))
        (Nat.add (Nat.add H00 H01) H10))
      (Nat.add gvN1' (Nat.add (Nat.mul s0 Pm) (Nat.mul s1 (fPostHi g0 D T0 X0 pos m))))
  let tight2 :=
    let m := w.k2
    let H01 := Nat.add (Nat.mul c0 (fget f1 m)) (Nat.mul al0 (fget ft1 m))
    let H10 := Nat.add (Nat.mul c1 (fget f0 m)) (Nat.mul al1 (fget ft0 m))
    let H11 := Nat.add (Nat.mul c1 (fget f1 m)) (Nat.mul al1 (fget ft1 m))
    let Pm := Nat.add (fPostHi g1 D T0 X0 pos m) (fPostHi g0 D T1 X1 pos m)
    Nat.ble m 20 &&
    ltSigned a2P a2N DD b2P b2N m
      (Nat.add (Nat.add (fGainP D5e9 D T0 pos m) (Nat.mul 2 (fGainP D5e9 D T1 pos m)))
        (Nat.add (Nat.add H01 H10) H11))
      (Nat.add gvN2' (Nat.add (Nat.mul s0 (fPostHi g1 D T1 X1 pos m)) (Nat.mul s1 Pm)))
  let tight3 :=
    let m := w.k3
    Nat.ble m 20 &&
    ltSigned a3P a3N DD b3P b3N m
      (Nat.add (fGainP D5e9 D T1 pos m)
        (Nat.add (Nat.mul c1 (fget f1 m)) (Nat.mul al1 (fget ft1 m))))
      (Nat.add gvN1 (Nat.mul s1 (fPostHi g1 D T1 X1 pos m)))
  step 0 f0.v0 f1.v0 ft0.v0 ft1.v0 &&
  step 1 f0.v1 f1.v1 ft0.v1 ft1.v1 &&
  step 2 f0.v2 f1.v2 ft0.v2 ft1.v2 &&
  step 3 f0.v3 f1.v3 ft0.v3 ft1.v3 &&
  step 4 f0.v4 f1.v4 ft0.v4 ft1.v4 &&
  step 5 f0.v5 f1.v5 ft0.v5 ft1.v5 &&
  step 6 f0.v6 f1.v6 ft0.v6 ft1.v6 &&
  step 7 f0.v7 f1.v7 ft0.v7 ft1.v7 &&
  step 8 f0.v8 f1.v8 ft0.v8 ft1.v8 &&
  step 9 f0.v9 f1.v9 ft0.v9 ft1.v9 &&
  step 10 f0.v10 f1.v10 ft0.v10 ft1.v10 &&
  step 11 f0.v11 f1.v11 ft0.v11 ft1.v11 &&
  step 12 f0.v12 f1.v12 ft0.v12 ft1.v12 &&
  step 13 f0.v13 f1.v13 ft0.v13 ft1.v13 &&
  step 14 f0.v14 f1.v14 ft0.v14 ft1.v14 &&
  step 15 f0.v15 f1.v15 ft0.v15 ft1.v15 &&
  step 16 f0.v16 f1.v16 ft0.v16 ft1.v16 &&
  step 17 f0.v17 f1.v17 ft0.v17 ft1.v17 &&
  step 18 f0.v18 f1.v18 ft0.v18 ft1.v18 &&
  step 19 f0.v19 f1.v19 ft0.v19 ft1.v19 &&
  step 20 f0.v20 f1.v20 ft0.v20 ft1.v20 &&
  tight0 && tight1 && tight2 && tight3

def fCheckMkArcs (D T0 T1 X0 X1 s0 s1 al0 al1 c0 c1 DD D5e9 gvN0 gvN1 : Nat)
    (F0 F1 G0 G1 : Phase8) :
    List (Nat × Nat × Nat) → List MkWit → Bool
  | [], [] => true
  | (tag, pos, _) :: as, w :: ws =>
    let tp := Nat.add (Nat.mul 2 (Nat.div tag 2)) pos
    fCheckMkArc D T0 T1 X0 X1 s0 s1 al0 al1 c0 c1 DD D5e9 gvN0 gvN1
      (F0.get tag) (F1.get tag) (F0.get tp) (F1.get tp)
      (G0.get tag) (G1.get tag) pos w &&
    fCheckMkArcs D T0 T1 X0 X1 s0 s1 al0 al1 c0 c1 DD D5e9 gvN0 gvN1 F0 F1 G0 G1 as ws
  | _, _ => false

def fFoldMkArcs : List (Nat × Nat × Nat) → List MkWit → EdgeLines → EdgeLines
  | [], _, acc => acc
  | (_, _, wt) :: as, w :: ws, acc =>
    fFoldMkArcs as ws (addArc4 acc wt ⟨w.al0, w.al1, w.al2, w.al3⟩ ⟨w.b0, w.b1, w.b2, w.b3⟩)
  | _, [], acc => acc

def fCheckMkEdge (opp1 : Bool) (j : Nat) (s : EdgeSummary) (jp : Nat) (ws : List MkWit) : Bool :=
  let D := s.D; let T0 := s.T0; let T1 := s.T1; let q0 := s.q0; let q1 := s.q1
  let F0 := finterpPhase j q0 D
  let F1 := finterpPhase j q1 D
  let G0 := finterpPost jp (Nat.add q0 T0) D
  let G1 := finterpPost jp (Nat.add q1 T1) D
  let X0 := Nat.sub D T0; let X1 := Nat.sub D T1
  let s0 := Nat.sub (Nat.mul 100 D) (Nat.mul 49 T0)
  let s1 := Nat.sub (Nat.mul 100 D) (Nat.mul 49 T1)
  let DD := Nat.mul (Nat.mul 100 D) D
  let al0 := Bool.rec 0 (Nat.mul (Nat.mul 330 T0) X0) opp1
  let al1 := Bool.rec 0 (Nat.mul (Nat.mul 330 T1) X1) opp1
  let c0 := Nat.sub DD al0; let c1 := Nat.sub DD al1
  let D5e9 := Nat.mul 5000000000 D
  let gvN0 := Nat.mul (Nat.mul 29400000000 D) T0
  let gvN1 := Nat.mul (Nat.mul 29400000000 D) T1
  let den := cond opp1 3000000 20000
  let arcs := cond opp1 arcs1 arcs0
  let init := mkConstInit den D T0 T1 X0 X1 s0 s1 DD F0.base F1.base G0.base G1.base
  let res := EdgeLines.fromAcc (fFoldMkArcs arcs ws init)
  let res' := cond (Nat.beq T0 0) ⟨⟨0, 0, 0⟩, res.L1, res.L2, res.L3⟩ res
  Nat.ble 1 D &&
    Nat.ble T0 T1 &&
    Nat.ble T1 D &&
    inKnotSeg j q0 D &&
    inKnotSeg j q1 D &&
    inPostSeg jp (Nat.add q0 T0) D &&
    inPostSeg jp (Nat.add q1 T1) D &&
    Nat.beq (meanLo q0 D) s.l0 &&
    Nat.beq (meanHi q0 D) s.u0 &&
    Nat.beq (meanLo q1 D) s.l1 &&
    Nat.beq (meanHi q1 D) s.u1 &&
    EdgeLines.beq res' s.lines &&
    fCheckMkArcs D T0 T1 X0 X1 s0 s1 al0 al1 c0 c1 DD D5e9 gvN0 gvN1 F0 F1 G0 G1 arcs ws

def FEdgeChecked (opp1 : Bool) (j : Nat) (s : EdgeSummary) : Prop :=
  ∃ jp ws, fCheckMkEdge opp1 j s jp ws = true

def FAllEdgeChecked (opp1 : Bool) (j : Nat) : List EdgeSummary → Prop
  | [] => True
  | s :: ss => FEdgeChecked opp1 j s ∧ FAllEdgeChecked opp1 j ss

end

end UL.Proof_clm_e1
