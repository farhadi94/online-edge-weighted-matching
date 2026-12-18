import UL.Proof.clm_e3.TableData
set_option autoImplicit false

/-! Pure-`Nat` 128-bit-lane SWAR certificate checker for `clm_e3` (Appendix B.2).
Imports only `TableData` (no Mathlib) for fast kernel reduction via `Eq.refl true`. -/

namespace UL.Proof_clm_e3

def lane (x r : Nat) : Nat :=
  Nat.land (Nat.shiftRight x (Nat.mul (nat_lit 128) r)) LANE_MASK

def slice8 (x m : Nat) : Nat :=
  Nat.land (Nat.shiftRight x (Nat.mul (nat_lit 1024) m)) MASK8

def getF (j : Nat) : Nat :=
  Nat.land (Nat.shiftRight FALL (Nat.mul (nat_lit 14336) j)) MASK112

def swarLe112 (lhs rhs : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.add rhs GUARD112) lhs) GUARD112) GUARD112

def swarLe8 (lhs rhs : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.add rhs GUARD8) lhs) GUARD8) GUARD8

def splitSigned112 (bs : Nat) : Nat × Nat :=
  let sb := Nat.land bs OFF112
  let lo := Nat.land bs MASK37_112
  let bit := Nat.shiftRight sb (nat_lit 37)
  let pm := Nat.mul bit (nat_lit 137438953471)
  let nm := Nat.sub MASK38_112 (Nat.mul bit (nat_lit 274877906943))
  (Nat.land lo pm, Nat.land (Nat.sub OFF112 lo) nm)

def blendW (mass idx : Nat) : Nat :=
  cond (Nat.beq mass (nat_lit 0)) (nat_lit 0)
    (let i := Nat.div idx mass
     let rem := Nat.mod idx mass
     Nat.add (Nat.mul (Nat.sub mass rem) (getF i))
             (Nat.mul rem (getF (Nat.add i (nat_lit 1)))))

def checkOne (D T X denom rk bkrkd ap bs j : Nat) : Bool :=
  let g1 := Nat.mul T j
  let g2 := Nat.mul X (Nat.sub (nat_lit 20) j)
  let g := cond (Nat.ble g1 g2) g1 g2
  let p := Nat.add (Nat.mul X j) g
  let q := Nat.sub (Nat.mul (Nat.sub D X) j) g
  let b1 := blendW X p
  let b2 := blendW (Nat.sub D X) q
  let lhs := Nat.add (Nat.mul (Nat.add ap (Nat.mul j bs)) denom) (Nat.mul rk (Nat.add b1 b2))
  let rhs := Nat.add (Nat.mul (Nat.mul (Nat.add (nat_lit 1) j) denom) OFF112)
                     (Nat.mul bkrkd (getF j))
  swarLe112 lhs rhs

def check21 (D T X denom rk bkrkd ap bs : Nat) : Bool :=
  checkOne D T X denom rk bkrkd ap bs (nat_lit 0) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 1) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 2) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 3) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 4) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 5) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 6) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 7) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 8) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 9) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 10) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 11) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 12) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 13) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 14) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 15) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 16) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 17) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 18) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 19) &&
  checkOne D T X denom rk bkrkd ap bs (nat_lit 20)

def checkEnd (D T X kNum rNum ap bs : Nat) : Bool :=
  Nat.blt (nat_lit 0) T &&
  Nat.ble (Nat.add T X) D &&
  Nat.blt D (nat_lit 16777216) &&
  let denom := Nat.mul (nat_lit 4000000000) T
  let rk := Nat.mul (nat_lit 1000) rNum
  let bkrkd := Nat.add (Nat.mul (Nat.mul kNum (nat_lit 1000000)) T) (Nat.mul rk D)
  check21 D T X denom rk bkrkd ap bs

structure PathCert where
  isW : Bool
  cn : Nat
  cd : Nat
  d0 : Nat
  t0s : Nat
  x0s : Nat
  d1 : Nat
  t1s : Nat
  x1s : Nat
  zL : Nat
  zR : Nat
  ap : Nat
  bs : Nat

structure SupportCert where
  c0p : Nat
  c1p : Nat

inductive PieceCert where
  | one (s : SupportCert)
  | two (rising falling : SupportCert)

structure HCert where
  lo : PieceCert
  hi : PieceCert

structure SegCert where
  rNum : Nat
  muMax : Nat
  paths : List PathCert
  knotCerts : List HCert
  midCerts : List HCert

def checkNoCrossOne (t0n t0d t1n t1d cn cd k : Nat) : Bool :=
  Nat.ble (Nat.mul (Nat.mul t1n k) cd)
          (Nat.mul (Nat.mul cn (Nat.sub t1d t1n)) (Nat.sub (nat_lit 20) k)) ||
  Nat.ble (Nat.mul (Nat.mul cn (Nat.sub t0d t0n)) (Nat.sub (nat_lit 20) k))
          (Nat.mul (Nat.mul t0n k) cd)

def checkNoCross : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | _, _, _, _, _, _, 0 => true
  | t0n, t0d, t1n, t1d, cn, cd, k + 1 =>
    checkNoCrossOne t0n t0d t1n t1d cn cd (k + 1) &&
    checkNoCross t0n t0d t1n t1d cn cd k

def checkPath (kNum etaNum wNum rNum t0n t0d t1n t1d : Nat) (p : PathCert) : Bool :=
  let wc := Nat.mul wNum (nat_lit 100000)
  Nat.blt (nat_lit 0) p.cd &&
  Nat.ble p.zL p.zR &&
  Nat.ble p.zR COORD &&
  Nat.beq (Nat.land p.ap MASK38_112) p.ap &&
  Nat.beq (Nat.land p.bs MASK38_112) p.bs &&
  (Nat.beq wNum (nat_lit 0) ||
    ((Nat.ble p.zR wc || Nat.ble wc p.zL) &&
     (Nat.ble p.zR (Nat.sub COORD wc) || Nat.ble (Nat.sub COORD wc) p.zL))) &&
  (cond p.isW
    (Nat.ble p.cn p.cd &&
     (Nat.beq t0n (nat_lit 0) ||
       (Nat.beq (Nat.mul p.t0s t0d) (Nat.mul t0n p.d0) &&
        Nat.beq (Nat.mul p.x0s p.cd) (Nat.mul (Nat.sub p.d0 p.t0s) p.cn))) &&
     Nat.beq (Nat.mul p.t1s t1d) (Nat.mul t1n p.d1) &&
     Nat.beq (Nat.mul p.x1s p.cd) (Nat.mul (Nat.sub p.d1 p.t1s) p.cn) &&
     Nat.ble (Nat.mul p.zL p.cd) (Nat.mul COORD p.cn) &&
     Nat.ble (Nat.mul COORD p.cn) (Nat.mul p.zR p.cd) &&
     Nat.ble (Nat.mul (Nat.mul etaNum t1n) p.cd)
             (Nat.mul (Nat.mul p.cn (nat_lit 1000)) (Nat.sub t1d t1n)) &&
     checkNoCross t0n t0d t1n t1d p.cn p.cd (nat_lit 19))
    ((Nat.beq t0n (nat_lit 0) ||
       (Nat.beq (Nat.mul p.t0s t0d) (Nat.mul t0n p.d0) &&
        Nat.beq (Nat.mul p.x0s p.cd) (Nat.mul p.t0s p.cn))) &&
     Nat.beq (Nat.mul p.t1s t1d) (Nat.mul t1n p.d1) &&
     Nat.beq (Nat.mul p.x1s p.cd) (Nat.mul p.t1s p.cn) &&
     Nat.ble (Nat.mul (Nat.mul p.zL (Nat.sub t0d t0n)) p.cd)
             (Nat.mul (Nat.mul COORD t0n) p.cn) &&
     Nat.ble (Nat.mul (Nat.mul COORD t1n) p.cn)
             (Nat.mul (Nat.mul p.zR (Nat.sub t1d t1n)) p.cd) &&
     (Nat.beq p.cn (nat_lit 0) ||
       Nat.ble (Nat.mul etaNum p.cd) (Nat.mul p.cn (nat_lit 1000))))) &&
  (Nat.beq t0n (nat_lit 0) || checkEnd p.d0 p.t0s p.x0s kNum rNum p.ap p.bs) &&
  checkEnd p.d1 p.t1s p.x1s kNum rNum p.ap p.bs

def checkPaths (kNum etaNum wNum rNum t0n t0d t1n t1d : Nat) : List PathCert → Bool
  | [] => true
  | p :: ps =>
    checkPath kNum etaNum wNum rNum t0n t0d t1n t1d p &&
    checkPaths kNum etaNum wNum rNum t0n t0d t1n t1d ps

def hasPath (isW : Bool) (cn cd : Nat) : List PathCert → Bool
  | [] => false
  | p :: ps =>
    ((p.isW == isW) && Nat.beq p.cn cn && Nat.beq p.cd cd) ||
    hasPath isW cn cd ps

def checkMeshCover (etaNum t0n t0d : Nat) (ps : List PathCert) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let jj := j + 1
    (Nat.ble (Nat.mul jj (nat_lit 1000)) (Nat.mul etaNum (Nat.sub (nat_lit 20) jj)) ||
     Nat.ble (Nat.mul (Nat.sub t0d t0n) (Nat.sub (nat_lit 20) jj)) (Nat.mul t0n jj) ||
     hasPath false jj (Nat.sub (nat_lit 20) jj) ps) &&
    checkMeshCover etaNum t0n t0d ps j

def checkCover (etaNum wNum t0n t0d : Nat) (ps : List PathCert) : Bool :=
  hasPath false (nat_lit 0) (nat_lit 1) ps &&
  hasPath true (nat_lit 1) (nat_lit 1) ps &&
  (Nat.beq etaNum (nat_lit 0) || hasPath false etaNum (nat_lit 1000) ps) &&
  (Nat.beq wNum (nat_lit 0) ||
    (hasPath true wNum (nat_lit 1000) ps &&
     hasPath true (Nat.sub (nat_lit 1000) wNum) (nat_lit 1000) ps)) &&
  checkMeshCover etaNum t0n t0d ps (nat_lit 19)

structure PrepPath where
  zL : Nat
  zR : Nat
  ap : Nat
  bp : Nat
  bm : Nat

def prepPaths : List PathCert → List PrepPath
  | [] => []
  | p :: ps =>
    let sp := splitSigned112 p.bs
    ⟨p.zL, p.zR, p.ap, sp.1, sp.2⟩ :: prepPaths ps

structure PathC where
  zL : Nat
  zR : Nat
  cPos : Nat
  cNeg : Nat

def mkKnotCs (m lm um : Nat) : List PrepPath → List PathC
  | [] => []
  | p :: ps =>
    let apa := slice8 p.ap m
    let bpa := slice8 p.bp m
    let bma := slice8 p.bm m
    ⟨p.zL, p.zR,
     Nat.add (Nat.mul apa COORD) (Nat.mul bpa lm),
     Nat.add (Nat.mul OFF8 COORD) (Nat.mul bma um)⟩ :: mkKnotCs m lm um ps

def mkMidCs (m la ua lb ub : Nat) : List PrepPath → List PathC
  | [] => []
  | p :: ps =>
    let m1 := Nat.add m (nat_lit 1)
    let apa := slice8 p.ap m
    let bpa := slice8 p.bp m
    let bma := slice8 p.bm m
    let apb := slice8 p.ap m1
    let bpb := slice8 p.bp m1
    let bmb := slice8 p.bm m1
    ⟨p.zL, p.zR,
     Nat.add (Nat.add (Nat.mul (Nat.add apa apb) COORD) (Nat.mul bpa lb)) (Nat.mul bpb la),
     Nat.add (Nat.add (Nat.mul OFF8 (nat_lit 200000000)) (Nat.mul bma ub)) (Nat.mul bmb ua)⟩ ::
      mkMidCs m la ua lb ub ps

def checkZ (wc al be c0p c1p cPos cNeg z : Nat) : Bool :=
  let lhs := Nat.add (Nat.add (Nat.mul c0p COORD) (Nat.mul c1p z)) cNeg
  let rhs := Nat.add
    (Nat.add (Nat.mul OFF8 (Nat.add COORD z)) cPos)
    (Nat.add (Nat.mul al (Nat.sub wc z))
             (Nat.mul be (Nat.sub (Nat.add z wc) COORD)))
  swarLe8 lhs rhs

def checkSupportList (wc al be c0p c1p : Nat) : List PathC → Bool
  | [] => true
  | pc :: pcs =>
    checkZ wc al be c0p c1p pc.cPos pc.cNeg pc.zL &&
    (Nat.beq pc.zL pc.zR || checkZ wc al be c0p c1p pc.cPos pc.cNeg pc.zR) &&
    checkSupportList wc al be c0p c1p pcs

def checkSupport (wc al be : Nat) (pcs : List PathC) (s : SupportCert) : Bool :=
  Nat.beq (Nat.land s.c0p MASK38_8) s.c0p &&
  Nat.beq (Nat.land s.c1p MASK38_8) s.c1p &&
  checkSupportList wc al be s.c0p s.c1p pcs

def evalTerm (wc rc mu al be c0p c1p k : Nat) (isOne : Bool) : Nat × Nat :=
  let i0 := momI0 k
  let i1 := momI1 k
  let i2 := momI2 k
  let c0k := lane c0p k
  let c1k := lane c1p k
  let alk := lane al k
  let bek := lane be k
  let zc := Nat.add (Nat.mul (Nat.sub COORD mu) i1)
                    (cond isOne (Nat.mul mu i0) (nat_lit 0))
  let i0c := Nat.mul i0 COORD
  let uL := Nat.add (Nat.mul (Nat.sub wc rc) (Nat.sub (Nat.add i0 i2) (Nat.mul (nat_lit 2) i1)))
                    (cond isOne (nat_lit 0) (Nat.mul rc (Nat.sub i0 i1)))
  let uD := Nat.add (Nat.mul (Nat.sub wc rc) i2)
                    (cond isOne (Nat.mul rc i1) (nat_lit 0))
  (Nat.add (Nat.mul c0k i0c) (Nat.mul c1k zc),
   Nat.add (Nat.mul OFF (Nat.add i0c zc))
           (Nat.add (Nat.mul alk uL) (Nat.mul bek uD)))

def addPair (a b : Nat × Nat) : Nat × Nat :=
  (Nat.add a.1 b.1, Nat.add a.2 b.2)

def evalSupport (wc al be : Nat) (s : SupportCert) (mu : Nat) : Nat × Nat :=
  let rc := cond (Nat.ble wc mu) wc mu
  addPair
    (addPair
      (addPair (evalTerm wc rc mu al be s.c0p s.c1p (nat_lit 0) false)
               (evalTerm wc rc mu al be s.c0p s.c1p (nat_lit 1) true))
      (addPair (evalTerm wc rc mu al be s.c0p s.c1p (nat_lit 2) false)
               (evalTerm wc rc mu al be s.c0p s.c1p (nat_lit 3) true)))
    (addPair
      (addPair (evalTerm wc rc mu al be s.c0p s.c1p (nat_lit 4) false)
               (evalTerm wc rc mu al be s.c0p s.c1p (nat_lit 5) true))
      (addPair (evalTerm wc rc mu al be s.c0p s.c1p (nat_lit 6) false)
               (evalTerm wc rc mu al be s.c0p s.c1p (nat_lit 7) true)))

def checkPiece (wc al be : Nat) (pcs : List PathC) (mu0 mu1 : Nat) : PieceCert → Bool
  | .one s =>
    let e0 := evalSupport wc al be s mu0
    let e1 := evalSupport wc al be s mu1
    checkSupport wc al be pcs s &&
    Nat.ble e0.2 e0.1 &&
    Nat.ble e1.2 e1.1
  | .two r f =>
    let r0 := evalSupport wc al be r mu0
    let r1 := evalSupport wc al be r mu1
    let f0 := evalSupport wc al be f mu0
    let f1 := evalSupport wc al be f mu1
    checkSupport wc al be pcs r &&
    checkSupport wc al be pcs f &&
    Nat.blt r0.1 r0.2 &&
    Nat.ble r1.2 r1.1 &&
    Nat.ble f0.2 f0.1 &&
    Nat.blt f1.1 f1.2 &&
    Nat.ble (Nat.mul (Nat.sub r0.2 r0.1) (Nat.sub f1.2 f1.1))
            (Nat.mul (Nat.sub r1.1 r1.2) (Nat.sub f0.1 f0.2))

def checkHCert (wc alR beR scVal muMax : Nat) (pcs : List PathC) (hc : HCert) : Bool :=
  let mult := Nat.mul scVal (nat_lit 1000)
  let al := Nat.mul alR mult
  let be := Nat.mul beR mult
  let k0 := cond (Nat.ble wc muMax) wc muMax
  (Nat.beq k0 (nat_lit 0) || checkPiece wc al be pcs (nat_lit 0) k0 hc.lo) &&
  (Nat.ble muMax k0 || checkPiece wc al be pcs k0 muMax hc.hi)

def checkKnotCerts (wc alR beR muMax : Nat) (pp : List PrepPath) (m : Nat) : List HCert → Bool
  | [] => Nat.beq m (nat_lit 14)
  | hc :: hcs =>
    checkHCert wc alR beR (qCap m) muMax (mkKnotCs m (qLo m) (qHi m) pp) hc &&
    checkKnotCerts wc alR beR muMax pp (Nat.add m (nat_lit 1)) hcs

def checkMidCerts (wc alR beR muMax : Nat) (pp : List PrepPath) (m : Nat) : List HCert → Bool
  | [] => Nat.beq m (nat_lit 13)
  | hc :: hcs =>
    let m1 := Nat.add m (nat_lit 1)
    checkHCert wc alR beR (Nat.add (qCap m) (qCap m1)) muMax
      (mkMidCs m (qLo m) (qHi m) (qLo m1) (qHi m1) pp) hc &&
    checkMidCerts wc alR beR muMax pp m1 hcs

def checkSegHeader (kNum wNum alR beR t0n t0d t1n t1d rNum muMax : Nat) : Bool :=
  Nat.blt (nat_lit 0) t0d &&
  Nat.blt (nat_lit 0) t1d &&
  Nat.ble (Nat.mul t0n t1d) (Nat.mul t1n t0d) &&
  Nat.blt (nat_lit 0) t1n &&
  Nat.ble (Nat.mul (nat_lit 100) t1n) (Nat.mul (nat_lit 66) t1d) &&
  Nat.ble kNum (nat_lit 1000) &&
  Nat.ble rNum R_DEN &&
  Nat.ble (Nat.mul (Nat.sub (Nat.mul (nat_lit 1000) t0d) (Nat.mul kNum t0n)) R_DEN)
          (Nat.mul (Nat.mul rNum (nat_lit 1000)) t0d) &&
  Nat.ble wNum (nat_lit 500) &&
  (Nat.beq wNum (nat_lit 0) ||
    Nat.ble (Nat.mul (Nat.mul (nat_lit 66) t1d) (nat_lit 1000))
            (Nat.mul (Nat.mul (Nat.sub (nat_lit 1000) wNum) (nat_lit 100)) (Nat.sub t1d t1n))) &&
  Nat.ble muMax COORD &&
  (Nat.beq muMax COORD ||
    Nat.ble (Nat.mul (Nat.mul (nat_lit 66) t1d) COORD)
            (Nat.mul (Nat.mul muMax (nat_lit 100)) (Nat.sub t1d t1n))) &&
  Nat.beq (Nat.land alR MASK16_8) alR &&
  Nat.beq (Nat.land beR MASK16_8) beR &&
  (cond (Nat.beq wNum (nat_lit 0))
    (Nat.beq alR (nat_lit 0) && Nat.beq beR (nat_lit 0))
    true)

def checkSeg (kNum etaNum wNum alR beR t0n t0d t1n t1d : Nat) (sc : SegCert) : Bool :=
  let wc := Nat.mul wNum (nat_lit 100000)
  let pp := prepPaths sc.paths
  checkSegHeader kNum wNum alR beR t0n t0d t1n t1d sc.rNum sc.muMax &&
  checkCover etaNum wNum t0n t0d sc.paths &&
  checkPaths kNum etaNum wNum sc.rNum t0n t0d t1n t1d sc.paths &&
  checkKnotCerts wc alR beR sc.muMax pp (nat_lit 0) sc.knotCerts &&
  checkMidCerts wc alR beR sc.muMax pp (nat_lit 0) sc.midCerts

end UL.Proof_clm_e3
