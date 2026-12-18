import UL.Stmt.clm_d_controls

set_option autoImplicit false

namespace UL.Proof_clm_d_controls.RaceP

open UL UL.ClmDControls

/-- Canonical index of `v : Option (Fin n)` in `allVertices n`, matching `encodeVertex`. -/
def vertexIdx {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some k => k.1 + 1

/-- Raw four-field input type `(ds, iIdx, zs, ord)` shared by `SingleRival`, `R0Eval`, `ZEta`. -/
abbrev FourField : Type := List ℚ × ℕ × List ℚ × List (ℕ × ℕ)

/-- Indices of rival vertices (`j ≠ iIdx`) in `List.range len`. -/
def rivalIdxsRaw (len iIdx : ℕ) : List ℕ :=
  (List.range len).filter fun j => !(j == iIdx)

/-- Raw computation of `singleRivalWeights` from `(ds, iIdx)`. -/
def singleRivalWeightsRaw (p : List ℚ × ℕ) : List ℚ :=
  let ds := p.1
  let iIdx := p.2
  let W : ℚ := 1 - ds.getD iIdx 0
  (rivalIdxsRaw ds.length iIdx).map fun j => ds.getD j 0 / W

/-- Explicit rational marginals `(p₁, p₂)` for `r⁰ = (M, W - M)` from rival weights `dr` and `W`. -/
def r0MarginalsRaw (dr : List ℚ) (W : ℚ) : List ℚ × List ℚ :=
  let M : ℚ := sec7MQ
  let L : List ℚ := dr.map fun x => x / M
  let U : List ℚ := dr.map fun x => min 1 (x / (W - M))
  let sumL : ℚ := L.sum
  let sumU : ℚ := U.sum
  let α : ℚ := (2 - sumL) / (sumU - sumL)
  let s : List ℚ := (List.range dr.length).map fun a => (1 - α) * L.getD a 0 + α * U.getD a 0
  let p1 : List ℚ := (List.range dr.length).map fun a =>
    (dr.getD a 0 - (W - M) * s.getD a 0) / (2 * M - W)
  let p2 : List ℚ := (List.range dr.length).map fun a => s.getD a 0 - p1.getD a 0
  (p1, p2)

/-- One 4-cycle diagonal-elimination step on a flattened `n × n` matrix `N : List ℕ`. -/
def elimStep (n : ℕ) (N : List ℕ) (tr : ℕ × ℕ × ℕ) : List ℕ :=
  let j := tr.1
  let a := tr.2.1
  let b := tr.2.2
  if a ≠ j ∧ b ≠ j then
    let ijj := j * n + j
    let iab := a * n + b
    let ijb := j * n + b
    let iaj := a * n + j
    let δ := min (N.getD ijj 0) (N.getD iab 0)
    (((N.set ijj (N.getD ijj 0 - δ)).set iab (N.getD iab 0 - δ)).set
      ijb (N.getD ijb 0 + δ)).set iaj (N.getD iaj 0 + δ)
  else N

/-- All triples `(j, a, b)` in `{0, ..., n - 1}³`, ordered outer-to-inner by `j, a, b`. -/
def elimTriples (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun j =>
    (List.range n).flatMap fun a =>
      (List.range n).map fun b => (j, a, b)

/-- Initial flattened outer-product matrix `N(a, b) = P1[a] * P2[b]` of size `P1.length²`. -/
def initMat (P1 P2 : List ℕ) : List ℕ :=
  let n := P1.length
  (List.range n).flatMap fun a =>
    (List.range n).map fun b => P1.getD a 0 * P2.getD b 0

/-- Eliminate all diagonal entries of `initMat P1 P2` by 4-cycle transfers. -/
def elimDiag (P1 P2 : List ℕ) : List ℕ :=
  let n := P1.length
  (elimTriples n).foldl (elimStep n) (initMat P1 P2)

/-- Ordered pairs `(a, b)` with `a, b < n` and `a ≠ b`, in lexicographic order. -/
def offDiagPairsRaw (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun a =>
    ((List.range n).filter fun b => !(a == b)).map fun b => (a, b)

/-- Ordered pairs of distinct rival indices in `List.range len`, matching `orderedRivalPairs`. -/
def orderedRivalPairIdxsRaw (len iIdx : ℕ) : List (ℕ × ℕ) :=
  let rvs := rivalIdxsRaw len iIdx
  (offDiagPairsRaw rvs.length).map fun ab => (rvs.getD ab.1 0, rvs.getD ab.2 0)

/-- Raw polynomial-time constructive solver for the `r⁰` LP from `(ds, iIdx)`. -/
def lpSolveRaw (p : List ℚ × ℕ) : List ℚ :=
  let ds := p.1
  let iIdx := p.2
  let W : ℚ := 1 - ds.getD iIdx 0
  let dr : List ℚ := (rivalIdxsRaw ds.length iIdx).map fun j => ds.getD j 0
  let pm := r0MarginalsRaw dr W
  let p1 := pm.1
  let p2 := pm.2
  let D1 : ℕ := (p1.map Rat.den).prod
  let D2 : ℕ := (p2.map Rat.den).prod
  let D : ℕ := D1 * D2
  let P1 : List ℕ := p1.map fun q => q.num.natAbs * (D1 / q.den)
  let P2 : List ℕ := p2.map fun q => q.num.natAbs * (D2 / q.den)
  let N : List ℕ := elimDiag P1 P2
  let n : ℕ := P1.length
  (offDiagPairsRaw n).map fun ab => (N.getD (ab.1 * n + ab.2) 0 : ℚ) / (D : ℚ)

/-- Constructive `r⁰` LP solver on `R0LPInput`. -/
def lpSolve (inp : R0LPInput) : List ℚ :=
  lpSolveRaw ((allVertices inp.1.n).map inp.1.d, vertexIdx inp.1.i)

/-- Averaged `r⁰` control evaluator on `R0EvalInput`. -/
def r0CtrlEval (inp : R0EvalInput) : List ℚ :=
  (List.finRange (meshN + 1)).map
    (avgR0Breakpoints inp.lpIn.1.n inp.lpIn.1.i (lpSolve inp.lpIn) inp.Z2 inp.π)

/-- Discrete signature uniquely identifying `π1 : PermanentOrder (Option Unit)`. -/
def sig1Of (π1 : PermanentOrder (Option Unit)) : Bool × ℕ × ℕ :=
  (decide (π1.rank none < π1.rank (some ())), (π1.keyClass none).1, (π1.keyClass (some ())).1)

/-- Lookup table mapping `sig1Of` to index in `allPermanentOrders1`. -/
def sig1Table : List ((Bool × ℕ × ℕ) × ℕ) :=
  (allPermanentOrders1.map sig1Of).zip (List.range allPermanentOrders1.length)

/-- Find the index of signature `s` in `allPermanentOrders1`. -/
def lookupSig1 (s : Bool × ℕ × ℕ) : ℕ :=
  (sig1Table.findSome? fun e =>
    if e.1.1 == s.1 && e.1.2.1 == s.2.1 && e.1.2.2 == s.2.2 then some e.2 else none).getD 0

/-- Discrete signature uniquely identifying `π2 : PermanentOrder (Option (Fin 2))`. -/
def sig2Of (π2 : PermanentOrder (Option (Fin 2))) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  (((π2.rank none).1, (π2.rank (some 0)).1, (π2.rank (some 1)).1),
   ((π2.keyClass none).1, (π2.keyClass (some 0)).1, (π2.keyClass (some 1)).1))

/-- Lookup table mapping `sig2Of` to index in `allPermanentOrders2`. -/
def sig2Table : List (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ) :=
  (allPermanentOrders2.map sig2Of).zip (List.range allPermanentOrders2.length)

/-- Find the index of signature `s` in `allPermanentOrders2`. -/
def lookupSig2 (s : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : ℕ :=
  (sig2Table.findSome? fun e =>
    if e.1.1.1 == s.1.1 && e.1.1.2.1 == s.1.2.1 && e.1.1.2.2 == s.1.2.2 &&
       e.1.2.1 == s.2.1 && e.1.2.2.1 == s.2.2.1 && e.1.2.2.2 == s.2.2.2
    then some e.2 else none).getD 0

/-- Count how many of `a0, a1, a2` are strictly less than `x`. -/
def countPred3 (a0 a1 a2 x : ℕ) : ℕ :=
  (if a0 < x then 1 else 0) + (if a1 < x then 1 else 0) + (if a2 < x then 1 else 0)

/-- Compute `sig2Of (restrictOrder2 π i j1 j2 ...)` from the three `(rank, keyClass)` pairs. -/
def sig2FromOrd (o0 o1 o2 : ℕ × ℕ) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  ((countPred3 o0.1 o1.1 o2.1 o0.1,
    countPred3 o0.1 o1.1 o2.1 o1.1,
    countPred3 o0.1 o1.1 o2.1 o2.1),
   (o0.2, o1.2, o2.2))

/-- Raw computation of `avgSingleRivalList` from `FourField`. -/
def avgSingleRivalRaw (q : FourField) : List ℚ :=
  let ds := q.1
  let iIdx := q.2.1
  let zs := q.2.2.1
  let ord := q.2.2.2
  let W : ℚ := 1 - ds.getD iIdx 0
  let oi := ord.getD iIdx (0, 0)
  let rvs := rivalIdxsRaw ds.length iIdx
  (List.range (meshN + 1)).map fun k =>
    (rvs.map fun j =>
      let oj := ord.getD j (0, 0)
      let pos := lookupSig1 (decide (oi.1 < oj.1), oi.2, oj.2)
      (ds.getD j 0 / W) * zs.getD (pos * (meshN + 1) + k) 0).sum

/-- Raw computation of `r0CtrlEval` from `FourField`. -/
def r0CtrlEvalRaw (q : FourField) : List ℚ :=
  let ds := q.1
  let iIdx := q.2.1
  let zs := q.2.2.1
  let ord := q.2.2.2
  let ws := lpSolveRaw (ds, iIdx)
  let oi := ord.getD iIdx (0, 0)
  let pairs := orderedRivalPairIdxsRaw ds.length iIdx
  (List.range (meshN + 1)).map fun k =>
    ((List.range pairs.length).map fun idx =>
      let pr := pairs.getD idx (0, 0)
      let o1 := ord.getD pr.1 (0, 0)
      let o2 := ord.getD pr.2 (0, 0)
      let pos := lookupSig2 (sig2FromOrd oi o1 o2)
      ws.getD idx 0 * zs.getD (pos * (meshN + 1) + k) 0).sum

/-- Raw computation of `zEtaList` from `FourField` (with `zs = [η]`). -/
def zEtaRaw (q : FourField) : List ℚ :=
  let ds := q.1
  let iIdx := q.2.1
  let η := q.2.2.1.headD 0
  let ord := q.2.2.2
  let t := ds.getD iIdx 0
  let ri := (ord.getD iIdx (0, 0)).1
  let x := ((List.range ds.length).map fun u =>
    if (ord.getD u (0, 0)).1 < ri then ds.getD u 0 else 0).sum
  (List.range (meshN + 1)).map fun k =>
    smoothedControlBreakpointQ t x η (1 - (k : ℚ) / (meshN : ℚ))

/-- List of `(rank, keyClass)` pairs for `π` in `allVertices n` order. -/
def orderPairs {n : ℕ} (π : PermanentOrder (Option (Fin n))) : List (ℕ × ℕ) :=
  (allVertices n).map fun v => ((π.rank v).1, (π.keyClass v).1)

end UL.Proof_clm_d_controls.RaceP
