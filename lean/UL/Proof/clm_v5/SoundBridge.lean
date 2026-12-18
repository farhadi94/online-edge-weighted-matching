import UL.Proof.clm_v5.Checker
import UL.Proof.clm_v5.SoundSpec
set_option autoImplicit false

/-!
# Bridge between the port of `marked.cpp` (`UL.ClmV5Check`) and the certificate `V5Cert`

This file only contains the *translation* of the port's integer data to the rational data of
`SoundSpec` and the bundle `LawFacts` of integer facts guaranteed by `buildLaw`.  The soundness
statements proved against these definitions are:

* `BridgeProb.lean`   : the binomial table `paperCtx.prob` is a lower bound of the exact position
  masses;
* `BridgeBuild.lean`  : `buildLaw … = some law` gives `LawFacts law r` and `ArcsValid` for
  `arcsQ law`, `missingQ law`;
* `BridgeVals.lean`   : the per-arc value rows, constant terms and exposure statistics computed by
  `evaluate` are lower (resp. outward) bounds of `yK`, `aK`, `ℓ`, `u`;
* `BridgeEval.lean`   : `evaluate … = some faces` gives `FaceValid` for `faceQ faces[c]`;
* `BridgeVerify.lean` : `verifyLaw law = true` gives the cell cover of `LawCert`;
* `BridgeData.lean`   : `checkRecord`, `checkBox` build exactly the laws `auxLawQ`, `boxLawsQ`.
-/

namespace UL.Proof_clm_v5

open UL
open UL.ClmV5Check (Law ArcGroup Phase Face Dual)

/-! ## Unit conversions (Appendix C): `E = 10^8`, `R = 1024 E`, `D = 2^44`, `W = 2^54`,
`P = 10^12`. -/

/-- `z / E`. -/
def qE (z : Int) : ℚ := (z : ℚ) / 100000000
/-- `z / R`, `R = 1024 · 10^8`. -/
def qR (z : Int) : ℚ := (z : ℚ) / 102400000000
/-- `z / D`, `D = 2^44`. -/
def qD (z : Int) : ℚ := (z : ℚ) / 17592186044416
/-- `z / W`, `W = 2^54`. -/
def qW (z : Int) : ℚ := (z : ℚ) / 18014398509481984
/-- `z / P`, `P = 10^12`. -/
def qP (z : Int) : ℚ := (z : ℚ) / 1000000000000

/-- The smoothing parameter coded by `etaOf` (`15, 20, 30, 0` for `0.6, 0.45, 0.3, 0`). -/
def etaQ (z : Int) : ℚ :=
  if z = 15 then 3 / 5 else if z = 20 then 9 / 20 else if z = 30 then 3 / 10 else 0

/-- The rational law of a port law with width list `r` (integer widths in units `1/(E K)`). -/
def lawQ (law : Law) (r : List (Int × Int)) : LawQ where
  lo := qE law.lo
  hi := qE law.hi
  p0 := qP law.p0
  p1 := qP law.p1
  fee := qE law.rate
  tilt := (law.tilt : ℚ) / 100
  eta := etaQ law.eta
  widths := r.map fun w =>
    ((w.1 : ℚ) / (100000000 * (law.K : ℚ)), (w.2 : ℚ) / (100000000 * (law.K : ℚ)))

/-- The arcs of a port law, flattened, in rational units (tag `k = 2 τ + e`). -/
def arcsQ (law : Law) : List ArcQ :=
  law.arcs.toList.flatMap fun grp =>
    grp.arcs.toList.map fun p =>
      { x := (grp.x : ℚ) / (100000000 * (law.K : ℚ))
        y := (grp.y : ℚ) / (100000000 * (law.K : ℚ))
        cls := Fin.ofNat 4 (p.1 / 2)
        bit := Fin.ofNat 2 (p.1 % 2)
        wt := p.2.toList.map qW }

/-- The missing masses of a port law. -/
def missingQ (law : Law) : List ℚ := law.missing.toList.map qW

/-- A phase line as an exposure edge: `q(t) = base/R - (rate/1024) t`. -/
def phaseQ (ph : Phase) : PhaseQ := ⟨qR ph.base, (ph.rate : ℚ) / 1024⟩

/-- A port face (scale `D`) as a rational face. -/
def faceQ (f : Face) : FaceQ where
  dual := fun k => (qD (f.z[k.val]!).a, qD (f.z[k.val]!).b, qD (f.z[k.val]!).c)
  l := fun i => qD (f.lAt i.val)
  u := fun i => qD (f.uAt i.val)

/-- The cell `[a, b] × [ph_lo, ph_hi]` (spend in units of `E`). -/
def cellQ (a b : Int) (l h : Phase) : CellQ := ⟨qE a, qE b, phaseQ l, phaseQ h⟩

/-! ## Integer facts guaranteed by `Law::build` -/

/-- Integer facts about a law with width list `r`, guaranteed by a successful `buildLaw`
(assertions of `Law::build` and of the arc construction). -/
structure LawFacts (law : Law) (r : List (Int × Int)) : Prop where
  lo_nonneg : 0 ≤ law.lo
  lo_lt_hi : law.lo < law.hi
  hi_le : law.hi ≤ 66000000
  K_pos : 0 < law.K
  K_le : law.K ≤ 6000000
  p0_nonneg : 0 ≤ law.p0
  p0_le : law.p0 ≤ 1000000000000
  p1_nonneg : 0 ≤ law.p1
  p1_le : law.p1 ≤ 1000000000000
  p0_zero : law.lo = 0 → law.p0 = 0
  rate_nonneg : 0 ≤ law.rate
  rate_le : law.rate ≤ 1000000
  tilt_nonneg : 0 ≤ law.tilt
  tilt_le : law.tilt ≤ 400
  eta_eq : law.eta = ClmV5Check.etaOf law.hi
  eta_seg : ∀ e ∈ [2000000, 5000000, 8000000], e ≤ law.lo ∨ law.hi ≤ e
  widths_nonneg : ∀ w ∈ r, 0 ≤ w.1 ∧ 0 ≤ w.2
  widths_sum_lo : (r.map Prod.fst).sum = law.K * (100000000 - law.lo)
  widths_sum_hi : (r.map Prod.snd).sum = law.K * (100000000 - law.hi)
  J_pos : 0 < law.J
  J_le : law.J ≤ 9
  missing_size : law.missing.size = law.J
  arcs_ok : ∀ grp ∈ law.arcs.toList,
    0 ≤ grp.x ∧ grp.x ≤ law.K * (100000000 - law.lo) ∧
    0 ≤ grp.y ∧ grp.y ≤ law.K * (100000000 - law.hi) ∧
    ∀ p ∈ grp.arcs.toList, p.1 < 8 ∧ p.2.size = law.J ∧ ∀ w ∈ p.2.toList, 0 ≤ w

end UL.Proof_clm_v5
