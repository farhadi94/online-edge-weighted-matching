import UL.Stmt.clm_v5
import UL.Stmt.lem_8_2_hi
set_option autoImplicit false

namespace UL

namespace ClmV5

/-- `fixedBoxPasses` at `γ = appEGamma = 0.60001`. -/
def fixedBoxPassesHi (box : ClmV3.FixedBox) : Prop :=
  let fb : FixedBox := toFixedBox box
  ∀ t : ℝ, 0 < t → t ≤ min sec7M (min (fb.h + fb.U) (fb.H + fb.V)) →
    let rPos : List ℝ := open Classical in (fb.worstRivalList t).filter (fun x => decide (0 < x))
    let b : ℝ := fb.priceCurve t
    ∀ m : ℕ, rPos.length ≤ m →
      let d : Option (Fin m) → ℝ := rivalProfile t rPos m
      meshTestPassesWithGamma appEGamma paperCostTable none d
        (fun π => smoothedControl t (alg1PredMass d π none) (sec7Eta t))
        b (1 - b) 1

/-- `auxSegPasses` at `γ = appEGamma = 0.60001`. -/
def auxSegPassesHi (tr : LayerTriple) (seg : AuxSeg) : Prop :=
  ∀ t ∈ Set.Icc (segT0 seg) (segT1 seg), 0 < t →
    AuxListTestPassesWithEtaHi paperCostTable (segEta seg) t
      (segPriceAt seg t) (segAllowance seg)
      (roundedRList tr.g tr.ν tr.wbar seg.case (segK seg) t)

/-- `v5Spec` at `γ = appEGamma = 0.60001`. -/
def v5SpecHi (bank small : List String) : Prop :=
  (∀ box ∈ ClmV3.tailBoxes ++ ClmV3.bridgeBoxes, fixedBoxPassesHi box) ∧
  (∀ line ∈ bank, ∃ seg : AuxSeg, parseLine line = some seg ∧ auxSegPassesHi bankTriple seg) ∧
  (∀ line ∈ small, ∃ seg : AuxSeg, parseLine line = some seg ∧ auxSegPassesHi smallTriple seg)

end ClmV5

/-- (V5) at `γ = appEGamma = 0.60001`, the target at which `marked.cpp` runs: `S_clm_v5` with every
mesh test taken at `appEGamma` instead of `targetGamma = 0.6`. -/
def S_clm_v5_hi : Prop :=
  ClmV5.v5SpecHi ClmV5.bankLines ClmV5.smallLines

end UL
