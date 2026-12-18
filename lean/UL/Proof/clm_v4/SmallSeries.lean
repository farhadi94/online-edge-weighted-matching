import UL.Proof.clm_v4.SmallSeries0
import UL.Proof.clm_v4.SmallSeries1
set_option autoImplicit false

namespace UL.Proof_clm_v4

def smallSTree : BTree Series := (BTree.node smallSTree0 smallSTree1)
def smallSDepth : Nat := nat_lit 9
theorem smallSTree_ok : checkSeriesTree (checkSeries swarC smallP) smallSTree (nat_lit 0) = some (nat_lit 1630160033) := by
  simp only [smallSTree, checkSeriesTree, smallSTree0_ok, smallSTree1_ok]

end UL.Proof_clm_v4
