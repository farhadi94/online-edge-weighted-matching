import UL.Proof.clm_v4.BankSeries0
import UL.Proof.clm_v4.BankSeries1
import UL.Proof.clm_v4.BankSeries2
import UL.Proof.clm_v4.BankSeries3
import UL.Proof.clm_v4.BankSeries4
set_option autoImplicit false

namespace UL.Proof_clm_v4

def bankSTree : BTree Series := (BTree.node (BTree.node (BTree.node bankSTree0 bankSTree1) (BTree.node bankSTree2 bankSTree3)) (BTree.node (BTree.node bankSTree4 BTree.empty) BTree.empty))
def bankSDepth : Nat := nat_lit 11
theorem bankSTree_ok : checkSeriesTree (checkSeries swarC bankP) bankSTree (nat_lit 0) = some (nat_lit 3231088033) := by
  simp only [bankSTree, checkSeriesTree, bankSTree0_ok, bankSTree1_ok, bankSTree2_ok, bankSTree3_ok, bankSTree4_ok]

end UL.Proof_clm_v4
