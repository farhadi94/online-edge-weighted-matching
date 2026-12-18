import UL.Stmt.clm_v1

set_option autoImplicit false

namespace UL.Proof_clm_v1

def checkLowerBoundZ (n a : ℤ) (k : ℕ) : List ℤ → Bool
  | [] => true
  | y :: rest => decide ((k : ℤ) * a ≤ n * y) && checkLowerBoundZ n a (k + 1) rest

def checkSlopesZ (unit n : ℤ) : List ℤ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
    decide (a ≤ b) && decide (n * (b - a) ≤ unit) && checkSlopesZ unit n (b :: rest)

def checkConvexZ : List ℤ → Bool
  | a :: b :: c :: rest => decide (2 * b ≤ a + c) && checkConvexZ (b :: c :: rest)
  | _ => true

def checkRowZ (isZeroKnot : Bool) (a : ℤ) (row : List ℤ) : Bool :=
  (row.length == 21) &&
  (!isZeroKnot || (row.headD 1 == 0)) &&
  row.all (fun y => decide (0 ≤ y) && decide (y ≤ (UL.paperCostDenom : ℤ))) &&
  checkLowerBoundZ 20 a 0 row &&
  checkSlopesZ (UL.paperCostDenom : ℤ) 20 row &&
  checkConvexZ row

def checkPaperCostTable : Bool :=
  (UL.paperBaselineNums.length == 12) &&
  (UL.paperCostRows.length == 96) &&
  (List.finRange 12).all (fun j =>
    let a := UL.paperBaselineNums.getD j.val 0
    decide (0 ≤ a) && decide (a ≤ (UL.paperCostDenom : ℤ)) &&
    (List.finRange 8).all (fun r =>
      checkRowZ (j.val == 0) a (UL.paperCostRows.getD (j.val * 8 + r.val) [])))

theorem checkPaperCostTable_eq_true : checkPaperCostTable = true := by decide

theorem exposureKnotsQ_strictMono : StrictMono UL.exposureKnotsQ := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [UL.exposureKnotsQ] <;> norm_num

end UL.Proof_clm_v1
