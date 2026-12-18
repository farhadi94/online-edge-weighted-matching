import UL.Proof.clm_v5.Checker
import UL.Proof.clm_v5.CheckerFast
set_option autoImplicit false

/-!
# Fast row checks on the data of the statement

The same functions as in `Checker.lean`, with the fast drivers `checkBoxX`, `checkRecordX`.  The
shards `Shard*.lean` evaluate these; `CheckerAll.lean` transfers the results to `checkV5`.
-/

namespace UL.ClmV5Check

/-- Fast `checkFixedBox`. -/
def checkFixedBoxX (b : ClmV3.FixedBox) : Bool :=
  match toBox b with
  | some bx => checkBoxX paperCtx bx 80
  | none => false

/-- Fast `checkBankLine`. -/
def checkBankLineX (line : String) : Bool :=
  match ClmV5.parseLine line with
  | some s => checkRecordX paperCtx (toRecord s) 70 false
  | none => false

/-- Fast `checkSmallLine`. -/
def checkSmallLineX (line : String) : Bool :=
  match ClmV5.parseLine line with
  | some s => checkRecordX paperCtx (toRecord s) 0 true
  | none => false

end UL.ClmV5Check
