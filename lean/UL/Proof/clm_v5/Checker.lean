import UL.Stmt.clm_v5
import UL.Def.def_5_2
import UL.Def.def_4_1_order
import UL.Proof.clm_v5.CheckerCore
set_option autoImplicit false

/-!
# `checkV5`: the (V5) checker on the data embedded in the statement

This file instantiates the computable port `UL.ClmV5Check` of `marked.cpp`
(`UL/Proof/clm_v5/CheckerCore.lean`) with exactly the data the statement `S_clm_v5` mentions:

* the cost table `paperCostRows` / `paperBaselineNums` (`UL.Def.def_5_2`), exposure knots
  `exposureKnotsQ` and key-class cut points (`UL.Def.def_4_1_order`) — see `paperKnotsFile_eq`,
  `paperCuts_eq`;
* the fixed boxes `ClmV3.tailBoxes`, `ClmV3.bridgeBoxes` (grid 80, as in `check.sh`);
* the verbatim lines `ClmV5.bankLines` (grid 70) and `ClmV5.smallLines` (grid 0), parsed with the
  statement's own `ClmV5.parseLine`.

`checkV5 = true` is established by the sharded `native_decide` certificates in
`UL/Proof/clm_v5/Shard*.lean` and combined in `UL/Proof/clm_v5/CheckerAll.lean`.
-/

namespace UL.ClmV5Check

/-! ## The cost table -/

/-- Exposure knots `q_j` in units of `1/10000` (first line of `posterior-opponent.txt`). -/
def paperKnotsFile : Array Int := #[0, 860, 1800, 3000, 4300, 5900, 7850, 10000, 13200, 18000,
  24800, 35000]

/-- Priority (key-class) cut points `0, 0.09, 0.24, 0.50, 1` in units of `1/10000`. -/
def paperCutsFile : Array Int := #[0, 900, 2400, 5000, 10000]

theorem paperKnotsFile_eq (j : Fin 12) :
    ((paperKnotsFile.getD j.val 0 : Int) : ℚ) = UL.exposureKnotsQ j * 10000 := by
  fin_cases j <;> simp [paperKnotsFile, UL.exposureKnotsQ] <;> norm_num

theorem paperCuts_eq (i : Fin 5) :
    ((paperCutsFile.getD i.val 0 : Int) : ℝ) = UL.keyCutPoint i * 10000 := by
  fin_cases i <;> simp [paperCutsFile, UL.keyCutPoint] <;> norm_num

/-- The table data of `posterior-opponent.txt`, taken from `UL.Def.def_5_2`. -/
def paperTable : TableData where
  knots := paperKnotsFile
  cuts := paperCutsFile
  reserve := UL.paperBaselineNums.toArray
  cost := (UL.paperCostRows.map List.toArray).toArray

/-- The checker context (scaled knots and binomial table) for the paper's table. -/
def paperCtx : Ctx := mkCtx paperTable

/-! ## Rows -/

/-- `q · 10^8` as an integer, if it is one. -/
def scaleE (q : ℚ) : Option Int :=
  let z := q * 100000000
  if z.den == 1 then some z.num else none

/-- Integer box parameters `(h, H, H₋, l, m, U, V, α, β)` (units `10^-8`) of a rational box. -/
def toBox (b : ClmV3.FixedBox) : Option Box := do
  let h ← scaleE b.h
  let H ← scaleE b.H
  let Hlo ← scaleE b.H_minus
  let l ← scaleE b.l
  let m ← scaleE b.m
  let U ← scaleE b.U
  let V ← scaleE b.V
  let al ← scaleE b.alpha
  let be ← scaleE b.beta
  return ⟨h, H, Hlo, l, m, U, V, al, be⟩

/-- Case index `j ∈ {0, 1, 2, 3}` of a `RoundedCase`. -/
def caseIdx : RoundedCase → Int
  | .case0 => 0
  | .case1 => 1
  | .case2 => 2
  | .case3 => 3

/-- The `Record` of a parsed auxiliary-list line. -/
def toRecord (s : ClmV5.AuxSeg) : Record :=
  ⟨s.omegaNum, caseIdx s.case, s.k0Num, s.k1Num, s.t0Num, s.t1Num, s.p0Num, s.p1Num, s.feeNum,
    s.tiltNum⟩

/-- Marked continuation test of one fixed box (`checkBox`, grid 80). -/
def checkFixedBox (b : ClmV3.FixedBox) : Bool :=
  match toBox b with
  | some bx => checkBox paperCtx bx 80
  | none => false

/-- Allowance test of one `bank.txt` line (`Record::check`, grid 70). -/
def checkBankLine (line : String) : Bool :=
  match ClmV5.parseLine line with
  | some s => checkRecord paperCtx (toRecord s) 70 false
  | none => false

/-- Allowance test of one `small.txt` line (`Record::check`, grid 0). -/
def checkSmallLine (line : String) : Bool :=
  match ClmV5.parseLine line with
  | some s => checkRecord paperCtx (toRecord s) 0 true
  | none => false

/-! ## The whole check and its shards -/

/-- `f` holds on the elements of `l` with index in `[a, b)`. -/
def allRange {α : Type} (f : α → Bool) (l : List α) (a b : Nat) : Bool :=
  ((l.drop a).take (b - a)).all f

/-- The full (V5) check: table assertions, all tail and bridge boxes, all bank and small lines. -/
def checkV5 : Bool :=
  paperTable.ok &&
  ClmV3.tailBoxes.all checkFixedBox && ClmV3.bridgeBoxes.all checkFixedBox &&
  ClmV5.bankLines.all checkBankLine && ClmV5.smallLines.all checkSmallLine

/-- Shard: tail boxes with index in `[a, b)` (0-based). -/
def checkTailRange (a b : Nat) : Bool := allRange checkFixedBox ClmV3.tailBoxes a b
/-- Shard: bridge boxes with index in `[a, b)`. -/
def checkBridgeRange (a b : Nat) : Bool := allRange checkFixedBox ClmV3.bridgeBoxes a b
/-- Shard: bank lines with index in `[a, b)`. -/
def checkBankRange (a b : Nat) : Bool := allRange checkBankLine ClmV5.bankLines a b
/-- Shard: small lines with index in `[a, b)`. -/
def checkSmallRange (a b : Nat) : Bool := allRange checkSmallLine ClmV5.smallLines a b

/-- Shard: tail boxes with index `≥ a`. -/
def checkTailFrom (a : Nat) : Bool := (ClmV3.tailBoxes.drop a).all checkFixedBox
/-- Shard: bridge boxes with index `≥ a`. -/
def checkBridgeFrom (a : Nat) : Bool := (ClmV3.bridgeBoxes.drop a).all checkFixedBox
/-- Shard: bank lines with index `≥ a`. -/
def checkBankFrom (a : Nat) : Bool := (ClmV5.bankLines.drop a).all checkBankLine
/-- Shard: small lines with index `≥ a`. -/
def checkSmallFrom (a : Nat) : Bool := (ClmV5.smallLines.drop a).all checkSmallLine

/-! ## Combining shards -/

theorem allRange_append {α : Type} (f : α → Bool) (l : List α) {a b c : Nat} (hab : a ≤ b)
    (hbc : b ≤ c) (h1 : allRange f l a b = true) (h2 : allRange f l b c = true) :
    allRange f l a c = true := by
  unfold allRange at *
  rw [List.all_eq_true] at *
  intro x hx
  have hc : c - a = (b - a) + (c - b) := by omega
  rw [hc, List.take_add] at hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact h1 x hx
    · apply h2 x
      rw [List.drop_drop] at hx
      have : a + (b - a) = b := by omega
      rw [this] at hx
      exact hx

/-- A checked prefix `[0, a)` and the checked rest `[a, ∞)` give the whole list. -/
theorem all_of_prefix {α : Type} (f : α → Bool) (l : List α) (a : Nat)
    (h1 : allRange f l 0 a = true) (h2 : (l.drop a).all f = true) : l.all f = true := by
  unfold allRange at h1
  rw [← List.take_append_drop a l, List.all_append, Bool.and_eq_true]
  exact ⟨by simpa using h1, h2⟩

/-- Shards `[i·s, (i+1)·s)` for `i < n` and the rest `[n·s, ∞)` combine to the whole list. -/
theorem all_of_shards {α : Type} (f : α → Bool) (l : List α) (s n : Nat)
    (h : ∀ i < n, allRange f l (i * s) ((i + 1) * s) = true)
    (hlast : (l.drop (n * s)).all f = true) : l.all f = true := by
  have key : ∀ m ≤ n, allRange f l 0 (m * s) = true := by
    intro m hm
    induction m with
    | zero => simp [allRange]
    | succ m ih =>
      exact allRange_append f l (Nat.zero_le _) (Nat.mul_le_mul_right _ (Nat.le_succ m))
        (ih (by omega)) (h m (by omega))
  have h1 := key n le_rfl
  unfold allRange at h1
  rw [← List.take_append_drop (n * s) l, List.all_append, Bool.and_eq_true]
  exact ⟨by simpa using h1, hlast⟩

end UL.ClmV5Check
