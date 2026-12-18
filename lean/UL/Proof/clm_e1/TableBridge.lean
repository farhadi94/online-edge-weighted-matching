import UL.Def.def_5_2
import UL.Proof.clm_e1.Table
set_option autoImplicit false

namespace UL.Proof_clm_e1

private def checkRowEq (r : Row21) (l : List ℤ) : Bool :=
  (List.finRange 21).all fun k =>
    decide ((r.get k.val : ℤ) = l.getD k.val 0)

private def checkTableEq : Bool :=
  (List.finRange 12).all fun j =>
    let ph := getPhase j.val
    decide ((ph.base : ℤ) = UL.paperBaselineNums.getD j.val 0) &&
    (List.finRange 8).all fun tag =>
      checkRowEq (ph.get tag.val) (UL.paperCostRows.getD (j.val * 8 + tag.val) [])

private theorem checkTableEq_true : checkTableEq = true := by decide

theorem getPhase_base_eq (j : Fin 12) :
    ((getPhase j.val).base : ℤ) = UL.paperBaselineNums.getD j.val 0 := by
  have h := List.all_eq_true.mp checkTableEq_true j (List.mem_finRange j)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem getPhase_get_eq (j : Fin 12) (τ : Fin 4) (e : Fin 2) (k : Fin 21) :
    (((getPhase j.val).get (τ.val * 2 + e.val)).get k.val : ℤ) =
      (UL.paperCostRows.getD (j.val * 8 + τ.val * 2 + e.val) []).getD k.val 0 := by
  have h := List.all_eq_true.mp checkTableEq_true j (List.mem_finRange j)
  simp only [Bool.and_eq_true] at h
  let tag : Fin 8 := ⟨τ.val * 2 + e.val, by omega⟩
  have ht := List.all_eq_true.mp h.2 tag (List.mem_finRange tag)
  have hk := List.all_eq_true.mp ht k (List.mem_finRange k)
  simp only [decide_eq_true_eq] at hk
  have hidx : j.val * 8 + tag.val = j.val * 8 + τ.val * 2 + e.val := by
    dsimp [tag]; omega
  simpa [tag, hidx] using hk

theorem paperCostTable_a_eq (j : Fin 12) :
    UL.paperCostTable.a j = ((getPhase j.val).base : ℝ) / 1000000000 := by
  have h : ((getPhase j.val).base : ℝ) = (UL.paperBaselineNums.getD j.val 0 : ℝ) := by
    exact_mod_cast getPhase_base_eq j
  simp only [UL.paperCostTable, UL.paperBaseline, UL.paperCostDenom,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, ← h]
  norm_num

theorem paperCostTable_F_eq (τ : Fin 4) (e : Fin 2) (j : Fin 12) (k : Fin 21) :
    UL.paperCostTable.F τ e j k =
      (((getPhase j.val).get (τ.val * 2 + e.val)).get k.val : ℝ) / 1000000000 := by
  have h : (((getPhase j.val).get (τ.val * 2 + e.val)).get k.val : ℝ) =
      ((UL.paperCostRows.getD (j.val * 8 + τ.val * 2 + e.val) []).getD k.val 0 : ℝ) := by
    exact_mod_cast getPhase_get_eq j τ e k
  simp only [UL.paperCostTable, UL.paperEntry, UL.paperCostDenom,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, ← h]
  norm_num

theorem knotNum_eq_exposureKnot (j : Fin 12) :
    UL.exposureKnot j = (knotNum j.val : ℝ) / 1000 := by
  fin_cases j <;>
    simp only [UL.exposureKnot, UL.exposureKnotsQ, Fin.val_mk, Fin.zero_eta, Fin.val_zero,
      Fin.mk_one, Fin.val_one,
      show knotNum 0 = 0 from rfl, show knotNum 1 = 86 from rfl,
      show knotNum 2 = 180 from rfl, show knotNum 3 = 300 from rfl,
      show knotNum 4 = 430 from rfl, show knotNum 5 = 590 from rfl,
      show knotNum 6 = 785 from rfl, show knotNum 7 = 1000 from rfl,
      show knotNum 8 = 1320 from rfl, show knotNum 9 = 1800 from rfl,
      show knotNum 10 = 2480 from rfl, show knotNum 11 = 3500 from rfl] <;>
    norm_num

theorem knotNum_strictMono {j : Nat} (hj : j < 11) :
    knotNum j < knotNum (j + 1) := by
  have h : ∀ i : Fin 11, knotNum i.val < knotNum (i.val + 1) := by decide
  exact h ⟨j, hj⟩

end UL.Proof_clm_e1
