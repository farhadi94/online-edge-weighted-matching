import Mathlib
import UL.Proof.clm_d_main.H4a_TM2IO

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace UL.Proof_clm_d_main.TM2Prep

open Computability UL.Proof_clm_d_finite_lp UL.Proof_clm_d_main.TM2IO

/-! ## 1. Rational comparison and linear-inequality VM helpers -/

lemma rat_le_div_iff (q : ℚ) (cN : ℤ) (cD : ℕ) (hcD : 0 < cD) :
    q ≤ (cN : ℚ) / (cD : ℚ) ↔ (cD : ℤ) * q.num ≤ cN * (q.den : ℤ) := by
  have hqd : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
  have hcd : (0 : ℚ) < (cD : ℚ) := Nat.cast_pos.mpr hcD
  conv_lhs => rw [← Rat.num_div_den q]
  rw [div_le_div_iff₀ hqd hcd, mul_comm (q.num : ℚ)]
  constructor <;> intro h <;> exact_mod_cast h

lemma div_le_rat_iff (q : ℚ) (cN : ℤ) (cD : ℕ) (hcD : 0 < cD) :
    (cN : ℚ) / (cD : ℚ) ≤ q ↔ cN * (q.den : ℤ) ≤ (cD : ℤ) * q.num := by
  have hqd : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
  have hcd : (0 : ℚ) < (cD : ℚ) := Nat.cast_pos.mpr hcD
  conv_lhs => rw [← Rat.num_div_den q]
  rw [div_le_div_iff₀ hcd hqd, mul_comm (q.num : ℚ)]
  constructor <;> intro h <;> exact_mod_cast h

lemma list_take_succ_getElem' {α : Type*} :
    ∀ (xs : List α) (k : ℕ) (hk : k < xs.length),
      xs.take (k + 1) = xs.take k ++ [xs[k]]
  | [], _, hk => by simp at hk
  | a :: t, 0, _ => by simp
  | a :: t, k + 1, hk => by
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
    exact congrArg (a :: ·) (list_take_succ_getElem' t k (by simpa using hk))

lemma encodeListRat_finLP_append' (a b : List ℚ) :
    ClmDFiniteLP.encodeListRat (a ++ b) =
      ClmDFiniteLP.encodeListRat a ++ ClmDFiniteLP.encodeListRat b := by
  simp [ClmDFiniteLP.encodeListRat, List.flatMap_append]

/-- Set `dst := if ca * mem[a] ≤ cb * mem[b] then 1 else 0`. Uses scratch `sc..sc+2`. -/
def iLinLe (dst a b sc : ℕ) (ca cb : ℤ) : IStmt :=
  .seq (.setConst sc ca) <|
  .seq (.binOp .mul sc sc a) <|
  .seq (.setConst (sc + 1) cb) <|
  .seq (.binOp .mul (sc + 1) (sc + 1) b) <|
  iLe dst sc (sc + 1) (sc + 2)

lemma iLinLe_spec (dst a b sc : ℕ) (ca cb : ℤ)
    (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hd_sc : dst < sc) (ha_sc : a < sc) (hb_sc : b < sc) (hscA : sc + 2 ≤ A)
    (hB1 : 1 ≤ B)
    (hca : ca.natAbs.size + (m a).natAbs.size ≤ B)
    (hcb : cb.natAbs.size + (m b).natAbs.size ≤ B) :
    ∃ m', IExec (iLinLe dst a b sc ca cb) ⟨m, inp, out⟩ ⟨m', inp, out⟩ 7 A B ∧
      m' dst = (if ca * m a ≤ cb * m b then 1 else 0) ∧
      ∀ k, k ≠ dst → ¬ (sc ≤ k ∧ k ≤ sc + 2) → m' k = m k := by
  obtain ⟨m1, h1, hm1, hf1⟩ := step_setConst sc ca m inp out A B (by omega) (by omega)
  have hm1a : m1 a = m a := hf1 a (by omega)
  have hv1 : (VBinOp.mul.eval (m1 sc) (m1 a)).natAbs.size ≤ B := by
    dsimp only [VBinOp.eval]; rw [hm1, hm1a]; exact (size_int_mul_le _ _).trans hca
  obtain ⟨m2, h2, hm2, hf2⟩ := step_binOp .mul sc sc a m1 inp out A B
    (by omega) (by omega) (by omega) hv1
  have hm2' : m2 sc = ca * m a := by rw [hm2]; dsimp only [VBinOp.eval]; rw [hm1, hm1a]
  obtain ⟨m3, h3, hm3, hf3⟩ := step_setConst (sc + 1) cb m2 inp out A B (by omega) (by omega)
  have hm3b : m3 b = m b := (hf3 b (by omega)).trans ((hf2 b (by omega)).trans (hf1 b (by omega)))
  have hv2 : (VBinOp.mul.eval (m3 (sc + 1)) (m3 b)).natAbs.size ≤ B := by
    dsimp only [VBinOp.eval]; rw [hm3, hm3b]; exact (size_int_mul_le _ _).trans hcb
  obtain ⟨m4, h4, hm4, hf4⟩ := step_binOp .mul (sc + 1) (sc + 1) b m3 inp out A B
    (by omega) (by omega) (by omega) hv2
  have hm4' : m4 (sc + 1) = cb * m b := by rw [hm4]; dsimp only [VBinOp.eval]; rw [hm3, hm3b]
  have hm4s : m4 sc = ca * m a := (hf4 sc (by omega)).trans ((hf3 sc (by omega)).trans hm2')
  obtain ⟨m5, h5, hm5, hf5⟩ := iLe_spec dst sc (sc + 1) (sc + 2) ⟨m4, inp, out⟩ A B
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hB1
  refine ⟨m5, (IExec.seq h1 <| IExec.seq h2 <| IExec.seq h3 <| IExec.seq h4 h5).weaken
      (by omega) le_rfl le_rfl,
    by dsimp only at hm5; rw [hm5, hm4s, hm4'],
    fun k hkd hksc => by
      dsimp only at hf5
      rw [hf5 k hkd (by omega), hf4 k (by omega), hf3 k (by omega),
        hf2 k (by omega), hf1 k (by omega)]⟩

/-! ## 2. Tabulated `sec7KappaQ` and `sec7EtaQ` helpers -/

def evalTableSet (den : ℤ) (tn td dflt : ℤ) : List (ℤ × ℤ) → ℤ
  | [] => dflt
  | (hi, val) :: rest => if den * tn ≤ hi * td then val else evalTableSet den tn td dflt rest

def iTableSet (dst nSlot dSlot sc : ℕ) (den dflt : ℤ) : List (ℤ × ℤ) → IStmt
  | [] => .setConst dst dflt
  | (hi, val) :: rest =>
    .seq (iLinLe sc nSlot dSlot (sc + 1) den hi) <|
    .ite sc (.setConst dst val) (iTableSet dst nSlot dSlot sc den dflt rest)

lemma iTableSet_spec (dst nSlot dSlot sc : ℕ) (den dflt : ℤ) (tbl : List (ℤ × ℤ))
    (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hd_sc : dst < sc) (hn_sc : nSlot < sc) (hdn_sc : dSlot < sc) (hscA : sc + 3 ≤ A)
    (hB1 : 1 ≤ B) (hdflt : dflt.natAbs.size ≤ B)
    (hden : den.natAbs.size + (m nSlot).natAbs.size ≤ B)
    (htbl : ∀ p ∈ tbl, p.1.natAbs.size + (m dSlot).natAbs.size ≤ B ∧ p.2.natAbs.size ≤ B) :
    ∃ m', IExec (iTableSet dst nSlot dSlot sc den dflt tbl) ⟨m, inp, out⟩ ⟨m', inp, out⟩
        (1 + 9 * tbl.length) A B ∧
      m' dst = evalTableSet den (m nSlot) (m dSlot) dflt tbl ∧
      ∀ k, k ≠ dst → ¬ (sc ≤ k ∧ k ≤ sc + 3) → m' k = m k := by
  induction tbl generalizing m with
  | nil =>
    obtain ⟨m1, h1, hm1, hf1⟩ := step_setConst dst dflt m inp out A B (by omega) hdflt
    exact ⟨m1, h1, hm1, fun k hkd _ => hf1 k hkd⟩
  | cons p rest ih =>
    rcases p with ⟨hi, val⟩
    have hp := htbl (hi, val) List.mem_cons_self
    dsimp only at hp
    obtain ⟨m1, h1, hm1, hf1⟩ := iLinLe_spec sc nSlot dSlot (sc + 1) den hi m inp out A B
      (by omega) (by omega) (by omega) (by omega) hB1 hden hp.1
    have hm1n : m1 nSlot = m nSlot := hf1 nSlot (by omega) (by omega)
    have hm1d : m1 dSlot = m dSlot := hf1 dSlot (by omega) (by omega)
    simp only [iTableSet, evalTableSet, List.length_cons]
    by_cases hle : den * m nSlot ≤ hi * m dSlot
    · obtain ⟨m2, h2, hm2, hf2⟩ := step_setConst dst val m1 inp out A B (by omega) hp.2
      have hite := IExec.ite_true (cond := sc)
        (f := iTableSet dst nSlot dSlot sc den dflt rest)
        (by omega) (by dsimp only; rw [hm1, if_pos hle]; omega) h2
      refine ⟨m2, (IExec.seq h1 hite).weaken (by omega) le_rfl le_rfl,
        by rw [hm2, if_pos hle],
        fun k hkd hksc => (hf2 k hkd).trans (hf1 k (by omega) (by omega))⟩
    · obtain ⟨m2, h2, hm2, hf2⟩ := ih m1 (by rwa [hm1n])
        (fun q hq => by rw [hm1d]; exact htbl q (List.mem_cons_of_mem _ hq))
      have hite := IExec.ite_false (cond := sc) (t := .setConst dst val)
        (by omega) (by dsimp only; rw [hm1, if_neg hle]) h2
      refine ⟨m2, (IExec.seq h1 hite).weaken (by omega) le_rfl le_rfl,
        by rw [hm2, hm1n, hm1d, if_neg hle],
        fun k hkd hksc => (hf2 k hkd hksc).trans (hf1 k (by omega) (by omega))⟩

def kappaTable : List (ℤ × ℤ) :=
  [(20, 630), (50, 670), (80, 700), (110, 735), (150, 755), (200, 770), (245, 790)]

def iComputeKappaNum : IStmt :=
  iTableSet 10 5 6 50 1000 800 kappaTable

lemma evalKappaTable_eq (t : ℚ) :
    (evalTableSet 1000 t.num (t.den : ℤ) 800 kappaTable : ℚ) / 1000 = sec7KappaQ t ∧
    (evalTableSet 1000 t.num (t.den : ℤ) 800 kappaTable).natAbs < 1024 := by
  have hc : ∀ (hi : ℤ), (1000 * t.num ≤ hi * (t.den : ℤ)) ↔ t ≤ (hi : ℚ) / 1000 := fun hi => by
    simpa using (rat_le_div_iff t hi 1000 (by omega)).symm
  simp only [kappaTable, evalTableSet, hc, sec7KappaQ, sec7BandOfQ]
  norm_num [sec7Table]
  split_ifs <;> norm_num [sec7Table]

lemma iComputeKappaNum_spec (t : ℚ) (m : ℕ → ℤ) (inp out : List Γ') (S A B : ℕ)
    (htn : m 5 = t.num) (htd : m 6 = (t.den : ℤ))
    (ht_sz : t.num.natAbs.size + t.den.size ≤ S)
    (hA : 53 ≤ A) (hB : S + 12 ≤ B) :
    ∃ m', IExec iComputeKappaNum ⟨m, inp, out⟩ ⟨m', inp, out⟩ 64 A B ∧
      (m' 10 : ℚ) / 1000 = sec7KappaQ t ∧ (m' 10).natAbs.size ≤ 10 ∧
      ∀ k, k ≠ 10 → ¬ (50 ≤ k ∧ k ≤ 53) → m' k = m k := by
  have h1000 : (1000 : ℤ).natAbs.size ≤ 10 := Nat.size_le.mpr (by decide)
  have h800 : (800 : ℤ).natAbs.size ≤ 10 := Nat.size_le.mpr (by decide)
  have htbl : ∀ p ∈ kappaTable,
      p.1.natAbs.size + (m 6).natAbs.size ≤ B ∧ p.2.natAbs.size ≤ B := by
    intro p hp
    have hps : p.1.natAbs.size ≤ 10 ∧ p.2.natAbs.size ≤ 10 := by
      simp only [kappaTable, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨Nat.size_le.mpr (by decide), Nat.size_le.mpr (by decide)⟩
    rw [htd, Int.natAbs_natCast]; omega
  obtain ⟨m', hex, hm', hfr⟩ := iTableSet_spec 10 5 6 50 1000 800 kappaTable m inp out A B
    (by omega) (by omega) (by omega) hA (by omega) (by omega)
    (by rw [htn]; omega) htbl
  rw [htn, htd] at hm'
  obtain ⟨heq, hlt⟩ := evalKappaTable_eq t
  exact ⟨m', hex, by rw [hm']; exact heq,
    by rw [hm']; exact Nat.size_le.mpr (by omega), hfr⟩

def evalTableEmit (den tn td : ℤ) (dflt : List Γ') : List (ℤ × List Γ') → List Γ'
  | [] => dflt
  | (hi, gs) :: rest => if den * tn ≤ hi * td then gs else evalTableEmit den tn td dflt rest

def iTableEmit (nSlot dSlot sc : ℕ) (den : ℤ) (dflt : List Γ') : List (ℤ × List Γ') → IStmt
  | [] => iEmitList dflt
  | (hi, gs) :: rest =>
    .seq (iLinLe sc nSlot dSlot (sc + 1) den hi) <|
    .ite sc (iEmitList gs) (iTableEmit nSlot dSlot sc den dflt rest)

lemma iTableEmit_spec (nSlot dSlot sc : ℕ) (den : ℤ) (dflt : List Γ')
    (tbl : List (ℤ × List Γ')) (Lmax : ℕ)
    (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hn_sc : nSlot < sc) (hdn_sc : dSlot < sc) (hscA : sc + 3 ≤ A)
    (hB1 : 1 ≤ B) (hdflt : dflt.length ≤ Lmax)
    (hden : den.natAbs.size + (m nSlot).natAbs.size ≤ B)
    (htbl : ∀ p ∈ tbl, p.1.natAbs.size + (m dSlot).natAbs.size ≤ B ∧ p.2.length ≤ Lmax) :
    ∃ m', IExec (iTableEmit nSlot dSlot sc den dflt tbl) ⟨m, inp, out⟩
        ⟨m', inp, out ++ evalTableEmit den (m nSlot) (m dSlot) dflt tbl⟩
        (Lmax + 1 + 9 * tbl.length) A B ∧
      ∀ k, ¬ (sc ≤ k ∧ k ≤ sc + 3) → m' k = m k := by
  induction tbl generalizing m with
  | nil =>
    exact ⟨m, (iEmitList_spec dflt ⟨m, inp, out⟩ A B).weaken (by simp; omega) le_rfl le_rfl,
      fun _ _ => rfl⟩
  | cons p rest ih =>
    rcases p with ⟨hi, gs⟩
    have hp := htbl (hi, gs) List.mem_cons_self
    dsimp only at hp
    obtain ⟨m1, h1, hm1, hf1⟩ := iLinLe_spec sc nSlot dSlot (sc + 1) den hi m inp out A B
      (by omega) (by omega) (by omega) (by omega) hB1 hden hp.1
    have hm1n : m1 nSlot = m nSlot := hf1 nSlot (by omega) (by omega)
    have hm1d : m1 dSlot = m dSlot := hf1 dSlot (by omega) (by omega)
    simp only [iTableEmit, evalTableEmit, List.length_cons]
    by_cases hle : den * m nSlot ≤ hi * m dSlot
    · have h2 := iEmitList_spec gs ⟨m1, inp, out⟩ A B
      have hite := IExec.ite_true (cond := sc)
        (f := iTableEmit nSlot dSlot sc den dflt rest)
        (by omega) (by dsimp only; rw [hm1, if_pos hle]; omega) h2
      refine ⟨m1, ((IExec.seq h1 hite).weaken (by omega) le_rfl le_rfl).eq_out ?_,
        fun k hk => hf1 k (by omega) (by omega)⟩
      dsimp only; rw [if_pos hle]
    · obtain ⟨m2, h2, hf2⟩ := ih m1 (by rwa [hm1n])
        (fun q hq => by rw [hm1d]; exact htbl q (List.mem_cons_of_mem _ hq))
      have hite := IExec.ite_false (cond := sc) (t := iEmitList gs)
        (by omega) (by dsimp only; rw [hm1, if_neg hle]) h2
      refine ⟨m2, ((IExec.seq h1 hite).weaken (by omega) le_rfl le_rfl).eq_out ?_,
        fun k hk => (hf2 k hk).trans (hf1 k (by omega) (by omega))⟩
      rw [hm1n, hm1d, if_neg hle]

def etaTable : List (ℤ × List Γ') :=
  [(2, ClmDControls.encodeRat (60 / 100)),
   (5, ClmDControls.encodeRat (45 / 100)),
   (8, ClmDControls.encodeRat (30 / 100))]

def iEmitEta : IStmt :=
  iTableEmit 5 6 50 100 (ClmDControls.encodeRat 0) etaTable

def etaLenMax : ℕ :=
  (ClmDControls.encodeRat 0).length +
  (ClmDControls.encodeRat (60 / 100)).length +
  (ClmDControls.encodeRat (45 / 100)).length +
  (ClmDControls.encodeRat (30 / 100)).length

lemma iEmitEta_spec (t : ℚ) (m : ℕ → ℤ) (inp out : List Γ') (S A B : ℕ)
    (htn : m 5 = t.num) (htd : m 6 = (t.den : ℤ))
    (ht_sz : t.num.natAbs.size + t.den.size ≤ S)
    (hA : 53 ≤ A) (hB : S + 10 ≤ B) :
    ∃ m', IExec iEmitEta ⟨m, inp, out⟩
        ⟨m', inp, out ++ ClmDControls.encodeRat (sec7EtaQ t)⟩ (etaLenMax + 30) A B ∧
      ∀ k, ¬ (50 ≤ k ∧ k ≤ 53) → m' k = m k := by
  have h100 : (100 : ℤ).natAbs.size ≤ 7 := Nat.size_le.mpr (by decide)
  have hlen0 : (ClmDControls.encodeRat 0).length ≤ etaLenMax := by
    dsimp only [etaLenMax]; omega
  have htbl : ∀ p ∈ etaTable,
      p.1.natAbs.size + (m 6).natAbs.size ≤ B ∧ p.2.length ≤ etaLenMax := by
    intro p hp
    simp only [etaTable, List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [htd, Int.natAbs_natCast]
    rcases hp with rfl | rfl | rfl
    · exact ⟨by have : (2 : ℤ).natAbs.size ≤ 4 := Nat.size_le.mpr (by decide); dsimp only; omega,
             by dsimp only [etaLenMax]; omega⟩
    · exact ⟨by have : (5 : ℤ).natAbs.size ≤ 4 := Nat.size_le.mpr (by decide); dsimp only; omega,
             by dsimp only [etaLenMax]; omega⟩
    · exact ⟨by have : (8 : ℤ).natAbs.size ≤ 4 := Nat.size_le.mpr (by decide); dsimp only; omega,
             by dsimp only [etaLenMax]; omega⟩
  obtain ⟨m', hex, hfr⟩ := iTableEmit_spec 5 6 50 100 (ClmDControls.encodeRat 0) etaTable etaLenMax
    m inp out A B (by omega) (by omega) hA (by omega) hlen0 (by rw [htn]; omega) htbl
  have hev : evalTableEmit 100 (m 5) (m 6) (ClmDControls.encodeRat 0) etaTable =
      ClmDControls.encodeRat (sec7EtaQ t) := by
    rw [htn, htd, sec7EtaQ_eq_cases]
    have hc : ∀ hi : ℤ, (100 * t.num ≤ hi * (t.den : ℤ)) ↔ t ≤ (hi : ℚ) / 100 := fun hi => by
      simpa using (rat_le_div_iff t hi 100 (by omega)).symm
    simp only [etaTable, evalTableEmit, hc]
    norm_num
    split_ifs <;> rfl
  exact ⟨m', (hex.weaken (by simp only [etaTable, List.length_cons, List.length_nil]; omega)
    le_rfl le_rfl).eq_out (by rw [hev]), hfr⟩

/-! ## 3. `iComputeHasBig`, `iEmitBase`, `iEmitTagBlock`, `iEmitTagList`, `iEmitWrapped` -/

def iHasBigBody : IStmt :=
  .seq (iLoadRat 22 23 1 20 50) <|
  .seq (iLinLe 26 22 23 50 50 33) <|
  iIfZero 26 (.setConst 9 1)

/-- Set slot `9 := if ∃ q ∈ dList, sec7MQ < q then 1 else 0`.
Reads `len` from `0`, `dBase = 100` from `1`. Modifies only `{9} ∪ [20, 64]`. -/
def iComputeHasBig : IStmt :=
  .seq (.setConst 9 0) (iForRange 20 0 21 iHasBigBody)

lemma iComputeHasBig_spec (dList : List ℚ) (m : ℕ → ℤ) (inp out : List Γ') (S A B : ℕ)
    (hm0 : m 0 = (dList.length : ℤ)) (hm1 : m 1 = (100 : ℤ))
    (hm_d : ∀ (u : ℕ) (hu : u < dList.length),
      m (100 + 2 * u) = (dList[u]).num ∧ m (100 + 2 * u + 1) = ((dList[u]).den : ℤ))
    (hd_sz : ∀ q ∈ dList, q.num.natAbs.size + q.den.size ≤ S)
    (hA : 100 + 2 * dList.length ≤ A) (hBA : A.size ≤ B) (hB : S + 10 ≤ B) :
    ∃ m', IExec iComputeHasBig ⟨m, inp, out⟩ ⟨m', inp, out⟩ (4 + 20 * dList.length) A B ∧
      m' 9 = (if ∃ q ∈ dList, sec7MQ < q then 1 else 0) ∧
      ∀ k, k ≠ 9 → ¬ (20 ≤ k ∧ k ≤ 64) → m' k = m k := by
  have h50 : (50 : ℤ).natAbs.size ≤ 6 := Nat.size_le.mpr (by decide)
  have h33 : (33 : ℤ).natAbs.size ≤ 6 := Nat.size_le.mpr (by decide)
  have hlen_sz : dList.length.size ≤ B :=
    (size_mono (show dList.length ≤ A by omega)).trans hBA
  obtain ⟨m0, h0, hm0_9, hf0⟩ := step_setConst 9 0 m inp out A B (by omega) (by simp)
  let Inv : ℕ → VMState → Prop := fun k vm =>
    vm.inp = inp ∧ vm.out = out ∧
    vm.mem 9 = (if ∃ q ∈ dList.take k, sec7MQ < q then 1 else 0) ∧
    ∀ a, a ≠ 9 → ¬ (20 ≤ a ∧ a ≤ 64) → vm.mem a = m a
  obtain ⟨st', hloop, _, _, _, hi', ho', hm9', hfr'⟩ :=
    iForRange_spec_vm 20 0 21 iHasBigBody ⟨m0, inp, out⟩ dList.length 16 A B
      ((hf0 0 (by omega)).trans hm0)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (max_le hlen_sz (by omega)) Inv
      (fun k s1 s2 hi ho hfm ⟨a, b, c, d⟩ =>
        ⟨hi ▸ a, ho ▸ b, (hfm 9 (by omega) (by omega)).symm.trans c,
         fun x hx9 hxs => (hfm x (by omega) (by omega)).symm.trans (d x hx9 hxs)⟩)
      ⟨rfl, rfl, by dsimp only; simp [hm0_9], fun a ha9 _ => hf0 a ha9⟩
      (fun k s1 hk hs20 hs0 ⟨hi, ho, h9, hfr⟩ => by
        let q : ℚ := dList[k]
        have hq_sz := hd_sz q (List.getElem_mem hk)
        obtain ⟨a1, e1, ha1n, ha1d, fa1⟩ := iLoadRat_spec 22 23 1 20 50 100 k
          s1.mem s1.inp s1.out A B ((hfr 1 (by omega) (by omega)).trans hm1) hs20
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) hBA
        have ha1n' : a1 22 = q.num :=
          ha1n.trans ((hfr (100 + 2 * k) (by omega) (by omega)).trans (hm_d k hk).1)
        have ha1d' : a1 23 = (q.den : ℤ) :=
          ha1d.trans ((hfr (100 + 2 * k + 1) (by omega) (by omega)).trans (hm_d k hk).2)
        obtain ⟨a2, e2, ha2, fa2⟩ := iLinLe_spec 26 22 23 50 50 33 a1 s1.inp s1.out A B
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [ha1n']; omega) (by rw [ha1d', Int.natAbs_natCast]; omega)
        have hle_iff : (50 : ℤ) * q.num ≤ 33 * (q.den : ℤ) ↔ q ≤ sec7MQ := by
          have h := rat_le_div_iff q 33 50 (by omega)
          have hM : ((33 : ℤ) : ℚ) / ((50 : ℕ) : ℚ) = sec7MQ := by norm_num [sec7MQ]
          rw [hM] at h; exact h.symm
        have ha2' : a2 26 = if q ≤ sec7MQ then 1 else 0 := by
          rw [ha2, ha1n', ha1d']
          by_cases h : q ≤ sec7MQ
          · rw [if_pos (hle_iff.mpr h), if_pos h]
          · rw [if_neg (fun h' => h (hle_iff.mp h')), if_neg h]
        have ha2_9 : a2 9 = s1.mem 9 :=
          (fa2 9 (by omega) (by omega)).trans
            (fa1 9 (by omega) (by omega) (by omega) (by omega))
        have hstep3 : ∃ a3,
            IExec (iIfZero 26 (.setConst 9 1)) ⟨a2, s1.inp, s1.out⟩
              ⟨a3, s1.inp, s1.out⟩ 2 A B ∧
            a3 9 = (@ite _ (∃ x ∈ dList.take (k + 1), sec7MQ < x) (Classical.propDecidable _) 1 0) ∧
            ∀ a, a ≠ 9 → a3 a = a2 a := by
          have htk : (∃ x ∈ dList.take (k + 1), sec7MQ < x) ↔
              (∃ x ∈ dList.take k, sec7MQ < x) ∨ sec7MQ < q := by
            rw [list_take_succ_getElem' dList k hk]
            simp only [List.mem_append, List.mem_singleton, q]
            constructor
            · rintro ⟨x, hx | rfl, hlt⟩
              · exact Or.inl ⟨x, hx, hlt⟩
              · exact Or.inr hlt
            · rintro (⟨x, hx, hlt⟩ | hlt)
              · exact ⟨x, Or.inl hx, hlt⟩
              · exact ⟨dList[k], Or.inr rfl, hlt⟩
          by_cases hle : q ≤ sec7MQ
          · have hnot : ¬ sec7MQ < q := not_lt.mpr hle
            refine ⟨a2, iIfZero_false (by omega)
                (by dsimp only; rw [ha2', if_pos hle]; omega), ?_, fun _ _ => rfl⟩
            rw [ha2_9, h9]
            by_cases hex : ∃ x ∈ dList.take k, sec7MQ < x
            · rw [if_pos hex, if_pos (htk.mpr (Or.inl hex))]
            · rw [if_neg hex, if_neg (fun h => (htk.mp h).elim hex hnot)]
          · have hgt : sec7MQ < q := lt_of_not_ge hle
            obtain ⟨a3, e3, ha3, fa3⟩ := step_setConst 9 1 a2 s1.inp s1.out A B (by omega)
              (size_const_le (c := 1) (by decide) (by omega))
            refine ⟨a3, iIfZero_true (by omega)
                (by dsimp only; rw [ha2', if_neg hle]) e3, ?_, fa3⟩
            rw [ha3, if_pos (htk.mpr (Or.inr hgt))]
        obtain ⟨a3, e3, ha3_9, fa3⟩ := hstep3
        have hfr3 : ∀ a, a ≠ 9 → a ≠ 22 → a ≠ 23 → a ≠ 26 → ¬ (50 ≤ a ∧ a ≤ 52) →
            a3 a = s1.mem a := fun a h9' h22 h23 h26 hs =>
          (fa3 a h9').trans ((fa2 a h26 hs).trans (fa1 a h22 h23 (by omega) (by omega)))
        refine ⟨⟨a3, s1.inp, s1.out⟩,
          (IExec.seq e1 (IExec.seq e2 e3)).weaken (by omega) le_rfl le_rfl,
          (hfr3 20 (by omega) (by omega) (by omega) (by omega) (by omega)).trans hs20,
          (hfr3 0 (by omega) (by omega) (by omega) (by omega) (by omega)).trans hs0,
          hi, ho, by dsimp only; rw [ha3_9]; congr 1,
          fun a ha9 has =>
            (hfr3 a ha9 (by omega) (by omega) (by omega) (by omega)).trans (hfr a ha9 has)⟩)
  cases st'
  dsimp only at hi' ho' hm9' hfr'
  rw [hi', ho'] at hloop
  rw [List.take_length] at hm9'
  exact ⟨_, (IExec.seq h0 hloop).weaken (by omega) le_rfl le_rfl, hm9', hfr'⟩

def iEmitBaseBody : IStmt :=
  .seq (iLoadRat 22 23 1 20 50) (iEmitFinLPRat 22 23 50)

/-- Emit `ClmDFiniteLP.encodeListRat dList ++ [.blank] ++ encodeNatΓ' vIdx ++ [.blank]`.
Modifies only `[20, 64]`. -/
def iEmitBase : IStmt :=
  .seq (iForRange 20 0 21 iEmitBaseBody) <|
  .seq (.emit .blank) <|
  .seq (iEmitNat 4 50) <|
  .emit .blank

lemma iEmitBase_spec (dList : List ℚ) (vIdx : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (S A B : ℕ)
    (hm0 : m 0 = (dList.length : ℤ)) (hm1 : m 1 = (100 : ℤ)) (hm4 : m 4 = (vIdx : ℤ))
    (hv : vIdx < dList.length)
    (hm_d : ∀ (u : ℕ) (hu : u < dList.length),
      m (100 + 2 * u) = (dList[u]).num ∧ m (100 + 2 * u + 1) = ((dList[u]).den : ℤ))
    (hd_sz : ∀ q ∈ dList, q.num.natAbs.size + q.den.size ≤ S)
    (hA : 100 + 2 * dList.length ≤ A) (hBA : A.size ≤ B) (hB : S + 10 ≤ B) :
    ∃ m', IExec iEmitBase ⟨m, inp, out⟩
        ⟨m', inp, out ++ (ClmDFiniteLP.encodeListRat dList ++ [Γ'.blank] ++
          ClmDFiniteLP.encodeNatΓ' vIdx ++ [Γ'.blank])⟩
        (20 + dList.length * (12 * S + 70) + 12 * vIdx.size) A B ∧
      ∀ k, ¬ (20 ≤ k ∧ k ≤ 64) → m' k = m k := by
  have hlen_sz : dList.length.size ≤ B :=
    (size_mono (show dList.length ≤ A by omega)).trans hBA
  have hv_sz : vIdx.size ≤ B := (size_mono (show vIdx ≤ A by omega)).trans hBA
  let Inv : ℕ → VMState → Prop := fun k vm =>
    vm.inp = inp ∧ vm.out = out ++ ClmDFiniteLP.encodeListRat (dList.take k) ∧
    ∀ a, ¬ (20 ≤ a ∧ a ≤ 64) → vm.mem a = m a
  obtain ⟨st1, h1, _, _, _, hi1, ho1, hfr1⟩ :=
    iForRange_spec_vm 20 0 21 iEmitBaseBody ⟨m, inp, out⟩ dList.length (12 * S + 66) A B
      hm0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (max_le hlen_sz (by omega)) Inv
      (fun k s1 s2 hi ho hfm ⟨a, b, c⟩ =>
        ⟨hi ▸ a, ho ▸ b, fun x hx => (hfm x (by omega) (by omega)).symm.trans (c x hx)⟩)
      ⟨rfl, by simp [ClmDFiniteLP.encodeListRat], fun _ _ => rfl⟩
      (fun k s1 hk hs20 hs0 ⟨hi, ho, hfr⟩ => by
        let q : ℚ := dList[k]
        have hq_sz := hd_sz q (List.getElem_mem hk)
        obtain ⟨a1, e1, ha1n, ha1d, fa1⟩ := iLoadRat_spec 22 23 1 20 50 100 k
          s1.mem s1.inp s1.out A B ((hfr 1 (by omega)).trans hm1) hs20
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) hBA
        have ha1n' : a1 22 = q.num :=
          ha1n.trans ((hfr (100 + 2 * k) (by omega)).trans (hm_d k hk).1)
        have ha1d' : a1 23 = (q.den : ℤ) :=
          ha1d.trans ((hfr (100 + 2 * k + 1) (by omega)).trans (hm_d k hk).2)
        obtain ⟨a2, e2, fa2⟩ := iEmitFinLPRat_spec 22 23 50 a1 s1.inp s1.out q A B
          ha1n' ha1d' (by omega) (by omega) (by omega) (by omega)
        have hfr2 : ∀ a, a ≠ 22 → a ≠ 23 → ¬ (50 ≤ a ∧ a ≤ 54) → a2 a = s1.mem a :=
          fun a h22 h23 hs => (fa2 a hs).trans (fa1 a h22 h23 (by omega) (by omega))
        have hout' : s1.out ++ ClmDFiniteLP.encodeRat q =
            out ++ ClmDFiniteLP.encodeListRat (dList.take (k + 1)) := by
          rw [ho, list_take_succ_getElem' dList k hk, encodeListRat_finLP_append']
          simp [ClmDFiniteLP.encodeListRat, q, List.append_assoc]
        refine ⟨⟨a2, s1.inp, s1.out ++ ClmDFiniteLP.encodeRat q⟩,
          (IExec.seq e1 e2).weaken (by omega) le_rfl le_rfl,
          (hfr2 20 (by omega) (by omega) (by omega)).trans hs20,
          (hfr2 0 (by omega) (by omega) (by omega)).trans hs0,
          hi, hout',
          fun a ha => (hfr2 a (by omega) (by omega) (by omega)).trans (hfr a ha)⟩)
  rw [List.take_length] at ho1
  have h2 := IExec.emit .blank st1 A B
  obtain ⟨m3, h3, hf3⟩ := iEmitNat_spec 4 50 { st1 with out := st1.out ++ [.blank] } vIdx A B
    (by dsimp only; exact (hfr1 4 (by omega)).trans hm4)
    (Or.inl (by omega)) (by omega) (by omega) (max_le hv_sz (by omega))
  have h4 := IExec.emit .blank
    ⟨m3, st1.inp, st1.out ++ [.blank] ++ ClmDFiniteLP.encodeNatΓ' vIdx⟩ A B
  have hall := IExec.seq h1 <| IExec.seq h2 <| IExec.seq h3 h4
  dsimp only at hall
  rw [hi1, ho1] at hall
  refine ⟨m3, (hall.weaken (by nlinarith) le_rfl le_rfl).eq_out (by simp [List.append_assoc]),
    fun k hk => (hf3 k (by omega)).trans (hfr1 k hk)⟩

/-- Set `(20, 21) := (yn, yd)` representing `y` for `tag ∈ {0, 1, 2, else}`. -/
def iSetTagY (tag : ℕ) : IStmt :=
  if tag = 0 then
    .seq (.copy 20 5) (.copy 21 6)
  else if tag = 1 then
    .seq (.setConst 25 50) <|
    .seq (.binOp .mul 20 25 5) <|
    .seq (.binOp .mul 21 25 6) <|
    .seq (.setConst 25 33) <|
    .seq (.binOp .mul 25 25 6) <|
    .binOp .add 20 20 25
  else if tag = 2 then
    .seq (.setConst 20 17) (.setConst 21 50)
  else
    .seq (.setConst 20 1) (.setConst 21 1)

def tagY (t : ℚ) (tag : ℕ) : ℚ :=
  if tag = 0 then t else if tag = 1 then t + 33 / 50 else if tag = 2 then 17 / 50 else 1

lemma iSetTagY_spec (tag : ℕ) (t : ℚ) (m : ℕ → ℤ) (inp out : List Γ') (S A B : ℕ)
    (htn : m 5 = t.num) (htd : m 6 = (t.den : ℤ))
    (ht_sz : t.num.natAbs.size + t.den.size ≤ S)
    (hA : 30 ≤ A) (hB : S + 10 ≤ B) :
    ∃ (m' : ℕ → ℤ) (yn : ℤ) (yd : ℕ),
      IExec (iSetTagY tag) ⟨m, inp, out⟩ ⟨m', inp, out⟩ 6 A B ∧
      0 < yd ∧ m' 20 = yn ∧ m' 21 = (yd : ℤ) ∧
      (yn : ℚ) / (yd : ℚ) = tagY t tag ∧
      yn.natAbs.size ≤ S + 7 ∧ yd.size ≤ S + 6 ∧
      ∀ k, ¬ (20 ≤ k ∧ k ≤ 25) → m' k = m k := by
  have htd_pos : 0 < t.den := Nat.pos_of_ne_zero t.den_nz
  have h50 : (50 : ℤ).natAbs.size ≤ 6 := Nat.size_le.mpr (by decide)
  have h33 : (33 : ℤ).natAbs.size ≤ 6 := Nat.size_le.mpr (by decide)
  have h17 : (17 : ℤ).natAbs.size ≤ 5 := Nat.size_le.mpr (by decide)
  have h1 : (1 : ℤ).natAbs.size ≤ 1 := Nat.size_le.mpr (by decide)
  unfold iSetTagY tagY
  by_cases h0 : tag = 0
  · rw [if_pos h0, if_pos h0]
    obtain ⟨m1, e1, hm1, f1⟩ := step_copy 20 5 m inp out A B (by omega) (by omega)
    obtain ⟨m2, e2, hm2, f2⟩ := step_copy 21 6 m1 inp out A B (by omega) (by omega)
    refine ⟨m2, t.num, t.den, (IExec.seq e1 e2).weaken (by omega) le_rfl le_rfl, htd_pos,
      (f2 20 (by omega)).trans (hm1.trans htn),
      hm2.trans ((f1 6 (by omega)).trans htd),
      Rat.num_div_den t, by omega, by omega,
      fun k hk => (f2 k (by omega)).trans (f1 k (by omega))⟩
  · rw [if_neg h0, if_neg h0]
    by_cases ht1 : tag = 1
    · rw [if_pos ht1, if_pos ht1]
      have hs50n : ((50 : ℤ) * t.num).natAbs.size ≤ S + 6 :=
        (size_int_mul_le 50 t.num).trans (by omega)
      have hs50d : ((50 : ℤ) * (t.den : ℤ)).natAbs.size ≤ S + 6 := by
        have := size_int_mul_le 50 (t.den : ℤ); rw [Int.natAbs_natCast] at this; omega
      have hs33d : ((33 : ℤ) * (t.den : ℤ)).natAbs.size ≤ S + 6 := by
        have := size_int_mul_le 33 (t.den : ℤ); rw [Int.natAbs_natCast] at this; omega
      have hsadd : ((50 : ℤ) * t.num + 33 * (t.den : ℤ)).natAbs.size ≤ S + 7 :=
        (size_int_add_le _ _).trans (by omega)
      obtain ⟨m1, e1, hm1, f1⟩ := step_setConst 25 50 m inp out A B (by omega) (by omega)
      have hm1_5 : m1 5 = t.num := (f1 5 (by omega)).trans htn
      obtain ⟨m2, e2, hm2, f2⟩ := step_binOp .mul 20 25 5 m1 inp out A B
        (by omega) (by omega) (by omega)
        (by dsimp only [VBinOp.eval]; rw [hm1, hm1_5]; omega)
      have hm2' : m2 20 = 50 * t.num := by rw [hm2]; dsimp only [VBinOp.eval]; rw [hm1, hm1_5]
      have hm2_25 : m2 25 = 50 := (f2 25 (by omega)).trans hm1
      have hm2_6 : m2 6 = (t.den : ℤ) := (f2 6 (by omega)).trans ((f1 6 (by omega)).trans htd)
      obtain ⟨m3, e3, hm3, f3⟩ := step_binOp .mul 21 25 6 m2 inp out A B
        (by omega) (by omega) (by omega)
        (by dsimp only [VBinOp.eval]; rw [hm2_25, hm2_6]; omega)
      have hm3' : m3 21 = ((50 * t.den : ℕ) : ℤ) := by
        rw [hm3]; dsimp only [VBinOp.eval]; rw [hm2_25, hm2_6]; push_cast; rfl
      obtain ⟨m4, e4, hm4, f4⟩ := step_setConst 25 33 m3 inp out A B (by omega) (by omega)
      have hm4_6 : m4 6 = (t.den : ℤ) := (f4 6 (by omega)).trans ((f3 6 (by omega)).trans hm2_6)
      obtain ⟨m5, e5, hm5, f5⟩ := step_binOp .mul 25 25 6 m4 inp out A B
        (by omega) (by omega) (by omega)
        (by dsimp only [VBinOp.eval]; rw [hm4, hm4_6]; omega)
      have hm5' : m5 25 = 33 * (t.den : ℤ) := by
        rw [hm5]; dsimp only [VBinOp.eval]; rw [hm4, hm4_6]
      have hm5_20 : m5 20 = 50 * t.num :=
        (f5 20 (by omega)).trans ((f4 20 (by omega)).trans ((f3 20 (by omega)).trans hm2'))
      obtain ⟨m6, e6, hm6, f6⟩ := step_binOp .add 20 20 25 m5 inp out A B
        (by omega) (by omega) (by omega)
        (by dsimp only [VBinOp.eval]; rw [hm5_20, hm5']; omega)
      have hrat : ((50 * t.num + 33 * (t.den : ℤ) : ℤ) : ℚ) / ((50 * t.den : ℕ) : ℚ) =
          t + 33 / 50 := by
        have hd0 : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
        conv_rhs => rw [← Rat.num_div_den t]
        push_cast
        rw [div_add_div _ _ hd0 (by norm_num : (50 : ℚ) ≠ 0)]
        ring
      have hyd_sz : (50 * t.den).size ≤ S + 6 := by
        have : ((50 : ℤ) * (t.den : ℤ)).natAbs = 50 * t.den := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]; rfl
        rwa [← this]
      refine ⟨m6, 50 * t.num + 33 * (t.den : ℤ), 50 * t.den,
        (IExec.seq e1 <| IExec.seq e2 <| IExec.seq e3 <| IExec.seq e4 <| IExec.seq e5 e6).weaken
          (by omega) le_rfl le_rfl,
        by omega,
        by rw [hm6]; dsimp only [VBinOp.eval]; rw [hm5_20, hm5'],
        (f6 21 (by omega)).trans ((f5 21 (by omega)).trans ((f4 21 (by omega)).trans hm3')),
        hrat, hsadd, hyd_sz,
        fun k hk => by
          rw [f6 k (by omega), f5 k (by omega), f4 k (by omega), f3 k (by omega),
            f2 k (by omega), f1 k (by omega)]⟩
    · rw [if_neg ht1, if_neg ht1]
      by_cases ht2 : tag = 2
      · rw [if_pos ht2, if_pos ht2]
        obtain ⟨m1, e1, hm1, f1⟩ := step_setConst 20 17 m inp out A B (by omega) (by omega)
        obtain ⟨m2, e2, hm2, f2⟩ := step_setConst 21 50 m1 inp out A B (by omega) (by omega)
        refine ⟨m2, 17, 50, (IExec.seq e1 e2).weaken (by omega) le_rfl le_rfl, by omega,
          (f2 20 (by omega)).trans hm1, hm2, by norm_num, by omega,
          by have : (50 : ℕ).size ≤ 6 := Nat.size_le.mpr (by decide); omega,
          fun k hk => (f2 k (by omega)).trans (f1 k (by omega))⟩
      · rw [if_neg ht2, if_neg ht2]
        obtain ⟨m1, e1, hm1, f1⟩ := step_setConst 20 1 m inp out A B (by omega) (by omega)
        obtain ⟨m2, e2, hm2, f2⟩ := step_setConst 21 1 m1 inp out A B (by omega) (by omega)
        refine ⟨m2, 1, 1, (IExec.seq e1 e2).weaken (by omega) le_rfl le_rfl, by omega,
          (f2 20 (by omega)).trans hm1, hm2, by norm_num, by omega,
          by have : (1 : ℕ).size ≤ 1 := Nat.size_le.mpr (by decide); omega,
          fun k hk => (f2 k (by omega)).trans (f1 k (by omega))⟩

def iTagBlockBody : IStmt :=
  .seq (.binOp .mul 25 20 23) <|
  .seq (.setConst 26 20) <|
  .seq (.binOp .mul 26 21 26) <|
  .seq (.binOp .mul 27 5 26) <|
  .seq (.binOp .mul 28 25 6) <|
  .seq (iLe 29 27 28 30) <|
  .ite 29 (iEmitRatPair 5 6 50) (iEmitRatPair 25 26 50)

/-- Emit `ClmDFiniteLP.encodeListRat ((List.range 21).map (tagControlVal t tag))`.
Reads `(t.num, t.den)` from `(5, 6)`. Modifies only `[20, 64]`. -/
def iEmitTagBlock (tag : ℕ) : IStmt :=
  .seq (iSetTagY tag) <|
  .seq (.setConst 22 21) <|
  iForRange 23 22 24 iTagBlockBody

lemma iEmitTagBlock_spec (tag : ℕ) (t : ℚ) (m : ℕ → ℤ) (inp out : List Γ') (S A B : ℕ)
    (htn : m 5 = t.num) (htd : m 6 = (t.den : ℤ))
    (ht_sz : t.num.natAbs.size + t.den.size ≤ S)
    (hA : 64 ≤ A) (hB : 2 * S + 40 ≤ B) :
    ∃ m', IExec (iEmitTagBlock tag) ⟨m, inp, out⟩
        ⟨m', inp, out ++ ClmDFiniteLP.encodeListRat ((List.range 21).map (tagControlVal t tag))⟩
        (6000 * (S + 12)) A B ∧
      ∀ k, ¬ (20 ≤ k ∧ k ≤ 64) → m' k = m k := by
  have htd_pos : 0 < t.den := Nat.pos_of_ne_zero t.den_nz
  have h21 : (21 : ℕ).size ≤ 5 := Nat.size_le.mpr (by decide)
  have h20 : (20 : ℤ).natAbs.size ≤ 5 := Nat.size_le.mpr (by decide)
  obtain ⟨m1, yn, yd, h1, hyd_pos, hm1_20, hm1_21, hy_eq, hyn_sz, hyd_sz, hf1⟩ :=
    iSetTagY_spec tag t m inp out S A B htn htd ht_sz (by omega) (by omega)
  obtain ⟨m2, h2, hm2_22, hf2⟩ := step_setConst 22 21 m1 inp out A B (by omega)
    (size_const_le (c := 5) (by decide) (by omega))
  set vals : List ℚ := (List.range 21).map (tagControlVal t tag)
  have hvals_len : vals.length = 21 := by simp [vals]
  let Inv : ℕ → VMState → Prop := fun k vm =>
    vm.inp = inp ∧ vm.out = out ++ ClmDFiniteLP.encodeListRat (vals.take k) ∧
    vm.mem 20 = yn ∧ vm.mem 21 = (yd : ℤ) ∧
    ∀ a, ¬ (20 ≤ a ∧ a ≤ 64) → vm.mem a = m a
  obtain ⟨st', hloop, _, _, _, hi', ho', _, _, hfr'⟩ :=
    iForRange_spec_vm 23 22 24 iTagBlockBody ⟨m2, inp, out⟩ 21 (240 * S + 3260) A B
      hm2_22 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (max_le (by omega) (by omega)) Inv
      (fun k s1 s2 hi ho hfm ⟨a, b, c, d, e⟩ =>
        ⟨hi ▸ a, ho ▸ b,
         (hfm 20 (by omega) (by omega)).symm.trans c,
         (hfm 21 (by omega) (by omega)).symm.trans d,
         fun x hx => (hfm x (by omega) (by omega)).symm.trans (e x hx)⟩)
      ⟨rfl, by simp [ClmDFiniteLP.encodeListRat],
       (hf2 20 (by omega)).trans hm1_20,
       (hf2 21 (by omega)).trans hm1_21,
       fun a ha => (hf2 a (by omega)).trans (hf1 a (by omega))⟩
      (fun k s1 hk hs23 hs22 ⟨hi, ho, h20m, h21m, hfr⟩ => by
        have hs5 : s1.mem 5 = t.num := (hfr 5 (by omega)).trans htn
        have hs6 : s1.mem 6 = (t.den : ℤ) := (hfr 6 (by omega)).trans htd
        have hk_sz : (k : ℤ).natAbs.size ≤ 5 := by
          rw [Int.natAbs_natCast]; exact Nat.size_le.mpr (by omega)
        set rn : ℤ := yn * (k : ℤ)
        set rd : ℕ := yd * 20
        have hrd_pos : 0 < rd := Nat.mul_pos hyd_pos (by omega)
        have hrn_sz : rn.natAbs.size ≤ S + 12 :=
          (size_int_mul_le yn (k : ℤ)).trans (by omega)
        have hrd_sz : rd.size ≤ S + 11 := by
          have := size_mul_le yd 20
          have h20n : (20 : ℕ).size ≤ 5 := Nat.size_le.mpr (by decide)
          dsimp only [rd]; omega
        have hrd_zsz : ((yd : ℤ) * 20).natAbs.size ≤ S + 11 := by
          have : ((yd : ℤ) * 20).natAbs = rd := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]; rfl
          rwa [this]
        have hlhs_sz : (t.num * (rd : ℤ)).natAbs.size ≤ B := by
          have := size_int_mul_le t.num (rd : ℤ); rw [Int.natAbs_natCast] at this; omega
        have hrhs_sz : (rn * (t.den : ℤ)).natAbs.size ≤ B := by
          have := size_int_mul_le rn (t.den : ℤ); rw [Int.natAbs_natCast] at this; omega
        obtain ⟨a1, e1, ha1, fa1⟩ := step_binOp .mul 25 20 23 s1.mem s1.inp s1.out A B
          (by omega) (by omega) (by omega)
          (by dsimp only [VBinOp.eval]; rw [h20m, hs23]; exact hrn_sz.trans (by omega))
        have ha1' : a1 25 = rn := by rw [ha1]; dsimp only [VBinOp.eval]; rw [h20m, hs23]
        obtain ⟨a2, e2, ha2, fa2⟩ := step_setConst 26 20 a1 s1.inp s1.out A B
          (by omega) (by omega)
        have ha2_21 : a2 21 = (yd : ℤ) :=
          (fa2 21 (by omega)).trans ((fa1 21 (by omega)).trans h21m)
        obtain ⟨a3, e3, ha3, fa3⟩ := step_binOp .mul 26 21 26 a2 s1.inp s1.out A B
          (by omega) (by omega) (by omega)
          (by dsimp only [VBinOp.eval]; rw [ha2_21, ha2]; exact hrd_zsz.trans (by omega))
        have ha3' : a3 26 = (rd : ℤ) := by
          rw [ha3]; dsimp only [VBinOp.eval, rd]; rw [ha2_21, ha2]; push_cast; rfl
        have ha3_5 : a3 5 = t.num :=
          (fa3 5 (by omega)).trans ((fa2 5 (by omega)).trans ((fa1 5 (by omega)).trans hs5))
        obtain ⟨a4, e4, ha4, fa4⟩ := step_binOp .mul 27 5 26 a3 s1.inp s1.out A B
          (by omega) (by omega) (by omega)
          (by dsimp only [VBinOp.eval]; rw [ha3_5, ha3']; exact hlhs_sz)
        have ha4' : a4 27 = t.num * (rd : ℤ) := by
          rw [ha4]; dsimp only [VBinOp.eval]; rw [ha3_5, ha3']
        have ha4_25 : a4 25 = rn :=
          (fa4 25 (by omega)).trans ((fa3 25 (by omega)).trans ((fa2 25 (by omega)).trans ha1'))
        have ha4_6 : a4 6 = (t.den : ℤ) :=
          (fa4 6 (by omega)).trans ((fa3 6 (by omega)).trans
            ((fa2 6 (by omega)).trans ((fa1 6 (by omega)).trans hs6)))
        obtain ⟨a5, e5, ha5, fa5⟩ := step_binOp .mul 28 25 6 a4 s1.inp s1.out A B
          (by omega) (by omega) (by omega)
          (by dsimp only [VBinOp.eval]; rw [ha4_25, ha4_6]; exact hrhs_sz)
        have ha5' : a5 28 = rn * (t.den : ℤ) := by
          rw [ha5]; dsimp only [VBinOp.eval]; rw [ha4_25, ha4_6]
        have ha5_27 : a5 27 = t.num * (rd : ℤ) := (fa5 27 (by omega)).trans ha4'
        obtain ⟨a6, e6, ha6, fa6⟩ := iLe_spec 29 27 28 30 ⟨a5, s1.inp, s1.out⟩ A B
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have ha6' : a6 29 = if t.num * (rd : ℤ) ≤ rn * (t.den : ℤ) then 1 else 0 := by
          dsimp only at ha6; rw [ha6, ha5_27, ha5']
        have hfr6 : ∀ a, ¬ (25 ≤ a ∧ a ≤ 30) → a6 a = s1.mem a := fun a ha => by
          dsimp only at fa6
          rw [fa6 a (by omega) (by omega), fa5 a (by omega), fa4 a (by omega),
            fa3 a (by omega), fa2 a (by omega), fa1 a (by omega)]
        have hr_eq : (rn : ℚ) / (rd : ℚ) = tagY t tag * ((k : ℚ) / 20) := by
          rw [← hy_eq]; dsimp only [rn, rd]; push_cast; ring
        have hcmp_iff : t.num * (rd : ℤ) ≤ rn * (t.den : ℤ) ↔ t ≤ (rn : ℚ) / (rd : ℚ) := by
          rw [rat_le_div_iff t rn rd hrd_pos, mul_comm (rd : ℤ)]
        have hval_eq : tagControlVal t tag k = min t ((rn : ℚ) / (rd : ℚ)) := by
          rw [hr_eq]; rfl
        have hstep7 : ∃ a7,
            IExec (.ite 29 (iEmitRatPair 5 6 50) (iEmitRatPair 25 26 50))
              ⟨a6, s1.inp, s1.out⟩
              ⟨a7, s1.inp, s1.out ++ ClmDFiniteLP.encodeRat (tagControlVal t tag k)⟩
              (240 * S + 3241) A B ∧
            ∀ a, ¬ (50 ≤ a ∧ a ≤ 64) → a7 a = a6 a := by
          by_cases hle : t.num * (rd : ℤ) ≤ rn * (t.den : ℤ)
          · obtain ⟨a7, e7, fa7⟩ := iEmitRatPair_spec 5 6 50 ⟨a6, s1.inp, s1.out⟩
              t.num t.den A B htd_pos
              ((hfr6 5 (by omega)).trans hs5) ((hfr6 6 (by omega)).trans hs6)
              (Or.inl (by omega)) (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
            have hite := IExec.ite_true (cond := 29) (f := iEmitRatPair 25 26 50)
              (by omega) (by dsimp only; rw [ha6', if_pos hle]; omega) e7
            refine ⟨a7, (hite.weaken (by omega) le_rfl le_rfl).eq_out ?_, fa7⟩
            dsimp only; rw [Rat.num_div_den, hval_eq, min_eq_left (hcmp_iff.mp hle)]
          · have ha6_25 : a6 25 = rn :=
              (fa6 25 (by omega) (by omega)).trans ((fa5 25 (by omega)).trans ha4_25)
            have ha6_26 : a6 26 = (rd : ℤ) :=
              (fa6 26 (by omega) (by omega)).trans
                ((fa5 26 (by omega)).trans ((fa4 26 (by omega)).trans ha3'))
            obtain ⟨a7, e7, fa7⟩ := iEmitRatPair_spec 25 26 50 ⟨a6, s1.inp, s1.out⟩
              rn rd A B hrd_pos ha6_25 ha6_26
              (Or.inl (by omega)) (Or.inl (by omega)) (by omega) (by omega) (by omega) (by omega)
            have hite := IExec.ite_false (cond := 29) (t := iEmitRatPair 5 6 50)
              (by omega) (by dsimp only; rw [ha6', if_neg hle]) e7
            refine ⟨a7, (hite.weaken (by omega) le_rfl le_rfl).eq_out ?_, fa7⟩
            have hge : (rn : ℚ) / (rd : ℚ) ≤ t :=
              le_of_not_ge (fun h => hle (hcmp_iff.mpr h))
            dsimp only; rw [hval_eq, min_eq_right hge]
        obtain ⟨a7, e7, fa7⟩ := hstep7
        have hfr7 : ∀ a, ¬ (25 ≤ a ∧ a ≤ 64) → a7 a = s1.mem a :=
          fun a ha => (fa7 a (by omega)).trans (hfr6 a (by omega))
        have hget : vals[k]'(by omega) = tagControlVal t tag k := by simp [vals]
        have hout' : s1.out ++ ClmDFiniteLP.encodeRat (tagControlVal t tag k) =
            out ++ ClmDFiniteLP.encodeListRat (vals.take (k + 1)) := by
          rw [ho, list_take_succ_getElem' vals k (by omega), encodeListRat_finLP_append', hget]
          simp [ClmDFiniteLP.encodeListRat, List.append_assoc]
        have hbody := IExec.seq e1 <| IExec.seq e2 <| IExec.seq e3 <| IExec.seq e4 <|
          IExec.seq e5 <| IExec.seq e6 e7
        refine ⟨⟨a7, s1.inp, s1.out ++ ClmDFiniteLP.encodeRat (tagControlVal t tag k)⟩,
          hbody.weaken (by omega) le_rfl le_rfl,
          (hfr7 23 (by omega)).trans hs23,
          (hfr7 22 (by omega)).trans hs22,
          hi, hout',
          (hfr7 20 (by omega)).trans h20m,
          (hfr7 21 (by omega)).trans h21m,
          fun a ha => (hfr7 a (by omega)).trans (hfr a ha)⟩)
  cases st'
  dsimp only at hi' ho' hfr'
  rw [hi', ho', List.take_of_length_le (by omega)] at hloop
  exact ⟨_, (IExec.seq h1 (IExec.seq h2 hloop)).weaken (by omega) le_rfl le_rfl, hfr'⟩

def iEmitTagList (tags : List ℕ) : IStmt :=
  iSeq (tags.map iEmitTagBlock)

lemma iEmitTagList_spec (tags : List ℕ) (t : ℚ) (m : ℕ → ℤ) (inp out : List Γ') (S A B : ℕ)
    (htn : m 5 = t.num) (htd : m 6 = (t.den : ℤ))
    (ht_sz : t.num.natAbs.size + t.den.size ≤ S)
    (hA : 64 ≤ A) (hB : 2 * S + 40 ≤ B) :
    ∃ m', IExec (iEmitTagList tags) ⟨m, inp, out⟩
        ⟨m', inp, out ++ ClmDFiniteLP.encodeListRat
          (tags.flatMap fun tag => (List.range 21).map (tagControlVal t tag))⟩
        (tags.length * (6000 * (S + 12)) + 1) A B ∧
      ∀ k, ¬ (20 ≤ k ∧ k ≤ 64) → m' k = m k := by
  let Inv : List ℕ → VMState → Prop := fun pre vm =>
    vm.inp = inp ∧
    vm.out = out ++ ClmDFiniteLP.encodeListRat
      (pre.flatMap fun tag => (List.range 21).map (tagControlVal t tag)) ∧
    ∀ k, ¬ (20 ≤ k ∧ k ≤ 64) → vm.mem k = m k
  obtain ⟨st', hex, hi, ho, hfr⟩ := iSeq_fold iEmitTagBlock Inv (6000 * (S + 12)) A B tags
    ⟨m, inp, out⟩ ⟨rfl, by simp [ClmDFiniteLP.encodeListRat], fun _ _ => rfl⟩
    (fun pre tag s1 _ ⟨h1i, h1o, h1f⟩ => by
      obtain ⟨m', e', f'⟩ := iEmitTagBlock_spec tag t s1.mem s1.inp s1.out S A B
        ((h1f 5 (by omega)).trans htn) ((h1f 6 (by omega)).trans htd) ht_sz hA hB
      refine ⟨⟨m', s1.inp, _⟩, e', h1i, ?_, fun k hk => (f' k hk).trans (h1f k hk)⟩
      dsimp only
      rw [h1o, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        encodeListRat_finLP_append', List.append_assoc])
  cases st'
  dsimp only at hi ho hfr
  rw [hi, ho] at hex
  exact ⟨_, hex, hfr⟩

/-- Emit `prefixBits ++ encodeSimplexVertex base ++ [.blank] ++ midOut ++ [.blank] ++ addBraAux true ord`. -/
def iEmitWrapped (prefixBits : List Γ') (mid : IStmt) : IStmt :=
  .seq (iEmitList prefixBits) <|
  .seq iEmitBase <|
  .seq mid <|
  .seq (.emit .blank) <|
  iStreamAddBra 50

lemma iEmitWrapped_spec (prefixBits midOut ord : List Γ') (mid : IStmt) (tMid : ℕ)
    (dList : List ℚ) (vIdx : ℕ) (m : ℕ → ℤ) (S A B : ℕ)
    (hm0 : m 0 = (dList.length : ℤ)) (hm1 : m 1 = (100 : ℤ)) (hm4 : m 4 = (vIdx : ℤ))
    (hv : vIdx < dList.length)
    (hm_d : ∀ (u : ℕ) (hu : u < dList.length),
      m (100 + 2 * u) = (dList[u]).num ∧ m (100 + 2 * u + 1) = ((dList[u]).den : ℤ))
    (hd_sz : ∀ q ∈ dList, q.num.natAbs.size + q.den.size ≤ S)
    (hA : 100 + 2 * dList.length ≤ A) (hBA : A.size ≤ B) (hB : S + 10 ≤ B)
    (hmid : ∀ (mc : ℕ → ℤ) (acc : List Γ'),
      mc 5 = m 5 → mc 6 = m 6 →
      ∃ md, IExec mid ⟨mc, ord, acc⟩ ⟨md, ord, acc ++ midOut⟩ tMid A B) :
    ∃ m', IExec (iEmitWrapped prefixBits mid) ⟨m, ord, []⟩
        ⟨m', [], prefixBits ++
          (ClmDFiniteLP.encodeListRat dList ++ [Γ'.blank] ++
            ClmDFiniteLP.encodeNatΓ' vIdx ++ [Γ'.blank] ++
            midOut ++ [Γ'.blank] ++ addBraAux true ord)⟩
        (prefixBits.length + 30 + dList.length * (12 * S + 70) +
          12 * vIdx.size + tMid + 32 * ord.length) A B := by
  have h1 := iEmitList_spec prefixBits ⟨m, ord, []⟩ A B
  dsimp only at h1
  rw [List.nil_append] at h1
  obtain ⟨m2, h2, hf2⟩ := iEmitBase_spec dList vIdx m ord prefixBits S A B
    hm0 hm1 hm4 hv hm_d hd_sz hA hBA hB
  let acc1 : List Γ' := prefixBits ++ (ClmDFiniteLP.encodeListRat dList ++ [Γ'.blank] ++
    ClmDFiniteLP.encodeNatΓ' vIdx ++ [Γ'.blank])
  obtain ⟨m3, h3⟩ := hmid m2 acc1 (hf2 5 (by omega)) (hf2 6 (by omega))
  let acc2 : List Γ' := acc1 ++ midOut
  have h4 := IExec.emit .blank ⟨m3, ord, acc2⟩ A B
  obtain ⟨m5, h5⟩ := iStreamAddBra_spec 50 m3 ord (acc2 ++ [Γ'.blank]) A B (by omega) (by omega)
  have hall := IExec.seq h1 <| IExec.seq h2 <| IExec.seq h3 <| IExec.seq h4 h5
  refine ⟨m5, (hall.weaken (by omega) le_rfl le_rfl).eq_out ?_⟩
  simp [acc2, acc1, List.append_assoc]

/-! ## 4. Branch flags, `iPrepareCtrl`, and `prepareCtrl_polyTime` -/

/-- Set slot `14 := if bn * (1000 * td) ≤ (kNum * tn) * bd then 1 else 0`.
Reads `5=tn, 6=td, 7=bn, 8=bd, 10=kNum`. Modifies only `{14, 24, 25, 26}`. -/
def iComputeLoFlag : IStmt :=
  .seq (.setConst 24 1000) <|
  .seq (.binOp .mul 24 24 6) <|
  .seq (.binOp .mul 24 7 24) <|
  .seq (.binOp .mul 25 10 5) <|
  .seq (.binOp .mul 25 25 8) <|
  iLe 14 24 25 26

lemma iComputeLoFlag_spec (t b : ℚ) (m : ℕ → ℤ) (inp out : List Γ') (S A B : ℕ)
    (htn : m 5 = t.num) (htd : m 6 = (t.den : ℤ))
    (hbn : m 7 = b.num) (hbd : m 8 = (b.den : ℤ))
    (hk_eq : (m 10 : ℚ) / 1000 = sec7KappaQ t) (hk_sz : (m 10).natAbs.size ≤ 10)
    (ht_sz : t.num.natAbs.size + t.den.size ≤ S)
    (hb_sz : b.num.natAbs.size + b.den.size ≤ S)
    (hA : 30 ≤ A) (hB : 2 * S + 40 ≤ B) :
    ∃ m', IExec iComputeLoFlag ⟨m, inp, out⟩ ⟨m', inp, out⟩ 8 A B ∧
      m' 14 = (if b ≤ sec7KappaQ t * t then 1 else 0) ∧
      ∀ k, k ≠ 14 → ¬ (24 ≤ k ∧ k ≤ 26) → m' k = m k := by
  set kN : ℤ := m 10
  have h1000 : (1000 : ℤ).natAbs.size ≤ 10 := Nat.size_le.mpr (by decide)
  have hs1 : ((1000 : ℤ) * (t.den : ℤ)).natAbs.size ≤ S + 10 := by
    have := size_int_mul_le 1000 (t.den : ℤ); rw [Int.natAbs_natCast] at this; omega
  have hs2 : (b.num * ((1000 : ℤ) * (t.den : ℤ))).natAbs.size ≤ B :=
    (size_int_mul_le _ _).trans (by omega)
  have hs3 : (kN * t.num).natAbs.size ≤ S + 10 :=
    (size_int_mul_le kN t.num).trans (by omega)
  have hs4 : ((kN * t.num) * (b.den : ℤ)).natAbs.size ≤ B := by
    have := size_int_mul_le (kN * t.num) (b.den : ℤ); rw [Int.natAbs_natCast] at this; omega
  obtain ⟨m1, e1, hm1, f1⟩ := step_setConst 24 1000 m inp out A B (by omega) (by omega)
  have hm1_6 : m1 6 = (t.den : ℤ) := (f1 6 (by omega)).trans htd
  obtain ⟨m2, e2, hm2, f2⟩ := step_binOp .mul 24 24 6 m1 inp out A B
    (by omega) (by omega) (by omega)
    (by dsimp only [VBinOp.eval]; rw [hm1, hm1_6]; omega)
  have hm2' : m2 24 = 1000 * (t.den : ℤ) := by
    rw [hm2]; dsimp only [VBinOp.eval]; rw [hm1, hm1_6]
  have hm2_7 : m2 7 = b.num := (f2 7 (by omega)).trans ((f1 7 (by omega)).trans hbn)
  obtain ⟨m3, e3, hm3, f3⟩ := step_binOp .mul 24 7 24 m2 inp out A B
    (by omega) (by omega) (by omega)
    (by dsimp only [VBinOp.eval]; rw [hm2_7, hm2']; exact hs2)
  have hm3' : m3 24 = b.num * (1000 * (t.den : ℤ)) := by
    rw [hm3]; dsimp only [VBinOp.eval]; rw [hm2_7, hm2']
  have hm3_10 : m3 10 = kN :=
    (f3 10 (by omega)).trans ((f2 10 (by omega)).trans (f1 10 (by omega)))
  have hm3_5 : m3 5 = t.num :=
    (f3 5 (by omega)).trans ((f2 5 (by omega)).trans ((f1 5 (by omega)).trans htn))
  obtain ⟨m4, e4, hm4, f4⟩ := step_binOp .mul 25 10 5 m3 inp out A B
    (by omega) (by omega) (by omega)
    (by dsimp only [VBinOp.eval]; rw [hm3_10, hm3_5]; omega)
  have hm4' : m4 25 = kN * t.num := by
    rw [hm4]; dsimp only [VBinOp.eval]; rw [hm3_10, hm3_5]
  have hm4_8 : m4 8 = (b.den : ℤ) :=
    (f4 8 (by omega)).trans ((f3 8 (by omega)).trans
      ((f2 8 (by omega)).trans ((f1 8 (by omega)).trans hbd)))
  obtain ⟨m5, e5, hm5, f5⟩ := step_binOp .mul 25 25 8 m4 inp out A B
    (by omega) (by omega) (by omega)
    (by dsimp only [VBinOp.eval]; rw [hm4', hm4_8]; exact hs4)
  have hm5' : m5 25 = (kN * t.num) * (b.den : ℤ) := by
    rw [hm5]; dsimp only [VBinOp.eval]; rw [hm4', hm4_8]
  have hm5_24 : m5 24 = b.num * (1000 * (t.den : ℤ)) :=
    (f5 24 (by omega)).trans ((f4 24 (by omega)).trans hm3')
  obtain ⟨m6, e6, hm6, f6⟩ := iLe_spec 14 24 25 26 ⟨m5, inp, out⟩ A B
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hiff : b.num * (1000 * (t.den : ℤ)) ≤ (kN * t.num) * (b.den : ℤ) ↔
      b ≤ sec7KappaQ t * t := by
    have hpos : 0 < 1000 * t.den := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero t.den_nz)
    have h := rat_le_div_iff b (kN * t.num) (1000 * t.den) hpos
    have hdiv : ((kN * t.num : ℤ) : ℚ) / ((1000 * t.den : ℕ) : ℚ) = sec7KappaQ t * t := by
      rw [← hk_eq]
      conv_rhs => rw [← Rat.num_div_den t]
      push_cast; ring
    rw [hdiv] at h
    rw [h]
    have hc : ((1000 * t.den : ℕ) : ℤ) * b.num = b.num * (1000 * (t.den : ℤ)) := by
      push_cast; ring
    rw [hc]
  refine ⟨m6,
    (IExec.seq e1 <| IExec.seq e2 <| IExec.seq e3 <| IExec.seq e4 <| IExec.seq e5 e6).weaken
      (by omega) le_rfl le_rfl,
    ?_,
    fun k hk14 hks => by
      dsimp only at f6
      rw [f6 k hk14 (by omega), f5 k (by omega), f4 k (by omega), f3 k (by omega),
        f2 k (by omega), f1 k (by omega)]⟩
  dsimp only at hm6; rw [hm6, hm5_24, hm5']
  by_cases h : b ≤ sec7KappaQ t * t
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

/-- Compute all five branch flags into slots `11..15`. Modifies only `[11, 15] ∪ [20, 64]`. -/
def iComputeFlags : IStmt :=
  .seq (.setConst 20 0) <|
  .seq (.binOp .eq 11 5 20) <|
  .seq (.binOp .eq 21 4 20) <|
  .seq (.binOp .eq 22 5 6) <|
  .seq (.binOp .add 12 21 22) <|
  .seq (iLinLe 21 6 5 50 33 50) <|
  .seq (.binOp .add 13 21 9) <|
  .seq iComputeLoFlag <|
  iLinLe 15 6 5 50 17 50

private lemma size_add_bool_le {p q : Prop} [Decidable p] [Decidable q] {B : ℕ} (hB : 2 ≤ B) :
    ((if p then (1 : ℤ) else 0) + (if q then (1 : ℤ) else 0)).natAbs.size ≤ B := by
  split_ifs <;> exact (Nat.size_le (n := 2)).mpr (by decide) |>.trans hB

lemma iComputeFlags_spec (dList : List ℚ) (vIdx : ℕ) (t b : ℚ)
    (m : ℕ → ℤ) (inp out : List Γ') (S A B : ℕ)
    (hm4 : m 4 = (vIdx : ℤ))
    (htn : m 5 = t.num) (htd : m 6 = (t.den : ℤ))
    (hbn : m 7 = b.num) (hbd : m 8 = (b.den : ℤ))
    (hm9 : m 9 = if ∃ q ∈ dList, sec7MQ < q then 1 else 0)
    (hk_eq : (m 10 : ℚ) / 1000 = sec7KappaQ t) (hk_sz : (m 10).natAbs.size ≤ 10)
    (ht_sz : t.num.natAbs.size + t.den.size ≤ S)
    (hb_sz : b.num.natAbs.size + b.den.size ≤ S)
    (hA : 52 ≤ A) (hB : 2 * S + 40 ≤ B) :
    ∃ m', IExec iComputeFlags ⟨m, inp, out⟩ ⟨m', inp, out⟩ 30 A B ∧
      (m' 11 ≠ 0 ↔ t = 0) ∧
      (m' 12 ≠ 0 ↔ vIdx = 0 ∨ t = 1) ∧
      (m' 13 ≠ 0 ↔ sec7MQ ≤ t ∨ ∃ q ∈ dList, sec7MQ < q) ∧
      (m' 14 ≠ 0 ↔ b ≤ sec7KappaQ t * t) ∧
      (m' 15 ≠ 0 ↔ 1 - t ≤ sec7MQ) ∧
      ∀ k, ¬ (11 ≤ k ∧ k ≤ 15) → ¬ (20 ≤ k ∧ k ≤ 64) → m' k = m k := by
  have h50 : (50 : ℤ).natAbs.size ≤ 6 := Nat.size_le.mpr (by decide)
  have h33 : (33 : ℤ).natAbs.size ≤ 6 := Nat.size_le.mpr (by decide)
  have h17 : (17 : ℤ).natAbs.size ≤ 5 := Nat.size_le.mpr (by decide)
  obtain ⟨m1, e1, hm1, f1⟩ := step_setConst 20 0 m inp out A B (by omega) (by simp)
  obtain ⟨m2, e2, hm2, f2⟩ := step_binOp .eq 11 5 20 m1 inp out A B
    (by omega) (by omega) (by omega) (size_zero_one_le (by omega))
  obtain ⟨m3, e3, hm3, f3⟩ := step_binOp .eq 21 4 20 m2 inp out A B
    (by omega) (by omega) (by omega) (size_zero_one_le (by omega))
  obtain ⟨m4, e4, hm4', f4⟩ := step_binOp .eq 22 5 6 m3 inp out A B
    (by omega) (by omega) (by omega) (size_zero_one_le (by omega))
  have hm2_11 : m2 11 = if t.num = 0 then 1 else 0 := by
    rw [hm2]; dsimp only [VBinOp.eval]; rw [f1 5 (by omega), htn, hm1]
  have hm3_21 : m3 21 = if (vIdx : ℤ) = 0 then 1 else 0 := by
    rw [hm3]; dsimp only [VBinOp.eval]
    rw [f2 4 (by omega), f1 4 (by omega), hm4, f2 20 (by omega), hm1]
  have hm4_22 : m4 22 = if t.num = (t.den : ℤ) then 1 else 0 := by
    rw [hm4']; dsimp only [VBinOp.eval]
    rw [f3 5 (by omega), f2 5 (by omega), f1 5 (by omega), htn,
      f3 6 (by omega), f2 6 (by omega), f1 6 (by omega), htd]
  have hm4_21 : m4 21 = if (vIdx : ℤ) = 0 then 1 else 0 := (f4 21 (by omega)).trans hm3_21
  obtain ⟨m5, e5, hm5, f5⟩ := step_binOp .add 12 21 22 m4 inp out A B
    (by omega) (by omega) (by omega)
    (by dsimp only [VBinOp.eval]; rw [hm4_21, hm4_22]; exact size_add_bool_le (by omega))
  have hm5_12 : m5 12 =
      (if (vIdx : ℤ) = 0 then 1 else 0) + (if t.num = (t.den : ℤ) then 1 else 0) := by
    rw [hm5]; dsimp only [VBinOp.eval]; rw [hm4_21, hm4_22]
  have hfr5 : ∀ k, k ≠ 11 → k ≠ 12 → k ≠ 20 → k ≠ 21 → k ≠ 22 → m5 k = m k :=
    fun k a b c d e => by rw [f5 k b, f4 k e, f3 k d, f2 k a, f1 k c]
  have hm5_5 : m5 5 = t.num :=
    (hfr5 5 (by omega) (by omega) (by omega) (by omega) (by omega)).trans htn
  have hm5_6 : m5 6 = (t.den : ℤ) :=
    (hfr5 6 (by omega) (by omega) (by omega) (by omega) (by omega)).trans htd
  obtain ⟨m6, e6, hm6, f6⟩ := iLinLe_spec 21 6 5 50 33 50 m5 inp out A B
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [hm5_6, Int.natAbs_natCast]; omega) (by rw [hm5_5]; omega)
  have hm6_21 : m6 21 = if (33 : ℤ) * (t.den : ℤ) ≤ 50 * t.num then 1 else 0 := by
    rw [hm6, hm5_6, hm5_5]
  have hm6_9 : m6 9 = if ∃ q ∈ dList, sec7MQ < q then 1 else 0 :=
    (f6 9 (by omega) (by omega)).trans
      ((hfr5 9 (by omega) (by omega) (by omega) (by omega) (by omega)).trans hm9)
  obtain ⟨m7, e7, hm7, f7⟩ := step_binOp .add 13 21 9 m6 inp out A B
    (by omega) (by omega) (by omega)
    (by dsimp only [VBinOp.eval]; rw [hm6_21, hm6_9]; exact size_add_bool_le (by omega))
  have hm7_13 : m7 13 =
      (if (33 : ℤ) * (t.den : ℤ) ≤ 50 * t.num then 1 else 0) +
      (if ∃ q ∈ dList, sec7MQ < q then 1 else 0) := by
    rw [hm7]; dsimp only [VBinOp.eval]; rw [hm6_21, hm6_9]
  have hfr7 : ∀ k, ¬ (11 ≤ k ∧ k ≤ 13) → ¬ (20 ≤ k ∧ k ≤ 64) → m7 k = m k := fun k h1 h2 => by
    rw [f7 k (by omega), f6 k (by omega) (by omega),
      hfr5 k (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hm7_10 : m7 10 = m 10 := hfr7 10 (by omega) (by omega)
  obtain ⟨m8, e8, hm8, f8⟩ := iComputeLoFlag_spec t b m7 inp out S A B
    ((hfr7 5 (by omega) (by omega)).trans htn)
    ((hfr7 6 (by omega) (by omega)).trans htd)
    ((hfr7 7 (by omega) (by omega)).trans hbn)
    ((hfr7 8 (by omega) (by omega)).trans hbd)
    (by rwa [hm7_10]) (by rwa [hm7_10]) ht_sz hb_sz (by omega) hB
  have hm8_5 : m8 5 = t.num :=
    (f8 5 (by omega) (by omega)).trans ((hfr7 5 (by omega) (by omega)).trans htn)
  have hm8_6 : m8 6 = (t.den : ℤ) :=
    (f8 6 (by omega) (by omega)).trans ((hfr7 6 (by omega) (by omega)).trans htd)
  obtain ⟨m9, e9, hm9', f9⟩ := iLinLe_spec 15 6 5 50 17 50 m8 inp out A B
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [hm8_6, Int.natAbs_natCast]; omega) (by rw [hm8_5]; omega)
  have hall := IExec.seq e1 <| IExec.seq e2 <| IExec.seq e3 <| IExec.seq e4 <|
    IExec.seq e5 <| IExec.seq e6 <| IExec.seq e7 <| IExec.seq e8 e9
  have ht1_iff : t.num = (t.den : ℤ) ↔ t = 1 := by
    have hd0 : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
    conv_rhs => rw [← Rat.num_div_den t, div_eq_one_iff_eq hd0]
    constructor <;> intro h <;> exact_mod_cast h
  have hM_iff : (33 : ℤ) * (t.den : ℤ) ≤ 50 * t.num ↔ sec7MQ ≤ t := by
    have h := div_le_rat_iff t 33 50 (by omega)
    have hM : ((33 : ℤ) : ℚ) / ((50 : ℕ) : ℚ) = sec7MQ := by norm_num [sec7MQ]
    rw [hM] at h; exact h.symm
  have hW_iff : (17 : ℤ) * (t.den : ℤ) ≤ 50 * t.num ↔ 1 - t ≤ sec7MQ := by
    have h := div_le_rat_iff t 17 50 (by omega)
    have hM : ((17 : ℤ) : ℚ) / ((50 : ℕ) : ℚ) = 1 - sec7MQ := by norm_num [sec7MQ]
    rw [hM] at h
    exact h.symm.trans ⟨fun hx => by linarith, fun hx => by linarith⟩
  have ht0_iff : t.num = 0 ↔ t = 0 := by
    have hd0 : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
    conv_rhs => rw [← Rat.num_div_den t, div_eq_zero_iff]
    constructor
    · intro h; exact Or.inl (by exact_mod_cast h)
    · rintro (h | h)
      · exact_mod_cast h
      · exact absurd h hd0
  have hite_nz : ∀ {p : Prop} [Decidable p],
      ((if p then (1 : ℤ) else 0) ≠ 0) ↔ p := by
    intro p _; by_cases hp : p <;> simp [hp]
  have hadd_nz : ∀ {p q : Prop} [Decidable p] [Decidable q],
      ((if p then (1 : ℤ) else 0) + (if q then (1 : ℤ) else 0) ≠ 0) ↔ p ∨ q := by
    intro p q _ _; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  refine ⟨m9, hall.weaken (by omega) le_rfl le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f9 11 (by omega) (by omega), f8 11 (by omega) (by omega), f7 11 (by omega),
      f6 11 (by omega) (by omega), f5 11 (by omega), f4 11 (by omega), f3 11 (by omega), hm2_11,
      hite_nz, ht0_iff]
  · rw [f9 12 (by omega) (by omega), f8 12 (by omega) (by omega), f7 12 (by omega),
      f6 12 (by omega) (by omega), hm5_12, hadd_nz, Int.natCast_eq_zero, ht1_iff]
  · rw [f9 13 (by omega) (by omega), f8 13 (by omega) (by omega), hm7_13, hadd_nz, hM_iff]
  · rw [f9 14 (by omega) (by omega), hm8, hite_nz]
  · rw [hm9', hm8_6, hm8_5, hite_nz, hW_iff]
  · intro k h1 h2
    rw [f9 k (by omega) (by omega), f8 k (by omega) (by omega), hfr7 k (by omega) h2]

def iBranchSR : IStmt := iEmitWrapped [.bit true, .bit false] (iEmitTagList z1Tags)
def iBranchR0 : IStmt := iEmitWrapped [.bit true, .bit true, .bit false] (iEmitTagList z2Tags)
def iBranchZ0 : IStmt :=
  iEmitWrapped [.bit true, .bit true, .bit true] (iEmitList (ClmDControls.encodeRat 0))
def iBranchZE : IStmt := iEmitWrapped [.bit true, .bit true, .bit true] iEmitEta

def iDispatch : IStmt :=
  .ite 11 (.emit (.bit false)) <|
  .ite 12 iBranchZ0 <|
  .ite 13 iBranchSR <|
  .ite 14 (.ite 15 iBranchSR iBranchR0) <|
  iBranchZE

def iPrepareCtrl : IStmt :=
  .seq (.setConst 1 100) <|
  .seq (iParseMainRats 0 1 50) <|
  .seq (.copy 2 54) <|
  .seq (iParseMainRats 3 2 50) <|
  .seq (iParseBits 4 50) <|
  .seq (iLoadRat 5 6 1 4 50) <|
  .seq (iLoadRat 7 8 2 4 50) <|
  .seq iComputeHasBig <|
  .seq iComputeKappaNum <|
  .seq iComputeFlags <|
  iDispatch

end UL.Proof_clm_d_main.TM2Prep

namespace UL.Proof_clm_d_main

open Computability UL.Proof_clm_d_finite_lp UL.Proof_clm_d_main.TM2IO UL.Proof_clm_d_main.TM2Prep

theorem prepareCtrl_polyTime (hbc : BasicControlValid) :
    Nonempty (Turing.TM2ComputableInPolyTime
      finEncValidDCtrl finEncCtrlDispatch (prepareCtrl hbc)) := by
  refine iStmtPolyComputable_to_tm2 _ _ rfl rfl _ ?_
  set K : ℕ := z1Tags.length + z2Tags.length + etaLenMax + 1
  refine IStmtPolyComputable.of_nat_bounds _ _ _ iPrepareCtrl (100000 * K) 2 (fun q => ?_)
  dsimp only
  set dList : List ℚ := q.1.1
  set c : ClmDMain.CtrlInput := q.1.2
  set n : ℕ := c.simplex.n
  set m : ℕ := n + 1
  set p : Option (Fin n) → ℚ := c.simplex.p
  set pList : List ℚ := optToList p
  set d : Option (Fin n) → ℚ := ClmDMain.vecOfList n dList
  set v : Option (Fin n) := c.vertex
  set vIdx : ℕ := (optFinEquiv n v).1
  set π : ClmDMain.PermanentOrder (Option (Fin n)) := c.order
  set ord : List Γ' := ClmDMain.encodeOrder π
  set t : ℚ := d v
  set b : ℚ := p v
  have hd_len : dList.length = m := q.2.1
  have hp_len : pList.length = m := optToList_length p
  have hv_lt : vIdx < m := (optFinEquiv n v).2
  have hd_opt : optToList d = dList := optToList_vecOfList dList hd_len
  have hd_ofFn : dList = List.ofFn (fun k : Fin m => d ((optFinEquiv n).symm k)) :=
    hd_opt.symm.trans (optToList_eq_ofFn d)
  have hp_ofFn : pList = List.ofFn (fun k : Fin m => p ((optFinEquiv n).symm k)) :=
    optToList_eq_ofFn p
  have hd_v : dList[vIdx]'(by omega) = t := by
    simp only [hd_ofFn, List.getElem_ofFn]
    change d ((optFinEquiv n).symm (optFinEquiv n v)) = d v
    rw [Equiv.symm_apply_apply]
  have hp_v : pList[vIdx]'(by omega) = b := by
    simp only [hp_ofFn, List.getElem_ofFn]
    change p ((optFinEquiv n).symm (optFinEquiv n v)) = p v
    rw [Equiv.symm_apply_apply]
  have hv_enc : ClmDMain.encodeVertex v = (encodeNat vIdx).map Γ'.bit := by
    rw [encodeVertex_main_eq_optFin]
    simp [ClmDMain.encodeNatBits, inclusionBoolΓ'_eq, vIdx]
  let stop2 : List Γ' := Γ'.blank :: ((encodeNat vIdx).map Γ'.bit ++ Γ'.blank :: ord)
  let stop1 : List Γ' := Γ'.blank :: (ClmDMain.encodeListRat pList ++ stop2)
  have henc_in : encodeDCtrlPair q.1 = ClmDMain.encodeListRat dList ++ stop1 := by
    simp only [encodeDCtrlPair, ClmDMain.encodeCtrlInput, encodeSimplexInput_eq_optToList,
      stop1, stop2, ← hv_enc, dList, c, pList, p, v, ord, π, List.append_assoc,
      List.cons_append, List.nil_append]
  set N : ℕ := (encodeDCtrlPair q.1).length
  set Nd : ℕ := (ClmDMain.encodeListRat dList).length
  set Np : ℕ := (ClmDMain.encodeListRat pList).length
  have hN_sum : N = Nd + (Np + ((encodeNat vIdx).length + (ord.length + 1) + 1) + 1) := by
    dsimp only [N, Nd, Np]
    rw [henc_in]
    simp only [stop1, stop2, List.length_append, List.length_cons, List.length_map]
  have hv_enc_len : (encodeNat vIdx).length = vIdx.size := encodeNat_length vIdx
  have hm_le : m ≤ N := by
    have := encodeListRat_main_len_ge dList; omega
  have hd_sz : ∀ x ∈ dList, x.num.natAbs.size + x.den.size ≤ N := fun x hx => by
    have := encodeListRat_main_mem_size hx; omega
  have hp_sz : ∀ x ∈ pList, x.num.natAbs.size + x.den.size ≤ N := fun x hx => by
    have := encodeListRat_main_mem_size hx; omega
  have ht_sz : t.num.natAbs.size + t.den.size ≤ N := by
    rw [← hd_v]; exact hd_sz _ (List.getElem_mem (by omega))
  have hb_sz : b.num.natAbs.size + b.den.size ≤ N := by
    rw [← hp_v]; exact hp_sz _ (List.getElem_mem (by omega))
  set A : ℕ := 100 + 4 * N + 10
  set B : ℕ := 4 * N + 200
  have hBA : A.size ≤ B := (size_le_self A).trans (by omega)
  set pBase : ℕ := 100 + 2 * m
  -- Steps 1–7: parse dList, pList, vIdx and load t, b
  obtain ⟨m1, h1, hm1_1, _⟩ := step_setConst 1 100 (fun _ => 0)
    (ClmDMain.encodeListRat dList ++ stop1) [] A B (by omega)
    (size_const_le (c := 7) (by decide) (by omega))
  obtain ⟨m2, h2, hm2_0, hm2_54, hm2_d, f2⟩ := iParseMainRats_spec 0 1 50 100 m1
    dList stop1 [] A B (by simp [stop1, symCode]) hm1_1 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hBA (fun x hx => by have := hd_sz x hx; omega)
  simp only [stop1, List.tail_cons] at h2
  have hm2_54' : m2 54 = (pBase : ℤ) := by simpa [hd_len, pBase] using hm2_54
  obtain ⟨m3, h3, hm3_2, f3⟩ := step_copy 2 54 m2
    (ClmDMain.encodeListRat pList ++ stop2) [] A B (by omega) (by omega)
  have hm3_2' : m3 2 = (pBase : ℤ) := hm3_2.trans hm2_54'
  obtain ⟨m4, h4, _, _, hm4_p, f4⟩ := iParseMainRats_spec 3 2 50 pBase m3
    pList stop2 [] A B (by simp [stop2, symCode]) hm3_2' (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hBA (fun x hx => by have := hp_sz x hx; omega)
  simp only [stop2, List.tail_cons] at h4
  obtain ⟨m5, h5, hm5_4, f5⟩ := iParseBits_spec 4 50 m4 (encodeNat vIdx) .blank ord [] A B
    (fun bt => by cases bt <;> decide) (Or.inl (by omega)) (by omega) (by omega)
    (by omega) (by omega)
  rw [bitsVal_encodeNat] at hm5_4
  have hfr5_2 : ∀ k, k ≠ 2 → k ≠ 3 → k ≠ 4 → ¬ (50 ≤ k ∧ k ≤ 61) →
      ¬ (pBase ≤ k ∧ k < pBase + 2 * pList.length) → m5 k = m2 k :=
    fun k h2' h3' h4' hs hp' => by
      rw [f5 k h4' (by omega), f4 k h3' hs hp', f3 k h2']
  have hm5_1 : m5 1 = (100 : ℤ) :=
    (hfr5_2 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      ((f2 1 (by omega) (by omega) (by omega)).trans hm1_1)
  have hm5_2 : m5 2 = (pBase : ℤ) :=
    (f5 2 (by omega) (by omega)).trans ((f4 2 (by omega) (by omega) (by omega)).trans hm3_2')
  obtain ⟨m6, h6, hm6_5, hm6_6, f6⟩ := iLoadRat_spec 5 6 1 4 50 100 vIdx m5 ord [] A B
    hm5_1 hm5_4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hBA
  have hm6_t : m6 5 = t.num ∧ m6 6 = (t.den : ℤ) := by
    have hdv := hm2_d vIdx (by omega)
    rw [hd_v] at hdv
    exact ⟨hm6_5.trans ((hfr5_2 (100 + 2 * vIdx) (by omega) (by omega) (by omega)
            (by omega) (by omega)).trans hdv.1),
           hm6_6.trans ((hfr5_2 (100 + 2 * vIdx + 1) (by omega) (by omega) (by omega)
            (by omega) (by omega)).trans hdv.2)⟩
  obtain ⟨m7, h7, hm7_7, hm7_8, f7⟩ := iLoadRat_spec 7 8 2 4 50 pBase vIdx m6 ord [] A B
    ((f6 2 (by omega) (by omega) (by omega) (by omega)).trans hm5_2)
    ((f6 4 (by omega) (by omega) (by omega) (by omega)).trans hm5_4)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hBA
  have hm7_b : m7 7 = b.num ∧ m7 8 = (b.den : ℤ) := by
    have hpv := hm4_p vIdx (by omega)
    rw [hp_v] at hpv
    exact ⟨hm7_7.trans ((f6 (pBase + 2 * vIdx) (by omega) (by omega) (by omega) (by omega)).trans
            ((f5 (pBase + 2 * vIdx) (by omega) (by omega)).trans hpv.1)),
           hm7_8.trans ((f6 (pBase + 2 * vIdx + 1) (by omega) (by omega) (by omega) (by omega)).trans
            ((f5 (pBase + 2 * vIdx + 1) (by omega) (by omega)).trans hpv.2))⟩
  have hfr7_5 : ∀ k, k ≠ 5 → k ≠ 6 → k ≠ 7 → k ≠ 8 → k ≠ 50 → k ≠ 51 → m7 k = m5 k :=
    fun k a1 a2 a3 a4 a5 a6 => (f7 k a3 a4 a5 a6).trans (f6 k a1 a2 a5 a6)
  have hm7_0 : m7 0 = (dList.length : ℤ) :=
    (hfr7_5 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      ((hfr5_2 0 (by omega) (by omega) (by omega) (by omega) (by omega)).trans hm2_0)
  have hm7_1 : m7 1 = (100 : ℤ) :=
    (hfr7_5 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hm5_1
  have hm7_4 : m7 4 = (vIdx : ℤ) :=
    (hfr7_5 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hm5_4
  have hm7_5 : m7 5 = t.num := (f7 5 (by omega) (by omega) (by omega) (by omega)).trans hm6_t.1
  have hm7_6 : m7 6 = (t.den : ℤ) :=
    (f7 6 (by omega) (by omega) (by omega) (by omega)).trans hm6_t.2
  have hm7_d : ∀ (u : ℕ) (hu : u < dList.length),
      m7 (100 + 2 * u) = (dList[u]).num ∧ m7 (100 + 2 * u + 1) = ((dList[u]).den : ℤ) := by
    intro u hu
    exact ⟨(hfr7_5 (100 + 2 * u) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)).trans
            ((hfr5_2 (100 + 2 * u) (by omega) (by omega) (by omega)
              (by omega) (by omega)).trans (hm2_d u hu).1),
           (hfr7_5 (100 + 2 * u + 1) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)).trans
            ((hfr5_2 (100 + 2 * u + 1) (by omega) (by omega) (by omega)
              (by omega) (by omega)).trans (hm2_d u hu).2)⟩
  -- Steps 8–10: hasBig, kappaNum, flags
  obtain ⟨m8, h8, hm8_9, f8⟩ := iComputeHasBig_spec dList m7 ord [] N A B
    hm7_0 hm7_1 hm7_d hd_sz (by omega) hBA (by omega)
  obtain ⟨m9, h9, hm9_keq, hm9_ksz, f9⟩ := iComputeKappaNum_spec t m8 ord [] N A B
    ((f8 5 (by omega) (by omega)).trans hm7_5)
    ((f8 6 (by omega) (by omega)).trans hm7_6)
    ht_sz (by omega) (by omega)
  have hfr9_7 : ∀ k, k ≠ 9 → k ≠ 10 → ¬ (20 ≤ k ∧ k ≤ 64) → m9 k = m7 k :=
    fun k a1 a2 a3 => (f9 k a2 (by omega)).trans (f8 k a1 a3)
  obtain ⟨m10, h10, hf11, hf12, hf13, hf14, hf15, f10⟩ :=
    iComputeFlags_spec dList vIdx t b m9 ord [] N A B
      ((hfr9_7 4 (by omega) (by omega) (by omega)).trans hm7_4)
      ((hfr9_7 5 (by omega) (by omega) (by omega)).trans hm7_5)
      ((hfr9_7 6 (by omega) (by omega) (by omega)).trans hm7_6)
      ((hfr9_7 7 (by omega) (by omega) (by omega)).trans hm7_b.1)
      ((hfr9_7 8 (by omega) (by omega) (by omega)).trans hm7_b.2)
      ((f9 9 (by omega) (by omega)).trans hm8_9)
      hm9_keq hm9_ksz ht_sz hb_sz (by omega) (by omega)
  have hfr10_7 : ∀ k, ¬ (9 ≤ k ∧ k ≤ 15) → ¬ (20 ≤ k ∧ k ≤ 64) → m10 k = m7 k :=
    fun k a1 a2 => (f10 k (by omega) a2).trans (hfr9_7 k (by omega) (by omega) a2)
  have hm10_0 : m10 0 = (dList.length : ℤ) := (hfr10_7 0 (by omega) (by omega)).trans hm7_0
  have hm10_1 : m10 1 = (100 : ℤ) := (hfr10_7 1 (by omega) (by omega)).trans hm7_1
  have hm10_4 : m10 4 = (vIdx : ℤ) := (hfr10_7 4 (by omega) (by omega)).trans hm7_4
  have hm10_5 : m10 5 = t.num := (hfr10_7 5 (by omega) (by omega)).trans hm7_5
  have hm10_6 : m10 6 = (t.den : ℤ) := (hfr10_7 6 (by omega) (by omega)).trans hm7_6
  have hm10_d : ∀ (u : ℕ) (hu : u < dList.length),
      m10 (100 + 2 * u) = (dList[u]).num ∧ m10 (100 + 2 * u + 1) = ((dList[u]).den : ℤ) :=
    fun u hu => ⟨(hfr10_7 (100 + 2 * u) (by omega) (by omega)).trans (hm7_d u hu).1,
                 (hfr10_7 (100 + 2 * u + 1) (by omega) (by omega)).trans (hm7_d u hu).2⟩
  -- Equivalence of flag predicates with `prepareCtrl` conditions
  have hv0_iff : vIdx = 0 ↔ v = none := by
    have haux : ∀ u : Option (Fin n), (optFinEquiv n u).1 = 0 ↔ u = none := by
      rintro (_ | i) <;> simp
    exact haux v
  have hbig_iff : (∃ x ∈ dList, sec7MQ < x) ↔ ∃ u : Option (Fin n), sec7MQ < d u := by
    constructor
    · rintro ⟨x, hx, hgt⟩
      rw [hd_ofFn, List.mem_ofFn] at hx
      rcases hx with ⟨k, rfl⟩
      exact ⟨(optFinEquiv n).symm k, hgt⟩
    · rintro ⟨u, hgt⟩
      refine ⟨d u, ?_, hgt⟩
      rw [hd_ofFn, List.mem_ofFn]
      exact ⟨optFinEquiv n u, by simp⟩
  have hbase_enc : ∀ (ht_pos : 0 < t),
      ClmDControls.encodeSimplexVertex ⟨n, d, q.2.2.1, q.2.2.2, v, ht_pos⟩ =
        ClmDFiniteLP.encodeListRat dList ++ [Γ'.blank] ++ ClmDFiniteLP.encodeNatΓ' vIdx := by
    intro ht_pos
    simp only [ClmDControls.encodeSimplexVertex, ← optToList_eq_allVertices_map, hd_opt,
      encodeListRat_controls_eq_finiteLP, ← encodeVertex_main_eq_controls,
      encodeVertex_main_eq_optFin, encodeNatBits_eq_finiteLP, vIdx]
  -- Step 11: dispatch
  set tMidMax : ℕ := K * (6000 * (N + 12)) + etaLenMax + 100
  set tWrap : ℕ := 3 + 30 + dList.length * (12 * N + 70) + 12 * vIdx.size + tMidMax +
    32 * ord.length
  have hwrap : ∀ (pre midOut : List Γ') (mid : IStmt) (tMid : ℕ),
      pre.length ≤ 3 → tMid ≤ tMidMax →
      (∀ mc acc, mc 5 = t.num → mc 6 = (t.den : ℤ) →
        ∃ md, IExec mid ⟨mc, ord, acc⟩ ⟨md, ord, acc ++ midOut⟩ tMid A B) →
      ∃ mf, IExec (iEmitWrapped pre mid) ⟨m10, ord, []⟩
        ⟨mf, [], pre ++ (ClmDFiniteLP.encodeListRat dList ++ [Γ'.blank] ++
          ClmDFiniteLP.encodeNatΓ' vIdx ++ [Γ'.blank] ++
          midOut ++ [Γ'.blank] ++ ClmDControls.encodeOrder (liftOrder π))⟩
        tWrap A B := by
    intro pre midOut mid tMid hpre htM hmid
    obtain ⟨mf, hex⟩ := iEmitWrapped_spec pre midOut ord mid tMid dList vIdx m10 N A B
      hm10_0 hm10_1 hm10_4 (by omega) hm10_d hd_sz (by omega) hBA (by omega)
      (fun mc acc h5' h6' => hmid mc acc (h5'.trans hm10_5) (h6'.trans hm10_6))
    rw [show addBraAux true ord = ClmDControls.encodeOrder (liftOrder π) from
      addBraAux_encodeOrder π] at hex
    exact ⟨mf, hex.weaken (by dsimp only [tWrap]; omega) le_rfl le_rfl⟩
  have hSR : ∀ (ht_pos : 0 < t) (hW : 0 < 1 - t) (hZ1),
      ∃ mf, IExec iBranchSR ⟨m10, ord, []⟩
        ⟨mf, [], encodeCtrlDispatch
          (.inr (.inl ⟨⟨n, d, q.2.2.1, q.2.2.2, v, ht_pos⟩, hW, z1Basic t, hZ1, liftOrder π⟩))⟩
        tWrap A B := by
    intro ht_pos hW hZ1
    have htM : z1Tags.length * (6000 * (N + 12)) + 1 ≤ tMidMax := by
      have := Nat.mul_le_mul_right (6000 * (N + 12)) (show z1Tags.length ≤ K by omega)
      dsimp only [tMidMax]; omega
    obtain ⟨mf, hex⟩ := hwrap [.bit true, .bit false]
      (ClmDFiniteLP.encodeListRat (z1Tags.flatMap fun tag => (List.range 21).map (tagControlVal t tag)))
      (iEmitTagList z1Tags) (z1Tags.length * (6000 * (N + 12)) + 1) (by decide) htM
      (fun mc acc h5' h6' => by
        obtain ⟨md, e, _⟩ := iEmitTagList_spec z1Tags t mc ord acc N A B h5' h6' ht_sz
          (by omega) (by omega)
        exact ⟨md, e⟩)
    refine ⟨mf, hex.eq_out ?_⟩
    simp only [encodeCtrlDispatch, ClmDControls.encodeSingleRival, hbase_enc ht_pos,
      encodeListRat_controls_eq_finiteLP, z1List_eq_tags, List.cons_append, List.nil_append,
      List.append_assoc]
  have hR0 : ∀ (ht_pos : 0 < t) (hlp) (hZ2),
      ∃ mf, IExec iBranchR0 ⟨m10, ord, []⟩
        ⟨mf, [], encodeCtrlDispatch
          (.inr (.inr (.inl ⟨⟨⟨n, d, q.2.2.1, q.2.2.2, v, ht_pos⟩, hlp⟩,
            z2Basic t, hZ2, liftOrder π⟩)))⟩
        tWrap A B := by
    intro ht_pos hlp hZ2
    have htM : z2Tags.length * (6000 * (N + 12)) + 1 ≤ tMidMax := by
      have := Nat.mul_le_mul_right (6000 * (N + 12)) (show z2Tags.length ≤ K by omega)
      dsimp only [tMidMax]; omega
    obtain ⟨mf, hex⟩ := hwrap [.bit true, .bit true, .bit false]
      (ClmDFiniteLP.encodeListRat (z2Tags.flatMap fun tag => (List.range 21).map (tagControlVal t tag)))
      (iEmitTagList z2Tags) (z2Tags.length * (6000 * (N + 12)) + 1) (by decide) htM
      (fun mc acc h5' h6' => by
        obtain ⟨md, e, _⟩ := iEmitTagList_spec z2Tags t mc ord acc N A B h5' h6' ht_sz
          (by omega) (by omega)
        exact ⟨md, e⟩)
    refine ⟨mf, hex.eq_out ?_⟩
    simp only [encodeCtrlDispatch, ClmDControls.encodeR0Eval, ClmDControls.encodeR0LP,
      hbase_enc ht_pos, encodeListRat_controls_eq_finiteLP, z2List_eq_tags,
      List.cons_append, List.nil_append, List.append_assoc]
  have hZ0 : ∀ (ht_pos : 0 < t) (h0) (hv0),
      ∃ mf, IExec iBranchZ0 ⟨m10, ord, []⟩
        ⟨mf, [], encodeCtrlDispatch
          (.inr (.inr (.inr ⟨⟨n, d, q.2.2.1, q.2.2.2, v, ht_pos⟩, 0, h0, hv0, liftOrder π⟩)))⟩
        tWrap A B := by
    intro ht_pos h0 hv0
    have hl0 : (ClmDControls.encodeRat 0).length ≤ etaLenMax := by
      dsimp only [etaLenMax]; omega
    obtain ⟨mf, hex⟩ := hwrap [.bit true, .bit true, .bit true]
      (ClmDControls.encodeRat 0) (iEmitList (ClmDControls.encodeRat 0))
      ((ClmDControls.encodeRat 0).length + 1) (by decide) (by dsimp only [tMidMax]; omega)
      (fun mc acc _ _ => ⟨mc, iEmitList_spec _ ⟨mc, ord, acc⟩ A B⟩)
    refine ⟨mf, hex.eq_out ?_⟩
    simp only [encodeCtrlDispatch, ClmDControls.encodeZEta, hbase_enc ht_pos,
      List.cons_append, List.nil_append, List.append_assoc]
  have hZE : ∀ (ht_pos : 0 < t) (h0) (hv0),
      ∃ mf, IExec iBranchZE ⟨m10, ord, []⟩
        ⟨mf, [], encodeCtrlDispatch
          (.inr (.inr (.inr ⟨⟨n, d, q.2.2.1, q.2.2.2, v, ht_pos⟩,
            sec7EtaQ t, h0, hv0, liftOrder π⟩)))⟩
        tWrap A B := by
    intro ht_pos h0 hv0
    obtain ⟨mf, hex⟩ := hwrap [.bit true, .bit true, .bit true]
      (ClmDControls.encodeRat (sec7EtaQ t)) iEmitEta (etaLenMax + 30) (by decide)
      (by dsimp only [tMidMax]; omega)
      (fun mc acc h5' h6' => by
        obtain ⟨md, e, _⟩ := iEmitEta_spec t mc ord acc N A B h5' h6' ht_sz (by omega) (by omega)
        exact ⟨md, e⟩)
    refine ⟨mf, hex.eq_out ?_⟩
    simp only [encodeCtrlDispatch, ClmDControls.encodeZEta, hbase_enc ht_pos,
      List.cons_append, List.nil_append, List.append_assoc]
  have hdisp : ∃ mf inp', IExec iDispatch ⟨m10, ord, []⟩
      ⟨mf, inp', encodeCtrlDispatch (prepareCtrl hbc q)⟩ (tWrap + 10) A B := by
    unfold iDispatch prepareCtrl
    dsimp only
    by_cases ht0 : t = 0
    · rw [dif_pos ht0]
      exact ⟨m10, ord, (IExec.ite_true (by omega) (hf11.mpr ht0)
        (IExec.emit (.bit false) ⟨m10, ord, []⟩ A B)).weaken (by omega) le_rfl le_rfl⟩
    · rw [dif_neg ht0]
      have hz11 : m10 11 = 0 := by_contra fun h => ht0 (hf11.mp h)
      have ht_pos : 0 < t := lt_of_le_of_ne (q.2.2.1 v) (Ne.symm ht0)
      by_cases htriv : v = none ∨ t = 1
      · rw [dif_pos htriv]
        have hnz12 : m10 12 ≠ 0 := hf12.mpr (htriv.imp hv0_iff.mpr id)
        obtain ⟨mf, hex⟩ := hZ0 ht_pos le_rfl (fun h => absurd h (lt_irrefl 0))
        exact ⟨mf, [], (IExec.ite_false (by omega) hz11 <|
          IExec.ite_true (by omega) hnz12 hex).weaken (by omega) le_rfl le_rfl⟩
      · rw [dif_neg htriv]
        have hz12 : m10 12 = 0 := by_contra fun h => htriv ((hf12.mp h).imp hv0_iff.mp id)
        by_cases hdom : sec7MQ ≤ t ∨ ∃ u : Option (Fin n), sec7MQ < d u
        · rw [dif_pos hdom]
          have hnz13 : m10 13 ≠ 0 := hf13.mpr (hdom.imp id hbig_iff.mpr)
          have hW : 0 < 1 - t := by
            have hle1 : t ≤ 1 :=
              (Finset.single_le_sum (f := d) (fun u _ => q.2.2.1 u) (Finset.mem_univ v)).trans_eq
                q.2.2.2
            have : t ≠ 1 := fun h => htriv (Or.inr h)
            linarith [lt_of_le_of_ne hle1 this]
          obtain ⟨mf, hex⟩ := hSR ht_pos hW (fun π1 => by
            change IsControl (t : ℝ)
              (orderPredecessorMass π1 (ClmDControls.singleRivalProb (t : ℝ) (1 - (t : ℝ))) none)
              (ClmDControls.controlOfRatBreakpoints
                (ClmDControls.smoothedBreakpointsQ t (predMass1Q t π1) 0))
            rw [← predMass1Q_cast]
            exact hbc t _ ht_pos (predMass1Q_bounds hW π1).1 (predMass1Q_bounds hW π1).2)
          exact ⟨mf, [], (IExec.ite_false (by omega) hz11 <|
            IExec.ite_false (by omega) hz12 <|
            IExec.ite_true (by omega) hnz13 hex).weaken (by omega) le_rfl le_rfl⟩
        · rw [dif_neg hdom]
          have hz13 : m10 13 = 0 := by_contra fun h => hdom ((hf13.mp h).imp id hbig_iff.mp)
          by_cases hlo : b ≤ sec7KappaQ t * t
          · rw [dif_pos hlo]
            have hnz14 : m10 14 ≠ 0 := hf14.mpr hlo
            by_cases hWle : 1 - t ≤ sec7MQ
            · rw [dif_pos hWle]
              have hnz15 : m10 15 ≠ 0 := hf15.mpr hWle
              have hW : 0 < 1 - t := by
                have hle1 : t ≤ 1 :=
                  (Finset.single_le_sum (f := d) (fun u _ => q.2.2.1 u) (Finset.mem_univ v)).trans_eq
                    q.2.2.2
                have : t ≠ 1 := fun h => htriv (Or.inr h)
                linarith [lt_of_le_of_ne hle1 this]
              obtain ⟨mf, hex⟩ := hSR ht_pos hW (fun π1 => by
                change IsControl (t : ℝ)
                  (orderPredecessorMass π1
                    (ClmDControls.singleRivalProb (t : ℝ) (1 - (t : ℝ))) none)
                  (ClmDControls.controlOfRatBreakpoints
                    (ClmDControls.smoothedBreakpointsQ t (predMass1Q t π1) 0))
                rw [← predMass1Q_cast]
                exact hbc t _ ht_pos (predMass1Q_bounds hW π1).1 (predMass1Q_bounds hW π1).2)
              exact ⟨mf, [], (IExec.ite_false (by omega) hz11 <|
                IExec.ite_false (by omega) hz12 <|
                IExec.ite_false (by omega) hz13 <|
                IExec.ite_true (by omega) hnz14 <|
                IExec.ite_true (by omega) hnz15 hex).weaken (by omega) le_rfl le_rfl⟩
            · rw [dif_neg hWle]
              have hz15 : m10 15 = 0 := by_contra fun h => hWle (hf15.mp h)
              have hWgt : sec7MQ < 1 - t := lt_of_not_ge hWle
              have hd_le : ∀ j : Option (Fin n), j ≠ v → d j ≤ sec7MQ := fun j _ =>
                le_of_not_gt fun hj => hdom (Or.inr ⟨j, hj⟩)
              obtain ⟨mf, hex⟩ := hR0 ht_pos ⟨hWgt, hd_le⟩ (fun π2 => by
                change IsControl (t : ℝ)
                  (orderPredecessorMass π2 (ClmDControls.r0Prob (t : ℝ) (1 - (t : ℝ))) none)
                  (ClmDControls.controlOfRatBreakpoints
                    (ClmDControls.smoothedBreakpointsQ t (predMass2Q t π2) 0))
                rw [← predMass2Q_cast]
                exact hbc t _ ht_pos (predMass2Q_bounds hWgt π2).1 (predMass2Q_bounds hWgt π2).2)
              exact ⟨mf, [], (IExec.ite_false (by omega) hz11 <|
                IExec.ite_false (by omega) hz12 <|
                IExec.ite_false (by omega) hz13 <|
                IExec.ite_true (by omega) hnz14 <|
                IExec.ite_false (by omega) hz15 hex).weaken (by omega) le_rfl le_rfl⟩
          · rw [dif_neg hlo]
            have hz14 : m10 14 = 0 := by_contra fun h => hlo (hf14.mp h)
            obtain ⟨mf, hex⟩ := hZE ht_pos (sec7EtaQ_nonneg t) (sec7EtaQ_valid t)
            exact ⟨mf, [], (IExec.ite_false (by omega) hz11 <|
              IExec.ite_false (by omega) hz12 <|
              IExec.ite_false (by omega) hz13 <|
              IExec.ite_false (by omega) hz14 hex).weaken (by omega) le_rfl le_rfl⟩
  obtain ⟨mf, inp', h11⟩ := hdisp
  have hall := IExec.seq h1 <| IExec.seq h2 <| IExec.seq h3 <| IExec.seq h4 <|
    IExec.seq h5 <| IExec.seq h6 <| IExec.seq h7 <| IExec.seq h8 <|
    IExec.seq h9 <| IExec.seq h10 h11
  refine ⟨mf, inp', ?_⟩
  change IExec iPrepareCtrl ⟨fun _ => 0, encodeDCtrlPair q.1, []⟩
    ⟨mf, inp', encodeCtrlDispatch (prepareCtrl hbc q)⟩
    (100000 * K * (N + 1) ^ 2) (100000 * K * (N + 1) ^ 2) (100000 * K * (N + 1) ^ 2)
  rw [henc_in]
  have hK1 : 1 ≤ K := by omega
  have hsq1 : N + 1 ≤ (N + 1) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
  have hKsq : (N + 1) ^ 2 ≤ K * (N + 1) ^ 2 := Nat.le_mul_of_pos_left _ hK1
  have hK_le_Ksq : K ≤ K * (N + 1) ^ 2 := Nat.le_mul_of_pos_right K (by omega)
  have hmid_bd : K * (6000 * (N + 12)) ≤ 72000 * (K * (N + 1) ^ 2) := by
    have h1' : 6000 * (N + 12) ≤ 72000 * (N + 1) ^ 2 := by omega
    calc K * (6000 * (N + 12)) ≤ K * (72000 * (N + 1) ^ 2) := Nat.mul_le_mul_left K h1'
      _ = 72000 * (K * (N + 1) ^ 2) := by ring
  have hNd : (ClmDMain.encodeListRat dList).length = Nd := rfl
  have hNp : (ClmDMain.encodeListRat pList).length = Np := rfl
  have hrest_bd : dList.length * (12 * N + 70) ≤ 100 * (N + 1) ^ 2 := by
    rw [hd_len]
    calc m * (12 * N + 70) ≤ (N + 1) * (100 * (N + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 100 * (N + 1) ^ 2 := by ring
  have hmul_assoc : 100000 * K * (N + 1) ^ 2 = 100000 * (K * (N + 1) ^ 2) := by ring
  refine hall.weaken ?_ ?_ ?_
  · dsimp only [tWrap, tMidMax]
    rw [hNd, hNp, hv_enc_len, hmul_assoc]
    omega
  · rw [hmul_assoc]; dsimp only [A]; omega
  · rw [hmul_assoc]; dsimp only [B]; omega

end UL.Proof_clm_d_main
