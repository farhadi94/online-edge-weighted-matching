import Mathlib
import UL.Proof.clm_d_main.H1_TM2Comb
import UL.Proof.clm_d_main.H4a_TM2IO

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace UL.Proof_clm_d_main.TM2Sort

open Computability UL.Proof_clm_d_finite_lp UL.Proof_clm_d_main.TM2IO

/-! ## 1. Rational cross-multiplication and counting-rank helper -/

private lemma rat_lt_iff_mul (a b : ℚ) :
    a < b ↔ a.num * (b.den : ℤ) < b.num * (a.den : ℤ) := by
  have ha : (0 : ℚ) < (a.den : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero a.den_nz)
  have hb : (0 : ℚ) < (b.den : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero b.den_nz)
  conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
  rw [div_lt_div_iff₀ ha hb]
  constructor <;> intro h <;> exact_mod_cast h

private lemma rat_eq_iff_mul (a b : ℚ) :
    a = b ↔ a.num * (b.den : ℤ) = b.num * (a.den : ℤ) := by
  have ha : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  have hb : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
  conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
  rw [div_eq_div_iff ha hb]
  constructor <;> intro h <;> exact_mod_cast h

private lemma sortBeats_iff_mul {m : ℕ} (pv : Fin m → ℚ) (j i : Fin m) :
    sortBeats pv j i ↔
      (pv i).num * ((pv j).den : ℤ) < (pv j).num * ((pv i).den : ℤ) ∨
      ((pv i).num * ((pv j).den : ℤ) = (pv j).num * ((pv i).den : ℤ) ∧ (j.1 : ℤ) < (i.1 : ℤ)) := by
  unfold sortBeats
  rw [rat_lt_iff_mul, rat_eq_iff_mul, Fin.lt_def]
  exact ⟨fun h => h.imp id (fun ⟨a, b⟩ => ⟨a, by exact_mod_cast b⟩),
         fun h => h.imp id (fun ⟨a, b⟩ => ⟨a, by exact_mod_cast b⟩)⟩

private def rankPrefix {m : ℕ} (pv : Fin m → ℚ) (i : Fin m) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin m => j.1 < k ∧ sortBeats pv j i).card

private lemma rankPrefix_zero {m : ℕ} (pv : Fin m → ℚ) (i : Fin m) :
    rankPrefix pv i 0 = 0 := by
  simp [rankPrefix]

private lemma rankPrefix_full {m : ℕ} (pv : Fin m → ℚ) (i : Fin m) :
    rankPrefix pv i m = sortRankNat pv i := by
  unfold rankPrefix sortRankNat
  congr 1
  ext j
  simp

private lemma rankPrefix_le_rank {m : ℕ} (pv : Fin m → ℚ) (i : Fin m) (k : ℕ) :
    rankPrefix pv i k ≤ sortRankNat pv i := by
  apply Finset.card_le_card
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2⟩

private lemma rankPrefix_succ {m : ℕ} (pv : Fin m → ℚ) (i : Fin m) {k : ℕ} (hk : k < m) :
    rankPrefix pv i (k + 1) =
      rankPrefix pv i k + if sortBeats pv ⟨k, hk⟩ i then 1 else 0 := by
  unfold rankPrefix
  by_cases hb : sortBeats pv ⟨k, hk⟩ i
  · rw [if_pos hb]
    have heq : (Finset.univ.filter fun j : Fin m => j.1 < k + 1 ∧ sortBeats pv j i) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin m => j.1 < k ∧ sortBeats pv j i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hjk, hj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | heq
        · exact Or.inr ⟨hlt, hj⟩
        · exact Or.inl heq
      · rintro (heq | ⟨hlt, hj⟩)
        · have hje : j = ⟨k, hk⟩ := Fin.ext heq
          exact ⟨by omega, hje ▸ hb⟩
        · exact ⟨by omega, hj⟩
    rw [heq, Finset.card_insert_of_notMem]
    simp
  · simp only [hb, ↓reduceIte, add_zero]
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hjk, hj⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | heq
      · exact ⟨hlt, hj⟩
      · exact absurd ((Fin.ext heq : j = ⟨k, hk⟩) ▸ hj) hb
    · rintro ⟨hlt, hj⟩; exact ⟨by omega, hj⟩

/-- Compute `sortRankNat pv ⟨i, hi⟩` into `rSlot`, reading `(num, den)` pairs of `pv`
at `mem[pBaseSlot]`, length `m` at `lenSlot`, index `i` at `iSlot`.
Uses scratch `sc..sc+11`. -/
def iComputeSortRankBody (rSlot iSlot pBaseSlot sc : ℕ) : IStmt :=
  .seq (iLoadRat (sc + 4) (sc + 5) pBaseSlot (sc + 2) (sc + 10)) <|
  .seq (.binOp .mul (sc + 6) sc (sc + 5)) <|
  .seq (.binOp .mul (sc + 7) (sc + 4) (sc + 1)) <|
  .seq (.binOp .lt (sc + 8) (sc + 6) (sc + 7)) <|
  .seq (.binOp .eq (sc + 9) (sc + 6) (sc + 7)) <|
  .seq (.binOp .lt (sc + 10) (sc + 2) iSlot) <|
  .seq (.binOp .mul (sc + 10) (sc + 9) (sc + 10)) <|
  .seq (.binOp .add (sc + 8) (sc + 8) (sc + 10)) <|
  iIfNz (sc + 8) (iInc rSlot (sc + 10))

def iComputeSortRank (rSlot iSlot lenSlot pBaseSlot sc : ℕ) : IStmt :=
  .seq (.setConst rSlot 0) <|
  .seq (iLoadRat sc (sc + 1) pBaseSlot iSlot (sc + 10)) <|
  iForRange (sc + 2) lenSlot (sc + 3) (iComputeSortRankBody rSlot iSlot pBaseSlot sc)

lemma iComputeSortRank_spec (rSlot iSlot lenSlot pBaseSlot sc pBase : ℕ)
    {m : ℕ} (pv : Fin m → ℚ) (i : Fin m)
    (mem : ℕ → ℤ) (inp out : List Γ') (S A B : ℕ)
    (hr_sc : rSlot < sc) (hi_sc : iSlot < sc) (hl_sc : lenSlot < sc) (hp_sc : pBaseSlot < sc)
    (hri : rSlot ≠ iSlot) (hrl : rSlot ≠ lenSlot) (hrp : rSlot ≠ pBaseSlot)
    (hsc_arr : sc + 12 ≤ pBase)
    (hA : pBase + 2 * m ≤ A)
    (hB2 : 2 ≤ B) (hBA : A.size ≤ B) (hBS : 2 * S ≤ B)
    (hpv_sz : ∀ j : Fin m, (pv j).num.natAbs.size + (pv j).den.size ≤ S)
    (hm_i : mem iSlot = (i.1 : ℤ))
    (hm_l : mem lenSlot = (m : ℤ))
    (hm_p : mem pBaseSlot = (pBase : ℤ))
    (hm_arr : ∀ j : Fin m,
      mem (pBase + 2 * j.1) = (pv j).num ∧ mem (pBase + 2 * j.1 + 1) = ((pv j).den : ℤ)) :
    ∃ mem', IExec (iComputeSortRank rSlot iSlot lenSlot pBaseSlot sc)
        ⟨mem, inp, out⟩ ⟨mem', inp, out⟩ (10 + 20 * m) A B ∧
      mem' rSlot = (sortRankNat pv i : ℤ) ∧
      ∀ a, a ≠ rSlot → ¬ (sc ≤ a ∧ a ≤ sc + 11) → mem' a = mem a := by
  obtain ⟨m0, h0, hm0r, hf0⟩ := step_setConst rSlot 0 mem inp out A B (by omega) (by simp)
  obtain ⟨m1, h1, hm1n, hm1d, hf1⟩ := iLoadRat_spec sc (sc + 1) pBaseSlot iSlot (sc + 10)
    pBase i.1 m0 inp out A B
    ((hf0 _ hrp.symm).trans hm_p) ((hf0 _ hri.symm).trans hm_i)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by have := i.2; omega) (by omega) hBA
  have hm1n' : m1 sc = (pv i).num := by
    rw [hm1n, hf0 (pBase + 2 * i.1) (by omega), (hm_arr i).1]
  have hm1d' : m1 (sc + 1) = ((pv i).den : ℤ) := by
    rw [hm1d, hf0 (pBase + 2 * i.1 + 1) (by omega), (hm_arr i).2]
  let Inv : ℕ → VMState → Prop := fun k vm =>
    vm.inp = inp ∧ vm.out = out ∧
    vm.mem rSlot = (rankPrefix pv i k : ℤ) ∧
    vm.mem sc = (pv i).num ∧ vm.mem (sc + 1) = ((pv i).den : ℤ) ∧
    ∀ a, a ≠ rSlot → ¬ (sc ≤ a ∧ a ≤ sc + 11) → vm.mem a = mem a
  have hm_sz : m.size ≤ B := (size_mono (show m ≤ A by omega)).trans hBA
  obtain ⟨st', hloop, _, _, _, hinp', hout', hmr', _, _, hfr'⟩ :=
    iForRange_spec_vm (sc + 2) lenSlot (sc + 3) (iComputeSortRankBody rSlot iSlot pBaseSlot sc)
      ⟨m1, inp, out⟩ m 16 A B
      (by dsimp only; rw [hf1 lenSlot (by omega) (by omega) (by omega) (by omega),
            hf0 lenSlot hrl.symm, hm_l])
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (max_le hm_sz (by omega))
      Inv
      (fun k s1 s2 hi ho hfm ⟨h1i, h1o, h1r, h1n, h1d, h1f⟩ =>
        ⟨hi ▸ h1i, ho ▸ h1o,
         (hfm rSlot (by omega) (by omega)).symm.trans h1r,
         (hfm sc (by omega) (by omega)).symm.trans h1n,
         (hfm (sc + 1) (by omega) (by omega)).symm.trans h1d,
         fun a har hasc => (hfm a (by omega) (by omega)).symm.trans (h1f a har hasc)⟩)
      ⟨rfl, rfl,
       by dsimp only; rw [hf1 rSlot (by omega) (by omega) (by omega) (by omega), hm0r,
            rankPrefix_zero]; rfl,
       hm1n', hm1d',
       fun a har hasc => (hf1 a (by omega) (by omega) (by omega) (by omega)).trans (hf0 a har)⟩
      (fun k s1 hk hsk hsl ⟨h1i, h1o, h1r, h1n, h1d, h1f⟩ => by
        let jf : Fin m := ⟨k, hk⟩
        have hs1_p : s1.mem pBaseSlot = (pBase : ℤ) :=
          (h1f _ hrp.symm (by omega)).trans hm_p
        have hs1_i : s1.mem iSlot = (i.1 : ℤ) :=
          (h1f _ hri.symm (by omega)).trans hm_i
        obtain ⟨a1, e1, ha1n, ha1d, fa1⟩ := iLoadRat_spec (sc + 4) (sc + 5) pBaseSlot (sc + 2)
          (sc + 10) pBase k s1.mem s1.inp s1.out A B hs1_p hsk
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) hBA
        have ha1n' : a1 (sc + 4) = (pv jf).num := by
          rw [ha1n, h1f (pBase + 2 * k) (by omega) (by omega)]; exact (hm_arr jf).1
        have ha1d' : a1 (sc + 5) = ((pv jf).den : ℤ) := by
          rw [ha1d, h1f (pBase + 2 * k + 1) (by omega) (by omega)]; exact (hm_arr jf).2
        have ha1_in : a1 sc = (pv i).num :=
          (fa1 _ (by omega) (by omega) (by omega) (by omega)).trans h1n
        have ha1_id : a1 (sc + 1) = ((pv i).den : ℤ) :=
          (fa1 _ (by omega) (by omega) (by omega) (by omega)).trans h1d
        have hsi := hpv_sz i
        have hsj := hpv_sz jf
        have hlhsB : ((pv i).num * ((pv jf).den : ℤ)).natAbs.size ≤ B := by
          have := size_int_mul_le (pv i).num ((pv jf).den : ℤ)
          rw [Int.natAbs_natCast] at this; omega
        have hrhsB : ((pv jf).num * ((pv i).den : ℤ)).natAbs.size ≤ B := by
          have := size_int_mul_le (pv jf).num ((pv i).den : ℤ)
          rw [Int.natAbs_natCast] at this; omega
        obtain ⟨a2, e2, ha2, fa2⟩ := step_binOp .mul (sc + 6) sc (sc + 5) a1 s1.inp s1.out A B
          (by omega) (by omega) (by omega) (by simpa [VBinOp.eval, ha1_in, ha1d'] using hlhsB)
        have ha2' : a2 (sc + 6) = (pv i).num * ((pv jf).den : ℤ) := by
          simpa [VBinOp.eval, ha1_in, ha1d'] using ha2
        obtain ⟨a3, e3, ha3, fa3⟩ := step_binOp .mul (sc + 7) (sc + 4) (sc + 1) a2 s1.inp s1.out A B
          (by omega) (by omega) (by omega)
          (by simpa [VBinOp.eval, fa2 (sc + 4) (by omega), fa2 (sc + 1) (by omega),
                ha1n', ha1_id] using hrhsB)
        have ha3' : a3 (sc + 7) = (pv jf).num * ((pv i).den : ℤ) := by
          simpa [VBinOp.eval, fa2 (sc + 4) (by omega), fa2 (sc + 1) (by omega),
            ha1n', ha1_id] using ha3
        obtain ⟨a4, e4, ha4, fa4⟩ := step_binOp .lt (sc + 8) (sc + 6) (sc + 7) a3 s1.inp s1.out A B
          (by omega) (by omega) (by omega) (size_zero_one_le (by omega))
        obtain ⟨a5, e5, ha5, fa5⟩ := step_binOp .eq (sc + 9) (sc + 6) (sc + 7) a4 s1.inp s1.out A B
          (by omega) (by omega) (by omega) (size_zero_one_le (by omega))
        obtain ⟨a6, e6, ha6, fa6⟩ := step_binOp .lt (sc + 10) (sc + 2) iSlot a5 s1.inp s1.out A B
          (by omega) (by omega) (by omega) (size_zero_one_le (by omega))
        set L : ℤ := (pv i).num * ((pv jf).den : ℤ)
        set R : ℤ := (pv jf).num * ((pv i).den : ℤ)
        have ha4' : a4 (sc + 8) = if L < R then 1 else 0 := by
          rw [ha4]; dsimp only [VBinOp.eval]; rw [fa3 (sc + 6) (by omega), ha2', ha3']
        have ha5' : a5 (sc + 9) = if L = R then 1 else 0 := by
          rw [ha5]; dsimp only [VBinOp.eval]
          rw [fa4 (sc + 6) (by omega), fa3 (sc + 6) (by omega), ha2',
            fa4 (sc + 7) (by omega), ha3']
        have ha6' : a6 (sc + 10) = if (k : ℤ) < (i.1 : ℤ) then 1 else 0 := by
          have hfr5 : ∀ a, ¬ (sc + 4 ≤ a ∧ a ≤ sc + 11) → a5 a = s1.mem a := fun a ha => by
            rw [fa5 a (by omega), fa4 a (by omega), fa3 a (by omega), fa2 a (by omega),
              fa1 a (by omega) (by omega) (by omega) (by omega)]
          rw [ha6]; dsimp only [VBinOp.eval]
          rw [hfr5 (sc + 2) (by omega), hfr5 iSlot (by omega), hsk, hs1_i]
        have hmul_eq : VBinOp.mul.eval (a6 (sc + 9)) (a6 (sc + 10)) =
            if L = R ∧ (k : ℤ) < (i.1 : ℤ) then 1 else 0 := by
          dsimp only [VBinOp.eval]; rw [fa6 (sc + 9) (by omega), ha5', ha6']
          by_cases h1' : L = R <;> by_cases h2' : (k : ℤ) < (i.1 : ℤ) <;> simp [h1', h2']
        obtain ⟨a7, e7, ha7, fa7⟩ := step_binOp .mul (sc + 10) (sc + 9) (sc + 10) a6 s1.inp s1.out
          A B (by omega) (by omega) (by omega) (by rw [hmul_eq]; exact size_zero_one_le (by omega))
        have ha7' : a7 (sc + 10) = if L = R ∧ (k : ℤ) < (i.1 : ℤ) then 1 else 0 :=
          ha7.trans hmul_eq
        have hadd_eq : VBinOp.add.eval (a7 (sc + 8)) (a7 (sc + 10)) =
            if sortBeats pv jf i then 1 else 0 := by
          dsimp only [VBinOp.eval]
          rw [fa7 (sc + 8) (by omega), fa6 (sc + 8) (by omega), fa5 (sc + 8) (by omega),
            ha4', ha7']
          have hsb : sortBeats pv jf i ↔ L < R ∨ (L = R ∧ (k : ℤ) < (i.1 : ℤ)) :=
            sortBeats_iff_mul pv jf i
          by_cases hlt : L < R
          · have hne : L ≠ R := ne_of_lt hlt
            rw [if_pos hlt, if_neg (fun h => hne h.1), if_pos (hsb.mpr (Or.inl hlt))]
            rfl
          · by_cases heq : L = R
            · by_cases hki : (k : ℤ) < (i.1 : ℤ)
              · rw [if_neg hlt, if_pos ⟨heq, hki⟩, if_pos (hsb.mpr (Or.inr ⟨heq, hki⟩))]; rfl
              · rw [if_neg hlt, if_neg (fun h => hki h.2),
                  if_neg (fun h => (hsb.mp h).elim hlt (fun h' => hki h'.2))]; rfl
            · rw [if_neg hlt, if_neg (fun h => heq h.1),
                if_neg (fun h => (hsb.mp h).elim hlt (fun h' => heq h'.1))]; rfl
        obtain ⟨a8, e8, ha8, fa8⟩ := step_binOp .add (sc + 8) (sc + 8) (sc + 10) a7 s1.inp s1.out
          A B (by omega) (by omega) (by omega) (by rw [hadd_eq]; exact size_zero_one_le (by omega))
        have ha8' : a8 (sc + 8) = if sortBeats pv jf i then 1 else 0 := ha8.trans hadd_eq
        have hfr8 : ∀ a, ¬ (sc + 4 ≤ a ∧ a ≤ sc + 11) → a8 a = s1.mem a := fun a ha => by
          rw [fa8 a (by omega), fa7 a (by omega), fa6 a (by omega), fa5 a (by omega),
            fa4 a (by omega), fa3 a (by omega), fa2 a (by omega),
            fa1 a (by omega) (by omega) (by omega) (by omega)]
        have ha8r : a8 rSlot = (rankPrefix pv i k : ℤ) := (hfr8 _ (by omega)).trans h1r
        have hstep9 : ∃ a9,
            IExec (iIfNz (sc + 8) (iInc rSlot (sc + 10))) ⟨a8, s1.inp, s1.out⟩
              ⟨a9, s1.inp, s1.out⟩ 3 A B ∧
            a9 rSlot = (rankPrefix pv i (k + 1) : ℤ) ∧
            ∀ a, a ≠ rSlot → a ≠ sc + 10 → a9 a = a8 a := by
          by_cases hb : sortBeats pv jf i
          · have hlt_m : rankPrefix pv i k + 1 ≤ A := by
              have := (rankPrefix_le_rank pv i k).trans_lt (sortRankNat_lt pv i)
              omega
            obtain ⟨a9, e9, ha9r, fa9⟩ := step_inc rSlot (sc + 10) a8 s1.inp s1.out A B
              (by omega) (by omega) (by omega) (by omega)
              (by rw [ha8r]; exact size_add_one_nat hlt_m hBA)
            refine ⟨a9, iIfNz_true (by omega) (by dsimp only; rw [ha8', if_pos hb]; omega) e9,
              ?_, fa9⟩
            rw [ha9r, ha8r, rankPrefix_succ pv i hk, if_pos hb]; push_cast; rfl
          · refine ⟨a8, (iIfNz_false (by omega)
                (by dsimp only; rw [ha8', if_neg hb])).weaken (by omega) le_rfl le_rfl,
              ?_, fun _ _ _ => rfl⟩
            rw [ha8r, rankPrefix_succ pv i hk, if_neg hb, Nat.add_zero]
        obtain ⟨a9, e9, ha9r, fa9⟩ := hstep9
        have hbody := IExec.seq e1 <| IExec.seq e2 <| IExec.seq e3 <| IExec.seq e4 <|
          IExec.seq e5 <| IExec.seq e6 <| IExec.seq e7 <| IExec.seq e8 e9
        have hfr9 : ∀ a, a ≠ rSlot → ¬ (sc + 4 ≤ a ∧ a ≤ sc + 11) → a9 a = s1.mem a :=
          fun a har ha => (fa9 a har (by omega)).trans (hfr8 a ha)
        refine ⟨⟨a9, s1.inp, s1.out⟩, hbody.weaken (by omega) le_rfl le_rfl,
          (hfr9 _ (by omega) (by omega)).trans hsk,
          (hfr9 _ hrl.symm (by omega)).trans hsl,
          h1i, h1o, ha9r,
          (hfr9 _ (by omega) (by omega)).trans h1n,
          (hfr9 _ (by omega) (by omega)).trans h1d,
          fun a har hasc => (hfr9 a har (by omega)).trans (h1f a har hasc)⟩)
  cases st'
  dsimp only at hinp' hout' hmr' hfr'
  rw [hinp', hout'] at hloop
  refine ⟨_, (IExec.seq h0 (IExec.seq h1 hloop)).weaken (by omega) le_rfl le_rfl,
    by rw [hmr', rankPrefix_full], hfr'⟩

/-! ## 2. Prefix-emission helpers and `sortSimplex` / `unsortVec` programs -/

lemma list_take_succ_getElem {α : Type*} :
    ∀ (xs : List α) (k : ℕ) (hk : k < xs.length),
      xs.take (k + 1) = xs.take k ++ [xs[k]]
  | [], _, hk => by simp at hk
  | a :: t, 0, _ => by simp
  | a :: t, k + 1, hk => by
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
    exact congrArg (a :: ·) (list_take_succ_getElem t k (by simpa using hk))

lemma encodeListRat_finLP_append (a b : List ℚ) :
    ClmDFiniteLP.encodeListRat (a ++ b) =
      ClmDFiniteLP.encodeListRat a ++ ClmDFiniteLP.encodeListRat b := by
  simp [ClmDFiniteLP.encodeListRat, List.flatMap_append]

lemma encodeListRat_main_append (a b : List ℚ) :
    ClmDMain.encodeListRat (a ++ b) =
      ClmDMain.encodeListRat a ++ ClmDMain.encodeListRat b := by
  simp [ClmDMain.encodeListRat, List.flatMap_append]

def iSortFillBody : IStmt :=
  .seq (iComputeSortRank 5 3 0 1 50) (iStoreArr 2 5 3 50)

def iSortEmitBody : IStmt :=
  .seq (iLoadArr 5 2 3 50) <|
  .seq (iLoadRat 6 7 1 5 50) <|
  iEmitFinLPRat 6 7 50

def iSortSimplex : IStmt :=
  .seq (.setConst 1 100) <|
  .seq (iParseMainRats 0 1 50) <|
  .seq (.copy 2 54) <|
  .seq (iForRange 3 0 4 iSortFillBody) <|
  iForRange 3 0 4 iSortEmitBody

def iUnsortEmitBody : IStmt :=
  .seq (iComputeSortRank 5 3 0 2 50) <|
  .seq (iLoadRat 6 7 1 5 50) <|
  iEmitMainRat 6 7 50

def iUnsortVec : IStmt :=
  .seq (.setConst 1 100) <|
  .seq (iParseMainRats 0 1 50) <|
  .seq (.copy 2 54) <|
  .seq (iParseMainRats 8 2 50) <|
  iForRange 3 0 4 iUnsortEmitBody

def encodeDSortedMain (q : ValidDSorted) : List Γ' :=
  ClmDMain.encodeListRat q.1.1 ++ [Γ'.blank] ++ ClmDMain.encodeSimplexInput q.1.2

lemma encodeDSortedMain_injective : Function.Injective encodeDSortedMain := by
  intro q₁ q₂ h
  simp only [encodeDSortedMain, List.append_assoc, List.cons_append, List.nil_append] at h
  have ⟨h1, h2⟩ := ClmDMain.append_sep_inj
    (ClmDMain.encodeListRat_not_mem_blank q₁.1.1)
    (ClmDMain.encodeListRat_not_mem_blank q₂.1.1) h
  exact Subtype.ext (Prod.ext
    (ClmDMain.encodeListRat_injective h1)
    (ClmDMain.encodeSimplexInput_injective h2))

noncomputable def finEncValidDSortedMain : FinEncoding ValidDSorted :=
  ClmDMain.finEncodingOfInj encodeDSortedMain encodeDSortedMain_injective

end UL.Proof_clm_d_main.TM2Sort

namespace UL.Proof_clm_d_main

open Computability UL.Proof_clm_d_finite_lp UL.Proof_clm_d_main.TM2IO UL.Proof_clm_d_main.TM2Sort

theorem sortSimplex_polyTime :
    Nonempty (Turing.TM2ComputableInPolyTime
      ClmDMain.finEncodingSimplexInput ClmDFiniteLP.finEncodingSortedSimplexInput sortSimplex) := by
  refine iStmtPolyComputable_to_tm2 _ _ rfl rfl _ ?_
  refine IStmtPolyComputable.of_nat_bounds _ _ _ iSortSimplex 300 2 (fun inp => ?_)
  dsimp only
  set xs : List ℚ := optToList inp.p
  set m : ℕ := inp.n + 1
  set pv : Fin m → ℚ := simplexFinVec inp
  have hxs_eq : xs = List.ofFn pv := optToList_eq_ofFn inp.p
  have hxs_len : xs.length = m := optToList_length inp.p
  have henc_in : ClmDMain.finEncodingSimplexInput.encode inp = ClmDMain.encodeListRat xs := rfl
  set N : ℕ := (ClmDMain.encodeListRat xs).length
  have hm_le : m ≤ N := hxs_len ▸ encodeListRat_main_len_ge xs
  have hxs_sz : ∀ q ∈ xs, q.num.natAbs.size + q.den.size ≤ N :=
    fun _ hq => encodeListRat_main_mem_size hq
  have hpv_sz : ∀ j : Fin m, (pv j).num.natAbs.size + (pv j).den.size ≤ N := by
    intro j
    apply hxs_sz
    rw [hxs_eq]
    exact List.mem_ofFn.mpr ⟨j, rfl⟩
  set A : ℕ := 100 + 3 * N + 10
  set B : ℕ := 3 * N + 200
  have hBA : A.size ≤ B := (size_le_self A).trans (by omega)
  have hm_sz : m.size ≤ B := (size_mono (show m ≤ A by omega)).trans hBA
  set invBase : ℕ := 100 + 2 * m
  -- Step 1: setConst 1 100
  obtain ⟨m1, h1, hm1_1, _⟩ := step_setConst 1 100 (fun _ => 0)
    (ClmDMain.encodeListRat xs) [] A B (by omega)
    (size_const_le (c := 7) (by decide) (by omega))
  -- Step 2: parse xs at 100
  obtain ⟨m2, h2, hm2_0, hm2_54, hm2_arr, hf2⟩ := iParseMainRats_spec 0 1 50 100 m1
    xs [] [] A B (by decide) hm1_1 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hBA (fun q hq => by have := hxs_sz q hq; omega)
  simp only [List.append_nil, List.tail_nil] at h2
  have hm2_0' : m2 0 = (m : ℤ) := by rwa [hxs_len] at hm2_0
  have hm2_54' : m2 54 = (invBase : ℤ) := by simpa [hxs_len, invBase] using hm2_54
  have hm2_1 : m2 1 = (100 : ℤ) := (hf2 1 (by omega) (by omega) (by omega)).trans hm1_1
  have hm2_pv : ∀ j : Fin m,
      m2 (100 + 2 * j.1) = (pv j).num ∧ m2 (100 + 2 * j.1 + 1) = ((pv j).den : ℤ) := by
    intro j
    have hj : j.1 < xs.length := by omega
    have hget : xs[j.1] = pv j := by simp only [hxs_eq, List.getElem_ofFn, Fin.eta]
    simpa [hget] using hm2_arr j.1 hj
  -- Step 3: copy 2 54
  obtain ⟨m3, h3, hm3_2, hf3⟩ := step_copy 2 54 m2 [] [] A B (by omega) (by omega)
  have hm3_2' : m3 2 = (invBase : ℤ) := hm3_2.trans hm2_54'
  have hm3_0 : m3 0 = (m : ℤ) := (hf3 0 (by omega)).trans hm2_0'
  have hm3_1 : m3 1 = (100 : ℤ) := (hf3 1 (by omega)).trans hm2_1
  have hm3_pv : ∀ j : Fin m,
      m3 (100 + 2 * j.1) = (pv j).num ∧ m3 (100 + 2 * j.1 + 1) = ((pv j).den : ℤ) := fun j =>
    ⟨(hf3 _ (by omega)).trans (hm2_pv j).1, (hf3 _ (by omega)).trans (hm2_pv j).2⟩
  -- Step 4: fill inverse permutation inv[sortRankNat pv i] = i
  let Inv1 : ℕ → VMState → Prop := fun k vm =>
    vm.inp = [] ∧ vm.out = [] ∧ vm.mem 1 = (100 : ℤ) ∧ vm.mem 2 = (invBase : ℤ) ∧
    (∀ j : Fin m, vm.mem (100 + 2 * j.1) = (pv j).num ∧
      vm.mem (100 + 2 * j.1 + 1) = ((pv j).den : ℤ)) ∧
    (∀ a : Fin m, a.1 < k → vm.mem (invBase + sortRankNat pv a) = (a.1 : ℤ))
  obtain ⟨st4, h4, _, hst4_0, _, h4i, h4o, h4_1, h4_2, h4_pv, h4_inv⟩ :=
    iForRange_spec_vm 3 0 4 iSortFillBody ⟨m3, [], []⟩ m (12 + 20 * m) A B
      hm3_0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (max_le hm_sz (by omega)) Inv1
      (fun k s1 s2 hi ho hfm ⟨a, b, c, d, e, f⟩ =>
        ⟨hi ▸ a, ho ▸ b,
         (hfm 1 (by omega) (by omega)).symm.trans c,
         (hfm 2 (by omega) (by omega)).symm.trans d,
         fun j => ⟨(hfm _ (by omega) (by omega)).symm.trans (e j).1,
                   (hfm _ (by omega) (by omega)).symm.trans (e j).2⟩,
         fun x hx => (hfm _ (by omega) (by omega)).symm.trans (f x hx)⟩)
      ⟨rfl, rfl, hm3_1, hm3_2', hm3_pv, fun _ hx => by omega⟩
      (fun k s1 hk hs3 hs0 ⟨hi, ho, h_1, h_2, h_pv, h_inv⟩ => by
        let kf : Fin m := ⟨k, hk⟩
        obtain ⟨a1, e1, ha1r, fa1⟩ := iComputeSortRank_spec 5 3 0 1 50 100 pv kf
          s1.mem s1.inp s1.out N A B
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) hBA (by omega) hpv_sz hs3 hs0 h_1 h_pv
        have hr_lt : sortRankNat pv kf < m := sortRankNat_lt pv kf
        obtain ⟨a2, e2, ha2w, fa2⟩ := iStoreArr_spec 2 5 3 50 ⟨a1, s1.inp, s1.out⟩
          invBase (sortRankNat pv kf) A B
          ((fa1 2 (by omega) (by omega)).trans h_2) ha1r
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hBA
        have ha1_3 : a1 3 = (k : ℤ) := (fa1 3 (by omega) (by omega)).trans hs3
        refine ⟨⟨a2, s1.inp, s1.out⟩, (IExec.seq e1 e2).weaken (by omega) le_rfl le_rfl,
          (fa2 3 (by omega) (by omega)).trans ha1_3,
          (fa2 0 (by omega) (by omega)).trans ((fa1 0 (by omega) (by omega)).trans hs0),
          hi, ho,
          (fa2 1 (by omega) (by omega)).trans ((fa1 1 (by omega) (by omega)).trans h_1),
          (fa2 2 (by omega) (by omega)).trans ((fa1 2 (by omega) (by omega)).trans h_2),
          fun j => by
            have hj := j.2
            exact ⟨(fa2 _ (by omega) (by omega)).trans ((fa1 _ (by omega) (by omega)).trans (h_pv j).1),
                   (fa2 _ (by omega) (by omega)).trans ((fa1 _ (by omega) (by omega)).trans (h_pv j).2)⟩,
          fun x hx => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | heq
        · have hne_x : x ≠ kf := fun h => by have := congrArg Fin.val h; dsimp [kf] at this; omega
          have hne_r : sortRankNat pv x ≠ sortRankNat pv kf := fun h =>
            hne_x (sortRank_injective pv (Fin.ext h))
          exact (fa2 _ (by omega) (by omega)).trans
            ((fa1 _ (by omega) (by omega)).trans (h_inv x hlt))
        · have hxe : x = kf := Fin.ext heq
          dsimp only at ha2w ⊢; rw [hxe, ha2w, ha1_3])
  have h4_symm : ∀ r : Fin m,
      st4.mem (invBase + r.1) = (((sortPerm pv).symm r).1 : ℤ) := by
    intro r
    have ha := h4_inv ((sortPerm pv).symm r) ((sortPerm pv).symm r).2
    have hr : sortRankNat pv ((sortPerm pv).symm r) = r.1 :=
      congrArg Fin.val ((sortPerm pv).apply_symm_apply r)
    rwa [hr] at ha
  -- Step 5: emit sorted list
  set sortedList : List ℚ := List.ofFn (sortSimplex inp).p
  have hsort_len : sortedList.length = m := by simp [sortedList, sortSimplex, m]
  let Inv2 : ℕ → VMState → Prop := fun k vm =>
    vm.inp = [] ∧ vm.out = ClmDFiniteLP.encodeListRat (sortedList.take k) ∧
    vm.mem 1 = (100 : ℤ) ∧ vm.mem 2 = (invBase : ℤ) ∧
    (∀ j : Fin m, vm.mem (100 + 2 * j.1) = (pv j).num ∧
      vm.mem (100 + 2 * j.1 + 1) = ((pv j).den : ℤ)) ∧
    (∀ r : Fin m, vm.mem (invBase + r.1) = (((sortPerm pv).symm r).1 : ℤ))
  obtain ⟨st5, h5, _, _, _, h5i, h5o, _, _, _, _⟩ :=
    iForRange_spec_vm 3 0 4 iSortEmitBody st4 m (12 * N + 68) A B
      hst4_0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (max_le hm_sz (by omega)) Inv2
      (fun k s1 s2 hi ho hfm ⟨a, b, c, d, e, f⟩ =>
        ⟨hi ▸ a, ho ▸ b,
         (hfm 1 (by omega) (by omega)).symm.trans c,
         (hfm 2 (by omega) (by omega)).symm.trans d,
         fun j => ⟨(hfm _ (by omega) (by omega)).symm.trans (e j).1,
                   (hfm _ (by omega) (by omega)).symm.trans (e j).2⟩,
         fun r => (hfm _ (by omega) (by omega)).symm.trans (f r)⟩)
      ⟨h4i, by simpa [ClmDFiniteLP.encodeListRat] using h4o, h4_1, h4_2, h4_pv, h4_symm⟩
      (fun k s1 hk hs3 hs0 ⟨hi, ho, h_1, h_2, h_pv, h_symm⟩ => by
        let rf : Fin m := ⟨k, hk⟩
        let af : Fin m := (sortPerm pv).symm rf
        obtain ⟨a1, e1, ha1, fa1⟩ := iLoadArr_spec 5 2 3 50 s1 invBase k A B
          h_2 hs3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hBA
        have ha1' : a1 5 = (af.1 : ℤ) := ha1.trans (h_symm rf)
        obtain ⟨a2, e2, ha2n, ha2d, fa2⟩ := iLoadRat_spec 6 7 1 5 50 100 af.1 a1 s1.inp s1.out A B
          ((fa1 1 (by omega) (by omega)).trans h_1) ha1'
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by have := af.2; omega) (by omega) hBA
        have ha2n' : a2 6 = (pv af).num :=
          ha2n.trans ((fa1 _ (by omega) (by omega)).trans (h_pv af).1)
        have ha2d' : a2 7 = ((pv af).den : ℤ) :=
          ha2d.trans ((fa1 _ (by omega) (by omega)).trans (h_pv af).2)
        have hsz_a := hpv_sz af
        obtain ⟨a3, e3, fa3⟩ := iEmitFinLPRat_spec 6 7 50 a2 s1.inp s1.out (pv af) A B
          ha2n' ha2d' (by omega) (by omega) (by omega) (by omega)
        have hfr : ∀ a, a ≠ 5 → a ≠ 6 → a ≠ 7 → ¬ (50 ≤ a ∧ a ≤ 54) → a3 a = s1.mem a :=
          fun a h5' h6' h7' hs =>
            (fa3 a hs).trans ((fa2 a h6' h7' (by omega) (by omega)).trans (fa1 a h5' (by omega)))
        have hget : sortedList[k]'(by omega) = pv af := by
          simp only [sortedList, List.getElem_ofFn]
          rfl
        have hout' : s1.out ++ ClmDFiniteLP.encodeRat (pv af) =
            ClmDFiniteLP.encodeListRat (sortedList.take (k + 1)) := by
          rw [ho, list_take_succ_getElem sortedList k (by omega), encodeListRat_finLP_append, hget]
          simp [ClmDFiniteLP.encodeListRat]
        refine ⟨⟨a3, s1.inp, s1.out ++ ClmDFiniteLP.encodeRat (pv af)⟩,
          (IExec.seq e1 (IExec.seq e2 e3)).weaken (by omega) le_rfl le_rfl,
          (hfr 3 (by omega) (by omega) (by omega) (by omega)).trans hs3,
          (hfr 0 (by omega) (by omega) (by omega) (by omega)).trans hs0,
          hi, hout',
          (hfr 1 (by omega) (by omega) (by omega) (by omega)).trans h_1,
          (hfr 2 (by omega) (by omega) (by omega) (by omega)).trans h_2,
          fun j => ⟨(hfr _ (by omega) (by omega) (by omega) (by omega)).trans (h_pv j).1,
                    (hfr _ (by omega) (by omega) (by omega) (by omega)).trans (h_pv j).2⟩,
          fun r => (hfr _ (by omega) (by omega) (by omega) (by omega)).trans (h_symm r)⟩)
  have hall := IExec.seq h1 <| IExec.seq h2 <| IExec.seq h3 <| IExec.seq h4 h5
  have hout_eq : st5.out = ClmDFiniteLP.finEncodingSortedSimplexInput.encode (sortSimplex inp) := by
    rw [h5o, List.take_of_length_le (by omega)]
    rfl
  rcases st5 with ⟨m5, i5, o5⟩
  dsimp only at h5i hout_eq
  rw [h5i, hout_eq] at hall
  refine ⟨m5, [], ?_⟩
  rw [henc_in]
  change IExec iSortSimplex ⟨fun _ => 0, ClmDMain.encodeListRat xs, []⟩
    ⟨m5, [], ClmDFiniteLP.finEncodingSortedSimplexInput.encode (sortSimplex inp)⟩
    (300 * (N + 1) ^ 2) (300 * (N + 1) ^ 2) (300 * (N + 1) ^ 2)
  have hN_eq : (ClmDMain.encodeListRat xs).length = N := rfl
  have hsq : N + 1 ≤ (N + 1) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
  have hb1 : m * (12 + 20 * m + 4) ≤ 20 * (N + 1) ^ 2 :=
    calc m * (12 + 20 * m + 4) ≤ (N + 1) * (20 * (N + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 20 * (N + 1) ^ 2 := by ring
  have hb2 : m * (12 * N + 68 + 4) ≤ 72 * (N + 1) ^ 2 :=
    calc m * (12 * N + 68 + 4) ≤ (N + 1) * (72 * (N + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 72 * (N + 1) ^ 2 := by ring
  exact hall.weaken (by rw [hN_eq]; omega)
    (by dsimp only [A]; omega) (by dsimp only [B]; omega)

theorem unsortVec_polyTime :
    Nonempty (Turing.TM2ComputableInPolyTime
      finEncValidDSorted ClmDMain.finEncodingListRat unsortVec) := by
  have hstrip : Nonempty (Turing.TM2ComputableInPolyTime
      finEncValidDSorted finEncValidDSortedMain id) := by
    refine stripBra_of_enc _ _ rfl rfl id (fun q => ?_)
    change (encodeDSortedPair q.1).filter (fun g => decide (g ≠ Γ'.bra)) = encodeDSortedMain q
    simp only [encodeDSortedPair, encodeDSortedMain, List.filter_append, List.filter_cons,
      List.filter_nil]
    have h1 : (ClmDFiniteLP.encodeListRat q.1.1).filter (fun g => decide (g ≠ Γ'.bra)) =
        ClmDMain.encodeListRat q.1.1 := by
      rw [← encodeListRat_controls_eq_finiteLP]
      exact encodeListRat_controls_filter_bra q.1.1
    have h2 : decide (Γ'.blank ≠ Γ'.bra) = true := by decide
    have h3 : (ClmDMain.encodeSimplexInput q.1.2).filter (fun g => decide (g ≠ Γ'.bra)) =
        ClmDMain.encodeSimplexInput q.1.2 := by
      apply List.filter_eq_self.mpr
      intro g hg
      simp only [decide_eq_true_eq]
      intro heq
      exact encodeListRat_main_not_mem_bra (optToList q.1.2.p) (heq ▸ hg)
    rw [h1, h2, h3]
    simp
  have hmain : Nonempty (Turing.TM2ComputableInPolyTime
      finEncValidDSortedMain ClmDMain.finEncodingListRat unsortVec) := by
    refine iStmtPolyComputable_to_tm2 _ _ rfl rfl _ ?_
    refine IStmtPolyComputable.of_nat_bounds _ _ _ iUnsortVec 300 2 (fun q => ?_)
    dsimp only
    set dList : List ℚ := q.1.1
    set inp : ClmDMain.SimplexInput := q.1.2
    set pList : List ℚ := optToList inp.p
    set m : ℕ := inp.n + 1
    set pv : Fin m → ℚ := simplexFinVec inp
    have hd_len : dList.length = m := q.2
    have hp_len : pList.length = m := optToList_length inp.p
    have hp_eq : pList = List.ofFn pv := optToList_eq_ofFn inp.p
    have henc_in : encodeDSortedMain q =
        ClmDMain.encodeListRat dList ++ (Γ'.blank :: ClmDMain.encodeListRat pList) := by
      simp [encodeDSortedMain, dList, inp, pList, encodeSimplexInput_eq_optToList,
        List.append_assoc]
    set N : ℕ := (encodeDSortedMain q).length
    set Nd : ℕ := (ClmDMain.encodeListRat dList).length
    set Np : ℕ := (ClmDMain.encodeListRat pList).length
    have hN_sum : N = Nd + (Np + 1) := by
      dsimp only [N, Nd, Np]; rw [henc_in]; simp [List.length_append]
    have hm_le : m ≤ N := by
      have := encodeListRat_main_len_ge dList
      omega
    have hd_sz : ∀ x ∈ dList, x.num.natAbs.size + x.den.size ≤ N := fun x hx => by
      have := encodeListRat_main_mem_size hx; omega
    have hp_sz : ∀ x ∈ pList, x.num.natAbs.size + x.den.size ≤ N := fun x hx => by
      have := encodeListRat_main_mem_size hx; omega
    have hpv_sz : ∀ j : Fin m, (pv j).num.natAbs.size + (pv j).den.size ≤ N := by
      intro j; apply hp_sz; rw [hp_eq]; exact List.mem_ofFn.mpr ⟨j, rfl⟩
    set A : ℕ := 100 + 4 * N + 10
    set B : ℕ := 4 * N + 200
    have hBA : A.size ≤ B := (size_le_self A).trans (by omega)
    have hm_sz : m.size ≤ B := (size_mono (show m ≤ A by omega)).trans hBA
    set pBase : ℕ := 100 + 2 * m
    let stop1 : List Γ' := Γ'.blank :: ClmDMain.encodeListRat pList
    -- Step 1: setConst 1 100
    obtain ⟨m1, h1, hm1_1, _⟩ := step_setConst 1 100 (fun _ => 0)
      (ClmDMain.encodeListRat dList ++ stop1) [] A B (by omega)
      (size_const_le (c := 7) (by decide) (by omega))
    -- Step 2: parse dList at 100
    obtain ⟨m2, h2, hm2_0, hm2_54, hm2_d, hf2⟩ := iParseMainRats_spec 0 1 50 100 m1
      dList stop1 [] A B (by simp [stop1, symCode]) hm1_1 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hBA (fun x hx => by have := hd_sz x hx; omega)
    simp only [stop1, List.tail_cons] at h2
    have hm2_0' : m2 0 = (m : ℤ) := by rwa [hd_len] at hm2_0
    have hm2_54' : m2 54 = (pBase : ℤ) := by simpa [hd_len, pBase] using hm2_54
    have hm2_1 : m2 1 = (100 : ℤ) := (hf2 1 (by omega) (by omega) (by omega)).trans hm1_1
    -- Step 3: copy 2 54
    obtain ⟨m3, h3, hm3_2, hf3⟩ := step_copy 2 54 m2 (ClmDMain.encodeListRat pList) [] A B
      (by omega) (by omega)
    have hm3_2' : m3 2 = (pBase : ℤ) := hm3_2.trans hm2_54'
    -- Step 4: parse pList at pBase
    obtain ⟨m4, h4, _, _, hm4_p, hf4⟩ := iParseMainRats_spec 8 2 50 pBase m3
      pList [] [] A B (by decide) hm3_2' (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hBA (fun x hx => by have := hp_sz x hx; omega)
    simp only [List.append_nil, List.tail_nil] at h4
    have hm4_0 : m4 0 = (m : ℤ) :=
      (hf4 0 (by omega) (by omega) (by omega)).trans ((hf3 0 (by omega)).trans hm2_0')
    have hm4_1 : m4 1 = (100 : ℤ) :=
      (hf4 1 (by omega) (by omega) (by omega)).trans ((hf3 1 (by omega)).trans hm2_1)
    have hm4_2 : m4 2 = (pBase : ℤ) :=
      (hf4 2 (by omega) (by omega) (by omega)).trans hm3_2'
    have hm4_d : ∀ (r : ℕ) (hr : r < dList.length),
        m4 (100 + 2 * r) = (dList[r]).num ∧ m4 (100 + 2 * r + 1) = ((dList[r]).den : ℤ) := by
      intro r hr
      exact ⟨(hf4 _ (by omega) (by omega) (by omega)).trans
              ((hf3 _ (by omega)).trans (hm2_d r hr).1),
             (hf4 _ (by omega) (by omega) (by omega)).trans
              ((hf3 _ (by omega)).trans (hm2_d r hr).2)⟩
    have hm4_pv : ∀ j : Fin m,
        m4 (pBase + 2 * j.1) = (pv j).num ∧ m4 (pBase + 2 * j.1 + 1) = ((pv j).den : ℤ) := by
      intro j
      have hj : j.1 < pList.length := by omega
      have hget : pList[j.1] = pv j := by simp only [hp_eq, List.getElem_ofFn, Fin.eta]
      simpa [hget] using hm4_p j.1 hj
    -- Step 5: emit dList[sortRankNat pv i] for i = 0..m-1
    set outList : List ℚ := unsortVec q
    have hout_len : outList.length = m := by simp [outList, unsortVec, m, inp]
    let Inv : ℕ → VMState → Prop := fun k vm =>
      vm.inp = [] ∧ vm.out = ClmDMain.encodeListRat (outList.take k) ∧
      vm.mem 1 = (100 : ℤ) ∧ vm.mem 2 = (pBase : ℤ) ∧
      (∀ (r : ℕ) (hr : r < dList.length),
        vm.mem (100 + 2 * r) = (dList[r]).num ∧ vm.mem (100 + 2 * r + 1) = ((dList[r]).den : ℤ)) ∧
      (∀ j : Fin m, vm.mem (pBase + 2 * j.1) = (pv j).num ∧
        vm.mem (pBase + 2 * j.1 + 1) = ((pv j).den : ℤ))
    obtain ⟨st5, h5, _, _, _, h5i, h5o, _, _, _, _⟩ :=
      iForRange_spec_vm 3 0 4 iUnsortEmitBody ⟨m4, [], []⟩ m (20 * m + 12 * N + 64) A B
        hm4_0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (max_le hm_sz (by omega)) Inv
        (fun k s1 s2 hi ho hfm ⟨a, b, c, d, e, f⟩ =>
          ⟨hi ▸ a, ho ▸ b,
           (hfm 1 (by omega) (by omega)).symm.trans c,
           (hfm 2 (by omega) (by omega)).symm.trans d,
           fun r hr => ⟨(hfm _ (by omega) (by omega)).symm.trans (e r hr).1,
                        (hfm _ (by omega) (by omega)).symm.trans (e r hr).2⟩,
           fun j => ⟨(hfm _ (by omega) (by omega)).symm.trans (f j).1,
                     (hfm _ (by omega) (by omega)).symm.trans (f j).2⟩⟩)
        ⟨rfl, by simp [ClmDMain.encodeListRat], hm4_1, hm4_2, hm4_d, hm4_pv⟩
        (fun k s1 hk hs3 hs0 ⟨hi, ho, h_1, h_2, h_d, h_pv⟩ => by
          let kf : Fin m := ⟨k, hk⟩
          let rk : ℕ := sortRankNat pv kf
          have hrk_m : rk < m := sortRankNat_lt pv kf
          have hrk_d : rk < dList.length := by omega
          obtain ⟨a1, e1, ha1r, fa1⟩ := iComputeSortRank_spec 5 3 0 2 50 pBase pv kf
            s1.mem s1.inp s1.out N A B
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) hBA (by omega) hpv_sz hs3 hs0 h_2 h_pv
          obtain ⟨a2, e2, ha2n, ha2d, fa2⟩ := iLoadRat_spec 6 7 1 5 50 100 rk a1 s1.inp s1.out A B
            ((fa1 1 (by omega) (by omega)).trans h_1) ha1r
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) hBA
          let val : ℚ := dList[rk]
          have ha2n' : a2 6 = val.num :=
            ha2n.trans ((fa1 _ (by omega) (by omega)).trans (h_d rk hrk_d).1)
          have ha2d' : a2 7 = (val.den : ℤ) :=
            ha2d.trans ((fa1 _ (by omega) (by omega)).trans (h_d rk hrk_d).2)
          have hval_sz := hd_sz val (List.getElem_mem hrk_d)
          obtain ⟨a3, e3, fa3⟩ := iEmitMainRat_spec 6 7 50 a2 s1.inp s1.out val A B
            ha2n' ha2d' (by omega) (by omega) (by omega) (by omega)
          have hfr : ∀ a, a ≠ 5 → a ≠ 6 → a ≠ 7 → ¬ (50 ≤ a ∧ a ≤ 61) → a3 a = s1.mem a :=
            fun a h5' h6' h7' hs =>
              (fa3 a (by omega)).trans
                ((fa2 a h6' h7' (by omega) (by omega)).trans (fa1 a h5' hs))
          have hget : outList[k]'(by omega) = val := by
            simp only [outList, unsortVec, List.getElem_ofFn, List.getD_eq_getElem?_getD]
            change (dList[rk]?).getD 0 = dList[rk]
            rw [List.getElem?_eq_getElem hrk_d]; rfl
          have hout' : s1.out ++ (ClmDMain.encodeRat val ++ [Γ'.ket]) =
              ClmDMain.encodeListRat (outList.take (k + 1)) := by
            rw [ho, list_take_succ_getElem outList k (by omega), encodeListRat_main_append, hget]
            simp [ClmDMain.encodeListRat]
          refine ⟨⟨a3, s1.inp, s1.out ++ (ClmDMain.encodeRat val ++ [Γ'.ket])⟩,
            (IExec.seq e1 (IExec.seq e2 e3)).weaken (by omega) le_rfl le_rfl,
            (hfr 3 (by omega) (by omega) (by omega) (by omega)).trans hs3,
            (hfr 0 (by omega) (by omega) (by omega) (by omega)).trans hs0,
            hi, hout',
            (hfr 1 (by omega) (by omega) (by omega) (by omega)).trans h_1,
            (hfr 2 (by omega) (by omega) (by omega) (by omega)).trans h_2,
            fun r hr => ⟨(hfr _ (by omega) (by omega) (by omega) (by omega)).trans (h_d r hr).1,
                         (hfr _ (by omega) (by omega) (by omega) (by omega)).trans (h_d r hr).2⟩,
            fun j => ⟨(hfr _ (by omega) (by omega) (by omega) (by omega)).trans (h_pv j).1,
                      (hfr _ (by omega) (by omega) (by omega) (by omega)).trans (h_pv j).2⟩⟩)
    have hall := IExec.seq h1 <| IExec.seq h2 <| IExec.seq h3 <| IExec.seq h4 h5
    have hout_eq : st5.out = ClmDMain.encodeListRat (unsortVec q) := by
      rw [h5o, List.take_of_length_le (by omega)]
    rcases st5 with ⟨m5, i5, o5⟩
    dsimp only at h5i hout_eq
    rw [h5i, hout_eq] at hall
    refine ⟨m5, [], ?_⟩
    change IExec iUnsortVec ⟨fun _ => 0, encodeDSortedMain q, []⟩
      ⟨m5, [], ClmDMain.encodeListRat (unsortVec q)⟩
      (300 * (N + 1) ^ 2) (300 * (N + 1) ^ 2) (300 * (N + 1) ^ 2)
    rw [henc_in]
    have hNd : (ClmDMain.encodeListRat dList).length = Nd := rfl
    have hNp : (ClmDMain.encodeListRat pList).length = Np := rfl
    have hsq : N + 1 ≤ (N + 1) ^ 2 := by
      rw [sq]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
    have hb1 : m * (20 * m + 12 * N + 64 + 4) ≤ 68 * (N + 1) ^ 2 :=
      calc m * (20 * m + 12 * N + 64 + 4) ≤ (N + 1) * (68 * (N + 1)) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ = 68 * (N + 1) ^ 2 := by ring
    exact hall.weaken (by rw [hNd, hNp]; omega)
      (by dsimp only [A]; omega) (by dsimp only [B]; omega)
  have hcomp := tm2_comp hstrip hmain
  exact tm2_congr (fun _ => rfl) hcomp

end UL.Proof_clm_d_main
