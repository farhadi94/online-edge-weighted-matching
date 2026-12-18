import Mathlib
import UL.Proof.clm_d_main.H3_AlgoSpec
import UL.Proof.clm_d_finite_lp.H5_IStmtCompile

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace UL.Proof_clm_d_main.TM2IO

open Computability UL.Proof_clm_d_finite_lp

/-! ## 1. Reusable single-step and bit-parsing helpers (adapted from `H5_IStmtSpec`) -/

private lemma upd_eq (m : ℕ → ℤ) (a : ℕ) (v : ℤ) : Function.update m a v a = v := by
  simp [Function.update]

private lemma upd_ne (m : ℕ → ℤ) {a b : ℕ} (h : b ≠ a) (v : ℤ) :
    Function.update m a v b = m b := by
  simp [Function.update, h]

lemma step_setConst (a : ℕ) (z : ℤ) (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (ha : a ≤ A) (hz : z.natAbs.size ≤ B) :
    ∃ m', IExec (.setConst a z) ⟨m, inp, out⟩ ⟨m', inp, out⟩ 1 A B ∧
      m' a = z ∧ ∀ k, k ≠ a → m' k = m k :=
  ⟨Function.update m a z, IExec.setConst ha hz, upd_eq m a z, fun _ hk => upd_ne m hk z⟩

lemma step_copy (dst src : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hd : dst ≤ A) (hs : src ≤ A) :
    ∃ m', IExec (.copy dst src) ⟨m, inp, out⟩ ⟨m', inp, out⟩ 1 A B ∧
      m' dst = m src ∧ ∀ k, k ≠ dst → m' k = m k :=
  ⟨Function.update m dst (m src), IExec.copy hd hs, upd_eq m dst _, fun _ hk => upd_ne m hk _⟩

lemma step_loadInd (dst ptr : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hd : dst ≤ A) (hp : ptr ≤ A) (hi : (m ptr).natAbs ≤ A) :
    ∃ m', IExec (.loadInd dst ptr) ⟨m, inp, out⟩ ⟨m', inp, out⟩ 1 A B ∧
      m' dst = m (m ptr).natAbs ∧ ∀ k, k ≠ dst → m' k = m k :=
  ⟨Function.update m dst (m (m ptr).natAbs), IExec.loadInd hd hp hi,
    upd_eq m dst _, fun _ hk => upd_ne m hk _⟩

lemma step_storeInd (ptr src : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hp : ptr ≤ A) (hs : src ≤ A) (hi : (m ptr).natAbs ≤ A) :
    ∃ m', IExec (.storeInd ptr src) ⟨m, inp, out⟩ ⟨m', inp, out⟩ 1 A B ∧
      m' (m ptr).natAbs = m src ∧ ∀ k, k ≠ (m ptr).natAbs → m' k = m k :=
  ⟨Function.update m (m ptr).natAbs (m src), IExec.storeInd hp hs hi,
    upd_eq m _ _, fun _ hk => upd_ne m hk _⟩

lemma step_binOp (op : VBinOp) (dst a b : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hd : dst ≤ A) (ha : a ≤ A) (hb : b ≤ A)
    (hv : (op.eval (m a) (m b)).natAbs.size ≤ B) :
    ∃ m', IExec (.binOp op dst a b) ⟨m, inp, out⟩ ⟨m', inp, out⟩ 1 A B ∧
      m' dst = op.eval (m a) (m b) ∧ ∀ k, k ≠ dst → m' k = m k :=
  ⟨Function.update m dst (op.eval (m a) (m b)), IExec.binOp hd ha hb hv,
    upd_eq m dst _, fun _ hk => upd_ne m hk _⟩

lemma step_readIn (dst : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hd : dst ≤ A) (h3 : 3 ≤ B) :
    ∃ m', IExec (.readIn dst) ⟨m, inp, out⟩ ⟨m', inp.tail, out⟩ 1 A B ∧
      m' dst = symCode inp.head? ∧ ∀ k, k ≠ dst → m' k = m k :=
  ⟨Function.update m dst (symCode inp.head?), IExec.readIn hd h3,
    upd_eq m dst _, fun _ hk => upd_ne m hk _⟩

lemma step_neg (dst src tmp : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hne : tmp ≠ src) (hd : dst ≤ A) (hs : src ≤ A) (ht : tmp ≤ A)
    (hB : (m src).natAbs.size ≤ B) :
    ∃ m', IExec (iNeg dst src tmp) ⟨m, inp, out⟩ ⟨m', inp, out⟩ 2 A B ∧
      m' dst = -m src ∧ ∀ k, k ≠ dst → k ≠ tmp → m' k = m k :=
  iNeg_spec dst src tmp ⟨m, inp, out⟩ A B hne hd hs ht hB

lemma step_inc (a tmp : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hne : tmp ≠ a) (ha : a ≤ A) (ht : tmp ≤ A)
    (h1 : 1 ≤ B) (hv : (m a + 1).natAbs.size ≤ B) :
    ∃ m', IExec (iInc a tmp) ⟨m, inp, out⟩ ⟨m', inp, out⟩ 2 A B ∧
      m' a = m a + 1 ∧ ∀ k, k ≠ a → k ≠ tmp → m' k = m k :=
  iInc_spec a tmp ⟨m, inp, out⟩ A B hne ha ht h1 hv

def iCheckBit (sc : ℕ) : IStmt :=
  .seq (.setConst (sc + 3) 2) <|
  .seq (.binOp .eq (sc + 4) (sc + 1) (sc + 3)) <|
  .seq (.setConst (sc + 3) 3) <|
  .seq (.binOp .eq (sc + 5) (sc + 1) (sc + 3)) <|
  .binOp .add (sc + 2) (sc + 4) (sc + 5)

lemma iCheckBit_spec (sc : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hscA : sc + 5 ≤ A) (hB : 3 ≤ B) :
    ∃ m', IExec (iCheckBit sc) ⟨m, inp, out⟩ ⟨m', inp, out⟩ 5 A B ∧
      m' (sc + 2) = (if m (sc + 1) = 2 then 1 else 0) + (if m (sc + 1) = 3 then 1 else 0) ∧
      m' (sc + 5) = (if m (sc + 1) = 3 then 1 else 0) ∧
      ∀ k, ¬ (sc + 2 ≤ k ∧ k ≤ sc + 5) → m' k = m k := by
  obtain ⟨m₁, h₁, hm₁3, hf₁⟩ := step_setConst (sc + 3) 2 m inp out A B (by omega)
    ((Nat.size_le.mpr (by decide) : (2 : ℤ).natAbs.size ≤ 3).trans hB)
  obtain ⟨m₂, h₂, hm₂4, hf₂⟩ := step_binOp .eq (sc + 4) (sc + 1) (sc + 3) m₁ inp out A B
    (by omega) (by omega) (by omega) (size_zero_one_le (by omega))
  obtain ⟨m₃, h₃, hm₃3, hf₃⟩ := step_setConst (sc + 3) 3 m₂ inp out A B (by omega)
    ((Nat.size_le.mpr (by decide) : (3 : ℤ).natAbs.size ≤ 3).trans hB)
  obtain ⟨m₄, h₄, hm₄5, hf₄⟩ := step_binOp .eq (sc + 5) (sc + 1) (sc + 3) m₃ inp out A B
    (by omega) (by omega) (by omega) (size_zero_one_le (by omega))
  have hm₁1 : m₁ (sc + 1) = m (sc + 1) := hf₁ (sc + 1) (by omega)
  have hm₃1 : m₃ (sc + 1) = m (sc + 1) :=
    ((hf₃ (sc + 1) (by omega)).trans (hf₂ (sc + 1) (by omega))).trans hm₁1
  have hm₄4 : m₄ (sc + 4) = if m (sc + 1) = 2 then 1 else 0 := by
    rw [hf₄ (sc + 4) (by omega), hf₃ (sc + 4) (by omega), hm₂4]
    simp [VBinOp.eval, hm₁1, hm₁3]
  have hm₄5' : m₄ (sc + 5) = if m (sc + 1) = 3 then 1 else 0 := by
    rw [hm₄5]; simp [VBinOp.eval, hm₃1, hm₃3]
  have hsumB : (VBinOp.add.eval (m₄ (sc + 4)) (m₄ (sc + 5))).natAbs.size ≤ B := by
    simp only [VBinOp.eval, hm₄4, hm₄5']
    split_ifs <;> exact ((Nat.size_le (n := 3)).mpr (by decide)).trans hB
  obtain ⟨m₅, h₅, hm₅2, hf₅⟩ := step_binOp .add (sc + 2) (sc + 4) (sc + 5) m₄ inp out A B
    (by omega) (by omega) (by omega) hsumB
  refine ⟨m₅, (IExec.seq h₁ (IExec.seq h₂ (IExec.seq h₃ (IExec.seq h₄ h₅)))).weaken
      (by omega) le_rfl le_rfl,
    by simpa [VBinOp.eval, hm₄4, hm₄5'] using hm₅2,
    (hf₅ (sc + 5) (by omega)).trans hm₄5',
    fun k hk => ((((hf₅ k (by omega)).trans (hf₄ k (by omega))).trans (hf₃ k (by omega))).trans
      (hf₂ k (by omega))).trans (hf₁ k (by omega))⟩

def iParseBits (dstSlot sc : ℕ) : IStmt :=
  .seq (.setConst dstSlot 0) <|
  .seq (.setConst sc 1) <|
  .seq (.seq (.readIn (sc + 1)) (iCheckBit sc)) <|
  .whileNz (sc + 2) (
    .seq (iIfNz (sc + 5) (.binOp .add dstSlot dstSlot sc)) <|
    .seq (.binOp .add sc sc sc) <|
    .seq (.readIn (sc + 1)) <|
    iCheckBit sc)

lemma iParseBits_spec (dstSlot sc : ℕ) (m : ℕ → ℤ) (bs : List Bool) (term : Γ')
    (tl out : List Γ') (A B : ℕ)
    (hterm : ∀ b : Bool, term ≠ .bit b)
    (hdisj : dstSlot < sc ∨ sc + 5 < dstSlot)
    (hdA : dstSlot ≤ A) (hscA : sc + 5 ≤ A)
    (hB3 : 3 ≤ B) (hBbs : bs.length + 1 ≤ B) :
    ∃ m', IExec (iParseBits dstSlot sc) ⟨m, bs.map .bit ++ term :: tl, out⟩ ⟨m', tl, out⟩
        (9 + 10 * bs.length) A B ∧
      m' dstSlot = (bitsVal bs : ℤ) ∧
      ∀ k, k ≠ dstSlot → ¬ (sc ≤ k ∧ k ≤ sc + 5) → m' k = m k := by
  have hterm2 : symCode (some term) ≠ 2 := by
    cases term with
    | bit b => exact absurd rfl (hterm b)
    | _ => decide
  have hterm3 : symCode (some term) ≠ 3 := by
    cases term with
    | bit b => exact absurd rfl (hterm b)
    | _ => decide
  let Inv : ℕ → VMState → Prop := fun s vm =>
    ∃ (rem : List Bool) (r res : ℕ), rem.length = s ∧ r + rem.length = bs.length ∧
      res + 2 ^ r * bitsVal rem = bitsVal bs ∧
      vm.mem dstSlot = (res : ℤ) ∧ vm.mem sc = ((2 ^ r : ℕ) : ℤ) ∧
      (match rem with
        | [] => vm.inp = tl ∧ vm.mem (sc + 2) = 0 ∧ vm.mem (sc + 5) = 0
        | b :: rem' => vm.inp = rem'.map .bit ++ term :: tl ∧
            vm.mem (sc + 2) = 1 ∧ vm.mem (sc + 5) = (if b then 1 else 0)) ∧
      vm.out = out ∧ ∀ k, k ≠ dstSlot → ¬ (sc ≤ k ∧ k ≤ sc + 5) → vm.mem k = m k
  have mkPeek : ∀ (rem : List Bool) (r res : ℕ) (mc : ℕ → ℤ),
      mc dstSlot = (res : ℤ) → mc sc = ((2 ^ r : ℕ) : ℤ) →
      r + rem.length = bs.length → res + 2 ^ r * bitsVal rem = bitsVal bs →
      (∀ k, k ≠ dstSlot → ¬ (sc ≤ k ∧ k ≤ sc + 5) → mc k = m k) →
      ∃ md, IExec (.seq (.readIn (sc + 1)) (iCheckBit sc))
          ⟨mc, rem.map Γ'.bit ++ term :: tl, out⟩ ⟨md, (rem.map Γ'.bit ++ term :: tl).tail, out⟩ 6 A B ∧
        Inv rem.length ⟨md, (rem.map Γ'.bit ++ term :: tl).tail, out⟩ := by
    intro rem r res mc hmd hmp hlen hval hfr
    obtain ⟨m1, h1, hm1s, hf1⟩ := step_readIn (sc + 1) mc (rem.map Γ'.bit ++ term :: tl) out A B
      (by omega) hB3
    obtain ⟨m2, h2, hm22, hm25, hf2⟩ := iCheckBit_spec sc m1
      (rem.map Γ'.bit ++ term :: tl).tail out A B hscA hB3
    refine ⟨m2, IExec.seq h1 h2, rem, r, res, rfl, hlen, hval,
      ((hf2 dstSlot (by omega)).trans (hf1 dstSlot (by omega))).trans hmd,
      ((hf2 sc (by omega)).trans (hf1 sc (by omega))).trans hmp, ?_, rfl,
      fun k hkd hksc => ((hf2 k (by omega)).trans (hf1 k (by omega))).trans (hfr k hkd hksc)⟩
    cases rem with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.head?_cons, List.tail_cons] at hm1s ⊢
      refine ⟨trivial, ?_, ?_⟩
      · rw [hm22, hm1s, if_neg hterm2, if_neg hterm3]; rfl
      · rw [hm25, hm1s, if_neg hterm3]
    | cons b rem' =>
      simp only [List.map_cons, List.cons_append, List.head?_cons, List.tail_cons] at hm1s ⊢
      cases b <;> refine ⟨trivial, ?_, ?_⟩ <;> simp [hm22, hm25, hm1s, symCode]
  obtain ⟨m₁, h₁, hm₁d, hf₁⟩ := step_setConst dstSlot 0 m (bs.map .bit ++ term :: tl) out A B
    hdA (by simp)
  obtain ⟨m₂, h₂, hm₂p, hf₂⟩ := step_setConst sc 1 m₁ (bs.map .bit ++ term :: tl) out A B
    (by omega) ((Nat.size_le.mpr (by decide) : (1 : ℤ).natAbs.size ≤ 3).trans hB3)
  obtain ⟨m₃, h₃, hInit⟩ := mkPeek bs 0 0 m₂
    ((hf₂ dstSlot (by omega)).trans hm₁d)
    (by simpa using hm₂p)
    (by omega) (by simp)
    (fun k hkd hksc => (hf₂ k (by omega)).trans (hf₁ k hkd))
  have hInv0 : ∀ vm, Inv 0 vm → vm.mem (sc + 2) = 0 := by
    rintro vm ⟨rem, _, _, hlen, _, _, _, _, hmt, _, _⟩
    cases rem with
    | nil => exact hmt.2.1
    | cons _ _ => simp at hlen
  have hStep : ∀ s vm, Inv (s + 1) vm →
      vm.mem (sc + 2) = 0 ∨
      ∃ vm' j, j ≤ s ∧ vm.mem (sc + 2) ≠ 0 ∧
        IExec (.seq (iIfNz (sc + 5) (.binOp .add dstSlot dstSlot sc)) <|
          .seq (.binOp .add sc sc sc) <|
          .seq (.readIn (sc + 1)) (iCheckBit sc)) vm vm' 9 A B ∧
        Inv j vm' := by
    rintro s vm ⟨rem, r, res, hlen, hrl, hval, hmd, hmp, hmt, hout, hfr⟩
    cases rem with
    | nil => simp at hlen
    | cons b rem' =>
      right
      rcases hmt with ⟨hinp, hm2, hm5⟩
      have hnz : vm.mem (sc + 2) ≠ 0 := by omega
      have hadd_step : ∃ ma,
          IExec (iIfNz (sc + 5) (.binOp .add dstSlot dstSlot sc)) vm
            ⟨ma, vm.inp, vm.out⟩ 2 A B ∧
          ma dstSlot = ((res + if b then 2 ^ r else 0 : ℕ) : ℤ) ∧
          ∀ k, k ≠ dstSlot → ma k = vm.mem k := by
        cases b with
        | false =>
          refine ⟨vm.mem, ?_, by simpa using hmd, fun _ _ => rfl⟩
          exact iIfNz_false (by omega) (by simpa using hm5)
        | true =>
          have hev : VBinOp.add.eval (vm.mem dstSlot) (vm.mem sc) = ((res + 2 ^ r : ℕ) : ℤ) := by
            simp [VBinOp.eval, hmd, hmp]
          have hlt_bs : res + 2 ^ r < 2 ^ bs.length := by
            have hbpos : 1 ≤ bitsVal (true :: rem') := by simp [bitsVal]
            have h1 : res + 2 ^ r ≤ bitsVal bs := by
              rw [← hval]
              have := Nat.le_mul_of_pos_right (2 ^ r) hbpos
              omega
            exact h1.trans_lt (bitsVal_lt_two_pow bs)
          have haB : (VBinOp.add.eval (vm.mem dstSlot) (vm.mem sc)).natAbs.size ≤ B := by
            rw [hev, Int.natAbs_natCast]
            exact (Nat.size_le.mpr hlt_bs).trans (by omega)
          obtain ⟨ma, ha, hmad, hfa⟩ := step_binOp .add dstSlot dstSlot sc vm.mem vm.inp vm.out
            A B hdA hdA (by omega) haB
          exact ⟨ma, iIfNz_true (by omega) (by simp [hm5]) ha,
            by simpa [hev] using hmad, hfa⟩
      obtain ⟨ma, ha, hmad, hfa⟩ := hadd_step
      have hmap : ma sc = ((2 ^ r : ℕ) : ℤ) := (hfa sc (by omega)).trans hmp
      have hdbl_ev : VBinOp.add.eval (ma sc) (ma sc) = ((2 ^ (r + 1) : ℕ) : ℤ) := by
        simp [VBinOp.eval, hmap, pow_succ]; ring
      have hdblB : (VBinOp.add.eval (ma sc) (ma sc)).natAbs.size ≤ B := by
        rw [hdbl_ev, Int.natAbs_natCast, size_pow_two]
        simp only [List.length_cons] at hrl; omega
      obtain ⟨mb, hb, hmbp, hfb⟩ := step_binOp .add sc sc sc ma vm.inp vm.out A B
        (by omega) (by omega) (by omega) hdblB
      have hval' : (res + if b then 2 ^ r else 0) + 2 ^ (r + 1) * bitsVal rem' = bitsVal bs := by
        rw [← hval, bitsVal, pow_succ]
        cases b <;> simp <;> ring
      have hrl' : r + 1 + rem'.length = bs.length := by
        simp only [List.length_cons] at hrl; omega
      obtain ⟨mc, hc, hInvc⟩ := mkPeek rem' (r + 1) (res + if b then 2 ^ r else 0) mb
        ((hfb dstSlot (by omega)).trans hmad) (hmbp.trans hdbl_ev) hrl' hval'
        (fun k hkd hksc => ((hfb k (by omega)).trans (hfa k hkd)).trans (hfr k hkd hksc))
      rw [← hinp, ← hout] at hc
      refine ⟨⟨mc, vm.inp.tail, vm.out⟩, s, le_rfl, hnz,
        (IExec.seq ha (IExec.seq hb hc)).weaken (by omega) le_rfl le_rfl, ?_⟩
      simp only [List.length_cons] at hlen
      rwa [hinp, hout, show s = rem'.length by omega]
  obtain ⟨vm', hw, hvm'2, _, _, rem, r, res, _, _, hval, hmd, _, hmt, hout', hfr'⟩ :=
    IExec.while_measure (by omega : sc + 2 ≤ A) Inv hInv0 hStep bs.length _ hInit
  have hrem_nil : rem = [] := by
    cases rem with
    | nil => rfl
    | cons _ _ =>
      have := hmt.2.1
      omega
  subst hrem_nil
  have hres_eq : res = bitsVal bs := by simpa [bitsVal] using hval
  have hex := (IExec.seq h₁ (IExec.seq h₂ (IExec.seq h₃ hw))).weaken
    (by omega : 1 + (1 + (6 + (1 + bs.length * (1 + 9)))) ≤ 9 + 10 * bs.length) le_rfl le_rfl
  cases vm'
  dsimp only at hmt hout' hmd hex hfr'
  rw [hmt.1, hout'] at hex
  exact ⟨_, hex, by rw [hmd, hres_eq], hfr'⟩

lemma size_add_one_nat {v A B : ℕ} (hv : v + 1 ≤ A) (hB : A.size ≤ B) :
    ((v : ℤ) + 1).natAbs.size ≤ B := by
  have heq : ((v : ℤ) + 1).natAbs = v + 1 := by omega
  rw [heq]
  exact (size_mono hv).trans hB

/-! ## 2. Encoding length/size bounds -/

lemma encodeNatBits_length (k : ℕ) : (ClmDMain.encodeNatBits k).length = k.size := by
  simp [ClmDMain.encodeNatBits, encodeNat_length]

lemma encodeRat_main_length (q : ℚ) :
    (ClmDMain.encodeRat q).length = q.num.natAbs.size + q.den.size + 2 := by
  simp only [ClmDMain.encodeRat, ClmDMain.encodeInt, List.length_append, List.length_cons,
    List.length_nil, encodeNatBits_length]
  omega

lemma encodeListRat_main_len_ge (xs : List ℚ) :
    xs.length ≤ (ClmDMain.encodeListRat xs).length := by
  induction xs with
  | nil => simp [ClmDMain.encodeListRat]
  | cons q qs ih =>
    simp only [ClmDMain.encodeListRat, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil, encodeRat_main_length] at ih ⊢
    omega

lemma encodeListRat_main_mem_size {xs : List ℚ} {q : ℚ} (hq : q ∈ xs) :
    q.num.natAbs.size + q.den.size ≤ (ClmDMain.encodeListRat xs).length := by
  induction xs with
  | nil => cases hq
  | cons a t ih =>
    simp only [ClmDMain.encodeListRat, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil, encodeRat_main_length]
    rcases List.mem_cons.mp hq with rfl | hqt
    · omega
    · have := ih hqt; simp only [ClmDMain.encodeListRat] at this; omega

lemma encodeListRat_main_not_mem_bra (xs : List ℚ) :
    Γ'.bra ∉ ClmDMain.encodeListRat xs := by
  intro h
  simp only [ClmDMain.encodeListRat, List.mem_flatMap, List.mem_append, List.mem_singleton] at h
  rcases h with ⟨q, _, hq | hc⟩
  · exact encodeRat_main_not_mem_bra q hq
  · cases hc

lemma size_const_le {z : ℤ} {c B : ℕ} (hz : z.natAbs < 2 ^ c) (hc : c ≤ B) :
    z.natAbs.size ≤ B :=
  (Nat.size_le.mpr hz).trans hc

/-! ## 3. Symbol emission and streaming filters -/

def iIfEqEmit (sSlot sc : ℕ) (g : Γ') : IStmt :=
  .seq (.setConst sc (symCode (some g))) <|
  .seq (.binOp .eq sc sSlot sc) <|
  iIfNz sc (.emit g)

lemma symCode_some_inj {g₁ g₂ : Γ'} : symCode (some g₁) = symCode (some g₂) ↔ g₁ = g₂ := by
  cases g₁ with
  | bit b1 => cases b1 <;> cases g₂ with
    | bit b2 => cases b2 <;> decide
    | _ => decide
  | _ => cases g₂ with
    | bit b2 => cases b2 <;> decide
    | _ => decide

lemma iIfEqEmit_spec (sSlot sc : ℕ) (g g₀ : Γ') (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hne : sSlot ≠ sc) (hsA : sSlot ≤ A) (hscA : sc ≤ A) (hB : 3 ≤ B)
    (hm : m sSlot = symCode (some g₀)) :
    ∃ m', IExec (iIfEqEmit sSlot sc g) ⟨m, inp, out⟩
        ⟨m', inp, out ++ (if g = g₀ then [g] else [])⟩ 4 A B ∧
      ∀ k, k ≠ sc → m' k = m k := by
  obtain ⟨m₁, h₁, hm₁, hf₁⟩ := step_setConst sc (symCode (some g)) m inp out A B hscA
    ((symCode_size_le _).trans hB)
  obtain ⟨m₂, h₂, hm₂, hf₂⟩ := step_binOp .eq sc sSlot sc m₁ inp out A B hscA hsA hscA
    (size_zero_one_le (by omega))
  have hm₂' : m₂ sc = if g = g₀ then 1 else 0 := by
    rw [hm₂]; simp only [VBinOp.eval, hf₁ sSlot hne, hm, hm₁, symCode_some_inj, eq_comm]
  have hfr : ∀ k, k ≠ sc → m₂ k = m k := fun k hk => (hf₂ k hk).trans (hf₁ k hk)
  by_cases heq : g = g₀
  · have h₃ := iIfNz_true (cond := sc) (body := .emit g) hscA
      (by dsimp only; rw [hm₂', if_pos heq]; omega) (IExec.emit g ⟨m₂, inp, out⟩ A B)
    refine ⟨m₂, ((IExec.seq h₁ (IExec.seq h₂ h₃)).weaken (by omega) le_rfl le_rfl).eq_out ?_, hfr⟩
    simp [heq]
  · have h₃ := iIfNz_false (cond := sc) (body := .emit g) (st := ⟨m₂, inp, out⟩) (B := B) hscA
      (by dsimp only; rw [hm₂', if_neg heq])
    refine ⟨m₂, ((IExec.seq h₁ (IExec.seq h₂ h₃)).weaken (by omega) le_rfl le_rfl).eq_out ?_, hfr⟩
    simp [heq]

def allGamma : List Γ' := [.blank, .bit false, .bit true, .bra, .ket, .comma]

def iEmitSym (sSlot sc : ℕ) : IStmt :=
  iSeq (allGamma.map (iIfEqEmit sSlot sc))

lemma iEmitSym_spec (sSlot sc : ℕ) (g₀ : Γ') (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hne : sSlot ≠ sc) (hsA : sSlot ≤ A) (hscA : sc ≤ A) (hB : 3 ≤ B)
    (hm : m sSlot = symCode (some g₀)) :
    ∃ m', IExec (iEmitSym sSlot sc) ⟨m, inp, out⟩ ⟨m', inp, out ++ [g₀]⟩ 25 A B ∧
      ∀ k, k ≠ sc → m' k = m k := by
  let Inv : List Γ' → VMState → Prop := fun pre vm =>
    vm.inp = inp ∧ vm.out = out ++ pre.filter (fun g => decide (g = g₀)) ∧
      ∀ k, k ≠ sc → vm.mem k = m k
  obtain ⟨st', hex, hinp, hout, hfr⟩ := iSeq_fold (iIfEqEmit sSlot sc) Inv 4 A B allGamma
    ⟨m, inp, out⟩ ⟨rfl, by simp, fun _ _ => rfl⟩
    (fun pre g st₁ _ ⟨hi, ho, hf⟩ => by
      obtain ⟨m', h', hf'⟩ := iIfEqEmit_spec sSlot sc g g₀ st₁.mem st₁.inp st₁.out A B
        hne hsA hscA hB ((hf sSlot hne).trans hm)
      refine ⟨⟨m', st₁.inp, st₁.out ++ if g = g₀ then [g] else []⟩, h', hi, ?_,
        fun k hk => (hf' k hk).trans (hf k hk)⟩
      rw [ho, List.filter_append, List.filter_cons, List.filter_nil, List.append_assoc]
      by_cases heq : g = g₀ <;> simp [heq])
  have hfilt : allGamma.filter (fun g => decide (g = g₀)) = [g₀] := by
    cases g₀ with
    | bit b => cases b <;> decide
    | _ => decide
  cases st'
  dsimp only at hinp hout hfr
  rw [hinp, hout, hfilt] at hex
  exact ⟨_, hex.weaken (by decide) le_rfl le_rfl, hfr⟩

/-- Stream input symbols until `Γ'.blank` (or EOF), emitting each symbol before it. -/
def iStreamUntilBlank : IStmt :=
  .seq (.readIn 0) <|
  .seq (.setConst 1 1) <|
  .seq (.binOp .lt 1 1 0) <|
  .whileNz 1 (
    .seq (iEmitSym 0 2) <|
    .seq (.readIn 0) <|
    .seq (.setConst 1 1) <|
    .binOp .lt 1 1 0)

lemma iStreamUntilBlank_spec (xs tl : List Γ') (hnb : Γ'.blank ∉ xs) :
    ∃ m', IExec iStreamUntilBlank ⟨fun _ => 0, xs ++ Γ'.blank :: tl, []⟩
        ⟨m', tl, xs⟩ (4 + 30 * (xs.length + 1)) 2 3 := by
  have hgt1 : ∀ g : Γ', g ≠ .blank → (1 : ℤ) < symCode (some g) := by
    intro g hg; cases g with
    | blank => exact absurd rfl hg
    | bit b => cases b <;> decide
    | _ => decide
  have hloop : ∀ (rem : List Γ') (mc : ℕ → ℤ) (out : List Γ'),
      Γ'.blank ∉ rem →
      mc 0 = symCode (rem ++ Γ'.blank :: tl).head? →
      mc 1 = (if rem.isEmpty then 0 else 1) →
      ∃ md, IExec (.whileNz 1 (.seq (iEmitSym 0 2) <| .seq (.readIn 0) <|
          .seq (.setConst 1 1) (.binOp .lt 1 1 0)))
          ⟨mc, (rem ++ Γ'.blank :: tl).tail, out⟩ ⟨md, tl, out ++ rem⟩
          (1 + 30 * rem.length) 2 3 := by
    intro rem
    induction rem with
    | nil =>
      intro mc out _ _ hm1
      simp only [List.isEmpty_nil, ↓reduceIte] at hm1
      exact ⟨mc, (IExec.while_false (by omega) hm1).eq_out (by simp)⟩
    | cons g gs ih =>
      intro mc out hnb' hm0 hm1
      have hg : g ≠ .blank := fun h => hnb' (h ▸ List.mem_cons_self)
      have hgs : Γ'.blank ∉ gs := fun h => hnb' (List.mem_cons_of_mem _ h)
      simp only [List.cons_append, List.head?_cons, List.tail_cons, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte] at hm0 hm1 ⊢
      obtain ⟨m1, h1, _⟩ := iEmitSym_spec 0 2 g mc (gs ++ Γ'.blank :: tl) out 2 3
        (by omega) (by omega) (by omega) le_rfl hm0
      obtain ⟨m2, h2, hm20, _⟩ := step_readIn 0 m1 (gs ++ Γ'.blank :: tl) (out ++ [g]) 2 3
        (by omega) le_rfl
      obtain ⟨m3, h3, hm31, hf3⟩ := step_setConst 1 1 m2 (gs ++ Γ'.blank :: tl).tail (out ++ [g]) 2 3
        (by omega) (Nat.size_le.mpr (by decide))
      obtain ⟨m4, h4, hm41, hf4⟩ := step_binOp .lt 1 1 0 m3 (gs ++ Γ'.blank :: tl).tail (out ++ [g])
        2 3 (by omega) (by omega) (by omega) (size_zero_one_le (by omega))
      have hm40 : m4 0 = symCode (gs ++ Γ'.blank :: tl).head? :=
        (hf4 0 (by omega)).trans ((hf3 0 (by omega)).trans hm20)
      have hm41' : m4 1 = if gs.isEmpty then 0 else 1 := by
        rw [hm41]; simp only [VBinOp.eval, hm31, hf3 0 (by omega), hm20]
        cases gs with
        | nil => simp [symCode]
        | cons g' _ =>
          have := hgt1 g' (fun h => hgs (h ▸ List.mem_cons_self))
          simp [this]
      obtain ⟨md, hr⟩ := ih m4 (out ++ [g]) hgs hm40 hm41'
      have hb := IExec.seq h1 (IExec.seq h2 (IExec.seq h3 h4))
      refine ⟨md, ((IExec.while_true (by omega) (by dsimp only; omega) hb hr).weaken
        (by simp only [List.length_cons]; omega) le_rfl le_rfl).eq_out ?_⟩
      simp [List.append_assoc]
  obtain ⟨m1, h1, hm10, _⟩ := step_readIn 0 (fun _ => 0) (xs ++ Γ'.blank :: tl) [] 2 3
    (by omega) le_rfl
  obtain ⟨m2, h2, hm21, hf2⟩ := step_setConst 1 1 m1 (xs ++ Γ'.blank :: tl).tail [] 2 3
    (by omega) (Nat.size_le.mpr (by decide))
  obtain ⟨m3, h3, hm31, hf3⟩ := step_binOp .lt 1 1 0 m2 (xs ++ Γ'.blank :: tl).tail [] 2 3
    (by omega) (by omega) (by omega) (size_zero_one_le (by omega))
  have hm30 : m3 0 = symCode (xs ++ Γ'.blank :: tl).head? :=
    (hf3 0 (by omega)).trans ((hf2 0 (by omega)).trans hm10)
  have hm31' : m3 1 = if xs.isEmpty then 0 else 1 := by
    rw [hm31]; simp only [VBinOp.eval, hm21, hf2 0 (by omega), hm10]
    cases xs with
    | nil => simp [symCode]
    | cons g _ =>
      have := hgt1 g (fun h => hnb (h ▸ List.mem_cons_self))
      simp [this]
  obtain ⟨md, hw⟩ := hloop xs m3 [] hnb hm30 hm31'
  exact ⟨md, ((IExec.seq h1 (IExec.seq h2 (IExec.seq h3 hw))).weaken
    (by omega) le_rfl le_rfl).eq_out (by simp)⟩

/-- Stream all input symbols until EOF, dropping `Γ'.bra`. -/
def iStreamStripBra : IStmt :=
  .seq (.readIn 0) <|
  .whileNz 0 (
    .seq (.setConst 1 4) <|
    .seq (.binOp .eq 1 0 1) <|
    .seq (iIfZero 1 (iEmitSym 0 2)) <|
    .readIn 0)

lemma iStreamStripBra_spec (xs : List Γ') :
    ∃ m', IExec iStreamStripBra ⟨fun _ => 0, xs, []⟩
        ⟨m', [], xs.filter (fun g => decide (g ≠ Γ'.bra))⟩ (2 + 32 * xs.length) 2 3 := by
  have hloop : ∀ (rem : List Γ') (mc : ℕ → ℤ) (out : List Γ'),
      mc 0 = symCode rem.head? →
      ∃ md, IExec (.whileNz 0 (.seq (.setConst 1 4) <| .seq (.binOp .eq 1 0 1) <|
          .seq (iIfZero 1 (iEmitSym 0 2)) (.readIn 0)))
          ⟨mc, rem.tail, out⟩
          ⟨md, [], out ++ rem.filter (fun g => decide (g ≠ Γ'.bra))⟩
          (1 + 32 * rem.length) 2 3 := by
    intro rem
    induction rem with
    | nil =>
      intro mc out hm0
      exact ⟨mc, (IExec.while_false (by omega) hm0).eq_out (by simp)⟩
    | cons g gs ih =>
      intro mc out hm0
      simp only [List.head?_cons, List.tail_cons] at hm0 ⊢
      have hnz : mc 0 ≠ 0 := by
        rw [hm0]; cases g with | bit b => cases b <;> decide | _ => decide
      obtain ⟨m1, h1, hm11, hf1⟩ := step_setConst 1 4 mc gs out 2 3 (by omega)
        (Nat.size_le.mpr (by decide))
      obtain ⟨m2, h2, hm21, hf2⟩ := step_binOp .eq 1 0 1 m1 gs out 2 3
        (by omega) (by omega) (by omega) (size_zero_one_le (by omega))
      have hm20 : m2 0 = symCode (some g) := (hf2 0 (by omega)).trans ((hf1 0 (by omega)).trans hm0)
      have hm21' : m2 1 = if g = Γ'.bra then 1 else 0 := by
        rw [hm21]; simp only [VBinOp.eval, hf1 0 (by omega), hm0, hm11]
        change (if symCode (some g) = symCode (some Γ'.bra) then (1 : ℤ) else 0) = _
        simp [symCode_some_inj]
      have hstep3 : ∃ m3, IExec (iIfZero 1 (iEmitSym 0 2)) ⟨m2, gs, out⟩
          ⟨m3, gs, out ++ if g = Γ'.bra then [] else [g]⟩ 26 2 3 := by
        by_cases hbra : g = Γ'.bra
        · refine ⟨m2, ((iIfZero_false (by omega) (by dsimp only; rw [hm21', if_pos hbra]; omega)).weaken
            (by omega) le_rfl le_rfl).eq_out (by simp [hbra])⟩
        · obtain ⟨m3, he, _⟩ := iEmitSym_spec 0 2 g m2 gs out 2 3
            (by omega) (by omega) (by omega) le_rfl hm20
          exact ⟨m3, (iIfZero_true (by omega) (by dsimp only; rw [hm21', if_neg hbra]) he).eq_out
            (by simp [hbra])⟩
      obtain ⟨m3, h3⟩ := hstep3
      obtain ⟨m4, h4, hm40, _⟩ := step_readIn 0 m3 gs (out ++ if g = Γ'.bra then [] else [g])
        2 3 (by omega) le_rfl
      obtain ⟨md, hr⟩ := ih m4 (out ++ if g = Γ'.bra then [] else [g]) hm40
      have hb := IExec.seq h1 (IExec.seq h2 (IExec.seq h3 h4))
      refine ⟨md, ((IExec.while_true (by omega) hnz hb hr).weaken
        (by simp only [List.length_cons]; omega) le_rfl le_rfl).eq_out ?_⟩
      by_cases hbra : g = Γ'.bra <;> simp [hbra, List.append_assoc]
  obtain ⟨m1, h1, hm10, _⟩ := step_readIn 0 (fun _ => 0) xs [] 2 3 (by omega) le_rfl
  obtain ⟨md, hw⟩ := hloop xs m1 [] hm10
  exact ⟨md, ((IExec.seq h1 hw).weaken (by omega) le_rfl le_rfl).eq_out (by simp)⟩

/-- Stream all remaining input symbols through `addBraAux true`, using slots `sc..sc+2`. -/
def iStreamAddBra (sc : ℕ) : IStmt :=
  .seq (.setConst (sc + 1) 1) <|
  .seq (.readIn sc) <|
  .whileNz sc (
    .seq (iIfNz (sc + 1) (.emit .bra)) <|
    .seq (iEmitSym sc (sc + 2)) <|
    .seq (.setConst (sc + 2) 5) <|
    .seq (.binOp .eq (sc + 1) sc (sc + 2)) <|
    .readIn sc)

lemma iStreamAddBra_spec (sc : ℕ) (m : ℕ → ℤ) (xs out : List Γ') (A B : ℕ)
    (hscA : sc + 2 ≤ A) (hB : 3 ≤ B) :
    ∃ m', IExec (iStreamAddBra sc) ⟨m, xs, out⟩
        ⟨m', [], out ++ addBraAux true xs⟩ (3 + 32 * xs.length) A B := by
  have hloop : ∀ (rem : List Γ') (atS : Bool) (mc : ℕ → ℤ) (acc : List Γ'),
      mc sc = symCode rem.head? →
      mc (sc + 1) = (if atS then 1 else 0) →
      ∃ md, IExec (.whileNz sc (.seq (iIfNz (sc + 1) (.emit .bra)) <|
          .seq (iEmitSym sc (sc + 2)) <| .seq (.setConst (sc + 2) 5) <|
          .seq (.binOp .eq (sc + 1) sc (sc + 2)) (.readIn sc)))
          ⟨mc, rem.tail, acc⟩ ⟨md, [], acc ++ addBraAux atS rem⟩
          (1 + 32 * rem.length) A B := by
    intro rem
    induction rem with
    | nil =>
      intro atS mc acc hm0 _
      exact ⟨mc, (IExec.while_false (by omega) hm0).eq_out (by cases atS <;> simp [addBraAux])⟩
    | cons g gs ih =>
      intro atS mc acc hm0 hm1
      simp only [List.head?_cons, List.tail_cons] at hm0 ⊢
      have hnz : mc sc ≠ 0 := by
        rw [hm0]; cases g with | bit b => cases b <;> decide | _ => decide
      have h1 : IExec (iIfNz (sc + 1) (.emit .bra)) ⟨mc, gs, acc⟩
          ⟨mc, gs, acc ++ if atS then [Γ'.bra] else []⟩ 2 A B := by
        cases atS with
        | true =>
          exact iIfNz_true (by omega) (by dsimp only; simp [hm1]) (IExec.emit .bra _ A B)
        | false =>
          exact (iIfNz_false (by omega) (by dsimp only; simp [hm1])).eq_out (by simp)
      obtain ⟨m2, h2, hf2⟩ := iEmitSym_spec sc (sc + 2) g mc gs
        (acc ++ if atS then [Γ'.bra] else []) A B (by omega) (by omega) (by omega) hB hm0
      let acc' := (acc ++ if atS then [Γ'.bra] else []) ++ [g]
      obtain ⟨m3, h3, hm32, hf3⟩ := step_setConst (sc + 2) 5 m2 gs acc' A B (by omega)
        (size_const_le (c := 3) (by decide) hB)
      obtain ⟨m4, h4, hm41, _⟩ := step_binOp .eq (sc + 1) sc (sc + 2) m3 gs acc' A B
        (by omega) (by omega) (by omega) (size_zero_one_le (by omega))
      obtain ⟨m5, h5, hm50, hf5⟩ := step_readIn sc m4 gs acc' A B (by omega) hB
      have hm51 : m5 (sc + 1) = if decide (g = Γ'.ket) then 1 else 0 := by
        rw [hf5 (sc + 1) (by omega), hm41]
        simp only [VBinOp.eval, hf3 sc (by omega), hf2 sc (by omega), hm0, hm32,
          decide_eq_true_eq]
        change (if symCode (some g) = symCode (some Γ'.ket) then (1 : ℤ) else 0) = _
        simp [symCode_some_inj]
      obtain ⟨md, hr⟩ := ih (decide (g = Γ'.ket)) m5 acc' hm50 hm51
      have hb := IExec.seq h1 (IExec.seq h2 (IExec.seq h3 (IExec.seq h4 h5)))
      refine ⟨md, ((IExec.while_true (by omega) hnz hb hr).weaken
        (by simp only [List.length_cons]; omega) le_rfl le_rfl).eq_out ?_⟩
      cases atS <;> by_cases hk : g = Γ'.ket <;> simp [acc', addBraAux, hk, List.append_assoc]
  obtain ⟨m1, h1, hm11, _⟩ := step_setConst (sc + 1) 1 m xs out A B (by omega)
    (size_const_le (c := 1) (by decide) (by omega))
  obtain ⟨m2, h2, hm20, hf2⟩ := step_readIn sc m1 xs out A B (by omega) hB
  obtain ⟨md, hw⟩ := hloop xs true m2 out hm20 (by simpa using (hf2 (sc + 1) (by omega)).trans hm11)
  exact ⟨md, (IExec.seq h1 (IExec.seq h2 hw)).weaken (by omega) le_rfl le_rfl⟩

/-! ## 4. Parsing `ClmDMain.encodeListRat` (up to EOF or `Γ'.blank`) and array/emit helpers -/

def iParseMainRatBody (cntSlot sc : ℕ) : IStmt :=
  .seq (iParseBits (sc + 2) (sc + 6)) <|
  .seq (.setConst (sc + 5) 2) <|
  .seq (.binOp .eq (sc + 5) sc (sc + 5)) <|
  .seq (iIfNz (sc + 5) (iNeg (sc + 2) (sc + 2) (sc + 6))) <|
  .seq (.storeInd (sc + 4) (sc + 2)) <|
  .seq (iInc (sc + 4) (sc + 6)) <|
  .seq (iParseBits (sc + 3) (sc + 6)) <|
  .seq (.storeInd (sc + 4) (sc + 3)) <|
  .seq (iInc (sc + 4) (sc + 6)) <|
  .seq (iInc cntSlot (sc + 6)) <|
  .seq (.readIn sc) <|
  .seq (.setConst (sc + 5) 1) <|
  .binOp .lt (sc + 5) (sc + 5) sc

private lemma symCode_mainRats_head (qs : List ℚ) (stop : List Γ')
    (hstop : symCode stop.head? ≤ 1) :
    (if (1 : ℤ) < symCode (ClmDMain.encodeListRat qs ++ stop).head? then (1 : ℤ) else 0) =
      if qs.isEmpty then 0 else 1 := by
  cases qs with
  | nil =>
    simp only [ClmDMain.encodeListRat, List.flatMap_nil, List.nil_append, List.isEmpty_nil,
      ↓reduceIte]
    rw [if_neg (by omega)]
  | cons q _ =>
    simp only [ClmDMain.encodeListRat, List.flatMap_cons, ClmDMain.encodeRat, ClmDMain.encodeInt,
      List.cons_append, List.head?_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    cases decide (0 ≤ q.num) <;> decide

private lemma iParseMainRatBody_spec (cntSlot arrBase sc : ℕ) (mc : ℕ → ℤ)
    (q : ℚ) (qs : List ℚ) (stop out : List Γ') (idx A B : ℕ)
    (hstop : symCode stop.head? ≤ 1)
    (hcnt_sc : cntSlot < sc) (hsc_arr : sc + 12 ≤ arrBase)
    (hidxA : arrBase + 2 * (idx + 1) ≤ A)
    (hB3 : 3 ≤ B) (hBA : A.size ≤ B)
    (hBn : q.num.natAbs.size + 2 ≤ B) (hBd : q.den.size + 2 ≤ B)
    (hmc_s : mc sc = symCode (some (Γ'.bit (decide (0 ≤ q.num)))))
    (hmc_c : mc cntSlot = (idx : ℤ))
    (hmc_p : mc (sc + 4) = ((arrBase + 2 * idx : ℕ) : ℤ)) :
    ∃ m', IExec (iParseMainRatBody cntSlot sc)
        ⟨mc, (ClmDMain.encodeListRat (q :: qs) ++ stop).tail, out⟩
        ⟨m', (ClmDMain.encodeListRat qs ++ stop).tail, out⟩
        (36 + 10 * (q.num.natAbs.size + q.den.size)) A B ∧
      m' sc = symCode (ClmDMain.encodeListRat qs ++ stop).head? ∧
      m' cntSlot = ((idx + 1 : ℕ) : ℤ) ∧
      m' (sc + 4) = ((arrBase + 2 * (idx + 1) : ℕ) : ℤ) ∧
      m' (sc + 5) = (if qs.isEmpty then 0 else 1) ∧
      m' (arrBase + 2 * idx) = q.num ∧
      m' (arrBase + 2 * idx + 1) = (q.den : ℤ) ∧
      ∀ a, a ≠ cntSlot → ¬ (sc ≤ a ∧ a ≤ sc + 11) →
        a ≠ arrBase + 2 * idx → a ≠ arrBase + 2 * idx + 1 → m' a = mc a := by
  let rest := ClmDMain.encodeListRat qs ++ stop
  let inpDen : List Γ' := (encodeNat q.den).map Γ'.bit ++ Γ'.ket :: rest
  let inpNum : List Γ' := (encodeNat q.num.natAbs).map Γ'.bit ++ Γ'.comma :: inpDen
  have htail : (ClmDMain.encodeListRat (q :: qs) ++ stop).tail = inpNum := by
    simp [ClmDMain.encodeListRat, ClmDMain.encodeRat, ClmDMain.encodeInt,
      ClmDMain.encodeNatBits, inclusionBoolΓ'_eq, inpNum, inpDen, rest, List.append_assoc]
  rw [htail]
  obtain ⟨m2, h2, hm2n, hf2⟩ := iParseBits_spec (sc + 2) (sc + 6) mc
    (encodeNat q.num.natAbs) .comma inpDen out A B
    (fun b => by cases b <;> decide) (by omega) (by omega) (by omega) hB3
    (by rw [encodeNat_length]; omega)
  rw [bitsVal_encodeNat] at hm2n
  obtain ⟨m3, h3, hm3c, hf3⟩ := step_setConst (sc + 5) 2 m2 inpDen out A B (by omega)
    (size_const_le (c := 3) (by decide) hB3)
  obtain ⟨m4, h4, hm4f, hf4⟩ := step_binOp .eq (sc + 5) sc (sc + 5) m3 inpDen out A B
    (by omega) (by omega) (by omega) (size_zero_one_le (by omega))
  have hm4f' : m4 (sc + 5) = if q.num < 0 then 1 else 0 := by
    rw [hm4f]; simp only [VBinOp.eval, hf3 sc (by omega), hf2 sc (by omega) (by omega), hmc_s, hm3c]
    by_cases hqn : 0 ≤ q.num
    · rw [decide_eq_true hqn, if_neg (show ¬ q.num < 0 by omega)]; decide
    · rw [decide_eq_false hqn, if_pos (show q.num < 0 by omega)]; decide
  have hm4n : m4 (sc + 2) = (q.num.natAbs : ℤ) := by
    rw [hf4 (sc + 2) (by omega), hf3 (sc + 2) (by omega), hm2n]
  have hneg : ∃ m5,
      IExec (iIfNz (sc + 5) (iNeg (sc + 2) (sc + 2) (sc + 6)))
        ⟨m4, inpDen, out⟩ ⟨m5, inpDen, out⟩ 3 A B ∧
      m5 (sc + 2) = q.num ∧ ∀ a, a ≠ sc + 2 → a ≠ sc + 6 → m5 a = m4 a := by
    by_cases hqn : q.num < 0
    · obtain ⟨m5, h5, hm5n, hf5⟩ := step_neg (sc + 2) (sc + 2) (sc + 6) m4 inpDen out A B
        (by omega) (by omega) (by omega) (by omega) (by rw [hm4n, Int.natAbs_natCast]; omega)
      exact ⟨m5, iIfNz_true (by omega) (by dsimp only; rw [hm4f']; simp [hqn]) h5,
        by rw [hm5n, hm4n]; omega, hf5⟩
    · exact ⟨m4, (iIfNz_false (by omega) (by dsimp only; rw [hm4f']; simp [hqn])).weaken
        (by omega) le_rfl le_rfl, by rw [hm4n]; omega, fun _ _ _ => rfl⟩
  obtain ⟨m5, h5, hm5n, hf5⟩ := hneg
  have hm5p : m5 (sc + 4) = ((arrBase + 2 * idx : ℕ) : ℤ) := by
    rw [hf5 (sc + 4) (by omega) (by omega), hf4 (sc + 4) (by omega), hf3 (sc + 4) (by omega),
      hf2 (sc + 4) (by omega) (by omega), hmc_p]
  have hm5pa : (m5 (sc + 4)).natAbs = arrBase + 2 * idx := by rw [hm5p, Int.natAbs_natCast]
  obtain ⟨m6, h6, hm6w, hf6⟩ := step_storeInd (sc + 4) (sc + 2) m5 inpDen out A B
    (by omega) (by omega) (by omega)
  rw [hm5pa, hm5n] at hm6w
  have hm6p : m6 (sc + 4) = ((arrBase + 2 * idx : ℕ) : ℤ) :=
    (hf6 (sc + 4) (by omega)).trans hm5p
  obtain ⟨m7, h7, hm7p, hf7⟩ := step_inc (sc + 4) (sc + 6) m6 inpDen out A B
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hm6p]; exact size_add_one_nat (by omega) hBA)
  obtain ⟨m8, h8, hm8d, hf8⟩ := iParseBits_spec (sc + 3) (sc + 6) m7
    (encodeNat q.den) .ket rest out A B
    (fun b => by cases b <;> decide) (by omega) (by omega) (by omega) hB3
    (by rw [encodeNat_length]; omega)
  rw [bitsVal_encodeNat] at hm8d
  have hm8p : m8 (sc + 4) = ((arrBase + 2 * idx + 1 : ℕ) : ℤ) := by
    rw [hf8 (sc + 4) (by omega) (by omega), hm7p, hm6p]; omega
  have hm8pa : (m8 (sc + 4)).natAbs = arrBase + 2 * idx + 1 := by rw [hm8p, Int.natAbs_natCast]
  obtain ⟨m9, h9, hm9w, hf9⟩ := step_storeInd (sc + 4) (sc + 3) m8 rest out A B
    (by omega) (by omega) (by omega)
  rw [hm8pa, hm8d] at hm9w
  have hm9p : m9 (sc + 4) = ((arrBase + 2 * idx + 1 : ℕ) : ℤ) :=
    (hf9 (sc + 4) (by omega)).trans hm8p
  obtain ⟨m10, h10, hm10p, hf10⟩ := step_inc (sc + 4) (sc + 6) m9 rest out A B
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hm9p]; exact size_add_one_nat (by omega) hBA)
  have hm10c : m10 cntSlot = (idx : ℤ) := by
    rw [hf10 cntSlot (by omega) (by omega), hf9 cntSlot (by omega),
      hf8 cntSlot (by omega) (by omega), hf7 cntSlot (by omega) (by omega),
      hf6 cntSlot (by omega), hf5 cntSlot (by omega) (by omega),
      hf4 cntSlot (by omega), hf3 cntSlot (by omega),
      hf2 cntSlot (by omega) (by omega), hmc_c]
  obtain ⟨m11, h11, hm11c, hf11⟩ := step_inc cntSlot (sc + 6) m10 rest out A B
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hm10c]; exact size_add_one_nat (by omega) hBA)
  obtain ⟨m12, h12, hm12s, hf12⟩ := step_readIn sc m11 rest out A B (by omega) hB3
  obtain ⟨m13, h13, hm13c, hf13⟩ := step_setConst (sc + 5) 1 m12 rest.tail out A B (by omega)
    (size_const_le (c := 1) (by decide) (by omega))
  obtain ⟨m14, h14, hm14f, hf14⟩ := step_binOp .lt (sc + 5) (sc + 5) sc m13 rest.tail out A B
    (by omega) (by omega) (by omega) (size_zero_one_le (by omega))
  have hall := IExec.seq h2 <| IExec.seq h3 <| IExec.seq h4 <| IExec.seq h5 <|
    IExec.seq h6 <| IExec.seq h7 <| IExec.seq h8 <| IExec.seq h9 <| IExec.seq h10 <|
    IExec.seq h11 <| IExec.seq h12 <| IExec.seq h13 h14
  refine ⟨m14, hall.weaken (by rw [encodeNat_length, encodeNat_length]; omega) le_rfl le_rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, fun a hac hsc ha0 ha1 => ?_⟩
  · rw [hf14 sc (by omega), hf13 sc (by omega), hm12s]
  · rw [hf14 cntSlot (by omega), hf13 cntSlot (by omega), hf12 cntSlot (by omega),
      hm11c, hm10c]; omega
  · rw [hf14 (sc + 4) (by omega), hf13 (sc + 4) (by omega), hf12 (sc + 4) (by omega),
      hf11 (sc + 4) (by omega) (by omega), hm10p, hm9p]; omega
  · rw [hm14f]; simp only [VBinOp.eval, hm13c, hf13 sc (by omega), hm12s]
    exact symCode_mainRats_head qs stop hstop
  · rw [hf14 (arrBase + 2 * idx) (by omega), hf13 (arrBase + 2 * idx) (by omega),
      hf12 (arrBase + 2 * idx) (by omega), hf11 (arrBase + 2 * idx) (by omega) (by omega),
      hf10 (arrBase + 2 * idx) (by omega) (by omega), hf9 (arrBase + 2 * idx) (by omega),
      hf8 (arrBase + 2 * idx) (by omega) (by omega),
      hf7 (arrBase + 2 * idx) (by omega) (by omega), hm6w]
  · rw [hf14 (arrBase + 2 * idx + 1) (by omega), hf13 (arrBase + 2 * idx + 1) (by omega),
      hf12 (arrBase + 2 * idx + 1) (by omega),
      hf11 (arrBase + 2 * idx + 1) (by omega) (by omega),
      hf10 (arrBase + 2 * idx + 1) (by omega) (by omega), hm9w]
  · rw [hf14 a (by omega), hf13 a (by omega), hf12 a (by omega), hf11 a hac (by omega),
      hf10 a (by omega) (by omega), hf9 a (by omega), hf8 a (by omega) (by omega),
      hf7 a (by omega) (by omega), hf6 a (by omega), hf5 a (by omega) (by omega),
      hf4 a (by omega), hf3 a (by omega), hf2 a (by omega) (by omega)]

/-- Parse `ClmDMain.encodeListRat xs ++ stop` (with `stop = []` or `stop = .blank :: tl`),
storing `(num, den)` pairs starting at `mem[baseSlot]`, count in `cntSlot`, and end pointer
`base + 2 * xs.length` in `sc + 4`. Uses scratch `sc..sc+11`. -/
def iParseMainRats (cntSlot baseSlot sc : ℕ) : IStmt :=
  .seq (.setConst cntSlot 0) <|
  .seq (.copy (sc + 4) baseSlot) <|
  .seq (.readIn sc) <|
  .seq (.setConst (sc + 5) 1) <|
  .seq (.binOp .lt (sc + 5) (sc + 5) sc) <|
  .whileNz (sc + 5) (iParseMainRatBody cntSlot sc)

lemma iParseMainRats_spec (cntSlot baseSlot sc arrBase : ℕ) (m : ℕ → ℤ)
    (xs : List ℚ) (stop out : List Γ') (A B : ℕ)
    (hstop : symCode stop.head? ≤ 1)
    (hbase : m baseSlot = (arrBase : ℤ))
    (hcb : cntSlot ≠ baseSlot) (hcnt_sc : cntSlot < sc) (hb_sc : baseSlot < sc)
    (hsc_arr : sc + 12 ≤ arrBase)
    (hA : arrBase + 2 * xs.length ≤ A)
    (hB3 : 3 ≤ B) (hBA : A.size ≤ B)
    (hBxs : ∀ q ∈ xs, q.num.natAbs.size + q.den.size + 2 ≤ B) :
    ∃ m', IExec (iParseMainRats cntSlot baseSlot sc)
        ⟨m, ClmDMain.encodeListRat xs ++ stop, out⟩ ⟨m', stop.tail, out⟩
        (6 + 20 * (ClmDMain.encodeListRat xs).length) A B ∧
      m' cntSlot = (xs.length : ℤ) ∧
      m' (sc + 4) = ((arrBase + 2 * xs.length : ℕ) : ℤ) ∧
      (∀ (i : ℕ) (hi : i < xs.length),
        m' (arrBase + 2 * i) = (xs[i]).num ∧ m' (arrBase + 2 * i + 1) = ((xs[i]).den : ℤ)) ∧
      ∀ a, a ≠ cntSlot → ¬ (sc ≤ a ∧ a ≤ sc + 11) →
        ¬ (arrBase ≤ a ∧ a < arrBase + 2 * xs.length) → m' a = m a := by
  have hloop : ∀ (rem : List ℚ) (idx : ℕ) (mc : ℕ → ℤ),
      idx + rem.length = xs.length →
      (∀ q ∈ rem, q ∈ xs) →
      mc sc = symCode (ClmDMain.encodeListRat rem ++ stop).head? →
      mc cntSlot = (idx : ℤ) →
      mc (sc + 4) = ((arrBase + 2 * idx : ℕ) : ℤ) →
      mc (sc + 5) = (if rem.isEmpty then 0 else 1) →
      ∃ md, IExec (.whileNz (sc + 5) (iParseMainRatBody cntSlot sc))
          ⟨mc, (ClmDMain.encodeListRat rem ++ stop).tail, out⟩ ⟨md, stop.tail, out⟩
          (1 + 20 * (ClmDMain.encodeListRat rem).length) A B ∧
        md cntSlot = ((idx + rem.length : ℕ) : ℤ) ∧
        md (sc + 4) = ((arrBase + 2 * (idx + rem.length) : ℕ) : ℤ) ∧
        (∀ (j : ℕ) (hj : j < rem.length),
          md (arrBase + 2 * (idx + j)) = (rem[j]).num ∧
          md (arrBase + 2 * (idx + j) + 1) = ((rem[j]).den : ℤ)) ∧
        ∀ a, a ≠ cntSlot → ¬ (sc ≤ a ∧ a ≤ sc + 11) →
          ¬ (arrBase + 2 * idx ≤ a ∧ a < arrBase + 2 * (idx + rem.length)) → md a = mc a := by
    intro rem
    induction rem with
    | nil =>
      intro idx mc _ _ _ hmc_c hmc_p hmc_5
      simp only [List.isEmpty_nil, ↓reduceIte] at hmc_5
      exact ⟨mc, IExec.while_false (by omega) hmc_5, by simpa using hmc_c,
        by simpa using hmc_p, fun j hj => by simp at hj, fun _ _ _ _ => rfl⟩
    | cons q qs ih =>
      intro idx mc hlen hmem hmc_s hmc_c hmc_p hmc_5
      simp only [List.length_cons] at hlen
      have hqB := hBxs q (hmem q List.mem_cons_self)
      have hmc_s' : mc sc = symCode (some (Γ'.bit (decide (0 ≤ q.num)))) := by
        simpa [ClmDMain.encodeListRat, ClmDMain.encodeRat, ClmDMain.encodeInt] using hmc_s
      obtain ⟨m1, hb, hm1s, hm1c, hm1p, hm1f, hm1n, hm1d, hf1⟩ :=
        iParseMainRatBody_spec cntSlot arrBase sc mc q qs stop out idx A B hstop
          hcnt_sc hsc_arr (by omega) hB3 hBA (by omega) (by omega) hmc_s' hmc_c hmc_p
      obtain ⟨md, hr, hmdc, hmdp, hmdarr, hfr⟩ := ih (idx + 1) m1 (by omega)
        (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hm1s hm1c hm1p hm1f
      have hnz : mc (sc + 5) ≠ 0 := by simp [hmc_5]
      have hlen_enc : (ClmDMain.encodeListRat (q :: qs)).length =
          q.num.natAbs.size + q.den.size + 3 + (ClmDMain.encodeListRat qs).length := by
        simp only [ClmDMain.encodeListRat, List.flatMap_cons, List.length_append,
          List.length_cons, List.length_nil, encodeRat_main_length]
      refine ⟨md, (IExec.while_true (by omega) hnz hb hr).weaken (by omega) le_rfl le_rfl,
        by simp only [List.length_cons]; rw [hmdc]; congr 1; omega,
        by simp only [List.length_cons]; rw [hmdp]; congr 1; omega,
        fun j hj => ?_, fun a hac hsc ha => ?_⟩
      · cases j with
        | zero =>
          refine ⟨?_, ?_⟩
          · rw [Nat.add_zero, hfr (arrBase + 2 * idx) (by omega) (by omega) (by omega), hm1n]; rfl
          · change md (arrBase + 2 * idx + 1) = (q.den : ℤ)
            exact (hfr (arrBase + 2 * idx + 1) (by omega) (by omega) (by omega)).trans hm1d
        | succ j' =>
          have hj' : j' < qs.length := by simp only [List.length_cons] at hj; omega
          have := hmdarr j' hj'
          simpa [show idx + (j' + 1) = idx + 1 + j' by omega] using this
      · simp only [List.length_cons] at ha
        rw [hfr a hac hsc (by omega), hf1 a hac hsc (by omega) (by omega)]
  let inp0 := ClmDMain.encodeListRat xs ++ stop
  obtain ⟨m1, h1, hm1c, hf1⟩ := step_setConst cntSlot 0 m inp0 out A B (by omega) (by simp)
  obtain ⟨m2, h2, hm2p, hf2⟩ := step_copy (sc + 4) baseSlot m1 inp0 out A B (by omega) (by omega)
  obtain ⟨m3, h3, hm3s, hf3⟩ := step_readIn sc m2 inp0 out A B (by omega) hB3
  obtain ⟨m4, h4, hm4c, hf4⟩ := step_setConst (sc + 5) 1 m3 inp0.tail out A B (by omega)
    (size_const_le (c := 1) (by decide) (by omega))
  obtain ⟨m5, h5, hm5f, hf5⟩ := step_binOp .lt (sc + 5) (sc + 5) sc m4 inp0.tail out A B
    (by omega) (by omega) (by omega) (size_zero_one_le (by omega))
  obtain ⟨md, hw, hmdc, hmdp, hmdarr, hfr⟩ := hloop xs 0 m5 (by omega) (fun _ h => h)
    (by rw [hf5 sc (by omega), hf4 sc (by omega), hm3s])
    (by rw [hf5 cntSlot (by omega), hf4 cntSlot (by omega), hf3 cntSlot (by omega),
          hf2 cntSlot (by omega), hm1c]; rfl)
    (by rw [hf5 (sc + 4) (by omega), hf4 (sc + 4) (by omega), hf3 (sc + 4) (by omega),
          hm2p, hf1 baseSlot hcb.symm, hbase]; simp)
    (by rw [hm5f]; simp only [VBinOp.eval, hm4c, hf4 sc (by omega), hm3s]
        exact symCode_mainRats_head xs stop hstop)
  refine ⟨md, (IExec.seq h1 <| IExec.seq h2 <| IExec.seq h3 <| IExec.seq h4 <|
      IExec.seq h5 hw).weaken (by omega) le_rfl le_rfl,
    by simpa using hmdc, by simpa using hmdp,
    fun i hi => by simpa using hmdarr i hi,
    fun a hac hsc ha => by
      rw [hfr a hac hsc (by simpa using ha), hf5 a (by omega), hf4 a (by omega),
        hf3 a (by omega), hf2 a (by omega), hf1 a hac]⟩

/-- Load rational pair `(mem[base + 2*idx], mem[base + 2*idx + 1])` into `(nDst, dDst)`.
Uses scratch `sc, sc + 1`. -/
def iLoadRat (nDst dDst baseSlot idxSlot sc : ℕ) : IStmt :=
  .seq (.binOp .add sc idxSlot idxSlot) <|
  .seq (.binOp .add sc baseSlot sc) <|
  .seq (.loadInd nDst sc) <|
  .seq (iInc sc (sc + 1)) <|
  .loadInd dDst sc

lemma iLoadRat_spec (nDst dDst baseSlot idxSlot sc base idx : ℕ)
    (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hbase : m baseSlot = (base : ℤ)) (hidx : m idxSlot = (idx : ℤ))
    (hnd : nDst ≠ dDst) (hn_sc : nDst < sc) (hd_sc : dDst < sc)
    (hb_sc : baseSlot < sc) (hi_sc : idxSlot < sc)
    (hsc_arr : sc + 2 ≤ base) (hA : base + 2 * idx + 1 ≤ A)
    (hB1 : 1 ≤ B) (hBA : A.size ≤ B) :
    ∃ m', IExec (iLoadRat nDst dDst baseSlot idxSlot sc) ⟨m, inp, out⟩ ⟨m', inp, out⟩ 6 A B ∧
      m' nDst = m (base + 2 * idx) ∧ m' dDst = m (base + 2 * idx + 1) ∧
      ∀ a, a ≠ nDst → a ≠ dDst → a ≠ sc → a ≠ sc + 1 → m' a = m a := by
  have hsz : ∀ v : ℕ, v ≤ A → (v : ℤ).natAbs.size ≤ B := fun v hv => by
    rw [Int.natAbs_natCast]; exact (size_mono hv).trans hBA
  obtain ⟨m1, h1, hm1, hf1⟩ := step_binOp .add sc idxSlot idxSlot m inp out A B
    (by omega) (by omega) (by omega)
    (by dsimp only [VBinOp.eval]; rw [hidx, ← Nat.cast_add]; exact hsz (idx + idx) (by omega))
  have hm1' : m1 sc = ((2 * idx : ℕ) : ℤ) := by simp [hm1, VBinOp.eval, hidx]; omega
  obtain ⟨m2, h2, hm2, hf2⟩ := step_binOp .add sc baseSlot sc m1 inp out A B
    (by omega) (by omega) (by omega)
    (by dsimp only [VBinOp.eval]; rw [hf1 baseSlot (by omega), hbase, hm1', ← Nat.cast_add]
        exact hsz (base + 2 * idx) (by omega))
  have hm2' : m2 sc = ((base + 2 * idx : ℕ) : ℤ) := by
    simp [hm2, VBinOp.eval, hf1 baseSlot (by omega), hbase, hm1']
  have hm2a : (m2 sc).natAbs = base + 2 * idx := by rw [hm2', Int.natAbs_natCast]
  obtain ⟨m3, h3, hm3, hf3⟩ := step_loadInd nDst sc m2 inp out A B (by omega) (by omega) (by omega)
  have hm3s : m3 sc = ((base + 2 * idx : ℕ) : ℤ) := (hf3 sc (by omega)).trans hm2'
  obtain ⟨m4, h4, hm4, hf4⟩ := step_inc sc (sc + 1) m3 inp out A B (by omega) (by omega) (by omega)
    hB1 (by rw [hm3s]; exact size_add_one_nat (by omega) hBA)
  have hm4a : (m4 sc).natAbs = base + 2 * idx + 1 := by rw [hm4, hm3s]; omega
  obtain ⟨m5, h5, hm5, hf5⟩ := step_loadInd dDst sc m4 inp out A B (by omega) (by omega) (by omega)
  refine ⟨m5, (IExec.seq h1 <| IExec.seq h2 <| IExec.seq h3 <| IExec.seq h4 h5).weaken
      (by omega) le_rfl le_rfl, ?_, ?_, fun a han had hs0 hs1 => ?_⟩
  · rw [hf5 nDst hnd, hf4 nDst (by omega) (by omega), hm3, hm2a,
      hf2 (base + 2 * idx) (by omega), hf1 (base + 2 * idx) (by omega)]
  · rw [hm5, hm4a, hf4 (base + 2 * idx + 1) (by omega) (by omega),
      hf3 (base + 2 * idx + 1) (by omega), hf2 (base + 2 * idx + 1) (by omega),
      hf1 (base + 2 * idx + 1) (by omega)]
  · rw [hf5 a had, hf4 a hs0 hs1, hf3 a han, hf2 a hs0, hf1 a hs0]

/-- Emit already-reduced `(q.num, q.den)` as `ClmDMain.encodeRat q ++ [.ket]`. Scratch `sc..sc+4`. -/
def iEmitMainRat (nSlot dSlot sc : ℕ) : IStmt :=
  .seq (iEmitInt nSlot sc) <|
  .seq (.emit .comma) <|
  .seq (iEmitNat dSlot sc) <|
  .emit .ket

lemma iEmitMainRat_spec (nSlot dSlot sc : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (q : ℚ) (A B : ℕ)
    (hn : m nSlot = q.num) (hd : m dSlot = (q.den : ℤ))
    (hn_sc : nSlot < sc) (hd_sc : dSlot < sc) (hscA : sc + 4 ≤ A)
    (hB : max (max q.num.natAbs.size q.den.size) 2 ≤ B) :
    ∃ m', IExec (iEmitMainRat nSlot dSlot sc) ⟨m, inp, out⟩
        ⟨m', inp, out ++ (ClmDMain.encodeRat q ++ [Γ'.ket])⟩
        (12 * (q.num.natAbs.size + q.den.size + 4)) A B ∧
      ∀ a, ¬ (sc ≤ a ∧ a ≤ sc + 4) → m' a = m a := by
  obtain ⟨m1, h1, hf1⟩ := iEmitInt_spec nSlot sc ⟨m, inp, out⟩ q.num A B hn (Or.inl hn_sc)
    (by omega) hscA (by omega)
  have h2 := IExec.emit .comma ⟨m1, inp, out ++ ClmDFiniteLP.encodeInt q.num⟩ A B
  obtain ⟨m3, h3, hf3⟩ := iEmitNat_spec dSlot sc
    ⟨m1, inp, out ++ ClmDFiniteLP.encodeInt q.num ++ [.comma]⟩ q.den A B
    ((hf1 dSlot (by omega)).trans hd) (Or.inl hd_sc) (by omega) (by omega) (by omega)
  have h4 := IExec.emit .ket
    ⟨m3, inp, out ++ ClmDFiniteLP.encodeInt q.num ++ [.comma] ++ ClmDFiniteLP.encodeNatΓ' q.den⟩ A B
  refine ⟨m3, ((IExec.seq h1 <| IExec.seq h2 <| IExec.seq h3 h4).weaken
      (by omega) le_rfl le_rfl).eq_out ?_,
    fun a ha => (hf3 a (by omega)).trans (hf1 a ha)⟩
  simp [ClmDMain.encodeRat, encodeInt_main_eq_finiteLP, encodeNatBits_eq_finiteLP,
    List.append_assoc]

/-- Emit already-reduced `(q.num, q.den)` as `ClmDFiniteLP.encodeRat q`. Scratch `sc..sc+4`. -/
def iEmitFinLPRat (nSlot dSlot sc : ℕ) : IStmt :=
  .seq (.emit .bra) (iEmitMainRat nSlot dSlot sc)

lemma iEmitFinLPRat_spec (nSlot dSlot sc : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (q : ℚ) (A B : ℕ)
    (hn : m nSlot = q.num) (hd : m dSlot = (q.den : ℤ))
    (hn_sc : nSlot < sc) (hd_sc : dSlot < sc) (hscA : sc + 4 ≤ A)
    (hB : max (max q.num.natAbs.size q.den.size) 2 ≤ B) :
    ∃ m', IExec (iEmitFinLPRat nSlot dSlot sc) ⟨m, inp, out⟩
        ⟨m', inp, out ++ ClmDFiniteLP.encodeRat q⟩
        (12 * (q.num.natAbs.size + q.den.size + 5)) A B ∧
      ∀ a, ¬ (sc ≤ a ∧ a ≤ sc + 4) → m' a = m a := by
  have h0 := IExec.emit .bra ⟨m, inp, out⟩ A B
  obtain ⟨m1, h1, hf1⟩ := iEmitMainRat_spec nSlot dSlot sc m inp (out ++ [.bra]) q A B
    hn hd hn_sc hd_sc hscA hB
  refine ⟨m1, ((IExec.seq h0 h1).weaken (by omega) le_rfl le_rfl).eq_out ?_, hf1⟩
  simp [encodeRat_finiteLP_eq_bra_main, List.append_assoc]

end UL.Proof_clm_d_main.TM2IO

namespace UL.Proof_clm_d_main

open Computability UL.Proof_clm_d_finite_lp UL.Proof_clm_d_main.TM2IO

theorem projSimplex_polyTime :
    Nonempty (Turing.TM2ComputableInPolyTime
      ClmDMain.finEncodingCtrlInput ClmDMain.finEncodingSimplexInput
      ClmDMain.CtrlInput.simplex) := by
  refine iStmtPolyComputable_to_tm2 _ _ rfl rfl _ ?_
  refine IStmtPolyComputable.of_nat_bounds _ _ _ iStreamUntilBlank 40 1 (fun c => ?_)
  dsimp only
  let xs := ClmDMain.encodeSimplexInput c.simplex
  let tl := ClmDMain.encodeVertex c.vertex ++ [Γ'.blank] ++ ClmDMain.encodeOrder c.order
  have henc : ClmDMain.finEncodingCtrlInput.encode c = xs ++ Γ'.blank :: tl := by
    simp [ClmDMain.finEncodingCtrlInput, ClmDMain.finEncodingOfInj, ClmDMain.encodeCtrlInput,
      xs, tl, List.append_assoc]
  have hnb : Γ'.blank ∉ xs := ClmDMain.encodeListRat_not_mem_blank _
  obtain ⟨m', hex⟩ := iStreamUntilBlank_spec xs tl hnb
  have hlen : xs.length ≤ (xs ++ Γ'.blank :: tl).length := by simp
  refine ⟨m', tl, ?_⟩
  rw [henc]
  exact hex.weaken (by simp only [pow_one]; omega) (by simp only [pow_one]; omega)
    (by simp only [pow_one]; omega)

theorem stripBra_of_enc {α β : Type} (ea : FinEncoding α) (eb : FinEncoding β)
    (hea : ea.Γ = Γ') (heb : eb.Γ = Γ') (f : α → β)
    (hf : ∀ a, (hea ▸ ea.encode a).filter (fun g => decide (g ≠ Γ'.bra)) = heb ▸ eb.encode (f a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) := by
  refine iStmtPolyComputable_to_tm2 ea eb hea heb f ?_
  refine IStmtPolyComputable.of_nat_bounds _ _ _ iStreamStripBra 40 1 (fun a => ?_)
  obtain ⟨m', hex⟩ := iStreamStripBra_spec (hea ▸ ea.encode a)
  rw [hf a] at hex
  exact ⟨m', [], hex.weaken (by simp only [pow_one]; omega) (by simp only [pow_one]; omega)
    (by simp only [pow_one]; omega)⟩

theorem stripBra_polyTime :
    Nonempty (Turing.TM2ComputableInPolyTime
      ClmDControls.finEncListRat ClmDMain.finEncodingListRat id) :=
  stripBra_of_enc _ _ rfl rfl id encodeListRat_controls_filter_bra

end UL.Proof_clm_d_main
