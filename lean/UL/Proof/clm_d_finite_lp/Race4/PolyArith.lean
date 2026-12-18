import Mathlib
import UL.Stmt.clm_d_finite_lp
import UL.Proof.clm_d_finite_lp.Race4.TrialCount
import UL.Proof.clm_d_finite_lp.Race4.PolyCore
import UL.Proof.clm_d_finite_lp.Race4.PolyList

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UL.Proof_clm_d_finite_lp.Race4

open Computability UL UL.ClmDFiniteLP

/-! ### Helper: `List Bool` encoding length -/

private lemma enc_listBool_length (bs : List Bool) :
    (PEnc.enc bs).length = 3 * bs.length + 2 := by
  rw [enc_list_length]
  have h : (bs.map (fun b : Bool => (PEnc.enc b).length)).sum = 3 * bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [ih]; omega
  omega

private lemma nat_size_le_self (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private lemma nat_size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)

/-! ### LSB-first binary conversion `ofBits` and `stripBits` -/

def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofBits bs

lemma ofBits_append (u v : List Bool) :
    ofBits (u ++ v) = ofBits u + 2 ^ u.length * ofBits v := by
  induction u with
  | nil => simp [ofBits]
  | cons b bs ih =>
    simp only [List.cons_append, ofBits, ih, List.length_cons, pow_succ']
    ring

lemma ofBits_lt_pow (bs : List Bool) : ofBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [ofBits]
  | cons b bs ih =>
    simp only [ofBits, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

lemma ofBits_map_false {α : Type*} (xs : List α) :
    ofBits (xs.map fun _ => false) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, ofBits, Bool.false_eq_true, ↓reduceIte, ih, mul_zero, add_zero]

private lemma ofBits_encodePosNum (p : PosNum) :
    ofBits (Computability.encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => simp [Computability.encodePosNum, ofBits]
  | bit0 q ih =>
    simp only [Computability.encodePosNum, ofBits, Bool.false_eq_true, ↓reduceIte, zero_add,
      ih, PosNum.cast_bit0]
    omega
  | bit1 q ih =>
    simp only [Computability.encodePosNum, ofBits, ↓reduceIte, ih, PosNum.cast_bit1]
    omega

lemma ofBits_encodeNat (n : ℕ) : ofBits (Computability.encodeNat n) = n := by
  have h : ∀ m : Num, ofBits (Computability.encodeNum m) = (m : ℕ) := by
    intro m
    cases m with
    | zero => rfl
    | pos p => simpa [Computability.encodeNum] using ofBits_encodePosNum p
  simpa [Computability.encodeNat, Num.to_of_nat] using h (n : Num)

private lemma encodeNat_zero : Computability.encodeNat 0 = [] := by
  have h : ((0 : ℕ) : Num) = Num.zero := by
    apply Num.to_nat_inj.mp; simp
  simp only [Computability.encodeNat, h, Computability.encodeNum]

private lemma encodeNat_eq_nil_iff (n : ℕ) : Computability.encodeNat n = [] ↔ n = 0 := by
  constructor
  · intro h
    have := ofBits_encodeNat n
    rw [h] at this
    exact this.symm
  · rintro rfl; exact encodeNat_zero

private lemma encodeNat_two_mul {n : ℕ} (hn : n ≠ 0) :
    Computability.encodeNat (2 * n) = false :: Computability.encodeNat n := by
  cases hm : (n : Num) with
  | zero =>
    have := Num.to_of_nat n
    rw [hm] at this
    simp at this
    exact absurd this.symm hn
  | pos p =>
    have hp : (p : ℕ) = n := by
      have := Num.to_of_nat n; rw [hm] at this; simpa using this
    have h2 : ((2 * n : ℕ) : Num) = Num.pos p.bit0 := by
      apply Num.to_nat_inj.mp
      rw [Num.to_of_nat, Num.cast_pos, PosNum.cast_bit0, hp]; omega
    simp only [Computability.encodeNat, h2, hm, Computability.encodeNum, Computability.encodePosNum]

private lemma encodeNat_one_add_two_mul (n : ℕ) :
    Computability.encodeNat (1 + 2 * n) = true :: Computability.encodeNat n := by
  cases hm : (n : Num) with
  | zero =>
    have hn : n = 0 := by
      have := Num.to_of_nat n; rw [hm] at this; simpa using this.symm
    subst hn
    have h1 : ((1 : ℕ) : Num) = Num.pos .one := by
      apply Num.to_nat_inj.mp; simp
    simp only [Nat.mul_zero, Nat.add_zero, Computability.encodeNat, h1, hm,
      Computability.encodeNum, Computability.encodePosNum]
  | pos p =>
    have hp : (p : ℕ) = n := by
      have := Num.to_of_nat n; rw [hm] at this; simpa using this
    have h2 : ((1 + 2 * n : ℕ) : Num) = Num.pos p.bit1 := by
      apply Num.to_nat_inj.mp
      rw [Num.to_of_nat, Num.cast_pos, PosNum.cast_bit1, hp]; omega
    simp only [Computability.encodeNat, h2, hm, Computability.encodeNum, Computability.encodePosNum]

private def stripStep (acc : List Bool) (b : Bool) : List Bool :=
  if acc.isEmpty && !b then [] else b :: acc

def stripBits (bs : List Bool) : List Bool :=
  bs.reverse.foldl stripStep []

private lemma stripBits_eq_foldr (bs : List Bool) :
    stripBits bs = bs.foldr (fun b acc => stripStep acc b) [] := by
  simp [stripBits, List.foldl_reverse]

lemma encodeNat_ofBits (bs : List Bool) :
    Computability.encodeNat (ofBits bs) = stripBits bs := by
  rw [stripBits_eq_foldr]
  induction bs with
  | nil => exact encodeNat_zero
  | cons b bs ih =>
    rw [List.foldr_cons, ← ih]
    simp only [ofBits, stripStep]
    cases b with
    | true =>
      simp only [↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true]
      exact encodeNat_one_add_two_mul (ofBits bs)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Bool.not_false, Bool.and_true]
      by_cases h0 : ofBits bs = 0
      · simp [h0, encodeNat_zero]
      · have hne : (Computability.encodeNat (ofBits bs)).isEmpty = false := by
          rw [List.isEmpty_eq_false_iff]
          intro he
          exact h0 ((encodeNat_eq_nil_iff _).mp he)
        simp [hne, encodeNat_two_mul h0]

private lemma foldl_stripStep_len (ys acc : List Bool) :
    (ys.foldl stripStep acc).length ≤ acc.length + ys.length := by
  induction ys generalizing acc with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (stripStep acc b)
    have h2 : (stripStep acc b).length ≤ acc.length + 1 := by
      unfold stripStep; split_ifs <;> simp
    omega

lemma Poly.bitsToNat : Poly ofBits := by
  have hstep : Poly (fun p : List Bool × Bool => stripStep p.1 p.2) := by
    unfold stripStep
    exact (Poly.fst.isEmpty'.bool_and Poly.snd.bool_not).ite
      (Poly.const []) (Poly.snd.cons' Poly.fst)
  have hstrip : Poly stripBits := by
    unfold stripBits
    refine Poly.foldl_raw hstep (Poly.const []) Poly.reverse
      (Polynomial.C 3 * Polynomial.X + Polynomial.C 2) fun bs k _ => ?_
    rw [enc_listBool_length]
    change 3 * (bs.reverse.take k |>.foldl stripStep []).length + 2 ≤ _
    have hl := foldl_stripStep_len (bs.reverse.take k) []
    have htk : (bs.reverse.take k).length ≤ bs.length := by
      simp [List.length_take]
    have hbl : bs.length ≤ (PEnc.enc bs).length := list_length_le_enc bs
    simp only [List.length_nil, zero_add] at hl
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hcan : ∀ bs : List Bool,
      Computability.encodeNat (Computability.decodeNat (stripBits bs)) = stripBits bs := by
    intro bs
    rw [← encodeNat_ofBits bs, Computability.decode_encodeNat]
  exact (Poly.bitsToNatRaw.comp (hstrip.subtype_mk hcan)).congr fun bs => by
    change Computability.decodeNat (stripBits bs) = ofBits bs
    rw [← encodeNat_ofBits bs, Computability.decode_encodeNat]

/-! ### `ℕ` equality, addition, subtraction, comparisons -/

private lemma enc_nat_injective : Function.Injective (PEnc.enc : ℕ → List Γ') := by
  intro a b h
  change Γ'.bra :: (encodeNatΓ' a ++ [Γ'.ket]) = Γ'.bra :: (encodeNatΓ' b ++ [Γ'.ket]) at h
  have h1 : encodeNatΓ' a = encodeNatΓ' b := by simpa using h
  have h2 : Computability.encodeNat a = Computability.encodeNat b :=
    List.map_injective_iff.mpr (fun x y hxy => Γ'.bit.inj hxy) h1
  have := congrArg Computability.decodeNat h2
  simpa [Computability.decode_encodeNat] using this

lemma Poly.nat_eq {α : Type} [PEnc α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => decide (f a = g a)) :=
  (Poly.eq_of_inj enc_nat_injective).comp (hf.prod_mk hg)

lemma Poly.nat_beq {α : Type} [PEnc α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a == g a) :=
  (hf.nat_eq hg).congr fun a => by by_cases h : f a = g a <;> simp [h]

private def padZip (a b : ℕ) : List (Bool × Bool) :=
  let ba := Computability.encodeNat a
  let bb := Computability.encodeNat b
  (ba ++ bb.map (fun _ => false)).zip (bb ++ ba.map (fun _ => false))

private lemma poly_padZip : Poly (fun p : ℕ × ℕ => padZip p.1 p.2) := by
  unfold padZip
  have hba : Poly (fun p : ℕ × ℕ => Computability.encodeNat p.1) := Poly.natToBits.comp Poly.fst
  have hbb : Poly (fun p : ℕ × ℕ => Computability.encodeNat p.2) := Poly.natToBits.comp Poly.snd
  have hza := Poly.map (Poly.const false) hba
  have hzb := Poly.map (Poly.const false) hbb
  exact Poly.zip (hba.append' hzb) (hbb.append' hza)

private lemma padZip_ofBits (a b : ℕ) :
    ofBits ((padZip a b).map Prod.fst) = a ∧ ofBits ((padZip a b).map Prod.snd) = b := by
  dsimp only [padZip]
  set ba := Computability.encodeNat a
  set bb := Computability.encodeNat b
  have hlen : (ba ++ bb.map fun _ => false).length = (bb ++ ba.map fun _ => false).length := by
    simp; omega
  rw [List.map_fst_zip hlen.le, List.map_snd_zip hlen.ge,
      ofBits_append, ofBits_append, ofBits_map_false, ofBits_map_false,
      mul_zero, mul_zero, add_zero, add_zero, ofBits_encodeNat, ofBits_encodeNat]
  exact ⟨rfl, rfl⟩

private lemma padZip_length (a b : ℕ) : (padZip a b).length = a.size + b.size := by
  simp [padZip, encodeNat_length, add_comm]

private def addStep (st : Bool × List Bool) (ab : Bool × Bool) : Bool × List Bool :=
  let c := st.1; let a := ab.1; let b := ab.2
  ((a && b) || (c && (a || b)), xor (xor a b) c :: st.2)

private lemma foldl_addStep_spec (ps : List (Bool × Bool)) :
    ∀ (c : Bool) (acc : List Bool),
      ∃ out : List Bool,
        (ps.foldl addStep (c, acc)).2 = out.reverse ++ acc ∧
        out.length = ps.length ∧
        ofBits out + 2 ^ ps.length * (ps.foldl addStep (c, acc)).1.toNat =
          ofBits (ps.map Prod.fst) + ofBits (ps.map Prod.snd) + c.toNat := by
  induction ps with
  | nil =>
    intro c acc
    exact ⟨[], by simp, rfl, by simp [ofBits]⟩
  | cons ab ps ih =>
    rcases ab with ⟨a, b⟩
    intro c acc
    let s := xor (xor a b) c
    let c1 := (a && b) || (c && (a || b))
    have hbit : (if s then 1 else 0) + 2 * c1.toNat =
        (if a then 1 else 0) + (if b then 1 else 0) + c.toNat := by
      cases a <;> cases b <;> cases c <;> decide
    obtain ⟨out, hout_eq, hout_len, hout_val⟩ := ih c1 (s :: acc)
    refine ⟨s :: out, ?_, by simp [hout_len], ?_⟩
    · simpa [addStep, s, c1, List.reverse_cons, List.append_assoc] using hout_eq
    · simp only [List.foldl_cons, addStep, List.map_cons, ofBits, List.length_cons, pow_succ']
      change (if s then 1 else 0) + 2 * ofBits out +
          2 * 2 ^ ps.length * (ps.foldl addStep (c1, s :: acc)).1.toNat =
        ((if a then 1 else 0) + 2 * ofBits (ps.map Prod.fst)) +
          ((if b then 1 else 0) + 2 * ofBits (ps.map Prod.snd)) + c.toNat
      have hm : 2 * 2 ^ ps.length * (ps.foldl addStep (c1, s :: acc)).1.toNat =
          2 * (2 ^ ps.length * (ps.foldl addStep (c1, s :: acc)).1.toNat) := by ring
      omega

private lemma poly_nat_add_raw : Poly (fun p : ℕ × ℕ => p.1 + p.2) := by
  have hstep : Poly (fun q : (Bool × List Bool) × (Bool × Bool) => addStep q.1 q.2) := by
    unfold addStep
    have hc := (Poly.fst (α := Bool × List Bool) (β := Bool × Bool)).fst'
    have hacc := (Poly.fst (α := Bool × List Bool) (β := Bool × Bool)).snd'
    have ha := (Poly.snd (α := Bool × List Bool) (β := Bool × Bool)).fst'
    have hb := (Poly.snd (α := Bool × List Bool) (β := Bool × Bool)).snd'
    exact ((ha.bool_and hb).bool_or (hc.bool_and (ha.bool_or hb))).prod_mk
      (((ha.bool_xor hb).bool_xor hc).cons' hacc)
  have hfold : Poly (fun p : ℕ × ℕ => (padZip p.1 p.2).foldl addStep (false, [])) := by
    refine Poly.foldl_raw hstep (Poly.const (false, [])) poly_padZip
      (Polynomial.C 3 * Polynomial.X + Polynomial.C 10) fun ⟨a, b⟩ k _ => ?_
    dsimp only
    obtain ⟨out, hout_eq, hout_len, _⟩ := foldl_addStep_spec ((padZip a b).take k) false []
    set res := ((padZip a b).take k).foldl addStep (false, [])
    have hrl : res.2.length ≤ a.size + b.size := by
      rw [hout_eq]; simp [hout_len, padZip_length]
    change (PEnc.enc (res.1, res.2)).length ≤ _
    rw [enc_prod_length, enc_bool_length, enc_listBool_length]
    simp only [enc_prod_length, enc_nat_length, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hres := Poly.bitsToNat.comp (hfold.snd'.reverse'.append' hfold.fst'.singleton)
  refine hres.congr fun ⟨a, b⟩ => ?_
  obtain ⟨out, hout_eq, hout_len, hout_val⟩ := foldl_addStep_spec (padZip a b) false []
  have hpz := padZip_ofBits a b
  set res := (padZip a b).foldl addStep (false, [])
  simp only [List.append_nil] at hout_eq
  dsimp only
  rw [hout_eq, List.reverse_reverse, ofBits_append, hout_len]
  have hc : ofBits [res.1] = res.1.toNat := by cases res.1 <;> rfl
  rw [hc, hout_val, hpz.1, hpz.2]
  simp

lemma Poly.nat_add {α : Type} [PEnc α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a + g a) :=
  poly_nat_add_raw.comp (hf.prod_mk hg)

private def subStep (st : Bool × List Bool) (ab : Bool × Bool) : Bool × List Bool :=
  let c := st.1; let a := ab.1; let b := ab.2
  ((!a && b) || (c && (!a || b)), xor (xor a b) c :: st.2)

private lemma foldl_subStep_spec (ps : List (Bool × Bool)) :
    ∀ (c : Bool) (acc : List Bool),
      ∃ out : List Bool,
        (ps.foldl subStep (c, acc)).2 = out.reverse ++ acc ∧
        out.length = ps.length ∧
        ofBits (ps.map Prod.fst) + 2 ^ ps.length * (ps.foldl subStep (c, acc)).1.toNat =
          ofBits (ps.map Prod.snd) + c.toNat + ofBits out := by
  induction ps with
  | nil =>
    intro c acc
    exact ⟨[], by simp, rfl, by simp [ofBits]⟩
  | cons ab ps ih =>
    rcases ab with ⟨a, b⟩
    intro c acc
    let d := xor (xor a b) c
    let c1 := (!a && b) || (c && (!a || b))
    have hbit : (if a then 1 else 0) + 2 * c1.toNat =
        (if b then 1 else 0) + c.toNat + (if d then 1 else 0) := by
      cases a <;> cases b <;> cases c <;> decide
    obtain ⟨out, hout_eq, hout_len, hout_val⟩ := ih c1 (d :: acc)
    refine ⟨d :: out, ?_, by simp [hout_len], ?_⟩
    · simpa [subStep, d, c1, List.reverse_cons, List.append_assoc] using hout_eq
    · simp only [List.foldl_cons, subStep, List.map_cons, ofBits, List.length_cons, pow_succ']
      change ((if a then 1 else 0) + 2 * ofBits (ps.map Prod.fst)) +
          2 * 2 ^ ps.length * (ps.foldl subStep (c1, d :: acc)).1.toNat =
        ((if b then 1 else 0) + 2 * ofBits (ps.map Prod.snd)) + c.toNat +
          ((if d then 1 else 0) + 2 * ofBits out)
      have hm : 2 * 2 ^ ps.length * (ps.foldl subStep (c1, d :: acc)).1.toNat =
          2 * (2 ^ ps.length * (ps.foldl subStep (c1, d :: acc)).1.toNat) := by ring
      omega

private lemma poly_subFold :
    Poly (fun p : ℕ × ℕ => (padZip p.1 p.2).foldl subStep (false, [])) := by
  have hstep : Poly (fun q : (Bool × List Bool) × (Bool × Bool) => subStep q.1 q.2) := by
    unfold subStep
    have hc := (Poly.fst (α := Bool × List Bool) (β := Bool × Bool)).fst'
    have hacc := (Poly.fst (α := Bool × List Bool) (β := Bool × Bool)).snd'
    have ha := (Poly.snd (α := Bool × List Bool) (β := Bool × Bool)).fst'
    have hb := (Poly.snd (α := Bool × List Bool) (β := Bool × Bool)).snd'
    exact ((ha.bool_not.bool_and hb).bool_or (hc.bool_and (ha.bool_not.bool_or hb))).prod_mk
      (((ha.bool_xor hb).bool_xor hc).cons' hacc)
  refine Poly.foldl_raw hstep (Poly.const (false, [])) poly_padZip
    (Polynomial.C 3 * Polynomial.X + Polynomial.C 10) fun ⟨a, b⟩ k _ => ?_
  dsimp only
  obtain ⟨out, hout_eq, hout_len, _⟩ := foldl_subStep_spec ((padZip a b).take k) false []
  set res := ((padZip a b).take k).foldl subStep (false, [])
  have hrl : res.2.length ≤ a.size + b.size := by
    rw [hout_eq]; simp [hout_len, padZip_length]
  change (PEnc.enc (res.1, res.2)).length ≤ _
  rw [enc_prod_length, enc_bool_length, enc_listBool_length]
  simp only [enc_prod_length, enc_nat_length, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  omega

private lemma subFold_correct (a b : ℕ) :
    let res := (padZip a b).foldl subStep (false, [])
    res.1 = decide (a < b) ∧ (if res.1 then 0 else ofBits res.2.reverse) = a - b := by
  obtain ⟨out, hout_eq, hout_len, hout_val⟩ := foldl_subStep_spec (padZip a b) false []
  have hpz := padZip_ofBits a b
  have hout_lt : ofBits out < 2 ^ (padZip a b).length := by
    rw [← hout_len]; exact ofBits_lt_pow out
  simp only [List.append_nil] at hout_eq
  rw [hpz.1, hpz.2, Bool.toNat_false, add_zero] at hout_val
  dsimp only
  rw [hout_eq, List.reverse_reverse]
  cases hc : ((padZip a b).foldl subStep (false, [])).1 with
  | true =>
    rw [hc, Bool.toNat_true, mul_one] at hout_val
    have hlt : a < b := by omega
    exact ⟨by simp [hlt], by simp only [↓reduceIte]; omega⟩
  | false =>
    rw [hc, Bool.toNat_false, mul_zero, add_zero] at hout_val
    have hge : ¬ (a < b) := by omega
    exact ⟨by simp [hge], by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩

lemma Poly.nat_sub {α : Type} [PEnc α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a - g a) := by
  have hraw : Poly (fun p : ℕ × ℕ => p.1 - p.2) :=
    (poly_subFold.fst'.ite (Poly.const 0) (Poly.bitsToNat.comp poly_subFold.snd'.reverse')).congr
      fun ⟨a, b⟩ => (subFold_correct a b).2
  exact hraw.comp (hf.prod_mk hg)

lemma Poly.nat_lt {α : Type} [PEnc α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => decide (f a < g a)) := by
  have hraw : Poly (fun p : ℕ × ℕ => decide (p.1 < p.2)) :=
    poly_subFold.fst'.congr fun ⟨a, b⟩ => (subFold_correct a b).1
  exact hraw.comp (hf.prod_mk hg)

lemma Poly.nat_le {α : Type} [PEnc α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => decide (f a ≤ g a)) :=
  (hg.nat_lt hf).bool_not.congr fun a => by
    by_cases h : f a ≤ g a
    · have : ¬ (g a < f a) := by omega
      simp [h, this]
    · have : g a < f a := by omega
      simp [h, this]

/-! ### `ℕ` multiplication, division/modulo, and `gcd` -/

private lemma ofBits_rev_take_le (bs : List Bool) (k : ℕ) :
    ofBits (bs.take k).reverse ≤ ofBits bs.reverse := by
  have hsplit : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
  conv_rhs => rw [hsplit, List.reverse_append, ofBits_append]
  have hpow : 1 ≤ 2 ^ (bs.drop k).reverse.length := Nat.one_le_pow _ _ (by omega)
  have hmul : ofBits (bs.take k).reverse ≤
      2 ^ (bs.drop k).reverse.length * ofBits (bs.take k).reverse :=
    Nat.le_mul_of_pos_left _ hpow
  omega

private lemma ofBits_rev_cons (b : Bool) (bs : List Bool) :
    ofBits (b :: bs).reverse = ofBits bs.reverse + 2 ^ bs.length * (if b then 1 else 0) := by
  rw [List.reverse_cons, ofBits_append, List.length_reverse]
  simp [ofBits]

private lemma foldl_mul_spec (a : ℕ) (bs : List Bool) :
    ∀ (acc : ℕ),
      bs.foldl (fun v bit => v + v + if bit then a else 0) acc =
        acc * 2 ^ bs.length + a * ofBits bs.reverse := by
  induction bs with
  | nil => intro acc; simp [ofBits]
  | cons b bs ih =>
    intro acc
    simp only [List.foldl_cons, ih, List.length_cons, ofBits_rev_cons, pow_succ']
    cases b <;> simp <;> ring

private lemma poly_nat_mul_raw : Poly (fun p : ℕ × ℕ => p.1 * p.2) := by
  have hstep : Poly (fun q : (ℕ × ℕ) × ℕ × Bool =>
      q.2.1 + q.2.1 + if q.2.2 then q.1.1 else 0) := by
    have hv := (Poly.snd (α := ℕ × ℕ) (β := ℕ × Bool)).fst'
    have hb := (Poly.snd (α := ℕ × ℕ) (β := ℕ × Bool)).snd'
    have ha := (Poly.fst (α := ℕ × ℕ) (β := ℕ × Bool)).fst'
    exact (hv.nat_add hv).nat_add (hb.ite ha (Poly.const 0))
  have hbits : Poly (fun p : ℕ × ℕ => (Computability.encodeNat p.2).reverse) :=
    (Poly.natToBits.comp Poly.snd).reverse'
  have hfold := Poly.foldl hstep (Poly.const 0) hbits (Polynomial.X + Polynomial.C 2)
    fun ⟨a, b⟩ k _ => by
      dsimp only
      rw [foldl_mul_spec, zero_mul, zero_add, enc_nat_length]
      have hle : a * ofBits ((Computability.encodeNat b).reverse.take k).reverse ≤ a * b := by
        refine Nat.mul_le_mul_left a ?_
        calc ofBits ((Computability.encodeNat b).reverse.take k).reverse
            ≤ ofBits (Computability.encodeNat b).reverse.reverse := ofBits_rev_take_le _ k
          _ = b := by rw [List.reverse_reverse, ofBits_encodeNat]
      have hsz : (a * ofBits ((Computability.encodeNat b).reverse.take k).reverse).size ≤
          a.size + b.size :=
        (Nat.size_le_size hle).trans (nat_size_mul_le a b)
      simp only [enc_prod_length, enc_nat_length, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      omega
  refine hfold.congr fun ⟨a, b⟩ => ?_
  dsimp only
  rw [foldl_mul_spec, zero_mul, zero_add, List.reverse_reverse, ofBits_encodeNat]

lemma Poly.nat_mul {α : Type} [PEnc α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a * g a) :=
  poly_nat_mul_raw.comp (hf.prod_mk hg)

private def divStep (b : ℕ) (qr : ℕ × ℕ) (bit : Bool) : ℕ × ℕ :=
  let r' := qr.2 + qr.2 + if bit then 1 else 0
  if b ≤ r' then (qr.1 + qr.1 + 1, r' - b) else (qr.1 + qr.1, r')

private lemma foldl_divStep_spec {b : ℕ} (hb : 0 < b) (bs : List Bool) :
    ∀ (q r : ℕ), r < b →
      let res := bs.foldl (divStep b) (q, r)
      res.1 * b + res.2 = (q * b + r) * 2 ^ bs.length + ofBits bs.reverse ∧ res.2 < b := by
  induction bs with
  | nil => intro q r hr; simp [ofBits, hr]
  | cons bit bs ih =>
    intro q r hr
    let r' := r + r + if bit then 1 else 0
    have hbit_le : (if bit then 1 else 0) ≤ 1 := by cases bit <;> simp
    by_cases hle : b ≤ r'
    · have hr1 : r' - b < b := by dsimp [r']; omega
      have h := ih (q + q + 1) (r' - b) hr1
      have hstep_eq : divStep b (q, r) bit = (q + q + 1, r' - b) := by
        simp only [divStep, show b ≤ r + r + (if bit then 1 else 0) from hle, ↓reduceIte, r']
      simp only [List.foldl_cons, hstep_eq]
      refine ⟨?_, h.2⟩
      rw [h.1, List.length_cons, ofBits_rev_cons, pow_succ']
      have heq : (q + q + 1) * b + (r' - b) = (q * b + r) * 2 + (if bit then 1 else 0) := by
        have : (q + q + 1) * b = (q * b) * 2 + b := by ring
        dsimp [r'] at hle ⊢; omega
      rw [heq]; ring
    · have hr1 : r' < b := by omega
      have h := ih (q + q) r' hr1
      have hstep_eq : divStep b (q, r) bit = (q + q, r') := by
        simp only [divStep, show ¬ (b ≤ r + r + (if bit then 1 else 0)) from hle, ↓reduceIte, r']
      simp only [List.foldl_cons, hstep_eq]
      refine ⟨?_, h.2⟩
      rw [h.1, List.length_cons, ofBits_rev_cons, pow_succ']
      have heq : (q + q) * b + r' = (q * b + r) * 2 + (if bit then 1 else 0) := by
        dsimp [r']; ring
      rw [heq]; ring

private lemma poly_nat_divMod_raw : Poly (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2)) := by
  let bSafe : ℕ × ℕ → ℕ := fun p => if p.2 = 0 then 1 else p.2
  have hbSafe : Poly bSafe :=
    Poly.ite_prop (Poly.snd.nat_eq (Poly.const 0)) (Poly.const 1) Poly.snd
  have hstep : Poly (fun q : (ℕ × ℕ) × (ℕ × ℕ) × Bool => divStep (bSafe q.1) q.2.1 q.2.2) := by
    unfold divStep
    have hb := hbSafe.comp (Poly.fst (α := ℕ × ℕ) (β := (ℕ × ℕ) × Bool))
    have hq := (Poly.snd (α := ℕ × ℕ) (β := (ℕ × ℕ) × Bool)).fst'.fst'
    have hr := (Poly.snd (α := ℕ × ℕ) (β := (ℕ × ℕ) × Bool)).fst'.snd'
    have hbit := (Poly.snd (α := ℕ × ℕ) (β := (ℕ × ℕ) × Bool)).snd'
    have hr' := (hr.nat_add hr).nat_add (hbit.ite (Poly.const 1) (Poly.const 0))
    have h2q := hq.nat_add hq
    exact Poly.ite_prop (hb.nat_le hr')
      ((h2q.nat_add (Poly.const 1)).prod_mk (hr'.nat_sub hb))
      (h2q.prod_mk hr')
  have hbits : Poly (fun p : ℕ × ℕ => (Computability.encodeNat p.1).reverse) :=
    (Poly.natToBits.comp Poly.fst).reverse'
  have hfold := Poly.foldl hstep (Poly.const (0, 0)) hbits (Polynomial.X + Polynomial.C 10)
    fun ⟨a, b⟩ k _ => by
      dsimp only
      have hbpos : 0 < bSafe (a, b) := by dsimp [bSafe]; split_ifs <;> omega
      have hspec := foldl_divStep_spec hbpos ((Computability.encodeNat a).reverse.take k) 0 0 hbpos
      dsimp only at hspec
      set res := ((Computability.encodeNat a).reverse.take k).foldl (divStep (bSafe (a, b))) (0, 0)
      have hval_le : ofBits ((Computability.encodeNat a).reverse.take k).reverse ≤ a := by
        calc _ ≤ ofBits (Computability.encodeNat a).reverse.reverse := ofBits_rev_take_le _ k
          _ = a := by rw [List.reverse_reverse, ofBits_encodeNat]
      have hq_le : res.1 ≤ a := by
        have h1 : res.1 ≤ res.1 * bSafe (a, b) := Nat.le_mul_of_pos_right _ hbpos
        have h2 := hspec.1
        simp only [zero_mul, zero_add] at h2
        omega
      have hr_sz : res.2.size ≤ b.size + 1 := by
        have h1 : res.2 ≤ bSafe (a, b) := hspec.2.le
        have h2 : (bSafe (a, b)).size ≤ b.size + 1 := by
          dsimp [bSafe]; split_ifs
          · have : (1 : ℕ).size ≤ 1 := nat_size_le_self 1
            omega
          · omega
        exact (Nat.size_le_size h1).trans h2
      have hq_sz : res.1.size ≤ a.size := Nat.size_le_size hq_le
      change (PEnc.enc (res.1, res.2)).length ≤ _
      simp only [enc_prod_length, enc_nat_length, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      omega
  have hmain := Poly.ite_prop (Poly.snd.nat_eq (Poly.const 0))
    ((Poly.const 0).prod_mk Poly.fst) hfold
  refine hmain.congr fun ⟨a, b⟩ => ?_
  dsimp only
  by_cases hb : b = 0
  · simp [hb]
  · simp only [hb, ↓reduceIte]
    have hbpos : 0 < b := Nat.pos_of_ne_zero hb
    have hbs : bSafe (a, b) = b := by simp [bSafe, hb]
    have hspec := foldl_divStep_spec hbpos (Computability.encodeNat a).reverse 0 0 hbpos
    dsimp only at hspec
    simp only [zero_mul, zero_add, List.reverse_reverse, ofBits_encodeNat] at hspec
    rw [hbs]
    set res := (Computability.encodeNat a).reverse.foldl (divStep b) (0, 0)
    have hdm := Nat.div_add_mod a b
    have hmlt := Nat.mod_lt a hbpos
    have hqeq : res.1 = a / b := by
      have h1 : res.1 * b + res.2 = b * (a / b) + a % b := hspec.1.trans hdm.symm
      rw [mul_comm b (a / b)] at h1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (res.1 + 1) * b ≤ (a / b) * b := Nat.mul_le_mul_right b hlt
        rw [add_mul, one_mul] at this; omega
      · have : (a / b + 1) * b ≤ res.1 * b := Nat.mul_le_mul_right b hgt
        rw [add_mul, one_mul] at this; omega
    have hreq : res.2 = a % b := by
      have h1 := hspec.1; rw [hqeq, mul_comm] at h1; omega
    exact Prod.ext hqeq hreq

lemma Poly.nat_divMod {α : Type} [PEnc α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => (f a / g a, f a % g a)) :=
  poly_nat_divMod_raw.comp (hf.prod_mk hg)

lemma Poly.nat_div {α : Type} [PEnc α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a / g a) :=
  (hf.nat_divMod hg).fst'

lemma Poly.nat_mod {α : Type} [PEnc α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a % g a) :=
  (hf.nat_divMod hg).snd'

private def gcdStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 = 0 then p else (p.2, p.1 % p.2)

private lemma gcdStep_gcd (p : ℕ × ℕ) :
    Nat.gcd (gcdStep p).1 (gcdStep p).2 = Nat.gcd p.1 p.2 := by
  unfold gcdStep
  split_ifs with h
  · rfl
  · dsimp only; rw [Nat.gcd_comm p.1 p.2, Nat.gcd_rec p.2 p.1, Nat.gcd_comm]

private lemma gcdStep_bound (p : ℕ × ℕ) :
    max (gcdStep p).1 (gcdStep p).2 ≤ max p.1 p.2 := by
  unfold gcdStep
  split_ifs with h
  · exact le_rfl
  · have hlt : p.1 % p.2 < p.2 := Nat.mod_lt _ (Nat.pos_of_ne_zero h)
    exact max_le (le_max_right _ _) (hlt.le.trans (le_max_right _ _))

private lemma gcdStep_iter_gcd (k : ℕ) (p : ℕ × ℕ) :
    Nat.gcd (gcdStep^[k] p).1 (gcdStep^[k] p).2 = Nat.gcd p.1 p.2 := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, gcdStep_gcd]

private lemma gcdStep_iter_bound (k : ℕ) (p : ℕ × ℕ) :
    max (gcdStep^[k] p).1 (gcdStep^[k] p).2 ≤ max p.1 p.2 := by
  induction k generalizing p with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (gcdStep_bound p)

private lemma gcdStep_two_lt (p : ℕ × ℕ) (h : 0 < p.2) :
    2 * (gcdStep (gcdStep p)).2 < p.2 := by
  have h1 : gcdStep p = (p.2, p.1 % p.2) := by simp [gcdStep, Nat.ne_of_gt h]
  rw [h1]
  set r := p.1 % p.2
  by_cases hr : r = 0
  · simp [gcdStep, hr, h]
  · simp only [gcdStep, hr, ↓reduceIte]
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hrlt : r < p.2 := Nat.mod_lt _ h
    by_cases h2 : 2 * r ≤ p.2
    · have := Nat.mod_lt p.2 hrpos; omega
    · have hmod : p.2 % r = p.2 - r := by
        have hsub : p.2 - r < r := by omega
        have heq : p.2 = (p.2 - r) + r := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
      omega

private lemma gcdStep_iter_done (k : ℕ) :
    ∀ p : ℕ × ℕ, p.2 < 2 ^ k → (gcdStep^[2 * k] p).2 = 0 := by
  induction k with
  | zero =>
    intro p hp; simp at hp ⊢; exact hp
  | succ k ih =>
    intro p hp
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2, Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_one]
    apply ih
    by_cases hp0 : p.2 = 0
    · have : gcdStep (gcdStep p) = p := by simp [gcdStep, hp0]
      rw [this, hp0]; exact Nat.two_pow_pos k
    · have hdrop := gcdStep_two_lt p (Nat.pos_of_ne_zero hp0)
      rw [pow_succ'] at hp; omega

private lemma foldl_const_eq_iter {α β : Type*} (f : α → α) (xs : List β) (a : α) :
    xs.foldl (fun x _ => f x) a = f^[xs.length] a := by
  induction xs generalizing a with
  | nil => rfl
  | cons _ _ ih => simp [ih, Function.iterate_succ_apply]

private lemma poly_nat_gcd_raw : Poly (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) := by
  have hstep : Poly (fun q : (ℕ × ℕ) × Bool => gcdStep q.1) := by
    unfold gcdStep
    have hp := Poly.fst (α := ℕ × ℕ) (β := Bool)
    exact Poly.ite_prop (hp.snd'.nat_eq (Poly.const 0)) hp
      (hp.snd'.prod_mk (hp.fst'.nat_mod hp.snd'))
  have hbb : Poly (fun p : ℕ × ℕ => Computability.encodeNat p.2) := Poly.natToBits.comp Poly.snd
  have hfuel := hbb.append' hbb
  have hfold := Poly.foldl_raw hstep Poly.id hfuel (Polynomial.C 2 * Polynomial.X + Polynomial.C 10)
    fun ⟨a, b⟩ k _ => by
      dsimp only
      rw [foldl_const_eq_iter]
      set res := gcdStep^[((Computability.encodeNat b ++ Computability.encodeNat b).take k).length] (a, b)
      have hbnd := gcdStep_iter_bound
        ((Computability.encodeNat b ++ Computability.encodeNat b).take k).length (a, b)
      have h1 : res.1.size ≤ a.size + b.size :=
        (Nat.size_le_size ((le_max_left _ _).trans hbnd)).trans (by
          rcases le_total a b with h | h <;> simp [max_eq_right, max_eq_left, h])
      have h2 : res.2.size ≤ a.size + b.size :=
        (Nat.size_le_size ((le_max_right _ _).trans hbnd)).trans (by
          rcases le_total a b with h | h <;> simp [max_eq_right, max_eq_left, h])
      change (PEnc.enc (res.1, res.2)).length ≤ _
      simp only [enc_prod_length, enc_nat_length, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega
  refine hfold.fst'.congr fun ⟨a, b⟩ => ?_
  dsimp only
  rw [foldl_const_eq_iter]
  have hlen : (Computability.encodeNat b ++ Computability.encodeNat b).length = 2 * b.size := by
    simp [encodeNat_length]; omega
  rw [hlen]
  have hdone := gcdStep_iter_done b.size (a, b) (Nat.lt_size_self b)
  have hgcd := gcdStep_iter_gcd (2 * b.size) (a, b)
  rw [hdone, Nat.gcd_zero_right] at hgcd
  exact hgcd

lemma Poly.nat_gcd {α : Type} [PEnc α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => Nat.gcd (f a) (g a)) :=
  poly_nat_gcd_raw.comp (hf.prod_mk hg)

/-! ### `List` length, `range`, `getD`, `set` -/

lemma Poly.list_length {α β : Type} [PEnc α] [PEnc β] {xs : α → List β} (hxs : Poly xs) :
    Poly (fun a => (xs a).length) := by
  have hraw : Poly (List.length : List β → ℕ) := by
    have hstep : Poly (fun p : ℕ × β => p.1 + 1) := Poly.fst.nat_add (Poly.const 1)
    have hfl : ∀ (ys : List β) (n : ℕ), ys.foldl (fun acc _ => acc + 1) n = n + ys.length := by
      intro ys; induction ys with
      | nil => simp
      | cons _ _ ih => intro n; simp [ih]; omega
    refine (Poly.foldl_raw hstep (Poly.const 0) Poly.id (Polynomial.X + Polynomial.C 2)
      fun ys k _ => ?_).congr fun ys => by simp [hfl]
    dsimp only
    rw [hfl, zero_add, enc_nat_length]
    have h1 : (ys.take k).length ≤ ys.length := by simp
    have h2 : (ys.take k).length.size ≤ ys.length := (nat_size_le_self _).trans h1
    have h3 := list_length_le_enc ys
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
  exact hraw.comp hxs

private lemma foldl_range_spec {β : Type*} (ys : List β) :
    ∀ (i : ℕ) (acc : List ℕ),
      ys.foldl (fun (st : ℕ × List ℕ) _ => (st.1 + 1, st.1 :: st.2)) (i, acc) =
        (i + ys.length, (List.range' i ys.length).reverse ++ acc) := by
  induction ys with
  | nil => intro i acc; simp
  | cons _ ys ih =>
    intro i acc
    simp only [List.foldl_cons, ih, List.length_cons, List.range'_succ, List.reverse_cons,
      List.append_assoc, List.singleton_append]
    congr 1; omega

lemma Poly.range_length {α β : Type} [PEnc α] [PEnc β] {xs : α → List β} (hxs : Poly xs) :
    Poly (fun a => List.range (xs a).length) := by
  have hraw : Poly (fun ys : List β => List.range ys.length) := by
    have hstep : Poly (fun q : (ℕ × List ℕ) × β => (q.1.1 + 1, q.1.1 :: q.1.2)) :=
      (Poly.fst.fst'.nat_add (Poly.const 1)).prod_mk (Poly.fst.fst'.cons' Poly.fst.snd')
    have hfold := Poly.foldl_raw hstep (Poly.const (0, [])) Poly.id
      ((Polynomial.X + Polynomial.C 4) * (Polynomial.X + Polynomial.C 4)) fun ys k _ => by
        dsimp only
        rw [foldl_range_spec, zero_add, List.append_nil, ← List.range_eq_range']
        set m := (ys.take k).length
        have hm : m ≤ (PEnc.enc ys).length :=
          le_trans (by simp [m]) (list_length_le_enc ys)
        have hsum : (((List.range m).reverse).map (fun j : ℕ => (PEnc.enc j).length)).sum ≤
            m * (m + 2) := by
          have hle : ∀ j ∈ (List.range m).reverse, (PEnc.enc j).length ≤ m + 2 := by
            intro j hj
            have hjm : j < m := List.mem_range.mp (List.mem_reverse.mp hj)
            rw [enc_nat_length]
            have := nat_size_le_self j; omega
          calc _ ≤ (((List.range m).reverse).map (fun _ => m + 2)).sum :=
                List.sum_le_sum hle
            _ = m * (m + 2) := by simp
        have hmsz : m.size ≤ m := nat_size_le_self m
        have hlhs : (PEnc.enc (m, (List.range m).reverse)).length =
            m.size + 2 + (((List.range m).reverse.map (fun j : ℕ => (PEnc.enc j).length)).sum + 2) + 2 := by
          rw [enc_prod_length, enc_nat_length, enc_list_length]
        rw [hlhs]
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        nlinarith
    refine hfold.snd'.reverse'.congr fun ys => ?_
    dsimp only
    rw [foldl_range_spec, zero_add, List.append_nil, List.reverse_reverse, List.range_eq_range']
  exact hraw.comp hxs

lemma Poly.range_add_const {α β : Type} [PEnc α] [PEnc β]
    {xs : α → List β} (hxs : Poly xs) (c : ℕ) :
    Poly (fun a => List.range ((xs a).length + c)) := by
  induction c with
  | zero => simpa using Poly.range_length hxs
  | succ c ih =>
    have h := ih.append' (hxs.list_length.nat_add (Poly.const c)).singleton
    refine h.congr fun a => ?_
    rw [← Nat.add_assoc, List.range_succ]

lemma Poly.range_sub_one {α β : Type} [PEnc α] [PEnc β]
    {xs : α → List β} (hxs : Poly xs) :
    Poly (fun a => List.range ((xs a).length - 1)) :=
  (Poly.range_length hxs.tail').congr fun a => by simp

private lemma foldl_getD_spec {β : Type*} (idx : ℕ) (ys : List β) :
    ∀ (cur : ℕ) (ans : β),
      let res := ys.foldl (fun (st : ℕ × β) b => (st.1 + 1, if st.1 = idx then b else st.2))
        (cur, ans)
      res.1 = cur + ys.length ∧
      res.2 = if cur ≤ idx ∧ idx < cur + ys.length then ys.getD (idx - cur) ans else ans := by
  induction ys with
  | nil =>
    intro cur ans; simp
  | cons b ys ih =>
    intro cur ans
    simp only [List.foldl_cons, List.length_cons]
    have h := ih (cur + 1) (if cur = idx then b else ans)
    dsimp only at h ⊢
    refine ⟨by omega, ?_⟩
    rw [h.2]
    by_cases heq : cur = idx
    · subst heq
      have hnot : ¬ (cur + 1 ≤ cur ∧ cur < cur + 1 + ys.length) := by omega
      have hyes : cur ≤ cur ∧ cur < cur + (ys.length + 1) := by omega
      simp [hnot, hyes]
    · by_cases hin : cur + 1 ≤ idx ∧ idx < cur + 1 + ys.length
      · have hyes : cur ≤ idx ∧ idx < cur + (ys.length + 1) := by omega
        have hsub : idx - cur = (idx - (cur + 1)) + 1 := by omega
        simp [hin, hyes, heq, hsub]
      · have hnot : ¬ (cur ≤ idx ∧ idx < cur + (ys.length + 1)) := by omega
        rw [if_neg hin, if_neg hnot, if_neg heq]

lemma Poly.list_getD {α β : Type} [PEnc α] [PEnc β]
    {xs : α → List β} {idx : α → ℕ} {d : α → β}
    (hxs : Poly xs) (hidx : Poly idx) (hd : Poly d) :
    Poly (fun a => (xs a).getD (idx a) (d a)) := by
  have hraw : Poly (fun p : (List β × ℕ) × β => p.1.1.getD p.1.2 p.2) := by
    have hstep : Poly (fun q : ((List β × ℕ) × β) × (ℕ × β) × β =>
        (q.2.1.1 + 1, if q.2.1.1 = q.1.1.2 then q.2.2 else q.2.1.2)) := by
      have hcur := (Poly.snd (α := (List β × ℕ) × β) (β := (ℕ × β) × β)).fst'.fst'
      have hans := (Poly.snd (α := (List β × ℕ) × β) (β := (ℕ × β) × β)).fst'.snd'
      have hb := (Poly.snd (α := (List β × ℕ) × β) (β := (ℕ × β) × β)).snd'
      have hi := (Poly.fst (α := (List β × ℕ) × β) (β := (ℕ × β) × β)).fst'.snd'
      exact (hcur.nat_add (Poly.const 1)).prod_mk (Poly.ite_prop (hcur.nat_eq hi) hb hans)
    have hfold := Poly.foldl hstep
      ((Poly.const 0).prod_mk Poly.snd)
      (Poly.fst.fst')
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 10)
      fun ⟨⟨ys, i⟩, d0⟩ k _ => by
        dsimp only
        have hs := foldl_getD_spec i (ys.take k) 0 d0
        dsimp only at hs
        set res := (ys.take k).foldl
          (fun (st : ℕ × β) b => (st.1 + 1, if st.1 = i then b else st.2)) (0, d0)
        have h1 : res.1.size ≤ (PEnc.enc ys).length := by
          rw [hs.1, zero_add]
          exact (nat_size_le_self _).trans (le_trans (by simp) (list_length_le_enc ys))
        have h2 : (PEnc.enc res.2).length ≤ (PEnc.enc ys).length + (PEnc.enc d0).length := by
          rw [hs.2]
          split_ifs with hin
          · have hlt : i < (ys.take k).length := by omega
            have hmem : (ys.take k).getD (i - 0) d0 ∈ ys := by
              rw [Nat.sub_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
              dsimp only [Option.getD_some]
              have hm0 : (ys.take k)[i]'hlt ∈ ys.take k := List.getElem_mem hlt
              have hm1 : (ys.take k)[i]'hlt ∈ ys.take k ++ ys.drop k :=
                List.mem_append_left (ys.drop k) hm0
              rwa [List.take_append_drop k ys] at hm1
            have := enc_list_mem_le hmem; omega
          · omega
        change (PEnc.enc (res.1, res.2)).length ≤ _
        simp only [enc_prod_length, enc_nat_length, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        omega
    refine hfold.snd'.congr fun ⟨⟨ys, i⟩, d0⟩ => ?_
    dsimp only
    rw [(foldl_getD_spec i ys 0 d0).2]
    by_cases hi : i < ys.length
    · simp [hi]
    · simp [hi, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
  exact hraw.comp ((hxs.prod_mk hidx).prod_mk hd)

lemma Poly.list_set {α β : Type} [PEnc α] [PEnc β]
    {xs : α → List β} {idx : α → ℕ} {v : α → β}
    (hxs : Poly xs) (hidx : Poly idx) (hv : Poly v) :
    Poly (fun a => (xs a).set (idx a) (v a)) := by
  have h := Poly.map
    (Poly.ite_prop (Poly.snd.nat_eq (hidx.comp Poly.fst))
      (hv.comp Poly.fst)
      ((hxs.comp Poly.fst).list_getD Poly.snd (hv.comp Poly.fst)))
    (Poly.range_length hxs)
  refine h.congr fun a => ?_
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_set]
    by_cases hi : i = idx a
    · simp [hi]
    · simp [hi, Ne.symm hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-! ### `ℤ` arithmetic -/

private lemma poly_intPack :
    Poly (fun p : Bool × ℕ => if p.1 then (p.2 : ℤ) else -(p.2 : ℤ)) := by
  have hnorm : Poly (fun p : Bool × ℕ => (p.1 || decide (p.2 = 0), p.2)) :=
    (Poly.fst.bool_or (Poly.snd.nat_eq (Poly.const 0))).prod_mk Poly.snd
  have hok : ∀ p : Bool × ℕ, (p.1 || decide (p.2 = 0), p.2).2 = 0 →
      (p.1 || decide (p.2 = 0), p.2).1 = true := by
    intro ⟨b, m⟩ hm; dsimp only at hm ⊢; simp [hm]
  refine (Poly.intPackRaw.comp (hnorm.subtype_mk hok)).congr fun ⟨b, m⟩ => ?_
  dsimp only
  by_cases hm : m = 0
  · subst hm; cases b <;> simp
  · simp [hm]

lemma Poly.int_pack {α : Type} [PEnc α] {s : α → Bool} {m : α → ℕ}
    (hs : Poly s) (hm : Poly m) :
    Poly (fun a => if s a then (m a : ℤ) else -(m a : ℤ)) :=
  poly_intPack.comp (hs.prod_mk hm)

lemma Poly.int_nonneg {α : Type} [PEnc α] {f : α → ℤ} (hf : Poly f) :
    Poly (fun a => decide (0 ≤ f a)) :=
  (Poly.intUnpack.comp hf).fst'

lemma Poly.int_natAbs {α : Type} [PEnc α] {f : α → ℤ} (hf : Poly f) :
    Poly (fun a => (f a).natAbs) :=
  (Poly.intUnpack.comp hf).snd'

lemma Poly.int_ofNat {α : Type} [PEnc α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => (f a : ℤ)) :=
  (Poly.int_pack (Poly.const true) hf).congr fun _ => by simp

lemma Poly.int_neg {α : Type} [PEnc α] {f : α → ℤ} (hf : Poly f) :
    Poly (fun a => -(f a)) := by
  refine (Poly.int_pack hf.int_nonneg.bool_not hf.int_natAbs).congr fun a => ?_
  by_cases h : 0 ≤ f a <;> simp [h] <;> omega

lemma Poly.int_add {α : Type} [PEnc α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a + g a) := by
  have hs1 := hf.int_nonneg; have hm1 := hf.int_natAbs
  have hs2 := hg.int_nonneg; have hm2 := hg.int_natAbs
  have hsame := Poly.int_pack hs1 (hm1.nat_add hm2)
  have hdiff := (hm2.nat_le hm1).ite
    (Poly.int_pack hs1 (hm1.nat_sub hm2))
    (Poly.int_pack hs2 (hm2.nat_sub hm1))
  refine ((hs1.bool_eq hs2).ite hsame hdiff).congr fun a => ?_
  by_cases h1 : 0 ≤ f a <;> by_cases h2 : 0 ≤ g a <;>
    by_cases h3 : (g a).natAbs ≤ (f a).natAbs <;>
    simp only [h1, h2, h3, decide_true, decide_false, Bool.true_eq_false, Bool.false_eq_true,
      ↓reduceIte] <;> omega

lemma Poly.int_sub {α : Type} [PEnc α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a - g a) :=
  (hf.int_add hg.int_neg).congr fun a => (sub_eq_add_neg _ _).symm

lemma Poly.int_mul {α : Type} [PEnc α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a * g a) := by
  refine (Poly.int_pack (hf.int_nonneg.bool_eq hg.int_nonneg)
    (hf.int_natAbs.nat_mul hg.int_natAbs)).congr fun a => ?_
  have h1 : f a = if 0 ≤ f a then ((f a).natAbs : ℤ) else -((f a).natAbs : ℤ) := by
    split_ifs <;> omega
  have h2 : g a = if 0 ≤ g a then ((g a).natAbs : ℤ) else -((g a).natAbs : ℤ) := by
    split_ifs <;> omega
  by_cases ha : 0 ≤ f a <;> by_cases hb : 0 ≤ g a
  · simp only [ha, hb, decide_true, ↓reduceIte, Nat.cast_mul]
    rw [if_pos ha] at h1; rw [if_pos hb] at h2; nlinarith
  · simp only [ha, hb, decide_true, decide_false, Bool.true_eq_false, Bool.false_eq_true,
      ↓reduceIte, Nat.cast_mul]
    rw [if_pos ha] at h1; rw [if_neg hb] at h2; nlinarith
  · simp only [ha, hb, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul]
    rw [if_neg ha] at h1; rw [if_pos hb] at h2; nlinarith
  · simp only [ha, hb, decide_false, decide_true, ↓reduceIte, Nat.cast_mul]
    rw [if_neg ha] at h1; rw [if_neg hb] at h2; nlinarith

lemma Poly.int_le {α : Type} [PEnc α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => decide (f a ≤ g a)) :=
  (hg.int_sub hf).int_nonneg.congr fun a => by
    simp only [decide_eq_decide]; omega

lemma Poly.int_lt {α : Type} [PEnc α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => decide (f a < g a)) :=
  (hg.int_le hf).bool_not.congr fun a => by
    by_cases h : f a < g a
    · have : ¬ (g a ≤ f a) := by omega
      simp [h, this]
    · have : g a ≤ f a := by omega
      simp [h, this]

lemma Poly.int_eq {α : Type} [PEnc α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => decide (f a = g a)) :=
  ((hf.int_le hg).bool_and (hg.int_le hf)).congr fun a => by
    by_cases h : f a = g a
    · simp [h]
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · simp [h, not_le.mpr hlt]
      · simp [h, not_le.mpr hgt]

/-! ### `ℚ` arithmetic and `List.sum` -/

lemma Poly.rat_num {α : Type} [PEnc α] {f : α → ℚ} (hf : Poly f) :
    Poly (fun a => (f a).num) :=
  (Poly.ratUnpack.comp hf).fst'

lemma Poly.rat_den {α : Type} [PEnc α] {f : α → ℚ} (hf : Poly f) :
    Poly (fun a => (f a).den) :=
  (Poly.ratUnpack.comp hf).snd'

private def ratNormFn (p : ℤ × ℕ) : ℤ × ℕ :=
  if p.2 = 0 then (0, 1)
  else
    let g := Nat.gcd p.1.natAbs p.2
    let m := p.1.natAbs / g
    (if decide (0 ≤ p.1) then (m : ℤ) else -(m : ℤ), p.2 / g)

private lemma ratNormFn_ok (p : ℤ × ℕ) :
    0 < (ratNormFn p).2 ∧ (ratNormFn p).1.natAbs.Coprime (ratNormFn p).2 := by
  rcases p with ⟨n, k⟩
  dsimp only [ratNormFn]
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hgpos : 0 < Nat.gcd n.natAbs k := Nat.gcd_pos_of_pos_right _ hkpos
    have hgle : Nat.gcd n.natAbs k ≤ k := Nat.le_of_dvd hkpos (Nat.gcd_dvd_right _ _)
    refine ⟨Nat.div_pos hgle hgpos, ?_⟩
    have habs : (if decide (0 ≤ n) then ((n.natAbs / Nat.gcd n.natAbs k : ℕ) : ℤ)
        else -((n.natAbs / Nat.gcd n.natAbs k : ℕ) : ℤ)).natAbs =
        n.natAbs / Nat.gcd n.natAbs k := by
      split_ifs
      · exact Int.natAbs_natCast _
      · rw [Int.natAbs_neg, Int.natAbs_natCast]
    rw [habs]
    exact Nat.coprime_div_gcd_div_gcd hgpos

private lemma ratNormFn_val (p : ℤ × ℕ) :
    ((ratNormFn p).1 : ℚ) / ((ratNormFn p).2 : ℚ) = (p.1 : ℚ) / (p.2 : ℚ) := by
  rcases p with ⟨n, k⟩
  dsimp only [ratNormFn]
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    set g := Nat.gcd n.natAbs k
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hkpos
    have hgq : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hgpos)
    have hkm : (k / g) * g = k := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hnm : (n.natAbs / g) * g = n.natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    set z' : ℤ := if decide (0 ≤ n) then ((n.natAbs / g : ℕ) : ℤ)
      else -((n.natAbs / g : ℕ) : ℤ)
    have hnmZ : ((n.natAbs / g : ℕ) : ℤ) * (g : ℤ) = (n.natAbs : ℤ) := by
      rw [← Nat.cast_mul, hnm]
    have hzm : z' * (g : ℤ) = n := by
      dsimp only [z']
      by_cases hn : 0 ≤ n
      · simp only [hn, decide_true, ↓reduceIte, hnmZ]; omega
      · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte, neg_mul, hnmZ]; omega
    have hkq : ((k / g : ℕ) : ℚ) * (g : ℚ) = (k : ℚ) := by
      rw [← Nat.cast_mul, hkm]
    have hzq : (z' : ℚ) * (g : ℚ) = (n : ℚ) := by
      rw [← Int.cast_natCast g, ← Int.cast_mul, hzm]
    rw [← hzq, ← hkq, mul_div_mul_right _ _ hgq]

private lemma poly_rat_mk_raw : Poly (fun p : ℤ × ℕ => (p.1 : ℚ) / (p.2 : ℚ)) := by
  have hnorm : Poly ratNormFn := by
    have hp1 := Poly.fst (α := ℤ) (β := ℕ)
    have hp2 := Poly.snd (α := ℤ) (β := ℕ)
    have hg := hp1.int_natAbs.nat_gcd hp2
    have hm := hp1.int_natAbs.nat_div hg
    have helse := (Poly.int_pack hp1.int_nonneg hm).prod_mk (hp2.nat_div hg)
    exact Poly.ite_prop (hp2.nat_eq (Poly.const 0)) (Poly.const (0, 1)) helse
  have hsub : Poly (fun p : ℤ × ℕ =>
      (⟨ratNormFn p, ratNormFn_ok p⟩ : { q : ℤ × ℕ // 0 < q.2 ∧ q.1.natAbs.Coprime q.2 })) :=
    hnorm.subtype_mk ratNormFn_ok
  exact (Poly.ratPackRaw.comp hsub).congr ratNormFn_val

lemma Poly.rat_mk {α : Type} [PEnc α] {z : α → ℤ} {d : α → ℕ}
    (hz : Poly z) (hd : Poly d) :
    Poly (fun a => (z a : ℚ) / (d a : ℚ)) := by
  have h := Poly.comp poly_rat_mk_raw (Poly.prod_mk hz hd)
  exact h

lemma Poly.rat_ofInt {α : Type} [PEnc α] {f : α → ℤ} (hf : Poly f) :
    Poly (fun a => (f a : ℚ)) :=
  (Poly.rat_mk hf (Poly.const 1)).congr fun a => by simp

lemma Poly.rat_ofNat {α : Type} [PEnc α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => (f a : ℚ)) :=
  hf.int_ofNat.rat_ofInt.congr fun a => by simp

lemma Poly.rat_neg {α : Type} [PEnc α] {f : α → ℚ} (hf : Poly f) :
    Poly (fun a => -(f a)) :=
  (Poly.rat_mk hf.rat_num.int_neg hf.rat_den).congr fun a => by
    simp [neg_div, Rat.num_div_den]

lemma Poly.rat_add {α : Type} [PEnc α] {f g : α → ℚ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a + g a) := by
  refine (Poly.rat_mk
    ((hf.rat_num.int_mul hg.rat_den.int_ofNat).int_add
      (hg.rat_num.int_mul hf.rat_den.int_ofNat))
    (hf.rat_den.nat_mul hg.rat_den)).congr fun a => ?_
  have hd1 : ((f a).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f a).den_nz
  have hd2 : ((g a).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g a).den_nz
  conv_rhs => rw [← Rat.num_div_den (f a), ← Rat.num_div_den (g a)]
  push_cast
  rw [div_add_div _ _ hd1 hd2]; ring

lemma Poly.rat_sub {α : Type} [PEnc α] {f g : α → ℚ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a - g a) :=
  (hf.rat_add hg.rat_neg).congr fun a => (sub_eq_add_neg _ _).symm

lemma Poly.rat_mul {α : Type} [PEnc α] {f g : α → ℚ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a * g a) := by
  refine (Poly.rat_mk (hf.rat_num.int_mul hg.rat_num) (hf.rat_den.nat_mul hg.rat_den)).congr
    fun a => ?_
  conv_rhs => rw [← Rat.num_div_den (f a), ← Rat.num_div_den (g a)]
  push_cast
  rw [div_mul_div_comm]

lemma Poly.rat_div {α : Type} [PEnc α] {f g : α → ℚ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a / g a) := by
  have hnum0 := hf.rat_num.int_mul hg.rat_den.int_ofNat
  have hnum := hg.rat_num.int_nonneg.ite hnum0 hnum0.int_neg
  have hden := hf.rat_den.nat_mul hg.rat_num.int_natAbs
  refine (Poly.rat_mk hnum hden).congr fun a => ?_
  conv_rhs => rw [← Rat.num_div_den (f a), ← Rat.num_div_den (g a)]
  rw [div_div_div_eq]
  by_cases h : 0 ≤ (g a).num
  · have habs : ((g a).num.natAbs : ℤ) = (g a).num := Int.natAbs_of_nonneg h
    simp only [h, decide_true, ↓reduceIte]
    have habsq : ((g a).num.natAbs : ℚ) = ((g a).num : ℚ) := by
      rw [← Int.cast_natCast, habs]
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, habsq]
  · have habs : ((g a).num.natAbs : ℤ) = -(g a).num := by omega
    simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have habsq : ((g a).num.natAbs : ℚ) = -((g a).num : ℚ) := by
      rw [← Int.cast_natCast, habs, Int.cast_neg]
    rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, habsq, mul_neg, neg_div_neg_eq]

lemma Poly.rat_le {α : Type} [PEnc α] {f g : α → ℚ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => decide (f a ≤ g a)) := by
  refine ((hf.rat_num.int_mul hg.rat_den.int_ofNat).int_le
    (hg.rat_num.int_mul hf.rat_den.int_ofNat)).congr fun a => ?_
  simp only [decide_eq_decide]
  have hd1 : (0 : ℚ) < ((f a).den : ℚ) := Nat.cast_pos.mpr (f a).pos
  have hd2 : (0 : ℚ) < ((g a).den : ℚ) := Nat.cast_pos.mpr (g a).pos
  conv_rhs => rw [← Rat.num_div_den (f a), ← Rat.num_div_den (g a)]
  rw [div_le_div_iff₀ hd1 hd2]
  constructor <;> intro h <;> exact_mod_cast h

lemma Poly.rat_lt {α : Type} [PEnc α] {f g : α → ℚ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => decide (f a < g a)) :=
  (hg.rat_le hf).bool_not.congr fun a => by
    by_cases h : f a < g a
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]

lemma Poly.rat_eq {α : Type} [PEnc α] {f g : α → ℚ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => decide (f a = g a)) :=
  ((hf.rat_le hg).bool_and (hg.rat_le hf)).congr fun a => by
    by_cases h : f a = g a
    · simp [h]
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · simp [h, not_le.mpr hlt]
      · simp [h, not_le.mpr hgt]

lemma Poly.rat_beq {α : Type} [PEnc α] {f g : α → ℚ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a == g a) :=
  (hf.rat_eq hg).congr fun a => by by_cases h : f a = g a <;> simp [h]

lemma Poly.rat_ne {α : Type} [PEnc α] {f g : α → ℚ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => decide (f a ≠ g a)) :=
  (hf.rat_eq hg).bool_not.congr fun a => by by_cases h : f a = g a <;> simp [h]

lemma Poly.rat_min {α : Type} [PEnc α] {f g : α → ℚ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => min (f a) (g a)) :=
  (Poly.ite_prop (hf.rat_le hg) hf hg).congr fun a => (min_def _ _).symm

lemma Poly.rat_max {α : Type} [PEnc α] {f g : α → ℚ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => max (f a) (g a)) :=
  (Poly.ite_prop (hf.rat_le hg) hg hf).congr fun a => (max_def _ _).symm

private lemma rat_of_div_bound {z : ℤ} {d : ℕ} (hd : 0 < d) {q : ℚ}
    (hq : q = (z : ℚ) / (d : ℚ)) : q.num.natAbs ≤ z.natAbs ∧ q.den ≤ d := by
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hqdq : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcrossQ : (q.num : ℚ) * (d : ℚ) = (z : ℚ) * (q.den : ℚ) := by
    have := (Rat.num_div_den q).trans hq
    exact (div_eq_div_iff hqdq hdq).mp this
  have hcrossZ : q.num * (d : ℤ) = z * (q.den : ℤ) := by exact_mod_cast hcrossQ
  have hcrossN : q.num.natAbs * d = z.natAbs * q.den := by
    have := congrArg Int.natAbs hcrossZ
    simpa [Int.natAbs_mul] using this
  have hdvd : q.den ∣ d :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨z.natAbs, by rw [hcrossN, mul_comm]⟩
  have hden_le : q.den ≤ d := Nat.le_of_dvd hd hdvd
  refine ⟨?_, hden_le⟩
  have hmul : q.num.natAbs * q.den ≤ z.natAbs * q.den := by
    calc q.num.natAbs * q.den ≤ q.num.natAbs * d := Nat.mul_le_mul_left _ hden_le
      _ = z.natAbs * q.den := hcrossN
  exact Nat.le_of_mul_le_mul_right hmul q.pos

private lemma rat_sum_bound (ys : List ℚ) :
    ys.sum.num.natAbs ≤ 2 ^ listRatBitLen ys ∧ ys.sum.den ≤ 2 ^ listRatBitLen ys := by
  induction ys with
  | nil => simp [listRatBitLen]
  | cons q qs ih =>
    have hq1 : q.num.natAbs ≤ 2 ^ ratBitLen q :=
      (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by omega) (by simp [ratBitLen]))
    have hq2 : q.den ≤ 2 ^ ratBitLen q :=
      (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by omega) (by simp [ratBitLen]))
    have hsum_eq : q + qs.sum =
        ((q.num * (qs.sum.den : ℤ) + qs.sum.num * (q.den : ℤ) : ℤ) : ℚ) /
          ((q.den * qs.sum.den : ℕ) : ℚ) := by
      have hd1 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hd2 : (qs.sum.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr qs.sum.den_nz
      conv_lhs => rw [← Rat.num_div_den q, ← Rat.num_div_den qs.sum]
      push_cast; rw [div_add_div _ _ hd1 hd2]; ring
    obtain ⟨hn, hd⟩ := rat_of_div_bound (Nat.mul_pos q.pos qs.sum.pos) hsum_eq
    have hpow : 2 ^ listRatBitLen (q :: qs) =
        2 * (2 ^ ratBitLen q * 2 ^ listRatBitLen qs) := by
      simp only [listRatBitLen, List.map_cons, List.sum_cons, pow_add, pow_one]
      ring
    simp only [List.sum_cons, hpow]
    have hm1 : q.num.natAbs * qs.sum.den ≤ 2 ^ ratBitLen q * 2 ^ listRatBitLen qs :=
      Nat.mul_le_mul hq1 ih.2
    have hm2 : qs.sum.num.natAbs * q.den ≤ 2 ^ ratBitLen q * 2 ^ listRatBitLen qs := by
      rw [mul_comm (2 ^ ratBitLen q)]; exact Nat.mul_le_mul ih.1 hq2
    have hm3 : q.den * qs.sum.den ≤ 2 ^ ratBitLen q * 2 ^ listRatBitLen qs :=
      Nat.mul_le_mul hq2 ih.2
    have htri : (q.num * (qs.sum.den : ℤ) + qs.sum.num * (q.den : ℤ)).natAbs ≤
        q.num.natAbs * qs.sum.den + qs.sum.num.natAbs * q.den := by
      calc _ ≤ (q.num * (qs.sum.den : ℤ)).natAbs + (qs.sum.num * (q.den : ℤ)).natAbs :=
            Int.natAbs_add_le _ _
        _ = q.num.natAbs * qs.sum.den + qs.sum.num.natAbs * q.den := by simp [Int.natAbs_mul]
    exact ⟨by omega, by omega⟩

lemma Poly.rat_sum {α : Type} [PEnc α] {xs : α → List ℚ} (hxs : Poly xs) :
    Poly (fun a => (xs a).sum) := by
  have hraw : Poly (List.sum : List ℚ → ℚ) := by
    have hfl : ∀ (ys : List ℚ) (acc : ℚ), ys.foldl (· + ·) acc = acc + ys.sum := by
      intro ys; induction ys with
      | nil => simp
      | cons q qs ih => intro acc; simp [ih, add_assoc]
    have hstep : Poly (fun p : ℚ × ℚ => p.1 + p.2) := Poly.fst.rat_add Poly.snd
    refine (Poly.foldl_raw hstep (Poly.const 0) Poly.id
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 10) fun ys k _ => ?_).congr
      fun ys => by simp [hfl]
    dsimp only
    rw [hfl, zero_add]
    obtain ⟨hn, hd⟩ := rat_sum_bound (ys.take k)
    have hns : (ys.take k).sum.num.natAbs.size ≤ listRatBitLen (ys.take k) + 1 :=
      Nat.size_le.mpr (by rw [pow_succ']; have := Nat.two_pow_pos (listRatBitLen (ys.take k)); omega)
    have hds : (ys.take k).sum.den.size ≤ listRatBitLen (ys.take k) + 1 :=
      Nat.size_le.mpr (by rw [pow_succ']; have := Nat.two_pow_pos (listRatBitLen (ys.take k)); omega)
    have htk : listRatBitLen (ys.take k) ≤ listRatBitLen ys := by
      have hsplit : ys = ys.take k ++ ys.drop k := (List.take_append_drop k ys).symm
      unfold listRatBitLen
      conv_rhs => rw [hsplit, List.map_append, List.sum_append]
      omega
    have henc_q : (PEnc.enc (ys.take k).sum).length = 4 + ratBitLen (ys.take k).sum :=
      encodeRat_length _
    have henc_ys : listRatBitLen ys ≤ (PEnc.enc ys).length := by
      rw [enc_listRat_eq]
      have := encodeListRat_length ys
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    rw [henc_q, ratBitLen]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  exact hraw.comp hxs

end UL.Proof_clm_d_finite_lp.Race4
