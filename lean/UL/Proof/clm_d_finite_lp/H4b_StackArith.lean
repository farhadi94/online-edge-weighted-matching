import Mathlib
import UL.Stmt.clm_d_finite_lp
import UL.Proof.clm_d_finite_lp.H4_TM2Core

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace UL.Proof_clm_d_finite_lp

open Computability

/-! ## VM Stack Alphabet and Operations -/

/-- Stacks of the MiniVM multi-stack machine. -/
inductive VMStk where
  | sIn | sOut | sOutRev | sMem | sMemT | sIdx
  | sA | sB | sC | sD | sE | sF | sQ | sRem | sARev | sFlag | sSignA | sSignB
  deriving DecidableEq, Fintype

/-- Stacks preserved by all arithmetic operations (not scratch/operand stacks). -/
def isMainStk : VMStk → Bool
  | .sIn | .sOut | .sOutRev | .sMem | .sMemT | .sIdx => true
  | _ => false

/-- Binary integer operations for the MiniVM. -/
inductive BinOp where
  | add | sub | mul | natDiv | natMod | lt | eq
  deriving DecidableEq

/-- Exact mathematical semantics of `BinOp`. -/
def BinOp.eval : BinOp → ℤ → ℤ → ℤ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .natDiv, x, y => ((x.natAbs / y.natAbs : ℕ) : ℤ)
  | .natMod, x, y => ((x.natAbs % y.natAbs : ℕ) : ℤ)
  | .lt, x, y => if x < y then 1 else 0
  | .eq, x, y => if x = y then 1 else 0

/-- All arithmetic scratch/output stacks are empty. -/
def scratchEmpty (s : Stk VMStk) : Prop :=
  s .sC = [] ∧ s .sD = [] ∧ s .sE = [] ∧ s .sF = [] ∧
  s .sQ = [] ∧ s .sRem = [] ∧ s .sARev = [] ∧ s .sFlag = [] ∧
  s .sSignA = [] ∧ s .sSignB = []

/-! ## Stack Update and `ExecIn` Combinators -/

section Helpers

variable {K : Type} [Fintype K] [DecidableEq K]

@[simp] lemma upd_same (s : Stk K) (k : K) (l₁ l₂ : List Γ') :
    upd (upd s k l₁) k l₂ = upd s k l₂ := by
  funext j; by_cases h : j = k <;> simp [h]

@[simp] lemma upd_self_eq (s : Stk K) (k : K) :
    upd s k (s k) = s :=
  Function.update_eq_self k s

lemma upd_of_eq {s : Stk K} {k : K} {l : List Γ'} (h : s k = l) :
    upd s k l = s :=
  h ▸ upd_self_eq s k

lemma upd_comm (s : Stk K) {k₁ k₂ : K} (h : k₁ ≠ k₂) (l₁ l₂ : List Γ') :
    upd (upd s k₁ l₁) k₂ l₂ = upd (upd s k₂ l₂) k₁ l₁ :=
  Function.update_comm h l₁ l₂ s

lemma ExecIn.nop (s : Stk K) : ExecIn .nop s s 1 :=
  ⟨1, le_rfl, Exec.nop s⟩

lemma ExecIn.push (k : K) (a : Γ') (s : Stk K) : ExecIn (.push k a) s (upd s k (a :: s k)) 1 :=
  ⟨1, le_rfl, Exec.push k a s⟩

lemma ExecIn.pop (k : K) (s : Stk K) : ExecIn (.pop k) s (upd s k (s k).tail) 1 :=
  ⟨1, le_rfl, Exec.pop k s⟩

lemma ExecIn.caseTop_nil {k : K} {e : Cmd K} {f : Γ' → Cmd K} {s s' : Stk K} {m : ℕ}
    (hk : s k = []) (he : ExecIn e s s' m) :
    ExecIn (.caseTop k e f) s s' (m + 1) :=
  let ⟨t, ht, hex⟩ := he
  ⟨1 + t, by omega, Exec.caseTop_nil hk hex⟩

lemma ExecIn.caseTop_cons {k : K} {e : Cmd K} {f : Γ' → Cmd K} {a : Γ'} {rest : List Γ'}
    {s s' : Stk K} {m : ℕ} (hk : s k = a :: rest) (hf : ExecIn (f a) s s' m) :
    ExecIn (.caseTop k e f) s s' (m + 1) :=
  let ⟨t, ht, hex⟩ := hf
  ⟨1 + t, by omega, Exec.caseTop_cons hk hex⟩

lemma ExecIn.whileTop_false {k : K} {cond : Option Γ' → Bool} {body : Cmd K} {s : Stk K}
    (hcond : cond (s k).head? = false) :
    ExecIn (.whileTop k cond body) s s 1 :=
  ⟨1, le_rfl, Exec.whileTop_false hcond⟩

lemma ExecIn.whileTop_true {k : K} {cond : Option Γ' → Bool} {body : Cmd K}
    {s₁ s₂ s₃ : Stk K} {m₁ m₂ : ℕ} (hcond : cond (s₁ k).head? = true)
    (hbody : ExecIn body s₁ s₂ m₁) (hrest : ExecIn (.whileTop k cond body) s₂ s₃ m₂) :
    ExecIn (.whileTop k cond body) s₁ s₃ (m₁ + m₂ + 1) :=
  let ⟨t₁, ht₁, hb⟩ := hbody
  let ⟨t₂, ht₂, hr⟩ := hrest
  ⟨1 + t₁ + t₂, by omega, Exec.whileTop_true hcond hb hr⟩

lemma ExecIn.while_ind {k : K} {cond : Option Γ' → Bool} {body : Cmd K}
    (I : ℕ → Stk K → Prop) (T : ℕ → ℕ) (P : Stk K → Prop)
    (hstep : ∀ n s, I n s →
      (cond (s k).head? = false ∧ P s ∧ 1 ≤ T n) ∨
      (∃ n' < n, cond (s k).head? = true ∧
        ∃ s' m, ExecIn body s s' m ∧ I n' s' ∧ 1 + m + T n' ≤ T n)) :
    ∀ n s, I n s → ∃ s', ExecIn (.whileTop k cond body) s s' (T n) ∧ P s' := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs
    rcases hstep n s hs with ⟨hc, hp, hT⟩ | ⟨n', hlt, hc, s', m, hb, hs', hT⟩
    · exact ⟨s, (ExecIn.whileTop_false hc).weaken hT, hp⟩
    · obtain ⟨s'', hr, hp⟩ := ih n' hlt s' hs'
      exact ⟨s'', (ExecIn.whileTop_true hc hb hr).weaken (by omega), hp⟩

end Helpers

/-! ## 1. Bit-List Helpers -/

/-- Value of an LSB-first bit list (allowing trailing `false`s). -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

private def boolNat (b : Bool) : ℕ := if b then 1 else 0

lemma bitsToNat_nil : bitsToNat [] = 0 := rfl

lemma bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = (if b then 1 else 0) + 2 * bitsToNat bs := rfl

lemma bitsToNat_append (xs ys : List Bool) :
    bitsToNat (xs ++ ys) = bitsToNat xs + 2 ^ xs.length * bitsToNat ys := by
  induction xs with
  | nil => simp [bitsToNat]
  | cons b xs ih =>
    simp only [List.cons_append, bitsToNat, List.length_cons, pow_succ', ih]
    ring

lemma bitsToNat_lt_two_pow (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [bitsToNat, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

lemma bitsToNat_eq_zero_iff (bs : List Bool) : bitsToNat bs = 0 ↔ ∀ b ∈ bs, b = false := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    cases b <;> simp [bitsToNat, ih]

lemma encodeNat_zero : Computability.encodeNat 0 = [] := by
  simp [Computability.encodeNat, Computability.encodeNum]

private lemma encodeNat_posNum (p : PosNum) :
    Computability.encodeNat (p : ℕ) = Computability.encodePosNum p := by
  unfold Computability.encodeNat
  have h : ((p : ℕ) : Num) = Num.pos p := by
    have hp : (p : ℕ) = ((Num.pos p : Num) : ℕ) := rfl
    rw [hp, Num.of_to_nat]
  rw [h, Computability.encodeNum]

lemma encodeNat_bit0 {n : ℕ} (hn : 0 < n) :
    Computability.encodeNat (2 * n) = false :: Computability.encodeNat n := by
  cases h : (n : Num) with
  | zero =>
    have := Num.to_of_nat n
    rw [h] at this
    simp at this
    omega
  | pos p =>
    have hp : (p : ℕ) = n := by
      have := Num.to_of_nat n
      rw [h] at this
      simpa using this
    rw [← hp, encodeNat_posNum p]
    have h2 : 2 * (p : ℕ) = ((PosNum.bit0 p : PosNum) : ℕ) := by
      simp [PosNum.cast_bit0, two_mul]
    rw [h2, encodeNat_posNum, Computability.encodePosNum]

lemma encodeNat_bit1 (n : ℕ) :
    Computability.encodeNat (2 * n + 1) = true :: Computability.encodeNat n := by
  cases h : (n : Num) with
  | zero =>
    have hn : n = 0 := by
      have := Num.to_of_nat n
      rw [h] at this
      simpa using this.symm
    subst hn
    simp [encodeNat_zero]
    have h1 := encodeNat_posNum PosNum.one
    simpa [Computability.encodePosNum] using h1
  | pos p =>
    have hp : (p : ℕ) = n := by
      have := Num.to_of_nat n
      rw [h] at this
      simpa using this
    rw [← hp, encodeNat_posNum p]
    have h2 : 2 * (p : ℕ) + 1 = ((PosNum.bit1 p : PosNum) : ℕ) := by
      simp [PosNum.cast_bit1, two_mul]
    rw [h2, encodeNat_posNum, Computability.encodePosNum]

lemma encodeNat_one : Computability.encodeNat 1 = [true] := by
  have h := encodeNat_posNum PosNum.one
  simpa [Computability.encodePosNum] using h

lemma encodeNat_eq_nil_iff {n : ℕ} : Computability.encodeNat n = [] ↔ n = 0 := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · cases hm : n % 2 with
      | zero =>
        have hd : 0 < n / 2 := by omega
        have heq : n = 2 * (n / 2) := by omega
        rw [heq, encodeNat_bit0 hd] at h
        cases h
      | succ r =>
        have heq : n = 2 * (n / 2) + 1 := by omega
        rw [heq, encodeNat_bit1] at h
        cases h
  · rintro rfl; exact encodeNat_zero

lemma bitsToNat_encodeNat (n : ℕ) : bitsToNat (Computability.encodeNat n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [encodeNat_zero, bitsToNat]
    · by_cases hpar : n % 2 = 0
      · have hd : 0 < n / 2 := by omega
        have heq : n = 2 * (n / 2) := by omega
        conv_lhs => rw [heq, encodeNat_bit0 hd]
        simp [bitsToNat, ih (n / 2) (by omega), ← heq]
      · have heq : n = 2 * (n / 2) + 1 := by omega
        conv_lhs => rw [heq, encodeNat_bit1]
        simp [bitsToNat, ih (n / 2) (by omega)]
        omega

private lemma nat_size_eq_of_bounds {n m : ℕ} (h1 : m = 0 ∨ 2 ^ (m - 1) ≤ n) (h2 : n < 2 ^ m) :
    n.size = m := by
  have hle : n.size ≤ m := Nat.size_le.mpr h2
  rcases h1 with rfl | hlo
  · omega
  · have hgt : m - 1 < n.size := by
      by_contra h
      have : n < 2 ^ (m - 1) := Nat.size_le.mp (by omega)
      omega
    omega

private lemma nat_size_bit0 {k : ℕ} (hk : 0 < k) : (2 * k).size = k.size + 1 := by
  apply nat_size_eq_of_bounds
  · right
    simp only [Nat.add_sub_cancel]
    have hpos : 0 < k.size := Nat.size_pos.mpr hk
    have hlo : 2 ^ (k.size - 1) ≤ k := by
      by_contra h
      have := Nat.size_le.mpr (by omega : k < 2 ^ (k.size - 1))
      omega
    have hpow : 2 ^ k.size = 2 * 2 ^ (k.size - 1) := by
      conv_lhs => rw [show k.size = (k.size - 1) + 1 by omega, pow_succ']
    omega
  · have hhi : k < 2 ^ k.size := Nat.lt_size_self k
    rw [pow_succ']
    omega

private lemma nat_size_bit1 (k : ℕ) : (2 * k + 1).size = k.size + 1 := by
  apply nat_size_eq_of_bounds
  · right
    simp only [Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hpos : 0 < k.size := Nat.size_pos.mpr hk
      have hlo : 2 ^ (k.size - 1) ≤ k := by
        by_contra h
        have := Nat.size_le.mpr (by omega : k < 2 ^ (k.size - 1))
        omega
      have hpow : 2 ^ k.size = 2 * 2 ^ (k.size - 1) := by
        conv_lhs => rw [show k.size = (k.size - 1) + 1 by omega, pow_succ']
      omega
  · have hhi : k < 2 ^ k.size := Nat.lt_size_self k
    rw [pow_succ']
    omega

private lemma nat_size_mono {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size :=
  Nat.size_le.mpr (lt_of_le_of_lt h (Nat.lt_size_self b))

private lemma nat_size_succ_le (n : ℕ) : (n + 1).size ≤ n.size + 1 :=
  Nat.size_le.mpr (by have := Nat.lt_size_self n; rw [pow_succ']; omega)

private lemma nat_size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size :=
  Nat.size_le.mpr (by
    rw [pow_add]
    exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b))

lemma encodeNat_length (n : ℕ) : (Computability.encodeNat n).length = n.size := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [encodeNat_zero]
    · by_cases hpar : n % 2 = 0
      · have hd : 0 < n / 2 := by omega
        have heq : n = 2 * (n / 2) := by omega
        conv_lhs => rw [heq, encodeNat_bit0 hd]
        conv_rhs => rw [heq, nat_size_bit0 hd]
        simp [ih (n / 2) (by omega)]
      · have heq : n = 2 * (n / 2) + 1 := by omega
        conv_lhs => rw [heq, encodeNat_bit1]
        conv_rhs => rw [heq, nat_size_bit1]
        simp [ih (n / 2) (by omega)]

private lemma dropWhile_append_of_ne_nil {α : Type*} (p : α → Bool) {l₁ : List α} (l₂ : List α)
    (hne : l₁.dropWhile p ≠ []) :
    (l₁ ++ l₂).dropWhile p = l₁.dropWhile p ++ l₂ := by
  induction l₁ with
  | nil => simp at hne
  | cons a as ih =>
    cases hp : p a with
    | false => simp [List.dropWhile, hp]
    | true =>
      simp only [List.cons_append, List.dropWhile, hp] at hne ⊢
      exact ih hne

lemma encodeNat_bitsToNat (bs : List Bool) :
    Computability.encodeNat (bitsToNat bs) = (bs.reverse.dropWhile (· == false)).reverse := by
  induction bs with
  | nil => simp [bitsToNat, encodeNat_zero]
  | cons b bs ih =>
    rw [List.reverse_cons]
    rcases Nat.eq_zero_or_pos (bitsToNat bs) with h0 | hpos
    · have hall : ∀ x ∈ bs.reverse, x = false := by
        intro x hx
        exact (bitsToNat_eq_zero_iff bs).mp h0 x (List.mem_reverse.mp hx)
      have hdw : ∀ (l₁ l₂ : List Bool), (∀ x ∈ l₁, x = false) →
          (l₁ ++ l₂).dropWhile (· == false) = l₂.dropWhile (· == false) := by
        intro l₁ l₂ h
        induction l₁ with
        | nil => rfl
        | cons x xs ihx =>
          have hx : x = false := h x List.mem_cons_self
          subst hx
          simpa [List.dropWhile] using ihx (fun y hy => h y (List.mem_cons_of_mem _ hy))
      rw [hdw _ _ hall]
      cases b <;> simp [bitsToNat, h0, encodeNat_zero, encodeNat_one]
    · have hne : bs.reverse.dropWhile (· == false) ≠ [] := by
        intro hemp
        rw [hemp, List.reverse_nil] at ih
        have := encodeNat_eq_nil_iff.mp ih
        omega
      rw [dropWhile_append_of_ne_nil _ _ hne, List.reverse_append, List.reverse_singleton,
        List.singleton_append, ← ih]
      cases b
      · simpa [bitsToNat] using encodeNat_bit0 hpos
      · simpa [bitsToNat, Nat.add_comm] using encodeNat_bit1 (bitsToNat bs)

lemma encodeNatΓ'_zero : ClmDFiniteLP.encodeNatΓ' 0 = [] := by
  simp [ClmDFiniteLP.encodeNatΓ', encodeNat_zero]

lemma encodeNatΓ'_length (n : ℕ) : (ClmDFiniteLP.encodeNatΓ' n).length = n.size := by
  simp [ClmDFiniteLP.encodeNatΓ', encodeNat_length]

lemma encodeNatΓ'_eq_nil_iff {n : ℕ} : ClmDFiniteLP.encodeNatΓ' n = [] ↔ n = 0 := by
  simp [ClmDFiniteLP.encodeNatΓ', encodeNat_eq_nil_iff]

lemma encodeInt_length (z : ℤ) : (ClmDFiniteLP.encodeInt z).length = z.natAbs.size + 1 := by
  simp [ClmDFiniteLP.encodeInt, encodeNatΓ'_length]

lemma encodeInt_zero : ClmDFiniteLP.encodeInt 0 = [Computability.Γ'.bit true] := by
  simp [ClmDFiniteLP.encodeInt, encodeNatΓ'_zero]

lemma encodeInt_all_bits (z : ℤ) :
    ∃ bs : List Bool, ClmDFiniteLP.encodeInt z = bs.map Computability.Γ'.bit :=
  ⟨decide (0 ≤ z) :: Computability.encodeNat z.natAbs, rfl⟩

/-! ## 2. Generic Multi-Stack Commands -/

/-- Sequence a list of commands. -/
def seqList : List (Cmd VMStk) → Cmd VMStk
  | [] => .nop
  | c :: cs => .seq c (seqList cs)

@[simp] lemma seqList_nil : seqList [] = .nop := rfl

@[simp] lemma seqList_cons (c : Cmd VMStk) (cs : List (Cmd VMStk)) :
    seqList (c :: cs) = .seq c (seqList cs) := rfl

/-- Move one symbol from `src` to `dst`, or do nothing if `src` is empty. -/
def moveOne (src dst : VMStk) : Cmd VMStk :=
  .caseTop src .nop (fun a => .seq (.pop src) (.push dst a))

lemma moveOne_nil (src dst : VMStk) (s : Stk VMStk) (h : s src = []) :
    ExecIn (moveOne src dst) s s 2 :=
  ExecIn.caseTop_nil h (ExecIn.nop s)

lemma moveOne_cons {src dst : VMStk} (hne : src ≠ dst) (s : Stk VMStk) (a : Γ') (rest : List Γ')
    (h : s src = a :: rest) :
    ExecIn (moveOne src dst) s (upd (upd s src rest) dst (a :: s dst)) 3 := by
  have h1 := ExecIn.pop src s
  have h2 := ExecIn.push dst a (upd s src (s src).tail)
  refine (ExecIn.caseTop_cons h (h1.seq h2)).eq_out ?_
  simp [h, upd_ne _ hne.symm]

/-- Pop one symbol from `src` and push copies onto both `d1` and `d2`, or `nop` if empty. -/
def copyOne (src d1 d2 : VMStk) : Cmd VMStk :=
  .caseTop src .nop (fun a => .seq (.pop src) (.seq (.push d1 a) (.push d2 a)))

lemma copyOne_cons {src d1 d2 : VMStk} (h1 : src ≠ d1) (h2 : src ≠ d2) (h12 : d1 ≠ d2)
    (s : Stk VMStk) (a : Γ') (rest : List Γ') (hs : s src = a :: rest) :
    ExecIn (copyOne src d1 d2) s
      (upd (upd (upd s src rest) d1 (a :: s d1)) d2 (a :: s d2)) 4 := by
  have ha := ExecIn.pop src s
  have hb := ExecIn.push d1 a (upd s src (s src).tail)
  have hc := ExecIn.push d2 a (upd (upd s src (s src).tail) d1 (a :: upd s src (s src).tail d1))
  refine (ExecIn.caseTop_cons hs (ha.seq (hb.seq hc))).eq_out ?_
  simp [hs, upd_ne _ h1.symm, upd_ne _ h2.symm, upd_ne _ h12.symm]

/-- Empty stack `k`. -/
def drain (k : VMStk) : Cmd VMStk :=
  .whileTop k Option.isSome (.pop k)

lemma drain_spec (k : VMStk) (s : Stk VMStk) :
    ExecIn (drain k) s (upd s k []) (2 * (s k).length + 1) := by
  suffices ∀ (l : List Γ') (s : Stk VMStk), s k = l →
      ExecIn (drain k) s (upd s k []) (2 * l.length + 1) from this (s k) s rfl
  intro l
  induction l with
  | nil =>
    intro s hs
    exact (ExecIn.whileTop_false (by simp [hs])).eq_out (by simp [upd_of_eq, hs])
  | cons a rest ih =>
    intro s hs
    have hpop := ExecIn.pop k s
    have hrec := ih (upd s k (s k).tail) (by simp [hs])
    refine ((ExecIn.whileTop_true (by simp [hs]) hpop hrec).eq_out (by simp)).weaken ?_
    simp; omega

/-- Reverse-move `src` onto the top of `dst`. -/
def revMove (src dst : VMStk) : Cmd VMStk :=
  .whileTop src Option.isSome (moveOne src dst)

lemma revMove_spec {src dst : VMStk} (hne : src ≠ dst) (s : Stk VMStk) :
    ExecIn (revMove src dst) s (upd (upd s src []) dst ((s src).reverse ++ s dst))
      (4 * (s src).length + 1) := by
  suffices ∀ (l : List Γ') (s : Stk VMStk), s src = l →
      ExecIn (revMove src dst) s (upd (upd s src []) dst (l.reverse ++ s dst)) (4 * l.length + 1)
    from this (s src) s rfl
  intro l
  induction l with
  | nil =>
    intro s hs
    exact (ExecIn.whileTop_false (by simp [hs])).eq_out (by simp [upd_of_eq, hs])
  | cons a rest ih =>
    intro s hs
    have hm := moveOne_cons hne s a rest hs
    let s₁ := upd (upd s src rest) dst (a :: s dst)
    have hrec := ih s₁ (by simp [s₁, hne])
    refine ((ExecIn.whileTop_true (by simp [hs]) hm hrec).eq_out ?_).weaken ?_
    · funext k
      by_cases hkd : k = dst
      · subst hkd; simp [s₁]
      · by_cases hks : k = src
        · subst hks; simp [s₁, hne]
        · simp [s₁, hkd, hks]
    · simp; omega

/-- Reverse-copy `src` onto both `d1` and `d2`, emptying `src`. -/
def revCopy (src d1 d2 : VMStk) : Cmd VMStk :=
  .whileTop src Option.isSome (copyOne src d1 d2)

lemma revCopy_spec {src d1 d2 : VMStk} (h1 : src ≠ d1) (h2 : src ≠ d2) (h12 : d1 ≠ d2)
    (s : Stk VMStk) :
    ExecIn (revCopy src d1 d2) s
      (upd (upd (upd s src []) d1 ((s src).reverse ++ s d1)) d2 ((s src).reverse ++ s d2))
      (5 * (s src).length + 1) := by
  suffices ∀ (l : List Γ') (s : Stk VMStk), s src = l →
      ExecIn (revCopy src d1 d2) s
        (upd (upd (upd s src []) d1 (l.reverse ++ s d1)) d2 (l.reverse ++ s d2))
        (5 * l.length + 1) from this (s src) s rfl
  intro l
  induction l with
  | nil =>
    intro s hs
    exact (ExecIn.whileTop_false (by simp [hs])).eq_out (by simp [upd_of_eq, hs])
  | cons a rest ih =>
    intro s hs
    have hc := copyOne_cons h1 h2 h12 s a rest hs
    let s₁ := upd (upd (upd s src rest) d1 (a :: s d1)) d2 (a :: s d2)
    have hrec := ih s₁ (by simp [s₁, h1, h2])
    refine ((ExecIn.whileTop_true (by simp [hs]) hc hrec).eq_out ?_).weaken ?_
    · funext k
      by_cases hk2 : k = d2
      · subst hk2; simp [s₁]
      · by_cases hk1 : k = d1
        · subst hk1; simp [s₁, h12]
        · by_cases hks : k = src
          · subst hks; simp [s₁, h1, h2]
          · simp [s₁, hk2, hk1, hks]
    · simp; omega

/-- Order-preserving move from `src` onto `dst` using an empty scratch stack `tmp`. -/
def moveStk (src dst tmp : VMStk) : Cmd VMStk :=
  .seq (revMove src tmp) (revMove tmp dst)

lemma moveStk_spec {src dst tmp : VMStk} (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (s : Stk VMStk) (htmp : s tmp = []) :
    ExecIn (moveStk src dst tmp) s (upd (upd s src []) dst (s src ++ s dst))
      (8 * (s src).length + 2) := by
  have h1 := revMove_spec hst s
  have h2 := revMove_spec hdt.symm (upd (upd s src []) tmp ((s src).reverse ++ s tmp))
  refine ((h1.seq h2).eq_out ?_).weaken ?_
  · funext k
    by_cases hkd : k = dst
    · subst hkd; simp [htmp, hsd.symm, hdt]
    · by_cases hks : k = src
      · subst hks; simp [hsd, hst]
      · by_cases hkt : k = tmp
        · subst hkt; simp [htmp, hst.symm, hdt.symm]
        · simp [hkd, hks, hkt]
  · simp [htmp]; omega

/-- Order-preserving copy from `src` onto `dst` using an empty scratch stack `tmp`. -/
def copyStk (src dst tmp : VMStk) : Cmd VMStk :=
  .seq (revMove src tmp) (revCopy tmp src dst)

lemma copyStk_spec {src dst tmp : VMStk} (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (s : Stk VMStk) (htmp : s tmp = []) :
    ExecIn (copyStk src dst tmp) s (upd s dst (s src ++ s dst)) (9 * (s src).length + 2) := by
  have h1 := revMove_spec hst s
  have h2 := revCopy_spec hst.symm hdt.symm hsd (upd (upd s src []) tmp ((s src).reverse ++ s tmp))
  refine ((h1.seq h2).eq_out ?_).weaken ?_
  · funext k
    by_cases hkd : k = dst
    · subst hkd; simp [htmp, hsd.symm, hdt]
    · by_cases hks : k = src
      · subst hks; simp [htmp, hsd, hst]
      · by_cases hkt : k = tmp
        · subst hkt; simp [htmp, hst.symm, hdt.symm]
        · simp [hkd, hks, hkt]
  · simp [htmp]; omega

/-- Push a fixed list `l` onto stack `k` so `l.head` ends up on top. -/
def pushList (k : VMStk) : List Γ' → Cmd VMStk
  | [] => .nop
  | a :: as => .seq (pushList k as) (.push k a)

lemma pushList_spec (k : VMStk) (l : List Γ') (s : Stk VMStk) :
    ExecIn (pushList k l) s (upd s k (l ++ s k)) (l.length + 1) := by
  induction l with
  | nil => exact (ExecIn.nop s).eq_out (by simp)
  | cons a as ih =>
    have hp := ExecIn.push k a (upd s k (as ++ s k))
    refine ((ih.seq hp).eq_out (by simp)).weaken ?_
    simp

/-- Reverse-move symbols from `src` to `dst` up to and including the first `.comma`. -/
def moveUntilComma (src dst : VMStk) : Cmd VMStk :=
  .seq (.whileTop src (fun o => match o with | some a => a != .comma | none => false)
      (moveOne src dst))
    (.seq (.pop src) (.push dst .comma))

lemma moveUntilComma_spec {src dst : VMStk} (hne : src ≠ dst) (s : Stk VMStk)
    (pre rest : List Γ') (hpre : .comma ∉ pre) (hs : s src = pre ++ [.comma] ++ rest) :
    ExecIn (moveUntilComma src dst) s (upd (upd s src rest) dst (.comma :: pre.reverse ++ s dst))
      (4 * pre.length + 3) := by
  have hloop : ∀ (l : List Γ') (s : Stk VMStk), .comma ∉ l → s src = l ++ [.comma] ++ rest →
      ExecIn (.whileTop src (fun o => match o with | some a => a != .comma | none => false)
          (moveOne src dst))
        s (upd (upd s src (.comma :: rest)) dst (l.reverse ++ s dst)) (4 * l.length + 1) := by
    intro l
    induction l with
    | nil =>
      intro s _ hs'
      simp only [List.nil_append, List.singleton_append] at hs'
      exact (ExecIn.whileTop_false (by simp [hs'])).eq_out (by simp [upd_of_eq, hs'])
    | cons a as ih =>
      intro s ha hs'
      have hac : a ≠ .comma := fun h => ha (h ▸ List.mem_cons_self)
      have has : .comma ∉ as := fun h => ha (List.mem_cons_of_mem _ h)
      simp only [List.cons_append] at hs'
      have hm := moveOne_cons hne s a (as ++ [.comma] ++ rest) (by simpa [List.append_assoc] using hs')
      let s₁ := upd (upd s src (as ++ [.comma] ++ rest)) dst (a :: s dst)
      have hrec := ih s₁ has (by simp [s₁, hne])
      refine ((ExecIn.whileTop_true (by simp [hs', hac]) hm hrec).eq_out ?_).weaken ?_
      · funext k
        by_cases hkd : k = dst
        · subst hkd; simp [s₁]
        · by_cases hks : k = src
          · subst hks; simp [s₁, hne]
          · simp [s₁, hkd, hks]
      · simp; omega
  have h1 := hloop pre s hpre hs
  let s₁ := upd (upd s src (.comma :: rest)) dst (pre.reverse ++ s dst)
  have h2 := ExecIn.pop src s₁
  have h3 := ExecIn.push dst .comma (upd s₁ src (s₁ src).tail)
  refine ((h1.seq (h2.seq h3)).eq_out ?_).weaken (by omega)
  funext k
  by_cases hkd : k = dst
  · subst hkd; simp [s₁, hne.symm]
  · by_cases hks : k = src
    · subst hks; simp [s₁, hne]
    · simp [s₁, hkd, hks]

/-- Pop and discard symbols from `src` up to and including the first `.comma`. -/
def dropUntilComma (src : VMStk) : Cmd VMStk :=
  .seq (.whileTop src (fun o => match o with | some a => a != .comma | none => false) (.pop src))
    (.pop src)

lemma dropUntilComma_spec (src : VMStk) (s : Stk VMStk)
    (pre rest : List Γ') (hpre : .comma ∉ pre) (hs : s src = pre ++ [.comma] ++ rest) :
    ExecIn (dropUntilComma src) s (upd s src rest) (2 * pre.length + 2) := by
  have hloop : ∀ (l : List Γ') (s : Stk VMStk), .comma ∉ l → s src = l ++ [.comma] ++ rest →
      ExecIn (.whileTop src (fun o => match o with | some a => a != .comma | none => false)
          (.pop src))
        s (upd s src (.comma :: rest)) (2 * l.length + 1) := by
    intro l
    induction l with
    | nil =>
      intro s _ hs'
      simp only [List.nil_append, List.singleton_append] at hs'
      exact (ExecIn.whileTop_false (by simp [hs'])).eq_out (by simp [upd_of_eq, hs'])
    | cons a as ih =>
      intro s ha hs'
      have hac : a ≠ .comma := fun h => ha (h ▸ List.mem_cons_self)
      have has : .comma ∉ as := fun h => ha (List.mem_cons_of_mem _ h)
      simp only [List.cons_append] at hs'
      have hp := ExecIn.pop src s
      have hrec := ih (upd s src (s src).tail) has (by simp [hs', List.append_assoc])
      refine ((ExecIn.whileTop_true (by simp [hs', hac]) hp hrec).eq_out (by simp)).weaken ?_
      simp; omega
  have h1 := hloop pre s hpre hs
  have h2 := ExecIn.pop src (upd s src (.comma :: rest))
  refine (h1.seq h2).eq_out ?_
  simp

/-- Reverse-copy a leading prefix of `.bit` symbols from `src` onto `d1` and `d2`. -/
def copyBits (src d1 d2 : VMStk) : Cmd VMStk :=
  .whileTop src (fun o => match o with | some (.bit _) => true | _ => false) (copyOne src d1 d2)

lemma copyBits_spec {src d1 d2 : VMStk} (h1 : src ≠ d1) (h2 : src ≠ d2) (h12 : d1 ≠ d2)
    (s : Stk VMStk) (bs : List Bool) (rest : List Γ')
    (hrest : ∀ b, rest.head? ≠ some (.bit b)) (hs : s src = bs.map .bit ++ rest) :
    ExecIn (copyBits src d1 d2) s
      (upd (upd (upd s src rest) d1 ((bs.map .bit).reverse ++ s d1))
        d2 ((bs.map .bit).reverse ++ s d2))
      (5 * bs.length + 1) := by
  induction bs generalizing s with
  | nil =>
    simp only [List.map_nil, List.nil_append] at hs
    have hcond : (match (s src).head? with | some (.bit _) => true | _ => false) = false := by
      rw [hs]
      cases hh : rest.head? with
      | none => rfl
      | some a =>
        cases a with
        | bit b => exact absurd hh (hrest b)
        | _ => rfl
    exact (ExecIn.whileTop_false hcond).eq_out (by simp [upd_of_eq, hs])
  | cons b bs ih =>
    simp only [List.map_cons, List.cons_append] at hs
    have hc := copyOne_cons h1 h2 h12 s (.bit b) (bs.map .bit ++ rest) hs
    let s₁ := upd (upd (upd s src (bs.map .bit ++ rest)) d1 (.bit b :: s d1)) d2 (.bit b :: s d2)
    have hrec := ih s₁ (by simp [s₁, h1, h2])
    refine ((ExecIn.whileTop_true (by simp [hs]) hc hrec).eq_out ?_).weaken ?_
    · funext k
      by_cases hk2 : k = d2
      · subst hk2; simp [s₁]
      · by_cases hk1 : k = d1
        · subst hk1; simp [s₁, h12]
        · by_cases hks : k = src
          · subst hks; simp [s₁, h1, h2]
          · simp [s₁, hk2, hk1, hks]
    · simp; omega

/-! ## 3. Normalization (`normNat`) and Decrement (`decNat`) -/

private def stripZeroesRev (tmp k : VMStk) : Cmd VMStk :=
  .seq (.whileTop tmp (fun o => o == some (.bit false)) (.pop tmp)) (revMove tmp k)

private lemma stripZeroesRev_spec {tmp k : VMStk} (hne : tmp ≠ k) (s : Stk VMStk)
    (bs : List Bool) (ht : s tmp = bs.reverse.map .bit) (hk : s k = []) :
    ExecIn (stripZeroesRev tmp k) s
      (upd (upd s tmp []) k (ClmDFiniteLP.encodeNatΓ' (bitsToNat bs)))
      (6 * bs.length + 2) := by
  have hdrop : ∀ (l : List Bool) (s : Stk VMStk), s tmp = l.map .bit →
      ExecIn (.whileTop tmp (fun o => o == some (.bit false)) (.pop tmp))
        s (upd s tmp ((l.dropWhile (· == false)).map .bit)) (2 * l.length + 1) := by
    intro l
    induction l with
    | nil =>
      intro s hs
      exact (ExecIn.whileTop_false (by simp [hs])).eq_out (by simp [upd_of_eq, hs])
    | cons b bs' ih =>
      intro s hs
      cases b with
      | true =>
        exact ((ExecIn.whileTop_false (by simp [hs])).eq_out (by simp [upd_of_eq, hs])).weaken (by simp)
      | false =>
        have hp := ExecIn.pop tmp s
        have hrec := ih (upd s tmp (s tmp).tail) (by simp [hs])
        refine ((ExecIn.whileTop_true (by simp [hs]) hp hrec).eq_out (by simp)).weaken ?_
        simp; omega
  have h1 := hdrop bs.reverse s ht
  let d := bs.reverse.dropWhile (· == false)
  have hd_len : d.length ≤ bs.length := by
    have := List.length_dropWhile_le (· == false) bs.reverse
    simpa [d] using this
  have h2 := revMove_spec hne (upd s tmp (d.map .bit))
  refine ((h1.seq h2).eq_out ?_).weaken ?_
  · funext j
    by_cases hjk : j = k
    · subst hjk
      simp [d, hk, hne.symm, ClmDFiniteLP.encodeNatΓ', encodeNat_bitsToNat, List.map_reverse]
    · by_cases hjt : j = tmp
      · subst hjt; simp [hne]
      · simp [hjk, hjt]
  · simp only [List.length_reverse, upd_self, List.length_map]
    omega

/-- Strip trailing `false` bits from an LSB-first bit list in `k`, using empty `tmp`. -/
def normNat (k tmp : VMStk) : Cmd VMStk :=
  .seq (revMove k tmp) (stripZeroesRev tmp k)

lemma normNat_spec {k tmp : VMStk} (hne : k ≠ tmp) (s : Stk VMStk) (bs : List Bool)
    (hk : s k = bs.map .bit) (htmp : s tmp = []) :
    ExecIn (normNat k tmp) s (upd s k (ClmDFiniteLP.encodeNatΓ' (bitsToNat bs)))
      (10 * bs.length + 3) := by
  have h1 := revMove_spec hne s
  let s₁ := upd (upd s k []) tmp ((s k).reverse ++ s tmp)
  have h2 := stripZeroesRev_spec hne.symm s₁ bs (by simp [s₁, hk, htmp, List.map_reverse])
    (by simp [s₁, hne])
  refine ((h1.seq h2).eq_out ?_).weaken ?_
  · funext j
    by_cases hjk : j = k
    · subst hjk; simp [s₁]
    · by_cases hjt : j = tmp
      · subst hjt; simp [s₁, htmp, hne.symm]
      · simp [s₁, hjk, hjt]
  · simp [hk]; omega

private lemma encodeNat_succ_split (n : ℕ) :
    ∃ (z : ℕ) (hi : List Bool),
      Computability.encodeNat (n + 1) = List.replicate z false ++ true :: hi ∧
      bitsToNat (List.replicate z true ++ false :: hi) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hpar : n % 2 = 0
    · refine ⟨0, Computability.encodeNat (n / 2), ?_, ?_⟩
      · have heq : n + 1 = 2 * (n / 2) + 1 := by omega
        simp [heq, encodeNat_bit1]
      · simp [bitsToNat, bitsToNat_encodeNat]; omega
    · obtain ⟨z, hi, h1, h2⟩ := ih (n / 2) (by omega)
      refine ⟨z + 1, hi, ?_, ?_⟩
      · have heq : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [heq, encodeNat_bit0 (by omega), h1, List.replicate_succ, List.cons_append]
      · simp [List.replicate_succ, bitsToNat, h2]; omega

/-- Decrement a strictly positive `encodeNatΓ'` in `k` in place, using empty `tmp`. -/
def decNat (k tmp : VMStk) : Cmd VMStk :=
  seqList
    [ .whileTop k (fun o => o == some (.bit false)) (.seq (.pop k) (.push tmp (.bit true))),
      .pop k,
      .push tmp (.bit false),
      revMove tmp k,
      normNat k tmp ]

lemma decNat_spec {k tmp : VMStk} (hne : k ≠ tmp) (n : ℕ) (s : Stk VMStk)
    (hk : s k = ClmDFiniteLP.encodeNatΓ' (n + 1)) (htmp : s tmp = []) :
    ExecIn (decNat k tmp) s (upd s k (ClmDFiniteLP.encodeNatΓ' n)) (25 * (n.size + 1)) := by
  obtain ⟨z, hi, hsplit, hdec⟩ := encodeNat_succ_split n
  have hlen_split : z + 1 + hi.length = (n + 1).size := by
    have := congrArg List.length hsplit
    simp [encodeNat_length] at this
    omega
  have hloop : ∀ (m : ℕ) (s : Stk VMStk),
      s k = (List.replicate m false ++ true :: hi).map .bit →
      ExecIn (.whileTop k (fun o => o == some (.bit false)) (.seq (.pop k) (.push tmp (.bit true))))
        s (upd (upd s k ((true :: hi).map .bit)) tmp (List.replicate m (.bit true) ++ s tmp))
        (3 * m + 1) := by
    intro m
    induction m with
    | zero =>
      intro s hs
      simp only [List.replicate_zero, List.nil_append] at hs ⊢
      exact (ExecIn.whileTop_false (by simp [hs])).eq_out (by simp [upd_of_eq, hs])
    | succ m ih =>
      intro s hs
      have hpop := ExecIn.pop k s
      have hpush := ExecIn.push tmp (.bit true) (upd s k (s k).tail)
      let s₁ := upd (upd s k (s k).tail) tmp (.bit true :: upd s k (s k).tail tmp)
      have hrec := ih s₁ (by simp [s₁, hs, hne, List.replicate_succ])
      refine ((ExecIn.whileTop_true (by simp [hs, List.replicate_succ]) (hpop.seq hpush) hrec).eq_out
        ?_).weaken (by omega)
      funext j
      by_cases hjt : j = tmp
      · subst hjt; simp [s₁, hne.symm, List.replicate_succ']
      · by_cases hjk : j = k
        · subst hjk; simp [s₁, hne]
        · simp [s₁, hjt, hjk]
  have h1 := hloop z s (by simpa [ClmDFiniteLP.encodeNatΓ', hsplit] using hk)
  let s₁ := upd (upd s k ((true :: hi).map .bit)) tmp (List.replicate z (.bit true) ++ s tmp)
  have h2 := ExecIn.pop k s₁
  let s₂ := upd s₁ k (s₁ k).tail
  have h3 := ExecIn.push tmp (.bit false) s₂
  let s₃ := upd s₂ tmp (.bit false :: s₂ tmp)
  have h4 := revMove_spec hne.symm s₃
  let s₄ := upd (upd s₃ tmp []) k ((s₃ tmp).reverse ++ s₃ k)
  let outBits := List.replicate z true ++ false :: hi
  have hs₄_k : s₄ k = outBits.map .bit := by
    simp [s₄, s₃, s₂, s₁, htmp, hne, hne.symm, outBits, List.map_replicate, List.reverse_replicate]
  have hs₄_t : s₄ tmp = [] := by simp [s₄, hne.symm]
  have h5 := normNat_spec hne s₄ outBits hs₄_k hs₄_t
  let s₅ := upd s₄ k (ClmDFiniteLP.encodeNatΓ' (bitsToNat outBits))
  have h6 := ExecIn.nop s₅
  refine ((h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))).eq_out ?_).weaken ?_
  · funext j
    by_cases hjk : j = k
    · subst hjk; simp [s₅, outBits, hdec]
    · by_cases hjt : j = tmp
      · subst hjt; simp [s₅, hs₄_t, htmp, hne.symm]
      · simp [s₅, s₄, s₃, s₂, s₁, hjk, hjt]
  · have hs₃_len : (s₃ tmp).length = z + 1 := by simp [s₃, s₂, s₁, htmp, hne.symm]
    have hout_len : outBits.length = z + 1 + hi.length := by simp [outBits]; omega
    have hns := nat_size_succ_le n
    rw [hs₃_len, hout_len]
    omega

/-! ## 4. Unsigned Binary Arithmetic -/

private lemma compare_add_two_pow {u v i x y : ℕ} (hu : u < 2 ^ i) (hv : v < 2 ^ i) :
    compare (u + 2 ^ i * x) (v + 2 ^ i * y) = (compare x y).then (compare u v) := by
  rcases lt_trichotomy x y with h | rfl | h
  · have hxy : compare x y = .lt := compare_lt_iff_lt.mpr h
    have hlt : u + 2 ^ i * x < v + 2 ^ i * y := by
      have : x + 1 ≤ y := h
      have : 2 ^ i * (x + 1) ≤ 2 ^ i * y := Nat.mul_le_mul_left _ this
      linarith
    simp [hxy, compare_lt_iff_lt.mpr hlt]
  · rcases lt_trichotomy u v with h' | rfl | h'
    · rw [compare_lt_iff_lt.mpr (by omega), compare_lt_iff_lt.mpr h', compare_eq_iff_eq.mpr rfl]; rfl
    · rw [compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr rfl]; rfl
    · rw [compare_gt_iff_gt.mpr (by omega), compare_gt_iff_gt.mpr h', compare_eq_iff_eq.mpr rfl]; rfl
  · have hxy : compare x y = .gt := compare_gt_iff_gt.mpr h
    have hgt : v + 2 ^ i * y < u + 2 ^ i * x := by
      have : y + 1 ≤ x := h
      have : 2 ^ i * (y + 1) ≤ 2 ^ i * x := Nat.mul_le_mul_left _ this
      linarith
    simp [hxy, compare_gt_iff_gt.mpr hgt]

/-! ### 4a. Comparison (`cmpNat`) -/

private def cmpFlagList : Ordering → List Γ'
  | .lt => [.bit false]
  | .eq => []
  | .gt => [.bit true]

private def cmpSetFlag (v : Bool) : Cmd VMStk :=
  .seq (.pop .sFlag) (.push .sFlag (.bit v))

private def cmpEmit (a₀ b₀ : Bool) : Cmd VMStk :=
  match a₀, b₀ with
  | false, true => cmpSetFlag false
  | true, false => cmpSetFlag true
  | _, _ => .nop

private def cmpStepAB : Cmd VMStk :=
  .caseTop .sA .nop (fun
    | .bit a₀ => seqList
        [ .pop .sA,
          .push .sD (.bit a₀),
          .caseTop .sB (cmpEmit a₀ false) (fun
            | .bit b₀ => seqList [.pop .sB, .push .sE (.bit b₀), cmpEmit a₀ b₀]
            | _ => .nop) ]
    | _ => .nop)

private def cmpStepB : Cmd VMStk :=
  .caseTop .sB .nop (fun
    | .bit b₀ => seqList [.pop .sB, .push .sE (.bit b₀), cmpEmit false b₀]
    | _ => .nop)

/-- Compare `sA` and `sB` preserving both; uses empty `sD, sE, sFlag`, leaving `sD = sE = []`
and `sFlag = [.bit false]` if `a < b`, `[.bit true]` if `b < a`, `[]` if `a = b`. -/
def cmpNat : Cmd VMStk :=
  seqList
    [ .whileTop .sA Option.isSome cmpStepAB,
      .whileTop .sB Option.isSome cmpStepB,
      revMove .sD .sA,
      revMove .sE .sB ]

private lemma cmpEmit_spec (a₀ b₀ : Bool) (o : Ordering) (s : Stk VMStk)
    (hf : s .sFlag = cmpFlagList o) :
    ExecIn (cmpEmit a₀ b₀) s (upd s .sFlag (cmpFlagList ((compare (boolNat a₀) (boolNat b₀)).then o)))
      2 := by
  cases a₀ <;> cases b₀
  · refine ((ExecIn.nop s).eq_out ?_).weaken (by omega)
    simp [boolNat, upd_of_eq hf]
  · refine ((ExecIn.pop .sFlag s).seq
      (ExecIn.push .sFlag (.bit false) (upd s .sFlag (s .sFlag).tail))).eq_out ?_
    have hc : compare 0 1 = .lt := by decide
    cases o <;> simp [cmpFlagList, boolNat, hf, hc]
  · refine ((ExecIn.pop .sFlag s).seq
      (ExecIn.push .sFlag (.bit true) (upd s .sFlag (s .sFlag).tail))).eq_out ?_
    have hc : compare 1 0 = .gt := by decide
    cases o <;> simp [cmpFlagList, boolNat, hf, hc]
  · refine ((ExecIn.nop s).eq_out ?_).weaken (by omega)
    simp [boolNat, upd_of_eq hf]

lemma cmpNat_bits_spec (as₀ bs₀ : List Bool) (s : Stk VMStk)
    (hA : s .sA = as₀.map .bit) (hB : s .sB = bs₀.map .bit)
    (hD : s .sD = []) (hE : s .sE = []) (hF : s .sFlag = []) :
    ExecIn cmpNat s
      (upd s .sFlag (if bitsToNat as₀ < bitsToNat bs₀ then [.bit false]
        else if bitsToNat bs₀ < bitsToNat as₀ then [.bit true] else []))
      (15 * (as₀.length + bs₀.length + 1)) := by
  have hloop1 : ∀ (as bs da db : List Bool) (s : Stk VMStk),
      db.length ≤ da.length → (bs = [] ∨ db.length = da.length) →
      s .sA = as.map .bit → s .sB = bs.map .bit →
      s .sD = da.reverse.map .bit → s .sE = db.reverse.map .bit →
      s .sFlag = cmpFlagList (compare (bitsToNat da) (bitsToNat db)) →
      ∃ bs' da' db' s',
        ExecIn (.whileTop .sA Option.isSome cmpStepAB) s s' (11 * as.length + 1) ∧
        (∀ k, k ≠ .sA → k ≠ .sB → k ≠ .sD → k ≠ .sE → k ≠ .sFlag → s' k = s k) ∧
        s' .sA = [] ∧ s' .sB = bs'.map .bit ∧
        s' .sD = da'.reverse.map .bit ∧ s' .sE = db'.reverse.map .bit ∧
        s' .sFlag = cmpFlagList (compare (bitsToNat da') (bitsToNat db')) ∧
        da' = da ++ as ∧ db ++ bs = db' ++ bs' ∧
        (bs' = [] ∨ db'.length = da'.length) := by
    intro as
    induction as with
    | nil =>
      intro bs da db s _ hlen hA' hB' hD' hE' hF'
      exact ⟨bs, da, db, s, ExecIn.whileTop_false (by simp [hA']),
        fun _ _ _ _ _ _ => rfl, by simpa using hA', hB', hD', hE', hF', by simp, by simp, hlen⟩
    | cons a₀ as' ih =>
      intro bs da db s hle hlen hA' hB' hD' hE' hF'
      have hda_lt : bitsToNat da < 2 ^ da.length := bitsToNat_lt_two_pow da
      have hdb_lt : bitsToNat db < 2 ^ da.length :=
        lt_of_lt_of_le (bitsToNat_lt_two_pow db) (Nat.pow_le_pow_right (by omega) hle)
      cases bs with
      | nil =>
        have h1 := ExecIn.pop .sA s
        let s₁ := upd s .sA (s .sA).tail
        have h2 := ExecIn.push .sD (.bit a₀) s₁
        let s₂ := upd s₁ .sD (.bit a₀ :: s₁ .sD)
        have h3 := cmpEmit_spec a₀ false (compare (bitsToNat da) (bitsToNat db)) s₂
          (by simp [s₂, s₁, hF'])
        let s₃ := upd s₂ .sFlag (cmpFlagList
          ((compare (boolNat a₀) (boolNat false)).then (compare (bitsToNat da) (bitsToNat db))))
        have hsA : s .sA = .bit a₀ :: as'.map .bit := by simpa using hA'
        have hs2B : s₂ .sB = [] := by simp [s₂, s₁, hB']
        have hstep : ExecIn cmpStepAB s s₃ 10 := by
          dsimp only [cmpStepAB, seqList]
          refine (ExecIn.caseTop_cons hsA
            (h1.seq (h2.seq ((ExecIn.caseTop_nil hs2B h3).seq
              (ExecIn.nop s₃))))).weaken (by omega)
        have hcmp : (compare (boolNat a₀) (boolNat false)).then
              (compare (bitsToNat da) (bitsToNat db)) =
            compare (bitsToNat (da ++ [a₀])) (bitsToNat db) := by
          have := compare_add_two_pow (x := boolNat a₀) (y := 0) hda_lt hdb_lt
          simpa [bitsToNat_append, bitsToNat, boolNat] using this.symm
        obtain ⟨bs', da', db', s', hr, hpres, rA, rB, rD, rE, rF, rda, rdb, rlen⟩ :=
          ih [] (da ++ [a₀]) db s₃ (by simp; omega) (Or.inl rfl)
            (by simp [s₃, s₂, s₁, hA']) (by simp [s₃, s₂, s₁, hB'])
            (by simp [s₃, s₂, s₁, hD']) (by simp [s₃, s₂, s₁, hE'])
            (by simp [s₃, hcmp])
        refine ⟨bs', da', db', s', (ExecIn.whileTop_true (by simp [hA']) hstep hr).weaken
          (by simp; omega), ?_, rA, rB, rD, rE, rF, ?_, rdb, rlen⟩
        · intro k hka hkb hkd hke hkf
          rw [hpres k hka hkb hkd hke hkf]
          simp [s₃, s₂, s₁, hka, hkd, hkf]
        · simp [rda]
      | cons b₀ bs' =>
        have heq_len : db.length = da.length := hlen.resolve_left (by simp)
        have h1 := ExecIn.pop .sA s
        let s₁ := upd s .sA (s .sA).tail
        have h2 := ExecIn.push .sD (.bit a₀) s₁
        let s₂ := upd s₁ .sD (.bit a₀ :: s₁ .sD)
        have h3 := ExecIn.pop .sB s₂
        let s₃ := upd s₂ .sB (s₂ .sB).tail
        have h4 := ExecIn.push .sE (.bit b₀) s₃
        let s₄ := upd s₃ .sE (.bit b₀ :: s₃ .sE)
        have h5 := cmpEmit_spec a₀ b₀ (compare (bitsToNat da) (bitsToNat db)) s₄
          (by simp [s₄, s₃, s₂, s₁, hF'])
        let s₅ := upd s₄ .sFlag (cmpFlagList
          ((compare (boolNat a₀) (boolNat b₀)).then (compare (bitsToNat da) (bitsToNat db))))
        have hsA : s .sA = .bit a₀ :: as'.map .bit := by simpa using hA'
        have hs2B : s₂ .sB = .bit b₀ :: bs'.map .bit := by simp [s₂, s₁, hB']
        have hstep : ExecIn cmpStepAB s s₅ 10 := by
          dsimp only [cmpStepAB, seqList]
          refine (ExecIn.caseTop_cons hsA
            (h1.seq (h2.seq ((ExecIn.caseTop_cons hs2B
              (h3.seq (h4.seq (h5.seq (ExecIn.nop s₅))))).seq (ExecIn.nop s₅))))).weaken (by omega)
        have hcmp : (compare (boolNat a₀) (boolNat b₀)).then
              (compare (bitsToNat da) (bitsToNat db)) =
            compare (bitsToNat (da ++ [a₀])) (bitsToNat (db ++ [b₀])) := by
          have := compare_add_two_pow (x := boolNat a₀) (y := boolNat b₀) hda_lt hdb_lt
          simpa [bitsToNat_append, bitsToNat, boolNat, heq_len] using this.symm
        obtain ⟨bs'', da', db', s', hr, hpres, rA, rB, rD, rE, rF, rda, rdb, rlen⟩ :=
          ih bs' (da ++ [a₀]) (db ++ [b₀]) s₅ (by simp [heq_len]) (Or.inr (by simp [heq_len]))
            (by simp [s₅, s₄, s₃, s₂, s₁, hA']) (by simp [s₅, s₄, s₃, s₂, s₁, hB'])
            (by simp [s₅, s₄, s₃, s₂, s₁, hD']) (by simp [s₅, s₄, s₃, s₂, s₁, hE'])
            (by simp [s₅, hcmp])
        refine ⟨bs'', da', db', s', (ExecIn.whileTop_true (by simp [hA']) hstep hr).weaken
          (by simp; omega), ?_, rA, rB, rD, rE, rF, ?_, ?_, rlen⟩
        · intro k hka hkb hkd hke hkf
          rw [hpres k hka hkb hkd hke hkf]
          simp [s₅, s₄, s₃, s₂, s₁, hka, hkb, hkd, hke, hkf]
        · simp [rda]
        · simpa [List.append_assoc] using rdb
  have hloop2 : ∀ (bs da db : List Bool) (s : Stk VMStk),
      (bs = [] ∨ da.length ≤ db.length) →
      s .sB = bs.map .bit → s .sE = db.reverse.map .bit →
      s .sFlag = cmpFlagList (compare (bitsToNat da) (bitsToNat db)) →
      ∃ s',
        ExecIn (.whileTop .sB Option.isSome cmpStepB) s s' (7 * bs.length + 1) ∧
        (∀ k, k ≠ .sB → k ≠ .sE → k ≠ .sFlag → s' k = s k) ∧
        s' .sB = [] ∧ s' .sE = (db ++ bs).reverse.map .bit ∧
        s' .sFlag = cmpFlagList (compare (bitsToNat da) (bitsToNat (db ++ bs))) := by
    intro bs
    induction bs with
    | nil =>
      intro da db s _ hB' hE' hF'
      exact ⟨s, ExecIn.whileTop_false (by simp [hB']), fun _ _ _ _ => rfl,
        by simpa using hB', by simpa using hE', by simpa using hF'⟩
    | cons b₀ bs' ih =>
      intro da db s hlen hB' hE' hF'
      have hle : da.length ≤ db.length := hlen.resolve_left (by simp)
      have h1 := ExecIn.pop .sB s
      let s₁ := upd s .sB (s .sB).tail
      have h2 := ExecIn.push .sE (.bit b₀) s₁
      let s₂ := upd s₁ .sE (.bit b₀ :: s₁ .sE)
      have h3 := cmpEmit_spec false b₀ (compare (bitsToNat da) (bitsToNat db)) s₂
        (by simp [s₂, s₁, hF'])
      let s₃ := upd s₂ .sFlag (cmpFlagList
        ((compare (boolNat false) (boolNat b₀)).then (compare (bitsToNat da) (bitsToNat db))))
      have hsB : s .sB = .bit b₀ :: bs'.map .bit := by simpa using hB'
      have hstep : ExecIn cmpStepB s s₃ 6 := by
        dsimp only [cmpStepB, seqList]
        exact (ExecIn.caseTop_cons hsB (h1.seq (h2.seq (h3.seq (ExecIn.nop s₃))))).weaken (by omega)
      have hda_lt : bitsToNat da < 2 ^ db.length :=
        lt_of_lt_of_le (bitsToNat_lt_two_pow da) (Nat.pow_le_pow_right (by omega) hle)
      have hdb_lt : bitsToNat db < 2 ^ db.length := bitsToNat_lt_two_pow db
      have hcmp : (compare (boolNat false) (boolNat b₀)).then
            (compare (bitsToNat da) (bitsToNat db)) =
          compare (bitsToNat da) (bitsToNat (db ++ [b₀])) := by
        have := compare_add_two_pow (x := 0) (y := boolNat b₀) hda_lt hdb_lt
        simpa [bitsToNat_append, bitsToNat, boolNat] using this.symm
      obtain ⟨s', hr, hpres, rB, rE, rF⟩ := ih da (db ++ [b₀]) s₃ (Or.inr (by simp; omega))
        (by simp [s₃, s₂, s₁, hB']) (by simp [s₃, s₂, s₁, hE']) (by simp [s₃, hcmp])
      refine ⟨s', (ExecIn.whileTop_true (by simp [hB']) hstep hr).weaken (by simp; omega),
        ?_, rB, by simpa [List.append_assoc] using rE, by simpa [List.append_assoc] using rF⟩
      intro k hkb hke hkf
      rw [hpres k hkb hke hkf]
      simp [s₃, s₂, s₁, hkb, hke, hkf]
  obtain ⟨bs', da', db', s₁, h1, hp1, s1A, s1B, s1D, s1E, s1F, hda', hdb', hlen'⟩ :=
    hloop1 as₀ bs₀ [] [] s le_rfl (Or.inr rfl) hA hB (by simpa using hD) (by simpa using hE)
      (by simpa [cmpFlagList, bitsToNat] using hF)
  simp only [List.nil_append] at hda' hdb'
  subst da'
  have hlen2 : bs' = [] ∨ as₀.length ≤ db'.length := hlen'.imp id (fun h => by omega)
  obtain ⟨s₂, h2, hp2, s2B, s2E, s2F⟩ := hloop2 bs' as₀ db' s₁ hlen2 s1B s1E s1F
  rw [← hdb'] at s2E s2F
  have s2A : s₂ .sA = [] := by rw [hp2 .sA (by decide) (by decide) (by decide), s1A]
  have s2D : s₂ .sD = as₀.reverse.map .bit := by
    rw [hp2 .sD (by decide) (by decide) (by decide), s1D]
  have h3 := revMove_spec (src := .sD) (dst := .sA) (by decide) s₂
  let s₃ := upd (upd s₂ .sD []) .sA ((s₂ .sD).reverse ++ s₂ .sA)
  have h4 := revMove_spec (src := .sE) (dst := .sB) (by decide) s₃
  let s₄ := upd (upd s₃ .sE []) .sB ((s₃ .sE).reverse ++ s₃ .sB)
  have h5 := ExecIn.nop s₄
  have hbs'_len : bs'.length ≤ bs₀.length := by
    have := congrArg List.length hdb'
    simp at this; omega
  have hflag_eq : cmpFlagList (compare (bitsToNat as₀) (bitsToNat bs₀)) =
      if bitsToNat as₀ < bitsToNat bs₀ then [.bit false]
      else if bitsToNat bs₀ < bitsToNat as₀ then [.bit true] else [] := by
    rcases lt_trichotomy (bitsToNat as₀) (bitsToNat bs₀) with h | h | h
    · simp [compare_lt_iff_lt.mpr h, cmpFlagList, h]
    · simp [h, cmpFlagList]
    · simp [compare_gt_iff_gt.mpr h, cmpFlagList, Nat.not_lt.mpr h.le, h]
  refine ((h1.seq (h2.seq (h3.seq (h4.seq h5)))).eq_out ?_).weaken ?_
  · funext k
    by_cases hkf : k = .sFlag
    · subst hkf; simp [s₄, s₃, s2F, hflag_eq]
    · by_cases hkb : k = .sB
      · subst hkb; simp [s₄, s₃, s2E, s2B, hB, List.map_reverse]
      · by_cases hke : k = .sE
        · subst hke; simp [s₄, hE]
        · by_cases hka : k = .sA
          · subst hka; simp [s₄, s₃, s2D, s2A, hA, List.map_reverse]
          · by_cases hkd : k = .sD
            · subst hkd; simp [s₄, s₃, hD]
            · simp [s₄, s₃, hkb, hke, hka, hkd, hkf, hp2 k hkb hke hkf, hp1 k hka hkb hkd hke hkf]
  · simp [s₃, s2D, s2E]; omega

lemma cmpNat_spec (a b : ℕ) (s : Stk VMStk)
    (hA : s .sA = ClmDFiniteLP.encodeNatΓ' a)
    (hB : s .sB = ClmDFiniteLP.encodeNatΓ' b)
    (hD : s .sD = []) (hE : s .sE = []) (hF : s .sFlag = []) :
    ExecIn cmpNat s
      (upd s .sFlag (if a < b then [.bit false] else if b < a then [.bit true] else []))
      (15 * (a.size + b.size + 1)) := by
  simpa [bitsToNat_encodeNat, encodeNat_length] using
    cmpNat_bits_spec (Computability.encodeNat a) (Computability.encodeNat b) s hA hB hD hE hF

/-! ### 4b. Addition (`addNat`) -/

private def boolFlag (c : Bool) : List Γ' := if c then [.bit true] else []

private def addEmitCarry (sum : ℕ) (hadCarry : Bool) : Cmd VMStk :=
  let pushBit := Cmd.push .sD (.bit (sum % 2 == 1))
  match hadCarry, decide (2 ≤ sum) with
  | false, false => pushBit
  | false, true  => .seq pushBit (.push .sFlag (.bit true))
  | true,  false => .seq (.pop .sFlag) pushBit
  | true,  true  => pushBit

private def addEmit (a₀ b₀ : Bool) : Cmd VMStk :=
  .caseTop .sFlag
    (addEmitCarry (boolNat a₀ + boolNat b₀) false)
    (fun _ => addEmitCarry (boolNat a₀ + boolNat b₀ + 1) true)

private def addStepAB : Cmd VMStk :=
  .caseTop .sA .nop (fun
    | .bit a₀ => .seq (.pop .sA)
        (.caseTop .sB (addEmit a₀ false) (fun
          | .bit b₀ => .seq (.pop .sB) (addEmit a₀ b₀)
          | _ => .nop))
    | _ => .nop)

private def addStepB : Cmd VMStk :=
  .caseTop .sB .nop (fun
    | .bit b₀ => .seq (.pop .sB) (addEmit false b₀)
    | _ => .nop)

private def addFinishCarry : Cmd VMStk :=
  .caseTop .sFlag .nop (fun _ => .seq (.pop .sFlag) (.push .sD (.bit true)))

/-- Add `sA` and `sB` (consuming both) into `sC`, using empty `sD` and `sFlag`. -/
def addNat : Cmd VMStk :=
  seqList
    [ .whileTop .sA Option.isSome addStepAB,
      .whileTop .sB Option.isSome addStepB,
      addFinishCarry,
      stripZeroesRev .sD .sC ]

private lemma emitBitFlag_spec (bit had newF : Bool) (s : Stk VMStk)
    (hf : s .sFlag = boolFlag had) :
    ExecIn (match had, newF with
      | false, false => .push .sD (.bit bit)
      | false, true  => .seq (.push .sD (.bit bit)) (.push .sFlag (.bit true))
      | true,  false => .seq (.pop .sFlag) (.push .sD (.bit bit))
      | true,  true  => .push .sD (.bit bit)) s
      (upd (upd s .sD (.bit bit :: s .sD)) .sFlag (boolFlag newF)) 2 := by
  cases had <;> cases newF <;> simp only [boolFlag, ↓reduceIte, Bool.false_eq_true] at hf ⊢
  · refine ((ExecIn.push .sD (.bit bit) s).weaken (Nat.le_succ 1)).eq_out ?_
    exact (upd_of_eq (by simp [hf])).symm
  · refine ((ExecIn.push .sD (.bit bit) s).seq
      (ExecIn.push .sFlag (.bit true) (upd s .sD (.bit bit :: s .sD)))).eq_out ?_
    simp [hf]
  · refine ((ExecIn.pop .sFlag s).seq
      (ExecIn.push .sD (.bit bit) (upd s .sFlag (s .sFlag).tail))).eq_out ?_
    funext k
    by_cases h1 : k = .sFlag
    · subst h1; simp [hf]
    · by_cases h2 : k = .sD
      · subst h2; simp
      · simp [h1, h2]
  · refine ((ExecIn.push .sD (.bit bit) s).weaken (Nat.le_succ 1)).eq_out ?_
    exact (upd_of_eq (by simp [hf])).symm

private lemma addEmit_spec (a₀ b₀ c : Bool) (s : Stk VMStk) (hf : s .sFlag = boolFlag c) :
    let sum := boolNat a₀ + boolNat b₀ + boolNat c
    ExecIn (addEmit a₀ b₀) s
      (upd (upd s .sD (.bit (sum % 2 == 1) :: s .sD)) .sFlag (boolFlag (decide (2 ≤ sum)))) 3 := by
  dsimp only [addEmit, addEmitCarry]
  cases c with
  | false =>
    have hf0 : s .sFlag = [] := by simpa [boolFlag] using hf
    refine ExecIn.caseTop_nil hf0 ?_
    simpa [boolNat] using emitBitFlag_spec
      ((boolNat a₀ + boolNat b₀) % 2 == 1) false (decide (2 ≤ boolNat a₀ + boolNat b₀)) s hf
  | true =>
    have hf1 : s .sFlag = [.bit true] := by simpa [boolFlag] using hf
    refine ExecIn.caseTop_cons hf1 ?_
    exact emitBitFlag_spec
      ((boolNat a₀ + boolNat b₀ + 1) % 2 == 1) true
      (decide (2 ≤ boolNat a₀ + boolNat b₀ + 1)) s hf

lemma addNat_bits_spec (as₀ bs₀ : List Bool) (s : Stk VMStk)
    (hA : s .sA = as₀.map .bit) (hB : s .sB = bs₀.map .bit)
    (hC : s .sC = []) (hD : s .sD = []) (hF : s .sFlag = []) :
    ExecIn addNat s
      (upd (upd (upd s .sA []) .sB []) .sC
        (ClmDFiniteLP.encodeNatΓ' (bitsToNat as₀ + bitsToNat bs₀)))
      (15 * (as₀.length + bs₀.length + 1)) := by
  have hstep_math : ∀ (acc : List Bool) (a₀ b₀ c : Bool),
      bitsToNat (acc ++ [((boolNat a₀ + boolNat b₀ + boolNat c) % 2 == 1)]) =
        bitsToNat acc + 2 ^ acc.length * ((boolNat a₀ + boolNat b₀ + boolNat c) % 2) := by
    intro acc a₀ b₀ c
    rw [bitsToNat_append]
    cases a₀ <;> cases b₀ <;> cases c <;> simp [boolNat, bitsToNat]
  have hloop1 : ∀ (as bs acc : List Bool) (c : Bool) (s : Stk VMStk),
      s .sA = as.map .bit → s .sB = bs.map .bit →
      s .sD = acc.reverse.map .bit → s .sFlag = boolFlag c →
      ∃ bs' acc' c' s',
        ExecIn (.whileTop .sA Option.isSome addStepAB) s s' (8 * as.length + 1) ∧
        (∀ k, k ≠ .sA → k ≠ .sB → k ≠ .sD → k ≠ .sFlag → s' k = s k) ∧
        s' .sA = [] ∧ s' .sB = bs'.map .bit ∧
        s' .sD = acc'.reverse.map .bit ∧ s' .sFlag = boolFlag c' ∧
        acc'.length = acc.length + as.length ∧ bs'.length ≤ bs.length ∧
        bitsToNat acc' + 2 ^ acc'.length * (bitsToNat bs' + boolNat c') =
          bitsToNat acc + 2 ^ acc.length * (bitsToNat as + bitsToNat bs + boolNat c) := by
    intro as
    induction as with
    | nil =>
      intro bs acc c s hA' hB' hD' hF'
      exact ⟨bs, acc, c, s, ExecIn.whileTop_false (by simp [hA']),
        fun _ _ _ _ _ => rfl, by simpa using hA', hB', hD', hF', by simp, le_rfl,
        by simp [bitsToNat]⟩
    | cons a₀ as' ih =>
      intro bs acc c s hA' hB' hD' hF'
      cases bs with
      | nil =>
        have h1 := ExecIn.pop .sA s
        let s₁ := upd s .sA (s .sA).tail
        have h2 := addEmit_spec a₀ false c s₁ (by simp [s₁, hF'])
        let sum := boolNat a₀ + boolNat false + boolNat c
        let d := (sum % 2 == 1)
        let c₁ := decide (2 ≤ sum)
        let s₂ := upd (upd s₁ .sD (.bit d :: s₁ .sD)) .sFlag (boolFlag c₁)
        have hsA : s .sA = .bit a₀ :: as'.map .bit := by simpa using hA'
        have hs1B : s₁ .sB = [] := by simp [s₁, hB']
        have hstep : ExecIn addStepAB s s₂ 7 := by
          dsimp only [addStepAB]
          exact (ExecIn.caseTop_cons hsA (h1.seq (ExecIn.caseTop_nil hs1B h2))).weaken (by omega)
        obtain ⟨bs', acc', c', s', hr, hp, rA, rB, rD, rF, rlen, rbl, rval⟩ :=
          ih [] (acc ++ [d]) c₁ s₂ (by simp [s₂, s₁, hA']) (by simp [s₂, s₁, hB'])
            (by simp [s₂, s₁, hD']) (by simp [s₂])
        refine ⟨bs', acc', c', s', (ExecIn.whileTop_true (by simp [hA']) hstep hr).weaken
          (by simp; omega), ?_, rA, rB, rD, rF, by simp at rlen ⊢; omega, rbl, ?_⟩
        · intro k hka hkb hkd hkf
          rw [hp k hka hkb hkd hkf]; simp [s₂, s₁, hka, hkd, hkf]
        · rw [rval, hstep_math acc a₀ false c]
          simp only [List.length_append, List.length_singleton, pow_succ, bitsToNat, boolNat] at *
          cases a₀ <;> cases c <;> simp [c₁, sum, boolNat] <;> ring
      | cons b₀ bs' =>
        have h1 := ExecIn.pop .sA s
        let s₁ := upd s .sA (s .sA).tail
        have h2 := ExecIn.pop .sB s₁
        let s₂ := upd s₁ .sB (s₁ .sB).tail
        have h3 := addEmit_spec a₀ b₀ c s₂ (by simp [s₂, s₁, hF'])
        let sum := boolNat a₀ + boolNat b₀ + boolNat c
        let d := (sum % 2 == 1)
        let c₁ := decide (2 ≤ sum)
        let s₃ := upd (upd s₂ .sD (.bit d :: s₂ .sD)) .sFlag (boolFlag c₁)
        have hsA : s .sA = .bit a₀ :: as'.map .bit := by simpa using hA'
        have hs1B : s₁ .sB = .bit b₀ :: bs'.map .bit := by simp [s₁, hB']
        have hstep : ExecIn addStepAB s s₃ 7 := by
          dsimp only [addStepAB]
          exact (ExecIn.caseTop_cons hsA
            (h1.seq (ExecIn.caseTop_cons hs1B (h2.seq h3)))).weaken (by omega)
        obtain ⟨bs'', acc', c', s', hr, hp, rA, rB, rD, rF, rlen, rbl, rval⟩ :=
          ih bs' (acc ++ [d]) c₁ s₃ (by simp [s₃, s₂, s₁, hA']) (by simp [s₃, s₂, s₁, hB'])
            (by simp [s₃, s₂, s₁, hD']) (by simp [s₃])
        refine ⟨bs'', acc', c', s', (ExecIn.whileTop_true (by simp [hA']) hstep hr).weaken
          (by simp; omega), ?_, rA, rB, rD, rF, by simp at rlen ⊢; omega, by simp; omega, ?_⟩
        · intro k hka hkb hkd hkf
          rw [hp k hka hkb hkd hkf]; simp [s₃, s₂, s₁, hka, hkb, hkd, hkf]
        · rw [rval, hstep_math acc a₀ b₀ c]
          simp only [List.length_append, List.length_singleton, pow_succ, bitsToNat] at *
          cases a₀ <;> cases b₀ <;> cases c <;> simp [c₁, sum, boolNat] <;> ring
  have hloop2 : ∀ (bs acc : List Bool) (c : Bool) (s : Stk VMStk),
      s .sB = bs.map .bit → s .sD = acc.reverse.map .bit → s .sFlag = boolFlag c →
      ∃ acc' c' s',
        ExecIn (.whileTop .sB Option.isSome addStepB) s s' (6 * bs.length + 1) ∧
        (∀ k, k ≠ .sB → k ≠ .sD → k ≠ .sFlag → s' k = s k) ∧
        s' .sB = [] ∧ s' .sD = acc'.reverse.map .bit ∧ s' .sFlag = boolFlag c' ∧
        acc'.length = acc.length + bs.length ∧
        bitsToNat acc' + 2 ^ acc'.length * boolNat c' =
          bitsToNat acc + 2 ^ acc.length * (bitsToNat bs + boolNat c) := by
    intro bs
    induction bs with
    | nil =>
      intro acc c s hB' hD' hF'
      exact ⟨acc, c, s, ExecIn.whileTop_false (by simp [hB']),
        fun _ _ _ _ => rfl, by simpa using hB', hD', hF', by simp, by simp [bitsToNat]⟩
    | cons b₀ bs' ih =>
      intro acc c s hB' hD' hF'
      have h1 := ExecIn.pop .sB s
      let s₁ := upd s .sB (s .sB).tail
      have h2 := addEmit_spec false b₀ c s₁ (by simp [s₁, hF'])
      let sum := boolNat false + boolNat b₀ + boolNat c
      let d := (sum % 2 == 1)
      let c₁ := decide (2 ≤ sum)
      let s₂ := upd (upd s₁ .sD (.bit d :: s₁ .sD)) .sFlag (boolFlag c₁)
      have hsB : s .sB = .bit b₀ :: bs'.map .bit := by simpa using hB'
      have hstep : ExecIn addStepB s s₂ 5 := by
        dsimp only [addStepB]
        exact (ExecIn.caseTop_cons hsB (h1.seq h2)).weaken (by omega)
      obtain ⟨acc', c', s', hr, hp, rB, rD, rF, rlen, rval⟩ :=
        ih (acc ++ [d]) c₁ s₂ (by simp [s₂, s₁, hB']) (by simp [s₂, s₁, hD']) (by simp [s₂])
      refine ⟨acc', c', s', (ExecIn.whileTop_true (by simp [hB']) hstep hr).weaken
        (by simp; omega), ?_, rB, rD, rF, by simp at rlen ⊢; omega, ?_⟩
      · intro k hkb hkd hkf
        rw [hp k hkb hkd hkf]; simp [s₂, s₁, hkb, hkd, hkf]
      · rw [rval, hstep_math acc false b₀ c]
        simp only [List.length_append, List.length_singleton, pow_succ, bitsToNat] at *
        cases b₀ <;> cases c <;> simp [c₁, sum, boolNat] <;> ring
  obtain ⟨bs', acc₁, c₁, s₁, h1, hp1, s1A, s1B, s1D, s1F, hlen1, hbl, hval1⟩ :=
    hloop1 as₀ bs₀ [] false s hA hB (by simpa using hD) (by simpa [boolFlag] using hF)
  obtain ⟨acc₂, c₂, s₂, h2, hp2, s2B, s2D, s2F, hlen2, hval2⟩ :=
    hloop2 bs' acc₁ c₁ s₁ s1B s1D s1F
  let acc₃ := if c₂ then acc₂ ++ [true] else acc₂
  have h3 : ∃ s₃, ExecIn addFinishCarry s₂ s₃ 3 ∧
      (∀ k, k ≠ .sD → k ≠ .sFlag → s₃ k = s₂ k) ∧
      s₃ .sD = acc₃.reverse.map .bit ∧ s₃ .sFlag = [] := by
    cases c₂ with
    | false =>
      have hs2Fn : s₂ .sFlag = [] := by simpa [boolFlag] using s2F
      exact ⟨s₂, (ExecIn.caseTop_nil hs2Fn (ExecIn.nop s₂)).weaken (by omega),
        fun _ _ _ => rfl, by simpa [acc₃] using s2D, hs2Fn⟩
    | true =>
      have hs2Fc : s₂ .sFlag = [.bit true] := by simpa [boolFlag] using s2F
      have hp := ExecIn.pop .sFlag s₂
      have hpu := ExecIn.push .sD (.bit true) (upd s₂ .sFlag (s₂ .sFlag).tail)
      exact ⟨_, (ExecIn.caseTop_cons hs2Fc (hp.seq hpu)).weaken (by omega),
        fun k hkd hkf => by simp [hkd, hkf], by simp [acc₃, s2D], by simp [hs2Fc]⟩
  obtain ⟨s₃, h3, hp3, s3D, s3F⟩ := h3
  have hval3 : bitsToNat acc₃ = bitsToNat as₀ + bitsToNat bs₀ := by
    have hv : bitsToNat acc₂ + 2 ^ acc₂.length * boolNat c₂ = bitsToNat as₀ + bitsToNat bs₀ := by
      rw [hval2, hval1]; simp [bitsToNat, boolNat]
    cases c₂ with
    | false => simpa [acc₃, boolNat] using hv
    | true => simpa [acc₃, bitsToNat_append, bitsToNat, boolNat] using hv
  have hlen3 : acc₃.length ≤ as₀.length + bs₀.length + 1 := by
    simp only [List.length_nil, Nat.zero_add] at hlen1
    cases c₂ <;> simp [acc₃] <;> omega
  have s3C : s₃ .sC = [] := by
    rw [hp3 .sC (by decide) (by decide), hp2 .sC (by decide) (by decide) (by decide),
      hp1 .sC (by decide) (by decide) (by decide) (by decide), hC]
  have h4 := stripZeroesRev_spec (tmp := .sD) (k := .sC) (by decide) s₃ acc₃ s3D s3C
  let s₄ := upd (upd s₃ .sD []) .sC (ClmDFiniteLP.encodeNatΓ' (bitsToNat acc₃))
  have h5 := ExecIn.nop s₄
  refine ((h1.seq (h2.seq (h3.seq (h4.seq h5)))).eq_out ?_).weaken (by omega)
  funext k
  by_cases hkc : k = .sC
  · subst hkc; simp [s₄, hval3]
  · by_cases hkb : k = .sB
    · subst hkb; simp [s₄, hp3 .sB (by decide) (by decide), s2B]
    · by_cases hka : k = .sA
      · subst hka
        simp [s₄, hp3 .sA (by decide) (by decide), hp2 .sA (by decide) (by decide) (by decide), s1A]
      · by_cases hkd : k = .sD
        · subst hkd; simp [s₄, hD]
        · by_cases hkf : k = .sFlag
          · subst hkf; simp [s₄, s3F, hF]
          · simp [s₄, hka, hkb, hkc, hkd, hp3 k hkd hkf, hp2 k hkb hkd hkf, hp1 k hka hkb hkd hkf]

lemma addNat_spec (a b : ℕ) (s : Stk VMStk)
    (hA : s .sA = ClmDFiniteLP.encodeNatΓ' a)
    (hB : s .sB = ClmDFiniteLP.encodeNatΓ' b)
    (hC : s .sC = []) (hD : s .sD = []) (hF : s .sFlag = []) :
    ExecIn addNat s
      (upd (upd (upd s .sA []) .sB []) .sC (ClmDFiniteLP.encodeNatΓ' (a + b)))
      (15 * (a.size + b.size + 1)) := by
  simpa [bitsToNat_encodeNat, encodeNat_length] using
    addNat_bits_spec (Computability.encodeNat a) (Computability.encodeNat b) s hA hB hC hD hF

/-! ### 4c. Subtraction (`subNat`) -/

private def subEmitBorrow (a₀ b₀ : ℕ) (hadBorrow : Bool) : Cmd VMStk :=
  let sub := b₀ + boolNat hadBorrow
  let newBorrow := decide (a₀ < sub)
  let diff := if newBorrow then a₀ + 2 - sub else a₀ - sub
  let pushBit := Cmd.push .sD (.bit (diff == 1))
  match hadBorrow, newBorrow with
  | false, false => pushBit
  | false, true  => .seq pushBit (.push .sFlag (.bit true))
  | true,  false => .seq (.pop .sFlag) pushBit
  | true,  true  => pushBit

private def subEmit (a₀ b₀ : Bool) : Cmd VMStk :=
  .caseTop .sFlag
    (subEmitBorrow (boolNat a₀) (boolNat b₀) false)
    (fun _ => subEmitBorrow (boolNat a₀) (boolNat b₀) true)

private def subStepAB : Cmd VMStk :=
  .caseTop .sA .nop (fun
    | .bit a₀ => .seq (.pop .sA)
        (.caseTop .sB (subEmit a₀ false) (fun
          | .bit b₀ => .seq (.pop .sB) (subEmit a₀ b₀)
          | _ => .nop))
    | _ => .nop)

/-- Subtract `sB` from `sA` (for `b ≤ a`, consuming both) into `sC`, using empty `sD, sFlag`. -/
def subNat : Cmd VMStk :=
  seqList
    [ .whileTop .sA Option.isSome subStepAB,
      drain .sB,
      stripZeroesRev .sD .sC ]

private lemma subEmit_spec (a₀ b₀ br : Bool) (s : Stk VMStk) (hf : s .sFlag = boolFlag br) :
    let sub := boolNat b₀ + boolNat br
    let newBr := decide (boolNat a₀ < sub)
    let diff := ((if newBr then boolNat a₀ + 2 - sub else boolNat a₀ - sub) == 1)
    ExecIn (subEmit a₀ b₀) s
      (upd (upd s .sD (.bit diff :: s .sD)) .sFlag (boolFlag newBr)) 3 := by
  dsimp only [subEmit, subEmitBorrow]
  cases br with
  | false =>
    have hf0 : s .sFlag = [] := by simpa [boolFlag] using hf
    refine ExecIn.caseTop_nil hf0 ?_
    exact emitBitFlag_spec
      ((if decide (boolNat a₀ < boolNat b₀ + boolNat false)
        then boolNat a₀ + 2 - (boolNat b₀ + boolNat false)
        else boolNat a₀ - (boolNat b₀ + boolNat false)) == 1)
      false (decide (boolNat a₀ < boolNat b₀ + boolNat false)) s hf
  | true =>
    have hf1 : s .sFlag = [.bit true] := by simpa [boolFlag] using hf
    refine ExecIn.caseTop_cons hf1 ?_
    exact emitBitFlag_spec
      ((if decide (boolNat a₀ < boolNat b₀ + boolNat true)
        then boolNat a₀ + 2 - (boolNat b₀ + boolNat true)
        else boolNat a₀ - (boolNat b₀ + boolNat true)) == 1)
      true (decide (boolNat a₀ < boolNat b₀ + boolNat true)) s hf

lemma subNat_bits_spec (as₀ bs₀ : List Bool) (hle : bitsToNat bs₀ ≤ bitsToNat as₀) (s : Stk VMStk)
    (hA : s .sA = as₀.map .bit) (hB : s .sB = bs₀.map .bit)
    (hC : s .sC = []) (hD : s .sD = []) (hF : s .sFlag = []) :
    ExecIn subNat s
      (upd (upd (upd s .sA []) .sB []) .sC
        (ClmDFiniteLP.encodeNatΓ' (bitsToNat as₀ - bitsToNat bs₀)))
      (15 * (as₀.length + bs₀.length + 1)) := by
  let target := bitsToNat as₀ - bitsToNat bs₀
  have hloop : ∀ (as bs acc : List Bool) (br : Bool) (s : Stk VMStk),
      s .sA = as.map .bit → s .sB = bs.map .bit →
      s .sD = acc.reverse.map .bit → s .sFlag = boolFlag br →
      bitsToNat acc + 2 ^ acc.length * bitsToNat as =
        target + 2 ^ acc.length * (bitsToNat bs + boolNat br) →
      ∃ bs' acc' br' s',
        ExecIn (.whileTop .sA Option.isSome subStepAB) s s' (8 * as.length + 1) ∧
        (∀ k, k ≠ .sA → k ≠ .sB → k ≠ .sD → k ≠ .sFlag → s' k = s k) ∧
        s' .sA = [] ∧ s' .sB = bs'.map .bit ∧
        s' .sD = acc'.reverse.map .bit ∧ s' .sFlag = boolFlag br' ∧
        acc'.length = acc.length + as.length ∧ bs'.length ≤ bs.length ∧
        bitsToNat acc' = target + 2 ^ acc'.length * (bitsToNat bs' + boolNat br') := by
    intro as
    induction as with
    | nil =>
      intro bs acc br s hA' hB' hD' hF' hinv
      exact ⟨bs, acc, br, s, ExecIn.whileTop_false (by simp [hA']),
        fun _ _ _ _ _ => rfl, by simpa using hA', hB', hD', hF', by simp, le_rfl,
        by simpa [bitsToNat] using hinv⟩
    | cons a₀ as' ih =>
      intro bs acc br s hA' hB' hD' hF' hinv
      cases bs with
      | nil =>
        have h1 := ExecIn.pop .sA s
        let s₁ := upd s .sA (s .sA).tail
        have h2 := subEmit_spec a₀ false br s₁ (by simp [s₁, hF'])
        let sub := boolNat false + boolNat br
        let newBr := decide (boolNat a₀ < sub)
        let d := ((if newBr then boolNat a₀ + 2 - sub else boolNat a₀ - sub) == 1)
        let s₂ := upd (upd s₁ .sD (.bit d :: s₁ .sD)) .sFlag (boolFlag newBr)
        have hsA : s .sA = .bit a₀ :: as'.map .bit := by simpa using hA'
        have hs1B : s₁ .sB = [] := by simp [s₁, hB']
        have hstep : ExecIn subStepAB s s₂ 7 := by
          dsimp only [subStepAB]
          exact (ExecIn.caseTop_cons hsA (h1.seq (ExecIn.caseTop_nil hs1B h2))).weaken (by omega)
        have hinv' : bitsToNat (acc ++ [d]) + 2 ^ (acc ++ [d]).length * bitsToNat as' =
            target + 2 ^ (acc ++ [d]).length * (bitsToNat [] + boolNat newBr) := by
          rw [bitsToNat_append]
          simp only [List.length_append, List.length_singleton, pow_succ]
          simp only [bitsToNat] at hinv ⊢
          cases a₀ <;> cases br <;> simp [d, newBr, sub, boolNat] at hinv ⊢ <;> linarith
        obtain ⟨bs', acc', br', s', hr, hp, rA, rB, rD, rF, rlen, rbl, rinv⟩ :=
          ih [] (acc ++ [d]) newBr s₂ (by simp [s₂, s₁, hA']) (by simp [s₂, s₁, hB'])
            (by simp [s₂, s₁, hD']) (by simp [s₂]) hinv'
        refine ⟨bs', acc', br', s', (ExecIn.whileTop_true (by simp [hA']) hstep hr).weaken
          (by simp; omega), ?_, rA, rB, rD, rF, by simp at rlen ⊢; omega, rbl, rinv⟩
        intro k hka hkb hkd hkf
        rw [hp k hka hkb hkd hkf]; simp [s₂, s₁, hka, hkd, hkf]
      | cons b₀ bs' =>
        have h1 := ExecIn.pop .sA s
        let s₁ := upd s .sA (s .sA).tail
        have h2 := ExecIn.pop .sB s₁
        let s₂ := upd s₁ .sB (s₁ .sB).tail
        have h3 := subEmit_spec a₀ b₀ br s₂ (by simp [s₂, s₁, hF'])
        let sub := boolNat b₀ + boolNat br
        let newBr := decide (boolNat a₀ < sub)
        let d := ((if newBr then boolNat a₀ + 2 - sub else boolNat a₀ - sub) == 1)
        let s₃ := upd (upd s₂ .sD (.bit d :: s₂ .sD)) .sFlag (boolFlag newBr)
        have hsA : s .sA = .bit a₀ :: as'.map .bit := by simpa using hA'
        have hs1B : s₁ .sB = .bit b₀ :: bs'.map .bit := by simp [s₁, hB']
        have hstep : ExecIn subStepAB s s₃ 7 := by
          dsimp only [subStepAB]
          exact (ExecIn.caseTop_cons hsA
            (h1.seq (ExecIn.caseTop_cons hs1B (h2.seq h3)))).weaken (by omega)
        have hinv' : bitsToNat (acc ++ [d]) + 2 ^ (acc ++ [d]).length * bitsToNat as' =
            target + 2 ^ (acc ++ [d]).length * (bitsToNat bs' + boolNat newBr) := by
          rw [bitsToNat_append]
          simp only [List.length_append, List.length_singleton, pow_succ]
          simp only [bitsToNat] at hinv ⊢
          cases a₀ <;> cases b₀ <;> cases br <;> simp [d, newBr, sub, boolNat] at hinv ⊢ <;> linarith
        obtain ⟨bs'', acc', br', s', hr, hp, rA, rB, rD, rF, rlen, rbl, rinv⟩ :=
          ih bs' (acc ++ [d]) newBr s₃ (by simp [s₃, s₂, s₁, hA']) (by simp [s₃, s₂, s₁, hB'])
            (by simp [s₃, s₂, s₁, hD']) (by simp [s₃]) hinv'
        refine ⟨bs'', acc', br', s', (ExecIn.whileTop_true (by simp [hA']) hstep hr).weaken
          (by simp; omega), ?_, rA, rB, rD, rF, by simp at rlen ⊢; omega, by simp; omega, rinv⟩
        intro k hka hkb hkd hkf
        rw [hp k hka hkb hkd hkf]; simp [s₃, s₂, s₁, hka, hkb, hkd, hkf]
  obtain ⟨bs', acc', br', s₁, h1, hp1, s1A, s1B, s1D, s1F, hlen1, hbl, hinv1⟩ :=
    hloop as₀ bs₀ [] false s hA hB (by simpa using hD) (by simpa [boolFlag] using hF)
      (by simp [bitsToNat, boolNat, target]; omega)
  have hzero_rem : bitsToNat bs' + boolNat br' = 0 := by
    have hlt := bitsToNat_lt_two_pow acc'
    by_contra hne
    have hge : 2 ^ acc'.length ≤ 2 ^ acc'.length * (bitsToNat bs' + boolNat br') :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hbr : br' = false := by cases br' <;> simp [boolNat] at hzero_rem ⊢
  have hacc_val : bitsToNat acc' = target := by rw [hinv1, hzero_rem]; simp
  have h2 := drain_spec .sB s₁
  let s₂ := upd s₁ .sB []
  have s2C : s₂ .sC = [] := by
    simp [s₂, hp1 .sC (by decide) (by decide) (by decide) (by decide), hC]
  have h3 := stripZeroesRev_spec (tmp := .sD) (k := .sC) (by decide) s₂ acc'
    (by simp [s₂, s1D]) s2C
  let s₃ := upd (upd s₂ .sD []) .sC (ClmDFiniteLP.encodeNatΓ' (bitsToNat acc'))
  have h4 := ExecIn.nop s₃
  refine ((h1.seq (h2.seq (h3.seq h4))).eq_out ?_).weaken ?_
  · funext k
    by_cases hkc : k = .sC
    · subst hkc; simp [s₃, hacc_val, target]
    · by_cases hkb : k = .sB
      · subst hkb; simp [s₃, s₂]
      · by_cases hka : k = .sA
        · subst hka; simp [s₃, s₂, s1A]
        · by_cases hkd : k = .sD
          · subst hkd; simp [s₃, hD]
          · by_cases hkf : k = .sFlag
            · subst hkf; simp [s₃, s₂, s1F, hbr, boolFlag, hF]
            · simp [s₃, s₂, hka, hkb, hkc, hkd, hp1 k hka hkb hkd hkf]
  · simp [s1B] at *; omega

lemma subNat_spec {a b : ℕ} (hle : b ≤ a) (s : Stk VMStk)
    (hA : s .sA = ClmDFiniteLP.encodeNatΓ' a)
    (hB : s .sB = ClmDFiniteLP.encodeNatΓ' b)
    (hC : s .sC = []) (hD : s .sD = []) (hF : s .sFlag = []) :
    ExecIn subNat s
      (upd (upd (upd s .sA []) .sB []) .sC (ClmDFiniteLP.encodeNatΓ' (a - b)))
      (15 * (a.size + b.size + 1)) := by
  simpa [bitsToNat_encodeNat, encodeNat_length] using
    subNat_bits_spec (Computability.encodeNat a) (Computability.encodeNat b)
      (by simpa [bitsToNat_encodeNat] using hle) s hA hB hC hD hF

/-! ### 4d. Multiplication (`mulNat`) -/

private def mulStep : Cmd VMStk :=
  .caseTop .sQ .nop (fun
    | .bit true => seqList
        [ .pop .sQ,
          copyStk .sE .sB .sF,
          moveStk .sC .sA .sF,
          addNat,
          .push .sE (.bit false) ]
    | _ => seqList [.pop .sQ, .push .sE (.bit false)])

/-- Multiply `sA` and `sB` (consuming both) into `sC`, using empty `sD, sE, sF, sQ, sFlag`. -/
def mulNat : Cmd VMStk :=
  seqList
    [ moveStk .sA .sQ .sF,
      moveStk .sB .sE .sF,
      .whileTop .sQ Option.isSome mulStep,
      drain .sE ]

lemma mulNat_spec (a b : ℕ) (s : Stk VMStk)
    (hA : s .sA = ClmDFiniteLP.encodeNatΓ' a)
    (hB : s .sB = ClmDFiniteLP.encodeNatΓ' b)
    (hC : s .sC = []) (hD : s .sD = []) (hE : s .sE = [])
    (hF : s .sF = []) (hQ : s .sQ = []) (hFl : s .sFlag = []) :
    ExecIn mulNat s
      (upd (upd (upd s .sA []) .sB []) .sC (ClmDFiniteLP.encodeNatΓ' (a * b)))
      (100 * (a.size + 1) * (a.size + b.size + 1)) := by
  let M := a.size + b.size
  have hloop : ∀ (qs es : List Bool) (acc : ℕ) (s : Stk VMStk),
      s .sA = [] → s .sB = [] → s .sC = ClmDFiniteLP.encodeNatΓ' acc →
      s .sD = [] → s .sE = es.map .bit → s .sF = [] →
      s .sQ = qs.map .bit → s .sFlag = [] →
      es.length + qs.length = M → acc + bitsToNat qs * bitsToNat es = a * b →
      ∃ (es' : List Bool) (s' : Stk VMStk),
        ExecIn (.whileTop .sQ Option.isSome mulStep) s s' (qs.length * (50 * M + 30) + 1) ∧
        (∀ k, k ≠ .sA → k ≠ .sB → k ≠ .sC → k ≠ .sD → k ≠ .sE → k ≠ .sF → k ≠ .sQ → k ≠ .sFlag →
          s' k = s k) ∧
        s' .sA = [] ∧ s' .sB = [] ∧ s' .sC = ClmDFiniteLP.encodeNatΓ' (a * b) ∧
        s' .sD = [] ∧ s' .sE = es'.map .bit ∧ s' .sF = [] ∧
        s' .sQ = [] ∧ s' .sFlag = [] ∧ es'.length = M := by
    intro qs
    induction qs with
    | nil =>
      intro es acc s rA rB rC rD rE rF rQ rFl hlen hinv
      have hacc : acc = a * b := by simpa [bitsToNat] using hinv
      have hcond : Option.isSome (s .sQ).head? = false := by simp [rQ]
      exact ⟨es, s, (ExecIn.whileTop_false hcond).weaken (by simp), fun _ _ _ _ _ _ _ _ _ => rfl,
        rA, rB, hacc ▸ rC, rD, rE, rF, by simpa using rQ, rFl, by simpa using hlen⟩
    | cons q₀ qs' ih =>
      intro es acc s rA rB rC rD rE rF rQ rFl hlen hinv
      cases q₀ with
      | false =>
        have h1 := ExecIn.pop .sQ s
        let s₁ := upd s .sQ (s .sQ).tail
        have h2 := ExecIn.push .sE (.bit false) s₁
        let s₂ := upd s₁ .sE (.bit false :: s₁ .sE)
        have hsQ : s .sQ = .bit false :: qs'.map .bit := by simpa using rQ
        have hstep : ExecIn mulStep s s₂ 4 := by
          dsimp only [mulStep, seqList]
          exact (ExecIn.caseTop_cons hsQ (h1.seq (h2.seq (ExecIn.nop s₂)))).weaken (by omega)
        have hinv' : acc + bitsToNat qs' * bitsToNat (false :: es) = a * b := by
          simp only [bitsToNat, Bool.false_eq_true, ↓reduceIte, zero_add] at hinv ⊢; linarith
        obtain ⟨es', s', hr, hp, tA, tB, tC, tD, tE, tF, tQ, tFl, tel⟩ :=
          ih (false :: es) acc s₂ (by simp [s₂, s₁, rA]) (by simp [s₂, s₁, rB])
            (by simp [s₂, s₁, rC]) (by simp [s₂, s₁, rD]) (by simp [s₂, s₁, rE])
            (by simp [s₂, s₁, rF]) (by simp [s₂, s₁, rQ]) (by simp [s₂, s₁, rFl])
            (by simp at hlen ⊢; omega) hinv'
        refine ⟨es', s', (ExecIn.whileTop_true (by simp [rQ]) hstep hr).weaken ?_,
          ?_, tA, tB, tC, tD, tE, tF, tQ, tFl, tel⟩
        · simp only [List.length_cons, Nat.succ_mul]; omega
        · intro k h1 h2 h3 h4 h5 h6 h7 h8
          rw [hp k h1 h2 h3 h4 h5 h6 h7 h8]; simp [s₂, s₁, h5, h7]
      | true =>
        have h1 := ExecIn.pop .sQ s
        let s₁ := upd s .sQ (s .sQ).tail
        have h2 := copyStk_spec (src := .sE) (dst := .sB) (tmp := .sF)
          (by decide) (by decide) (by decide) s₁ (by simp [s₁, rF])
        let s₂ := upd s₁ .sB (s₁ .sE ++ s₁ .sB)
        have h3 := moveStk_spec (src := .sC) (dst := .sA) (tmp := .sF)
          (by decide) (by decide) (by decide) s₂ (by simp [s₂, s₁, rF])
        let s₃ := upd (upd s₂ .sC []) .sA (s₂ .sC ++ s₂ .sA)
        have h4 := addNat_bits_spec (Computability.encodeNat acc) es s₃
          (by simp [s₃, s₂, s₁, rC, rA, ClmDFiniteLP.encodeNatΓ'])
          (by simp [s₃, s₂, s₁, rE, rB])
          (by simp [s₃]) (by simp [s₃, s₂, s₁, rD]) (by simp [s₃, s₂, s₁, rFl])
        let s₄ := upd (upd (upd s₃ .sA []) .sB []) .sC
          (ClmDFiniteLP.encodeNatΓ' (bitsToNat (Computability.encodeNat acc) + bitsToNat es))
        have h5 := ExecIn.push .sE (.bit false) s₄
        let s₅ := upd s₄ .sE (.bit false :: s₄ .sE)
        have hacc_le : acc.size ≤ M :=
          (nat_size_mono (by omega : acc ≤ a * b)).trans (nat_size_mul_le a b)
        have hes_le : es.length ≤ M := by omega
        have hsQ : s .sQ = .bit true :: qs'.map .bit := by simpa using rQ
        have hstep : ExecIn mulStep s s₅ (50 * M + 25) := by
          dsimp only [mulStep, seqList]
          refine (ExecIn.caseTop_cons hsQ
            (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (ExecIn.nop s₅))))))).weaken ?_
          simp only [s₁, s₂, upd_ne _ (show VMStk.sE ≠ .sQ by decide),
            upd_ne _ (show VMStk.sC ≠ .sB by decide), upd_ne _ (show VMStk.sC ≠ .sQ by decide),
            rE, rC, List.length_map, encodeNatΓ'_length, encodeNat_length]
          omega
        have hinv' : (acc + bitsToNat es) + bitsToNat qs' * bitsToNat (false :: es) = a * b := by
          simp only [bitsToNat, ↓reduceIte, Bool.false_eq_true, zero_add] at hinv ⊢; linarith
        obtain ⟨es', s', hr, hp, tA, tB, tC, tD, tE, tF, tQ, tFl, tel⟩ :=
          ih (false :: es) (acc + bitsToNat es) s₅
            (by simp [s₅, s₄]) (by simp [s₅, s₄])
            (by simp [s₅, s₄, bitsToNat_encodeNat])
            (by simp [s₅, s₄, s₃, s₂, s₁, rD])
            (by simp [s₅, s₄, s₃, s₂, s₁, rE])
            (by simp [s₅, s₄, s₃, s₂, s₁, rF])
            (by simp [s₅, s₄, s₃, s₂, s₁, rQ])
            (by simp [s₅, s₄, s₃, s₂, s₁, rFl])
            (by simp at hlen ⊢; omega) hinv'
        refine ⟨es', s', (ExecIn.whileTop_true (by simp [rQ]) hstep hr).weaken ?_,
          ?_, tA, tB, tC, tD, tE, tF, tQ, tFl, tel⟩
        · simp only [List.length_cons, Nat.succ_mul]; omega
        · intro k k1 k2 k3 k4 k5 k6 k7 k8
          rw [hp k k1 k2 k3 k4 k5 k6 k7 k8]
          simp [s₅, s₄, s₃, s₂, s₁, k1, k2, k3, k5, k7]
  have h1 := moveStk_spec (src := .sA) (dst := .sQ) (tmp := .sF)
    (by decide) (by decide) (by decide) s hF
  let s₁ := upd (upd s .sA []) .sQ (s .sA ++ s .sQ)
  have h2 := moveStk_spec (src := .sB) (dst := .sE) (tmp := .sF)
    (by decide) (by decide) (by decide) s₁ (by simp [s₁, hF])
  let s₂ := upd (upd s₁ .sB []) .sE (s₁ .sB ++ s₁ .sE)
  obtain ⟨es', s₃, h3, hp3, tA, tB, tC, tD, tE, tF, tQ, tFl, tel⟩ :=
    hloop (Computability.encodeNat a) (Computability.encodeNat b) 0 s₂
      (by simp [s₂, s₁]) (by simp [s₂])
      (by simp [s₂, s₁, hC, encodeNatΓ'_zero]) (by simp [s₂, s₁, hD])
      (by simp [s₂, s₁, hB, hE, ClmDFiniteLP.encodeNatΓ']) (by simp [s₂, s₁, hF])
      (by simp [s₂, s₁, hA, hQ, ClmDFiniteLP.encodeNatΓ']) (by simp [s₂, s₁, hFl])
      (by simp [encodeNat_length, M]; omega) (by simp [bitsToNat_encodeNat])
  have h4 := drain_spec .sE s₃
  let s₄ := upd s₃ .sE []
  have h5 := ExecIn.nop s₄
  refine ((h1.seq (h2.seq (h3.seq (h4.seq h5)))).eq_out ?_).weaken ?_
  · funext k
    by_cases kC : k = .sC
    · subst kC; simp [s₄, tC]
    · by_cases kB : k = .sB
      · subst kB; simp [s₄, tB]
      · by_cases kA : k = .sA
        · subst kA; simp [s₄, tA]
        · by_cases kE : k = .sE
          · subst kE; simp [s₄, hE]
          · by_cases kD : k = .sD
            · subst kD; simp [s₄, tD, hD]
            · by_cases kF : k = .sF
              · subst kF; simp [s₄, tF, hF]
              · by_cases kQ : k = .sQ
                · subst kQ; simp [s₄, tQ, hQ]
                · by_cases kFl : k = .sFlag
                  · subst kFl; simp [s₄, tFl, hFl]
                  · simp [s₄, kE, kC, hp3 k kA kB kC kD kE kF kQ kFl, s₂, s₁, kA, kB, kQ]
  · simp only [s₁, upd_ne _ (show VMStk.sB ≠ .sQ by decide),
      upd_ne _ (show VMStk.sB ≠ .sA by decide), hA, hB, tE, List.length_map,
      encodeNatΓ'_length, encodeNat_length, tel]
    dsimp only [M]
    nlinarith

/-! ### 4e. Division and Remainder (`divModNat`) -/

private def divModLtBranch : Cmd VMStk :=
  seqList [.pop .sFlag, drain .sA, drain .sB, .push .sQ (.bit false)]

private def divModGeBranch : Cmd VMStk :=
  seqList [.pop .sFlag, drain .sRem, subNat, moveStk .sC .sRem .sD, .push .sQ (.bit true)]

private def divModStep : Cmd VMStk :=
  seqList
    [ moveOne .sARev .sRem,
      normNat .sRem .sC,
      copyStk .sRem .sA .sC,
      copyStk .sF .sB .sC,
      cmpNat,
      .caseTop .sFlag divModGeBranch (fun
        | .bit false => divModLtBranch
        | _ => divModGeBranch) ]

/-- Divide `sA` by `sB` (consuming both), writing `a / b` to `sC` and `a % b` to `sD`
(with `a / 0 = 0`, `a % 0 = a`), using empty `sE, sF, sQ, sRem, sARev, sFlag`. -/
def divModNat : Cmd VMStk :=
  .caseTop .sB
    (moveStk .sA .sD .sF)
    (fun _ => seqList
      [ revMove .sA .sARev,
        moveStk .sB .sF .sC,
        .whileTop .sARev Option.isSome divModStep,
        drain .sF,
        normNat .sQ .sA,
        moveStk .sQ .sC .sA,
        moveStk .sRem .sD .sA ])

private lemma divModGeBranch_spec (b r₁ : ℕ) (qs ar' : List Bool) (fl : List Γ')
    (hge : b ≤ r₁) (hfl : fl.length ≤ 1) (s : Stk VMStk)
    (hA : s .sA = ClmDFiniteLP.encodeNatΓ' r₁) (hB : s .sB = ClmDFiniteLP.encodeNatΓ' b)
    (hC : s .sC = []) (hD : s .sD = [])
    (_hF : s .sF = ClmDFiniteLP.encodeNatΓ' b) (hQ : s .sQ = qs.map .bit)
    (hR : s .sRem = ClmDFiniteLP.encodeNatΓ' r₁) (_hAR : s .sARev = ar'.map .bit)
    (hFl : s .sFlag = fl) :
    ExecIn divModGeBranch s
      (upd (upd (upd (upd (upd (upd s .sA []) .sB []) .sFlag []) .sC [])
        .sRem (ClmDFiniteLP.encodeNatΓ' (r₁ - b))) .sQ ((true :: qs).map .bit))
      (2 * r₁.size + 15 * (r₁.size + b.size + 1) + 8 * (r₁ - b).size + 6) := by
  have hfl_tail : fl.tail = [] := by cases fl with | nil => rfl | cons _ t => cases t <;> simp at hfl ⊢
  let u₁ := upd s .sFlag []
  have g1 : ExecIn (.pop .sFlag) s u₁ 1 := (ExecIn.pop .sFlag s).eq_out (by simp [u₁, hFl, hfl_tail])
  let u₂ := upd u₁ .sRem []
  have g2 : ExecIn (drain .sRem) u₁ u₂ (2 * r₁.size + 1) := by
    have h := drain_spec .sRem u₁
    have hlen : (u₁ .sRem).length = r₁.size := by simp [u₁, hR, encodeNatΓ'_length]
    rwa [hlen] at h
  let u₃ := upd (upd (upd u₂ .sA []) .sB []) .sC (ClmDFiniteLP.encodeNatΓ' (r₁ - b))
  have g3 : ExecIn subNat u₂ u₃ (15 * (r₁.size + b.size + 1)) :=
    subNat_spec hge u₂ (by simp [u₂, u₁, hA]) (by simp [u₂, u₁, hB])
      (by simp [u₂, u₁, hC]) (by simp [u₂, u₁, hD]) (by simp [u₂, u₁])
  let u₄ := upd (upd u₃ .sC []) .sRem (ClmDFiniteLP.encodeNatΓ' (r₁ - b))
  have g4 : ExecIn (moveStk .sC .sRem .sD) u₃ u₄ (8 * (r₁ - b).size + 2) := by
    have h := moveStk_spec (src := .sC) (dst := .sRem) (tmp := .sD)
      (by decide) (by decide) (by decide) u₃ (by simp [u₃, u₂, u₁, hD])
    refine (h.eq_out (by simp [u₄, u₃, u₂])).weaken ?_
    simp [u₃, encodeNatΓ'_length]
  let u₅ := upd u₄ .sQ ((true :: qs).map .bit)
  have g5 : ExecIn (.push .sQ (.bit true)) u₄ u₅ 1 :=
    (ExecIn.push .sQ (.bit true) u₄).eq_out (by simp [u₅, u₄, u₃, u₂, u₁, hQ])
  dsimp only [divModGeBranch, seqList]
  refine ((g1.seq (g2.seq (g3.seq (g4.seq (g5.seq (ExecIn.nop u₅)))))).eq_out ?_).weaken (by omega)
  funext k; cases k <;> simp [u₅, u₄, u₃, u₂, u₁]

private lemma divModLtBranch_spec (b r₁ : ℕ) (qs : List Bool) (s : Stk VMStk)
    (hA : s .sA = ClmDFiniteLP.encodeNatΓ' r₁) (hB : s .sB = ClmDFiniteLP.encodeNatΓ' b)
    (hQ : s .sQ = qs.map .bit) (hFl : s .sFlag = [.bit false]) :
    ExecIn divModLtBranch s
      (upd (upd (upd (upd s .sFlag []) .sA []) .sB []) .sQ ((false :: qs).map .bit))
      (2 * r₁.size + 2 * b.size + 5) := by
  let u₁ := upd s .sFlag []
  have g1 : ExecIn (.pop .sFlag) s u₁ 1 := (ExecIn.pop .sFlag s).eq_out (by simp [u₁, hFl])
  let u₂ := upd u₁ .sA []
  have g2 : ExecIn (drain .sA) u₁ u₂ (2 * r₁.size + 1) := by
    have h := drain_spec .sA u₁
    have hlen : (u₁ .sA).length = r₁.size := by simp [u₁, hA, encodeNatΓ'_length]
    rwa [hlen] at h
  let u₃ := upd u₂ .sB []
  have g3 : ExecIn (drain .sB) u₂ u₃ (2 * b.size + 1) := by
    have h := drain_spec .sB u₂
    have hlen : (u₂ .sB).length = b.size := by simp [u₂, u₁, hB, encodeNatΓ'_length]
    rwa [hlen] at h
  let u₄ := upd u₃ .sQ ((false :: qs).map .bit)
  have g4 : ExecIn (.push .sQ (.bit false)) u₃ u₄ 1 :=
    (ExecIn.push .sQ (.bit false) u₃).eq_out (by simp [u₄, u₃, u₂, u₁, hQ])
  dsimp only [divModLtBranch, seqList]
  exact (g1.seq (g2.seq (g3.seq (g4.seq (ExecIn.nop u₄))))).weaken (by omega)

private lemma divModStep_spec (b r : ℕ) (x : Bool) (ar' qs : List Bool) (hrb : r < b)
    (s : Stk VMStk)
    (rA : s .sA = []) (rB : s .sB = []) (rC : s .sC = []) (rD : s .sD = []) (rE : s .sE = [])
    (rF : s .sF = ClmDFiniteLP.encodeNatΓ' b) (rQ : s .sQ = qs.map .bit)
    (rR : s .sRem = ClmDFiniteLP.encodeNatΓ' r) (rAR : s .sARev = (x :: ar').map .bit)
    (rFl : s .sFlag = []) :
    let r₁ := boolNat x + 2 * r
    ∃ (qbit : Bool) (r' : ℕ),
      ExecIn divModStep s
        (upd (upd (upd s .sARev (ar'.map .bit)) .sRem (ClmDFiniteLP.encodeNatΓ' r'))
          .sQ ((qbit :: qs).map .bit))
        (120 * b.size + 115) ∧
      r' < b ∧ boolNat qbit * b + r' = r₁ := by
  dsimp only
  let r₁ := boolNat x + 2 * r
  have hr_bits : bitsToNat (x :: Computability.encodeNat r) = r₁ := by
    simp [r₁, bitsToNat, bitsToNat_encodeNat, boolNat]
  have hr_sz : r.size ≤ b.size := nat_size_mono hrb.le
  have hr₁_lt2b : r₁ < 2 * b := by cases x <;> simp [r₁, boolNat] <;> omega
  have hr₁_sz : r₁.size ≤ b.size + 1 :=
    Nat.size_le.mpr (by have := Nat.lt_size_self b; rw [pow_succ']; omega)
  let s₁ := upd (upd s .sARev (ar'.map .bit)) .sRem ((x :: Computability.encodeNat r).map .bit)
  have h1 : ExecIn (moveOne .sARev .sRem) s s₁ 3 :=
    (moveOne_cons (src := .sARev) (dst := .sRem) (by decide) s (.bit x) (ar'.map .bit)
      (by simpa using rAR)).eq_out (by simp [s₁, rR, ClmDFiniteLP.encodeNatΓ'])
  let s₂ := upd s₁ .sRem (ClmDFiniteLP.encodeNatΓ' r₁)
  have h2 : ExecIn (normNat .sRem .sC) s₁ s₂ (10 * (r.size + 1) + 3) := by
    have h := normNat_spec (k := .sRem) (tmp := .sC) (by decide) s₁
      (x :: Computability.encodeNat r) (by simp [s₁]) (by simp [s₁, rC])
    refine (h.eq_out (by simp [s₂, hr_bits])).weaken ?_
    simp [encodeNat_length]
  let s₃ := upd s₂ .sA (ClmDFiniteLP.encodeNatΓ' r₁)
  have h3 : ExecIn (copyStk .sRem .sA .sC) s₂ s₃ (9 * r₁.size + 2) := by
    have h := copyStk_spec (src := .sRem) (dst := .sA) (tmp := .sC)
      (by decide) (by decide) (by decide) s₂ (by simp [s₂, s₁, rC])
    refine (h.eq_out (by simp [s₃, s₂, s₁, rA])).weaken ?_
    simp [s₂, encodeNatΓ'_length]
  let s₄ := upd s₃ .sB (ClmDFiniteLP.encodeNatΓ' b)
  have h4 : ExecIn (copyStk .sF .sB .sC) s₃ s₄ (9 * b.size + 2) := by
    have h := copyStk_spec (src := .sF) (dst := .sB) (tmp := .sC)
      (by decide) (by decide) (by decide) s₃ (by simp [s₃, s₂, s₁, rC])
    refine (h.eq_out (by simp [s₄, s₃, s₂, s₁, rF, rB])).weaken ?_
    simp [s₃, s₂, s₁, rF, encodeNatΓ'_length]
  let fl := if r₁ < b then [.bit false] else if b < r₁ then [.bit true] else ([] : List Γ')
  let s₅ := upd s₄ .sFlag fl
  have h5 : ExecIn cmpNat s₄ s₅ (15 * (r₁.size + b.size + 1)) :=
    cmpNat_spec r₁ b s₄ (by simp [s₄, s₃]) (by simp [s₄])
      (by simp [s₄, s₃, s₂, s₁, rD]) (by simp [s₄, s₃, s₂, s₁, rE]) (by simp [s₄, s₃, s₂, s₁, rFl])
  rcases lt_trichotomy r₁ b with hlt | heq | hgt
  · have hs5F : s₅ .sFlag = [.bit false] := by simp [s₅, fl, hlt]
    have h6 := divModLtBranch_spec b r₁ qs s₅ (by simp [s₅, s₄, s₃]) (by simp [s₅, s₄])
      (by simp [s₅, s₄, s₃, s₂, s₁, rQ]) hs5F
    refine ⟨false, r₁, ?_, hlt, by simp [boolNat, r₁]⟩
    dsimp only [divModStep, seqList]
    refine ((h1.seq (h2.seq (h3.seq (h4.seq (h5.seq
      ((ExecIn.caseTop_cons hs5F h6).seq (ExecIn.nop _))))))).eq_out ?_).weaken (by omega)
    funext k; cases k <;> simp [s₅, s₄, s₃, s₂, s₁, rA, rB, rFl]
  · have hge : b ≤ r₁ := heq.symm.le
    have hs5F : s₅ .sFlag = [] := by simp [s₅, fl, heq]
    have h6 := divModGeBranch_spec b r₁ qs ar' [] hge (by simp) s₅
      (by simp [s₅, s₄, s₃]) (by simp [s₅, s₄]) (by simp [s₅, s₄, s₃, s₂, s₁, rC])
      (by simp [s₅, s₄, s₃, s₂, s₁, rD]) (by simp [s₅, s₄, s₃, s₂, s₁, rF])
      (by simp [s₅, s₄, s₃, s₂, s₁, rQ]) (by simp [s₅, s₄, s₃, s₂])
      (by simp [s₅, s₄, s₃, s₂, s₁]) hs5F
    have hsub_sz : (r₁ - b).size ≤ b.size := nat_size_mono (by omega)
    refine ⟨true, r₁ - b, ?_, by omega, by change 1 * b + (r₁ - b) = r₁; omega⟩
    dsimp only [divModStep, seqList]
    refine ((h1.seq (h2.seq (h3.seq (h4.seq (h5.seq
      ((ExecIn.caseTop_nil hs5F h6).seq (ExecIn.nop _))))))).eq_out ?_).weaken (by omega)
    funext k; cases k <;> simp [s₅, s₄, s₃, s₂, s₁, rA, rB, rC, rFl]
  · have hge : b ≤ r₁ := hgt.le
    have hs5F : s₅ .sFlag = [.bit true] := by simp [s₅, fl, Nat.not_lt.mpr hge, hgt]
    have h6 := divModGeBranch_spec b r₁ qs ar' [.bit true] hge (by simp) s₅
      (by simp [s₅, s₄, s₃]) (by simp [s₅, s₄]) (by simp [s₅, s₄, s₃, s₂, s₁, rC])
      (by simp [s₅, s₄, s₃, s₂, s₁, rD]) (by simp [s₅, s₄, s₃, s₂, s₁, rF])
      (by simp [s₅, s₄, s₃, s₂, s₁, rQ]) (by simp [s₅, s₄, s₃, s₂])
      (by simp [s₅, s₄, s₃, s₂, s₁]) hs5F
    have hsub_sz : (r₁ - b).size ≤ b.size := nat_size_mono (by omega)
    refine ⟨true, r₁ - b, ?_, by omega, by change 1 * b + (r₁ - b) = r₁; omega⟩
    dsimp only [divModStep, seqList]
    refine ((h1.seq (h2.seq (h3.seq (h4.seq (h5.seq
      ((ExecIn.caseTop_cons hs5F h6).seq (ExecIn.nop _))))))).eq_out ?_).weaken (by omega)
    funext k; cases k <;> simp [s₅, s₄, s₃, s₂, s₁, rA, rB, rC, rFl]

lemma divModNat_spec (a b : ℕ) (s : Stk VMStk)
    (hA : s .sA = ClmDFiniteLP.encodeNatΓ' a)
    (hB : s .sB = ClmDFiniteLP.encodeNatΓ' b)
    (hC : s .sC = []) (hD : s .sD = []) (hE : s .sE = []) (hF : s .sF = [])
    (hQ : s .sQ = []) (hRem : s .sRem = []) (hAR : s .sARev = []) (hFl : s .sFlag = []) :
    ExecIn divModNat s
      (upd (upd (upd (upd s .sA []) .sB []) .sC (ClmDFiniteLP.encodeNatΓ' (a / b)))
        .sD (ClmDFiniteLP.encodeNatΓ' (a % b)))
      (200 * (a.size + 1) * (a.size + b.size + 1) + 1) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have h1 := moveStk_spec (src := .sA) (dst := .sD) (tmp := .sF)
      (by decide) (by decide) (by decide) s hF
    have hB0 : s .sB = [] := by simpa [encodeNatΓ'_zero] using hB
    refine ((ExecIn.caseTop_nil hB0 h1).eq_out ?_).weaken ?_
    · funext k; cases k <;> simp [hA, hB, hC, hD, encodeNatΓ'_zero]
    · simp [hA, encodeNatΓ'_length]; nlinarith
  · have hB_ne : s .sB ≠ [] := by rw [hB, ne_eq, encodeNatΓ'_eq_nil_iff]; omega
    obtain ⟨bhd, btl, hB_cons⟩ := List.exists_cons_of_ne_nil hB_ne
    have hloop : ∀ (ar qs : List Bool) (r : ℕ) (s : Stk VMStk),
        s .sA = [] → s .sB = [] → s .sC = [] → s .sD = [] → s .sE = [] →
        s .sF = ClmDFiniteLP.encodeNatΓ' b → s .sQ = qs.map .bit →
        s .sRem = ClmDFiniteLP.encodeNatΓ' r → s .sARev = ar.map .bit → s .sFlag = [] →
        r < b → qs.length + ar.length = a.size →
        (bitsToNat qs * b + r) * 2 ^ ar.length + bitsToNat ar.reverse = a →
        ∃ (qs' : List Bool) (r' : ℕ),
          ExecIn (.whileTop .sARev Option.isSome divModStep) s
            (upd (upd (upd s .sARev []) .sRem (ClmDFiniteLP.encodeNatΓ' r')) .sQ (qs'.map .bit))
            (ar.length * (120 * b.size + 120) + 1) ∧
          r' < b ∧ qs'.length = a.size ∧ bitsToNat qs' * b + r' = a := by
      intro ar
      induction ar with
      | nil =>
        intro qs r s _ _ _ _ _ _ rQ rR rAR _ hrb hlen hinv
        have hcond : Option.isSome (s .sARev).head? = false := by simp [rAR]
        have hnil : s .sARev = [] := by simpa using rAR
        refine ⟨qs, r, ((ExecIn.whileTop_false hcond).eq_out ?_).weaken (by simp),
          hrb, by simpa using hlen, by simpa [bitsToNat] using hinv⟩
        funext k; cases k <;> simp [hnil, rR, rQ]
      | cons x ar' ih =>
        intro qs r s rA rB rC rD rE rF rQ rR rAR rFl hrb hlen hinv
        obtain ⟨qbit, r', hstep, hr'b, hr'eq⟩ :=
          divModStep_spec b r x ar' qs hrb s rA rB rC rD rE rF rQ rR rAR rFl
        let s₁ := upd (upd (upd s .sARev (ar'.map .bit)) .sRem (ClmDFiniteLP.encodeNatΓ' r'))
          .sQ ((qbit :: qs).map .bit)
        have hinv' : (bitsToNat (qbit :: qs) * b + r') * 2 ^ ar'.length + bitsToNat ar'.reverse = a := by
          rw [List.reverse_cons, bitsToNat_append, bitsToNat, List.length_reverse] at hinv
          have hqb : bitsToNat (qbit :: qs) * b + r' = 2 * (bitsToNat qs * b + r) + boolNat x := by
            cases qbit <;> simp [bitsToNat, boolNat] at hr'eq ⊢ <;> linarith
          rw [hqb, ← hinv]
          simp only [List.length_cons, pow_succ', boolNat, bitsToNat]
          ring
        obtain ⟨qs', r'', hr, trb, tlen, tinv⟩ :=
          ih (qbit :: qs) r' s₁ (by simp [s₁, rA]) (by simp [s₁, rB]) (by simp [s₁, rC])
            (by simp [s₁, rD]) (by simp [s₁, rE]) (by simp [s₁, rF]) (by simp [s₁])
            (by simp [s₁]) (by simp [s₁]) (by simp [s₁, rFl]) hr'b
            (by simp at hlen ⊢; omega) hinv'
        have hcond : Option.isSome (s .sARev).head? = true := by simp [rAR]
        refine ⟨qs', r'', ((ExecIn.whileTop_true hcond hstep hr).eq_out ?_).weaken ?_,
          trb, tlen, tinv⟩
        · funext k; cases k <;> simp [s₁]
        · simp only [List.length_cons, Nat.succ_mul]; omega
    let s₁ := upd (upd s .sA []) .sARev ((Computability.encodeNat a).reverse.map .bit)
    have h1 : ExecIn (revMove .sA .sARev) s s₁ (4 * a.size + 1) := by
      have h := revMove_spec (src := .sA) (dst := .sARev) (by decide) s
      refine (h.eq_out (by simp [s₁, hA, hAR, ClmDFiniteLP.encodeNatΓ', List.map_reverse])).weaken ?_
      simp [hA, encodeNatΓ'_length]
    let s₂ := upd (upd s₁ .sB []) .sF (ClmDFiniteLP.encodeNatΓ' b)
    have h2 : ExecIn (moveStk .sB .sF .sC) s₁ s₂ (8 * b.size + 2) := by
      have h := moveStk_spec (src := .sB) (dst := .sF) (tmp := .sC)
        (by decide) (by decide) (by decide) s₁ (by simp [s₁, hC])
      refine (h.eq_out (by simp [s₂, s₁, hB, hF])).weaken ?_
      simp [s₁, hB, encodeNatΓ'_length]
    obtain ⟨qs', r', h3, trb, tlen, tinv⟩ :=
      hloop (Computability.encodeNat a).reverse [] 0 s₂
        (by simp [s₂, s₁]) (by simp [s₂]) (by simp [s₂, s₁, hC]) (by simp [s₂, s₁, hD])
        (by simp [s₂, s₁, hE]) (by simp [s₂]) (by simp [s₂, s₁, hQ])
        (by simp [s₂, s₁, hRem, encodeNatΓ'_zero]) (by simp [s₂, s₁])
        (by simp [s₂, s₁, hFl]) hb (by simp [encodeNat_length])
        (by simp [bitsToNat, bitsToNat_encodeNat])
    let s₃ := upd (upd (upd s₂ .sARev []) .sRem (ClmDFiniteLP.encodeNatΓ' r')) .sQ (qs'.map .bit)
    have hq_eq : bitsToNat qs' = a / b := by
      rw [← tinv, Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt trb, Nat.add_zero]
    have hr_eq : r' = a % b := by
      rw [← tinv, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt trb]
    let s₄ := upd s₃ .sF []
    have h4 : ExecIn (drain .sF) s₃ s₄ (2 * b.size + 1) := by
      have h := drain_spec .sF s₃
      have hlen : (s₃ .sF).length = b.size := by simp [s₃, s₂, encodeNatΓ'_length]
      rwa [hlen] at h
    let s₅ := upd s₄ .sQ (ClmDFiniteLP.encodeNatΓ' (a / b))
    have h5 : ExecIn (normNat .sQ .sA) s₄ s₅ (10 * a.size + 3) := by
      have h := normNat_spec (k := .sQ) (tmp := .sA) (by decide) s₄ qs'
        (by simp [s₄, s₃]) (by simp [s₄, s₃, s₂, s₁])
      refine (h.eq_out (by simp [s₅, hq_eq])).weaken (by omega)
    let s₆ := upd (upd s₅ .sQ []) .sC (ClmDFiniteLP.encodeNatΓ' (a / b))
    have h6 : ExecIn (moveStk .sQ .sC .sA) s₅ s₆ (8 * (a / b).size + 2) := by
      have h := moveStk_spec (src := .sQ) (dst := .sC) (tmp := .sA)
        (by decide) (by decide) (by decide) s₅ (by simp [s₅, s₄, s₃, s₂, s₁])
      refine (h.eq_out (by simp [s₆, s₅, s₄, s₃, s₂, s₁, hC])).weaken ?_
      simp [s₅, encodeNatΓ'_length]
    let s₇ := upd (upd s₆ .sRem []) .sD (ClmDFiniteLP.encodeNatΓ' (a % b))
    have h7 : ExecIn (moveStk .sRem .sD .sA) s₆ s₇ (8 * (a % b).size + 2) := by
      have h := moveStk_spec (src := .sRem) (dst := .sD) (tmp := .sA)
        (by decide) (by decide) (by decide) s₆ (by simp [s₆, s₅, s₄, s₃, s₂, s₁])
      refine (h.eq_out (by simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, hD, hr_eq])).weaken ?_
      simp [s₆, s₅, s₄, s₃, hr_eq, encodeNatΓ'_length]
    have hdiv_sz : (a / b).size ≤ a.size := nat_size_mono (Nat.div_le_self a b)
    have hmod_sz : (a % b).size ≤ b.size := nat_size_mono (Nat.mod_lt a hb).le
    dsimp only [divModNat, seqList]
    refine ((ExecIn.caseTop_cons hB_cons
      (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (ExecIn.nop s₇))))))))).eq_out
      ?_).weaken ?_
    · funext k; cases k <;> simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, hF, hQ, hRem, hAR]
    · simp only [List.length_reverse, encodeNat_length]; nlinarith

/-! ## 5. Signed Integer Operations (`execBinOp`) -/

/-- Constant factor in the quadratic step bound of `execBinOp_spec`. -/
def execBinOpConst : ℕ := 500

private def signedVal (sign : Bool) (n : ℕ) : ℤ :=
  if sign then (n : ℤ) else -(n : ℤ)

private lemma encodeInt_signedVal (sign : Bool) (n : ℕ) :
    ClmDFiniteLP.encodeInt (signedVal sign n) =
      .bit (if n = 0 then true else sign) :: ClmDFiniteLP.encodeNatΓ' n := by
  cases sign with
  | true => simp [signedVal, ClmDFiniteLP.encodeInt]
  | false =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [signedVal, ClmDFiniteLP.encodeInt]
    · simp [signedVal, ClmDFiniteLP.encodeInt, Nat.ne_of_gt hn]

private lemma signedVal_self (z : ℤ) : signedVal (decide (0 ≤ z)) z.natAbs = z := by
  cases z with
  | ofNat n => simp [signedVal]
  | negSucc n => simp [signedVal]; omega

private def attachSign (sign : Bool) : Cmd VMStk :=
  .caseTop .sC (.push .sC (.bit true)) (fun _ => .push .sC (.bit sign))

private lemma attachSign_spec (sign : Bool) (n : ℕ) (s : Stk VMStk)
    (hC : s .sC = ClmDFiniteLP.encodeNatΓ' n) :
    ExecIn (attachSign sign) s (upd s .sC (ClmDFiniteLP.encodeInt (signedVal sign n))) 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnil : s .sC = [] := by simpa [encodeNatΓ'_zero] using hC
    dsimp only [attachSign]
    refine (ExecIn.caseTop_nil hnil (ExecIn.push .sC (.bit true) s)).eq_out ?_
    simp [hnil, encodeInt_signedVal, encodeNatΓ'_zero]
  · have hne : s .sC ≠ [] := by rw [hC, ne_eq, encodeNatΓ'_eq_nil_iff]; omega
    obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
    dsimp only [attachSign]
    refine (ExecIn.caseTop_cons hcons (ExecIn.push .sC (.bit sign) s)).eq_out ?_
    simp [hC, encodeInt_signedVal, Nat.ne_of_gt hn]

private def swapAB : Cmd VMStk :=
  seqList [revMove .sA .sD, revMove .sB .sE, revMove .sD .sB, revMove .sE .sA]

private lemma swapAB_spec (s : Stk VMStk) (hD : s .sD = []) (hE : s .sE = []) :
    ExecIn swapAB s (upd (upd s .sA (s .sB)) .sB (s .sA))
      (8 * ((s .sA).length + (s .sB).length) + 5) := by
  have h1 := revMove_spec (src := .sA) (dst := .sD) (by decide) s
  let s₁ := upd (upd s .sA []) .sD ((s .sA).reverse ++ s .sD)
  have h2 := revMove_spec (src := .sB) (dst := .sE) (by decide) s₁
  let s₂ := upd (upd s₁ .sB []) .sE ((s₁ .sB).reverse ++ s₁ .sE)
  have h3 := revMove_spec (src := .sD) (dst := .sB) (by decide) s₂
  let s₃ := upd (upd s₂ .sD []) .sB ((s₂ .sD).reverse ++ s₂ .sB)
  have h4 := revMove_spec (src := .sE) (dst := .sA) (by decide) s₃
  let s₄ := upd (upd s₃ .sE []) .sA ((s₃ .sE).reverse ++ s₃ .sA)
  have h5 := ExecIn.nop s₄
  refine ((h1.seq (h2.seq (h3.seq (h4.seq h5)))).eq_out ?_).weaken ?_
  · funext k; cases k <;> simp [s₄, s₃, s₂, s₁, hD, hE]
  · simp [s₃, s₂, s₁, hD, hE]; omega

private def pushBoolInt (res : Bool) : Cmd VMStk :=
  if res then pushList .sC [.bit true, .bit true] else .push .sC (.bit true)

private lemma pushBoolInt_spec (res : Bool) (s : Stk VMStk) (hC : s .sC = []) :
    ExecIn (pushBoolInt res) s (upd s .sC (ClmDFiniteLP.encodeInt (if res then 1 else 0))) 3 := by
  cases res with
  | false =>
    simp only [pushBoolInt, Bool.false_eq_true, ↓reduceIte]
    refine ((ExecIn.push .sC (.bit true) s).weaken (Nat.le_succ_of_le (Nat.le_succ 1))).eq_out ?_
    simp [hC, ClmDFiniteLP.encodeInt, encodeNatΓ'_zero]
  | true =>
    exact (pushList_spec .sC [.bit true, .bit true] s).eq_out
      (by simp [hC, ClmDFiniteLP.encodeInt, ClmDFiniteLP.encodeNatΓ', encodeNat_one])

private def withSigns (f : Bool → Bool → Cmd VMStk) : Cmd VMStk :=
  .caseTop .sA .nop (fun
    | .bit sx => .seq (.pop .sA)
        (.caseTop .sB .nop (fun
          | .bit sy => .seq (.pop .sB) (f sx sy)
          | _ => .nop))
    | _ => .nop)

private def addSignedWith (sx sy : Bool) : Cmd VMStk :=
  if sx == sy then
    .seq addNat (attachSign sx)
  else
    .seq cmpNat
      (.caseTop .sFlag
        (.seq (.pop .sFlag) (.seq subNat (attachSign sx)))
        (fun
          | .bit false => .seq (.pop .sFlag) (.seq swapAB (.seq subNat (attachSign sy)))
          | _ => .seq (.pop .sFlag) (.seq subNat (attachSign sx))))

private lemma addSignedWith_spec (sx sy : Bool) (a b : ℕ) (s : Stk VMStk)
    (hA : s .sA = ClmDFiniteLP.encodeNatΓ' a)
    (hB : s .sB = ClmDFiniteLP.encodeNatΓ' b)
    (hC : s .sC = []) (hD : s .sD = []) (hE : s .sE = []) (hF : s .sFlag = []) :
    ExecIn (addSignedWith sx sy) s
      (upd (upd (upd s .sA []) .sB []) .sC
        (ClmDFiniteLP.encodeInt (signedVal sx a + signedVal sy b)))
      (40 * (a.size + b.size + 1) + 10) := by
  by_cases hsame : sx = sy
  · subst hsame
    simp only [addSignedWith, beq_self_eq_true, ↓reduceIte]
    have h1 := addNat_spec a b s hA hB hC hD hF
    let s₁ := upd (upd (upd s .sA []) .sB []) .sC (ClmDFiniteLP.encodeNatΓ' (a + b))
    have h2 := attachSign_spec sx (a + b) s₁ (by simp [s₁])
    have hval : signedVal sx a + signedVal sx b = signedVal sx (a + b) := by
      cases sx <;> simp [signedVal]
      omega
    refine ((h1.seq h2).eq_out ?_).weaken (by omega)
    funext k; cases k <;> simp [s₁, hval]
  · have hbeq : (sx == sy) = false := beq_false_of_ne hsame
    simp only [addSignedWith, hbeq, Bool.false_eq_true, ↓reduceIte]
    have h1 := cmpNat_spec a b s hA hB hD hE hF
    let s₁ := upd s .sFlag (if a < b then [.bit false] else if b < a then [.bit true] else [])
    have hge_branch : b ≤ a →
        ExecIn (.seq (.pop .sFlag) (.seq subNat (attachSign sx))) s₁
          (upd (upd (upd s .sA []) .sB []) .sC
            (ClmDFiniteLP.encodeInt (signedVal sx a + signedVal sy b)))
          (15 * (a.size + b.size + 1) + 3) := by
      intro hge
      have g1 := ExecIn.pop .sFlag s₁
      let u₁ := upd s₁ .sFlag (s₁ .sFlag).tail
      have hu1F : u₁ .sFlag = [] := by
        simp only [u₁, s₁, upd_self]; split_ifs <;> rfl
      have g2 := subNat_spec hge u₁ (by simp [u₁, s₁, hA]) (by simp [u₁, s₁, hB])
        (by simp [u₁, s₁, hC]) (by simp [u₁, s₁, hD]) hu1F
      let u₂ := upd (upd (upd u₁ .sA []) .sB []) .sC (ClmDFiniteLP.encodeNatΓ' (a - b))
      have g3 := attachSign_spec sx (a - b) u₂ (by simp [u₂])
      have hval : signedVal sx a + signedVal sy b = signedVal sx (a - b) := by
        cases sx <;> cases sy <;> simp [signedVal] at hsame ⊢ <;> omega
      refine ((g1.seq (g2.seq g3)).eq_out ?_).weaken (by omega)
      funext k; by_cases kC : k = .sC
      · subst kC; simp [u₂, hval]
      · by_cases kB : k = .sB
        · subst kB; simp [u₂]
        · by_cases kA : k = .sA
          · subst kA; simp [u₂]
          · by_cases kF : k = .sFlag
            · subst kF; simp [u₂, hu1F, hF]
            · simp [u₂, u₁, s₁, kC, kB, kA, kF]
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have g1 := ExecIn.pop .sFlag s₁
      let u₁ := upd s₁ .sFlag (s₁ .sFlag).tail
      have hu1F : u₁ .sFlag = [] := by simp [u₁, s₁, hlt]
      have g2 := swapAB_spec u₁ (by simp [u₁, s₁, hD]) (by simp [u₁, s₁, hE])
      let u₂ := upd (upd u₁ .sA (u₁ .sB)) .sB (u₁ .sA)
      have g3 := subNat_spec hlt.le u₂ (by simp [u₂, u₁, s₁, hB]) (by simp [u₂, u₁, s₁, hA])
        (by simp [u₂, u₁, s₁, hC]) (by simp [u₂, u₁, s₁, hD]) (by simp [u₂, hu1F])
      let u₃ := upd (upd (upd u₂ .sA []) .sB []) .sC (ClmDFiniteLP.encodeNatΓ' (b - a))
      have g4 := attachSign_spec sy (b - a) u₃ (by simp [u₃])
      have hval : signedVal sx a + signedVal sy b = signedVal sy (b - a) := by
        cases sx <;> cases sy <;> simp [signedVal] at hsame ⊢ <;> omega
      have hs1F : s₁ .sFlag = [.bit false] := by simp [s₁, hlt]
      refine ((h1.seq (ExecIn.caseTop_cons hs1F
        (g1.seq (g2.seq (g3.seq g4))))).eq_out ?_).weaken ?_
      · funext k; by_cases kC : k = .sC
        · subst kC; simp [u₃, hval]
        · by_cases kB : k = .sB
          · subst kB; simp [u₃]
          · by_cases kA : k = .sA
            · subst kA; simp [u₃]
            · by_cases kF : k = .sFlag
              · subst kF; simp [u₃, u₂, hu1F, hF]
              · simp [u₃, u₂, u₁, s₁, kC, kB, kA, kF]
      · simp [u₁, s₁, hA, hB, encodeNatΓ'_length]; omega
    · have hs1F : s₁ .sFlag = [] := by simp [s₁, heq]
      refine (h1.seq (ExecIn.caseTop_nil hs1F (hge_branch heq.symm.le))).weaken (by omega)
    · have hs1F : s₁ .sFlag = [.bit true] := by simp [s₁, Nat.not_lt.mpr hgt.le, hgt]
      refine (h1.seq (ExecIn.caseTop_cons hs1F (hge_branch hgt.le))).weaken (by omega)

private def cmpDrainBool (rLt rEq rGt : Bool) : Cmd VMStk :=
  seqList
    [ cmpNat, drain .sA, drain .sB,
      .caseTop .sFlag (pushBoolInt rEq) (fun
        | .bit false => .seq (.pop .sFlag) (pushBoolInt rLt)
        | _ => .seq (.pop .sFlag) (pushBoolInt rGt)) ]

private lemma cmpDrainBool_spec (a b : ℕ) (rLt rEq rGt : Bool) (s : Stk VMStk)
    (hA : s .sA = ClmDFiniteLP.encodeNatΓ' a) (hB : s .sB = ClmDFiniteLP.encodeNatΓ' b)
    (hC : s .sC = []) (hD : s .sD = []) (hE : s .sE = []) (hFl : s .sFlag = []) :
    let res := if a < b then rLt else if b < a then rGt else rEq
    ExecIn (cmpDrainBool rLt rEq rGt) s
      (upd (upd (upd s .sA []) .sB []) .sC (ClmDFiniteLP.encodeInt (if res then 1 else 0)))
      (20 * (a.size + b.size + 1) + 10) := by
  dsimp only
  let fl := if a < b then [.bit false] else if b < a then [.bit true] else ([] : List Γ')
  let s₁ := upd s .sFlag fl
  have h1 : ExecIn cmpNat s s₁ (15 * (a.size + b.size + 1)) := cmpNat_spec a b s hA hB hD hE hFl
  let s₂ := upd s₁ .sA []
  have h2 : ExecIn (drain .sA) s₁ s₂ (2 * a.size + 1) := by
    have h := drain_spec .sA s₁
    rwa [show (s₁ .sA).length = a.size by simp [s₁, hA, encodeNatΓ'_length]] at h
  let s₃ := upd s₂ .sB []
  have h3 : ExecIn (drain .sB) s₂ s₃ (2 * b.size + 1) := by
    have h := drain_spec .sB s₂
    rwa [show (s₂ .sB).length = b.size by simp [s₂, s₁, hB, encodeNatΓ'_length]] at h
  have hs₃C : s₃ .sC = [] := by simp [s₃, s₂, s₁, hC]
  rcases lt_trichotomy a b with hab | hab | hba
  · have hs3F : s₃ .sFlag = [.bit false] := by simp [s₃, s₂, s₁, fl, hab]
    let s₄ := upd s₃ .sFlag []
    have h4 : ExecIn (.pop .sFlag) s₃ s₄ 1 := (ExecIn.pop .sFlag s₃).eq_out (by simp [s₄, hs3F])
    have h5 := pushBoolInt_spec rLt s₄ (by simp [s₄, hs₃C])
    dsimp only [cmpDrainBool, seqList]
    refine ((h1.seq (h2.seq (h3.seq ((ExecIn.caseTop_cons hs3F
      (h4.seq h5)).seq (ExecIn.nop _))))).eq_out ?_).weaken (by omega)
    funext k; cases k <;> simp [s₄, s₃, s₂, s₁, hFl, hab]
  · have hs3F : s₃ .sFlag = [] := by simp [s₃, s₂, s₁, fl, hab]
    have h4 := pushBoolInt_spec rEq s₃ hs₃C
    dsimp only [cmpDrainBool, seqList]
    refine ((h1.seq (h2.seq (h3.seq ((ExecIn.caseTop_nil hs3F h4).seq
      (ExecIn.nop _))))).eq_out ?_).weaken (by omega)
    funext k; cases k <;> simp [s₃, s₂, s₁, fl, hFl, hab]
  · have hs3F : s₃ .sFlag = [.bit true] := by simp [s₃, s₂, s₁, fl, Nat.not_lt.mpr hba.le, hba]
    let s₄ := upd s₃ .sFlag []
    have h4 : ExecIn (.pop .sFlag) s₃ s₄ 1 := (ExecIn.pop .sFlag s₃).eq_out (by simp [s₄, hs3F])
    have h5 := pushBoolInt_spec rGt s₄ (by simp [s₄, hs₃C])
    dsimp only [cmpDrainBool, seqList]
    refine ((h1.seq (h2.seq (h3.seq ((ExecIn.caseTop_cons hs3F
      (h4.seq h5)).seq (ExecIn.nop _))))).eq_out ?_).weaken (by omega)
    funext k; cases k <;> simp [s₄, s₃, s₂, s₁, hFl, Nat.not_lt.mpr hba.le, hba]

private def ltSignedWith (sx sy : Bool) : Cmd VMStk :=
  match sx, sy with
  | false, true => seqList [drain .sA, drain .sB, pushBoolInt true]
  | true, false => seqList [drain .sA, drain .sB, pushBoolInt false]
  | true, true => cmpDrainBool true false false
  | false, false => cmpDrainBool false false true

private def eqSignedWith (sx sy : Bool) : Cmd VMStk :=
  if sx == sy then cmpDrainBool false true false
  else seqList [drain .sA, drain .sB, pushBoolInt false]

private def mulSigned : Cmd VMStk :=
  seqList
    [ moveOne .sA .sSignA,
      moveOne .sB .sSignB,
      mulNat,
      .caseTop .sSignA .nop (fun
        | .bit sx => .seq (.pop .sSignA) (.caseTop .sSignB .nop (fun
            | .bit sy => .seq (.pop .sSignB) (attachSign (sx == sy))
            | _ => .nop))
        | _ => .nop) ]

/-- Execute a binary integer operation `op` on `sA = encodeInt x` and `sB = encodeInt y`,
consuming both operands and writing `encodeInt (op.eval x y)` to `sC`. -/
def execBinOp : BinOp → Cmd VMStk
  | .add => withSigns addSignedWith
  | .sub => withSigns (fun sx sy => addSignedWith sx (!sy))
  | .mul => mulSigned
  | .natDiv => seqList [.pop .sA, .pop .sB, divModNat, drain .sD, .push .sC (.bit true)]
  | .natMod =>
    seqList [.pop .sA, .pop .sB, divModNat, drain .sC, moveStk .sD .sC .sA, .push .sC (.bit true)]
  | .lt => withSigns ltSignedWith
  | .eq => withSigns eqSignedWith

private lemma withSigns_spec (f : Bool → Bool → Cmd VMStk) (x y : ℤ) (s s' : Stk VMStk) (m : ℕ)
    (hA : s .sA = ClmDFiniteLP.encodeInt x)
    (hB : s .sB = ClmDFiniteLP.encodeInt y)
    (hf : ExecIn (f (decide (0 ≤ x)) (decide (0 ≤ y)))
      (upd (upd s .sA (ClmDFiniteLP.encodeNatΓ' x.natAbs)) .sB (ClmDFiniteLP.encodeNatΓ' y.natAbs))
      s' m) :
    ExecIn (withSigns f) s s' (m + 4) := by
  have h1 := ExecIn.pop .sA s
  let s₁ := upd s .sA (s .sA).tail
  have h2 := ExecIn.pop .sB s₁
  let s₂ := upd s₁ .sB (s₁ .sB).tail
  have hs₂ : s₂ = upd (upd s .sA (ClmDFiniteLP.encodeNatΓ' x.natAbs)) .sB
      (ClmDFiniteLP.encodeNatΓ' y.natAbs) := by
    simp [s₂, s₁, hA, hB, ClmDFiniteLP.encodeInt]
  have hs₁B : s₁ .sB = .bit (decide (0 ≤ y)) :: ClmDFiniteLP.encodeNatΓ' y.natAbs := by
    simp [s₁, hB, ClmDFiniteLP.encodeInt]
  refine (ExecIn.caseTop_cons hA
    (h1.seq (ExecIn.caseTop_cons hs₁B (h2.seq (hs₂ ▸ hf))))).weaken (by omega)

private lemma finish_binOp_spec (op : BinOp) (x y : ℤ) (s : Stk VMStk)
    (hscr : scratchEmpty s)
    (hex : ExecIn (execBinOp op) s
      (upd (upd (upd s .sA []) .sB []) .sC (ClmDFiniteLP.encodeInt (op.eval x y)))
      (execBinOpConst * (x.natAbs.size + y.natAbs.size + 2) ^ 2)) :
    ∃ s', ExecIn (execBinOp op) s s' (execBinOpConst * (x.natAbs.size + y.natAbs.size + 2) ^ 2) ∧
      (∀ k, isMainStk k = true → s' k = s k) ∧
      s' .sA = [] ∧ s' .sB = [] ∧
      s' .sC = ClmDFiniteLP.encodeInt (op.eval x y) ∧
      s' .sD = [] ∧ s' .sE = [] ∧ s' .sF = [] ∧
      s' .sQ = [] ∧ s' .sRem = [] ∧ s' .sARev = [] ∧ s' .sFlag = [] ∧
      s' .sSignA = [] ∧ s' .sSignB = [] := by
  rcases hscr with ⟨hC, hD, hE, hF, hQ, hRem, hAR, hFl, hSA, hSB⟩
  refine ⟨_, hex, ?_, by simp, by simp, by simp,
    by simp [hD], by simp [hE], by simp [hF], by simp [hQ], by simp [hRem],
    by simp [hAR], by simp [hFl], by simp [hSA], by simp [hSB]⟩
  intro k hk
  cases k <;> simp [isMainStk] at hk ⊢

private lemma drainAB_pushBool_spec (res : Bool) (a b : ℕ) (s : Stk VMStk)
    (hA : s .sA = ClmDFiniteLP.encodeNatΓ' a) (hB : s .sB = ClmDFiniteLP.encodeNatΓ' b)
    (hC : s .sC = []) :
    ExecIn (seqList [drain .sA, drain .sB, pushBoolInt res]) s
      (upd (upd (upd s .sA []) .sB []) .sC (ClmDFiniteLP.encodeInt (if res then 1 else 0)))
      (2 * a.size + 2 * b.size + 6) := by
  have h1 := drain_spec .sA s
  let s₁ := upd s .sA []
  have h2 := drain_spec .sB s₁
  let s₂ := upd s₁ .sB []
  have h3 := pushBoolInt_spec res s₂ (by simp [s₂, s₁, hC])
  let s₃ := upd s₂ .sC (ClmDFiniteLP.encodeInt (if res then 1 else 0))
  refine ((h1.seq (h2.seq (h3.seq (ExecIn.nop s₃)))).eq_out rfl).weaken ?_
  simp [s₁, hA, hB, encodeNatΓ'_length]; omega

private lemma upd_ab_cleanup (s : Stk VMStk) (lA lB lC : List Γ') :
    upd (upd (upd (upd (upd s .sA lA) .sB lB) .sA []) .sB []) .sC lC =
      upd (upd (upd s .sA []) .sB []) .sC lC := by
  funext k; cases k <;> simp

lemma execBinOp_spec (op : BinOp) (x y : ℤ) (s : Stk VMStk)
    (hA : s .sA = ClmDFiniteLP.encodeInt x)
    (hB : s .sB = ClmDFiniteLP.encodeInt y)
    (hscr : scratchEmpty s) :
    ∃ s', ExecIn (execBinOp op) s s' (execBinOpConst * (x.natAbs.size + y.natAbs.size + 2) ^ 2) ∧
      (∀ k, isMainStk k = true → s' k = s k) ∧
      s' .sA = [] ∧ s' .sB = [] ∧
      s' .sC = ClmDFiniteLP.encodeInt (op.eval x y) ∧
      s' .sD = [] ∧ s' .sE = [] ∧ s' .sF = [] ∧
      s' .sQ = [] ∧ s' .sRem = [] ∧ s' .sARev = [] ∧ s' .sFlag = [] ∧
      s' .sSignA = [] ∧ s' .sSignB = [] := by
  apply finish_binOp_spec op x y s hscr
  rcases hscr with ⟨hC, hD, hE, hF, hQ, hRem, hAR, hFl, hSA, hSB⟩
  let a := x.natAbs
  let b := y.natAbs
  let sx := decide (0 ≤ x)
  let sy := decide (0 ≤ y)
  let s₀ := upd (upd s .sA (ClmDFiniteLP.encodeNatΓ' a)) .sB (ClmDFiniteLP.encodeNatΓ' b)
  cases op with
  | add =>
    have hf := addSignedWith_spec sx sy a b s₀ (by simp [s₀]) (by simp [s₀])
      (by simp [s₀, hC]) (by simp [s₀, hD]) (by simp [s₀, hE]) (by simp [s₀, hFl])
    rw [signedVal_self x, signedVal_self y] at hf
    refine ((withSigns_spec addSignedWith x y s _ _ hA hB hf).eq_out
      (upd_ab_cleanup s _ _ _)).weaken ?_
    simp only [execBinOpConst, a, b]; nlinarith
  | sub =>
    have hf := addSignedWith_spec sx (!sy) a b s₀ (by simp [s₀]) (by simp [s₀])
      (by simp [s₀, hC]) (by simp [s₀, hD]) (by simp [s₀, hE]) (by simp [s₀, hFl])
    have hval : signedVal sx a + signedVal (!sy) b = x - y := by
      have hx : signedVal sx a = x := signedVal_self x
      have hy : signedVal sy b = y := signedVal_self y
      rw [← hx, ← hy]
      cases sx <;> cases sy <;> simp [signedVal] <;> omega
    rw [hval] at hf
    refine ((withSigns_spec (fun sx sy => addSignedWith sx (!sy)) x y s _ _ hA hB hf).eq_out
      (upd_ab_cleanup s _ _ _)).weaken ?_
    simp only [execBinOpConst, a, b]; nlinarith
  | mul =>
    let s₁ := upd (upd s .sA (ClmDFiniteLP.encodeNatΓ' a)) .sSignA [.bit sx]
    have h1 : ExecIn (moveOne .sA .sSignA) s s₁ 3 :=
      (moveOne_cons (src := .sA) (dst := .sSignA) (by decide) s (.bit sx)
        (ClmDFiniteLP.encodeNatΓ' a) hA).eq_out (by simp [s₁, hSA])
    let s₂ := upd (upd s₁ .sB (ClmDFiniteLP.encodeNatΓ' b)) .sSignB [.bit sy]
    have h2 : ExecIn (moveOne .sB .sSignB) s₁ s₂ 3 :=
      (moveOne_cons (src := .sB) (dst := .sSignB) (by decide) s₁ (.bit sy)
        (ClmDFiniteLP.encodeNatΓ' b) (by simp [s₁, hB, ClmDFiniteLP.encodeInt, sy, b])).eq_out
        (by simp [s₂, s₁, hSB])
    let s₃ := upd (upd (upd s₂ .sA []) .sB []) .sC (ClmDFiniteLP.encodeNatΓ' (a * b))
    have h3 : ExecIn mulNat s₂ s₃ (100 * (a.size + 1) * (a.size + b.size + 1)) :=
      mulNat_spec a b s₂ (by simp [s₂, s₁]) (by simp [s₂])
        (by simp [s₂, s₁, hC]) (by simp [s₂, s₁, hD]) (by simp [s₂, s₁, hE])
        (by simp [s₂, s₁, hF]) (by simp [s₂, s₁, hQ]) (by simp [s₂, s₁, hFl])
    have hs3SA : s₃ .sSignA = [.bit sx] := by simp [s₃, s₂, s₁]
    let s₄ := upd s₃ .sSignA []
    have h4 : ExecIn (.pop .sSignA) s₃ s₄ 1 := (ExecIn.pop .sSignA s₃).eq_out (by simp [s₄, hs3SA])
    have hs4SB : s₄ .sSignB = [.bit sy] := by simp [s₄, s₃, s₂]
    let s₅ := upd s₄ .sSignB []
    have h5 : ExecIn (.pop .sSignB) s₄ s₅ 1 := (ExecIn.pop .sSignB s₄).eq_out (by simp [s₅, hs4SB])
    have hval : signedVal (sx == sy) (a * b) = x * y := by
      have hx : signedVal sx a = x := signedVal_self x
      have hy : signedVal sy b = y := signedVal_self y
      rw [← hx, ← hy]
      cases sx <;> cases sy <;> simp [signedVal]
    let s₆ := upd s₅ .sC (ClmDFiniteLP.encodeInt (x * y))
    have h6 : ExecIn (attachSign (sx == sy)) s₅ s₆ 2 :=
      (attachSign_spec (sx == sy) (a * b) s₅ (by simp [s₅, s₄, s₃])).eq_out (by simp [s₆, hval])
    dsimp only [execBinOp, mulSigned, seqList]
    refine ((h1.seq (h2.seq (h3.seq ((ExecIn.caseTop_cons hs3SA
      (h4.seq (ExecIn.caseTop_cons hs4SB (h5.seq h6)))).seq (ExecIn.nop s₆))))).eq_out ?_).weaken ?_
    · funext k; cases k <;> simp [s₆, s₅, s₄, s₃, s₂, s₁, hSA, hSB, BinOp.eval]
    · simp only [execBinOpConst, a, b]; nlinarith
  | natDiv =>
    let s₁ := upd s .sA (ClmDFiniteLP.encodeNatΓ' a)
    have h1 : ExecIn (.pop .sA) s s₁ 1 :=
      (ExecIn.pop .sA s).eq_out (by simp [s₁, hA, ClmDFiniteLP.encodeInt, a])
    let s₂ := upd s₁ .sB (ClmDFiniteLP.encodeNatΓ' b)
    have h2 : ExecIn (.pop .sB) s₁ s₂ 1 :=
      (ExecIn.pop .sB s₁).eq_out (by simp [s₂, s₁, hB, ClmDFiniteLP.encodeInt, b])
    let s₃ := upd (upd (upd (upd s₂ .sA []) .sB []) .sC (ClmDFiniteLP.encodeNatΓ' (a / b)))
      .sD (ClmDFiniteLP.encodeNatΓ' (a % b))
    have h3 := divModNat_spec a b s₂ (by simp [s₂, s₁]) (by simp [s₂])
      (by simp [s₂, s₁, hC]) (by simp [s₂, s₁, hD]) (by simp [s₂, s₁, hE]) (by simp [s₂, s₁, hF])
      (by simp [s₂, s₁, hQ]) (by simp [s₂, s₁, hRem]) (by simp [s₂, s₁, hAR]) (by simp [s₂, s₁, hFl])
    let s₄ := upd s₃ .sD []
    have h4 : ExecIn (drain .sD) s₃ s₄ (2 * (a % b).size + 1) := by
      have h := drain_spec .sD s₃
      rwa [show (s₃ .sD).length = (a % b).size by simp [s₃, encodeNatΓ'_length]] at h
    let s₅ := upd s₄ .sC (ClmDFiniteLP.encodeInt ((a / b : ℕ) : ℤ))
    have h5 : ExecIn (.push .sC (.bit true)) s₄ s₅ 1 :=
      (ExecIn.push .sC (.bit true) s₄).eq_out (by
        dsimp only [s₅]
        rw [ClmDFiniteLP.encodeInt, Int.natAbs_natCast, decide_eq_true (Int.natCast_nonneg _)]
        simp [s₄, s₃])
    have hmod_sz : (a % b).size ≤ a.size := nat_size_mono (Nat.mod_le a b)
    dsimp only [execBinOp, seqList]
    refine ((h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (ExecIn.nop s₅)))))).eq_out ?_).weaken ?_
    · funext k; cases k <;> simp [s₅, s₄, s₃, s₂, s₁, hD, BinOp.eval, a, b]
    · simp only [execBinOpConst, a, b]; nlinarith
  | natMod =>
    let s₁ := upd s .sA (ClmDFiniteLP.encodeNatΓ' a)
    have h1 : ExecIn (.pop .sA) s s₁ 1 :=
      (ExecIn.pop .sA s).eq_out (by simp [s₁, hA, ClmDFiniteLP.encodeInt, a])
    let s₂ := upd s₁ .sB (ClmDFiniteLP.encodeNatΓ' b)
    have h2 : ExecIn (.pop .sB) s₁ s₂ 1 :=
      (ExecIn.pop .sB s₁).eq_out (by simp [s₂, s₁, hB, ClmDFiniteLP.encodeInt, b])
    let s₃ := upd (upd (upd (upd s₂ .sA []) .sB []) .sC (ClmDFiniteLP.encodeNatΓ' (a / b)))
      .sD (ClmDFiniteLP.encodeNatΓ' (a % b))
    have h3 := divModNat_spec a b s₂ (by simp [s₂, s₁]) (by simp [s₂])
      (by simp [s₂, s₁, hC]) (by simp [s₂, s₁, hD]) (by simp [s₂, s₁, hE]) (by simp [s₂, s₁, hF])
      (by simp [s₂, s₁, hQ]) (by simp [s₂, s₁, hRem]) (by simp [s₂, s₁, hAR]) (by simp [s₂, s₁, hFl])
    let s₄ := upd s₃ .sC []
    have h4 : ExecIn (drain .sC) s₃ s₄ (2 * (a / b).size + 1) := by
      have h := drain_spec .sC s₃
      rwa [show (s₃ .sC).length = (a / b).size by simp [s₃, encodeNatΓ'_length]] at h
    let s₅ := upd (upd s₄ .sD []) .sC (ClmDFiniteLP.encodeNatΓ' (a % b))
    have h5 : ExecIn (moveStk .sD .sC .sA) s₄ s₅ (8 * (a % b).size + 2) := by
      have h := moveStk_spec (src := .sD) (dst := .sC) (tmp := .sA)
        (by decide) (by decide) (by decide) s₄ (by simp [s₄, s₃])
      refine (h.eq_out (by simp [s₅, s₄, s₃])).weaken ?_
      simp [s₄, s₃, encodeNatΓ'_length]
    let s₆ := upd s₅ .sC (ClmDFiniteLP.encodeInt ((a % b : ℕ) : ℤ))
    have h6 : ExecIn (.push .sC (.bit true)) s₅ s₆ 1 :=
      (ExecIn.push .sC (.bit true) s₅).eq_out (by
        dsimp only [s₆]
        rw [ClmDFiniteLP.encodeInt, Int.natAbs_natCast, decide_eq_true (Int.natCast_nonneg _)]
        simp [s₅])
    have hdiv_sz : (a / b).size ≤ a.size := nat_size_mono (Nat.div_le_self a b)
    have hmod_sz : (a % b).size ≤ a.size := nat_size_mono (Nat.mod_le a b)
    dsimp only [execBinOp, seqList]
    refine ((h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (ExecIn.nop s₆))))))).eq_out ?_).weaken ?_
    · funext k; cases k <;> simp [s₆, s₅, s₄, s₃, s₂, s₁, hD, BinOp.eval, a, b]
    · simp only [execBinOpConst, a, b]; nlinarith
  | lt =>
    have hf : ExecIn (ltSignedWith sx sy) s₀
        (upd (upd (upd s₀ .sA []) .sB []) .sC (ClmDFiniteLP.encodeInt (if x < y then 1 else 0)))
        (20 * (a.size + b.size + 1) + 10) := by
      cases hsx : sx <;> cases hsy : sy
      · have hx : x < 0 := by simp [sx] at hsx; omega
        have hy : y < 0 := by simp [sy] at hsy; omega
        have h := cmpDrainBool_spec a b false false true s₀ (by simp [s₀]) (by simp [s₀])
          (by simp [s₀, hC]) (by simp [s₀, hD]) (by simp [s₀, hE]) (by simp [s₀, hFl])
        refine h.eq_out ?_
        congr 2
        rcases lt_trichotomy a b with h1 | h1 | h1
        · have : ¬ x < y := by dsimp only [a, b] at h1; omega
          simp [h1, this]
        · have : ¬ x < y := by dsimp only [a, b] at h1; omega
          simp [h1, this]
        · have : x < y := by dsimp only [a, b] at h1; omega
          simp [Nat.not_lt.mpr h1.le, h1, this]
      · have hxy : x < y := by simp [sx, sy] at hsx hsy; omega
        simpa [ltSignedWith, hxy] using
          (drainAB_pushBool_spec true a b s₀ (by simp [s₀]) (by simp [s₀])
            (by simp [s₀, hC])).weaken (by omega : 2 * a.size + 2 * b.size + 6 ≤ _)
      · have hxy : ¬ x < y := by simp [sx, sy] at hsx hsy; omega
        simpa [ltSignedWith, hxy] using
          (drainAB_pushBool_spec false a b s₀ (by simp [s₀]) (by simp [s₀])
            (by simp [s₀, hC])).weaken (by omega : 2 * a.size + 2 * b.size + 6 ≤ _)
      · have hx : 0 ≤ x := by simp [sx] at hsx; exact hsx
        have hy : 0 ≤ y := by simp [sy] at hsy; exact hsy
        have h := cmpDrainBool_spec a b true false false s₀ (by simp [s₀]) (by simp [s₀])
          (by simp [s₀, hC]) (by simp [s₀, hD]) (by simp [s₀, hE]) (by simp [s₀, hFl])
        refine h.eq_out ?_
        congr 2
        rcases lt_trichotomy a b with h1 | h1 | h1
        · have : x < y := by dsimp only [a, b] at h1; omega
          simp [h1, this]
        · have : ¬ x < y := by dsimp only [a, b] at h1; omega
          simp [h1, this]
        · have : ¬ x < y := by dsimp only [a, b] at h1; omega
          simp [Nat.not_lt.mpr h1.le, h1, this]
    refine ((withSigns_spec ltSignedWith x y s _ _ hA hB hf).eq_out
      (upd_ab_cleanup s _ _ _)).weaken ?_
    simp only [execBinOpConst, a, b]; nlinarith
  | eq =>
    have hf : ExecIn (eqSignedWith sx sy) s₀
        (upd (upd (upd s₀ .sA []) .sB []) .sC (ClmDFiniteLP.encodeInt (if x = y then 1 else 0)))
        (20 * (a.size + b.size + 1) + 10) := by
      by_cases hsame : sx = sy
      · have hbeq : (sx == sy) = true := beq_iff_eq.mpr hsame
        simp only [eqSignedWith, hbeq, ↓reduceIte]
        have h := cmpDrainBool_spec a b false true false s₀ (by simp [s₀]) (by simp [s₀])
          (by simp [s₀, hC]) (by simp [s₀, hD]) (by simp [s₀, hE]) (by simp [s₀, hFl])
        refine h.eq_out ?_
        congr 2
        rcases lt_trichotomy a b with h1 | h1 | h1
        · have : x ≠ y := by intro he; subst he; exact Nat.lt_irrefl _ h1
          simp [h1, this]
        · have hx : signedVal sx a = x := signedVal_self x
          have hy : signedVal sy b = y := signedVal_self y
          have : x = y := by rw [← hx, ← hy, hsame, h1]
          simp [h1, this]
        · have : x ≠ y := by intro he; subst he; exact Nat.lt_irrefl _ h1
          simp [Nat.not_lt.mpr h1.le, h1, this]
      · have hxy : x ≠ y := fun h => hsame (by simp [sx, sy, h])
        have hbeq : (sx == sy) = false := beq_false_of_ne hsame
        simpa [eqSignedWith, hbeq, hxy] using
          (drainAB_pushBool_spec false a b s₀ (by simp [s₀]) (by simp [s₀])
            (by simp [s₀, hC])).weaken (by omega : 2 * a.size + 2 * b.size + 6 ≤ _)
    refine ((withSigns_spec eqSignedWith x y s _ _ hA hB hf).eq_out
      (upd_ab_cleanup s _ _ _)).weaken ?_
    simp only [execBinOpConst, a, b]; nlinarith

end UL.Proof_clm_d_finite_lp
