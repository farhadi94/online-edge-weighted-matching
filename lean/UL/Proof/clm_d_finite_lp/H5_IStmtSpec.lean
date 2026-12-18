import Mathlib
import UL.Stmt.clm_d_finite_lp
import UL.Proof.clm_d_finite_lp.H1_TrialCount
import UL.Proof.clm_d_finite_lp.H3b_Scale

set_option autoImplicit false

namespace UL.Proof_clm_d_finite_lp

open UL UL.ClmDFiniteLP Computability

/-! ## 1. Core Imperative Integer VM Syntax & Operational Semantics -/

inductive VBinOp where
  | add | sub | mul | natDiv | natMod | lt | eq
  deriving DecidableEq

def VBinOp.eval : VBinOp → ℤ → ℤ → ℤ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .natDiv, x, y => ((x.natAbs / y.natAbs : ℕ) : ℤ)
  | .natMod, x, y => ((x.natAbs % y.natAbs : ℕ) : ℤ)
  | .lt, x, y => if x < y then 1 else 0
  | .eq, x, y => if x = y then 1 else 0

def symCode : Option Γ' → ℤ
  | none => 0
  | some .blank => 1
  | some (.bit false) => 2
  | some (.bit true) => 3
  | some .bra => 4
  | some .ket => 5
  | some .comma => 6

structure VMState where
  mem : ℕ → ℤ
  inp : List Γ'
  out : List Γ'

inductive IStmt where
  | nop
  | seq (s₁ s₂ : IStmt)
  | setConst (a : ℕ) (z : ℤ)
  | copy (dst src : ℕ)
  | loadInd (dst ptr : ℕ)
  | storeInd (ptr src : ℕ)
  | binOp (op : VBinOp) (dst a b : ℕ)
  | readIn (dst : ℕ)
  | emit (g : Γ')
  | ite (cond : ℕ) (t f : IStmt)
  | whileNz (cond : ℕ) (body : IStmt)

/-- Exact-step operational semantics tracking address cap `A` and bit-length cap `B`
(`z.natAbs.size ≤ B`). -/
inductive IStep : IStmt → VMState → VMState → ℕ → ℕ → ℕ → Prop where
  | nop (st : VMState) (A B : ℕ) : IStep .nop st st 1 A B
  | seq {s₁ s₂ : IStmt} {st₁ st₂ st₃ : VMState} {t₁ t₂ A B : ℕ}
      (h₁ : IStep s₁ st₁ st₂ t₁ A B) (h₂ : IStep s₂ st₂ st₃ t₂ A B) :
      IStep (.seq s₁ s₂) st₁ st₃ (t₁ + t₂) A B
  | setConst {a : ℕ} {z : ℤ} {st : VMState} {A B : ℕ}
      (ha : a ≤ A) (hz : z.natAbs.size ≤ B) :
      IStep (.setConst a z) st { st with mem := Function.update st.mem a z } 1 A B
  | copy {dst src : ℕ} {st : VMState} {A B : ℕ}
      (hd : dst ≤ A) (hs : src ≤ A) :
      IStep (.copy dst src) st { st with mem := Function.update st.mem dst (st.mem src) } 1 A B
  | loadInd {dst ptr : ℕ} {st : VMState} {A B : ℕ}
      (hd : dst ≤ A) (hp : ptr ≤ A) (hi : (st.mem ptr).natAbs ≤ A) :
      IStep (.loadInd dst ptr) st
        { st with mem := Function.update st.mem dst (st.mem (st.mem ptr).natAbs) } 1 A B
  | storeInd {ptr src : ℕ} {st : VMState} {A B : ℕ}
      (hp : ptr ≤ A) (hs : src ≤ A) (hi : (st.mem ptr).natAbs ≤ A) :
      IStep (.storeInd ptr src) st
        { st with mem := Function.update st.mem (st.mem ptr).natAbs (st.mem src) } 1 A B
  | binOp {op : VBinOp} {dst a b : ℕ} {st : VMState} {A B : ℕ}
      (hd : dst ≤ A) (ha : a ≤ A) (hb : b ≤ A)
      (hv : (op.eval (st.mem a) (st.mem b)).natAbs.size ≤ B) :
      IStep (.binOp op dst a b) st
        { st with mem := Function.update st.mem dst (op.eval (st.mem a) (st.mem b)) } 1 A B
  | readIn {dst : ℕ} {st : VMState} {A B : ℕ}
      (hd : dst ≤ A) (hB : 3 ≤ B) :
      IStep (.readIn dst) st
        { st with mem := Function.update st.mem dst (symCode st.inp.head?), inp := st.inp.tail } 1 A B
  | emit (g : Γ') (st : VMState) (A B : ℕ) :
      IStep (.emit g) st { st with out := st.out ++ [g] } 1 A B
  | ite_true {cond : ℕ} {t f : IStmt} {st st' : VMState} {n A B : ℕ}
      (hc : cond ≤ A) (hcond : st.mem cond ≠ 0) (ht : IStep t st st' n A B) :
      IStep (.ite cond t f) st st' (n + 1) A B
  | ite_false {cond : ℕ} {t f : IStmt} {st st' : VMState} {n A B : ℕ}
      (hc : cond ≤ A) (hcond : st.mem cond = 0) (hf : IStep f st st' n A B) :
      IStep (.ite cond t f) st st' (n + 1) A B
  | while_false {cond : ℕ} {body : IStmt} {st : VMState} {A B : ℕ}
      (hc : cond ≤ A) (hcond : st.mem cond = 0) :
      IStep (.whileNz cond body) st st 1 A B
  | while_true {cond : ℕ} {body : IStmt} {st₁ st₂ st₃ : VMState} {t₁ t₂ A B : ℕ}
      (hc : cond ≤ A) (hcond : st₁.mem cond ≠ 0)
      (hb : IStep body st₁ st₂ t₁ A B) (hr : IStep (.whileNz cond body) st₂ st₃ t₂ A B) :
      IStep (.whileNz cond body) st₁ st₃ (1 + t₁ + t₂) A B

def IExec (s : IStmt) (st st' : VMState) (t A B : ℕ) : Prop :=
  ∃ t' ≤ t, IStep s st st' t' A B

def IStmtPolyComputable {α β : Type} (ea : α → List Γ') (eb : β → List Γ') (f : α → β) : Prop :=
  ∃ (prog : IStmt) (Pt PA PB : Polynomial ℕ), ∀ a : α,
    ∃ m' inp',
      IExec prog ⟨fun _ => 0, ea a, []⟩ ⟨m', inp', eb (f a)⟩
        (Pt.eval (ea a).length) (PA.eval (ea a).length) (PB.eval (ea a).length)

/-! ## 2. `Nat.size` and `symCode` Helpers -/

lemma size_mono {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size :=
  Nat.size_le.mpr (h.trans_lt (Nat.lt_size_self b))

lemma size_of_natAbs_lt {z : ℤ} {B : ℕ} (h : z.natAbs < 2 ^ B) : z.natAbs.size ≤ B :=
  Nat.size_le.mpr h

lemma size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have ha : a < 2 ^ max a.size b.size :=
    (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hb : b < 2 ^ max a.size b.size :=
    (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  omega

lemma size_sub_le (a b : ℕ) : (a - b).size ≤ a.size :=
  size_mono (Nat.sub_le a b)

lemma size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

lemma size_div_le (a b : ℕ) : (a / b).size ≤ a.size :=
  size_mono (Nat.div_le_self a b)

lemma size_mod_le (a b : ℕ) : (a % b).size ≤ a.size :=
  size_mono (Nat.mod_le a b)

lemma size_le_self (a : ℕ) : a.size ≤ a :=
  Nat.size_le.mpr Nat.lt_two_pow_self

lemma size_int_add_le (x y : ℤ) : (x + y).natAbs.size ≤ max x.natAbs.size y.natAbs.size + 1 :=
  (size_mono (Int.natAbs_add_le x y)).trans (size_add_le _ _)

lemma size_int_sub_le (x y : ℤ) : (x - y).natAbs.size ≤ max x.natAbs.size y.natAbs.size + 1 := by
  have h : (x - y).natAbs ≤ x.natAbs + y.natAbs := by omega
  exact (size_mono h).trans (size_add_le _ _)

lemma size_int_mul_le (x y : ℤ) : (x * y).natAbs.size ≤ x.natAbs.size + y.natAbs.size := by
  rw [Int.natAbs_mul]
  exact size_mul_le _ _

lemma size_div_two_succ {a : ℕ} (ha : 0 < a) : (a / 2).size + 1 = a.size := by
  apply le_antisymm
  · have hpos : 0 < a.size := by
      by_contra h
      have h0 : a.size ≤ 0 := by omega
      have hlt := Nat.size_le.mp h0
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hlt : a < 2 ^ (k + 1) := by rw [← Nat.succ_eq_add_one, ← hk]; exact Nat.lt_size_self a
    rw [pow_succ] at hlt
    have hd : a / 2 < 2 ^ k := by omega
    have hs : (a / 2).size ≤ k := Nat.size_le.mpr hd
    omega
  · rw [Nat.size_le, pow_succ]
    have hd := Nat.lt_size_self (a / 2)
    omega

lemma size_pow_two (k : ℕ) : (2 ^ k).size = k + 1 := by
  apply le_antisymm
  · exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by omega) (by omega))
  · by_contra h
    have hle : (2 ^ k).size ≤ k := by omega
    have hlt := (Nat.lt_size_self (2 ^ k)).trans_le (Nat.pow_le_pow_right (by omega) hle)
    omega

lemma size_eq_zero_iff {a : ℕ} : a.size = 0 ↔ a = 0 := by
  constructor
  · intro h
    have := Nat.size_le.mp (show a.size ≤ 0 by omega)
    omega
  · rintro rfl; simp

lemma size_zero_one_le {p : Prop} [Decidable p] {B : ℕ} (hB : 1 ≤ B) :
    ((if p then (1 : ℤ) else 0)).natAbs.size ≤ B := by
  split_ifs
  · exact (Nat.size_le.mpr (by decide) : ((1 : ℤ).natAbs).size ≤ 1).trans hB
  · simp

lemma symCode_size_le (o : Option Γ') : (symCode o).natAbs.size ≤ 3 := by
  rw [Nat.size_le]
  cases o with
  | none => decide
  | some g =>
    cases g with
    | bit b => cases b <;> decide
    | blank => decide
    | bra => decide
    | ket => decide
    | comma => decide

/-! ## 3. Core `IStep` / `IExec` Combinators -/

private lemma upd_eq (m : ℕ → ℤ) (a : ℕ) (v : ℤ) : Function.update m a v a = v := by
  simp [Function.update]

private lemma upd_ne (m : ℕ → ℤ) {a b : ℕ} (h : b ≠ a) (v : ℤ) :
    Function.update m a v b = m b := by
  simp [Function.update, h]

lemma IStep.mono {s : IStmt} {st st' : VMState} {t A B A' B' : ℕ}
    (h : IStep s st st' t A B) (hA : A ≤ A') (hB : B ≤ B') :
    IStep s st st' t A' B' := by
  induction h with
  | nop st _ _ => exact .nop st A' B'
  | seq _ _ ih₁ ih₂ => exact .seq (ih₁ hA hB) (ih₂ hA hB)
  | setConst ha hz => exact .setConst (ha.trans hA) (hz.trans hB)
  | copy hd hs => exact .copy (hd.trans hA) (hs.trans hA)
  | loadInd hd hp hi => exact .loadInd (hd.trans hA) (hp.trans hA) (hi.trans hA)
  | storeInd hp hs hi => exact .storeInd (hp.trans hA) (hs.trans hA) (hi.trans hA)
  | binOp hd ha hb hv => exact .binOp (hd.trans hA) (ha.trans hA) (hb.trans hA) (hv.trans hB)
  | readIn hd h3 => exact .readIn (hd.trans hA) (h3.trans hB)
  | emit g st _ _ => exact .emit g st A' B'
  | ite_true hc hcond _ ih => exact .ite_true (hc.trans hA) hcond (ih hA hB)
  | ite_false hc hcond _ ih => exact .ite_false (hc.trans hA) hcond (ih hA hB)
  | while_false hc hcond => exact .while_false (hc.trans hA) hcond
  | while_true hc hcond _ _ ih₁ ih₂ => exact .while_true (hc.trans hA) hcond (ih₁ hA hB) (ih₂ hA hB)

lemma IStep.out_len {s : IStmt} {st st' : VMState} {t A B : ℕ}
    (h : IStep s st st' t A B) : st'.out.length ≤ st.out.length + t := by
  induction h with
  | nop => simp
  | seq _ _ ih₁ ih₂ => omega
  | setConst => simp
  | copy => simp
  | loadInd => simp
  | storeInd => simp
  | binOp => simp
  | readIn => simp
  | emit => simp
  | ite_true _ _ _ ih => omega
  | ite_false _ _ _ ih => omega
  | while_false => simp
  | while_true _ _ _ _ ih₁ ih₂ => omega

lemma IStep.inp_len {s : IStmt} {st st' : VMState} {t A B : ℕ}
    (h : IStep s st st' t A B) : st'.inp.length ≤ st.inp.length := by
  induction h with
  | nop => exact le_rfl
  | seq _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  | setConst => exact le_rfl
  | copy => exact le_rfl
  | loadInd => exact le_rfl
  | storeInd => exact le_rfl
  | binOp => exact le_rfl
  | readIn => simp
  | emit => exact le_rfl
  | ite_true _ _ _ ih => exact ih
  | ite_false _ _ _ ih => exact ih
  | while_false => exact le_rfl
  | while_true _ _ _ _ ih₁ ih₂ => exact ih₂.trans ih₁

lemma IStep.mem_bounded {s : IStmt} {st st' : VMState} {t A B : ℕ}
    (h : IStep s st st' t A B) :
    (∀ i, (st.mem i).natAbs.size ≤ B) → ∀ i, (st'.mem i).natAbs.size ≤ B := by
  induction h with
  | nop => intro hb; exact hb
  | seq _ _ ih₁ ih₂ => intro hb; exact ih₂ (ih₁ hb)
  | setConst _ hz =>
    intro hb i
    dsimp only
    rw [Function.update_apply]
    split_ifs
    · exact hz
    · exact hb i
  | copy =>
    intro hb i
    dsimp only
    rw [Function.update_apply]
    split_ifs <;> exact hb _
  | loadInd =>
    intro hb i
    dsimp only
    rw [Function.update_apply]
    split_ifs <;> exact hb _
  | storeInd =>
    intro hb i
    dsimp only
    rw [Function.update_apply]
    split_ifs <;> exact hb _
  | binOp _ _ _ hv =>
    intro hb i
    dsimp only
    rw [Function.update_apply]
    split_ifs
    · exact hv
    · exact hb _
  | readIn _ h3 =>
    intro hb i
    dsimp only
    rw [Function.update_apply]
    split_ifs
    · exact (symCode_size_le _).trans h3
    · exact hb _
  | emit => intro hb; exact hb
  | ite_true _ _ _ ih => exact ih
  | ite_false _ _ _ ih => exact ih
  | while_false => intro hb; exact hb
  | while_true _ _ _ _ ih₁ ih₂ => intro hb; exact ih₂ (ih₁ hb)

lemma IStep.mem_support {s : IStmt} {st st' : VMState} {t A B : ℕ}
    (h : IStep s st st' t A B) :
    (∀ i, A < i → st.mem i = 0) → ∀ i, A < i → st'.mem i = 0 := by
  induction h with
  | nop => intro hs; exact hs
  | seq _ _ ih₁ ih₂ => intro hs; exact ih₂ (ih₁ hs)
  | setConst ha _ =>
    intro hs i hi; dsimp only; rw [upd_ne _ (by omega)]; exact hs i hi
  | copy hd _ =>
    intro hs i hi; dsimp only; rw [upd_ne _ (by omega)]; exact hs i hi
  | loadInd hd _ _ =>
    intro hs i hi; dsimp only; rw [upd_ne _ (by omega)]; exact hs i hi
  | storeInd _ _ hii =>
    intro hs i hi; dsimp only; rw [upd_ne _ (by omega)]; exact hs i hi
  | binOp hd _ _ _ =>
    intro hs i hi; dsimp only; rw [upd_ne _ (by omega)]; exact hs i hi
  | readIn hd _ =>
    intro hs i hi; dsimp only; rw [upd_ne _ (by omega)]; exact hs i hi
  | emit => intro hs; exact hs
  | ite_true _ _ _ ih => exact ih
  | ite_false _ _ _ ih => exact ih
  | while_false => intro hs; exact hs
  | while_true _ _ _ _ ih₁ ih₂ => intro hs; exact ih₂ (ih₁ hs)

lemma IStep.out_prepend' {s : IStmt} {st st' : VMState} {t A B : ℕ}
    (h : IStep s st st' t A B) (pre : List Γ') :
    IStep s ⟨st.mem, st.inp, pre ++ st.out⟩ ⟨st'.mem, st'.inp, pre ++ st'.out⟩ t A B := by
  induction h with
  | nop => exact .nop _ _ _
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | setConst ha hz => exact .setConst ha hz
  | copy hd hs => exact .copy hd hs
  | loadInd hd hp hi => exact .loadInd hd hp hi
  | storeInd hp hs hi => exact .storeInd hp hs hi
  | binOp hd ha hb hv => exact .binOp hd ha hb hv
  | readIn hd h3 => exact .readIn hd h3
  | emit g st A B =>
    simpa [List.append_assoc] using IStep.emit g ⟨st.mem, st.inp, pre ++ st.out⟩ A B
  | ite_true hc hcond _ ih => exact .ite_true hc hcond ih
  | ite_false hc hcond _ ih => exact .ite_false hc hcond ih
  | while_false hc hcond => exact .while_false hc hcond
  | while_true hc hcond _ _ ih₁ ih₂ => exact .while_true hc hcond ih₁ ih₂

lemma IExec.weaken {s : IStmt} {st st' : VMState} {t t' A A' B B' : ℕ}
    (h : IExec s st st' t A B) (ht : t ≤ t') (hA : A ≤ A') (hB : B ≤ B') :
    IExec s st st' t' A' B' := by
  rcases h with ⟨k, hk, hs⟩
  exact ⟨k, hk.trans ht, hs.mono hA hB⟩

lemma IExec.nop (st : VMState) (A B : ℕ) : IExec .nop st st 1 A B :=
  ⟨1, le_rfl, .nop st A B⟩

lemma IExec.seq {s₁ s₂ : IStmt} {st₁ st₂ st₃ : VMState} {t₁ t₂ A B : ℕ}
    (h₁ : IExec s₁ st₁ st₂ t₁ A B) (h₂ : IExec s₂ st₂ st₃ t₂ A B) :
    IExec (.seq s₁ s₂) st₁ st₃ (t₁ + t₂) A B := by
  rcases h₁ with ⟨k₁, hk₁, hs₁⟩
  rcases h₂ with ⟨k₂, hk₂, hs₂⟩
  exact ⟨k₁ + k₂, Nat.add_le_add hk₁ hk₂, .seq hs₁ hs₂⟩

lemma IExec.setConst {a : ℕ} {z : ℤ} {st : VMState} {A B : ℕ}
    (ha : a ≤ A) (hz : z.natAbs.size ≤ B) :
    IExec (.setConst a z) st { st with mem := Function.update st.mem a z } 1 A B :=
  ⟨1, le_rfl, .setConst ha hz⟩

lemma IExec.copy {dst src : ℕ} {st : VMState} {A B : ℕ}
    (hd : dst ≤ A) (hs : src ≤ A) :
    IExec (.copy dst src) st { st with mem := Function.update st.mem dst (st.mem src) } 1 A B :=
  ⟨1, le_rfl, .copy hd hs⟩

lemma IExec.loadInd {dst ptr : ℕ} {st : VMState} {A B : ℕ}
    (hd : dst ≤ A) (hp : ptr ≤ A) (hi : (st.mem ptr).natAbs ≤ A) :
    IExec (.loadInd dst ptr) st
      { st with mem := Function.update st.mem dst (st.mem (st.mem ptr).natAbs) } 1 A B :=
  ⟨1, le_rfl, .loadInd hd hp hi⟩

lemma IExec.storeInd {ptr src : ℕ} {st : VMState} {A B : ℕ}
    (hp : ptr ≤ A) (hs : src ≤ A) (hi : (st.mem ptr).natAbs ≤ A) :
    IExec (.storeInd ptr src) st
      { st with mem := Function.update st.mem (st.mem ptr).natAbs (st.mem src) } 1 A B :=
  ⟨1, le_rfl, .storeInd hp hs hi⟩

lemma IExec.binOp {op : VBinOp} {dst a b : ℕ} {st : VMState} {A B : ℕ}
    (hd : dst ≤ A) (ha : a ≤ A) (hb : b ≤ A)
    (hv : (op.eval (st.mem a) (st.mem b)).natAbs.size ≤ B) :
    IExec (.binOp op dst a b) st
      { st with mem := Function.update st.mem dst (op.eval (st.mem a) (st.mem b)) } 1 A B :=
  ⟨1, le_rfl, .binOp hd ha hb hv⟩

lemma IExec.readIn {dst : ℕ} {st : VMState} {A B : ℕ}
    (hd : dst ≤ A) (hB : 3 ≤ B) :
    IExec (.readIn dst) st
      { st with mem := Function.update st.mem dst (symCode st.inp.head?), inp := st.inp.tail } 1 A B :=
  ⟨1, le_rfl, .readIn hd hB⟩

lemma IExec.emit (g : Γ') (st : VMState) (A B : ℕ) :
    IExec (.emit g) st { st with out := st.out ++ [g] } 1 A B :=
  ⟨1, le_rfl, .emit g st A B⟩

lemma IExec.ite_true {cond : ℕ} {t f : IStmt} {st st' : VMState} {n A B : ℕ}
    (hc : cond ≤ A) (hcond : st.mem cond ≠ 0) (ht : IExec t st st' n A B) :
    IExec (.ite cond t f) st st' (n + 1) A B := by
  rcases ht with ⟨k, hk, hs⟩
  exact ⟨k + 1, Nat.add_le_add_right hk 1, .ite_true hc hcond hs⟩

lemma IExec.ite_false {cond : ℕ} {t f : IStmt} {st st' : VMState} {n A B : ℕ}
    (hc : cond ≤ A) (hcond : st.mem cond = 0) (hf : IExec f st st' n A B) :
    IExec (.ite cond t f) st st' (n + 1) A B := by
  rcases hf with ⟨k, hk, hs⟩
  exact ⟨k + 1, Nat.add_le_add_right hk 1, .ite_false hc hcond hs⟩

lemma IExec.while_false {cond : ℕ} {body : IStmt} {st : VMState} {A B : ℕ}
    (hc : cond ≤ A) (hcond : st.mem cond = 0) :
    IExec (.whileNz cond body) st st 1 A B :=
  ⟨1, le_rfl, .while_false hc hcond⟩

lemma IExec.while_true {cond : ℕ} {body : IStmt} {st₁ st₂ st₃ : VMState} {t₁ t₂ A B : ℕ}
    (hc : cond ≤ A) (hcond : st₁.mem cond ≠ 0)
    (hb : IExec body st₁ st₂ t₁ A B) (hr : IExec (.whileNz cond body) st₂ st₃ t₂ A B) :
    IExec (.whileNz cond body) st₁ st₃ (1 + t₁ + t₂) A B := by
  rcases hb with ⟨k₁, hk₁, hs₁⟩
  rcases hr with ⟨k₂, hk₂, hs₂⟩
  exact ⟨1 + k₁ + k₂, by omega, .while_true hc hcond hs₁ hs₂⟩

lemma IExec.eq_out {s : IStmt} {st : VMState} {m' : ℕ → ℤ} {inp' out₁ out₂ : List Γ'} {t A B : ℕ}
    (h : IExec s st ⟨m', inp', out₁⟩ t A B) (heq : out₁ = out₂) :
    IExec s st ⟨m', inp', out₂⟩ t A B :=
  heq ▸ h

lemma IExec.out_prepend' {s : IStmt} {st st' : VMState} {t A B : ℕ}
    (h : IExec s st st' t A B) (pre : List Γ') :
    IExec s ⟨st.mem, st.inp, pre ++ st.out⟩ ⟨st'.mem, st'.inp, pre ++ st'.out⟩ t A B := by
  rcases h with ⟨k, hk, hs⟩
  exact ⟨k, hk, hs.out_prepend' pre⟩

lemma IExec.out_prepend {s : IStmt} {m m' : ℕ → ℤ} {inp inp' out pre : List Γ'} {t A B : ℕ}
    (h : IExec s ⟨m, inp, []⟩ ⟨m', inp', out⟩ t A B) :
    IExec s ⟨m, inp, pre⟩ ⟨m', inp', pre ++ out⟩ t A B := by
  simpa using h.out_prepend' pre

lemma IExec.while_measure {cond : ℕ} {body : IStmt} {A B tb : ℕ}
    (hc : cond ≤ A) (Inv : ℕ → VMState → Prop)
    (h0 : ∀ st, Inv 0 st → st.mem cond = 0)
    (hstep : ∀ k st, Inv (k + 1) st →
      st.mem cond = 0 ∨
      ∃ st' j, j ≤ k ∧ st.mem cond ≠ 0 ∧ IExec body st st' tb A B ∧ Inv j st') :
    ∀ k st, Inv k st →
      ∃ st', IExec (.whileNz cond body) st st' (1 + k * (1 + tb)) A B ∧
        st'.mem cond = 0 ∧ ∃ j ≤ k, Inv j st' := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro st hinv
    cases k with
    | zero =>
      have hz := h0 st hinv
      exact ⟨st, (IExec.while_false hc hz).weaken (by omega) le_rfl le_rfl, hz, 0, le_rfl, hinv⟩
    | succ k' =>
      rcases hstep k' st hinv with hz | ⟨st₁, j, hjk, hnz, hb, hinv₁⟩
      · exact ⟨st, (IExec.while_false hc hz).weaken (by omega) le_rfl le_rfl, hz,
          k' + 1, le_rfl, hinv⟩
      · obtain ⟨st₂, hr, hz₂, j₂, hj₂, hinv₂⟩ := ih j (by omega) st₁ hinv₁
        have ht : 1 + tb + (1 + j * (1 + tb)) ≤ 1 + (k' + 1) * (1 + tb) := by nlinarith
        exact ⟨st₂, (IExec.while_true hc hnz hb hr).weaken ht le_rfl le_rfl, hz₂,
          j₂, by omega, hinv₂⟩

lemma IStmtPolyComputable.of_nat_bounds {α β : Type} (ea : α → List Γ') (eb : β → List Γ')
    (f : α → β) (prog : IStmt) (c d : ℕ)
    (h : ∀ a : α,
      let N := (ea a).length
      ∃ m' inp',
        IExec prog ⟨fun _ => 0, ea a, []⟩ ⟨m', inp', eb (f a)⟩
          (c * (N + 1) ^ d) (c * (N + 1) ^ d) (c * (N + 1) ^ d)) :
    IStmtPolyComputable ea eb f := by
  obtain ⟨P, hP⟩ := poly_of_nat_bound (fun a => (ea a).length)
    (fun a => c * ((ea a).length + 1) ^ d) c d (fun _ => le_rfl)
  refine ⟨prog, P, P, P, fun a => ?_⟩
  obtain ⟨m', inp', hex⟩ := h a
  exact ⟨m', inp', hex.weaken (hP a) (hP a) (hP a)⟩

/-! ### Private Existential Single-Step Helpers (keep memory terms flat) -/

private lemma step_setConst (a : ℕ) (z : ℤ) (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (ha : a ≤ A) (hz : z.natAbs.size ≤ B) :
    ∃ m', IExec (.setConst a z) ⟨m, inp, out⟩ ⟨m', inp, out⟩ 1 A B ∧
      m' a = z ∧ ∀ k, k ≠ a → m' k = m k :=
  ⟨Function.update m a z, IExec.setConst ha hz, upd_eq m a z, fun _ hk => upd_ne m hk z⟩

private lemma step_copy (dst src : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hd : dst ≤ A) (hs : src ≤ A) :
    ∃ m', IExec (.copy dst src) ⟨m, inp, out⟩ ⟨m', inp, out⟩ 1 A B ∧
      m' dst = m src ∧ ∀ k, k ≠ dst → m' k = m k :=
  ⟨Function.update m dst (m src), IExec.copy hd hs, upd_eq m dst _, fun _ hk => upd_ne m hk _⟩

private lemma step_loadInd (dst ptr : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hd : dst ≤ A) (hp : ptr ≤ A) (hi : (m ptr).natAbs ≤ A) :
    ∃ m', IExec (.loadInd dst ptr) ⟨m, inp, out⟩ ⟨m', inp, out⟩ 1 A B ∧
      m' dst = m (m ptr).natAbs ∧ ∀ k, k ≠ dst → m' k = m k :=
  ⟨Function.update m dst (m (m ptr).natAbs), IExec.loadInd hd hp hi,
    upd_eq m dst _, fun _ hk => upd_ne m hk _⟩

private lemma step_storeInd (ptr src : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hp : ptr ≤ A) (hs : src ≤ A) (hi : (m ptr).natAbs ≤ A) :
    ∃ m', IExec (.storeInd ptr src) ⟨m, inp, out⟩ ⟨m', inp, out⟩ 1 A B ∧
      m' (m ptr).natAbs = m src ∧ ∀ k, k ≠ (m ptr).natAbs → m' k = m k :=
  ⟨Function.update m (m ptr).natAbs (m src), IExec.storeInd hp hs hi,
    upd_eq m _ _, fun _ hk => upd_ne m hk _⟩

private lemma step_binOp (op : VBinOp) (dst a b : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hd : dst ≤ A) (ha : a ≤ A) (hb : b ≤ A)
    (hv : (op.eval (m a) (m b)).natAbs.size ≤ B) :
    ∃ m', IExec (.binOp op dst a b) ⟨m, inp, out⟩ ⟨m', inp, out⟩ 1 A B ∧
      m' dst = op.eval (m a) (m b) ∧ ∀ k, k ≠ dst → m' k = m k :=
  ⟨Function.update m dst (op.eval (m a) (m b)), IExec.binOp hd ha hb hv,
    upd_eq m dst _, fun _ hk => upd_ne m hk _⟩

private lemma step_readIn (dst : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hd : dst ≤ A) (h3 : 3 ≤ B) :
    ∃ m', IExec (.readIn dst) ⟨m, inp, out⟩ ⟨m', inp.tail, out⟩ 1 A B ∧
      m' dst = symCode inp.head? ∧ ∀ k, k ≠ dst → m' k = m k :=
  ⟨Function.update m dst (symCode inp.head?), IExec.readIn hd h3,
    upd_eq m dst _, fun _ hk => upd_ne m hk _⟩

/-! ## 4. Small Macros & Control Flow -/

def iSeq : List IStmt → IStmt
  | [] => .nop
  | s :: ss => .seq s (iSeq ss)

lemma iSeq_nil (st : VMState) (A B : ℕ) : IExec (iSeq []) st st 1 A B :=
  IExec.nop st A B

lemma iSeq_cons {s : IStmt} {ss : List IStmt} {st₁ st₂ st₃ : VMState} {t₁ t₂ A B : ℕ}
    (h₁ : IExec s st₁ st₂ t₁ A B) (h₂ : IExec (iSeq ss) st₂ st₃ t₂ A B) :
    IExec (iSeq (s :: ss)) st₁ st₃ (t₁ + t₂) A B :=
  IExec.seq h₁ h₂

lemma iSeq_append {ss₁ ss₂ : List IStmt} {st₁ st₂ st₃ : VMState} {t₁ t₂ A B : ℕ}
    (h₁ : IExec (iSeq ss₁) st₁ st₂ t₁ A B) (h₂ : IExec (iSeq ss₂) st₂ st₃ t₂ A B) :
    IExec (iSeq (ss₁ ++ ss₂)) st₁ st₃ (t₁ + t₂) A B := by
  induction ss₁ generalizing st₁ t₁ with
  | nil =>
    rcases h₁ with ⟨k₁, hk₁, hs₁⟩
    cases hs₁
    exact h₂.weaken (by omega) le_rfl le_rfl
  | cons s ss ih =>
    rcases h₁ with ⟨k₁, hk₁, hs₁⟩
    cases hs₁ with
    | seq ha hb =>
      rename_i st_mid ka kb
      have hrest := ih ⟨kb, le_rfl, hb⟩
      exact (IExec.seq ⟨ka, le_rfl, ha⟩ hrest).weaken (by omega) le_rfl le_rfl

lemma iSeq_fold {α : Type*} (f : α → IStmt) (Inv : List α → VMState → Prop) (tb A B : ℕ)
    (l : List α) (st : VMState) (hinit : Inv [] st)
    (hstep : ∀ pre a st₁, a ∈ l → Inv pre st₁ →
      ∃ st₂, IExec (f a) st₁ st₂ tb A B ∧ Inv (pre ++ [a]) st₂) :
    ∃ st', IExec (iSeq (l.map f)) st st' (l.length * tb + 1) A B ∧ Inv l st' := by
  have aux : ∀ (rem pre : List α) (st₁ : VMState), (∀ a ∈ rem, a ∈ l) → Inv pre st₁ →
      ∃ st₂, IExec (iSeq (rem.map f)) st₁ st₂ (rem.length * tb + 1) A B ∧ Inv (pre ++ rem) st₂ := by
    intro rem
    induction rem with
    | nil =>
      intro pre st₁ _ hinv
      exact ⟨st₁, (iSeq_nil st₁ A B).weaken (by omega) le_rfl le_rfl, by simpa using hinv⟩
    | cons a as ih =>
      intro pre st₁ hmem hinv
      obtain ⟨st₂, h₁, hinv₂⟩ := hstep pre a st₁ (hmem a List.mem_cons_self) hinv
      obtain ⟨st₃, h₂, hinv₃⟩ := ih (pre ++ [a]) st₂ (fun x hx => hmem x (List.mem_cons_of_mem a hx)) hinv₂
      have ht : tb + (as.length * tb + 1) ≤ (a :: as).length * tb + 1 := by
        simp only [List.length_cons]; nlinarith
      exact ⟨st₃, (iSeq_cons h₁ h₂).weaken ht le_rfl le_rfl, by simpa [List.append_assoc] using hinv₃⟩
  simpa using aux l [] st (fun _ h => h) hinit

def iIfZero (cond : ℕ) (body : IStmt) : IStmt := .ite cond .nop body
def iIfNz (cond : ℕ) (body : IStmt) : IStmt := .ite cond body .nop

lemma iIfZero_true {cond : ℕ} {body : IStmt} {st st' : VMState} {t A B : ℕ}
    (hc : cond ≤ A) (hz : st.mem cond = 0) (hb : IExec body st st' t A B) :
    IExec (iIfZero cond body) st st' (t + 1) A B :=
  IExec.ite_false hc hz hb

lemma iIfZero_false {cond : ℕ} {body : IStmt} {st : VMState} {A B : ℕ}
    (hc : cond ≤ A) (hnz : st.mem cond ≠ 0) :
    IExec (iIfZero cond body) st st 2 A B :=
  IExec.ite_true hc hnz (IExec.nop st A B)

lemma iIfNz_true {cond : ℕ} {body : IStmt} {st st' : VMState} {t A B : ℕ}
    (hc : cond ≤ A) (hnz : st.mem cond ≠ 0) (hb : IExec body st st' t A B) :
    IExec (iIfNz cond body) st st' (t + 1) A B :=
  IExec.ite_true hc hnz hb

lemma iIfNz_false {cond : ℕ} {body : IStmt} {st : VMState} {A B : ℕ}
    (hc : cond ≤ A) (hz : st.mem cond = 0) :
    IExec (iIfNz cond body) st st 2 A B :=
  IExec.ite_false hc hz (IExec.nop st A B)

def iNeg (dst src tmp : ℕ) : IStmt :=
  .seq (.setConst tmp 0) (.binOp .sub dst tmp src)

lemma iNeg_spec (dst src tmp : ℕ) (st : VMState) (A B : ℕ)
    (hne : tmp ≠ src) (hd : dst ≤ A) (hs : src ≤ A) (ht : tmp ≤ A)
    (hB : (st.mem src).natAbs.size ≤ B) :
    ∃ m', IExec (iNeg dst src tmp) st ⟨m', st.inp, st.out⟩ 2 A B ∧
      m' dst = -st.mem src ∧ ∀ k, k ≠ dst → k ≠ tmp → m' k = st.mem k := by
  obtain ⟨m₁, h₁, hm₁t, hf₁⟩ := step_setConst tmp 0 st.mem st.inp st.out A B ht (by simp)
  have hv : (VBinOp.sub.eval (m₁ tmp) (m₁ src)).natAbs.size ≤ B := by
    simpa [VBinOp.eval, hm₁t, hf₁ src hne.symm] using hB
  obtain ⟨m₂, h₂, hm₂d, hf₂⟩ := step_binOp .sub dst tmp src m₁ st.inp st.out A B hd ht hs hv
  refine ⟨m₂, IExec.seq h₁ h₂, ?_, fun k hkd hkt => (hf₂ k hkd).trans (hf₁ k hkt)⟩
  simp [VBinOp.eval, hm₂d, hm₁t, hf₁ src hne.symm]

def iLe (dst a b tmp : ℕ) : IStmt :=
  .seq (.binOp .lt tmp b a) (.seq (.setConst dst 1) (.binOp .sub dst dst tmp))

lemma iLe_spec (dst a b tmp : ℕ) (st : VMState) (A B : ℕ)
    (hta : tmp ≠ a) (htb : tmp ≠ b) (hdt : dst ≠ tmp)
    (hd : dst ≤ A) (ha : a ≤ A) (hb : b ≤ A) (ht : tmp ≤ A)
    (hB : 1 ≤ B) :
    ∃ m', IExec (iLe dst a b tmp) st ⟨m', st.inp, st.out⟩ 3 A B ∧
      m' dst = (if st.mem a ≤ st.mem b then 1 else 0) ∧
      ∀ k, k ≠ dst → k ≠ tmp → m' k = st.mem k := by
  obtain ⟨m₁, h₁, hm₁t, hf₁⟩ := step_binOp .lt tmp b a st.mem st.inp st.out A B ht hb ha
    (size_zero_one_le hB)
  obtain ⟨m₂, h₂, hm₂d, hf₂⟩ := step_setConst dst 1 m₁ st.inp st.out A B hd
    ((Nat.size_le.mpr (by decide) : (1 : ℤ).natAbs.size ≤ 1).trans hB)
  have hm₂t : m₂ tmp = if st.mem b < st.mem a then 1 else 0 := (hf₂ tmp hdt.symm).trans hm₁t
  have hsub : m₂ dst - m₂ tmp = if st.mem a ≤ st.mem b then 1 else 0 := by
    rw [hm₂d, hm₂t]
    split_ifs <;> omega
  have hv : (VBinOp.sub.eval (m₂ dst) (m₂ tmp)).natAbs.size ≤ B := by
    simp only [VBinOp.eval, hsub]
    exact size_zero_one_le hB
  obtain ⟨m₃, h₃, hm₃d, hf₃⟩ := step_binOp .sub dst dst tmp m₂ st.inp st.out A B hd hd ht hv
  refine ⟨m₃, (IExec.seq h₁ (IExec.seq h₂ h₃)).weaken (by omega) le_rfl le_rfl, ?_,
    fun k hkd hkt => ((hf₃ k hkd).trans (hf₂ k hkd)).trans (hf₁ k hkt)⟩
  simpa [VBinOp.eval, hsub] using hm₃d

def iNot (dst src tmp : ℕ) : IStmt :=
  .seq (.setConst tmp 0) (.binOp .eq dst src tmp)

lemma iNot_spec (dst src tmp : ℕ) (st : VMState) (A B : ℕ)
    (hne : tmp ≠ src) (hd : dst ≤ A) (hs : src ≤ A) (ht : tmp ≤ A) (hB : 1 ≤ B) :
    ∃ m', IExec (iNot dst src tmp) st ⟨m', st.inp, st.out⟩ 2 A B ∧
      m' dst = (if st.mem src = 0 then 1 else 0) ∧
      ∀ k, k ≠ dst → k ≠ tmp → m' k = st.mem k := by
  obtain ⟨m₁, h₁, hm₁t, hf₁⟩ := step_setConst tmp 0 st.mem st.inp st.out A B ht (by simp)
  obtain ⟨m₂, h₂, hm₂d, hf₂⟩ := step_binOp .eq dst src tmp m₁ st.inp st.out A B hd hs ht
    (size_zero_one_le hB)
  refine ⟨m₂, IExec.seq h₁ h₂, ?_, fun k hkd hkt => (hf₂ k hkd).trans (hf₁ k hkt)⟩
  simp [VBinOp.eval, hm₂d, hm₁t, hf₁ src hne.symm]

def iAnd (dst a b : ℕ) : IStmt := .binOp .mul dst a b

lemma iAnd_spec (dst a b : ℕ) (st : VMState) (A B : ℕ)
    (hd : dst ≤ A) (ha : a ≤ A) (hb : b ≤ A)
    (hv : (st.mem a * st.mem b).natAbs.size ≤ B) :
    ∃ m', IExec (iAnd dst a b) st ⟨m', st.inp, st.out⟩ 1 A B ∧
      m' dst = st.mem a * st.mem b ∧ ∀ k, k ≠ dst → m' k = st.mem k :=
  step_binOp .mul dst a b st.mem st.inp st.out A B hd ha hb hv

def iInc (a tmp : ℕ) : IStmt :=
  .seq (.setConst tmp 1) (.binOp .add a a tmp)

lemma iInc_spec (a tmp : ℕ) (st : VMState) (A B : ℕ)
    (hne : tmp ≠ a) (ha : a ≤ A) (ht : tmp ≤ A)
    (h1 : 1 ≤ B) (hv : (st.mem a + 1).natAbs.size ≤ B) :
    ∃ m', IExec (iInc a tmp) st ⟨m', st.inp, st.out⟩ 2 A B ∧
      m' a = st.mem a + 1 ∧ ∀ k, k ≠ a → k ≠ tmp → m' k = st.mem k := by
  obtain ⟨m₁, h₁, hm₁t, hf₁⟩ := step_setConst tmp 1 st.mem st.inp st.out A B ht
    ((Nat.size_le.mpr (by decide) : (1 : ℤ).natAbs.size ≤ 1).trans h1)
  have hm₁a : m₁ a = st.mem a := hf₁ a hne.symm
  have hv' : (VBinOp.add.eval (m₁ a) (m₁ tmp)).natAbs.size ≤ B := by
    simpa [VBinOp.eval, hm₁a, hm₁t] using hv
  obtain ⟨m₂, h₂, hm₂a, hf₂⟩ := step_binOp .add a a tmp m₁ st.inp st.out A B ha ha ht hv'
  refine ⟨m₂, IExec.seq h₁ h₂, ?_, fun k hka hkt => (hf₂ k hka).trans (hf₁ k hkt)⟩
  simp [VBinOp.eval, hm₂a, hm₁a, hm₁t]

def iDec (a tmp : ℕ) : IStmt :=
  .seq (.setConst tmp 1) (.binOp .sub a a tmp)

lemma iDec_spec (a tmp : ℕ) (st : VMState) (A B : ℕ)
    (hne : tmp ≠ a) (ha : a ≤ A) (ht : tmp ≤ A)
    (h1 : 1 ≤ B) (hv : (st.mem a - 1).natAbs.size ≤ B) :
    ∃ m', IExec (iDec a tmp) st ⟨m', st.inp, st.out⟩ 2 A B ∧
      m' a = st.mem a - 1 ∧ ∀ k, k ≠ a → k ≠ tmp → m' k = st.mem k := by
  obtain ⟨m₁, h₁, hm₁t, hf₁⟩ := step_setConst tmp 1 st.mem st.inp st.out A B ht
    ((Nat.size_le.mpr (by decide) : (1 : ℤ).natAbs.size ≤ 1).trans h1)
  have hm₁a : m₁ a = st.mem a := hf₁ a hne.symm
  have hv' : (VBinOp.sub.eval (m₁ a) (m₁ tmp)).natAbs.size ≤ B := by
    simpa [VBinOp.eval, hm₁a, hm₁t] using hv
  obtain ⟨m₂, h₂, hm₂a, hf₂⟩ := step_binOp .sub a a tmp m₁ st.inp st.out A B ha ha ht hv'
  refine ⟨m₂, IExec.seq h₁ h₂, ?_, fun k hka hkt => (hf₂ k hka).trans (hf₁ k hkt)⟩
  simp [VBinOp.eval, hm₂a, hm₁a, hm₁t]

private lemma step_neg (dst src tmp : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hne : tmp ≠ src) (hd : dst ≤ A) (hs : src ≤ A) (ht : tmp ≤ A)
    (hB : (m src).natAbs.size ≤ B) :
    ∃ m', IExec (iNeg dst src tmp) ⟨m, inp, out⟩ ⟨m', inp, out⟩ 2 A B ∧
      m' dst = -m src ∧ ∀ k, k ≠ dst → k ≠ tmp → m' k = m k :=
  iNeg_spec dst src tmp ⟨m, inp, out⟩ A B hne hd hs ht hB

private lemma step_inc (a tmp : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hne : tmp ≠ a) (ha : a ≤ A) (ht : tmp ≤ A)
    (h1 : 1 ≤ B) (hv : (m a + 1).natAbs.size ≤ B) :
    ∃ m', IExec (iInc a tmp) ⟨m, inp, out⟩ ⟨m', inp, out⟩ 2 A B ∧
      m' a = m a + 1 ∧ ∀ k, k ≠ a → k ≠ tmp → m' k = m k :=
  iInc_spec a tmp ⟨m, inp, out⟩ A B hne ha ht h1 hv

private lemma step_dec (a tmp : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
    (hne : tmp ≠ a) (ha : a ≤ A) (ht : tmp ≤ A)
    (h1 : 1 ≤ B) (hv : (m a - 1).natAbs.size ≤ B) :
    ∃ m', IExec (iDec a tmp) ⟨m, inp, out⟩ ⟨m', inp, out⟩ 2 A B ∧
      m' a = m a - 1 ∧ ∀ k, k ≠ a → k ≠ tmp → m' k = m k :=
  iDec_spec a tmp ⟨m, inp, out⟩ A B hne ha ht h1 hv

def iAddConst (dst src : ℕ) (c : ℤ) (tmp : ℕ) : IStmt :=
  .seq (.setConst tmp c) (.binOp .add dst src tmp)

lemma iAddConst_spec (dst src : ℕ) (c : ℤ) (tmp : ℕ) (st : VMState) (A B : ℕ)
    (hne : tmp ≠ src) (hd : dst ≤ A) (hs : src ≤ A) (ht : tmp ≤ A)
    (hc : c.natAbs.size ≤ B) (hv : (st.mem src + c).natAbs.size ≤ B) :
    ∃ m', IExec (iAddConst dst src c tmp) st ⟨m', st.inp, st.out⟩ 2 A B ∧
      m' dst = st.mem src + c ∧ ∀ k, k ≠ dst → k ≠ tmp → m' k = st.mem k := by
  obtain ⟨m₁, h₁, hm₁t, hf₁⟩ := step_setConst tmp c st.mem st.inp st.out A B ht hc
  have hm₁s : m₁ src = st.mem src := hf₁ src hne.symm
  have hv' : (VBinOp.add.eval (m₁ src) (m₁ tmp)).natAbs.size ≤ B := by
    simpa [VBinOp.eval, hm₁s, hm₁t] using hv
  obtain ⟨m₂, h₂, hm₂d, hf₂⟩ := step_binOp .add dst src tmp m₁ st.inp st.out A B hd hs ht hv'
  refine ⟨m₂, IExec.seq h₁ h₂, ?_, fun k hkd hkt => (hf₂ k hkd).trans (hf₁ k hkt)⟩
  simp [VBinOp.eval, hm₂d, hm₁s, hm₁t]

def iAddIdx (dst base idx : ℕ) : IStmt := .binOp .add dst base idx

def iLoadArr (dst baseSlot idxSlot tmp : ℕ) : IStmt :=
  .seq (.binOp .add tmp baseSlot idxSlot) (.loadInd dst tmp)

lemma iLoadArr_spec (dst baseSlot idxSlot tmp : ℕ) (st : VMState) (base idx A B : ℕ)
    (hbase : st.mem baseSlot = (base : ℤ)) (hidx : st.mem idxSlot = (idx : ℤ))
    (ht_arr : tmp ≠ base + idx)
    (hd : dst ≤ A) (hb : baseSlot ≤ A) (hi : idxSlot ≤ A) (ht : tmp ≤ A)
    (haddr : base + idx ≤ A) (hB : A.size ≤ B) :
    ∃ m', IExec (iLoadArr dst baseSlot idxSlot tmp) st ⟨m', st.inp, st.out⟩ 2 A B ∧
      m' dst = st.mem (base + idx) ∧ ∀ k, k ≠ dst → k ≠ tmp → m' k = st.mem k := by
  have hsum : VBinOp.add.eval (st.mem baseSlot) (st.mem idxSlot) = ((base + idx : ℕ) : ℤ) := by
    simp [VBinOp.eval, hbase, hidx]
  have hv : (VBinOp.add.eval (st.mem baseSlot) (st.mem idxSlot)).natAbs.size ≤ B := by
    rw [hsum, Int.natAbs_natCast]
    exact (size_mono haddr).trans hB
  obtain ⟨m₁, h₁, hm₁t, hf₁⟩ := step_binOp .add tmp baseSlot idxSlot st.mem st.inp st.out A B ht hb hi hv
  have hm₁t' : (m₁ tmp).natAbs = base + idx := by rw [hm₁t, hsum, Int.natAbs_natCast]
  obtain ⟨m₂, h₂, hm₂d, hf₂⟩ := step_loadInd dst tmp m₁ st.inp st.out A B hd ht (by omega)
  refine ⟨m₂, IExec.seq h₁ h₂, ?_, fun k hkd hkt => (hf₂ k hkd).trans (hf₁ k hkt)⟩
  rw [hm₂d, hm₁t', hf₁ (base + idx) ht_arr.symm]

def iStoreArr (baseSlot idxSlot srcSlot tmp : ℕ) : IStmt :=
  .seq (.binOp .add tmp baseSlot idxSlot) (.storeInd tmp srcSlot)

lemma iStoreArr_spec (baseSlot idxSlot srcSlot tmp : ℕ) (st : VMState) (base idx A B : ℕ)
    (hbase : st.mem baseSlot = (base : ℤ)) (hidx : st.mem idxSlot = (idx : ℤ))
    (ht_src : tmp ≠ srcSlot)
    (hb : baseSlot ≤ A) (hi : idxSlot ≤ A) (hs : srcSlot ≤ A) (ht : tmp ≤ A)
    (haddr : base + idx ≤ A) (hB : A.size ≤ B) :
    ∃ m', IExec (iStoreArr baseSlot idxSlot srcSlot tmp) st ⟨m', st.inp, st.out⟩ 2 A B ∧
      m' (base + idx) = st.mem srcSlot ∧
      ∀ k, k ≠ base + idx → k ≠ tmp → m' k = st.mem k := by
  have hsum : VBinOp.add.eval (st.mem baseSlot) (st.mem idxSlot) = ((base + idx : ℕ) : ℤ) := by
    simp [VBinOp.eval, hbase, hidx]
  have hv : (VBinOp.add.eval (st.mem baseSlot) (st.mem idxSlot)).natAbs.size ≤ B := by
    rw [hsum, Int.natAbs_natCast]
    exact (size_mono haddr).trans hB
  obtain ⟨m₁, h₁, hm₁t, hf₁⟩ := step_binOp .add tmp baseSlot idxSlot st.mem st.inp st.out A B ht hb hi hv
  have hm₁t' : (m₁ tmp).natAbs = base + idx := by rw [hm₁t, hsum, Int.natAbs_natCast]
  obtain ⟨m₂, h₂, hm₂a, hf₂⟩ := step_storeInd tmp srcSlot m₁ st.inp st.out A B ht hs (by omega)
  refine ⟨m₂, IExec.seq h₁ h₂, ?_, fun k hka hkt => (hf₂ k (by omega)).trans (hf₁ k hkt)⟩
  rw [← hm₁t', hm₂a, hf₁ srcSlot ht_src.symm]

def iForRange (idx limit tmp : ℕ) (body : IStmt) : IStmt :=
  .seq (.setConst idx 0) <|
  .seq (.binOp .lt tmp idx limit) <|
  .whileNz tmp (.seq body (.seq (iInc idx tmp) (.binOp .lt tmp idx limit)))

lemma iForRange_spec_vm (idx limit tmp : ℕ) (body : IStmt)
    (st : VMState) (L tb A B : ℕ)
    (hlim : st.mem limit = (L : ℤ))
    (h_il : idx ≠ limit) (h_it : idx ≠ tmp) (h_lt : limit ≠ tmp)
    (hiA : idx ≤ A) (hlA : limit ≤ A) (htA : tmp ≤ A)
    (hB : max L.size 1 ≤ B)
    (Inv : ℕ → VMState → Prop)
    (hInv_frame : ∀ i st₁ st₂, st₁.inp = st₂.inp → st₁.out = st₂.out →
      (∀ k, k ≠ idx → k ≠ tmp → st₁.mem k = st₂.mem k) → Inv i st₁ → Inv i st₂)
    (hinit : Inv 0 st)
    (hbody : ∀ i st₁, i < L → st₁.mem idx = (i : ℤ) → st₁.mem limit = (L : ℤ) →
      Inv i st₁ →
      ∃ st₂, IExec body st₁ st₂ tb A B ∧
        st₂.mem idx = (i : ℤ) ∧ st₂.mem limit = (L : ℤ) ∧ Inv (i + 1) st₂) :
    ∃ st', IExec (iForRange idx limit tmp body) st st' (3 + L * (tb + 4)) A B ∧
      st'.mem idx = (L : ℤ) ∧ st'.mem limit = (L : ℤ) ∧ st'.mem tmp = 0 ∧ Inv L st' := by
  have h1 : 1 ≤ B := (le_max_right _ _).trans hB
  have hLB : L.size ≤ B := (le_max_left _ _).trans hB
  obtain ⟨m₁, h₁, hm₁i, hf₁⟩ := step_setConst idx 0 st.mem st.inp st.out A B hiA (by simp)
  obtain ⟨m₂, h₂, hm₂t, hf₂⟩ := step_binOp .lt tmp idx limit m₁ st.inp st.out A B htA hiA hlA
    (size_zero_one_le h1)
  let LInv : ℕ → VMState → Prop := fun rem s =>
    ∃ i ≤ L, rem = L - i ∧ s.mem idx = (i : ℤ) ∧ s.mem limit = (L : ℤ) ∧
      s.mem tmp = (if i < L then 1 else 0) ∧ Inv i s
  have hLInv0 : ∀ s, LInv 0 s → s.mem tmp = 0 := by
    rintro s ⟨i, hiL, hrem, _, _, hst, _⟩
    have : ¬ i < L := by omega
    simp [hst, this]
  have hLStep : ∀ rem s, LInv (rem + 1) s →
      s.mem tmp = 0 ∨
      ∃ s' j, j ≤ rem ∧ s.mem tmp ≠ 0 ∧
        IExec (.seq body (.seq (iInc idx tmp) (.binOp .lt tmp idx limit))) s s' (tb + 3) A B ∧
        LInv j s' := by
    rintro rem s ⟨i, hiL, hrem, hsi, hsl, hst, hsinv⟩
    have hilt : i < L := by omega
    have hnz : s.mem tmp ≠ 0 := by simp [hst, hilt]
    right
    obtain ⟨s₁, hb, hs₁i, hs₁l, hs₁inv⟩ := hbody i s hilt hsi hsl hsinv
    have hincB : (s₁.mem idx + 1).natAbs.size ≤ B := by
      have heq : (s₁.mem idx + 1).natAbs = i + 1 := by omega
      rw [heq]
      exact (size_mono (by omega : i + 1 ≤ L)).trans hLB
    obtain ⟨m₃, hinc, hm₃i, hf₃⟩ := iInc_spec idx tmp s₁ A B h_it.symm hiA htA h1 hincB
    have hm₃i' : m₃ idx = ((i + 1 : ℕ) : ℤ) := by omega
    have hm₃l : m₃ limit = (L : ℤ) := (hf₃ limit h_il.symm h_lt).trans hs₁l
    obtain ⟨m₄, hlt, hm₄t, hf₄⟩ := step_binOp .lt tmp idx limit m₃ s₁.inp s₁.out A B htA hiA hlA
      (size_zero_one_le h1)
    have hm₄i : m₄ idx = ((i + 1 : ℕ) : ℤ) := (hf₄ idx h_it).trans hm₃i'
    have hm₄l : m₄ limit = (L : ℤ) := (hf₄ limit h_lt).trans hm₃l
    have hm₄t' : m₄ tmp = (if i + 1 < L then 1 else 0) := by
      simp only [VBinOp.eval, hm₄t, hm₃i', hm₃l]
      split_ifs <;> omega
    have hinv₄ : Inv (i + 1) ⟨m₄, s₁.inp, s₁.out⟩ :=
      hInv_frame (i + 1) s₁ ⟨m₄, s₁.inp, s₁.out⟩ rfl rfl
        (fun k hki hkt => ((hf₄ k hkt).trans (hf₃ k hki hkt)).symm) hs₁inv
    refine ⟨⟨m₄, s₁.inp, s₁.out⟩, rem, le_rfl, hnz,
      (IExec.seq hb (IExec.seq hinc hlt)).weaken (by omega) le_rfl le_rfl,
      i + 1, by omega, by omega, hm₄i, hm₄l, hm₄t', hinv₄⟩
  have hLinit : LInv L ⟨m₂, st.inp, st.out⟩ := by
    have hm₂i : m₂ idx = (0 : ℤ) := (hf₂ idx h_it).trans hm₁i
    have hm₂l : m₂ limit = (L : ℤ) := ((hf₂ limit h_lt).trans (hf₁ limit h_il.symm)).trans hlim
    have hm₂t' : m₂ tmp = (if 0 < L then 1 else 0) := by
      have hm₁l : m₁ limit = (L : ℤ) := (hf₁ limit h_il.symm).trans hlim
      simp [VBinOp.eval, hm₂t, hm₁i, hm₁l]
    have hinv₂ : Inv 0 ⟨m₂, st.inp, st.out⟩ :=
      hInv_frame 0 st ⟨m₂, st.inp, st.out⟩ rfl rfl
        (fun k hki hkt => ((hf₂ k hkt).trans (hf₁ k hki)).symm) hinit
    exact ⟨0, Nat.zero_le L, by omega, hm₂i, hm₂l, hm₂t', hinv₂⟩
  obtain ⟨st', hw, hst't, _, _, i, hiL, _, hst'i, hst'l, hst't_eq, hst'inv⟩ :=
    IExec.while_measure htA LInv hLInv0 hLStep L ⟨m₂, st.inp, st.out⟩ hLinit
  have hi_eq : i = L := by
    by_contra hne
    have : i < L := by omega
    simp [this] at hst't_eq
    omega
  subst hi_eq
  refine ⟨st', (IExec.seq h₁ (IExec.seq h₂ hw)).weaken ?_ le_rfl le_rfl,
    hst'i, hst'l, hst't, hst'inv⟩
  rw [show 1 + (tb + 3) = tb + 4 by omega]
  omega

lemma iForRange_spec (idx limit tmp : ℕ) (body : IStmt)
    (st : VMState) (L tb A B : ℕ)
    (hlim : st.mem limit = (L : ℤ))
    (h_il : idx ≠ limit) (h_it : idx ≠ tmp) (h_lt : limit ≠ tmp)
    (hiA : idx ≤ A) (hlA : limit ≤ A) (htA : tmp ≤ A)
    (hB : max L.size 1 ≤ B)
    (Inv : ℕ → (ℕ → ℤ) → List Γ' → Prop)
    (hInv_frame : ∀ i m₁ m₂ out,
      (∀ k, k ≠ idx → k ≠ tmp → m₁ k = m₂ k) → Inv i m₁ out → Inv i m₂ out)
    (hinit : Inv 0 st.mem st.out)
    (hbody : ∀ i m₁ out₁, i < L → m₁ idx = (i : ℤ) → m₁ limit = (L : ℤ) →
      Inv i m₁ out₁ →
      ∃ m₂ out₂, IExec body ⟨m₁, st.inp, out₁⟩ ⟨m₂, st.inp, out₂⟩ tb A B ∧
        m₂ idx = (i : ℤ) ∧ m₂ limit = (L : ℤ) ∧ Inv (i + 1) m₂ out₂) :
    ∃ m' out', IExec (iForRange idx limit tmp body) st ⟨m', st.inp, out'⟩ (3 + L * (tb + 4)) A B ∧
      m' idx = (L : ℤ) ∧ m' limit = (L : ℤ) ∧ m' tmp = 0 ∧ Inv L m' out' := by
  obtain ⟨st', hex, hi, hl, ht, hinp, hinv⟩ :=
    iForRange_spec_vm idx limit tmp body st L tb A B hlim h_il h_it h_lt hiA hlA htA hB
      (fun i s => s.inp = st.inp ∧ Inv i s.mem s.out)
      (fun i s₁ s₂ hinp' hout' hf ⟨hs, hi'⟩ =>
        ⟨hinp'.symm.trans hs, hout' ▸ hInv_frame i s₁.mem s₂.mem s₁.out hf hi'⟩)
      ⟨rfl, hinit⟩
      (fun i s₁ hilt hsi hsl ⟨hs_inp, hsi'⟩ => by
        obtain ⟨m₂, out₂, hb, hm₂i, hm₂l, hm₂inv⟩ := hbody i s₁.mem s₁.out hilt hsi hsl hsi'
        refine ⟨⟨m₂, st.inp, out₂⟩, ?_, hm₂i, hm₂l, rfl, hm₂inv⟩
        cases s₁; dsimp only at hs_inp hb ⊢; rwa [hs_inp])
  cases st'
  dsimp only at hinp
  subst hinp
  exact ⟨_, _, hex, hi, hl, ht, hinv⟩

lemma iForRange_spec_const (idx limit tmp : ℕ) (body : IStmt)
    (st : VMState) (L tb A B : ℕ)
    (hlim : st.mem limit = (L : ℤ))
    (h_il : idx ≠ limit) (h_it : idx ≠ tmp) (h_lt : limit ≠ tmp)
    (hiA : idx ≤ A) (hlA : limit ≤ A) (htA : tmp ≤ A)
    (hB : max L.size 1 ≤ B)
    (Inv : ℕ → (ℕ → ℤ) → Prop)
    (hInv_frame : ∀ i m₁ m₂,
      (∀ k, k ≠ idx → k ≠ tmp → m₁ k = m₂ k) → Inv i m₁ → Inv i m₂)
    (hinit : Inv 0 st.mem)
    (hbody : ∀ i m₁, i < L → m₁ idx = (i : ℤ) → m₁ limit = (L : ℤ) →
      Inv i m₁ →
      ∃ m₂, IExec body ⟨m₁, st.inp, st.out⟩ ⟨m₂, st.inp, st.out⟩ tb A B ∧
        m₂ idx = (i : ℤ) ∧ m₂ limit = (L : ℤ) ∧ Inv (i + 1) m₂) :
    ∃ m', IExec (iForRange idx limit tmp body) st ⟨m', st.inp, st.out⟩ (3 + L * (tb + 4)) A B ∧
      m' idx = (L : ℤ) ∧ m' limit = (L : ℤ) ∧ m' tmp = 0 ∧ Inv L m' := by
  obtain ⟨m', out', hex, hi, hl, ht, hout, hinv⟩ :=
    iForRange_spec idx limit tmp body st L tb A B hlim h_il h_it h_lt hiA hlA htA hB
      (fun i m out => out = st.out ∧ Inv i m)
      (fun i m₁ m₂ _ hf ⟨ho, hi'⟩ => ⟨ho, hInv_frame i m₁ m₂ hf hi'⟩)
      ⟨rfl, hinit⟩
      (fun i m₁ out₁ hilt hmi hml ⟨ho, hmi'⟩ => by
        subst ho
        obtain ⟨m₂, hb, hm₂i, hm₂l, hm₂inv⟩ := hbody i m₁ hilt hmi hml hmi'
        exact ⟨m₂, st.out, hb, hm₂i, hm₂l, rfl, hm₂inv⟩)
  subst hout
  exact ⟨m', hex, hi, hl, ht, hinv⟩

def iEmitList (gs : List Γ') : IStmt := iSeq (gs.map .emit)

lemma iEmitList_spec (gs : List Γ') (st : VMState) (A B : ℕ) :
    IExec (iEmitList gs) st ⟨st.mem, st.inp, st.out ++ gs⟩ (gs.length + 1) A B := by
  induction gs generalizing st with
  | nil => simpa [iEmitList] using iSeq_nil st A B
  | cons g gs ih =>
    have h₁ := IExec.emit g st A B
    have h₂ := ih { st with out := st.out ++ [g] }
    have hex := iSeq_cons h₁ h₂
    simp only [iEmitList, List.map_cons, List.length_cons]
    refine (hex.weaken (by omega) le_rfl le_rfl).eq_out ?_
    simp [List.append_assoc]

/-! ## 5. Bit-Level Encoding / Decoding & Rational Normalization Helpers -/

lemma encodeNat_zero : encodeNat 0 = [] := by
  simp [encodeNat, encodeNum]

lemma encodeNat_pos {k : ℕ} (hk : 0 < k) :
    encodeNat k = decide (k % 2 = 1) :: encodeNat (k / 2) := by
  have hm_eq : ((k : Num) : ℕ) = k := Num.to_of_nat k
  have hnat : encodeNat k = encodeNum (k : Num) := rfl
  rw [hnat]
  generalize hm : (k : Num) = m at hm_eq ⊢
  cases m with
  | zero =>
    have : k = 0 := hm_eq.symm
    omega
  | pos p =>
    have hp : (p : ℕ) = k := hm_eq
    cases p with
    | one =>
      have hk1 : k = 1 := hp.symm
      subst hk1; simp [encodeNum, encodePosNum, encodeNat_zero]
    | bit0 q =>
      have hq : k = (q : ℕ) + (q : ℕ) := by
        rw [← hp, PosNum.cast_bit0]
      have hdiv : k / 2 = (q : ℕ) := by omega
      have hmod : k % 2 = 0 := by omega
      rw [hmod, hdiv]
      simp only [encodeNum, encodePosNum, encodeNat, show ¬ (0 = 1) by omega, decide_false,
        List.cons.injEq, true_and]
      have hq_num : ((q : ℕ) : Num) = Num.pos q := by
        simp
      rw [hq_num]
    | bit1 q =>
      have hq : k = (q : ℕ) + (q : ℕ) + 1 := by
        rw [← hp, PosNum.cast_bit1]
      have hdiv : k / 2 = (q : ℕ) := by omega
      have hmod : k % 2 = 1 := by omega
      rw [hmod, hdiv]
      simp only [encodeNum, encodePosNum, encodeNat, decide_true, List.cons.injEq, true_and]
      have hq_num : ((q : ℕ) : Num) = Num.pos q := by
        simp
      rw [hq_num]

def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

lemma bitsVal_lt_two_pow (bs : List Bool) : bitsVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    cases b <;> simp [bitsVal, pow_succ] <;> omega

lemma bitsVal_encodeNat (k : ℕ) : bitsVal (encodeNat k) = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [encodeNat_zero, bitsVal]
    · rw [encodeNat_pos hk, bitsVal, ih (k / 2) (by omega)]
      by_cases hm : k % 2 = 1
      · simp [hm]; omega
      · simp [hm]; omega

lemma encodeNat_eval_fold (bs : List Bool) (res pow : ℕ) :
    bs.foldl (fun rp b => (rp.1 + if b then rp.2 else 0, 2 * rp.2)) (res, pow) =
      (res + pow * bitsVal bs, 2 ^ bs.length * pow) := by
  induction bs generalizing res pow with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    cases b <;>
      (simp only [List.foldl_cons, bitsVal, List.length_cons, ↓reduceIte, Bool.false_eq_true,
        ih, pow_succ]; apply Prod.ext <;> dsimp only <;> ring)

lemma rat_div_num_den (num : ℤ) (den : ℕ) (hden : 0 < den) :
    let q : ℚ := (num : ℚ) / (den : ℚ)
    let g : ℕ := Nat.gcd num.natAbs den
    0 < g ∧
    q.den = den / g ∧
    q.num = if 0 ≤ num then ((num.natAbs / g : ℕ) : ℤ) else -((num.natAbs / g : ℕ) : ℤ) := by
  dsimp only
  set g : ℕ := Nat.gcd num.natAbs den
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hden
  set a : ℤ := if 0 ≤ num then ((num.natAbs / g : ℕ) : ℤ) else -((num.natAbs / g : ℕ) : ℤ)
  set b : ℕ := den / g
  have hgd : g ∣ den := Nat.gcd_dvd_right _ _
  have hgn : g ∣ num.natAbs := Nat.gcd_dvd_left _ _
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hden hgd) hg
  have ha_abs : a.natAbs = num.natAbs / g := by
    simp only [a]
    split_ifs <;> simp only [Int.natAbs_natCast, Int.natAbs_neg]
  have hcop : Nat.Coprime a.natAbs b := by
    rw [ha_abs]
    exact Nat.coprime_div_gcd_div_gcd hg
  let r : ℚ := ⟨a, b, hb_pos.ne', hcop⟩
  have hcrossZ : a * (den : ℤ) = num * (b : ℤ) := by
    have hnat : (num.natAbs / g) * den = num.natAbs * b := by
      have h1 : num.natAbs = g * (num.natAbs / g) := (Nat.mul_div_cancel' hgn).symm
      have h2 : den = g * b := (Nat.mul_div_cancel' hgd).symm
      conv_lhs => rw [h2]
      conv_rhs => rw [h1]
      ring
    have hnatZ : ((num.natAbs / g : ℕ) : ℤ) * (den : ℤ) = (num.natAbs : ℤ) * (b : ℤ) := by
      exact_mod_cast hnat
    by_cases hn : 0 ≤ num
    · have ha_eq : a = ((num.natAbs / g : ℕ) : ℤ) := if_pos hn
      have hna : (num.natAbs : ℤ) = num := Int.natAbs_of_nonneg hn
      rw [ha_eq, hnatZ, hna]
    · have ha_eq : a = -((num.natAbs / g : ℕ) : ℤ) := if_neg hn
      have hna : (num.natAbs : ℤ) = -num := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hn)
      rw [ha_eq, neg_mul, hnatZ, hna, neg_mul, neg_neg]
  have hrq : r = (num : ℚ) / (den : ℚ) := by
    have hr_div : r = (a : ℚ) / (b : ℚ) := (Rat.num_div_den r).symm
    rw [hr_div, div_eq_div_iff (Nat.cast_ne_zero.mpr hb_pos.ne') (Nat.cast_ne_zero.mpr hden.ne')]
    exact_mod_cast hcrossZ
  rw [← hrq]
  exact ⟨hg, rfl, rfl⟩

lemma encodeRat_div_eq (num : ℤ) (den : ℕ) (hden : 0 < den) :
    let g := Nat.gcd num.natAbs den
    encodeRat ((num : ℚ) / (den : ℚ)) =
      [.bra, .bit (decide (0 ≤ num))] ++ encodeNatΓ' (num.natAbs / g) ++
        [.comma] ++ encodeNatΓ' (den / g) ++ [.ket] := by
  dsimp only
  obtain ⟨hg, hqden, hqnum⟩ := rat_div_num_den num den hden
  set g := Nat.gcd num.natAbs den
  have hsign : decide (0 ≤ ((num : ℚ) / (den : ℚ)).num) = decide (0 ≤ num) := by
    rw [hqnum]
    by_cases hn : 0 ≤ num
    · simp only [hn, ↓reduceIte, decide_true, Int.natCast_nonneg]
    · have hna_pos : 0 < num.natAbs := by omega
      have hdiv_pos : 0 < num.natAbs / g :=
        Nat.div_pos (Nat.le_of_dvd hna_pos (Nat.gcd_dvd_left _ _)) hg
      simp only [hn, ↓reduceIte, decide_false, decide_eq_false_iff_not]
      omega
  have habs : ((num : ℚ) / (den : ℚ)).num.natAbs = num.natAbs / g := by
    rw [hqnum]; split_ifs <;> simp only [Int.natAbs_natCast, Int.natAbs_neg]
  simp only [encodeRat, encodeInt, hqden, hsign, habs, List.cons_append, List.nil_append,
    List.append_assoc]

/-! ## 6. Verified Encoding, Decoding, GCD, Sorting, and Scaling Macros -/

/-! ### 6.1 `iEmitNat` -/

def iEmitNat (kSlot sc : ℕ) : IStmt :=
  .seq (.copy sc kSlot) <|
  .seq (.setConst (sc + 1) 2) <|
  .whileNz sc (
    .seq (.binOp .natMod (sc + 2) sc (sc + 1)) <|
    .seq (.ite (sc + 2) (.emit (.bit true)) (.emit (.bit false))) <|
    .binOp .natDiv sc sc (sc + 1))

lemma iEmitNat_spec (kSlot sc : ℕ) (st : VMState) (k A B : ℕ)
    (hk : st.mem kSlot = (k : ℤ))
    (hdisj : kSlot < sc ∨ sc + 2 < kSlot)
    (hkA : kSlot ≤ A) (hscA : sc + 2 ≤ A)
    (hB : max k.size 2 ≤ B) :
    ∃ m', IExec (iEmitNat kSlot sc) st ⟨m', st.inp, st.out ++ encodeNatΓ' k⟩
        (12 * (k.size + 1)) A B ∧
      ∀ a, ¬ (sc ≤ a ∧ a ≤ sc + 2) → m' a = st.mem a := by
  have hkB : k.size ≤ B := (le_max_left _ _).trans hB
  have h2B : 2 ≤ B := (le_max_right _ _).trans hB
  obtain ⟨m₁, h₁, hm₁0, hf₁⟩ := step_copy sc kSlot st.mem st.inp st.out A B (by omega) hkA
  obtain ⟨m₂, h₂, hm₂1, hf₂⟩ := step_setConst (sc + 1) 2 m₁ st.inp st.out A B (by omega)
    ((Nat.size_le.mpr (by decide) : (2 : ℤ).natAbs.size ≤ 2).trans h2B)
  let Inv : ℕ → VMState → Prop := fun s vm =>
    ∃ r : ℕ, r.size ≤ s ∧ r ≤ k ∧ vm.mem sc = (r : ℤ) ∧ vm.mem (sc + 1) = 2 ∧
      vm.inp = st.inp ∧ vm.out ++ encodeNatΓ' r = st.out ++ encodeNatΓ' k ∧
      ∀ a, ¬ (sc ≤ a ∧ a ≤ sc + 2) → vm.mem a = st.mem a
  have hInv0 : ∀ vm, Inv 0 vm → vm.mem sc = 0 := by
    rintro vm ⟨r, hrs, _, hm0, _, _, _, _⟩
    have : r = 0 := size_eq_zero_iff.mp (by omega)
    simp [hm0, this]
  have hStep : ∀ s vm, Inv (s + 1) vm →
      vm.mem sc = 0 ∨
      ∃ vm' j, j ≤ s ∧ vm.mem sc ≠ 0 ∧
        IExec (.seq (.binOp .natMod (sc + 2) sc (sc + 1)) <|
          .seq (.ite (sc + 2) (.emit (.bit true)) (.emit (.bit false))) <|
          .binOp .natDiv sc sc (sc + 1)) vm vm' 4 A B ∧
        Inv j vm' := by
    rintro s vm ⟨r, hrs, hrk, hm0, hm1, hinp, hout, hfr⟩
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · left; simp [hm0]
    · right
      have hnz : vm.mem sc ≠ 0 := by omega
      have hmod_eval : VBinOp.natMod.eval (vm.mem sc) (vm.mem (sc + 1)) = ((r % 2 : ℕ) : ℤ) := by
        simp [VBinOp.eval, hm0, hm1]
      have hmodB : (VBinOp.natMod.eval (vm.mem sc) (vm.mem (sc + 1))).natAbs.size ≤ B := by
        rw [hmod_eval, Int.natAbs_natCast]
        exact (size_mono (by omega : r % 2 ≤ 1)).trans
          ((Nat.size_le.mpr (by decide) : (1 : ℕ).size ≤ 2).trans h2B)
      obtain ⟨ma, ha, hma2, hfa⟩ := step_binOp .natMod (sc + 2) sc (sc + 1)
        vm.mem vm.inp vm.out A B hscA (by omega) (by omega) hmodB
      have hemit : IExec (.ite (sc + 2) (.emit (.bit true)) (.emit (.bit false)))
          ⟨ma, vm.inp, vm.out⟩ ⟨ma, vm.inp, vm.out ++ [.bit (decide (r % 2 = 1))]⟩ 2 A B := by
        by_cases hodd : r % 2 = 1
        · simp only [hodd, decide_true]
          exact IExec.ite_true hscA (by dsimp only; rw [hma2, hmod_eval]; omega) (IExec.emit _ _ A B)
        · simp only [hodd, decide_false]
          exact IExec.ite_false hscA (by dsimp only; rw [hma2, hmod_eval]; omega) (IExec.emit _ _ A B)
      have hma0 : ma sc = (r : ℤ) := (hfa sc (by omega)).trans hm0
      have hma1 : ma (sc + 1) = 2 := (hfa (sc + 1) (by omega)).trans hm1
      have hdiv_eval : VBinOp.natDiv.eval (ma sc) (ma (sc + 1)) = ((r / 2 : ℕ) : ℤ) := by
        simp [VBinOp.eval, hma0, hma1]
      have hdivB : (VBinOp.natDiv.eval (ma sc) (ma (sc + 1))).natAbs.size ≤ B := by
        rw [hdiv_eval, Int.natAbs_natCast]
        exact (size_mono ((Nat.div_le_self r 2).trans hrk)).trans hkB
      obtain ⟨mb, hb, hmb0, hfb⟩ := step_binOp .natDiv sc sc (sc + 1)
        ma vm.inp (vm.out ++ [.bit (decide (r % 2 = 1))]) A B (by omega) (by omega) (by omega) hdivB
      have hds : (r / 2).size ≤ s := by
        have := size_div_two_succ hrpos; omega
      have hout' : (vm.out ++ [.bit (decide (r % 2 = 1))]) ++ encodeNatΓ' (r / 2) =
          st.out ++ encodeNatΓ' k := by
        rw [← hout]
        simp only [encodeNatΓ', encodeNat_pos hrpos, List.map_cons, List.append_assoc,
          List.cons_append, List.nil_append]
      refine ⟨⟨mb, vm.inp, vm.out ++ [.bit (decide (r % 2 = 1))]⟩, s, le_rfl, hnz,
        (IExec.seq ha (IExec.seq hemit hb)).weaken (by omega) le_rfl le_rfl,
        r / 2, hds, (Nat.div_le_self r 2).trans hrk,
        hmb0.trans hdiv_eval, (hfb (sc + 1) (by omega)).trans hma1, hinp, hout',
        fun a ha_out => ((hfb a (by omega)).trans (hfa a (by omega))).trans (hfr a ha_out)⟩
  have hInit : Inv k.size ⟨m₂, st.inp, st.out⟩ :=
    ⟨k, le_rfl, le_rfl, (hf₂ sc (by omega)).trans (hm₁0.trans hk), hm₂1, rfl, rfl,
      fun a ha_out => (hf₂ a (by omega)).trans (hf₁ a (by omega))⟩
  obtain ⟨vm', hw, hvm'0, _, _, r, _, _, hmr, _, hinp', hout', hfr'⟩ :=
    IExec.while_measure (by omega : sc ≤ A) Inv hInv0 hStep k.size ⟨m₂, st.inp, st.out⟩ hInit
  have hr0 : r = 0 := by omega
  subst hr0
  have hout_eq : vm'.out = st.out ++ encodeNatΓ' k := by
    simpa [encodeNatΓ', encodeNat_zero] using hout'
  have hex := (IExec.seq h₁ (IExec.seq h₂ hw)).weaken
    (by omega : 1 + (1 + (1 + k.size * (1 + 4))) ≤ 12 * (k.size + 1)) le_rfl le_rfl
  cases vm'
  dsimp only at hinp' hout_eq hfr' hex ⊢
  rw [hinp', hout_eq] at hex
  exact ⟨_, hex, hfr'⟩

/-! ### 6.2 `iEmitInt` -/

def iEmitInt (zSlot sc : ℕ) : IStmt :=
  .seq (.setConst sc 0) <|
  .seq (.binOp .lt (sc + 1) zSlot sc) <|
  .seq (.ite (sc + 1)
    (.seq (.emit (.bit false)) (.binOp .sub (sc + 1) sc zSlot))
    (.seq (.emit (.bit true)) (.copy (sc + 1) zSlot))) <|
  iEmitNat (sc + 1) (sc + 2)

lemma iEmitInt_spec (zSlot sc : ℕ) (st : VMState) (z : ℤ) (A B : ℕ)
    (hz : st.mem zSlot = z)
    (hdisj : zSlot < sc ∨ sc + 4 < zSlot)
    (hzA : zSlot ≤ A) (hscA : sc + 4 ≤ A)
    (hB : max z.natAbs.size 2 ≤ B) :
    ∃ m', IExec (iEmitInt zSlot sc) st ⟨m', st.inp, st.out ++ encodeInt z⟩
        (12 * (z.natAbs.size + 2)) A B ∧
      ∀ a, ¬ (sc ≤ a ∧ a ≤ sc + 4) → m' a = st.mem a := by
  have h2B : 2 ≤ B := (le_max_right _ _).trans hB
  have hzB : z.natAbs.size ≤ B := (le_max_left _ _).trans hB
  obtain ⟨m₁, h₁, hm₁0, hf₁⟩ := step_setConst sc 0 st.mem st.inp st.out A B (by omega) (by simp)
  have hm₁z : m₁ zSlot = z := (hf₁ zSlot (by omega)).trans hz
  obtain ⟨m₂, h₂, hm₂1, hf₂⟩ := step_binOp .lt (sc + 1) zSlot sc m₁ st.inp st.out A B
    (by omega) hzA (by omega) (size_zero_one_le (by omega))
  have hm₂0 : m₂ sc = 0 := (hf₂ sc (by omega)).trans hm₁0
  have hm₂z : m₂ zSlot = z := (hf₂ zSlot (by omega)).trans hm₁z
  have hm₂1' : m₂ (sc + 1) = if z < 0 then 1 else 0 := by
    simpa [VBinOp.eval, hm₁z, hm₁0] using hm₂1
  have hbr : ∃ m₃,
      IExec (.ite (sc + 1)
        (.seq (.emit (.bit false)) (.binOp .sub (sc + 1) sc zSlot))
        (.seq (.emit (.bit true)) (.copy (sc + 1) zSlot)))
        ⟨m₂, st.inp, st.out⟩ ⟨m₃, st.inp, st.out ++ [.bit (decide (0 ≤ z))]⟩ 3 A B ∧
      m₃ (sc + 1) = (z.natAbs : ℤ) ∧
      ∀ a, ¬ (sc ≤ a ∧ a ≤ sc + 4) → m₃ a = st.mem a := by
    by_cases hneg : z < 0
    · have hsign : decide (0 ≤ z) = false := by simp only [decide_eq_false_iff_not]; omega
      have hsub_val : VBinOp.sub.eval (m₂ sc) (m₂ zSlot) = (z.natAbs : ℤ) := by
        simp only [VBinOp.eval, hm₂0, hm₂z]; omega
      have hsubB : (VBinOp.sub.eval (m₂ sc) (m₂ zSlot)).natAbs.size ≤ B := by
        rw [hsub_val, Int.natAbs_natCast]; exact hzB
      obtain ⟨m₃, h₃, hm₃1, hf₃⟩ := step_binOp .sub (sc + 1) sc zSlot m₂ st.inp
        (st.out ++ [.bit false]) A B (by omega) (by omega) hzA hsubB
      refine ⟨m₃, ?_, hm₃1.trans hsub_val,
        fun a ha => ((hf₃ a (by omega)).trans (hf₂ a (by omega))).trans (hf₁ a (by omega))⟩
      rw [hsign]
      exact IExec.ite_true (by omega) (by dsimp only; rw [hm₂1']; simp [hneg])
        (IExec.seq (IExec.emit (.bit false) ⟨m₂, st.inp, st.out⟩ A B) h₃)
    · have hsign : decide (0 ≤ z) = true := by simp only [decide_eq_true_iff]; omega
      obtain ⟨m₃, h₃, hm₃1, hf₃⟩ := step_copy (sc + 1) zSlot m₂ st.inp
        (st.out ++ [.bit true]) A B (by omega) hzA
      refine ⟨m₃, ?_, by rw [hm₃1, hm₂z]; omega,
        fun a ha => ((hf₃ a (by omega)).trans (hf₂ a (by omega))).trans (hf₁ a (by omega))⟩
      rw [hsign]
      exact IExec.ite_false (by omega) (by dsimp only; rw [hm₂1']; simp [hneg])
        (IExec.seq (IExec.emit (.bit true) ⟨m₂, st.inp, st.out⟩ A B) h₃)
  obtain ⟨m₃, h₃, hm₃1, hf₃⟩ := hbr
  obtain ⟨m₄, h₄, hf₄⟩ := iEmitNat_spec (sc + 1) (sc + 2)
    ⟨m₃, st.inp, st.out ++ [.bit (decide (0 ≤ z))]⟩ z.natAbs A B hm₃1 (by omega)
    (by omega) (by omega) hB
  refine ⟨m₄, (IExec.seq h₁ (IExec.seq h₂ (IExec.seq h₃ h₄))).weaken (by omega) le_rfl le_rfl
    |>.eq_out (by simp [encodeInt, List.append_assoc]),
    fun a ha => (hf₄ a (by omega)).trans (hf₃ a ha)⟩

/-! ### 6.3 `iNatGcd` -/

def iNatGcd (dst aSlot bSlot sc : ℕ) : IStmt :=
  .seq (.copy sc aSlot) <|
  .seq (.copy (sc + 1) bSlot) <|
  .seq (.whileNz (sc + 1) (
    .seq (.binOp .natMod (sc + 2) sc (sc + 1)) <|
    .seq (.copy sc (sc + 1)) <|
    .copy (sc + 1) (sc + 2))) <|
  .copy dst sc

lemma iNatGcd_spec (dst aSlot bSlot sc : ℕ) (st : VMState) (a b A B : ℕ)
    (ha : st.mem aSlot = (a : ℤ)) (hb : st.mem bSlot = (b : ℤ))
    (hd_sc : dst < sc ∨ sc + 2 < dst)
    (ha_sc : aSlot < sc ∨ sc + 2 < aSlot)
    (hb_sc : bSlot < sc ∨ sc + 2 < bSlot)
    (hdA : dst ≤ A) (haA : aSlot ≤ A) (hbA : bSlot ≤ A) (hscA : sc + 2 ≤ A)
    (hB : max a.size b.size + 1 ≤ B) :
    ∃ m', IExec (iNatGcd dst aSlot bSlot sc) st ⟨m', st.inp, st.out⟩
        (25 * (a.size + b.size + 2)) A B ∧
      m' dst = (Nat.gcd a b : ℤ) ∧
      ∀ k, k ≠ dst → ¬ (sc ≤ k ∧ k ≤ sc + 2) → m' k = st.mem k := by
  have hmB : (max a b).size ≤ B := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  obtain ⟨m₁, h₁, hm₁0, hf₁⟩ := step_copy sc aSlot st.mem st.inp st.out A B (by omega) haA
  obtain ⟨m₂, h₂, hm₂1, hf₂⟩ := step_copy (sc + 1) bSlot m₁ st.inp st.out A B (by omega) hbA
  let meas : ℕ → ℕ → ℕ := fun x y => 2 * (x.size + y.size) + (if x < y then 1 else 0)
  let Inv : ℕ → VMState → Prop := fun s vm =>
    ∃ x y : ℕ, meas x y ≤ s ∧ x ≤ max a b ∧ y ≤ max a b ∧ Nat.gcd x y = Nat.gcd a b ∧
      vm.mem sc = (x : ℤ) ∧ vm.mem (sc + 1) = (y : ℤ) ∧
      vm.inp = st.inp ∧ vm.out = st.out ∧
      ∀ k, ¬ (sc ≤ k ∧ k ≤ sc + 2) → vm.mem k = st.mem k
  have hInv0 : ∀ vm, Inv 0 vm → vm.mem (sc + 1) = 0 := by
    rintro vm ⟨x, y, hms, _, _, _, _, hmy, _, _, _⟩
    have : y.size = 0 := by simp only [meas] at hms; omega
    have hy0 : y = 0 := size_eq_zero_iff.mp this
    simp [hmy, hy0]
  have hStep : ∀ s vm, Inv (s + 1) vm →
      vm.mem (sc + 1) = 0 ∨
      ∃ vm' j, j ≤ s ∧ vm.mem (sc + 1) ≠ 0 ∧
        IExec (.seq (.binOp .natMod (sc + 2) sc (sc + 1)) <|
          .seq (.copy sc (sc + 1)) <| .copy (sc + 1) (sc + 2)) vm vm' 3 A B ∧
        Inv j vm' := by
    rintro s vm ⟨x, y, hms, hxM, hyM, hgcd, hmx, hmy, hinp, hout, hfr⟩
    rcases Nat.eq_zero_or_pos y with rfl | hypos
    · left; simp [hmy]
    · right
      have hnz : vm.mem (sc + 1) ≠ 0 := by omega
      have hmod_ev : VBinOp.natMod.eval (vm.mem sc) (vm.mem (sc + 1)) = ((x % y : ℕ) : ℤ) := by
        simp [VBinOp.eval, hmx, hmy]
      have hmod_le : x % y ≤ max a b := (Nat.mod_le x y).trans hxM
      have hmodB : (VBinOp.natMod.eval (vm.mem sc) (vm.mem (sc + 1))).natAbs.size ≤ B := by
        rw [hmod_ev, Int.natAbs_natCast]
        exact (size_mono hmod_le).trans hmB
      obtain ⟨ma, ha', hma2, hfa⟩ := step_binOp .natMod (sc + 2) sc (sc + 1)
        vm.mem vm.inp vm.out A B hscA (by omega) (by omega) hmodB
      obtain ⟨mb, hb', hmb0, hfb⟩ := step_copy sc (sc + 1) ma vm.inp vm.out A B
        (by omega) (by omega)
      obtain ⟨mc, hc', hmc1, hfc⟩ := step_copy (sc + 1) (sc + 2) mb vm.inp vm.out A B
        (by omega) hscA
      have hmc0 : mc sc = (y : ℤ) :=
        ((hfc sc (by omega)).trans hmb0).trans ((hfa (sc + 1) (by omega)).trans hmy)
      have hmc1' : mc (sc + 1) = ((x % y : ℕ) : ℤ) :=
        (hmc1.trans ((hfb (sc + 2) (by omega)).trans hma2)).trans hmod_ev
      have hmeas_lt : meas y (x % y) < meas x y := by
        simp only [meas]
        by_cases hxy : x < y
        · rw [Nat.mod_eq_of_lt hxy, if_pos hxy, if_neg (by omega)]
          omega
        · have hxpos : 0 < x := by omega
          have hq : 1 ≤ x / y := Nat.div_pos (by omega) hypos
          have hmul : y ≤ y * (x / y) := Nat.le_mul_of_pos_right y hq
          have hdivmod := Nat.div_add_mod x y
          have hmlt := Nat.mod_lt x hypos
          have hhalf : x % y ≤ x / 2 := by omega
          have hsz_mod : (x % y).size ≤ (x / 2).size := size_mono hhalf
          have hsz_x := size_div_two_succ hxpos
          split_ifs <;> omega
      have hgcd' : Nat.gcd y (x % y) = Nat.gcd a b := by
        rw [← hgcd, Nat.gcd_comm x y, Nat.gcd_rec y x, Nat.gcd_comm]
      refine ⟨⟨mc, vm.inp, vm.out⟩, s, le_rfl, hnz,
        (IExec.seq ha' (IExec.seq hb' hc')).weaken (by omega) le_rfl le_rfl,
        y, x % y, by omega, hyM, hmod_le, hgcd', hmc0, hmc1', hinp, hout,
        fun k hk => (((hfc k (by omega)).trans (hfb k (by omega))).trans (hfa k (by omega))).trans
          (hfr k hk)⟩
  have hInit : Inv (2 * (a.size + b.size) + 1) ⟨m₂, st.inp, st.out⟩ := by
    refine ⟨a, b, ?_, le_max_left _ _, le_max_right _ _, rfl,
      (hf₂ sc (by omega)).trans (hm₁0.trans ha),
      hm₂1.trans ((hf₁ bSlot (by omega)).trans hb),
      rfl, rfl, fun k hk => (hf₂ k (by omega)).trans (hf₁ k (by omega))⟩
    simp only [meas]; split_ifs <;> omega
  obtain ⟨vm', hw, hvm'1, _, _, x, y, _, _, _, hgcd, hmx, hmy, hinp', hout', hfr'⟩ :=
    IExec.while_measure (by omega : sc + 1 ≤ A) Inv hInv0 hStep
      (2 * (a.size + b.size) + 1) ⟨m₂, st.inp, st.out⟩ hInit
  have hy0 : y = 0 := by omega
  subst hy0
  simp only [Nat.gcd_zero_right] at hgcd
  obtain ⟨m₃, h₃, hm₃d, hf₃⟩ := step_copy dst sc vm'.mem vm'.inp vm'.out A B hdA (by omega)
  refine ⟨m₃, ?_, hm₃d.trans (hmx.trans (congrArg _ hgcd)),
    fun k hkd hksc => (hf₃ k hkd).trans (hfr' k hksc)⟩
  have hex := (IExec.seq h₁ (IExec.seq h₂ (IExec.seq hw h₃))).weaken
    (by omega : 1 + (1 + (1 + (2 * (a.size + b.size) + 1) * (1 + 3) + 1)) ≤
      25 * (a.size + b.size + 2)) le_rfl le_rfl
  rwa [hinp', hout'] at hex

/-! ### 6.4 `iEmitRatPair` -/

def iEmitRatPair (nSlot dSlot sc : ℕ) : IStmt :=
  .seq (.setConst sc 0) <|
  .seq (.binOp .lt (sc + 1) nSlot sc) <|
  .seq (.ite (sc + 1)
    (.binOp .sub (sc + 2) sc nSlot)
    (.copy (sc + 2) nSlot)) <|
  .seq (iNatGcd (sc + 3) (sc + 2) dSlot (sc + 6)) <|
  .seq (.binOp .natDiv (sc + 4) (sc + 2) (sc + 3)) <|
  .seq (.binOp .natDiv (sc + 5) dSlot (sc + 3)) <|
  .seq (.emit .bra) <|
  .seq (.ite (sc + 1) (.emit (.bit false)) (.emit (.bit true))) <|
  .seq (iEmitNat (sc + 4) (sc + 6)) <|
  .seq (.emit .comma) <|
  .seq (iEmitNat (sc + 5) (sc + 6)) <|
  .emit .ket

lemma iEmitRatPair_spec (nSlot dSlot sc : ℕ) (st : VMState) (num : ℤ) (den A B : ℕ)
    (hden : 0 < den)
    (hn : st.mem nSlot = num) (hd : st.mem dSlot = (den : ℤ))
    (hn_sc : nSlot < sc ∨ sc + 14 < nSlot)
    (hd_sc : dSlot < sc ∨ sc + 14 < dSlot)
    (hnA : nSlot ≤ A) (hdA : dSlot ≤ A) (hscA : sc + 14 ≤ A)
    (hB : max num.natAbs.size den.size + 3 ≤ B) :
    ∃ m', IExec (iEmitRatPair nSlot dSlot sc) st
        ⟨m', st.inp, st.out ++ encodeRat ((num : ℚ) / (den : ℚ))⟩
        (120 * (num.natAbs.size + den.size + 4)) A B ∧
      ∀ a, ¬ (sc ≤ a ∧ a ≤ sc + 14) → m' a = st.mem a := by
  have hnB : num.natAbs.size ≤ B := by omega
  have hdB : den.size ≤ B := by omega
  have h1B : 1 ≤ B := by omega
  set g := Nat.gcd num.natAbs den
  obtain ⟨m₁, h₁, hm₁0, hf₁⟩ := step_setConst sc 0 st.mem st.inp st.out A B (by omega) (by simp)
  have hm₁n : m₁ nSlot = num := (hf₁ nSlot (by omega)).trans hn
  obtain ⟨m₂, h₂, hm₂1, hf₂⟩ := step_binOp .lt (sc + 1) nSlot sc m₁ st.inp st.out A B
    (by omega) hnA (by omega) (size_zero_one_le h1B)
  have hm₂1' : m₂ (sc + 1) = if num < 0 then 1 else 0 := by
    simpa [VBinOp.eval, hm₁n, hm₁0] using hm₂1
  have hm₂0 : m₂ sc = 0 := (hf₂ sc (by omega)).trans hm₁0
  have hm₂n : m₂ nSlot = num := (hf₂ nSlot (by omega)).trans hm₁n
  have hm₂d : m₂ dSlot = (den : ℤ) := ((hf₂ dSlot (by omega)).trans (hf₁ dSlot (by omega))).trans hd
  have habs_step : ∃ m₃,
      IExec (.ite (sc + 1) (.binOp .sub (sc + 2) sc nSlot) (.copy (sc + 2) nSlot))
        ⟨m₂, st.inp, st.out⟩ ⟨m₃, st.inp, st.out⟩ 2 A B ∧
      m₃ (sc + 2) = (num.natAbs : ℤ) ∧
      ∀ a, a ≠ sc + 2 → m₃ a = m₂ a := by
    by_cases hneg : num < 0
    · have hsv : VBinOp.sub.eval (m₂ sc) (m₂ nSlot) = (num.natAbs : ℤ) := by
        simp only [VBinOp.eval, hm₂0, hm₂n]; omega
      obtain ⟨m₃, h₃, hm₃2, hf₃⟩ := step_binOp .sub (sc + 2) sc nSlot m₂ st.inp st.out A B
        (by omega) (by omega) hnA (by rw [hsv, Int.natAbs_natCast]; exact hnB)
      exact ⟨m₃, IExec.ite_true (by omega) (by dsimp only; rw [hm₂1']; simp [hneg]) h₃,
        hm₃2.trans hsv, hf₃⟩
    · obtain ⟨m₃, h₃, hm₃2, hf₃⟩ := step_copy (sc + 2) nSlot m₂ st.inp st.out A B
        (by omega) hnA
      exact ⟨m₃, IExec.ite_false (by omega) (by dsimp only; rw [hm₂1']; simp [hneg]) h₃,
        by rw [hm₃2, hm₂n]; omega, hf₃⟩
  obtain ⟨m₃, h₃, hm₃2, hf₃⟩ := habs_step
  have hm₃d : m₃ dSlot = (den : ℤ) := (hf₃ dSlot (by omega)).trans hm₂d
  have hm₃1 : m₃ (sc + 1) = if num < 0 then 1 else 0 := (hf₃ (sc + 1) (by omega)).trans hm₂1'
  obtain ⟨m₄, h₄, hm₄3, hf₄⟩ := iNatGcd_spec (sc + 3) (sc + 2) dSlot (sc + 6)
    ⟨m₃, st.inp, st.out⟩ num.natAbs den A B hm₃2 hm₃d (by omega) (by omega) (by omega)
    (by omega) (by omega) hdA (by omega) (by omega)
  have hm₄2 : m₄ (sc + 2) = (num.natAbs : ℤ) := (hf₄ (sc + 2) (by omega) (by omega)).trans hm₃2
  have hm₄d : m₄ dSlot = (den : ℤ) := (hf₄ dSlot (by omega) (by omega)).trans hm₃d
  have hdn_ev : VBinOp.natDiv.eval (m₄ (sc + 2)) (m₄ (sc + 3)) = ((num.natAbs / g : ℕ) : ℤ) := by
    simp [VBinOp.eval, hm₄2, hm₄3, g]
  have hdn_sz : (num.natAbs / g).size ≤ num.natAbs.size := size_div_le _ _
  obtain ⟨m₅, h₅, hm₅4, hf₅⟩ := step_binOp .natDiv (sc + 4) (sc + 2) (sc + 3) m₄ st.inp st.out A B
    (by omega) (by omega) (by omega) (by rw [hdn_ev, Int.natAbs_natCast]; omega)
  have hm₅d : m₅ dSlot = (den : ℤ) := (hf₅ dSlot (by omega)).trans hm₄d
  have hm₅3 : m₅ (sc + 3) = (g : ℤ) := (hf₅ (sc + 3) (by omega)).trans hm₄3
  have hdd_ev : VBinOp.natDiv.eval (m₅ dSlot) (m₅ (sc + 3)) = ((den / g : ℕ) : ℤ) := by
    simp [VBinOp.eval, hm₅d, hm₅3, g]
  have hdd_sz : (den / g).size ≤ den.size := size_div_le _ _
  obtain ⟨m₆, h₆, hm₆5, hf₆⟩ := step_binOp .natDiv (sc + 5) dSlot (sc + 3) m₅ st.inp st.out A B
    (by omega) hdA (by omega) (by rw [hdd_ev, Int.natAbs_natCast]; omega)
  have hm₆1 : m₆ (sc + 1) = if num < 0 then 1 else 0 :=
    ((hf₆ (sc + 1) (by omega)).trans ((hf₅ (sc + 1) (by omega)).trans
      (hf₄ (sc + 1) (by omega) (by omega)))).trans hm₃1
  have hm₆4 : m₆ (sc + 4) = ((num.natAbs / g : ℕ) : ℤ) :=
    (hf₆ (sc + 4) (by omega)).trans (hm₅4.trans hdn_ev)
  have hm₆5' : m₆ (sc + 5) = ((den / g : ℕ) : ℤ) := hm₆5.trans hdd_ev
  have h₇ := IExec.emit .bra ⟨m₆, st.inp, st.out⟩ A B
  have h₈ : IExec (.ite (sc + 1) (.emit (.bit false)) (.emit (.bit true)))
      ⟨m₆, st.inp, st.out ++ [.bra]⟩
      ⟨m₆, st.inp, (st.out ++ [.bra]) ++ [.bit (decide (0 ≤ num))]⟩ 2 A B := by
    by_cases hneg : num < 0
    · rw [show decide (0 ≤ num) = false by simp only [decide_eq_false_iff_not]; omega]
      exact IExec.ite_true (by omega) (by dsimp only; rw [hm₆1]; simp [hneg]) (IExec.emit _ _ A B)
    · rw [show decide (0 ≤ num) = true by simp only [decide_eq_true_iff]; omega]
      exact IExec.ite_false (by omega) (by dsimp only; rw [hm₆1]; simp [hneg]) (IExec.emit _ _ A B)
  obtain ⟨m₇, h₉, hf₉⟩ := iEmitNat_spec (sc + 4) (sc + 6)
    ⟨m₆, st.inp, (st.out ++ [.bra]) ++ [.bit (decide (0 ≤ num))]⟩ (num.natAbs / g) A B
    hm₆4 (by omega) (by omega) (by omega) (by omega)
  have h₁₀ := IExec.emit .comma
    ⟨m₇, st.inp, ((st.out ++ [.bra]) ++ [.bit (decide (0 ≤ num))]) ++ encodeNatΓ' (num.natAbs / g)⟩
    A B
  have hm₇5 : m₇ (sc + 5) = ((den / g : ℕ) : ℤ) := (hf₉ (sc + 5) (by omega)).trans hm₆5'
  obtain ⟨m₈, h₁₁, hf₁₁⟩ := iEmitNat_spec (sc + 5) (sc + 6)
    ⟨m₇, st.inp, (((st.out ++ [.bra]) ++ [.bit (decide (0 ≤ num))]) ++
      encodeNatΓ' (num.natAbs / g)) ++ [.comma]⟩
    (den / g) A B hm₇5 (by omega) (by omega) (by omega) (by omega)
  have h₁₂ := IExec.emit .ket
    ⟨m₈, st.inp, ((((st.out ++ [.bra]) ++ [.bit (decide (0 ≤ num))]) ++
      encodeNatΓ' (num.natAbs / g)) ++ [.comma]) ++ encodeNatΓ' (den / g)⟩
    A B
  have hall := IExec.seq h₁ <| IExec.seq h₂ <| IExec.seq h₃ <| IExec.seq h₄ <|
    IExec.seq h₅ <| IExec.seq h₆ <| IExec.seq h₇ <| IExec.seq h₈ <|
    IExec.seq h₉ <| IExec.seq h₁₀ <| IExec.seq h₁₁ h₁₂
  refine ⟨m₈, (hall.weaken (by omega) le_rfl le_rfl).eq_out ?_, fun a ha => ?_⟩
  · rw [encodeRat_div_eq num den hden]
    simp [List.append_assoc, g]
  · exact ((((((hf₁₁ a (by omega)).trans (hf₉ a (by omega))).trans (hf₆ a (by omega))).trans
      (hf₅ a (by omega))).trans (hf₄ a (by omega) (by omega))).trans (hf₃ a (by omega))).trans
      ((hf₂ a (by omega)).trans (hf₁ a (by omega)))

/-! ### 6.5 `iParseAllRats` -/

private def iCheckBit (sc : ℕ) : IStmt :=
  .seq (.setConst (sc + 3) 2) <|
  .seq (.binOp .eq (sc + 4) (sc + 1) (sc + 3)) <|
  .seq (.setConst (sc + 3) 3) <|
  .seq (.binOp .eq (sc + 5) (sc + 1) (sc + 3)) <|
  .binOp .add (sc + 2) (sc + 4) (sc + 5)

private lemma iCheckBit_spec (sc : ℕ) (m : ℕ → ℤ) (inp out : List Γ') (A B : ℕ)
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

private def iParseBits (dstSlot sc : ℕ) : IStmt :=
  .seq (.setConst dstSlot 0) <|
  .seq (.setConst sc 1) <|
  .seq (.seq (.readIn (sc + 1)) (iCheckBit sc)) <|
  .whileNz (sc + 2) (
    .seq (iIfNz (sc + 5) (.binOp .add dstSlot dstSlot sc)) <|
    .seq (.binOp .add sc sc sc) <|
    .seq (.readIn (sc + 1)) <|
    iCheckBit sc)

private lemma iParseBits_spec (dstSlot sc : ℕ) (m : ℕ → ℤ) (bs : List Bool) (term : Γ')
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

private lemma size_add_one_nat {v A B : ℕ} (hv : v + 1 ≤ A) (hB : A.size ≤ B) :
    ((v : ℤ) + 1).natAbs.size ≤ B := by
  have heq : ((v : ℤ) + 1).natAbs = v + 1 := by omega
  rw [heq]
  exact (size_mono hv).trans hB

private def iParseOneRatNum (sc : ℕ) : IStmt :=
  .seq (.readIn (sc + 1)) <|
  .seq (iParseBits (sc + 2) (sc + 6)) <|
  .seq (.setConst (sc + 5) 2) <|
  .seq (.binOp .eq (sc + 5) (sc + 1) (sc + 5)) <|
  .seq (iIfNz (sc + 5) (iNeg (sc + 2) (sc + 2) (sc + 6))) <|
  .seq (.storeInd (sc + 4) (sc + 2)) <|
  iInc (sc + 4) (sc + 6)

private def iParseOneRatDen (cntSlot sc : ℕ) : IStmt :=
  .seq (iParseBits (sc + 3) (sc + 6)) <|
  .seq (.storeInd (sc + 4) (sc + 3)) <|
  .seq (iInc (sc + 4) (sc + 6)) <|
  .seq (iInc cntSlot (sc + 6)) <|
  .seq (.readIn sc) <|
  .seq (.setConst (sc + 5) 4) <|
  .binOp .eq (sc + 5) sc (sc + 5)

private def iParseOneRat (cntSlot sc : ℕ) : IStmt :=
  .seq (iParseOneRatNum sc) (iParseOneRatDen cntSlot sc)

private lemma iParseOneRatNum_spec (arrBase sc : ℕ) (mc : ℕ → ℤ) (q : ℚ) (qs : List ℚ)
    (out : List Γ') (idx A B : ℕ)
    (hsc_arr : sc + 12 ≤ arrBase) (hidxA : arrBase + 2 * idx + 1 ≤ A)
    (hB3 : 3 ≤ B) (hBA : A.size ≤ B) (hBn : q.num.natAbs.size + 2 ≤ B)
    (hmc_p : mc (sc + 4) = ((arrBase + 2 * idx : ℕ) : ℤ)) :
    let inpDen : List Γ' := (encodeNat q.den).map Γ'.bit ++ Γ'.ket :: encodeListRat qs
    ∃ m7, IExec (iParseOneRatNum sc)
        ⟨mc, (encodeListRat (q :: qs)).tail, out⟩ ⟨m7, inpDen, out⟩
        (18 + 10 * q.num.natAbs.size) A B ∧
      m7 (sc + 4) = ((arrBase + 2 * idx + 1 : ℕ) : ℤ) ∧
      m7 (arrBase + 2 * idx) = q.num ∧
      ∀ a, ¬ (sc ≤ a ∧ a ≤ sc + 11) → a ≠ arrBase + 2 * idx → m7 a = mc a := by
  let inpDen : List Γ' := (encodeNat q.den).map Γ'.bit ++ Γ'.ket :: encodeListRat qs
  let inpNum : List Γ' := (encodeNat q.num.natAbs).map Γ'.bit ++ Γ'.comma :: inpDen
  have htail_eq : (encodeListRat (q :: qs)).tail = Γ'.bit (decide (0 ≤ q.num)) :: inpNum := by
    simp [encodeListRat, encodeRat, encodeInt, encodeNatΓ', inpNum, inpDen, List.append_assoc]
  rw [htail_eq]
  obtain ⟨m1, h1, hm1s, hf1⟩ := step_readIn (sc + 1) mc
    (Γ'.bit (decide (0 ≤ q.num)) :: inpNum) out A B (by omega) hB3
  simp only [List.head?_cons, List.tail_cons] at hm1s h1
  obtain ⟨m2, h2, hm2n, hf2⟩ := iParseBits_spec (sc + 2) (sc + 6) m1
    (encodeNat q.num.natAbs) .comma inpDen out A B
    (fun b => by cases b <;> decide) (by omega) (by omega) (by omega) hB3
    (by rw [encodeNat_length]; omega)
  rw [bitsVal_encodeNat] at hm2n
  obtain ⟨m3, h3, hm3c, hf3⟩ := step_setConst (sc + 5) 2 m2 inpDen out A B (by omega)
    ((Nat.size_le.mpr (by decide) : (2 : ℤ).natAbs.size ≤ 3).trans hB3)
  obtain ⟨m4, h4, hm4f, hf4⟩ := step_binOp .eq (sc + 5) (sc + 1) (sc + 5) m3 inpDen out A B
    (by omega) (by omega) (by omega) (size_zero_one_le (by omega))
  have hm3s : m3 (sc + 1) = symCode (some (Γ'.bit (decide (0 ≤ q.num)))) := by
    rw [hf3 (sc + 1) (by omega), hf2 (sc + 1) (by omega) (by omega), hm1s]
  have hm4f' : m4 (sc + 5) = if q.num < 0 then 1 else 0 := by
    rw [hm4f]; simp only [VBinOp.eval, hm3s, hm3c]
    by_cases hqn : 0 ≤ q.num
    · rw [decide_eq_true hqn, if_neg (show ¬ q.num < 0 by omega)]; decide
    · rw [decide_eq_false hqn, if_pos (show q.num < 0 by omega)]; decide
  have hm4n : m4 (sc + 2) = (q.num.natAbs : ℤ) := by
    rw [hf4 (sc + 2) (by omega), hf3 (sc + 2) (by omega), hm2n]
  have hneg_step : ∃ m5,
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
  obtain ⟨m5, h5, hm5n, hf5⟩ := hneg_step
  have hm5p : m5 (sc + 4) = ((arrBase + 2 * idx : ℕ) : ℤ) := by
    rw [hf5 (sc + 4) (by omega) (by omega), hf4 (sc + 4) (by omega), hf3 (sc + 4) (by omega),
      hf2 (sc + 4) (by omega) (by omega), hf1 (sc + 4) (by omega), hmc_p]
  have hm5p_abs : (m5 (sc + 4)).natAbs = arrBase + 2 * idx := by rw [hm5p, Int.natAbs_natCast]
  obtain ⟨m6, h6, hm6w, hf6⟩ := step_storeInd (sc + 4) (sc + 2) m5 inpDen out A B
    (by omega) (by omega) (by omega)
  rw [hm5p_abs, hm5n] at hm6w
  have hm6p : m6 (sc + 4) = ((arrBase + 2 * idx : ℕ) : ℤ) := by
    rw [hf6 (sc + 4) (by omega), hm5p]
  obtain ⟨m7, h7, hm7p, hf7⟩ := step_inc (sc + 4) (sc + 6) m6 inpDen out A B
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hm6p]; exact size_add_one_nat hidxA hBA)
  have hpart := IExec.seq h1 <| IExec.seq h2 <| IExec.seq h3 <| IExec.seq h4 <|
    IExec.seq h5 <| IExec.seq h6 h7
  refine ⟨m7, hpart.weaken (by rw [encodeNat_length]; omega) le_rfl le_rfl,
    by omega, by rw [hf7 (arrBase + 2 * idx) (by omega) (by omega), hm6w],
    fun a hsc ha0 => ?_⟩
  rw [hf7 a (by omega) (by omega), hf6 a (by omega), hf5 a (by omega) (by omega),
    hf4 a (by omega), hf3 a (by omega), hf2 a (by omega) (by omega), hf1 a (by omega)]

private lemma iParseOneRatDen_spec (cntSlot arrBase sc : ℕ) (m7 : ℕ → ℤ) (q : ℚ) (qs : List ℚ)
    (out : List Γ') (idx A B : ℕ)
    (hcnt_sc : cntSlot < sc) (hsc_arr : sc + 12 ≤ arrBase)
    (hidxA : arrBase + 2 * (idx + 1) ≤ A)
    (hB3 : 3 ≤ B) (hBA : A.size ≤ B) (hBd : q.den.size + 2 ≤ B)
    (hm7_c : m7 cntSlot = (idx : ℤ))
    (hm7_p : m7 (sc + 4) = ((arrBase + 2 * idx + 1 : ℕ) : ℤ)) :
    let inpDen : List Γ' := (encodeNat q.den).map Γ'.bit ++ Γ'.ket :: encodeListRat qs
    ∃ m14, IExec (iParseOneRatDen cntSlot sc)
        ⟨m7, inpDen, out⟩ ⟨m14, (encodeListRat qs).tail, out⟩
        (17 + 10 * q.den.size) A B ∧
      m14 cntSlot = ((idx + 1 : ℕ) : ℤ) ∧
      m14 (sc + 4) = ((arrBase + 2 * (idx + 1) : ℕ) : ℤ) ∧
      m14 (sc + 5) = (if qs.isEmpty then 0 else 1) ∧
      m14 (arrBase + 2 * idx + 1) = (q.den : ℤ) ∧
      ∀ a, a ≠ cntSlot → ¬ (sc ≤ a ∧ a ≤ sc + 11) → a ≠ arrBase + 2 * idx + 1 → m14 a = m7 a := by
  obtain ⟨m8, h8, hm8d, hf8⟩ := iParseBits_spec (sc + 3) (sc + 6) m7
    (encodeNat q.den) .ket (encodeListRat qs) out A B
    (fun b => by cases b <;> decide) (by omega) (by omega) (by omega) hB3
    (by rw [encodeNat_length]; omega)
  rw [bitsVal_encodeNat] at hm8d
  have hm8p : m8 (sc + 4) = ((arrBase + 2 * idx + 1 : ℕ) : ℤ) := by
    rw [hf8 (sc + 4) (by omega) (by omega), hm7_p]
  have hm8p_abs : (m8 (sc + 4)).natAbs = arrBase + 2 * idx + 1 := by rw [hm8p, Int.natAbs_natCast]
  obtain ⟨m9, h9, hm9w, hf9⟩ := step_storeInd (sc + 4) (sc + 3) m8 (encodeListRat qs) out A B
    (by omega) (by omega) (by omega)
  rw [hm8p_abs, hm8d] at hm9w
  have hm9p : m9 (sc + 4) = ((arrBase + 2 * idx + 1 : ℕ) : ℤ) := by
    rw [hf9 (sc + 4) (by omega), hm8p]
  obtain ⟨m10, h10, hm10p, hf10⟩ := step_inc (sc + 4) (sc + 6) m9 (encodeListRat qs) out A B
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hm9p]; exact size_add_one_nat (by omega) hBA)
  have hm10c : m10 cntSlot = (idx : ℤ) := by
    rw [hf10 cntSlot (by omega) (by omega), hf9 cntSlot (by omega),
      hf8 cntSlot (by omega) (by omega), hm7_c]
  obtain ⟨m11, h11, hm11c, hf11⟩ := step_inc cntSlot (sc + 6) m10 (encodeListRat qs) out A B
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hm10c]; exact size_add_one_nat (by omega) hBA)
  obtain ⟨m12, h12, hm12s, hf12⟩ := step_readIn sc m11 (encodeListRat qs) out A B (by omega) hB3
  obtain ⟨m13, h13, hm13c, hf13⟩ := step_setConst (sc + 5) 4 m12 (encodeListRat qs).tail out A B
    (by omega) ((Nat.size_le.mpr (by decide) : (4 : ℤ).natAbs.size ≤ 3).trans hB3)
  obtain ⟨m14, h14, hm14f, hf14⟩ := step_binOp .eq (sc + 5) sc (sc + 5) m13
    (encodeListRat qs).tail out A B (by omega) (by omega) (by omega) (size_zero_one_le (by omega))
  have hpart := IExec.seq h8 <| IExec.seq h9 <| IExec.seq h10 <| IExec.seq h11 <|
    IExec.seq h12 <| IExec.seq h13 h14
  refine ⟨m14, hpart.weaken (by rw [encodeNat_length]; omega) le_rfl le_rfl,
    ?_, ?_, ?_, ?_, fun a hac hsc ha1 => ?_⟩
  · rw [hf14 cntSlot (by omega), hf13 cntSlot (by omega), hf12 cntSlot (by omega), hm11c, hm10c]; omega
  · rw [hf14 (sc + 4) (by omega), hf13 (sc + 4) (by omega), hf12 (sc + 4) (by omega),
      hf11 (sc + 4) (by omega) (by omega), hm10p, hm9p]; omega
  · rw [hm14f, hf13 sc (by omega), hm12s, hm13c]
    cases qs <;> simp [encodeListRat, encodeRat, symCode, VBinOp.eval]
  · rw [hf14 (arrBase + 2 * idx + 1) (by omega), hf13 (arrBase + 2 * idx + 1) (by omega),
      hf12 (arrBase + 2 * idx + 1) (by omega), hf11 (arrBase + 2 * idx + 1) (by omega) (by omega),
      hf10 (arrBase + 2 * idx + 1) (by omega) (by omega), hm9w]
  · rw [hf14 a (by omega), hf13 a (by omega), hf12 a (by omega), hf11 a hac (by omega),
      hf10 a (by omega) (by omega), hf9 a (by omega), hf8 a (by omega) (by omega)]

private lemma iParseOneRat_spec (cntSlot arrBase sc : ℕ) (mc : ℕ → ℤ) (q : ℚ) (qs : List ℚ)
    (out : List Γ') (idx A B : ℕ)
    (hcnt_sc : cntSlot < sc) (hsc_arr : sc + 12 ≤ arrBase)
    (hidxA : arrBase + 2 * (idx + 1) ≤ A)
    (hB3 : 3 ≤ B) (hBA : A.size + 1 ≤ B) (hBq : ratBitLen q + 4 ≤ B)
    (hmc_c : mc cntSlot = (idx : ℤ))
    (hmc_p : mc (sc + 4) = ((arrBase + 2 * idx : ℕ) : ℤ)) :
    ∃ m14, IExec (iParseOneRat cntSlot sc)
        ⟨mc, (encodeListRat (q :: qs)).tail, out⟩ ⟨m14, (encodeListRat qs).tail, out⟩
        (36 + 10 * ratBitLen q) A B ∧
      m14 cntSlot = ((idx + 1 : ℕ) : ℤ) ∧
      m14 (sc + 4) = ((arrBase + 2 * (idx + 1) : ℕ) : ℤ) ∧
      m14 (sc + 5) = (if qs.isEmpty then 0 else 1) ∧
      m14 (arrBase + 2 * idx) = q.num ∧
      m14 (arrBase + 2 * idx + 1) = (q.den : ℤ) ∧
      ∀ a, a ≠ cntSlot → ¬ (sc ≤ a ∧ a ≤ sc + 11) →
        a ≠ arrBase + 2 * idx → a ≠ arrBase + 2 * idx + 1 → m14 a = mc a := by
  have hq_rb : ratBitLen q = q.num.natAbs.size + q.den.size := rfl
  obtain ⟨m7, hA1, hm7p, hm7w, hfr7⟩ := iParseOneRatNum_spec arrBase sc mc q qs out idx A B
    hsc_arr (by omega) hB3 (by omega) (by omega) hmc_p
  have hm7c : m7 cntSlot = (idx : ℤ) := by rw [hfr7 cntSlot (by omega) (by omega), hmc_c]
  obtain ⟨m14, hA2, hm14c, hm14p, hm14f, hm14w, hfr14⟩ :=
    iParseOneRatDen_spec cntSlot arrBase sc m7 q qs out idx A B
      hcnt_sc hsc_arr hidxA hB3 (by omega) (by omega) hm7c hm7p
  exact ⟨m14, (IExec.seq hA1 hA2).weaken (by omega) le_rfl le_rfl,
    hm14c, hm14p, hm14f,
    by rw [hfr14 (arrBase + 2 * idx) (by omega) (by omega) (by omega), hm7w],
    hm14w, fun a hac hsc ha0 ha1 => by rw [hfr14 a hac hsc ha1, hfr7 a hsc ha0]⟩

def iParseAllRats (cntSlot arrBase sc : ℕ) : IStmt :=
  .seq (.setConst cntSlot 0) <|
  .seq (.setConst (sc + 4) (arrBase : ℤ)) <|
  .seq (.readIn sc) <|
  .seq (.setConst (sc + 5) 4) <|
  .seq (.binOp .eq (sc + 5) sc (sc + 5)) <|
  .whileNz (sc + 5) (iParseOneRat cntSlot sc)

lemma iParseAllRats_spec (cntSlot arrBase sc : ℕ) (st : VMState) (xs : List ℚ) (A B : ℕ)
    (hinp : st.inp = encodeListRat xs)
    (hcnt_sc : cntSlot < sc)
    (hsc_arr : sc + 12 ≤ arrBase)
    (hA : arrBase + 2 * xs.length + 2 ≤ A)
    (hBA : A.size + 1 ≤ B)
    (hB : max xs.length.size (listRatBitLen xs) + 4 ≤ B) :
    ∃ m', IExec (iParseAllRats cntSlot arrBase sc) st ⟨m', [], st.out⟩
        (80 * ((encodeListRat xs).length + 1)) A B ∧
      m' cntSlot = (xs.length : ℤ) ∧
      (∀ (i : ℕ) (hi : i < xs.length),
        m' (arrBase + 2 * i) = (xs[i]).num ∧ m' (arrBase + 2 * i + 1) = ((xs[i]).den : ℤ)) ∧
      ∀ a, a ≠ cntSlot → ¬ (sc ≤ a ∧ a ≤ sc + 11) →
        ¬ (arrBase ≤ a ∧ a < arrBase + 2 * xs.length) → m' a = st.mem a := by
  have hB3 : 3 ≤ B := by omega
  have hszA : ∀ v, v ≤ A → v.size ≤ B := fun v hv => (size_mono hv).trans (by omega)
  have hloop : ∀ (rem : List ℚ) (idx : ℕ) (mc : ℕ → ℤ),
      idx + rem.length = xs.length →
      (∀ q ∈ rem, q ∈ xs) →
      mc cntSlot = (idx : ℤ) →
      mc (sc + 4) = ((arrBase + 2 * idx : ℕ) : ℤ) →
      mc (sc + 5) = (if rem.isEmpty then 0 else 1) →
      ∃ md, IExec (.whileNz (sc + 5) (iParseOneRat cntSlot sc))
          ⟨mc, (encodeListRat rem).tail, st.out⟩ ⟨md, [], st.out⟩
          (1 + 79 * (encodeListRat rem).length) A B ∧
        md cntSlot = ((idx + rem.length : ℕ) : ℤ) ∧
        (∀ (j : ℕ) (hj : j < rem.length),
          md (arrBase + 2 * (idx + j)) = (rem[j]).num ∧
          md (arrBase + 2 * (idx + j) + 1) = ((rem[j]).den : ℤ)) ∧
        ∀ a, a ≠ cntSlot → ¬ (sc ≤ a ∧ a ≤ sc + 11) →
          ¬ (arrBase + 2 * idx ≤ a ∧ a < arrBase + 2 * (idx + rem.length)) → md a = mc a := by
    intro rem
    induction rem with
    | nil =>
      intro idx mc _ _ hmc_c _ hmc_5
      simp only [List.isEmpty_nil, ↓reduceIte] at hmc_5
      refine ⟨mc, (IExec.while_false (by omega) hmc_5).weaken (by simp) le_rfl le_rfl,
        by simpa using hmc_c, fun j hj => by simp at hj, fun _ _ _ _ => rfl⟩
    | cons q qs ih =>
      intro idx mc hlen hmem hmc_c hmc_p hmc_5
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hmc_5
      have hq_bl : ratBitLen q + 1 ≤ listRatBitLen xs := by
        have hm := List.le_sum_of_mem
          (List.mem_map_of_mem (f := fun r => 1 + ratBitLen r) (hmem q List.mem_cons_self))
        simp only [listRatBitLen] at hm ⊢; omega
      simp only [List.length_cons] at hlen
      obtain ⟨m14, hbody, hm14c, hm14p, hm14f, hm14_0, hm14_1, hfr14⟩ :=
        iParseOneRat_spec cntSlot arrBase sc mc q qs st.out idx A B
          hcnt_sc hsc_arr (by omega) hB3 hBA (by omega) hmc_c hmc_p
      obtain ⟨md, hrec, hmd_c, hmd_arr, hmd_fr⟩ := ih (idx + 1) m14 (by omega)
        (fun r hr => hmem r (List.mem_cons_of_mem q hr)) hm14c hm14p hm14f
      have hlen_step : (encodeListRat (q :: qs)).length =
          4 + ratBitLen q + (encodeListRat qs).length := by
        simp only [encodeListRat, List.flatMap_cons, List.length_append, encodeRat_length]
      refine ⟨md, (IExec.while_true (by omega) (by dsimp only; omega) hbody hrec).weaken
          (by rw [hlen_step]; omega) le_rfl le_rfl,
        (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmd_c),
        fun j hj => ?_, fun a hac hsc harr => ?_⟩
      · cases j with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          exact ⟨(hmd_fr (arrBase + 2 * idx) (by omega) (by omega) (by omega)).trans hm14_0,
            (hmd_fr (arrBase + 2 * idx + 1) (by omega) (by omega) (by omega)).trans hm14_1⟩
        | succ j' =>
          simp only [List.getElem_cons_succ]
          have hjj := hmd_arr j' (by simp only [List.length_cons] at hj; omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hjj
      · simp only [List.length_cons] at harr
        exact (hmd_fr a hac hsc (by omega)).trans (hfr14 a hac hsc (by omega) (by omega))
  obtain ⟨m1, h1, hm1c, hf1⟩ := step_setConst cntSlot 0 st.mem (encodeListRat xs) st.out A B
    (by omega) (by simp)
  obtain ⟨m2, h2, hm2p, hf2⟩ := step_setConst (sc + 4) (arrBase : ℤ) m1 (encodeListRat xs) st.out
    A B (by omega) (by rw [Int.natAbs_natCast]; exact hszA _ (by omega))
  obtain ⟨m3, h3, hm3s, hf3⟩ := step_readIn sc m2 (encodeListRat xs) st.out A B (by omega) hB3
  obtain ⟨m4, h4, hm4c, hf4⟩ := step_setConst (sc + 5) 4 m3 (encodeListRat xs).tail st.out A B
    (by omega) ((Nat.size_le.mpr (by decide) : (4 : ℤ).natAbs.size ≤ 3).trans hB3)
  obtain ⟨m5, h5, hm5f, hf5⟩ := step_binOp .eq (sc + 5) sc (sc + 5) m4 (encodeListRat xs).tail
    st.out A B (by omega) (by omega) (by omega) (size_zero_one_le (by omega))
  have hm5c : m5 cntSlot = 0 := by
    rw [hf5 cntSlot (by omega), hf4 cntSlot (by omega), hf3 cntSlot (by omega),
      hf2 cntSlot (by omega), hm1c]
  have hm5p : m5 (sc + 4) = ((arrBase + 2 * 0 : ℕ) : ℤ) := by
    rw [hf5 (sc + 4) (by omega), hf4 (sc + 4) (by omega), hf3 (sc + 4) (by omega), hm2p]; simp
  have hm5f' : m5 (sc + 5) = (if xs.isEmpty then 0 else 1) := by
    rw [hm5f, hf4 sc (by omega), hm3s, hm4c]
    cases xs <;> simp [encodeListRat, encodeRat, symCode, VBinOp.eval]
  obtain ⟨md, hw, hmd_c, hmd_arr, hmd_fr⟩ := hloop xs 0 m5 (by omega) (fun _ h => h) hm5c hm5p hm5f'
  have hex := (IExec.seq h1 (IExec.seq h2 (IExec.seq h3 (IExec.seq h4 (IExec.seq h5 hw))))).weaken
    (by omega : 1 + (1 + (1 + (1 + (1 + (1 + 79 * (encodeListRat xs).length))))) ≤
      80 * ((encodeListRat xs).length + 1)) le_rfl le_rfl
  rw [show (⟨st.mem, encodeListRat xs, st.out⟩ : VMState) = st by cases st; simpa using hinp.symm] at hex
  refine ⟨md, hex,
    (by simpa using hmd_c), fun i hi => by simpa using hmd_arr i hi, fun a hac hsc harr => ?_⟩
  exact (hmd_fr a hac hsc (by simpa using harr)).trans
    ((((hf5 a (by omega)).trans (hf4 a (by omega))).trans (hf3 a (by omega))).trans
      ((hf2 a (by omega)).trans (hf1 a hac)))

/-! ### 6.6 `iBubbleSort` -/

private def listSwap (l : List ℕ) (j : ℕ) : List ℕ :=
  (l.set j (l.getD (j + 1) 0)).set (j + 1) (l.getD j 0)

private lemma listSwap_length (l : List ℕ) (j : ℕ) : (listSwap l j).length = l.length := by
  simp [listSwap]

private lemma listSwap_getElem (l : List ℕ) {j k : ℕ} (hj : j + 1 < l.length) (hk : k < l.length) :
    (listSwap l j)[k]'(by rw [listSwap_length]; exact hk) =
      if k = j + 1 then l[j]'(by omega) else if k = j then l[j + 1]'hj else l[k]'hk := by
  simp only [listSwap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem (by omega : j < l.length), Option.getD_some, List.getElem_set]
  split_ifs <;> first | rfl | omega

private lemma listSwap_perm (l : List ℕ) {j : ℕ} (hj : j + 1 < l.length) :
    (listSwap l j).Perm l := by
  have hl : l = l.take j ++ l[j]'(by omega) :: l[j + 1]'hj :: l.drop (j + 2) := by
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      by_cases hkj : k < j
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_take, Nat.min_eq_left (by omega : j ≤ l.length)]
        by_cases hk0 : k = j
        · subst hk0; simp
        · by_cases hk1 : k = j + 1
          · subst hk1; simp
          · have heq : k - j = (k - (j + 2)) + 2 := by omega
            simp [heq, List.getElem_drop]
            congr 1; omega
  have hs : listSwap l j = l.take j ++ l[j + 1]'hj :: l[j]'(by omega) :: l.drop (j + 2) := by
    apply List.ext_getElem
    · simp [listSwap_length]; omega
    · intro k h1 h2
      have hk : k < l.length := by simpa [listSwap_length] using h1
      rw [listSwap_getElem l hj hk]
      by_cases hkj : k < j
      · rw [if_neg (by omega), if_neg (by omega),
          List.getElem_append_left (by simp; omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_take, Nat.min_eq_left (by omega : j ≤ l.length)]
        by_cases hk0 : k = j
        · subst hk0; simp
        · by_cases hk1 : k = j + 1
          · subst hk1; simp
          · rw [if_neg hk1, if_neg hk0]
            have heq : k - j = (k - (j + 2)) + 2 := by omega
            simp [heq, List.getElem_drop]
            congr 1; omega
  rw [hs]
  conv_rhs => rw [hl]
  exact (List.Perm.swap _ _ _).append_left _

private def iBubbleCmp (sc : ℕ) : IStmt :=
  .seq (.binOp .add (sc + 6) (sc + 5) (sc + 3)) <|
  .seq (.copy (sc + 7) (sc + 6)) <|
  .seq (iInc (sc + 7) (sc + 11)) <|
  .seq (.loadInd (sc + 8) (sc + 6)) <|
  .seq (.loadInd (sc + 9) (sc + 7)) <|
  .binOp .lt (sc + 10) (sc + 9) (sc + 8)

private def iBubbleStep (sc : ℕ) : IStmt :=
  .seq (iBubbleCmp sc) <|
  iIfNz (sc + 10) (.seq (.storeInd (sc + 6) (sc + 9)) (.storeInd (sc + 7) (sc + 8)))

private lemma iBubbleCmp_spec (arrBase sc : ℕ) (mj : ℕ → ℤ) (inp out : List Γ')
    (v0 v1 : ℕ) (j A B : ℕ)
    (hsc_arr : sc + 12 ≤ arrBase) (hA : arrBase + j + 1 ≤ A) (hB : A.size + 2 ≤ B)
    (hmjb : mj (sc + 5) = (arrBase : ℤ)) (hmjj : mj (sc + 3) = (j : ℤ))
    (hv0 : mj (arrBase + j) = (v0 : ℤ)) (hv1 : mj (arrBase + j + 1) = (v1 : ℤ)) :
    ∃ mf, IExec (iBubbleCmp sc) ⟨mj, inp, out⟩ ⟨mf, inp, out⟩ 7 A B ∧
      (mf (sc + 6)).natAbs = arrBase + j ∧
      (mf (sc + 7)).natAbs = arrBase + j + 1 ∧
      mf (sc + 8) = (v0 : ℤ) ∧
      mf (sc + 9) = (v1 : ℤ) ∧
      mf (sc + 10) = (if v1 < v0 then 1 else 0) ∧
      ∀ a, ¬ (sc + 6 ≤ a ∧ a ≤ sc + 11) → mf a = mj a := by
  have hp1_ev : VBinOp.add.eval (mj (sc + 5)) (mj (sc + 3)) = ((arrBase + j : ℕ) : ℤ) := by
    simp [VBinOp.eval, hmjb, hmjj]
  obtain ⟨ma, ha, hma6, hfa⟩ := step_binOp .add (sc + 6) (sc + 5) (sc + 3) mj inp out A B
    (by omega) (by omega) (by omega)
    (by rw [hp1_ev, Int.natAbs_natCast]; exact (size_mono (by omega : arrBase + j ≤ A)).trans (by omega))
  obtain ⟨mb, hb, hmb7, hfb⟩ := step_copy (sc + 7) (sc + 6) ma inp out A B (by omega) (by omega)
  have hmb7' : mb (sc + 7) = ((arrBase + j : ℕ) : ℤ) := by rw [hmb7, hma6, hp1_ev]
  obtain ⟨mc, hc_s, hmc7, hfc⟩ := step_inc (sc + 7) (sc + 11) mb inp out A B
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hmb7']; exact size_add_one_nat hA (by omega))
  have hmc6 : (mc (sc + 6)).natAbs = arrBase + j := by
    rw [hfc (sc + 6) (by omega) (by omega), hfb (sc + 6) (by omega), hma6, hp1_ev, Int.natAbs_natCast]
  obtain ⟨md, hd_s, hmd8, hfd⟩ := step_loadInd (sc + 8) (sc + 6) mc inp out A B
    (by omega) (by omega) (by omega)
  have hmd7 : (md (sc + 7)).natAbs = arrBase + j + 1 := by
    rw [hfd (sc + 7) (by omega), hmc7, hmb7']; omega
  obtain ⟨me, he_s, hme9, hfe⟩ := step_loadInd (sc + 9) (sc + 7) md inp out A B
    (by omega) (by omega) (by omega)
  obtain ⟨mf, hf_s, hmf10, hff⟩ := step_binOp .lt (sc + 10) (sc + 9) (sc + 8) me inp out A B
    (by omega) (by omega) (by omega) (size_zero_one_le (by omega))
  have hme8 : me (sc + 8) = (v0 : ℤ) := by
    rw [hfe (sc + 8) (by omega), hmd8, hmc6,
      hfc (arrBase + j) (by omega) (by omega), hfb (arrBase + j) (by omega),
      hfa (arrBase + j) (by omega), hv0]
  have hme9' : me (sc + 9) = (v1 : ℤ) := by
    rw [hme9, hmd7, hfd (arrBase + j + 1) (by omega),
      hfc (arrBase + j + 1) (by omega) (by omega), hfb (arrBase + j + 1) (by omega),
      hfa (arrBase + j + 1) (by omega), hv1]
  have hcmp := IExec.seq ha <| IExec.seq hb <| IExec.seq hc_s <| IExec.seq hd_s <| IExec.seq he_s hf_s
  refine ⟨mf, hcmp.weaken (by omega) le_rfl le_rfl,
    by rw [hff (sc + 6) (by omega), hfe (sc + 6) (by omega), hfd (sc + 6) (by omega), hmc6],
    by rw [hff (sc + 7) (by omega), hfe (sc + 7) (by omega), hmd7],
    by rw [hff (sc + 8) (by omega), hme8],
    by rw [hff (sc + 9) (by omega), hme9'],
    by simp [VBinOp.eval, hmf10, hme8, hme9'],
    fun a ha' => ?_⟩
  rw [hff a (by omega), hfe a (by omega), hfd a (by omega),
    hfc a (by omega) (by omega), hfb a (by omega), hfa a (by omega)]

private lemma iBubbleStep_spec (arrBase sc : ℕ) (mj : ℕ → ℤ) (inp out : List Γ')
    (cur : List ℕ) (j A B : ℕ) (hj1 : j + 1 < cur.length)
    (hsc_arr : sc + 12 ≤ arrBase) (hA : arrBase + j + 1 ≤ A) (hB : A.size + 2 ≤ B)
    (hmjb : mj (sc + 5) = (arrBase : ℤ)) (hmjj : mj (sc + 3) = (j : ℤ))
    (hmcur : ∀ k (hk : k < cur.length), mj (arrBase + k) = (cur[k]'hk : ℤ)) :
    ∃ m', IExec (iBubbleStep sc) ⟨mj, inp, out⟩ ⟨m', inp, out⟩ 10 A B ∧
      (∀ k (hk : k < cur.length), m' (arrBase + k) =
        if cur[j + 1]'hj1 < cur[j]'(by omega) then
          ((listSwap cur j)[k]'(by rw [listSwap_length]; exact hk) : ℤ)
        else (cur[k]'hk : ℤ)) ∧
      ∀ a, ¬ (sc + 6 ≤ a ∧ a ≤ sc + 11) → a ≠ arrBase + j → a ≠ arrBase + j + 1 →
        m' a = mj a := by
  have hj0 : j < cur.length := by omega
  obtain ⟨mf, hcmp, hmf6, hmf7, hmf8, hmf9, hmf10, hfr_f⟩ :=
    iBubbleCmp_spec arrBase sc mj inp out (cur[j]'hj0) (cur[j + 1]'hj1) j A B
      hsc_arr hA hB hmjb hmjj (hmcur j hj0) (by rw [Nat.add_assoc]; exact hmcur (j + 1) hj1)
  by_cases hswap : cur[j + 1]'hj1 < cur[j]'hj0
  · obtain ⟨mg, hg_s, hmgw, hfg⟩ := step_storeInd (sc + 6) (sc + 9) mf inp out A B
      (by omega) (by omega) (by omega)
    have hmg7 : (mg (sc + 7)).natAbs = arrBase + j + 1 := by rw [hfg (sc + 7) (by omega), hmf7]
    obtain ⟨mh, hh_s, hmhw, hfh⟩ := step_storeInd (sc + 7) (sc + 8) mg inp out A B
      (by omega) (by omega) (by omega)
    have hif : IExec (iIfNz (sc + 10)
        (.seq (.storeInd (sc + 6) (sc + 9)) (.storeInd (sc + 7) (sc + 8))))
        ⟨mf, inp, out⟩ ⟨mh, inp, out⟩ 3 A B :=
      iIfNz_true (by omega) (by dsimp only; rw [hmf10]; simp [hswap]) (IExec.seq hg_s hh_s)
    refine ⟨mh, (IExec.seq hcmp hif).weaken (by omega) le_rfl le_rfl,
      fun k hk => ?_, fun a ha' ha0 ha1 => by rw [hfh a (by omega), hfg a (by omega), hfr_f a ha']⟩
    rw [if_pos hswap, listSwap_getElem cur hj1 hk]
    split_ifs with hk1 hk0
    · subst hk1; rw [← Nat.add_assoc, ← hmg7, hmhw, hfg (sc + 8) (by omega), hmf8]
    · rw [hk0, hfh (arrBase + j) (by omega), ← hmf6, hmgw, hmf9]
    · rw [hfh (arrBase + k) (by omega), hfg (arrBase + k) (by omega),
        hfr_f (arrBase + k) (by omega), hmcur k hk]
  · have hif : IExec (iIfNz (sc + 10)
        (.seq (.storeInd (sc + 6) (sc + 9)) (.storeInd (sc + 7) (sc + 8))))
        ⟨mf, inp, out⟩ ⟨mf, inp, out⟩ 3 A B :=
      (iIfNz_false (by omega) (by dsimp only; rw [hmf10]; simp [hswap])).weaken (by omega) le_rfl le_rfl
    exact ⟨mf, (IExec.seq hcmp hif).weaken (by omega) le_rfl le_rfl,
      fun k hk => by rw [if_neg hswap, hfr_f (arrBase + k) (by omega), hmcur k hk],
      fun a ha' _ _ => hfr_f a ha'⟩

private def SuffixSorted (L i : ℕ) (cur : List ℕ) : Prop :=
  ∀ p q (hp : p < cur.length) (hq : q < cur.length), p < q → L - i ≤ q → cur[p]'hp ≤ cur[q]'hq

private lemma bubble_swap_inv {L i j : ℕ} {cur : List ℕ} (hc : cur.length = L)
    (hj1 : j + 1 < cur.length) (hj_lt : j < L - 1 - i)
    (hswap : cur[j + 1]'hj1 < cur[j]'(by omega))
    (hss : SuffixSorted L i cur)
    (hmaxj : ∀ p (hp : p < cur.length), p < j → cur[p]'hp ≤ cur[j]'(by omega)) :
    SuffixSorted L i (listSwap cur j) ∧
    ∀ p (hp : p < (listSwap cur j).length), p < j + 1 →
      (listSwap cur j)[p]'hp ≤ (listSwap cur j)[j + 1]'(by rw [listSwap_length]; exact hj1) := by
  have hj0 : j < cur.length := by omega
  constructor
  · intro p q hp hq hpq hge
    have hpc : p < cur.length := by rw [listSwap_length] at hp; exact hp
    have hqc : q < cur.length := by rw [listSwap_length] at hq; exact hq
    rw [listSwap_getElem cur hj1 hpc, listSwap_getElem cur hj1 hqc,
      if_neg (show q ≠ j + 1 by omega), if_neg (show q ≠ j by omega)]
    split_ifs with hp1 hp0
    · exact hss j q hj0 hqc (by omega) hge
    · exact hss (j + 1) q hj1 hqc (by omega) hge
    · exact hss p q hpc hqc hpq hge
  · intro p hp hpj
    have hpc : p < cur.length := by rw [listSwap_length] at hp; exact hp
    rw [listSwap_getElem cur hj1 hpc, listSwap_getElem cur hj1 hj1, if_pos rfl]
    split_ifs with hp1 hp0
    · omega
    · omega
    · exact hmaxj p hpc (by omega)

private lemma iBubblePass_spec (arrBase lenSlot sc : ℕ) (mo m0 : ℕ → ℤ) (inp out : List Γ')
    (xs cur0 : List ℕ) (i A B : ℕ)
    (hLpos : 0 < xs.length) (hiL : i < xs.length) (hc0 : cur0.length = xs.length)
    (hperm0 : cur0.Perm xs) (hss0 : SuffixSorted xs.length i cur0)
    (hlen_sc : lenSlot < sc) (hsc_arr : sc + 12 ≤ arrBase)
    (hA : arrBase + xs.length ≤ A) (hB : A.size + 2 ≤ B)
    (hmoi : mo sc = (i : ℤ)) (hmol : mo lenSlot = (xs.length : ℤ))
    (hmol1 : mo (sc + 2) = ((xs.length - 1 : ℕ) : ℤ)) (hmob : mo (sc + 5) = (arrBase : ℤ))
    (hmofr : ∀ a, ¬ (sc ≤ a ∧ a ≤ sc + 11) → ¬ (arrBase ≤ a ∧ a < arrBase + xs.length) → mo a = m0 a)
    (hmcur0 : ∀ k (hk : k < cur0.length), mo (arrBase + k) = (cur0[k]'hk : ℤ)) :
    ∃ mo', IExec (iForRange (sc + 3) (sc + 2) (sc + 4) (iBubbleStep sc))
        ⟨mo, inp, out⟩ ⟨mo', inp, out⟩ (3 + (xs.length - 1) * (10 + 4)) A B ∧
      mo' sc = (i : ℤ) ∧ mo' lenSlot = (xs.length : ℤ) ∧
      mo' (sc + 2) = ((xs.length - 1 : ℕ) : ℤ) ∧ mo' (sc + 5) = (arrBase : ℤ) ∧
      (∀ a, ¬ (sc ≤ a ∧ a ≤ sc + 11) → ¬ (arrBase ≤ a ∧ a < arrBase + xs.length) → mo' a = m0 a) ∧
      ∃ cur' : List ℕ, cur'.length = xs.length ∧ cur'.Perm xs ∧
        (∀ k (hk : k < cur'.length), mo' (arrBase + k) = (cur'[k]'hk : ℤ)) ∧
        SuffixSorted xs.length (i + 1) cur' := by
  set L := xs.length
  let InnerInv : ℕ → (ℕ → ℤ) → Prop := fun j m =>
    m sc = (i : ℤ) ∧ m lenSlot = (L : ℤ) ∧ m (sc + 5) = (arrBase : ℤ) ∧
    (∀ a, ¬ (sc ≤ a ∧ a ≤ sc + 11) → ¬ (arrBase ≤ a ∧ a < arrBase + L) → m a = m0 a) ∧
    ∃ cur : List ℕ, cur.length = L ∧ cur.Perm xs ∧
      (∀ k (hk : k < cur.length), m (arrBase + k) = (cur[k]'hk : ℤ)) ∧
      (j ≤ L - 1 - i →
        SuffixSorted L i cur ∧
        ∀ p (hp : p < cur.length) (hj : j < cur.length), p < j → cur[p]'hp ≤ cur[j]'hj) ∧
      (L - 1 - i < j → SuffixSorted L (i + 1) cur)
  have hinner_step : ∀ j mj, j < L - 1 → mj (sc + 3) = (j : ℤ) → mj (sc + 2) = ((L - 1 : ℕ) : ℤ) →
      InnerInv j mj →
      ∃ m', IExec (iBubbleStep sc) ⟨mj, inp, out⟩ ⟨m', inp, out⟩ 10 A B ∧
        m' (sc + 3) = (j : ℤ) ∧ m' (sc + 2) = ((L - 1 : ℕ) : ℤ) ∧ InnerInv (j + 1) m' := by
    rintro j mj hjL hmjj hmjl ⟨hmji, hmjl', hmjb, hmjfr, cur, hc, hperm, hmcur, hle_j, hgt_j⟩
    have hj1 : j + 1 < cur.length := by omega
    have hj0 : j < cur.length := by omega
    obtain ⟨m', hstep, hm'cur, hfr'⟩ := iBubbleStep_spec arrBase sc mj inp out cur j A B hj1
      hsc_arr (by omega) hB hmjb hmjj hmcur
    have hregs_ok : m' (sc + 3) = (j : ℤ) ∧ m' (sc + 2) = ((L - 1 : ℕ) : ℤ) ∧
        m' sc = (i : ℤ) ∧ m' lenSlot = (L : ℤ) ∧ m' (sc + 5) = (arrBase : ℤ) ∧
        ∀ a, ¬ (sc ≤ a ∧ a ≤ sc + 11) → ¬ (arrBase ≤ a ∧ a < arrBase + L) → m' a = m0 a :=
      ⟨by rw [hfr' (sc + 3) (by omega) (by omega) (by omega), hmjj],
       by rw [hfr' (sc + 2) (by omega) (by omega) (by omega), hmjl],
       by rw [hfr' sc (by omega) (by omega) (by omega), hmji],
       by rw [hfr' lenSlot (by omega) (by omega) (by omega), hmjl'],
       by rw [hfr' (sc + 5) (by omega) (by omega) (by omega), hmjb],
       fun a hsc ha => by rw [hfr' a (by omega) (by omega) (by omega), hmjfr a hsc ha]⟩
    rcases hregs_ok with ⟨r1, r2, r3, r4, r5, r6⟩
    by_cases hswap : cur[j + 1]'hj1 < cur[j]'hj0
    · have hj_lt : j < L - 1 - i := by
        by_contra hge
        by_cases heq : j = L - 1 - i
        · have := (hle_j (by omega)).1 j (j + 1) hj0 hj1 (by omega) (by omega); omega
        · have := hgt_j (by omega) j (j + 1) hj0 hj1 (by omega) (by omega); omega
      obtain ⟨hss, hmaxj⟩ := hle_j (by omega)
      obtain ⟨hss', hmax'⟩ := bubble_swap_inv hc hj1 hj_lt hswap hss (fun p hp hpj => hmaxj p hp hj0 hpj)
      exact ⟨m', hstep, r1, r2, r3, r4, r5, r6, listSwap cur j, (listSwap_length cur j).trans hc,
        (listSwap_perm cur hj1).trans hperm,
        fun k hk => by
          have hkc : k < cur.length := by rw [listSwap_length] at hk; exact hk
          simpa [hswap] using hm'cur k hkc,
        fun _ => ⟨hss', fun p hp _ hpj => hmax' p hp hpj⟩, fun h => by omega⟩
    · refine ⟨m', hstep, r1, r2, r3, r4, r5, r6, cur, hc, hperm,
        fun k hk => by simpa [hswap] using hm'cur k hk, fun hle' => ?_, fun hgt' => ?_⟩
      · obtain ⟨hss, hmaxj⟩ := hle_j (by omega)
        refine ⟨hss, fun p hp _ hpj => ?_⟩
        by_cases hp0 : p = j
        · subst hp0; omega
        · exact (hmaxj p hp hj0 (by omega)).trans (by omega)
      · by_cases heq : j = L - 1 - i
        · obtain ⟨hss, hmaxj⟩ := hle_j (by omega)
          intro p q hp hq hpq hge
          by_cases hqj : q = j
          · subst hqj; exact hmaxj p hp hq hpq
          · exact hss p q hp hq hpq (by omega)
        · exact hgt_j (by omega)
  have hLimB : max (L - 1).size 1 ≤ B := by
    have := size_mono (by omega : L - 1 ≤ A); omega
  obtain ⟨mo', hin, _, hmo'l1, _, hmo'i, hmo'l, hmo'b, hmo'fr, cur', hc', hperm', hmcur',
      hle_br, hgt_br⟩ :=
    iForRange_spec_const (sc + 3) (sc + 2) (sc + 4) (iBubbleStep sc)
      ⟨mo, inp, out⟩ (L - 1) 10 A B hmol1
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hLimB InnerInv
      (fun j ma mb hf ⟨h1', h2', h3', h4', c, hc, hp, hm, hA', hB'⟩ =>
        ⟨by rw [← hf sc (by omega) (by omega), h1'],
         by rw [← hf lenSlot (by omega) (by omega), h2'],
         by rw [← hf (sc + 5) (by omega) (by omega), h3'],
         fun a hsc ha => by rw [← hf a (by omega) (by omega), h4' a hsc ha],
         c, hc, hp, fun k hk => by rw [← hf (arrBase + k) (by omega) (by omega), hm k hk], hA', hB'⟩)
      ⟨hmoi, hmol, hmob, hmofr, cur0, hc0, hperm0, hmcur0,
        fun _ => ⟨hss0, fun p _ _ hp => by omega⟩, fun h => by omega⟩
      hinner_step
  refine ⟨mo', hin, hmo'i, hmo'l, hmo'l1, hmo'b, hmo'fr, cur', hc', hperm', hmcur', ?_⟩
  by_cases hi0 : i = 0
  · subst hi0
    obtain ⟨_, hmax⟩ := hle_br (by omega)
    intro p q hp hq hpq hge
    have hql : q = L - 1 := by omega
    subst hql
    exact hmax p hp hq hpq
  · exact hgt_br (by omega)

def iBubbleSort (arrBase lenSlot sc : ℕ) : IStmt :=
  iIfNz lenSlot (
    .seq (.setConst (sc + 5) (arrBase : ℤ)) <|
    .seq (.copy (sc + 2) lenSlot) <|
    .seq (iDec (sc + 2) (sc + 11)) <|
    iForRange sc lenSlot (sc + 1) (
      iForRange (sc + 3) (sc + 2) (sc + 4) (iBubbleStep sc)))

lemma iBubbleSort_spec (arrBase lenSlot sc : ℕ) (st : VMState) (xs : List ℕ) (A B : ℕ)
    (hlen : st.mem lenSlot = (xs.length : ℤ))
    (harr : ∀ (i : ℕ) (hi : i < xs.length), st.mem (arrBase + i) = ((xs[i]) : ℤ))
    (hlen_sc : lenSlot < sc)
    (hsc_arr : sc + 12 ≤ arrBase)
    (hA : arrBase + xs.length ≤ A)
    (hB : A.size + 2 ≤ B) :
    ∃ m', IExec (iBubbleSort arrBase lenSlot sc) st ⟨m', st.inp, st.out⟩
        (60 * (xs.length + 1) ^ 2) A B ∧
      (∀ i < xs.length, m' (arrBase + i) = ((sortNat xs).getD i 0 : ℤ)) ∧
      ∀ a, ¬ (sc ≤ a ∧ a ≤ sc + 11) → ¬ (arrBase ≤ a ∧ a < arrBase + xs.length) →
        m' a = st.mem a := by
  set L := xs.length
  have h1B : 1 ≤ B := by omega
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · refine ⟨st.mem, (iIfNz_false (by omega) (by omega)).weaken (by nlinarith) le_rfl le_rfl,
      fun i hi => by omega, fun _ _ _ => rfl⟩
  · have hnz : st.mem lenSlot ≠ 0 := by omega
    obtain ⟨m1, h1, hm1b, hf1⟩ := step_setConst (sc + 5) (arrBase : ℤ) st.mem st.inp st.out A B
      (by omega) (by rw [Int.natAbs_natCast]; exact (size_mono (by omega : arrBase ≤ A)).trans (by omega))
    obtain ⟨m2, h2, hm2l, hf2⟩ := step_copy (sc + 2) lenSlot m1 st.inp st.out A B
      (by omega) (by omega)
    have hm2l' : m2 (sc + 2) = (L : ℤ) := by rw [hm2l, hf1 lenSlot (by omega), hlen]
    obtain ⟨m3, h3, hm3l, hf3⟩ := step_dec (sc + 2) (sc + 11) m2 st.inp st.out A B
      (by omega) (by omega) (by omega) h1B
      (by rw [hm2l']; have : ((L : ℤ) - 1).natAbs = L - 1 := by omega
          rw [this]; exact (size_mono (by omega : L - 1 ≤ A)).trans (by omega))
    have hm3l' : m3 (sc + 2) = ((L - 1 : ℕ) : ℤ) := by omega
    have hm3b : m3 (sc + 5) = (arrBase : ℤ) := by
      rw [hf3 (sc + 5) (by omega) (by omega), hf2 (sc + 5) (by omega), hm1b]
    have hm3len : m3 lenSlot = (L : ℤ) := by
      rw [hf3 lenSlot (by omega) (by omega), hf2 lenSlot (by omega), hf1 lenSlot (by omega), hlen]
    let OuterInv : ℕ → (ℕ → ℤ) → Prop := fun i m =>
      m (sc + 5) = (arrBase : ℤ) ∧ m (sc + 2) = ((L - 1 : ℕ) : ℤ) ∧
      (∀ a, ¬ (sc ≤ a ∧ a ≤ sc + 11) → ¬ (arrBase ≤ a ∧ a < arrBase + L) → m a = st.mem a) ∧
      ∃ cur : List ℕ, cur.length = L ∧ cur.Perm xs ∧
        (∀ k (hk : k < cur.length), m (arrBase + k) = (cur[k]'hk : ℤ)) ∧
        SuffixSorted L i cur
    have houter_init : OuterInv 0 m3 := by
      refine ⟨hm3b, hm3l', fun a hsc ha => by
        rw [hf3 a (by omega) (by omega), hf2 a (by omega), hf1 a (by omega)],
        xs, rfl, List.Perm.refl xs, fun k hk => by
        rw [hf3 (arrBase + k) (by omega) (by omega), hf2 (arrBase + k) (by omega),
          hf1 (arrBase + k) (by omega), harr k hk],
        fun p q _ hq _ hge => by omega⟩
    have hLB : max L.size 1 ≤ B := by have := size_mono (by omega : L ≤ A); omega
    obtain ⟨m4, hout, _, _, _, _, _, hfr4, cur, hc, hperm, hmcur, hss⟩ :=
      iForRange_spec_const sc lenSlot (sc + 1)
        (iForRange (sc + 3) (sc + 2) (sc + 4) (iBubbleStep sc))
        ⟨m3, st.inp, st.out⟩ L (3 + (L - 1) * (10 + 4)) A B hm3len
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hLB OuterInv
        (fun i ma mb hf ⟨h1', h2', h3', c, hc', hp, hm, hss'⟩ =>
          ⟨by rw [← hf (sc + 5) (by omega) (by omega), h1'],
           by rw [← hf (sc + 2) (by omega) (by omega), h2'],
           fun a hsc ha => by rw [← hf a (by omega) (by omega), h3' a hsc ha],
           c, hc', hp, fun k hk => by rw [← hf (arrBase + k) (by omega) (by omega), hm k hk], hss'⟩)
        houter_init
        (fun i mo hiL hmoi hmol ⟨hmob, hmol1, hmofr, cur0, hc0, hperm0, hmcur0, hss0⟩ => by
          obtain ⟨mo', hin, r1, r2, r3, r4, r5, cur', hc', hperm', hmcur', hss'⟩ :=
            iBubblePass_spec arrBase lenSlot sc mo st.mem st.inp st.out xs cur0 i A B
              hLpos hiL hc0 hperm0 hss0 hlen_sc hsc_arr hA hB hmoi hmol hmol1 hmob hmofr hmcur0
          exact ⟨mo', hin, r1, r2, r4, r3, r5, cur', hc', hperm', hmcur', hss'⟩)
    have hpw : cur.Pairwise (· ≤ ·) :=
      List.pairwise_iff_getElem.mpr fun p q hp hq hpq => hss p q hp hq hpq (by omega)
    have hcur_eq : cur = sortNat xs :=
      sortNat_eq_of_perm_pairwise (hperm.trans (sortNat_perm xs).symm) hpw (sortNat_pairwise xs)
    have hall := iIfNz_true (by omega) hnz (IExec.seq h1 (IExec.seq h2 (IExec.seq h3 hout)))
    have hstep_le : 1 + (1 + (2 + (3 + L * (3 + (L - 1) * (10 + 4) + 4)))) + 1 ≤
        60 * (L + 1) ^ 2 := by
      have : (L - 1) * 14 ≤ L * 14 := Nat.mul_le_mul_right 14 (Nat.sub_le L 1)
      nlinarith
    refine ⟨m4, hall.weaken hstep_le le_rfl le_rfl, fun i hi => ?_, hfr4⟩
    have hic : i < cur.length := by omega
    rw [hmcur i hic, ← hcur_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hic,
      Option.getD_some]

/-! ### 6.7 `iComputeDpAndQ` -/

private def pDenomPref (n : ℕ) (p : Fin (n + 1) → ℚ) (k : ℕ) : ℕ :=
  ((List.finRange (n + 1)).take k).foldl (fun acc i => acc * (p i).den) 1

private lemma pDenomPref_zero (n : ℕ) (p : Fin (n + 1) → ℚ) : pDenomPref n p 0 = 1 := rfl

private lemma pDenomPref_full (n : ℕ) (p : Fin (n + 1) → ℚ) :
    pDenomPref n p (n + 1) = pDenomProd n p := by
  simp only [pDenomPref, pDenomProd,
    List.take_of_length_le (by simp : (List.finRange (n + 1)).length ≤ n + 1)]

private lemma pDenomPref_succ (n : ℕ) (p : Fin (n + 1) → ℚ) {k : ℕ} (hk : k < n + 1) :
    pDenomPref n p (k + 1) = pDenomPref n p k * (p ⟨k, hk⟩).den := by
  simp only [pDenomPref]
  rw [List.take_succ_eq_append_getElem (by simpa using hk), List.foldl_append]
  simp

private lemma pDenomPref_mono (n : ℕ) (p : Fin (n + 1) → ℚ) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ n + 1) : pDenomPref n p k₁ ≤ pDenomPref n p k₂ := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · rw [pDenomPref_succ n p (by omega)]
      exact (ih (by omega) (by omega)).trans (Nat.le_mul_of_pos_right _ (p _).pos)

private lemma ne_of_lt_or_gt {x a b : ℕ} (h : x < a ∨ b < x) {y : ℕ}
    (ha : a ≤ y) (hb : y ≤ b) : y ≠ x := by omega

private lemma not_mem_of_disj {a b c d : ℕ} (h : b < c ∨ d ≤ a) {y : ℕ}
    (hy1 : c ≤ y) (hy2 : y < d) : ¬ (a ≤ y ∧ y ≤ b) := by omega

private def iComputeDpStep (dpSlot sc : ℕ) : IStmt :=
  .seq (iInc (sc + 2) (sc + 7)) <|
  .seq (.loadInd (sc + 4) (sc + 2)) <|
  .seq (.binOp .mul dpSlot dpSlot (sc + 4)) <|
  iInc (sc + 2) (sc + 7)

private def iComputeQStep (dpSlot sc : ℕ) : IStmt :=
  .seq (.loadInd (sc + 4) (sc + 2)) <|
  .seq (iInc (sc + 2) (sc + 7)) <|
  .seq (.loadInd (sc + 5) (sc + 2)) <|
  .seq (iInc (sc + 2) (sc + 7)) <|
  .seq (.binOp .natDiv (sc + 5) dpSlot (sc + 5)) <|
  .seq (.binOp .mul (sc + 6) (sc + 4) (sc + 5)) <|
  .seq (.storeInd (sc + 3) (sc + 6)) <|
  iInc (sc + 3) (sc + 7)

private lemma iComputeDpStep_spec (dpSlot sc : ℕ) (mi : ℕ → ℤ) (inp out : List Γ')
    (n pBase i A B : ℕ) (p : Fin (n + 1) → ℚ) (hi : i < n + 1)
    (hdp_sc : ∀ k, k ≤ 10 → dpSlot ≠ sc + k)
    (hp_sc : ∀ k, k ≤ 10 → pBase + 2 * i + 1 ≠ sc + k)
    (hdpA : dpSlot ≤ A) (hscA : sc + 10 ≤ A) (hpArrA : pBase + 2 * (n + 1) ≤ A)
    (hBA : A.size + 2 ≤ B) (hdp_sz : (pDenomProd n p).size ≤ B)
    (hmid : mi dpSlot = (pDenomPref n p i : ℤ))
    (hmip : mi (sc + 2) = ((pBase + 2 * i : ℕ) : ℤ))
    (hmp : mi (pBase + 2 * i + 1) = ((p ⟨i, hi⟩).den : ℤ)) :
    ∃ md, IExec (iComputeDpStep dpSlot sc) ⟨mi, inp, out⟩ ⟨md, inp, out⟩ 6 A B ∧
      md dpSlot = (pDenomPref n p (i + 1) : ℤ) ∧
      md (sc + 2) = ((pBase + 2 * (i + 1) : ℕ) : ℤ) ∧
      ∀ a, a ≠ dpSlot → ¬ (sc + 2 ≤ a ∧ a ≤ sc + 7) → md a = mi a := by
  obtain ⟨ma, ha, hmap, hfa⟩ := step_inc (sc + 2) (sc + 7) mi inp out A B
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hmip]; exact size_add_one_nat (A := A) (by omega) (by omega))
  have hmap' : ma (sc + 2) = ((pBase + 2 * i + 1 : ℕ) : ℤ) := by omega
  have hmap_abs : (ma (sc + 2)).natAbs = pBase + 2 * i + 1 := by rw [hmap', Int.natAbs_natCast]
  obtain ⟨mb, hb, hmbv, hfb⟩ := step_loadInd (sc + 4) (sc + 2) ma inp out A B
    (by omega) (by omega) (by omega)
  have hmbv' : mb (sc + 4) = ((p ⟨i, hi⟩).den : ℤ) := by
    rw [hmbv, hmap_abs, hfa (pBase + 2 * i + 1) (hp_sc 2 (by omega)) (hp_sc 7 (by omega)), hmp]
  have hmbd : mb dpSlot = (pDenomPref n p i : ℤ) := by
    rw [hfb dpSlot (hdp_sc 4 (by omega)),
      hfa dpSlot (hdp_sc 2 (by omega)) (hdp_sc 7 (by omega)), hmid]
  have hmul_ev : VBinOp.mul.eval (mb dpSlot) (mb (sc + 4)) = (pDenomPref n p (i + 1) : ℤ) := by
    rw [pDenomPref_succ n p hi]; simp [VBinOp.eval, hmbd, hmbv']
  have hmulB : (VBinOp.mul.eval (mb dpSlot) (mb (sc + 4))).natAbs.size ≤ B := by
    rw [hmul_ev, Int.natAbs_natCast]
    exact (size_mono ((pDenomPref_mono n p (by omega : i + 1 ≤ n + 1) le_rfl).trans_eq
      (pDenomPref_full n p))).trans hdp_sz
  obtain ⟨mc, hc, hmcd, hfc⟩ := step_binOp .mul dpSlot dpSlot (sc + 4) mb inp out A B
    hdpA hdpA (by omega) hmulB
  have hmcp : mc (sc + 2) = ((pBase + 2 * i + 1 : ℕ) : ℤ) := by
    rw [hfc (sc + 2) (hdp_sc 2 (by omega)).symm, hfb (sc + 2) (by omega), hmap']
  obtain ⟨md, hd, hmdp, hfd⟩ := step_inc (sc + 2) (sc + 7) mc inp out A B
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hmcp]; exact size_add_one_nat (A := A) (by omega) (by omega))
  refine ⟨md, (IExec.seq ha (IExec.seq hb (IExec.seq hc hd))).weaken (by omega) le_rfl le_rfl,
    by rw [hfd dpSlot (hdp_sc 2 (by omega)) (hdp_sc 7 (by omega)), hmcd, hmul_ev],
    by omega, fun a had ha' => ?_⟩
  rw [hfd a (by omega) (by omega), hfc a had, hfb a (by omega), hfa a (by omega) (by omega)]

private lemma iComputeQStep_spec (dpSlot sc : ℕ) (mi : ℕ → ℤ) (inp out : List Γ')
    (n pBase qBase i A B : ℕ) (p : Fin (n + 1) → ℚ) (hi : i < n + 1)
    (hdp_sc : ∀ k, k ≤ 10 → dpSlot ≠ sc + k)
    (hp_sc : ∀ k, k ≤ 10 → pBase + 2 * i + 1 ≠ sc + k)
    (hq_sc : ∀ k, k ≤ 10 → sc + k ≠ qBase + i)
    (hdpA : dpSlot ≤ A) (hscA : sc + 10 ≤ A)
    (hpArrA : pBase + 2 * (n + 1) ≤ A) (hqArrA : qBase + (n + 1) ≤ A)
    (hBA : A.size + 2 ≤ B) (hdp_sz : (pDenomProd n p).size ≤ B)
    (hBp : 2 + 2 * listRatBitLen (List.ofFn p) ≤ B)
    (hmid : mi dpSlot = (pDenomProd n p : ℤ))
    (hmip : mi (sc + 2) = ((pBase + 2 * i : ℕ) : ℤ))
    (hmiq : mi (sc + 3) = ((qBase + i : ℕ) : ℤ))
    (hmp0 : mi (pBase + 2 * i) = (p ⟨i, hi⟩).num)
    (hmp1 : mi (pBase + 2 * i + 1) = ((p ⟨i, hi⟩).den : ℤ)) :
    ∃ mh, IExec (iComputeQStep dpSlot sc) ⟨mi, inp, out⟩ ⟨mh, inp, out⟩ 11 A B ∧
      mh (sc + 2) = ((pBase + 2 * (i + 1) : ℕ) : ℤ) ∧
      mh (sc + 3) = ((qBase + (i + 1) : ℕ) : ℤ) ∧
      mh (qBase + i) = pScaled n p ⟨i, hi⟩ ∧
      ∀ a, ¬ (sc + 2 ≤ a ∧ a ≤ sc + 7) → a ≠ qBase + i → mh a = mi a := by
  have hmip_abs : (mi (sc + 2)).natAbs = pBase + 2 * i := by rw [hmip, Int.natAbs_natCast]
  obtain ⟨ma, ha, hman, hfa⟩ := step_loadInd (sc + 4) (sc + 2) mi inp out A B
    (by omega) (by omega) (by omega)
  have hmap0 : ma (sc + 2) = ((pBase + 2 * i : ℕ) : ℤ) := by rw [hfa (sc + 2) (by omega), hmip]
  obtain ⟨mb, hb, hmbp, hfb⟩ := step_inc (sc + 2) (sc + 7) ma inp out A B
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hmap0]; exact size_add_one_nat (A := A) (by omega) (by omega))
  have hmbp' : mb (sc + 2) = ((pBase + 2 * i + 1 : ℕ) : ℤ) := by omega
  have hmbp_abs : (mb (sc + 2)).natAbs = pBase + 2 * i + 1 := by rw [hmbp', Int.natAbs_natCast]
  obtain ⟨mc, hc, hmcd, hfc⟩ := step_loadInd (sc + 5) (sc + 2) mb inp out A B
    (by omega) (by omega) (by omega)
  have hmcp0 : mc (sc + 2) = ((pBase + 2 * i + 1 : ℕ) : ℤ) := by rw [hfc (sc + 2) (by omega), hmbp']
  obtain ⟨md, hd, hmdp, hfd⟩ := step_inc (sc + 2) (sc + 7) mc inp out A B
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hmcp0]; exact size_add_one_nat (A := A) (by omega) (by omega))
  have hmdd : md dpSlot = (pDenomProd n p : ℤ) := by
    rw [hfd dpSlot (hdp_sc 2 (by omega)) (hdp_sc 7 (by omega)),
      hfc dpSlot (hdp_sc 5 (by omega)),
      hfb dpSlot (hdp_sc 2 (by omega)) (hdp_sc 7 (by omega)),
      hfa dpSlot (hdp_sc 4 (by omega)), hmid]
  have hmd5 : md (sc + 5) = ((p ⟨i, hi⟩).den : ℤ) := by
    rw [hfd (sc + 5) (by omega) (by omega), hmcd, hmbp_abs,
      hfb (pBase + 2 * i + 1) (hp_sc 2 (by omega)) (hp_sc 7 (by omega)),
      hfa (pBase + 2 * i + 1) (hp_sc 4 (by omega)), hmp1]
  have hdiv_ev : VBinOp.natDiv.eval (md dpSlot) (md (sc + 5)) =
      ((pDenomProd n p / (p ⟨i, hi⟩).den : ℕ) : ℤ) := by
    simp [VBinOp.eval, hmdd, hmd5]
  obtain ⟨me, he, hme5, hfe⟩ := step_binOp .natDiv (sc + 5) dpSlot (sc + 5) md inp out A B
    (by omega) hdpA (by omega)
    (by rw [hdiv_ev, Int.natAbs_natCast]; exact (size_div_le _ _).trans hdp_sz)
  have hme4 : me (sc + 4) = (p ⟨i, hi⟩).num := by
    rw [hfe (sc + 4) (by omega), hfd (sc + 4) (by omega) (by omega),
      hfc (sc + 4) (by omega), hfb (sc + 4) (by omega) (by omega), hman, hmip_abs, hmp0]
  have hmul_ev : VBinOp.mul.eval (me (sc + 4)) (me (sc + 5)) = pScaled n p ⟨i, hi⟩ := by
    rw [hme4, hme5, hdiv_ev, pScaled, scaleInt]; rfl
  obtain ⟨mf, hf, hmf6, hff⟩ := step_binOp .mul (sc + 6) (sc + 4) (sc + 5) me inp out A B
    (by omega) (by omega) (by omega)
    (by rw [hmul_ev]; exact (Nat.size_le.mpr (pScaled_natAbs_lt n p ⟨i, hi⟩)).trans (by omega))
  have hmf3 : mf (sc + 3) = ((qBase + i : ℕ) : ℤ) := by
    rw [hff (sc + 3) (by omega), hfe (sc + 3) (by omega), hfd (sc + 3) (by omega) (by omega),
      hfc (sc + 3) (by omega), hfb (sc + 3) (by omega) (by omega),
      hfa (sc + 3) (by omega), hmiq]
  have hmf3_abs : (mf (sc + 3)).natAbs = qBase + i := by rw [hmf3, Int.natAbs_natCast]
  obtain ⟨mg, hg, hmgw, hfg⟩ := step_storeInd (sc + 3) (sc + 6) mf inp out A B
    (by omega) (by omega) (by omega)
  have hmg3 : mg (sc + 3) = ((qBase + i : ℕ) : ℤ) := by
    rw [hfg (sc + 3) (by rw [hmf3_abs]; exact hq_sc 3 (by omega)), hmf3]
  obtain ⟨mh, hh, hmh3, hfh⟩ := step_inc (sc + 3) (sc + 7) mg inp out A B
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hmg3]; exact size_add_one_nat (A := A) (by omega) (by omega))
  have hall := IExec.seq ha <| IExec.seq hb <| IExec.seq hc <| IExec.seq hd <|
    IExec.seq he <| IExec.seq hf <| IExec.seq hg hh
  refine ⟨mh, hall.weaken (by omega) le_rfl le_rfl, ?_, by omega, ?_, fun a ha' haq => ?_⟩
  · rw [hfh (sc + 2) (by omega) (by omega),
      hfg (sc + 2) (by rw [hmf3_abs]; exact hq_sc 2 (by omega)),
      hff (sc + 2) (by omega), hfe (sc + 2) (by omega), hmdp, hmcp0]; omega
  · rw [hfh (qBase + i) (hq_sc 3 (by omega)).symm (hq_sc 7 (by omega)).symm,
      ← hmf3_abs, hmgw, hmf6, hmul_ev]
  · rw [hfh a (by omega) (by omega), hfg a (by rw [hmf3_abs]; exact haq),
      hff a (by omega), hfe a (by omega), hfd a (by omega) (by omega),
      hfc a (by omega), hfb a (by omega) (by omega), hfa a (by omega)]

def iComputeDpAndQ (cntSlot pBaseSlot dpSlot qBaseSlot sc : ℕ) : IStmt :=
  .seq (.setConst dpSlot 1) <|
  .seq (.copy (sc + 2) pBaseSlot) <|
  .seq (iForRange sc cntSlot (sc + 1) (iComputeDpStep dpSlot sc)) <|
  .seq (.copy (sc + 2) pBaseSlot) <|
  .seq (.copy (sc + 3) qBaseSlot) <|
  iForRange sc cntSlot (sc + 1) (iComputeQStep dpSlot sc)

lemma iComputeDpAndQ_spec (cntSlot pBaseSlot dpSlot qBaseSlot sc : ℕ)
    (st : VMState) (n pBase qBase A B : ℕ) (p : Fin (n + 1) → ℚ)
    (hcnt : st.mem cntSlot = ((n + 1 : ℕ) : ℤ))
    (hpBase : st.mem pBaseSlot = (pBase : ℤ))
    (hqBase : st.mem qBaseSlot = (qBase : ℤ))
    (hp : ∀ i : Fin (n + 1),
      st.mem (pBase + 2 * i.1) = (p i).num ∧ st.mem (pBase + 2 * i.1 + 1) = ((p i).den : ℤ))
    (hregs : cntSlot ≠ pBaseSlot ∧ cntSlot ≠ dpSlot ∧ cntSlot ≠ qBaseSlot ∧
      pBaseSlot ≠ dpSlot ∧ pBaseSlot ≠ qBaseSlot ∧ dpSlot ≠ qBaseSlot)
    (hregs_sc : ∀ r ∈ [cntSlot, pBaseSlot, dpSlot, qBaseSlot], r < sc ∨ sc + 10 < r)
    (hregs_p : ∀ r ∈ [cntSlot, pBaseSlot, dpSlot, qBaseSlot],
      r < pBase ∨ pBase + 2 * (n + 1) ≤ r)
    (hregs_q : ∀ r ∈ [cntSlot, pBaseSlot, dpSlot, qBaseSlot],
      r < qBase ∨ qBase + (n + 1) ≤ r)
    (hsc_p : sc + 10 < pBase ∨ pBase + 2 * (n + 1) ≤ sc)
    (hsc_q : sc + 10 < qBase ∨ qBase + (n + 1) ≤ sc)
    (hp_q : pBase + 2 * (n + 1) ≤ qBase ∨ qBase + (n + 1) ≤ pBase)
    (hcntA : cntSlot ≤ A) (hpBA : pBaseSlot ≤ A) (hdpA : dpSlot ≤ A) (hqBA : qBaseSlot ≤ A)
    (hscA : sc + 10 ≤ A) (hpArrA : pBase + 2 * (n + 1) ≤ A) (hqArrA : qBase + (n + 1) ≤ A)
    (hBA : A.size + 2 ≤ B)
    (hBp : 2 + 2 * listRatBitLen (List.ofFn p) ≤ B) :
    ∃ m', IExec (iComputeDpAndQ cntSlot pBaseSlot dpSlot qBaseSlot sc) st
        ⟨m', st.inp, st.out⟩ (80 * (n + 2)) A B ∧
      m' dpSlot = (pDenomProd n p : ℤ) ∧
      (∀ i : Fin (n + 1), m' (qBase + i.1) = pScaled n p i) ∧
      ∀ a, a ≠ dpSlot → ¬ (sc ≤ a ∧ a ≤ sc + 10) →
        ¬ (qBase ≤ a ∧ a < qBase + (n + 1)) → m' a = st.mem a := by
  have hcnt_sc : ∀ k, k ≤ 10 → cntSlot ≠ sc + k := fun k hk =>
    (ne_of_lt_or_gt (hregs_sc cntSlot (by simp)) (by omega) (by omega)).symm
  have hpB_sc : ∀ k, k ≤ 10 → pBaseSlot ≠ sc + k := fun k hk =>
    (ne_of_lt_or_gt (hregs_sc pBaseSlot (by simp)) (by omega) (by omega)).symm
  have hdp_sc : ∀ k, k ≤ 10 → dpSlot ≠ sc + k := fun k hk =>
    (ne_of_lt_or_gt (hregs_sc dpSlot (by simp)) (by omega) (by omega)).symm
  have hqB_sc : ∀ k, k ≤ 10 → qBaseSlot ≠ sc + k := fun k hk =>
    (ne_of_lt_or_gt (hregs_sc qBaseSlot (by simp)) (by omega) (by omega)).symm
  have hp_not_dp : ∀ y, pBase ≤ y → y < pBase + 2 * (n + 1) → y ≠ dpSlot := fun y hy1 hy2 => by
    have := hregs_p dpSlot (by simp); omega
  have hq_not_cnt : ∀ y, qBase ≤ y → y < qBase + (n + 1) → cntSlot ≠ y := fun y hy1 hy2 => by
    have := hregs_q cntSlot (by simp); omega
  have hq_not_dp : ∀ y, qBase ≤ y → y < qBase + (n + 1) → dpSlot ≠ y := fun y hy1 hy2 => by
    have := hregs_q dpSlot (by simp); omega
  have hp_not_sc : ∀ y, pBase ≤ y → y < pBase + 2 * (n + 1) → ¬ (sc ≤ y ∧ y ≤ sc + 10) :=
    fun _ h1 h2 => not_mem_of_disj hsc_p h1 h2
  have hq_not_sc : ∀ y, qBase ≤ y → y < qBase + (n + 1) → ¬ (sc ≤ y ∧ y ≤ sc + 10) :=
    fun _ h1 h2 => not_mem_of_disj hsc_q h1 h2
  have hp_not_q : ∀ y, pBase ≤ y → y < pBase + 2 * (n + 1) → ¬ (qBase ≤ y ∧ y < qBase + (n + 1)) :=
    fun _ h1 h2 => by omega
  clear hregs_sc hregs_p hregs_q hsc_p hsc_q hp_q
  rcases hregs with ⟨_, h_cd, _, h_pd, _, h_dq⟩
  have h1B : 1 ≤ B := by omega
  have hnB : max (n + 1).size 1 ≤ B := by have := size_mono (by omega : n + 1 ≤ A); omega
  have hdp_sz : (pDenomProd n p).size ≤ B := (pDenomProd_size_le n p).trans (by omega)
  obtain ⟨m1, h1, hm1d, hf1⟩ := step_setConst dpSlot 1 st.mem st.inp st.out A B hdpA
    ((Nat.size_le.mpr (by decide) : (1 : ℤ).natAbs.size ≤ 1).trans h1B)
  obtain ⟨m2, h2, hm2p, hf2⟩ := step_copy (sc + 2) pBaseSlot m1 st.inp st.out A B
    (by omega) hpBA
  have hm2c : m2 cntSlot = ((n + 1 : ℕ) : ℤ) := by
    rw [hf2 cntSlot (hcnt_sc 2 (by omega)), hf1 cntSlot h_cd, hcnt]
  have hm2d : m2 dpSlot = (pDenomPref n p 0 : ℤ) := by
    rw [hf2 dpSlot (hdp_sc 2 (by omega)), hm1d]; rfl
  have hm2p0 : m2 (sc + 2) = ((pBase + 2 * 0 : ℕ) : ℤ) := by
    rw [hm2p, hf1 pBaseSlot h_pd, hpBase]; simp
  let Inv1 : ℕ → (ℕ → ℤ) → Prop := fun i m =>
    m dpSlot = (pDenomPref n p i : ℤ) ∧
    m (sc + 2) = ((pBase + 2 * i : ℕ) : ℤ) ∧
    ∀ a, a ≠ dpSlot → ¬ (sc ≤ a ∧ a ≤ sc + 10) → m a = st.mem a
  obtain ⟨m3, h3, _, hm3c, _, hm3d, _, hm3fr⟩ :=
    iForRange_spec_const sc cntSlot (sc + 1) (iComputeDpStep dpSlot sc)
      ⟨m2, st.inp, st.out⟩ (n + 1) 6 A B hm2c
      (by simpa using (hcnt_sc 0 (by omega)).symm) (by omega) (hcnt_sc 1 (by omega))
      (by omega) hcntA (by omega) hnB Inv1
      (fun i ma mb hf ⟨hd', hp', hfr'⟩ =>
        ⟨by rw [← hf dpSlot (by simpa using hdp_sc 0 (by omega)) (hdp_sc 1 (by omega)), hd'],
         by rw [← hf (sc + 2) (by omega) (by omega), hp'],
         fun a had hasc => by rw [← hf a (by omega) (by omega), hfr' a had hasc]⟩)
      ⟨hm2d, hm2p0, fun a had hasc => by dsimp only; rw [hf2 a (by omega), hf1 a had]⟩
      (fun i mi hi hmii hmic ⟨hmid, hmip, hmifr⟩ => by
        obtain ⟨md, hstep, hmdd, hmdp, hfrd⟩ :=
          iComputeDpStep_spec dpSlot sc mi st.inp st.out n pBase i A B p hi
            hdp_sc (fun k hk h => hp_not_sc (pBase + 2 * i + 1) (by omega) (by omega) (by omega))
            hdpA hscA hpArrA hBA hdp_sz hmid hmip
            (by rw [hmifr (pBase + 2 * i + 1) (hp_not_dp (pBase + 2 * i + 1) (by omega) (by omega))
              (hp_not_sc (pBase + 2 * i + 1) (by omega) (by omega)), (hp ⟨i, hi⟩).2])
        exact ⟨md, hstep,
          by rw [hfrd sc (by simpa using (hdp_sc 0 (by omega)).symm) (by omega), hmii],
          by rw [hfrd cntSlot h_cd (fun h => hcnt_sc (cntSlot - sc) (by omega) (by omega)), hmic],
          hmdd, hmdp, fun a had hasc => by rw [hfrd a had (by omega), hmifr a had hasc]⟩)
  rw [pDenomPref_full] at hm3d
  obtain ⟨m4, h4, hm4p, hf4⟩ := step_copy (sc + 2) pBaseSlot m3 st.inp st.out A B
    (by omega) hpBA
  obtain ⟨m5, h5, hm5q, hf5⟩ := step_copy (sc + 3) qBaseSlot m4 st.inp st.out A B
    (by omega) hqBA
  have hm5c : m5 cntSlot = ((n + 1 : ℕ) : ℤ) := by
    rw [hf5 cntSlot (hcnt_sc 3 (by omega)), hf4 cntSlot (hcnt_sc 2 (by omega)), hm3c]
  have hm5d : m5 dpSlot = (pDenomProd n p : ℤ) := by
    rw [hf5 dpSlot (hdp_sc 3 (by omega)), hf4 dpSlot (hdp_sc 2 (by omega)), hm3d]
  have hm5p : m5 (sc + 2) = ((pBase + 2 * 0 : ℕ) : ℤ) := by
    rw [hf5 (sc + 2) (by omega), hm4p,
      hm3fr pBaseSlot h_pd (fun h => hpB_sc (pBaseSlot - sc) (by omega) (by omega)), hpBase]; simp
  have hm5q' : m5 (sc + 3) = ((qBase + 0 : ℕ) : ℤ) := by
    rw [hm5q, hf4 qBaseSlot (hqB_sc 2 (by omega)),
      hm3fr qBaseSlot h_dq.symm (fun h => hqB_sc (qBaseSlot - sc) (by omega) (by omega)), hqBase]; simp
  let Inv2 : ℕ → (ℕ → ℤ) → Prop := fun i m =>
    m dpSlot = (pDenomProd n p : ℤ) ∧
    m (sc + 2) = ((pBase + 2 * i : ℕ) : ℤ) ∧
    m (sc + 3) = ((qBase + i : ℕ) : ℤ) ∧
    (∀ (j : ℕ) (hj : j < i) (hjn : j < n + 1), m (qBase + j) = pScaled n p ⟨j, hjn⟩) ∧
    ∀ a, a ≠ dpSlot → ¬ (sc ≤ a ∧ a ≤ sc + 10) → ¬ (qBase ≤ a ∧ a < qBase + i) → m a = st.mem a
  obtain ⟨m6, h6, _, _, _, hm6d, _, _, hm6q, hm6fr⟩ :=
    iForRange_spec_const sc cntSlot (sc + 1) (iComputeQStep dpSlot sc)
      ⟨m5, st.inp, st.out⟩ (n + 1) 11 A B hm5c
      (by simpa using (hcnt_sc 0 (by omega)).symm) (by omega) (hcnt_sc 1 (by omega))
      (by omega) hcntA (by omega) hnB Inv2
      (fun i ma mb hf ⟨h1', h2', h3', h4', h5'⟩ =>
        ⟨by rw [← hf dpSlot (by simpa using hdp_sc 0 (by omega)) (hdp_sc 1 (by omega)), h1'],
         by rw [← hf (sc + 2) (by omega) (by omega), h2'],
         by rw [← hf (sc + 3) (by omega) (by omega), h3'],
         fun j hj hjn => by
           have hns := hq_not_sc (qBase + j) (by omega) (by omega)
           rw [← hf (qBase + j) (by omega) (by omega), h4' j hj hjn],
         fun a had hasc haq => by rw [← hf a (by omega) (by omega), h5' a had hasc haq]⟩)
      ⟨hm5d, hm5p, hm5q', fun j hj _ => by omega,
       fun a had hasc _ => by dsimp only; rw [hf5 a (by omega), hf4 a (by omega), hm3fr a had hasc]⟩
      (fun i mi hi hmii hmic ⟨hmid, hmip, hmiq, hmij, hmifr⟩ => by
        obtain ⟨mh, hstep, hmh2, hmh3, hmh_q, hfrh⟩ :=
          iComputeQStep_spec dpSlot sc mi st.inp st.out n pBase qBase i A B p hi
            hdp_sc (fun k hk h => hp_not_sc (pBase + 2 * i + 1) (by omega) (by omega) (by omega))
            (fun k hk h => hq_not_sc (qBase + i) (by omega) (by omega) (by omega))
            hdpA hscA hpArrA hqArrA hBA hdp_sz hBp hmid hmip hmiq
            (by rw [hmifr (pBase + 2 * i) (hp_not_dp (pBase + 2 * i) (by omega) (by omega))
              (hp_not_sc (pBase + 2 * i) (by omega) (by omega))
              (fun h => hp_not_q (pBase + 2 * i) (by omega) (by omega) ⟨h.1, by omega⟩), (hp ⟨i, hi⟩).1])
            (by rw [hmifr (pBase + 2 * i + 1) (hp_not_dp (pBase + 2 * i + 1) (by omega) (by omega))
              (hp_not_sc (pBase + 2 * i + 1) (by omega) (by omega))
              (fun h => hp_not_q (pBase + 2 * i + 1) (by omega) (by omega) ⟨h.1, by omega⟩), (hp ⟨i, hi⟩).2])
        have hqi_ns := hq_not_sc (qBase + i) (by omega) (by omega)
        refine ⟨mh, hstep,
          by rw [hfrh sc (by omega) (by omega), hmii],
          by rw [hfrh cntSlot (fun h => hcnt_sc (cntSlot - sc) (by omega) (by omega))
            (hq_not_cnt _ (by omega) (by omega)), hmic],
          by rw [hfrh dpSlot (fun h => hdp_sc (dpSlot - sc) (by omega) (by omega))
            (hq_not_dp _ (by omega) (by omega)), hmid],
          hmh2, hmh3, fun j hj hjn => ?_,
          fun a had hasc haq => by rw [hfrh a (by omega) (by omega), hmifr a had hasc (by omega)]⟩
        by_cases hji : j = i
        · subst hji; exact hmh_q
        · rw [hfrh (qBase + j) (fun h => hq_not_sc (qBase + j) (by omega) (by omega) (by omega))
            (by omega), hmij j (by omega) hjn])
  have hall := IExec.seq h1 <| IExec.seq h2 <| IExec.seq h3 <| IExec.seq h4 <| IExec.seq h5 h6
  exact ⟨m6, hall.weaken (by omega) le_rfl le_rfl, hm6d, fun i => hm6q i.1 i.2 i.2, hm6fr⟩

/-! ### 6.8 `branchPairs` and `iComputeInvCurveMaxInt` -/

def branchPairs (S : List RegionRule) : List (ℚ × ℚ) :=
  (S.flatMap curveBranches).filter (fun ab => decide (0 < ab.1))

def iComputeInvCurveMaxInt (R : ℕ) (S : List RegionRule) (dpSlot qiSlot dst sc : ℕ) : IStmt :=
  .seq (.setConst sc 0) <|
  .seq (.binOp .lt sc sc qiSlot) <|
  .ite sc
    (.seq (.setConst (sc + 1) (scaleInt R (1 / deltaQ))) <|
     .seq (.binOp .mul dst qiSlot (sc + 1)) <|
     iSeq ((branchPairs S).map fun ab =>
       .seq (.setConst (sc + 1) (scaleInt R (1 / ab.1))) <|
       .seq (.binOp .mul (sc + 2) qiSlot (sc + 1)) <|
       .seq (.setConst (sc + 3) (scaleInt R (-ab.2 / ab.1))) <|
       .seq (.binOp .mul (sc + 4) dpSlot (sc + 3)) <|
       .seq (.binOp .add (sc + 5) (sc + 2) (sc + 4)) <|
       .seq (.binOp .lt (sc + 6) (sc + 5) dst) <|
       iIfNz (sc + 6) (.copy dst (sc + 5))))
    (.setConst dst 0)

lemma iComputeInvCurveMaxInt_spec (R : ℕ) (S : List RegionRule) (dpSlot qiSlot dst sc : ℕ)
    (st : VMState) (Dp Qi : ℤ) (A B : ℕ)
    (hDp : st.mem dpSlot = Dp) (hQi : st.mem qiSlot = Qi)
    (hdp_sc : dpSlot < sc ∨ sc + 6 < dpSlot)
    (hqi_sc : qiSlot < sc ∨ sc + 6 < qiSlot)
    (hdst_sc : dst < sc ∨ sc + 6 < dst)
    (hdst_dp : dst ≠ dpSlot) (hdst_qi : dst ≠ qiSlot)
    (hdpA : dpSlot ≤ A) (hqiA : qiSlot ≤ A) (hdstA : dst ≤ A) (hscA : sc + 6 ≤ A)
    (hB1 : 1 ≤ B)
    (hB_init_c : (scaleInt R (1 / deltaQ)).natAbs.size ≤ B)
    (hB_init : (Qi * scaleInt R (1 / deltaQ)).natAbs.size ≤ B)
    (hB_br : ∀ ab ∈ branchPairs S,
      (scaleInt R (1 / ab.1)).natAbs.size ≤ B ∧
      (scaleInt R (-ab.2 / ab.1)).natAbs.size ≤ B ∧
      (Qi * scaleInt R (1 / ab.1)).natAbs.size ≤ B ∧
      (Dp * scaleInt R (-ab.2 / ab.1)).natAbs.size ≤ B ∧
      (Qi * scaleInt R (1 / ab.1) + Dp * scaleInt R (-ab.2 / ab.1)).natAbs.size ≤ B) :
    ∃ m', IExec (iComputeInvCurveMaxInt R S dpSlot qiSlot dst sc) st
        ⟨m', st.inp, st.out⟩ (40 * ((branchPairs S).length + 2)) A B ∧
      m' dst = invCurveMaxInt R S Dp Qi ∧
      ∀ a, a ≠ dst → ¬ (sc ≤ a ∧ a ≤ sc + 6) → m' a = st.mem a := by
  obtain ⟨m1, h1, hm10, hf1⟩ := step_setConst sc 0 st.mem st.inp st.out A B (by omega) (by simp)
  have hm1q : m1 qiSlot = Qi := (hf1 qiSlot (by omega)).trans hQi
  obtain ⟨m2, h2, hm20, hf2⟩ := step_binOp .lt sc sc qiSlot m1 st.inp st.out A B
    (by omega) (by omega) hqiA (size_zero_one_le hB1)
  have hm20' : m2 sc = if 0 < Qi then 1 else 0 := by
    simpa [VBinOp.eval, hm10, hm1q] using hm20
  by_cases hle : Qi ≤ 0
  · obtain ⟨m3, h3, hm3d, hf3⟩ := step_setConst dst 0 m2 st.inp st.out A B hdstA (by simp)
    refine ⟨m3, (IExec.seq h1 (IExec.seq h2 (IExec.ite_false (by omega : sc ≤ A)
        (by dsimp only; rw [hm20']; simp [show ¬ 0 < Qi by omega]) h3))).weaken
        (by omega) le_rfl le_rfl,
      by simp [invCurveMaxInt, hle, hm3d],
      fun a had hasc => ((hf3 a had).trans (hf2 a (by omega))).trans (hf1 a (by omega))⟩
  · have hpos : 0 < Qi := by omega
    obtain ⟨m3, h3, hm31, hf3⟩ := step_setConst (sc + 1) (scaleInt R (1 / deltaQ)) m2
      st.inp st.out A B (by omega) hB_init_c
    have hm3q : m3 qiSlot = Qi :=
      ((hf3 qiSlot (by omega)).trans (hf2 qiSlot (by omega))).trans hm1q
    obtain ⟨m4, h4, hm4d, hf4⟩ := step_binOp .mul dst qiSlot (sc + 1) m3 st.inp st.out A B
      hdstA hqiA (by omega) (by simpa [VBinOp.eval, hm3q, hm31] using hB_init)
    let evalBr : ℚ × ℚ → ℤ := fun ab =>
      Qi * scaleInt R (1 / ab.1) + Dp * scaleInt R (-ab.2 / ab.1)
    let initVal : ℤ := Qi * scaleInt R (1 / deltaQ)
    let Inv : List (ℚ × ℚ) → VMState → Prop := fun pre vm =>
      vm.inp = st.inp ∧ vm.out = st.out ∧
      vm.mem dpSlot = Dp ∧ vm.mem qiSlot = Qi ∧
      vm.mem dst = (pre.map evalBr).foldl min initVal ∧
      ∀ a, a ≠ dst → ¬ (sc ≤ a ∧ a ≤ sc + 6) → vm.mem a = st.mem a
    have hInit : Inv [] ⟨m4, st.inp, st.out⟩ :=
      ⟨rfl, rfl,
       (((hf4 dpSlot hdst_dp.symm).trans (hf3 dpSlot (by omega))).trans
         (hf2 dpSlot (by omega))).trans ((hf1 dpSlot (by omega)).trans hDp),
       (hf4 qiSlot hdst_qi.symm).trans hm3q,
       by simpa [VBinOp.eval, hm3q, hm31, initVal] using hm4d,
       fun a had hasc => (((hf4 a had).trans (hf3 a (by omega))).trans
         (hf2 a (by omega))).trans (hf1 a (by omega))⟩
    obtain ⟨vm', hfold, hinp', hout', _, _, hvm'd, hfr'⟩ :=
      iSeq_fold _ Inv 8 A B (branchPairs S) ⟨m4, st.inp, st.out⟩ hInit
        (fun pre ab vm hab ⟨vinp, vout, vdp, vqi, vdst, vfr⟩ => by
          obtain ⟨hc1B, ht1B_c, ht1B, ht2B, hsumB⟩ := hB_br ab hab
          obtain ⟨ma, ha, hma1, hfa⟩ := step_setConst (sc + 1) (scaleInt R (1 / ab.1))
            vm.mem vm.inp vm.out A B (by omega) hc1B
          have hmaq : ma qiSlot = Qi := (hfa qiSlot (by omega)).trans vqi
          obtain ⟨mb, hb, hmb2, hfb⟩ := step_binOp .mul (sc + 2) qiSlot (sc + 1) ma
            vm.inp vm.out A B (by omega) hqiA (by omega)
            (by simpa [VBinOp.eval, hmaq, hma1] using ht1B)
          obtain ⟨mc, hc, hmc3, hfc⟩ := step_setConst (sc + 3) (scaleInt R (-ab.2 / ab.1)) mb
            vm.inp vm.out A B (by omega) ht1B_c
          have hmcd : mc dpSlot = Dp :=
            ((hfc dpSlot (by omega)).trans (hfb dpSlot (by omega))).trans
              ((hfa dpSlot (by omega)).trans vdp)
          obtain ⟨md, hd, hmd4, hfd⟩ := step_binOp .mul (sc + 4) dpSlot (sc + 3) mc
            vm.inp vm.out A B (by omega) hdpA (by omega)
            (by simpa [VBinOp.eval, hmcd, hmc3] using ht2B)
          have hmd2 : md (sc + 2) = Qi * scaleInt R (1 / ab.1) := by
            rw [hfd (sc + 2) (by omega), hfc (sc + 2) (by omega), hmb2]
            simp [VBinOp.eval, hmaq, hma1]
          have hmd4' : md (sc + 4) = Dp * scaleInt R (-ab.2 / ab.1) := by
            simpa [VBinOp.eval, hmcd, hmc3] using hmd4
          obtain ⟨me, he, hme5, hfe⟩ := step_binOp .add (sc + 5) (sc + 2) (sc + 4) md
            vm.inp vm.out A B (by omega) (by omega) (by omega)
            (by simpa [VBinOp.eval, hmd2, hmd4'] using hsumB)
          have hme5' : me (sc + 5) = evalBr ab := by
            simpa [VBinOp.eval, hmd2, hmd4', evalBr] using hme5
          have hmed : me dst = (pre.map evalBr).foldl min initVal :=
            ((((hfe dst (by omega)).trans (hfd dst (by omega))).trans
              (hfc dst (by omega))).trans (hfb dst (by omega))).trans
              ((hfa dst (by omega)).trans vdst)
          obtain ⟨mf, hf, hmf6, hff⟩ := step_binOp .lt (sc + 6) (sc + 5) dst me
            vm.inp vm.out A B hscA (by omega) hdstA (size_zero_one_le hB1)
          have hmf6' : mf (sc + 6) =
              if evalBr ab < (pre.map evalBr).foldl min initVal then 1 else 0 := by
            simpa [VBinOp.eval, hme5', hmed] using hmf6
          have hfr_f : ∀ a, ¬ (sc + 1 ≤ a ∧ a ≤ sc + 6) → mf a = vm.mem a := fun a ha' =>
            (((((hff a (by omega)).trans (hfe a (by omega))).trans (hfd a (by omega))).trans
              (hfc a (by omega))).trans (hfb a (by omega))).trans (hfa a (by omega))
          have hmin_step : ∃ mg,
              IExec (iIfNz (sc + 6) (.copy dst (sc + 5)))
                ⟨mf, vm.inp, vm.out⟩ ⟨mg, vm.inp, vm.out⟩ 2 A B ∧
              mg dst = ((pre ++ [ab]).map evalBr).foldl min initVal ∧
              ∀ a, a ≠ dst → mg a = mf a := by
            rw [List.map_append, List.foldl_append, List.map_cons, List.map_nil,
              List.foldl_cons, List.foldl_nil]
            by_cases hlt : evalBr ab < (pre.map evalBr).foldl min initVal
            · obtain ⟨mg, hg, hmgd, hfg⟩ := step_copy dst (sc + 5) mf vm.inp vm.out A B
                hdstA (by omega)
              refine ⟨mg, iIfNz_true hscA (by dsimp only; rw [hmf6']; simp [hlt]) hg, ?_, hfg⟩
              rw [hmgd, hff (sc + 5) (by omega), hme5', min_eq_right hlt.le]
            · refine ⟨mf, iIfNz_false hscA (by dsimp only; rw [hmf6']; simp [hlt]), ?_, fun _ _ => rfl⟩
              rw [hff dst (by omega), hmed, min_eq_left (le_of_not_gt hlt)]
          obtain ⟨mg, hg, hmgd, hfg⟩ := hmin_step
          have hbr := IExec.seq ha <| IExec.seq hb <| IExec.seq hc <| IExec.seq hd <|
            IExec.seq he <| IExec.seq hf hg
          exact ⟨⟨mg, vm.inp, vm.out⟩, hbr.weaken (by omega) le_rfl le_rfl,
            vinp, vout,
            (hfg dpSlot hdst_dp.symm).trans ((hfr_f dpSlot (by omega)).trans vdp),
            (hfg qiSlot hdst_qi.symm).trans ((hfr_f qiSlot (by omega)).trans vqi),
            hmgd,
            fun a had hasc => (hfg a had).trans ((hfr_f a (by omega)).trans (vfr a had hasc))⟩)
    have hite := IExec.ite_true (f := .setConst dst 0) (by omega : sc ≤ A)
      (by dsimp only; rw [hm20']; simp [hpos]) (IExec.seq h3 (IExec.seq h4 hfold))
    have hex := (IExec.seq h1 (IExec.seq h2 hite)).weaken
      (by omega : 1 + (1 + (1 + (1 + ((branchPairs S).length * 8 + 1)) + 1)) ≤
        40 * ((branchPairs S).length + 2)) le_rfl le_rfl
    cases vm'
    dsimp only at hinp' hout' hvm'd hfr' hex
    rw [hinp', hout'] at hex
    refine ⟨_, hex, ?_, hfr'⟩
    simpa [invCurveMaxInt, branchPairs, hle, evalBr, initVal] using hvm'd

end UL.Proof_clm_d_finite_lp
