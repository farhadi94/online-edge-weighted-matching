import Mathlib
import UL.Stmt.clm_d_finite_lp
import UL.Proof.clm_d_finite_lp.Race4.TM2Core

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace UL.Proof_clm_d_finite_lp.Race4

open Computability Turing UL UL.ClmDFiniteLP

/-! ### Polynomial monotonicity -/

lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-! ### `ExecIn` helpers and basic stack gadgets -/

section Gadgets

variable {K : Type} [Fintype K] [DecidableEq K]

lemma ExecIn.nop (s : Stk K) : ExecIn .nop s s 1 := ⟨1, le_rfl, Exec.nop s⟩

lemma ExecIn.push (k : K) (a : Γ') (s : Stk K) :
    ExecIn (Cmd.push k a) s (upd s k (a :: s k)) 1 := ⟨1, le_rfl, Exec.push k a s⟩

lemma ExecIn.pop (k : K) (s : Stk K) :
    ExecIn (Cmd.pop k) s (upd s k (s k).tail) 1 := ⟨1, le_rfl, Exec.pop k s⟩

lemma ExecIn.caseTop_nil {k : K} {e : Cmd K} {f : Γ' → Cmd K} {s s' : Stk K} {m : ℕ}
    (hk : s k = []) (he : ExecIn e s s' m) :
    ExecIn (.caseTop k e f) s s' (1 + m) :=
  let ⟨t, ht, h⟩ := he
  ⟨1 + t, by omega, Exec.caseTop_nil hk h⟩

lemma ExecIn.caseTop_cons {k : K} {e : Cmd K} {f : Γ' → Cmd K} {a : Γ'} {rest : List Γ'}
    {s s' : Stk K} {m : ℕ} (hk : s k = a :: rest) (hf : ExecIn (f a) s s' m) :
    ExecIn (.caseTop k e f) s s' (1 + m) :=
  let ⟨t, ht, h⟩ := hf
  ⟨1 + t, by omega, Exec.caseTop_cons hk h⟩

lemma ExecIn.whileTop_false {k : K} {cond : Option Γ' → Bool} {body : Cmd K} {s : Stk K}
    (hcond : cond (s k).head? = false) :
    ExecIn (.whileTop k cond body) s s 1 :=
  ⟨1, le_rfl, Exec.whileTop_false hcond⟩

lemma ExecIn.whileTop_true {k : K} {cond : Option Γ' → Bool} {body : Cmd K}
    {s₁ s₂ s₃ : Stk K} {m₁ m₂ : ℕ} (hcond : cond (s₁ k).head? = true)
    (hb : ExecIn body s₁ s₂ m₁) (hr : ExecIn (.whileTop k cond body) s₂ s₃ m₂) :
    ExecIn (.whileTop k cond body) s₁ s₃ (1 + m₁ + m₂) :=
  let ⟨t₁, ht₁, h₁⟩ := hb
  let ⟨t₂, ht₂, h₂⟩ := hr
  ⟨1 + t₁ + t₂, by omega, Exec.whileTop_true hcond h₁ h₂⟩

lemma upd_idem (s : Stk K) (k : K) (l₁ l₂ : List Γ') :
    upd (upd s k l₁) k l₂ = upd s k l₂ := by
  funext j; by_cases hj : j = k <;> simp [hj]

lemma upd_comm (s : Stk K) {k₁ k₂ : K} (h : k₁ ≠ k₂) (l₁ l₂ : List Γ') :
    upd (upd s k₁ l₁) k₂ l₂ = upd (upd s k₂ l₂) k₁ l₁ := by
  funext j
  by_cases hj2 : j = k₂
  · subst hj2; simp [upd_ne _ h.symm]
  · by_cases hj1 : j = k₁
    · subst hj1; simp [upd_ne _ h]
    · simp [upd_ne _ hj1, upd_ne _ hj2]

lemma upd_eq_self (s : Stk K) (k : K) : upd s k (s k) = s := Function.update_eq_self k s

/-- Empty stack `k`. -/
def drain (k : K) : Cmd K := .whileTop k Option.isSome (Cmd.pop k)

lemma drain_exec (k : K) : ∀ (u : List Γ') (s : Stk K), s k = u →
    ExecIn (drain k) s (upd s k []) (2 * u.length + 1) := by
  intro u
  induction u with
  | nil =>
    intro s hs
    have h : ExecIn (drain k) s s 1 := ExecIn.whileTop_false (by simp [hs])
    exact h.eq_out (by rw [← hs, upd_eq_self])
  | cons a as ih =>
    intro s hs
    have hpop : ExecIn (Cmd.pop k) s (upd s k as) 1 := by
      simpa [hs] using ExecIn.pop k s
    have hrest := ih (upd s k as) (by simp)
    rw [upd_idem] at hrest
    exact (ExecIn.whileTop_true (by simp [hs]) hpop hrest).weaken (by simp; omega)

/-- Push `w` onto stack `k` so the new stack is `w ++ s k`. -/
def pushList (k : K) : List Γ' → Cmd K
  | [] => .nop
  | a :: as => (pushList k as).seq (Cmd.push k a)

lemma pushList_exec (k : K) : ∀ (w : List Γ') (s : Stk K),
    ExecIn (pushList k w) s (upd s k (w ++ s k)) (w.length + 1) := by
  intro w
  induction w with
  | nil =>
    intro s
    simpa [pushList, upd_eq_self] using ExecIn.nop s
  | cons a as ih =>
    intro s
    have h1 := ih s
    have h2 := ExecIn.push k a (upd s k (as ++ s k))
    simp only [upd_self, upd_idem] at h2
    exact (h1.seq h2).weaken (by simp)

/-- Reverse-move symbols from `src` to `dst` until `src` is empty or top satisfies `stop`. -/
def revMoveUntil (src dst : K) (stop : Γ' → Bool) : Cmd K :=
  .whileTop src (fun o => match o with | none => false | some a => !stop a)
    (.caseTop src .nop (fun a => (Cmd.pop src).seq (Cmd.push dst a)))

lemma revMoveUntil_exec {src dst : K} (hne : src ≠ dst) (stop : Γ' → Bool) :
    ∀ (u rest : List Γ') (s : Stk K),
      s src = u ++ rest →
      (∀ a ∈ u, stop a = false) →
      (match rest.head? with | none => True | some a => stop a = true) →
      ExecIn (revMoveUntil src dst stop) s
        (upd (upd s src rest) dst (u.reverse ++ s dst)) (4 * u.length + 1) := by
  intro u
  induction u with
  | nil =>
    intro rest s hs _ hrest
    have hcond : (match (s src).head? with | none => false | some a => !stop a) = false := by
      simp only [List.nil_append] at hs
      rw [hs]
      cases rest with
      | nil => rfl
      | cons a r => simp only [List.head?_cons] at hrest ⊢; simp [hrest]
    refine (ExecIn.whileTop_false hcond).eq_out ?_
    simp only [List.nil_append] at hs
    simp [← hs, upd_eq_self]
  | cons a as ih =>
    intro rest s hs hu hrest
    have ha : stop a = false := hu a (by simp)
    have hcond : (match (s src).head? with | none => false | some b => !stop b) = true := by
      simp [hs, ha]
    have hpop : ExecIn (Cmd.pop src) s (upd s src (as ++ rest)) 1 := by
      simpa [hs] using ExecIn.pop src s
    have hpush : ExecIn (Cmd.push dst a) (upd s src (as ++ rest))
        (upd (upd s src (as ++ rest)) dst (a :: s dst)) 1 := by
      simpa [upd_ne _ hne.symm] using ExecIn.push dst a (upd s src (as ++ rest))
    have hbody := ExecIn.caseTop_cons (e := .nop)
      (f := fun b => (Cmd.pop src).seq (Cmd.push dst b)) (by simpa using hs) (hpop.seq hpush)
    have htl := ih rest (upd (upd s src (as ++ rest)) dst (a :: s dst))
      (by simp [upd_ne _ hne]) (fun b hb => hu b (by simp [hb])) hrest
    refine (ExecIn.whileTop_true hcond hbody htl).eq_out ?_ |>.weaken (by simp; omega)
    funext j
    by_cases hj1 : j = dst
    · subst hj1; simp [List.reverse_cons, List.append_assoc]
    · by_cases hj2 : j = src
      · subst hj2; simp [upd_ne _ hne]
      · simp [upd_ne _ hj1, upd_ne _ hj2]

/-- Reverse-move all of `src` onto `dst`. -/
def revMove (src dst : K) : Cmd K := revMoveUntil src dst (fun _ => false)

lemma revMove_exec {src dst : K} (hne : src ≠ dst) (s : Stk K) :
    ExecIn (revMove src dst) s
      (upd (upd s src []) dst ((s src).reverse ++ s dst)) (4 * (s src).length + 1) :=
  revMoveUntil_exec hne (fun _ => false) (s src) [] s (by simp) (fun _ _ => rfl) trivial

/-- Reverse-move all of `src` onto BOTH `dst1` and `dst2`. -/
def revCopy (src dst1 dst2 : K) : Cmd K :=
  .whileTop src Option.isSome
    (.caseTop src .nop (fun a => ((Cmd.pop src).seq (Cmd.push dst1 a)).seq (Cmd.push dst2 a)))

lemma revCopy_exec {src dst1 dst2 : K} (h01 : src ≠ dst1) (h02 : src ≠ dst2) (h12 : dst1 ≠ dst2) :
    ∀ (u : List Γ') (s : Stk K), s src = u →
      ExecIn (revCopy src dst1 dst2) s
        (upd (upd (upd s src []) dst1 (u.reverse ++ s dst1)) dst2 (u.reverse ++ s dst2))
        (5 * u.length + 1) := by
  intro u
  induction u with
  | nil =>
    intro s hs
    refine (ExecIn.whileTop_false (by simp [hs])).eq_out ?_
    simp only [List.reverse_nil, List.nil_append]
    rw [← hs, upd_eq_self, upd_eq_self, upd_eq_self]
  | cons a as ih =>
    intro s hs
    have hp : ExecIn (Cmd.pop src) s (upd s src as) 1 := by simpa [hs] using ExecIn.pop src s
    have h1 : ExecIn (Cmd.push dst1 a) (upd s src as) (upd (upd s src as) dst1 (a :: s dst1)) 1 := by
      simpa [upd_ne _ h01.symm] using ExecIn.push dst1 a (upd s src as)
    have h2 : ExecIn (Cmd.push dst2 a) (upd (upd s src as) dst1 (a :: s dst1))
        (upd (upd (upd s src as) dst1 (a :: s dst1)) dst2 (a :: s dst2)) 1 := by
      simpa [upd_ne _ h12.symm, upd_ne _ h02.symm] using
        ExecIn.push dst2 a (upd (upd s src as) dst1 (a :: s dst1))
    have hbody := ExecIn.caseTop_cons (e := .nop)
      (f := fun b => ((Cmd.pop src).seq (Cmd.push dst1 b)).seq (Cmd.push dst2 b)) hs ((hp.seq h1).seq h2)
    have htl := ih (upd (upd (upd s src as) dst1 (a :: s dst1)) dst2 (a :: s dst2))
      (by simp [upd_ne _ h02, upd_ne _ h01])
    refine (ExecIn.whileTop_true (by simp [hs]) hbody htl).eq_out ?_ |>.weaken (by simp; omega)
    funext j
    by_cases hj2 : j = dst2
    · subst hj2; simp [List.reverse_cons, List.append_assoc]
    · by_cases hj1 : j = dst1
      · subst hj1; simp [upd_ne _ h12, List.reverse_cons, List.append_assoc]
      · by_cases hj0 : j = src
        · subst hj0; simp [upd_ne _ h02, upd_ne _ h01]
        · simp [upd_ne _ hj2, upd_ne _ hj1, upd_ne _ hj0]

/-- Move `src` onto the front of `dst` (preserving order), using empty `tmp`. -/
def moveStk (src dst tmp : K) : Cmd K :=
  (revMove src tmp).seq (revMove tmp dst)

lemma moveStk_exec {src dst tmp : K} (h01 : src ≠ dst) (h02 : src ≠ tmp) (h12 : dst ≠ tmp)
    (s : Stk K) (htmp : s tmp = []) :
    ExecIn (moveStk src dst tmp) s
      (upd (upd s src []) dst (s src ++ s dst)) (8 * (s src).length + 2) := by
  have h1 := revMove_exec h02 s
  have h2 := revMove_exec h12.symm (upd (upd s src []) tmp ((s src).reverse ++ s tmp))
  refine (h1.seq h2).eq_out ?_ |>.weaken ?_
  · funext j
    by_cases hj1 : j = dst
    · subst hj1; simp [htmp, upd_ne _ h12, upd_ne _ h01.symm]
    · by_cases hj2 : j = tmp
      · subst hj2; simp [htmp, upd_ne _ h12.symm, upd_ne _ h02.symm]
      · by_cases hj0 : j = src
        · subst hj0; simp [upd_ne _ h01, upd_ne _ h02]
        · simp [upd_ne _ hj1, upd_ne _ hj2, upd_ne _ hj0]
  · simp [htmp]; omega

/-- Copy `src` onto the front of `dst` (preserving `src`), using empty `tmp`. -/
def copyStk (src dst tmp : K) : Cmd K :=
  (revMove src tmp).seq (revCopy tmp src dst)

lemma copyStk_exec {src dst tmp : K} (h01 : src ≠ dst) (h02 : src ≠ tmp) (h12 : dst ≠ tmp)
    (s : Stk K) (htmp : s tmp = []) :
    ExecIn (copyStk src dst tmp) s
      (upd s dst (s src ++ s dst)) (9 * (s src).length + 2) := by
  have h1 := revMove_exec h02 s
  have h2 := revCopy_exec h02.symm h12.symm h01 (s src).reverse
    (upd (upd s src []) tmp ((s src).reverse ++ s tmp)) (by simp [htmp])
  refine (h1.seq h2).eq_out ?_ |>.weaken ?_
  · funext j
    by_cases hj1 : j = dst
    · subst hj1; simp [upd_ne _ h12, upd_ne _ h01.symm]
    · by_cases hj0 : j = src
      · subst hj0; simp [upd_ne _ h01, upd_ne _ h02]
      · by_cases hj2 : j = tmp
        · subst hj2; simp [htmp, upd_ne _ h12.symm, upd_ne _ h02.symm]
        · simp [upd_ne _ hj1, upd_ne _ hj0, upd_ne _ hj2]
  · simp; omega

/-- Wrap stack `k` in `.bra :: s k ++ [.ket]` using empty `tmp`. -/
def wrapBraKet (k tmp : K) : Cmd K :=
  (((revMove k tmp).seq (Cmd.push k .ket)).seq (revMove tmp k)).seq (Cmd.push k .bra)

lemma wrapBraKet_exec {k tmp : K} (hne : k ≠ tmp) (s : Stk K) (htmp : s tmp = []) :
    ExecIn (wrapBraKet k tmp) s
      (upd s k (.bra :: s k ++ [.ket])) (8 * (s k).length + 4) := by
  have h1 := revMove_exec hne s
  let s1 := upd (upd s k []) tmp ((s k).reverse ++ s tmp)
  have h2 := ExecIn.push k .ket s1
  let s2 := upd s1 k (.ket :: s1 k)
  have h3 := revMove_exec hne.symm s2
  let s3 := upd (upd s2 tmp []) k ((s2 tmp).reverse ++ s2 k)
  have h4 := ExecIn.push k .bra s3
  refine (((h1.seq h2).seq h3).seq h4).eq_out ?_ |>.weaken ?_
  · funext j
    by_cases hjk : j = k
    · subst hjk; simp [s1, s2, s3, htmp, upd_ne _ hne, upd_ne _ hne.symm]
    · by_cases hjt : j = tmp
      · subst hjt; simp [s1, s2, s3, htmp, upd_ne _ hne.symm]
      · simp [s1, s2, s3, upd_ne _ hjk, upd_ne _ hjt]
  · simp [s1, s2, htmp, upd_ne _ hne.symm]; omega

/-- Unwrap `.bra :: u ++ [.ket]` on stack `k` to `u`, using empty `tmp`. -/
def unwrapBraKet (k tmp : K) : Cmd K :=
  (((Cmd.pop k).seq (revMove k tmp)).seq (Cmd.pop tmp)).seq (revMove tmp k)

lemma unwrapBraKet_exec {k tmp : K} (hne : k ≠ tmp) (s : Stk K) (u : List Γ')
    (hk : s k = .bra :: u ++ [.ket]) (htmp : s tmp = []) :
    ExecIn (unwrapBraKet k tmp) s (upd s k u) (8 * u.length + 10) := by
  have h1 : ExecIn (Cmd.pop k) s (upd s k (u ++ [.ket])) 1 := by
    simpa [hk] using ExecIn.pop k s
  let s1 := upd s k (u ++ [.ket])
  have h2 := revMove_exec hne s1
  let s2 := upd (upd s1 k []) tmp ((s1 k).reverse ++ s1 tmp)
  have hs2t : s2 tmp = .ket :: u.reverse := by
    simp [s1, s2, htmp, upd_ne _ hne.symm]
  have h3 : ExecIn (Cmd.pop tmp) s2 (upd s2 tmp u.reverse) 1 := by
    simpa [hs2t] using ExecIn.pop tmp s2
  let s3 := upd s2 tmp u.reverse
  have h4 := revMove_exec hne.symm s3
  refine (((h1.seq h2).seq h3).seq h4).eq_out ?_ |>.weaken ?_
  · funext j
    by_cases hjk : j = k
    · subst hjk; simp [s1, s2, s3, upd_ne _ hne]
    · by_cases hjt : j = tmp
      · subst hjt; simp [s1, s2, s3, htmp, upd_ne _ hne.symm]
      · simp [s1, s2, s3, upd_ne _ hjk, upd_ne _ hjt]
  · simp [s1, s3]; omega

/-- Balanced bracket strings over `Γ'`. -/
inductive Balanced : List Γ' → Prop where
  | nil : Balanced []
  | sym {a : Γ'} (h1 : a ≠ .bra) (h2 : a ≠ .ket) {u : List Γ'} (hu : Balanced u) :
      Balanced (a :: u)
  | wrap {u v : List Γ'} (hu : Balanced u) (hv : Balanced v) :
      Balanced (.bra :: u ++ .ket :: v)

lemma Balanced.append {u v : List Γ'} (hu : Balanced u) (hv : Balanced v) :
    Balanced (u ++ v) := by
  induction hu with
  | nil => simpa using hv
  | sym h1 h2 _ ih => exact Balanced.sym h1 h2 ih
  | wrap hu' _ _ ihv =>
    simpa [List.append_assoc] using Balanced.wrap hu' ihv

lemma Balanced.of_no_braket {u : List Γ'} (h : ∀ a ∈ u, a ≠ .bra ∧ a ≠ .ket) : Balanced u := by
  induction u with
  | nil => exact .nil
  | cons a as ih =>
    have ha := h a (by simp)
    exact .sym ha.1 ha.2 (ih fun b hb => h b (by simp [hb]))

lemma Balanced.flatMap {α : Type*} (f : α → List Γ') (xs : List α)
    (h : ∀ x ∈ xs, Balanced (f x)) : Balanced (xs.flatMap f) := by
  induction xs with
  | nil => exact .nil
  | cons a as ih =>
    exact (h a (by simp)).append (ih fun x hx => h x (by simp [hx]))

/-- A single self-delimiting bracketed atom `.bra :: u ++ [.ket]` with `Balanced u`. -/
def IsAtom (w : List Γ') : Prop := ∃ u, Balanced u ∧ w = .bra :: u ++ [.ket]

lemma IsAtom.balanced {w : List Γ'} (hw : IsAtom w) : Balanced w := by
  rcases hw with ⟨u, hu, rfl⟩
  exact Balanced.wrap hu Balanced.nil

lemma IsAtom.head_bra {w : List Γ'} (hw : IsAtom w) : ∃ r, w = .bra :: r := by
  rcases hw with ⟨u, _, rfl⟩
  exact ⟨u ++ [.ket], rfl⟩

lemma IsAtom.length_ge_two {w : List Γ'} (hw : IsAtom w) : 2 ≤ w.length := by
  rcases hw with ⟨u, _, rfl⟩
  simp

def splitAtomLoop (src tmp depth : K) : Cmd K :=
  .whileTop depth Option.isSome
    (.caseTop src .nop fun a =>
      match a with
      | .bra => ((Cmd.pop src).seq (Cmd.push tmp .bra)).seq (Cmd.push depth .blank)
      | .ket => ((Cmd.pop src).seq (Cmd.push tmp .ket)).seq (Cmd.pop depth)
      | b => (Cmd.pop src).seq (Cmd.push tmp b))

private lemma splitAtomLoop_prefix {src tmp depth : K}
    (h01 : src ≠ tmp) (h02 : src ≠ depth) (h12 : tmp ≠ depth)
    {u : List Γ'} (hu : Balanced u) :
    ∀ (rest d : List Γ') (s sEnd : Stk K) (m' : ℕ),
      s src = u ++ rest →
      s depth = .blank :: d →
      ExecIn (splitAtomLoop src tmp depth)
        (upd (upd s src rest) tmp (u.reverse ++ s tmp)) sEnd m' →
      ExecIn (splitAtomLoop src tmp depth) s sEnd (5 * u.length + m') := by
  induction hu with
  | nil =>
    intro rest d s sEnd m' hs _ hcont
    simp only [List.nil_append] at hs
    have heq : upd (upd s src rest) tmp (([] : List Γ').reverse ++ s tmp) = s := by
      simp [← hs, upd_eq_self]
    rw [heq] at hcont
    simpa using hcont
  | @sym a h1 h2 u _ ih =>
    intro rest d s sEnd m' hs hd hcont
    have hstep_body : ExecIn
        (.caseTop src .nop fun x =>
          match x with
          | .bra => ((Cmd.pop src).seq (Cmd.push tmp .bra)).seq (Cmd.push depth .blank)
          | .ket => ((Cmd.pop src).seq (Cmd.push tmp .ket)).seq (Cmd.pop depth)
          | b => (Cmd.pop src).seq (Cmd.push tmp b))
        s (upd (upd s src (u ++ rest)) tmp (a :: s tmp)) (1 + 2) := by
      refine ExecIn.caseTop_cons (m := 2) (by simpa using hs) ?_
      have hp : ExecIn (Cmd.pop src) s (upd s src (u ++ rest)) 1 := by
        simpa [hs] using ExecIn.pop src s
      have hpu : ExecIn (Cmd.push tmp a) (upd s src (u ++ rest))
          (upd (upd s src (u ++ rest)) tmp (a :: s tmp)) 1 := by
        simpa [upd_ne _ h01.symm] using ExecIn.push tmp a (upd s src (u ++ rest))
      cases a <;> simp at h1 h2 ⊢ <;> exact hp.seq hpu
    let s1 := upd (upd s src (u ++ rest)) tmp (a :: s tmp)
    have hcont' : ExecIn (splitAtomLoop src tmp depth)
        (upd (upd s1 src rest) tmp (u.reverse ++ s1 tmp)) sEnd m' := by
      have heq : upd (upd s1 src rest) tmp (u.reverse ++ s1 tmp) =
          upd (upd s src rest) tmp ((a :: u).reverse ++ s tmp) := by
        funext j
        by_cases hj1 : j = tmp
        · subst hj1; simp [s1, List.reverse_cons, List.append_assoc]
        · by_cases hj0 : j = src
          · subst hj0; simp [s1, upd_ne _ h01]
          · simp [s1, upd_ne _ hj1, upd_ne _ hj0]
      rwa [heq]
    have htail := ih rest d s1 sEnd m' (by simp [s1, upd_ne _ h01])
      (by simp [s1, upd_ne _ h12.symm, upd_ne _ h02.symm, hd]) hcont'
    exact (ExecIn.whileTop_true (by simp [hd]) hstep_body htail).weaken (by simp; omega)
  | @wrap u v _ _ ihu ihv =>
    intro rest d s sEnd m' hs hd hcont
    -- Step 1: consume `.bra`
    let s1 := upd (upd (upd s src (u ++ .ket :: (v ++ rest))) tmp (.bra :: s tmp))
      depth (.blank :: .blank :: d)
    have hb1 : ExecIn
        (.caseTop src .nop fun x =>
          match x with
          | .bra => ((Cmd.pop src).seq (Cmd.push tmp .bra)).seq (Cmd.push depth .blank)
          | .ket => ((Cmd.pop src).seq (Cmd.push tmp .ket)).seq (Cmd.pop depth)
          | b => (Cmd.pop src).seq (Cmd.push tmp b)) s s1 (1 + 3) := by
      have hs' : s src = .bra :: (u ++ .ket :: (v ++ rest)) := by simpa [List.append_assoc] using hs
      refine ExecIn.caseTop_cons (m := 3) hs' ?_
      have hp : ExecIn (Cmd.pop src) s (upd s src (u ++ .ket :: (v ++ rest))) 1 := by
        simpa [hs'] using ExecIn.pop src s
      have hpu1 : ExecIn (Cmd.push tmp .bra) (upd s src (u ++ .ket :: (v ++ rest)))
          (upd (upd s src (u ++ .ket :: (v ++ rest))) tmp (.bra :: s tmp)) 1 := by
        simpa [upd_ne _ h01.symm] using
          ExecIn.push tmp .bra (upd s src (u ++ .ket :: (v ++ rest)))
      have hpu2 : ExecIn (Cmd.push depth .blank)
          (upd (upd s src (u ++ .ket :: (v ++ rest))) tmp (.bra :: s tmp)) s1 1 := by
        simpa [s1, upd_ne _ h12.symm, upd_ne _ h02.symm, hd] using
          ExecIn.push depth .blank (upd (upd s src (u ++ .ket :: (v ++ rest))) tmp (.bra :: s tmp))
      exact ((hp.seq hpu1).seq hpu2)
    -- State after `u`
    let s2 := upd (upd s1 src (.ket :: (v ++ rest))) tmp (u.reverse ++ s1 tmp)
    -- Step 3: consume `.ket`
    let s3 := upd (upd (upd s2 src (v ++ rest)) tmp (.ket :: s2 tmp)) depth (.blank :: d)
    have hb3 : ExecIn
        (.caseTop src .nop fun x =>
          match x with
          | .bra => ((Cmd.pop src).seq (Cmd.push tmp .bra)).seq (Cmd.push depth .blank)
          | .ket => ((Cmd.pop src).seq (Cmd.push tmp .ket)).seq (Cmd.pop depth)
          | b => (Cmd.pop src).seq (Cmd.push tmp b)) s2 s3 (1 + 3) := by
      have hs2 : s2 src = .ket :: (v ++ rest) := by simp [s2, upd_ne _ h01]
      have hd2 : s2 depth = .blank :: .blank :: d := by
        simp [s2, s1, upd_ne _ h12.symm, upd_ne _ h02.symm]
      refine ExecIn.caseTop_cons (m := 3) hs2 ?_
      have hp : ExecIn (Cmd.pop src) s2 (upd s2 src (v ++ rest)) 1 := by
        simpa [hs2] using ExecIn.pop src s2
      have hpu1 : ExecIn (Cmd.push tmp .ket) (upd s2 src (v ++ rest))
          (upd (upd s2 src (v ++ rest)) tmp (.ket :: s2 tmp)) 1 := by
        simpa [upd_ne _ h01.symm] using ExecIn.push tmp .ket (upd s2 src (v ++ rest))
      have hpu2 : ExecIn (Cmd.pop depth)
          (upd (upd s2 src (v ++ rest)) tmp (.ket :: s2 tmp)) s3 1 := by
        simpa [s3, upd_ne _ h12.symm, upd_ne _ h02.symm, hd2] using
          ExecIn.pop depth (upd (upd s2 src (v ++ rest)) tmp (.ket :: s2 tmp))
      exact ((hp.seq hpu1).seq hpu2)
    -- Step 4: `v`
    have hcont' : ExecIn (splitAtomLoop src tmp depth)
        (upd (upd s3 src rest) tmp (v.reverse ++ s3 tmp)) sEnd m' := by
      have heq : upd (upd s3 src rest) tmp (v.reverse ++ s3 tmp) =
          upd (upd s src rest) tmp ((Γ'.bra :: u ++ Γ'.ket :: v).reverse ++ s tmp) := by
        funext j
        by_cases hj1 : j = tmp
        · subst hj1; simp [s1, s2, s3, upd_ne _ h12, List.reverse_append, List.reverse_cons,
            List.append_assoc]
        · by_cases hj0 : j = src
          · subst hj0; simp [s1, s2, s3, upd_ne _ h01, upd_ne _ h02]
          · by_cases hj2 : j = depth
            · subst hj2; simp [s1, s2, s3, upd_ne _ h12.symm, upd_ne _ h02.symm, hd]
            · simp [s1, s2, s3, upd_ne _ hj0, upd_ne _ hj1, upd_ne _ hj2]
      rwa [heq]
    have hv_run := ihv rest d s3 sEnd m'
      (by simp [s3, upd_ne _ h02, upd_ne _ h01]) (by simp [s3]) hcont'
    have hd2' : (s2 depth).head?.isSome = true := by
      simp [s2, s1, upd_ne _ h12.symm, upd_ne _ h02.symm]
    have hket_run := ExecIn.whileTop_true hd2' hb3 hv_run
    have hu_run := ihu (.ket :: (v ++ rest)) (.blank :: d) s1 sEnd _
      (by simp [s1, upd_ne _ h02, upd_ne _ h01]) (by simp [s1]) hket_run
    have hbra_run := ExecIn.whileTop_true (by simp [hd]) hb1 hu_run
    exact hbra_run.weaken (by simp; omega)

/-- Split the leading atom `w` off `src = w ++ rest` and prepend `w` to `dst`,
using empty `depth` and `tmp`. -/
def splitAtom (src dst depth tmp : K) : Cmd K :=
  ((((Cmd.pop src).seq (Cmd.push tmp .bra)).seq (Cmd.push depth .blank)).seq
    (splitAtomLoop src tmp depth)).seq (revMove tmp dst)

lemma splitAtom_exec {src dst depth tmp : K}
    (h01 : src ≠ dst) (h02 : src ≠ depth) (h03 : src ≠ tmp)
    (h12 : dst ≠ depth) (h13 : dst ≠ tmp) (h23 : depth ≠ tmp)
    (s : Stk K) {w rest : List Γ'} (hw : IsAtom w)
    (hsrc : s src = w ++ rest) (hdep : s depth = []) (htmp : s tmp = []) :
    ExecIn (splitAtom src dst depth tmp) s
      (upd (upd s src rest) dst (w ++ s dst)) (9 * w.length + 10) := by
  rcases hw with ⟨u, hu, rfl⟩
  have hsrc' : s src = .bra :: (u ++ .ket :: rest) := by simpa [List.append_assoc] using hsrc
  let s1 := upd (upd (upd s src (u ++ .ket :: rest)) tmp [.bra]) depth [.blank]
  have hp : ExecIn (Cmd.pop src) s (upd s src (u ++ .ket :: rest)) 1 := by
    simpa [hsrc'] using ExecIn.pop src s
  have hpu1 : ExecIn (Cmd.push tmp .bra) (upd s src (u ++ .ket :: rest))
      (upd (upd s src (u ++ .ket :: rest)) tmp [.bra]) 1 := by
    simpa [upd_ne _ h03.symm, htmp] using ExecIn.push tmp .bra (upd s src (u ++ .ket :: rest))
  have hpu2 : ExecIn (Cmd.push depth .blank)
      (upd (upd s src (u ++ .ket :: rest)) tmp [.bra]) s1 1 := by
    simpa [s1, upd_ne _ h23, upd_ne _ h02.symm, hdep] using
      ExecIn.push depth .blank (upd (upd s src (u ++ .ket :: rest)) tmp [.bra])
  let s2 := upd (upd s1 src (.ket :: rest)) tmp (u.reverse ++ s1 tmp)
  let s3 := upd (upd (upd s2 src rest) tmp (.ket :: s2 tmp)) depth []
  have hket_body : ExecIn
      (.caseTop src .nop fun x =>
        match x with
        | .bra => ((Cmd.pop src).seq (Cmd.push tmp .bra)).seq (Cmd.push depth .blank)
        | .ket => ((Cmd.pop src).seq (Cmd.push tmp .ket)).seq (Cmd.pop depth)
        | b => (Cmd.pop src).seq (Cmd.push tmp b)) s2 s3 (1 + 3) := by
    have hs2 : s2 src = .ket :: rest := by simp [s2, upd_ne _ h03]
    have hd2 : s2 depth = [.blank] := by simp [s2, s1, upd_ne _ h23, upd_ne _ h02.symm]
    refine ExecIn.caseTop_cons (m := 3) hs2 ?_
    have ha : ExecIn (Cmd.pop src) s2 (upd s2 src rest) 1 := by simpa [hs2] using ExecIn.pop src s2
    have hb : ExecIn (Cmd.push tmp .ket) (upd s2 src rest)
        (upd (upd s2 src rest) tmp (.ket :: s2 tmp)) 1 := by
      simpa [upd_ne _ h03.symm] using ExecIn.push tmp .ket (upd s2 src rest)
    have hc : ExecIn (Cmd.pop depth) (upd (upd s2 src rest) tmp (.ket :: s2 tmp)) s3 1 := by
      simpa [s3, upd_ne _ h23, upd_ne _ h02.symm, hd2] using
        ExecIn.pop depth (upd (upd s2 src rest) tmp (.ket :: s2 tmp))
    exact (ha.seq hb).seq hc
  have hdone : ExecIn (splitAtomLoop src tmp depth) s3 s3 1 :=
    ExecIn.whileTop_false (by simp [s3])
  have hd2' : (s2 depth).head?.isSome = true := by
    simp [s2, s1, upd_ne _ h23, upd_ne _ h02.symm]
  have hket := ExecIn.whileTop_true hd2' hket_body hdone
  have hloop := splitAtomLoop_prefix h03 h02 h23.symm hu (.ket :: rest) [] s1 s3 _
    (by simp [s1, upd_ne _ h02, upd_ne _ h03]) (by simp [s1]) hket
  have hmv := revMove_exec h13.symm s3
  refine ((((hp.seq hpu1).seq hpu2).seq hloop).seq hmv).eq_out ?_ |>.weaken ?_
  · funext j
    by_cases hj1 : j = dst
    · subst hj1
      simp [s1, s2, s3, upd_ne _ h12, upd_ne _ h13, upd_ne _ h01.symm, upd_ne _ h23.symm,
        List.append_assoc]
    · by_cases hj0 : j = src
      · subst hj0; simp [s1, s2, s3, upd_ne _ h01, upd_ne _ h02, upd_ne _ h03]
      · by_cases hj2 : j = depth
        · subst hj2; simp [s1, s2, s3, hdep, upd_ne _ h12.symm, upd_ne _ h23, upd_ne _ h02.symm]
        · by_cases hj3 : j = tmp
          · subst hj3; simp [s1, s2, s3, htmp, upd_ne _ h13.symm, upd_ne _ h03.symm]
          · simp [s1, s2, s3, upd_ne _ hj0, upd_ne _ hj1, upd_ne _ hj2, upd_ne _ hj3]
  · simp [s1, s2, s3, upd_ne _ h23.symm]; omega

/-- Test equality of `k1` and `k2`, draining both and placing `[.bit (decide (u = v))]` on `out`
(assuming `s out = []`). -/
def eqStkLoop (k1 k2 out : K) : Cmd K :=
  .whileTop k1 Option.isSome
    (.caseTop k1 .nop fun a =>
      .caseTop k2
        ((Cmd.push out (.bit false)).seq (drain k1))
        (fun b => if a = b then (Cmd.pop k1).seq (Cmd.pop k2)
                  else (Cmd.push out (.bit false)).seq (drain k1)))

def eqStk (k1 k2 out : K) : Cmd K :=
  (eqStkLoop k1 k2 out).seq
    (.caseTop out
      (.caseTop k2
        (Cmd.push out (.bit true))
        (fun _ => (drain k2).seq (Cmd.push out (.bit false))))
      (fun _ => drain k2))

private lemma eqStkLoop_exec {k1 k2 out : K} (h12 : k1 ≠ k2) (h13 : k1 ≠ out) (h23 : k2 ≠ out) :
    ∀ (u v : List Γ') (s : Stk K), s k1 = u → s k2 = v → s out = [] →
      ∃ v', v'.length ≤ v.length ∧
        ExecIn (eqStkLoop k1 k2 out) s
          (upd (upd (upd s k1 []) k2 v') out
            (if u.isPrefixOf v then [] else [.bit false]))
          (8 * u.length + 1) ∧
        (u = v → v' = []) ∧
        (u.isPrefixOf v = true → u ≠ v → v' ≠ []) := by
  intro u
  induction u with
  | nil =>
    intro v s hu hv ho
    refine ⟨v, le_rfl, ?_, fun h => h.symm, fun _ hne => hne.symm⟩
    refine (ExecIn.whileTop_false (by simp [hu])).eq_out ?_
    have hpn : ([] : List Γ').isPrefixOf v = true := by cases v <;> rfl
    rw [hpn, if_pos rfl]
    funext j
    by_cases hj3 : j = out
    · subst hj3; simp [ho]
    · by_cases hj2 : j = k2
      · subst hj2; simp [upd_ne _ h23, hv]
      · by_cases hj1 : j = k1
        · subst hj1; simp [upd_ne _ h13, upd_ne _ h12, hu]
        · simp [upd_ne _ hj1, upd_ne _ hj2, upd_ne _ hj3]
  | cons a as ih =>
    intro v s hu hv ho
    let fOuter : Γ' → Cmd K := fun x =>
      .caseTop k2
        ((Cmd.push out (.bit false)).seq (drain k1))
        (fun y => if x = y then (Cmd.pop k1).seq (Cmd.pop k2)
                  else (Cmd.push out (.bit false)).seq (drain k1))
    cases v with
    | nil =>
      refine ⟨[], le_rfl, ?_, by simp, by simp⟩
      have hpu : ExecIn (Cmd.push out (.bit false)) s (upd s out [.bit false]) 1 := by
        simpa [ho] using ExecIn.push out (.bit false) s
      have hdr := drain_exec k1 (a :: as) (upd s out [.bit false]) (by simp [upd_ne _ h13, hu])
      have hbody := ExecIn.caseTop_cons (k := k1) (e := .nop) (f := fOuter) hu
        (ExecIn.caseTop_nil (k := k2) hv (hpu.seq hdr))
      have hdone : ExecIn (eqStkLoop k1 k2 out)
          (upd (upd s out [.bit false]) k1 []) (upd (upd s out [.bit false]) k1 []) 1 :=
        ExecIn.whileTop_false (by simp)
      refine (ExecIn.whileTop_true (by simp [hu]) hbody hdone).eq_out ?_ |>.weaken (by simp; omega)
      funext j
      by_cases hj3 : j = out
      · subst hj3; simp [upd_ne _ h13.symm]
      · by_cases hj2 : j = k2
        · subst hj2; simp [upd_ne _ h12.symm, upd_ne _ h23, hv]
        · by_cases hj1 : j = k1
          · subst hj1; simp [upd_ne _ h12, upd_ne _ h13]
          · simp [upd_ne _ hj1, upd_ne _ hj2, upd_ne _ hj3]
    | cons b bs =>
      by_cases hab : a = b
      · subst hab
        have hp1 : ExecIn (Cmd.pop k1) s (upd s k1 as) 1 := by simpa [hu] using ExecIn.pop k1 s
        have hp2 : ExecIn (Cmd.pop k2) (upd s k1 as) (upd (upd s k1 as) k2 bs) 1 := by
          simpa [upd_ne _ h12.symm, hv] using ExecIn.pop k2 (upd s k1 as)
        have hbody := ExecIn.caseTop_cons (k := k1) (e := .nop) (f := fOuter) hu
          (ExecIn.caseTop_cons (k := k2) hv (by simpa using hp1.seq hp2))
        obtain ⟨v', hv'len, htl, heq', hpre'⟩ := ih bs (upd (upd s k1 as) k2 bs)
          (by simp [upd_ne _ h12]) (by simp) (by simp [upd_ne _ h23.symm, upd_ne _ h13.symm, ho])
        refine ⟨v', by simp; omega, ?_, fun h => heq' (List.cons.inj h).2,
          fun hp hne => hpre' (by simpa [List.isPrefixOf] using hp) (fun h => hne (by rw [h]))⟩
        refine (ExecIn.whileTop_true (by simp [hu]) hbody htl).eq_out ?_ |>.weaken (by simp; omega)
        funext j
        by_cases hj3 : j = out
        · subst hj3; simp [List.isPrefixOf]
        · by_cases hj2 : j = k2
          · subst hj2; simp [upd_ne _ h23]
          · by_cases hj1 : j = k1
            · subst hj1; simp [upd_ne _ h13, upd_ne _ h12]
            · simp [upd_ne _ hj1, upd_ne _ hj2, upd_ne _ hj3]
      · refine ⟨b :: bs, le_rfl, ?_, fun h => absurd (List.cons.inj h).1 hab,
          fun hp _ => by simp [List.isPrefixOf, hab] at hp⟩
        have hpu : ExecIn (Cmd.push out (.bit false)) s (upd s out [.bit false]) 1 := by
          simpa [ho] using ExecIn.push out (.bit false) s
        have hdr := drain_exec k1 (a :: as) (upd s out [.bit false]) (by simp [upd_ne _ h13, hu])
        have hbody := ExecIn.caseTop_cons (k := k1) (e := .nop) (f := fOuter) hu
          (ExecIn.caseTop_cons (k := k2) hv (by simpa [hab] using hpu.seq hdr))
        have hdone : ExecIn (eqStkLoop k1 k2 out)
            (upd (upd s out [.bit false]) k1 []) (upd (upd s out [.bit false]) k1 []) 1 :=
          ExecIn.whileTop_false (by simp)
        refine (ExecIn.whileTop_true (by simp [hu]) hbody hdone).eq_out ?_ |>.weaken (by simp; omega)
        funext j
        by_cases hj3 : j = out
        · subst hj3; simp [upd_ne _ h13.symm, List.isPrefixOf, hab]
        · by_cases hj2 : j = k2
          · subst hj2; simp [upd_ne _ h12.symm, upd_ne _ h23, hv]
          · by_cases hj1 : j = k1
            · subst hj1; simp [upd_ne _ h12, upd_ne _ h13]
            · simp [upd_ne _ hj1, upd_ne _ hj2, upd_ne _ hj3]

lemma eqStk_exec {k1 k2 out : K} (h12 : k1 ≠ k2) (h13 : k1 ≠ out) (h23 : k2 ≠ out)
    (s : Stk K) (ho : s out = []) :
    ExecIn (eqStk k1 k2 out) s
      (upd (upd (upd s k1 []) k2 []) out [.bit (decide (s k1 = s k2))])
      (8 * (s k1).length + 2 * (s k2).length + 10) := by
  obtain ⟨v', hv'len, hloop, heq', hpre'⟩ := eqStkLoop_exec h12 h13 h23 (s k1) (s k2) s rfl rfl ho
  let postCmd : Cmd K :=
    .caseTop out
      (.caseTop k2 (Cmd.push out (.bit true)) (fun _ => (drain k2).seq (Cmd.push out (.bit false))))
      (fun _ => drain k2)
  by_cases huv : s k1 = s k2
  · have hv' : v' = [] := heq' huv
    subst hv'
    have hpref : (s k1).isPrefixOf (s k2) = true := by
      rw [huv, List.isPrefixOf_iff_prefix]
    simp only [hpref, ↓reduceIte] at hloop
    let s1 := upd (upd (upd s k1 []) k2 []) out []
    have hpost : ExecIn postCmd s1 (upd s1 out [.bit true]) (1 + (1 + 1)) :=
      ExecIn.caseTop_nil (k := out) (s := s1) (by simp [s1])
        (ExecIn.caseTop_nil (k := k2) (s := s1) (by simp [s1, upd_ne _ h23])
          (by simpa [s1] using ExecIn.push out (.bit true) s1))
    refine (hloop.seq hpost).eq_out ?_ |>.weaken (by omega)
    simp [s1, huv, upd_idem]
  · cases hpre : (s k1).isPrefixOf (s k2) with
    | true =>
      have hv'ne : v' ≠ [] := hpre' hpre huv
      rcases List.exists_cons_of_ne_nil hv'ne with ⟨c, cs, rfl⟩
      simp only [hpre, ↓reduceIte] at hloop
      let s1 := upd (upd (upd s k1 []) k2 (c :: cs)) out []
      have hdr := drain_exec k2 (c :: cs) s1 (by simp [s1, upd_ne _ h23])
      have hpu : ExecIn (Cmd.push out (.bit false)) (upd s1 k2 [])
          (upd (upd s1 k2 []) out [.bit false]) 1 := by
        simpa [s1, upd_ne _ h23.symm] using ExecIn.push out (.bit false) (upd s1 k2 [])
      have hpost : ExecIn postCmd s1 (upd (upd s1 k2 []) out [.bit false])
          (1 + (1 + (2 * (c :: cs).length + 1 + 1))) :=
        ExecIn.caseTop_nil (k := out) (s := s1) (by simp [s1])
          (ExecIn.caseTop_cons (k := k2) (a := c) (rest := cs) (s := s1)
            (by simp [s1, upd_ne _ h23]) (hdr.seq hpu))
      refine (hloop.seq hpost).eq_out ?_ |>.weaken (by omega)
      funext j
      by_cases hj3 : j = out
      · subst hj3; simp [s1, huv]
      · by_cases hj2 : j = k2
        · subst hj2; simp [s1, upd_ne _ h23]
        · by_cases hj1 : j = k1
          · subst hj1; simp [s1, upd_ne _ h13, upd_ne _ h12]
          · simp [s1, upd_ne _ hj1, upd_ne _ hj2, upd_ne _ hj3]
    | false =>
      simp only [hpre, Bool.false_eq_true, ↓reduceIte] at hloop
      let s1 := upd (upd (upd s k1 []) k2 v') out [.bit false]
      have hdr := drain_exec k2 v' s1 (by simp [s1, upd_ne _ h23])
      have hpost : ExecIn postCmd s1 (upd s1 k2 []) (1 + (2 * v'.length + 1)) :=
        ExecIn.caseTop_cons (k := out) (a := .bit false) (rest := []) (s := s1) (by simp [s1]) hdr
      refine (hloop.seq hpost).eq_out ?_ |>.weaken (by omega)
      funext j
      by_cases hj3 : j = out
      · subst hj3; simp [s1, huv, upd_ne _ h23.symm]
      · by_cases hj2 : j = k2
        · subst hj2; simp [s1, upd_ne _ h23]
        · by_cases hj1 : j = k1
          · subst hj1; simp [s1, upd_ne _ h13, upd_ne _ h12]
          · simp [s1, upd_ne _ hj1, upd_ne _ hj2, upd_ne _ hj3]

end Gadgets

/-! ### Self-delimiting bracketed encodings `PEnc` -/

class PEnc (α : Type) where
  enc : α → List Γ'
  isAtom : ∀ a, IsAtom (enc a)

lemma PEnc.balanced {α : Type} [PEnc α] (a : α) : Balanced (PEnc.enc a) :=
  (PEnc.isAtom a).balanced

lemma PEnc.length_ge_two {α : Type} [PEnc α] (a : α) : 2 ≤ (PEnc.enc a).length :=
  (PEnc.isAtom a).length_ge_two

lemma balanced_encodeNatΓ' (n : ℕ) : Balanced (encodeNatΓ' n) := by
  refine Balanced.of_no_braket fun a ha => ?_
  simp only [encodeNatΓ', List.mem_map] at ha
  rcases ha with ⟨b, _, rfl⟩
  exact ⟨by simp, by simp⟩

lemma balanced_encodeInt (z : ℤ) : Balanced (encodeInt z) :=
  Balanced.sym (by simp) (by simp) (balanced_encodeNatΓ' z.natAbs)

instance instPEncUnit : PEnc Unit where
  enc _ := [.bra, .ket]
  isAtom _ := ⟨[], .nil, rfl⟩

instance instPEncBool : PEnc Bool where
  enc b := [.bra, .bit b, .ket]
  isAtom b := ⟨[.bit b], .sym (by simp) (by simp) .nil, rfl⟩

instance instPEncNat : PEnc ℕ where
  enc n := .bra :: encodeNatΓ' n ++ [.ket]
  isAtom n := ⟨encodeNatΓ' n, balanced_encodeNatΓ' n, rfl⟩

instance instPEncInt : PEnc ℤ where
  enc z := .bra :: encodeInt z ++ [.ket]
  isAtom z := ⟨encodeInt z, balanced_encodeInt z, rfl⟩

instance instPEncRat : PEnc ℚ where
  enc := encodeRat
  isAtom q := ⟨encodeInt q.num ++ .comma :: encodeNatΓ' q.den,
    (balanced_encodeInt q.num).append (.sym (by simp) (by simp) (balanced_encodeNatΓ' q.den)),
    by simp [encodeRat, List.append_assoc]⟩

instance instPEncProd {α β : Type} [PEnc α] [PEnc β] : PEnc (α × β) where
  enc p := .bra :: (PEnc.enc p.1 ++ PEnc.enc p.2) ++ [.ket]
  isAtom p := ⟨PEnc.enc p.1 ++ PEnc.enc p.2, (PEnc.balanced p.1).append (PEnc.balanced p.2), rfl⟩

instance instPEncList {α : Type} [PEnc α] : PEnc (List α) where
  enc xs := .bra :: xs.flatMap PEnc.enc ++ [.ket]
  isAtom xs := ⟨xs.flatMap PEnc.enc, Balanced.flatMap _ xs (fun x _ => PEnc.balanced x), rfl⟩

instance instPEncOption {α : Type} [PEnc α] : PEnc (Option α) where
  enc o := PEnc.enc o.toList
  isAtom o := PEnc.isAtom o.toList

instance instPEncSubtype {α : Type} [PEnc α] {P : α → Prop} : PEnc (Subtype P) where
  enc x := PEnc.enc x.1
  isAtom x := PEnc.isAtom x.1

instance instPEncRatLinIneq : PEnc RatLinIneq where
  enc := encodeRatLinIneq
  isAtom c := ⟨encodeListRat c.coeffs ++ .comma :: encodeRat c.rhs,
    (Balanced.flatMap encodeRat c.coeffs fun q _ => PEnc.balanced q).append
      (.sym (by simp) (by simp) (PEnc.balanced c.rhs)),
    by simp [encodeRatLinIneq, List.append_assoc]⟩

instance instPEncRatLP : PEnc RatLP where
  enc := encodeRatLP
  isAtom lp := ⟨encodeNatΓ' lp.numVars ++ .comma :: lp.constraints.flatMap encodeRatLinIneq,
    (balanced_encodeNatΓ' lp.numVars).append
      (.sym (by simp) (by simp)
        (Balanced.flatMap encodeRatLinIneq lp.constraints fun c _ => PEnc.balanced c)),
    by simp [encodeRatLP, List.append_assoc]⟩

@[simp] lemma enc_prod_length {α β : Type} [PEnc α] [PEnc β] (a : α) (b : β) :
    (PEnc.enc (a, b)).length = (PEnc.enc a).length + (PEnc.enc b).length + 2 := by
  change (Γ'.bra :: (PEnc.enc a ++ PEnc.enc b) ++ [Γ'.ket]).length = _
  simp; omega

@[simp] lemma enc_list_length {α : Type} [PEnc α] (xs : List α) :
    (PEnc.enc xs).length = (xs.map (fun x => (PEnc.enc x).length)).sum + 2 := by
  change (Γ'.bra :: xs.flatMap PEnc.enc ++ [Γ'.ket]).length = _
  simp [List.length_flatMap, Function.comp_def]

lemma enc_list_mem_le {α : Type} [PEnc α] {x : α} {xs : List α} (hx : x ∈ xs) :
    (PEnc.enc x).length ≤ (PEnc.enc xs).length := by
  rw [enc_list_length]
  have h := List.single_le_sum (fun _ _ => Nat.zero_le _) (PEnc.enc x).length
    (List.mem_map_of_mem (f := fun y => (PEnc.enc y).length) hx)
  omega

lemma list_length_le_enc {α : Type} [PEnc α] (xs : List α) :
    xs.length ≤ (PEnc.enc xs).length := by
  rw [enc_list_length]
  have h : xs.length ≤ (xs.map (fun x => (PEnc.enc x).length)).sum := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      have ha := PEnc.length_ge_two a
      simp; omega
  omega

@[simp] lemma enc_bool_length (b : Bool) : (PEnc.enc b).length = 3 := rfl

lemma enc_nat_length (n : ℕ) : (PEnc.enc n).length = n.size + 2 := by
  change (Γ'.bra :: encodeNatΓ' n ++ [Γ'.ket]).length = _
  have h : (Computability.encodeNat n).length = n.size := by
    have hp : ∀ p : PosNum, (Computability.encodePosNum p).length = (p : ℕ).size := by
      intro p
      have h1 : (Computability.encodePosNum p).length = p.natSize := by
        induction p with
        | one => rfl
        | bit0 q ih => simp [Computability.encodePosNum, PosNum.natSize, ih]
        | bit1 q ih => simp [Computability.encodePosNum, PosNum.natSize, ih]
      rw [h1, ← PosNum.size_eq_natSize, PosNum.size_to_nat]
    have hm : ∀ m : Num, (Computability.encodeNum m).length = (m : ℕ).size := by
      intro m; cases m with
      | zero => simp [Computability.encodeNum]
      | pos p => simpa [Computability.encodeNum] using hp p
    simpa [Computability.encodeNat, Num.to_of_nat] using hm (n : Num)
  simp [encodeNatΓ', h]

lemma enc_listRat_eq (xs : List ℚ) :
    PEnc.enc xs = .bra :: encodeListRat xs ++ [.ket] := rfl

lemma enc_listRatLP_eq (lps : List RatLP) :
    PEnc.enc lps = .bra :: encodeListRatLP lps ++ [.ket] := rfl

/-! ### `Poly`: polynomial-time computability via `Cmd (Fin (m + 1))` -/

def Poly {α β : Type} [PEnc α] [PEnc β] (f : α → β) : Prop :=
  ∃ (m : ℕ) (c : Cmd (Fin (m + 1))) (P : Polynomial ℕ),
    ∀ a : α, ExecIn c (singleStk 0 (PEnc.enc a)) (singleStk 0 (PEnc.enc (f a)))
      (P.eval (PEnc.enc a).length)

/-- Embed a `Fin (m + 1)` stack machine at offset `r` inside `Fin (r + (m + 1))`. -/
def shiftFin (r m : ℕ) (k : Fin (m + 1)) : Fin (r + (m + 1)) :=
  ⟨r + k.1, by omega⟩

lemma shiftFin_injective (r m : ℕ) : Function.Injective (shiftFin r m) := by
  intro a b h
  simp only [shiftFin, Fin.mk.injEq] at h
  exact Fin.ext (by omega)

/-- Call a `singleStk 0`-to-`singleStk 0` command at offset `r` in `Fin (r + (m + 1))`. -/
lemma callAt {r m : ℕ} {c : Cmd (Fin (m + 1))} {x y : List Γ'} {t : ℕ}
    (hc : ExecIn c (singleStk 0 x) (singleStk 0 y) t)
    (S : Stk (Fin (r + (m + 1))))
    (hx : S ⟨r, by omega⟩ = x)
    (hempty : ∀ j : Fin (r + (m + 1)), r < j.1 → S j = []) :
    ExecIn (c.map (shiftFin r m)) S (upd S ⟨r, by omega⟩ y) t := by
  refine hc.map (shiftFin_injective r m) S (upd S ⟨r, by omega⟩ y) ?_ ?_ ?_
  · intro k
    by_cases hk : k = 0
    · subst hk; simpa [shiftFin] using hx
    · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero (fun h => hk (Fin.ext h))
      rw [singleStk_ne hk]
      exact hempty (shiftFin r m k) (by dsimp [shiftFin]; omega)
  · intro k
    by_cases hk : k = 0
    · subst hk; simp [shiftFin]
    · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero (fun h => hk (Fin.ext h))
      have hne : shiftFin r m k ≠ ⟨r, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp [shiftFin] at this; omega
      rw [upd_ne _ hne, singleStk_ne hk]
      exact hempty (shiftFin r m k) (by dsimp [shiftFin]; omega)
  · intro j hj
    have hne : j ≠ ⟨r, by omega⟩ := by
      intro h; exact hj 0 (by simp [shiftFin, h])
    exact upd_ne _ hne _

/-- Embed a `Fin (m + 1)` command into `Fin (M + 1)` for `m ≤ M` (at offset `0`). -/
def liftCmd {m M : ℕ} (h : m ≤ M) (c : Cmd (Fin (m + 1))) : Cmd (Fin (M + 1)) :=
  c.map (Fin.castLE (Nat.add_le_add_right h 1))

lemma liftCmd_single {m M : ℕ} (h : m ≤ M) {c : Cmd (Fin (m + 1))} {x y : List Γ'} {t : ℕ}
    (hc : ExecIn c (singleStk 0 x) (singleStk 0 y) t) :
    ExecIn (liftCmd h c) (singleStk 0 x) (singleStk 0 y) t := by
  refine hc.map (Fin.castLE_injective _) _ _ ?_ ?_ ?_
  · intro k
    by_cases hk : k = 0
    · subst hk; rfl
    · have hne : Fin.castLE (Nat.add_le_add_right h 1) k ≠ 0 := fun he =>
        hk (Fin.ext (by simpa using congrArg Fin.val he))
      simp [singleStk_ne hk, singleStk_ne hne]
  · intro k
    by_cases hk : k = 0
    · subst hk; rfl
    · have hne : Fin.castLE (Nat.add_le_add_right h 1) k ≠ 0 := fun he =>
        hk (Fin.ext (by simpa using congrArg Fin.val he))
      simp [singleStk_ne hk, singleStk_ne hne]
  · intro j hj
    have hne : j ≠ 0 := fun he => hj 0 (by simp [he])
    simp [singleStk_ne hne]

private lemma castCmd_single {n1 n2 : ℕ} (h : n1 = n2) (h0 : 0 < n1)
    {c : Cmd (Fin n1)} {x y : List Γ'} {t : ℕ}
    (hc : ExecIn c (singleStk ⟨0, h0⟩ x) (singleStk ⟨0, h0⟩ y) t) :
    ExecIn (c.map (Fin.cast h)) (singleStk ⟨0, h ▸ h0⟩ x) (singleStk ⟨0, h ▸ h0⟩ y) t := by
  subst h
  refine hc.map (Fin.cast_injective rfl) _ _ (fun _ => rfl) (fun _ => rfl) (fun j hj => ?_)
  exact absurd rfl (hj j)

/-! ### Core `Poly` combinators -/

lemma Poly.congr {α β : Type} [PEnc α] [PEnc β] {f g : α → β}
    (hf : Poly f) (h : ∀ a, f a = g a) : Poly g := by
  have : f = g := funext h
  rwa [← this]

lemma Poly.size_bound {α β : Type} [PEnc α] [PEnc β] {f : α → β} (hf : Poly f) :
    ∃ Q : Polynomial ℕ, ∀ a : α, (PEnc.enc (f a)).length ≤ Q.eval (PEnc.enc a).length := by
  rcases hf with ⟨m, c, P, hc⟩
  refine ⟨Polynomial.X + P, fun a => ?_⟩
  have h := (hc a).single_len_le
  simpa [Polynomial.eval_add, Polynomial.eval_X] using h

lemma Poly.id {α : Type} [PEnc α] : Poly (fun a : α => a) :=
  ⟨0, .nop, 1, fun a => by simpa using ExecIn.nop (singleStk (0 : Fin 1) (PEnc.enc a))⟩

lemma Poly.const {α β : Type} [PEnc α] [PEnc β] (b : β) : Poly (fun _ : α => b) := by
  refine ⟨0, (drain 0).seq (pushList 0 (PEnc.enc b)),
    Polynomial.C 2 * Polynomial.X + Polynomial.C ((PEnc.enc b).length + 2), fun a => ?_⟩
  have h1 := drain_exec (0 : Fin 1) (PEnc.enc a) (singleStk 0 (PEnc.enc a)) (by simp)
  have h2 := pushList_exec (0 : Fin 1) (PEnc.enc b) (upd (singleStk 0 (PEnc.enc a)) 0 [])
  refine (h1.seq h2).eq_out ?_ |>.weaken ?_
  · funext j; fin_cases j; simp
  · simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega

lemma Poly.comp {α β γ : Type} [PEnc α] [PEnc β] [PEnc γ]
    {g : β → γ} {f : α → β} (hg : Poly g) (hf : Poly f) : Poly (fun a => g (f a)) := by
  rcases hf with ⟨m1, c1, P1, h1⟩
  rcases hg with ⟨m2, c2, P2, h2⟩
  let M := max m1 m2
  refine ⟨M, (liftCmd (le_max_left _ _) c1).seq (liftCmd (le_max_right _ _) c2),
    P1 + P2.comp (Polynomial.X + P1), fun a => ?_⟩
  have ha1 := liftCmd_single (le_max_left m1 m2) (h1 a)
  have ha2 := liftCmd_single (le_max_right m1 m2) (h2 (f a))
  have hlen : (PEnc.enc (f a)).length ≤ (PEnc.enc a).length + P1.eval (PEnc.enc a).length :=
    (h1 a).single_len_le
  refine (ha1.seq ha2).weaken ?_
  have hmono := poly_eval_mono P2 hlen
  simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X]
  omega

lemma Poly.subtype_mk {α β : Type} [PEnc α] [PEnc β] {P : β → Prop} {f : α → β}
    (hf : Poly f) (hP : ∀ a, P (f a)) : Poly (fun a => (⟨f a, hP a⟩ : Subtype P)) := hf

lemma Poly.subtype_val {α : Type} [PEnc α] {P : α → Prop} :
    Poly (Subtype.val : Subtype P → α) := Poly.id

/-- Pairing: `x ↦ (f x, g x)`. -/
lemma Poly.prod_mk {α β γ : Type} [PEnc α] [PEnc β] [PEnc γ]
    {f : α → β} {g : α → γ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => (f a, g a)) := by
  rcases hf with ⟨m1, c1, P1, h1⟩
  rcases hg with ⟨m2, c2, P2, h2⟩
  let M := max m1 m2
  let c1' : Cmd (Fin (M + 1)) := liftCmd (le_max_left _ _) c1
  let c2' : Cmd (Fin (M + 1)) := liftCmd (le_max_right _ _) c2
  -- Stacks in `Fin (3 + (M + 1))`: 0 = in/out, 1 = saved f(a), 2 = tmp, 3.. = callee
  let s0 : Fin (3 + (M + 1)) := ⟨0, by omega⟩
  let s1 : Fin (3 + (M + 1)) := ⟨1, by omega⟩
  let s2 : Fin (3 + (M + 1)) := ⟨2, by omega⟩
  let s3 : Fin (3 + (M + 1)) := ⟨3, by omega⟩
  let cmd : Cmd (Fin (3 + (M + 1))) :=
    (((((copyStk s0 s3 s2).seq (c1'.map (shiftFin 3 M))).seq
      (moveStk s3 s1 s2)).seq
      (moveStk s0 s3 s2)).seq
      (c2'.map (shiftFin 3 M))).seq
      (((moveStk s3 s0 s2).seq (moveStk s1 s0 s2)).seq (wrapBraKet s0 s2))
  have hcast : 3 + (M + 1) = (3 + M) + 1 := by omega
  let Q : Polynomial ℕ :=
    Polynomial.C 60 * (Polynomial.X + P1 + P2 + 1)
  refine ⟨3 + M, cmd.map (Fin.cast hcast), Q, fun a => ?_⟩
  let x := PEnc.enc a
  let y := PEnc.enc (f a)
  let z := PEnc.enc (g a)
  have hy_len : y.length ≤ x.length + P1.eval x.length := (h1 a).single_len_le
  have hz_len : z.length ≤ x.length + P2.eval x.length := (h2 a).single_len_le
  have h01 : s0 ≠ s1 := by simp [s0, s1]
  have h02 : s0 ≠ s2 := by simp [s0, s2]
  have h03 : s0 ≠ s3 := by simp [s0, s3]
  have h12 : s1 ≠ s2 := by simp [s1, s2]
  have h13 : s1 ≠ s3 := by simp [s1, s3]
  have h23 : s2 ≠ s3 := by simp [s2, s3]
  let S0 : Stk (Fin (3 + (M + 1))) := singleStk s0 x
  have e1 := copyStk_exec h03 h02 h23.symm S0 (singleStk_ne h02.symm x)
  let S1 := upd S0 s3 x
  have e1' : ExecIn (copyStk s0 s3 s2) S0 S1 (9 * x.length + 2) := by
    simpa [S0, S1, h03.symm] using e1
  have e2 : ExecIn (c1'.map (shiftFin 3 M)) S1 (upd S1 s3 y) (P1.eval x.length) :=
    callAt (r := 3) (liftCmd_single (le_max_left m1 m2) (h1 a)) S1
      (by simp [S1, s3, x]) (fun j hj => by
        have hne3 : j ≠ s3 := fun h => by subst h; simp [s3] at hj
        have hne0 : j ≠ s0 := fun h => by subst h; simp [s0] at hj
        simp [S1, S0, upd_ne _ hne3, singleStk_ne hne0])
  let S2 := upd S1 s3 y
  have e3 := moveStk_exec h13.symm h23.symm h12 S2
    (by simp [S2, S1, S0, h23, h02.symm])
  let S3 := upd (upd S2 s3 []) s1 y
  have e3' : ExecIn (moveStk s3 s1 s2) S2 S3 (8 * y.length + 2) := by
    simpa [S3, S2, S1, S0, h13, h01.symm] using e3
  have e4 := moveStk_exec h03 h02 h23.symm S3
    (by simp [S3, S2, S1, S0, h12.symm, h23, h02.symm])
  let S4 := upd (upd S3 s0 []) s3 x
  have e4' : ExecIn (moveStk s0 s3 s2) S3 S4 (8 * x.length + 2) := by
    simpa [S4, S3, S2, S1, S0, h01, h03, h13.symm] using e4
  have e5 : ExecIn (c2'.map (shiftFin 3 M)) S4 (upd S4 s3 z) (P2.eval x.length) :=
    callAt (r := 3) (liftCmd_single (le_max_right m1 m2) (h2 a)) S4
      (by simp [S4, s3, x]) (fun j hj => by
        have hne3 : j ≠ s3 := fun h => by subst h; simp [s3] at hj
        have hne1 : j ≠ s1 := fun h => by subst h; simp [s1] at hj
        have hne0 : j ≠ s0 := fun h => by subst h; simp [s0] at hj
        simp [S4, S3, S2, S1, S0, upd_ne _ hne3, upd_ne _ hne1, upd_ne _ hne0, singleStk_ne hne0])
  let S5 := upd S4 s3 z
  have e6 := moveStk_exec h03.symm h23.symm h02 S5
    (by simp [S5, S4, S3, S2, S1, S0, h23, h02.symm, h12.symm])
  let S6 := upd (upd S5 s3 []) s0 z
  have e6' : ExecIn (moveStk s3 s0 s2) S5 S6 (8 * z.length + 2) := by
    simpa [S6, S5, S4, h03] using e6
  have e7 := moveStk_exec h01.symm h12 h02 S6
    (by simp [S6, S5, S4, S3, S2, S1, S0, h02.symm, h23, h12.symm])
  let S7 := upd (upd S6 s1 []) s0 (y ++ z)
  have e7' : ExecIn (moveStk s1 s0 s2) S6 S7 (8 * y.length + 2) := by
    simpa [S7, S6, S5, S4, S3, h01.symm, h13] using e7
  have e8 := wrapBraKet_exec h02 S7
    (by simp [S7, S6, S5, S4, S3, S2, S1, S0, h02.symm, h12.symm, h23])
  have eall : ExecIn cmd S0 (singleStk s0 (PEnc.enc (f a, g a))) (Q.eval x.length) := by
    refine (((((e1'.seq e2).seq e3').seq e4').seq e5).seq ((e6'.seq e7').seq e8)).eq_out ?_
      |>.weaken ?_
    · funext j
      by_cases hj0 : j = s0
      · subst hj0
        change Γ'.bra :: (y ++ z) ++ [Γ'.ket] = PEnc.enc (f a, g a)
        rfl
      · by_cases hj1 : j = s1
        · subst hj1; simp [S7, h01.symm]
        · by_cases hj3 : j = s3
          · subst hj3; simp [S7, S6, h03.symm, h13.symm]
          · simp [S7, S6, S5, S4, S3, S2, S1, S0, upd_ne _ hj0, upd_ne _ hj1, upd_ne _ hj3,
              singleStk_ne hj0]
    · simp only [S7, upd_self, List.length_append, Q, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      omega
  exact castCmd_single hcast (by omega) eall

/-- Projection `Prod.fst`. -/
lemma Poly.fst {α β : Type} [PEnc α] [PEnc β] : Poly (Prod.fst : α × β → α) := by
  -- Stacks `Fin 4`: 0 = in/out, 1 = dst, 2 = depth, 3 = tmp
  let cmd : Cmd (Fin 4) :=
    (((unwrapBraKet 0 3).seq (splitAtom 0 1 2 3)).seq (drain 0)).seq (moveStk 1 0 3)
  refine ⟨3, cmd, Polynomial.C 30 * Polynomial.X + Polynomial.C 30, fun ⟨a, b⟩ => ?_⟩
  let w1 := PEnc.enc a; let w2 := PEnc.enc b
  let S0 : Stk (Fin 4) := singleStk 0 (.bra :: (w1 ++ w2) ++ [.ket])
  have e1 := unwrapBraKet_exec (k := (0 : Fin 4)) (tmp := 3) (by decide) S0 (w1 ++ w2)
    (by simp [S0]) (by simp [S0])
  let S1 := upd S0 0 (w1 ++ w2)
  have e2 := splitAtom_exec (src := (0 : Fin 4)) (dst := 1) (depth := 2) (tmp := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    S1 (rest := w2) (PEnc.isAtom a) (by simp [S1, w1]) (by simp [S1, S0]) (by simp [S1, S0])
  let S2 := upd (upd S1 0 w2) 1 w1
  have e2' : ExecIn (splitAtom 0 1 2 3) S1 S2 (9 * w1.length + 10) := by
    simpa [S2, S1, S0, w1] using e2
  have e3 := drain_exec (0 : Fin 4) w2 S2 (by simp [S2])
  let S3 := upd S2 0 []
  have e4 := moveStk_exec (src := (1 : Fin 4)) (dst := 0) (tmp := 3)
    (by decide) (by decide) (by decide) S3 (by simp [S3, S2, S1, S0])
  refine (((e1.seq e2').seq e3).seq e4).eq_out ?_ |>.weaken ?_
  · funext j; fin_cases j <;> simp [S3, S2, S1, S0, w1]
  · simp [S3, S2, w1, w2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega

/-- Projection `Prod.snd`. -/
lemma Poly.snd {α β : Type} [PEnc α] [PEnc β] : Poly (Prod.snd : α × β → β) := by
  let cmd : Cmd (Fin 4) :=
    ((unwrapBraKet 0 3).seq (splitAtom 0 1 2 3)).seq (drain 1)
  refine ⟨3, cmd, Polynomial.C 25 * Polynomial.X + Polynomial.C 25, fun ⟨a, b⟩ => ?_⟩
  let w1 := PEnc.enc a; let w2 := PEnc.enc b
  let S0 : Stk (Fin 4) := singleStk 0 (.bra :: (w1 ++ w2) ++ [.ket])
  have e1 := unwrapBraKet_exec (k := (0 : Fin 4)) (tmp := 3) (by decide) S0 (w1 ++ w2)
    (by simp [S0]) (by simp [S0])
  let S1 := upd S0 0 (w1 ++ w2)
  have e2 := splitAtom_exec (src := (0 : Fin 4)) (dst := 1) (depth := 2) (tmp := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    S1 (rest := w2) (PEnc.isAtom a) (by simp [S1, w1]) (by simp [S1, S0]) (by simp [S1, S0])
  let S2 := upd (upd S1 0 w2) 1 w1
  have e2' : ExecIn (splitAtom 0 1 2 3) S1 S2 (9 * w1.length + 10) := by
    simpa [S2, S1, S0, w1] using e2
  have e3 := drain_exec (1 : Fin 4) w1 S2 (by simp [S2])
  refine ((e1.seq e2').seq e3).eq_out ?_ |>.weaken ?_
  · funext j; fin_cases j <;> simp [S2, S1, S0, w2]
  · simp [w1, w2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega

/-- Conditional: `x ↦ if p x then f x else g x`. -/
lemma Poly.ite {α β : Type} [PEnc α] [PEnc β]
    {p : α → Bool} {f g : α → β} (hp : Poly p) (hf : Poly f) (hg : Poly g) :
    Poly (fun a => if p a then f a else g a) := by
  rcases hp with ⟨mp, cp, Pp, hcp⟩
  rcases hf with ⟨mf, cf, Pf, hcf⟩
  rcases hg with ⟨mg, cg, Pg, hcg⟩
  let M := max mp (max mf mg)
  let cp' : Cmd (Fin (M + 1)) := liftCmd (le_max_left _ _) cp
  let cf' : Cmd (Fin (M + 1)) := liftCmd ((le_max_left _ _).trans (le_max_right _ _)) cf
  let cg' : Cmd (Fin (M + 1)) := liftCmd ((le_max_right _ _).trans (le_max_right _ _)) cg
  -- Stacks in `Fin (2 + (M + 1))`: 0 = in/out, 1 = tmp, 2.. = callee
  let s0 : Fin (2 + (M + 1)) := ⟨0, by omega⟩
  let s1 : Fin (2 + (M + 1)) := ⟨1, by omega⟩
  let s2 : Fin (2 + (M + 1)) := ⟨2, by omega⟩
  let runBranch (cb : Cmd (Fin (M + 1))) : Cmd (Fin (2 + (M + 1))) :=
    (((drain s2).seq (moveStk s0 s2 s1)).seq (cb.map (shiftFin 2 M))).seq (moveStk s2 s0 s1)
  let cmd : Cmd (Fin (2 + (M + 1))) :=
    (((copyStk s0 s2 s1).seq (cp'.map (shiftFin 2 M))).seq (Cmd.pop s2)).seq
      (.caseTop s2 .nop fun sym =>
        match sym with
        | .bit true => runBranch cf'
        | _ => runBranch cg')
  have hcast : 2 + (M + 1) = (2 + M) + 1 := by omega
  let Q : Polynomial ℕ := Polynomial.C 40 * (Polynomial.X + Pp + Pf + Pg + 1)
  refine ⟨2 + M, cmd.map (Fin.cast hcast), Q, fun a => ?_⟩
  let x := PEnc.enc a
  have h01 : s0 ≠ s1 := by simp [s0, s1]
  have h02 : s0 ≠ s2 := by simp [s0, s2]
  have h12 : s1 ≠ s2 := by simp [s1, s2]
  let S0 : Stk (Fin (2 + (M + 1))) := singleStk s0 x
  have e1 : ExecIn (copyStk s0 s2 s1) S0 (upd S0 s2 x) (9 * x.length + 2) := by
    simpa [S0, h02.symm] using copyStk_exec h02 h01 h12.symm S0 (singleStk_ne h01.symm x)
  let S1 := upd S0 s2 x
  have e2 : ExecIn (cp'.map (shiftFin 2 M)) S1 (upd S1 s2 [.bra, .bit (p a), .ket])
      (Pp.eval x.length) :=
    callAt (r := 2) (liftCmd_single (le_max_left mp (max mf mg)) (hcp a)) S1
      (by simp [S1, s2, x]) (fun j hj => by
        have hne2 : j ≠ s2 := fun h => by subst h; simp [s2] at hj
        have hne0 : j ≠ s0 := fun h => by subst h; simp [s0] at hj
        simp [S1, S0, upd_ne _ hne2, singleStk_ne hne0])
  let S2 := upd S1 s2 [.bra, .bit (p a), .ket]
  have e3 : ExecIn (Cmd.pop s2) S2 (upd S2 s2 [.bit (p a), .ket]) 1 := by
    simpa [S2] using ExecIn.pop s2 S2
  let S3 := upd S2 s2 [.bit (p a), .ket]
  have hbranch : ∀ (cb : Cmd (Fin (M + 1))) (y : List Γ') (tb : ℕ),
      ExecIn cb (singleStk 0 x) (singleStk 0 y) tb →
      ExecIn (runBranch cb) S3 (singleStk s0 y) (8 * x.length + 8 * y.length + tb + 10) := by
    intro cb y tb hcb
    have b1 := drain_exec s2 [.bit (p a), .ket] S3 (by simp [S3])
    let T1 := upd S3 s2 []
    have b2 : ExecIn (moveStk s0 s2 s1) T1 (upd (upd T1 s0 []) s2 x) (8 * x.length + 2) := by
      simpa [T1, S3, S2, S1, S0, h02] using moveStk_exec h02 h01 h12.symm T1
        (by simp [T1, S3, S2, S1, S0, h12, h01.symm])
    let T2 := upd (upd T1 s0 []) s2 x
    have b3 : ExecIn (cb.map (shiftFin 2 M)) T2 (upd T2 s2 y) tb :=
      callAt (r := 2) hcb T2 (by simp [T2, s2]) (fun j hj => by
        have hne2 : j ≠ s2 := fun h => by subst h; simp [s2] at hj
        have hne0 : j ≠ s0 := fun h => by subst h; simp [s0] at hj
        simp [T2, T1, S3, S2, S1, S0, upd_ne _ hne2, upd_ne _ hne0, singleStk_ne hne0])
    let T3 := upd T2 s2 y
    have b4 : ExecIn (moveStk s2 s0 s1) T3 (upd (upd T3 s2 []) s0 y) (8 * y.length + 2) := by
      simpa [T3, T2, h02] using moveStk_exec h02.symm h12.symm h01 T3
        (by simp [T3, T2, T1, S3, S2, S1, S0, h12, h01.symm])
    refine (((b1.seq b2).seq b3).seq b4).eq_out ?_ |>.weaken (by simp; omega)
    funext j
    by_cases hj0 : j = s0
    · subst hj0; simp [T3]
    · by_cases hj2 : j = s2
      · subst hj2; simp [T3, h02.symm]
      · simp [T3, T2, T1, S3, S2, S1, S0, upd_ne _ hj0, upd_ne _ hj2, singleStk_ne hj0]
  have eall : ExecIn cmd S0 (singleStk s0 (PEnc.enc (if p a then f a else g a)))
      (Q.eval x.length) := by
    cases hpa : p a with
    | true =>
      have hb := hbranch cf' (PEnc.enc (f a)) (Pf.eval x.length)
        (liftCmd_single ((le_max_left _ _).trans (le_max_right _ _)) (hcf a))
      have hylen : (PEnc.enc (f a)).length ≤ x.length + Pf.eval x.length := (hcf a).single_len_le
      have e4 := ExecIn.caseTop_cons (k := s2) (e := .nop)
        (f := fun sym => match sym with | .bit true => runBranch cf' | _ => runBranch cg')
        (by simp [S3, hpa] : S3 s2 = .bit true :: [.ket]) hb
      refine (((e1.seq e2).seq e3).seq e4).eq_out (by simp) |>.weaken ?_
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one]
      omega
    | false =>
      have hb := hbranch cg' (PEnc.enc (g a)) (Pg.eval x.length)
        (liftCmd_single ((le_max_right _ _).trans (le_max_right _ _)) (hcg a))
      have hylen : (PEnc.enc (g a)).length ≤ x.length + Pg.eval x.length := (hcg a).single_len_le
      have e4 := ExecIn.caseTop_cons (k := s2) (e := .nop)
        (f := fun sym => match sym with | .bit true => runBranch cf' | _ => runBranch cg')
        (by simp [S3, hpa] : S3 s2 = .bit false :: [.ket]) hb
      refine (((e1.seq e2).seq e3).seq e4).eq_out (by simp) |>.weaken ?_
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one]
      omega
  exact castCmd_single hcast (by omega) eall

/-- Equality test for any type with injective `PEnc.enc`. -/
lemma Poly.eq_of_inj {α : Type} [PEnc α] [DecidableEq α]
    (hinj : Function.Injective (PEnc.enc : α → List Γ')) :
    Poly (fun p : α × α => decide (p.1 = p.2)) := by
  -- Stacks `Fin 4`: 0 = in/w2, 1 = w1, 2 = depth/out, 3 = tmp
  let cmd : Cmd (Fin 4) :=
    ((((unwrapBraKet 0 3).seq (splitAtom 0 1 2 3)).seq (eqStk 1 0 2)).seq
      (wrapBraKet 2 3)).seq (moveStk 2 0 3)
  refine ⟨3, cmd, Polynomial.C 40 * Polynomial.X + Polynomial.C 80, fun ⟨a, b⟩ => ?_⟩
  let w1 := PEnc.enc a; let w2 := PEnc.enc b
  let S0 : Stk (Fin 4) := singleStk 0 (.bra :: (w1 ++ w2) ++ [.ket])
  have e1 := unwrapBraKet_exec (k := (0 : Fin 4)) (tmp := 3) (by decide) S0 (w1 ++ w2)
    (by simp [S0]) (by simp [S0])
  let S1 := upd S0 0 (w1 ++ w2)
  have e2 : ExecIn (splitAtom 0 1 2 3) S1 (upd (upd S1 0 w2) 1 w1) (9 * w1.length + 10) := by
    simpa [S1, S0, w1] using splitAtom_exec (src := (0 : Fin 4)) (dst := 1) (depth := 2) (tmp := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      S1 (rest := w2) (PEnc.isAtom a) (by simp [S1, w1]) (by simp [S1, S0]) (by simp [S1, S0])
  let S2 := upd (upd S1 0 w2) 1 w1
  have e3 := eqStk_exec (k1 := (1 : Fin 4)) (k2 := 0) (out := 2)
    (by decide) (by decide) (by decide) S2 (by simp [S2, S1, S0])
  let bit := decide (w1 = w2)
  let S3 := upd (upd (upd S2 1 []) 0 []) 2 [.bit bit]
  have e3' : ExecIn (eqStk 1 0 2) S2 S3 (8 * w1.length + 2 * w2.length + 10) := by
    simpa [S3, S2, bit] using e3
  have e4 := wrapBraKet_exec (k := (2 : Fin 4)) (tmp := 3) (by decide) S3
    (by simp [S3, S2, S1, S0])
  let S4 := upd S3 2 [.bra, .bit bit, .ket]
  have e4' : ExecIn (wrapBraKet 2 3) S3 S4 12 := by simpa [S4, S3] using e4
  have e5 := moveStk_exec (src := (2 : Fin 4)) (dst := 0) (tmp := 3)
    (by decide) (by decide) (by decide) S4 (by simp [S4, S3, S2, S1, S0])
  have hbit : bit = decide (a = b) := by
    simp only [bit, w1, w2, decide_eq_decide]
    exact hinj.eq_iff
  refine ((((e1.seq e2).seq e3').seq e4').seq e5).eq_out ?_ |>.weaken ?_
  · funext j; fin_cases j <;> simp [S4, S3, S2, S1, S0, hbit]; rfl
  · simp [S4, w1, w2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega

/-- Generic pair-splicing primitive: given `enc (a, b) = bra :: w1 ++ w2 ++ [ket]`,
optionally unwrap `w1` and/or `w2`, insert constant `mid`, and wrap in `bra ... ket`. -/
def splicePairCmd (uL uR : Bool) (mid : List Γ') : Cmd (Fin 4) :=
  ((((((unwrapBraKet 0 3).seq (splitAtom 0 1 2 3)).seq
    (if uL then unwrapBraKet 1 3 else .nop)).seq
    (if uR then unwrapBraKet 0 3 else .nop)).seq
    (pushList 0 mid)).seq
    (moveStk 1 0 3)).seq
    (wrapBraKet 0 3)

lemma splicePairCmd_exec (uL uR : Bool) (mid : List Γ') (w1 w2 v1 v2 : List Γ')
    (hw1 : IsAtom w1)
    (hv1 : if uL then w1 = .bra :: v1 ++ [.ket] else v1 = w1)
    (hv2 : if uR then w2 = .bra :: v2 ++ [.ket] else v2 = w2) :
    ExecIn (splicePairCmd uL uR mid)
      (singleStk 0 (.bra :: (w1 ++ w2) ++ [.ket]))
      (singleStk 0 (.bra :: (v1 ++ mid ++ v2) ++ [.ket]))
      (50 * (w1.length + w2.length + mid.length) + 60) := by
  let S0 : Stk (Fin 4) := singleStk 0 (.bra :: (w1 ++ w2) ++ [.ket])
  have e1 := unwrapBraKet_exec (k := (0 : Fin 4)) (tmp := 3) (by decide) S0 (w1 ++ w2)
    (by simp [S0]) (by simp [S0])
  let S1 := upd S0 0 (w1 ++ w2)
  have e2 : ExecIn (splitAtom 0 1 2 3) S1 (upd (upd S1 0 w2) 1 w1) (9 * w1.length + 10) := by
    simpa [S1, S0] using splitAtom_exec (src := (0 : Fin 4)) (dst := 1) (depth := 2) (tmp := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      S1 hw1 (by simp [S1]) (by simp [S1, S0]) (by simp [S1, S0])
  let S2 := upd (upd S1 0 w2) 1 w1
  let S3 := upd S2 1 v1
  have hv1_len : v1.length ≤ w1.length := by
    cases uL <;> simp at hv1 <;> subst hv1 <;> simp <;> omega
  have hv2_len : v2.length ≤ w2.length := by
    cases uR <;> simp at hv2 <;> subst hv2 <;> simp <;> omega
  have e3 : ExecIn (if uL then unwrapBraKet 1 3 else .nop) S2 S3 (8 * w1.length + 10) := by
    cases uL with
    | true =>
      simp only [↓reduceIte] at hv1 ⊢
      exact (unwrapBraKet_exec (k := (1 : Fin 4)) (tmp := 3) (by decide) S2 v1
        (by simp [S2, hv1]) (by simp [S2, S1, S0])).weaken (by omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hv1 ⊢
      exact (ExecIn.nop S2).eq_out (by simp [S3, S2, hv1, upd_idem]) |>.weaken (by omega)
  let S4 := upd S3 0 v2
  have e4 : ExecIn (if uR then unwrapBraKet 0 3 else .nop) S3 S4 (8 * w2.length + 10) := by
    cases uR with
    | true =>
      simp only [↓reduceIte] at hv2 ⊢
      exact (unwrapBraKet_exec (k := (0 : Fin 4)) (tmp := 3) (by decide) S3 v2
        (by simp [S3, S2, hv2]) (by simp [S3, S2, S1, S0])).weaken (by omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hv2 ⊢
      exact (ExecIn.nop S3).eq_out (by
        funext j; fin_cases j <;> simp [S4, S3, S2, hv2]) |>.weaken (by omega)
  have e5 := pushList_exec (0 : Fin 4) mid S4
  let S5 := upd S4 0 (mid ++ v2)
  have e5' : ExecIn (pushList 0 mid) S4 S5 (mid.length + 1) := by simpa [S5, S4] using e5
  have e6 := moveStk_exec (src := (1 : Fin 4)) (dst := 0) (tmp := 3)
    (by decide) (by decide) (by decide) S5 (by simp [S5, S4, S3, S2, S1, S0])
  let S6 := upd (upd S5 1 []) 0 (v1 ++ (mid ++ v2))
  have e6' : ExecIn (moveStk 1 0 3) S5 S6 (8 * v1.length + 2) := by
    simpa [S6, S5, S4, S3] using e6
  have e7 := wrapBraKet_exec (k := (0 : Fin 4)) (tmp := 3) (by decide) S6
    (by simp [S6, S5, S4, S3, S2, S1, S0])
  refine ((((((e1.seq e2).seq e3).seq e4).seq e5').seq e6').seq e7).eq_out ?_ |>.weaken ?_
  · funext j; fin_cases j <;> simp [S6, S5, S4, S3, S2, S1, S0, List.append_assoc]
  · simp [S6]; omega

lemma Poly.of_splicePair {α β γ : Type} [PEnc α] [PEnc β] [PEnc γ]
    (uL uR : Bool) (mid : List Γ') (f : α × β → γ)
    (h : ∀ a b, ∃ v1 v2,
      (if uL then PEnc.enc a = .bra :: v1 ++ [.ket] else v1 = PEnc.enc a) ∧
      (if uR then PEnc.enc b = .bra :: v2 ++ [.ket] else v2 = PEnc.enc b) ∧
      PEnc.enc (f (a, b)) = .bra :: (v1 ++ mid ++ v2) ++ [.ket]) :
    Poly f := by
  refine ⟨3, splicePairCmd uL uR mid,
    Polynomial.C 50 * Polynomial.X + Polynomial.C (50 * mid.length + 60), fun ⟨a, b⟩ => ?_⟩
  obtain ⟨v1, v2, hv1, hv2, hf⟩ := h a b
  rw [hf]
  exact (splicePairCmd_exec uL uR mid (PEnc.enc a) (PEnc.enc b) v1 v2
    (PEnc.isAtom a) hv1 hv2).weaken (by
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega)

lemma Poly.cons {α : Type} [PEnc α] : Poly (fun p : α × List α => p.1 :: p.2) :=
  Poly.of_splicePair false true [] _ fun a as =>
    ⟨PEnc.enc a, as.flatMap PEnc.enc, rfl, rfl, by simp [PEnc.enc]⟩

lemma Poly.append {α : Type} [PEnc α] : Poly (fun p : List α × List α => p.1 ++ p.2) :=
  Poly.of_splicePair true true [] _ fun xs ys =>
    ⟨xs.flatMap PEnc.enc, ys.flatMap PEnc.enc, rfl, rfl, by simp [PEnc.enc, List.flatMap_append]⟩

lemma Poly.ratLinIneq_mk : Poly (fun p : List ℚ × ℚ => RatLinIneq.mk p.1 p.2) :=
  Poly.of_splicePair true false [.comma] _ fun cs r =>
    ⟨encodeListRat cs, encodeRat r, rfl, rfl, by
      simp [PEnc.enc, encodeRatLinIneq, List.append_assoc]⟩

lemma Poly.ratLP_mk : Poly (fun p : ℕ × List RatLinIneq => RatLP.mk p.1 p.2) :=
  Poly.of_splicePair true true [.comma] _ fun nv cs =>
    ⟨encodeNatΓ' nv, cs.flatMap encodeRatLinIneq, rfl, rfl, by
      simp [PEnc.enc, encodeRatLP, List.append_assoc]⟩

/-- `List.isEmpty`. -/
lemma Poly.isEmpty {α : Type} [PEnc α] : Poly (List.isEmpty : List α → Bool) := by
  let fB : Γ' → Cmd (Fin 1) := fun a =>
    match a with
    | .ket => (drain 0).seq (pushList 0 [.bra, .bit true, .ket])
    | _ => (drain 0).seq (pushList 0 [.bra, .bit false, .ket])
  let cmd : Cmd (Fin 1) := (Cmd.pop 0).seq (.caseTop 0 .nop fB)
  refine ⟨0, cmd, Polynomial.C 4 * Polynomial.X + Polynomial.C 10, fun xs => ?_⟩
  let S0 : Stk (Fin 1) := singleStk 0 (.bra :: xs.flatMap PEnc.enc ++ [.ket])
  have e1 : ExecIn (Cmd.pop 0) S0 (upd S0 0 (xs.flatMap PEnc.enc ++ [.ket])) 1 := by
    simpa [S0] using ExecIn.pop (0 : Fin 1) S0
  let S1 := upd S0 0 (xs.flatMap PEnc.enc ++ [.ket])
  cases xs with
  | nil =>
    have hdr := drain_exec (0 : Fin 1) [.ket] S1 (by simp [S1])
    have hpu := pushList_exec (0 : Fin 1) [.bra, .bit true, .ket] (upd S1 0 [])
    have e2 := ExecIn.caseTop_cons (k := (0 : Fin 1)) (e := .nop) (f := fB)
      (by simp [S1] : S1 0 = .ket :: []) (hdr.seq hpu)
    refine (e1.seq e2).eq_out ?_ |>.weaken ?_
    · funext j; fin_cases j; simp [S1]; rfl
    · simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  | cons a as =>
    obtain ⟨r, hr⟩ := (PEnc.isAtom a).head_bra
    have hs1 : S1 0 = .bra :: (r ++ as.flatMap PEnc.enc ++ [.ket]) := by
      simp [S1, hr, List.append_assoc]
    have hdr := drain_exec (0 : Fin 1) _ S1 hs1
    have hpu := pushList_exec (0 : Fin 1) [.bra, .bit false, .ket] (upd S1 0 [])
    have e2 := ExecIn.caseTop_cons (k := (0 : Fin 1)) (e := .nop) (f := fB) hs1 (hdr.seq hpu)
    refine (e1.seq e2).eq_out ?_ |>.weaken ?_
    · funext j; fin_cases j; simp [S1]; rfl
    · have hlen : (r ++ as.flatMap PEnc.enc ++ [Γ'.ket]).length ≤
          (PEnc.enc (a :: as)).length := by
        change _ ≤ (Γ'.bra :: (PEnc.enc a ++ as.flatMap PEnc.enc) ++ [Γ'.ket]).length
        rw [hr]; simp; omega
      simp only [List.length_cons, List.length_nil, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega

/-- `List.headD` (with fixed default `d`). -/
lemma Poly.headD {α : Type} [PEnc α] (d : α) : Poly (fun xs : List α => xs.headD d) := by
  let fB : Γ' → Cmd (Fin 4) := fun a =>
    match a with
    | .ket => (Cmd.pop 0).seq (pushList 0 (PEnc.enc d))
    | _ => ((splitAtom 0 1 2 3).seq (drain 0)).seq (moveStk 1 0 3)
  let cmd : Cmd (Fin 4) := (Cmd.pop 0).seq (.caseTop 0 .nop fB)
  refine ⟨3, cmd, Polynomial.C 25 * Polynomial.X + Polynomial.C ((PEnc.enc d).length + 25),
    fun xs => ?_⟩
  let S0 : Stk (Fin 4) := singleStk 0 (.bra :: xs.flatMap PEnc.enc ++ [.ket])
  have e1 : ExecIn (Cmd.pop 0) S0 (upd S0 0 (xs.flatMap PEnc.enc ++ [.ket])) 1 := by
    simpa [S0] using ExecIn.pop (0 : Fin 4) S0
  let S1 := upd S0 0 (xs.flatMap PEnc.enc ++ [.ket])
  cases xs with
  | nil =>
    have hp : ExecIn (Cmd.pop 0) S1 (upd S1 0 []) 1 := by simpa [S1] using ExecIn.pop (0 : Fin 4) S1
    have hpu := pushList_exec (0 : Fin 4) (PEnc.enc d) (upd S1 0 [])
    have e2 := ExecIn.caseTop_cons (k := (0 : Fin 4)) (e := .nop) (f := fB)
      (by simp [S1] : S1 0 = .ket :: []) (hp.seq hpu)
    refine (e1.seq e2).eq_out ?_ |>.weaken ?_
    · funext j; fin_cases j <;> simp [S1, S0]
    · simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
  | cons a as =>
    obtain ⟨r, hr⟩ := (PEnc.isAtom a).head_bra
    have hs1 : S1 0 = PEnc.enc a ++ (as.flatMap PEnc.enc ++ [.ket]) := by
      simp [S1, List.append_assoc]
    have hs1' : S1 0 = .bra :: (r ++ (as.flatMap PEnc.enc ++ [.ket])) := by
      rw [hs1, hr]; rfl
    have hsp : ExecIn (splitAtom 0 1 2 3) S1
        (upd (upd S1 0 (as.flatMap PEnc.enc ++ [.ket])) 1 (PEnc.enc a))
        (9 * (PEnc.enc a).length + 10) := by
      simpa [S1, S0] using splitAtom_exec (src := (0 : Fin 4)) (dst := 1) (depth := 2) (tmp := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        S1 (PEnc.isAtom a) hs1 (by simp [S1, S0]) (by simp [S1, S0])
    let S2 := upd (upd S1 0 (as.flatMap PEnc.enc ++ [.ket])) 1 (PEnc.enc a)
    have hdr := drain_exec (0 : Fin 4) (as.flatMap PEnc.enc ++ [.ket]) S2 (by simp [S2])
    have hmv := moveStk_exec (src := (1 : Fin 4)) (dst := 0) (tmp := 3)
      (by decide) (by decide) (by decide) (upd S2 0 []) (by simp [S2, S1, S0])
    have e2 := ExecIn.caseTop_cons (k := (0 : Fin 4)) (e := .nop) (f := fB) hs1' ((hsp.seq hdr).seq hmv)
    refine (e1.seq e2).eq_out ?_ |>.weaken ?_
    · funext j; fin_cases j <;> simp [S2, S1, S0]
    · simp [S2, List.length_flatMap, Function.comp_def, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]; omega

/-- `List.tail`. -/
lemma Poly.tail {α : Type} [PEnc α] : Poly (List.tail : List α → List α) := by
  let fB : Γ' → Cmd (Fin 4) := fun a =>
    match a with
    | .ket => .push 0 .bra
    | _ => ((splitAtom 0 1 2 3).seq (drain 1)).seq (Cmd.push 0 .bra)
  let cmd : Cmd (Fin 4) := (Cmd.pop 0).seq (.caseTop 0 .nop fB)
  refine ⟨3, cmd, Polynomial.C 15 * Polynomial.X + Polynomial.C 20, fun xs => ?_⟩
  let S0 : Stk (Fin 4) := singleStk 0 (.bra :: xs.flatMap PEnc.enc ++ [.ket])
  have e1 : ExecIn (Cmd.pop 0) S0 (upd S0 0 (xs.flatMap PEnc.enc ++ [.ket])) 1 := by
    simpa [S0] using ExecIn.pop (0 : Fin 4) S0
  let S1 := upd S0 0 (xs.flatMap PEnc.enc ++ [.ket])
  cases xs with
  | nil =>
    have hpu := ExecIn.push (0 : Fin 4) .bra S1
    have e2 := ExecIn.caseTop_cons (k := (0 : Fin 4)) (e := .nop) (f := fB)
      (by simp [S1] : S1 0 = .ket :: []) hpu
    refine (e1.seq e2).eq_out ?_ |>.weaken ?_
    · funext j; fin_cases j <;> simp [S1, S0]; rfl
    · simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  | cons a as =>
    obtain ⟨r, hr⟩ := (PEnc.isAtom a).head_bra
    have hs1 : S1 0 = PEnc.enc a ++ (as.flatMap PEnc.enc ++ [.ket]) := by
      simp [S1, List.append_assoc]
    have hs1' : S1 0 = .bra :: (r ++ (as.flatMap PEnc.enc ++ [.ket])) := by
      rw [hs1, hr]; rfl
    have hsp : ExecIn (splitAtom 0 1 2 3) S1
        (upd (upd S1 0 (as.flatMap PEnc.enc ++ [.ket])) 1 (PEnc.enc a))
        (9 * (PEnc.enc a).length + 10) := by
      simpa [S1, S0] using splitAtom_exec (src := (0 : Fin 4)) (dst := 1) (depth := 2) (tmp := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        S1 (PEnc.isAtom a) hs1 (by simp [S1, S0]) (by simp [S1, S0])
    let S2 := upd (upd S1 0 (as.flatMap PEnc.enc ++ [.ket])) 1 (PEnc.enc a)
    have hdr := drain_exec (1 : Fin 4) (PEnc.enc a) S2 (by simp [S2])
    have hpu := ExecIn.push (0 : Fin 4) .bra (upd S2 1 [])
    have e2 := ExecIn.caseTop_cons (k := (0 : Fin 4)) (e := .nop) (f := fB) hs1' ((hsp.seq hdr).seq hpu)
    refine (e1.seq e2).eq_out ?_ |>.weaken ?_
    · funext j; fin_cases j <;> simp [S2, S1, S0]; rfl
    · simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega

/-- `Option` primitives (free from `List`, since `enc o = enc o.toList`). -/
lemma Poly.option_toList {α : Type} [PEnc α] : Poly (Option.toList : Option α → List α) := Poly.id

lemma Poly.option_some {α : Type} [PEnc α] : Poly (Option.some : α → Option α) := by
  have h : Poly (fun a : α => [a]) := Poly.cons.comp (Poly.id.prod_mk (Poly.const []))
  exact h

lemma Poly.option_none {α β : Type} [PEnc α] [PEnc β] : Poly (fun _ : α => (none : Option β)) :=
  Poly.const none

lemma Poly.option_isSome {α : Type} [PEnc α] : Poly (Option.isSome : Option α → Bool) := by
  have h : Poly (fun o : Option α => if o.toList.isEmpty then false else true) :=
    (Poly.isEmpty.comp Poly.option_toList).ite (Poly.const false) (Poly.const true)
  exact h.congr fun o => by cases o <;> rfl

lemma Poly.option_getD_const {α : Type} [PEnc α] (d : α) :
    Poly (fun o : Option α => o.getD d) :=
  ((Poly.headD d).comp Poly.option_toList).congr fun o => by cases o <;> rfl

/-- Bounded `List.foldl`: the ONLY loop combinator needed! -/
lemma Poly.foldl_raw {α β γ : Type} [PEnc α] [PEnc β] [PEnc γ]
    {step : β × γ → β} (hstep : Poly step)
    {init : α → β} (hinit : Poly init)
    {xs : α → List γ} (hxs : Poly xs)
    (B : Polynomial ℕ)
    (hB : ∀ (a : α) (k : ℕ), k ≤ (xs a).length →
      (PEnc.enc (((xs a).take k).foldl (fun b c => step (b, c)) (init a))).length ≤
        B.eval (PEnc.enc a).length) :
    Poly (fun a => (xs a).foldl (fun b c => step (b, c)) (init a)) := by
  have hpair : Poly (fun a => (init a, xs a)) := hinit.prod_mk hxs
  rcases hpair with ⟨mp, cp, Pp, hcp⟩
  rcases hstep with ⟨ms, cs, Ps, hcs⟩
  let M := max mp ms
  let cp' : Cmd (Fin (M + 1)) := liftCmd (le_max_left _ _) cp
  let cs' : Cmd (Fin (M + 1)) := liftCmd (le_max_right _ _) cs
  -- Stacks in `Fin (4 + (M + 1))`:
  -- 0 = xs (remaining `ys.flatMap enc ++ [.ket]`), 1 = acc (`enc b`),
  -- 2 = depth, 3 = tmp, 4.. = callee
  let s0 : Fin (4 + (M + 1)) := ⟨0, by omega⟩
  let s1 : Fin (4 + (M + 1)) := ⟨1, by omega⟩
  let s2 : Fin (4 + (M + 1)) := ⟨2, by omega⟩
  let s3 : Fin (4 + (M + 1)) := ⟨3, by omega⟩
  let s4 : Fin (4 + (M + 1)) := ⟨4, by omega⟩
  let body : Cmd (Fin (4 + (M + 1))) :=
    ((((splitAtom s0 s4 s2 s3).seq (moveStk s1 s4 s3)).seq (wrapBraKet s4 s3)).seq
      (cs'.map (shiftFin 4 M))).seq (moveStk s4 s1 s3)
  let loop : Cmd (Fin (4 + (M + 1))) :=
    .whileTop s0 (fun o => match o with | some .ket => false | _ => true) body
  let cmd : Cmd (Fin (4 + (M + 1))) :=
    ((((((moveStk s0 s4 s3).seq (cp'.map (shiftFin 4 M))).seq
      (moveStk s4 s0 s3)).seq
      (unwrapBraKet s0 s3)).seq
      ((splitAtom s0 s1 s2 s3).seq (Cmd.pop s0))).seq
      loop).seq ((Cmd.pop s0).seq (moveStk s1 s0 s3))
  have hcast : 4 + (M + 1) = (4 + M) + 1 := by omega
  let L : Polynomial ℕ := Polynomial.X + Pp
  let argB : Polynomial ℕ := B + L + 2
  let iterB : Polynomial ℕ := Polynomial.C 40 * (B + L + 1) + Ps.comp argB
  let Q : Polynomial ℕ := Polynomial.C 60 * (L + B + 1) + (L + 1) * iterB
  refine ⟨4 + M, cmd.map (Fin.cast hcast), Q, fun a => ?_⟩
  let x := PEnc.enc a
  let b0 := init a
  let ys0 := xs a
  let Lv := L.eval x.length
  let Bv := B.eval x.length
  let iterBv := iterB.eval x.length
  have hpair_len : (PEnc.enc (b0, ys0)).length ≤ Lv := by
    simpa [Lv, L, Polynomial.eval_add, Polynomial.eval_X] using (hcp a).single_len_le
  have hys0_len : (PEnc.enc ys0).length ≤ Lv := by
    simp only [enc_prod_length] at hpair_len; omega
  have hb0_len : (PEnc.enc b0).length ≤ Lv := by
    simp only [enc_prod_length] at hpair_len; omega
  have h01 : s0 ≠ s1 := by simp [s0, s1]
  have h02 : s0 ≠ s2 := by simp [s0, s2]
  have h03 : s0 ≠ s3 := by simp [s0, s3]
  have h04 : s0 ≠ s4 := by simp [s0, s4]
  have h12 : s1 ≠ s2 := by simp [s1, s2]
  have h13 : s1 ≠ s3 := by simp [s1, s3]
  have h14 : s1 ≠ s4 := by simp [s1, s4]
  have h23 : s2 ≠ s3 := by simp [s2, s3]
  have h24 : s2 ≠ s4 := by simp [s2, s4]
  have h34 : s3 ≠ s4 := by simp [s3, s4]
  -- Helper: loop induction over remaining suffix `ys`
  have hloop : ∀ (ys : List γ) (b : β) (S : Stk (Fin (4 + (M + 1)))),
      S s0 = ys.flatMap PEnc.enc ++ [.ket] →
      S s1 = PEnc.enc b →
      (∀ j : Fin (4 + (M + 1)), j ≠ s0 → j ≠ s1 → S j = []) →
      (∀ c ∈ ys, (PEnc.enc c).length ≤ Lv) →
      (∀ k ≤ ys.length, (PEnc.enc ((ys.take k).foldl (fun u v => step (u, v)) b)).length ≤ Bv) →
      ExecIn loop S
        (upd (upd S s0 [.ket]) s1 (PEnc.enc (ys.foldl (fun u v => step (u, v)) b)))
        (ys.length * iterBv + 1) := by
    intro ys
    induction ys with
    | nil =>
      intro b S hs0 hs1 _ _ _
      simp only [List.flatMap_nil, List.nil_append] at hs0
      have hcond : (match (S s0).head? with | some .ket => false | _ => true) = false := by
        rw [hs0]; rfl
      refine (ExecIn.whileTop_false (k := s0)
        (cond := fun o => match o with | some .ket => false | _ => true)
        (body := body) hcond).eq_out ?_ |>.weaken (by simp)
      simp only [List.foldl_nil]
      rw [← hs0, upd_eq_self, ← hs1, upd_eq_self]
    | cons c cs_tl ih =>
      intro b S hs0 hs1 hother hclen hblen
      have hb_le : (PEnc.enc b).length ≤ Bv := by simpa using hblen 0 (Nat.zero_le _)
      have hb'_le : (PEnc.enc (step (b, c))).length ≤ Bv := by
        simpa using hblen 1 (by simp)
      have hc_le : (PEnc.enc c).length ≤ Lv := hclen c (by simp)
      obtain ⟨rc, hrc⟩ := (PEnc.isAtom c).head_bra
      have hcond : (match (S s0).head? with | some .ket => false | _ => true) = true := by
        simp [hs0, hrc]
      have hs0' : S s0 = PEnc.enc c ++ (cs_tl.flatMap PEnc.enc ++ [.ket]) := by
        simpa [List.append_assoc] using hs0
      have hs2 : S s2 = [] := hother s2 h02.symm h12.symm
      have hs3 : S s3 = [] := hother s3 h03.symm h13.symm
      have hs4 : S s4 = [] := hother s4 h04.symm h14.symm
      have b1 : ExecIn (splitAtom s0 s4 s2 s3) S
          (upd (upd S s0 (cs_tl.flatMap PEnc.enc ++ [.ket])) s4 (PEnc.enc c))
          (9 * (PEnc.enc c).length + 10) := by
        simpa [hs4] using splitAtom_exec h04 h02 h03 h24.symm h34.symm h23
          S (PEnc.isAtom c) hs0' hs2 hs3
      let T1 := upd (upd S s0 (cs_tl.flatMap PEnc.enc ++ [.ket])) s4 (PEnc.enc c)
      have b2 : ExecIn (moveStk s1 s4 s3) T1
          (upd (upd T1 s1 []) s4 (PEnc.enc b ++ PEnc.enc c)) (8 * (PEnc.enc b).length + 2) := by
        simpa [T1, hs1, h14, h01.symm] using moveStk_exec h14 h13 h34.symm T1
          (by simp [T1, hs3, h34, h03.symm])
      let T2 := upd (upd T1 s1 []) s4 (PEnc.enc b ++ PEnc.enc c)
      have b3 := wrapBraKet_exec h34.symm T2
        (by simp [T2, T1, hs3, h34, h13.symm, h03.symm])
      let T3 := upd T2 s4 (PEnc.enc (b, c))
      have b3' : ExecIn (wrapBraKet s4 s3) T2 T3
          (8 * ((PEnc.enc b).length + (PEnc.enc c).length) + 4) := by
        simpa [T3, T2, PEnc.enc] using b3
      have b4 : ExecIn (cs'.map (shiftFin 4 M)) T3 (upd T3 s4 (PEnc.enc (step (b, c))))
          (Ps.eval (PEnc.enc (b, c)).length) :=
        callAt (r := 4) (liftCmd_single (le_max_right mp ms) (hcs (b, c))) T3
          (by simp [T3, s4]) (fun j hj => by
            have hne0 : j ≠ s0 := fun h => by subst h; simp [s0] at hj
            have hne1 : j ≠ s1 := fun h => by subst h; simp [s1] at hj
            have hne4 : j ≠ s4 := fun h => by subst h; simp [s4] at hj
            simp [T3, T2, T1, upd_ne _ hne4, upd_ne _ hne1, upd_ne _ hne0, hother j hne0 hne1])
      let T4 := upd T3 s4 (PEnc.enc (step (b, c)))
      have b5 : ExecIn (moveStk s4 s1 s3) T4
          (upd (upd T4 s4 []) s1 (PEnc.enc (step (b, c))))
          (8 * (PEnc.enc (step (b, c))).length + 2) := by
        simpa [T4, T3, T2, h14] using moveStk_exec h14.symm h34.symm h13 T4
          (by simp [T4, T3, T2, T1, hs3, h34, h13.symm, h03.symm])
      let T5 := upd (upd T4 s4 []) s1 (PEnc.enc (step (b, c)))
      have hbody := (((b1.seq b2).seq b3').seq b4).seq b5
      have htl := ih (step (b, c)) T5
        (by simp [T5, T4, T3, T2, T1, s0, s1, s4])
        (by simp [T5])
        (fun j hj0 hj1 => by
          by_cases hj4 : j = s4
          · subst hj4; simp [T5, s1, s4]
          · simp [T5, T4, T3, T2, T1, upd_ne _ hj0, upd_ne _ hj1, upd_ne _ hj4, hother j hj0 hj1])
        (fun u hu => hclen u (by simp [hu]))
        (fun k hk => by simpa using hblen (k + 1) (by simp; omega))
      have harg : (PEnc.enc (b, c)).length ≤ argB.eval x.length := by
        simp only [enc_prod_length, argB, Polynomial.eval_add, Polynomial.eval_ofNat]
        change _ ≤ Bv + Lv + 2; omega
      have hps := poly_eval_mono Ps harg
      refine (ExecIn.whileTop_true hcond hbody htl).eq_out ?_ |>.weaken ?_
      · funext j
        by_cases hj1 : j = s1
        · subst hj1; simp
        · by_cases hj0 : j = s0
          · subst hj0; simp [s0, s1]
          · by_cases hj4 : j = s4
            · subst hj4; simp [T5, hs4, s0, s1, s4]
            · simp [T5, T4, T3, T2, T1, upd_ne _ hj0, upd_ne _ hj1, upd_ne _ hj4]
      · have hiter_eq : iterBv = 40 * (Bv + Lv + 1) + Ps.eval (argB.eval x.length) := by
          simp [iterBv, iterB, Bv, Lv, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_comp]
        have hstep_le : 1 + (9 * (PEnc.enc c).length + 10 + (8 * (PEnc.enc b).length + 2) +
            (8 * ((PEnc.enc b).length + (PEnc.enc c).length) + 4) +
            Ps.eval (PEnc.enc (b, c)).length + (8 * (PEnc.enc (step (b, c))).length + 2)) ≤
            iterBv := by omega
        simp only [List.length_cons, Nat.succ_mul]
        omega
  -- Prologue
  let S0 : Stk (Fin (4 + (M + 1))) := singleStk s0 x
  have e1 : ExecIn (moveStk s0 s4 s3) S0 (upd (upd S0 s0 []) s4 x) (8 * x.length + 2) := by
    simpa [S0, h04.symm] using moveStk_exec h04 h03 h34.symm S0 (singleStk_ne h03.symm x)
  let S1 := upd (upd S0 s0 []) s4 x
  have e2 : ExecIn (cp'.map (shiftFin 4 M)) S1 (upd S1 s4 (PEnc.enc (b0, ys0)))
      (Pp.eval x.length) :=
    callAt (r := 4) (liftCmd_single (le_max_left mp ms) (hcp a)) S1
      (by simp [S1, s4, x]) (fun j hj => by
        have hne0 : j ≠ s0 := fun h => by subst h; simp [s0] at hj
        have hne4 : j ≠ s4 := fun h => by subst h; simp [s4] at hj
        simp [S1, S0, upd_ne _ hne4, upd_ne _ hne0, singleStk_ne hne0])
  let S2 := upd S1 s4 (PEnc.enc (b0, ys0))
  have e3 : ExecIn (moveStk s4 s0 s3) S2
      (upd (upd S2 s4 []) s0 (PEnc.enc (b0, ys0))) (8 * (PEnc.enc (b0, ys0)).length + 2) := by
    simpa [S2, S1, h04] using moveStk_exec h04.symm h34.symm h03 S2
      (by simp [S2, S1, S0, h34, h03.symm])
  let S3 := upd (upd S2 s4 []) s0 (PEnc.enc (b0, ys0))
  have e4 := unwrapBraKet_exec h03 S3
    (PEnc.enc b0 ++ PEnc.enc ys0) (by simp [S3, PEnc.enc, List.append_assoc])
    (by simp [S3, S2, S1, S0, h03.symm, h34])
  let S4 := upd S3 s0 (PEnc.enc b0 ++ PEnc.enc ys0)
  have e5 : ExecIn (splitAtom s0 s1 s2 s3) S4
      (upd (upd S4 s0 (PEnc.enc ys0)) s1 (PEnc.enc b0)) (9 * (PEnc.enc b0).length + 10) := by
    simpa [S4, S3, S2, S1, S0, h01.symm, h14] using
      splitAtom_exec h01 h02 h03 h12 h13 h23
        S4 (PEnc.isAtom b0) (by simp [S4])
        (by simp [S4, S3, S2, S1, S0, h02.symm, h24])
        (by simp [S4, S3, S2, S1, S0, h03.symm, h34])
  let S5 := upd (upd S4 s0 (PEnc.enc ys0)) s1 (PEnc.enc b0)
  have e6 : ExecIn (Cmd.pop s0) S5 (upd S5 s0 (ys0.flatMap PEnc.enc ++ [.ket])) 1 := by
    have : S5 s0 = .bra :: (ys0.flatMap PEnc.enc ++ [.ket]) := by simp [S5, s0, s1]; rfl
    simpa [this] using ExecIn.pop s0 S5
  let S6 := upd S5 s0 (ys0.flatMap PEnc.enc ++ [.ket])
  have e7 := hloop ys0 b0 S6 (by simp [S6]) (by simp [S6, S5, s0, s1])
    (fun j hj0 hj1 => by
      by_cases hj4 : j = s4
      · subst hj4; simp [S6, S5, S4, S3, s0, s1, s4]
      · simp [S6, S5, S4, S3, S2, S1, S0, upd_ne _ hj0, upd_ne _ hj1, upd_ne _ hj4,
          singleStk_ne hj0])
    (fun c hc => (enc_list_mem_le hc).trans hys0_len)
    (fun k hk => hB a k hk)
  let bEnd := ys0.foldl (fun u v => step (u, v)) b0
  have hbEnd_le : (PEnc.enc bEnd).length ≤ Bv := by
    have h := hB a (xs a).length le_rfl
    rw [List.take_length] at h
    exact h
  let S7 := upd (upd S6 s0 [.ket]) s1 (PEnc.enc bEnd)
  have e8 : ExecIn (Cmd.pop s0) S7 (upd S7 s0 []) 1 := by
    have : S7 s0 = [.ket] := by simp [S7, s0, s1]
    simpa [this] using ExecIn.pop s0 S7
  let S8 := upd S7 s0 []
  have e9 : ExecIn (moveStk s1 s0 s3) S8
      (upd (upd S8 s1 []) s0 (PEnc.enc bEnd)) (8 * (PEnc.enc bEnd).length + 2) := by
    simpa [S8, S7, h01.symm] using moveStk_exec h01.symm h13 h03 S8
      (by simp [S8, S7, S6, S5, S4, S3, S2, S1, S0, h03.symm, h13.symm, h34])
  have eall : ExecIn cmd S0 (singleStk s0 (PEnc.enc bEnd)) (Q.eval x.length) := by
    refine ((((((e1.seq e2).seq e3).seq e4).seq (e5.seq e6)).seq e7).seq (e8.seq e9)).eq_out ?_
      |>.weaken ?_
    · funext j
      by_cases hj0 : j = s0
      · subst hj0; simp [S8]
      · by_cases hj1 : j = s1
        · subst hj1; simp [S8, s0, s1]
        · by_cases hj4 : j = s4
          · subst hj4; simp [S8, S7, S6, S5, S4, S3, s0, s1, s4]
          · simp [S8, S7, S6, S5, S4, S3, S2, S1, S0, upd_ne _ hj0, upd_ne _ hj1, upd_ne _ hj4,
              singleStk_ne hj0]
    · have hys_cnt : ys0.length ≤ Lv := (list_length_le_enc ys0).trans hys0_len
      have hmul : ys0.length * iterBv ≤ Lv * iterBv := Nat.mul_le_mul_right _ hys_cnt
      have hLv_eq : Lv = x.length + Pp.eval x.length := by
        simp [Lv, L, Polynomial.eval_add, Polynomial.eval_X]
      have hQ_eq : Q.eval x.length = 60 * (Lv + Bv + 1) + (Lv + 1) * iterBv := by
        simp [Q, Lv, Bv, iterBv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_one]
      have hiter_pos : 1 ≤ iterBv := by
        simp [iterBv, iterB, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_one]; omega
      have hmul2 : (Lv + 1) * iterBv = Lv * iterBv + iterBv := Nat.succ_mul Lv iterBv
      simp only [List.length_append]
      rw [hQ_eq, hmul2]
      omega
  exact castCmd_single hcast (by omega) eall

/-! ### Bit / Int / Rat codec primitives -/

/-- `ℕ → List Bool` via `Computability.encodeNat`. -/
lemma Poly.natToBits : Poly Computability.encodeNat := by
  -- 0 = in, 1 = rev out
  let loop : Cmd (Fin 2) :=
    .whileTop 0 (fun o => match o with | some (.bit _) => true | _ => false)
      (.caseTop 0 .nop fun a =>
        (((Cmd.pop 0).seq (Cmd.push 1 .bra)).seq (Cmd.push 1 a)).seq (Cmd.push 1 .ket))
  let cmd : Cmd (Fin 2) :=
    ((((Cmd.pop 0).seq loop).seq (Cmd.pop 0)).seq (revMove 1 0)).seq (wrapBraKet 0 1)
  have hloop : ∀ (bs : List Bool) (s : Stk (Fin 2)),
      s 0 = bs.map Γ'.bit ++ [.ket] →
      ExecIn loop s
        (upd (upd s 0 [.ket]) 1 ((bs.flatMap (fun b => [.bra, .bit b, .ket])).reverse ++ s 1))
        (6 * bs.length + 1) := by
    intro bs
    induction bs with
    | nil =>
      intro s hs
      simp only [List.map_nil, List.flatMap_nil, List.nil_append] at hs
      refine (ExecIn.whileTop_false (by simp [hs])).eq_out ?_
      funext j; fin_cases j <;> simp [hs]
    | cons b bs ih =>
      intro s hs
      have hp : ExecIn (Cmd.pop 0) s (upd s 0 (bs.map Γ'.bit ++ [.ket])) 1 := by
        simpa [hs] using ExecIn.pop (0 : Fin 2) s
      let u0 := upd s 0 (bs.map Γ'.bit ++ [.ket])
      let u1 := upd u0 1 (.bra :: s 1)
      let u2 := upd u0 1 (.bit b :: .bra :: s 1)
      let u3 := upd u0 1 (.ket :: .bit b :: .bra :: s 1)
      have h1 : ExecIn (Cmd.push 1 .bra) u0 u1 1 := by
        simpa [u0, u1] using ExecIn.push (1 : Fin 2) .bra u0
      have h2 : ExecIn (Cmd.push 1 (.bit b)) u1 u2 1 := by
        simpa [u1, u2, upd_idem] using ExecIn.push (1 : Fin 2) (.bit b) u1
      have h3 : ExecIn (Cmd.push 1 .ket) u2 u3 1 := by
        simpa [u2, u3, upd_idem] using ExecIn.push (1 : Fin 2) .ket u2
      have hbody := ExecIn.caseTop_cons (k := (0 : Fin 2)) (e := .nop)
        (f := fun a => (((Cmd.pop 0).seq (Cmd.push 1 .bra)).seq (Cmd.push 1 a)).seq (Cmd.push 1 .ket))
        (by simpa using hs : s 0 = .bit b :: (bs.map Γ'.bit ++ [.ket]))
        (((hp.seq h1).seq h2).seq h3)
      have htl := ih u3 (by simp [u3, u0])
      refine (ExecIn.whileTop_true (by simp [hs]) hbody htl).eq_out ?_ |>.weaken (by simp; omega)
      funext j; fin_cases j <;> simp [u3, List.append_assoc]
  refine ⟨1, cmd, Polynomial.C 50 * Polynomial.X + Polynomial.C 20, fun n => ?_⟩
  let bs := Computability.encodeNat n
  let S0 : Stk (Fin 2) := singleStk 0 (.bra :: bs.map Γ'.bit ++ [.ket])
  have e1 : ExecIn (Cmd.pop 0) S0 (upd S0 0 (bs.map Γ'.bit ++ [.ket])) 1 := by
    simpa [S0] using ExecIn.pop (0 : Fin 2) S0
  let S1 := upd S0 0 (bs.map Γ'.bit ++ [.ket])
  have e2 := hloop bs S1 (by simp [S1])
  let S2 := upd (upd S1 0 [.ket]) 1 (bs.flatMap (fun b => [.bra, .bit b, .ket])).reverse
  have e2' : ExecIn loop S1 S2 (6 * bs.length + 1) := by simpa [S2, S1, S0] using e2
  have e3 : ExecIn (Cmd.pop 0) S2 (upd S2 0 []) 1 := by
    have : S2 0 = [.ket] := by simp [S2]
    simpa [this] using ExecIn.pop (0 : Fin 2) S2
  let S3 := upd S2 0 []
  have e4 := revMove_exec (src := (1 : Fin 2)) (dst := 0) (by decide) S3
  let S4 := upd (upd S3 1 []) 0 (bs.flatMap (fun b => [.bra, .bit b, .ket]))
  have e4' : ExecIn (revMove 1 0) S3 S4 (4 * (3 * bs.length) + 1) := by
    have hfl : (bs.flatMap (fun b => ([.bra, .bit b, .ket] : List Γ'))).length = 3 * bs.length := by
      induction bs with | nil => rfl | cons _ _ ih => simp [ih]; omega
    simpa [S4, S3, S2, hfl] using e4
  have e5 := wrapBraKet_exec (k := (0 : Fin 2)) (tmp := 1) (by decide) S4 (by simp [S4])
  refine ((((e1.seq e2').seq e3).seq e4').seq e5).eq_out ?_ |>.weaken ?_
  · funext j; fin_cases j <;> simp [S4, S3, S2, S1, S0, bs]; rfl
  · have hfl : (bs.flatMap (fun b => ([.bra, .bit b, .ket] : List Γ'))).length = 3 * bs.length := by
      induction bs with | nil => rfl | cons _ _ ih => simp [ih]; omega
    have hbl : bs.length ≤ (PEnc.enc n).length := by
      change bs.length ≤ (Γ'.bra :: bs.map Γ'.bit ++ [Γ'.ket]).length; simp; omega
    simp [S4, hfl, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

/-- Canonical `List Bool → ℕ` (for `bs` in the image of `encodeNat`). -/
lemma Poly.bitsToNatRaw :
    Poly (fun p : { bs : List Bool // Computability.encodeNat (Computability.decodeNat bs) = bs } =>
      Computability.decodeNat p.1) := by
  let loop : Cmd (Fin 2) :=
    .whileTop 0 (fun o => match o with | some .bra => true | _ => false)
      ((Cmd.pop 0).seq (.caseTop 0 .nop fun a => ((Cmd.pop 0).seq (Cmd.push 1 a)).seq (Cmd.pop 0)))
  let cmd : Cmd (Fin 2) :=
    ((((Cmd.pop 0).seq loop).seq (Cmd.pop 0)).seq (revMove 1 0)).seq (wrapBraKet 0 1)
  have hloop : ∀ (bs : List Bool) (s : Stk (Fin 2)),
      s 0 = bs.flatMap (fun b => ([.bra, .bit b, .ket] : List Γ')) ++ [.ket] →
      ExecIn loop s
        (upd (upd s 0 [.ket]) 1 ((bs.map Γ'.bit).reverse ++ s 1))
        (6 * bs.length + 1) := by
    intro bs
    induction bs with
    | nil =>
      intro s hs
      simp only [List.map_nil, List.flatMap_nil, List.nil_append] at hs
      refine (ExecIn.whileTop_false (by simp [hs])).eq_out ?_
      funext j; fin_cases j <;> simp [hs]
    | cons b bs ih =>
      intro s hs
      let rest := bs.flatMap (fun b => ([.bra, .bit b, .ket] : List Γ')) ++ [.ket]
      have hs' : s 0 = .bra :: .bit b :: .ket :: rest := by simpa [rest] using hs
      have hp1 : ExecIn (Cmd.pop 0) s (upd s 0 (.bit b :: .ket :: rest)) 1 := by
        simpa [hs'] using ExecIn.pop (0 : Fin 2) s
      let t1 := upd s 0 (.bit b :: .ket :: rest)
      have hp2 : ExecIn (Cmd.pop 0) t1 (upd t1 0 (.ket :: rest)) 1 := by
        simpa [t1] using ExecIn.pop (0 : Fin 2) t1
      let t2 := upd t1 0 (.ket :: rest)
      let t3 := upd t2 1 (.bit b :: s 1)
      have hpu : ExecIn (Cmd.push 1 (.bit b)) t2 t3 1 := by
        simpa [t1, t2, t3] using ExecIn.push (1 : Fin 2) (.bit b) t2
      have hp3 : ExecIn (Cmd.pop 0) t3 (upd t3 0 rest) 1 := by
        simpa [t2, t3] using ExecIn.pop (0 : Fin 2) t3
      have hc := ExecIn.caseTop_cons (k := (0 : Fin 2)) (e := .nop)
        (f := fun a => ((Cmd.pop 0).seq (Cmd.push 1 a)).seq (Cmd.pop 0))
        (by simp [t1] : t1 0 = .bit b :: (.ket :: rest)) ((hp2.seq hpu).seq hp3)
      have htl := ih (upd t3 0 rest) (by simp [rest])
      refine (ExecIn.whileTop_true (by simp [hs']) (hp1.seq hc) htl).eq_out ?_
        |>.weaken (by simp; omega)
      funext j; fin_cases j <;> simp [t3, t1, List.append_assoc]
  refine ⟨1, cmd, Polynomial.C 25 * Polynomial.X + Polynomial.C 20, fun ⟨bs, hbs⟩ => ?_⟩
  let S0 : Stk (Fin 2) :=
    singleStk 0 (.bra :: bs.flatMap (fun b => [.bra, .bit b, .ket]) ++ [.ket])
  have e1 : ExecIn (Cmd.pop 0) S0
      (upd S0 0 (bs.flatMap (fun b => [.bra, .bit b, .ket]) ++ [.ket])) 1 := by
    simpa [S0] using ExecIn.pop (0 : Fin 2) S0
  let S1 := upd S0 0 (bs.flatMap (fun b => [.bra, .bit b, .ket]) ++ [.ket])
  have e2 : ExecIn loop S1 (upd (upd S1 0 [.ket]) 1 (bs.map Γ'.bit).reverse) (6 * bs.length + 1) := by
    simpa [S1, S0] using hloop bs S1 (by simp [S1])
  let S2 := upd (upd S1 0 [.ket]) 1 (bs.map Γ'.bit).reverse
  have e3 : ExecIn (Cmd.pop 0) S2 (upd S2 0 []) 1 := by
    have : S2 0 = [.ket] := by simp [S2]
    simpa [this] using ExecIn.pop (0 : Fin 2) S2
  let S3 := upd S2 0 []
  have e4 : ExecIn (revMove 1 0) S3 (upd (upd S3 1 []) 0 (bs.map Γ'.bit)) (4 * bs.length + 1) := by
    simpa [S3, S2] using revMove_exec (src := (1 : Fin 2)) (dst := 0) (by decide) S3
  let S4 := upd (upd S3 1 []) 0 (bs.map Γ'.bit)
  have e5 := wrapBraKet_exec (k := (0 : Fin 2)) (tmp := 1) (by decide) S4 (by simp [S4])
  refine ((((e1.seq e2).seq e3).seq e4).seq e5).eq_out ?_ |>.weaken ?_
  · funext j; fin_cases j <;> simp [S4, S3, S2, S1, S0]
    change .bra :: bs.map Γ'.bit ++ [.ket] =
      .bra :: (Computability.encodeNat (Computability.decodeNat bs)).map Γ'.bit ++ [.ket]
    rw [hbs]
  · have hbl : bs.length ≤ (PEnc.enc bs).length := list_length_le_enc bs
    simp [S4, PEnc.enc, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hbl ⊢
    omega

/-- Unpack `z : ℤ` into `(decide (0 ≤ z), z.natAbs)`. -/
lemma Poly.intUnpack : Poly (fun z : ℤ => (decide (0 ≤ z), z.natAbs)) := by
  let fB : Γ' → Cmd (Fin 2) := fun a =>
    (Cmd.pop 0).seq (pushList 0 [.bra, a, .ket, .bra])
  let cmd : Cmd (Fin 2) :=
    ((Cmd.pop 0).seq (.caseTop 0 .nop fB)).seq (wrapBraKet 0 1)
  refine ⟨1, cmd, Polynomial.C 12 * Polynomial.X + Polynomial.C 60, fun z => ?_⟩
  let sgn := decide (0 ≤ z)
  let m := encodeNatΓ' z.natAbs
  let S0 : Stk (Fin 2) := singleStk 0 (.bra :: .bit sgn :: m ++ [.ket])
  have e1 : ExecIn (Cmd.pop 0) S0 (upd S0 0 (.bit sgn :: (m ++ [.ket]))) 1 := by
    simpa [S0] using ExecIn.pop (0 : Fin 2) S0
  let S1 := upd S0 0 (.bit sgn :: (m ++ [.ket]))
  have hp : ExecIn (Cmd.pop 0) S1 (upd S1 0 (m ++ [.ket])) 1 := by
    simpa [S1] using ExecIn.pop (0 : Fin 2) S1
  have hpu := pushList_exec (0 : Fin 2) [.bra, .bit sgn, .ket, .bra] (upd S1 0 (m ++ [.ket]))
  have e2 := ExecIn.caseTop_cons (k := (0 : Fin 2)) (e := .nop) (f := fB)
    (by simp [S1] : S1 0 = .bit sgn :: (m ++ [.ket])) (hp.seq hpu)
  let S2 := upd S1 0 ([.bra, .bit sgn, .ket, .bra] ++ (m ++ [.ket]))
  have e2' : ExecIn (.caseTop 0 .nop fB) S1 S2 7 := by simpa [S2, upd_idem] using e2
  have e3 := wrapBraKet_exec (k := (0 : Fin 2)) (tmp := 1) (by decide) S2 (by simp [S2, S1, S0])
  refine ((e1.seq e2').seq e3).eq_out ?_ |>.weaken ?_
  · funext j; fin_cases j <;> simp [S2, S1, S0, sgn, m, PEnc.enc, List.append_assoc]
  · have hml : m.length ≤ (PEnc.enc z).length := by
      change m.length ≤ (Γ'.bra :: Γ'.bit sgn :: m ++ [Γ'.ket]).length; simp; omega
    simp [S2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

/-- Pack normalized `(pos, m) : Bool × ℕ` (with `m = 0 → pos = true`) into `ℤ`. -/
lemma Poly.intPackRaw :
    Poly (fun p : { q : Bool × ℕ // q.2 = 0 → q.1 = true } =>
      if p.1.1 then (p.1.2 : ℤ) else -(p.1.2 : ℤ)) := by
  refine ⟨3, splicePairCmd true true [],
    Polynomial.C 50 * Polynomial.X + Polynomial.C 60, fun ⟨⟨pos, m⟩, hp⟩ => ?_⟩
  let z : ℤ := if pos then (m : ℤ) else -(m : ℤ)
  have hz : encodeInt z = .bit pos :: encodeNatΓ' m := by
    cases pos with
    | true => simp [z, encodeInt]
    | false =>
      have hm : m ≠ 0 := fun h => by have := hp h; simp at this
      have hneg : ¬ (0 ≤ -(m : ℤ)) := by omega
      simp [z, encodeInt, hneg, hm]
  have he := splicePairCmd_exec true true [] (PEnc.enc pos) (PEnc.enc m)
    [.bit pos] (encodeNatΓ' m) (PEnc.isAtom pos) rfl rfl
  refine he.eq_out ?_ |>.weaken ?_
  · congr 1
    change .bra :: ([.bit pos] ++ [] ++ encodeNatΓ' m) ++ [.ket] = .bra :: encodeInt z ++ [.ket]
    rw [hz]; rfl
  · simp [PEnc.enc, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega

/-- Unpack `q : ℚ` into `(q.num, q.den)`. -/
lemma Poly.ratUnpack : Poly (fun q : ℚ => (q.num, q.den)) := by
  -- 0 = in, 1 = rev(encodeInt q.num)
  let isComma : Γ' → Bool := fun a => match a with | .comma => true | _ => false
  let cmd : Cmd (Fin 2) :=
    ((((((Cmd.pop 0).seq (revMoveUntil 0 1 isComma)).seq (Cmd.pop 0)).seq
      (pushList 0 [.ket, .bra])).seq (revMove 1 0)).seq (Cmd.push 0 .bra)).seq (wrapBraKet 0 1)
  refine ⟨1, cmd, Polynomial.C 25 * Polynomial.X + Polynomial.C 60, fun q => ?_⟩
  let u := encodeInt q.num
  let v := encodeNatΓ' q.den
  have hu_nc : ∀ a ∈ u, isComma a = false := by
    intro a ha
    simp only [u, encodeInt, encodeNatΓ', List.mem_cons, List.mem_map] at ha
    rcases ha with rfl | ⟨b, _, rfl⟩ <;> rfl
  let S0 : Stk (Fin 2) := singleStk 0 (encodeRat q)
  have hS0 : S0 0 = .bra :: (u ++ .comma :: (v ++ [.ket])) := by
    simp [S0, encodeRat, u, v, List.append_assoc]
  have e1 : ExecIn (Cmd.pop 0) S0 (upd S0 0 (u ++ .comma :: (v ++ [.ket]))) 1 := by
    simpa [hS0] using ExecIn.pop (0 : Fin 2) S0
  let S1 := upd S0 0 (u ++ .comma :: (v ++ [.ket]))
  have e2 : ExecIn (revMoveUntil 0 1 isComma) S1
      (upd (upd S1 0 (.comma :: (v ++ [.ket]))) 1 u.reverse) (4 * u.length + 1) := by
    simpa [S1, S0] using revMoveUntil_exec (src := (0 : Fin 2)) (dst := 1) (by decide)
      isComma u (.comma :: (v ++ [.ket])) S1 (by simp [S1]) hu_nc (by simp [isComma])
  let S2 := upd (upd S1 0 (.comma :: (v ++ [.ket]))) 1 u.reverse
  have e3 : ExecIn (Cmd.pop 0) S2 (upd S2 0 (v ++ [.ket])) 1 := by
    have : S2 0 = .comma :: (v ++ [.ket]) := by simp [S2]
    simpa [this] using ExecIn.pop (0 : Fin 2) S2
  let S3 := upd S2 0 (v ++ [.ket])
  have e4 : ExecIn (pushList 0 [.ket, .bra]) S3 (upd S3 0 (.ket :: .bra :: (v ++ [.ket]))) 3 := by
    simpa [S3, upd_idem] using pushList_exec (0 : Fin 2) [.ket, .bra] S3
  let S4 := upd S3 0 (.ket :: .bra :: (v ++ [.ket]))
  have e5 : ExecIn (revMove 1 0) S4
      (upd (upd S4 1 []) 0 (u ++ .ket :: .bra :: (v ++ [.ket]))) (4 * u.length + 1) := by
    simpa [S4, S3, S2] using revMove_exec (src := (1 : Fin 2)) (dst := 0) (by decide) S4
  let S5 := upd (upd S4 1 []) 0 (u ++ .ket :: .bra :: (v ++ [.ket]))
  have e6 : ExecIn (Cmd.push 0 .bra) S5
      (upd S5 0 (.bra :: (u ++ .ket :: .bra :: (v ++ [.ket])))) 1 := by
    simpa [S5] using ExecIn.push (0 : Fin 2) .bra S5
  let S6 := upd S5 0 (.bra :: (u ++ .ket :: .bra :: (v ++ [.ket])))
  have e7 := wrapBraKet_exec (k := (0 : Fin 2)) (tmp := 1) (by decide) S6 (by simp [S6, S5])
  refine ((((((e1.seq e2).seq e3).seq e4).seq e5).seq e6).seq e7).eq_out ?_ |>.weaken ?_
  · funext j; fin_cases j <;> simp [S6, S5, S4, S3, S2, S1, S0, u, v]
    change _ = .bra :: ((.bra :: u ++ [.ket]) ++ (.bra :: v ++ [.ket])) ++ [.ket]
    simp [u, v, List.append_assoc]
  · have hlen : u.length + v.length ≤ (PEnc.enc q).length := by
      change _ ≤ (encodeRat q).length
      simp [encodeRat, u, v]; omega
    simp [S6, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

/-- Pack reduced `(z, d) : ℤ × ℕ` (`0 < d`, `z.natAbs.Coprime d`) into `(z : ℚ) / d`. -/
lemma Poly.ratPackRaw :
    Poly (fun p : { q : ℤ × ℕ // 0 < q.2 ∧ q.1.natAbs.Coprime q.2 } =>
      (p.1.1 : ℚ) / (p.1.2 : ℚ)) := by
  refine ⟨3, splicePairCmd true true [.comma],
    Polynomial.C 50 * Polynomial.X + Polynomial.C 110, fun ⟨⟨z, d⟩, hd, hcop⟩ => ?_⟩
  let q : ℚ := (z : ℚ) / (d : ℚ)
  have hq : q = ⟨z, d, Nat.ne_of_gt hd, hcop⟩ := by
    have hmk : ((⟨z, d, Nat.ne_of_gt hd, hcop⟩ : ℚ).num : ℚ) /
        ((⟨z, d, Nat.ne_of_gt hd, hcop⟩ : ℚ).den : ℚ) = ⟨z, d, Nat.ne_of_gt hd, hcop⟩ :=
      Rat.num_div_den _
    exact hmk
  have hnum : q.num = z := by rw [hq]
  have hden : q.den = d := by rw [hq]
  have he := splicePairCmd_exec true true [.comma] (PEnc.enc z) (PEnc.enc d)
    (encodeInt z) (encodeNatΓ' d) (PEnc.isAtom z) rfl rfl
  refine he.eq_out ?_ |>.weaken ?_
  · congr 1
    change .bra :: (encodeInt z ++ [.comma] ++ encodeNatΓ' d) ++ [.ket] = encodeRat q
    simp [encodeRat, hnum, hden, List.append_assoc]
  · simp [PEnc.enc, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega

/-! ### Bridge from `Poly` to `Turing.TM2ComputableInPolyTime` -/

lemma Poly.toTM2_sortedToList {β : Type} [PEnc β]
    (eb : FinEncoding (List β)) (hb : eb.Γ = Γ')
    (henc : ∀ ys : List β, (eb.encode ys).map (cast hb) = ys.flatMap PEnc.enc)
    (f : List ℚ → List β) (hf : Poly f) :
    Nonempty (TM2ComputableInPolyTime finEncodingSortedSimplexInput eb
      (fun inp => f (List.ofFn inp.p))) := by
  rcases hf with ⟨m, c, P, hc⟩
  let M := max m 1
  let c' : Cmd (Fin (M + 1)) := liftCmd (le_max_left _ _) c
  let s0 : Fin (M + 1) := 0
  let s1 : Fin (M + 1) := ⟨1, by omega⟩
  have h01 : s0 ≠ s1 := by intro h; simp [s0, s1] at h
  let cmd : Cmd (Fin (M + 1)) := ((wrapBraKet s0 s1).seq c').seq (unwrapBraKet s0 s1)
  let Q : Polynomial ℕ :=
    Polynomial.C 20 * (Polynomial.X + P.comp (Polynomial.X + 2) + 2)
  refine cmd_tm2ComputableInPolyTime finEncodingSortedSimplexInput eb rfl hb
    (fun inp => f (List.ofFn inp.p)) cmd s0 s0 Q fun inp => ?_
  let ps := List.ofFn inp.p
  let x := encodeListRat ps
  let y := (f ps).flatMap PEnc.enc
  have hx_eq : (finEncodingSortedSimplexInput.encode inp).map (cast rfl) = x := by
    have : (cast rfl : Γ' → Γ') = _root_.id := funext fun _ => rfl
    change x.map (cast rfl) = x
    rw [this, List.map_id]
  have hy_eq : (eb.encode (f ps)).map (cast hb) = y := henc (f ps)
  rw [hx_eq, hy_eq]
  have e1 := wrapBraKet_exec h01 (singleStk s0 x) (singleStk_ne h01.symm x)
  have e1' : ExecIn (wrapBraKet s0 s1) (singleStk s0 x) (singleStk s0 (PEnc.enc ps))
      (8 * x.length + 4) := by
    refine e1.eq_out ?_ |>.weaken (by simp)
    funext j
    by_cases hj : j = s0
    · subst hj; simp [x]; rfl
    · simp [upd_ne _ hj, singleStk_ne hj]
  have e2 := liftCmd_single (le_max_left m 1) (hc ps)
  have e3 := unwrapBraKet_exec h01 (singleStk s0 (PEnc.enc (f ps))) y
    (by simp [y]; rfl) (singleStk_ne h01.symm _)
  have e3' : ExecIn (unwrapBraKet s0 s1) (singleStk s0 (PEnc.enc (f ps))) (singleStk s0 y)
      (8 * y.length + 10) := by
    refine e3.eq_out ?_
    funext j
    by_cases hj : j = s0
    · subst hj; simp
    · simp [upd_ne _ hj, singleStk_ne hj]
  have hps_len : (PEnc.enc ps).length = x.length + 2 := by
    change (Γ'.bra :: x ++ [Γ'.ket]).length = _; simp
  have hy_len : y.length ≤ x.length + 2 + P.eval (x.length + 2) := by
    have h := (hc ps).single_len_le
    rw [hps_len] at h
    have : (PEnc.enc (f ps)).length = y.length + 2 := by
      change (Γ'.bra :: y ++ [Γ'.ket]).length = _; simp
    omega
  refine ((e1'.seq e2).seq e3').weaken ?_
  have hin_len : (finEncodingSortedSimplexInput.encode inp).length = x.length := rfl
  rw [hin_len, hps_len]
  simp only [Q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_ofNat]
  omega

lemma Poly.toTM2_listRat (f : List ℚ → List ℚ) (hf : Poly f) :
    Nonempty (TM2ComputableInPolyTime finEncodingSortedSimplexInput finEncodingListRat
      (fun inp => f (List.ofFn inp.p))) :=
  hf.toTM2_sortedToList finEncodingListRat rfl
    (fun ys => by
      change (encodeListRat ys).map (cast rfl) = encodeListRat ys
      rw [show (cast rfl : Γ' → Γ') = _root_.id from funext fun _ => rfl, List.map_id]) f

lemma Poly.toTM2_listRatLP (f : List ℚ → List RatLP) (hf : Poly f) :
    Nonempty (TM2ComputableInPolyTime finEncodingSortedSimplexInput finEncodingListRatLP
      (fun inp => f (List.ofFn inp.p))) :=
  hf.toTM2_sortedToList finEncodingListRatLP rfl
    (fun ys => by
      change (encodeListRatLP ys).map (cast rfl) = encodeListRatLP ys
      rw [show (cast rfl : Γ' → Γ') = _root_.id from funext fun _ => rfl, List.map_id]) f

end UL.Proof_clm_d_finite_lp.Race4
