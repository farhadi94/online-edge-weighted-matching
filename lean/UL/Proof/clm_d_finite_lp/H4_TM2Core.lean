import Mathlib
import UL.Stmt.clm_d_finite_lp

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace UL.Proof_clm_d_finite_lp

open Computability Turing

section FNodeMachine

variable {K : Type} [Fintype K] [DecidableEq K]

/-- Low-level multi-stack instructions over alphabet `Computability.Γ'`. -/
inductive FNode (K : Type) where
  | halt
  | goto (next : ℕ)
  | push (k : K) (a : Γ') (next : ℕ)
  | pop (k : K) (next : ℕ)
  | branch (k : K) (onEmpty : ℕ) (onSym : Γ' → ℕ)

/-- Stack configuration on `K` stacks over `Γ'`. -/
abbrev Stk (K : Type) := K → List Γ'

/-- Update stack `k` with `l`. -/
abbrev upd {K : Type} [DecidableEq K] (s : Stk K) (k : K) (l : List Γ') : Stk K :=
  Function.update s k l

@[simp] lemma upd_self {K : Type} [DecidableEq K] (s : Stk K) (k : K) (l : List Γ') :
    upd s k l k = l := Function.update_self k l s

@[simp] lemma upd_ne {K : Type} [DecidableEq K] (s : Stk K) {k k' : K} (h : k' ≠ k)
    (l : List Γ') : upd s k l k' = s k' := Function.update_of_ne h l s

/-- One step of `FNode` execution on `(pc, stk)`. Returns `none` at `.halt` or out-of-bounds `pc`. -/
def fstep (nodes : List (FNode K)) (cfg : Option ℕ × Stk K) : Option (Option ℕ × Stk K) :=
  match cfg.1 with
  | none => none
  | some pc =>
    match nodes[pc]? with
    | none => none
    | some .halt => some (none, cfg.2)
    | some (.goto nxt) => some (some nxt, cfg.2)
    | some (.push k a nxt) => some (some nxt, upd cfg.2 k (a :: cfg.2 k))
    | some (.pop k nxt) => some (some nxt, upd cfg.2 k (cfg.2 k).tail)
    | some (.branch k onE onS) =>
      let nxt := match (cfg.2 k).head? with | none => onE | some a => onS a
      some (some nxt, cfg.2)

private def branchΓ'Stmt {Λ : Type} (onBlank onB0 onB1 onBra onKet onComma : Λ) :
    TM2.Stmt (fun _ : K => Γ') Λ (Option Γ') :=
  .branch (fun v => match v with | some .blank => true | _ => false)
    (.load (fun _ => none) (.goto fun _ => onBlank))
    (.branch (fun v => match v with | some (.bit false) => true | _ => false)
      (.load (fun _ => none) (.goto fun _ => onB0))
      (.branch (fun v => match v with | some (.bit true) => true | _ => false)
        (.load (fun _ => none) (.goto fun _ => onB1))
        (.branch (fun v => match v with | some .bra => true | _ => false)
          (.load (fun _ => none) (.goto fun _ => onBra))
          (.branch (fun v => match v with | some .ket => true | _ => false)
            (.load (fun _ => none) (.goto fun _ => onKet))
            (.load (fun _ => none) (.goto fun _ => onComma))))))

private def clampFin (n : ℕ) (hn : 0 < n) (idx : ℕ) : Fin n :=
  if h : idx < n then ⟨idx, h⟩ else ⟨0, hn⟩

private def nodeToStmt (n : ℕ) (hn : 0 < n) :
    FNode K → TM2.Stmt (fun _ : K => Γ') (Fin n) (Option Γ')
  | .halt => .halt
  | .goto nxt => .goto (fun _ => clampFin n hn nxt)
  | .push k a nxt => .push k (fun _ => a) (.goto (fun _ => clampFin n hn nxt))
  | .pop k nxt => .pop k (fun _ _ => none) (.goto (fun _ => clampFin n hn nxt))
  | .branch k onE onS =>
    .peek k (fun _ o => o)
      (.branch (fun v => v.isNone)
        (.load (fun _ => none) (.goto fun _ => clampFin n hn onE))
        (branchΓ'Stmt
          (clampFin n hn (onS .blank))
          (clampFin n hn (onS (.bit false)))
          (clampFin n hn (onS (.bit true)))
          (clampFin n hn (onS .bra))
          (clampFin n hn (onS .ket))
          (clampFin n hn (onS .comma))))

/-- Compile a nonempty `List (FNode K)` into a Mathlib `Turing.FinTM2`. -/
def compileFNodes (nodes : List (FNode K)) (hne : 0 < nodes.length) (k₀ k₁ : K) : FinTM2 where
  K := K
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := k₀
  k₁ := k₁
  Γ _ := Γ'
  Λ := Fin nodes.length
  main := ⟨0, hne⟩
  ΛFin := inferInstance
  σ := Option Γ'
  initialState := none
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m l := nodeToStmt nodes.length hne (nodes[l.1]'l.2)

private def liftFCfg (nodes : List (FNode K)) (hne : 0 < nodes.length) (k₀ k₁ : K)
    (pc : Option ℕ) (s : Stk K) : (compileFNodes nodes hne k₀ k₁).Cfg :=
  ⟨pc.map (clampFin nodes.length hne), none, s⟩

private lemma branchΓ'Stmt_eval {Λ : Type} (onBlank onB0 onB1 onBra onKet onComma : Λ)
    (a : Γ') (stk : Stk K) :
    TM2.stepAux (branchΓ'Stmt (K := K) onBlank onB0 onB1 onBra onKet onComma) (some a) stk =
      ⟨some (match a with
        | .blank => onBlank
        | .bit false => onB0
        | .bit true => onB1
        | .bra => onBra
        | .ket => onKet
        | .comma => onComma), none, stk⟩ := by
  cases a with
  | blank => rfl
  | bit b => cases b <;> rfl
  | bra => rfl
  | ket => rfl
  | comma => rfl

private lemma fstep_sim (nodes : List (FNode K)) (hne : 0 < nodes.length) (k₀ k₁ : K)
    (pc : ℕ) (hpc : pc < nodes.length) (s : Stk K) {pc' : Option ℕ} {s' : Stk K}
    (hbound : ∀ nxt, pc' = some nxt → nxt < nodes.length)
    (hf : fstep nodes (some pc, s) = some (pc', s')) :
    (compileFNodes nodes hne k₀ k₁).step (liftFCfg nodes hne k₀ k₁ (some pc) s) =
      some (liftFCfg nodes hne k₀ k₁ pc' s') := by
  simp only [fstep, List.getElem?_eq_getElem hpc] at hf
  simp only [FinTM2.step, compileFNodes, liftFCfg, Option.map_some, clampFin, hpc, ↓reduceDIte]
  rw [TM2.step]
  dsimp only
  cases hnd : nodes[pc] with
  | halt =>
    rw [hnd] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf
    rcases hf with ⟨rfl, rfl⟩
    rfl
  | goto nxt =>
    rw [hnd] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf
    rcases hf with ⟨rfl, rfl⟩
    have hnxt := hbound nxt rfl
    simp [nodeToStmt, TM2.stepAux, clampFin, hnxt]
  | push k a nxt =>
    rw [hnd] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf
    rcases hf with ⟨rfl, rfl⟩
    have hnxt := hbound nxt rfl
    simp [nodeToStmt, TM2.stepAux, clampFin, hnxt, upd]
  | pop k nxt =>
    rw [hnd] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf
    rcases hf with ⟨rfl, rfl⟩
    have hnxt := hbound nxt rfl
    simp [nodeToStmt, TM2.stepAux, clampFin, hnxt, upd]
  | branch k' onE' onS' =>
    rw [hnd] at hf
    dsimp only at hf
    cases hhead : (s k').head? with
    | none =>
      rw [hhead] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf
      rcases hf with ⟨rfl, rfl⟩
      have hnxt := hbound onE' rfl
      simp [nodeToStmt, TM2.stepAux, hhead, clampFin, hnxt]
    | some a =>
      rw [hhead] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf
      rcases hf with ⟨rfl, rfl⟩
      have hnxt := hbound (onS' a) rfl
      simp only [nodeToStmt, TM2.stepAux, hhead, Option.isNone_some, Bool.false_eq_true, cond_false]
      rw [branchΓ'Stmt_eval]
      cases a with
      | bit b => cases b <;> simp [clampFin, hnxt]
      | _ => simp [clampFin, hnxt]

/-- Multi-step bounded execution of `FNode` list staying within `[0, nodes.length)`. -/
inductive FRun (nodes : List (FNode K)) : Option ℕ × Stk K → Option ℕ × Stk K → ℕ → Prop where
  | refl (c : Option ℕ × Stk K) : FRun nodes c c 0
  | step {pc : ℕ} {s : Stk K} {pc₁ : Option ℕ} {s₁ : Stk K} {c₂ : Option ℕ × Stk K} {t : ℕ}
      (hpc : pc < nodes.length)
      (hstep : fstep nodes (some pc, s) = some (pc₁, s₁))
      (hb : ∀ n, pc₁ = some n → n < nodes.length)
      (hrest : FRun nodes (pc₁, s₁) c₂ t) :
      FRun nodes (some pc, s) c₂ (t + 1)

lemma FRun.trans {nodes : List (FNode K)} {c₁ c₂ c₃ : Option ℕ × Stk K} {t₁ t₂ : ℕ}
    (h₁ : FRun nodes c₁ c₂ t₁) (h₂ : FRun nodes c₂ c₃ t₂) : FRun nodes c₁ c₃ (t₁ + t₂) := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hpc hstep hb _ ih =>
    simpa [Nat.add_assoc, Nat.add_comm] using FRun.step hpc hstep hb (ih h₂)

/-- Bounded multi-step execution of `FNode` list staying within `[0, nodes.length)`. -/
def FReachesIn (nodes : List (FNode K)) (c₁ c₂ : Option ℕ × Stk K) (m : ℕ) : Prop :=
  ∃ t ≤ m, FRun nodes c₁ c₂ t

lemma FReachesIn.refl {nodes : List (FNode K)} (c : Option ℕ × Stk K) :
    FReachesIn nodes c c 0 :=
  ⟨0, le_rfl, FRun.refl c⟩

lemma FReachesIn.weaken {nodes : List (FNode K)} {c₁ c₂ : Option ℕ × Stk K} {m₁ m₂ : ℕ}
    (h : FReachesIn nodes c₁ c₂ m₁) (hle : m₁ ≤ m₂) : FReachesIn nodes c₁ c₂ m₂ :=
  let ⟨t, ht, hr⟩ := h
  ⟨t, ht.trans hle, hr⟩

lemma FReachesIn.trans {nodes : List (FNode K)} {c₁ c₂ c₃ : Option ℕ × Stk K} {m₁ m₂ : ℕ}
    (h₁ : FReachesIn nodes c₁ c₂ m₁) (h₂ : FReachesIn nodes c₂ c₃ m₂) :
    FReachesIn nodes c₁ c₃ (m₁ + m₂) :=
  let ⟨t₁, ht₁, hr₁⟩ := h₁
  let ⟨t₂, ht₂, hr₂⟩ := h₂
  ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, hr₁.trans hr₂⟩

lemma fRun_to_evalsToInTime (nodes : List (FNode K)) (hne : 0 < nodes.length) (k₀ k₁ : K)
    {s₀ s₁ : Stk K} {m : ℕ}
    (hrun : FReachesIn nodes (some 0, s₀) (none, s₁) m) :
    Nonempty (EvalsToInTime (compileFNodes nodes hne k₀ k₁).step
      (liftFCfg nodes hne k₀ k₁ (some 0) s₀)
      (some (liftFCfg nodes hne k₀ k₁ none s₁)) m) := by
  rcases hrun with ⟨t, ht, hrun⟩
  have hiter : ∀ {c₁ c₂ : Option ℕ × Stk K} {t' : ℕ},
      FRun nodes c₁ c₂ t' →
      (flip bind (compileFNodes nodes hne k₀ k₁).step)^[t']
        (some (liftFCfg nodes hne k₀ k₁ c₁.1 c₁.2)) =
        some (liftFCfg nodes hne k₀ k₁ c₂.1 c₂.2) := by
    intro c₁ c₂ t' hr
    induction hr with
    | refl _ => rfl
    | @step pc s pc₁ s₁ c₂ t'' hpc hstep hb _ ih =>
      rw [Function.iterate_succ_apply]
      have hs := fstep_sim nodes hne k₀ k₁ pc hpc s hb hstep
      change (flip bind (compileFNodes nodes hne k₀ k₁).step)^[t'']
        ((compileFNodes nodes hne k₀ k₁).step (liftFCfg nodes hne k₀ k₁ (some pc) s)) = _
      rw [hs]
      exact ih
  exact ⟨⟨⟨t, hiter hrun⟩, ht⟩⟩

end FNodeMachine

section CmdAndFlow

variable {K : Type} [Fintype K] [DecidableEq K]

/-- Structured imperative stack-machine commands over `K` stacks of `Γ'`. -/
inductive Cmd (K : Type) where
  | nop
  | push (k : K) (a : Γ')
  | pop (k : K)
  | seq (c₁ c₂ : Cmd K)
  | caseTop (k : K) (onEmpty : Cmd K) (onSym : Γ' → Cmd K)
  | whileTop (k : K) (cond : Option Γ' → Bool) (body : Cmd K)

/-- Exact compiled node count of a `Cmd K`. -/
def cLen : Cmd K → ℕ
  | .nop => 1
  | .push _ _ => 1
  | .pop _ => 1
  | .seq c₁ c₂ => cLen c₁ + cLen c₂
  | .caseTop _ e f =>
    1 + cLen e + cLen (f .blank) + cLen (f (.bit false)) + cLen (f (.bit true)) +
      cLen (f .bra) + cLen (f .ket) + cLen (f .comma)
  | .whileTop _ _ body => 1 + cLen body

lemma cLen_pos (c : Cmd K) : 0 < cLen c := by
  induction c with
  | nop | push _ _ | pop _ => exact Nat.one_pos
  | seq c₁ c₂ ih₁ _ => simp only [cLen]; omega
  | caseTop _ e f ihe _ => simp only [cLen]; omega
  | whileTop _ _ body _ => simp only [cLen]; omega

/-- Big-step operational semantics of `Cmd K` counting exact `FNode` steps. -/
inductive Exec : Cmd K → Stk K → Stk K → ℕ → Prop where
  | nop (s : Stk K) : Exec .nop s s 1
  | push (k : K) (a : Γ') (s : Stk K) : Exec (.push k a) s (upd s k (a :: s k)) 1
  | pop (k : K) (s : Stk K) : Exec (.pop k) s (upd s k (s k).tail) 1
  | seq {c₁ c₂ : Cmd K} {s₁ s₂ s₃ : Stk K} {t₁ t₂ : ℕ}
      (h₁ : Exec c₁ s₁ s₂ t₁) (h₂ : Exec c₂ s₂ s₃ t₂) :
      Exec (.seq c₁ c₂) s₁ s₃ (t₁ + t₂)
  | caseTop_nil {k : K} {e : Cmd K} {f : Γ' → Cmd K} {s s' : Stk K} {t : ℕ}
      (hk : s k = []) (he : Exec e s s' t) :
      Exec (.caseTop k e f) s s' (1 + t)
  | caseTop_cons {k : K} {e : Cmd K} {f : Γ' → Cmd K} {a : Γ'} {rest : List Γ'}
      {s s' : Stk K} {t : ℕ} (hk : s k = a :: rest) (hf : Exec (f a) s s' t) :
      Exec (.caseTop k e f) s s' (1 + t)
  | whileTop_false {k : K} {cond : Option Γ' → Bool} {body : Cmd K} {s : Stk K}
      (hcond : cond (s k).head? = false) :
      Exec (.whileTop k cond body) s s 1
  | whileTop_true {k : K} {cond : Option Γ' → Bool} {body : Cmd K} {s₁ s₂ s₃ : Stk K}
      {t₁ t₂ : ℕ} (hcond : cond (s₁ k).head? = true)
      (hbody : Exec body s₁ s₂ t₁) (hrest : Exec (.whileTop k cond body) s₂ s₃ t₂) :
      Exec (.whileTop k cond body) s₁ s₃ (1 + t₁ + t₂)

/-- Big-step bounded execution for `Cmd K`. -/
def ExecIn (c : Cmd K) (s s' : Stk K) (m : ℕ) : Prop :=
  ∃ t ≤ m, Exec c s s' t

lemma ExecIn.weaken {c : Cmd K} {s s' : Stk K} {m₁ m₂ : ℕ} (h : ExecIn c s s' m₁)
    (hle : m₁ ≤ m₂) : ExecIn c s s' m₂ :=
  let ⟨t, ht, he⟩ := h
  ⟨t, ht.trans hle, he⟩

lemma ExecIn.seq {c₁ c₂ : Cmd K} {s₁ s₂ s₃ : Stk K} {m₁ m₂ : ℕ}
    (h₁ : ExecIn c₁ s₁ s₂ m₁) (h₂ : ExecIn c₂ s₂ s₃ m₂) :
    ExecIn (.seq c₁ c₂) s₁ s₃ (m₁ + m₂) :=
  let ⟨t₁, ht₁, he₁⟩ := h₁
  let ⟨t₂, ht₂, he₂⟩ := h₂
  ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, Exec.seq he₁ he₂⟩

lemma ExecIn.eq_out {c : Cmd K} {s s₁ s₂ : Stk K} {m : ℕ}
    (h : ExecIn c s s₁ m) (heq : s₁ = s₂) : ExecIn c s s₂ m :=
  heq ▸ h

/-- Compile `Cmd K` placed at `[start, start + cLen c)` with exit target `exitPc`. -/
def compileCmd (start exitPc : ℕ) : Cmd K → List (FNode K)
  | .nop => [.goto exitPc]
  | .push k a => [.push k a exitPc]
  | .pop k => [.pop k exitPc]
  | .seq c₁ c₂ =>
    compileCmd start (start + cLen c₁) c₁ ++ compileCmd (start + cLen c₁) exitPc c₂
  | .caseTop k e f =>
    let p0 := start + 1
    let p1 := p0 + cLen e
    let p2 := p1 + cLen (f .blank)
    let p3 := p2 + cLen (f (.bit false))
    let p4 := p3 + cLen (f (.bit true))
    let p5 := p4 + cLen (f .bra)
    let p6 := p5 + cLen (f .ket)
    let head : FNode K := .branch k p0 (fun a => match a with
      | .blank => p1
      | .bit false => p2
      | .bit true => p3
      | .bra => p4
      | .ket => p5
      | .comma => p6)
    [head] ++ compileCmd p0 exitPc e ++ compileCmd p1 exitPc (f .blank) ++
      compileCmd p2 exitPc (f (.bit false)) ++ compileCmd p3 exitPc (f (.bit true)) ++
      compileCmd p4 exitPc (f .bra) ++ compileCmd p5 exitPc (f .ket) ++
      compileCmd p6 exitPc (f .comma)
  | .whileTop k cond body =>
    let head : FNode K := .branch k
      (if cond none then start + 1 else exitPc)
      (fun a => if cond (some a) then start + 1 else exitPc)
    [head] ++ compileCmd (start + 1) start body

lemma compileCmd_length (start exitPc : ℕ) (c : Cmd K) :
    (compileCmd start exitPc c).length = cLen c := by
  induction c generalizing start exitPc with
  | nop | push _ _ | pop _ => rfl
  | seq c₁ c₂ ih₁ ih₂ =>
    simp only [compileCmd, cLen, List.length_append, ih₁, ih₂]
  | caseTop k e f ihe ihf =>
    simp only [compileCmd, cLen, List.length_append, List.length_singleton,
      ihe, ihf .blank, ihf (.bit false), ihf (.bit true), ihf .bra, ihf .ket, ihf .comma]
    try omega
  | whileTop k cond body ih =>
    simp only [compileCmd, cLen, List.length_append, List.length_singleton, ih]

/-- `sub` appears verbatim at offset `start` inside `nodes`. -/
def SliceAt (nodes sub : List (FNode K)) (start : ℕ) : Prop :=
  start + sub.length ≤ nodes.length ∧ ∀ i < sub.length, nodes[start + i]? = sub[i]?

lemma SliceAt.get {nodes sub : List (FNode K)} {start : ℕ} (hs : SliceAt nodes sub start)
    {i : ℕ} (hi : i < sub.length) : nodes[start + i]? = sub[i]? :=
  hs.2 i hi

lemma SliceAt.left {nodes l₁ l₂ : List (FNode K)} {start : ℕ}
    (hs : SliceAt nodes (l₁ ++ l₂) start) : SliceAt nodes l₁ start := by
  refine ⟨by have := hs.1; simp only [List.length_append] at this; omega, fun i hi => ?_⟩
  have h := hs.2 i (by simp only [List.length_append]; omega)
  rwa [List.getElem?_append_left hi] at h

lemma SliceAt.right {nodes l₁ l₂ : List (FNode K)} {start : ℕ}
    (hs : SliceAt nodes (l₁ ++ l₂) start) : SliceAt nodes l₂ (start + l₁.length) := by
  refine ⟨by have := hs.1; simp only [List.length_append] at this; omega, fun i hi => ?_⟩
  have h := hs.2 (l₁.length + i) (by simp only [List.length_append]; omega)
  have hadd : start + (l₁.length + i) = (start + l₁.length) + i := by omega
  rw [← hadd, h, List.getElem?_append_right (Nat.le_add_right _ _)]
  simp

lemma compileCmd_reaches (nodes : List (FNode K)) :
    ∀ {c : Cmd K} {s s' : Stk K} {t : ℕ}, Exec c s s' t →
      ∀ {start exitPc : ℕ},
        SliceAt nodes (compileCmd start exitPc c) start →
        exitPc < nodes.length →
        FRun nodes (some start, s) (some exitPc, s') t := by
  intro c s s' t hex
  induction hex with
  | nop s =>
    intro start exitPc hs hexit
    have hnd := hs.get (i := 0) (by simp [compileCmd])
    simp only [Nat.add_zero, compileCmd, List.getElem?_cons_zero] at hnd
    have hlt : start < nodes.length := by have := hs.1; simp [compileCmd] at this; omega
    refine FRun.step hlt ?_ (fun _ h => by cases h; exact hexit) (FRun.refl _)
    simp [fstep, hnd]
  | push k a s =>
    intro start exitPc hs hexit
    have hnd := hs.get (i := 0) (by simp [compileCmd])
    simp only [Nat.add_zero, compileCmd, List.getElem?_cons_zero] at hnd
    have hlt : start < nodes.length := by have := hs.1; simp [compileCmd] at this; omega
    refine FRun.step hlt ?_ (fun _ h => by cases h; exact hexit) (FRun.refl _)
    simp [fstep, hnd]
  | pop k s =>
    intro start exitPc hs hexit
    have hnd := hs.get (i := 0) (by simp [compileCmd])
    simp only [Nat.add_zero, compileCmd, List.getElem?_cons_zero] at hnd
    have hlt : start < nodes.length := by have := hs.1; simp [compileCmd] at this; omega
    refine FRun.step hlt ?_ (fun _ h => by cases h; exact hexit) (FRun.refl _)
    simp [fstep, hnd]
  | @seq c₁ c₂ s₁ s₂ s₃ t₁ t₂ h₁ h₂ ih₁ ih₂ =>
    intro start exitPc hs hexit
    simp only [compileCmd] at hs
    have hs₁ := hs.left
    have hs₂ := hs.right
    rw [compileCmd_length] at hs₂
    have hmid : start + cLen c₁ < nodes.length := by
      have := hs₂.1
      have hc2 := cLen_pos c₂
      rw [compileCmd_length] at this
      omega
    exact (ih₁ hs₁ hmid).trans (ih₂ hs₂ hexit)
  | @caseTop_nil k e f s s' t hk he ihe =>
    intro start exitPc hs hexit
    simp only [compileCmd, List.append_assoc] at hs
    have hnd := hs.left.get (i := 0) (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero] at hnd
    have hlt : start < nodes.length := by have := hs.1; simp [List.length_append] at this; omega
    have hse : SliceAt nodes (compileCmd (start + 1) exitPc e) (start + 1) := by
      have hr := hs.right.left
      simpa using hr
    have hp0 : start + 1 < nodes.length := by
      have := hse.1; rw [compileCmd_length] at this; have := cLen_pos e; omega
    rw [Nat.add_comm 1 t]
    refine FRun.step hlt ?_ (fun _ h => by cases h; exact hp0) (ihe hse hexit)
    simp [fstep, hnd, hk]
  | @caseTop_cons k e f a rest s s' t hk hf ihf =>
    intro start exitPc hs hexit
    simp only [compileCmd, List.append_assoc] at hs
    have hnd := hs.left.get (i := 0) (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero] at hnd
    have hlt : start < nodes.length := by have := hs.1; simp [List.length_append] at this; omega
    have h1 := hs.right
    simp only [List.length_singleton] at h1
    have h_e := h1.left
    have h_r1 := h1.right; rw [compileCmd_length] at h_r1
    have h_bl := h_r1.left
    have h_r2 := h_r1.right; rw [compileCmd_length] at h_r2
    have h_b0 := h_r2.left
    have h_r3 := h_r2.right; rw [compileCmd_length] at h_r3
    have h_b1 := h_r3.left
    have h_r4 := h_r3.right; rw [compileCmd_length] at h_r4
    have h_br := h_r4.left
    have h_r5 := h_r4.right; rw [compileCmd_length] at h_r5
    have h_kt := h_r5.left
    have h_cm := h_r5.right; rw [compileCmd_length] at h_cm
    cases a with
    | blank =>
      have hp : start + 1 + cLen e < nodes.length := by
        have := h_bl.1; rw [compileCmd_length] at this; have := cLen_pos (f .blank); omega
      rw [Nat.add_comm 1 t]
      refine FRun.step hlt ?_ (fun _ h => by cases h; exact hp) (ihf h_bl hexit)
      simp [fstep, hnd, hk]
    | bit b =>
      cases b with
      | false =>
        have hp : start + 1 + cLen e + cLen (f .blank) < nodes.length := by
          have := h_b0.1; rw [compileCmd_length] at this; have := cLen_pos (f (.bit false)); omega
        rw [Nat.add_comm 1 t]
        refine FRun.step hlt ?_ (fun _ h => by cases h; exact hp) (ihf h_b0 hexit)
        simp [fstep, hnd, hk]
      | true =>
        have hp : start + 1 + cLen e + cLen (f .blank) + cLen (f (.bit false)) < nodes.length := by
          have := h_b1.1; rw [compileCmd_length] at this; have := cLen_pos (f (.bit true)); omega
        rw [Nat.add_comm 1 t]
        refine FRun.step hlt ?_ (fun _ h => by cases h; exact hp) (ihf h_b1 hexit)
        simp [fstep, hnd, hk]
    | bra =>
      have hp : start + 1 + cLen e + cLen (f .blank) + cLen (f (.bit false)) + cLen (f (.bit true)) < nodes.length := by
        have := h_br.1; rw [compileCmd_length] at this; have := cLen_pos (f .bra); omega
      rw [Nat.add_comm 1 t]
      refine FRun.step hlt ?_ (fun _ h => by cases h; exact hp) (ihf h_br hexit)
      simp [fstep, hnd, hk]
    | ket =>
      have hp : start + 1 + cLen e + cLen (f .blank) + cLen (f (.bit false)) + cLen (f (.bit true)) + cLen (f .bra) < nodes.length := by
        have := h_kt.1; rw [compileCmd_length] at this; have := cLen_pos (f .ket); omega
      rw [Nat.add_comm 1 t]
      refine FRun.step hlt ?_ (fun _ h => by cases h; exact hp) (ihf h_kt hexit)
      simp [fstep, hnd, hk]
    | comma =>
      have hp : start + 1 + cLen e + cLen (f .blank) + cLen (f (.bit false)) + cLen (f (.bit true)) + cLen (f .bra) + cLen (f .ket) < nodes.length := by
        have := h_cm.1; rw [compileCmd_length] at this; have := cLen_pos (f .comma); omega
      rw [Nat.add_comm 1 t]
      refine FRun.step hlt ?_ (fun _ h => by cases h; exact hp) (ihf h_cm hexit)
      simp [fstep, hnd, hk]
  | @whileTop_false k cond body s hcond =>
    intro start exitPc hs hexit
    simp only [compileCmd] at hs
    have hnd := hs.left.get (i := 0) (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero] at hnd
    have hlt : start < nodes.length := by have := hs.1; simp [List.length_append] at this; omega
    refine FRun.step hlt ?_ (fun _ h => by cases h; exact hexit) (FRun.refl _)
    cases hh : (s k).head? with
    | none => simp [fstep, hnd, hh, (hh ▸ hcond)]
    | some a => simp [fstep, hnd, hh, (hh ▸ hcond)]
  | @whileTop_true k cond body s₁ s₂ s₃ t₁ t₂ hcond hbody hrest ihb ihr =>
    intro start exitPc hs hexit
    have hs' := hs
    simp only [compileCmd] at hs
    have hnd := hs.left.get (i := 0) (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero] at hnd
    have hlt : start < nodes.length := by have := hs.1; simp [List.length_append] at this; omega
    have hbody_slice : SliceAt nodes (compileCmd (start + 1) start body) (start + 1) := by
      simpa using hs.right
    have hp1 : start + 1 < nodes.length := by
      have := hbody_slice.1; rw [compileCmd_length] at this; have := cLen_pos body; omega
    have hr1 : FRun nodes (some (start + 1), s₁) (some start, s₂) t₁ := ihb hbody_slice hlt
    have hr2 : FRun nodes (some start, s₂) (some exitPc, s₃) t₂ := ihr hs' hexit
    have hstep : fstep nodes (some start, s₁) = some (some (start + 1), s₁) := by
      cases hh : (s₁ k).head? with
      | none => simp [fstep, hnd, hh, (hh ▸ hcond)]
      | some a => simp [fstep, hnd, hh, (hh ▸ hcond)]
    rw [show 1 + t₁ + t₂ = (t₁ + t₂) + 1 by omega]
    exact FRun.step hlt hstep (fun _ h => by cases h; exact hp1) (hr1.trans hr2)

/-- Block exit jump in a `FlowProg`. -/
inductive Exit (K : Type) where
  | halt
  | goto (target : ℕ)
  | branch (k : K) (onEmpty : ℕ) (onSym : Γ' → ℕ)

/-- A labelled basic block: a `Cmd K` body followed by an `Exit K` terminator. -/
structure Block (K : Type) where
  body : Cmd K
  exit : Exit K

/-- Start PC offsets of each block in a `List (Block K)`. -/
def blockStarts : List (Block K) → ℕ → List ℕ
  | [], _ => []
  | b :: bs, acc => acc :: blockStarts bs (acc + cLen b.body + 1)

lemma blockStarts_length (bs : List (Block K)) (acc : ℕ) :
    (blockStarts bs acc).length = bs.length := by
  induction bs generalizing acc with
  | nil => rfl
  | cons _ _ ih => simp [blockStarts, ih]

private def exitNode (starts : List ℕ) : Exit K → FNode K
  | .halt => .halt
  | .goto target => .goto (starts.getD target 0)
  | .branch k onE onS => .branch k (starts.getD onE 0) (fun a => starts.getD (onS a) 0)

private def compileBlocksAux (starts : List ℕ) : List (Block K) → ℕ → List (FNode K)
  | [], _ => []
  | b :: bs, acc =>
    compileCmd acc (acc + cLen b.body) b.body ++ [exitNode starts b.exit] ++
      compileBlocksAux starts bs (acc + cLen b.body + 1)

/-- Compile a `List (Block K)` into a flat `List (FNode K)`. -/
def compileBlocks (bs : List (Block K)) : List (FNode K) :=
  compileBlocksAux (blockStarts bs 0) bs 0

lemma compileBlocksAux_length (starts : List ℕ) (bs : List (Block K)) (acc : ℕ) :
    (compileBlocksAux starts bs acc).length =
      (bs.map (fun b => cLen b.body + 1)).sum := by
  induction bs generalizing acc with
  | nil => simp [compileBlocksAux]
  | cons b bs ih =>
    simp only [compileBlocksAux, List.length_append, List.length_singleton,
      compileCmd_length, List.map_cons, List.sum_cons, ih]
    try omega

end CmdAndFlow

section BlockSim

variable {K : Type} [Fintype K] [DecidableEq K]

private lemma blockStarts_lt_total (bs : List (Block K)) (acc : ℕ) :
    ∀ {i : ℕ} (hi : i < bs.length),
      (blockStarts bs acc)[i]'(by rw [blockStarts_length]; exact hi) +
        cLen (bs[i]'hi).body + 1 ≤ acc + (bs.map (fun b => cLen b.body + 1)).sum := by
  induction bs generalizing acc with
  | nil => intro i hi; cases hi
  | cons b bs ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [blockStarts, List.getElem_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ j =>
      have hj : j < bs.length := by simpa using hi
      have h := ih (acc + cLen b.body + 1) hj
      simpa [blockStarts, List.map_cons, List.sum_cons, Nat.add_assoc] using h

private lemma compileBlocksAux_slice (starts : List ℕ) (bs : List (Block K)) (acc : ℕ)
    {i : ℕ} (hi : i < bs.length) :
    let si := (blockStarts bs acc)[i]'(by rw [blockStarts_length]; exact hi)
    let bi := bs[i]'hi
    SliceAt (compileBlocksAux starts bs acc)
      (compileCmd si (si + cLen bi.body) bi.body ++ [exitNode starts bi.exit]) (si - acc) := by
  induction bs generalizing acc i with
  | nil => cases hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [blockStarts, List.getElem_cons_zero, Nat.sub_self, compileBlocksAux]
      refine ⟨by simp [compileCmd_length], fun k hk => ?_⟩
      simp only [Nat.zero_add]
      exact List.getElem?_append_left hk
    | succ j =>
      have hj : j < bs.length := by simpa using hi
      have ihj := ih (acc + cLen b.body + 1) (i := j) hj
      have hge : acc + cLen b.body + 1 ≤ (blockStarts bs (acc + cLen b.body + 1))[j]'(by
          rw [blockStarts_length]; exact hj) := by
        clear ihj
        have hmono : ∀ (l : List (Block K)) (a : ℕ) {m : ℕ} (hm : m < l.length),
            a ≤ (blockStarts l a)[m]'(by rw [blockStarts_length]; exact hm) := by
          intro l
          induction l with
          | nil => intro _ m hm; cases hm
          | cons _ _ ihl =>
            intro a m hm
            cases m with
            | zero => simp [blockStarts]
            | succ m' => exact le_trans (by omega) (ihl _ (by simpa using hm))
        exact hmono bs _ hj
      simp only [blockStarts, List.getElem_cons_succ, compileBlocksAux]
      let pre := compileCmd acc (acc + cLen b.body) b.body ++ [exitNode starts b.exit]
      have hpref : pre.length = cLen b.body + 1 := by simp [pre, compileCmd_length]
      have hdiff : ((blockStarts bs (acc + cLen b.body + 1))[j]'(by
          rw [blockStarts_length]; exact hj) - acc) =
          pre.length +
            ((blockStarts bs (acc + cLen b.body + 1))[j]'(by
              rw [blockStarts_length]; exact hj) - (acc + cLen b.body + 1)) := by
        omega
      change SliceAt (pre ++ compileBlocksAux starts bs (acc + cLen b.body + 1)) _ _
      refine ⟨by have := ihj.1; simp only [List.length_append] at this ⊢; omega, fun k hk => ?_⟩
      have heq_idx : ((blockStarts bs (acc + cLen b.body + 1))[j]'(by
            rw [blockStarts_length]; exact hj) - acc) + k =
          pre.length +
            (((blockStarts bs (acc + cLen b.body + 1))[j]'(by
              rw [blockStarts_length]; exact hj) - (acc + cLen b.body + 1)) + k) := by
        omega
      rw [heq_idx, List.getElem?_append_right (Nat.le_add_right _ _)]
      have hsub : pre.length +
          (((blockStarts bs (acc + cLen b.body + 1))[j]'(by
            rw [blockStarts_length]; exact hj) - (acc + cLen b.body + 1)) + k) - pre.length =
          ((blockStarts bs (acc + cLen b.body + 1))[j]'(by
            rw [blockStarts_length]; exact hj) - (acc + cLen b.body + 1)) + k := by omega
      rw [hsub]
      exact ihj.2 k hk

lemma blockStarts_zero_self (bs : List (Block K)) (h0 : 0 < bs.length) :
    (blockStarts bs 0)[0]'(by rw [blockStarts_length]; exact h0) = 0 := by
  cases bs with
  | nil => cases h0
  | cons _ _ => rfl

lemma compileBlocks_step (bs : List (Block K)) {i : ℕ} (hi : i < bs.length)
    {s s' : Stk K} {t : ℕ} (hex : Exec (bs[i]'hi).body s s' t) :
    let nodes := compileBlocks bs
    let starts := blockStarts bs 0
    let si := starts[i]'(by rw [blockStarts_length]; exact hi)
    match (bs[i]'hi).exit with
    | .halt => FReachesIn nodes (some si, s) (none, s') (t + 1)
    | .goto tgt => ∀ htgt : tgt < bs.length,
        FReachesIn nodes (some si, s)
          (some (starts[tgt]'(by rw [blockStarts_length]; exact htgt)), s') (t + 1)
    | .branch k onE onS =>
        let nxt := match (s' k).head? with | none => onE | some a => onS a
        ∀ hnxt : nxt < bs.length,
          FReachesIn nodes (some si, s)
            (some (starts[nxt]'(by rw [blockStarts_length]; exact hnxt)), s') (t + 1) := by
  intro nodes starts si
  have hsl := compileBlocksAux_slice starts bs 0 hi
  simp only [Nat.sub_zero] at hsl
  change SliceAt nodes (compileCmd si (si + cLen (bs[i]'hi).body) (bs[i]'hi).body ++
    [exitNode starts (bs[i]'hi).exit]) si at hsl
  have hlen_nodes : nodes.length = (bs.map (fun b => cLen b.body + 1)).sum :=
    compileBlocksAux_length starts bs 0
  have hlt_exit : si + cLen (bs[i]'hi).body < nodes.length := by
    have hlt := blockStarts_lt_total bs 0 hi
    dsimp only [si, starts]
    omega
  have hcmd : FRun nodes (some si, s) (some (si + cLen (bs[i]'hi).body), s') t :=
    compileCmd_reaches nodes hex hsl.left hlt_exit
  have hnd := hsl.right.get (i := 0) (by simp)
  rw [compileCmd_length] at hnd
  simp only [Nat.add_zero, List.getElem?_cons_zero] at hnd
  cases hexit : (bs[i]'hi).exit with
  | halt =>
    have hstep : fstep nodes (some (si + cLen (bs[i]'hi).body), s') = some (none, s') := by
      simp [fstep, hnd, exitNode, hexit]
    exact ⟨t + 1, le_rfl, hcmd.trans (FRun.step hlt_exit hstep (fun _ h => by cases h) (FRun.refl _))⟩
  | goto tgt =>
    intro htgt
    have htgtn : starts.getD tgt 0 = starts[tgt]'(by rw [blockStarts_length]; exact htgt) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [blockStarts_length]; exact htgt)]
      rfl
    have hlt_tgt : starts[tgt]'(by rw [blockStarts_length]; exact htgt) < nodes.length := by
      have hlt := blockStarts_lt_total bs 0 htgt
      have hpos := cLen_pos (bs[tgt]'htgt).body
      dsimp only [starts]
      omega
    have hstep : fstep nodes (some (si + cLen (bs[i]'hi).body), s') =
        some (some (starts[tgt]'(by rw [blockStarts_length]; exact htgt)), s') := by
      simp only [fstep, hnd, exitNode, hexit]
      rw [htgtn]
    exact ⟨t + 1, le_rfl,
      hcmd.trans (FRun.step hlt_exit hstep (fun _ h => by cases h; exact hlt_tgt) (FRun.refl _))⟩
  | branch k onE onS =>
    intro hnxt
    let nxt := match (s' k).head? with | none => onE | some a => onS a
    have hnxtn : (match (s' k).head? with | none => starts.getD onE 0 | some a => starts.getD (onS a) 0) =
        starts[nxt]'(by rw [blockStarts_length]; exact hnxt) := by
      cases hh : (s' k).head? with
      | none =>
        have hlt_e : onE < starts.length := by rw [blockStarts_length]; simpa [nxt, hh] using hnxt
        simp only [nxt, hh]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_e]
        rfl
      | some a =>
        have hlt_a : onS a < starts.length := by rw [blockStarts_length]; simpa [nxt, hh] using hnxt
        simp only [nxt, hh]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_a]
        rfl
    have hlt_nxt : starts[nxt]'(by rw [blockStarts_length]; exact hnxt) < nodes.length := by
      have hlt := blockStarts_lt_total bs 0 hnxt
      rw [Nat.zero_add, ← hlen_nodes, Nat.add_assoc] at hlt
      dsimp only [starts]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hlt
    have hstep : fstep nodes (some (si + cLen (bs[i]'hi).body), s') =
        some (some (starts[nxt]'(by rw [blockStarts_length]; exact hnxt)), s') := by
      simp only [fstep, hnd, exitNode, hexit]
      rw [hnxtn]
    exact ⟨t + 1, le_rfl,
      hcmd.trans (FRun.step hlt_exit hstep (fun _ h => by cases h; exact hlt_nxt) (FRun.refl _))⟩

lemma compileBlocks_tm2OutputsInTime (bs : List (Block K)) (hbs : 0 < bs.length)
    (k₀ k₁ : K) (inData outData : List Γ') (m : ℕ)
    (hrun : FReachesIn (compileBlocks bs)
      (some 0, fun k => if k = k₀ then inData else [])
      (none, fun k => if k = k₁ then outData else []) m) :
    let hne : 0 < (compileBlocks bs).length := by
      rw [compileBlocks, compileBlocksAux_length]
      cases bs with
      | nil => cases hbs
      | cons b _ => simp [List.map_cons, List.sum_cons]
    Nonempty (TM2OutputsInTime (compileFNodes (compileBlocks bs) hne k₀ k₁) inData (some outData) m) := by
  intro hne
  have hinit : initList (compileFNodes (compileBlocks bs) hne k₀ k₁) inData =
      liftFCfg (compileBlocks bs) hne k₀ k₁ (some 0) (fun k => if k = k₀ then inData else []) := by
    simp only [initList, liftFCfg, compileFNodes, Option.map_some, clampFin, hne, ↓reduceDIte]
    congr 1
    try (funext k; split_ifs with h <;> simp [h])
  have hhalt : haltList (compileFNodes (compileBlocks bs) hne k₀ k₁) outData =
      liftFCfg (compileBlocks bs) hne k₀ k₁ none (fun k => if k = k₁ then outData else []) := by
    simp only [haltList, liftFCfg, compileFNodes, Option.map_none]
    congr 1
    try (funext k; split_ifs with h <;> simp [h])
  change Nonempty (EvalsToInTime (compileFNodes (compileBlocks bs) hne k₀ k₁).step
    (initList (compileFNodes (compileBlocks bs) hne k₀ k₁) inData)
    (some (haltList (compileFNodes (compileBlocks bs) hne k₀ k₁) outData)) m)
  rw [hinit, hhalt]
  exact fRun_to_evalsToInTime (compileBlocks bs) hne k₀ k₁ hrun

end BlockSim

end UL.Proof_clm_d_finite_lp
