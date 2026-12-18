import Mathlib

set_option autoImplicit false

namespace UL.Proof_clm_d_main

open Computability Turing

/-! ## 1. Helper `FinEncoding` constructors over `Computability.Γ'` -/

private lemma cast_inj {α β : Type} (h : α = β) : Function.Injective (cast h) := by
  subst h
  exact Function.injective_id

private lemma map_cast_rfl {α : Type} (l : List α) : l.map (cast rfl) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private lemma finEnc_encode_injective {α : Type} (e : Computability.FinEncoding α) :
    Function.Injective e.encode := by
  intro a₁ a₂ h
  have hd := congrArg e.decode h
  rw [e.decode_encode, e.decode_encode] at hd
  exact Option.some.inj hd

/-- Construct a `FinEncoding α` with alphabet `Computability.Γ'` from an injective encoder. -/
noncomputable def mkFinEncΓ' {α : Type} (enc : α → List Computability.Γ')
    (hinj : Function.Injective enc) : Computability.FinEncoding α where
  Γ := Computability.Γ'
  encode := enc
  decode l :=
    open Classical in
    if h : ∃ a : α, enc a = l then some h.choose else none
  decode_encode x := by
    have h : ∃ a : α, enc a = enc x := ⟨x, rfl⟩
    rw [dif_pos h]
    exact congrArg some (hinj h.choose_spec)
  ΓFin := inferInstance

/-- Trivial `FinEncoding Unit` over `Computability.Γ'` encoding `()` as `[]`. -/
noncomputable def encUnitΓ' : Computability.FinEncoding Unit :=
  mkFinEncΓ' (fun _ => []) (fun a b _ => Subsingleton.elim a b)

/-- Tagged-sum encoder over `Computability.Γ'` prefixing `.bit false` / `.bit true`. -/
def encodeSumΓ' {α β : Type} (ea : α → List Computability.Γ') (eb : β → List Computability.Γ') :
    α ⊕ β → List Computability.Γ'
  | .inl a => Computability.Γ'.bit false :: ea a
  | .inr b => Computability.Γ'.bit true :: eb b

theorem encodeSumΓ'_injective {α β : Type} {ea : α → List Computability.Γ'}
    {eb : β → List Computability.Γ'} (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeSumΓ' ea eb) := by
  intro x y h
  cases x with
  | inl a₁ =>
    cases y with
    | inl a₂ =>
      simp only [encodeSumΓ', List.cons.injEq, true_and] at h
      exact congrArg Sum.inl (ha h)
    | inr b₂ =>
      simp only [encodeSumΓ', List.cons.injEq, Computability.Γ'.bit.injEq,
        Bool.false_eq_true, false_and] at h
  | inr b₁ =>
    cases y with
    | inl a₂ =>
      simp only [encodeSumΓ', List.cons.injEq, Computability.Γ'.bit.injEq,
        Bool.true_eq_false, false_and] at h
    | inr b₂ =>
      simp only [encodeSumΓ', List.cons.injEq, true_and] at h
      exact congrArg Sum.inr (hb h)

/-- Tagged-sum `FinEncoding (α ⊕ β)` over `Computability.Γ'`. -/
noncomputable def finEncSumΓ' {α β : Type}
    (ea : Computability.FinEncoding α) (eb : Computability.FinEncoding β)
    (hea : ea.Γ = Computability.Γ') (heb : eb.Γ = Computability.Γ') :
    Computability.FinEncoding (α ⊕ β) :=
  mkFinEncΓ'
    (encodeSumΓ' (fun a => (ea.encode a).map (cast hea)) (fun b => (eb.encode b).map (cast heb)))
    (encodeSumΓ'_injective
      (fun _ _ h =>
        finEnc_encode_injective ea (List.map_injective_iff.mpr (cast_inj hea) h))
      (fun _ _ h =>
        finEnc_encode_injective eb (List.map_injective_iff.mpr (cast_inj heb) h)))

@[simp] theorem finEncSumΓ'_encode_inl {α β : Type}
    (ea : Computability.FinEncoding α) (eb : Computability.FinEncoding β)
    (hea : ea.Γ = Computability.Γ') (heb : eb.Γ = Computability.Γ') (a : α) :
    (finEncSumΓ' ea eb hea heb).encode (.inl a) =
      Computability.Γ'.bit false :: (ea.encode a).map (cast hea) := rfl

@[simp] theorem finEncSumΓ'_encode_inr {α β : Type}
    (ea : Computability.FinEncoding α) (eb : Computability.FinEncoding β)
    (hea : ea.Γ = Computability.Γ') (heb : eb.Γ = Computability.Γ') (b : β) :
    (finEncSumΓ' ea eb hea heb).encode (.inr b) =
      Computability.Γ'.bit true :: (eb.encode b).map (cast heb) := rfl

/-- Pair encoder over `Computability.Γ'` separated by a single `Γ'.blank`. -/
def encodeBlankPairΓ' {α β : Type} (ea : α → List Computability.Γ')
    (eb : β → List Computability.Γ') (p : α × β) : List Computability.Γ' :=
  ea p.1 ++ [Computability.Γ'.blank] ++ eb p.2

private lemma append_sep_inj {γ : Type} {sep : γ} :
    ∀ {l₁ l₂ r₁ r₂ : List γ}, sep ∉ l₁ → sep ∉ l₂ →
      l₁ ++ sep :: r₁ = l₂ ++ sep :: r₂ → l₁ = l₂ ∧ r₁ = r₂
  | [], [], _, _, _, _, h => by
    simp only [List.nil_append, List.cons.injEq, true_and] at h
    exact ⟨rfl, h⟩
  | [], y :: ys, _, _, _, h₂, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h₂
  | x :: xs, [], _, _, h₁, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1.symm ▸ List.mem_cons_self) h₁
  | x :: xs, y :: ys, _, _, h₁, h₂, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have h₁' : sep ∉ xs := fun hm => h₁ (List.mem_cons_of_mem x hm)
    have h₂' : sep ∉ ys := fun hm => h₂ (List.mem_cons_of_mem y hm)
    obtain ⟨hl, hr⟩ := append_sep_inj h₁' h₂' h.2
    exact ⟨by rw [h.1, hl], hr⟩

theorem encodeBlankPairΓ'_injective {α β : Type}
    {ea : α → List Computability.Γ'} {eb : β → List Computability.Γ'}
    (ha : Function.Injective ea) (hb : Function.Injective eb)
    (hnb : ∀ a, Computability.Γ'.blank ∉ ea a) :
    Function.Injective (encodeBlankPairΓ' ea eb) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [encodeBlankPairΓ', List.append_assoc, List.singleton_append] at h
  obtain ⟨h₁, h₂⟩ := append_sep_inj (hnb a₁) (hnb a₂) h
  exact Prod.ext (ha h₁) (hb h₂)

/-! ## Internal helpers: polynomials, `Steps`, `initList`/`haltList`, and TM2 gadgets -/

private lemma poly_eval_mono (P : Polynomial ℕ) {x y : ℕ} (hxy : x ≤ y) :
    P.eval x ≤ P.eval y := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy i)

private lemma map_apply_invFun {α β : Type} (e : α ≃ β) (l : List β) :
    (l.map e.invFun).map e = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, ih]
    exact congrArg (· :: xs) (e.right_inv x)

private lemma map_reverse_apply_invFun {α β : Type} (e : α ≃ β) (l : List β) :
    (l.map e.invFun).reverse.map (fun x => e x) = l.reverse := by
  rw [← List.map_reverse]
  exact map_apply_invFun e l.reverse

private lemma map_equiv_refl {α : Type} (l : List α) :
    l.map (⇑(Equiv.refl α)) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

private lemma inl_ne_inr {α β : Type} (a : α) (b : β) :
    (Sum.inl a : α ⊕ β) ≠ Sum.inr b := fun h => by cases h

private lemma inr_ne_inl {α β : Type} (b : β) (a : α) :
    (Sum.inr b : α ⊕ β) ≠ Sum.inl a := fun h => by cases h

private lemma inr_ne_inr {α β : Type} {b₁ b₂ : β} (h : b₁ ≠ b₂) :
    (Sum.inr b₁ : α ⊕ β) ≠ Sum.inr b₂ := fun he => h (Sum.inr.inj he)

private lemma initList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (initList tm s).stk tm.k₀ = s := by
  simp [initList]

private lemma initList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₀)) {k : tm.K} (h : k ≠ tm.k₀) :
    (initList tm s).stk k = [] := by
  simp [initList, h]

private lemma haltList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  simp [haltList]

private lemma haltList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₁)) {k : tm.K} (h : k ≠ tm.k₁) :
    (haltList tm s).stk k = [] := by
  simp [haltList, h]

private lemma eq_haltList (tm : FinTM2) (s : List (tm.Γ tm.k₁))
    (stk : ∀ k, List (tm.Γ k))
    (h1 : stk tm.k₁ = s) (hne : ∀ k, k ≠ tm.k₁ → stk k = []) :
    (⟨none, tm.initialState, stk⟩ : tm.Cfg) = haltList tm s := by
  have hstk : stk = (haltList tm s).stk := by
    funext k
    by_cases hk : k = tm.k₁
    · subst hk; rw [h1, haltList_stk_self]
    · rw [hne k hk, haltList_stk_ne tm s hk]
  rw [hstk]
  rfl

private def Steps {α : Type} (step : α → Option α) (c₁ c₂ : α) (t : ℕ) : Prop :=
  (flip bind step)^[t] (some c₁) = some c₂

private lemma iterate_bind_none {α : Type} (step : α → Option α) (t : ℕ) :
    (flip bind step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private lemma Steps.refl {α : Type} {step : α → Option α} (c : α) :
    Steps step c c 0 := rfl

private lemma Steps.single {α : Type} {step : α → Option α} {c₁ c₂ : α}
    (h : step c₁ = some c₂) : Steps step c₁ c₂ 1 := by
  change step c₁ = some c₂
  exact h

private lemma Steps.cons {α : Type} {step : α → Option α} {c₁ c₂ c₃ : α} {t : ℕ}
    (h₁ : step c₁ = some c₂) (h₂ : Steps step c₂ c₃ t) :
    Steps step c₁ c₃ (t + 1) := by
  unfold Steps
  rw [Function.iterate_succ_apply]
  change (flip bind step)^[t] (step c₁) = some c₃
  rw [h₁]
  exact h₂

private lemma Steps.trans {α : Type} {step : α → Option α} {c₁ c₂ c₃ : α} {t₁ t₂ : ℕ}
    (h₁ : Steps step c₁ c₂ t₁) (h₂ : Steps step c₂ c₃ t₂) :
    Steps step c₁ c₃ (t₁ + t₂) := by
  unfold Steps at h₁ h₂ ⊢
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

private lemma Steps.of_zero {α : Type} {step : α → Option α} {c₁ c₂ : α}
    (h : Steps step c₁ c₂ 0) : c₁ = c₂ :=
  Option.some.inj h

private lemma Steps.of_succ {α : Type} {step : α → Option α} {c₁ c₃ : α} {t : ℕ}
    (h : Steps step c₁ c₃ (t + 1)) :
    ∃ c₂, step c₁ = some c₂ ∧ Steps step c₂ c₃ t := by
  unfold Steps at h
  rw [Function.iterate_succ_apply] at h
  change (flip bind step)^[t] (step c₁) = some c₃ at h
  cases hs : step c₁ with
  | none =>
    rw [hs, iterate_bind_none] at h
    cases h
  | some c₂ =>
    rw [hs] at h
    exact ⟨c₂, rfl, h⟩

private def Steps.toEvalsToInTime {α : Type} {step : α → Option α} {c₁ c₂ : α} {t m : ℕ}
    (h : Steps step c₁ c₂ t) (hle : t ≤ m) :
    EvalsToInTime step c₁ (some c₂) m :=
  ⟨⟨t, h⟩, hle⟩

/-! ## 2. Output length polynomial bound -/

private def stmtPushBound {K : Type} {Γ : K → Type} {Λ σ : Type} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushBound q + 1
  | .peek _ _ q => stmtPushBound q
  | .pop _ _ q => stmtPushBound q
  | .load _ q => stmtPushBound q
  | .branch _ q₁ q₂ => max (stmtPushBound q₁) (stmtPushBound q₂)
  | .goto _ => 0
  | .halt => 0

private lemma sum_stk_update_le {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type}
    (S : ∀ k, List (Γ k)) (k₀ : K) (l : List (Γ k₀)) (d : ℕ)
    (hl : l.length ≤ (S k₀).length + d) :
    ∑ k : K, (Function.update S k₀ l k).length ≤ (∑ k : K, (S k).length) + d := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun k => (Function.update S k₀ l k).length) (Finset.mem_univ k₀)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun k => (S k).length) (Finset.mem_univ k₀)
  have herase :
      ∑ k ∈ Finset.univ.erase k₀, (Function.update S k₀ l k).length =
        ∑ k ∈ Finset.univ.erase k₀, (S k).length := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [← h1, ← h2]
  dsimp only
  rw [Function.update_self, herase]
  omega

private lemma stepAux_stk_len_le {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type}
    {Λ σ : Type} (s : TM2.Stmt Γ Λ σ) :
    ∀ (v : σ) (S : ∀ k, List (Γ k)),
      ∑ k : K, ((TM2.stepAux s v S).stk k).length ≤
        (∑ k : K, (S k).length) + stmtPushBound s := by
  induction s with
  | push k f q ih =>
    intro v S
    simp only [TM2.stepAux, stmtPushBound]
    have hq := ih v (Function.update S k (f v :: S k))
    have hu := sum_stk_update_le S k (f v :: S k) 1 (by simp)
    omega
  | peek k f q ih =>
    intro v S
    simp only [TM2.stepAux, stmtPushBound]
    exact ih _ S
  | pop k f q ih =>
    intro v S
    simp only [TM2.stepAux, stmtPushBound]
    have hq := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have hu := sum_stk_update_le S k (S k).tail 0 (by simp)
    omega
  | load f q ih =>
    intro v S
    simp only [TM2.stepAux, stmtPushBound]
    exact ih _ S
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S
    simp only [TM2.stepAux, stmtPushBound]
    cases f v
    · simp only [cond_false]
      exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · simp only [cond_true]
      exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f =>
    intro v S
    simp [TM2.stepAux, stmtPushBound]
  | halt =>
    intro v S
    simp [TM2.stepAux, stmtPushBound]

private lemma steps_stk_len_le {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type}
    {Λ σ : Type} (m : Λ → TM2.Stmt Γ Λ σ) (C : ℕ)
    (hC : ∀ l : Λ, stmtPushBound (m l) ≤ C) :
    ∀ {t : ℕ} {c₁ c₂ : TM2.Cfg Γ Λ σ},
      Steps (TM2.step m) c₁ c₂ t →
      ∑ k : K, (c₂.stk k).length ≤ (∑ k : K, (c₁.stk k).length) + C * t := by
  intro t
  induction t with
  | zero =>
    intro c₁ c₂ h
    rw [Steps.of_zero h]
    simp
  | succ t ih =>
    intro c₁ c₂ h
    obtain ⟨c', hs, hrest⟩ := Steps.of_succ h
    rcases c₁ with ⟨l, v, S⟩
    cases l with
    | none => simp [TM2.step] at hs
    | some l =>
      simp only [TM2.step, Option.some.injEq] at hs
      subst hs
      have h1 := stepAux_stk_len_le (m l) v S
      have h2 := ih hrest
      have h3 := hC l
      dsimp only
      rw [Nat.mul_succ]
      omega

/-- Any polynomial-time TM2-computable function has polynomially bounded output encoding length. -/
theorem tm2_output_len_poly {α β : Type}
    {ea : Computability.FinEncoding α} {eb : Computability.FinEncoding β} {f : α → β}
    (M : Turing.TM2ComputableInPolyTime ea eb f) :
    ∃ P : Polynomial ℕ, ∀ a : α, (eb.encode (f a)).length ≤ P.eval (ea.encode a).length := by
  letI := M.tm.kDecidableEq
  letI := M.tm.kFin
  letI := M.tm.ΛFin
  let C : ℕ := Finset.univ.sup (fun l : M.tm.Λ => stmtPushBound (M.tm.m l))
  have hC : ∀ l : M.tm.Λ, stmtPushBound (M.tm.m l) ≤ C :=
    fun l => Finset.le_sup (f := fun l => stmtPushBound (M.tm.m l)) (Finset.mem_univ l)
  refine ⟨Polynomial.X + Polynomial.C C * M.time, fun a => ?_⟩
  let inp := List.map M.inputAlphabet.invFun (ea.encode a)
  let out := List.map M.outputAlphabet.invFun (eb.encode (f a))
  let ev := M.outputsFun a
  have hsteps : Steps (TM2.step M.tm.m) (initList M.tm inp) (haltList M.tm out) ev.steps :=
    ev.evals_in_steps
  have hlen := steps_stk_len_le M.tm.m C hC hsteps
  have hinit : ∑ k : M.tm.K, ((initList M.tm inp).stk k).length = inp.length := by
    rw [Finset.sum_eq_single M.tm.k₀]
    · rw [initList_stk_self]
    · intro k _ hk; rw [initList_stk_ne M.tm inp hk, List.length_nil]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hhalt : ∑ k : M.tm.K, ((haltList M.tm out).stk k).length = out.length := by
    rw [Finset.sum_eq_single M.tm.k₁]
    · rw [haltList_stk_self]
    · intro k _ hk; rw [haltList_stk_ne M.tm out hk, List.length_nil]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hinit, hhalt] at hlen
  have hinp : inp.length = (ea.encode a).length := List.length_map _
  have hout : out.length = (eb.encode (f a)).length := List.length_map _
  have hmul : C * ev.steps ≤ C * M.time.eval (ea.encode a).length :=
    Nat.mul_le_mul_left C ev.steps_le_m
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  omega

/-! ## 3. Transport and congruence -/

/-- Transport polynomial-time TM2 computability across encodings with equal alphabets and
matching encoded input/output pairs. -/
theorem tm2_transport {α β α' β' : Type}
    {ea : Computability.FinEncoding α} {eb : Computability.FinEncoding β}
    {ea' : Computability.FinEncoding α'} {eb' : Computability.FinEncoding β'}
    {f : α → β} {f' : α' → β'}
    (hΓa : ea'.Γ = ea.Γ) (hΓb : eb'.Γ = eb.Γ)
    (hmatch : ∀ a' : α', ∃ a : α,
      (ea'.encode a').map (cast hΓa) = ea.encode a ∧
      (eb'.encode (f' a')).map (cast hΓb) = eb.encode (f a))
    (h : Nonempty (Turing.TM2ComputableInPolyTime ea eb f)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea' eb' f') := by
  rcases ea with ⟨⟨Γa, enca, deca, hda⟩, fa⟩
  rcases eb with ⟨⟨Γb, encb, decb, hdb⟩, fb⟩
  rcases ea' with ⟨⟨Γa', enca', deca', hda'⟩, fa'⟩
  rcases eb' with ⟨⟨Γb', encb', decb', hdb'⟩, fb'⟩
  dsimp only at hΓa hΓb hmatch
  subst hΓa
  subst hΓb
  rcases h with ⟨M⟩
  refine ⟨⟨⟨M.tm, M.inputAlphabet, M.outputAlphabet⟩, M.time, fun a' => ?_⟩⟩
  refine Classical.choice ?_
  obtain ⟨a, ha, hb⟩ := hmatch a'
  rw [map_cast_rfl] at ha hb
  have hout := M.outputsFun a
  dsimp only at hout ⊢
  rw [ha, hb]
  exact ⟨hout⟩

/-- Congruence of polynomial-time TM2 computability under pointwise-equal functions. -/
theorem tm2_congr {α β : Type}
    {ea : Computability.FinEncoding α} {eb : Computability.FinEncoding β}
    {f g : α → β} (hfg : ∀ a, f a = g a)
    (h : Nonempty (Turing.TM2ComputableInPolyTime ea eb f)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb g) :=
  tm2_transport rfl rfl
    (fun a => ⟨a, map_cast_rfl _, by rw [map_cast_rfl, hfg a]⟩) h

/-- Transport polynomial-time TM2 computability across encodings of the same types with equal
alphabets and equal `encode` functions. -/
theorem tm2_of_eq_enc {α β : Type}
    {ea ea' : Computability.FinEncoding α} {eb eb' : Computability.FinEncoding β}
    {f : α → β}
    (hΓa : ea'.Γ = ea.Γ) (hΓb : eb'.Γ = eb.Γ)
    (ha : ∀ a, (ea'.encode a).map (cast hΓa) = ea.encode a)
    (hb : ∀ b, (eb'.encode b).map (cast hΓb) = eb.encode b)
    (h : Nonempty (Turing.TM2ComputableInPolyTime ea eb f)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea' eb' f) :=
  tm2_transport hΓa hΓb (fun a => ⟨a, ha a, hb (f a)⟩) h

/-! ## Reusable TM2 gadgets: `gotoOpt`, `pushList`, `revMove`, `revDup`, and `liftStmt` -/

private def gotoOpt {K : Type} {Γ : K → Type} {Λ σ : Type} (l : Option Λ) :
    TM2.Stmt Γ Λ σ :=
  match l with
  | none => .halt
  | some l => .goto (fun _ => l)

private lemma gotoOpt_stepAux {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (l : Option Λ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (gotoOpt l) v S = ⟨l, v, S⟩ := by
  cases l <;> rfl

private def pushList {K : Type} {Γ : K → Type} {Λ σ : Type}
    (k : K) : List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => .push k (fun _ => x) (pushList k xs q)

private lemma pushList_stepAux {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (l : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (pushList k l q) v S =
      TM2.stepAux q v (Function.update S k (l.reverse ++ S k)) := by
  induction l generalizing S with
  | nil => simp [pushList]
  | cons x xs ih =>
    simp only [pushList, TM2.stepAux]
    rw [ih, Function.update_self, Function.update_idem, List.reverse_cons, List.append_assoc,
      List.singleton_append]

private noncomputable def revMoveStmt {K : Type} {Γ : K → Type} {Λ σ T : Type}
    (kSrc kDst : K) (toT : Γ kSrc → T) (fromT : T → Γ kDst)
    (inj : Option T → σ) (proj : σ → Option T)
    (loopLbl : Λ) (exitLbl : Option Λ) (exitVar : σ) :
    TM2.Stmt Γ Λ σ :=
  open Classical in
  if h : Nonempty T then
    .pop kSrc (fun _ o => inj (o.map toT))
      (.branch (fun v => (proj v).isSome)
        (.push kDst (fun v => fromT ((proj v).getD h.some))
          (.goto fun _ => loopLbl))
        (.load (fun _ => exitVar) (gotoOpt exitLbl)))
  else
    .load (fun _ => exitVar) (gotoOpt exitLbl)

private lemma revMove_steps {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ T : Type}
    (m : Λ → TM2.Stmt Γ Λ σ)
    {kSrc kDst : K} (hne : kSrc ≠ kDst)
    (toT : Γ kSrc → T) (fromT : T → Γ kDst)
    (inj : Option T → σ) (proj : σ → Option T) (hproj : ∀ o, proj (inj o) = o)
    (loopLbl : Λ) (exitLbl : Option Λ) (exitVar : σ)
    (hm : m loopLbl = revMoveStmt kSrc kDst toT fromT inj proj loopLbl exitLbl exitVar) :
    ∀ (lSrc : List (Γ kSrc)) (S : ∀ k, List (Γ k)) (v : σ),
      S kSrc = lSrc →
      ∃ S' : ∀ k, List (Γ k),
        Steps (TM2.step m) ⟨some loopLbl, v, S⟩ ⟨exitLbl, exitVar, S'⟩ (lSrc.length + 1) ∧
        S' kSrc = [] ∧
        S' kDst = lSrc.reverse.map (fun x => fromT (toT x)) ++ S kDst ∧
        (∀ k, k ≠ kSrc → k ≠ kDst → S' k = S k) := by
  intro lSrc
  induction lSrc with
  | nil =>
    intro S v hS
    refine ⟨S, ?_, hS, by simp, fun _ _ _ => rfl⟩
    apply Steps.single
    simp only [TM2.step, hm, revMoveStmt]
    split_ifs with hT
    · simp only [TM2.stepAux, hS, List.head?_nil, List.tail_nil, Option.map_none, hproj,
        Option.isSome_none, cond_false, gotoOpt_stepAux]
      have hupd : Function.update S kSrc [] = S := by rw [← hS, Function.update_eq_self]
      rw [hupd]
    · simp only [TM2.stepAux, gotoOpt_stepAux]
  | cons a as ih =>
    intro S v hS
    have hT : Nonempty T := ⟨toT a⟩
    let S₁ := Function.update (Function.update S kSrc as) kDst (fromT (toT a) :: S kDst)
    have hstep1 : TM2.step m ⟨some loopLbl, v, S⟩ =
        some ⟨some loopLbl, inj (some (toT a)), S₁⟩ := by
      simp only [TM2.step, hm, revMoveStmt, dif_pos hT, TM2.stepAux, hS, List.head?_cons,
        List.tail_cons, Option.map_some, hproj, Option.isSome_some, cond_true, Option.getD_some,
        Function.update_of_ne hne.symm, S₁]
    have hS₁_src : S₁ kSrc = as := by
      simp only [S₁, Function.update_of_ne hne, Function.update_self]
    have hS₁_dst : S₁ kDst = fromT (toT a) :: S kDst := by
      simp only [S₁, Function.update_self]
    obtain ⟨S', hsteps, hsrc', hdst', hoth'⟩ := ih S₁ (inj (some (toT a))) hS₁_src
    refine ⟨S', Steps.cons hstep1 hsteps, hsrc', ?_, ?_⟩
    · rw [hdst', hS₁_dst, List.reverse_cons, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append]
    · intro k hk1 hk2
      rw [hoth' k hk1 hk2]
      simp only [S₁, Function.update_of_ne hk2, Function.update_of_ne hk1]

private noncomputable def revDupStmt {K : Type} {Γ : K → Type} {Λ σ T : Type}
    (kSrc kDst₁ kDst₂ : K)
    (toT : Γ kSrc → T) (fromT₁ : T → Γ kDst₁) (fromT₂ : T → Γ kDst₂)
    (inj : Option T → σ) (proj : σ → Option T)
    (loopLbl : Λ) (exitLbl : Option Λ) (exitVar : σ) :
    TM2.Stmt Γ Λ σ :=
  open Classical in
  if h : Nonempty T then
    .pop kSrc (fun _ o => inj (o.map toT))
      (.branch (fun v => (proj v).isSome)
        (.push kDst₁ (fun v => fromT₁ ((proj v).getD h.some))
          (.push kDst₂ (fun v => fromT₂ ((proj v).getD h.some))
            (.goto fun _ => loopLbl)))
        (.load (fun _ => exitVar) (gotoOpt exitLbl)))
  else
    .load (fun _ => exitVar) (gotoOpt exitLbl)

private lemma revDup_steps {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ T : Type}
    (m : Λ → TM2.Stmt Γ Λ σ)
    {kSrc kDst₁ kDst₂ : K}
    (h01 : kSrc ≠ kDst₁) (h02 : kSrc ≠ kDst₂) (h12 : kDst₁ ≠ kDst₂)
    (toT : Γ kSrc → T) (fromT₁ : T → Γ kDst₁) (fromT₂ : T → Γ kDst₂)
    (inj : Option T → σ) (proj : σ → Option T) (hproj : ∀ o, proj (inj o) = o)
    (loopLbl : Λ) (exitLbl : Option Λ) (exitVar : σ)
    (hm : m loopLbl = revDupStmt kSrc kDst₁ kDst₂ toT fromT₁ fromT₂ inj proj
      loopLbl exitLbl exitVar) :
    ∀ (lSrc : List (Γ kSrc)) (S : ∀ k, List (Γ k)) (v : σ),
      S kSrc = lSrc →
      ∃ S' : ∀ k, List (Γ k),
        Steps (TM2.step m) ⟨some loopLbl, v, S⟩ ⟨exitLbl, exitVar, S'⟩ (lSrc.length + 1) ∧
        S' kSrc = [] ∧
        S' kDst₁ = lSrc.reverse.map (fun x => fromT₁ (toT x)) ++ S kDst₁ ∧
        S' kDst₂ = lSrc.reverse.map (fun x => fromT₂ (toT x)) ++ S kDst₂ ∧
        (∀ k, k ≠ kSrc → k ≠ kDst₁ → k ≠ kDst₂ → S' k = S k) := by
  intro lSrc
  induction lSrc with
  | nil =>
    intro S v hS
    refine ⟨S, ?_, hS, by simp, by simp, fun _ _ _ _ => rfl⟩
    apply Steps.single
    simp only [TM2.step, hm, revDupStmt]
    split_ifs with hT
    · simp only [TM2.stepAux, hS, List.head?_nil, List.tail_nil, Option.map_none, hproj,
        Option.isSome_none, cond_false, gotoOpt_stepAux]
      have hupd : Function.update S kSrc [] = S := by rw [← hS, Function.update_eq_self]
      rw [hupd]
    · simp only [TM2.stepAux, gotoOpt_stepAux]
  | cons a as ih =>
    intro S v hS
    have hT : Nonempty T := ⟨toT a⟩
    let S₁ := Function.update
      (Function.update (Function.update S kSrc as) kDst₁ (fromT₁ (toT a) :: S kDst₁))
      kDst₂ (fromT₂ (toT a) :: S kDst₂)
    have hstep1 : TM2.step m ⟨some loopLbl, v, S⟩ =
        some ⟨some loopLbl, inj (some (toT a)), S₁⟩ := by
      simp only [TM2.step, hm, revDupStmt, dif_pos hT, TM2.stepAux, hS, List.head?_cons,
        List.tail_cons, Option.map_some, hproj, Option.isSome_some, cond_true, Option.getD_some,
        Function.update_of_ne h01.symm, Function.update_of_ne h12.symm,
        Function.update_of_ne h02.symm, S₁]
    have hS₁_src : S₁ kSrc = as := by
      simp only [S₁, Function.update_of_ne h02, Function.update_of_ne h01, Function.update_self]
    have hS₁_d1 : S₁ kDst₁ = fromT₁ (toT a) :: S kDst₁ := by
      simp only [S₁, Function.update_of_ne h12, Function.update_self]
    have hS₁_d2 : S₁ kDst₂ = fromT₂ (toT a) :: S kDst₂ := by
      simp only [S₁, Function.update_self]
    obtain ⟨S', hsteps, hsrc', hd1', hd2', hoth'⟩ := ih S₁ (inj (some (toT a))) hS₁_src
    refine ⟨S', Steps.cons hstep1 hsteps, hsrc', ?_, ?_, ?_⟩
    · rw [hd1', hS₁_d1, List.reverse_cons, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append]
    · rw [hd2', hS₁_d2, List.reverse_cons, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append]
    · intro k hk0 hk1 hk2
      rw [hoth' k hk0 hk1 hk2]
      simp only [S₁, Function.update_of_ne hk2, Function.update_of_ne hk1,
        Function.update_of_ne hk0]

private def liftStmt {K₁ K : Type} {Γ₁ : K₁ → Type} {Γ : K → Type} {Λ₁ Λ σ₁ σ : Type}
    (ιK : K₁ → K) (eΓ : ∀ k, Γ₁ k ≃ Γ (ιK k))
    (ιΛ : Λ₁ → Λ) (ισ : σ₁ → σ) (πσ : σ → σ₁)
    (exitLbl : Option Λ) (exitVar : σ) :
    TM2.Stmt Γ₁ Λ₁ σ₁ → TM2.Stmt Γ Λ σ
  | .push k f q =>
      .push (ιK k) (fun v => eΓ k (f (πσ v)))
        (liftStmt ιK eΓ ιΛ ισ πσ exitLbl exitVar q)
  | .peek k f q =>
      .peek (ιK k) (fun v o => ισ (f (πσ v) (o.map (eΓ k).symm)))
        (liftStmt ιK eΓ ιΛ ισ πσ exitLbl exitVar q)
  | .pop k f q =>
      .pop (ιK k) (fun v o => ισ (f (πσ v) (o.map (eΓ k).symm)))
        (liftStmt ιK eΓ ιΛ ισ πσ exitLbl exitVar q)
  | .load f q =>
      .load (fun v => ισ (f (πσ v)))
        (liftStmt ιK eΓ ιΛ ισ πσ exitLbl exitVar q)
  | .branch f q₁ q₂ =>
      .branch (fun v => f (πσ v))
        (liftStmt ιK eΓ ιΛ ισ πσ exitLbl exitVar q₁)
        (liftStmt ιK eΓ ιΛ ισ πσ exitLbl exitVar q₂)
  | .goto f =>
      .goto (fun v => ιΛ (f (πσ v)))
  | .halt =>
      .load (fun _ => exitVar) (gotoOpt exitLbl)

private def StkMatch {K₁ K : Type} {Γ₁ : K₁ → Type} {Γ : K → Type}
    (ιK : K₁ → K) (eΓ : ∀ k, Γ₁ k ≃ Γ (ιK k))
    (bg : ∀ k, List (Γ k))
    (S₁ : ∀ k, List (Γ₁ k)) (S : ∀ k, List (Γ k)) : Prop :=
  (∀ k : K₁, S (ιK k) = (S₁ k).map (eΓ k)) ∧
  (∀ k : K, (∀ k₁ : K₁, k ≠ ιK k₁) → S k = bg k)

private lemma StkMatch.update {K₁ K : Type} [DecidableEq K₁] [DecidableEq K]
    {Γ₁ : K₁ → Type} {Γ : K → Type}
    {ιK : K₁ → K} (hιK : Function.Injective ιK) {eΓ : ∀ k, Γ₁ k ≃ Γ (ιK k)}
    {bg : ∀ k, List (Γ k)} {S₁ : ∀ k, List (Γ₁ k)} {S : ∀ k, List (Γ k)}
    (hS : StkMatch ιK eΓ bg S₁ S) (k₀ : K₁) (l : List (Γ₁ k₀)) :
    StkMatch ιK eΓ bg (Function.update S₁ k₀ l)
      (Function.update S (ιK k₀) (l.map (eΓ k₀))) := by
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · by_cases h : k = k₀
    · subst h; simp [Function.update_self]
    · have h' : ιK k ≠ ιK k₀ := fun heq => h (hιK heq)
      rw [Function.update_of_ne h', Function.update_of_ne h, hS.1 k]
  · rw [Function.update_of_ne (hk k₀), hS.2 k hk]

private lemma head?_map_symm {α β : Type} (e : α ≃ β) (l : List α) :
    (l.map e).head?.map e.symm = l.head? := by
  cases l <;> simp

private def CfgMatch {K₁ K : Type} {Γ₁ : K₁ → Type} {Γ : K → Type} {Λ₁ Λ σ₁ σ : Type}
    (ιK : K₁ → K) (eΓ : ∀ k, Γ₁ k ≃ Γ (ιK k))
    (ιΛ : Λ₁ → Λ) (ισ : σ₁ → σ)
    (exitLbl : Option Λ) (exitVar : σ)
    (bg : ∀ k, List (Γ k))
    (c₁ : TM2.Cfg Γ₁ Λ₁ σ₁) (c : TM2.Cfg Γ Λ σ) : Prop :=
  StkMatch ιK eΓ bg c₁.stk c.stk ∧
  match c₁.l with
  | some l₁ => c.l = some (ιΛ l₁) ∧ c.var = ισ c₁.var
  | none => c.l = exitLbl ∧ c.var = exitVar

private lemma liftStmt_stepAux {K₁ K : Type} [DecidableEq K₁] [DecidableEq K]
    {Γ₁ : K₁ → Type} {Γ : K → Type} {Λ₁ Λ σ₁ σ : Type}
    (ιK : K₁ → K) (hιK : Function.Injective ιK) (eΓ : ∀ k, Γ₁ k ≃ Γ (ιK k))
    (ιΛ : Λ₁ → Λ) (ισ : σ₁ → σ) (πσ : σ → σ₁) (hσ : ∀ v, πσ (ισ v) = v)
    (exitLbl : Option Λ) (exitVar : σ) (bg : ∀ k, List (Γ k))
    (s : TM2.Stmt Γ₁ Λ₁ σ₁) :
    ∀ (v₁ : σ₁) (S₁ : ∀ k, List (Γ₁ k)) (S : ∀ k, List (Γ k)),
      StkMatch ιK eΓ bg S₁ S →
      CfgMatch ιK eΓ ιΛ ισ exitLbl exitVar bg
        (TM2.stepAux s v₁ S₁)
        (TM2.stepAux (liftStmt ιK eΓ ιΛ ισ πσ exitLbl exitVar s) (ισ v₁) S) := by
  induction s with
  | push k f q ih =>
    intro v₁ S₁ S hS
    simp only [liftStmt, TM2.stepAux, hσ]
    have hcons : eΓ k (f v₁) :: S (ιK k) = (f v₁ :: S₁ k).map (eΓ k) := by
      rw [hS.1 k, List.map_cons]
    rw [hcons]
    exact ih v₁ _ _ (hS.update hιK k (f v₁ :: S₁ k))
  | peek k f q ih =>
    intro v₁ S₁ S hS
    simp only [liftStmt, TM2.stepAux, hσ, hS.1 k, head?_map_symm]
    exact ih _ _ _ hS
  | pop k f q ih =>
    intro v₁ S₁ S hS
    simp only [liftStmt, TM2.stepAux, hσ, hS.1 k, head?_map_symm, ← List.map_tail]
    exact ih _ _ _ (hS.update hιK k (S₁ k).tail)
  | load f q ih =>
    intro v₁ S₁ S hS
    simp only [liftStmt, TM2.stepAux, hσ]
    exact ih _ _ _ hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v₁ S₁ S hS
    simp only [liftStmt, TM2.stepAux, hσ]
    cases f v₁
    · simp only [cond_false]; exact ih₂ v₁ S₁ S hS
    · simp only [cond_true]; exact ih₁ v₁ S₁ S hS
  | goto f =>
    intro v₁ S₁ S hS
    dsimp only [liftStmt, TM2.stepAux, CfgMatch]
    exact ⟨hS, by rw [hσ], rfl⟩
  | halt =>
    intro v₁ S₁ S hS
    dsimp only [liftStmt, TM2.stepAux, CfgMatch]
    rw [gotoOpt_stepAux]
    exact ⟨hS, rfl, rfl⟩

private lemma lift_steps {K₁ K : Type} [DecidableEq K₁] [DecidableEq K]
    {Γ₁ : K₁ → Type} {Γ : K → Type} {Λ₁ Λ σ₁ σ : Type}
    (m₁ : Λ₁ → TM2.Stmt Γ₁ Λ₁ σ₁) (m : Λ → TM2.Stmt Γ Λ σ)
    (ιK : K₁ → K) (hιK : Function.Injective ιK) (eΓ : ∀ k, Γ₁ k ≃ Γ (ιK k))
    (ιΛ : Λ₁ → Λ) (ισ : σ₁ → σ) (πσ : σ → σ₁) (hσ : ∀ v, πσ (ισ v) = v)
    (exitLbl : Option Λ) (exitVar : σ) (bg : ∀ k, List (Γ k))
    (hm : ∀ l₁, m (ιΛ l₁) = liftStmt ιK eΓ ιΛ ισ πσ exitLbl exitVar (m₁ l₁)) :
    ∀ {t : ℕ} {c₁ c₁' : TM2.Cfg Γ₁ Λ₁ σ₁} {c : TM2.Cfg Γ Λ σ},
      c₁'.l = none →
      CfgMatch ιK eΓ ιΛ ισ exitLbl exitVar bg c₁ c →
      Steps (TM2.step m₁) c₁ c₁' t →
      ∃ S' : ∀ k, List (Γ k),
        Steps (TM2.step m) c ⟨exitLbl, exitVar, S'⟩ t ∧
        StkMatch ιK eΓ bg c₁'.stk S' := by
  intro t
  induction t with
  | zero =>
    intro c₁ c₁' c hend hcm hst
    have heq := Steps.of_zero hst
    subst heq
    rcases c with ⟨cl, cv, cS⟩
    rcases hcm with ⟨hS, hlv⟩
    rw [hend] at hlv
    dsimp only at hlv hS
    rcases hlv with ⟨rfl, rfl⟩
    exact ⟨cS, Steps.refl _, hS⟩
  | succ t ih =>
    intro c₁ c₁' c hend hcm hst
    obtain ⟨c₂, hs₁, hrest⟩ := Steps.of_succ hst
    rcases c₁ with ⟨l₁, v₁, S₁⟩
    cases l₁ with
    | none => simp [TM2.step] at hs₁
    | some l₁ =>
      simp only [TM2.step, Option.some.injEq] at hs₁
      subst hs₁
      rcases c with ⟨cl, cv, cS⟩
      rcases hcm with ⟨hS, hcl, hcv⟩
      dsimp only at hS hcl hcv
      subst hcl; subst hcv
      have hs : TM2.step m ⟨some (ιΛ l₁), ισ v₁, cS⟩ =
          some (TM2.stepAux (liftStmt ιK eΓ ιΛ ισ πσ exitLbl exitVar (m₁ l₁)) (ισ v₁) cS) := by
        simp only [TM2.step, hm l₁]
      have hcm' := liftStmt_stepAux ιK hιK eΓ ιΛ ισ πσ hσ exitLbl exitVar bg (m₁ l₁) v₁ S₁ cS hS
      obtain ⟨S', hsteps', hS'⟩ := ih hend hcm' hrest
      exact ⟨S', Steps.cons hs hsteps', hS'⟩

private lemma lift_finTM2_steps
    (tm₁ : FinTM2) {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (m : Λ → TM2.Stmt Γ Λ σ)
    (ιK : tm₁.K → K) (hιK : Function.Injective ιK)
    (eΓ : ∀ k, tm₁.Γ k ≃ Γ (ιK k))
    (ιΛ : tm₁.Λ → Λ) (ισ : tm₁.σ → σ) (πσ : σ → tm₁.σ)
    (hσ : ∀ v, πσ (ισ v) = v)
    (exitLbl : Option Λ) (exitVar : σ)
    (hm : ∀ l₁, m (ιΛ l₁) = liftStmt ιK eΓ ιΛ ισ πσ exitLbl exitVar (tm₁.m l₁))
    {inp : List (tm₁.Γ tm₁.k₀)} {out : List (tm₁.Γ tm₁.k₁)} {bound : ℕ}
    (heval : TM2OutputsInTime tm₁ inp (some out) bound)
    (S : ∀ k, List (Γ k))
    (hS0 : S (ιK tm₁.k₀) = inp.map (eΓ tm₁.k₀))
    (hSne : ∀ k : tm₁.K, k ≠ tm₁.k₀ → S (ιK k) = []) :
    ∃ (t : ℕ) (S' : ∀ k, List (Γ k)),
      t ≤ bound ∧
      Steps (TM2.step m) ⟨some (ιΛ tm₁.main), ισ tm₁.initialState, S⟩
        ⟨exitLbl, exitVar, S'⟩ t ∧
      S' (ιK tm₁.k₁) = out.map (eΓ tm₁.k₁) ∧
      (∀ k : tm₁.K, k ≠ tm₁.k₁ → S' (ιK k) = []) ∧
      (∀ k : K, (∀ k₁ : tm₁.K, k ≠ ιK k₁) → S' k = S k) := by
  letI := tm₁.kDecidableEq
  have hS : StkMatch ιK eΓ S (initList tm₁ inp).stk S := by
    refine ⟨fun k => ?_, fun _ _ => rfl⟩
    by_cases hk : k = tm₁.k₀
    · subst hk; rw [hS0, initList_stk_self]
    · rw [hSne k hk, initList_stk_ne tm₁ inp hk, List.map_nil]
  have hcm : CfgMatch ιK eΓ ιΛ ισ exitLbl exitVar S
      (initList tm₁ inp) ⟨some (ιΛ tm₁.main), ισ tm₁.initialState, S⟩ :=
    ⟨hS, rfl, rfl⟩
  have hst : Steps (TM2.step tm₁.m) (initList tm₁ inp) (haltList tm₁ out) heval.steps :=
    heval.evals_in_steps
  obtain ⟨S', hsteps', hS'⟩ :=
    lift_steps tm₁.m m ιK hιK eΓ ιΛ ισ πσ hσ exitLbl exitVar S hm rfl hcm hst
  refine ⟨heval.steps, S', heval.steps_le_m, hsteps', ?_, ?_, hS'.2⟩
  · rw [hS'.1 tm₁.k₁, haltList_stk_self]
  · intro k hk
    rw [hS'.1 k, haltList_stk_ne tm₁ out hk, List.map_nil]

/-! ## 4. Constant function -/

/-- Every constant function is polynomial-time TM2-computable. -/
theorem tm2_const {α β : Type}
    (ea : Computability.FinEncoding α) (eb : Computability.FinEncoding β) (b₀ : β) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb (fun _ => b₀)) := by
  let Γ : Bool → Type := fun b => match b with | false => ea.Γ | true => eb.Γ
  let out : List eb.Γ := eb.encode b₀
  let m : Unit → TM2.Stmt Γ Unit Bool := fun _ =>
    .pop false (fun _ o => o.isSome)
      (.branch id
        (.goto fun _ => ())
        (pushList true out.reverse (.load (fun _ => false) .halt)))
  let tm : FinTM2 := {
    K := Bool
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := false
    k₁ := true
    Γ := Γ
    Λ := Unit
    main := ()
    ΛFin := inferInstance
    σ := Bool
    initialState := false
    σFin := inferInstance
    Γk₀Fin := ea.ΓFin
    m := m
  }
  have hdrain : ∀ (l : List ea.Γ) (v : Bool) (S : ∀ k, List (Γ k)),
      S false = l → S true = [] →
      Steps (TM2.step m) ⟨some (), v, S⟩ (haltList tm out) (l.length + 1) := by
    intro l
    induction l with
    | nil =>
      intro v S hf ht
      apply Steps.single
      simp only [TM2.step, m, TM2.stepAux, hf, List.head?_nil, List.tail_nil,
        Option.isSome_none, id_eq, cond_false, pushList_stepAux, List.reverse_reverse]
      congr 1
      refine eq_haltList tm out _ ?_ ?_
      · change Function.update (Function.update S false []) true _ true = out
        rw [Function.update_self, Function.update_of_ne (by decide : true ≠ false), ht,
          List.append_nil]
      · intro k hk
        cases k with
        | false =>
          change Function.update (Function.update S false []) true _ false = []
          rw [Function.update_of_ne (by decide : false ≠ true), Function.update_self]
        | true => exact absurd rfl hk
    | cons x xs ih =>
      intro v S hf ht
      have hs : TM2.step m ⟨some (), v, S⟩ =
          some ⟨some (), true, Function.update S false xs⟩ := by
        simp only [TM2.step, m, TM2.stepAux, hf, List.head?_cons, List.tail_cons,
          Option.isSome_some, id_eq, cond_true]
      refine Steps.cons hs (ih true (Function.update S false xs) ?_ ?_)
      · exact Function.update_self false xs S
      · rw [Function.update_of_ne (by decide : true ≠ false), ht]
  refine ⟨⟨⟨tm, Equiv.refl ea.Γ, Equiv.refl eb.Γ⟩, Polynomial.X + 1, fun a => ?_⟩⟩
  change EvalsToInTime (TM2.step m)
    (initList tm (List.map id (ea.encode a)))
    (some (haltList tm (List.map id out)))
    ((Polynomial.X + 1).eval (ea.encode a).length)
  rw [List.map_id, List.map_id]
  refine (hdrain (ea.encode a) false (initList tm (ea.encode a)).stk
    (initList_stk_self tm _) (initList_stk_ne tm _ (by decide : true ≠ false))).toEvalsToInTime ?_
  simp [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

/-! ## 5. Composition -/

/-- Polynomial-time TM2-computable functions are closed under composition. -/
theorem tm2_comp {α β γ : Type}
    {ea : Computability.FinEncoding α} {eb : Computability.FinEncoding β}
    {ec : Computability.FinEncoding γ}
    {f : α → β} {g : β → γ}
    (hf : Nonempty (Turing.TM2ComputableInPolyTime ea eb f))
    (hg : Nonempty (Turing.TM2ComputableInPolyTime eb ec g)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea ec (fun a => g (f a))) := by
  rcases hf with ⟨M₁⟩
  rcases hg with ⟨M₂⟩
  obtain ⟨P₁, hP₁⟩ := tm2_output_len_poly M₁
  letI := M₁.tm.kDecidableEq
  letI := M₁.tm.kFin
  letI := M₁.tm.ΛFin
  letI := M₁.tm.σFin
  letI := M₁.tm.Γk₀Fin
  letI := M₂.tm.kDecidableEq
  letI := M₂.tm.kFin
  letI := M₂.tm.ΛFin
  letI := M₂.tm.σFin
  letI := eb.ΓFin
  let K : Type := M₁.tm.K ⊕ (M₂.tm.K ⊕ Unit)
  let Γ : K → Type := Sum.elim M₁.tm.Γ (Sum.elim M₂.tm.Γ (fun _ => eb.Γ))
  let Λ : Type := M₁.tm.Λ ⊕ (M₂.tm.Λ ⊕ Bool)
  let σ : Type := M₁.tm.σ ⊕ (M₂.tm.σ ⊕ Option eb.Γ)
  let ιK₁ : M₁.tm.K → K := Sum.inl
  let ιK₂ : M₂.tm.K → K := fun k => Sum.inr (Sum.inl k)
  let kScr : K := Sum.inr (Sum.inr ())
  let initVar : σ := Sum.inl M₁.tm.initialState
  let ισ₁ : M₁.tm.σ → σ := Sum.inl
  let πσ₁ : σ → M₁.tm.σ := fun v => match v with | .inl x => x | _ => M₁.tm.initialState
  let ισ₂ : M₂.tm.σ → σ := fun x => Sum.inr (Sum.inl x)
  let πσ₂ : σ → M₂.tm.σ := fun v => match v with | .inr (.inl x) => x | _ => M₂.tm.initialState
  let injT : Option eb.Γ → σ := fun o => Sum.inr (Sum.inr o)
  let projT : σ → Option eb.Γ := fun v => match v with | .inr (.inr o) => o | _ => none
  let lMv1 : Λ := Sum.inr (Sum.inr false)
  let lMv2 : Λ := Sum.inr (Sum.inr true)
  let m : Λ → TM2.Stmt Γ Λ σ := fun l =>
    match l with
    | .inl l₁ =>
        liftStmt ιK₁ (fun k => Equiv.refl (M₁.tm.Γ k)) Sum.inl ισ₁ πσ₁
          (some lMv1) initVar (M₁.tm.m l₁)
    | .inr (.inl l₂) =>
        liftStmt ιK₂ (fun k => Equiv.refl (M₂.tm.Γ k)) (fun l => Sum.inr (Sum.inl l)) ισ₂ πσ₂
          none initVar (M₂.tm.m l₂)
    | .inr (.inr false) =>
        revMoveStmt (ιK₁ M₁.tm.k₁) kScr (fun x => M₁.outputAlphabet x) id
          injT projT lMv1 (some lMv2) initVar
    | .inr (.inr true) =>
        revMoveStmt kScr (ιK₂ M₂.tm.k₀) id M₂.inputAlphabet.invFun
          injT projT lMv2 (some (Sum.inr (Sum.inl M₂.tm.main))) (ισ₂ M₂.tm.initialState)
  let tm : FinTM2 := {
    K := K
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := ιK₁ M₁.tm.k₀
    k₁ := ιK₂ M₂.tm.k₁
    Γ := Γ
    Λ := Λ
    main := Sum.inl M₁.tm.main
    ΛFin := inferInstance
    σ := σ
    initialState := initVar
    σFin := inferInstance
    Γk₀Fin := M₁.tm.Γk₀Fin
    m := m
  }
  let timePoly : Polynomial ℕ :=
    M₁.time + P₁ + P₁ + M₂.time.comp P₁ + Polynomial.C 2
  refine ⟨⟨⟨tm, M₁.inputAlphabet, M₂.outputAlphabet⟩, timePoly, fun a => Classical.choice ?_⟩⟩
  let inp := List.map M₁.inputAlphabet.invFun (ea.encode a)
  let mid := eb.encode (f a)
  let mid₁ := List.map M₁.outputAlphabet.invFun mid
  let mid₂ := List.map M₂.inputAlphabet.invFun mid
  let out := List.map M₂.outputAlphabet.invFun (ec.encode (g (f a)))
  let S₀ := (initList tm inp).stk
  -- Phase 1: run M₁
  have hιK₁ : Function.Injective ιK₁ := Sum.inl_injective
  have hιK₂ : Function.Injective ιK₂ := Sum.inr_injective.comp Sum.inl_injective
  obtain ⟨t₁, S₁, ht₁, hst₁, hS₁_out, hS₁_ne, hS₁_bg⟩ :=
    lift_finTM2_steps M₁.tm m ιK₁ hιK₁ (fun k => Equiv.refl _) Sum.inl ισ₁ πσ₁
      (fun _ => rfl) (some lMv1) initVar (fun _ => rfl) (M₁.outputsFun a) S₀
      ((initList_stk_self tm inp).trans (map_equiv_refl inp).symm)
      (fun k hk => initList_stk_ne tm inp (fun h => hk (hιK₁ h)))
  replace hS₁_out : S₁ (ιK₁ M₁.tm.k₁) = mid₁ := hS₁_out.trans (map_equiv_refl mid₁)
  -- Phase 2: revMove M₁.k₁ → kScr
  obtain ⟨S₂, hst₂, hS₂_src, hS₂_scr, hS₂_oth⟩ :=
    revMove_steps m (kSrc := ιK₁ M₁.tm.k₁) (kDst := kScr) (inl_ne_inr _ _)
      (fun x => M₁.outputAlphabet x) id injT projT (fun _ => rfl)
      lMv1 (some lMv2) initVar rfl mid₁ S₁ initVar hS₁_out
  have hS₁_scr : S₁ kScr = [] := by
    rw [hS₁_bg kScr (fun _ => inr_ne_inl _ _)]
    exact initList_stk_ne tm inp (inr_ne_inl _ _)
  have hS₂_scr_eq : S₂ kScr = mid.reverse := by
    rw [hS₂_scr, hS₁_scr, List.append_nil]
    exact map_reverse_apply_invFun M₁.outputAlphabet mid
  -- Phase 3: revMove kScr → M₂.k₀
  obtain ⟨S₃, hst₃, hS₃_scr, hS₃_in, hS₃_oth⟩ :=
    revMove_steps m (kSrc := kScr) (kDst := ιK₂ M₂.tm.k₀) (inr_ne_inr (inr_ne_inl _ _))
      id M₂.inputAlphabet.invFun injT projT (fun _ => rfl)
      lMv2 (some (Sum.inr (Sum.inl M₂.tm.main))) (ισ₂ M₂.tm.initialState) rfl
      mid.reverse S₂ initVar hS₂_scr_eq
  have hS₂_k2 : ∀ k : M₂.tm.K, S₂ (ιK₂ k) = [] := by
    intro k
    rw [hS₂_oth (ιK₂ k) (inr_ne_inl _ _) (inr_ne_inr (inl_ne_inr _ _)),
      hS₁_bg (ιK₂ k) (fun _ => inr_ne_inl _ _)]
    exact initList_stk_ne tm inp (inr_ne_inl _ _)
  have hS₃_in_eq : S₃ (ιK₂ M₂.tm.k₀) = mid₂ := by
    rw [hS₃_in, hS₂_k2 M₂.tm.k₀, List.append_nil, List.reverse_reverse]
    rfl
  -- Phase 4: run M₂
  obtain ⟨t₂, S₄, ht₂, hst₄, hS₄_out, hS₄_ne, hS₄_bg⟩ :=
    lift_finTM2_steps M₂.tm m ιK₂ hιK₂ (fun k => Equiv.refl _)
      (fun l => Sum.inr (Sum.inl l)) ισ₂ πσ₂ (fun _ => rfl)
      none initVar (fun _ => rfl) (M₂.outputsFun (f a)) S₃
      (hS₃_in_eq.trans (map_equiv_refl mid₂).symm)
      (fun k hk => by
        rw [hS₃_oth (ιK₂ k) (inr_ne_inr (inl_ne_inr _ _)) (fun h => hk (hιK₂ h)), hS₂_k2 k])
  replace hS₄_out : S₄ (ιK₂ M₂.tm.k₁) = out := hS₄_out.trans (map_equiv_refl out)
  -- Verify final configuration equals haltList
  have hend : (⟨none, initVar, S₄⟩ : tm.Cfg) = haltList tm out := by
    refine eq_haltList tm out S₄ hS₄_out ?_
    intro k hk
    rcases k with k₁ | (k₂ | ⟨⟩)
    · rw [hS₄_bg (.inl k₁) (fun _ => inl_ne_inr _ _),
        hS₃_oth (.inl k₁) (inl_ne_inr _ _) (inl_ne_inr _ _)]
      by_cases hk₁ : k₁ = M₁.tm.k₁
      · subst hk₁; exact hS₂_src
      · rw [hS₂_oth (.inl k₁) (fun h => hk₁ (Sum.inl.inj h)) (inl_ne_inr _ _)]
        exact hS₁_ne k₁ hk₁
    · exact hS₄_ne k₂ (fun h => hk (by subst h; rfl))
    · change S₄ kScr = []
      rw [hS₄_bg kScr (fun _ => inr_ne_inr (inr_ne_inl _ _))]
      exact hS₃_scr
  have hall := ((hst₁.trans hst₂).trans hst₃).trans hst₄
  rw [hend] at hall
  refine ⟨hall.toEvalsToInTime ?_⟩
  have hmid_le : mid.length ≤ P₁.eval (ea.encode a).length := hP₁ a
  have hmid₁_len : mid₁.length = mid.length := List.length_map _
  have hmidr_len : mid.reverse.length = mid.length := List.length_reverse
  have ht₂' : t₂ ≤ M₂.time.eval (P₁.eval (ea.encode a).length) :=
    ht₂.trans (poly_eval_mono M₂.time hmid_le)
  simp only [timePoly, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_C]
  omega

/-! ## 6. Pairing output with original input -/

/-- Pair the output of a polynomial-time TM2-computable function with its original input,
separated by `Computability.Γ'.blank`. -/
theorem tm2_pairWithInput {α β : Type}
    {ea : Computability.FinEncoding α} {eb : Computability.FinEncoding β}
    {ep : Computability.FinEncoding (β × α)}
    (hea : ea.Γ = Computability.Γ') (heb : eb.Γ = Computability.Γ')
    (hep : ep.Γ = Computability.Γ')
    {f : α → β}
    (henc : ∀ a : α, (ep.encode (f a, a)).map (cast hep) =
      (eb.encode (f a)).map (cast heb) ++ [Computability.Γ'.blank] ++ (ea.encode a).map (cast hea))
    (hf : Nonempty (Turing.TM2ComputableInPolyTime ea eb f)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea ep (fun a => (f a, a))) := by
  rcases ea with ⟨⟨Γa, enca, deca, hda⟩, fa⟩
  rcases eb with ⟨⟨Γb, encb, decb, hdb⟩, fb⟩
  rcases ep with ⟨⟨Γp, encp, decp, hdp⟩, fp⟩
  dsimp only at hea heb hep henc
  subst hea; subst heb; subst hep
  rcases hf with ⟨M⟩
  obtain ⟨P, hP⟩ := tm2_output_len_poly M
  dsimp only at hP
  letI := M.tm.kDecidableEq
  letI := M.tm.kFin
  letI := M.tm.ΛFin
  letI := M.tm.σFin
  let K : Type := M.tm.K ⊕ Fin 3
  let Γ : K → Type := Sum.elim M.tm.Γ (fun _ => Computability.Γ')
  let Λ : Type := M.tm.Λ ⊕ Fin 5
  let σ : Type := M.tm.σ ⊕ Option Computability.Γ'
  let ιK : M.tm.K → K := Sum.inl
  let kIn : K := Sum.inr 0
  let kOut : K := Sum.inr 1
  let kScr : K := Sum.inr 2
  let initVar : σ := Sum.inr none
  let ισ : M.tm.σ → σ := Sum.inl
  let πσ : σ → M.tm.σ := fun v => match v with | .inl x => x | _ => M.tm.initialState
  let injT : Option Computability.Γ' → σ := Sum.inr
  let projT : σ → Option Computability.Γ' := fun v => match v with | .inr o => o | _ => none
  let m : Λ → TM2.Stmt Γ Λ σ := fun l =>
    match l with
    | .inl l₁ =>
        liftStmt ιK (fun k => Equiv.refl (M.tm.Γ k)) Sum.inl ισ πσ
          (some (Sum.inr 2)) initVar (M.tm.m l₁)
    | .inr ⟨0, _⟩ =>
        revMoveStmt kIn kScr id id injT projT (Sum.inr 0) (some (Sum.inr 1)) initVar
    | .inr ⟨1, _⟩ =>
        revDupStmt kScr kOut (ιK M.tm.k₀) id id M.inputAlphabet.invFun
          injT projT (Sum.inr 1) (some (Sum.inl M.tm.main)) (ισ M.tm.initialState)
    | .inr ⟨2, _⟩ =>
        .push kOut (fun _ => Computability.Γ'.blank) (.goto fun _ => Sum.inr 3)
    | .inr ⟨3, _⟩ =>
        revMoveStmt (ιK M.tm.k₁) kScr (fun x => M.outputAlphabet x) id
          injT projT (Sum.inr 3) (some (Sum.inr 4)) initVar
    | .inr ⟨_, _⟩ =>
        revMoveStmt kScr kOut id id injT projT (Sum.inr 4) none initVar
  let tm : FinTM2 := {
    K := K
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := kIn
    k₁ := kOut
    Γ := Γ
    Λ := Λ
    main := Sum.inr 0
    ΛFin := inferInstance
    σ := σ
    initialState := initVar
    σFin := inferInstance
    Γk₀Fin := (inferInstance : Fintype Computability.Γ')
    m := m
  }
  let timePoly : Polynomial ℕ :=
    Polynomial.X + Polynomial.X + M.time + P + P + Polynomial.C 5
  refine ⟨⟨⟨tm, Equiv.refl Computability.Γ', Equiv.refl Computability.Γ'⟩,
    timePoly, fun a => Classical.choice ?_⟩⟩
  let inp : List Computability.Γ' := enca a
  let out : List Computability.Γ' := encb (f a)
  let outM := List.map M.outputAlphabet.invFun out
  let S₀ := (initList tm inp).stk
  have hιK : Function.Injective ιK := Sum.inl_injective
  -- Step 1: revMove kIn → kScr
  obtain ⟨S₁, hst₁, hS₁_in, hS₁_scr, hS₁_oth⟩ :=
    revMove_steps m (kSrc := kIn) (kDst := kScr) (inr_ne_inr (by decide : (0 : Fin 3) ≠ 2))
      id id injT projT (fun _ => rfl) (Sum.inr 0) (some (Sum.inr 1)) initVar rfl
      inp S₀ initVar (initList_stk_self tm inp)
  have hS₁_scr_eq : S₁ kScr = inp.reverse := by
    rw [hS₁_scr, show S₀ kScr = [] from
      initList_stk_ne tm inp (inr_ne_inr (by decide : (2 : Fin 3) ≠ 0)), List.append_nil]
    exact List.map_id _
  have hS₁_out : S₁ kOut = [] := by
    rw [hS₁_oth kOut (inr_ne_inr (by decide : (1 : Fin 3) ≠ 0))
      (inr_ne_inr (by decide : (1 : Fin 3) ≠ 2))]
    exact initList_stk_ne tm inp (inr_ne_inr (by decide : (1 : Fin 3) ≠ 0))
  have hS₁_m : ∀ k : M.tm.K, S₁ (ιK k) = [] := fun k => by
    rw [hS₁_oth (ιK k) (inl_ne_inr _ _) (inl_ne_inr _ _)]
    exact initList_stk_ne tm inp (inl_ne_inr _ _)
  -- Step 2: revDup kScr → (kOut, M.k₀)
  obtain ⟨S₂, hst₂, hS₂_scr, hS₂_out, hS₂_m0, hS₂_oth⟩ :=
    revDup_steps m (kSrc := kScr) (kDst₁ := kOut) (kDst₂ := ιK M.tm.k₀)
      (inr_ne_inr (by decide : (2 : Fin 3) ≠ 1)) (inr_ne_inl _ _) (inr_ne_inl _ _)
      id id M.inputAlphabet.invFun injT projT (fun _ => rfl)
      (Sum.inr 1) (some (Sum.inl M.tm.main)) (ισ M.tm.initialState) rfl
      inp.reverse S₁ initVar hS₁_scr_eq
  have hS₂_out_eq : S₂ kOut = inp := by
    rw [hS₂_out, hS₁_out, List.append_nil, List.reverse_reverse]
    exact List.map_id _
  have hS₂_m0_eq : S₂ (ιK M.tm.k₀) = List.map M.inputAlphabet.invFun inp := by
    rw [hS₂_m0, hS₁_m M.tm.k₀, List.append_nil, List.reverse_reverse]
    rfl
  have hS₂_in : S₂ kIn = [] := by
    rw [hS₂_oth kIn (inr_ne_inr (by decide : (0 : Fin 3) ≠ 2))
      (inr_ne_inr (by decide : (0 : Fin 3) ≠ 1)) (inr_ne_inl _ _), hS₁_in]
  -- Step 3: run M
  obtain ⟨t, S₃, ht, hst₃, hS₃_m1, hS₃_mne, hS₃_bg⟩ :=
    lift_finTM2_steps M.tm m ιK hιK (fun k => Equiv.refl _) Sum.inl ισ πσ
      (fun _ => rfl) (some (Sum.inr 2)) initVar (fun _ => rfl) (M.outputsFun a) S₂
      (hS₂_m0_eq.trans (map_equiv_refl (List.map M.inputAlphabet.invFun inp)).symm)
      (fun k hk => by
        rw [hS₂_oth (ιK k) (inl_ne_inr _ _) (inl_ne_inr _ _)
          (fun h => hk (hιK h)), hS₁_m k])
  replace hS₃_m1 : S₃ (ιK M.tm.k₁) = outM := hS₃_m1.trans (map_equiv_refl outM)
  have hS₃_in : S₃ kIn = [] := by
    rw [hS₃_bg kIn (fun _ => inr_ne_inl _ _), hS₂_in]
  have hS₃_out : S₃ kOut = inp := by
    rw [hS₃_bg kOut (fun _ => inr_ne_inl _ _), hS₂_out_eq]
  have hS₃_scr : S₃ kScr = [] := by
    rw [hS₃_bg kScr (fun _ => inr_ne_inl _ _), hS₂_scr]
  -- Step 4: push Γ'.blank onto kOut
  let S₄ := Function.update S₃ kOut (Computability.Γ'.blank :: S₃ kOut)
  have hst₄ : Steps (TM2.step m) ⟨some (Sum.inr 2), initVar, S₃⟩
      ⟨some (Sum.inr 3), initVar, S₄⟩ 1 :=
    Steps.single rfl
  have hS₄_out : S₄ kOut = Computability.Γ'.blank :: inp := by
    simp only [S₄, Function.update_self, hS₃_out]
  have hS₄_ne : ∀ k : K, k ≠ kOut → S₄ k = S₃ k := fun k hk =>
    Function.update_of_ne hk _ S₃
  have hS₄_m1 : S₄ (ιK M.tm.k₁) = outM :=
    (hS₄_ne (ιK M.tm.k₁) (inl_ne_inr _ _)).trans hS₃_m1
  have hS₄_scr : S₄ kScr = [] :=
    (hS₄_ne kScr (inr_ne_inr (by decide : (2 : Fin 3) ≠ 1))).trans hS₃_scr
  have hS₄_in : S₄ kIn = [] :=
    (hS₄_ne kIn (inr_ne_inr (by decide : (0 : Fin 3) ≠ 1))).trans hS₃_in
  -- Step 5: revMove M.k₁ → kScr
  obtain ⟨S₅, hst₅, hS₅_m1, hS₅_scr, hS₅_oth⟩ :=
    revMove_steps m (kSrc := ιK M.tm.k₁) (kDst := kScr) (inl_ne_inr _ _)
      (fun x => M.outputAlphabet x) id injT projT (fun _ => rfl)
      (Sum.inr 3) (some (Sum.inr 4)) initVar rfl outM S₄ initVar hS₄_m1
  have hS₅_scr_eq : S₅ kScr = out.reverse := by
    rw [hS₅_scr, hS₄_scr, List.append_nil]
    exact map_reverse_apply_invFun M.outputAlphabet out
  have hS₅_out : S₅ kOut = Computability.Γ'.blank :: inp := by
    rw [hS₅_oth kOut (inr_ne_inl _ _) (inr_ne_inr (by decide : (1 : Fin 3) ≠ 2)), hS₄_out]
  -- Step 6: revMove kScr → kOut and halt
  obtain ⟨S₆, hst₆, hS₆_scr, hS₆_out, hS₆_oth⟩ :=
    revMove_steps m (kSrc := kScr) (kDst := kOut) (inr_ne_inr (by decide : (2 : Fin 3) ≠ 1))
      id id injT projT (fun _ => rfl) (Sum.inr 4) none initVar rfl
      out.reverse S₅ initVar hS₅_scr_eq
  have henc_a := henc a
  rw [map_cast_rfl, map_cast_rfl, map_cast_rfl] at henc_a
  have hend : (⟨none, initVar, S₆⟩ : tm.Cfg) = haltList tm (encp (f a, a)) := by
    refine eq_haltList tm (encp (f a, a)) S₆ ?_ ?_
    · change S₆ kOut = encp (f a, a)
      rw [hS₆_out, hS₅_out, List.reverse_reverse, henc_a,
        List.append_assoc, List.singleton_append]
      exact congrArg (· ++ Computability.Γ'.blank :: inp) (List.map_id out)
    · intro k hk
      rcases k with km | ⟨_ | _ | _ | i, hi⟩
      · rw [hS₆_oth (.inl km) (inl_ne_inr _ _) (inl_ne_inr _ _)]
        by_cases hkm : km = M.tm.k₁
        · subst hkm; exact hS₅_m1
        · rw [hS₅_oth (.inl km) (fun h => hkm (Sum.inl.inj h)) (inl_ne_inr _ _)]
          exact (hS₄_ne (Sum.inl km) (inl_ne_inr _ _)).trans (hS₃_mne km hkm)
      · change S₆ kIn = []
        rw [hS₆_oth kIn (inr_ne_inr (by decide : (0 : Fin 3) ≠ 2))
            (inr_ne_inr (by decide : (0 : Fin 3) ≠ 1)),
          hS₅_oth kIn (inr_ne_inl _ _) (inr_ne_inr (by decide : (0 : Fin 3) ≠ 2)), hS₄_in]
      · exact absurd rfl hk
      · exact hS₆_scr
      · omega
  have hall := ((((hst₁.trans hst₂).trans hst₃).trans hst₄).trans hst₅).trans hst₆
  rw [hend] at hall
  change Nonempty (EvalsToInTime (TM2.step m)
    (initList tm (List.map id inp))
    (some (haltList tm (List.map id (encp (f a, a)))))
    (timePoly.eval inp.length))
  rw [List.map_id, List.map_id]
  refine ⟨hall.toEvalsToInTime ?_⟩
  have hout_le : out.length ≤ P.eval inp.length := hP a
  have hinpr : inp.reverse.length = inp.length := List.length_reverse
  have houtM : outM.length = out.length := List.length_map _
  have houtr : out.reverse.length = out.length := List.length_reverse
  have ht' : t ≤ M.time.eval inp.length := ht
  simp only [timePoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

/-! ## 7. Tagged-sum elimination -/

/-- Eliminate a tagged sum (leading `.bit false` / `.bit true`) in polynomial time. -/
theorem tm2_sumElim {α β γ : Type}
    {ea : Computability.FinEncoding α} {eb : Computability.FinEncoding β}
    {ec : Computability.FinEncoding γ} {es : Computability.FinEncoding (α ⊕ β)}
    (hea : ea.Γ = Computability.Γ') (heb : eb.Γ = Computability.Γ')
    (hes : es.Γ = Computability.Γ')
    (hes_l : ∀ a : α, (es.encode (.inl a)).map (cast hes) =
      Computability.Γ'.bit false :: (ea.encode a).map (cast hea))
    (hes_r : ∀ b : β, (es.encode (.inr b)).map (cast hes) =
      Computability.Γ'.bit true :: (eb.encode b).map (cast heb))
    {f : α → γ} {g : β → γ}
    (hf : Nonempty (Turing.TM2ComputableInPolyTime ea ec f))
    (hg : Nonempty (Turing.TM2ComputableInPolyTime eb ec g)) :
    Nonempty (Turing.TM2ComputableInPolyTime es ec (Sum.elim f g)) := by
  rcases ea with ⟨⟨Γa, enca, deca, hda⟩, fa⟩
  rcases eb with ⟨⟨Γb, encb, decb, hdb⟩, fb⟩
  rcases es with ⟨⟨Γs, encs, decs, hds⟩, fs⟩
  dsimp only at hea heb hes hes_l hes_r
  subst hea; subst heb; subst hes
  rcases hf with ⟨M₁⟩
  rcases hg with ⟨M₂⟩
  obtain ⟨P₁, hP₁⟩ := tm2_output_len_poly M₁
  obtain ⟨P₂, hP₂⟩ := tm2_output_len_poly M₂
  dsimp only at hP₁ hP₂
  letI := M₁.tm.kDecidableEq
  letI := M₁.tm.kFin
  letI := M₁.tm.ΛFin
  letI := M₁.tm.σFin
  letI := M₂.tm.kDecidableEq
  letI := M₂.tm.kFin
  letI := M₂.tm.ΛFin
  letI := M₂.tm.σFin
  letI := ec.ΓFin
  let K : Type := M₁.tm.K ⊕ (M₂.tm.K ⊕ Fin 4)
  let Γaux : Fin 4 → Type := fun i =>
    match i with
    | ⟨0, _⟩ => Computability.Γ'
    | ⟨1, _⟩ => ec.Γ
    | ⟨2, _⟩ => Computability.Γ'
    | ⟨_, _⟩ => ec.Γ
  let Γ : K → Type := Sum.elim M₁.tm.Γ (Sum.elim M₂.tm.Γ Γaux)
  let Λ : Type := M₁.tm.Λ ⊕ (M₂.tm.Λ ⊕ Fin 8)
  let σ : Type := M₁.tm.σ ⊕ (M₂.tm.σ ⊕ (Option Computability.Γ' ⊕ Option ec.Γ))
  let ιK₁ : M₁.tm.K → K := Sum.inl
  let ιK₂ : M₂.tm.K → K := fun k => Sum.inr (Sum.inl k)
  let kIn : K := Sum.inr (Sum.inr 0)
  let kOut : K := Sum.inr (Sum.inr 1)
  let kScrIn : K := Sum.inr (Sum.inr 2)
  let kScrOut : K := Sum.inr (Sum.inr 3)
  let lAux : Fin 8 → Λ := fun i => Sum.inr (Sum.inr i)
  let initVar : σ := Sum.inr (Sum.inr (Sum.inl none))
  let ισ₁ : M₁.tm.σ → σ := Sum.inl
  let πσ₁ : σ → M₁.tm.σ := fun v => match v with | .inl x => x | _ => M₁.tm.initialState
  let ισ₂ : M₂.tm.σ → σ := fun x => Sum.inr (Sum.inl x)
  let πσ₂ : σ → M₂.tm.σ := fun v => match v with | .inr (.inl x) => x | _ => M₂.tm.initialState
  let injIn : Option Computability.Γ' → σ := fun o => Sum.inr (Sum.inr (Sum.inl o))
  let projIn : σ → Option Computability.Γ' :=
    fun v => match v with | .inr (.inr (.inl o)) => o | _ => none
  let injOut : Option ec.Γ → σ := fun o => Sum.inr (Sum.inr (Sum.inr o))
  let projOut : σ → Option ec.Γ :=
    fun v => match v with | .inr (.inr (.inr o)) => o | _ => none
  let isBitFalse : σ → Bool := fun v =>
    match projIn v with
    | some (.bit false) => true
    | _ => false
  let m : Λ → TM2.Stmt Γ Λ σ := fun l =>
    match l with
    | .inl l₁ =>
        liftStmt ιK₁ (fun k => Equiv.refl (M₁.tm.Γ k)) Sum.inl ισ₁ πσ₁
          (some (lAux 3)) initVar (M₁.tm.m l₁)
    | .inr (.inl l₂) =>
        liftStmt ιK₂ (fun k => Equiv.refl (M₂.tm.Γ k)) (fun l => Sum.inr (Sum.inl l)) ισ₂ πσ₂
          (some (lAux 6)) initVar (M₂.tm.m l₂)
    | .inr (.inr ⟨0, _⟩) =>
        .pop kIn (fun _ o => injIn o)
          (.branch isBitFalse
            (.load (fun _ => initVar) (.goto fun _ => lAux 1))
            (.load (fun _ => initVar) (.goto fun _ => lAux 4)))
    | .inr (.inr ⟨1, _⟩) =>
        revMoveStmt kIn kScrIn id id injIn projIn (lAux 1) (some (lAux 2)) initVar
    | .inr (.inr ⟨2, _⟩) =>
        revMoveStmt kScrIn (ιK₁ M₁.tm.k₀) id M₁.inputAlphabet.invFun
          injIn projIn (lAux 2) (some (Sum.inl M₁.tm.main)) (ισ₁ M₁.tm.initialState)
    | .inr (.inr ⟨3, _⟩) =>
        revMoveStmt (ιK₁ M₁.tm.k₁) kScrOut (fun x => M₁.outputAlphabet x) id
          injOut projOut (lAux 3) (some (lAux 7)) initVar
    | .inr (.inr ⟨4, _⟩) =>
        revMoveStmt kIn kScrIn id id injIn projIn (lAux 4) (some (lAux 5)) initVar
    | .inr (.inr ⟨5, _⟩) =>
        revMoveStmt kScrIn (ιK₂ M₂.tm.k₀) id M₂.inputAlphabet.invFun
          injIn projIn (lAux 5) (some (Sum.inr (Sum.inl M₂.tm.main))) (ισ₂ M₂.tm.initialState)
    | .inr (.inr ⟨6, _⟩) =>
        revMoveStmt (ιK₂ M₂.tm.k₁) kScrOut (fun x => M₂.outputAlphabet x) id
          injOut projOut (lAux 6) (some (lAux 7)) initVar
    | .inr (.inr ⟨_, _⟩) =>
        revMoveStmt kScrOut kOut id id injOut projOut (lAux 7) none initVar
  let tm : FinTM2 := {
    K := K
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := kIn
    k₁ := kOut
    Γ := Γ
    Λ := Λ
    main := lAux 0
    ΛFin := inferInstance
    σ := σ
    initialState := initVar
    σFin := inferInstance
    Γk₀Fin := (inferInstance : Fintype Computability.Γ')
    m := m
  }
  let timePoly : Polynomial ℕ :=
    Polynomial.X + Polynomial.X + M₁.time + M₂.time + P₁ + P₁ + P₂ + P₂ + Polynomial.C 5
  have hιK₁ : Function.Injective ιK₁ := Sum.inl_injective
  have hιK₂ : Function.Injective ιK₂ := Sum.inr_injective.comp Sum.inl_injective
  refine ⟨⟨⟨tm, Equiv.refl Computability.Γ', Equiv.refl ec.Γ⟩,
    timePoly, fun x => Classical.choice ?_⟩⟩
  cases x with
  | inl a =>
    have htag := hes_l a
    rw [map_cast_rfl, map_cast_rfl] at htag
    let inp := enca a
    let out := ec.encode (f a)
    let outM := List.map M₁.outputAlphabet.invFun out
    let S₀ := (initList tm (Computability.Γ'.bit false :: inp)).stk
    let S₁ := Function.update S₀ kIn inp
    have hS₀_in : S₀ kIn = Computability.Γ'.bit false :: inp := initList_stk_self tm _
    have hS₁_ne : ∀ k, k ≠ kIn → S₁ k = [] := fun k hk => by
      simp only [S₁, Function.update_of_ne hk]
      exact initList_stk_ne tm _ hk
    have hst₀ : Steps (TM2.step m) ⟨some (lAux 0), initVar, S₀⟩
        ⟨some (lAux 1), initVar, S₁⟩ 1 := by
      apply Steps.single
      change some (TM2.stepAux (m (lAux 0)) initVar S₀) = _
      simp only [m, lAux, TM2.stepAux, hS₀_in, List.head?_cons, List.tail_cons,
        isBitFalse, projIn, injIn, cond_true, S₁]
    obtain ⟨S₂, hst₁, hS₂_in, hS₂_scr, hS₂_oth⟩ :=
      revMove_steps m (kSrc := kIn) (kDst := kScrIn)
        (inr_ne_inr (inr_ne_inr (by decide : (0 : Fin 4) ≠ 2)))
        id id injIn projIn (fun _ => rfl) (lAux 1) (some (lAux 2)) initVar rfl
        inp S₁ initVar (Function.update_self kIn inp S₀)
    have hS₂_scr_eq : S₂ kScrIn = inp.reverse := by
      rw [hS₂_scr, hS₁_ne kScrIn (inr_ne_inr (inr_ne_inr (by decide : (2 : Fin 4) ≠ 0))),
        List.append_nil]
      exact List.map_id _
    obtain ⟨S₃, hst₂, hS₃_scr, hS₃_m0, hS₃_oth⟩ :=
      revMove_steps m (kSrc := kScrIn) (kDst := ιK₁ M₁.tm.k₀) (inr_ne_inl _ _)
        id M₁.inputAlphabet.invFun injIn projIn (fun _ => rfl)
        (lAux 2) (some (Sum.inl M₁.tm.main)) (ισ₁ M₁.tm.initialState) rfl
        inp.reverse S₂ initVar hS₂_scr_eq
    have hS₂_ne : ∀ k, k ≠ kIn → k ≠ kScrIn → S₂ k = [] := fun k h1 h2 => by
      rw [hS₂_oth k h1 h2, hS₁_ne k h1]
    have hS₃_m0_eq : S₃ (ιK₁ M₁.tm.k₀) = List.map M₁.inputAlphabet.invFun inp := by
      rw [hS₃_m0, hS₂_ne _ (inl_ne_inr _ _) (inl_ne_inr _ _),
        List.append_nil, List.reverse_reverse]
      rfl
    have hS₃_empty : ∀ k, k ≠ ιK₁ M₁.tm.k₀ → S₃ k = [] := by
      intro k hk
      by_cases hks : k = kScrIn
      · subst hks; exact hS₃_scr
      · rw [hS₃_oth k hks hk]
        by_cases hki : k = kIn
        · subst hki; exact hS₂_in
        · exact hS₂_ne k hki hks
    obtain ⟨t₁, S₄, ht₁, hst₃, hS₄_m1, hS₄_mne, hS₄_bg⟩ :=
      lift_finTM2_steps M₁.tm m ιK₁ hιK₁ (fun k => Equiv.refl _) Sum.inl ισ₁ πσ₁
        (fun _ => rfl) (some (lAux 3)) initVar (fun _ => rfl) (M₁.outputsFun a) S₃
        (hS₃_m0_eq.trans (map_equiv_refl (List.map M₁.inputAlphabet.invFun inp)).symm)
        (fun k hk => hS₃_empty (ιK₁ k) (fun h => hk (hιK₁ h)))
    replace hS₄_m1 : S₄ (ιK₁ M₁.tm.k₁) = outM := hS₄_m1.trans (map_equiv_refl outM)
    have hS₄_empty : ∀ k, k ≠ ιK₁ M₁.tm.k₁ → S₄ k = [] := by
      intro k hk
      rcases k with k₁ | r
      · exact hS₄_mne k₁ (fun h => hk (by subst h; rfl))
      · rw [hS₄_bg (.inr r) (fun _ => inr_ne_inl _ _)]
        exact hS₃_empty (.inr r) (inr_ne_inl _ _)
    obtain ⟨S₅, hst₄, hS₅_m1, hS₅_scr, hS₅_oth⟩ :=
      revMove_steps m (kSrc := ιK₁ M₁.tm.k₁) (kDst := kScrOut) (inl_ne_inr _ _)
        (fun x => M₁.outputAlphabet x) id injOut projOut (fun _ => rfl)
        (lAux 3) (some (lAux 7)) initVar rfl outM S₄ initVar hS₄_m1
    have hS₅_scr_eq : S₅ kScrOut = out.reverse := by
      rw [hS₅_scr, hS₄_empty kScrOut (inr_ne_inl _ _), List.append_nil]
      exact map_reverse_apply_invFun M₁.outputAlphabet out
    have hS₅_empty : ∀ k, k ≠ kScrOut → S₅ k = [] := by
      intro k hk
      by_cases hkm : k = ιK₁ M₁.tm.k₁
      · subst hkm; exact hS₅_m1
      · rw [hS₅_oth k hkm hk, hS₄_empty k hkm]
    obtain ⟨S₆, hst₅, hS₆_scr, hS₆_out, hS₆_oth⟩ :=
      revMove_steps m (kSrc := kScrOut) (kDst := kOut)
        (inr_ne_inr (inr_ne_inr (by decide : (3 : Fin 4) ≠ 1)))
        id id injOut projOut (fun _ => rfl) (lAux 7) none initVar rfl
        out.reverse S₅ initVar hS₅_scr_eq
    have hend : (⟨none, initVar, S₆⟩ : tm.Cfg) = haltList tm out := by
      refine eq_haltList tm out S₆ ?_ ?_
      · change S₆ kOut = out
        rw [hS₆_out, hS₅_empty kOut (inr_ne_inr (inr_ne_inr (by decide : (1 : Fin 4) ≠ 3))),
          List.append_nil, List.reverse_reverse]
        exact List.map_id _
      · intro k hk
        by_cases hks : k = kScrOut
        · subst hks; exact hS₆_scr
        · rw [hS₆_oth k hks hk, hS₅_empty k hks]
    have hall := ((((hst₀.trans hst₁).trans hst₂).trans hst₃).trans hst₄).trans hst₅
    rw [hend] at hall
    have htag' : encs (.inl a) = Computability.Γ'.bit false :: inp := htag
    change Nonempty (EvalsToInTime (TM2.step m)
      (initList tm (List.map id (encs (.inl a))))
      (some (haltList tm (List.map id out)))
      (timePoly.eval (encs (.inl a)).length))
    rw [List.map_id, List.map_id, htag']
    refine ⟨hall.toEvalsToInTime ?_⟩
    have hle : inp.length ≤ (Computability.Γ'.bit false :: inp).length := by simp
    have ht₁' : t₁ ≤ M₁.time.eval (Computability.Γ'.bit false :: inp).length :=
      ht₁.trans (poly_eval_mono M₁.time hle)
    have hout_le : out.length ≤ P₁.eval (Computability.Γ'.bit false :: inp).length :=
      (hP₁ a).trans (poly_eval_mono P₁ hle)
    have hinpr : inp.reverse.length = inp.length := List.length_reverse
    have houtM : outM.length = out.length := List.length_map _
    have houtr : out.reverse.length = out.length := List.length_reverse
    simp only [timePoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
  | inr b =>
    have htag := hes_r b
    rw [map_cast_rfl, map_cast_rfl] at htag
    let inp := encb b
    let out := ec.encode (g b)
    let outM := List.map M₂.outputAlphabet.invFun out
    let S₀ := (initList tm (Computability.Γ'.bit true :: inp)).stk
    let S₁ := Function.update S₀ kIn inp
    have hS₀_in : S₀ kIn = Computability.Γ'.bit true :: inp := initList_stk_self tm _
    have hS₁_ne : ∀ k, k ≠ kIn → S₁ k = [] := fun k hk => by
      simp only [S₁, Function.update_of_ne hk]
      exact initList_stk_ne tm _ hk
    have hst₀ : Steps (TM2.step m) ⟨some (lAux 0), initVar, S₀⟩
        ⟨some (lAux 4), initVar, S₁⟩ 1 := by
      apply Steps.single
      change some (TM2.stepAux (m (lAux 0)) initVar S₀) = _
      simp only [m, lAux, TM2.stepAux, hS₀_in, List.head?_cons, List.tail_cons,
        isBitFalse, projIn, injIn, cond_false, S₁]
    obtain ⟨S₂, hst₁, hS₂_in, hS₂_scr, hS₂_oth⟩ :=
      revMove_steps m (kSrc := kIn) (kDst := kScrIn)
        (inr_ne_inr (inr_ne_inr (by decide : (0 : Fin 4) ≠ 2)))
        id id injIn projIn (fun _ => rfl) (lAux 4) (some (lAux 5)) initVar rfl
        inp S₁ initVar (Function.update_self kIn inp S₀)
    have hS₂_scr_eq : S₂ kScrIn = inp.reverse := by
      rw [hS₂_scr, hS₁_ne kScrIn (inr_ne_inr (inr_ne_inr (by decide : (2 : Fin 4) ≠ 0))),
        List.append_nil]
      exact List.map_id _
    obtain ⟨S₃, hst₂, hS₃_scr, hS₃_m0, hS₃_oth⟩ :=
      revMove_steps m (kSrc := kScrIn) (kDst := ιK₂ M₂.tm.k₀) (inr_ne_inr (inr_ne_inl _ _))
        id M₂.inputAlphabet.invFun injIn projIn (fun _ => rfl)
        (lAux 5) (some (Sum.inr (Sum.inl M₂.tm.main))) (ισ₂ M₂.tm.initialState) rfl
        inp.reverse S₂ initVar hS₂_scr_eq
    have hS₂_ne : ∀ k, k ≠ kIn → k ≠ kScrIn → S₂ k = [] := fun k h1 h2 => by
      rw [hS₂_oth k h1 h2, hS₁_ne k h1]
    have hS₃_m0_eq : S₃ (ιK₂ M₂.tm.k₀) = List.map M₂.inputAlphabet.invFun inp := by
      rw [hS₃_m0, hS₂_ne _ (inr_ne_inr (inl_ne_inr _ _)) (inr_ne_inr (inl_ne_inr _ _)),
        List.append_nil, List.reverse_reverse]
      rfl
    have hS₃_empty : ∀ k, k ≠ ιK₂ M₂.tm.k₀ → S₃ k = [] := by
      intro k hk
      by_cases hks : k = kScrIn
      · subst hks; exact hS₃_scr
      · rw [hS₃_oth k hks hk]
        by_cases hki : k = kIn
        · subst hki; exact hS₂_in
        · exact hS₂_ne k hki hks
    obtain ⟨t₂, S₄, ht₂, hst₃, hS₄_m1, hS₄_mne, hS₄_bg⟩ :=
      lift_finTM2_steps M₂.tm m ιK₂ hιK₂ (fun k => Equiv.refl _)
        (fun l => Sum.inr (Sum.inl l)) ισ₂ πσ₂ (fun _ => rfl)
        (some (lAux 6)) initVar (fun _ => rfl) (M₂.outputsFun b) S₃
        (hS₃_m0_eq.trans (map_equiv_refl (List.map M₂.inputAlphabet.invFun inp)).symm)
        (fun k hk => hS₃_empty (ιK₂ k) (fun h => hk (hιK₂ h)))
    replace hS₄_m1 : S₄ (ιK₂ M₂.tm.k₁) = outM := hS₄_m1.trans (map_equiv_refl outM)
    have hS₄_empty : ∀ k, k ≠ ιK₂ M₂.tm.k₁ → S₄ k = [] := by
      intro k hk
      rcases k with k₁ | (k₂ | r)
      · rw [hS₄_bg (.inl k₁) (fun _ => inl_ne_inr _ _)]
        exact hS₃_empty (.inl k₁) (inl_ne_inr _ _)
      · exact hS₄_mne k₂ (fun h => hk (by subst h; rfl))
      · rw [hS₄_bg (.inr (.inr r)) (fun _ => inr_ne_inr (inr_ne_inl _ _))]
        exact hS₃_empty (.inr (.inr r)) (inr_ne_inr (inr_ne_inl _ _))
    obtain ⟨S₅, hst₄, hS₅_m1, hS₅_scr, hS₅_oth⟩ :=
      revMove_steps m (kSrc := ιK₂ M₂.tm.k₁) (kDst := kScrOut) (inr_ne_inr (inl_ne_inr _ _))
        (fun x => M₂.outputAlphabet x) id injOut projOut (fun _ => rfl)
        (lAux 6) (some (lAux 7)) initVar rfl outM S₄ initVar hS₄_m1
    have hS₅_scr_eq : S₅ kScrOut = out.reverse := by
      rw [hS₅_scr, hS₄_empty kScrOut (inr_ne_inr (inr_ne_inl _ _)), List.append_nil]
      exact map_reverse_apply_invFun M₂.outputAlphabet out
    have hS₅_empty : ∀ k, k ≠ kScrOut → S₅ k = [] := by
      intro k hk
      by_cases hkm : k = ιK₂ M₂.tm.k₁
      · subst hkm; exact hS₅_m1
      · rw [hS₅_oth k hkm hk, hS₄_empty k hkm]
    obtain ⟨S₆, hst₅, hS₆_scr, hS₆_out, hS₆_oth⟩ :=
      revMove_steps m (kSrc := kScrOut) (kDst := kOut)
        (inr_ne_inr (inr_ne_inr (by decide : (3 : Fin 4) ≠ 1)))
        id id injOut projOut (fun _ => rfl) (lAux 7) none initVar rfl
        out.reverse S₅ initVar hS₅_scr_eq
    have hend : (⟨none, initVar, S₆⟩ : tm.Cfg) = haltList tm out := by
      refine eq_haltList tm out S₆ ?_ ?_
      · change S₆ kOut = out
        rw [hS₆_out, hS₅_empty kOut (inr_ne_inr (inr_ne_inr (by decide : (1 : Fin 4) ≠ 3))),
          List.append_nil, List.reverse_reverse]
        exact List.map_id _
      · intro k hk
        by_cases hks : k = kScrOut
        · subst hks; exact hS₆_scr
        · rw [hS₆_oth k hks hk, hS₅_empty k hks]
    have hall := ((((hst₀.trans hst₁).trans hst₂).trans hst₃).trans hst₄).trans hst₅
    rw [hend] at hall
    have htag' : encs (.inr b) = Computability.Γ'.bit true :: inp := htag
    change Nonempty (EvalsToInTime (TM2.step m)
      (initList tm (List.map id (encs (.inr b))))
      (some (haltList tm (List.map id out)))
      (timePoly.eval (encs (.inr b)).length))
    rw [List.map_id, List.map_id, htag']
    refine ⟨hall.toEvalsToInTime ?_⟩
    have hle : inp.length ≤ (Computability.Γ'.bit true :: inp).length := by simp
    have ht₂' : t₂ ≤ M₂.time.eval (Computability.Γ'.bit true :: inp).length :=
      ht₂.trans (poly_eval_mono M₂.time hle)
    have hout_le : out.length ≤ P₂.eval (Computability.Γ'.bit true :: inp).length :=
      (hP₂ b).trans (poly_eval_mono P₂ hle)
    have hinpr : inp.reverse.length = inp.length := List.length_reverse
    have houtM : outM.length = out.length := List.length_map _
    have houtr : out.reverse.length = out.length := List.length_reverse
    simp only [timePoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

end UL.Proof_clm_d_main
