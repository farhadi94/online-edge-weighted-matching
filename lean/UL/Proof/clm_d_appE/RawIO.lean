import UL.Proof.clm_d_main.H1_TM2Comb
import UL.Proof.clm_d_main.H3_AlgoSpec
import UL.Proof.clm_d_finite_lp.Race4.PolySolve
import UL.Proof.clm_e_impl.ExtBridge
set_option autoImplicit false

/-! # From `Poly` functions and Turing machines on ad hoc encodings to the cost language

`ext_total` turns a polynomial-time Turing machine `g : In → List ℚ` on an ad hoc encoding of `In`
(such as the encodings of `S_clm_d_main`) into a program of the cost language on a data type `A`
of which `In` is the decidable set of valid values: the program returns `[]` on invalid values.
The translation of the canonical encoding of `A` into the encoding of `In` is written in the
verified library `Poly` of `clm_d_finite_lp/Race4`. -/

namespace UL.Proof_clm_d_appE

open Computability Turing UL.CostModel
open UL.Proof_clm_d_finite_lp UL.Proof_clm_d_finite_lp.Race4

/-! ### Symbol lists as values -/

/-- Inner code of a symbol. -/
def symInner : Γ' → List Γ'
  | .bra => [.bit true, .bit true]
  | .ket => [.bit false, .bit false]
  | .blank => [.blank]
  | .comma => [.comma]
  | .bit b => [.bit b]

instance instPEncSym : PEnc Γ' where
  enc a := .bra :: symInner a ++ [.ket]
  isAtom a := ⟨symInner a, Balanced.of_no_braket (by cases a <;> simp [symInner]), rfl⟩

/-! ### Printing a symbol list -/

/-- Two-stack state. -/
def st (u v : List Γ') : Stk (Fin 2) := fun k => if k = 0 then u else v

lemma st_zero (u v : List Γ') : st u v 0 = u := rfl
lemma st_one (u v : List Γ') : st u v 1 = v := rfl
lemma upd_zero (u v u' : List Γ') : upd (st u v) 0 u' = st u' v := by
  funext k; fin_cases k <;> simp [st, Function.update]
lemma upd_one (u v v' : List Γ') : upd (st u v) 1 v' = st u v' := by
  funext k; fin_cases k <;> simp [st, Function.update]
lemma single_eq_st (u : List Γ') : (singleStk 0 u : Stk (Fin 2)) = st u [] := by
  funext k; fin_cases k <;> simp [st, singleStk]

lemma pop0 (x : Γ') (u v : List Γ') : ExecIn (Cmd.pop 0) (st (x :: u) v) (st u v) 1 :=
  (ExecIn.pop 0 _).eq_out (by rw [upd_zero]; rfl)
lemma push1 (a : Γ') (u v : List Γ') : ExecIn (Cmd.push 1 a) (st u v) (st u (a :: v)) 1 :=
  (ExecIn.push 1 a _).eq_out (by rw [upd_one]; rfl)

/-- The symbol with inner code `[a, a]`. -/
def dblSym : Γ' → Γ'
  | .bit true => .bra
  | _ => .ket

def unquoteTail (a : Γ') : Γ' → Cmd (Fin 2)
  | .ket => (Cmd.pop 0).seq (Cmd.push 1 a)
  | _ => (Cmd.pop 0).seq ((Cmd.pop 0).seq (Cmd.push 1 (dblSym a)))

def unquoteBody : Cmd (Fin 2) :=
  (Cmd.pop 0).seq (.caseTop 0 .nop fun a =>
    (Cmd.pop 0).seq (.caseTop 0 .nop (unquoteTail a)))

lemma unquoteBody_exec (a : Γ') (u v : List Γ') :
    ExecIn unquoteBody (st (PEnc.enc a ++ u) v) (st u (a :: v)) 8 := by
  have single : ∀ x : Γ', x ≠ .ket →
      ExecIn unquoteBody (st (.bra :: x :: .ket :: u) v) (st u (x :: v)) 8 := fun x _ =>
    ((pop0 _ _ _).seq (ExecIn.caseTop_cons (by rw [st_zero])
      ((pop0 _ _ _).seq (ExecIn.caseTop_cons (by rw [st_zero])
        ((pop0 _ _ _).seq (push1 x u v)))))).weaken (by norm_num)
  have double : ∀ b : Bool,
      ExecIn unquoteBody (st (.bra :: .bit b :: .bit b :: .ket :: u) v)
        (st u (dblSym (.bit b) :: v)) 8 := fun b =>
    ((pop0 _ _ _).seq (ExecIn.caseTop_cons (by rw [st_zero])
      ((pop0 _ _ _).seq (ExecIn.caseTop_cons (by rw [st_zero])
        ((pop0 _ _ _).seq ((pop0 _ _ _).seq (push1 _ u v))))))).weaken (by norm_num)
  cases a with
  | blank => exact single .blank (by simp)
  | comma => exact single .comma (by simp)
  | bit b => exact single (.bit b) (by simp)
  | bra => exact double true
  | ket => exact double false

def isBra : Option Γ' → Bool
  | some .bra => true
  | _ => false

def unquoteLoop : Cmd (Fin 2) := .whileTop 0 isBra unquoteBody

lemma unquoteLoop_exec : ∀ (w : List Γ') (v : List Γ'),
    ExecIn unquoteLoop (st (w.flatMap PEnc.enc ++ [.ket]) v) (st [.ket] (w.reverse ++ v))
      (9 * w.length + 1) := by
  intro w
  induction w with
  | nil =>
    intro v
    exact ExecIn.whileTop_false rfl
  | cons a w ih =>
    intro v
    have h1 := unquoteBody_exec a (w.flatMap PEnc.enc ++ [.ket]) v
    have h2 := ih (a :: v)
    have h3 : ExecIn unquoteLoop
        (st (PEnc.enc a ++ (w.flatMap PEnc.enc ++ [.ket])) v) _ _ :=
      ExecIn.whileTop_true (by rfl) h1 h2
    rw [List.flatMap_cons, List.append_assoc]
    refine (h3.eq_out ?_).weaken ?_
    · simp
    · simp only [List.length_cons]; omega

/-- Print a symbol list. -/
def unquote : Cmd (Fin 2) :=
  (Cmd.pop 0).seq (unquoteLoop.seq ((Cmd.pop 0).seq (revMove 1 0)))

lemma revMove10_exec (v : List Γ') :
    ExecIn (revMove 1 0) (st [] v) (singleStk 0 v.reverse) (4 * v.length + 1) := by
  have h := revMove_exec (K := Fin 2) (src := 1) (dst := 0) (by decide) (st [] v)
  refine h.eq_out ?_
  rw [upd_one, upd_zero, single_eq_st]
  simp [st_one, st_zero]

lemma unquote_exec (w : List Γ') :
    ExecIn unquote (singleStk 0 (PEnc.enc w)) (singleStk 0 w) (13 * w.length + 4) := by
  have h1 := pop0 .bra (w.flatMap PEnc.enc ++ [.ket]) []
  have h2 := unquoteLoop_exec w []
  have h3 := pop0 .ket [] (w.reverse ++ [])
  have h4 := revMove10_exec (w.reverse ++ [])
  have h := h1.seq (h2.seq (h3.seq h4))
  rw [single_eq_st]
  refine (h.eq_out ?_).weaken ?_
  · simp
  · simp only [List.append_nil, List.length_reverse]; omega

lemma symlist_length_le (w : List Γ') : w.length ≤ (PEnc.enc w).length := by
  have := list_length_le_enc w
  omega

/-- A function whose encoded output is a `Poly`-computable symbol string is computable in
polynomial time by a Turing machine. -/
theorem tm2_of_polyString {α β : Type} [PEnc α] (ea : FinEncoding α) (eb : FinEncoding β)
    (hΓa : ea.Γ = Γ') (hΓb : eb.Γ = Γ')
    (ha : ∀ a, (ea.encode a).map (cast hΓa) = PEnc.enc a)
    (f : α → β) (str : α → List Γ') (hstr : ∀ a, (eb.encode (f a)).map (cast hΓb) = str a)
    (hp : Poly str) : Nonempty (TM2ComputableInPolyTime ea eb f) := by
  obtain ⟨Q, hQ⟩ := hp.size_bound
  obtain ⟨m, c, P, hc⟩ := hp
  let M := max m 1
  refine cmd_tm2ComputableInPolyTime ea eb hΓa hΓb f
    ((liftCmd (le_max_left m 1) c).seq (liftCmd (le_max_right m 1) unquote)) 0 0
    (P + (13 * Q + 4)) fun a => ?_
  rw [ha, hstr]
  have hlen : (ea.encode a).length = (PEnc.enc a).length := by rw [← ha a, List.length_map]
  rw [hlen]
  have h1 := liftCmd_single (le_max_left m 1) (hc a)
  have h2 := liftCmd_single (le_max_right m 1) (unquote_exec (str a))
  refine (h1.seq h2).weaken ?_
  have h3 := (symlist_length_le (str a)).trans (hQ a)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
  omega

/-! ### Bracketing the output list -/

def requoteBody : Cmd (Fin 2) :=
  (Cmd.push 1 .bra).seq ((revMoveUntil 0 1 (fun a => decide (a = .ket))).seq
    ((Cmd.pop 0).seq (Cmd.push 1 .ket)))

def requoteLoop : Cmd (Fin 2) := .whileTop 0 Option.isSome requoteBody

lemma requoteBody_exec (w u v : List Γ') (hw : Γ'.ket ∉ w) :
    ExecIn requoteBody (st (w ++ .ket :: u) v) (st u (.ket :: (w.reverse ++ .bra :: v)))
      (4 * w.length + 4) := by
  have h1 := push1 .bra (w ++ .ket :: u) v
  have h2 := revMoveUntil_exec (K := Fin 2) (src := 0) (dst := 1) (by decide)
    (fun a => decide (a = Γ'.ket)) w (.ket :: u) (st (w ++ .ket :: u) (.bra :: v)) rfl
    (fun a ha => by
      simp only [decide_eq_false_iff_not]
      rintro rfl; exact hw ha)
    (by simp)
  rw [upd_zero, upd_one, st_one] at h2
  exact (h1.seq (h2.seq ((pop0 _ _ _).seq (push1 _ _ _)))).weaken (by omega)

lemma requoteLoop_exec {α : Type} (g : α → List Γ') (hg : ∀ x, Γ'.ket ∉ g x) :
    ∀ (xs : List α) (v : List Γ'),
      ExecIn requoteLoop (st (xs.flatMap fun x => g x ++ [.ket]) v)
        (st [] ((xs.flatMap fun x => .bra :: g x ++ [.ket]).reverse ++ v))
        (5 * (xs.flatMap fun x => g x ++ [Γ'.ket]).length + 1) := by
  intro xs
  induction xs with
  | nil => intro v; exact ExecIn.whileTop_false rfl
  | cons x xs ih =>
    intro v
    have h1 := requoteBody_exec (g x) (xs.flatMap fun x => g x ++ [.ket]) v (hg x)
    have h2 := ih (.ket :: ((g x).reverse ++ .bra :: v))
    have h3 : ExecIn requoteLoop
        (st (g x ++ .ket :: (xs.flatMap fun x => g x ++ [.ket])) v) _ _ :=
      ExecIn.whileTop_true (by
        rw [st_zero]; cases g x <;> rfl) h1 h2
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append]
    refine (h3.eq_out ?_).weaken ?_
    · simp
    · simp only [List.length_append, List.length_cons]; omega

def requote : Cmd (Fin 2) :=
  (Cmd.push 1 .bra).seq (requoteLoop.seq ((Cmd.push 1 .ket).seq (revMove 1 0)))

lemma requote_exec {α : Type} (g : α → List Γ') (hg : ∀ x, Γ'.ket ∉ g x) (xs : List α) :
    ExecIn requote (singleStk 0 (xs.flatMap fun x => g x ++ [.ket]))
      (singleStk 0 (.bra :: (xs.flatMap fun x => .bra :: g x ++ [.ket]) ++ [.ket]))
      (13 * (xs.flatMap fun x => g x ++ [Γ'.ket]).length + 12) := by
  have h := (push1 .bra (xs.flatMap fun x => g x ++ [.ket]) []).seq
    ((requoteLoop_exec g hg xs [.bra]).seq ((push1 .ket _ _).seq (revMove10_exec _)))
  rw [single_eq_st]
  refine (h.eq_out ?_).weaken ?_
  · simp
  · have hl : (xs.flatMap fun x => Γ'.bra :: g x ++ [.ket]).length ≤
        2 * (xs.flatMap fun x => g x ++ [Γ'.ket]).length := by
      clear h
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
        omega
    simp only [List.length_append, List.length_cons, List.length_reverse, List.length_nil]
    omega

lemma ket_not_mem_main (q : ℚ) : Γ'.ket ∉ ClmDMain.encodeRat q := by
  simp [ClmDMain.encodeRat, ClmDMain.encodeInt, ClmDMain.encodeNatBits,
    Proof_clm_d_main.inclusionBoolΓ'_eq]

lemma natBits_eq_main (m : ℕ) : natBits m = ClmDMain.encodeNatBits m := by
  simp [natBits, ClmDMain.encodeNatBits, Proof_clm_d_main.inclusionBoolΓ'_eq]

lemma enc_rat_eq_main (q : ℚ) : Ty.enc .rat q = .bra :: ClmDMain.encodeRat q ++ [.ket] := by
  simp [Ty.enc, ClmDMain.encodeRat, ClmDMain.encodeInt, intBits, natBits_eq_main]

lemma cast_map {l : List Γ'} (h : Γ' = Γ') : l.map (cast h) = l := by
  rw [show (cast h : Γ' → Γ') = _root_.id from funext fun _ => rfl, List.map_id]

/-- Converting the output encoding of `S_clm_d_main` to the canonical one. -/
theorem requote_tm2 :
    Nonempty (TM2ComputableInPolyTime ClmDMain.finEncodingListRat (Ty.finEncoding (.list .rat))
      (fun xs : List ℚ => xs)) := by
  refine cmd_tm2ComputableInPolyTime (K := Fin 2) ClmDMain.finEncodingListRat
    (Ty.finEncoding (.list .rat)) rfl rfl
    (fun xs : List ℚ => xs) requote 0 0 (13 * Polynomial.X + 12) fun xs => ?_
  have h := requote_exec ClmDMain.encodeRat ket_not_mem_main xs
  have e1 : (ClmDMain.finEncodingListRat.encode xs).map (cast rfl) =
      xs.flatMap fun x => ClmDMain.encodeRat x ++ [.ket] := cast_map _
  have e2 : ((Ty.finEncoding (.list .rat)).encode xs).map (cast rfl) =
      .bra :: (xs.flatMap fun x => .bra :: ClmDMain.encodeRat x ++ [.ket]) ++ [.ket] := by
    refine (cast_map _).trans ?_
    change Γ'.bra :: xs.flatMap (Ty.enc .rat) ++ [.ket] = _
    rw [show Ty.enc .rat = fun x : ℚ => .bra :: ClmDMain.encodeRat x ++ [.ket] from
      funext enc_rat_eq_main]
  have e3 : (ClmDMain.finEncodingListRat.encode xs).length =
      (xs.flatMap fun x => ClmDMain.encodeRat x ++ [Γ'.ket]).length := rfl
  rw [e1, e2, e3]
  refine h.weaken (le_of_eq ?_)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]

/-! ### Programs from Turing machines -/

/-- A polynomial-time Turing machine on canonical encodings is a program of polynomial cost. -/
theorem prog_of_tm2 {a b : Ty} (f : a.denote → b.denote)
    (h : Nonempty (TM2ComputableInPolyTime a.finEncoding b.finEncoding f)) :
    ∃ (p : Prog a b) (C k : ℕ), p.Computes f (fun s => C * (s + 1) ^ k) := by
  obtain ⟨tm⟩ := h
  obtain ⟨Q, hQ⟩ := Proof_clm_d_main.tm2_output_len_poly tm
  obtain ⟨C, k, hCk⟩ := Proof_clm_e_impl.poly_le_pow (tm.time + Q)
  refine ⟨Prog.ext f tm, C, k, fun x => ⟨tm.time.eval (a.enc x).length + 1, rfl, ?_, ?_⟩⟩
  all_goals
    have h := Proof_clm_e_impl.enc_length_le a x
    have hb := hCk (a.size x) (a.enc x).length (by omega)
    rw [Polynomial.eval_add] at hb
  · exact (by omega : tm.time.eval (a.enc x).length + 1 ≤ C * (a.size x + 1) ^ k)
  · have h1 := Proof_clm_e_impl.size_lt_enc b (f x)
    have h2 : (b.enc (f x)).length ≤ Q.eval (a.enc x).length := hQ x
    exact (by omega : b.size (f x) ≤ C * (a.size x + 1) ^ k)

/-- A Turing machine `g` on an ad hoc encoding `eIn` of `In`, extended by `[]` to the data type
`A` that contains `In` through `toV`, is a program of the cost language. -/
theorem ext_total {A : Ty} [PEnc A.denote] [Proof_clm_e_impl.Aligned A] {In : Type}
    (eIn : FinEncoding In) (hΓ : eIn.Γ = Γ')
    (toV : In → A.denote) (str : A.denote → List Γ') (chk : A.denote → Bool)
    (hstr : ∀ c, (eIn.encode c).map (cast hΓ) = str (toV c))
    (hchk : ∀ x, chk x = true ↔ ∃ c, toV c = x) (hps : Poly str) (hpc : Poly chk)
    (g : In → List ℚ)
    (hg : Nonempty (TM2ComputableInPolyTime eIn ClmDMain.finEncodingListRat g)) :
    ∃ (p : Prog A (.list .rat)) (f : A.denote → List ℚ) (C k : ℕ),
      p.Computes f (fun s => C * (s + 1) ^ k) ∧ ∀ c, f (toV c) = g c := by
  classical
  have hinj : Function.Injective toV := by
    intro c c' hcc
    have h1 : (eIn.encode c).map (cast hΓ) = (eIn.encode c').map (cast hΓ) := by
      rw [hstr, hstr, hcc]
    have h2 : eIn.encode c = eIn.encode c' :=
      List.map_injective_iff.2 (cast_bijective hΓ).injective h1
    have h3 := congrArg eIn.decode h2
    rw [eIn.decode_encode, eIn.decode_encode] at h3
    exact Option.some.inj h3
  let T : A.denote → Unit ⊕ In := fun x =>
    if h : ∃ c, toV c = x then .inr h.choose else .inl ()
  have hT : ∀ c, T (toV c) = .inr c := by
    intro c
    have h : ∃ c', toV c' = toV c := ⟨c, rfl⟩
    simp only [T, dif_pos h]
    exact congrArg _ (hinj h.choose_spec)
  let es := Proof_clm_d_main.finEncSumΓ' Proof_clm_d_main.encUnitΓ' eIn rfl hΓ
  have hTtm : Nonempty (TM2ComputableInPolyTime A.finEncoding es T) := by
    refine tm2_of_polyString A.finEncoding es rfl rfl
      (fun a => (cast_map _).trans (Proof_clm_e_impl.Aligned.enc_eq a)) T
      (fun x => if chk x then Γ'.bit true :: str x else [Γ'.bit false]) (fun x => ?_)
      (Poly.ite (β := List Γ') hpc
        (Poly.cons' (α := A.denote) (β := Γ') (Race4.Poly.const (Γ'.bit true)) hps)
        (Race4.Poly.const [Γ'.bit false]))
    refine (cast_map _).trans ?_
    beta_reduce
    by_cases hx : chk x = true
    · obtain ⟨c, rfl⟩ := (hchk x).1 hx
      rw [hT, if_pos hx, ← hstr]
      rfl
    · have hx' : ¬ ∃ c, toV c = x := fun h => hx ((hchk x).2 h)
      rw [if_neg hx]
      simp only [T, dif_neg hx']
      rfl
  have hsum := Proof_clm_d_main.tm2_sumElim (es := es) (hea := rfl) (heb := hΓ) (hes := rfl)
    (fun a => cast_map _) (fun b => cast_map _)
    (Proof_clm_d_main.tm2_const Proof_clm_d_main.encUnitΓ' ClmDMain.finEncodingListRat
      ([] : List ℚ)) hg
  have htot := Proof_clm_d_main.tm2_comp (Proof_clm_d_main.tm2_comp hTtm hsum) requote_tm2
  obtain ⟨p, C, k, hp⟩ := prog_of_tm2 (a := A) (b := .list .rat) _ htot
  exact ⟨p, _, C, k, hp, fun c => by simp only [hT, Sum.elim_inr]⟩

end UL.Proof_clm_d_appE
