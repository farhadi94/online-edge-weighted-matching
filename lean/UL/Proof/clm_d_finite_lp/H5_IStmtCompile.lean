import Mathlib
import UL.Stmt.clm_d_finite_lp
import UL.Proof.clm_d_finite_lp.H4_TM2Core
import UL.Proof.clm_d_finite_lp.H4b_StackArith
import UL.Proof.clm_d_finite_lp.H5_MemOps
import UL.Proof.clm_d_finite_lp.H5_IStmtSpec

set_option autoImplicit false

namespace UL.Proof_clm_d_finite_lp

open UL UL.ClmDFiniteLP Computability Turing

/-! ## Compilation of `IStmt` to `Cmd VMStk` -/

/-- Translate `VBinOp` to `BinOp`. -/
def toBinOp : VBinOp → BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .natDiv => .natDiv
  | .natMod => .natMod
  | .lt => .lt
  | .eq => .eq

@[simp] lemma toBinOp_eval (op : VBinOp) (x y : ℤ) : (toBinOp op).eval x y = op.eval x y := by
  cases op <;> rfl

/-- Stack-machine encoding invariant for a `VMState` with address cap `A` and bit cap `B`. -/
def StateEnc (s : Stk VMStk) (st : VMState) (A B : ℕ) : Prop :=
  s .sIn = st.inp ∧
  s .sOut = [] ∧
  s .sOutRev = st.out.reverse ∧
  MemEnc (s .sMem) st.mem A B ∧
  s .sMemT = [] ∧
  s .sIdx = [] ∧
  s .sA = [] ∧
  s .sB = [] ∧
  scratchEmpty s

/-- Per-`IStep` `Cmd VMStk` step budget under address cap `A` and bit cap `B`. -/
def vmStepCost (A B : ℕ) : ℕ :=
  4000 * (A + B + 4) ^ 2

/-- Load `encodeNatΓ' (mem cond).natAbs` onto `sC` (empty iff `mem cond = 0`). -/
def loadCond (cond : ℕ) : Cmd VMStk :=
  seqList [pushList .sIdx (encodeNatΓ' cond), memGet .sC, .pop .sC]

/-- Inner loop of compiled `whileNz`, entered right after `loadCond cond`. -/
private def compileWhileLoop (cond : ℕ) (compiledBody : Cmd VMStk) : Cmd VMStk :=
  .whileTop .sC Option.isSome (.seq (drain .sC) (.seq compiledBody (loadCond cond)))

/-- Compile an `IStmt` into a `Cmd VMStk`. -/
def compileIStmt : IStmt → Cmd VMStk
  | .nop => .nop
  | .seq s₁ s₂ => .seq (compileIStmt s₁) (compileIStmt s₂)
  | .setConst a z =>
    seqList [pushList .sIdx (encodeNatΓ' a), pushList .sC (encodeInt z), memSet]
  | .copy dst src =>
    seqList [pushList .sIdx (encodeNatΓ' src), memGet .sC, pushList .sIdx (encodeNatΓ' dst), memSet]
  | .loadInd dst ptr =>
    seqList
      [ pushList .sIdx (encodeNatΓ' ptr), memGet .sA, .pop .sA,
        moveStk .sA .sIdx .sD, memGet .sC,
        pushList .sIdx (encodeNatΓ' dst), memSet ]
  | .storeInd ptr src =>
    seqList
      [ pushList .sIdx (encodeNatΓ' src), memGet .sC,
        pushList .sIdx (encodeNatΓ' ptr), memGet .sA, .pop .sA,
        moveStk .sA .sIdx .sD, memSet ]
  | .binOp op dst a b =>
    seqList
      [ pushList .sIdx (encodeNatΓ' a), memGet .sA,
        pushList .sIdx (encodeNatΓ' b), memGet .sB,
        execBinOp (toBinOp op),
        pushList .sIdx (encodeNatΓ' dst), memSet ]
  | .readIn dst =>
    seqList
      [ .caseTop .sIn (pushList .sC (encodeInt 0))
          (fun g => .seq (.pop .sIn) (pushList .sC (encodeInt (symCode (some g))))),
        pushList .sIdx (encodeNatΓ' dst), memSet ]
  | .emit g => .push .sOutRev g
  | .ite cond t f =>
    seqList
      [ loadCond cond,
        .caseTop .sC (compileIStmt f) (fun _ => .seq (drain .sC) (compileIStmt t)) ]
  | .whileNz cond body =>
    .seq (loadCond cond) (compileWhileLoop cond (compileIStmt body))

/-- Wrap a compiled `IStmt` with final cleanup draining `sIn`/`sMem` and reversing `sOutRev`. -/
def wrapIStmt (prog : IStmt) : Cmd VMStk :=
  seqList [compileIStmt prog, drain .sIn, drain .sMem, revMove .sOutRev .sOut]

/-! ## Helper Lemmas -/

private lemma sq_ge_lin (A B : ℕ) : A + B + 4 ≤ (A + B + 4) ^ 2 :=
  Nat.le_self_pow (by decide) _

private lemma stateEnc_setC_memSet {s : Stk VMStk} {st : VMState} {A B addr : ℕ} {v : ℤ}
    (hs : StateEnc s st A B) (haddr : addr ≤ A) (hv : v.natAbs.size ≤ B) :
    let sC := upd s .sC (encodeInt v)
    ∃ s', ExecIn (seqList [pushList .sIdx (encodeNatΓ' addr), memSet]) sC s'
        (210 * (A + B + 4) ^ 2) ∧
      StateEnc s' { st with mem := Function.update st.mem addr v } A B := by
  rcases hs with ⟨hIn, hOut, hOutR, hMem, hMT, hI, hA, hB,
    _, hD, hE, hF, hQ, hRem, hAR, hFl, hSA, hSB⟩
  dsimp only
  let s₁ := upd s .sC (encodeInt v)
  let s₂ := upd s₁ .sIdx (encodeNatΓ' addr)
  have h1 : ExecIn (pushList .sIdx (encodeNatΓ' addr)) s₁ s₂ (addr.size + 1) := by
    have h := pushList_spec .sIdx (encodeNatΓ' addr) s₁
    refine (h.eq_out (by simp [s₂, s₁, hI])).weaken ?_
    simp [encodeNatΓ'_length]
  obtain ⟨s₃, h2, hm', rI, rC, rMT, rD, hpres⟩ :=
    memSet_spec st.mem addr v A B s₂ (by simp [s₂]) (by simp [s₂, s₁])
      (by simp [s₂, s₁, hMT]) (by simp [s₂, s₁, hD]) (by simp [s₂, s₁, hMem]) haddr hv
  have ha_sz : addr.size ≤ A := (size_le_self addr).trans haddr
  have keep : ∀ k, k ≠ .sMem → k ≠ .sMemT → k ≠ .sIdx → k ≠ .sC → k ≠ .sD → s₃ k = s k := by
    intro k kM kT kI kC kD
    rw [hpres k kM kT kI kC kD]
    simp [s₂, s₁, kI, kC]
  refine ⟨s₃, (h1.seq (h2.seq (ExecIn.nop s₃))).weaken ?_,
    by rw [keep .sIn (by decide) (by decide) (by decide) (by decide) (by decide), hIn],
    by rw [keep .sOut (by decide) (by decide) (by decide) (by decide) (by decide), hOut],
    by rw [keep .sOutRev (by decide) (by decide) (by decide) (by decide) (by decide), hOutR],
    hm', rMT, rI,
    by rw [keep .sA (by decide) (by decide) (by decide) (by decide) (by decide), hA],
    by rw [keep .sB (by decide) (by decide) (by decide) (by decide) (by decide), hB],
    rC, rD,
    by rw [keep .sE (by decide) (by decide) (by decide) (by decide) (by decide), hE],
    by rw [keep .sF (by decide) (by decide) (by decide) (by decide) (by decide), hF],
    by rw [keep .sQ (by decide) (by decide) (by decide) (by decide) (by decide), hQ],
    by rw [keep .sRem (by decide) (by decide) (by decide) (by decide) (by decide), hRem],
    by rw [keep .sARev (by decide) (by decide) (by decide) (by decide) (by decide), hAR],
    by rw [keep .sFlag (by decide) (by decide) (by decide) (by decide) (by decide), hFl],
    by rw [keep .sSignA (by decide) (by decide) (by decide) (by decide) (by decide), hSA],
    by rw [keep .sSignB (by decide) (by decide) (by decide) (by decide) (by decide), hSB]⟩
  have hsq := sq_ge_lin A B
  simp only [memOpConst]; omega

lemma loadCond_spec (cond A B : ℕ) (st : VMState) (s : Stk VMStk)
    (hc : cond ≤ A) (hs : StateEnc s st A B) :
    ExecIn (loadCond cond) s (upd s .sC (encodeNatΓ' (st.mem cond).natAbs))
      (220 * (A + B + 4) ^ 2) := by
  rcases hs with ⟨_, _, _, hMem, hMT, hI, _, _, hC, hD, _⟩
  let s₁ := upd s .sIdx (encodeNatΓ' cond)
  have h1 : ExecIn (pushList .sIdx (encodeNatΓ' cond)) s s₁ (cond.size + 1) := by
    have h := pushList_spec .sIdx (encodeNatΓ' cond) s
    refine (h.eq_out (by simp [s₁, hI])).weaken ?_
    simp [encodeNatΓ'_length]
  let s₂ := upd (upd s₁ .sIdx []) .sC (encodeInt (st.mem cond))
  have h2 := memGet_spec .sC (by decide) (by decide) (by decide) (by decide) st.mem cond A B s₁
    (by simp [s₁]) (by simp [s₁, hMT]) (by simp [s₁, hD]) (by simp [s₁, hC])
    (by simp [s₁, hMem]) hc
  let s₃ := upd s .sC (encodeNatΓ' (st.mem cond).natAbs)
  have h3 : ExecIn (.pop .sC) s₂ s₃ 1 := by
    refine (ExecIn.pop .sC s₂).eq_out ?_
    funext k; cases k <;> simp [s₃, s₂, s₁, hI, encodeInt]
  have hc_sz : cond.size ≤ A := (size_le_self cond).trans hc
  dsimp only [loadCond, seqList]
  refine (h1.seq (h2.seq (h3.seq (ExecIn.nop s₃)))).weaken ?_
  have hsq := sq_ge_lin A B
  simp only [memOpConst]; omega

private lemma iStep_pos {stmt : IStmt} {st st' : VMState} {t A B : ℕ}
    (h : IStep stmt st st' t A B) : 1 ≤ t := by
  induction h <;> omega

private lemma compileWhile_spec (cond : ℕ) (body : IStmt) (A B : ℕ)
    (hbody : ∀ st st' t s, IStep body st st' t A B → StateEnc s st A B →
      ∃ s', ExecIn (compileIStmt body) s s' (t * vmStepCost A B) ∧ StateEnc s' st' A B) :
    ∀ t (st st' : VMState) (s : Stk VMStk),
      IStep (.whileNz cond body) st st' t A B → StateEnc s st A B →
      ∃ s', ExecIn (compileWhileLoop cond (compileIStmt body))
          (upd s .sC (encodeNatΓ' (st.mem cond).natAbs)) s' ((t - 1) * vmStepCost A B + 1) ∧
        StateEnc s' st' A B := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro st st' s h hs
    cases h with
    | while_false _ hcond =>
      have hsC : s .sC = [] := hs.2.2.2.2.2.2.2.2.1
      have h0 : upd s .sC (encodeNatΓ' (st.mem cond).natAbs) = s := by
        simp [hcond, encodeNatΓ'_zero, upd_of_eq hsC]
      refine ⟨s, ?_, hs⟩
      rw [h0]
      exact (ExecIn.whileTop_false (by simp [hsC])).weaken (by simp)
    | @while_true _ _ _ st₂ _ t₁ t₂ _ _ hc hcond hb hr =>
      have ht1 : 1 ≤ t₁ := iStep_pos hb
      have ht2 : 1 ≤ t₂ := iStep_pos hr
      have hmag_ne : (st.mem cond).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hcond
      have hne : encodeNatΓ' (st.mem cond).natAbs ≠ [] := by
        rwa [ne_eq, encodeNatΓ'_eq_nil_iff]
      obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
      let s₀ := upd s .sC (encodeNatΓ' (st.mem cond).natAbs)
      have hcondT : Option.isSome (s₀ .sC).head? = true := by simp [s₀, hcons]
      have hsC : s .sC = [] := hs.2.2.2.2.2.2.2.2.1
      have hmag_sz : (st.mem cond).natAbs.size ≤ B := memEnc_size_le hs.2.2.2.1 cond
      have h1 : ExecIn (drain .sC) s₀ s (2 * (st.mem cond).natAbs.size + 1) := by
        have h := drain_spec .sC s₀
        refine (h.eq_out (by simp [s₀, upd_of_eq hsC])).weaken ?_
        simp [s₀, encodeNatΓ'_length]
      obtain ⟨s₂, h2, hs₂⟩ := hbody st st₂ t₁ s hb hs
      have h3 := loadCond_spec cond A B st₂ s₂ hc hs₂
      obtain ⟨s₃, h4, hs₃⟩ := ih t₂ (by omega) st₂ st' s₂ hr hs₂
      refine ⟨s₃, (ExecIn.whileTop_true hcondT (h1.seq (h2.seq h3)) h4).weaken ?_, hs₃⟩
      have hsplit : (1 + t₁ + t₂ - 1) * vmStepCost A B =
          t₁ * vmStepCost A B + (t₂ - 1) * vmStepCost A B + vmStepCost A B := by
        rw [show 1 + t₁ + t₂ - 1 = t₁ + (t₂ - 1) + 1 by omega]
        simp only [Nat.add_mul, Nat.one_mul]
      rw [hsplit]
      have hcost : 2 * (st.mem cond).natAbs.size + 1 + 220 * (A + B + 4) ^ 2 + 1 ≤
          vmStepCost A B := by
        have hsq := sq_ge_lin A B
        simp only [vmStepCost]; omega
      omega

/-! ## Main Compiler Correctness Theorem -/

lemma compileIStmt_spec (stmt : IStmt) :
    ∀ {st st' : VMState} {t A B : ℕ} {s : Stk VMStk},
      IStep stmt st st' t A B → StateEnc s st A B →
      ∃ s', ExecIn (compileIStmt stmt) s s' (t * vmStepCost A B) ∧ StateEnc s' st' A B := by
  induction stmt with
  | nop =>
    intro st st' t A B s h hs
    cases h
    exact ⟨s, (ExecIn.nop s).weaken (by
      have hsq := sq_ge_lin A B
      simp only [vmStepCost, Nat.one_mul]; omega), hs⟩
  | seq c₁ c₂ ih₁ ih₂ =>
    intro st st' t A B s h hs
    cases h with
    | seq h₁ h₂ =>
      obtain ⟨s₁, e₁, hs₁⟩ := ih₁ h₁ hs
      obtain ⟨s₂, e₂, hs₂⟩ := ih₂ h₂ hs₁
      exact ⟨s₂, (e₁.seq e₂).weaken (by rw [Nat.add_mul]), hs₂⟩
  | setConst a z =>
    intro st st' t A B s h hs
    cases h with
    | setConst ha hz =>
      have hI : s .sIdx = [] := hs.2.2.2.2.2.1
      have hC : s .sC = [] := hs.2.2.2.2.2.2.2.2.1
      let s₁ := upd s .sIdx (encodeNatΓ' a)
      have h1 : ExecIn (pushList .sIdx (encodeNatΓ' a)) s s₁ (a.size + 1) := by
        have hp := pushList_spec .sIdx (encodeNatΓ' a) s
        refine (hp.eq_out (by simp [s₁, hI])).weaken ?_
        simp [encodeNatΓ'_length]
      let s₂ := upd s₁ .sC (encodeInt z)
      have h2 : ExecIn (pushList .sC (encodeInt z)) s₁ s₂ (z.natAbs.size + 2) := by
        have hp := pushList_spec .sC (encodeInt z) s₁
        refine (hp.eq_out (by simp [s₂, s₁, hC])).weaken ?_
        simp [encodeInt_length]
      obtain ⟨s₃, h3, hm', rI, rC, rMT, rD, hpres⟩ :=
        memSet_spec st.mem a z A B s₂ (by simp [s₂, s₁]) (by simp [s₂])
          (by simp [s₂, s₁, hs.2.2.2.2.1]) (by simp [s₂, s₁, hs.2.2.2.2.2.2.2.2.2.1])
          (by simp [s₂, s₁, hs.2.2.2.1]) ha hz
      have ha_sz : a.size ≤ A := (size_le_self a).trans ha
      rcases hs with ⟨hIn, hOut, hOutR, _, _, _, hA, hB,
        _, _, hE, hF, hQ, hRem, hAR, hFl, hSA, hSB⟩
      dsimp only [compileIStmt, seqList]
      refine ⟨s₃, (h1.seq (h2.seq (h3.seq (ExecIn.nop s₃)))).weaken ?_,
        by rw [hpres .sIn (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₂, s₁, hIn],
        by rw [hpres .sOut (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₂, s₁, hOut],
        by rw [hpres .sOutRev (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₂, s₁, hOutR],
        hm', rMT, rI,
        by rw [hpres .sA (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₂, s₁, hA],
        by rw [hpres .sB (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₂, s₁, hB],
        rC, rD,
        by rw [hpres .sE (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₂, s₁, hE],
        by rw [hpres .sF (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₂, s₁, hF],
        by rw [hpres .sQ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₂, s₁, hQ],
        by rw [hpres .sRem (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₂, s₁, hRem],
        by rw [hpres .sARev (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₂, s₁, hAR],
        by rw [hpres .sFlag (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₂, s₁, hFl],
        by rw [hpres .sSignA (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₂, s₁, hSA],
        by rw [hpres .sSignB (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₂, s₁, hSB]⟩
      have hsq := sq_ge_lin A B
      simp only [memOpConst, vmStepCost, Nat.one_mul]; omega
  | copy dst src =>
    intro st st' t A B s h hs
    cases h with
    | copy hd hsrc =>
      let s₁ := upd s .sIdx (encodeNatΓ' src)
      have h1 : ExecIn (pushList .sIdx (encodeNatΓ' src)) s s₁ (src.size + 1) := by
        have hp := pushList_spec .sIdx (encodeNatΓ' src) s
        refine (hp.eq_out (by simp [s₁, hs.2.2.2.2.2.1])).weaken ?_
        simp [encodeNatΓ'_length]
      let s₂ := upd s .sC (encodeInt (st.mem src))
      have h2 : ExecIn (memGet .sC) s₁ s₂ (memOpConst * (A + B + 4) ^ 2) := by
        have hg := memGet_spec .sC (by decide) (by decide) (by decide) (by decide) st.mem src A B s₁
          (by simp [s₁]) (by simp [s₁, hs.2.2.2.2.1]) (by simp [s₁, hs.2.2.2.2.2.2.2.2.2.1])
          (by simp [s₁, hs.2.2.2.2.2.2.2.2.1]) (by simp [s₁, hs.2.2.2.1]) hsrc
        refine hg.eq_out ?_
        funext k; cases k <;> simp [s₂, s₁, hs.2.2.2.2.2.1]
      obtain ⟨s₃, h3, hs₃⟩ := stateEnc_setC_memSet hs hd (memEnc_size_le hs.2.2.2.1 src)
      have hs_sz : src.size ≤ A := (size_le_self src).trans hsrc
      dsimp only [compileIStmt, seqList]
      refine ⟨s₃, (h1.seq (h2.seq h3)).weaken ?_, hs₃⟩
      have hsq := sq_ge_lin A B
      simp only [memOpConst, vmStepCost, Nat.one_mul]; omega
  | loadInd dst ptr =>
    intro st st' t A B s h hs
    cases h with
    | loadInd hd hp hi =>
      let idx := (st.mem ptr).natAbs
      let s₁ := upd s .sIdx (encodeNatΓ' ptr)
      have h1 : ExecIn (pushList .sIdx (encodeNatΓ' ptr)) s s₁ (ptr.size + 1) := by
        refine ((pushList_spec .sIdx (encodeNatΓ' ptr) s).eq_out
          (by simp [s₁, hs.2.2.2.2.2.1])).weaken (by simp [encodeNatΓ'_length])
      let s₂ := upd s .sA (encodeInt (st.mem ptr))
      have h2 : ExecIn (memGet .sA) s₁ s₂ (memOpConst * (A + B + 4) ^ 2) := by
        refine (memGet_spec .sA (by decide) (by decide) (by decide) (by decide) st.mem ptr A B s₁
          (by simp [s₁]) (by simp [s₁, hs.2.2.2.2.1]) (by simp [s₁, hs.2.2.2.2.2.2.2.2.2.1])
          (by simp [s₁, hs.2.2.2.2.2.2.1]) (by simp [s₁, hs.2.2.2.1]) hp).eq_out ?_
        funext k; cases k <;> simp [s₂, s₁, hs.2.2.2.2.2.1]
      let s₃ := upd s .sA (encodeNatΓ' idx)
      have h3 : ExecIn (.pop .sA) s₂ s₃ 1 :=
        (ExecIn.pop .sA s₂).eq_out (by simp [s₃, s₂, encodeInt, idx])
      let s₄ := upd s .sIdx (encodeNatΓ' idx)
      have h4 : ExecIn (moveStk .sA .sIdx .sD) s₃ s₄ (8 * idx.size + 2) := by
        have hm := moveStk_spec (src := .sA) (dst := .sIdx) (tmp := .sD)
          (by decide) (by decide) (by decide) s₃ (by simp [s₃, hs.2.2.2.2.2.2.2.2.2.1])
        refine (hm.eq_out ?_).weaken (by simp [s₃, encodeNatΓ'_length])
        funext k; cases k <;> simp [s₄, s₃, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1]
      let s₅ := upd s .sC (encodeInt (st.mem idx))
      have h5 : ExecIn (memGet .sC) s₄ s₅ (memOpConst * (A + B + 4) ^ 2) := by
        refine (memGet_spec .sC (by decide) (by decide) (by decide) (by decide) st.mem idx A B s₄
          (by simp [s₄]) (by simp [s₄, hs.2.2.2.2.1]) (by simp [s₄, hs.2.2.2.2.2.2.2.2.2.1])
          (by simp [s₄, hs.2.2.2.2.2.2.2.2.1]) (by simp [s₄, hs.2.2.2.1]) hi).eq_out ?_
        funext k; cases k <;> simp [s₅, s₄, hs.2.2.2.2.2.1]
      obtain ⟨s₆, h6, hs₆⟩ := stateEnc_setC_memSet hs hd (memEnc_size_le hs.2.2.2.1 idx)
      have hp_sz : ptr.size ≤ A := (size_le_self ptr).trans hp
      have hi_sz : idx.size ≤ B := memEnc_size_le hs.2.2.2.1 ptr
      dsimp only [compileIStmt, seqList]
      refine ⟨s₆, (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))).weaken ?_, hs₆⟩
      have hsq := sq_ge_lin A B
      simp only [memOpConst, vmStepCost, Nat.one_mul]; omega
  | storeInd ptr src =>
    intro st st' t A B s h hs
    cases h with
    | storeInd hp hsrc hi =>
      let idx := (st.mem ptr).natAbs
      let s₁ := upd s .sIdx (encodeNatΓ' src)
      have h1 : ExecIn (pushList .sIdx (encodeNatΓ' src)) s s₁ (src.size + 1) := by
        refine ((pushList_spec .sIdx (encodeNatΓ' src) s).eq_out
          (by simp [s₁, hs.2.2.2.2.2.1])).weaken (by simp [encodeNatΓ'_length])
      let s₂ := upd s .sC (encodeInt (st.mem src))
      have h2 : ExecIn (memGet .sC) s₁ s₂ (memOpConst * (A + B + 4) ^ 2) := by
        refine (memGet_spec .sC (by decide) (by decide) (by decide) (by decide) st.mem src A B s₁
          (by simp [s₁]) (by simp [s₁, hs.2.2.2.2.1]) (by simp [s₁, hs.2.2.2.2.2.2.2.2.2.1])
          (by simp [s₁, hs.2.2.2.2.2.2.2.2.1]) (by simp [s₁, hs.2.2.2.1]) hsrc).eq_out ?_
        funext k; cases k <;> simp [s₂, s₁, hs.2.2.2.2.2.1]
      let s₃ := upd s₂ .sIdx (encodeNatΓ' ptr)
      have h3 : ExecIn (pushList .sIdx (encodeNatΓ' ptr)) s₂ s₃ (ptr.size + 1) := by
        refine ((pushList_spec .sIdx (encodeNatΓ' ptr) s₂).eq_out
          (by simp [s₃, s₂, hs.2.2.2.2.2.1])).weaken (by simp [encodeNatΓ'_length])
      let s₄ := upd s₂ .sA (encodeInt (st.mem ptr))
      have h4 : ExecIn (memGet .sA) s₃ s₄ (memOpConst * (A + B + 4) ^ 2) := by
        refine (memGet_spec .sA (by decide) (by decide) (by decide) (by decide) st.mem ptr A B s₃
          (by simp [s₃]) (by simp [s₃, s₂, hs.2.2.2.2.1]) (by simp [s₃, s₂, hs.2.2.2.2.2.2.2.2.2.1])
          (by simp [s₃, s₂, hs.2.2.2.2.2.2.1]) (by simp [s₃, s₂, hs.2.2.2.1]) hp).eq_out ?_
        funext k; cases k <;> simp [s₄, s₃, s₂, hs.2.2.2.2.2.1]
      let s₅ := upd s₂ .sA (encodeNatΓ' idx)
      have h5 : ExecIn (.pop .sA) s₄ s₅ 1 :=
        (ExecIn.pop .sA s₄).eq_out (by simp [s₅, s₄, encodeInt, idx])
      let s₆ := upd s₂ .sIdx (encodeNatΓ' idx)
      have h6 : ExecIn (moveStk .sA .sIdx .sD) s₅ s₆ (8 * idx.size + 2) := by
        have hm := moveStk_spec (src := .sA) (dst := .sIdx) (tmp := .sD)
          (by decide) (by decide) (by decide) s₅ (by simp [s₅, s₂, hs.2.2.2.2.2.2.2.2.2.1])
        refine (hm.eq_out ?_).weaken (by simp [s₅, encodeNatΓ'_length])
        funext k; cases k <;> simp [s₆, s₅, s₂, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1]
      obtain ⟨s₇, h7, hm', rI, rC, rMT, rD, hpres⟩ :=
        memSet_spec st.mem idx (st.mem src) A B s₆ (by simp [s₆]) (by simp [s₆, s₂])
          (by simp [s₆, s₂, hs.2.2.2.2.1]) (by simp [s₆, s₂, hs.2.2.2.2.2.2.2.2.2.1])
          (by simp [s₆, s₂, hs.2.2.2.1]) hi (memEnc_size_le hs.2.2.2.1 src)
      have hs_sz : src.size ≤ A := (size_le_self src).trans hsrc
      have hp_sz : ptr.size ≤ A := (size_le_self ptr).trans hp
      have hi_sz : idx.size ≤ B := memEnc_size_le hs.2.2.2.1 ptr
      rcases hs with ⟨hIn, hOut, hOutR, _, _, _, hA, hB,
        _, _, hE, hF, hQ, hRem, hAR, hFl, hSA, hSB⟩
      dsimp only [compileIStmt, seqList]
      refine ⟨s₇, (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (ExecIn.nop s₇)))))))).weaken ?_,
        by rw [hpres .sIn (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₆, s₂, hIn],
        by rw [hpres .sOut (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₆, s₂, hOut],
        by rw [hpres .sOutRev (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₆, s₂, hOutR],
        hm', rMT, rI,
        by rw [hpres .sA (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₆, s₂, hA],
        by rw [hpres .sB (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₆, s₂, hB],
        rC, rD,
        by rw [hpres .sE (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₆, s₂, hE],
        by rw [hpres .sF (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₆, s₂, hF],
        by rw [hpres .sQ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₆, s₂, hQ],
        by rw [hpres .sRem (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₆, s₂, hRem],
        by rw [hpres .sARev (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₆, s₂, hAR],
        by rw [hpres .sFlag (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₆, s₂, hFl],
        by rw [hpres .sSignA (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₆, s₂, hSA],
        by rw [hpres .sSignB (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [s₆, s₂, hSB]⟩
      have hsq := sq_ge_lin A B
      simp only [memOpConst, vmStepCost, Nat.one_mul]; omega
  | binOp op dst a b =>
    intro st st' t A B s h hs
    cases h with
    | binOp hd ha hb hv =>
      let s₁ := upd s .sIdx (encodeNatΓ' a)
      have h1 : ExecIn (pushList .sIdx (encodeNatΓ' a)) s s₁ (a.size + 1) := by
        refine ((pushList_spec .sIdx (encodeNatΓ' a) s).eq_out
          (by simp [s₁, hs.2.2.2.2.2.1])).weaken (by simp [encodeNatΓ'_length])
      let s₂ := upd s .sA (encodeInt (st.mem a))
      have h2 : ExecIn (memGet .sA) s₁ s₂ (memOpConst * (A + B + 4) ^ 2) := by
        refine (memGet_spec .sA (by decide) (by decide) (by decide) (by decide) st.mem a A B s₁
          (by simp [s₁]) (by simp [s₁, hs.2.2.2.2.1]) (by simp [s₁, hs.2.2.2.2.2.2.2.2.2.1])
          (by simp [s₁, hs.2.2.2.2.2.2.1]) (by simp [s₁, hs.2.2.2.1]) ha).eq_out ?_
        funext k; cases k <;> simp [s₂, s₁, hs.2.2.2.2.2.1]
      let s₃ := upd s₂ .sIdx (encodeNatΓ' b)
      have h3 : ExecIn (pushList .sIdx (encodeNatΓ' b)) s₂ s₃ (b.size + 1) := by
        refine ((pushList_spec .sIdx (encodeNatΓ' b) s₂).eq_out
          (by simp [s₃, s₂, hs.2.2.2.2.2.1])).weaken (by simp [encodeNatΓ'_length])
      let s₄ := upd s₂ .sB (encodeInt (st.mem b))
      have h4 : ExecIn (memGet .sB) s₃ s₄ (memOpConst * (A + B + 4) ^ 2) := by
        refine (memGet_spec .sB (by decide) (by decide) (by decide) (by decide) st.mem b A B s₃
          (by simp [s₃]) (by simp [s₃, s₂, hs.2.2.2.2.1]) (by simp [s₃, s₂, hs.2.2.2.2.2.2.2.2.2.1])
          (by simp [s₃, s₂, hs.2.2.2.2.2.2.2.1]) (by simp [s₃, s₂, hs.2.2.2.1]) hb).eq_out ?_
        funext k; cases k <;> simp [s₄, s₃, s₂, hs.2.2.2.2.2.1]
      have hscr4 : scratchEmpty s₄ := by
        rcases hs.2.2.2.2.2.2.2.2 with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
        exact ⟨by simp [s₄, s₂, c1], by simp [s₄, s₂, c2], by simp [s₄, s₂, c3],
          by simp [s₄, s₂, c4], by simp [s₄, s₂, c5], by simp [s₄, s₂, c6],
          by simp [s₄, s₂, c7], by simp [s₄, s₂, c8], by simp [s₄, s₂, c9], by simp [s₄, s₂, c10]⟩
      obtain ⟨s₅, h5, hmain, rA, rB, rC, rD, rE, rF, rQ, rRem, rAR, rFl, rSA, rSB⟩ :=
        execBinOp_spec (toBinOp op) (st.mem a) (st.mem b) s₄ (by simp [s₄, s₂]) (by simp [s₄]) hscr4
      have hs₅_eq : s₅ = upd s .sC (encodeInt (op.eval (st.mem a) (st.mem b))) := by
        rcases hs with ⟨hIn, hOut, hOutR, _, hMT, hI, hA, hB,
          _, hD, hE, hF, hQ, hRem, hAR, hFl, hSA, hSB⟩
        funext k
        cases k
        · simpa [s₄, s₂] using hmain .sIn rfl
        · simpa [s₄, s₂] using hmain .sOut rfl
        · simpa [s₄, s₂] using hmain .sOutRev rfl
        · simpa [s₄, s₂] using hmain .sMem rfl
        · simpa [s₄, s₂] using hmain .sMemT rfl
        · simpa [s₄, s₂] using hmain .sIdx rfl
        · simp [rA, hA]
        · simp [rB, hB]
        · simpa [toBinOp_eval] using rC
        · simp [rD, hD]
        · simp [rE, hE]
        · simp [rF, hF]
        · simp [rQ, hQ]
        · simp [rRem, hRem]
        · simp [rAR, hAR]
        · simp [rFl, hFl]
        · simp [rSA, hSA]
        · simp [rSB, hSB]
      obtain ⟨s₆, h6, hs₆⟩ := stateEnc_setC_memSet hs hd hv
      rw [← hs₅_eq] at h6
      have ha_sz : a.size ≤ A := (size_le_self a).trans ha
      have hb_sz : b.size ≤ A := (size_le_self b).trans hb
      have hma_sz : (st.mem a).natAbs.size ≤ B := memEnc_size_le hs.2.2.2.1 a
      have hmb_sz : (st.mem b).natAbs.size ≤ B := memEnc_size_le hs.2.2.2.1 b
      dsimp only [compileIStmt, seqList]
      refine ⟨s₆, (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))).weaken ?_, hs₆⟩
      simp only [memOpConst, execBinOpConst, vmStepCost]; nlinarith
  | readIn dst =>
    intro st st' t A B s h hs
    cases h with
    | readIn hd h3B =>
      let st1 : VMState := { st with inp := st.inp.tail }
      let sIn' := upd s .sIn st.inp.tail
      have hsIn' : StateEnc sIn' st1 A B := by
        rcases hs with ⟨_, hOut, hOutR, hMem, hMT, hI, hA, hB,
          c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
        exact ⟨by simp [sIn', st1], by simp [sIn', hOut], by simp [sIn', st1, hOutR],
          by simp [sIn', st1, hMem], by simp [sIn', hMT], by simp [sIn', hI],
          by simp [sIn', hA], by simp [sIn', hB],
          by simp [sIn', c1], by simp [sIn', c2], by simp [sIn', c3], by simp [sIn', c4],
          by simp [sIn', c5], by simp [sIn', c6], by simp [sIn', c7], by simp [sIn', c8],
          by simp [sIn', c9], by simp [sIn', c10]⟩
      have hread : ExecIn (.caseTop .sIn (pushList .sC (encodeInt 0))
          (fun g => .seq (.pop .sIn) (pushList .sC (encodeInt (symCode (some g))))))
          s (upd sIn' .sC (encodeInt (symCode st.inp.head?))) 7 := by
        have hC : s .sC = [] := hs.2.2.2.2.2.2.2.2.1
        cases hinp : st.inp with
        | nil =>
          have hsI : s .sIn = [] := by simp [hs.1, hinp]
          have hp := pushList_spec .sC (encodeInt 0) s
          refine ((ExecIn.caseTop_nil hsI hp).eq_out ?_).weaken ?_
          · simp [sIn', hinp, symCode, hC, upd_of_eq hsI]
          · simp [encodeInt_zero]
        | cons g gs =>
          have hsI : s .sIn = g :: gs := by simp [hs.1, hinp]
          have hpop : ExecIn (.pop .sIn) s sIn' 1 :=
            (ExecIn.pop .sIn s).eq_out (by simp [sIn', hinp, hsI])
          have hpush : ExecIn (pushList .sC (encodeInt (symCode (some g)))) sIn'
              (upd sIn' .sC (encodeInt (symCode (some g)))) ((symCode (some g)).natAbs.size + 2) := by
            refine ((pushList_spec .sC _ sIn').eq_out (by simp [sIn', hC])).weaken
              (by simp [encodeInt_length])
          have hsz := symCode_size_le (some g)
          refine ((ExecIn.caseTop_cons hsI (hpop.seq hpush)).eq_out rfl).weaken (by omega)
      obtain ⟨s', hms, hs'⟩ := stateEnc_setC_memSet hsIn' hd
        ((symCode_size_le st.inp.head?).trans h3B)
      dsimp only [compileIStmt, seqList]
      refine ⟨s', (hread.seq hms).weaken ?_, hs'⟩
      simp only [vmStepCost]; nlinarith
  | emit g =>
    intro st st' t A B s h hs
    cases h
    rcases hs with ⟨hIn, hOut, hOutR, hMem, hMT, hI, hA, hB,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
    dsimp only [compileIStmt]
    refine ⟨upd s .sOutRev (g :: s .sOutRev),
      (ExecIn.push .sOutRev g s).weaken (by
        have hsq := sq_ge_lin A B
        simp only [vmStepCost, Nat.one_mul]; omega),
      by simp [hIn], by simp [hOut], by simp [hOutR], by simp [hMem],
      by simp [hMT], by simp [hI], by simp [hA], by simp [hB],
      by simp [c1], by simp [c2], by simp [c3], by simp [c4], by simp [c5],
      by simp [c6], by simp [c7], by simp [c8], by simp [c9], by simp [c10]⟩
  | ite cond cT cF ihT ihF =>
    intro st st' t A B s h hs
    have hsC : s .sC = [] := hs.2.2.2.2.2.2.2.2.1
    cases h with
    | @ite_true _ _ _ _ _ n _ _ hc hcond ht =>
      have h1 := loadCond_spec cond A B st s hc hs
      let s₁ := upd s .sC (encodeNatΓ' (st.mem cond).natAbs)
      have hne : encodeNatΓ' (st.mem cond).natAbs ≠ [] := by
        rw [ne_eq, encodeNatΓ'_eq_nil_iff]
        exact Int.natAbs_ne_zero.mpr hcond
      obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
      have hs1C : s₁ .sC = hd :: tl := by simp [s₁, hcons]
      have h2 : ExecIn (drain .sC) s₁ s (2 * (st.mem cond).natAbs.size + 1) := by
        refine ((drain_spec .sC s₁).eq_out (by simp [s₁, upd_of_eq hsC])).weaken
          (by simp [s₁, encodeNatΓ'_length])
      obtain ⟨s₂, h3, hs₂⟩ := ihT ht hs
      have hmag_sz : (st.mem cond).natAbs.size ≤ B := memEnc_size_le hs.2.2.2.1 cond
      dsimp only [compileIStmt, seqList]
      refine ⟨s₂, (h1.seq ((ExecIn.caseTop_cons hs1C (h2.seq h3)).seq (ExecIn.nop s₂))).weaken ?_,
        hs₂⟩
      have hmul : (n + 1) * vmStepCost A B = n * vmStepCost A B + vmStepCost A B := by
        simp [Nat.add_mul]
      have hcost : 220 * (A + B + 4) ^ 2 + (2 * (st.mem cond).natAbs.size + 1) + 2 ≤
          vmStepCost A B := by
        have hsq := sq_ge_lin A B
        simp only [vmStepCost]; omega
      omega
    | @ite_false _ _ _ _ _ n _ _ hc hcond hf =>
      have h1 := loadCond_spec cond A B st s hc hs
      let s₁ := upd s .sC (encodeNatΓ' (st.mem cond).natAbs)
      have hs1_eq : s₁ = s := by simp [s₁, hcond, encodeNatΓ'_zero, upd_of_eq hsC]
      have hs1C : s₁ .sC = [] := by rw [hs1_eq, hsC]
      obtain ⟨s₂, h2, hs₂⟩ := ihF hf hs
      rw [← hs1_eq] at h2
      dsimp only [compileIStmt, seqList]
      refine ⟨s₂, (h1.seq ((ExecIn.caseTop_nil hs1C h2).seq (ExecIn.nop s₂))).weaken ?_, hs₂⟩
      have hmul : (n + 1) * vmStepCost A B = n * vmStepCost A B + vmStepCost A B := by
        simp [Nat.add_mul]
      have hcost : 220 * (A + B + 4) ^ 2 + 2 ≤ vmStepCost A B := by
        have hsq := sq_ge_lin A B
        simp only [vmStepCost]; omega
      omega
  | whileNz cond body ihB =>
    intro st st' t A B s h hs
    have hc : cond ≤ A := by
      cases h with
      | while_false hc _ => exact hc
      | while_true hc _ _ _ => exact hc
    have ht : 1 ≤ t := iStep_pos h
    have h1 := loadCond_spec cond A B st s hc hs
    obtain ⟨s', h2, hs'⟩ := compileWhile_spec cond body A B (fun _ _ _ _ hb' hs' => ihB hb' hs')
      t st st' s h hs
    dsimp only [compileIStmt]
    refine ⟨s', (h1.seq h2).weaken ?_, hs'⟩
    have hsplit : t * vmStepCost A B = (t - 1) * vmStepCost A B + vmStepCost A B := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, Nat.succ_mul]
    rw [hsplit]
    have hcost : 220 * (A + B + 4) ^ 2 + 1 ≤ vmStepCost A B := by
      have hsq := sq_ge_lin A B
      simp only [vmStepCost]; omega
    omega

/-! ## Lifting `IStmtPolyComputable` to `TM2ComputableInPolyTime` -/

theorem iStmtPolyComputable_to_tm2 {α β : Type}
    (ea : FinEncoding α) (eb : FinEncoding β)
    (hea : ea.Γ = Γ') (heb : eb.Γ = Γ')
    (f : α → β)
    (h : IStmtPolyComputable (fun a => hea ▸ ea.encode a) (fun b => heb ▸ eb.encode b) f) :
    Nonempty (TM2ComputableInPolyTime ea eb f) := by
  rcases ea with ⟨⟨Γa, enca, deca, hdeca⟩, hΓa⟩
  rcases eb with ⟨⟨Γb, encb, decb, hdecb⟩, hΓb⟩
  dsimp only at hea heb h
  subst hea
  subst heb
  obtain ⟨prog, Pt, PA, PB, hprog⟩ := h
  let P : Polynomial ℕ :=
    Pt * (Polynomial.C 4000 * (PA + PB + Polynomial.C 4) ^ 2) +
    Polynomial.C 2 * Polynomial.X +
    Polynomial.C 2 * (PA + 1) * (PB + 2) +
    Polynomial.C 4 * Pt + Polynomial.C 4
  refine runCmd_tm2ComputableInPolyTime (wrapIStmt prog)
    ⟨⟨Γ', enca, deca, hdeca⟩, hΓa⟩ ⟨⟨Γ', encb, decb, hdecb⟩, hΓb⟩ rfl rfl f P (fun a => ?_)
  dsimp only
  let n := (enca a).length
  let T := Pt.eval n
  let A := PA.eval n
  let B := PB.eval n
  obtain ⟨m', inp', t', ht', hstep⟩ := hprog a
  let s₀ : Stk VMStk := fun k => if k = .sIn then enca a else []
  have hs₀ : StateEnc s₀ ⟨fun _ => 0, enca a, []⟩ A B := by
    refine ⟨by simp [s₀], by simp [s₀], by simp [s₀], ?_,
      by simp [s₀], by simp [s₀], by simp [s₀], by simp [s₀],
      by simp [s₀], by simp [s₀], by simp [s₀], by simp [s₀], by simp [s₀],
      by simp [s₀], by simp [s₀], by simp [s₀], by simp [s₀], by simp [s₀]⟩
    simpa [s₀] using memEnc_zero A B
  obtain ⟨s₁, h1, hs₁⟩ := compileIStmt_spec prog hstep hs₀
  rcases hs₁ with ⟨rIn, rOut, rOutR, rMem, rMT, rI, rA, rB,
    c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
  have h2 := drain_spec .sIn s₁
  let s₂ := upd s₁ .sIn []
  have h3 := drain_spec .sMem s₂
  let s₃ := upd s₂ .sMem []
  have h4 := revMove_spec (src := .sOutRev) (dst := .sOut) (by decide) s₃
  let s₄ := upd (upd s₃ .sOutRev []) .sOut ((s₃ .sOutRev).reverse ++ s₃ .sOut)
  have hinp_len : inp'.length ≤ n := hstep.inp_len
  have hout_len : (encb (f a)).length ≤ t' := by simpa using hstep.out_len
  have hmem_len : (s₁ .sMem).length ≤ (A + 1) * (B + 2) := memEnc_length_le rMem
  dsimp only [wrapIStmt, seqList]
  refine ((h1.seq (h2.seq (h3.seq (h4.seq (ExecIn.nop s₄))))).eq_out ?_).weaken ?_
  · funext k; cases k <;> simp [s₄, s₃, s₂, rOut, rOutR, rMT, rI, rA, rB,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]
  · simp only [s₃, s₂, upd_ne _ (show VMStk.sMem ≠ .sIn by decide),
      upd_ne _ (show VMStk.sOutRev ≠ .sMem by decide),
      upd_ne _ (show VMStk.sOutRev ≠ .sIn by decide),
      rIn, rOutR, List.length_reverse, P, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat, vmStepCost]
    have ht'' : t' ≤ T := ht'
    have hmul : t' * (4000 * (A + B + 4) ^ 2) ≤ T * (4000 * (A + B + 4) ^ 2) :=
      Nat.mul_le_mul_right _ ht''
    have hmem2 : 2 * (s₁ .sMem).length ≤ 2 * (A + 1) * (B + 2) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hmem_len
    have hout_le : 4 * (encb (f a)).length ≤ 4 * T := by omega
    change t' * (4000 * (A + B + 4) ^ 2) + ((2 * inp'.length + 1) +
      ((2 * (s₁ .sMem).length + 1) + ((4 * (encb (f a)).length + 1) + 1))) ≤
      T * (4000 * (A + B + 4) ^ 2) + 2 * n + 2 * (A + 1) * (B + 2) + 4 * T + 4
    omega

end UL.Proof_clm_d_finite_lp
