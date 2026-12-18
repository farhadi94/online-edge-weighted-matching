import Mathlib
import UL.Stmt.clm_d_finite_lp
import UL.Proof.clm_d_finite_lp.H4_TM2Core
import UL.Proof.clm_d_finite_lp.H4b_StackArith

set_option autoImplicit false

namespace UL.Proof_clm_d_finite_lp

open UL UL.ClmDFiniteLP Computability Turing

/-! ## Memory Encoding and List Helpers -/

/-- Encode a list of integers on `sMem` as `.comma`-terminated `encodeInt` entries. -/
def encMem (xs : List ℤ) : List Γ' :=
  xs.flatMap fun z => encodeInt z ++ [.comma]

/-- Set index `i` of `xs` to `v`, zero-padding if `i ≥ xs.length`. -/
def memSetList : List ℤ → ℕ → ℤ → List ℤ
  | [], 0, v => [v]
  | [], i + 1, v => 0 :: memSetList [] i v
  | _ :: rest, 0, v => v :: rest
  | x :: rest, i + 1, v => x :: memSetList rest i v

/-- Memory encoding invariant for `mem : ℕ → ℤ` bounded by address cap `A` and bit cap `B`. -/
def MemEnc (sMem : List Γ') (mem : ℕ → ℤ) (A B : ℕ) : Prop :=
  ∃ xs : List ℤ,
    sMem = encMem xs ∧
    xs.length ≤ A + 1 ∧
    (∀ i, xs.getD i 0 = mem i) ∧
    (∀ z ∈ xs, z.natAbs.size ≤ B)

/-- Constant factor in the quadratic step bounds of `memGet_spec` and `memSet_spec`. -/
def memOpConst : ℕ := 200

lemma encMem_nil : encMem [] = [] := rfl

lemma encMem_cons (z : ℤ) (xs : List ℤ) :
    encMem (z :: xs) = encodeInt z ++ [.comma] ++ encMem xs := by
  simp [encMem]

lemma encMem_append (xs ys : List ℤ) :
    encMem (xs ++ ys) = encMem xs ++ encMem ys := by
  simp [encMem]

private lemma comma_not_mem_encodeInt (z : ℤ) : Γ'.comma ∉ encodeInt z := by
  obtain ⟨bs, hbs⟩ := encodeInt_all_bits z
  rw [hbs]
  simp

private lemma encodeInt_cons (z : ℤ) :
    ∃ a rest, encodeInt z = a :: rest :=
  ⟨.bit (decide (0 ≤ z)), encodeNatΓ' z.natAbs, rfl⟩

private lemma encMem_length_le_mul (xs : List ℤ) (B : ℕ) (hB : ∀ z ∈ xs, z.natAbs.size ≤ B) :
    (encMem xs).length ≤ xs.length * (B + 2) := by
  induction xs with
  | nil => simp [encMem]
  | cons z zs ih =>
    have hz := hB z List.mem_cons_self
    have hzs := ih (fun w hw => hB w (List.mem_cons_of_mem _ hw))
    simp only [encMem_cons, List.length_append, List.length_cons, List.length_nil,
      encodeInt_length, Nat.succ_mul]
    omega

lemma encMem_length_le {xs : List ℤ} {A B : ℕ} (hlen : xs.length ≤ A + 1)
    (hB : ∀ z ∈ xs, z.natAbs.size ≤ B) :
    (encMem xs).length ≤ (A + 1) * (B + 2) :=
  (encMem_length_le_mul xs B hB).trans (Nat.mul_le_mul_right _ hlen)

lemma memEnc_zero (A B : ℕ) : MemEnc [] (fun _ => 0) A B :=
  ⟨[], rfl, by simp, fun _ => rfl, fun _ h => by cases h⟩

lemma memEnc_size_le {sMem : List Γ'} {mem : ℕ → ℤ} {A B : ℕ}
    (h : MemEnc sMem mem A B) (i : ℕ) : (mem i).natAbs.size ≤ B := by
  obtain ⟨xs, _, _, hget, hsz⟩ := h
  rw [← hget i]
  rcases lt_or_ge i xs.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    exact hsz xs[i] (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]
    simp

lemma memEnc_length_le {sMem : List Γ'} {mem : ℕ → ℤ} {A B : ℕ}
    (h : MemEnc sMem mem A B) : sMem.length ≤ (A + 1) * (B + 2) := by
  obtain ⟨xs, hxs, hlen, _, hsz⟩ := h
  rw [hxs]
  exact encMem_length_le hlen hsz

lemma memSetList_getD (xs : List ℤ) (i j : ℕ) (v : ℤ) :
    (memSetList xs i v).getD j 0 = if j = i then v else xs.getD j 0 := by
  induction xs generalizing i j with
  | nil =>
    cases i with
    | zero => cases j <;> simp [memSetList]
    | succ i =>
      cases j with
      | zero => simp [memSetList]
      | succ j => simpa [memSetList] using (by
          induction i generalizing j with
          | zero => cases j <;> simp [memSetList]
          | succ i ih =>
            cases j with
            | zero => simp [memSetList]
            | succ j => simpa [memSetList] using ih j :
            (memSetList [] i v).getD j 0 = if j = i then v else 0)
  | cons x rest ih =>
    cases i with
    | zero => cases j <;> simp [memSetList]
    | succ i =>
      cases j with
      | zero => simp [memSetList]
      | succ j => simpa [memSetList] using ih i j

lemma memSetList_length (xs : List ℤ) (i : ℕ) (v : ℤ) :
    (memSetList xs i v).length = max xs.length (i + 1) := by
  induction xs generalizing i with
  | nil =>
    induction i with
    | zero => simp [memSetList]
    | succ i ih => simp [memSetList, ih]
  | cons x rest ih =>
    cases i with
    | zero => simp [memSetList]
    | succ i => simp [memSetList, ih]

lemma memSetList_mem {xs : List ℤ} {i : ℕ} {v z : ℤ} (h : z ∈ memSetList xs i v) :
    z ∈ xs ∨ z = 0 ∨ z = v := by
  induction xs generalizing i with
  | nil =>
    induction i with
    | zero => simp [memSetList] at h; exact Or.inr (Or.inr h)
    | succ i ih =>
      simp [memSetList] at h
      rcases h with rfl | h
      · exact Or.inr (Or.inl rfl)
      · exact ih h
  | cons x rest ih =>
    cases i with
    | zero =>
      simp [memSetList] at h
      rcases h with rfl | h
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (List.mem_cons_of_mem _ h)
    | succ i =>
      simp [memSetList] at h
      rcases h with rfl | h
      · exact Or.inl List.mem_cons_self
      · rcases ih h with hm | h0 | hv
        · exact Or.inl (List.mem_cons_of_mem _ hm)
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr hv)

private def padTake : List ℤ → ℕ → List ℤ
  | _, 0 => []
  | [], k + 1 => 0 :: padTake [] k
  | x :: xs, k + 1 => x :: padTake xs k

private lemma memSetList_eq_padTake (xs : List ℤ) (k : ℕ) (v : ℤ) :
    memSetList xs k v = padTake xs k ++ v :: xs.drop (k + 1) := by
  induction xs generalizing k with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih => simp [memSetList, padTake, ih]
  | cons x rest ih =>
    cases k with
    | zero => rfl
    | succ k => simp [memSetList, padTake, ih]

private lemma padTake_mem {xs : List ℤ} {k : ℕ} {z : ℤ} (h : z ∈ padTake xs k) :
    z ∈ xs ∨ z = 0 := by
  induction xs generalizing k with
  | nil =>
    induction k with
    | zero => cases h
    | succ k ih =>
      simp [padTake] at h
      rcases h with rfl | h
      · exact Or.inr rfl
      · exact ih h
  | cons x rest ih =>
    cases k with
    | zero => cases h
    | succ k =>
      simp [padTake] at h
      rcases h with rfl | h
      · exact Or.inl List.mem_cons_self
      · exact (ih h).imp (List.mem_cons_of_mem _) id

private lemma padTake_length (xs : List ℤ) (k : ℕ) : (padTake xs k).length = k := by
  induction xs generalizing k with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih => simp [padTake, ih]
  | cons x rest ih =>
    cases k with
    | zero => rfl
    | succ k => simp [padTake, ih]

private lemma nat_size_le_self (k : ℕ) : k.size ≤ k :=
  Nat.size_le.mpr Nat.lt_two_pow_self

/-! ## Memory Read (`memGet`) -/

private def memGetStep : Cmd VMStk :=
  seqList
    [ decNat .sIdx .sD,
      .caseTop .sMem .nop (fun _ => moveUntilComma .sMem .sMemT) ]

/-- Read `mem i` (with `sIdx = encodeNatΓ' i`) into empty `dst`, preserving `sMem`. -/
def memGet (dst : VMStk) : Cmd VMStk :=
  seqList
    [ .whileTop .sIdx Option.isSome memGetStep,
      .caseTop .sMem (pushList dst (encodeInt 0))
        (fun _ => seqList [copyBits .sMem .sMemT .sD, revMove .sD dst]),
      revMove .sMemT .sMem ]

private lemma memGetLoop_spec (A B : ℕ) :
    ∀ (k : ℕ) (xs : List ℤ) (acc : List Γ') (s : Stk VMStk),
      k ≤ A → (∀ z ∈ xs, z.natAbs.size ≤ B) →
      s .sIdx = encodeNatΓ' k → s .sMem = encMem xs → s .sMemT = acc → s .sD = [] →
      ExecIn (.whileTop .sIdx Option.isSome memGetStep) s
        (upd (upd (upd s .sIdx []) .sMem (encMem (xs.drop k)))
          .sMemT ((encMem (xs.take k)).reverse ++ acc))
        (k * (25 * (A + 1) + 4 * (B + 1) + 8) + 1)
  | 0, xs, acc, s, _, _, hI, hM, hT, _ => by
    have hI0 : s .sIdx = [] := by simpa [encodeNatΓ'_zero] using hI
    have hcond : Option.isSome (s .sIdx).head? = false := by simp [hI0]
    refine ((ExecIn.whileTop_false hcond).eq_out ?_).weaken (by simp)
    funext j; cases j <;> simp [hI0, hM, hT, encMem_nil]
  | k + 1, xs, acc, s, hkA, hB, hI, hM, hT, hD => by
    have hk_sz : k.size ≤ A := (nat_size_le_self k).trans (by omega)
    let s₁ := upd s .sIdx (encodeNatΓ' k)
    have h1 : ExecIn (decNat .sIdx .sD) s s₁ (25 * (k.size + 1)) :=
      decNat_spec (k := .sIdx) (tmp := .sD) (by decide) k s hI hD
    have hI_ne : s .sIdx ≠ [] := by rw [hI, ne_eq, encodeNatΓ'_eq_nil_iff]; omega
    obtain ⟨ihd, itl, hI_cons⟩ := List.exists_cons_of_ne_nil hI_ne
    have hcond : Option.isSome (s .sIdx).head? = true := by simp [hI_cons]
    cases xs with
    | nil =>
      have hs1M : s₁ .sMem = [] := by simp [s₁, hM, encMem_nil]
      have hstep : ExecIn memGetStep s s₁ (25 * (A + 1) + 4 * (B + 1) + 7) := by
        dsimp only [memGetStep, seqList]
        refine (h1.seq ((ExecIn.caseTop_nil hs1M (ExecIn.nop s₁)).seq
          (ExecIn.nop s₁))).weaken (by omega)
      have hrec := memGetLoop_spec A B k [] acc s₁ (by omega) (fun _ h => by cases h)
        (by simp [s₁]) hs1M (by simp [s₁, hT]) (by simp [s₁, hD])
      refine ((ExecIn.whileTop_true hcond hstep hrec).eq_out ?_).weaken ?_
      · funext j; cases j <;> simp [s₁]
      · simp only [Nat.succ_mul]; omega
    | cons x rest =>
      have hx_sz : x.natAbs.size ≤ B := hB x List.mem_cons_self
      obtain ⟨hd, tl, hxe⟩ := encodeInt_cons x
      have hs1M_eq : s₁ .sMem = encodeInt x ++ [.comma] ++ encMem rest := by
        simp [s₁, hM, encMem_cons]
      have hs1M_cons : s₁ .sMem = hd :: (tl ++ [.comma] ++ encMem rest) := by
        simp [hs1M_eq, hxe]
      let acc' := (encodeInt x ++ [Γ'.comma]).reverse ++ acc
      let s₂ := upd (upd s₁ .sMem (encMem rest)) .sMemT acc'
      have h2 : ExecIn (moveUntilComma .sMem .sMemT) s₁ s₂ (4 * (encodeInt x).length + 3) :=
        (moveUntilComma_spec (src := .sMem) (dst := .sMemT) (by decide) s₁
          (encodeInt x) (encMem rest) (comma_not_mem_encodeInt x) hs1M_eq).eq_out
          (by simp [s₂, s₁, hT, acc'])
      have hstep : ExecIn memGetStep s s₂ (25 * (A + 1) + 4 * (B + 1) + 7) := by
        dsimp only [memGetStep, seqList]
        refine (h1.seq ((ExecIn.caseTop_cons hs1M_cons h2).seq (ExecIn.nop s₂))).weaken ?_
        rw [encodeInt_length]; omega
      have hrec := memGetLoop_spec A B k rest acc' s₂ (by omega)
        (fun z hz => hB z (List.mem_cons_of_mem _ hz))
        (by simp [s₂, s₁]) (by simp [s₂]) (by simp [s₂]) (by simp [s₂, s₁, hD])
      refine ((ExecIn.whileTop_true hcond hstep hrec).eq_out ?_).weaken ?_
      · funext j; cases j <;> simp [s₂, s₁, acc', encMem_cons, List.reverse_append, List.append_assoc]
      · simp only [Nat.succ_mul]; omega

lemma memGet_spec (dst : VMStk)
    (hM_ne : dst ≠ .sMem) (hT_ne : dst ≠ .sMemT) (hI_ne : dst ≠ .sIdx) (hD_ne : dst ≠ .sD)
    (mem : ℕ → ℤ) (i A B : ℕ) (s : Stk VMStk)
    (hI : s .sIdx = encodeNatΓ' i) (hT : s .sMemT = []) (hD : s .sD = []) (hdst : s dst = [])
    (hmem : MemEnc (s .sMem) mem A B) (hi : i ≤ A) :
    ExecIn (memGet dst) s (upd (upd s .sIdx []) dst (encodeInt (mem i)))
      (memOpConst * (A + B + 4) ^ 2) := by
  obtain ⟨xs, hxs, hlen, hget, hB⟩ := hmem
  have hxs_len : (encMem xs).length ≤ (A + 1) * (B + 2) := encMem_length_le hlen hB
  let s₁ := upd (upd (upd s .sIdx []) .sMem (encMem (xs.drop i)))
    .sMemT ((encMem (xs.take i)).reverse ++ [])
  have h1 := memGetLoop_spec A B i xs [] s hi hB hI hxs hT hD
  have hsplit : xs = xs.take i ++ xs.drop i := (List.take_append_drop i xs).symm
  cases hdrop : xs.drop i with
  | nil =>
    have htake : xs.take i = xs := by simpa [hdrop] using hsplit.symm
    have hmi : mem i = 0 := by
      rw [← hget i, List.getD_eq_default]
      exact List.drop_eq_nil_iff.mp hdrop
    have hs1M : s₁ .sMem = [] := by simp [s₁, hdrop, encMem_nil]
    let s₂ := upd s₁ dst (encodeInt 0)
    have h2 : ExecIn (pushList dst (encodeInt 0)) s₁ s₂ ((encodeInt 0).length + 1) :=
      (pushList_spec dst (encodeInt 0) s₁).eq_out
        (by simp [s₂, s₁, hdst, hT_ne, hM_ne, hI_ne])
    let s₃ := upd (upd s₂ .sMemT []) .sMem (encMem xs)
    have h3 : ExecIn (revMove .sMemT .sMem) s₂ s₃ (4 * (encMem xs).length + 1) := by
      have h := revMove_spec (src := .sMemT) (dst := .sMem) (by decide) s₂
      refine (h.eq_out (by simp [s₃, s₂, s₁, hT_ne.symm, hM_ne.symm, hdrop, htake, encMem_nil])).weaken ?_
      simp [s₂, s₁, hT_ne.symm, htake]
    dsimp only [memGet, seqList]
    refine ((h1.seq ((ExecIn.caseTop_nil hs1M h2).seq (h3.seq (ExecIn.nop s₃)))).eq_out ?_).weaken ?_
    · funext k
      by_cases hkM : k = .sMem
      · subst hkM; simp [s₃, hM_ne.symm, hxs]
      · by_cases hkT : k = .sMemT
        · subst hkT; simp [s₃, hT_ne.symm, hT]
        · by_cases hkd : k = dst
          · subst hkd; simp [s₃, s₂, hT_ne, hM_ne, hmi]
          · by_cases hkI : k = .sIdx
            · subst hkI; simp [s₃, s₂, s₁, hkd]
            · simp [s₃, s₂, s₁, hkM, hkT, hkd, hkI]
    · simp only [encodeInt_zero, List.length_singleton, memOpConst]; nlinarith
  | cons z rest =>
    have hmi : mem i = z := by
      have hlt : i < xs.length := by
        by_contra h
        have hdn := List.drop_eq_nil_iff.mpr (by omega : xs.length ≤ i)
        simp [hdrop] at hdn
      have h0 : (xs.drop i)[0]'(by simp [hdrop]) = xs[i]'hlt := by simp
      rw [← hget i, List.getD_eq_getElem _ _ hlt, ← h0]
      simp [hdrop]
    have hz_sz : z.natAbs.size ≤ B := by
      have : z ∈ xs := by rw [hsplit, hdrop]; simp
      exact hB z this
    obtain ⟨bs, hbs⟩ := encodeInt_all_bits z
    have hbs_len : bs.length = z.natAbs.size + 1 := by
      have := congrArg List.length hbs
      simp [encodeInt_length] at this
      exact this.symm
    obtain ⟨hd, tl, hze⟩ := encodeInt_cons z
    have hs1M_eq : s₁ .sMem = bs.map .bit ++ (.comma :: encMem rest) := by
      simp [s₁, hdrop, encMem_cons, hbs]
    have hs1M_cons : s₁ .sMem = hd :: (tl ++ [.comma] ++ encMem rest) := by
      simp [s₁, hdrop, encMem_cons, hze]
    let s₂ := upd (upd (upd s₁ .sMem (.comma :: encMem rest))
      .sMemT ((encodeInt z).reverse ++ (encMem (xs.take i)).reverse))
      .sD (encodeInt z).reverse
    have h2a : ExecIn (copyBits .sMem .sMemT .sD) s₁ s₂ (5 * bs.length + 1) :=
      (copyBits_spec (src := .sMem) (d1 := .sMemT) (d2 := .sD)
        (by decide) (by decide) (by decide) s₁ bs (.comma :: encMem rest)
        (fun _ => by simp) hs1M_eq).eq_out (by simp [s₂, s₁, hbs, hD])
    let s₃ := upd (upd s₂ .sD []) dst (encodeInt z)
    have h2b : ExecIn (revMove .sD dst) s₂ s₃ (4 * bs.length + 1) := by
      have h := revMove_spec hD_ne.symm s₂
      refine (h.eq_out (by simp [s₃, s₂, s₁, hD_ne, hT_ne, hM_ne, hI_ne, hdst])).weaken ?_
      simp [s₂, encodeInt_length, hbs_len]
    let s₄ := upd (upd s₃ .sMemT []) .sMem (encMem xs)
    have hconcat : encMem (xs.take i) ++ encodeInt z ++ .comma :: encMem rest = encMem xs := by
      conv_rhs => rw [hsplit, hdrop, encMem_append, encMem_cons]
      simp [List.append_assoc]
    have htake_len : (encMem (xs.take i)).length ≤ (encMem xs).length := by
      conv_rhs => rw [hsplit, encMem_append]
      simp
    have h3 : ExecIn (revMove .sMemT .sMem) s₃ s₄
        (4 * ((encMem xs).length + (z.natAbs.size + 1)) + 1) := by
      have h := revMove_spec (src := .sMemT) (dst := .sMem) (by decide) s₃
      refine (h.eq_out ?_).weaken ?_
      · simp [s₄, s₃, s₂, hT_ne.symm, hM_ne.symm, hconcat]
      · simp [s₃, s₂, hT_ne.symm, encodeInt_length]; omega
    dsimp only [memGet, seqList]
    refine ((h1.seq ((ExecIn.caseTop_cons hs1M_cons
      (h2a.seq (h2b.seq (ExecIn.nop s₃)))).seq (h3.seq (ExecIn.nop s₄)))).eq_out ?_).weaken ?_
    · funext k
      by_cases hkM : k = .sMem
      · subst hkM; simp [s₄, hM_ne.symm, hxs]
      · by_cases hkT : k = .sMemT
        · subst hkT; simp [s₄, hT_ne.symm, hT]
        · by_cases hkd : k = dst
          · subst hkd; simp [s₄, s₃, hT_ne, hM_ne, hmi]
          · by_cases hkD : k = .sD
            · subst hkD; simp [s₄, s₃, hkd, hD]
            · by_cases hkI : k = .sIdx
              · subst hkI; simp [s₄, s₃, s₂, s₁, hkd]
              · simp [s₄, s₃, s₂, s₁, hkM, hkT, hkd, hkD, hkI]
    · simp only [memOpConst]; nlinarith

/-! ## Memory Write (`memSet`) -/

private def memSetStep : Cmd VMStk :=
  seqList
    [ decNat .sIdx .sD,
      .caseTop .sMem
        (seqList [.push .sMemT (.bit true), .push .sMemT .comma])
        (fun _ => moveUntilComma .sMem .sMemT) ]

/-- Write `sC = encodeInt v` to `mem i` (with `sIdx = encodeNatΓ' i`), zero-padding if needed. -/
def memSet : Cmd VMStk :=
  seqList
    [ .whileTop .sIdx Option.isSome memSetStep,
      .caseTop .sMem .nop (fun _ => dropUntilComma .sMem),
      .push .sMem .comma,
      moveStk .sC .sMem .sD,
      revMove .sMemT .sMem ]

private lemma memSetLoop_spec (A B : ℕ) :
    ∀ (k : ℕ) (xs : List ℤ) (acc : List Γ') (s : Stk VMStk),
      k ≤ A → (∀ z ∈ xs, z.natAbs.size ≤ B) →
      s .sIdx = encodeNatΓ' k → s .sMem = encMem xs → s .sMemT = acc → s .sD = [] →
      ExecIn (.whileTop .sIdx Option.isSome memSetStep) s
        (upd (upd (upd s .sIdx []) .sMem (encMem (xs.drop k)))
          .sMemT ((encMem (padTake xs k)).reverse ++ acc))
        (k * (25 * (A + 1) + 4 * (B + 1) + 8) + 1)
  | 0, xs, acc, s, _, _, hI, hM, hT, _ => by
    have hI0 : s .sIdx = [] := by simpa [encodeNatΓ'_zero] using hI
    have hcond : Option.isSome (s .sIdx).head? = false := by simp [hI0]
    refine ((ExecIn.whileTop_false hcond).eq_out ?_).weaken (by simp)
    funext j; cases j <;> simp [hI0, hM, hT, padTake, encMem_nil]
  | k + 1, xs, acc, s, hkA, hB, hI, hM, hT, hD => by
    have hk_sz : k.size ≤ A := (nat_size_le_self k).trans (by omega)
    let s₁ := upd s .sIdx (encodeNatΓ' k)
    have h1 : ExecIn (decNat .sIdx .sD) s s₁ (25 * (k.size + 1)) :=
      decNat_spec (k := .sIdx) (tmp := .sD) (by decide) k s hI hD
    have hI_ne : s .sIdx ≠ [] := by rw [hI, ne_eq, encodeNatΓ'_eq_nil_iff]; omega
    obtain ⟨ihd, itl, hI_cons⟩ := List.exists_cons_of_ne_nil hI_ne
    have hcond : Option.isSome (s .sIdx).head? = true := by simp [hI_cons]
    cases xs with
    | nil =>
      have hs1M : s₁ .sMem = [] := by simp [s₁, hM, encMem_nil]
      let acc' := (encodeInt 0 ++ [Γ'.comma]).reverse ++ acc
      let s₂ := upd s₁ .sMemT (.bit true :: acc)
      have h2a : ExecIn (.push .sMemT (.bit true)) s₁ s₂ 1 :=
        (ExecIn.push .sMemT (.bit true) s₁).eq_out (by simp [s₂, s₁, hT])
      let s₃ := upd s₁ .sMemT acc'
      have h2b : ExecIn (.push .sMemT .comma) s₂ s₃ 1 :=
        (ExecIn.push .sMemT .comma s₂).eq_out (by simp [s₃, s₂, acc', encodeInt_zero])
      have hstep : ExecIn memSetStep s s₃ (25 * (A + 1) + 4 * (B + 1) + 7) := by
        dsimp only [memSetStep, seqList]
        refine (h1.seq ((ExecIn.caseTop_nil hs1M
          (h2a.seq (h2b.seq (ExecIn.nop s₃)))).seq (ExecIn.nop s₃))).weaken (by omega)
      have hrec := memSetLoop_spec A B k [] acc' s₃ (by omega) (fun _ h => by cases h)
        (by simp [s₃, s₁]) (by simp [s₃, hs1M, encMem_nil]) (by simp [s₃]) (by simp [s₃, s₁, hD])
      refine ((ExecIn.whileTop_true hcond hstep hrec).eq_out ?_).weaken ?_
      · funext j; cases j <;> simp [s₃, s₁, acc', padTake, encMem_cons, List.append_assoc]
      · simp only [Nat.succ_mul]; omega
    | cons x rest =>
      have hx_sz : x.natAbs.size ≤ B := hB x List.mem_cons_self
      obtain ⟨hd, tl, hxe⟩ := encodeInt_cons x
      have hs1M_eq : s₁ .sMem = encodeInt x ++ [.comma] ++ encMem rest := by
        simp [s₁, hM, encMem_cons]
      have hs1M_cons : s₁ .sMem = hd :: (tl ++ [.comma] ++ encMem rest) := by
        simp [hs1M_eq, hxe]
      let acc' := (encodeInt x ++ [Γ'.comma]).reverse ++ acc
      let s₂ := upd (upd s₁ .sMem (encMem rest)) .sMemT acc'
      have h2 : ExecIn (moveUntilComma .sMem .sMemT) s₁ s₂ (4 * (encodeInt x).length + 3) :=
        (moveUntilComma_spec (src := .sMem) (dst := .sMemT) (by decide) s₁
          (encodeInt x) (encMem rest) (comma_not_mem_encodeInt x) hs1M_eq).eq_out
          (by simp [s₂, s₁, hT, acc'])
      have hstep : ExecIn memSetStep s s₂ (25 * (A + 1) + 4 * (B + 1) + 7) := by
        dsimp only [memSetStep, seqList]
        refine (h1.seq ((ExecIn.caseTop_cons hs1M_cons h2).seq (ExecIn.nop s₂))).weaken ?_
        rw [encodeInt_length]; omega
      have hrec := memSetLoop_spec A B k rest acc' s₂ (by omega)
        (fun z hz => hB z (List.mem_cons_of_mem _ hz))
        (by simp [s₂, s₁]) (by simp [s₂]) (by simp [s₂]) (by simp [s₂, s₁, hD])
      refine ((ExecIn.whileTop_true hcond hstep hrec).eq_out ?_).weaken ?_
      · funext j; cases j <;> simp [s₂, s₁, acc', padTake, encMem_cons, List.append_assoc]
      · simp only [Nat.succ_mul]; omega

lemma memSet_spec (mem : ℕ → ℤ) (i : ℕ) (v : ℤ) (A B : ℕ) (s : Stk VMStk)
    (hI : s .sIdx = encodeNatΓ' i) (hC : s .sC = encodeInt v)
    (hT : s .sMemT = []) (hD : s .sD = [])
    (hmem : MemEnc (s .sMem) mem A B) (hi : i ≤ A) (hv : v.natAbs.size ≤ B) :
    ∃ s', ExecIn memSet s s' (memOpConst * (A + B + 4) ^ 2) ∧
      MemEnc (s' .sMem) (Function.update mem i v) A B ∧
      s' .sIdx = [] ∧ s' .sC = [] ∧ s' .sMemT = [] ∧ s' .sD = [] ∧
      ∀ k, k ≠ .sMem → k ≠ .sMemT → k ≠ .sIdx → k ≠ .sC → k ≠ .sD → s' k = s k := by
  obtain ⟨xs, hxs, hlen, hget, hB⟩ := hmem
  let s₁ := upd (upd (upd s .sIdx []) .sMem (encMem (xs.drop i)))
    .sMemT ((encMem (padTake xs i)).reverse ++ [])
  have h1 := memSetLoop_spec A B i xs [] s hi hB hI hxs hT hD
  let s₂ := upd s₁ .sMem (encMem (xs.drop (i + 1)))
  have h2 : ExecIn (.caseTop .sMem .nop (fun _ => dropUntilComma .sMem)) s₁ s₂ (2 * (B + 1) + 3) := by
    cases hdrop : xs.drop i with
    | nil =>
      have hdrop1 : xs.drop (i + 1) = [] := by
        rw [List.drop_eq_nil_iff] at hdrop ⊢; omega
      have hs1M : s₁ .sMem = [] := by simp [s₁, hdrop, encMem_nil]
      refine ((ExecIn.caseTop_nil hs1M (ExecIn.nop s₁)).eq_out ?_).weaken (by omega)
      simp [s₂, s₁, hdrop, hdrop1]
    | cons z rest =>
      have hdrop1 : xs.drop (i + 1) = rest := by
        have h : (xs.drop i).drop 1 = xs.drop (i + 1) := by simp
        rw [← h, hdrop]; rfl
      have hz_sz : z.natAbs.size ≤ B := by
        have : z ∈ xs := by rw [← List.take_append_drop i xs, hdrop]; simp
        exact hB z this
      obtain ⟨hd, tl, hze⟩ := encodeInt_cons z
      have hs1M_eq : s₁ .sMem = encodeInt z ++ [.comma] ++ encMem rest := by
        simp [s₁, hdrop, encMem_cons]
      have hs1M_cons : s₁ .sMem = hd :: (tl ++ [.comma] ++ encMem rest) := by
        simp [hs1M_eq, hze]
      have hd_exec := dropUntilComma_spec .sMem s₁ (encodeInt z) (encMem rest)
        (comma_not_mem_encodeInt z) hs1M_eq
      refine ((ExecIn.caseTop_cons hs1M_cons hd_exec).eq_out (by simp [s₂, hdrop1])).weaken ?_
      rw [encodeInt_length]; omega
  let s₃ := upd s₂ .sMem (.comma :: encMem (xs.drop (i + 1)))
  have h3 : ExecIn (.push .sMem .comma) s₂ s₃ 1 :=
    (ExecIn.push .sMem .comma s₂).eq_out (by simp [s₃, s₂])
  let s₄ := upd (upd s₃ .sC []) .sMem (encodeInt v ++ .comma :: encMem (xs.drop (i + 1)))
  have h4 : ExecIn (moveStk .sC .sMem .sD) s₃ s₄ (8 * (v.natAbs.size + 1) + 2) := by
    have h := moveStk_spec (src := .sC) (dst := .sMem) (tmp := .sD)
      (by decide) (by decide) (by decide) s₃ (by simp [s₃, s₂, s₁, hD])
    refine (h.eq_out (by simp [s₄, s₃, s₂, s₁, hC])).weaken ?_
    simp [s₃, s₂, s₁, hC, encodeInt_length]
  let xs' := memSetList xs i v
  have hpad_len : (encMem (padTake xs i)).length ≤ A * (B + 2) := by
    have hpb : ∀ z ∈ padTake xs i, z.natAbs.size ≤ B := by
      intro z hz
      rcases padTake_mem hz with hm | rfl
      · exact hB z hm
      · simp
    exact (encMem_length_le_mul _ B hpb).trans
      (by rw [padTake_length]; exact Nat.mul_le_mul_right _ hi)
  have hconcat : encMem (padTake xs i) ++ (encodeInt v ++ .comma :: encMem (xs.drop (i + 1))) =
      encMem xs' := by
    simp [xs', memSetList_eq_padTake, encMem_append, encMem_cons]
  let s₅ := upd (upd s₄ .sMemT []) .sMem (encMem xs')
  have h5 : ExecIn (revMove .sMemT .sMem) s₄ s₅ (4 * (encMem (padTake xs i)).length + 1) := by
    have h := revMove_spec (src := .sMemT) (dst := .sMem) (by decide) s₄
    refine (h.eq_out (by simp [s₅, s₄, s₃, s₂, s₁, hconcat])).weaken ?_
    simp [s₄, s₃, s₂, s₁]
  refine ⟨s₅, ?_, ?_, by simp [s₅, s₄, s₃, s₂, s₁], by simp [s₅, s₄],
    by simp [s₅], by simp [s₅, s₄, s₃, s₂, s₁, hD],
    fun k kM kT kI kC _ => by simp [s₅, s₄, s₃, s₂, s₁, kM, kT, kI, kC]⟩
  · dsimp only [memSet, seqList]
    refine (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (ExecIn.nop s₅)))))).weaken ?_
    simp only [memOpConst]; nlinarith
  · refine ⟨xs', by simp [s₅], ?_, ?_, ?_⟩
    · simp only [xs', memSetList_length]; omega
    · intro j; dsimp only [xs']; rw [memSetList_getD, hget]; simp [Function.update_apply]
    · intro z hz
      rcases memSetList_mem hz with hm | rfl | rfl
      · exact hB z hm
      · simp
      · exact hv

/-! ## Lifting `Cmd VMStk` to `TM2ComputableInPolyTime` -/

/-- Compile a single `Cmd VMStk` terminated by `.halt` into a `Turing.FinTM2`. -/
def runCmdToTM2 (c : Cmd VMStk) : FinTM2 :=
  compileFNodes (compileBlocks [⟨c, .halt⟩])
    (by rw [compileBlocks, compileBlocksAux_length]; simp) .sIn .sOut

lemma runCmd_tm2ComputableInPolyTime {α β : Type} (c : Cmd VMStk)
    (ea : FinEncoding α) (eb : FinEncoding β)
    (hea : ea.Γ = Γ') (heb : eb.Γ = Γ')
    (f : α → β) (P : Polynomial ℕ)
    (hrun : ∀ a : α, ExecIn c
      (fun k => if k = .sIn then hea ▸ ea.encode a else [])
      (fun k => if k = .sOut then heb ▸ eb.encode (f a) else [])
      (P.eval (ea.encode a).length)) :
    Nonempty (TM2ComputableInPolyTime ea eb f) := by
  rcases ea with ⟨⟨Γa, enca, _, _⟩, _⟩
  rcases eb with ⟨⟨Γb, encb, _, _⟩, _⟩
  dsimp only at hea heb hrun
  subst hea
  subst heb
  let bs : List (Block VMStk) := [⟨c, .halt⟩]
  have hbs : 0 < bs.length := by simp [bs]
  have hne : 0 < (compileBlocks bs).length := by
    rw [compileBlocks, compileBlocksAux_length]
    simp [bs]
  refine ⟨⟨⟨compileFNodes (compileBlocks bs) hne .sIn .sOut, Equiv.refl Γ', Equiv.refl Γ'⟩,
    P + 1, fun a => Classical.choice ?_⟩⟩
  obtain ⟨t, ht, hex⟩ := hrun a
  have hstep := compileBlocks_step bs (i := 0) hbs hex
  dsimp only [bs, blockStarts, List.getElem_cons_zero] at hstep
  have hreach : FReachesIn (compileBlocks bs)
      (some 0, fun k => if k = .sIn then enca a else [])
      (none, fun k => if k = .sOut then encb (f a) else [])
      ((P + 1).eval (enca a).length) := by
    refine hstep.weaken ?_
    simp only [Polynomial.eval_add, Polynomial.eval_one]
    omega
  dsimp only [Equiv.refl]
  rw [List.map_id, List.map_id]
  exact compileBlocks_tm2OutputsInTime bs hbs .sIn .sOut (enca a) (encb (f a))
    ((P + 1).eval (enca a).length) hreach

end UL.Proof_clm_d_finite_lp
