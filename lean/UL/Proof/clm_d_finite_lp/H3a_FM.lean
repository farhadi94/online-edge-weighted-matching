import Mathlib
import UL.Stmt.clm_d_finite_lp

set_option autoImplicit false

namespace UL.Proof_clm_d_finite_lp

abbrev IntIneq := List ℤ × ℤ

def evalIntIneq {F : Type*} [CommRing F] (K : ℕ) (c : IntIneq) (x : Fin K → F) : F :=
  ∑ j : Fin K, (c.1.getD j.1 0 : F) * x j

def IntSysSat {F : Type*} [CommRing F] [LinearOrder F] (K : ℕ) (cs : List IntIneq) (x : Fin K → F) : Prop :=
  ∀ c ∈ cs, evalIntIneq K c x ≤ (c.2 : F)

def fmZipAdd (K : ℕ) (an : ℤ) (rp : List ℤ) (ap : ℤ) (rn : List ℤ) : List ℤ :=
  (List.range K).map fun j => an * rp.getD j 0 + ap * rn.getD j 0

/-- Two-pass elimination of variable 0 from `K + 1` variables to `K` variables (matching VM loops). -/
def fmElim (K : ℕ) (cs : List IntIneq) : List IntIneq :=
  let zeros := cs.flatMap fun c =>
    if c.1.getD 0 0 = 0 then [((List.range K).map fun j => c.1.getD (j + 1) 0, c.2)] else []
  let pairs := cs.flatMap fun cp =>
    let ap := cp.1.getD 0 0
    if 0 < ap then
      cs.flatMap fun cn =>
        let ac := cn.1.getD 0 0
        if ac < 0 then
          let an := -ac
          [(fmZipAdd K an cp.1.tail ap cn.1.tail, an * cp.2 + ap * cn.2)]
        else []
    else []
  zeros ++ pairs

/-- Unreduced fraction `(num, den)` representing `c.2 - ∑_{j < K} c.1.getD (j + 1) 0 * (xs[j].1 / xs[j].2)`. -/
def fmEvalTail (K : ℕ) (c : IntIneq) (xs : List (ℤ × ℤ)) : ℤ × ℤ :=
  (List.range K).foldl (fun (acc : ℤ × ℤ) j =>
    let nj := (xs.getD j (0, 1)).1
    let dj := (xs.getD j (0, 1)).2
    let coeff := c.1.getD (j + 1) 0
    (acc.1 * dj - coeff * nj * acc.2, acc.2 * dj)) (c.2, 1)

/-- Find rational `x_0 = (num, den)` (with `den > 0`) compatible with `cs` and tail `xs`. -/
def fmBackStep (K : ℕ) (cs : List IntIneq) (xs : List (ℤ × ℤ)) : ℤ × ℤ :=
  let up := cs.foldl (fun (st : Bool × ℤ × ℤ) c =>
    let a := c.1.getD 0 0
    if 0 < a then
      let r := fmEvalTail K c xs
      let cn := r.1
      let cd := a * r.2
      if !st.1 || cn * st.2.2 < st.2.1 * cd then (true, cn, cd) else st
    else st) (false, 0, 1)
  if up.1 then up.2
  else
    let lo := cs.foldl (fun (st : Bool × ℤ × ℤ) c =>
      let a := c.1.getD 0 0
      if a < 0 then
        let r := fmEvalTail K c xs
        let cn := -r.1
        let cd := (-a) * r.2
        if !st.1 || st.2.1 * cd < cn * st.2.2 then (true, cn, cd) else st
      else st) (false, 0, 1)
    lo.2

/-- Exact integer Fourier-Motzkin solver returning unreduced `(num, den)` pairs with `den > 0`. -/
def fmSolveInt : (K : ℕ) → List IntIneq → Option (List (ℤ × ℤ))
  | 0, cs => if cs.all (fun c => decide (0 ≤ c.2)) then some [] else none
  | K + 1, cs =>
    match fmSolveInt K (fmElim K cs) with
    | none => none
    | some xs => some (fmBackStep K cs xs :: xs)

def pairToRat (p : ℤ × ℤ) : ℚ := (p.1 : ℚ) / (p.2 : ℚ)

noncomputable def pairToReal (p : ℤ × ℤ) : ℝ := (p.1 : ℝ) / (p.2 : ℝ)

def IntSysBounded (B : ℕ) (cs : List IntIneq) : Prop :=
  ∀ c ∈ cs, (∀ z ∈ c.1, z.natAbs < 2 ^ B) ∧ c.2.natAbs < 2 ^ B

/-- Upper bound on the number of constraints after `s` elimination rounds starting from `m` rows. -/
def fmRowsBound : ℕ → ℕ → ℕ
  | 0, m => m
  | s + 1, m =>
    let r := fmRowsBound s m
    r + r * r

/-- Multiplier for the bit-length bound of `fmSolveInt` on `K` variables. -/
def fmBitCoeff : ℕ → ℕ
  | 0 => 1
  | K + 1 => (K + 1) * (2 * fmBitCoeff K + 1) + 2

/-- Iterated Fourier-Motzkin elimination level: `s` steps starting from `K` variables. -/
def fmLevel : ℕ → ℕ → List IntIneq → List IntIneq
  | _, 0, cs => cs
  | K, s + 1, cs => fmElim (K - (s + 1)) (fmLevel K s cs)

/-- Single-step helper for `fmEvalTail` (definitionally equal to its `foldl` body). -/
def fmEvalTailStep (c : IntIneq) (xs : List (ℤ × ℤ)) (acc : ℤ × ℤ) (j : ℕ) : ℤ × ℤ :=
  let nj := (xs.getD j (0, 1)).1
  let dj := (xs.getD j (0, 1)).2
  let coeff := c.1.getD (j + 1) 0
  (acc.1 * dj - coeff * nj * acc.2, acc.2 * dj)

/-- Single-step helper for the upper-bound pass of `fmBackStep`. -/
def fmUpStep (K : ℕ) (xs : List (ℤ × ℤ)) (st : Bool × ℤ × ℤ) (c : IntIneq) : Bool × ℤ × ℤ :=
  let a := c.1.getD 0 0
  if 0 < a then
    let r := fmEvalTail K c xs
    let cn := r.1
    let cd := a * r.2
    if !st.1 || cn * st.2.2 < st.2.1 * cd then (true, cn, cd) else st
  else st

/-- Single-step helper for the lower-bound pass of `fmBackStep`. -/
def fmLoStep (K : ℕ) (xs : List (ℤ × ℤ)) (st : Bool × ℤ × ℤ) (c : IntIneq) : Bool × ℤ × ℤ :=
  let a := c.1.getD 0 0
  if a < 0 then
    let r := fmEvalTail K c xs
    let cn := -r.1
    let cd := (-a) * r.2
    if !st.1 || st.2.1 * cd < cn * st.2.2 then (true, cn, cd) else st
  else st

private lemma list_getD_zero_tail (l : List ℤ) (j : ℕ) :
    l.tail.getD j 0 = l.getD (j + 1) 0 := by
  cases l <;> rfl

private lemma list_getD_map_range {α : Type*} (K : ℕ) (f : ℕ → α) (d : α) (j : ℕ) (hj : j < K) :
    ((List.range K).map f).getD j d = f j := by
  simp [List.getD_eq_getElem, hj]

lemma fmZipAdd_getD (K : ℕ) (an : ℤ) (rp : List ℤ) (ap : ℤ) (rn : List ℤ)
    (j : ℕ) (hj : j < K) :
    (fmZipAdd K an rp ap rn).getD j 0 = an * rp.getD j 0 + ap * rn.getD j 0 :=
  list_getD_map_range K _ 0 j hj

lemma evalIntIneq_succ {F : Type*} [CommRing F] (K : ℕ) (c : IntIneq) (x : Fin (K + 1) → F) :
    evalIntIneq (K + 1) c x =
      (c.1.getD 0 0 : F) * x 0 + ∑ j : Fin K, (c.1.getD (j.1 + 1) 0 : F) * x j.succ := by
  simp [evalIntIneq, Fin.sum_univ_succ]

lemma IntSysBounded.mono {B₁ B₂ : ℕ} {cs : List IntIneq} (hB : B₁ ≤ B₂)
    (h : IntSysBounded B₁ cs) : IntSysBounded B₂ cs := by
  intro c hc
  have hpow : 2 ^ B₁ ≤ 2 ^ B₂ := Nat.pow_le_pow_right (by omega) hB
  exact ⟨fun z hz => lt_of_lt_of_le ((h c hc).1 z hz) hpow,
    lt_of_lt_of_le (h c hc).2 hpow⟩

lemma intIneq_getD_bound (B : ℕ) (cs : List IntIneq) (c : IntIneq)
    (hcs : IntSysBounded B cs) (hc : c ∈ cs) (j : ℕ) :
    (c.1.getD j 0).natAbs < 2 ^ B := by
  by_cases hj : j < c.1.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact (hcs c hc).1 _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
    simpa using Nat.two_pow_pos B

private lemma list_flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (m : ℕ)
    (hf : ∀ a ∈ l, (f a).length ≤ m) :
    (l.flatMap f).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := hf a List.mem_cons_self
    have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    omega

private lemma natAbs_mul_add_mul_lt {B : ℕ} {a b c d : ℤ}
    (ha : a.natAbs < 2 ^ B) (hb : b.natAbs < 2 ^ B)
    (hc : c.natAbs < 2 ^ B) (hd : d.natAbs < 2 ^ B) :
    (a * b + c * d).natAbs < 2 ^ (2 * B + 1) := by
  calc (a * b + c * d).natAbs
      ≤ (a * b).natAbs + (c * d).natAbs := Int.natAbs_add_le _ _
    _ = a.natAbs * b.natAbs + c.natAbs * d.natAbs := by simp [Int.natAbs_mul]
    _ < 2 ^ B * 2 ^ B + 2 ^ B * 2 ^ B :=
        Nat.add_lt_add (Nat.mul_lt_mul'' ha hb) (Nat.mul_lt_mul'' hc hd)
    _ = 2 ^ (2 * B + 1) := by rw [pow_succ, ← pow_add, two_mul, mul_two]

lemma fmElim_row_len (K : ℕ) (cs : List IntIneq) :
    ∀ c ∈ fmElim K cs, c.1.length = K := by
  intro c hc
  simp only [fmElim, List.mem_append, List.mem_flatMap] at hc
  rcases hc with ⟨c0, _, hc0⟩ | ⟨cp, _, hcp⟩
  · split_ifs at hc0
    · simp only [List.mem_singleton] at hc0
      subst hc0
      simp
    · simp at hc0
  · split_ifs at hcp
    · simp only [List.mem_flatMap] at hcp
      rcases hcp with ⟨cn, _, hcn⟩
      split_ifs at hcn
      · simp only [List.mem_singleton] at hcn
        subst hcn
        simp [fmZipAdd]
      · simp at hcn
    · simp at hcp

lemma fmElim_length_le (K : ℕ) (cs : List IntIneq) :
    (fmElim K cs).length ≤ cs.length + cs.length * cs.length := by
  unfold fmElim
  rw [List.length_append]
  apply Nat.add_le_add
  · have h1 := list_flatMap_length_le cs (fun c =>
      if c.1.getD 0 0 = 0 then [((List.range K).map fun j => c.1.getD (j + 1) 0, c.2)] else []) 1
      (fun c _ => by dsimp only; split_ifs <;> simp)
    simpa using h1
  · apply list_flatMap_length_le
    intro cp _
    dsimp only
    split_ifs
    · have h2 := list_flatMap_length_le cs (fun cn =>
        if cn.1.getD 0 0 < 0 then
          [(fmZipAdd K (-cn.1.getD 0 0) cp.1.tail (cp.1.getD 0 0) cn.1.tail,
            (-cn.1.getD 0 0) * cp.2 + cp.1.getD 0 0 * cn.2)]
        else []) 1 (fun cn _ => by dsimp only; split_ifs <;> simp)
      simpa using h2
    · simp

lemma fmElim_bounded (K B : ℕ) (cs : List IntIneq) :
    IntSysBounded B cs → IntSysBounded (2 * B + 1) (fmElim K cs) := by
  intro hcs c hc
  have hpow : 2 ^ B ≤ 2 ^ (2 * B + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [fmElim, List.mem_append, List.mem_flatMap] at hc
  rcases hc with ⟨c0, hc0m, hc0⟩ | ⟨cp, hcpm, hcp⟩
  · split_ifs at hc0
    · simp only [List.mem_singleton] at hc0
      subst hc0
      constructor
      · intro z hz
        simp only [List.mem_map, List.mem_range] at hz
        rcases hz with ⟨j, _, rfl⟩
        exact lt_of_lt_of_le (intIneq_getD_bound B cs c0 hcs hc0m (j + 1)) hpow
      · exact lt_of_lt_of_le (hcs c0 hc0m).2 hpow
    · simp at hc0
  · split_ifs at hcp
    · simp only [List.mem_flatMap] at hcp
      rcases hcp with ⟨cn, hcnm, hcn⟩
      split_ifs at hcn
      · simp only [List.mem_singleton] at hcn
        subst hcn
        have hap : (cp.1.getD 0 0).natAbs < 2 ^ B := intIneq_getD_bound B cs cp hcs hcpm 0
        have han : (-cn.1.getD 0 0).natAbs < 2 ^ B := by
          rw [Int.natAbs_neg]
          exact intIneq_getD_bound B cs cn hcs hcnm 0
        constructor
        · intro z hz
          simp only [fmZipAdd, List.mem_map, List.mem_range] at hz
          rcases hz with ⟨j, _, rfl⟩
          rw [list_getD_zero_tail, list_getD_zero_tail]
          exact natAbs_mul_add_mul_lt han
            (intIneq_getD_bound B cs cp hcs hcpm (j + 1)) hap
            (intIneq_getD_bound B cs cn hcs hcnm (j + 1))
        · exact natAbs_mul_add_mul_lt han (hcs cp hcpm).2 hap (hcs cn hcnm).2
      · simp at hcn
    · simp at hcp

lemma fmElim_complete (K : ℕ) (cs : List IntIneq) (x : Fin (K + 1) → ℝ) :
    IntSysSat (K + 1) cs x → IntSysSat K (fmElim K cs) (fun j => x j.succ) := by
  intro hsat c hc
  simp only [fmElim, List.mem_append, List.mem_flatMap] at hc
  rcases hc with ⟨c0, hc0m, hc0⟩ | ⟨cp, hcpm, hcp⟩
  · split_ifs at hc0 with h0
    · simp only [List.mem_singleton] at hc0
      subst hc0
      have h := hsat c0 hc0m
      rw [evalIntIneq_succ, h0] at h
      simp only [Int.cast_zero, zero_mul, zero_add] at h
      have heq : evalIntIneq K ((List.range K).map fun j => c0.1.getD (j + 1) 0, c0.2)
          (fun j => x j.succ) = ∑ j : Fin K, (c0.1.getD (j.1 + 1) 0 : ℝ) * x j.succ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [list_getD_map_range K _ 0 j.1 j.2]
      linarith
    · simp at hc0
  · split_ifs at hcp with hap
    · simp only [List.mem_flatMap] at hcp
      rcases hcp with ⟨cn, hcnm, hcn⟩
      split_ifs at hcn with hac
      · simp only [List.mem_singleton] at hcn
        subst hcn
        have hp := hsat cp hcpm
        have hn := hsat cn hcnm
        rw [evalIntIneq_succ] at hp hn
        have hapR : (0 : ℝ) < (cp.1.getD 0 0 : ℝ) := by exact_mod_cast hap
        have hanR : (0 : ℝ) < ((-cn.1.getD 0 0 : ℤ) : ℝ) := by
          have : (0 : ℤ) < -cn.1.getD 0 0 := by omega
          exact_mod_cast this
        have hcomb :
            ((-cn.1.getD 0 0 : ℤ) : ℝ) *
              ((cp.1.getD 0 0 : ℝ) * x 0 + ∑ j : Fin K, (cp.1.getD (j.1 + 1) 0 : ℝ) * x j.succ) +
            (cp.1.getD 0 0 : ℝ) *
              ((cn.1.getD 0 0 : ℝ) * x 0 + ∑ j : Fin K, (cn.1.getD (j.1 + 1) 0 : ℝ) * x j.succ) ≤
            ((-cn.1.getD 0 0 : ℤ) : ℝ) * (cp.2 : ℝ) + (cp.1.getD 0 0 : ℝ) * (cn.2 : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hp hanR.le) (mul_le_mul_of_nonneg_left hn hapR.le)
        have hlhs :
            evalIntIneq K
              (fmZipAdd K (-cn.1.getD 0 0) cp.1.tail (cp.1.getD 0 0) cn.1.tail,
                -cn.1.getD 0 0 * cp.2 + cp.1.getD 0 0 * cn.2)
              (fun j => x j.succ) =
            ((-cn.1.getD 0 0 : ℤ) : ℝ) *
              ∑ j : Fin K, (cp.1.getD (j.1 + 1) 0 : ℝ) * x j.succ +
            (cp.1.getD 0 0 : ℝ) *
              ∑ j : Fin K, (cn.1.getD (j.1 + 1) 0 : ℝ) * x j.succ := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          dsimp only
          rw [fmZipAdd_getD _ _ _ _ _ j.1 j.2, list_getD_zero_tail, list_getD_zero_tail]
          push_cast
          ring
        rw [hlhs]
        dsimp only
        push_cast at hcomb ⊢
        linarith
      · simp at hcn
    · simp at hcp

lemma fmSolveInt_complete (K : ℕ) (cs : List IntIneq) :
    (∃ x : Fin K → ℝ, IntSysSat K cs x) → (fmSolveInt K cs).isSome = true := by
  induction K generalizing cs with
  | zero =>
    rintro ⟨x, hx⟩
    have hall : cs.all (fun c => decide (0 ≤ c.2)) = true := by
      rw [List.all_eq_true]
      intro c hc
      have h := hx c hc
      simp only [evalIntIneq, Finset.univ_eq_empty, Finset.sum_empty] at h
      exact decide_eq_true (by exact_mod_cast h)
    simp [fmSolveInt, hall]
  | succ K ih =>
    rintro ⟨x, hx⟩
    have hrec := ih (fmElim K cs) ⟨fun j => x j.succ, fmElim_complete K cs x hx⟩
    simp only [fmSolveInt]
    cases hm : fmSolveInt K (fmElim K cs) with
    | none => simp [hm] at hrec
    | some xs => rfl

lemma fmEvalTail_zero (c : IntIneq) (xs : List (ℤ × ℤ)) :
    fmEvalTail 0 c xs = (c.2, 1) := rfl

lemma fmEvalTail_succ (K : ℕ) (c : IntIneq) (xs : List (ℤ × ℤ)) :
    fmEvalTail (K + 1) c xs = fmEvalTailStep c xs (fmEvalTail K c xs) K := by
  simp only [fmEvalTail, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    fmEvalTailStep]

lemma fmEvalTail_den_pos (K : ℕ) (c : IntIneq) (xs : List (ℤ × ℤ))
    (hpos : ∀ j < K, 0 < (xs.getD j (0, 1)).2) :
    0 < (fmEvalTail K c xs).2 := by
  induction K with
  | zero => simp [fmEvalTail_zero]
  | succ K ih =>
    rw [fmEvalTail_succ]
    exact mul_pos (ih (fun j hj => hpos j (by omega))) (hpos K (by omega))

lemma fmEvalTail_val (K : ℕ) (c : IntIneq) (xs : List (ℤ × ℤ))
    (hpos : ∀ j < K, 0 < (xs.getD j (0, 1)).2) :
    pairToRat (fmEvalTail K c xs) =
      (c.2 : ℚ) - ∑ j : Fin K, (c.1.getD (j.1 + 1) 0 : ℚ) * pairToRat (xs.getD j.1 (0, 1)) := by
  induction K with
  | zero => simp [fmEvalTail_zero, pairToRat]
  | succ K ih =>
    have hpos' : ∀ j < K, 0 < (xs.getD j (0, 1)).2 := fun j hj => hpos j (by omega)
    have hd1 : ((fmEvalTail K c xs).2 : ℚ) ≠ 0 := by
      exact_mod_cast (fmEvalTail_den_pos K c xs hpos').ne'
    have hd2 : ((xs.getD K (0, 1)).2 : ℚ) ≠ 0 := by
      exact_mod_cast (hpos K (by omega)).ne'
    have hstep : pairToRat (fmEvalTail (K + 1) c xs) =
        pairToRat (fmEvalTail K c xs) -
          (c.1.getD (K + 1) 0 : ℚ) * pairToRat (xs.getD K (0, 1)) := by
      rw [fmEvalTail_succ]
      simp only [pairToRat, fmEvalTailStep]
      push_cast
      field_simp
    rw [hstep, ih hpos', Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

private lemma pairToRat_lt_iff {a b : ℤ × ℤ} (ha : 0 < a.2) (hb : 0 < b.2) :
    pairToRat a < pairToRat b ↔ a.1 * b.2 < b.1 * a.2 := by
  simp only [pairToRat]
  have ha' : (0 : ℚ) < (a.2 : ℚ) := by exact_mod_cast ha
  have hb' : (0 : ℚ) < (b.2 : ℚ) := by exact_mod_cast hb
  rw [div_lt_div_iff₀ ha' hb']
  exact_mod_cast Iff.rfl

private lemma pairToRat_up_cand (K : ℕ) (c : IntIneq) (xs : List (ℤ × ℤ)) :
    pairToRat ((fmEvalTail K c xs).1, c.1.getD 0 0 * (fmEvalTail K c xs).2) =
      pairToRat (fmEvalTail K c xs) / (c.1.getD 0 0 : ℚ) := by
  simp only [pairToRat, Int.cast_mul]
  rw [div_div, mul_comm]

private lemma pairToRat_lo_cand (K : ℕ) (c : IntIneq) (xs : List (ℤ × ℤ)) :
    pairToRat (-(fmEvalTail K c xs).1, (-c.1.getD 0 0) * (fmEvalTail K c xs).2) =
      (-pairToRat (fmEvalTail K c xs)) / ((-c.1.getD 0 0 : ℤ) : ℚ) := by
  simp only [pairToRat, Int.cast_neg, Int.cast_mul, neg_div, div_div, mul_comm]

private lemma fmUpStep_foldl_spec (K : ℕ) (xs : List (ℤ × ℤ))
    (hpos : ∀ j < K, 0 < (xs.getD j (0, 1)).2) :
    ∀ (l : List IntIneq) (st : Bool × ℤ × ℤ), 0 < st.2.2 →
      let res := l.foldl (fmUpStep K xs) st
      0 < res.2.2 ∧
      (st.1 = true → res.1 = true ∧ pairToRat res.2 ≤ pairToRat st.2) ∧
      (∀ c ∈ l, 0 < c.1.getD 0 0 →
        res.1 = true ∧ pairToRat res.2 ≤ pairToRat (fmEvalTail K c xs) / (c.1.getD 0 0 : ℚ)) ∧
      ((res.1 = st.1 ∧ res.2 = st.2) ∨
        (res.1 = true ∧ ∃ c ∈ l, 0 < c.1.getD 0 0 ∧
          res.2 = ((fmEvalTail K c xs).1, c.1.getD 0 0 * (fmEvalTail K c xs).2))) := by
  intro l
  induction l with
  | nil =>
    intro st hden
    exact ⟨hden, fun h => ⟨h, le_rfl⟩, fun _ hc => by simp at hc, Or.inl ⟨rfl, rfl⟩⟩
  | cons a as ih =>
    intro st hden
    have hstep :
        let st' := fmUpStep K xs st a
        0 < st'.2.2 ∧
        (st.1 = true → st'.1 = true ∧ pairToRat st'.2 ≤ pairToRat st.2) ∧
        (0 < a.1.getD 0 0 →
          st'.1 = true ∧ pairToRat st'.2 ≤ pairToRat (fmEvalTail K a xs) / (a.1.getD 0 0 : ℚ)) ∧
        ((st'.1 = st.1 ∧ st'.2 = st.2) ∨
          (st'.1 = true ∧ 0 < a.1.getD 0 0 ∧
            st'.2 = ((fmEvalTail K a xs).1, a.1.getD 0 0 * (fmEvalTail K a xs).2))) := by
      dsimp only [fmUpStep]
      split_ifs with ha hcmp
      · have hcd : 0 < a.1.getD 0 0 * (fmEvalTail K a xs).2 :=
          mul_pos ha (fmEvalTail_den_pos K a xs hpos)
        refine ⟨hcd, ?_, fun _ => ⟨rfl, (pairToRat_up_cand K a xs).le⟩,
          Or.inr ⟨rfl, ha, rfl⟩⟩
        intro hst
        refine ⟨rfl, ?_⟩
        simp only [hst, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hcmp
        exact ((pairToRat_lt_iff hcd hden).mpr hcmp).le
      · have hcd : 0 < a.1.getD 0 0 * (fmEvalTail K a xs).2 :=
          mul_pos ha (fmEvalTail_den_pos K a xs hpos)
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
          Bool.not_eq_false] at hcmp
        refine ⟨hden, fun _ => ⟨hcmp.1, le_rfl⟩, fun _ => ⟨hcmp.1, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
        rw [← pairToRat_up_cand]
        exact not_lt.mp (fun hlt => hcmp.2 ((pairToRat_lt_iff hcd hden).mp hlt))
      · exact ⟨hden, fun h => ⟨h, le_rfl⟩, fun h => absurd h ha, Or.inl ⟨rfl, rfl⟩⟩
    rcases hstep with ⟨hden', hst_le, ha_le, hst_eq⟩
    rcases ih (fmUpStep K xs st a) hden' with ⟨hden_r, hrec_le, has_le, hrec_eq⟩
    simp only [List.foldl_cons]
    refine ⟨hden_r, ?_, ?_, ?_⟩
    · intro hst
      rcases hst_le hst with ⟨h1, h2⟩
      rcases hrec_le h1 with ⟨h3, h4⟩
      exact ⟨h3, h4.trans h2⟩
    · intro c hc hca
      rcases List.mem_cons.mp hc with rfl | hcas
      · rcases ha_le hca with ⟨h1, h2⟩
        rcases hrec_le h1 with ⟨h3, h4⟩
        exact ⟨h3, h4.trans h2⟩
      · exact has_le c hcas hca
    · rcases hrec_eq with ⟨r1, r2⟩ | ⟨r1, c, hcm, hca, hce⟩
      · rcases hst_eq with ⟨s1, s2⟩ | ⟨s1, ha, sa⟩
        · exact Or.inl ⟨r1.trans s1, r2.trans s2⟩
        · exact Or.inr ⟨r1.trans s1, a, List.mem_cons_self, ha, r2.trans sa⟩
      · exact Or.inr ⟨r1, c, List.mem_cons_of_mem a hcm, hca, hce⟩

private lemma fmLoStep_foldl_spec (K : ℕ) (xs : List (ℤ × ℤ))
    (hpos : ∀ j < K, 0 < (xs.getD j (0, 1)).2) :
    ∀ (l : List IntIneq) (st : Bool × ℤ × ℤ), 0 < st.2.2 →
      let res := l.foldl (fmLoStep K xs) st
      0 < res.2.2 ∧
      (st.1 = true → res.1 = true ∧ pairToRat st.2 ≤ pairToRat res.2) ∧
      (∀ c ∈ l, c.1.getD 0 0 < 0 →
        res.1 = true ∧
          (-pairToRat (fmEvalTail K c xs)) / ((-c.1.getD 0 0 : ℤ) : ℚ) ≤ pairToRat res.2) ∧
      (res.2 = st.2 ∨
        ∃ c ∈ l, c.1.getD 0 0 < 0 ∧
          res.2 = (-(fmEvalTail K c xs).1, (-c.1.getD 0 0) * (fmEvalTail K c xs).2)) := by
  intro l
  induction l with
  | nil =>
    intro st hden
    exact ⟨hden, fun h => ⟨h, le_rfl⟩, fun _ hc => by simp at hc, Or.inl rfl⟩
  | cons a as ih =>
    intro st hden
    have hstep :
        let st' := fmLoStep K xs st a
        0 < st'.2.2 ∧
        (st.1 = true → st'.1 = true ∧ pairToRat st.2 ≤ pairToRat st'.2) ∧
        (a.1.getD 0 0 < 0 →
          st'.1 = true ∧
            (-pairToRat (fmEvalTail K a xs)) / ((-a.1.getD 0 0 : ℤ) : ℚ) ≤ pairToRat st'.2) ∧
        (st'.2 = st.2 ∨
          (a.1.getD 0 0 < 0 ∧
            st'.2 = (-(fmEvalTail K a xs).1, (-a.1.getD 0 0) * (fmEvalTail K a xs).2))) := by
      dsimp only [fmLoStep]
      split_ifs with ha hcmp
      · have hcd : 0 < (-a.1.getD 0 0) * (fmEvalTail K a xs).2 :=
          mul_pos (by omega) (fmEvalTail_den_pos K a xs hpos)
        refine ⟨hcd, ?_, fun _ => ⟨rfl, (pairToRat_lo_cand K a xs).ge⟩, Or.inr ⟨ha, rfl⟩⟩
        intro hst
        refine ⟨rfl, ?_⟩
        simp only [hst, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hcmp
        exact ((pairToRat_lt_iff hden hcd).mpr hcmp).le
      · have hcd : 0 < (-a.1.getD 0 0) * (fmEvalTail K a xs).2 :=
          mul_pos (by omega) (fmEvalTail_den_pos K a xs hpos)
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
          Bool.not_eq_false] at hcmp
        refine ⟨hden, fun _ => ⟨hcmp.1, le_rfl⟩, fun _ => ⟨hcmp.1, ?_⟩, Or.inl rfl⟩
        rw [← pairToRat_lo_cand]
        exact not_lt.mp (fun hlt => hcmp.2 ((pairToRat_lt_iff hden hcd).mp hlt))
      · exact ⟨hden, fun h => ⟨h, le_rfl⟩, fun h => absurd h ha, Or.inl rfl⟩
    rcases hstep with ⟨hden', hst_le, ha_le, hst_eq⟩
    rcases ih (fmLoStep K xs st a) hden' with ⟨hden_r, hrec_le, has_le, hrec_eq⟩
    simp only [List.foldl_cons]
    refine ⟨hden_r, ?_, ?_, ?_⟩
    · intro hst
      rcases hst_le hst with ⟨h1, h2⟩
      rcases hrec_le h1 with ⟨h3, h4⟩
      exact ⟨h3, h2.trans h4⟩
    · intro c hc hca
      rcases List.mem_cons.mp hc with rfl | hcas
      · rcases ha_le hca with ⟨h1, h2⟩
        rcases hrec_le h1 with ⟨h3, h4⟩
        exact ⟨h3, h2.trans h4⟩
      · exact has_le c hcas hca
    · rcases hrec_eq with r2 | ⟨c, hcm, hca, hce⟩
      · rcases hst_eq with s2 | ⟨ha, sa⟩
        · exact Or.inl (r2.trans s2)
        · exact Or.inr ⟨a, List.mem_cons_self, ha, r2.trans sa⟩
      · exact Or.inr ⟨c, List.mem_cons_of_mem a hcm, hca, hce⟩

lemma fmBackStep_den_pos (K : ℕ) (cs : List IntIneq) (xs : List (ℤ × ℤ))
    (hpos : ∀ j < K, 0 < (xs.getD j (0, 1)).2) :
    0 < (fmBackStep K cs xs).2 := by
  have hup := fmUpStep_foldl_spec K xs hpos cs (false, 0, 1) Int.zero_lt_one
  have hlo := fmLoStep_foldl_spec K xs hpos cs (false, 0, 1) Int.zero_lt_one
  change 0 < (if (cs.foldl (fmUpStep K xs) (false, 0, 1)).1
    then (cs.foldl (fmUpStep K xs) (false, 0, 1)).2
    else (cs.foldl (fmLoStep K xs) (false, 0, 1)).2).2
  split_ifs
  · exact hup.1
  · exact hlo.1

lemma fmBackStep_sound (K : ℕ) (cs : List IntIneq) (xs : List (ℤ × ℤ))
    (hsat : IntSysSat K (fmElim K cs) (fun j => pairToRat (xs.getD j.1 (0, 1))))
    (hpos : ∀ j < K, 0 < (xs.getD j (0, 1)).2) :
    IntSysSat (K + 1) cs (fun j => pairToRat ((fmBackStep K cs xs :: xs).getD j.1 (0, 1))) := by
  let y : Fin K → ℚ := fun j => pairToRat (xs.getD j.1 (0, 1))
  let up := cs.foldl (fmUpStep K xs) (false, 0, 1)
  let lo := cs.foldl (fmLoStep K xs) (false, 0, 1)
  have hup := fmUpStep_foldl_spec K xs hpos cs (false, 0, 1) Int.zero_lt_one
  have hlo := fmLoStep_foldl_spec K xs hpos cs (false, 0, 1) Int.zero_lt_one
  have hback_eq : fmBackStep K cs xs = if up.1 then up.2 else lo.2 := rfl
  intro c hcm
  rw [evalIntIneq_succ]
  have h0 : (fmBackStep K cs xs :: xs).getD (0 : Fin (K + 1)).1 (0, 1) = fmBackStep K cs xs := rfl
  have htail_eq :
      ∑ j : Fin K, (c.1.getD (j.1 + 1) 0 : ℚ) *
        pairToRat ((fmBackStep K cs xs :: xs).getD j.succ.1 (0, 1)) =
      (c.2 : ℚ) - pairToRat (fmEvalTail K c xs) := by
    have hv := fmEvalTail_val K c xs hpos
    change ∑ j : Fin K, (c.1.getD (j.1 + 1) 0 : ℚ) * y j = _
    dsimp only [y] at hv ⊢
    linarith
  rw [h0, htail_eq]
  suffices hgoal : (c.1.getD 0 0 : ℚ) * pairToRat (fmBackStep K cs xs) ≤
      pairToRat (fmEvalTail K c xs) by
    linarith
  rcases lt_trichotomy (c.1.getD 0 0) 0 with hneg | hzero | hpos_a
  · by_cases hup1 : up.1 = true
    · rw [hback_eq, if_pos hup1]
      rcases hup.2.2.2 with ⟨hf, _⟩ | ⟨_, cp, hcpm, hap, hup_eq⟩
      · exact False.elim (Bool.false_ne_true (hf.symm.trans hup1))
      · rw [show up.2 = _ from hup_eq, pairToRat_up_cand]
        let ce : IntIneq :=
          (fmZipAdd K (-c.1.getD 0 0) cp.1.tail (cp.1.getD 0 0) c.1.tail,
            (-c.1.getD 0 0) * cp.2 + cp.1.getD 0 0 * c.2)
        have hce : ce ∈ fmElim K cs := by
          simp only [fmElim, List.mem_append, List.mem_flatMap]
          right
          refine ⟨cp, hcpm, ?_⟩
          simp only [if_pos hap, List.mem_flatMap]
          refine ⟨c, hcm, ?_⟩
          change ce ∈ if c.1.getD 0 0 < 0 then [ce] else []
          rw [if_pos hneg]
          exact List.mem_singleton_self ce
        have hsat_e := hsat ce hce
        have hlhs : evalIntIneq K ce y =
            ((-c.1.getD 0 0 : ℤ) : ℚ) * ((cp.2 : ℚ) - pairToRat (fmEvalTail K cp xs)) +
            (cp.1.getD 0 0 : ℚ) * ((c.2 : ℚ) - pairToRat (fmEvalTail K c xs)) := by
          have hvp := fmEvalTail_val K cp xs hpos
          have hvc := fmEvalTail_val K c xs hpos
          have hsum : evalIntIneq K ce y =
              ((-c.1.getD 0 0 : ℤ) : ℚ) * ∑ j : Fin K, (cp.1.getD (j.1 + 1) 0 : ℚ) * y j +
              (cp.1.getD 0 0 : ℚ) * ∑ j : Fin K, (c.1.getD (j.1 + 1) 0 : ℚ) * y j := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j _
            dsimp only [ce]
            rw [fmZipAdd_getD _ _ _ _ _ j.1 j.2, list_getD_zero_tail, list_getD_zero_tail]
            push_cast
            ring
          rw [hsum, hvp, hvc]
          dsimp only [y]
          ring
        rw [hlhs] at hsat_e
        dsimp only [ce] at hsat_e
        push_cast at hsat_e
        have hapQ : (0 : ℚ) < (cp.1.getD 0 0 : ℚ) := by exact_mod_cast hap
        have hmul : (c.1.getD 0 0 : ℚ) * pairToRat (fmEvalTail K cp xs) ≤
            pairToRat (fmEvalTail K c xs) * (cp.1.getD 0 0 : ℚ) := by linarith
        rw [mul_div_assoc', div_le_iff₀ hapQ]
        exact hmul
    · rw [hback_eq, if_neg hup1]
      have hlo_c : (-pairToRat (fmEvalTail K c xs)) / ((-c.1.getD 0 0 : ℤ) : ℚ) ≤ pairToRat lo.2 :=
        (hlo.2.2.1 c hcm hneg).2
      have hnaQ : (0 : ℚ) < ((-c.1.getD 0 0 : ℤ) : ℚ) := by
        have : (0 : ℤ) < -c.1.getD 0 0 := by omega
        exact_mod_cast this
      rw [div_le_iff₀ hnaQ] at hlo_c
      push_cast at hlo_c
      linarith
  · rw [hzero, Int.cast_zero, zero_mul]
    let ce : IntIneq := ((List.range K).map fun j => c.1.getD (j + 1) 0, c.2)
    have hce : ce ∈ fmElim K cs := by
      simp only [fmElim, List.mem_append, List.mem_flatMap]
      left
      refine ⟨c, hcm, ?_⟩
      change ce ∈ if c.1.getD 0 0 = 0 then [ce] else []
      rw [if_pos hzero]
      exact List.mem_singleton_self ce
    have hsat_e := hsat ce hce
    have hlhs : evalIntIneq K ce y = ∑ j : Fin K, (c.1.getD (j.1 + 1) 0 : ℚ) * y j := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [ce]
      rw [list_getD_map_range K _ 0 j.1 j.2]
    have hv := fmEvalTail_val K c xs hpos
    rw [hlhs] at hsat_e
    dsimp only [ce, y] at hsat_e hv
    linarith
  · rcases hup.2.2.1 c hcm hpos_a with ⟨hup1, hup_le⟩
    have hup1' : up.1 = true := hup1
    have hup_le' : pairToRat up.2 ≤ pairToRat (fmEvalTail K c xs) / (c.1.getD 0 0 : ℚ) := hup_le
    rw [hback_eq, if_pos hup1']
    have haQ : (0 : ℚ) < (c.1.getD 0 0 : ℚ) := by exact_mod_cast hpos_a
    rw [le_div_iff₀ haQ] at hup_le'
    linarith

lemma fmSolveInt_sound (K : ℕ) (cs : List IntIneq) (xs : List (ℤ × ℤ)) :
    fmSolveInt K cs = some xs →
    xs.length = K ∧ (∀ p ∈ xs, 0 < p.2) ∧
      IntSysSat K cs (fun j : Fin K => pairToRat (xs.getD j.1 (0, 1))) := by
  induction K generalizing cs xs with
  | zero =>
    intro h
    cases hall : cs.all (fun c => decide (0 ≤ c.2)) <;> simp [fmSolveInt, hall] at h
    subst h
    refine ⟨rfl, fun _ hp => by simp at hp, fun c hc => ?_⟩
    simp only [evalIntIneq, Finset.univ_eq_empty, Finset.sum_empty]
    have h0 := of_decide_eq_true (List.all_eq_true.mp hall c hc)
    exact_mod_cast h0
  | succ K ih =>
    intro h
    simp only [fmSolveInt] at h
    cases hm : fmSolveInt K (fmElim K cs) with
    | none => simp [hm] at h
    | some ys =>
      simp only [hm, Option.some.injEq] at h
      subst h
      rcases ih (fmElim K cs) ys hm with ⟨hlen, hypos, hysat⟩
      have hpos : ∀ j < K, 0 < (ys.getD j (0, 1)).2 := by
        intro j _
        by_cases hjl : j < ys.length
        · rw [List.getD_eq_getElem _ _ hjl]
          exact hypos _ (List.getElem_mem hjl)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hjl)]
          exact Int.zero_lt_one
      refine ⟨by simp [hlen], ?_, fmBackStep_sound K cs ys hysat hpos⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hpys
      · exact fmBackStep_den_pos K cs ys hpos
      · exact hypos p hpys

lemma fmEvalTail_prefix_bound_tight (K t B H : ℕ) (cs : List IntIneq) (c : IntIneq)
    (xs : List (ℤ × ℤ)) (ht : t ≤ K)
    (hcs : IntSysBounded B cs) (hc : c ∈ cs)
    (hxs : ∀ j < K, 0 < (xs.getD j (0, 1)).2 ∧
      (xs.getD j (0, 1)).1.natAbs < 2 ^ H ∧ (xs.getD j (0, 1)).2.natAbs < 2 ^ H) :
    0 < (fmEvalTail t c xs).2 ∧
    (fmEvalTail t c xs).2.natAbs ≤ 2 ^ (t * H) ∧
    (fmEvalTail t c xs).1.natAbs < (t + 1) * 2 ^ (B + t * H) := by
  induction t with
  | zero =>
    simpa [fmEvalTail_zero] using (hcs c hc).2
  | succ t ih =>
    rcases ih (by omega) with ⟨hdp, hdle, hnlt⟩
    rcases hxs t (by omega) with ⟨hdj, hnj, hdj_lt⟩
    have hcoeff : (c.1.getD (t + 1) 0).natAbs < 2 ^ B :=
      intIneq_getD_bound B cs c hcs hc (t + 1)
    rw [fmEvalTail_succ]
    refine ⟨mul_pos hdp hdj, ?_, ?_⟩
    · simp only [fmEvalTailStep, Int.natAbs_mul]
      calc (fmEvalTail t c xs).2.natAbs * (xs.getD t (0, 1)).2.natAbs
          ≤ 2 ^ (t * H) * 2 ^ H := Nat.mul_le_mul hdle hdj_lt.le
        _ = 2 ^ ((t + 1) * H) := by rw [← pow_add, Nat.add_mul, Nat.one_mul]
    · simp only [fmEvalTailStep]
      have ht1 :
          ((fmEvalTail t c xs).1 * (xs.getD t (0, 1)).2).natAbs <
            (t + 1) * 2 ^ (B + t * H) * 2 ^ H := by
        rw [Int.natAbs_mul]
        exact Nat.mul_lt_mul'' hnlt hdj_lt
      have ht2 :
          (c.1.getD (t + 1) 0 * (xs.getD t (0, 1)).1 * (fmEvalTail t c xs).2).natAbs ≤
            2 ^ B * 2 ^ H * 2 ^ (t * H) := by
        simp only [Int.natAbs_mul]
        exact Nat.mul_le_mul (Nat.mul_le_mul hcoeff.le hnj.le) hdle
      calc ((fmEvalTail t c xs).1 * (xs.getD t (0, 1)).2 -
              c.1.getD (t + 1) 0 * (xs.getD t (0, 1)).1 * (fmEvalTail t c xs).2).natAbs
          ≤ ((fmEvalTail t c xs).1 * (xs.getD t (0, 1)).2).natAbs +
              (c.1.getD (t + 1) 0 * (xs.getD t (0, 1)).1 * (fmEvalTail t c xs).2).natAbs :=
            Int.natAbs_sub_le _ _
        _ < (t + 1) * 2 ^ (B + t * H) * 2 ^ H + 2 ^ B * 2 ^ H * 2 ^ (t * H) :=
            Nat.add_lt_add_of_lt_of_le ht1 ht2
        _ = (t + 2) * 2 ^ (B + (t + 1) * H) := by
            have he1 : 2 ^ (B + t * H) * 2 ^ H = 2 ^ (B + (t + 1) * H) := by
              rw [← pow_add]; congr 1; ring
            have he2 : 2 ^ B * 2 ^ H * 2 ^ (t * H) = 2 ^ (B + (t + 1) * H) := by
              rw [← pow_add, ← pow_add]; congr 1; ring
            rw [mul_assoc, he1, he2]
            ring

lemma fmEvalTail_prefix_bound (K t B H : ℕ) (cs : List IntIneq) (c : IntIneq)
    (xs : List (ℤ × ℤ)) (ht : t ≤ K)
    (hcs : IntSysBounded B cs) (hc : c ∈ cs)
    (hxs : ∀ j < K, 0 < (xs.getD j (0, 1)).2 ∧
      (xs.getD j (0, 1)).1.natAbs < 2 ^ H ∧ (xs.getD j (0, 1)).2.natAbs < 2 ^ H) :
    0 < (fmEvalTail t c xs).2 ∧
    (fmEvalTail t c xs).2.natAbs < 2 ^ (t * H + 1) ∧
    (fmEvalTail t c xs).1.natAbs < 2 ^ (t * (H + 1) + B + 1) := by
  rcases fmEvalTail_prefix_bound_tight K t B H cs c xs ht hcs hc hxs with ⟨hdp, hdle, hnlt⟩
  refine ⟨hdp, lt_of_le_of_lt hdle (Nat.pow_lt_pow_right (by omega) (by omega)), ?_⟩
  have ht2 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  calc (fmEvalTail t c xs).1.natAbs
      < (t + 1) * 2 ^ (B + t * H) := hnlt
    _ ≤ 2 ^ t * 2 ^ (B + t * H) := Nat.mul_le_mul_right _ ht2
    _ = 2 ^ (t * (H + 1) + B) := by rw [← pow_add]; congr 1; ring
    _ < 2 ^ (t * (H + 1) + B + 1) := Nat.pow_lt_pow_right (by omega) (by omega)

lemma fmBackStep_cand_bound (K B H : ℕ) (cs : List IntIneq) (c : IntIneq)
    (xs : List (ℤ × ℤ)) (hcs : IntSysBounded B cs) (hc : c ∈ cs)
    (hxs : ∀ j < K, 0 < (xs.getD j (0, 1)).2 ∧
      (xs.getD j (0, 1)).1.natAbs < 2 ^ H ∧ (xs.getD j (0, 1)).2.natAbs < 2 ^ H) :
    (fmEvalTail K c xs).1.natAbs < 2 ^ (K * (H + 1) + 2 * B + 2) ∧
    (c.1.getD 0 0 * (fmEvalTail K c xs).2).natAbs < 2 ^ (K * (H + 1) + 2 * B + 2) := by
  rcases fmEvalTail_prefix_bound K K B H cs c xs le_rfl hcs hc hxs with ⟨_, hdlt, hnlt⟩
  have ha : (c.1.getD 0 0).natAbs < 2 ^ B := intIneq_getD_bound B cs c hcs hc 0
  constructor
  · exact lt_of_lt_of_le hnlt (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [Int.natAbs_mul]
    calc (c.1.getD 0 0).natAbs * (fmEvalTail K c xs).2.natAbs
        < 2 ^ B * 2 ^ (K * H + 1) := Nat.mul_lt_mul'' ha hdlt
      _ = 2 ^ (B + (K * H + 1)) := by rw [← pow_add]
      _ ≤ 2 ^ (K * (H + 1) + 2 * B + 2) := by
          apply Nat.pow_le_pow_right (by omega)
          nlinarith

lemma fmBackStep_bound (K B H : ℕ) (cs : List IntIneq) (xs : List (ℤ × ℤ))
    (hcs : IntSysBounded B cs)
    (hxs : ∀ j < K, 0 < (xs.getD j (0, 1)).2 ∧
      (xs.getD j (0, 1)).1.natAbs < 2 ^ H ∧ (xs.getD j (0, 1)).2.natAbs < 2 ^ H) :
    0 < (fmBackStep K cs xs).2 ∧
    (fmBackStep K cs xs).1.natAbs < 2 ^ (K * (H + 1) + 2 * B + 2) ∧
    (fmBackStep K cs xs).2.natAbs < 2 ^ (K * (H + 1) + 2 * B + 2) := by
  have hpos : ∀ j < K, 0 < (xs.getD j (0, 1)).2 := fun j hj => (hxs j hj).1
  have hup := fmUpStep_foldl_spec K xs hpos cs (false, 0, 1) Int.zero_lt_one
  have hlo := fmLoStep_foldl_spec K xs hpos cs (false, 0, 1) Int.zero_lt_one
  refine ⟨fmBackStep_den_pos K cs xs hpos, ?_⟩
  change let p := if (cs.foldl (fmUpStep K xs) (false, 0, 1)).1
      then (cs.foldl (fmUpStep K xs) (false, 0, 1)).2
      else (cs.foldl (fmLoStep K xs) (false, 0, 1)).2
    p.1.natAbs < 2 ^ (K * (H + 1) + 2 * B + 2) ∧ p.2.natAbs < 2 ^ (K * (H + 1) + 2 * B + 2)
  dsimp only
  split_ifs with hup1
  · rcases hup.2.2.2 with ⟨hf, _⟩ | ⟨_, c, hc, _, heq⟩
    · exact False.elim (Bool.false_ne_true (hf.symm.trans hup1))
    · rw [heq]
      exact fmBackStep_cand_bound K B H cs c xs hcs hc hxs
  · rcases hlo.2.2.2 with heq | ⟨c, hc, _, heq⟩
    · rw [heq]
      have h2 : 2 ≤ 2 ^ (K * (H + 1) + 2 * B + 2) := by
        simpa using Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ K * (H + 1) + 2 * B + 2 by omega)
      dsimp only
      simp only [Int.natAbs_zero, Int.natAbs_one]
      omega
    · rw [heq]
      have hcb := fmBackStep_cand_bound K B H cs c xs hcs hc hxs
      simpa [Int.natAbs_neg, neg_mul] using hcb

lemma fmBitCoeff_pos (K : ℕ) : 1 ≤ fmBitCoeff K := by
  cases K with
  | zero => simp [fmBitCoeff]
  | succ K => simp [fmBitCoeff]

lemma fmSolveInt_bound (K B : ℕ) (cs : List IntIneq) (xs : List (ℤ × ℤ))
    (hcs : IntSysBounded B cs) (hsolve : fmSolveInt K cs = some xs) :
    ∀ p ∈ xs, 0 < p.2 ∧
      p.1.natAbs < 2 ^ (fmBitCoeff K * (B + 1)) ∧
      p.2.natAbs < 2 ^ (fmBitCoeff K * (B + 1)) := by
  induction K generalizing B cs xs with
  | zero =>
    cases hall : cs.all (fun c => decide (0 ≤ c.2)) <;> simp [fmSolveInt, hall] at hsolve
    subst hsolve
    intro _ hp
    simp at hp
  | succ K ih =>
    simp only [fmSolveInt] at hsolve
    cases hm : fmSolveInt K (fmElim K cs) with
    | none => simp [hm] at hsolve
    | some ys =>
      simp only [hm, Option.some.injEq] at hsolve
      subst hsolve
      have helim : IntSysBounded (2 * B + 1) (fmElim K cs) := fmElim_bounded K B cs hcs
      have hys := ih (2 * B + 1) (fmElim K cs) ys helim hm
      let H := fmBitCoeff K * (2 * B + 1 + 1)
      have hH_pos : 1 ≤ H := Nat.mul_pos (fmBitCoeff_pos K) (by omega)
      have hys_getD : ∀ j < K, 0 < (ys.getD j (0, 1)).2 ∧
          (ys.getD j (0, 1)).1.natAbs < 2 ^ H ∧ (ys.getD j (0, 1)).2.natAbs < 2 ^ H := by
        intro j _
        by_cases hjl : j < ys.length
        · rw [List.getD_eq_getElem _ _ hjl]
          exact hys _ (List.getElem_mem hjl)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hjl)]
          have h2 : 2 ≤ 2 ^ H := by simpa using Nat.pow_le_pow_right (n := 2) (by omega) hH_pos
          dsimp only
          simp only [Int.natAbs_zero, Int.natAbs_one]
          omega
      have hH_le : H ≤ fmBitCoeff (K + 1) * (B + 1) := by
        dsimp only [H, fmBitCoeff]
        ring_nf
        omega
      have hback_exp : K * (H + 1) + 2 * B + 2 ≤ fmBitCoeff (K + 1) * (B + 1) := by
        dsimp only [H, fmBitCoeff]
        ring_nf
        omega
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hpys
      · rcases fmBackStep_bound K B H cs ys hcs hys_getD with ⟨hd, h1, h2⟩
        have hp_le : 2 ^ (K * (H + 1) + 2 * B + 2) ≤ 2 ^ (fmBitCoeff (K + 1) * (B + 1)) :=
          Nat.pow_le_pow_right (by omega) hback_exp
        exact ⟨hd, lt_of_lt_of_le h1 hp_le, lt_of_lt_of_le h2 hp_le⟩
      · rcases hys p hpys with ⟨hd, h1, h2⟩
        have hp_le : 2 ^ H ≤ 2 ^ (fmBitCoeff (K + 1) * (B + 1)) :=
          Nat.pow_le_pow_right (by omega) hH_le
        exact ⟨hd, lt_of_lt_of_le h1 hp_le, lt_of_lt_of_le h2 hp_le⟩

lemma fmRowsBound_mono {s m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    fmRowsBound s m₁ ≤ fmRowsBound s m₂ := by
  induction s with
  | zero => exact hm
  | succ s ih =>
    simp only [fmRowsBound]
    exact Nat.add_le_add ih (Nat.mul_le_mul ih ih)

lemma fmLevel_succ_shift (K s : ℕ) (cs : List IntIneq) :
    fmLevel (K + 1) (s + 1) cs = fmLevel K s (fmElim K cs) := by
  induction s with
  | zero => simp [fmLevel]
  | succ s ih =>
    simp only [fmLevel] at ih ⊢
    rw [ih, show K + 1 - (s + 1 + 1) = K - (s + 1) by omega]

lemma fmLevel_row_len (K s : ℕ) (cs : List IntIneq) (hs : 0 < s) :
    ∀ c ∈ fmLevel K s cs, c.1.length = K - s := by
  cases s with
  | zero => omega
  | succ s => exact fmElim_row_len (K - (s + 1)) (fmLevel K s cs)

lemma fmLevel_length_le (K s : ℕ) (cs : List IntIneq) :
    (fmLevel K s cs).length ≤ fmRowsBound s cs.length := by
  induction s with
  | zero => simp [fmLevel, fmRowsBound]
  | succ s ih =>
    simp only [fmLevel, fmRowsBound]
    exact (fmElim_length_le (K - (s + 1)) (fmLevel K s cs)).trans
      (Nat.add_le_add ih (Nat.mul_le_mul ih ih))

lemma fmLevel_bounded (K s B : ℕ) (cs : List IntIneq) (hcs : IntSysBounded B cs) :
    IntSysBounded (2 ^ s * (B + 1) - 1) (fmLevel K s cs) := by
  induction s with
  | zero => simpa [fmLevel] using hcs
  | succ s ih =>
    have hstep := fmElim_bounded (K - (s + 1)) (2 ^ s * (B + 1) - 1) (fmLevel K s cs) ih
    have hexp : 2 * (2 ^ s * (B + 1) - 1) + 1 = 2 ^ (s + 1) * (B + 1) - 1 := by
      have hpos : 1 ≤ 2 ^ s * (B + 1) := Nat.mul_pos (Nat.two_pow_pos s) (by omega)
      rw [pow_succ', mul_assoc]
      omega
    rwa [hexp] at hstep

lemma ratBitLen_div_le (n d : ℤ) (hd : 0 < d) :
    ClmDFiniteLP.ratBitLen ((n : ℚ) / (d : ℚ)) ≤ n.natAbs.size + d.natAbs.size := by
  set q : ℚ := (n : ℚ) / (d : ℚ) with hq
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hqdQ : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have hcrossQ : (q.num : ℚ) * (d : ℚ) = (n : ℚ) * (q.den : ℚ) := by
    have hnd : (q.num : ℚ) / (q.den : ℚ) = (n : ℚ) / (d : ℚ) := by
      rw [Rat.num_div_den, hq]
    exact (div_eq_div_iff hqdQ hdQ).mp hnd
  have hcrossZ : q.num * d = n * (q.den : ℤ) := by exact_mod_cast hcrossQ
  have hcrossN : q.num.natAbs * d.natAbs = n.natAbs * q.den := by
    have := congrArg Int.natAbs hcrossZ
    simpa [Int.natAbs_mul] using this
  have hden_dvd : q.den ∣ d.natAbs :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨n.natAbs, by rw [hcrossN, mul_comm]⟩
  have hnum_dvd : q.num.natAbs ∣ n.natAbs :=
    q.reduced.dvd_of_dvd_mul_right ⟨d.natAbs, hcrossN.symm⟩
  have hden_le : q.den ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd.ne') hden_dvd
  have hnum_le : q.num.natAbs ≤ n.natAbs := by
    rcases Nat.eq_zero_or_pos n.natAbs with hn0 | hnpos
    · rw [hn0, Nat.zero_mul, Nat.mul_eq_zero] at hcrossN
      rcases hcrossN with hq0 | hd0
      · simp [hq0]
      · exact absurd hd0 (Int.natAbs_ne_zero.mpr hd.ne')
    · exact Nat.le_of_dvd hnpos hnum_dvd
  exact Nat.add_le_add (Nat.size_le_size hnum_le) (Nat.size_le_size hden_le)

lemma pairToRat_cast_real (p : ℤ × ℤ) : (pairToRat p : ℝ) = pairToReal p := by
  simp [pairToRat, pairToReal]

lemma pairToRat_intSysSat_toReal (K : ℕ) (cs : List IntIneq) (f : Fin K → ℤ × ℤ) :
    IntSysSat K cs (fun j => pairToRat (f j)) →
    IntSysSat K cs (fun j => pairToReal (f j)) := by
  intro hsat c hc
  have h := hsat c hc
  have hR : ((evalIntIneq K c (fun j => pairToRat (f j)) : ℚ) : ℝ) ≤ ((c.2 : ℚ) : ℝ) := by
    exact_mod_cast h
  simpa [evalIntIneq, pairToRat, pairToReal] using hR

end UL.Proof_clm_d_finite_lp
