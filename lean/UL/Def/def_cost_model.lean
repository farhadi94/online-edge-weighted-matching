import Mathlib
import UL.Def.def_2_problem
set_option autoImplicit false

/-! Cost model for Section 10 / Appendix E ("expected polynomial bit complexity").
Definitions only: no theorems, no notation, no axioms.

## The model

A *program* is a finite syntax tree `Prog a b` of a small first-order probabilistic functional
language over the data types `Ty` (unit, booleans, naturals, integers, rationals, pairs, sums,
lists). Its meaning `Prog.run` is an exact output law together with a cost counter:
`Prog.run p x : PMF (output × cost)`.

Costs (the bit-complexity model of the paper, "expected polynomial bit complexity"):
* every structural combinator (composition, pairing, projections, case analysis, list cells,
  each iteration of a loop) costs `1`;
* a primitive arithmetic or comparison operation on naturals, integers or rationals costs
  `(size of its arguments + 1)^2`, where a rational `q` has bit size
  `Nat.log2 |num q| + Nat.log2 (den q) + 2` (`ratBits`), so `a ∘ b` costs
  `(bits a + bits b + 1)^2` (schoolbook arithmetic);
* a literal costs its bit size plus one;
* a uniform draw from `{0, …, k-1}` costs `(Nat.size k + 1)^2`, an upper bound on the expected
  cost of rejection sampling from fair coins (fewer than two rounds of `⌈log₂ k⌉` coins in
  expectation). Charging the expected cost of this primitive is exact for expected-cost
  accounting (linearity of expectation); fair coins are `uniform 2`, and a Bernoulli draw with a
  rational parameter `a / b` is `uniform b < a`;
* an *external* deterministic function `f` may be called only together with a certificate that
  `f` is computable by a Mathlib `Turing.TM2ComputableInPolyTime` machine with respect to the
  canonical binary encodings `Ty.finEncoding` of its argument and result types; a call costs the
  certified step bound `time.eval |enc x| + 1`. (Letting a program choose the encoding would be
  unsound: an encoding could precompute the answer for free.)

Programs are finite syntax trees, and every construct that computes is charged, so the cost is not
self-reported by the program. (These remarks explain the design; they are not proved here. In
particular the equivalence of this model with Turing-machine time is not formalized.)

Online algorithms (`OnlineProg`) receive at each arrival their memory and the rational weights of
the arrival and return a decision and a new memory. Each step uses fresh independent randomness;
the induced `RandomizedOnlineAlgorithm` (`OnlineProg.toAlg`) realizes exactly these per-step laws on
a product probability space fixed before the input, and discards on non-rational arrivals.
-/

namespace UL

namespace CostModel

open MeasureTheory
open scoped ENNReal

/-! ### Data types -/

/-- First-order data types of the cost language. -/
inductive Ty : Type where
  | unit : Ty
  | bool : Ty
  | nat : Ty
  | int : Ty
  | rat : Ty
  | prod : Ty → Ty → Ty
  | sum : Ty → Ty → Ty
  | list : Ty → Ty
  deriving DecidableEq

/-- Lean meaning of a data type. -/
@[reducible] def Ty.denote : Ty → Type
  | .unit => Unit
  | .bool => Bool
  | .nat => ℕ
  | .int => ℤ
  | .rat => ℚ
  | .prod a b => a.denote × b.denote
  | .sum a b => a.denote ⊕ b.denote
  | .list a => List a.denote

/-- Bit size of a rational number `q`: `Nat.log2 |num q| + Nat.log2 (den q) + 2`. -/
def ratBits (q : ℚ) : ℕ :=
  Nat.log2 q.num.natAbs + Nat.log2 q.den + 2

/-- Bit size of a value of type `t` (numbers by their binary length, structures by the sum of
their parts plus one per constructor). -/
def Ty.size : (t : Ty) → t.denote → ℕ
  | .unit, _ => 1
  | .bool, _ => 1
  | .nat, m => Nat.size m + 1
  | .int, z => Nat.size z.natAbs + 2
  | .rat, q => ratBits q
  | .prod a b, x => a.size x.1 + b.size x.2
  | .sum a _, .inl x => a.size x + 1
  | .sum _ b, .inr y => b.size y + 1
  | .list a, xs => (xs.map (a.size)).sum + xs.length + 1

/-- Every data type is countable (indeed encodable). -/
def Ty.encodable : (t : Ty) → Encodable t.denote
  | .unit => inferInstanceAs (Encodable Unit)
  | .bool => inferInstanceAs (Encodable Bool)
  | .nat => inferInstanceAs (Encodable ℕ)
  | .int => inferInstanceAs (Encodable ℤ)
  | .rat => inferInstanceAs (Encodable ℚ)
  | .prod a b =>
      letI := a.encodable
      letI := b.encodable
      inferInstanceAs (Encodable (a.denote × b.denote))
  | .sum a b =>
      letI := a.encodable
      letI := b.encodable
      inferInstanceAs (Encodable (a.denote ⊕ b.denote))
  | .list a =>
      letI := a.encodable
      inferInstanceAs (Encodable (List a.denote))

/-! ### Primitive operations -/

/-- Primitive deterministic operations, each charged `(size of the argument + 1)^2`. -/
inductive Prim : Ty → Ty → Type where
  | natAdd : Prim (.prod .nat .nat) .nat
  | natSub : Prim (.prod .nat .nat) .nat
  | natMul : Prim (.prod .nat .nat) .nat
  | natDiv : Prim (.prod .nat .nat) .nat
  | natMod : Prim (.prod .nat .nat) .nat
  | natLe : Prim (.prod .nat .nat) .bool
  | natEq : Prim (.prod .nat .nat) .bool
  | intAdd : Prim (.prod .int .int) .int
  | intSub : Prim (.prod .int .int) .int
  | intMul : Prim (.prod .int .int) .int
  | intDiv : Prim (.prod .int .int) .int
  | intMod : Prim (.prod .int .int) .int
  | intLe : Prim (.prod .int .int) .bool
  | intEq : Prim (.prod .int .int) .bool
  | ratAdd : Prim (.prod .rat .rat) .rat
  | ratSub : Prim (.prod .rat .rat) .rat
  | ratMul : Prim (.prod .rat .rat) .rat
  | ratDiv : Prim (.prod .rat .rat) .rat
  | ratLe : Prim (.prod .rat .rat) .bool
  | ratEq : Prim (.prod .rat .rat) .bool
  | ratFloor : Prim .rat .int
  | ratNum : Prim .rat .int
  | ratDen : Prim .rat .nat
  | natToInt : Prim .nat .int
  | intToNat : Prim .int .nat
  | intToRat : Prim .int .rat

/-- Meaning of a primitive operation (Lean's conventions: truncated subtraction on `ℕ`,
division by zero is zero, `Int.toNat` clamps negatives to `0`). -/
def Prim.eval : {a b : Ty} → Prim a b → a.denote → b.denote
  | _, _, .natAdd, x => x.1 + x.2
  | _, _, .natSub, x => x.1 - x.2
  | _, _, .natMul, x => x.1 * x.2
  | _, _, .natDiv, x => x.1 / x.2
  | _, _, .natMod, x => x.1 % x.2
  | _, _, .natLe, x => decide (x.1 ≤ x.2)
  | _, _, .natEq, x => decide (x.1 = x.2)
  | _, _, .intAdd, x => x.1 + x.2
  | _, _, .intSub, x => x.1 - x.2
  | _, _, .intMul, x => x.1 * x.2
  | _, _, .intDiv, x => x.1 / x.2
  | _, _, .intMod, x => x.1 % x.2
  | _, _, .intLe, x => decide (x.1 ≤ x.2)
  | _, _, .intEq, x => decide (x.1 = x.2)
  | _, _, .ratAdd, x => x.1 + x.2
  | _, _, .ratSub, x => x.1 - x.2
  | _, _, .ratMul, x => x.1 * x.2
  | _, _, .ratDiv, x => x.1 / x.2
  | _, _, .ratLe, x => decide (x.1 ≤ x.2)
  | _, _, .ratEq, x => decide (x.1 = x.2)
  | _, _, .ratFloor, q => ⌊q⌋
  | _, _, .ratNum, q => q.num
  | _, _, .ratDen, q => (q.den : ℕ)
  | _, _, .natToInt, m => (m : ℤ)
  | _, _, .intToNat, z => z.toNat
  | _, _, .intToRat, z => (z : ℚ)

/-! ### Canonical binary encodings -/

open Computability
/-- Binary digits of a natural number as `Computability.Γ'` symbols. -/
def natBits (m : ℕ) : List Γ' := (encodeNat m).map Γ'.bit
/-- Sign bit followed by the binary digits of `|z|`. -/
def intBits (z : ℤ) : List Γ' := Γ'.bit (decide (0 ≤ z)) :: natBits z.natAbs

/-- Canonical self-delimiting binary encoding of the values of each data type over
`Computability.Γ'`: every encoding is bracketed `bra … ket`, rationals are `bra num , den ket`,
pairs and lists concatenate the encodings of their parts. -/
def Ty.enc : (t : Ty) → t.denote → List Γ'
  | .unit, _ => [.bra, .ket]
  | .bool, b => [.bra, .bit b, .ket]
  | .nat, m => .bra :: natBits m ++ [.ket]
  | .int, z => .bra :: intBits z ++ [.ket]
  | .rat, q => .bra :: (intBits q.num ++ .comma :: natBits q.den) ++ [.ket]
  | .prod a b, x => .bra :: (a.enc x.1 ++ b.enc x.2) ++ [.ket]
  | .sum a _, .inl x => .bra :: .bit false :: a.enc x ++ [.ket]
  | .sum _ b, .inr y => .bra :: .bit true :: b.enc y ++ [.ket]
  | .list a, xs => .bra :: xs.flatMap a.enc ++ [.ket]

private lemma bits_append_inj {u v : List Bool} {c d : Γ'} {r s : List Γ'}
    (hc : ∀ b, c ≠ Γ'.bit b) (hd : ∀ b, d ≠ Γ'.bit b)
    (h : u.map Γ'.bit ++ c :: r = v.map Γ'.bit ++ d :: s) : u = v ∧ c = d ∧ r = s := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp at h; exact ⟨rfl, h⟩
    | cons b v => simp at h; exact absurd h.1 (hc b)
  | cons b u ih =>
    cases v with
    | nil => simp at h; exact absurd h.1.symm (hd b)
    | cons b' v =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Γ'.bit.injEq] at h
      obtain ⟨hu, hcd, hrs⟩ := ih h.2
      exact ⟨by rw [h.1, hu], hcd, hrs⟩

private lemma natBits_inj {m m' : ℕ} (h : natBits m = natBits m') : m = m' := by
  have h1 : encodeNat m = encodeNat m' :=
    List.map_injective_iff.mpr (fun _ _ hb => Γ'.bit.inj hb) h
  have h2 := congrArg decodeNat h1
  simpa [decode_encodeNat] using h2

private lemma Ty.enc_head (t : Ty) (x : t.denote) : ∃ l, t.enc x = .bra :: l := by
  cases t with
  | sum a b => cases x <;> exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

private theorem Ty.enc_append_inj : ∀ (t : Ty) (x y : t.denote) (r s : List Γ'),
    t.enc x ++ r = t.enc y ++ s → x = y ∧ r = s
  | .unit, _, _, r, s, h => by
      simp only [Ty.enc, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
  | .bool, x, y, r, s, h => by
      simp only [Ty.enc, List.cons_append, List.nil_append, List.cons.injEq, true_and,
        Γ'.bit.injEq] at h
      exact ⟨h.1, h.2⟩
  | .nat, x, y, r, s, h => by
      simp only [Ty.enc, natBits, List.cons_append, List.append_assoc, List.nil_append,
        List.cons.injEq, true_and] at h
      obtain ⟨hb, _, hr⟩ := bits_append_inj (by simp) (by simp) h
      exact ⟨natBits_inj (by unfold natBits; rw [hb]), hr⟩
  | .int, x, y, r, s, h => by
      simp only [Ty.enc, intBits, natBits, List.cons_append, List.append_assoc, List.nil_append,
        List.cons.injEq, true_and, Γ'.bit.injEq, decide_eq_decide] at h
      obtain ⟨hsign, hrest⟩ := h
      obtain ⟨hb, _, hr⟩ := bits_append_inj (by simp) (by simp) hrest
      have habs : x.natAbs = y.natAbs := natBits_inj (by unfold natBits; rw [hb])
      have hz : ∀ a b : ℤ, (0 ≤ a ↔ 0 ≤ b) → a.natAbs = b.natAbs → a = b := by
        intro a b h1 h2; omega
      exact ⟨hz x y hsign habs, hr⟩
  | .rat, x, y, r, s, h => by
      simp only [Ty.enc, intBits, natBits, List.cons_append, List.append_assoc, List.nil_append,
        List.cons.injEq, true_and, Γ'.bit.injEq, decide_eq_decide] at h
      obtain ⟨hsign, hrest⟩ := h
      obtain ⟨hb, _, hrest2⟩ := bits_append_inj (by simp) (by simp) hrest
      obtain ⟨hb2, _, hr⟩ := bits_append_inj (by simp) (by simp) hrest2
      have hnum : x.num = y.num := by
        have habs : x.num.natAbs = y.num.natAbs := natBits_inj (by unfold natBits; rw [hb])
        omega
      have hden : x.den = y.den := natBits_inj (by unfold natBits; rw [hb2])
      exact ⟨Rat.ext hnum hden, hr⟩
  | .prod a b, x, y, r, s, h => by
      simp only [Ty.enc, List.cons_append, List.append_assoc, List.nil_append,
        List.cons.injEq, true_and] at h
      obtain ⟨h1, h'⟩ := Ty.enc_append_inj a x.1 y.1 _ _ h
      obtain ⟨h2, h''⟩ := Ty.enc_append_inj b x.2 y.2 _ _ h'
      simp only [List.cons.injEq, true_and] at h''
      exact ⟨Prod.ext h1 h2, h''⟩
  | .sum a b, x, y, r, s, h => by
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          simp only [Ty.enc, List.cons_append, List.append_assoc, List.nil_append,
            List.cons.injEq, true_and] at h
          obtain ⟨h1, h'⟩ := Ty.enc_append_inj a x y _ _ h
          simp only [List.cons.injEq, true_and] at h'
          exact ⟨by rw [h1], h'⟩
        | inr y => simp [Ty.enc] at h
      | inr x =>
        cases y with
        | inl y => simp [Ty.enc] at h
        | inr y =>
          simp only [Ty.enc, List.cons_append, List.append_assoc, List.nil_append,
            List.cons.injEq, true_and] at h
          obtain ⟨h1, h'⟩ := Ty.enc_append_inj b x y _ _ h
          simp only [List.cons.injEq, true_and] at h'
          exact ⟨by rw [h1], h'⟩
  | .list a, xs, ys, r, s, h => by
      simp only [Ty.enc, List.cons_append, List.append_assoc, List.nil_append,
        List.cons.injEq, true_and] at h
      have key : ∀ (xs ys : List a.denote) (r s : List Γ'),
          xs.flatMap a.enc ++ Γ'.ket :: r = ys.flatMap a.enc ++ Γ'.ket :: s → xs = ys ∧ r = s := by
        intro xs
        induction xs with
        | nil =>
          intro ys r s h
          cases ys with
          | nil => simp only [List.flatMap_nil, List.nil_append, List.cons.injEq, true_and] at h
                   exact ⟨rfl, h⟩
          | cons y ys =>
            obtain ⟨l, hl⟩ := Ty.enc_head a y
            simp [hl] at h
        | cons x xs ih =>
          intro ys r s h
          cases ys with
          | nil =>
            obtain ⟨l, hl⟩ := Ty.enc_head a x
            simp [hl] at h
          | cons y ys =>
            simp only [List.flatMap_cons, List.append_assoc] at h
            obtain ⟨h1, h'⟩ := Ty.enc_append_inj a x y _ _ h
            obtain ⟨h2, h3⟩ := ih ys r s h'
            exact ⟨by rw [h1, h2], h3⟩
      exact key xs ys r s h

private lemma Ty.enc_injective (t : Ty) : Function.Injective t.enc := fun x y h =>
  (Ty.enc_append_inj t x y [] [] (by simpa using h)).1

/-- The canonical encoding of a data type as a Mathlib `FinEncoding` (over the alphabet
`Computability.Γ'`). -/
noncomputable def Ty.finEncoding (t : Ty) : FinEncoding t.denote where
  Γ := Γ'
  encode := t.enc
  decode := fun l => open Classical in if h : ∃ x, t.enc x = l then some h.choose else none
  decode_encode := fun x => by
    have h : ∃ y, t.enc y = t.enc x := ⟨x, rfl⟩
    simp only [h, ↓reduceDIte]
    exact congrArg some (Ty.enc_injective t h.choose_spec)
  ΓFin := inferInstance

/-! ### Programs -/

/-- Programs of the cost language: finite syntax trees. `ext` calls an external function
together with a certificate that it is computable in polynomial time by a Mathlib `TM2`
machine. -/
inductive Prog : Ty → Ty → Type 1 where
  | id {a : Ty} : Prog a a
  | comp {a b c : Ty} : Prog a b → Prog b c → Prog a c
  | const {a b : Ty} (v : b.denote) : Prog a b
  | fst {a b : Ty} : Prog (.prod a b) a
  | snd {a b : Ty} : Prog (.prod a b) b
  | pair {a b c : Ty} : Prog a b → Prog a c → Prog a (.prod b c)
  | inl {a b : Ty} : Prog a (.sum a b)
  | inr {a b : Ty} : Prog b (.sum a b)
  /-- Case analysis on a sum, keeping a context `c`. -/
  | caseSum {a b c d : Ty} : Prog (.prod a c) d → Prog (.prod b c) d → Prog (.prod (.sum a b) c) d
  /-- `if b then t else e`, keeping a context `a`. -/
  | ite {a b : Ty} : Prog a b → Prog a b → Prog (.prod .bool a) b
  | nil {a b : Ty} : Prog a (.list b)
  | cons {a : Ty} : Prog (.prod a (.list a)) (.list a)
  /-- Case analysis on a list, keeping a context `c`. -/
  | caseList {e c d : Ty} : Prog c d → Prog (.prod (.prod e (.list e)) c) d →
      Prog (.prod (.list e) c) d
  /-- Left fold of a step over a list. -/
  | foldl {s e : Ty} : Prog (.prod s e) s → Prog (.prod s (.list e)) s
  /-- Iterate a step a given number of times. -/
  | iter {s : Ty} : Prog s s → Prog (.prod s .nat) s
  | prim {a b : Ty} : Prim a b → Prog a b
  /-- Uniform draw from `{0, …, k-1}` (`0` if `k = 0`). -/
  | uniform : Prog .nat .nat
  /-- Call an external function `f`, certified to run in polynomial time on a Turing machine with
  respect to the canonical encodings of its argument and result types. -/
  | ext {a b : Ty} (f : a.denote → b.denote)
      (tm : Turing.TM2ComputableInPolyTime a.finEncoding b.finEncoding f) : Prog a b

/-! ### Cost-annotated distributions -/

/-- A finitely-described random outcome together with its accumulated cost. -/
abbrev CostDist (α : Type) : Type := PMF (α × ℕ)

/-- Deterministic outcome `a` with cost `c`. -/
noncomputable def CostDist.ret {α : Type} (a : α) (c : ℕ) : CostDist α :=
  PMF.pure (a, c)

/-- Sequential composition, adding costs. -/
noncomputable def CostDist.bind {α β : Type} (p : CostDist α) (f : α → CostDist β) :
    CostDist β :=
  PMF.bind p fun x => PMF.map (fun y : β × ℕ => (y.1, x.2 + y.2)) (f x.1)

/-- Add a cost `c` to every outcome. -/
noncomputable def CostDist.charge {α β : Type} (c : ℕ) (p : CostDist α) (g : α → β) :
    CostDist β :=
  PMF.map (fun y : α × ℕ => (g y.1, c + y.2)) p

/-- Output law (forgetting costs). -/
noncomputable def CostDist.law {α : Type} (p : CostDist α) : PMF α :=
  PMF.map Prod.fst p

/-- Expected cost. -/
noncomputable def CostDist.expCost {α : Type} (p : CostDist α) : ℝ≥0∞ :=
  ∑' x : α × ℕ, p x * (x.2 : ℝ≥0∞)

/-- Uniform distribution on `{0, …, k-1}` (`0` if `k = 0`). -/
noncomputable def uniformNat (k : ℕ) : PMF ℕ :=
  if h : 0 < k then
    letI : Nonempty (Fin k) := ⟨⟨0, h⟩⟩
    PMF.map (fun i : Fin k => (i : ℕ)) (PMF.uniformOfFintype (Fin k))
  else PMF.pure 0

/-- Left fold of a cost-annotated step, charging `1` per list cell. -/
noncomputable def runFoldl {s e : Type} (g : s × e → CostDist s) : s → List e → CostDist s
  | st, [] => CostDist.ret st 1
  | st, x :: xs => CostDist.bind (g (st, x)) fun st' =>
      CostDist.charge 1 (runFoldl g st' xs) id

/-- Iteration of a cost-annotated step, charging `1` per iteration. -/
noncomputable def runIter {s : Type} (g : s → CostDist s) : s → ℕ → CostDist s
  | st, 0 => CostDist.ret st 1
  | st, k + 1 => CostDist.bind (g st) fun st' => CostDist.charge 1 (runIter g st' k) id

/-- Exact output law and cost of a program on an input. -/
noncomputable def Prog.run : {a b : Ty} → Prog a b → a.denote → CostDist b.denote
  | _, _, .id, x => CostDist.ret x 1
  | _, _, .comp p q, x => CostDist.bind (p.run x) fun y => CostDist.charge 1 (q.run y) _root_.id
  | _, b, .const v, _ => CostDist.ret v (b.size v + 1)
  | _, _, .fst, x => CostDist.ret x.1 1
  | _, _, .snd, x => CostDist.ret x.2 1
  | _, _, .pair p q, x =>
      CostDist.bind (p.run x) fun y => CostDist.charge 1 (q.run x) fun z => (y, z)
  | _, _, .inl, x => CostDist.ret (Sum.inl x) 1
  | _, _, .inr, x => CostDist.ret (Sum.inr x) 1
  | _, _, .caseSum p q, x =>
      match x with
      | (Sum.inl y, c) => CostDist.charge 1 (p.run (y, c)) _root_.id
      | (Sum.inr y, c) => CostDist.charge 1 (q.run (y, c)) _root_.id
  | _, _, .ite p q, x =>
      if x.1 then CostDist.charge 1 (p.run x.2) _root_.id else CostDist.charge 1 (q.run x.2) _root_.id
  | _, _, .nil, _ => CostDist.ret [] 1
  | _, _, .cons, x => CostDist.ret (x.1 :: x.2) 1
  | _, _, .caseList p q, x =>
      match x with
      | ([], c) => CostDist.charge 1 (p.run c) _root_.id
      | (y :: ys, c) => CostDist.charge 1 (q.run ((y, ys), c)) _root_.id
  | _, _, .foldl p, x => runFoldl (fun y => p.run y) x.1 x.2
  | _, _, .iter p, x => runIter (fun y => p.run y) x.1 x.2
  | a, _, .prim o, x => CostDist.ret (o.eval x) ((a.size x + 1) ^ 2)
  | _, _, .uniform, k => PMF.map (fun m : ℕ => (m, (Nat.size k + 1) ^ 2)) (uniformNat k)
  | a, _, .ext f tm, x => CostDist.ret (f x) (tm.time.eval (a.enc x).length + 1)

/-- The program `p` deterministically computes `f`, with cost and output bit size both at most
`T (size x)` on every argument `x`. -/
def Prog.Computes {a b : Ty} (p : Prog a b) (f : a.denote → b.denote) (T : ℕ → ℕ) : Prop :=
  ∀ x : a.denote, ∃ c : ℕ, p.run x = PMF.pure (f x, c) ∧ c ≤ T (a.size x) ∧ b.size (f x) ≤ T (a.size x)

/-! ### Rational inputs -/

/-- A rational online arrival offering nonnegative rational weights to the offline vertices
`Fin n`. -/
@[ext]
structure RatArrival (n : ℕ) where
  weight : Fin n → ℚ
  weight_nonneg : ∀ i, 0 ≤ weight i

/-- Embed a rational arrival as a real `Arrival n`. -/
def RatArrival.toArrival {n : ℕ} (a : RatArrival n) : Arrival n where
  weight i := (a.weight i : ℝ)
  weight_nonneg i := Rat.cast_nonneg.mpr (a.weight_nonneg i)

/-- The weights of a rational arrival as a list `[w_0, …, w_{n-1}]`. -/
def RatArrival.weights {n : ℕ} (a : RatArrival n) : List ℚ :=
  List.ofFn a.weight

/-- Bit size of a rational input: `n`, the number of arrivals, and the bit sizes of all
weights (plus one, so that it is positive). -/
def inputBitSize (n : ℕ) (input : List (RatArrival n)) : ℕ :=
  n + input.length + (input.map fun a => ∑ i : Fin n, ratBits (a.weight i)).sum + 1

/-- The rational arrival underlying a real arrival, if all its weights are rational. -/
noncomputable def ratArrivalOfArrival? {n : ℕ} (a : Arrival n) : Option (RatArrival n) :=
  open Classical in
  if h : ∀ i : Fin n, ∃ q : ℚ, (q : ℝ) = a.weight i then
    some
      { weight := fun i => Classical.choose (h i)
        weight_nonneg := fun i => by
          have hq : ((Classical.choose (h i) : ℚ) : ℝ) = a.weight i :=
            Classical.choose_spec (h i)
          exact Rat.cast_nonneg.mp (hq ▸ a.weight_nonneg i) }
  else none

/-- The rational arrivals underlying a list of real arrivals, if all of them are rational. -/
noncomputable def ratHistoryOfList? {n : ℕ} : List (Arrival n) → Option (List (RatArrival n))
  | [] => some []
  | a :: rest =>
      match ratArrivalOfArrival? a, ratHistoryOfList? rest with
      | some aq, some rqs => some (aq :: rqs)
      | _, _ => none

/-! ### Online programs -/

/-- Decision type: `inl ()` discards the arrival, `inr i` assigns it to offline vertex `i`. -/
abbrev decisionTy : Ty := .sum .unit .nat

/-- An online algorithm in the cost language: a memory type, an initialization from `n`, and a
step receiving the memory and the weights of the current arrival and returning a decision and the
new memory. -/
structure OnlineProg where
  Mem : Ty
  init : Prog .nat Mem
  step : Prog (.prod Mem (.list .rat)) (.prod decisionTy Mem)

/-- Decode a decision for offline vertex set `Fin n` (out-of-range indices discard). -/
def decodeDecision (n : ℕ) : decisionTy.denote → Option (Fin n)
  | Sum.inl _ => none
  | Sum.inr i => if h : i < n then some ⟨i, h⟩ else none

/-- Run an online program on a rational input sequence: initialize from `n`, then feed the
arrivals one by one. Returns the decisions and the total cost. -/
noncomputable def OnlineProg.runInput (P : OnlineProg) (n : ℕ) (input : List (RatArrival n)) :
    CostDist (List (Option (Fin n))) :=
  CostDist.bind (P.init.run n) fun mem0 =>
    CostDist.charge 0
      (runFoldl (s := P.Mem.denote × List (Option (Fin n))) (e := RatArrival n)
        (fun x => CostDist.bind (P.step.run (x.1.1, x.2.weights)) fun out =>
          CostDist.ret (out.2, x.1.2 ++ [decodeDecision n out.1]) 0)
        (mem0, []) input)
      Prod.snd

/-- Expected total cost of an online program on a rational input. -/
noncomputable def OnlineProg.expectedCost (P : OnlineProg) (n : ℕ)
    (input : List (RatArrival n)) : ℝ≥0∞ :=
  (P.runInput n input).expCost

/-- Type synonym carrying the discrete σ-algebra. -/
def Discrete (α : Type) : Type := α

instance (α : Type) : MeasurableSpace (Discrete α) := ⊤

instance (α : Type) : MeasurableSingletonClass (Discrete α) :=
  ⟨fun _ => trivial⟩

/-- Law of one step on memory `mem` and arrival weights `ws`. -/
noncomputable def OnlineProg.stepLaw (P : OnlineProg) (key : P.Mem.denote × List ℚ) :
    PMF (Discrete (decisionTy.denote × P.Mem.denote)) :=
  (P.step.run key).law

/-- Sample space of the induced randomized online algorithm: an initial memory, and for every
arrival index `t` and every possible (memory, arrival) pair an independent sample of the step. -/
abbrev OnlineProg.Omega (P : OnlineProg) : Type :=
  Discrete P.Mem.denote ×
    (ℕ → (P.Mem.denote × List ℚ) → Discrete (decisionTy.denote × P.Mem.denote))

/-- Product probability measure on `P.Omega`: the initialization law times independent copies of
all step laws. -/
noncomputable def OnlineProg.measure (P : OnlineProg) (n : ℕ) : Measure P.Omega :=
  (((P.init.run n).law.map id : PMF (Discrete P.Mem.denote))).toMeasure.prod
    (Measure.infinitePi fun _ : ℕ =>
      Measure.infinitePi fun key : P.Mem.denote × List ℚ => (P.stepLaw key).toMeasure)

/-- Memory after feeding the rational arrivals `hist` (from arrival index `t` on). -/
def OnlineProg.memAfter (P : OnlineProg) {n : ℕ} (ω : P.Omega) :
    ℕ → P.Mem.denote → List (RatArrival n) → P.Mem.denote
  | _, mem, [] => mem
  | t, mem, a :: rest => P.memAfter ω (t + 1) (ω.2 t (mem, a.weights)).2 rest

/-- Decision of the induced algorithm on rational past arrivals `hist` and current arrival `a`. -/
def OnlineProg.ratAssign (P : OnlineProg) {n : ℕ} (ω : P.Omega)
    (hist : List (RatArrival n)) (a : RatArrival n) : Option (Fin n) :=
  decodeDecision n (ω.2 hist.length (P.memAfter ω 0 ω.1 hist, a.weights)).1

private lemma measurableSet_step_eq (P : OnlineProg) (t : ℕ) (key : P.Mem.denote × List ℚ)
    (o : decisionTy.denote × P.Mem.denote) :
    MeasurableSet {ω : P.Omega | ω.2 t key = o} := by
  have hmeas : Measurable (fun ω : P.Omega => ω.2 t key) :=
    (measurable_pi_apply key).comp ((measurable_pi_apply t).comp measurable_snd)
  exact hmeas (measurableSet_singleton (show Discrete _ from o))

private lemma measurableSet_memAfter_eq (P : OnlineProg) {n : ℕ} (hist : List (RatArrival n)) :
    ∀ (t : ℕ) (mem m : P.Mem.denote), MeasurableSet {ω : P.Omega | P.memAfter ω t mem hist = m} := by
  letI := P.Mem.encodable
  letI := decisionTy.encodable
  induction hist with
  | nil =>
    intro t mem m
    simp only [OnlineProg.memAfter]
    exact MeasurableSet.const _
  | cons a rest ih =>
    intro t mem m
    have heq : {ω : P.Omega | P.memAfter ω t mem (a :: rest) = m} =
        ⋃ o : decisionTy.denote × P.Mem.denote,
          {ω : P.Omega | ω.2 t (mem, a.weights) = o} ∩
            {ω : P.Omega | P.memAfter ω (t + 1) o.2 rest = m} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, OnlineProg.memAfter]
      constructor
      · intro h
        exact ⟨ω.2 t (mem, a.weights), rfl, h⟩
      · rintro ⟨o, ho, h⟩
        rw [ho]
        exact h
    rw [heq]
    exact MeasurableSet.iUnion fun o =>
      (measurableSet_step_eq P t _ o).inter (ih (t + 1) o.2 m)

private lemma measurableSet_ratAssign_eq (P : OnlineProg) {n : ℕ} (hist : List (RatArrival n))
    (a : RatArrival n) (c : Option (Fin n)) :
    MeasurableSet {ω : P.Omega | P.ratAssign ω hist a = c} := by
  letI := P.Mem.encodable
  letI := decisionTy.encodable
  have heq : {ω : P.Omega | P.ratAssign ω hist a = c} =
      ⋃ (m0 : P.Mem.denote) (m : P.Mem.denote) (o : decisionTy.denote × P.Mem.denote),
        ({ω : P.Omega | ω.1 = m0} ∩ {ω : P.Omega | P.memAfter ω 0 m0 hist = m}) ∩
          ({ω : P.Omega | ω.2 hist.length (m, a.weights) = o} ∩
            {_ω : P.Omega | decodeDecision n o.1 = c}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, OnlineProg.ratAssign]
    constructor
    · intro h
      exact ⟨ω.1, _, _, ⟨rfl, rfl⟩, rfl, h⟩
    · rintro ⟨m0, m, o, ⟨h0, hm⟩, ho, hc⟩
      subst h0
      rw [hm, ho]
      exact hc
  rw [heq]
  refine MeasurableSet.iUnion fun m0 => MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun o => ?_
  refine MeasurableSet.inter (MeasurableSet.inter ?_ (measurableSet_memAfter_eq P hist 0 m0 m))
    (MeasurableSet.inter (measurableSet_step_eq P _ _ o) (MeasurableSet.const _))
  exact measurable_fst (measurableSet_singleton (show Discrete _ from m0))

/-- Decision of the induced algorithm on arbitrary real arrivals: run the program if the whole
history and the current arrival are rational, discard otherwise. -/
noncomputable def OnlineProg.assign (P : OnlineProg) {n : ℕ} (ω : P.Omega)
    (history : List (Arrival n)) (a : Arrival n) : Option (Fin n) :=
  match ratHistoryOfList? history, ratArrivalOfArrival? a with
  | some hq, some aq => P.ratAssign ω hq aq
  | _, _ => none

/-- The randomized online algorithm (in the sense of `UL.Def.def_2_problem`) induced by an online
program: the sample space carries an initial memory and independent samples of every step law, so
that each step of the program uses fresh randomness with exactly its law. -/
noncomputable def OnlineProg.toAlg (P : OnlineProg) (n : ℕ) : RandomizedOnlineAlgorithm n where
  Ω := P.Omega
  μ := P.measure n
  isProbabilityMeasure := by
    unfold OnlineProg.measure
    infer_instance
  assign ω history a := P.assign ω history a
  measurable_assign history a c := by
    unfold OnlineProg.assign
    cases ratHistoryOfList? history with
    | none =>
        by_cases hc : (none : Option (Fin n)) = c <;> simp [hc]
    | some hq =>
        cases ratArrivalOfArrival? a with
        | none =>
            by_cases hc : (none : Option (Fin n)) = c <;> simp [hc]
        | some aq =>
            exact measurableSet_ratAssign_eq P hq aq c

end CostModel

end UL
