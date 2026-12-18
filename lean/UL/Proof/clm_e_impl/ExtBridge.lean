import UL.Def.def_cost_model
import UL.Proof.clm_d_finite_lp.Race4.PolySolve
set_option autoImplicit false

/-! Bridge from the polynomial-time library `Poly` of `UL/Proof/clm_d_finite_lp/Race4` (which
certifies the Appendix D linear-programming step) to the cost language: every `Poly` function
between basic data types is computed by a program of polynomial cost and output size. -/

namespace UL.Proof_clm_e_impl

open Computability Turing UL.CostModel
open UL.Proof_clm_d_finite_lp.Race4

/-- The canonical encoding of the cost language agrees with the bracketed encoding `PEnc`. -/
class Aligned (t : Ty) [PEnc t.denote] : Prop where
  enc_eq : ∀ x : t.denote, t.enc x = PEnc.enc x

instance : Aligned .unit := ⟨fun _ => rfl⟩
instance : Aligned .bool := ⟨fun _ => rfl⟩
instance : Aligned .nat := ⟨fun _ => rfl⟩
instance : Aligned .int := ⟨fun _ => rfl⟩
instance : Aligned .rat := ⟨fun q => by
  change _ = ClmDFiniteLP.encodeRat q
  simp [Ty.enc, ClmDFiniteLP.encodeRat, intBits, natBits, ClmDFiniteLP.encodeInt,
    ClmDFiniteLP.encodeNatΓ', List.append_assoc]⟩
instance {a b : Ty} [PEnc a.denote] [PEnc b.denote] [Aligned a] [Aligned b] :
    Aligned (.prod a b) := ⟨fun x => by
  change _ = Γ'.bra :: (PEnc.enc x.1 ++ PEnc.enc x.2) ++ [Γ'.ket]
  simp only [Ty.enc, Aligned.enc_eq]⟩
instance {a : Ty} [PEnc a.denote] [Aligned a] : Aligned (.list a) := ⟨fun xs => by
  change _ = Γ'.bra :: List.flatMap PEnc.enc xs ++ [Γ'.ket]
  have h : a.enc = PEnc.enc := funext Aligned.enc_eq
  simp only [Ty.enc, h]⟩

/-- A `Poly` function is computed in polynomial time by a Mathlib `TM2` machine on the canonical
encodings of the cost language. -/
theorem toCanonicalTM2 {a b : Ty} [PEnc a.denote] [PEnc b.denote] [Aligned a] [Aligned b]
    (f : a.denote → b.denote) (hf : Poly f) :
    Nonempty (TM2ComputableInPolyTime a.finEncoding b.finEncoding f) := by
  obtain ⟨m, c, P, hex⟩ := hf
  refine cmd_tm2ComputableInPolyTime a.finEncoding b.finEncoding rfl rfl f c 0 0 P fun x => ?_
  have hcast : (cast rfl : Γ' → Γ') = _root_.id := funext fun _ => rfl
  have h1 : (a.finEncoding.encode x).map (cast rfl) = PEnc.enc x := by
    rw [hcast, List.map_id]; exact Aligned.enc_eq x
  have h2 : (b.finEncoding.encode (f x)).map (cast rfl) = PEnc.enc (f x) := by
    rw [hcast, List.map_id]; exact Aligned.enc_eq (f x)
  have hlen : (a.finEncoding.encode x).length = (PEnc.enc x).length :=
    congrArg List.length (Aligned.enc_eq x)
  rw [h1, h2, hlen]
  exact hex x

/-! ### Encoding length versus bit size -/

lemma natBits_length (m : ℕ) : (natBits m).length = Nat.size m := by
  have h := enc_nat_length m
  have h2 : (PEnc.enc m).length = (natBits m).length + 2 := by
    change (Γ'.bra :: ClmDFiniteLP.encodeNatΓ' m ++ [Γ'.ket]).length = _
    simp [natBits, ClmDFiniteLP.encodeNatΓ']
  omega

lemma size_le_log2 (m : ℕ) : Nat.size m ≤ Nat.log2 m + 1 := by
  rw [Nat.size_le, Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by norm_num) m

lemma log2_le_size (m : ℕ) : Nat.log2 m ≤ Nat.size m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h : 2 ^ Nat.log2 m ≤ m := by
      rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 hm.ne'
    exact (Nat.lt_size.mpr h).le

/-- The canonical encoding has length at most linear in the bit size. -/
lemma enc_length_le : ∀ (t : Ty) (x : t.denote), (t.enc x).length + 2 ≤ 5 * t.size x
  | .unit, _ => by simp [Ty.enc, Ty.size]
  | .bool, _ => by simp [Ty.enc, Ty.size]
  | .nat, m => by
      simp only [Ty.enc, Ty.size, List.length_cons, List.length_append, natBits_length,
        List.length_nil]
      omega
  | .int, z => by
      simp only [Ty.enc, Ty.size, intBits, List.length_cons, List.length_append, natBits_length,
        List.length_nil]
      omega
  | .rat, q => by
      have h1 := size_le_log2 q.num.natAbs
      have h2 := size_le_log2 q.den
      simp only [Ty.enc, Ty.size, intBits, ratBits, List.length_cons, List.length_append,
        natBits_length, List.length_nil]
      omega
  | .prod a b, x => by
      have h1 := enc_length_le a x.1
      have h2 := enc_length_le b x.2
      simp only [Ty.enc, Ty.size, List.length_cons, List.length_append, List.length_nil]
      omega
  | .sum a _, .inl x => by
      have h1 := enc_length_le a x
      simp only [Ty.enc, Ty.size, List.length_cons, List.length_append, List.length_nil]
      omega
  | .sum _ b, .inr y => by
      have h1 := enc_length_le b y
      simp only [Ty.enc, Ty.size, List.length_cons, List.length_append, List.length_nil]
      omega
  | .list a, xs => by
      have hsum : (xs.flatMap a.enc).length ≤ 5 * (xs.map a.size).sum := by
        induction xs with
        | nil => simp
        | cons x xs ih =>
          have h1 := enc_length_le a x
          simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
          omega
      simp only [Ty.enc, Ty.size, List.length_cons, List.length_append, List.length_nil]
      omega

/-- The bit size is at most the length of the canonical encoding. -/
lemma size_lt_enc : ∀ (t : Ty) (x : t.denote), t.size x + 1 ≤ (t.enc x).length
  | .unit, _ => by simp [Ty.enc, Ty.size]
  | .bool, _ => by simp [Ty.enc, Ty.size]
  | .nat, m => by
      simp only [Ty.enc, Ty.size, List.length_cons, List.length_append, natBits_length,
        List.length_nil]
      omega
  | .int, z => by
      simp only [Ty.enc, Ty.size, intBits, List.length_cons, List.length_append, natBits_length,
        List.length_nil]
      omega
  | .rat, q => by
      have h1 := log2_le_size q.num.natAbs
      have h2 := log2_le_size q.den
      simp only [Ty.enc, Ty.size, intBits, ratBits, List.length_cons, List.length_append,
        natBits_length, List.length_nil]
      omega
  | .prod a b, x => by
      have h1 := size_lt_enc a x.1
      have h2 := size_lt_enc b x.2
      simp only [Ty.enc, Ty.size, List.length_cons, List.length_append, List.length_nil]
      omega
  | .sum a _, .inl x => by
      have h1 := size_lt_enc a x
      simp only [Ty.enc, Ty.size, List.length_cons, List.length_append, List.length_nil]
      omega
  | .sum _ b, .inr y => by
      have h1 := size_lt_enc b y
      simp only [Ty.enc, Ty.size, List.length_cons, List.length_append, List.length_nil]
      omega
  | .list a, xs => by
      have hsum : (xs.map a.size).sum + xs.length ≤ (xs.flatMap a.enc).length := by
        induction xs with
        | nil => simp
        | cons x xs ih =>
          have h1 := size_lt_enc a x
          simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
            List.length_cons]
          omega
      simp only [Ty.enc, Ty.size, List.length_cons, List.length_append, List.length_nil]
      omega

/-- A polynomial over `ℕ` is bounded by `C (s + 1) ^ k` on arguments `≤ 5 s`. -/
lemma poly_le_pow (P : Polynomial ℕ) :
    ∃ C k : ℕ, ∀ s t : ℕ, t ≤ 5 * s → P.eval t + 1 ≤ C * (s + 1) ^ k := by
  refine ⟨(∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * 5 ^ i) + 1, P.natDegree, ?_⟩
  intro s t ht
  have hmono : P.eval t ≤ P.eval (5 * (s + 1)) := poly_eval_mono P (by omega)
  have hsum : P.eval (5 * (s + 1)) ≤
      (∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * 5 ^ i) * (s + 1) ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ P.natDegree := by simp at hi; omega
    rw [mul_pow, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hi')
  have h1 : 1 ≤ (s + 1) ^ P.natDegree := Nat.one_le_pow _ _ (by omega)
  rw [add_mul, one_mul]
  omega

/-- Every `Poly` function between basic data types is computed by a cost-language program with
polynomial cost and output size. -/
theorem poly_computes {a b : Ty} [PEnc a.denote] [PEnc b.denote] [Aligned a] [Aligned b]
    (f : a.denote → b.denote) (hf : Poly f) :
    ∃ (p : Prog a b) (C k : ℕ), p.Computes f (fun s => C * (s + 1) ^ k) := by
  obtain ⟨tm⟩ := toCanonicalTM2 f hf
  obtain ⟨Q, hQ⟩ := hf.size_bound
  obtain ⟨C, k, hCk⟩ := poly_le_pow (tm.time + Q)
  refine ⟨Prog.ext f tm, C, k, fun x => ⟨tm.time.eval (a.enc x).length + 1, rfl, ?_, ?_⟩⟩
  all_goals
    have h := enc_length_le a x
    have hb := hCk (a.size x) (a.enc x).length (by omega)
    rw [Polynomial.eval_add] at hb
  · exact (by omega : tm.time.eval (a.enc x).length + 1 ≤ C * (a.size x + 1) ^ k)
  · have h1 := size_lt_enc b (f x)
    have h2 := hQ x
    rw [← Aligned.enc_eq (t := b), ← Aligned.enc_eq (t := a)] at h2
    exact (by omega : b.size (f x) ≤ C * (a.size x + 1) ^ k)

/-- The verified Appendix D linear-programming step of `clm_d_finite_lp`, as a cost-language
program of polynomial cost: no cited LP theorem is involved. -/
theorem solveList_computes (rules : List ClmDFiniteLP.RegionRule) :
    ∃ (p : Prog (.list .rat) (.list .rat)) (C k : ℕ),
      p.Computes (ReducedLP.solveList rules) (fun s => C * (s + 1) ^ k) :=
  poly_computes (a := .list .rat) (b := .list .rat) _ (poly_solveList rules)

end UL.Proof_clm_e_impl
