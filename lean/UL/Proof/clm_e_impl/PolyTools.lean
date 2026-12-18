import UL.Proof.clm_e_impl.EstData
set_option autoImplicit false

/-! `Poly` proofs for maxima, products, binary sizes and powers of two, and the estimator's
potentials. -/

namespace UL.Proof_clm_d_finite_lp.Race4

open UL.Proof_clm_e_impl

section
variable {α : Type} [PEnc α]

lemma Poly.p_maxFrom {x : α → ℚ} {l : α → List ℚ} (hx : Poly x) (hl : Poly l) :
    Poly fun a => maxFrom (x a) (l a) := by
  have hraw : Poly fun p : ℚ × List ℚ => maxFrom p.1 p.2 := by
    refine Poly.foldl_raw (step := fun p : ℚ × ℚ => max p.1 p.2) (Poly.fst.rat_max Poly.snd)
      Poly.fst Poly.snd Polynomial.X fun a k _ => ?_
    rw [Polynomial.eval_X, enc_prod_length]
    obtain ⟨-, h⟩ := maxFrom_spec (a.2.take k) a.1
    change (PEnc.enc (maxFrom a.1 (a.2.take k))).length ≤ _
    rcases h with h | h
    · rw [h]; omega
    · have := enc_list_mem_le (List.mem_of_mem_take h); omega
  exact hraw.comp (hx.prod_mk hl)

lemma size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

lemma Poly.p_natProd {l : α → List ℕ} (hl : Poly l) : Poly fun a => (l a).prod := by
  have hfl : ∀ (l : List ℕ) (x : ℕ), l.foldl (fun a b => a * b) x = x * l.prod := by
    intro l; induction l with
    | nil => simp
    | cons y l ih => intro x; rw [List.foldl_cons, ih, List.prod_cons, mul_assoc]
  have hsz : ∀ l : List ℕ, l.prod.size ≤ (PEnc.enc l).length := by
    intro l
    have h1 : l.prod.size ≤ (l.map fun x => (PEnc.enc x).length).sum + 1 := by
      induction l with
      | nil => simp
      | cons y l ih =>
        rw [List.prod_cons, List.map_cons, List.sum_cons]
        have := size_mul_le y l.prod
        have h2 := enc_nat_length y
        omega
    rw [enc_list_length]; omega
  have hraw : Poly fun l : List ℕ => l.foldl (fun a b => a * b) 1 := by
    refine Poly.foldl_raw (step := fun p : ℕ × ℕ => p.1 * p.2) (Poly.fst.nat_mul Poly.snd)
      (Poly.const 1) Poly.id (Polynomial.X + Polynomial.C 2) fun l k _ => ?_
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    change (PEnc.enc ((l.take k).foldl (fun a b => a * b) 1)).length ≤ _
    rw [hfl, one_mul, enc_nat_length]
    have h1 := hsz (l.take k)
    have h2 : (PEnc.enc (l.take k)).length ≤ (PEnc.enc l).length := by
      rw [enc_list_length, enc_list_length]
      conv_rhs => rw [← List.take_append_drop k l, List.map_append, List.sum_append]
      omega
    omega
  exact (hraw.comp hl).congr fun a => by change (l a).foldl _ 1 = _; rw [hfl, one_mul]

lemma encodeNat_len2 (n : ℕ) : (Computability.encodeNat n).length = n.size := by
  have h := enc_nat_length n
  have h2 : (PEnc.enc n).length = (Computability.encodeNat n).length + 2 := by
    change (Computability.Γ'.bra :: ClmDFiniteLP.encodeNatΓ' n ++ [Computability.Γ'.ket]).length = _
    simp [ClmDFiniteLP.encodeNatΓ']
  omega

/-- Binary size. -/
lemma Poly.p_size {f : α → ℕ} (hf : Poly f) : Poly fun a => (f a).size :=
  (Poly.natToBits.comp hf).list_length.congr fun a => encodeNat_len2 (f a)

lemma ofBits_replicate (k : ℕ) : ofBits (List.replicate k false ++ [true]) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, pow_succ, ← ih]
    simp only [ofBits]
    simp [Nat.mul_comm]

/-- `2 ^ size`. -/
lemma Poly.p_twoPowSize {f : α → ℕ} (hf : Poly f) : Poly fun a => 2 ^ (f a).size := by
  refine (Poly.bitsToNat.comp ((Poly.map (f := fun _ : α × Bool => false) (Poly.const false)
    (Poly.natToBits.comp hf)).append' (Poly.const [true]))).congr fun a => ?_
  rw [← encodeNat_len2, ← ofBits_replicate]
  congr 2
  exact List.eq_replicate_iff.2 ⟨by simp, by simp⟩

/-! ### Estimator pieces -/

lemma Poly.p_getDc {l : List ℚ} {i : α → ℕ} (hi : Poly i) : Poly fun a => l.getD (i a) 0 :=
  Poly.list_getD (Poly.const l) hi (Poly.const 0)

lemma Poly.p_interpL {g : α → List ℚ} {q : α → ℚ} (hg : Poly g) (hq : Poly q) :
    Poly fun a => interpL (g a) (q a) := by
  have hg' : Poly fun p : α × ℕ => g p.1 := hg.comp Poly.fst
  have hq' : Poly fun p : α × ℕ => q p.1 := hq.comp Poly.fst
  have hj : Poly fun p : α × ℕ => p.2 := Poly.snd
  have hj1 := hj.nat_add (Poly.const 1)
  have hk0 := Poly.p_getDc (l := knotsL) hj
  have hk1 := Poly.p_getDc (l := knotsL) hj1
  have hr := (hq'.rat_sub hk0).rat_div (hk1.rat_sub hk0)
  have hterm : Poly fun p : α × ℕ =>
      if knotsL.getD p.2 0 ≤ q p.1 ∧ q p.1 < knotsL.getD (p.2 + 1) 0 then
        (1 - (q p.1 - knotsL.getD p.2 0) / (knotsL.getD (p.2 + 1) 0 - knotsL.getD p.2 0)) *
          (g p.1).getD p.2 0 + (q p.1 - knotsL.getD p.2 0) /
            (knotsL.getD (p.2 + 1) 0 - knotsL.getD p.2 0) * (g p.1).getD (p.2 + 1) 0
      else 0 :=
    Poly.ite_prop (((hk0.rat_le hq').bool_and (hq'.rat_lt hk1)).congr fun p => by simp)
      ((((Poly.const 1).rat_sub hr).rat_mul (hg'.list_getD hj (Poly.const 0))).rat_add
        (hr.rat_mul (hg'.list_getD hj1 (Poly.const 0)))) (Poly.const 0)
  exact Poly.ite_prop (hq.rat_le (Poly.const _)) (hg.list_getD (Poly.const 0) (Poly.const 0))
    (Poly.ite_prop ((Poly.const _).rat_le hq) (hg.list_getD (Poly.const 11) (Poly.const 0))
      (Poly.sum_map hterm (Poly.const (List.range 11))))

lemma Poly.p_tabL {τ e : α → ℕ} {q v : α → ℚ} (hτ : Poly τ) (he : Poly e) (hq : Poly q)
    (hv : Poly v) : Poly fun a => tabL (τ a) (e a) (q a) (v a) := by
  have hrow : Poly fun p : α × ℕ => tableL.getD (p.2 * 8 + τ p.1 * 2 + e p.1) [] :=
    Poly.list_getD (Poly.const tableL)
      (((Poly.snd.nat_mul (Poly.const 8)).nat_add ((hτ.comp Poly.fst).nat_mul (Poly.const 2))).nat_add
        (he.comp Poly.fst)) (Poly.const [])
  exact Poly.p_interpL (Poly.map (f := fun p : α × ℕ =>
    evalL (tableL.getD (p.2 * 8 + τ p.1 * 2 + e p.1) []) (v p.1))
    (Poly.p_evalL hrow (hv.comp Poly.fst)) (Poly.const (List.range 12))) hq

lemma Poly.p_readL {st : α → SimD} {i : α → ℕ} {u : α → ℚ} (hs : Poly st) (hi : Poly i)
    (hu : Poly u) : Poly fun a => readL (st a) (i a) (u a) := by
  have hb : Poly fun a => ((st a).2.getD (i a) (0, [])).2 :=
    (Poly.list_getD hs.snd' hi (Poly.const ((0, []) : VertD))).snd'
  exact (Poly.map (f := fun p : α × BinD => p.2.2) Poly.snd.snd'
    (Poly.filter (p := fun p : α × BinD => decide (u p.1 ≤ p.2.1))
      ((hu.comp Poly.fst).rat_le Poly.snd.fst') hb)).headD' (Poly.const (0, (0, 0)))

lemma Poly.p_ordL {st : α → SimD} {i : α → ℕ} (hs : Poly st) (hi : Poly i) :
    Poly fun a => ordL (st a) (i a) := Poly.list_getD hs.fst' hi (Poly.const (0, 0))

lemma Poly.p_meanL {l : α → List ℚ} (hl : Poly l) : Poly fun a => meanL (l a) :=
  hl.rat_sum.rat_div hl.list_length.rat_ofNat

lemma Poly.p_rivalL {l : α → List SimD} {i B : α → ℕ} {u : α → ℚ} (hl : Poly l) (hi : Poly i)
    (hu : Poly u) (hB : Poly B) : Poly fun a => rivalL (l a) (i a) (u a) (B a) := by
  have hs : Poly fun p : α × SimD => p.2 := Poly.snd
  have hi' : Poly fun p : α × SimD => i p.1 := hi.comp Poly.fst
  have ho := Poly.p_ordL hs hi'
  have hoB := Poly.p_ordL hs (hB.comp Poly.fst)
  have hr := Poly.p_readL hs hi' (hu.comp Poly.fst)
  exact Poly.p_meanL (Poly.map (Poly.p_tabL ho.snd'
    (Poly.ite_prop (hoB.fst'.nat_lt ho.fst') (Poly.const 1) (Poly.const 0)) hr.snd'.fst' hr.fst') hl)

lemma Poly.p_potL {N : α → List Unit} {l : α → List SimD} {i : α → ℕ} {u : α → ℚ} (hN : Poly N)
    (hl : Poly l) (hi : Poly i) (hu : Poly u) :
    Poly fun a => potL ((N a).length + 2) (l a) (i a) (u a) := by
  have h1 := Poly.p_rivalL hl hi hu (hN.list_length.nat_add (Poly.const 1))
  have h2 : Poly fun p : α × ℕ => rivalL (l p.1) (i p.1) (u p.1) p.2 :=
    Poly.p_rivalL (hl.comp Poly.fst) (hi.comp Poly.fst) (hu.comp Poly.fst) Poly.snd
  have hf := Poly.filter (p := fun p : α × ℕ => decide (p.2 ≠ i p.1))
    ((Poly.bool_not (Poly.snd.nat_eq (hi.comp Poly.fst))).congr fun p => by simp)
    (Poly.range_add_const hN 2)
  have hr := Poly.p_readL (α := α × SimD) Poly.snd (hi.comp Poly.fst) (hu.comp Poly.fst)
  have hb := Poly.map (f := fun p : α × SimD =>
    interpL baseL (readL p.2 (i p.1) (u p.1)).2.1 * (readL p.2 (i p.1) (u p.1)).2.2)
    ((Poly.p_interpL (Poly.const baseL) hr.snd'.fst').rat_mul hr.snd'.snd') hl
  exact Poly.ite_prop (hi.nat_eq (Poly.const 0)) (Poly.const 0)
    ((Poly.p_maxFrom h1 (Poly.map h2 hf)).rat_sub (Poly.p_meanL hb))

end

end UL.Proof_clm_d_finite_lp.Race4
