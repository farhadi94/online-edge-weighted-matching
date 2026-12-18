import UL.Stmt.clm_d_controls
import UL.Proof.clm_d_finite_lp.Race4.PolyArith
import UL.Proof.clm_d_controls.RaceP.RawDefs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UL.Proof_clm_d_controls.RaceP

open Computability Turing UL UL.ClmDControls
open UL.Proof_clm_d_finite_lp
open UL.Proof_clm_d_finite_lp.Race4 hiding Poly

/-! ### Encoding agreement between `ClmDControls` and `ClmDFiniteLP` -/

private lemma encodeNatGamma_eq (n : ℕ) :
    ClmDControls.encodeNatGamma n = ClmDFiniteLP.encodeNatΓ' n := by
  change (Computability.encodeNat n).map Computability.inclusionBoolΓ' =
    (Computability.encodeNat n).map Γ'.bit
  exact List.map_congr_left fun _ _ => rfl

private lemma encodeInt_eq (z : ℤ) :
    ClmDControls.encodeInt z = ClmDFiniteLP.encodeInt z := by
  simp [ClmDControls.encodeInt, ClmDFiniteLP.encodeInt, encodeNatGamma_eq]

private lemma encodeRat_eq (q : ℚ) :
    ClmDControls.encodeRat q = ClmDFiniteLP.encodeRat q := by
  simp [ClmDControls.encodeRat, ClmDControls.encodeRatBody, ClmDFiniteLP.encodeRat,
    encodeInt_eq, encodeNatGamma_eq, List.append_assoc]

private lemma encodeListRat_eq (xs : List ℚ) :
    ClmDControls.encodeListRat xs = ClmDFiniteLP.encodeListRat xs := by
  exact List.flatMap_congr fun q _ => encodeRat_eq q

private lemma encodeVertex_eq {n : ℕ} (v : Option (Fin n)) :
    ClmDControls.encodeVertex v = ClmDFiniteLP.encodeNatΓ' (vertexIdx v) := by
  cases v <;> simp [ClmDControls.encodeVertex, vertexIdx, encodeNatGamma_eq]

private def isComma : Γ' → Bool
  | .comma => true
  | _ => false

private def isBlank : Γ' → Bool
  | .blank => true
  | _ => false

private lemma isComma_encodeNatΓ' (n : ℕ) :
    ∀ a ∈ ClmDFiniteLP.encodeNatΓ' n, isComma a = false := by
  intro a ha
  simp only [ClmDFiniteLP.encodeNatΓ', List.mem_map] at ha
  rcases ha with ⟨b, _, rfl⟩
  rfl

private lemma isBlank_encodeNatΓ' (n : ℕ) :
    ∀ a ∈ ClmDFiniteLP.encodeNatΓ' n, isBlank a = false := by
  intro a ha
  simp only [ClmDFiniteLP.encodeNatΓ', List.mem_map] at ha
  rcases ha with ⟨b, _, rfl⟩
  rfl

private lemma isBlank_encodeInt (z : ℤ) :
    ∀ a ∈ ClmDFiniteLP.encodeInt z, isBlank a = false := by
  intro a ha
  simp only [ClmDFiniteLP.encodeInt, List.mem_cons] at ha
  rcases ha with rfl | h
  · rfl
  · exact isBlank_encodeNatΓ' z.natAbs a h

private lemma isBlank_encodeRat (q : ℚ) :
    ∀ a ∈ ClmDFiniteLP.encodeRat q, isBlank a = false := by
  intro a ha
  simp only [ClmDFiniteLP.encodeRat, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at ha
  rcases ha with (((rfl | h) | rfl) | h) | rfl
  · rfl
  · exact isBlank_encodeInt q.num a h
  · rfl
  · exact isBlank_encodeNatΓ' q.den a h
  · rfl

private lemma isBlank_encodeListRat (xs : List ℚ) :
    ∀ a ∈ ClmDFiniteLP.encodeListRat xs, isBlank a = false := by
  intro a ha
  simp only [ClmDFiniteLP.encodeListRat, List.mem_flatMap] at ha
  rcases ha with ⟨q, _, hq⟩
  exact isBlank_encodeRat q a hq

private lemma balanced_encodeListRat (xs : List ℚ) :
    Balanced (ClmDFiniteLP.encodeListRat xs) :=
  Balanced.flatMap ClmDFiniteLP.encodeRat xs fun q _ => PEnc.balanced q

/-! ### Generic separator-splitting gadget and input wrapper encodings -/

private def splitSepCmd (isSep : Γ' → Bool) : Cmd (Fin 2) :=
  ((((((Cmd.pop 0).seq (revMoveUntil 0 1 isSep)).seq (Cmd.pop 0)).seq
    (pushList 0 [.ket, .bra])).seq (revMove 1 0)).seq (Cmd.push 0 .bra)).seq (wrapBraKet 0 1)

private lemma splitSepCmd_exec (isSep : Γ' → Bool) (sep : Γ') (hsep : isSep sep = true)
    (u v : List Γ') (hu : ∀ a ∈ u, isSep a = false) :
    ExecIn (splitSepCmd isSep)
      (singleStk 0 (.bra :: (u ++ sep :: v) ++ [.ket]))
      (singleStk 0 (.bra :: ((.bra :: u ++ [.ket]) ++ (.bra :: v ++ [.ket])) ++ [.ket]))
      (25 * (u.length + v.length) + 60) := by
  let S0 : Stk (Fin 2) := singleStk 0 (.bra :: (u ++ sep :: v) ++ [.ket])
  have hS0 : S0 0 = .bra :: (u ++ sep :: (v ++ [.ket])) := by
    simp [S0, List.append_assoc]
  have e1 : ExecIn (Cmd.pop 0) S0 (upd S0 0 (u ++ sep :: (v ++ [.ket]))) 1 := by
    simpa [hS0] using ExecIn.pop (0 : Fin 2) S0
  let S1 := upd S0 0 (u ++ sep :: (v ++ [.ket]))
  have e2 : ExecIn (revMoveUntil 0 1 isSep) S1
      (upd (upd S1 0 (sep :: (v ++ [.ket]))) 1 u.reverse) (4 * u.length + 1) := by
    simpa [S1, S0] using revMoveUntil_exec (src := (0 : Fin 2)) (dst := 1) (by decide)
      isSep u (sep :: (v ++ [.ket])) S1 (by simp [S1]) hu (by simp [hsep])
  let S2 := upd (upd S1 0 (sep :: (v ++ [.ket]))) 1 u.reverse
  have e3 : ExecIn (Cmd.pop 0) S2 (upd S2 0 (v ++ [.ket])) 1 := by
    have : S2 0 = sep :: (v ++ [.ket]) := by simp [S2]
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
  · funext j
    fin_cases j <;> simp [S6, S5, S4, S3, S2, S1, S0, List.append_assoc]
  · simp [S6]; omega

private lemma poly_of_splitSep {γ α β : Type} [PEnc γ] [PEnc α] [PEnc β]
    (isSep : Γ' → Bool) (sep : Γ') (hsep : isSep sep = true)
    (f : γ → α × β)
    (u v : γ → List Γ')
    (hγ : ∀ x, PEnc.enc x = .bra :: (u x ++ sep :: v x) ++ [.ket])
    (hα : ∀ x, PEnc.enc (f x).1 = .bra :: u x ++ [.ket])
    (hβ : ∀ x, PEnc.enc (f x).2 = .bra :: v x ++ [.ket])
    (hu : ∀ x, ∀ a ∈ u x, isSep a = false) :
    Race4.Poly f := by
  refine ⟨1, splitSepCmd isSep, Polynomial.C 25 * Polynomial.X + Polynomial.C 60, fun x => ?_⟩
  have h := splitSepCmd_exec isSep sep hsep (u x) (v x) (hu x)
  have hout : PEnc.enc (f x) =
      .bra :: ((.bra :: u x ++ [.ket]) ++ (.bra :: v x ++ [.ket])) ++ [.ket] := by
    change .bra :: (PEnc.enc (f x).1 ++ PEnc.enc (f x).2) ++ [.ket] = _
    rw [hα x, hβ x]
  rw [hγ x, hout]
  refine h.weaken ?_
  simp only [List.length_append, List.length_cons, List.length_nil,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private structure RawNatPair where
  fst : ℕ
  snd : ℕ

private local instance instPEncRawNatPair : PEnc RawNatPair where
  enc p := .bra :: (ClmDFiniteLP.encodeNatΓ' p.fst ++ .comma ::
    ClmDFiniteLP.encodeNatΓ' p.snd) ++ [.ket]
  isAtom p := ⟨_, (balanced_encodeNatΓ' p.fst).append
    (.sym (by simp) (by simp) (balanced_encodeNatΓ' p.snd)), rfl⟩

private lemma poly_rawNatPairUnpack : Race4.Poly (fun p : RawNatPair => (p.fst, p.snd)) :=
  poly_of_splitSep isComma .comma rfl _
    (fun p => ClmDFiniteLP.encodeNatΓ' p.fst)
    (fun p => ClmDFiniteLP.encodeNatΓ' p.snd)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => isComma_encodeNatΓ' p.fst)

private structure Raw2 where
  ds : List ℚ
  iIdx : ℕ

private local instance instPEncRaw2 : PEnc Raw2 where
  enc r := .bra :: (ClmDFiniteLP.encodeListRat r.ds ++ .blank ::
    ClmDFiniteLP.encodeNatΓ' r.iIdx) ++ [.ket]
  isAtom r := ⟨_, (balanced_encodeListRat r.ds).append
    (.sym (by simp) (by simp) (balanced_encodeNatΓ' r.iIdx)), rfl⟩

private lemma poly_raw2Unpack : Race4.Poly (fun r : Raw2 => (r.ds, r.iIdx)) :=
  poly_of_splitSep isBlank .blank rfl _
    (fun r => ClmDFiniteLP.encodeListRat r.ds)
    (fun r => ClmDFiniteLP.encodeNatΓ' r.iIdx)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun r => isBlank_encodeListRat r.ds)

private structure Raw2Tail where
  zs : List ℚ
  ord : List RawNatPair

private def Raw2Tail.body (r : Raw2Tail) : List Γ' :=
  ClmDFiniteLP.encodeListRat r.zs ++ .blank :: r.ord.flatMap PEnc.enc

private lemma Raw2Tail.body_balanced (r : Raw2Tail) : Balanced r.body :=
  (balanced_encodeListRat r.zs).append
    (.sym (by simp) (by simp) (Balanced.flatMap _ r.ord fun p _ => PEnc.balanced p))

private local instance instPEncRaw2Tail : PEnc Raw2Tail where
  enc r := .bra :: r.body ++ [.ket]
  isAtom r := ⟨r.body, r.body_balanced, rfl⟩

private lemma poly_raw2TailUnpack : Race4.Poly (fun r : Raw2Tail => (r.zs, r.ord)) :=
  poly_of_splitSep isBlank .blank rfl _
    (fun r => ClmDFiniteLP.encodeListRat r.zs)
    (fun r => r.ord.flatMap PEnc.enc)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun r => isBlank_encodeListRat r.zs)

private structure Raw3Tail where
  iIdx : ℕ
  tail : Raw2Tail

private def Raw3Tail.body (r : Raw3Tail) : List Γ' :=
  ClmDFiniteLP.encodeNatΓ' r.iIdx ++ .blank :: r.tail.body

private lemma Raw3Tail.body_balanced (r : Raw3Tail) : Balanced r.body :=
  (balanced_encodeNatΓ' r.iIdx).append (.sym (by simp) (by simp) r.tail.body_balanced)

private local instance instPEncRaw3Tail : PEnc Raw3Tail where
  enc r := .bra :: r.body ++ [.ket]
  isAtom r := ⟨r.body, r.body_balanced, rfl⟩

private lemma poly_raw3TailUnpack : Race4.Poly (fun r : Raw3Tail => (r.iIdx, r.tail)) :=
  poly_of_splitSep isBlank .blank rfl _
    (fun r => ClmDFiniteLP.encodeNatΓ' r.iIdx)
    (fun r => r.tail.body)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun r => isBlank_encodeNatΓ' r.iIdx)

private structure Raw4 where
  ds : List ℚ
  tail : Raw3Tail

private local instance instPEncRaw4 : PEnc Raw4 where
  enc r := .bra :: (ClmDFiniteLP.encodeListRat r.ds ++ .blank :: r.tail.body) ++ [.ket]
  isAtom r := ⟨_, (balanced_encodeListRat r.ds).append
    (.sym (by simp) (by simp) r.tail.body_balanced), rfl⟩

private lemma poly_raw4Unpack : Race4.Poly (fun r : Raw4 => (r.ds, r.tail)) :=
  poly_of_splitSep isBlank .blank rfl _
    (fun r => ClmDFiniteLP.encodeListRat r.ds)
    (fun r => r.tail.body)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun r => isBlank_encodeListRat r.ds)

private def Raw4.toFourField (r : Raw4) : FourField :=
  (r.ds, r.tail.iIdx, r.tail.tail.zs, r.tail.tail.ord.map fun p => (p.fst, p.snd))

private lemma poly_raw4ToFourField : Race4.Poly Raw4.toFourField := by
  have hds : Race4.Poly (fun r : Raw4 => r.ds) := poly_raw4Unpack.fst'
  have ht3 : Race4.Poly (fun r : Raw4 => r.tail) := poly_raw4Unpack.snd'
  have hi : Race4.Poly (fun r : Raw4 => r.tail.iIdx) := (poly_raw3TailUnpack.comp ht3).fst'
  have ht2 : Race4.Poly (fun r : Raw4 => r.tail.tail) := (poly_raw3TailUnpack.comp ht3).snd'
  have hzs : Race4.Poly (fun r : Raw4 => r.tail.tail.zs) := (poly_raw2TailUnpack.comp ht2).fst'
  have hord0 : Race4.Poly (fun r : Raw4 => r.tail.tail.ord) := (poly_raw2TailUnpack.comp ht2).snd'
  have hord : Race4.Poly (fun r : Raw4 => r.tail.tail.ord.map fun p => (p.fst, p.snd)) :=
    Race4.Poly.map (poly_rawNatPairUnpack.comp (Race4.Poly.snd (α := Raw4) (β := RawNatPair))) hord0
  exact hds.prod_mk (hi.prod_mk (hzs.prod_mk hord))

private def rawOrder {n : ℕ} (π : PermanentOrder (Option (Fin n))) : List RawNatPair :=
  (allVertices n).map fun v => ⟨(π.rank v).1, (π.keyClass v).1⟩

private lemma rawOrder_map {n : ℕ} (π : PermanentOrder (Option (Fin n))) :
    (rawOrder π).map (fun p => (p.fst, p.snd)) = orderPairs π := by
  simp [rawOrder, orderPairs, List.map_map, Function.comp_def]

private lemma rawOrder_flatMap {n : ℕ} (π : PermanentOrder (Option (Fin n))) :
    (rawOrder π).flatMap PEnc.enc = ClmDControls.encodeOrder π := by
  simp only [rawOrder, List.flatMap_map, ClmDControls.encodeOrder]
  refine List.flatMap_congr fun v _ => ?_
  change Γ'.bra :: (ClmDFiniteLP.encodeNatΓ' (π.rank v).1 ++ Γ'.comma ::
    ClmDFiniteLP.encodeNatΓ' (π.keyClass v).1) ++ [Γ'.ket] = _
  simp [encodeNatGamma_eq, List.append_assoc]

/-! ### Generic bridge from `Poly` to `TM2ComputableInPolyTime` -/

private lemma poly_toTM2_wrapped {ι α : Type} [PEnc α]
    (ea : FinEncoding ι) (ha : ea.Γ = Γ')
    (toA : ι → α)
    (henc : ∀ x : ι, PEnc.enc (toA x) = .bra :: (ea.encode x).map (cast ha) ++ [.ket])
    (f : α → List ℚ) (hf : Race4.Poly f)
    (g : ι → List ℚ) (hg : ∀ x : ι, f (toA x) = g x) :
    Nonempty (TM2ComputableInPolyTime ea finEncListRat g) := by
  rcases hf with ⟨m, c, P, hc⟩
  let M := max m 1
  let c' : Cmd (Fin (M + 1)) := liftCmd (le_max_left _ _) c
  let s0 : Fin (M + 1) := 0
  let s1 : Fin (M + 1) := ⟨1, by omega⟩
  have h01 : s0 ≠ s1 := by intro h; simp [s0, s1] at h
  let cmd : Cmd (Fin (M + 1)) := ((wrapBraKet s0 s1).seq c').seq (unwrapBraKet s0 s1)
  let Q : Polynomial ℕ :=
    Polynomial.C 20 * (Polynomial.X + P.comp (Polynomial.X + 2) + 2)
  refine cmd_tm2ComputableInPolyTime ea finEncListRat ha rfl g cmd s0 s0 Q fun inp => ?_
  let x := (ea.encode inp).map (cast ha)
  let a := toA inp
  let y := ClmDFiniteLP.encodeListRat (f a)
  have hy_eq : (finEncListRat.encode (g inp)).map (cast rfl) = y := by
    have hcast : (cast rfl : Γ' → Γ') = _root_.id := funext fun _ => rfl
    change (ClmDControls.encodeListRat (g inp)).map (cast rfl) = y
    rw [hcast, List.map_id, encodeListRat_eq, ← hg inp]
  rw [hy_eq]
  change ExecIn cmd (singleStk s0 x) (singleStk s0 y) (Q.eval (ea.encode inp).length)
  have e1 := wrapBraKet_exec h01 (singleStk s0 x) (singleStk_ne h01.symm x)
  have e1' : ExecIn (wrapBraKet s0 s1) (singleStk s0 x) (singleStk s0 (PEnc.enc a))
      (8 * x.length + 4) := by
    refine (e1.eq_out ?_).weaken (by simp)
    funext j
    by_cases hj : j = s0
    · subst hj; simp [a, x, henc inp]
    · simp [upd_ne _ hj, singleStk_ne hj]
  have e2 := liftCmd_single (le_max_left m 1) (hc a)
  have e3 := unwrapBraKet_exec h01 (singleStk s0 (PEnc.enc (f a))) y
    (by simp [y]; rfl) (singleStk_ne h01.symm _)
  have e3' : ExecIn (unwrapBraKet s0 s1) (singleStk s0 (PEnc.enc (f a))) (singleStk s0 y)
      (8 * y.length + 10) := by
    refine e3.eq_out ?_
    funext j
    by_cases hj : j = s0
    · subst hj; simp
    · simp [upd_ne _ hj, singleStk_ne hj]
  have ha_len : (PEnc.enc a).length = x.length + 2 := by
    dsimp only [a]; rw [henc inp]; simp [x]
  have hy_len : y.length ≤ x.length + 2 + P.eval (x.length + 2) := by
    have h := (hc a).single_len_le
    rw [ha_len] at h
    have hfy : (PEnc.enc (f a)).length = y.length + 2 := by
      change (Γ'.bra :: y ++ [Γ'.ket]).length = _; simp
    omega
  refine ((e1'.seq e2).seq e3').weaken ?_
  have hin_len : (ea.encode inp).length = x.length := by simp [x]
  rw [hin_len, ha_len]
  simp only [Q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_ofNat]
  omega

private lemma encodeSimplexVertex_raw2 (b : SimplexVertexInput) :
    PEnc.enc (Raw2.mk ((allVertices b.n).map b.d) (vertexIdx b.i)) =
      .bra :: ClmDControls.encodeSimplexVertex b ++ [.ket] := by
  change Γ'.bra :: (ClmDFiniteLP.encodeListRat ((allVertices b.n).map b.d) ++
    Γ'.blank :: ClmDFiniteLP.encodeNatΓ' (vertexIdx b.i)) ++ [Γ'.ket] = _
  simp [ClmDControls.encodeSimplexVertex, encodeListRat_eq, encodeVertex_eq, List.append_assoc]

private lemma encodeFour_raw4 (b : SimplexVertexInput) (zs : List ℚ)
    (π : PermanentOrder (Option (Fin b.n))) :
    PEnc.enc (Raw4.mk ((allVertices b.n).map b.d)
      (Raw3Tail.mk (vertexIdx b.i) (Raw2Tail.mk zs (rawOrder π)))) =
      .bra :: (ClmDControls.encodeSimplexVertex b ++ [.blank] ++
        ClmDControls.encodeListRat zs ++ [.blank] ++ ClmDControls.encodeOrder π) ++ [.ket] := by
  change Γ'.bra :: (ClmDFiniteLP.encodeListRat ((allVertices b.n).map b.d) ++
    Γ'.blank :: (ClmDFiniteLP.encodeNatΓ' (vertexIdx b.i) ++
      Γ'.blank :: (ClmDFiniteLP.encodeListRat zs ++
        Γ'.blank :: (rawOrder π).flatMap PEnc.enc))) ++ [Γ'.ket] = _
  simp [ClmDControls.encodeSimplexVertex, encodeListRat_eq, encodeVertex_eq,
    rawOrder_flatMap, List.append_assoc]

/-! ### Additional `Poly` combinators (`bool_beq`, `nat_min`, `nat_prod`) -/

private lemma poly_bool_beq {α : Type} [PEnc α] {p q : α → Bool}
    (hp : Race4.Poly p) (hq : Race4.Poly q) : Race4.Poly (fun a => p a == q a) :=
  (hp.bool_eq hq).congr fun a => by cases p a <;> cases q a <;> rfl

private lemma poly_nat_min {α : Type} [PEnc α] {f g : α → ℕ}
    (hf : Race4.Poly f) (hg : Race4.Poly g) : Race4.Poly (fun a => min (f a) (g a)) :=
  (Race4.Poly.ite_prop (hf.nat_le hg) hf hg).congr fun _ => (min_def _ _).symm

private lemma nat_list_prod_le_pow (ys : List ℕ) :
    ys.prod ≤ 2 ^ (ys.map Nat.size).sum := by
  induction ys with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.lt_size_self x).le ih

private lemma nat_list_size_sum_lt_enc (ys : List ℕ) :
    (ys.map Nat.size).sum + 2 ≤ (PEnc.enc ys).length := by
  rw [enc_list_length]
  have h : (ys.map Nat.size).sum ≤ (ys.map fun x : ℕ => (PEnc.enc x).length).sum := by
    refine List.sum_le_sum fun x _ => ?_
    rw [enc_nat_length]; omega
  omega

private lemma poly_nat_prod {α : Type} [PEnc α] {xs : α → List ℕ} (hxs : Race4.Poly xs) :
    Race4.Poly (fun a => (xs a).prod) := by
  have hraw : Race4.Poly (List.prod : List ℕ → ℕ) := by
    have hfl : ∀ (ys : List ℕ) (acc : ℕ), ys.foldl (· * ·) acc = acc * ys.prod := by
      intro ys
      induction ys with
      | nil => simp
      | cons x xs ih => intro acc; simp [ih, mul_assoc]
    have hstep : Race4.Poly (fun p : ℕ × ℕ => p.1 * p.2) := Race4.Poly.fst.nat_mul Race4.Poly.snd
    refine (Race4.Poly.foldl_raw hstep (Race4.Poly.const (1 : ℕ)) Race4.Poly.id
      (Polynomial.X + Polynomial.C 2) fun ys k _ => ?_).congr fun ys => by simp [hfl]
    dsimp only
    rw [hfl, one_mul, enc_nat_length]
    have hp := nat_list_prod_le_pow (ys.take k)
    have hs := nat_list_size_sum_lt_enc (ys.take k)
    have hlt : (ys.take k).prod < 2 ^ (PEnc.enc (ys.take k)).length := by
      calc (ys.take k).prod ≤ 2 ^ ((ys.take k).map Nat.size).sum := hp
        _ < 2 ^ (PEnc.enc (ys.take k)).length :=
          Nat.pow_lt_pow_right (by omega) (by omega)
    have hsz : (ys.take k).prod.size ≤ (PEnc.enc (ys.take k)).length := Nat.size_le.mpr hlt
    have htk := enc_list_take_le ys k
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
  exact hraw.comp hxs

private lemma nat_list_sum_lt_pow (ys : List ℕ) :
    ys.sum < 2 ^ (PEnc.enc ys).length := by
  induction ys with
  | nil =>
    rw [enc_list_length]; simp
  | cons x xs ih =>
    have hlen : (PEnc.enc (x :: xs)).length = x.size + 2 + (PEnc.enc xs).length := by
      simp only [enc_list_length, List.map_cons, List.sum_cons, enc_nat_length]; omega
    rw [List.sum_cons, hlen]
    have hx : x < 2 ^ x.size := Nat.lt_size_self x
    set S := (PEnc.enc xs).length
    have h1 : 2 ^ x.size ≤ 2 ^ (x.size + S) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ S ≤ 2 ^ (x.size + S) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ^ (x.size + S) + 2 ^ (x.size + S) ≤ 2 ^ (x.size + 2 + S) := by
      have : 2 ^ (x.size + S) + 2 ^ (x.size + S) = 2 ^ (x.size + S + 1) := by
        rw [pow_succ]; omega
      rw [this]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-! ### Size invariant for `elimDiag` -/

private lemma list_sum_set_nat : ∀ (l : List ℕ) (i v : ℕ), i < l.length →
    (l.set i v).sum + l.getD i 0 = l.sum + v
  | [], _, _, hi => by simp at hi
  | x :: xs, 0, v, _ => by simp; omega
  | x :: xs, i + 1, v, hi => by
    have ih := list_sum_set_nat xs i v (by simpa using hi)
    simp only [List.set_cons_succ, List.sum_cons, List.getD_cons_succ]
    omega

private lemma list_getD_set_ne (l : List ℕ) {i j : ℕ} (h : i ≠ j) (v : ℕ) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

private lemma mat_idx_lt {n a b : ℕ} (ha : a < n) (hb : b < n) : a * n + b < n * n := by
  have : (a + 1) * n ≤ n * n := Nat.mul_le_mul_right n ha
  nlinarith

private lemma mat_idx_inj {n a1 b1 a2 b2 : ℕ} (hb1 : b1 < n) (hb2 : b2 < n)
    (h : a1 * n + b1 = a2 * n + b2) : a1 = a2 ∧ b1 = b2 := by
  have hb : b1 = b2 := by
    have hm := congrArg (· % n) h
    simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] using hm
  subst hb
  have hn : 0 < n := by omega
  have ha : a1 * n = a2 * n := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right hn ha, rfl⟩

private lemma elimStep_len_sum {n : ℕ} {N : List ℕ} {tr : ℕ × ℕ × ℕ}
    (hN : N.length = n * n) (hj : tr.1 < n) (ha : tr.2.1 < n) (hb : tr.2.2 < n) :
    (elimStep n N tr).length = n * n ∧ (elimStep n N tr).sum = N.sum := by
  rcases tr with ⟨j, a, b⟩
  dsimp only at hj ha hb
  unfold elimStep
  dsimp only
  split_ifs with hne
  · rcases hne with ⟨haj, hbj⟩
    set ijj := j * n + j
    set iab := a * n + b
    set ijb := j * n + b
    set iaj := a * n + j
    have hlt_jj : ijj < N.length := hN ▸ mat_idx_lt hj hj
    have hlt_ab : iab < N.length := hN ▸ mat_idx_lt ha hb
    have hlt_jb : ijb < N.length := hN ▸ mat_idx_lt hj hb
    have hlt_aj : iaj < N.length := hN ▸ mat_idx_lt ha hj
    have h_jj_ab : ijj ≠ iab := fun h => haj (mat_idx_inj hj hb h).1.symm
    have h_jj_jb : ijj ≠ ijb := fun h => hbj (mat_idx_inj hj hb h).2.symm
    have h_jj_aj : ijj ≠ iaj := fun h => haj (mat_idx_inj hj hj h).1.symm
    have h_ab_jb : iab ≠ ijb := fun h => haj (mat_idx_inj hb hb h).1
    have h_ab_aj : iab ≠ iaj := fun h => hbj (mat_idx_inj hb hj h).2
    have h_jb_aj : ijb ≠ iaj := fun h => haj (mat_idx_inj hb hj h).1.symm
    set δ := min (N.getD ijj 0) (N.getD iab 0)
    have hδ1 : δ ≤ N.getD ijj 0 := Nat.min_le_left _ _
    have hδ2 : δ ≤ N.getD iab 0 := Nat.min_le_right _ _
    set N1 := N.set ijj (N.getD ijj 0 - δ)
    set N2 := N1.set iab (N.getD iab 0 - δ)
    set N3 := N2.set ijb (N.getD ijb 0 + δ)
    set N4 := N3.set iaj (N.getD iaj 0 + δ)
    refine ⟨by simp [N4, N3, N2, N1, hN], ?_⟩
    have s1 := list_sum_set_nat N ijj (N.getD ijj 0 - δ) hlt_jj
    have s2 := list_sum_set_nat N1 iab (N.getD iab 0 - δ) (by simpa [N1] using hlt_ab)
    have s3 := list_sum_set_nat N2 ijb (N.getD ijb 0 + δ) (by simpa [N2, N1] using hlt_jb)
    have s4 := list_sum_set_nat N3 iaj (N.getD iaj 0 + δ) (by simpa [N3, N2, N1] using hlt_aj)
    have g1 : N1.getD iab 0 = N.getD iab 0 := list_getD_set_ne N h_jj_ab _
    have g2 : N2.getD ijb 0 = N.getD ijb 0 := by
      rw [show N2 = N1.set iab _ from rfl, list_getD_set_ne N1 h_ab_jb,
        show N1 = N.set ijj _ from rfl, list_getD_set_ne N h_jj_jb]
    have g3 : N3.getD iaj 0 = N.getD iaj 0 := by
      rw [show N3 = N2.set ijb _ from rfl, list_getD_set_ne N2 h_jb_aj,
        show N2 = N1.set iab _ from rfl, list_getD_set_ne N1 h_ab_aj,
        show N1 = N.set ijj _ from rfl, list_getD_set_ne N h_jj_aj]
    change N1.sum + N.getD ijj 0 = N.sum + (N.getD ijj 0 - δ) at s1
    change N2.sum + N1.getD iab 0 = N1.sum + (N.getD iab 0 - δ) at s2
    change N3.sum + N2.getD ijb 0 = N2.sum + (N.getD ijb 0 + δ) at s3
    change N4.sum + N3.getD iaj 0 = N3.sum + (N.getD iaj 0 + δ) at s4
    rw [g1] at s2; rw [g2] at s3; rw [g3] at s4
    omega
  · exact ⟨hN, rfl⟩

private lemma elimStep_foldl_len_sum {n : ℕ} :
    ∀ (l : List (ℕ × ℕ × ℕ)) (N : List ℕ),
      (∀ tr ∈ l, tr.1 < n ∧ tr.2.1 < n ∧ tr.2.2 < n) →
      N.length = n * n →
      (l.foldl (elimStep n) N).length = n * n ∧ (l.foldl (elimStep n) N).sum = N.sum
  | [], N, _, hN => ⟨hN, rfl⟩
  | tr :: ts, N, hl, hN => by
    have htr := hl tr (by simp)
    obtain ⟨hlen, hsum⟩ := elimStep_len_sum hN htr.1 htr.2.1 htr.2.2
    obtain ⟨hlen', hsum'⟩ := elimStep_foldl_len_sum ts (elimStep n N tr)
      (fun x hx => hl x (by simp [hx])) hlen
    exact ⟨hlen', hsum'.trans hsum⟩

private lemma initMat_len (P1 P2 : List ℕ) :
    (initMat P1 P2).length = P1.length * P1.length := by
  unfold initMat
  simp [List.length_flatMap, Function.comp_def]

private lemma mem_elimTriples_lt {n : ℕ} {tr : ℕ × ℕ × ℕ} (h : tr ∈ elimTriples n) :
    tr.1 < n ∧ tr.2.1 < n ∧ tr.2.2 < n := by
  simp only [elimTriples, List.mem_flatMap, List.mem_map, List.mem_range] at h
  rcases h with ⟨j, hj, a, ha, b, hb, rfl⟩
  exact ⟨hj, ha, hb⟩

/-! ### `Poly` proofs for all five raw functions -/

private lemma poly_rivalIdxsRaw {α β : Type} [PEnc α] [PEnc β]
    {xs : α → List β} {iIdx : α → ℕ} (hxs : Race4.Poly xs) (hi : Race4.Poly iIdx) :
    Race4.Poly (fun a => rivalIdxsRaw (xs a).length (iIdx a)) :=
  Race4.Poly.filter ((Race4.Poly.snd.nat_beq (hi.comp Race4.Poly.fst)).bool_not) (Race4.Poly.range_length hxs)

private lemma poly_offDiagPairsRaw {α β : Type} [PEnc α] [PEnc β]
    {xs : α → List β} (hxs : Race4.Poly xs) :
    Race4.Poly (fun a => offDiagPairsRaw (xs a).length) := by
  unfold offDiagPairsRaw
  have hinner : Race4.Poly (fun q : α × ℕ =>
      ((List.range (xs q.1).length).filter fun b => !(q.2 == b)).map fun b => (q.2, b)) := by
    have hrng : Race4.Poly (fun q : α × ℕ => List.range (xs q.1).length) :=
      (Race4.Poly.range_length hxs).comp Race4.Poly.fst
    have hflt : Race4.Poly (fun q : α × ℕ =>
        (List.range (xs q.1).length).filter fun b => !(q.2 == b)) :=
      Race4.Poly.filter ((Race4.Poly.fst.snd'.nat_beq Race4.Poly.snd).bool_not) hrng
    exact Race4.Poly.map (Race4.Poly.fst.snd'.prod_mk Race4.Poly.snd) hflt
  exact Race4.Poly.flatMap hinner (Race4.Poly.range_length hxs)

private lemma poly_orderedRivalPairIdxsRaw {α β : Type} [PEnc α] [PEnc β]
    {xs : α → List β} {iIdx : α → ℕ} (hxs : Race4.Poly xs) (hi : Race4.Poly iIdx) :
    Race4.Poly (fun a => orderedRivalPairIdxsRaw (xs a).length (iIdx a)) := by
  have hrvs := poly_rivalIdxsRaw hxs hi
  have hps := poly_offDiagPairsRaw hrvs
  have hr := hrvs.comp (Race4.Poly.fst (α := α) (β := ℕ × ℕ))
  exact Race4.Poly.map ((hr.list_getD Race4.Poly.snd.fst' (Race4.Poly.const 0)).prod_mk
    (hr.list_getD Race4.Poly.snd.snd' (Race4.Poly.const 0))) hps

private lemma poly_singleRivalWeightsRaw : Race4.Poly singleRivalWeightsRaw := by
  have hds : Race4.Poly (fun p : List ℚ × ℕ => p.1) := Race4.Poly.fst
  have hi : Race4.Poly (fun p : List ℚ × ℕ => p.2) := Race4.Poly.snd
  have hW : Race4.Poly (fun p : List ℚ × ℕ => (1 : ℚ) - p.1.getD p.2 0) :=
    (Race4.Poly.const (1 : ℚ)).rat_sub (hds.list_getD hi (Race4.Poly.const 0))
  have hrvs := poly_rivalIdxsRaw hds hi
  exact Race4.Poly.map
    (((hds.comp Race4.Poly.fst).list_getD Race4.Poly.snd (Race4.Poly.const 0)).rat_div (hW.comp Race4.Poly.fst))
    hrvs

private lemma poly_r0MarginalsRaw :
    Race4.Poly (fun p : List ℚ × ℚ => r0MarginalsRaw p.1 p.2) := by
  have hdr : Race4.Poly (fun p : List ℚ × ℚ => p.1) := Race4.Poly.fst
  have hW : Race4.Poly (fun p : List ℚ × ℚ => p.2) := Race4.Poly.snd
  have hM : Race4.Poly (fun _ : List ℚ × ℚ => sec7MQ) := Race4.Poly.const sec7MQ
  have hWM : Race4.Poly (fun p : List ℚ × ℚ => p.2 - sec7MQ) := hW.rat_sub hM
  have h2MW : Race4.Poly (fun p : List ℚ × ℚ => 2 * sec7MQ - p.2) :=
    (Race4.Poly.const (2 * sec7MQ)).rat_sub hW
  have hfq := Race4.Poly.fst (α := List ℚ × ℚ) (β := ℚ)
  have hsq := Race4.Poly.snd (α := List ℚ × ℚ) (β := ℚ)
  have hL : Race4.Poly (fun p : List ℚ × ℚ => p.1.map fun x => x / sec7MQ) :=
    Race4.Poly.map (hsq.rat_div (Race4.Poly.const sec7MQ)) hdr
  have hU : Race4.Poly (fun p : List ℚ × ℚ => p.1.map fun x => min 1 (x / (p.2 - sec7MQ))) :=
    Race4.Poly.map ((Race4.Poly.const (1 : ℚ)).rat_min (hsq.rat_div (hWM.comp hfq))) hdr
  have hsumL := hL.rat_sum
  have hsumU := hU.rat_sum
  have hα := ((Race4.Poly.const (2 : ℚ)).rat_sub hsumL).rat_div (hsumU.rat_sub hsumL)
  have hrng := Race4.Poly.range_length hdr
  have hfn := Race4.Poly.fst (α := List ℚ × ℚ) (β := ℕ)
  have hsn := Race4.Poly.snd (α := List ℚ × ℚ) (β := ℕ)
  have hs := Race4.Poly.map
    ((((Race4.Poly.const (1 : ℚ)).rat_sub (hα.comp hfn)).rat_mul
        ((hL.comp hfn).list_getD hsn (Race4.Poly.const (0 : ℚ)))).rat_add
      ((hα.comp hfn).rat_mul
        ((hU.comp hfn).list_getD hsn (Race4.Poly.const (0 : ℚ)))))
    hrng
  have hp1 := Race4.Poly.map
    ((((hdr.comp hfn).list_getD hsn (Race4.Poly.const (0 : ℚ))).rat_sub
        ((hWM.comp hfn).rat_mul ((hs.comp hfn).list_getD hsn (Race4.Poly.const (0 : ℚ))))).rat_div
      (h2MW.comp hfn))
    hrng
  have hp2 := Race4.Poly.map
    (((hs.comp hfn).list_getD hsn (Race4.Poly.const (0 : ℚ))).rat_sub
      ((hp1.comp hfn).list_getD hsn (Race4.Poly.const (0 : ℚ))))
    hrng
  exact hp1.prod_mk hp2

private abbrev ElimStepIn : Type := (List ℕ × List ℕ) × List ℕ × (ℕ × ℕ × ℕ)

private lemma poly_elimStep :
    Race4.Poly (fun q : ElimStepIn => elimStep q.1.1.length q.2.1 q.2.2) := by
  have hn : Race4.Poly (fun q : ElimStepIn => q.1.1.length) := Race4.Poly.fst.fst'.list_length
  have hN : Race4.Poly (fun q : ElimStepIn => q.2.1) := Race4.Poly.snd.fst'
  have hj : Race4.Poly (fun q : ElimStepIn => q.2.2.1) := Race4.Poly.snd.snd'.fst'
  have ha : Race4.Poly (fun q : ElimStepIn => q.2.2.2.1) := Race4.Poly.snd.snd'.snd'.fst'
  have hb : Race4.Poly (fun q : ElimStepIn => q.2.2.2.2) := Race4.Poly.snd.snd'.snd'.snd'
  have hcond : Race4.Poly (fun q : ElimStepIn => decide (q.2.2.2.1 ≠ q.2.2.1 ∧ q.2.2.2.2 ≠ q.2.2.1)) :=
    ((ha.nat_eq hj).bool_not.bool_and (hb.nat_eq hj).bool_not).congr fun q => by
      by_cases h1 : q.2.2.2.1 = q.2.2.1 <;> by_cases h2 : q.2.2.2.2 = q.2.2.1 <;> simp [h1, h2]
  have hijj := (hj.nat_mul hn).nat_add hj
  have hiab := (ha.nat_mul hn).nat_add hb
  have hijb := (hj.nat_mul hn).nat_add hb
  have hiaj := (ha.nat_mul hn).nat_add hj
  have hvjj := hN.list_getD hijj (Race4.Poly.const 0)
  have hvab := hN.list_getD hiab (Race4.Poly.const 0)
  have hvjb := hN.list_getD hijb (Race4.Poly.const 0)
  have hvaj := hN.list_getD hiaj (Race4.Poly.const 0)
  have hδ := poly_nat_min hvjj hvab
  have hN1 := hN.list_set hijj (hvjj.nat_sub hδ)
  have hN2 := hN1.list_set hiab (hvab.nat_sub hδ)
  have hN3 := hN2.list_set hijb (hvjb.nat_add hδ)
  have hN4 := hN3.list_set hiaj (hvaj.nat_add hδ)
  exact (Race4.Poly.ite_prop hcond hN4 hN).congr fun q => by
    dsimp only [elimStep]

private lemma poly_initMat : Race4.Poly (fun p : List ℕ × List ℕ => initMat p.1 p.2) := by
  have hrng : Race4.Poly (fun p : List ℕ × List ℕ => List.range p.1.length) :=
    Race4.Poly.range_length Race4.Poly.fst
  have hP1 := (Race4.Poly.fst (α := (List ℕ × List ℕ) × ℕ) (β := ℕ)).fst'.fst'
  have hP2 := (Race4.Poly.fst (α := (List ℕ × List ℕ) × ℕ) (β := ℕ)).fst'.snd'
  have ha := (Race4.Poly.fst (α := (List ℕ × List ℕ) × ℕ) (β := ℕ)).snd'
  have hb := Race4.Poly.snd (α := (List ℕ × List ℕ) × ℕ) (β := ℕ)
  have hcell := (hP1.list_getD ha (Race4.Poly.const 0)).nat_mul (hP2.list_getD hb (Race4.Poly.const 0))
  exact Race4.Poly.flatMap (Race4.Poly.map hcell (hrng.comp Race4.Poly.fst)) hrng

private lemma poly_elimTriples : Race4.Poly (fun p : List ℕ × List ℕ => elimTriples p.1.length) := by
  have hrng : Race4.Poly (fun p : List ℕ × List ℕ => List.range p.1.length) :=
    Race4.Poly.range_length Race4.Poly.fst
  have hj := (Race4.Poly.fst (α := ((List ℕ × List ℕ) × ℕ) × ℕ) (β := ℕ)).fst'.snd'
  have ha := (Race4.Poly.fst (α := ((List ℕ × List ℕ) × ℕ) × ℕ) (β := ℕ)).snd'
  have hb := Race4.Poly.snd (α := ((List ℕ × List ℕ) × ℕ) × ℕ) (β := ℕ)
  have h3 := Race4.Poly.map (hj.prod_mk (ha.prod_mk hb)) ((hrng.comp Race4.Poly.fst).comp Race4.Poly.fst)
  have h2 := Race4.Poly.flatMap h3 (hrng.comp Race4.Poly.fst)
  exact Race4.Poly.flatMap h2 hrng

private lemma poly_elimDiag : Race4.Poly (fun p : List ℕ × List ℕ => elimDiag p.1 p.2) := by
  obtain ⟨Q, hQ⟩ := poly_initMat.size_bound
  let B : Polynomial ℕ := Q * (Q + Polynomial.C 2) + Polynomial.C 2
  refine Race4.Poly.foldl poly_elimStep poly_initMat poly_elimTriples B fun p k _ => ?_
  change (PEnc.enc (((elimTriples p.1.length).take k).foldl (elimStep p.1.length)
    (initMat p.1 p.2))).length ≤ B.eval (PEnc.enc p).length
  set N0 := initMat p.1 p.2
  set l := (elimTriples p.1.length).take k
  set N := l.foldl (elimStep p.1.length) N0
  have hl : ∀ tr ∈ l, tr.1 < p.1.length ∧ tr.2.1 < p.1.length ∧ tr.2.2 < p.1.length := by
    intro tr htr
    refine mem_elimTriples_lt ?_
    rw [← List.take_append_drop k (elimTriples p.1.length)]
    exact List.mem_append_left _ htr
  have hN0_len : N0.length = p.1.length * p.1.length := initMat_len p.1 p.2
  obtain ⟨hN_len, hN_sum⟩ := elimStep_foldl_len_sum l N0 hl hN0_len
  set M := Q.eval (PEnc.enc p).length
  have hN0_enc : (PEnc.enc N0).length ≤ M := hQ p
  have hN0_sum_lt : N0.sum < 2 ^ (PEnc.enc N0).length := nat_list_sum_lt_pow N0
  have hN_len_le : N.length ≤ M := by
    rw [hN_len, ← hN0_len]
    exact (list_length_le_enc N0).trans hN0_enc
  have hmem_le : ∀ x ∈ N, (PEnc.enc x).length ≤ M + 2 := by
    intro x hx
    rw [enc_nat_length]
    have hx_le : x ≤ N.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) x hx
    have hx_lt : x < 2 ^ (PEnc.enc N0).length := lt_of_le_of_lt (hx_le.trans_eq hN_sum) hN0_sum_lt
    have hx_sz : x.size ≤ (PEnc.enc N0).length := Nat.size_le.mpr hx_lt
    omega
  rw [enc_list_length]
  have hsum_le : (N.map fun x : ℕ => (PEnc.enc x).length).sum ≤ N.length * (M + 2) := by
    calc (N.map fun x : ℕ => (PEnc.enc x).length).sum
        ≤ (N.map fun _ => M + 2).sum := List.sum_le_sum hmem_le
      _ = N.length * (M + 2) := by simp
  have hmul : N.length * (M + 2) ≤ M * (M + 2) := Nat.mul_le_mul_right _ hN_len_le
  simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  change (N.map fun x : ℕ => (PEnc.enc x).length).sum + 2 ≤ M * (M + 2) + 2
  omega

private lemma poly_lpSolveRaw : Race4.Poly lpSolveRaw := by
  have hds : Race4.Poly (fun p : List ℚ × ℕ => p.1) := Race4.Poly.fst
  have hi : Race4.Poly (fun p : List ℚ × ℕ => p.2) := Race4.Poly.snd
  have hW : Race4.Poly (fun p : List ℚ × ℕ => (1 : ℚ) - p.1.getD p.2 0) :=
    (Race4.Poly.const (1 : ℚ)).rat_sub (hds.list_getD hi (Race4.Poly.const 0))
  have hfn := Race4.Poly.fst (α := List ℚ × ℕ) (β := ℕ)
  have hsn := Race4.Poly.snd (α := List ℚ × ℕ) (β := ℕ)
  have hfq := Race4.Poly.fst (α := List ℚ × ℕ) (β := ℚ)
  have hsq := Race4.Poly.snd (α := List ℚ × ℕ) (β := ℚ)
  have hdr := Race4.Poly.map ((hds.comp hfn).list_getD hsn (Race4.Poly.const (0 : ℚ)))
    (poly_rivalIdxsRaw hds hi)
  have hpm := poly_r0MarginalsRaw.comp (hdr.prod_mk hW)
  have hp1 := hpm.fst'
  have hp2 := hpm.snd'
  have hD1 := poly_nat_prod (Race4.Poly.map hsq.rat_den hp1)
  have hD2 := poly_nat_prod (Race4.Poly.map hsq.rat_den hp2)
  have hD := hD1.nat_mul hD2
  have hP1 := Race4.Poly.map
    (hsq.rat_num.int_natAbs.nat_mul ((hD1.comp hfq).nat_div hsq.rat_den)) hp1
  have hP2 := Race4.Poly.map
    (hsq.rat_num.int_natAbs.nat_mul ((hD2.comp hfq).nat_div hsq.rat_den)) hp2
  have hN := poly_elimDiag.comp (hP1.prod_mk hP2)
  have hn := hP1.list_length
  have hps := poly_offDiagPairsRaw hP1
  have hpf := Race4.Poly.fst (α := List ℚ × ℕ) (β := ℕ × ℕ)
  have hpsnd := Race4.Poly.snd (α := List ℚ × ℕ) (β := ℕ × ℕ)
  have hidx := (hpsnd.fst'.nat_mul (hn.comp hpf)).nat_add hpsnd.snd'
  have hbody := ((hN.comp hpf).list_getD hidx (Race4.Poly.const 0)).rat_ofNat.rat_div
    (hD.comp hpf).rat_ofNat
  exact Race4.Poly.map hbody hps

private abbrev Sig1T : Type := Bool × ℕ × ℕ
private abbrev Sig2T : Type := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

private lemma poly_lookupSig1 : Race4.Poly lookupSig1 := by
  have hs : Race4.Poly (fun q : Sig1T × (Sig1T × ℕ) => q.1) := Race4.Poly.fst
  have he : Race4.Poly (fun q : Sig1T × (Sig1T × ℕ) => q.2) := Race4.Poly.snd
  have hcond : Race4.Poly (fun q : Sig1T × (Sig1T × ℕ) =>
      q.2.1.1 == q.1.1 && q.2.1.2.1 == q.1.2.1 && q.2.1.2.2 == q.1.2.2) :=
    ((poly_bool_beq he.fst'.fst' hs.fst').bool_and
      (he.fst'.snd'.fst'.nat_beq hs.snd'.fst')).bool_and
      (he.fst'.snd'.snd'.nat_beq hs.snd'.snd')
  have hf := hcond.ite he.snd'.option_some' (Race4.Poly.option_none)
  exact (Race4.Poly.option_getD_const 0).comp (Race4.Poly.findSome? hf (Race4.Poly.const sig1Table))

private lemma poly_lookupSig2 : Race4.Poly lookupSig2 := by
  have hs : Race4.Poly (fun q : Sig2T × (Sig2T × ℕ) => q.1) := Race4.Poly.fst
  have he : Race4.Poly (fun q : Sig2T × (Sig2T × ℕ) => q.2) := Race4.Poly.snd
  have c1 := he.fst'.fst'.fst'.nat_beq hs.fst'.fst'
  have c2 := he.fst'.fst'.snd'.fst'.nat_beq hs.fst'.snd'.fst'
  have c3 := he.fst'.fst'.snd'.snd'.nat_beq hs.fst'.snd'.snd'
  have c4 := he.fst'.snd'.fst'.nat_beq hs.snd'.fst'
  have c5 := he.fst'.snd'.snd'.fst'.nat_beq hs.snd'.snd'.fst'
  have c6 := he.fst'.snd'.snd'.snd'.nat_beq hs.snd'.snd'.snd'
  have hcond := ((((c1.bool_and c2).bool_and c3).bool_and c4).bool_and c5).bool_and c6
  have hf := hcond.ite he.snd'.option_some' (Race4.Poly.option_none)
  exact (Race4.Poly.option_getD_const 0).comp (Race4.Poly.findSome? hf (Race4.Poly.const sig2Table))

private lemma poly_countPred3 {α : Type} [PEnc α] {a0 a1 a2 x : α → ℕ}
    (h0 : Race4.Poly a0) (h1 : Race4.Poly a1) (h2 : Race4.Poly a2) (hx : Race4.Poly x) :
    Race4.Poly (fun u => countPred3 (a0 u) (a1 u) (a2 u) (x u)) :=
  ((Race4.Poly.ite_prop (h0.nat_lt hx) (Race4.Poly.const (1 : ℕ)) (Race4.Poly.const (0 : ℕ))).nat_add
    (Race4.Poly.ite_prop (h1.nat_lt hx) (Race4.Poly.const (1 : ℕ)) (Race4.Poly.const (0 : ℕ)))).nat_add
    (Race4.Poly.ite_prop (h2.nat_lt hx) (Race4.Poly.const (1 : ℕ)) (Race4.Poly.const (0 : ℕ)))

private lemma poly_sig2FromOrd {α : Type} [PEnc α] {o0 o1 o2 : α → ℕ × ℕ}
    (h0 : Race4.Poly o0) (h1 : Race4.Poly o1) (h2 : Race4.Poly o2) :
    Race4.Poly (fun u => sig2FromOrd (o0 u) (o1 u) (o2 u)) :=
  ((poly_countPred3 h0.fst' h1.fst' h2.fst' h0.fst').prod_mk
    ((poly_countPred3 h0.fst' h1.fst' h2.fst' h1.fst').prod_mk
      (poly_countPred3 h0.fst' h1.fst' h2.fst' h2.fst'))).prod_mk
    (h0.snd'.prod_mk (h1.snd'.prod_mk h2.snd'))

private lemma poly_avgSingleRivalRaw : Race4.Poly avgSingleRivalRaw := by
  have hds : Race4.Poly (fun q : FourField => q.1) := Race4.Poly.fst
  have hi : Race4.Poly (fun q : FourField => q.2.1) := Race4.Poly.snd.fst'
  have hzs : Race4.Poly (fun q : FourField => q.2.2.1) := Race4.Poly.snd.snd'.fst'
  have hord : Race4.Poly (fun q : FourField => q.2.2.2) := Race4.Poly.snd.snd'.snd'
  have hW := (Race4.Poly.const (1 : ℚ)).rat_sub (hds.list_getD hi (Race4.Poly.const 0))
  have hoi := hord.list_getD hi (Race4.Poly.const (0, 0))
  have hrvs := poly_rivalIdxsRaw hds hi
  have hq : Race4.Poly (fun v : (FourField × ℕ) × ℕ => v.1.1) := Race4.Poly.fst.fst'
  have hk : Race4.Poly (fun v : (FourField × ℕ) × ℕ => v.1.2) := Race4.Poly.fst.snd'
  have hj : Race4.Poly (fun v : (FourField × ℕ) × ℕ => v.2) := Race4.Poly.snd
  have hoi' := hoi.comp hq
  have hoj := (hord.comp hq).list_getD hj (Race4.Poly.const (0, 0))
  have hpos := poly_lookupSig1.comp
    ((hoi'.fst'.nat_lt hoj.fst').prod_mk (hoi'.snd'.prod_mk hoj.snd'))
  have hw := ((hds.comp hq).list_getD hj (Race4.Poly.const 0)).rat_div (hW.comp hq)
  have hz := (hzs.comp hq).list_getD
    ((hpos.nat_mul (Race4.Poly.const (meshN + 1))).nat_add hk) (Race4.Poly.const 0)
  have hinner := Race4.Poly.rat_sum (Race4.Poly.map (hw.rat_mul hz) (hrvs.comp Race4.Poly.fst))
  exact Race4.Poly.map hinner (Race4.Poly.const (List.range (meshN + 1)))

private lemma poly_r0CtrlEvalRaw : Race4.Poly r0CtrlEvalRaw := by
  have hds : Race4.Poly (fun q : FourField => q.1) := Race4.Poly.fst
  have hi : Race4.Poly (fun q : FourField => q.2.1) := Race4.Poly.snd.fst'
  have hzs : Race4.Poly (fun q : FourField => q.2.2.1) := Race4.Poly.snd.snd'.fst'
  have hord : Race4.Poly (fun q : FourField => q.2.2.2) := Race4.Poly.snd.snd'.snd'
  have hws := poly_lpSolveRaw.comp (hds.prod_mk hi)
  have hoi := hord.list_getD hi (Race4.Poly.const (0, 0))
  have hpairs := poly_orderedRivalPairIdxsRaw hds hi
  have hprng := Race4.Poly.range_length hpairs
  have hq : Race4.Poly (fun v : (FourField × ℕ) × ℕ => v.1.1) := Race4.Poly.fst.fst'
  have hk : Race4.Poly (fun v : (FourField × ℕ) × ℕ => v.1.2) := Race4.Poly.fst.snd'
  have hidx : Race4.Poly (fun v : (FourField × ℕ) × ℕ => v.2) := Race4.Poly.snd
  have hpr := (hpairs.comp hq).list_getD hidx (Race4.Poly.const (0, 0))
  have ho1 := (hord.comp hq).list_getD hpr.fst' (Race4.Poly.const (0, 0))
  have ho2 := (hord.comp hq).list_getD hpr.snd' (Race4.Poly.const (0, 0))
  have hpos := poly_lookupSig2.comp (poly_sig2FromOrd (hoi.comp hq) ho1 ho2)
  have hw := (hws.comp hq).list_getD hidx (Race4.Poly.const 0)
  have hz := (hzs.comp hq).list_getD
    ((hpos.nat_mul (Race4.Poly.const (meshN + 1))).nat_add hk) (Race4.Poly.const 0)
  have hinner := Race4.Poly.rat_sum (Race4.Poly.map (hw.rat_mul hz) (hprng.comp Race4.Poly.fst))
  exact Race4.Poly.map hinner (Race4.Poly.const (List.range (meshN + 1)))

private lemma poly_zEtaRaw : Race4.Poly zEtaRaw := by
  have hds : Race4.Poly (fun q : FourField => q.1) := Race4.Poly.fst
  have hi : Race4.Poly (fun q : FourField => q.2.1) := Race4.Poly.snd.fst'
  have hη : Race4.Poly (fun q : FourField => q.2.2.1.headD 0) :=
    (Race4.Poly.headD (0 : ℚ)).comp Race4.Poly.snd.snd'.fst'
  have hord : Race4.Poly (fun q : FourField => q.2.2.2) := Race4.Poly.snd.snd'.snd'
  have ht := hds.list_getD hi (Race4.Poly.const 0)
  have hri := (hord.list_getD hi (Race4.Poly.const (0, 0))).fst'
  have hq : Race4.Poly (fun u : FourField × ℕ => u.1) := Race4.Poly.fst
  have hk : Race4.Poly (fun u : FourField × ℕ => u.2) := Race4.Poly.snd
  have hx := Race4.Poly.rat_sum (Race4.Poly.map
    (Race4.Poly.ite_prop
      ((((hord.comp hq).list_getD hk (Race4.Poly.const ((0, 0) : ℕ × ℕ))).fst').nat_lt
        (hri.comp hq))
      ((hds.comp hq).list_getD hk (Race4.Poly.const (0 : ℚ)))
      (Race4.Poly.const (0 : ℚ)))
    (Race4.Poly.range_length hds))
  have ht' := ht.comp hq
  have hx' := hx.comp hq
  have hη' := hη.comp hq
  have hv := (Race4.Poly.const (1 : ℚ)).rat_sub (hk.rat_ofNat.rat_div (Race4.Poly.const (meshN : ℚ)))
  have h1v := (Race4.Poly.const (1 : ℚ)).rat_sub hv
  have htv := ht'.rat_mul hv
  have hx1v := hx'.rat_mul h1v
  have hxvη := (hx'.rat_mul hv).rat_div hη'
  have hbranch := Race4.Poly.ite_prop (hη'.rat_eq (Race4.Poly.const 0))
    (htv.rat_min hx1v)
    (htv.rat_min (hx1v.rat_min hxvη))
  have hbody := (ht'.rat_mul h1v).rat_add hbranch
  exact (Race4.Poly.map hbody (Race4.Poly.const (List.range (meshN + 1)))).congr fun q => by
    dsimp only [zEtaRaw, smoothedControlBreakpointQ]
    have hfm : ∀ (l : List ℕ),
        l.flatMap (fun a : ℕ => [(a : ℚ)]) = l.map (fun a : ℕ => (a : ℚ)) := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, ih]
    change _ = List.map (_ : ℚ → ℚ) ((List.range (meshN + 1)).flatMap (fun a : ℕ => [(a : ℚ)]))
    rw [hfm, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    dsimp only [Function.comp_apply]
    try (split_ifs <;> first | rfl | contradiction)

/-! ### Public `TM2ComputableInPolyTime` theorems -/

private lemma map_cast_rfl (l : List Γ') : l.map (cast rfl) = l := by
  rw [show (cast rfl : Γ' → Γ') = _root_.id from funext fun _ => rfl, List.map_id]

theorem tm2_singleRivalWeights_of_eq
    (heq : ∀ inp : SingleRivalWeightsInput,
      singleRivalWeightsRaw ((allVertices inp.1.n).map inp.1.d, vertexIdx inp.1.i) =
        singleRivalWeights inp.1.n inp.1.d inp.1.i) :
    Nonempty (TM2ComputableInPolyTime finEncSingleRivalWeights finEncListRat
      (fun inp : SingleRivalWeightsInput => singleRivalWeights inp.1.n inp.1.d inp.1.i)) :=
  poly_toTM2_wrapped finEncSingleRivalWeights rfl
    (fun inp => Raw2.mk ((allVertices inp.1.n).map inp.1.d) (vertexIdx inp.1.i))
    (fun inp => by
      change _ = Γ'.bra :: (encodeSimplexVertex inp.1).map (cast rfl) ++ [Γ'.ket]
      rw [map_cast_rfl, encodeSimplexVertex_raw2])
    (fun r => singleRivalWeightsRaw (r.ds, r.iIdx))
    (poly_singleRivalWeightsRaw.comp poly_raw2Unpack)
    _ heq

theorem tm2_lpSolve :
    Nonempty (TM2ComputableInPolyTime finEncR0LP finEncListRat lpSolve) :=
  poly_toTM2_wrapped finEncR0LP rfl
    (fun inp => Raw2.mk ((allVertices inp.1.n).map inp.1.d) (vertexIdx inp.1.i))
    (fun inp => by
      change _ = Γ'.bra :: (encodeSimplexVertex inp.1).map (cast rfl) ++ [Γ'.ket]
      rw [map_cast_rfl, encodeSimplexVertex_raw2])
    (fun r => lpSolveRaw (r.ds, r.iIdx))
    (poly_lpSolveRaw.comp poly_raw2Unpack)
    lpSolve (fun _ => rfl)

theorem tm2_avgSingleRival_of_eq
    (heq : ∀ inp : SingleRivalInput,
      avgSingleRivalRaw
        ((allVertices inp.base.n).map inp.base.d,
         vertexIdx inp.base.i,
         allPermanentOrders1.flatMap fun π1 => (List.finRange (meshN + 1)).map (inp.Z1 π1),
         orderPairs inp.π) =
        avgSingleRivalList inp) :
    Nonempty (TM2ComputableInPolyTime finEncSingleRival finEncListRat avgSingleRivalList) :=
  poly_toTM2_wrapped finEncSingleRival rfl
    (fun inp => Raw4.mk ((allVertices inp.base.n).map inp.base.d)
      (Raw3Tail.mk (vertexIdx inp.base.i)
        (Raw2Tail.mk
          (allPermanentOrders1.flatMap fun π1 => (List.finRange (meshN + 1)).map (inp.Z1 π1))
          (rawOrder inp.π))))
    (fun inp => by
      change _ = Γ'.bra :: (encodeSingleRival inp).map (cast rfl) ++ [Γ'.ket]
      rw [map_cast_rfl]
      exact encodeFour_raw4 inp.base _ inp.π)
    (fun r => avgSingleRivalRaw r.toFourField)
    (poly_avgSingleRivalRaw.comp poly_raw4ToFourField)
    avgSingleRivalList (fun inp => by
      dsimp only [Raw4.toFourField]
      rw [rawOrder_map]
      exact heq inp)

theorem tm2_r0CtrlEval_of_eq
    (heq : ∀ inp : R0EvalInput,
      r0CtrlEvalRaw
        ((allVertices inp.lpIn.1.n).map inp.lpIn.1.d,
         vertexIdx inp.lpIn.1.i,
         allPermanentOrders2.flatMap fun π2 => (List.finRange (meshN + 1)).map (inp.Z2 π2),
         orderPairs inp.π) =
        r0CtrlEval inp) :
    Nonempty (TM2ComputableInPolyTime finEncR0Eval finEncListRat r0CtrlEval) :=
  poly_toTM2_wrapped finEncR0Eval rfl
    (fun inp => Raw4.mk ((allVertices inp.lpIn.1.n).map inp.lpIn.1.d)
      (Raw3Tail.mk (vertexIdx inp.lpIn.1.i)
        (Raw2Tail.mk
          (allPermanentOrders2.flatMap fun π2 => (List.finRange (meshN + 1)).map (inp.Z2 π2))
          (rawOrder inp.π))))
    (fun inp => by
      change _ = Γ'.bra :: (encodeR0Eval inp).map (cast rfl) ++ [Γ'.ket]
      rw [map_cast_rfl]
      exact encodeFour_raw4 inp.lpIn.1 _ inp.π)
    (fun r => r0CtrlEvalRaw r.toFourField)
    (poly_r0CtrlEvalRaw.comp poly_raw4ToFourField)
    r0CtrlEval (fun inp => by
      dsimp only [Raw4.toFourField]
      rw [rawOrder_map]
      exact heq inp)

theorem tm2_zEta_of_eq
    (heq : ∀ inp : ZEtaInput,
      zEtaRaw
        ((allVertices inp.base.n).map inp.base.d,
         vertexIdx inp.base.i,
         [inp.η],
         orderPairs inp.π) =
        zEtaList inp) :
    Nonempty (TM2ComputableInPolyTime finEncZEta finEncListRat zEtaList) :=
  poly_toTM2_wrapped finEncZEta rfl
    (fun inp => Raw4.mk ((allVertices inp.base.n).map inp.base.d)
      (Raw3Tail.mk (vertexIdx inp.base.i)
        (Raw2Tail.mk [inp.η] (rawOrder inp.π))))
    (fun inp => by
      change _ = Γ'.bra :: (encodeZEta inp).map (cast rfl) ++ [Γ'.ket]
      rw [map_cast_rfl]
      have h := encodeFour_raw4 inp.base [inp.η] inp.π
      simpa [encodeZEta, ClmDControls.encodeListRat] using h)
    (fun r => zEtaRaw r.toFourField)
    (poly_zEtaRaw.comp poly_raw4ToFourField)
    zEtaList (fun inp => by
      dsimp only [Raw4.toFourField]
      rw [rawOrder_map]
      exact heq inp)

end UL.Proof_clm_d_controls.RaceP
