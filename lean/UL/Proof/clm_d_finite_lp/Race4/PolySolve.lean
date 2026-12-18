import Mathlib
import UL.Stmt.clm_d_finite_lp
import UL.Proof.clm_d_finite_lp.Race4.PolyCore
import UL.Proof.clm_d_finite_lp.Race4.PolyArith
import UL.Proof.clm_d_finite_lp.Race4.VertexLP
import UL.Proof.clm_d_finite_lp.Race4.ReducedLP

set_option autoImplicit false

namespace UL.Proof_clm_d_finite_lp.Race4

open UL UL.ClmDFiniteLP

/-! ### Curried wrappers for instant higher-order unification -/

private lemma pfst {α β γ : Type} [PEnc α] [PEnc β] [PEnc γ]
    {f : α → γ} (hf : Poly f) : Poly (fun p : α × β => f p.1) := by
  have h := Poly.comp hf (Poly.fst (α := α) (β := β))
  exact h

private lemma pmap {α β γ : Type} [PEnc α] [PEnc β] [PEnc γ]
    {xs : α → List β} {f : α → β → γ}
    (hxs : Poly xs) (hf : Poly (fun p : α × β => f p.1 p.2)) :
    Poly (fun a => (xs a).map (f a)) := by
  have h := Poly.map hf hxs
  exact h

private lemma pflatMap {α β γ : Type} [PEnc α] [PEnc β] [PEnc γ]
    {xs : α → List β} {f : α → β → List γ}
    (hxs : Poly xs) (hf : Poly (fun p : α × β => f p.1 p.2)) :
    Poly (fun a => (xs a).flatMap (f a)) := by
  have h := Poly.flatMap hf hxs
  exact h

private lemma pfilter {α β : Type} [PEnc α] [PEnc β]
    {xs : α → List β} {p : α → β → Bool}
    (hxs : Poly xs) (hp : Poly (fun q : α × β => p q.1 q.2)) :
    Poly (fun a => (xs a).filter (p a)) := by
  have h := Poly.filter hp hxs
  exact h

private lemma pall {α β : Type} [PEnc α] [PEnc β]
    {xs : α → List β} {p : α → β → Bool}
    (hxs : Poly xs) (hp : Poly (fun q : α × β => p q.1 q.2)) :
    Poly (fun a => (xs a).all (p a)) := by
  have h := Poly.all hp hxs
  exact h

private lemma pfind? {α β : Type} [PEnc α] [PEnc β]
    {xs : α → List β} {p : α → β → Bool}
    (hxs : Poly xs) (hp : Poly (fun q : α × β => p q.1 q.2)) :
    Poly (fun a => (xs a).find? (p a)) := by
  have h := Poly.find? hp hxs
  exact h

private lemma pfindSome? {α β γ : Type} [PEnc α] [PEnc β] [PEnc γ]
    {xs : α → List β} {f : α → β → Option γ}
    (hxs : Poly xs) (hf : Poly (fun q : α × β => f q.1 q.2)) :
    Poly (fun a => (xs a).findSome? (f a)) := by
  have h := Poly.findSome? hf hxs
  exact h

private lemma pzipWith {α β γ δ : Type} [PEnc α] [PEnc β] [PEnc γ] [PEnc δ]
    {xs : α → List β} {ys : α → List γ} {f : α → β → γ → δ}
    (hxs : Poly xs) (hys : Poly ys) (hf : Poly (fun q : α × β × γ => f q.1 q.2.1 q.2.2)) :
    Poly (fun a => List.zipWith (f a) (xs a) (ys a)) := by
  have h := Poly.zipWith hf hxs hys
  exact h

private lemma popt {α β γ : Type} [PEnc α] [PEnc β] [PEnc γ]
    {o : α → Option β} {fn : α → γ} {fs : α → β → γ}
    (ho : Poly o) (hn : Poly fn) (hs : Poly (fun q : α × β => fs q.1 q.2)) :
    Poly (fun a => match o a with | none => fn a | some b => fs a b) := by
  have h := Poly.option_elim ho hn hs
  exact h

private lemma poly_foldl_min_branches (abs : List (ℚ × ℚ)) :
    ∀ {init : ℚ → ℚ}, Poly init →
      Poly (fun y : ℚ => (abs.map fun ab => (y - ab.2) / ab.1).foldl min (init y)) := by
  induction abs with
  | nil => intro init hinit; exact hinit
  | cons ab rest ih =>
    intro init hinit
    have hval : Poly (fun y : ℚ => (y - ab.2) / ab.1) :=
      ((Poly.id (α := ℚ)).rat_sub (Poly.const ab.2)).rat_div (Poly.const ab.1)
    have hres := ih (hinit.rat_min hval)
    exact hres

private lemma poly_invCurveMax' (S : List RegionRule) : Poly (invCurveMax S) := by
  have hinit : Poly (fun y : ℚ => y / deltaQ) :=
    (Poly.id (α := ℚ)).rat_div (Poly.const deltaQ)
  have helse := poly_foldl_min_branches
    ((S.flatMap curveBranches).filter (fun ab => 0 < ab.1)) hinit
  have hle : Poly (fun y : ℚ => decide (y ≤ 0)) :=
    (Poly.id (α := ℚ)).rat_le (Poly.const (0 : ℚ))
  refine (hle.ite (Poly.const (0 : ℚ)) helse).congr fun y => ?_
  unfold invCurveMax
  by_cases h : y ≤ 0
  · rw [decide_eq_true h, if_pos rfl, if_pos h]
  · rw [decide_eq_false h, if_neg Bool.false_ne_true, if_neg h]

/-! ### `Poly` for `VertexLP` (at fixed dimension `K`) -/

lemma poly_allTuples {α β : Type} [PEnc α] [PEnc β] (k : ℕ)
    {xs : α → List β} (hxs : Poly xs) :
    Poly (fun a => VertexLP.allTuples (xs a) k) := by
  induction k with
  | zero => exact Poly.const [[]]
  | succ k ih =>
    change Poly (fun a => (xs a).flatMap fun c => (VertexLP.allTuples (xs a) k).map fun tl => c :: tl)
    refine pflatMap hxs ?_
    refine pmap (ih.comp Poly.fst) ?_
    exact (Poly.snd.comp Poly.fst).cons' Poly.snd

lemma poly_evalRowList {α : Type} [PEnc α] (K : ℕ)
    {row x : α → List ℚ} (hrow : Poly row) (hx : Poly x) :
    Poly (fun a => VertexLP.evalRowList K (row a) (x a)) := by
  unfold VertexLP.evalRowList
  refine Poly.rat_sum (pmap (Poly.const (List.range K)) ?_)
  exact ((hrow.comp Poly.fst).list_getD Poly.snd (Poly.const 0)).rat_mul
    ((hx.comp Poly.fst).list_getD Poly.snd (Poly.const 0))

lemma poly_swapRows {α : Type} [PEnc α]
    {mat : α → List (List ℚ)} {i j : α → ℕ}
    (hmat : Poly mat) (hi : Poly i) (hj : Poly j) :
    Poly (fun a => VertexLP.swapRows (mat a) (i a) (j a)) := by
  unfold VertexLP.swapRows
  refine pmap (Poly.range_length hmat) ?_
  have hm := hmat.comp (Poly.fst (α := α) (β := ℕ))
  have hi' := hi.comp (Poly.fst (α := α) (β := ℕ))
  have hj' := hj.comp (Poly.fst (α := α) (β := ℕ))
  have hk : Poly (fun p : α × ℕ => p.2) := Poly.snd
  exact Poly.ite_prop (hk.nat_eq hi')
    (hm.list_getD hj' (Poly.const []))
    (Poly.ite_prop (hk.nat_eq hj')
      (hm.list_getD hi' (Poly.const []))
      (hm.list_getD hk (Poly.const [])))

lemma poly_gjStep (K col : ℕ) : Poly (VertexLP.gjStep K col) := by
  have hfind : Poly (fun mat : List (List ℚ) =>
      (List.range K).find? (fun i => decide (col ≤ i) && decide ((mat.getD i []).getD col 0 ≠ 0))) := by
    refine pfind? (Poly.const (List.range K)) ?_
    have h1 := (Poly.const col).nat_le (Poly.snd (α := List (List ℚ)) (β := ℕ))
    have hrow := (Poly.fst (α := List (List ℚ)) (β := ℕ)).list_getD Poly.snd (Poly.const [])
    have hent := hrow.list_getD (Poly.const col) (Poly.const 0)
    exact h1.bool_and (hent.rat_ne (Poly.const 0))
  have hsome : Poly (fun q : List (List ℚ) × ℕ =>
      let mat1 := VertexLP.swapRows q.1 col q.2
      let pivRow := mat1.getD col []
      let piv := pivRow.getD col 0
      let normPiv := pivRow.map (· / piv)
      some ((List.range K).map fun i =>
        if i = col then normPiv
        else
          let r := mat1.getD i []
          let fac := r.getD col 0
          List.zipWith (fun a b => a - fac * b) r normPiv)) := by
    dsimp only
    have hmat1 : Poly (fun q : List (List ℚ) × ℕ => VertexLP.swapRows q.1 col q.2) :=
      poly_swapRows Poly.fst (Poly.const col) Poly.snd
    have hpivRow := hmat1.list_getD (Poly.const col) (Poly.const [])
    have hpiv := hpivRow.list_getD (Poly.const col) (Poly.const 0)
    have hnormPiv : Poly (fun q : List (List ℚ) × ℕ =>
        ((VertexLP.swapRows q.1 col q.2).getD col []).map
          (· / ((VertexLP.swapRows q.1 col q.2).getD col []).getD col 0)) := by
      have hpiv' := pfst (β := ℚ) hpiv
      have hdiv := (Poly.snd (α := List (List ℚ) × ℕ) (β := ℚ)).rat_div hpiv'
      have h := Poly.map hdiv hpivRow
      exact h
    refine Poly.option_some' (pmap (Poly.const (List.range K)) ?_)
    have hmat1' := pfst (β := ℕ) hmat1
    have hnormPiv' := pfst (β := ℕ) hnormPiv
    have hr := hmat1'.list_getD (Poly.snd (α := List (List ℚ) × ℕ) (β := ℕ))
      (Poly.const [])
    have hfac := hr.list_getD (Poly.const col) (Poly.const 0)
    have hfac' := pfst (β := ℚ × ℚ) hfac
    have hsnd := Poly.snd (α := (List (List ℚ) × ℕ) × ℕ) (β := ℚ × ℚ)
    have hzipBody := hsnd.fst'.rat_sub (hfac'.rat_mul hsnd.snd')
    have hzip := Poly.zipWith hzipBody hr hnormPiv'
    have hres := Poly.ite_prop
      ((Poly.snd (α := List (List ℚ) × ℕ) (β := ℕ)).nat_eq (Poly.const col))
      hnormPiv' hzip
    exact hres
  refine (Poly.option_elim hfind Poly.option_none hsome).congr fun mat => ?_
  unfold VertexLP.gjStep
  cases (List.range K).find?
      (fun i => decide (col ≤ i) && decide ((mat.getD i []).getD col 0 ≠ 0)) <;> rfl

lemma poly_gjLoop (K : ℕ) (cols : List ℕ) : Poly (VertexLP.gjLoop K cols) := by
  induction cols with
  | nil => exact Poly.option_some
  | cons col rest ih =>
    refine (Poly.option_elim (poly_gjStep K col) Poly.option_none (ih.comp Poly.snd)).congr
      fun mat => ?_
    simp only [VertexLP.gjLoop]
    cases VertexLP.gjStep K col mat <;> rfl

lemma poly_gaussJordanSolve (K : ℕ) : Poly (VertexLP.gaussJordanSolve K) := by
  have hsome : Poly (fun q : List (List ℚ) × List (List ℚ) =>
      some ((List.range K).map fun i => (q.2.getD i []).getD K 0)) := by
    refine Poly.option_some' (pmap (Poly.const (List.range K)) ?_)
    exact ((Poly.snd.comp Poly.fst).list_getD Poly.snd (Poly.const [])).list_getD
      (Poly.const K) (Poly.const 0)
  refine (Poly.option_elim (poly_gjLoop K (List.range K)) Poly.option_none hsome).congr
    fun mat => ?_
  unfold VertexLP.gaussJordanSolve
  cases VertexLP.gjLoop K (List.range K) mat <;> rfl

lemma poly_toAugMat (K : ℕ) : Poly (VertexLP.toAugMat K) := by
  unfold VertexLP.toAugMat
  refine pmap Poly.id ?_
  have hc : Poly (fun p : List (List ℚ × ℚ) × (List ℚ × ℚ) => p.2) := Poly.snd
  have hrow := Poly.map
    ((hc.fst'.comp Poly.fst).list_getD Poly.snd (Poly.const 0))
    (Poly.const (List.range K))
  exact hrow.append' hc.snd'.singleton

lemma poly_checkAllIneqs {α : Type} [PEnc α] (K : ℕ)
    {ineqs : α → List (List ℚ × ℚ)} {x : α → List ℚ}
    (hineqs : Poly ineqs) (hx : Poly x) :
    Poly (fun a => VertexLP.checkAllIneqs K (ineqs a) (x a)) := by
  unfold VertexLP.checkAllIneqs
  refine pall hineqs ?_
  exact (poly_evalRowList K (Poly.snd.fst') (hx.comp Poly.fst)).rat_le (Poly.snd.snd')

lemma poly_solveBoundedLP (K : ℕ) : Poly (VertexLP.solveBoundedLP K) := by
  unfold VertexLP.solveBoundedLP
  refine pfindSome? (poly_allTuples K Poly.id) ?_
  have hgj := (poly_gaussJordanSolve K).comp ((poly_toAugMat K).comp
    (Poly.snd (α := List (List ℚ × ℚ)) (β := List (List ℚ × ℚ))))
  have hsome : Poly (fun q : (List (List ℚ × ℚ) × List (List ℚ × ℚ)) × List ℚ =>
      if VertexLP.checkAllIneqs K q.1.1 q.2 then some q.2 else none) :=
    (poly_checkAllIneqs K (Poly.fst.comp Poly.fst) Poly.snd).ite
      Poly.snd.option_some' Poly.option_none
  refine (Poly.option_elim hgj Poly.option_none hsome).congr fun p => ?_
  cases VertexLP.gaussJordanSolve K (VertexLP.toAugMat K p.2) <;> rfl

/-! ### `Poly` for `ReducedLP` -/

lemma poly_solveDominant : Poly ReducedLP.solveDominant := by
  unfold ReducedLP.solveDominant
  have hp0 : Poly (fun ps : List ℚ => ps.getD 0 0) :=
    Poly.id.list_getD (Poly.const 0) (Poly.const 0)
  have hd0 : Poly (fun ps : List ℚ => 1 - (1 - ps.getD 0 0) / deltaQ) :=
    (Poly.const 1).rat_sub (((Poly.const 1).rat_sub hp0).rat_div (Poly.const deltaQ))
  have htail : Poly (fun ps : List ℚ => ps.tail.map (fun q => q / deltaQ)) := by
    have h := Poly.map ((Poly.snd (α := List ℚ) (β := ℚ)).rat_div (Poly.const deltaQ))
      (Poly.id (α := List ℚ)).tail'
    exact h
  have hres := ((Poly.const capMQ).rat_le hd0).ite (hd0.cons' htail).option_some' Poly.option_none
  exact hres

lemma poly_insertNat : Poly (fun p : List ℕ × ℕ => ReducedLP.insertNat p.2 p.1) := by
  unfold ReducedLP.insertNat
  have hle : Poly (fun p : List ℕ × ℕ => p.1.filter (fun y => decide (y ≤ p.2))) := by
    have h := Poly.filter
      ((Poly.snd (α := List ℕ × ℕ) (β := ℕ)).nat_le (Poly.fst (α := List ℕ × ℕ) (β := ℕ)).snd')
      (Poly.fst (α := List ℕ) (β := ℕ))
    exact h
  have hgt : Poly (fun p : List ℕ × ℕ => p.1.filter (fun y => decide (p.2 < y))) := by
    have h := Poly.filter
      ((Poly.fst (α := List ℕ × ℕ) (β := ℕ)).snd'.nat_lt (Poly.snd (α := List ℕ × ℕ) (β := ℕ)))
      (Poly.fst (α := List ℕ) (β := ℕ))
    exact h
  exact (hle.append' Poly.snd.singleton).append' hgt

private lemma insertNat_enc_sum (x : ℕ) (xs : List ℕ) :
    ((ReducedLP.insertNat x xs).map (fun y => (PEnc.enc y).length)).sum =
      (xs.map (fun y => (PEnc.enc y).length)).sum + (PEnc.enc x).length := by
  have hpart : ∀ (l : List ℕ),
      ((l.filter (fun y => decide (y ≤ x))).map (fun y => (PEnc.enc y).length)).sum +
      ((l.filter (fun y => decide (x < y))).map (fun y => (PEnc.enc y).length)).sum =
      (l.map (fun y => (PEnc.enc y).length)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons y ys ih =>
      by_cases h : y ≤ x
      · have h2 : ¬ (x < y) := by omega
        simp only [List.filter_cons, h, h2, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.map_cons, List.sum_cons]
        omega
      · have h2 : x < y := by omega
        simp only [List.filter_cons, h, h2, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.map_cons, List.sum_cons]
        omega
  simp only [ReducedLP.insertNat, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton]
  have := hpart xs
  omega

private lemma foldl_insertNat_enc_sum (xs acc : List ℕ) :
    ((xs.foldl (fun a x => ReducedLP.insertNat x a) acc).map (fun y => (PEnc.enc y).length)).sum =
      (acc.map (fun y => (PEnc.enc y).length)).sum +
      (xs.map (fun y => (PEnc.enc y).length)).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, insertNat_enc_sum, List.map_cons, List.sum_cons]
    omega

lemma poly_sortNats : Poly ReducedLP.sortNats := by
  unfold ReducedLP.sortNats
  refine Poly.foldl_raw poly_insertNat (Poly.const []) Poly.id Polynomial.X fun xs k _ => ?_
  rw [enc_list_length, foldl_insertNat_enc_sum, Polynomial.eval_X, enc_list_length]
  simp only [List.map_nil, List.sum_nil, zero_add]
  have hsub : ((xs.take k).map (fun y => (PEnc.enc y).length)).sum ≤
      (xs.map (fun y => (PEnc.enc y).length)).sum := by
    have hsplit : xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
    conv_rhs => rw [hsplit, List.map_append, List.sum_append]
    omega
  omega

lemma poly_mkRow {α : Type} [PEnc α] (K : ℕ)
    {terms : α → List (ℕ × ℚ)} {rhs : α → ℚ}
    (hterms : Poly terms) (hrhs : Poly rhs) :
    Poly (fun a => ReducedLP.mkRow K (terms a) (rhs a)) := by
  unfold ReducedLP.mkRow
  refine (pmap (Poly.const (List.range K)) ?_).prod_mk hrhs
  have hflt := Poly.filter
    ((Poly.snd (α := α × ℕ) (β := ℕ × ℚ)).fst'.nat_beq
      (Poly.fst (α := α × ℕ) (β := ℕ × ℚ)).snd')
    (pfst (β := ℕ) hterms)
  have hres := Poly.rat_sum (Poly.map (Poly.snd (α := α × ℕ) (β := ℕ × ℚ)).snd' hflt)
  exact hres

lemma poly_negTerms {α : Type} [PEnc α] {terms : α → List (ℕ × ℚ)} (hterms : Poly terms) :
    Poly (fun a => (terms a).map fun t => (t.1, -t.2)) := by
  have hs := Poly.snd (α := α) (β := ℕ × ℚ)
  have h := Poly.map (hs.fst'.prod_mk hs.snd'.rat_neg) hterms
  exact h

lemma poly_mkEq {α : Type} [PEnc α] (K : ℕ)
    {terms : α → List (ℕ × ℚ)} {rhs : α → ℚ}
    (hterms : Poly terms) (hrhs : Poly rhs) :
    Poly (fun a => ReducedLP.mkEq K (terms a) (rhs a)) :=
  (poly_mkRow K hterms hrhs).cons' (poly_mkRow K (poly_negTerms hterms) hrhs.rat_neg).singleton

lemma poly_prefWTerms {α : Type} [PEnc α] (T : ℕ)
    {c : α → List ℕ} {k : α → ℕ} (hc : Poly c) (hk : Poly k) :
    Poly (fun a => ReducedLP.prefWTerms T (c a) (k a)) := by
  unfold ReducedLP.prefWTerms
  have hflt := Poly.filter
    (((pfst (β := ℕ) hc).list_getD
      ((Poly.snd (α := α) (β := ℕ)).nat_add (Poly.const 1)) (Poly.const 0)).nat_le
      (pfst (β := ℕ) hk))
    (Poly.const (List.range T))
  have hres := Poly.map
    ((((Poly.const 3).nat_mul (Poly.snd (α := α) (β := ℕ))).nat_add (Poly.const 2)).prod_mk
      (Poly.const (1 : ℚ)))
    hflt
  exact hres

lemma poly_constCutIneqs {α : Type} [PEnc α] (T K : ℕ) (θ : ℚ)
    {c : α → List ℕ} {k : α → ℕ} (hc : Poly c) (hk : Poly k) :
    Poly (fun a => ReducedLP.constCutIneqs T K (c a) (k a) θ) := by
  unfold ReducedLP.constCutIneqs
  refine pflatMap (Poly.const (List.range T)) ?_
  have ht : Poly (fun p : α × ℕ => p.2) := Poly.snd
  have hc' := hc.comp (Poly.fst (α := α) (β := ℕ))
  have hk' := hk.comp (Poly.fst (α := α) (β := ℕ))
  have ha := hc'.list_getD ht (Poly.const 0)
  have hb := hc'.list_getD (ht.nat_add (Poly.const 1)) (Poly.const 0)
  have h3t := (Poly.const 3).nat_mul ht
  have hr1 := (poly_mkRow K (h3t.prod_mk (Poly.const (-1 : ℚ))).singleton (Poly.const (-θ))).singleton
  have hr2 := (poly_mkRow K ((h3t.nat_add (Poly.const 1)).prod_mk (Poly.const (1 : ℚ))).singleton
    (Poly.const θ)).singleton
  exact Poly.ite_prop (ha.nat_lt hb)
    ((Poly.ite_prop (hb.nat_le hk') hr1 (Poly.const [])).append'
      (Poly.ite_prop (hk'.nat_le ha) hr2 (Poly.const [])))
    (Poly.const [])

lemma poly_varCutIneqs {α : Type} [PEnc α] (T K hIdx : ℕ) (g : ℚ)
    {c : α → List ℕ} {k : α → ℕ} (hc : Poly c) (hk : Poly k) :
    Poly (fun a => ReducedLP.varCutIneqs T K (c a) (k a) hIdx g) := by
  unfold ReducedLP.varCutIneqs
  refine pflatMap (Poly.const (List.range T)) ?_
  have ht : Poly (fun p : α × ℕ => p.2) := Poly.snd
  have hc' := hc.comp (Poly.fst (α := α) (β := ℕ))
  have hk' := hk.comp (Poly.fst (α := α) (β := ℕ))
  have ha := hc'.list_getD ht (Poly.const 0)
  have hb := hc'.list_getD (ht.nat_add (Poly.const 1)) (Poly.const 0)
  have h3t := (Poly.const 3).nat_mul ht
  have hr1 := (poly_mkRow K
    ((Poly.const (hIdx, g)).cons' (h3t.prod_mk (Poly.const (-1 : ℚ))).singleton)
    (Poly.const 0)).singleton
  have hr2 := (poly_mkRow K
    (((h3t.nat_add (Poly.const 1)).prod_mk (Poly.const (1 : ℚ))).cons'
      (Poly.const [(hIdx, -g)]))
    (Poly.const 0)).singleton
  exact Poly.ite_prop (ha.nat_lt hb)
    ((Poly.ite_prop (hb.nat_le hk') hr1 (Poly.const [])).append'
      (Poly.ite_prop (hk'.nat_le ha) hr2 (Poly.const [])))
    (Poly.const [])

lemma poly_reducedRegionIneqs {α : Type} [PEnc α] (T K : ℕ)
    {m : α → ℕ} {c cuts : α → List ℕ} (hm : Poly m) (hc : Poly c) (hcuts : Poly cuts)
    (S : List RegionRule) :
    ∀ (mIdx cIdx : ℕ),
      Poly (fun a => ReducedLP.reducedRegionIneqs T K (m a) (c a) mIdx cIdx S (cuts a)) := by
  induction S with
  | nil => intro _ _; exact Poly.const []
  | cons r rest ih =>
    intro mIdx cIdx
    cases r with
    | fixed fb =>
      have hkh := hcuts.list_getD (Poly.const cIdx) (Poly.const 0)
      have hkhm := hcuts.list_getD (Poly.const (cIdx + 1)) (Poly.const 0)
      have hkH := hcuts.list_getD (Poly.const (cIdx + 2)) (Poly.const 0)
      have hph := poly_prefWTerms T hc hkh
      have hphNeg := poly_negTerms hph
      have hphmNeg := poly_negTerms (poly_prefWTerms T hc hkhm)
      have hpH := poly_prefWTerms T hc hkH
      have hcutIneqs :=
        ((poly_constCutIneqs T K fb.h hc hkh).append'
          (poly_constCutIneqs T K fb.H_minus hc hkhm)).append'
          (poly_constCutIneqs T K fb.H hc hkH)
      have hb1 := poly_mkRow K hphNeg
        ((Poly.const fb.l).rat_add (hkh.rat_ofNat.rat_mul (Poly.const fb.h))).rat_neg
      have hb2 := poly_mkRow K hph
        ((Poly.const fb.U).rat_add (hkh.rat_ofNat.rat_mul (Poly.const fb.h)))
      have hb3 := poly_mkRow K hpH
        ((Poly.const fb.V).rat_add (hkH.rat_ofNat.rat_mul (Poly.const fb.H)))
      have hb4 : Poly (fun a =>
          if 0 < fb.β then
            [ReducedLP.mkRow K ((ReducedLP.prefWTerms T (c a) ((cuts a).getD (cIdx + 1) 0)).map
              fun t => (t.1, -t.2))
              (-(fb.m + (((cuts a).getD (cIdx + 1) 0 : ℕ) : ℚ) * fb.H_minus))]
          else []) := by
        by_cases hβ : 0 < fb.β
        · simp only [hβ, ↓reduceIte]
          exact (poly_mkRow K hphmNeg
            ((Poly.const fb.m).rat_add
              (hkhm.rat_ofNat.rat_mul (Poly.const fb.H_minus))).rat_neg).singleton
        · simp only [hβ, ↓reduceIte]; exact Poly.const []
      have hreg := (hb1.cons' (hb2.cons' hb3.singleton)).append' hb4
      exact (hcutIneqs.append' hreg).append' (ih mIdx (cIdx + 3))
    | moving mb =>
      let hIdx := 3 * T + 3 * mIdx
      let uIdx := hIdx + 1
      let vIdx := hIdx + 2
      let tr := mb.fam.triple
      let g := tr.g
      let ν := tr.ν
      let wbar := tr.wbar
      have hkgH := hcuts.list_getD (Poly.const cIdx) (Poly.const 0)
      have hkH := hcuts.list_getD (Poly.const (cIdx + 1)) (Poly.const 0)
      have hcutGH := poly_varCutIneqs T K hIdx g hc hkgH
      have hcutH := poly_varCutIneqs T K hIdx 1 hc hkH
      have heqU := poly_mkEq K
        ((poly_prefWTerms T hc hkgH).append'
          (((Poly.const hIdx).prod_mk (hkgH.rat_ofNat.rat_mul (Poly.const g)).rat_neg).cons'
            (Poly.const [(uIdx, (-1 : ℚ))])))
        (Poly.const 0)
      have heqV := poly_mkEq K
        ((poly_prefWTerms T hc hkH).append'
          (((Poly.const hIdx).prod_mk hkH.rat_ofNat.rat_neg).cons'
            (Poly.const [(vIdx, (-1 : ℚ))])))
        (Poly.const 0)
      have heqW : Poly (fun _ : α => ReducedLP.mkEq K [(vIdx, 1), (uIdx, ν)] wbar) :=
        Poly.const _
      have hbox : Poly (fun _ : α =>
          [ReducedLP.mkRow K [(hIdx, -1)] (-mb.box.H0),
           ReducedLP.mkRow K [(hIdx, 1)] mb.box.H1,
           ReducedLP.mkRow K [(uIdx, -1)] (-mb.box.U0),
           ReducedLP.mkRow K [(uIdx, 1)] mb.box.U1]) := Poly.const _
      have hcnt : Poly (fun _ : α =>
          [ReducedLP.mkRow K [(hIdx, mb.a0 * g), (uIdx, 1)] 1,
           ReducedLP.mkRow K [(hIdx, -(mb.a1 * g)), (uIdx, -1)] (-1),
           ReducedLP.mkRow K [(hIdx, mb.b0 * (1 - g)), (uIdx, -1), (vIdx, 1)] 0,
           ReducedLP.mkRow K [(hIdx, -(mb.b1 * (1 - g))), (uIdx, 1), (vIdx, -1)] 0]) :=
        Poly.const _
      have hsecBody : Poly (fun x : α =>
          (List.range T).flatMap fun t =>
            let a := (c x).getD t 0
            let b := (c x).getD (t + 1) 0
            if decide (a < b) && decide (1 ≤ a) then
              [ReducedLP.mkRow K [(3 * t + 1, 1), (hIdx, -1)] 0]
            else []) := by
        refine pflatMap (Poly.const (List.range T)) ?_
        have ht : Poly (fun p : α × ℕ => p.2) := Poly.snd
        have hc' := hc.comp (Poly.fst (α := α) (β := ℕ))
        have ha := hc'.list_getD ht (Poly.const 0)
        have hb := hc'.list_getD (ht.nat_add (Poly.const 1)) (Poly.const 0)
        have hrow := (poly_mkRow K
          (((((Poly.const 3).nat_mul ht).nat_add (Poly.const 1)).prod_mk (Poly.const (1 : ℚ))).cons'
            (Poly.const [(hIdx, (-1 : ℚ))]))
          (Poly.const 0)).singleton
        exact ((ha.nat_lt hb).bool_and ((Poly.const 1).nat_le ha)).ite hrow (Poly.const [])
      have hsec := ((Poly.const (decide (mb.b0 < 2))).bool_and ((Poly.const 2).nat_le hm)).ite
        hsecBody (Poly.const [])
      exact (((((((hcutGH.append' hcutH).append' heqU).append' heqV).append' heqW).append'
        hbox).append' hcnt).append' hsec).append' (ih (mIdx + 1) (cIdx + 2))

lemma poly_reducedIneqs {α : Type} [PEnc α] (S : List RegionRule)
    {m : α → ℕ} {L R : α → List ℚ} {cuts : α → List ℕ}
    (hm : Poly m) (hrm : Poly (fun a => List.range (m a)))
    (hrm1 : Poly (fun a => List.range (m a + 1)))
    (hL : Poly L) (hR : Poly R) (hcuts : Poly cuts) :
    Poly (fun a => ReducedLP.reducedIneqs S (m a) (L a) (R a) (cuts a)) := by
  unfold ReducedLP.reducedIneqs
  let T := ReducedLP.numCuts S + 2
  let K := 3 * T + 3 * movingCount S
  have hc : Poly (fun a => ReducedLP.sortNats ([0, 1, m a] ++ cuts a)) := by
    have h := poly_sortNats.comp
      (((Poly.const (0 : ℕ)).cons' ((Poly.const (1 : ℕ)).cons' hm.singleton)).append' hcuts)
    exact h
  have hbox : Poly (fun _ : α => (List.range K).flatMap fun j =>
      [ReducedLP.mkRow K [(j, -1)] 0, ReducedLP.mkRow K [(j, 1)] 1]) := Poly.const _
  have hord1 : Poly (fun _ : α => (List.range T).map fun t =>
      ReducedLP.mkRow K [(3 * t, 1), (3 * t + 1, -1)] 0) := Poly.const _
  have hord2 : Poly (fun _ : α => (List.range (T - 1)).map fun t =>
      ReducedLP.mkRow K [(3 * (t + 1) + 1, 1), (3 * t, -1)] 0) := Poly.const _
  have htot : Poly (fun _ : α =>
      ReducedLP.mkEq K ((List.range T).map fun t => (3 * t + 2, (1 : ℚ))) 1) := Poly.const _
  have hblk : Poly (fun x : α =>
      (List.range T).flatMap fun t =>
        let c := ReducedLP.sortNats ([0, 1, m x] ++ cuts x)
        let a := c.getD t 0
        let b := c.getD (t + 1) 0
        (if a < b then
          [ReducedLP.mkRow K [(3 * t + 1, -1)] (-((L x).getD a 0)),
           ReducedLP.mkRow K [(3 * t, 1)] ((R x).getD (b - 1) 0)]
         else []) ++
        ((List.range (m x + 1)).filter (fun q => decide (a ≤ q) && decide (q ≤ b))).flatMap fun q =>
          let prefL := (((List.range (m x)).filter (fun j => decide (a ≤ j) && decide (j < q))).map
            (fun j => (L x).getD j 0)).sum
          let suffR := (((List.range (m x)).filter (fun j => decide (q ≤ j) && decide (j < b))).map
            (fun j => (R x).getD j 0)).sum
          [ReducedLP.mkRow K [(3 * t, ((b - q : ℕ) : ℚ)), (3 * t + 2, -1)] (-prefL),
           ReducedLP.mkRow K [(3 * t + 2, 1), (3 * t + 1, -((q - a : ℕ) : ℚ))] suffR]) := by
    refine pflatMap (Poly.const (List.range T)) ?_
    have ht : Poly (fun p : α × ℕ => p.2) := Poly.snd
    have hfst : Poly (fun p : α × ℕ => p.1) := Poly.fst
    have hc' := hc.comp hfst
    have ha := hc'.list_getD ht (Poly.const 0)
    have hb := hc'.list_getD (ht.nat_add (Poly.const 1)) (Poly.const 0)
    have h3t := (Poly.const 3).nat_mul ht
    have h3t1 := h3t.nat_add (Poly.const 1)
    have h3t2 := h3t.nat_add (Poly.const 2)
    have hpart1 := Poly.ite_prop (ha.nat_lt hb)
      ((poly_mkRow K (h3t1.prod_mk (Poly.const (-1 : ℚ))).singleton
          ((hL.comp hfst).list_getD ha (Poly.const 0)).rat_neg).cons'
        (poly_mkRow K (h3t.prod_mk (Poly.const (1 : ℚ))).singleton
          ((hR.comp hfst).list_getD (hb.nat_sub (Poly.const 1)) (Poly.const 0))).singleton)
      (Poly.const [])
    have hqs := Poly.filter
      (((pfst (β := ℕ) ha).nat_le Poly.snd).bool_and (Poly.snd.nat_le (pfst (β := ℕ) hb)))
      (hrm1.comp hfst)
    dsimp only
    refine hpart1.append' (pflatMap hqs ?_)
    have huf : Poly (fun u : (α × ℕ) × ℕ => u.1) := Poly.fst
    have hq : Poly (fun u : (α × ℕ) × ℕ => u.2) := Poly.snd
    have hux := hfst.comp huf
    have hua := ha.comp huf
    have hub := hb.comp huf
    have hprefL := Poly.rat_sum (Poly.map
      ((pfst (β := ℕ) (hL.comp hux)).list_getD Poly.snd (Poly.const 0))
      (Poly.filter
        (((pfst (β := ℕ) hua).nat_le Poly.snd).bool_and (Poly.snd.nat_lt (pfst (β := ℕ) hq)))
        (hrm.comp hux)))
    have hsuffR := Poly.rat_sum (Poly.map
      ((pfst (β := ℕ) (hR.comp hux)).list_getD Poly.snd (Poly.const 0))
      (Poly.filter
        (((pfst (β := ℕ) hq).nat_le Poly.snd).bool_and (Poly.snd.nat_lt (pfst (β := ℕ) hub)))
        (hrm.comp hux)))
    have hr1 := poly_mkRow K
      (((h3t.comp huf).prod_mk (hub.nat_sub hq).rat_ofNat).cons'
        ((h3t2.comp huf).prod_mk (Poly.const (-1 : ℚ))).singleton)
      hprefL.rat_neg
    have hr2 := poly_mkRow K
      (((h3t2.comp huf).prod_mk (Poly.const (1 : ℚ))).cons'
        ((h3t1.comp huf).prod_mk (hq.nat_sub hua).rat_ofNat.rat_neg).singleton)
      hsuffR
    have hpair := hr1.cons' hr2.singleton
    exact hpair
  have hreg := poly_reducedRegionIneqs T K hm hc hcuts S 0 0
  have hres := ((((hbox.append' hord1).append' hord2).append' htot).append' hblk).append' hreg
  exact hres

lemma poly_reconstructD {α : Type} [PEnc α] (T : ℕ)
    {m : α → ℕ} {c : α → List ℕ} {L R xs : α → List ℚ}
    (hrm : Poly (fun a => List.range (m a)))
    (hc : Poly c) (hL : Poly L) (hR : Poly R) (hxs : Poly xs) :
    Poly (fun a => ReducedLP.reconstructD T (m a) (c a) (L a) (R a) (xs a)) := by
  unfold ReducedLP.reconstructD
  refine pflatMap (Poly.const (List.range T)) ?_
  have hfst : Poly (fun p : α × ℕ => p.1) := Poly.fst
  have ht : Poly (fun p : α × ℕ => p.2) := Poly.snd
  have ha := (hc.comp hfst).list_getD ht (Poly.const 0)
  have hb := (hc.comp hfst).list_getD (ht.nat_add (Poly.const 1)) (Poly.const 0)
  have h3t := (Poly.const 3).nat_mul ht
  have hα := (hxs.comp hfst).list_getD h3t (Poly.const 0)
  have hβ := (hxs.comp hfst).list_getD (h3t.nat_add (Poly.const 1)) (Poly.const 0)
  have hW := (hxs.comp hfst).list_getD (h3t.nat_add (Poly.const 2)) (Poly.const 0)
  have hidxs := Poly.filter
    (((pfst (β := ℕ) ha).nat_le Poly.snd).bool_and (Poly.snd.nat_lt (pfst (β := ℕ) hb)))
    (hrm.comp hfst)
  have hlo := ((pfst (β := ℕ) (hL.comp hfst)).list_getD
    (Poly.snd (α := α × ℕ) (β := ℕ)) (Poly.const 0)).rat_max (pfst (β := ℕ) hα)
  have hhi := ((pfst (β := ℕ) (hR.comp hfst)).list_getD
    (Poly.snd (α := α × ℕ) (β := ℕ)) (Poly.const 0)).rat_min (pfst (β := ℕ) hβ)
  have hsumLo := Poly.rat_sum (Poly.map hlo hidxs)
  have hsumHi := Poly.rat_sum (Poly.map hhi hidxs)
  have hlam := (hsumHi.rat_beq hsumLo).ite (Poly.const 0)
    ((hW.rat_sub hsumLo).rat_div (hsumHi.rat_sub hsumLo))
  have hres := Poly.map (hlo.rat_add ((pfst (β := ℕ) hlam).rat_mul (hhi.rat_sub hlo))) hidxs
  exact hres

lemma poly_lowerBounds (S : List RegionRule) (exceptionalTop : Bool) :
    Poly (ReducedLP.lowerBounds S exceptionalTop) := by
  unfold ReducedLP.lowerBounds
  refine pmap (Poly.range_length Poly.id) ?_
  have hcond := (Poly.const exceptionalTop).bool_and
    ((Poly.snd (α := List ℚ) (β := ℕ)).nat_beq (Poly.const 0))
  have hinv := (poly_invCurveMax' S).comp
    ((Poly.fst (α := List ℚ) (β := ℕ)).list_getD Poly.snd (Poly.const 0))
  exact hcond.ite (Poly.const capMQ) hinv

lemma poly_upperBounds (exceptionalTop : Bool) :
    Poly (ReducedLP.upperBounds exceptionalTop) := by
  unfold ReducedLP.upperBounds
  refine pmap (Poly.range_length Poly.id) ?_
  have hcond := (Poly.const exceptionalTop).bool_and
    ((Poly.snd (α := List ℚ) (β := ℕ)).nat_beq (Poly.const 0))
  have hval := (Poly.const capMQ).rat_min
    (((Poly.fst (α := List ℚ) (β := ℕ)).list_getD Poly.snd (Poly.const 0)).rat_div
      (Poly.const deltaQ))
  exact hcond.ite (Poly.const capMQ) hval

lemma poly_checkPreOk (exceptionalTop : Bool)
    {L R : List ℚ → List ℚ} (hL : Poly L) (hR : Poly R) :
    Poly (fun ps => ReducedLP.checkPreOk exceptionalTop ps (L ps) (R ps)) := by
  unfold ReducedLP.checkPreOk
  have hp0 : Poly (fun ps : List ℚ => ps.getD 0 0) :=
    Poly.id.list_getD (Poly.const 0) (Poly.const 0)
  have htop := (Poly.const (!exceptionalTop)).bool_or
    (((Poly.const (deltaQ * capMQ)).rat_le hp0).bool_and (hp0.rat_le (Poly.const 1)))
  have hall := Poly.all
    (((hL.comp Poly.fst).list_getD Poly.snd (Poly.const 0)).rat_le
      ((hR.comp Poly.fst).list_getD Poly.snd (Poly.const 0)))
    (Poly.range_length Poly.id)
  exact htop.bool_and hall

lemma poly_solveRegion (S : List RegionRule) (exceptionalTop : Bool) :
    Poly (ReducedLP.solveRegion S exceptionalTop) := by
  unfold ReducedLP.solveRegion
  let T := ReducedLP.numCuts S + 2
  let K := 3 * T + 3 * movingCount S
  have hL := poly_lowerBounds S exceptionalTop
  have hR := poly_upperBounds exceptionalTop
  have hpre := poly_checkPreOk exceptionalTop hL hR
  have hrm : Poly (fun ps : List ℚ => List.range ps.length) := Poly.range_length Poly.id
  have hrm1 : Poly (fun ps : List ℚ => List.range (ps.length + 1)) := Poly.range_add_const Poly.id 1
  have hm : Poly (fun ps : List ℚ => ps.length) := Poly.list_length Poly.id
  refine hpre.ite ?_ Poly.option_none
  refine pfindSome? (poly_allTuples (ReducedLP.numCuts S) hrm1) ?_
  have hfst : Poly (fun p : List ℚ × List ℕ => p.1) := Poly.fst
  have hcuts : Poly (fun p : List ℚ × List ℕ => p.2) := Poly.snd
  have hm' := pfst (β := List ℕ) hm
  have hrm' := pfst (β := List ℕ) hrm
  have hrm1' := pfst (β := List ℕ) hrm1
  have hL' := pfst (β := List ℕ) hL
  have hR' := pfst (β := List ℕ) hR
  have hineqs := poly_reducedIneqs S hm' hrm' hrm1' hL' hR' hcuts
  have hsol := (poly_solveBoundedLP K).comp hineqs
  have hsome : Poly (fun q : (List ℚ × List ℕ) × List ℚ =>
      some (ReducedLP.reconstructD T q.1.1.length
        (ReducedLP.sortNats ([0, 1, q.1.1.length] ++ q.1.2))
        (ReducedLP.lowerBounds S exceptionalTop q.1.1)
        (ReducedLP.upperBounds exceptionalTop q.1.1) q.2)) := by
    have hqf : Poly (fun q : (List ℚ × List ℕ) × List ℚ => q.1) := Poly.fst
    have hqps := hfst.comp hqf
    have hqm := hm.comp hqps
    have hqrm := hrm.comp hqps
    have hqL := hL.comp hqps
    have hqR := hR.comp hqps
    have hqc := poly_sortNats.comp
      (((Poly.const (0 : ℕ)).cons' ((Poly.const (1 : ℕ)).cons' hqm.singleton)).append'
        (hcuts.comp hqf))
    have hrec := (poly_reconstructD T hqrm hqc hqL hqR
      (Poly.snd (α := List ℚ × List ℕ) (β := List ℚ))).option_some'
    exact hrec
  refine (Poly.option_elim hsol Poly.option_none hsome).congr fun p => ?_
  dsimp only [K, T]
  cases VertexLP.solveBoundedLP (3 * (ReducedLP.numCuts S + 2) + 3 * movingCount S)
      (ReducedLP.reducedIneqs S p.1.length (ReducedLP.lowerBounds S exceptionalTop p.1)
        (ReducedLP.upperBounds exceptionalTop p.1) p.2) <;> rfl

lemma poly_solveSubsets (Ss : List (List RegionRule)) : Poly (ReducedLP.solveSubsets Ss) := by
  induction Ss with
  | nil => exact Poly.option_none
  | cons S rest ih =>
    have h2 := Poly.option_elim (poly_solveRegion S true) ih
      (Poly.snd (α := List ℚ) (β := List ℚ)).option_some'
    refine (Poly.option_elim (poly_solveRegion S false) h2
      (Poly.snd (α := List ℚ) (β := List ℚ)).option_some').congr fun ps => ?_
    simp only [ReducedLP.solveSubsets]
    cases ReducedLP.solveRegion S false ps <;> cases ReducedLP.solveRegion S true ps <;> rfl

theorem poly_solveList (rules : List RegionRule) : Poly (ReducedLP.solveList rules) := by
  have hsub := (poly_solveSubsets (rules.sublists.filter fun S => !S.isEmpty)).option_getD
    (Poly.const [])
  refine (Poly.option_elim poly_solveDominant hsub Poly.snd).congr fun ps => ?_
  unfold ReducedLP.solveList
  cases ReducedLP.solveDominant ps <;> rfl

end UL.Proof_clm_d_finite_lp.Race4
