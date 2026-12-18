import Mathlib
import UL.Stmt.clm_d_finite_lp
import UL.Proof.clm_d_finite_lp.Race4.PolyCore
import UL.Proof.clm_d_finite_lp.Race4.PolyArith

set_option autoImplicit false

namespace UL.Proof_clm_d_finite_lp.Race4

open UL UL.ClmDFiniteLP

/-! ### Small `Poly` combinator helpers -/

private lemma poly_cons {α β : Type} [PEnc α] [PEnc β] {f : α → β} {g : α → List β}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => f a :: g a) :=
  hf.cons' hg

private lemma poly_append {α β : Type} [PEnc α] [PEnc β] {f g : α → List β}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => f a ++ g a) :=
  hf.append' hg

private lemma poly_list1 {α β : Type} [PEnc α] [PEnc β] {f : α → β}
    (hf : Poly f) : Poly (fun a => [f a]) :=
  poly_cons hf (Poly.const [])

private lemma poly_list2 {α β : Type} [PEnc α] [PEnc β] {f₁ f₂ : α → β}
    (h₁ : Poly f₁) (h₂ : Poly f₂) : Poly (fun a => [f₁ a, f₂ a]) :=
  poly_cons h₁ (poly_list1 h₂)

private lemma poly_list3 {α β : Type} [PEnc α] [PEnc β] {f₁ f₂ f₃ : α → β}
    (h₁ : Poly f₁) (h₂ : Poly f₂) (h₃ : Poly f₃) : Poly (fun a => [f₁ a, f₂ a, f₃ a]) :=
  poly_cons h₁ (poly_list2 h₂ h₃)

private lemma poly_list4 {α β : Type} [PEnc α] [PEnc β] {f₁ f₂ f₃ f₄ : α → β}
    (h₁ : Poly f₁) (h₂ : Poly f₂) (h₃ : Poly f₃) (h₄ : Poly f₄) :
    Poly (fun a => [f₁ a, f₂ a, f₃ a, f₄ a]) :=
  poly_cons h₁ (poly_list3 h₂ h₃ h₄)

private lemma poly_ite_dec {α β : Type} [PEnc α] [PEnc β]
    {P : α → Prop} {inst₁ inst₂ : DecidablePred P} {f g : α → β}
    (hp : Poly (fun a => @decide (P a) (inst₁ a))) (hf : Poly f) (hg : Poly g) :
    Poly (fun a => @ite _ (P a) (inst₂ a) (f a) (g a)) :=
  (Poly.ite hp hf hg).congr fun a => by
    cases inst₁ a with
    | isTrue h =>
      cases inst₂ a with
      | isTrue _ => rfl
      | isFalse hn => exact absurd h hn
    | isFalse h =>
      cases inst₂ a with
      | isTrue hp' => exact absurd hp' h
      | isFalse _ => rfl

private lemma poly_tc {α : Type} [PEnc α] {idx : α → ℕ} (hi : Poly idx) (c : ℚ) :
    Poly (fun a => (idx a, c)) :=
  hi.prod_mk (Poly.const c)

/-! ### Polynomial-time `invCurveMax` -/

private lemma poly_foldl_min_branches (abs : List (ℚ × ℚ)) :
    ∀ {init : ℚ → ℚ}, Poly init →
      Poly (fun y : ℚ => (abs.map fun ab => (y - ab.2) / ab.1).foldl min (init y)) := by
  induction abs with
  | nil =>
    intro init hinit
    exact hinit
  | cons ab rest ih =>
    intro init hinit
    have hbranch : Poly (fun y : ℚ => (y - ab.2) / ab.1) :=
      Poly.rat_div (Poly.rat_sub Poly.id (Poly.const ab.2)) (Poly.const ab.1)
    have hinit' : Poly (fun y : ℚ => min (init y) ((y - ab.2) / ab.1)) :=
      Poly.rat_min hinit hbranch
    have hres := ih hinit'
    exact hres

lemma poly_invCurveMax (S : List RegionRule) : Poly (invCurveMax S) := by
  have hinit : Poly (fun y : ℚ => y / deltaQ) :=
    Poly.rat_div Poly.id (Poly.const deltaQ)
  have hfold : Poly (fun y : ℚ =>
      (((S.flatMap curveBranches).filter (fun ab => 0 < ab.1)).map
        (fun ab => (y - ab.2) / ab.1)).foldl min (y / deltaQ)) :=
    poly_foldl_min_branches ((S.flatMap curveBranches).filter (fun ab => 0 < ab.1)) hinit
  have hle : Poly (fun y : ℚ => decide (y ≤ 0)) :=
    Poly.rat_le Poly.id (Poly.const (0 : ℚ))
  refine (Poly.ite hle (Poly.const (0 : ℚ)) hfold).congr fun y => ?_
  unfold invCurveMax
  by_cases h : y ≤ 0
  · rw [decide_eq_true h, if_pos rfl, if_pos h]
  · rw [decide_eq_false h, if_neg Bool.false_ne_true, if_neg h]

/-! ### Polynomial-time `linLe` and `linEq` -/

private lemma foldl_add_snd_eq (l : List (ℕ × ℚ)) (init : ℚ) :
    l.foldl (fun acc t => acc + t.2) init = init + (l.map Prod.snd).sum := by
  induction l generalizing init with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

lemma poly_linLe {α : Type} [PEnc α] {nv : α → ℕ} {terms : α → List (ℕ × ℚ)} {rhs : α → ℚ}
    (hrange : Poly (fun a => List.range (nv a))) (hterms : Poly terms) (hrhs : Poly rhs) :
    Poly (fun a => linLe (nv a) (terms a) (rhs a)) := by
  have hq1 := Poly.fst (α := α × ℕ) (β := ℕ × ℚ)
  have hq2 := Poly.snd (α := α × ℕ) (β := ℕ × ℚ)
  have hpred := Poly.nat_eq hq2.fst' hq1.snd'
  have hterms' := hterms.comp (Poly.fst (α := α) (β := ℕ))
  have hfilt := Poly.filter hpred hterms'
  have hsnds := Poly.map hq2.snd' hfilt
  have hcoeff := Poly.rat_sum hsnds
  have hcoeffs := Poly.map hcoeff hrange
  refine (Poly.ratLinIneq_mk.comp (hcoeffs.prod_mk hrhs)).congr fun a => ?_
  dsimp only
  simp only [linLe, RatLinIneq.mk.injEq, and_true]
  refine List.map_congr_left fun j _ => ?_
  rw [foldl_add_snd_eq, zero_add]

private lemma poly_negTerms {α : Type} [PEnc α] {terms : α → List (ℕ × ℚ)}
    (hterms : Poly terms) :
    Poly (fun a => (terms a).map (fun t => (t.1, -t.2))) := by
  have hs := Poly.snd (α := α) (β := ℕ × ℚ)
  have h := Poly.map (hs.fst'.prod_mk (Poly.rat_neg hs.snd')) hterms
  exact h

lemma poly_linEq {α : Type} [PEnc α] {nv : α → ℕ} {terms : α → List (ℕ × ℚ)} {rhs : α → ℚ}
    (hrange : Poly (fun a => List.range (nv a))) (hterms : Poly terms) (hrhs : Poly rhs) :
    Poly (fun a => linEq (nv a) (terms a) (rhs a)) := by
  have h := poly_list2 (poly_linLe hrange hterms hrhs)
    (poly_linLe hrange (poly_negTerms hterms) (Poly.rat_neg hrhs))
  exact h

/-! ### `List`-based (non-dependent) mirrors of `enumerateTrials` -/

def prefixTermsList (m k : ℕ) : List (ℕ × ℚ) :=
  ((List.range m).filter (fun j => decide (j < k))).map (fun j => (j, (1 : ℚ)))

def dominantTrialList (ps : List ℚ) : RatLP :=
  let m := ps.length
  let nonneg := (List.range m).map fun i => linLe m [(i, -1)] 0
  let sumEq := linEq m ((List.range m).map fun i => (i, 1)) 1
  let sorted := (List.range (m - 1)).map fun k => linLe m [(k + 1, 1), (k, -1)] 0
  let domMin := [linLe m [(0, -1)] (-capMQ)]
  let topBounds := [linLe m [(0, deltaQ)] (ps.getD 0 0), linLe m [] (1 - ps.getD 0 0)]
  let restEqs := (List.range (m - 1)).flatMap fun i =>
    linEq m [(i + 1, deltaQ)] (ps.getD (i + 1) 0)
  ⟨m, nonneg ++ (sumEq ++ (sorted ++ (domMin ++ (topBounds ++ restEqs))))⟩

def simplexAndCurveList (S : List RegionRule) (exceptionalTop : Bool)
    (nv : ℕ) (ps : List ℚ) : List RatLinIneq :=
  let m := ps.length
  let nonneg := (List.range m).map fun i => linLe nv [(i, -1)] 0
  let sumEq := linEq nv ((List.range m).map fun i => (i, 1)) 1
  let sorted := (List.range (m - 1)).map fun k => linLe nv [(k + 1, 1), (k, -1)] 0
  let smallCap := (List.range m).map fun i => linLe nv [(i, 1)] capMQ
  let curveBounds := (List.range m).flatMap fun i =>
    if exceptionalTop && i == 0 then
      linEq nv [(0, 1)] capMQ ++
        [linLe nv [(0, deltaQ)] (ps.getD 0 0), linLe nv [] (1 - ps.getD 0 0)]
    else
      [linLe nv [(i, deltaQ)] (ps.getD i 0),
       linLe nv [(i, -1)] (-(invCurveMax S (ps.getD i 0)))]
  nonneg ++ (sumEq ++ (sorted ++ (smallCap ++ curveBounds)))

def constCutList (m nv : ℕ) (c : ℚ) (k : ℕ) : List RatLinIneq :=
  (List.range m).map fun j =>
    if j < k then linLe nv [(j, -1)] (-c)
    else linLe nv [(j, 1)] c

def fixedBoxList (m nv : ℕ) (fb : FixedBoxRegion) (kh khm kH : ℕ) : List RatLinIneq :=
  let cuts := constCutList m nv fb.h kh ++
    (constCutList m nv fb.H_minus khm ++
     constCutList m nv fb.H kH)
  let ph := prefixTermsList m kh
  let phNeg := ph.map fun t => (t.1, -t.2)
  let phmNeg := (prefixTermsList m khm).map fun t => (t.1, -t.2)
  let pH := prefixTermsList m kH
  let regionBounds :=
    [linLe nv phNeg (-(fb.l + (kh : ℚ) * fb.h)),
     linLe nv ph (fb.U + (kh : ℚ) * fb.h),
     linLe nv pH (fb.V + (kH : ℚ) * fb.H)] ++
    (if 0 < fb.β then [linLe nv phmNeg (-(fb.m + (khm : ℚ) * fb.H_minus))] else [])
  cuts ++ regionBounds

def movingBoxList (m nv mIdx : ℕ) (mb : MovingBoxRegion) (kgH kH : ℕ) : List RatLinIneq :=
  let hIdx := m + 3 * mIdx
  let uIdx := hIdx + 1
  let vIdx := hIdx + 2
  let tr := mb.fam.triple
  let g := tr.g
  let ν := tr.ν
  let wbar := tr.wbar
  let cutGH := (List.range m).map fun j =>
    if j < kgH then linLe nv [(hIdx, g), (j, -1)] 0
    else linLe nv [(j, 1), (hIdx, -g)] 0
  let cutH := (List.range m).map fun j =>
    if j < kH then linLe nv [(hIdx, 1), (j, -1)] 0
    else linLe nv [(j, 1), (hIdx, -1)] 0
  let eqU := linEq nv (prefixTermsList m kgH ++ [(hIdx, -((kgH : ℚ) * g)), (uIdx, -1)]) 0
  let eqV := linEq nv (prefixTermsList m kH ++ [(hIdx, -(kH : ℚ)), (vIdx, -1)]) 0
  let eqW := linEq nv [(vIdx, 1), (uIdx, ν)] wbar
  let boxBounds :=
    [linLe nv [(hIdx, -1)] (-mb.box.H0),
     linLe nv [(hIdx, 1)] mb.box.H1,
     linLe nv [(uIdx, -1)] (-mb.box.U0),
     linLe nv [(uIdx, 1)] mb.box.U1]
  let countBounds :=
    [linLe nv [(hIdx, mb.a0 * g), (uIdx, 1)] 1,
     linLe nv [(hIdx, -(mb.a1 * g)), (uIdx, -1)] (-1),
     linLe nv [(hIdx, mb.b0 * (1 - g)), (uIdx, -1), (vIdx, 1)] 0,
     linLe nv [(hIdx, -(mb.b1 * (1 - g))), (uIdx, 1), (vIdx, -1)] 0]
  let secondMax :=
    if mb.b0 < 2 ∧ 2 ≤ m then [linLe nv [(1, 1), (hIdx, -1)] 0] else []
  cutGH ++ (cutH ++ (eqU ++ (eqV ++ (eqW ++ (boxBounds ++ (countBounds ++ secondMax))))))

def enumRegionList (m nv : ℕ) : ℕ → List RegionRule → List (List RatLinIneq)
  | _, [] => [[]]
  | mIdx, .fixed fb :: rest =>
    let cs := List.range (m + 1)
    let restList := enumRegionList m nv mIdx rest
    cs.flatMap fun kh =>
    cs.flatMap fun khm =>
    cs.flatMap fun kH =>
      let here := fixedBoxList m nv fb kh khm kH
      restList.map fun tail => here ++ tail
  | mIdx, .moving mb :: rest =>
    let cs := List.range (m + 1)
    let restList := enumRegionList m nv (mIdx + 1) rest
    cs.flatMap fun kgH =>
    cs.flatMap fun kH =>
      let here := movingBoxList m nv mIdx mb kgH kH
      restList.map fun tail => here ++ tail

def enumSubsetTopList (S : List RegionRule) (exceptionalTop : Bool) (ps : List ℚ) : List RatLP :=
  let m := ps.length
  let nv := m + 3 * movingCount S
  let base := simplexAndCurveList S exceptionalTop nv ps
  (enumRegionList m nv 0 S).map fun cstrs => ⟨nv, base ++ cstrs⟩

def enumSubsetsList : List (List RegionRule) → List ℚ → List RatLP
  | [], _ => []
  | S :: rest, ps =>
    (enumSubsetTopList S false ps ++ enumSubsetTopList S true ps) ++ enumSubsetsList rest ps

def enumerateTrialsList (rules : List RegionRule) (ps : List ℚ) : List RatLP :=
  dominantTrialList ps :: enumSubsetsList (rules.sublists.filter (fun S => !S.isEmpty)) ps

/-! ### Equivalence with `enumerateTrials` -/

private lemma finRange_map_val (k : ℕ) : (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

private lemma range_map_eq_finRange {β : Type*} (k : ℕ) (f : ℕ → β) (g : Fin k → β)
    (h : ∀ i : Fin k, f i.1 = g i) :
    (List.range k).map f = (List.finRange k).map g := by
  rw [← finRange_map_val k, List.map_map]
  exact List.map_congr_left fun i _ => h i

private lemma range_flatMap_eq_finRange {β : Type*} (k : ℕ) (f : ℕ → List β) (g : Fin k → List β)
    (h : ∀ i : Fin k, f i.1 = g i) :
    (List.range k).flatMap f = (List.finRange k).flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, range_map_eq_finRange k f g h]

private lemma ofFn_getD {n : ℕ} (p : Fin (n + 1) → ℚ) (i : Fin (n + 1)) :
    (List.ofFn p).getD i.1 0 = p i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.2),
    List.getElem_ofFn]
  rfl

private lemma prefixTermsList_eq (n k : ℕ) :
    prefixTermsList (n + 1) k = prefixTerms n k := by
  unfold prefixTermsList prefixTerms
  rw [← finRange_map_val (n + 1), List.filter_map, List.map_map]
  rfl

private lemma dominantTrialList_eq (n : ℕ) (p : Fin (n + 1) → ℚ) :
    dominantTrialList (List.ofFn p) = dominantTrial n p := by
  have hp0 : (List.ofFn p).getD 0 0 = p 0 := ofFn_getD p 0
  have h1 : (List.range (n + 1)).map (fun i => linLe (n + 1) [(i, -1)] 0) =
      (List.finRange (n + 1)).map (fun i => linLe (n + 1) [(i.1, -1)] 0) :=
    range_map_eq_finRange (n + 1) _ _ fun _ => rfl
  have h2 : (List.range (n + 1)).map (fun i => (i, (1 : ℚ))) =
      (List.finRange (n + 1)).map (fun i => (i.1, (1 : ℚ))) :=
    range_map_eq_finRange (n + 1) _ _ fun _ => rfl
  have h3 : (List.range n).map (fun k => linLe (n + 1) [(k + 1, 1), (k, -1)] 0) =
      (List.finRange n).map (fun k => linLe (n + 1) [(k.1 + 1, 1), (k.1, -1)] 0) :=
    range_map_eq_finRange n _ _ fun _ => rfl
  have h4 : (List.range n).flatMap (fun i =>
        linEq (n + 1) [(i + 1, deltaQ)] ((List.ofFn p).getD (i + 1) 0)) =
      (List.finRange n).flatMap (fun i => linEq (n + 1) [(i.1 + 1, deltaQ)] (p i.succ)) :=
    range_flatMap_eq_finRange n _ _ fun i => by
      rw [show (List.ofFn p).getD (i.1 + 1) 0 = p i.succ from ofFn_getD p i.succ]
  simp only [dominantTrialList, dominantTrial, List.length_ofFn, Nat.add_sub_cancel,
    h1, h2, h3, h4, hp0, List.append_assoc]

private lemma simplexAndCurveList_eq (S : List RegionRule) (exceptionalTop : Bool)
    (n nv : ℕ) (p : Fin (n + 1) → ℚ) :
    simplexAndCurveList S exceptionalTop nv (List.ofFn p) =
      simplexAndCurveConstraints n nv S exceptionalTop p := by
  have hp0 : (List.ofFn p).getD 0 0 = p 0 := ofFn_getD p 0
  have h1 : (List.range (n + 1)).map (fun i => linLe nv [(i, -1)] 0) =
      (List.finRange (n + 1)).map (fun i => linLe nv [(i.1, -1)] 0) :=
    range_map_eq_finRange (n + 1) _ _ fun _ => rfl
  have h2 : (List.range (n + 1)).map (fun i => (i, (1 : ℚ))) =
      (List.finRange (n + 1)).map (fun i => (i.1, (1 : ℚ))) :=
    range_map_eq_finRange (n + 1) _ _ fun _ => rfl
  have h3 : (List.range n).map (fun k => linLe nv [(k + 1, 1), (k, -1)] 0) =
      (List.finRange n).map (fun k => linLe nv [(k.1 + 1, 1), (k.1, -1)] 0) :=
    range_map_eq_finRange n _ _ fun _ => rfl
  have h4 : (List.range (n + 1)).map (fun i => linLe nv [(i, 1)] capMQ) =
      (List.finRange (n + 1)).map (fun i => linLe nv [(i.1, 1)] capMQ) :=
    range_map_eq_finRange (n + 1) _ _ fun _ => rfl
  have h5 : (List.range (n + 1)).flatMap (fun i =>
        if exceptionalTop && i == 0 then
          linEq nv [(0, 1)] capMQ ++
            [linLe nv [(0, deltaQ)] ((List.ofFn p).getD 0 0),
             linLe nv [] (1 - (List.ofFn p).getD 0 0)]
        else
          [linLe nv [(i, deltaQ)] ((List.ofFn p).getD i 0),
           linLe nv [(i, -1)] (-(invCurveMax S ((List.ofFn p).getD i 0)))]) =
      (List.finRange (n + 1)).flatMap (fun i =>
        if exceptionalTop && i.1 == 0 then
          linEq nv [(0, 1)] capMQ ++
            [linLe nv [(0, deltaQ)] (p 0), linLe nv [] (1 - p 0)]
        else
          [linLe nv [(i.1, deltaQ)] (p i),
           linLe nv [(i.1, -1)] (-(invCurveMax S (p i)))]) :=
    range_flatMap_eq_finRange (n + 1) _ _ fun i => by rw [hp0, ofFn_getD p i]
  simp only [simplexAndCurveList, simplexAndCurveConstraints, List.length_ofFn,
    Nat.add_sub_cancel, h1, h2, h3, h4, h5, List.append_assoc]

private lemma constCutList_eq (n nv : ℕ) (c : ℚ) (k : Fin (n + 2)) :
    constCutList (n + 1) nv c k.1 = constCutConstraints n nv c k :=
  range_map_eq_finRange (n + 1) _ _ fun _ => rfl

private lemma fixedBoxList_eq (n nv : ℕ) (fb : FixedBoxRegion) (kh khm kH : Fin (n + 2)) :
    fixedBoxList (n + 1) nv fb kh.1 khm.1 kH.1 = fixedBoxConstraints n nv fb kh khm kH := by
  simp only [fixedBoxList, fixedBoxConstraints, constCutList_eq, prefixTermsList_eq,
    List.append_assoc]

private lemma movingBoxList_eq (n nv mIdx : ℕ) (mb : MovingBoxRegion) (kgH kH : Fin (n + 2)) :
    movingBoxList (n + 1) nv mIdx mb kgH.1 kH.1 = movingBoxConstraints n nv mIdx mb kgH kH := by
  let hIdx := (n + 1) + 3 * mIdx
  let g := mb.fam.triple.g
  have h1 : (List.range (n + 1)).map (fun j =>
        if j < kgH.1 then linLe nv [(hIdx, g), (j, -1)] 0
        else linLe nv [(j, 1), (hIdx, -g)] 0) =
      (List.finRange (n + 1)).map (fun j =>
        if j.1 < kgH.1 then linLe nv [(hIdx, g), (j.1, -1)] 0
        else linLe nv [(j.1, 1), (hIdx, -g)] 0) :=
    range_map_eq_finRange (n + 1) _ _ fun _ => rfl
  have h2 : (List.range (n + 1)).map (fun j =>
        if j < kH.1 then linLe nv [(hIdx, 1), (j, -1)] 0
        else linLe nv [(j, 1), (hIdx, -1)] 0) =
      (List.finRange (n + 1)).map (fun j =>
        if j.1 < kH.1 then linLe nv [(hIdx, 1), (j.1, -1)] 0
        else linLe nv [(j.1, 1), (hIdx, -1)] 0) :=
    range_map_eq_finRange (n + 1) _ _ fun _ => rfl
  have hsec : (if mb.b0 < 2 ∧ 2 ≤ n + 1 then [linLe nv [(1, 1), (hIdx, -1)] 0] else []) =
      (if mb.b0 < 2 ∧ 1 ≤ n then [linLe nv [(1, 1), (hIdx, -1)] 0] else []) := by
    have hiff : (mb.b0 < 2 ∧ 2 ≤ n + 1) ↔ (mb.b0 < 2 ∧ 1 ≤ n) :=
      and_congr_right fun _ => by omega
    by_cases h : mb.b0 < 2 ∧ 1 ≤ n
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  dsimp only [hIdx, g] at h1 h2 hsec
  simp only [movingBoxList, movingBoxConstraints, prefixTermsList_eq, h1, h2, hsec,
    List.append_assoc]

private lemma enumRegionList_eq (n nv : ℕ) (S : List RegionRule) :
    ∀ mIdx, enumRegionList (n + 1) nv mIdx S = enumRegionConstraints n nv mIdx S := by
  induction S with
  | nil => intro _; rfl
  | cons r rest ih =>
    intro mIdx
    cases r with
    | fixed fb =>
      simp only [enumRegionList, enumRegionConstraints, ih mIdx]
      refine range_flatMap_eq_finRange (n + 2) _ _ fun kh => ?_
      refine range_flatMap_eq_finRange (n + 2) _ _ fun khm => ?_
      refine range_flatMap_eq_finRange (n + 2) _ _ fun kH => ?_
      rw [fixedBoxList_eq]
    | moving mb =>
      simp only [enumRegionList, enumRegionConstraints, ih (mIdx + 1)]
      refine range_flatMap_eq_finRange (n + 2) _ _ fun kgH => ?_
      refine range_flatMap_eq_finRange (n + 2) _ _ fun kH => ?_
      rw [movingBoxList_eq]

private lemma enumSubsetsList_eq (Ss : List (List RegionRule)) (n : ℕ) (p : Fin (n + 1) → ℚ) :
    enumSubsetsList Ss (List.ofFn p) =
      Ss.flatMap fun S =>
        let numVars := (n + 1) + 3 * movingCount S
        let cutLists := enumRegionConstraints n numVars 0 S
        [false, true].flatMap fun exceptionalTop =>
          let base := simplexAndCurveConstraints n numVars S exceptionalTop p
          cutLists.map fun cstrs => ⟨numVars, base ++ cstrs⟩ := by
  induction Ss with
  | nil => rfl
  | cons S rest ih =>
    simp only [enumSubsetsList, enumSubsetTopList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_ofFn, simplexAndCurveList_eq, enumRegionList_eq, ih]

lemma enumerateTrialsList_eq (rules : List RegionRule) (n : ℕ) (p : Fin (n + 1) → ℚ) :
    enumerateTrialsList rules (List.ofFn p) = enumerateTrials rules n p := by
  simp only [enumerateTrialsList, enumerateTrials, dominantTrialList_eq, enumSubsetsList_eq,
    List.singleton_append]

/-! ### Polynomial-time proofs for the `List`-based mirrors -/

private lemma poly_prefixTermsList {α : Type} [PEnc α] {m k : α → ℕ}
    (hrm : Poly (fun a => List.range (m a))) (hk : Poly k) :
    Poly (fun a => prefixTermsList (m a) (k a)) := by
  have hk' := hk.comp (Poly.fst (α := α) (β := ℕ))
  have hp := Poly.nat_lt (Poly.snd (α := α) (β := ℕ)) hk'
  have hfilt := Poly.filter hp hrm
  have hf := (Poly.snd (α := α) (β := ℕ)).prod_mk (Poly.const (1 : ℚ))
  have h := Poly.map hf hfilt
  exact h

private lemma poly_dominantTrialList : Poly dominantTrialList := by
  have hm : Poly (fun ps : List ℚ => ps.length) := Poly.list_length Poly.id
  have hrm : Poly (fun ps : List ℚ => List.range ps.length) := Poly.range_length Poly.id
  have hrn : Poly (fun ps : List ℚ => List.range (ps.length - 1)) := Poly.range_sub_one Poly.id
  have hrm' := hrm.comp (Poly.fst (α := List ℚ) (β := ℕ))
  have h_nonneg : Poly (fun ps : List ℚ =>
      (List.range ps.length).map fun i => linLe ps.length [(i, -1)] 0) := by
    have hf : Poly (fun q : List ℚ × ℕ => linLe q.1.length [(q.2, -1)] 0) :=
      poly_linLe hrm' (poly_list1 (Poly.snd.prod_mk (Poly.const (-1)))) (Poly.const 0)
    have h := Poly.map hf hrm
    exact h
  have h_sumEq : Poly (fun ps : List ℚ =>
      linEq ps.length ((List.range ps.length).map fun i => (i, (1 : ℚ))) 1) := by
    have hf : Poly (fun q : List ℚ × ℕ => (q.2, (1 : ℚ))) :=
      Poly.snd.prod_mk (Poly.const (1 : ℚ))
    have hts := Poly.map hf hrm
    exact poly_linEq hrm hts (Poly.const 1)
  have h_sorted : Poly (fun ps : List ℚ =>
      (List.range (ps.length - 1)).map fun k => linLe ps.length [(k + 1, 1), (k, -1)] 0) := by
    have hf : Poly (fun q : List ℚ × ℕ => linLe q.1.length [(q.2 + 1, 1), (q.2, -1)] 0) :=
      poly_linLe hrm'
        (poly_list2
          ((Poly.nat_add Poly.snd (Poly.const 1)).prod_mk (Poly.const 1))
          (Poly.snd.prod_mk (Poly.const (-1))))
        (Poly.const 0)
    have h := Poly.map hf hrn
    exact h
  have h_domMin : Poly (fun ps : List ℚ => [linLe ps.length [(0, -1)] (-capMQ)]) :=
    poly_list1 (poly_linLe hrm (Poly.const [(0, -1)]) (Poly.const (-capMQ)))
  have hp0 : Poly (fun ps : List ℚ => ps.getD 0 0) :=
    Poly.list_getD Poly.id (Poly.const 0) (Poly.const 0)
  have h_topBounds : Poly (fun ps : List ℚ =>
      [linLe ps.length [(0, deltaQ)] (ps.getD 0 0), linLe ps.length [] (1 - ps.getD 0 0)]) :=
    poly_list2
      (poly_linLe hrm (Poly.const [(0, deltaQ)]) hp0)
      (poly_linLe hrm (Poly.const []) (Poly.rat_sub (Poly.const 1) hp0))
  have h_restEqs : Poly (fun ps : List ℚ =>
      (List.range (ps.length - 1)).flatMap fun i =>
        linEq ps.length [(i + 1, deltaQ)] (ps.getD (i + 1) 0)) := by
    have hi1 : Poly (fun q : List ℚ × ℕ => q.2 + 1) := Poly.nat_add Poly.snd (Poly.const 1)
    have hpi1 : Poly (fun q : List ℚ × ℕ => q.1.getD (q.2 + 1) 0) :=
      Poly.list_getD Poly.fst hi1 (Poly.const 0)
    have hf : Poly (fun q : List ℚ × ℕ =>
        linEq q.1.length [(q.2 + 1, deltaQ)] (q.1.getD (q.2 + 1) 0)) :=
      poly_linEq hrm' (poly_list1 (hi1.prod_mk (Poly.const deltaQ))) hpi1
    have h := Poly.flatMap hf hrn
    exact h
  have hcstrs := poly_append h_nonneg (poly_append h_sumEq (poly_append h_sorted
    (poly_append h_domMin (poly_append h_topBounds h_restEqs))))
  have hres := Poly.ratLP_mk.comp (hm.prod_mk hcstrs)
  exact hres

private lemma poly_simplexAndCurveList (S : List RegionRule) (exceptionalTop : Bool) (c : ℕ) :
    Poly (fun ps : List ℚ => simplexAndCurveList S exceptionalTop (ps.length + c) ps) := by
  have hrm : Poly (fun ps : List ℚ => List.range ps.length) := Poly.range_length Poly.id
  have hrn : Poly (fun ps : List ℚ => List.range (ps.length - 1)) := Poly.range_sub_one Poly.id
  have hrnv : Poly (fun ps : List ℚ => List.range (ps.length + c)) :=
    Poly.range_add_const Poly.id c
  have hrnv' := hrnv.comp (Poly.fst (α := List ℚ) (β := ℕ))
  have h_nonneg : Poly (fun ps : List ℚ =>
      (List.range ps.length).map fun i => linLe (ps.length + c) [(i, -1)] 0) := by
    have hf : Poly (fun q : List ℚ × ℕ => linLe (q.1.length + c) [(q.2, -1)] 0) :=
      poly_linLe hrnv' (poly_list1 (Poly.snd.prod_mk (Poly.const (-1)))) (Poly.const 0)
    have h := Poly.map hf hrm
    exact h
  have h_sumEq : Poly (fun ps : List ℚ =>
      linEq (ps.length + c) ((List.range ps.length).map fun i => (i, (1 : ℚ))) 1) := by
    have hf : Poly (fun q : List ℚ × ℕ => (q.2, (1 : ℚ))) :=
      Poly.snd.prod_mk (Poly.const (1 : ℚ))
    have hts := Poly.map hf hrm
    exact poly_linEq hrnv hts (Poly.const 1)
  have h_sorted : Poly (fun ps : List ℚ =>
      (List.range (ps.length - 1)).map fun k =>
        linLe (ps.length + c) [(k + 1, 1), (k, -1)] 0) := by
    have hf : Poly (fun q : List ℚ × ℕ =>
        linLe (q.1.length + c) [(q.2 + 1, 1), (q.2, -1)] 0) :=
      poly_linLe hrnv'
        (poly_list2
          ((Poly.nat_add Poly.snd (Poly.const 1)).prod_mk (Poly.const 1))
          (Poly.snd.prod_mk (Poly.const (-1))))
        (Poly.const 0)
    have h := Poly.map hf hrn
    exact h
  have h_smallCap : Poly (fun ps : List ℚ =>
      (List.range ps.length).map fun i => linLe (ps.length + c) [(i, 1)] capMQ) := by
    have hf : Poly (fun q : List ℚ × ℕ => linLe (q.1.length + c) [(q.2, 1)] capMQ) :=
      poly_linLe hrnv' (poly_list1 (Poly.snd.prod_mk (Poly.const 1))) (Poly.const capMQ)
    have h := Poly.map hf hrm
    exact h
  have h_curve : Poly (fun ps : List ℚ =>
      (List.range ps.length).flatMap fun i =>
        if exceptionalTop && i == 0 then
          linEq (ps.length + c) [(0, 1)] capMQ ++
            [linLe (ps.length + c) [(0, deltaQ)] (ps.getD 0 0),
             linLe (ps.length + c) [] (1 - ps.getD 0 0)]
        else
          [linLe (ps.length + c) [(i, deltaQ)] (ps.getD i 0),
           linLe (ps.length + c) [(i, -1)] (-(invCurveMax S (ps.getD i 0)))]) := by
    have hcond : Poly (fun q : List ℚ × ℕ => exceptionalTop && q.2 == 0) := by
      cases exceptionalTop with
      | false => exact Poly.const false
      | true => exact Poly.nat_beq Poly.snd (Poly.const 0)
    have hp0 : Poly (fun q : List ℚ × ℕ => q.1.getD 0 0) :=
      Poly.list_getD Poly.fst (Poly.const 0) (Poly.const 0)
    have hpi : Poly (fun q : List ℚ × ℕ => q.1.getD q.2 0) :=
      Poly.list_getD Poly.fst Poly.snd (Poly.const 0)
    have hinv := (poly_invCurveMax S).comp hpi
    have hthen : Poly (fun q : List ℚ × ℕ =>
        linEq (q.1.length + c) [(0, 1)] capMQ ++
          [linLe (q.1.length + c) [(0, deltaQ)] (q.1.getD 0 0),
           linLe (q.1.length + c) [] (1 - q.1.getD 0 0)]) :=
      poly_append
        (poly_linEq hrnv' (Poly.const [(0, 1)]) (Poly.const capMQ))
        (poly_list2
          (poly_linLe hrnv' (Poly.const [(0, deltaQ)]) hp0)
          (poly_linLe hrnv' (Poly.const []) (Poly.rat_sub (Poly.const 1) hp0)))
    have helse : Poly (fun q : List ℚ × ℕ =>
        [linLe (q.1.length + c) [(q.2, deltaQ)] (q.1.getD q.2 0),
         linLe (q.1.length + c) [(q.2, -1)] (-(invCurveMax S (q.1.getD q.2 0)))]) :=
      poly_list2
        (poly_linLe hrnv' (poly_list1 (Poly.snd.prod_mk (Poly.const deltaQ))) hpi)
        (poly_linLe hrnv' (poly_list1 (Poly.snd.prod_mk (Poly.const (-1))))
          (Poly.rat_neg hinv))
    have h := Poly.flatMap (Poly.ite hcond hthen helse) hrm
    exact h
  have hres := poly_append h_nonneg (poly_append h_sumEq (poly_append h_sorted
    (poly_append h_smallCap h_curve)))
  exact hres

private lemma poly_constCutList {α : Type} [PEnc α] {m nv k : α → ℕ} (c : ℚ)
    (hrm : Poly (fun a => List.range (m a)))
    (hrnv : Poly (fun a => List.range (nv a)))
    (hk : Poly k) :
    Poly (fun a => constCutList (m a) (nv a) c (k a)) := by
  have hrnv' := hrnv.comp (Poly.fst (α := α) (β := ℕ))
  have hk' := hk.comp (Poly.fst (α := α) (β := ℕ))
  have hlt : Poly (fun q : α × ℕ => decide (q.2 < k q.1)) :=
    Poly.nat_lt Poly.snd hk'
  have hthen : Poly (fun q : α × ℕ => linLe (nv q.1) [(q.2, -1)] (-c)) :=
    poly_linLe hrnv' (poly_list1 (Poly.snd.prod_mk (Poly.const (-1)))) (Poly.const (-c))
  have helse : Poly (fun q : α × ℕ => linLe (nv q.1) [(q.2, 1)] c) :=
    poly_linLe hrnv' (poly_list1 (Poly.snd.prod_mk (Poly.const 1))) (Poly.const c)
  have hbody : Poly (fun q : α × ℕ =>
      if q.2 < k q.1 then linLe (nv q.1) [(q.2, -1)] (-c)
      else linLe (nv q.1) [(q.2, 1)] c) :=
    poly_ite_dec hlt hthen helse
  have h := Poly.map hbody hrm
  exact h

private lemma poly_fixedBoxList {α : Type} [PEnc α] (fb : FixedBoxRegion)
    {m nv kh khm kH : α → ℕ}
    (hrm : Poly (fun a => List.range (m a)))
    (hrnv : Poly (fun a => List.range (nv a)))
    (hkh : Poly kh) (hkhm : Poly khm) (hkH : Poly kH) :
    Poly (fun a => fixedBoxList (m a) (nv a) fb (kh a) (khm a) (kH a)) := by
  have hcuts := poly_append
    (poly_constCutList fb.h hrm hrnv hkh)
    (poly_append
      (poly_constCutList fb.H_minus hrm hrnv hkhm)
      (poly_constCutList fb.H hrm hrnv hkH))
  have hph := poly_prefixTermsList hrm hkh
  have hphNeg := poly_negTerms hph
  have hphmNeg := poly_negTerms (poly_prefixTermsList hrm hkhm)
  have hpH := poly_prefixTermsList hrm hkH
  have hb1 := poly_linLe hrnv hphNeg
    (Poly.rat_neg (Poly.rat_add (Poly.const fb.l)
      (Poly.rat_mul (Poly.rat_ofNat hkh) (Poly.const fb.h))))
  have hb2 := poly_linLe hrnv hph
    (Poly.rat_add (Poly.const fb.U) (Poly.rat_mul (Poly.rat_ofNat hkh) (Poly.const fb.h)))
  have hb3 := poly_linLe hrnv hpH
    (Poly.rat_add (Poly.const fb.V) (Poly.rat_mul (Poly.rat_ofNat hkH) (Poly.const fb.H)))
  have hb4 : Poly (fun a =>
      if 0 < fb.β then
        [linLe (nv a) ((prefixTermsList (m a) (khm a)).map fun t => (t.1, -t.2))
          (-(fb.m + (khm a : ℚ) * fb.H_minus))]
      else []) := by
    by_cases hβ : 0 < fb.β
    · simp only [if_pos hβ]
      exact poly_list1 (poly_linLe hrnv hphmNeg
        (Poly.rat_neg (Poly.rat_add (Poly.const fb.m)
          (Poly.rat_mul (Poly.rat_ofNat hkhm) (Poly.const fb.H_minus)))))
    · simp only [if_neg hβ]
      exact Poly.const []
  have hres := poly_append hcuts (poly_append (poly_list3 hb1 hb2 hb3) hb4)
  exact hres

private lemma poly_movingBoxList {α : Type} [PEnc α] (mIdx : ℕ) (mb : MovingBoxRegion)
    {m nv kgH kH : α → ℕ}
    (hm : Poly m)
    (hrm : Poly (fun a => List.range (m a)))
    (hrnv : Poly (fun a => List.range (nv a)))
    (hkgH : Poly kgH) (hkH : Poly kH) :
    Poly (fun a => movingBoxList (m a) (nv a) mIdx mb (kgH a) (kH a)) := by
  let g := mb.fam.triple.g
  let ν := mb.fam.triple.ν
  let wbar := mb.fam.triple.wbar
  have hhIdx : Poly (fun a => m a + 3 * mIdx) := Poly.nat_add hm (Poly.const (3 * mIdx))
  have huIdx : Poly (fun a => m a + 3 * mIdx + 1) := Poly.nat_add hhIdx (Poly.const 1)
  have hvIdx : Poly (fun a => m a + 3 * mIdx + 2) := Poly.nat_add hhIdx (Poly.const 2)
  have hrnv' := hrnv.comp (Poly.fst (α := α) (β := ℕ))
  have hhIdx' := hhIdx.comp (Poly.fst (α := α) (β := ℕ))
  have hkgH' := hkgH.comp (Poly.fst (α := α) (β := ℕ))
  have hkH' := hkH.comp (Poly.fst (α := α) (β := ℕ))
  have h_cutGH : Poly (fun a => (List.range (m a)).map fun j =>
      if j < kgH a then linLe (nv a) [(m a + 3 * mIdx, g), (j, -1)] 0
      else linLe (nv a) [(j, 1), (m a + 3 * mIdx, -g)] 0) := by
    have hlt : Poly (fun q : α × ℕ => decide (q.2 < kgH q.1)) :=
      Poly.nat_lt Poly.snd hkgH'
    have ht : Poly (fun q : α × ℕ => linLe (nv q.1) [(m q.1 + 3 * mIdx, g), (q.2, -1)] 0) :=
      poly_linLe hrnv' (poly_list2 (poly_tc hhIdx' g) (poly_tc Poly.snd (-1))) (Poly.const 0)
    have he : Poly (fun q : α × ℕ => linLe (nv q.1) [(q.2, 1), (m q.1 + 3 * mIdx, -g)] 0) :=
      poly_linLe hrnv' (poly_list2 (poly_tc Poly.snd 1) (poly_tc hhIdx' (-g))) (Poly.const 0)
    have hbody : Poly (fun q : α × ℕ =>
        if q.2 < kgH q.1 then linLe (nv q.1) [(m q.1 + 3 * mIdx, g), (q.2, -1)] 0
        else linLe (nv q.1) [(q.2, 1), (m q.1 + 3 * mIdx, -g)] 0) :=
      poly_ite_dec hlt ht he
    have h := Poly.map hbody hrm
    exact h
  have h_cutH : Poly (fun a => (List.range (m a)).map fun j =>
      if j < kH a then linLe (nv a) [(m a + 3 * mIdx, 1), (j, -1)] 0
      else linLe (nv a) [(j, 1), (m a + 3 * mIdx, -1)] 0) := by
    have hlt : Poly (fun q : α × ℕ => decide (q.2 < kH q.1)) :=
      Poly.nat_lt Poly.snd hkH'
    have ht : Poly (fun q : α × ℕ => linLe (nv q.1) [(m q.1 + 3 * mIdx, 1), (q.2, -1)] 0) :=
      poly_linLe hrnv' (poly_list2 (poly_tc hhIdx' 1) (poly_tc Poly.snd (-1))) (Poly.const 0)
    have he : Poly (fun q : α × ℕ => linLe (nv q.1) [(q.2, 1), (m q.1 + 3 * mIdx, -1)] 0) :=
      poly_linLe hrnv' (poly_list2 (poly_tc Poly.snd 1) (poly_tc hhIdx' (-1))) (Poly.const 0)
    have hbody : Poly (fun q : α × ℕ =>
        if q.2 < kH q.1 then linLe (nv q.1) [(m q.1 + 3 * mIdx, 1), (q.2, -1)] 0
        else linLe (nv q.1) [(q.2, 1), (m q.1 + 3 * mIdx, -1)] 0) :=
      poly_ite_dec hlt ht he
    have h := Poly.map hbody hrm
    exact h
  have h_eqU := poly_linEq hrnv
    (poly_append (poly_prefixTermsList hrm hkgH)
      (poly_list2
        (hhIdx.prod_mk (Poly.rat_neg (Poly.rat_mul (Poly.rat_ofNat hkgH) (Poly.const g))))
        (huIdx.prod_mk (Poly.const (-1)))))
    (Poly.const 0)
  have h_eqV := poly_linEq hrnv
    (poly_append (poly_prefixTermsList hrm hkH)
      (poly_list2
        (hhIdx.prod_mk (Poly.rat_neg (Poly.rat_ofNat hkH)))
        (hvIdx.prod_mk (Poly.const (-1)))))
    (Poly.const 0)
  have h_eqW := poly_linEq hrnv
    (poly_list2 (hvIdx.prod_mk (Poly.const 1)) (huIdx.prod_mk (Poly.const ν)))
    (Poly.const wbar)
  have h_box := poly_list4
    (poly_linLe hrnv (poly_list1 (hhIdx.prod_mk (Poly.const (-1)))) (Poly.const (-mb.box.H0)))
    (poly_linLe hrnv (poly_list1 (hhIdx.prod_mk (Poly.const 1))) (Poly.const mb.box.H1))
    (poly_linLe hrnv (poly_list1 (huIdx.prod_mk (Poly.const (-1)))) (Poly.const (-mb.box.U0)))
    (poly_linLe hrnv (poly_list1 (huIdx.prod_mk (Poly.const 1))) (Poly.const mb.box.U1))
  have h_cnt := poly_list4
    (poly_linLe hrnv
      (poly_list2 (hhIdx.prod_mk (Poly.const (mb.a0 * g))) (huIdx.prod_mk (Poly.const 1)))
      (Poly.const 1))
    (poly_linLe hrnv
      (poly_list2 (hhIdx.prod_mk (Poly.const (-(mb.a1 * g)))) (huIdx.prod_mk (Poly.const (-1))))
      (Poly.const (-1)))
    (poly_linLe hrnv
      (poly_list3
        (hhIdx.prod_mk (Poly.const (mb.b0 * (1 - g))))
        (huIdx.prod_mk (Poly.const (-1)))
        (hvIdx.prod_mk (Poly.const 1)))
      (Poly.const 0))
    (poly_linLe hrnv
      (poly_list3
        (hhIdx.prod_mk (Poly.const (-(mb.b1 * (1 - g)))))
        (huIdx.prod_mk (Poly.const 1))
        (hvIdx.prod_mk (Poly.const (-1))))
      (Poly.const 0))
  have h_sec : Poly (fun a =>
      if mb.b0 < 2 ∧ 2 ≤ m a then [linLe (nv a) [(1, 1), (m a + 3 * mIdx, -1)] 0] else []) := by
    by_cases hb : mb.b0 < 2
    · have hle : Poly (fun a => decide (2 ≤ m a)) := Poly.nat_le (Poly.const 2) hm
      have ht : Poly (fun a => [linLe (nv a) [(1, 1), (m a + 3 * mIdx, -1)] 0]) :=
        poly_list1 (poly_linLe hrnv
          (poly_list2 (Poly.const (1, (1 : ℚ))) (hhIdx.prod_mk (Poly.const (-1))))
          (Poly.const 0))
      refine (Poly.ite hle ht (Poly.const ([] : List RatLinIneq))).congr fun a => ?_
      by_cases hm2 : 2 ≤ m a <;> simp [hb, hm2]
    · exact (Poly.const ([] : List RatLinIneq)).congr fun a => by simp [hb]
  have hres := poly_append h_cutGH (poly_append h_cutH (poly_append h_eqU (poly_append h_eqV
    (poly_append h_eqW (poly_append h_box (poly_append h_cnt h_sec))))))
  exact hres

private lemma poly_enumRegionList {α : Type} [PEnc α] {m nv : α → ℕ}
    (hm : Poly m)
    (hrm : Poly (fun a => List.range (m a)))
    (hrm1 : Poly (fun a => List.range (m a + 1)))
    (hrnv : Poly (fun a => List.range (nv a)))
    (S : List RegionRule) :
    ∀ mIdx : ℕ, Poly (fun a => enumRegionList (m a) (nv a) mIdx S) := by
  induction S with
  | nil => intro _; exact Poly.const [[]]
  | cons r rest ih =>
    intro mIdx
    cases r with
    | fixed fb =>
      have hrest := ih mIdx
      have pA1 := Poly.fst (α := α) (β := ℕ)
      have pA2 := (Poly.fst (α := α × ℕ) (β := ℕ)).fst'
      have pf3 := Poly.fst (α := (α × ℕ) × ℕ) (β := ℕ)
      have pA3 := pf3.fst'.fst'
      have hkh := pf3.fst'.snd'
      have hkhm := pf3.snd'
      have hkH := Poly.snd (α := (α × ℕ) × ℕ) (β := ℕ)
      have hrm3 := hrm.comp pA3
      have hrnv3 := hrnv.comp pA3
      have hhere := poly_fixedBoxList fb hrm3 hrnv3 hkh hkhm hkH
      have hfq := Poly.fst (α := ((α × ℕ) × ℕ) × ℕ) (β := List RatLinIneq)
      have hsq := Poly.snd (α := ((α × ℕ) × ℕ) × ℕ) (β := List RatLinIneq)
      have happ := poly_append (hhere.comp hfq) hsq
      have hbody3 := Poly.map happ (hrest.comp pA3)
      have hbody2 := Poly.flatMap hbody3 (hrm1.comp pA2)
      have hbody1 := Poly.flatMap hbody2 (hrm1.comp pA1)
      have hres := Poly.flatMap hbody1 hrm1
      exact hres
    | moving mb =>
      have hrest := ih (mIdx + 1)
      have pA1 := Poly.fst (α := α) (β := ℕ)
      have pf2 := Poly.fst (α := α × ℕ) (β := ℕ)
      have pA2 := pf2.fst'
      have hkgH := pf2.snd'
      have hkH := Poly.snd (α := α × ℕ) (β := ℕ)
      have hm2 := hm.comp pA2
      have hrm2 := hrm.comp pA2
      have hrnv2 := hrnv.comp pA2
      have hhere := poly_movingBoxList mIdx mb hm2 hrm2 hrnv2 hkgH hkH
      have hfq := Poly.fst (α := (α × ℕ) × ℕ) (β := List RatLinIneq)
      have hsq := Poly.snd (α := (α × ℕ) × ℕ) (β := List RatLinIneq)
      have happ := poly_append (hhere.comp hfq) hsq
      have hbody2 := Poly.map happ (hrest.comp pA2)
      have hbody1 := Poly.flatMap hbody2 (hrm1.comp pA1)
      have hres := Poly.flatMap hbody1 hrm1
      exact hres

private lemma poly_enumSubsetTopList (S : List RegionRule) (exceptionalTop : Bool) :
    Poly (enumSubsetTopList S exceptionalTop) := by
  have hm : Poly (fun ps : List ℚ => ps.length) := Poly.list_length Poly.id
  have hnv : Poly (fun ps : List ℚ => ps.length + 3 * movingCount S) :=
    Poly.nat_add hm (Poly.const (3 * movingCount S))
  have hrm : Poly (fun ps : List ℚ => List.range ps.length) := Poly.range_length Poly.id
  have hrm1 : Poly (fun ps : List ℚ => List.range (ps.length + 1)) :=
    Poly.range_add_const Poly.id 1
  have hrnv : Poly (fun ps : List ℚ => List.range (ps.length + 3 * movingCount S)) :=
    Poly.range_add_const Poly.id (3 * movingCount S)
  have hbase : Poly (fun ps : List ℚ =>
      simplexAndCurveList S exceptionalTop (ps.length + 3 * movingCount S) ps) :=
    poly_simplexAndCurveList S exceptionalTop (3 * movingCount S)
  have hcuts : Poly (fun ps : List ℚ =>
      enumRegionList ps.length (ps.length + 3 * movingCount S) 0 S) :=
    poly_enumRegionList hm hrm hrm1 hrnv S 0
  have hfst := Poly.fst (α := List ℚ) (β := List RatLinIneq)
  have hsnd := Poly.snd (α := List ℚ) (β := List RatLinIneq)
  have hmk := Poly.ratLP_mk.comp ((hnv.comp hfst).prod_mk (poly_append (hbase.comp hfst) hsnd))
  have hres := Poly.map hmk hcuts
  exact hres

private lemma poly_enumSubsetsList (Ss : List (List RegionRule)) :
    Poly (enumSubsetsList Ss) := by
  induction Ss with
  | nil => exact Poly.const []
  | cons S rest ih =>
    have h := poly_append
      (poly_append (poly_enumSubsetTopList S false) (poly_enumSubsetTopList S true)) ih
    exact h

lemma poly_enumerateTrialsList (rules : List RegionRule) :
    Poly (enumerateTrialsList rules) := by
  have h := poly_cons poly_dominantTrialList
    (poly_enumSubsetsList (rules.sublists.filter (fun S => !S.isEmpty)))
  exact h

theorem enumerateTrials_tm2 (rules : List RegionRule) :
    Nonempty (Turing.TM2ComputableInPolyTime finEncodingSortedSimplexInput finEncodingListRatLP
      (fun inp : SortedSimplexInput => enumerateTrials rules inp.n inp.p)) := by
  have h := Poly.toTM2_listRatLP (enumerateTrialsList rules) (poly_enumerateTrialsList rules)
  have heq : (fun inp : SortedSimplexInput => enumerateTrialsList rules (List.ofFn inp.p)) =
      (fun inp : SortedSimplexInput => enumerateTrials rules inp.n inp.p) :=
    funext fun inp => enumerateTrialsList_eq rules inp.n inp.p
  rwa [← heq]

end UL.Proof_clm_d_finite_lp.Race4
