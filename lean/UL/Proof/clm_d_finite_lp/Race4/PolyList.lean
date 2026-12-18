import Mathlib
import UL.Stmt.clm_d_finite_lp
import UL.Proof.clm_d_finite_lp.Race4.PolyCore

set_option autoImplicit false

namespace UL.Proof_clm_d_finite_lp.Race4

open UL UL.ClmDFiniteLP

/-! ### Encoding length helpers for lists -/

lemma enc_list_reverse {α : Type} [PEnc α] (xs : List α) :
    (PEnc.enc xs.reverse).length = (PEnc.enc xs).length := by
  simp [enc_list_length, List.map_reverse, List.sum_reverse]

private lemma enc_list_append_eq {α : Type} [PEnc α] (xs ys : List α) :
    (PEnc.enc (xs ++ ys)).length + 2 = (PEnc.enc xs).length + (PEnc.enc ys).length := by
  simp [enc_list_length, List.map_append, List.sum_append]
  omega

private lemma enc_list_cons_eq {α : Type} [PEnc α] (x : α) (xs : List α) :
    (PEnc.enc (x :: xs)).length = (PEnc.enc x).length + (PEnc.enc xs).length := by
  simp [enc_list_length]
  omega

private lemma enc_list_nil_eq {α : Type} [PEnc α] :
    (PEnc.enc ([] : List α)).length = 2 := by
  simp [enc_list_length]

lemma enc_list_take_le {α : Type} [PEnc α] (xs : List α) (k : ℕ) :
    (PEnc.enc (xs.take k)).length ≤ (PEnc.enc xs).length := by
  have h := enc_list_append_eq (xs.take k) (xs.drop k)
  rw [List.take_append_drop] at h
  have hd : 2 ≤ (PEnc.enc (xs.drop k)).length := PEnc.length_ge_two _
  omega

private lemma enc_list_drop_le {α : Type} [PEnc α] (xs : List α) (k : ℕ) :
    (PEnc.enc (xs.drop k)).length ≤ (PEnc.enc xs).length := by
  have h := enc_list_append_eq (xs.take k) (xs.drop k)
  rw [List.take_append_drop] at h
  have ht : 2 ≤ (PEnc.enc (xs.take k)).length := PEnc.length_ge_two _
  omega

/-! ### Pointful product, `Bool`, `Option`, LP-constructor, and basic `List` combinators -/

lemma Poly.fst' {α β γ : Type} [PEnc α] [PEnc β] [PEnc γ]
    {f : α → β × γ} (hf : Poly f) : Poly (fun a => (f a).1) :=
  Poly.fst.comp hf

lemma Poly.snd' {α β γ : Type} [PEnc α] [PEnc β] [PEnc γ]
    {f : α → β × γ} (hf : Poly f) : Poly (fun a => (f a).2) :=
  Poly.snd.comp hf

lemma Poly.bool_not {α : Type} [PEnc α]
    {p : α → Bool} (hp : Poly p) : Poly (fun a => !(p a)) :=
  (hp.ite (Poly.const false) (Poly.const true)).congr fun a => by
    cases p a <;> rfl

lemma Poly.bool_and {α : Type} [PEnc α]
    {p q : α → Bool} (hp : Poly p) (hq : Poly q) : Poly (fun a => p a && q a) :=
  (hp.ite hq (Poly.const false)).congr fun a => by
    cases p a <;> rfl

lemma Poly.bool_or {α : Type} [PEnc α]
    {p q : α → Bool} (hp : Poly p) (hq : Poly q) : Poly (fun a => p a || q a) :=
  (hp.ite (Poly.const true) hq).congr fun a => by
    cases p a <;> rfl

lemma Poly.bool_xor {α : Type} [PEnc α]
    {p q : α → Bool} (hp : Poly p) (hq : Poly q) : Poly (fun a => xor (p a) (q a)) :=
  (hp.ite hq.bool_not hq).congr fun a => by
    cases p a <;> cases q a <;> rfl

lemma Poly.bool_eq {α : Type} [PEnc α]
    {p q : α → Bool} (hp : Poly p) (hq : Poly q) : Poly (fun a => decide (p a = q a)) :=
  (hp.ite hq hq.bool_not).congr fun a => by
    cases p a <;> cases q a <;> simp

lemma Poly.ite_prop {α β : Type} [PEnc α] [PEnc β]
    {P : α → Prop} [DecidablePred P] {f g : α → β}
    (hp : Poly (fun a => decide (P a))) (hf : Poly f) (hg : Poly g) :
    Poly (fun a => if P a then f a else g a) :=
  (hp.ite hf hg).congr fun a => by
    by_cases h : P a
    · rw [decide_eq_true h, if_pos rfl, if_pos h]
    · rw [decide_eq_false h, if_neg Bool.false_ne_true, if_neg h]

lemma Poly.option_some' {α β : Type} [PEnc α] [PEnc β]
    {f : α → β} (hf : Poly f) : Poly (fun a => some (f a)) :=
  Poly.option_some.comp hf

lemma Poly.option_isSome' {α β : Type} [PEnc α] [PEnc β]
    {f : α → Option β} (hf : Poly f) : Poly (fun a => (f a).isSome) :=
  Poly.option_isSome.comp hf

lemma Poly.option_elim {α β γ : Type} [PEnc α] [PEnc β] [PEnc γ]
    {o : α → Option β} {fn : α → γ} {fs : α × β → γ}
    (ho : Poly o) (hn : Poly fn) (hs : Poly fs) :
    Poly (fun a => match o a with | none => fn a | some b => fs (a, b)) := by
  by_cases hne : Nonempty β
  · obtain ⟨d⟩ := hne
    have hget : Poly (fun a => (o a).getD d) := (Poly.option_getD_const d).comp ho
    have hsome : Poly (fun a => fs (a, (o a).getD d)) := hs.comp (Poly.id.prod_mk hget)
    refine (ho.option_isSome'.ite hsome hn).congr fun a => ?_
    cases o a <;> rfl
  · refine hn.congr fun a => ?_
    cases h : o a with
    | none => rfl
    | some b => exact absurd ⟨b⟩ hne

lemma Poly.option_getD {α β : Type} [PEnc α] [PEnc β]
    {o : α → Option β} {d : α → β} (ho : Poly o) (hd : Poly d) :
    Poly (fun a => (o a).getD (d a)) :=
  (Poly.option_elim ho hd Poly.snd).congr fun a => by
    cases o a <;> rfl

lemma Poly.ratLinIneq_mk' {α : Type} [PEnc α]
    {cs : α → List ℚ} {r : α → ℚ} (hcs : Poly cs) (hr : Poly r) :
    Poly (fun a => RatLinIneq.mk (cs a) (r a)) :=
  Poly.ratLinIneq_mk.comp (hcs.prod_mk hr)

lemma Poly.ratLP_mk' {α : Type} [PEnc α]
    {nv : α → ℕ} {cs : α → List RatLinIneq} (hnv : Poly nv) (hcs : Poly cs) :
    Poly (fun a => RatLP.mk (nv a) (cs a)) :=
  Poly.ratLP_mk.comp (hnv.prod_mk hcs)

lemma Poly.cons' {α β : Type} [PEnc α] [PEnc β]
    {f : α → β} {g : α → List β} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a :: g a) :=
  Poly.cons.comp (hf.prod_mk hg)

lemma Poly.singleton {α β : Type} [PEnc α] [PEnc β]
    {f : α → β} (hf : Poly f) : Poly (fun a => [f a]) :=
  hf.cons' (Poly.const [])

lemma Poly.append' {α β : Type} [PEnc α] [PEnc β]
    {f g : α → List β} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a ++ g a) :=
  Poly.append.comp (hf.prod_mk hg)

lemma Poly.isEmpty' {α β : Type} [PEnc α] [PEnc β]
    {f : α → List β} (hf : Poly f) : Poly (fun a => (f a).isEmpty) :=
  Poly.isEmpty.comp hf

lemma Poly.tail' {α β : Type} [PEnc α] [PEnc β]
    {f : α → List β} (hf : Poly f) : Poly (fun a => (f a).tail) :=
  Poly.tail.comp hf

lemma Poly.headD' {α β : Type} [PEnc α] [PEnc β]
    {f : α → List β} {d : α → β} (hf : Poly f) (hd : Poly d) :
    Poly (fun a => (f a).headD (d a)) := by
  by_cases hne : Nonempty β
  · obtain ⟨d0⟩ := hne
    have hget : Poly (fun a => (f a).headD d0) := (Poly.headD d0).comp hf
    refine (hf.isEmpty'.ite hd hget).congr fun a => ?_
    cases f a <;> rfl
  · exact hd.congr fun a => absurd ⟨d a⟩ hne

/-! ### Higher-order `List` combinators -/

lemma Poly.foldl {α β γ : Type} [PEnc α] [PEnc β] [PEnc γ]
    {step : α × β × γ → β} (hstep : Poly step)
    {init : α → β} (hinit : Poly init)
    {xs : α → List γ} (hxs : Poly xs)
    (B : Polynomial ℕ)
    (hB : ∀ a k, k ≤ (xs a).length →
      (PEnc.enc (((xs a).take k).foldl (fun b c => step (a, b, c)) (init a))).length ≤
        B.eval (PEnc.enc a).length) :
    Poly (fun a => (xs a).foldl (fun b c => step (a, b, c)) (init a)) := by
  let step' : (α × β) × γ → α × β := fun p => (p.1.1, step (p.1.1, p.1.2, p.2))
  have hstep' : Poly step' :=
    (Poly.fst.comp Poly.fst).prod_mk
      (hstep.comp ((Poly.fst.comp Poly.fst).prod_mk
        ((Poly.snd.comp Poly.fst).prod_mk Poly.snd)))
  have hinit' : Poly (fun a => (a, init a)) := Poly.id.prod_mk hinit
  have hfold_eq : ∀ (a : α) (l : List γ) (b : β),
      l.foldl (fun st c => step' (st, c)) (a, b) =
        (a, l.foldl (fun b' c => step (a, b', c)) b) := by
    intro a l
    induction l with
    | nil => intro b; rfl
    | cons c cs ih => intro b; exact ih (step (a, b, c))
  have hraw : Poly (fun a => (xs a).foldl (fun st c => step' (st, c)) (a, init a)) := by
    refine Poly.foldl_raw hstep' hinit' hxs (Polynomial.X + B + Polynomial.C 2) fun a k hk => ?_
    rw [hfold_eq, enc_prod_length]
    have hb := hB a k hk
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
  exact hraw.snd'.congr fun a => by rw [hfold_eq]

lemma Poly.reverse {α : Type} [PEnc α] : Poly (List.reverse : List α → List α) := by
  have hstep : Poly (fun p : List α × α => p.2 :: p.1) := Poly.snd.cons' Poly.fst
  have hfold_eq : ∀ (l acc : List α),
      l.foldl (fun r x => x :: r) acc = l.reverse ++ acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.reverse_cons, List.append_assoc, List.singleton_append]
  have hraw : Poly (fun xs : List α => xs.foldl (fun r x => x :: r) []) := by
    refine Poly.foldl_raw hstep (Poly.const []) Poly.id Polynomial.X fun xs k _ => ?_
    rw [hfold_eq, List.append_nil, enc_list_reverse, Polynomial.eval_X]
    exact enc_list_take_le xs k
  exact hraw.congr fun xs => by rw [hfold_eq, List.append_nil]

lemma Poly.reverse' {α β : Type} [PEnc α] [PEnc β]
    {f : α → List β} (hf : Poly f) : Poly (fun a => (f a).reverse) :=
  Poly.reverse.comp hf

lemma Poly.map {α β γ : Type} [PEnc α] [PEnc β] [PEnc γ]
    {f : α × β → γ} (hf : Poly f) {xs : α → List β} (hxs : Poly xs) :
    Poly (fun a => (xs a).map (fun b => f (a, b))) := by
  obtain ⟨Qf, hQf⟩ := hf.size_bound
  obtain ⟨Qx, hQx⟩ := hxs.size_bound
  let step : α × List γ × β → List γ := fun p => f (p.1, p.2.2) :: p.2.1
  have hstep : Poly step :=
    (hf.comp (Poly.fst.prod_mk (Poly.snd.comp Poly.snd))).cons' (Poly.fst.comp Poly.snd)
  have hfold_eq : ∀ (a : α) (l : List β) (acc : List γ),
      l.foldl (fun r b => f (a, b) :: r) acc = (l.map (fun b => f (a, b))).reverse ++ acc := by
    intro a l
    induction l with
    | nil => intro acc; rfl
    | cons b bs ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append]
  let M : Polynomial ℕ := Qf.comp (Polynomial.X + Qx + Polynomial.C 2)
  let B : Polynomial ℕ := Qx * M + Polynomial.C 2
  have hrev : Poly (fun a => (xs a).foldl (fun r b => f (a, b) :: r) []) := by
    refine Poly.foldl hstep (Poly.const []) hxs B fun a k _ => ?_
    dsimp only [step]
    rw [hfold_eq, List.append_nil, enc_list_reverse, enc_list_length]
    have hsum : ∀ (l : List β),
        (∀ b ∈ l, (PEnc.enc (f (a, b))).length ≤ M.eval (PEnc.enc a).length) →
        ((l.map (fun b => f (a, b))).map (fun c => (PEnc.enc c).length)).sum ≤
          l.length * M.eval (PEnc.enc a).length := by
      intro l hl
      induction l with
      | nil => simp
      | cons b bs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hb := hl b (by simp)
        have hbs := ih fun x hx => hl x (by simp [hx])
        omega
    have hmem : ∀ b ∈ (xs a).take k,
        (PEnc.enc (f (a, b))).length ≤ M.eval (PEnc.enc a).length := by
      intro b hb
      have hb' : b ∈ xs a := by
        rw [← List.take_append_drop k (xs a)]
        exact List.mem_append_left _ hb
      have h1 := hQf (a, b)
      rw [enc_prod_length] at h1
      have h2 : (PEnc.enc b).length ≤ Qx.eval (PEnc.enc a).length :=
        (enc_list_mem_le hb').trans (hQx a)
      have h3 : (PEnc.enc a).length + (PEnc.enc b).length + 2 ≤
          (Polynomial.X + Qx + Polynomial.C 2).eval (PEnc.enc a).length := by
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        omega
      exact h1.trans ((poly_eval_mono Qf h3).trans_eq Polynomial.eval_comp.symm)
    have hlen : ((xs a).take k).length ≤ Qx.eval (PEnc.enc a).length := by
      rw [List.length_take]
      exact (Nat.min_le_right _ _).trans ((list_length_le_enc (xs a)).trans (hQx a))
    have hmul := (hsum _ hmem).trans (Nat.mul_le_mul_right _ hlen)
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  exact hrev.reverse'.congr fun a => by rw [hfold_eq, List.append_nil, List.reverse_reverse]

private lemma poly_flatten {α : Type} [PEnc α] :
    Poly (List.flatten : List (List α) → List α) := by
  have hfold_eq : ∀ (l : List (List α)) (acc : List α),
      l.foldl (fun r y => r ++ y) acc = acc ++ l.flatten := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons y ys ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.flatten_cons, List.append_assoc]
  have hflat_le : ∀ (l : List (List α)),
      (PEnc.enc l.flatten).length ≤ (PEnc.enc l).length := by
    intro l
    induction l with
    | nil => simp [enc_list_nil_eq]
    | cons y ys ih =>
      rw [List.flatten_cons, enc_list_cons_eq]
      have ha := enc_list_append_eq y ys.flatten
      omega
  have hraw : Poly (fun xss : List (List α) => xss.foldl (fun r y => r ++ y) []) := by
    refine Poly.foldl_raw Poly.append (Poly.const []) Poly.id Polynomial.X fun xss k _ => ?_
    rw [hfold_eq, List.nil_append, Polynomial.eval_X]
    exact (hflat_le _).trans (enc_list_take_le xss k)
  exact hraw.congr fun xss => by rw [hfold_eq, List.nil_append]

lemma Poly.flatMap {α β γ : Type} [PEnc α] [PEnc β] [PEnc γ]
    {f : α × β → List γ} (hf : Poly f) {xs : α → List β} (hxs : Poly xs) :
    Poly (fun a => (xs a).flatMap (fun b => f (a, b))) := by
  refine (poly_flatten.comp (Poly.map hf hxs)).congr fun a => ?_
  induction xs a with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, ih]

lemma Poly.filter {α β : Type} [PEnc α] [PEnc β]
    {p : α × β → Bool} (hp : Poly p) {xs : α → List β} (hxs : Poly xs) :
    Poly (fun a => (xs a).filter (fun b => p (a, b))) := by
  have hf : Poly (fun q : α × β => if p q then [q.2] else []) :=
    hp.ite Poly.snd.singleton (Poly.const [])
  refine (Poly.flatMap hf hxs).congr fun a => ?_
  induction xs a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.filter_cons, ih]
    cases p (a, b) <;> rfl

lemma Poly.all {α β : Type} [PEnc α] [PEnc β]
    {p : α × β → Bool} (hp : Poly p) {xs : α → List β} (hxs : Poly xs) :
    Poly (fun a => (xs a).all (fun b => p (a, b))) := by
  refine (Poly.filter hp.bool_not hxs).isEmpty'.congr fun a => ?_
  induction xs a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.filter_cons, List.all_cons]
    cases p (a, b) <;> simp [ih]

private lemma poly_head? {α : Type} [PEnc α] :
    Poly (List.head? : List α → Option α) := by
  by_cases hne : Nonempty α
  · obtain ⟨d⟩ := hne
    refine (Poly.isEmpty.ite (Poly.const none) (Poly.headD d).option_some').congr fun xs => ?_
    cases xs <;> rfl
  · refine (Poly.const none).congr fun xs => ?_
    cases xs with
    | nil => rfl
    | cons x _ => exact absurd ⟨x⟩ hne

lemma Poly.findSome? {α β γ : Type} [PEnc α] [PEnc β] [PEnc γ]
    {f : α × β → Option γ} (hf : Poly f) {xs : α → List β} (hxs : Poly xs) :
    Poly (fun a => (xs a).findSome? (fun b => f (a, b))) := by
  refine (poly_head?.comp (Poly.flatMap (Poly.option_toList.comp hf) hxs)).congr fun a => ?_
  induction xs a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.findSome?_cons]
    cases f (a, b) <;> simp [ih]

lemma Poly.find? {α β : Type} [PEnc α] [PEnc β]
    {p : α × β → Bool} (hp : Poly p) {xs : α → List β} (hxs : Poly xs) :
    Poly (fun a => (xs a).find? (fun b => p (a, b))) := by
  refine (poly_head?.comp (Poly.filter hp hxs)).congr fun a => ?_
  induction xs a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.filter_cons, List.find?_cons]
    cases p (a, b) <;> simp [ih]

lemma Poly.zip {α β γ : Type} [PEnc α] [PEnc β] [PEnc γ]
    {xs : α → List β} {ys : α → List γ} (hxs : Poly xs) (hys : Poly ys) :
    Poly (fun a => (xs a).zip (ys a)) := by
  by_cases hne : Nonempty γ
  · obtain ⟨d⟩ := hne
    obtain ⟨Qx, hQx⟩ := hxs.size_bound
    obtain ⟨Qy, hQy⟩ := hys.size_bound
    let step : (List γ × List (β × γ)) × β → List γ × List (β × γ) := fun p =>
      if p.1.1.isEmpty then p.1
      else (p.1.1.tail, (p.2, p.1.1.headD d) :: p.1.2)
    have hrem : Poly (fun p : (List γ × List (β × γ)) × β => p.1.1) := Poly.fst.comp Poly.fst
    have hacc : Poly (fun p : (List γ × List (β × γ)) × β => p.1.2) := Poly.snd.comp Poly.fst
    have hstep : Poly step :=
      hrem.isEmpty'.ite Poly.fst
        (hrem.tail'.prod_mk ((Poly.snd.prod_mk ((Poly.headD d).comp hrem)).cons' hacc))
    have hfold_nil : ∀ (us : List β) (ac : List (β × γ)),
        us.foldl (fun st x => step (st, x)) ([], ac) = ([], ac) := by
      intro us
      induction us with
      | nil => intro _; rfl
      | cons _ _ ihu => intro ac; exact ihu ac
    have hfold_eq : ∀ (l : List β) (rem : List γ) (acc : List (β × γ)),
        l.foldl (fun st b => step (st, b)) (rem, acc) =
          (rem.drop l.length, (l.zip rem).reverse ++ acc) := by
      intro l
      induction l with
      | nil => intro rem acc; simp
      | cons b bs ih =>
        intro rem acc
        cases rem with
        | nil =>
          rw [hfold_nil]
          simp
        | cons c cs =>
          have h1 : step ((c :: cs, acc), b) = (cs, (b, c) :: acc) := rfl
          rw [List.foldl_cons, h1, ih]
          simp only [List.length_cons, List.drop_succ_cons, List.zip_cons_cons,
            List.reverse_cons, List.append_assoc, List.singleton_append]
    have hzip_len : ∀ (l : List β) (r : List γ),
        (PEnc.enc (l.zip r)).length ≤ 2 * (PEnc.enc l).length + (PEnc.enc r).length := by
      intro l
      induction l with
      | nil =>
        intro r
        simp only [List.zip_nil_left, enc_list_nil_eq]
        omega
      | cons b bs ih =>
        intro r
        cases r with
        | nil =>
          have hbb := PEnc.length_ge_two (b :: bs)
          simp only [List.zip_nil_right, enc_list_nil_eq]
          omega
        | cons c cs =>
          simp only [List.zip_cons_cons, enc_list_cons_eq, enc_prod_length]
          have h1 := ih cs
          have hb := PEnc.length_ge_two b
          omega
    let B : Polynomial ℕ := Polynomial.C 2 * Qx + Polynomial.C 2 * Qy + Polynomial.C 2
    have hraw : Poly (fun a => (xs a).foldl (fun st b => step (st, b)) (ys a, [])) := by
      refine Poly.foldl_raw hstep (hys.prod_mk (Poly.const [])) hxs B fun a k _ => ?_
      rw [hfold_eq, List.append_nil, enc_prod_length, enc_list_reverse]
      have hd := enc_list_drop_le (ys a) ((xs a).take k).length
      have hz := hzip_len ((xs a).take k) (ys a)
      have ht := enc_list_take_le (xs a) k
      have hx := hQx a
      have hy := hQy a
      simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      omega
    exact hraw.snd'.reverse'.congr fun a => by rw [hfold_eq, List.append_nil, List.reverse_reverse]
  · refine (Poly.const []).congr fun a => ?_
    cases h : ys a with
    | nil => simp
    | cons c _ => exact absurd ⟨c⟩ hne

lemma Poly.zipWith {α β γ δ : Type} [PEnc α] [PEnc β] [PEnc γ] [PEnc δ]
    {f : α × β × γ → δ} (hf : Poly f)
    {xs : α → List β} {ys : α → List γ} (hxs : Poly xs) (hys : Poly ys) :
    Poly (fun a => List.zipWith (fun b c => f (a, b, c)) (xs a) (ys a)) := by
  refine (Poly.map hf (Poly.zip hxs hys)).congr fun a => ?_
  have h : ∀ (l : List β) (r : List γ),
      (l.zip r).map (fun p => f (a, p)) = List.zipWith (fun b c => f (a, b, c)) l r := by
    intro l
    induction l with
    | nil => intro r; rfl
    | cons b bs ih =>
      intro r
      cases r with
      | nil => rfl
      | cons c cs => simp [ih cs]
  exact h (xs a) (ys a)

end UL.Proof_clm_d_finite_lp.Race4
