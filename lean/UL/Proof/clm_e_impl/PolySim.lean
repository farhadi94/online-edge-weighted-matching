import UL.Proof.clm_e_impl.SimStep
set_option autoImplicit false

/-! Polynomial-time computability of the deterministic parts of the selection-layer step. -/

namespace UL.Proof_clm_d_finite_lp.Race4

open UL.Proof_clm_e_impl

section
variable {α β γ : Type} [PEnc α] [PEnc β] [PEnc γ]

lemma Poly.any' {p : α × β → Bool} (hp : Poly p) {xs : α → List β} (hxs : Poly xs) :
    Poly fun a => (xs a).any fun b => p (a, b) := by
  refine (Poly.bool_not (Poly.all (Poly.bool_not hp) hxs)).congr fun a => ?_
  induction xs a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, List.any_cons] at ih ⊢
    rw [← ih]; cases p (a, b) <;> simp

/-- Sum of a mapped list. -/
lemma Poly.sum_map {f : α × β → ℚ} (hf : Poly f) {xs : α → List β} (hxs : Poly xs) :
    Poly fun a => ((xs a).map fun b => f (a, b)).sum := (Poly.map hf hxs).rat_sum

lemma Poly.p_absQ {f : α → ℚ} (hf : Poly f) : Poly fun a => absQ (f a) := hf.rat_max hf.rat_neg

lemma Poly.p_evalL {z : α → List ℚ} {r : α → ℚ} (hz : Poly z) (hr : Poly r) :
    Poly fun a => evalL (z a) (r a) := by
  have hf : Poly fun p : α × (ℚ × ℕ) =>
      p.2.1 * max 0 (1 - absQ (20 * r p.1 - (p.2.2 : ℚ))) :=
    (Poly.snd.fst').rat_mul ((Poly.const 0).rat_max ((Poly.const 1).rat_sub (Poly.p_absQ
      (((Poly.const 20).rat_mul (hr.comp Poly.fst)).rat_sub (Poly.snd.snd').rat_ofNat))))
  exact Poly.sum_map hf (hz.zip (Poly.range_length hz))

end

/-! ### Row fields -/

section
variable {α : Type} [PEnc α] {r : α → Row}

lemma Poly.rix (h : Poly r) : Poly fun a => (r a).ix := h.fst'
lemma Poly.rrk (h : Poly r) : Poly fun a => (r a).rk := h.snd'.fst'.fst'
lemma Poly.rvd (h : Poly r) : Poly fun a => (r a).vd := h.snd'.snd'.fst'
lemma Poly.rw' (h : Poly r) : Poly fun a => (r a).w := h.snd'.snd'.snd'.fst'
lemma Poly.rd (h : Poly r) : Poly fun a => (r a).d := h.snd'.snd'.snd'.snd'.fst'
lemma Poly.rz (h : Poly r) : Poly fun a => (r a).z := h.snd'.snd'.snd'.snd'.snd'

variable {rows : α → List Row}

lemma Poly.lower (hrows : Poly rows) (h : Poly r) :
    Poly fun a => (rows a).filter fun r' => decide (r'.rk < (r a).rk) :=
  Poly.filter (p := fun p : α × Row => decide (p.2.rk < (r p.1).rk))
    ((Poly.rrk Poly.snd).nat_lt (Poly.rrk (h.comp Poly.fst))) hrows

lemma Poly.p_predL (hrows : Poly rows) (h : Poly r) : Poly fun a => predL (rows a) (r a) :=
  Poly.sum_map (f := fun p : α × Row => p.2.d) (Poly.rd Poly.snd) (Poly.lower hrows h)

lemma Poly.p_rrL (hrows : Poly rows) (h : Poly r) : Poly fun a => rrL (rows a) (r a) :=
  (Poly.lower hrows h).list_length

lemma Poly.p_tailL {bins : α → List BinD} {t : α × BinD → Bool} (hb : Poly bins) (ht : Poly t) :
    Poly fun a => tailL (bins a) fun b => t (a, b) :=
  (Poly.map (f := fun p : α × BinD => p.2.2.1) Poly.snd.snd'.fst' (Poly.filter ht hb)).headD'
    (Poly.const 0)

lemma Poly.p_quantL {x : α → VertD} (hx : Poly x) : Poly fun a => quantL (x a) := by
  have h1 : Poly fun a => tailL (x a).2 fun b => decide ((x a).1 ≤ b.1) :=
    Poly.p_tailL (t := fun p : α × BinD => decide ((x p.1).1 ≤ p.2.1)) hx.snd'
      (((hx.comp Poly.fst).fst').rat_le Poly.snd.fst')
  have h2 : Poly fun a => tailL (x a).2 fun b => decide ((x a).1 < b.1) :=
    Poly.p_tailL (t := fun p : α × BinD => decide ((x p.1).1 < p.2.1)) hx.snd'
      (((hx.comp Poly.fst).fst').rat_lt Poly.snd.fst')
  exact ((Poly.const 1).rat_sub (Poly.ite_prop (hx.fst'.rat_le (Poly.const 0)) (Poly.const 1) h1)).prod_mk
    ((Poly.const 1).rat_sub h2)

lemma Poly.p_probL (hrows : Poly rows) (h : Poly r) : Poly fun a => probL (rows a) (r a) := by
  have hq := Poly.p_quantL (Poly.rvd h)
  have hdiff := hq.snd'.rat_sub hq.fst'
  refine Poly.ite_prop ((Poly.rd h).rat_le (Poly.const 0)) (Poly.const 0)
    (Poly.ite_prop (hdiff.rat_le (Poly.const 0)) (Poly.const 0) ?_)
  exact ((Poly.p_evalL (Poly.rz h) hq.snd').rat_sub (Poly.p_evalL (Poly.rz h) hq.fst')).rat_div
    (((Poly.p_predL hrows h).rat_add (Poly.rd h)).rat_mul hdiff)

lemma Poly.p_scanL (hrows : Poly rows) : Poly fun a => scanL (rows a) := by
  have hr1 : Poly fun p : α × ℕ => rows p.1 := hrows.comp Poly.fst
  have hfil : Poly fun p : α × ℕ => (rows p.1).filter fun r => decide (rrL (rows p.1) r = p.2) :=
    Poly.filter (p := fun q : (α × ℕ) × Row => decide (rrL (rows q.1.1) q.2 = q.1.2))
      ((Poly.p_rrL (hr1.comp Poly.fst) Poly.snd).nat_eq Poly.fst.snd') hr1
  have hmap : Poly fun p : α × ℕ => ((rows p.1).filter fun r =>
      decide (rrL (rows p.1) r = p.2)).map fun r =>
        (r.ix, probL (rows p.1) r) :=
    Poly.map (f := fun q : (α × ℕ) × Row => (q.2.ix, probL (rows q.1.1) q.2))
      ((Poly.rix Poly.snd).prod_mk (Poly.p_probL (hr1.comp Poly.fst) Poly.snd)) hfil
  exact Poly.flatMap hmap (Poly.range_length hrows)

lemma Poly.p_splitL {w : α → ℚ} {bins : α → List BinD} (hw : Poly w) (hb : Poly bins) :
    Poly fun a => splitL (w a) (bins a) := by
  have hw' : Poly fun p : α × BinD => w p.1 := hw.comp Poly.fst
  have hlo := Poly.filter (p := fun p : α × BinD => decide (p.2.1 < w p.1))
    (Poly.snd.fst'.rat_lt hw') hb
  have hhi := Poly.filter (p := fun p : α × BinD => decide (w p.1 < p.2.1))
    (hw'.rat_lt Poly.snd.fst') hb
  have hany := Poly.any' (p := fun p : α × BinD => decide (p.2.1 = w p.1))
    (Poly.snd.fst'.rat_eq hw') hb
  have hpar := (Poly.map (f := fun p : α × BinD => p.2.2) Poly.snd.snd' hhi).headD'
    (Poly.const ((0, (0, 0)) : ℚ × (ℚ × ℚ)))
  exact Poly.ite_prop (hw.rat_le (Poly.const 0)) hb
    (hany.ite hb (hlo.append' ((hw.prod_mk hpar).cons' hhi)))

lemma Poly.p_updL {J : α → ℕ} (hrows : Poly rows) (hJ : Poly J) (h : Poly r) :
    Poly fun a => updL (rows a) (J a) (r a) := by
  have hval : Poly fun a => if J a = (r a).ix + 1 then max (r a).vd.1 (r a).w else (r a).vd.1 :=
    Poly.ite_prop (hJ.nat_eq ((Poly.rix h).nat_add (Poly.const 1)))
      ((Poly.rvd h).fst'.rat_max (Poly.rw' h)) (Poly.rvd h).fst'
  have hsplit := Poly.p_splitL (Poly.rw' h) (Poly.rvd h).snd'
  have hwon : Poly fun a => (rows a).any fun r' =>
      decide (J a = r'.ix + 1) && decide (r'.rk < (r a).rk) :=
    Poly.any' (p := fun p : α × Row =>
      decide (J p.1 = p.2.ix + 1) && decide (p.2.rk < (r p.1).rk))
      (Poly.bool_and ((hJ.comp Poly.fst).nat_eq ((Poly.rix Poly.snd).nat_add (Poly.const 1)))
        ((Poly.rrk Poly.snd).nat_lt (Poly.rrk (h.comp Poly.fst)))) hrows
  have hr' : Poly fun p : α × BinD => r p.1 := h.comp Poly.fst
  have hx : Poly fun p : α × BinD => predL (rows p.1) (r p.1) :=
    Poly.p_predL (hrows.comp Poly.fst) hr'
  have hb : Poly fun p : α × BinD => p.2 := Poly.snd
  have hru : Poly fun p : α × BinD => 1 - p.2.2.1 := (Poly.const 1).rat_sub hb.snd'.fst'
  have hzr := Poly.p_evalL (Poly.rz hr') hru
  have hσ : Poly fun p : α × BinD => if p.2.1 ≤ (r p.1).w then (1 : ℚ) else 0 :=
    Poly.ite_prop (hb.fst'.rat_le (Poly.rw' hr')) (Poly.const 1) (Poly.const 0)
  have hy := hx.rat_add (Poly.rd hr')
  have hv1 := (Poly.const 1).rat_sub (((hy.rat_mul hru).rat_sub hzr).rat_div hx)
  have hv0 := (Poly.const 1).rat_sub (((((Poly.const 1).rat_sub hy).rat_mul hru).rat_add
    (((Poly.const 1).rat_sub hσ).rat_mul hzr)).rat_div ((Poly.const 1).rat_sub hx))
  have hv := (hwon.comp (Poly.fst (α := α) (β := BinD))).ite
    (Poly.ite_prop (hx.rat_eq (Poly.const 0)) hb.snd'.fst' hv1) hv0
  have hq := (Poly.const (7 / 2 : ℚ)).rat_min (hb.snd'.snd'.fst'.rat_add (hσ.rat_mul (Poly.rd hr')))
  have hX := hb.snd'.snd'.snd'.rat_add ((hσ.rat_mul (Poly.rd hr')).rat_mul
    ((Poly.const 1).rat_sub hb.snd'.snd'.snd'))
  have hmap := Poly.map (hb.fst'.prod_mk (hv.prod_mk (hq.prod_mk hX))) hsplit
  exact hval.prod_mk (Poly.ite_prop ((Poly.rd h).rat_le (Poly.const 0)) hsplit hmap)

end

lemma Poly.p_updAll {α : Type} [PEnc α] {rows : α → List Row} {J : α → ℕ} (hrows : Poly rows)
    (hJ : Poly J) : Poly fun a => updAll (rows a) (J a) :=
  Poly.map (f := fun p : α × Row => updL (rows p.1) (J p.1) p.2)
    (Poly.p_updL (hrows.comp Poly.fst) (hJ.comp Poly.fst) Poly.snd) hrows

lemma Poly.p_mkRows {α : Type} [PEnc α] {s : α → SimD} {ws ds : α → List ℚ} {zs : α → List (List ℚ)}
    (hs : Poly s) (hw : Poly ws) (hd : Poly ds) (hz : Poly zs) :
    Poly fun a => mkRows (s a) (ws a) (ds a) (zs a) :=
  (Poly.range_length hs.snd').zip (hs.fst'.zip (hs.snd'.zip (hw.zip (hd.zip hz))))

end UL.Proof_clm_d_finite_lp.Race4
