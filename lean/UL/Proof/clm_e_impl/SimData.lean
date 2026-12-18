import UL.Proof.clm_e_impl.Replay
import UL.Proof.clm_e_impl.KernelCalculus
set_option autoImplicit false

/-! List representation of simulated states, and the deterministic parts of one selection-layer
step on lists, with their correctness. -/

namespace UL.Proof_clm_e_impl

open UL.ClmETrajectory
open UL.Proof_clm_e_trajectory_Race2

/-- Vertices `0, 1, …, n` (dummy first). -/
def verts (n : ℕ) : List (Option (Fin n)) := none :: List.ofFn fun i : Fin n => some i

/-- Index of a vertex. -/
abbrev vix {n : ℕ} (v : Option (Fin n)) : ℕ := ClmDAppE.vertexIndex v

lemma verts_length (n : ℕ) : (verts n).length = n + 1 := by simp [verts]

lemma vix_lt {n : ℕ} (v : Option (Fin n)) : vix v < n + 1 := by
  cases v with
  | none => simp [vix, ClmDAppE.vertexIndex]
  | some i => simp [vix, ClmDAppE.vertexIndex]

lemma verts_getElem {n : ℕ} (v : Option (Fin n)) : (verts n)[vix v]? = some v := by
  cases v with
  | none => rfl
  | some i => simp [verts, vix, ClmDAppE.vertexIndex]

lemma vix_verts {n : ℕ} {k : ℕ} {v : Option (Fin n)} (h : (verts n)[k]? = some v) : vix v = k := by
  cases k with
  | zero => simp only [verts, List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rfl
  | succ k =>
    simp only [verts, List.getElem?_cons_succ] at h
    obtain ⟨hk, h⟩ := List.getElem?_eq_some_iff.1 h
    simp only [List.getElem_ofFn] at h; subst h; rfl

lemma mem_verts {n : ℕ} (v : Option (Fin n)) : v ∈ verts n :=
  List.mem_of_getElem? (verts_getElem v)

lemma verts_nodup (n : ℕ) : (verts n).Nodup := by
  refine List.nodup_cons.2 ⟨by simp, ?_⟩
  exact List.nodup_ofFn.2 fun a b h => Option.some.inj h

lemma vix_inj {n : ℕ} {u v : Option (Fin n)} (h : vix u = vix v) : u = v := by
  have h1 := verts_getElem u; rw [h, verts_getElem v] at h1; exact (Option.some.inj h1).symm

lemma sum_verts {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Option (Fin n) → M) :
    ((verts n).map f).sum = ∑ v, f v := by
  rw [Fintype.sum_option]; simp [verts, List.sum_ofFn, Function.comp_def, List.map_ofFn]

lemma range_verts (n : ℕ) : List.range (n + 1) = (verts n).map vix := by
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < n + 1
  · have h1 : k < (verts n).length := by rw [verts_length]; exact hk
    rw [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_range hk]
    simp [vix_verts (List.getElem?_eq_getElem h1)]
  · rw [List.getElem?_eq_none (by simpa using hk), List.getElem?_eq_none (by simpa [verts_length] using hk)]

/-! ### Encodings -/

/-- `(upper, (v, (q, X)))`. -/
abbrev BinD : Type := ℚ × (ℚ × (ℚ × ℚ))
/-- `(value, bins)`. -/
abbrev VertD : Type := ℚ × List BinD
/-- `(rank, class)` along `0, …, n, phantom`. -/
abbrev OrdD : Type := List (ℕ × ℕ)
abbrev SimD : Type := OrdD × List VertD

def encB (b : LevelBin) : BinD := (b.upper, (b.v, (b.q, b.X)))
def encV (x : VertexSimState) : VertD := (x.value, x.bins.map encB)

def vertsP (n : ℕ) : List (OfflineWithPhantom n) := (verts n).map .base ++ [.phantom]

def encO {n : ℕ} (π : PermanentOrder (OfflineWithPhantom n)) : OrdD :=
  (vertsP n).map fun v => ((π.rank v).val, (π.keyClass v).val)

def encS {n : ℕ} (s : SimState n) : SimD := (encO s.order, (verts n).map fun v => encV (s.vertex v))

/-- Data of one vertex at one arrival:
`(index, ((rank, class), ((value, bins), (weight, (d, z)))))`. -/
abbrev Row : Type := ℕ × ((ℕ × ℕ) × (VertD × (ℚ × (ℚ × List ℚ))))

namespace Row
abbrev ix (r : Row) : ℕ := r.1
abbrev rk (r : Row) : ℕ := r.2.1.1
abbrev vd (r : Row) : VertD := r.2.2.1
abbrev w (r : Row) : ℚ := r.2.2.2.1
abbrev d (r : Row) : ℚ := r.2.2.2.2.1
abbrev z (r : Row) : List ℚ := r.2.2.2.2.2
end Row

/-- Zip the data of one arrival into rows (the phantom's order entry is dropped). -/
def mkRows (s : SimD) (ws ds : List ℚ) (zs : List (List ℚ)) : List Row :=
  (List.range s.2.length).zip (s.1.zip (s.2.zip (ws.zip (ds.zip zs))))

/-- Row of vertex `v`. -/
noncomputable def rowOf {n : ℕ} (s : SimState n) (w : Option (Fin n) → ℚ) (act : RatAction n)
    (v : Option (Fin n)) : Row :=
  (vix v, (((s.order.rank (.base v)).val, (s.order.keyClass (.base v)).val),
    (encV (s.vertex v), (w v, (act.d v, List.ofFn (act.Z v (restrictOrder s.order)))))))

lemma zip_map_map {α β γ : Type} (l : List α) (f : α → β) (g : α → γ) :
    (l.map f).zip (l.map g) = l.map fun x => (f x, g x) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

lemma zip_append_right_of_length {α β : Type} (l₁ t : List α) (l₂ : List β)
    (h : l₁.length = l₂.length) : (l₁ ++ t).zip l₂ = l₁.zip l₂ := by
  have := List.zip_append (l₁ := l₁) (r₁ := t) (l₂ := l₂) (r₂ := ([] : List β)) h
  simpa using this

lemma mkRows_eq {n : ℕ} (s : SimState n) (w : Option (Fin n) → ℚ) (act : RatAction n) :
    mkRows (encS s) ((verts n).map w) ((verts n).map act.d)
      ((verts n).map fun v => List.ofFn (act.Z v (restrictOrder s.order))) =
      (verts n).map (rowOf s w act) := by
  unfold mkRows encS encO vertsP
  simp only [List.length_map, verts_length, range_verts, zip_map_map, List.map_append, List.map_map,
    List.map_cons, List.map_nil]
  rw [zip_append_right_of_length _ _ _ (by simp), zip_map_map, zip_map_map]
  rfl

/-! ### Predecessor mass, restricted rank, controls -/

/-- Total `d` of the rows scanned before `r`. -/
def predL (rows : List Row) (r : Row) : ℚ :=
  ((rows.filter fun r' => decide (r'.rk < r.rk)).map Row.d).sum

/-- Rank among the rows. -/
def rrL (rows : List Row) (r : Row) : ℕ := (rows.filter fun r' => decide (r'.rk < r.rk)).length

/-- `|x|`. -/
def absQ (x : ℚ) : ℚ := max x (-x)

/-- Mesh control from its list of breakpoint values. -/
def evalL (z : List ℚ) (r : ℚ) : ℚ :=
  ((z.zip (List.range z.length)).map fun p => p.1 * max 0 (1 - absQ (20 * r - (p.2 : ℚ)))).sum

lemma sum_range_map (f : ℕ → ℚ) (N : ℕ) : ((List.range N).map f).sum = ∑ k ∈ Finset.range N, f k := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, Finset.sum_range_succ, ← ih]; simp

lemma absQ_eq (x : ℚ) : absQ x = |x| := rfl

lemma evalL_eq (z : Fin (meshN + 1) → ℚ) (r : ℚ) : evalL (List.ofFn z) r = evalRatControl z r := by
  have hz : List.ofFn z = (List.range (meshN + 1)).map fun k =>
      if hk : k < meshN + 1 then z ⟨k, hk⟩ else 0 := by
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_map, List.length_range])
      fun k h1 h2 => ?_
    have hk : k < meshN + 1 := by rw [List.length_ofFn] at h1; exact h1
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range, dif_pos hk]
  have hzip : (List.ofFn z).zip (List.range (List.ofFn z).length) =
      (List.range (meshN + 1)).map fun k =>
        ((if hk : k < meshN + 1 then z ⟨k, hk⟩ else 0), k) := by
    rw [List.length_ofFn, hz]
    have := zip_map_map (List.range (meshN + 1))
      (fun k => if hk : k < meshN + 1 then z ⟨k, hk⟩ else 0) (fun k : ℕ => k)
    rwa [List.map_id'] at this
  unfold evalL evalRatControl
  rw [hzip, List.map_map, sum_range_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp, absQ_eq]
  norm_num [meshN]

section Rows
variable {n : ℕ} (s : SimState n) (w : Option (Fin n) → ℚ) (act : RatAction n)

lemma predL_eq (v : Option (Fin n)) : predL ((verts n).map (rowOf s w act)) (rowOf s w act v) =
    ∑ j : Option (Fin n), if (restrictOrder s.order).rank j < (restrictOrder s.order).rank v
      then act.d j else 0 := by
  have hiff : ∀ j, ((restrictOrder s.order).rank j < (restrictOrder s.order).rank v) ↔
      (s.order.rank (.base j) < s.order.rank (.base v)) := fun j =>
    POrder.restrictOrder_rank_lt_iff s.order j v
  unfold predL
  rw [← sum_verts]
  induction verts n with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.filter_cons, List.sum_cons, hiff] at ih ⊢
    by_cases hx : s.order.rank (.base x) < s.order.rank (.base v)
    · have : decide ((rowOf s w act x).rk < (rowOf s w act v).rk) = true := decide_eq_true hx
      rw [if_pos this, if_pos hx, List.map_cons, List.sum_cons, ih]; rfl
    · have : decide ((rowOf s w act x).rk < (rowOf s w act v).rk) = false := decide_eq_false hx
      rw [this, if_neg hx, zero_add, ← ih]; rfl

lemma rrL_eq (v : Option (Fin n)) : rrL ((verts n).map (rowOf s w act)) (rowOf s w act v) =
    ((restrictOrder s.order).rank v).val := by
  classical
  change _ = (Finset.univ.filter fun u : Option (Fin n) =>
    s.order.rank (.base u) < s.order.rank (.base v)).card
  unfold rrL
  rw [List.filter_map, List.length_map]
  have h1 : ((verts n).filter ((fun r' => decide (r'.rk < (rowOf s w act v).rk)) ∘ rowOf s w act)).toFinset =
      Finset.univ.filter fun u : Option (Fin n) => s.order.rank (.base u) < s.order.rank (.base v) := by
    ext u
    simp only [List.mem_toFinset, List.mem_filter, mem_verts, true_and, Function.comp,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
    exact Iff.rfl
  rw [← h1, List.toFinset_card_of_nodup ((verts_nodup n).filter _)]

end Rows

/-! ### Entry probability -/

/-- Tail `P(R ≥ u)` for a level test `t` on bins: the first bin passing the test. -/
def tailL (bins : List BinD) (t : BinD → Bool) : ℚ := ((bins.filter t).map fun b => b.2.1).headD 0

/-- Quantile interval of the realized value. -/
def quantL (x : VertD) : ℚ × ℚ :=
  (1 - (if x.1 ≤ 0 then 1 else tailL x.2 fun b => decide (x.1 ≤ b.1)),
    1 - tailL x.2 fun b => decide (x.1 < b.1))

lemma quantAux (val : ℚ) : ∀ (bins : List LevelBin) (cu ct : ℚ),
    (bins.map LevelBin.upper).Pairwise (· < ·) → (∀ b ∈ bins, cu < b.upper) →
    (val = cu ∨ val ∈ bins.map LevelBin.upper) →
    quantileIntervalAux (1 - ct) val (atomsAux cu ct bins) =
      (1 - (if val ≤ cu then ct else tailL (bins.map encB) fun b => decide (val ≤ b.1)),
        1 - tailL (bins.map encB) fun b => decide (val < b.1))
  | [], cu, ct, _, _, hval => by
      have : val = cu := by simpa using hval
      subst this
      simp [atomsAux, quantileIntervalAux, tailL]
  | b :: bins, cu, ct, hs, hcu, hval => by
      have hb := hcu b (by simp)
      rw [List.map_cons, List.pairwise_cons] at hs
      have hgt : ∀ c ∈ bins, b.upper < c.upper := fun c hc =>
        hs.1 _ (List.mem_map_of_mem hc)
      simp only [atomsAux, quantileIntervalAux]
      by_cases h0 : val = cu
      · subst h0
        rw [if_pos rfl, if_pos le_rfl]
        have : tailL ((b :: bins).map encB) (fun c => decide (val < c.1)) = b.v := by
          simp [tailL, encB, List.filter_cons, hb]
        rw [this]; congr 1; ring
      · rw [if_neg h0]
        have hval' : val = b.upper ∨ val ∈ bins.map LevelBin.upper := by
          rcases hval with h | h
          · exact absurd h h0
          · simpa using h
        have hge : b.upper ≤ val := by
          rcases hval' with h | h
          · exact h.ge
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h; exact (hgt c hc).le
        have hncu : ¬ val ≤ cu := not_le.2 (hb.trans_le hge)
        have ih := quantAux val bins b.upper b.v hs.2 hgt hval'
        rw [show 1 - ct + (ct - b.v) = 1 - b.v by ring, ih, if_neg hncu]
        have e2 : tailL ((b :: bins).map encB) (fun c => decide (val < c.1)) =
            tailL (bins.map encB) fun c => decide (val < c.1) := by
          simp [tailL, encB, List.filter_cons, not_lt.2 hge]
        rw [e2]; congr 2
        by_cases hv : val ≤ b.upper
        · rw [if_pos hv]; simp [tailL, encB, List.filter_cons, hv]
        · rw [if_neg hv]; simp [tailL, encB, List.filter_cons, hv]

lemma quantL_eq (x : VertexSimState) (hs : (x.bins.map LevelBin.upper).Pairwise (· < ·))
    (hpos : ∀ b ∈ x.bins, 0 < b.upper) (hval : x.value = 0 ∨ x.value ∈ x.bins.map LevelBin.upper) :
    quantL (encV x) = quantileInterval x.bins x.value := by
  have h := quantAux x.value x.bins 0 1 hs hpos hval
  unfold quantileInterval atomsOfBins
  rw [sub_self] at h; rw [h]; rfl

/-- Entry probability of a row. -/
def probL (rows : List Row) (r : Row) : ℚ :=
  if r.d ≤ 0 then 0
  else if (quantL r.vd).2 - (quantL r.vd).1 ≤ 0 then 0
  else (evalL r.z (quantL r.vd).2 - evalL r.z (quantL r.vd).1) /
    ((predL rows r + r.d) * ((quantL r.vd).2 - (quantL r.vd).1))

/-- A state whose bins are sorted, positive, and carry the value: true along trajectories. -/
structure GoodState {n : ℕ} (s : SimState n) : Prop where
  sorted : ∀ i, ((s.vertex i).bins.map LevelBin.upper).Pairwise (· < ·)
  pos : ∀ i, ∀ b ∈ (s.vertex i).bins, 0 < b.upper
  val : ∀ i, (s.vertex i).value = 0 ∨ (s.vertex i).value ∈ (s.vertex i).bins.map LevelBin.upper

lemma goodState_of_supp {n : ℕ} {h : List (RatArrival n × RatAction n)} {s : SimState n}
    (hs : s ∈ (simRun n h).support) : GoodState s := by
  refine ⟨fun i => (P3.part3 n h s hs i).2.2.2.2.1, fun i b hb => ((P3.part3 n h s hs i).2.2.2.1 b hb).1,
    fun i => ?_⟩
  have h1 := (P3.part3 n h s hs i).2.2.2.2.2.2.2.2.2.2.2.1
  have h2 := List.mem_map_of_mem (f := Prod.fst) h1
  rw [P3.atomsOfBins_map_fst] at h2
  simpa using h2

lemma probL_eq {n : ℕ} {s : SimState n} (hg : GoodState s) (w : Option (Fin n) → ℚ)
    (act : RatAction n) (v : Option (Fin n)) :
    probL ((verts n).map (rowOf s w act)) (rowOf s w act v) = simEntryProb s act v := by
  have hq : quantL (rowOf s w act v).vd =
      quantileInterval (s.vertex v).bins (s.vertex v).value :=
    quantL_eq _ (hg.sorted v) (hg.pos v) (hg.val v)
  unfold probL simEntryProb
  rw [hq, predL_eq]
  simp only [Row.d, Row.z, rowOf, evalL_eq]

/-! ### Vertex update -/

/-- Split the bins at the new offer `w`. -/
def splitL (w : ℚ) (bins : List BinD) : List BinD :=
  if w ≤ 0 then bins
  else if bins.any fun b => decide (b.1 = w) then bins
  else (bins.filter fun b => decide (b.1 < w)) ++
    (w, ((bins.filter fun b => decide (w < b.1)).map Prod.snd).headD (0, (0, 0))) ::
      bins.filter fun b => decide (w < b.1)

lemma splitL_eq (w : ℚ) : ∀ (bins : List LevelBin), (bins.map LevelBin.upper).Pairwise (· < ·) →
    splitL w (bins.map encB) = (splitBins w bins).map encB
  | [], _ => by
      unfold splitL splitBins
      by_cases hw : w ≤ 0
      · simp [hw, not_lt.2 hw]
      · simp [hw, not_le.1 hw, encB]
  | b :: bins, hs => by
      rw [List.map_cons, List.pairwise_cons] at hs
      have hgt : ∀ c ∈ bins, b.upper < c.upper := fun c hc => hs.1 _ (List.mem_map_of_mem hc)
      have ih := splitL_eq w bins hs.2
      unfold splitBins
      by_cases hw : w ≤ 0
      · simp [splitL, hw]
      rw [if_neg hw]
      have hfg : ∀ (l : List LevelBin) (p : BinD → Bool), (∀ c ∈ l, p (encB c) = true) →
          (l.map encB).filter p = l.map encB := fun l p h => by
        rw [List.filter_eq_self]; intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact h c hc
      have hfn : ∀ (l : List LevelBin) (p : BinD → Bool), (∀ c ∈ l, p (encB c) = false) →
          (l.map encB).filter p = [] := fun l p h => by
        rw [List.filter_eq_nil_iff]; intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; simp [h c hc]
      rcases lt_trichotomy w b.upper with hlt | heq | hgt'
      · rw [if_pos hlt]
        have hall : ∀ c ∈ b :: bins, w < c.upper := by
          intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact hlt
          · exact hlt.trans (hgt c hc)
        have hany : ((b :: bins).map encB).any (fun c => decide (c.1 = w)) = false := by
          rw [List.any_eq_false]; intro x hx
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
          simp only [encB, decide_eq_true_eq]; exact (hall c hc).ne'
        unfold splitL
        rw [if_neg hw, hany, if_neg (by simp),
          hfn _ _ fun c hc => by simp only [encB, decide_eq_false_iff_not, not_lt]; exact (hall c hc).le,
          hfg _ _ fun c hc => by simp only [encB, decide_eq_true_eq]; exact hall c hc]
        simp [encB]
      · rw [if_neg heq.not_lt, if_pos heq]
        have hany : ((b :: bins).map encB).any (fun c => decide (c.1 = w)) = true := by
          rw [List.any_eq_true]; exact ⟨encB b, by simp, by simp [encB, heq]⟩
        unfold splitL; rw [if_neg hw, hany, if_pos rfl]
      · rw [if_neg hgt'.not_gt, if_neg hgt'.ne', List.map_cons, List.map_cons, ← ih]
        have hb1 : ¬ (encB b).1 = w := hgt'.ne
        have hb2 : (encB b).1 < w := hgt'
        unfold splitL
        rw [if_neg hw, if_neg hw]
        simp only [List.map_cons, List.any_cons, hb1, decide_false, Bool.false_or,
          List.filter_cons, hb2, decide_true, if_true, not_lt.2 hb2.le]
        by_cases hany : ((bins.map encB).any fun c => decide (c.1 = w)) = true
        · rw [if_pos hany, if_pos hany]
        · rw [if_neg hany, if_neg hany]; simp

/-- New data of one vertex after the winner `J` (`0`: none, `i + 1`: index `i`) is known. -/
def updL (rows : List Row) (J : ℕ) (r : Row) : VertD :=
  (if J = r.ix + 1 then max r.vd.1 r.w else r.vd.1,
    if r.d ≤ 0 then splitL r.w r.vd.2
    else (splitL r.w r.vd.2).map fun b =>
      (b.1,
        ((if rows.any fun r' => decide (J = r'.ix + 1) && decide (r'.rk < r.rk) then
            if predL rows r = 0 then b.2.1
            else 1 - ((predL rows r + r.d) * (1 - b.2.1) - evalL r.z (1 - b.2.1)) / predL rows r
          else 1 - ((1 - (predL rows r + r.d)) * (1 - b.2.1) +
            (1 - if b.1 ≤ r.w then 1 else 0) * evalL r.z (1 - b.2.1)) / (1 - predL rows r)),
          (min (7 / 2) (b.2.2.1 + (if b.1 ≤ r.w then 1 else 0) * r.d),
            b.2.2.2 + (if b.1 ≤ r.w then 1 else 0) * r.d * (1 - b.2.2.2)))))

/-- Winner as a number. -/
def encW {n : ℕ} : Option (Option (Fin n)) → ℕ
  | none => 0
  | some v => vix v + 1

lemma updL_eq {n : ℕ} {s : SimState n} (hg : GoodState s) (a : RatArrival n) (act : RatAction n)
    (J : Option (Option (Fin n))) (v : Option (Fin n)) :
    updL ((verts n).map (rowOf s (ratVertexWeight a) act)) (encW J)
      (rowOf s (ratVertexWeight a) act v) = encV ((simUpdateState s a act J).vertex v) := by
  have hwon : (((verts n).map (rowOf s (ratVertexWeight a) act)).any fun r' =>
      decide (encW J = r'.ix + 1) && decide (r'.rk < (rowOf s (ratVertexWeight a) act v).rk)) =
      (match J with
        | none => false
        | some j => decide ((restrictOrder s.order).rank j < (restrictOrder s.order).rank v)) := by
    cases J with
    | none =>
      rw [List.any_eq_false]; intro r hr
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hr; simp [encW]
    | some j =>
      have hiff := POrder.restrictOrder_rank_lt_iff s.order j v
      by_cases hlt : (restrictOrder s.order).rank j < (restrictOrder s.order).rank v
      · simp only [hlt, decide_true]
        rw [List.any_eq_true]
        refine ⟨_, List.mem_map_of_mem (mem_verts j), ?_⟩
        have : (rowOf s (ratVertexWeight a) act j).rk < (rowOf s (ratVertexWeight a) act v).rk :=
          hiff.1 hlt
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨rfl, this⟩
      · simp only [hlt, decide_false]
        rw [List.any_eq_false]; intro r hr
        obtain ⟨u, -, rfl⟩ := List.mem_map.1 hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro h1 h2
        have : j = u := vix_inj (Nat.add_right_cancel h1)
        subst this; exact hlt (hiff.2 h2)
  have hJ : (encW J = vix v + 1) ↔ J = some v := by
    cases J with
    | none => simp [encW]
    | some j => simp only [encW, Nat.add_right_cancel_iff, Option.some.injEq]
                exact ⟨vix_inj, fun h => by rw [h]⟩
  unfold updL
  rw [hwon, predL_eq]
  simp only [simUpdateState, updateVertexSimState, encV, Row.ix, Row.vd, Row.w, Row.d, Row.z, rowOf,
    hJ, splitL_eq _ _ (hg.sorted v), evalL_eq]
  congr 1
  by_cases hd : act.d v ≤ 0
  · rw [if_pos hd, if_pos hd]
  · rw [if_neg hd, if_neg hd, List.map_map, List.map_map]
    refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp, encB]
    rfl

end UL.Proof_clm_e_impl
