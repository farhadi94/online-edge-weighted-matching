import UL.Proof.clm_e_impl.ReplayKernel
set_option autoImplicit false

/-! The gradient estimator on list data, with its correctness. -/

namespace UL.Proof_clm_e_impl

open UL.ClmETrajectory

/-! ### Cost table on data -/

/-- Exposure knots. -/
def knotsL : List ℚ := List.ofFn exposureKnotsQ

/-- Rows of the cost table, indexed by `8 j + 2 τ + e`. -/
def tableL : List (List ℚ) := (List.range 96).map fun i => (List.range 21).map fun k =>
  ((paperCostRows.getD i []).getD k 0 : ℚ) / (paperCostDenom : ℚ)

def baseL : List ℚ := List.ofFn paperBaseline

/-- Interpolation in the exposure. -/
def interpL (g : List ℚ) (q : ℚ) : ℚ :=
  if q ≤ knotsL.getD 0 0 then g.getD 0 0
  else if knotsL.getD 11 0 ≤ q then g.getD 11 0
  else ((List.range 11).map fun j =>
    if knotsL.getD j 0 ≤ q ∧ q < knotsL.getD (j + 1) 0 then
      (1 - (q - knotsL.getD j 0) / (knotsL.getD (j + 1) 0 - knotsL.getD j 0)) * g.getD j 0 +
        (q - knotsL.getD j 0) / (knotsL.getD (j + 1) 0 - knotsL.getD j 0) * g.getD (j + 1) 0
    else 0).sum

def tabL (τ e : ℕ) (q v : ℚ) : ℚ :=
  interpL ((List.range 12).map fun j => evalL (tableL.getD (j * 8 + τ * 2 + e) []) v) q

lemma getD_ofFn {N : ℕ} (f : Fin N → ℚ) (j : Fin N) : (List.ofFn f).getD j.val 0 = f j := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt), List.getElem_ofFn]

lemma interpL_eq (g : Fin 12 → ℚ) (l : List ℚ) (hl : ∀ j : Fin 12, l.getD j.val 0 = g j) (q : ℚ) :
    interpL l q = expoInterpQ g q := by
  have hk : ∀ j : Fin 12, knotsL.getD j.val 0 = exposureKnotsQ j := getD_ofFn _
  have h0 : knotsL.getD 0 0 = exposureKnotsQ 0 := hk 0
  have h11 : knotsL.getD 11 0 = exposureKnotsQ 11 := hk 11
  have g0 : l.getD 0 0 = g 0 := hl 0
  have g11 : l.getD 11 0 = g 11 := hl 11
  unfold interpL expoInterpQ
  rw [h0, g0, h11, g11, sum_range_map, Finset.sum_range (n := 11)]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 := hk j.castSucc; have e2 := hk j.succ
  have e3 := hl j.castSucc; have e4 := hl j.succ
  simp only [Fin.val_castSucc, Fin.val_succ] at e1 e2 e3 e4
  rw [e1, e2, e3, e4]

lemma baseL_eq (q : ℚ) : interpL baseL q = baseQ q := interpL_eq _ _ (getD_ofFn _) q

lemma tabL_eq (τ : Fin 4) (e : Fin 2) (q v : ℚ) : tabL τ.val e.val q v = tabQ τ e q v := by
  unfold tabL tabQ
  refine interpL_eq _ _ (fun j => ?_) q
  have hj := j.isLt
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, ← evalL_eq]
  congr 1
  have hi : j.val * 8 + τ.val * 2 + e.val < 96 := by have := τ.isLt; have := e.isLt; omega
  unfold tableL
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  exact (ofFn_21 _ _ fun k => rfl).symm

/-! ### Reading a state at a level -/

/-- `(v, (q, X))` of the first bin reaching level `u`. -/
def lookL (bins : List BinD) (u : ℚ) : ℚ × (ℚ × ℚ) :=
  ((bins.filter fun b => decide (u ≤ b.1)).map Prod.snd).headD (0, (0, 0))

lemma lookL_eq {n : ℕ} (s : SimState n) (i : Option (Fin n)) {u : ℚ} (hu : 0 < u) :
    lookL ((s.vertex i).bins.map encB) u =
      (simCoverage s i u, (simExposure s i u, simIndepCoverage s i u)) := by
  have hu' : ¬ (u : ℝ) ≤ 0 := by exact_mod_cast not_le.2 hu
  unfold simCoverage simExposure simIndepCoverage
  simp only [if_neg hu']
  induction (s.vertex i).bins with
  | nil => rfl
  | cons b l ih =>
    by_cases h : u ≤ b.upper
    · have h' : (u : ℝ) ≤ (b.upper : ℝ) := by exact_mod_cast h
      simp only [lookupBin, if_pos h']
      simp [lookL, encB, h]
    · have h' : ¬ (u : ℝ) ≤ (b.upper : ℝ) := by exact_mod_cast h
      simp only [lookupBin, if_neg h']
      rw [← ih]
      simp [lookL, encB, h]

/-- Read vertex `i` of a state at level `u`. -/
def readL (st : SimD) (i : ℕ) (u : ℚ) : ℚ × (ℚ × ℚ) := lookL (st.2.getD i (0, [])).2 u

/-- Rank and class of vertex `i` (`n + 1` is the phantom). -/
def ordL (st : SimD) (i : ℕ) : ℕ × ℕ := st.1.getD i (0, 0)

/-- Index along `0, …, n, phantom`. -/
def vixP {n : ℕ} : OfflineWithPhantom n → ℕ
  | .base v => vix v
  | .phantom => n + 1

lemma vertsP_getElem {n : ℕ} (v : OfflineWithPhantom n) : (vertsP n)[vixP v]? = some v := by
  unfold vertsP
  cases v with
  | base v =>
    rw [List.getElem?_append_left (by simpa [verts_length] using vix_lt v), List.getElem?_map]
    change Option.map _ ((verts n)[vix v]?) = _
    rw [verts_getElem]; rfl
  | phantom =>
    rw [List.getElem?_append_right (by simp [verts_length, vixP])]
    simp [verts_length, vixP]

lemma ordL_eq {n : ℕ} (s : SimState n) (v : OfflineWithPhantom n) :
    ordL (encS s) (vixP v) = ((s.order.rank v).val, (s.order.keyClass v).val) := by
  unfold ordL encS encO
  rw [List.getD_eq_getElem?_getD]
  simp [List.getElem?_map, vertsP_getElem]

lemma readL_eq {n : ℕ} (s : SimState n) (i : Option (Fin n)) {u : ℚ} (hu : 0 < u) :
    readL (encS s) (vix i) u =
      (simCoverage s i u, (simExposure s i u, simIndepCoverage s i u)) := by
  have : (encS s).2.getD (vix i) (0, []) = encV (s.vertex i) := by
    unfold encS
    rw [List.getD_eq_getElem?_getD]
    simp [List.getElem?_map, verts_getElem]
  unfold readL; rw [this]; exact lookL_eq s i hu

/-! ### Empirical potentials -/

def meanL (l : List ℚ) : ℚ := l.sum / (l.length : ℚ)

/-- Empirical expected cost of vertex `i` against rival `B`. -/
def rivalL (l : List SimD) (i : ℕ) (u : ℚ) (B : ℕ) : ℚ :=
  meanL (l.map fun st => tabL (ordL st i).2 (if (ordL st B).1 < (ordL st i).1 then 1 else 0)
    (readL st i u).2.1 (readL st i u).1)

def maxFrom (x : ℚ) (l : List ℚ) : ℚ := l.foldl (fun a b => max a b) x

/-- Empirical potential of vertex `i` among `N = n + 2` vertices. -/
def potL (N : ℕ) (l : List SimD) (i : ℕ) (u : ℚ) : ℚ :=
  if i = 0 then 0
  else maxFrom (rivalL l i u (N - 1))
      (((List.range N).filter fun B => decide (B ≠ i)).map (rivalL l i u)) -
    meanL (l.map fun st => interpL baseL (readL st i u).2.1 * (readL st i u).2.2)

lemma maxFrom_spec (l : List ℚ) : ∀ x, (x ≤ maxFrom x l ∧ ∀ y ∈ l, y ≤ maxFrom x l) ∧
    (maxFrom x l = x ∨ maxFrom x l ∈ l) := by
  induction l with
  | nil => intro x; simp [maxFrom]
  | cons z l ih =>
    intro x
    obtain ⟨⟨h1, h2⟩, h3⟩ := ih (max x z)
    change (x ≤ maxFrom (max x z) l ∧ ∀ y ∈ z :: l, y ≤ maxFrom (max x z) l) ∧
      (maxFrom (max x z) l = x ∨ maxFrom (max x z) l ∈ z :: l)
    refine ⟨⟨(le_max_left _ _).trans h1, fun y hy => ?_⟩, ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact (le_max_right _ _).trans h1
      · exact h2 y hy
    · rcases h3 with h3 | h3
      · rw [h3]; rcases max_choice x z with h | h <;> rw [h] <;> simp
      · exact Or.inr (by simp [h3])

lemma vixP_inj {n : ℕ} {u v : OfflineWithPhantom n} (h : vixP u = vixP v) : u = v := by
  have h1 := vertsP_getElem u; rw [h, vertsP_getElem v] at h1; exact (Option.some.inj h1).symm

lemma vixP_lt {n : ℕ} (v : OfflineWithPhantom n) : vixP v < n + 2 := by
  cases v with
  | base v => have := vix_lt v; simp only [vixP]; omega
  | phantom => simp [vixP]

lemma rivalL_eq {n : ℕ} (l : List (SimState n)) (j : Fin n) {u : ℚ} (hu : 0 < u)
    (B : OfflineWithPhantom n) : rivalL (l.map encS) (vix (some j)) u (vixP B) =
      meanQ (l.map fun s => tabQ (s.order.keyClass (.base (some j)))
        (rivalIndicator s.order.precedes B (.base (some j))) (simExposure s (some j) u)
        (simCoverage s (some j) u)) := by
  have key : (l.map encS).map (fun st => tabL (ordL st (vix (some j))).2
      (if (ordL st (vixP B)).1 < (ordL st (vix (some j))).1 then 1 else 0)
      (readL st (vix (some j)) u).2.1 (readL st (vix (some j)) u).1) =
      l.map fun s => tabQ (s.order.keyClass (.base (some j)))
        (rivalIndicator s.order.precedes B (.base (some j))) (simExposure s (some j) u)
        (simCoverage s (some j) u) := by
    rw [List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp]
    have e1 : ordL (encS s) (vix (some j)) = _ := ordL_eq s (.base (some j))
    rw [e1, ordL_eq s B, readL_eq s (some j) hu]
    have e2 : (if (s.order.rank B).val < (s.order.rank (.base (some j))).val then 1 else 0) =
        (rivalIndicator s.order.precedes B (.base (some j))).val := by
      unfold rivalIndicator PermanentOrder.precedes
      by_cases h : s.order.rank B < s.order.rank (.base (some j))
      · rw [if_pos h, if_pos (Fin.lt_def.1 h)]; rfl
      · rw [if_neg h, if_neg fun h' => h (Fin.lt_def.2 h')]; rfl
    rw [e2, tabL_eq]
  unfold rivalL
  rw [key]; rfl

/-- Maximum over the rivals of a vertex, as a list maximum over indices. -/
lemma maxFrom_rivals {n : ℕ} (i : Option (Fin n)) (F : OfflineWithPhantom n → ℚ) (G : ℕ → ℚ)
    (hG : ∀ B, G (vixP B) = F B) (hne : (rivalsOf i).Nonempty) :
    maxFrom (G (n + 1)) (((List.range (n + 2)).filter fun B => decide (B ≠ vix i)).map G) =
      (rivalsOf i).sup' hne F := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := maxFrom_spec
    (((List.range (n + 2)).filter fun B => decide (B ≠ vix i)).map G) (G (n + 1))
  have hmem : ∀ B : OfflineWithPhantom n, B ≠ .base i → F B ≤ (rivalsOf i).sup' hne F := fun B hB =>
    Finset.le_sup' F (Finset.mem_erase.2 ⟨hB, Finset.mem_univ _⟩)
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun B hB => ?_)
  · rcases h3 with h3 | h3
    · rw [h3]
      have h4 := hG .phantom
      change G (n + 1) = _ at h4
      rw [h4]; exact hmem _ fun h => nomatch h
    · obtain ⟨k, hk, hk2⟩ := List.mem_map.1 h3
      obtain ⟨hk3, hk4⟩ := List.mem_filter.1 hk
      have hk5 := List.mem_range.1 hk3
      have hlen : k < (vertsP n).length := by
        rw [vertsP, List.length_append, List.length_map, verts_length]; exact hk5
      obtain ⟨B, hkB⟩ : ∃ B : OfflineWithPhantom n, vixP B = k := by
        refine ⟨(vertsP n)[k], ?_⟩
        obtain ⟨p1, q1⟩ := List.getElem?_eq_some_iff.1 (vertsP_getElem (vertsP n)[k])
        exact (List.Nodup.getElem_inj_iff (vertsP_nodup n)).1 q1
      rw [← hk2, ← hkB, hG]
      refine hmem B fun h => ?_
      rw [h] at hkB
      exact (of_decide_eq_true hk4) hkB.symm
  · rw [← hG]
    refine h2 _ (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_range.2 (vixP_lt B), ?_⟩))
    refine decide_eq_true fun h => ?_
    exact (Finset.mem_erase.1 hB).1 (vixP_inj (v := .base i) h)

lemma potL_eq {n : ℕ} (l : List (SimState n)) (i : Option (Fin n)) {u : ℚ} (hu : 0 < u) :
    potL (n + 2) (l.map encS) (vix i) u = potQ l i u := by
  cases i with
  | none => rfl
  | some j =>
    have h1 := maxFrom_rivals (some j) _ (rivalL (l.map encS) (vix (some j)) u)
      (fun B => rivalL_eq l j hu B)
      ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
    have h2 : (l.map encS).map (fun st => interpL baseL (readL st (vix (some j)) u).2.1 *
        (readL st (vix (some j)) u).2.2) =
        l.map fun s => baseQ (simExposure s (some j) u) * simIndepCoverage s (some j) u := by
      rw [List.map_map]
      refine List.map_congr_left fun s _ => ?_
      simp only [Function.comp]
      rw [readL_eq s (some j) hu, baseL_eq]
    unfold potL potQ
    rw [if_neg (by simp [vix, ClmDAppE.vertexIndex]), h2]
    exact congrArg (fun x => x - meanL _) h1

end UL.Proof_clm_e_impl
