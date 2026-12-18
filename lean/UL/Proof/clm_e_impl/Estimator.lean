import UL.Proof.clm_e_impl.Levels
set_option autoImplicit false

/-! Lemma 2, second half: on coupled samples the gradient estimator equals its discrete version. -/

namespace UL.Proof_clm_e_impl

open MeasureTheory UL.ClmETrajectory
open UL.Proof_clm_e_trajectory_Race2
open scoped ENNReal

/-! ### Rational cost table -/

lemma expoInterp_cast (g : Fin 12 → ℚ) (q : ℚ) :
    exposureInterp (fun j => (g j : ℝ)) (q : ℝ) = (expoInterpQ g q : ℝ) := by
  have hk : ∀ j, exposureKnot j = (exposureKnotsQ j : ℝ) := fun _ => rfl
  unfold exposureInterp expoInterpQ
  simp only [hk, Rat.cast_le, Rat.cast_lt]
  split_ifs
  · rfl
  · rfl
  · rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · push_cast; ring
    · simp

lemma tab_cast (τ : Fin 4) (e : Fin 2) (q v : ℚ) :
    paperCostTable.eval τ e (q : ℝ) (v : ℝ) = (tabQ τ e q v : ℝ) := by
  unfold CostTable.eval tabQ
  rw [← expoInterp_cast]
  congr 1; funext j
  rw [P3.evalRatControl_cast]
  rfl

lemma base_cast (q : ℚ) : paperCostTable.evalBaseline (q : ℝ) = (baseQ q : ℝ) :=
  expoInterp_cast paperBaseline q

lemma gradEstKProb_cast (L : ℕ) (k : Fin (L + 1)) : gradEstKProb L k = (gradEstKProbQ L k : ℝ) := rfl

/-! ### Level dependence of simulated states -/

lemma lookupBin_congr {w w' : ℝ} : ∀ (bins : List LevelBin),
    (∀ b ∈ bins, (w ≤ (b.upper : ℝ) ↔ w' ≤ (b.upper : ℝ))) → lookupBin w bins = lookupBin w' bins
  | [], _ => rfl
  | b :: bins, h => by
      have ih := lookupBin_congr bins fun c hc => h c (by simp [hc])
      simp only [lookupBin, h b (by simp), ih]

/-- `w` and the discrete level `u` see the same bins. -/
structure SameLevel {n : ℕ} (s : SimState n) (w : ℝ) (u : ℚ) : Prop where
  w0 : 0 < w
  u0 : 0 < u
  iff : ∀ i, ∀ b ∈ (s.vertex i).bins, (w ≤ (b.upper : ℝ) ↔ u ≤ b.upper)

namespace SameLevel
variable {n : ℕ} {s : SimState n} {w : ℝ} {u : ℚ}

lemma look (h : SameLevel s w u) (i : Option (Fin n)) :
    lookupBin w (s.vertex i).bins = lookupBin (u : ℝ) (s.vertex i).bins :=
  lookupBin_congr _ fun b hb => by rw [h.iff i b hb]; exact_mod_cast Iff.rfl

lemma nle (h : SameLevel s w u) : ¬ w ≤ 0 ∧ ¬ (u : ℝ) ≤ 0 :=
  ⟨not_le.2 h.w0, not_le.2 (by exact_mod_cast h.u0)⟩

lemma cov (h : SameLevel s w u) (i : Option (Fin n)) : simCoverage s i w = simCoverage s i u := by
  unfold simCoverage; rw [h.look i, if_neg h.nle.1, if_neg h.nle.2]
lemma exp (h : SameLevel s w u) (i : Option (Fin n)) : simExposure s i w = simExposure s i u := by
  unfold simExposure; rw [h.look i, if_neg h.nle.1, if_neg h.nle.2]
lemma ind (h : SameLevel s w u) (i : Option (Fin n)) :
    simIndepCoverage s i w = simIndepCoverage s i u := by
  unfold simIndepCoverage; rw [h.look i, if_neg h.nle.1, if_neg h.nle.2]

end SameLevel

section
variable (selFn : SelFn) (ctrlFn : CtrlFn) {n : ℕ}

lemma relevant_congr (h : CHist n) (i : Option (Fin n)) (w : ℝ) :
    relevantSelectionProbs (toRealHistory (ratH selFn ctrlFn h)) i w =
      relevantSelectionProbs (selH selFn ctrlFn h) i w := by
  unfold relevantSelectionProbs toRealHistory ratH selH
  simp only [List.filterMap_map, List.map_map]
  refine List.filterMap_congr fun p _ => ?_
  have hd : (ratAct selFn ctrlFn p.2).toSelectionAction.d i = (selAct selFn ctrlFn p.2).d i :=
    ((actRel_choice selFn ctrlFn p.2).d i).symm
  simp only [Function.comp, hd]
  by_cases hh : IsRelevantArrival p.1.toArrival i w ∧ 0 < (selAct selFn ctrlFn p.2).d i
  · rw [if_pos (by rw [hd]; exact hh), if_pos hh]
  · rw [if_neg (by rw [hd]; exact hh), if_neg hh]

/-- Facts about a simulated state after the history `h`: deterministic statistics and bins on
offers. -/
lemma supp_facts (h : CHist n) {s : SimState n} (hs : s ∈ (simRun n (ratH selFn ctrlFn h)).support) :
    (∀ i, ∀ w : ℝ, 0 < w → (simExposure s i w : ℝ) = exposure (selH selFn ctrlFn h) i w ∧
      (simIndepCoverage s i w : ℝ) = indepCoverage (selH selFn ctrlFn h) i w) ∧
    ∀ i, ∀ b ∈ (s.vertex i).bins, ∃ p ∈ h, ∃ j : Fin n, i = some j ∧ p.1.weight j = b.upper := by
  refine ⟨fun i w hw => ?_, fun i b hb => ?_⟩
  · have h1 := (P3.part3 n _ s hs i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w hw
    unfold exposure indepCoverage at h1 ⊢
    rw [← relevant_congr]; exact h1
  · have h1 := (P3.part3 n _ s hs i).2.2.1
    have h2 : b.upper ∈ historyPosCuts (ratH selFn ctrlFn h) i := by
      rw [← h1]; exact List.mem_map_of_mem hb
    obtain ⟨hpos, p, hp, hpw⟩ := (P3.mem_historyPosCuts_iff _ i _).1 h2
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    cases i with
    | none => simp only [ratVertexWeight] at hpw; exact absurd hpw hpos.ne
    | some j => exact ⟨q, hq, j, rfl, hpw⟩

lemma sameLevel_of_supp (h h' : CHist n) (a : RatArrival n)
    (hsub : ∀ p ∈ h', p.1 ∈ h.map Prod.fst ++ [a]) {s : SimState n}
    (hs : s ∈ (simRun n (ratH selFn ctrlFn h')).support) {w : ℝ} {u : ℚ} (hw : 0 < w) (hu : 0 < u)
    (hsep : ∀ x ∈ offers h a, (w ≤ (x : ℝ) ↔ u ≤ x)) : SameLevel s w u := by
  refine ⟨hw, hu, fun i b hb => ?_⟩
  obtain ⟨p, hp, j, -, hpj⟩ := (supp_facts selFn ctrlFn h' hs).2 i b hb
  refine hsep _ (List.mem_flatMap.2 ⟨p.1, hsub p hp, List.mem_ofFn.2 ⟨j, hpj⟩⟩)

/-! ### Empirical means -/

lemma sum_range_list (f : ℕ → ℝ) (r : ℕ) :
    ∑ m ∈ Finset.range r, f m = ((List.range r).map f).sum := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, List.range_succ, ih]; simp

lemma mean_cast {α : Type} (r : ℕ) (x : ℕ → α) (f : α → ℚ) (g : ℕ → ℝ)
    (hg : ∀ m < r, g m = (f (x m) : ℝ)) :
    (∑ m ∈ Finset.range r, g m) / (r : ℝ) =
      (meanQ (((List.range r).map x).map f) : ℝ) := by
  unfold meanQ
  rw [Finset.sum_congr rfl fun m hm => hg m (Finset.mem_range.1 hm), sum_range_list]
  push_cast
  simp [List.map_map, Function.comp_def]

lemma mean_const {α : Type} {r : ℕ} (hr : 0 < r) (l : List α) (hl : l.length = r) (f : α → ℚ)
    (c : ℚ) (hc : ∀ x ∈ l, f x = c) : meanQ (l.map f) = c := by
  unfold meanQ
  have : l.map f = List.replicate r c := by
    rw [List.eq_replicate_iff]; simp only [List.length_map, hl, true_and, List.mem_map]
    rintro _ ⟨x, hx, rfl⟩; exact hc x hx
  rw [this]
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  simp [hr']

lemma sup'_cast {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℚ) :
    ((s.sup' hs f : ℚ) : ℝ) = s.sup' hs fun i => (f i : ℝ) :=
  Finset.comp_sup'_eq_sup'_comp hs (fun x : ℚ => (x : ℝ)) fun x y => Rat.cast_max x y

/-- A potential level from sampled states whose statistics are deterministic. -/
lemma pot_cast {r : ℕ} (hr : 0 < r) (x : ℕ → SimState n) (j : Fin n) (w : ℝ) (u : ℚ)
    (hlev : ∀ m < r, SameLevel (x m) w u) (q X : ℝ)
    (hq : ∀ m < r, (simExposure (x m) (some j) w : ℝ) = q)
    (hX : ∀ m < r, (simIndepCoverage (x m) (some j) w : ℝ) = X)
    (C : OfflineWithPhantom n → ℕ → ℝ)
    (hC : ∀ B, ∀ m < r, C B m = paperCostTable.eval ((x m).order.keyClass (.base (some j)))
      (rivalIndicator (x m).order.precedes B (.base (some j))) q
      (simCoverage (x m) (some j) w : ℝ)) :
    (rivalsOf (some j)).sup'
      ⟨.phantom, Finset.mem_erase.mpr ⟨(fun h => nomatch h), Finset.mem_univ _⟩⟩
      (fun B => (∑ m ∈ Finset.range r, C B m) / (r : ℝ)) - paperCostTable.evalBaseline q * X =
      (potQ ((List.range r).map x) (some j) u : ℝ) := by
  unfold potQ
  rw [Rat.cast_sub, sup'_cast]
  congr 1
  · refine Finset.sup'_congr _ rfl fun B _ => ?_
    refine mean_cast r x _ _ fun m hm => ?_
    rw [hC B m hm, ← hq m hm, tab_cast, (hlev m hm).exp, (hlev m hm).cov]
  · obtain ⟨m0, hm0⟩ : ∃ m0, m0 < r := ⟨0, hr⟩
    have hqQ : q = ((simExposure (x m0) (some j) u : ℚ) : ℝ) := by
      rw [← hq m0 hm0, (hlev m0 hm0).exp]
    have hXQ : X = ((simIndepCoverage (x m0) (some j) u : ℚ) : ℝ) := by
      rw [← hX m0 hm0, (hlev m0 hm0).ind]
    rw [mean_const hr _ (by simp) _
      (baseQ (simExposure (x m0) (some j) u) * simIndepCoverage (x m0) (some j) u)]
    · rw [hqQ, hXQ, base_cast]; push_cast; rfl
    · intro s hs
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hs
      have hm := List.mem_range.1 hm
      have e1 : simExposure (x m) (some j) (u : ℝ) = simExposure (x m0) (some j) u := by
        have : ((simExposure (x m) (some j) u : ℚ) : ℝ) = (simExposure (x m0) (some j) u : ℚ) := by
          rw [← hqQ, ← (hlev m hm).exp]; exact hq m hm
        exact_mod_cast this
      have e2 : simIndepCoverage (x m) (some j) (u : ℝ) = simIndepCoverage (x m0) (some j) u := by
        have : ((simIndepCoverage (x m) (some j) u : ℚ) : ℝ) =
            (simIndepCoverage (x m0) (some j) u : ℚ) := by
          rw [← hXQ, ← (hlev m hm).ind]; exact hX m hm
        exact_mod_cast this
      rw [e1, e2]

/-- Sampled replays are good: coupled to the continuous ones and in the support. -/
structure GoodReplay (h : CHist n) (a : RatArrival n) (c : Choice n)
    (q : ReplayStepOmega (selH selFn ctrlFn h)) (ss : SimState n × SimState n) : Prop where
  obs : ReplayObs selFn ctrlFn h a c q ss
  pre : ss.1 ∈ (simRun n (ratH selFn ctrlFn h)).support
  post : ss.2 ∈ (simRun n (ratH selFn ctrlFn (h ++ [(a, c)]))).support

lemma good_of_supp {h : CHist n} {a : RatArrival n} {c : Choice n} {ss : SimState n × SimState n}
    (hs : ss ∈ (replayPMF selFn ctrlFn h a c).support) :
    ss.1 ∈ (simRun n (ratH selFn ctrlFn h)).support ∧
      ss.2 ∈ (simRun n (ratH selFn ctrlFn (h ++ [(a, c)]))).support := by
  simp only [replayPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hs
  obtain ⟨s, hs, s', hs', rfl⟩ := hs
  refine ⟨hs, ?_⟩
  rw [ratH_append, simRun_append, PMF.mem_support_bind_iff]
  exact ⟨s, hs, hs'⟩

lemma Y_cast {h : CHist n} {a : RatArrival n} {c : Choice n} {w : ℝ} {u : ℚ} (hw : 0 < w)
    (hu : 0 < u) (hsep : ∀ x ∈ offers h a, (w ≤ (x : ℝ) ↔ u ≤ x)) {r : ℕ} (hr : 0 < r)
    (reps : ℕ → ReplayStepOmega (selH selFn ctrlFn h)) (x : ℕ → SimState n × SimState n)
    (hgood : ∀ m < r, GoodReplay selFn ctrlFn h a c (reps m) (x m)) (i : Option (Fin n)) :
    empGradLevelIntegrand paperCostTable appEGamma (selH selFn ctrlFn h) a.toArrival
      (selAct selFn ctrlFn c) r reps i w = (YQ h a u ((List.range r).map x) i : ℝ) := by
  unfold empGradLevelIntegrand YQ
  rw [Rat.cast_sub, Rat.cast_max, maxOffered_eq]
  congr 1
  · cases i with
    | none => simp [empPrePotentialLevel, empPostPotentialLevel, potQ]
    | some j =>
      have hsub1 : ∀ p ∈ h, p.1 ∈ h.map Prod.fst ++ [a] := fun p hp =>
        List.mem_append_left _ (List.mem_map_of_mem hp)
      have hsub2 : ∀ p ∈ h ++ [(a, c)], p.1 ∈ h.map Prod.fst ++ [a] := by
        intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact hsub1 p hp
        · rw [List.mem_singleton.1 hp]; simp
      congr 1
      · rw [List.map_map]
        refine pot_cast hr (fun m => (x m).1) j w u
          (fun m hm => sameLevel_of_supp selFn ctrlFn h h a hsub1 (hgood m hm).pre hw hu hsep) _ _
          (fun m hm => ((supp_facts selFn ctrlFn h (hgood m hm).pre).1 _ w hw).1)
          (fun m hm => ((supp_facts selFn ctrlFn h (hgood m hm).pre).1 _ w hw).2) _ ?_
        intro B m hm
        have ho := (hgood m hm).obs
        rw [← ho.preClass, ← ho.preRival, ← ho.preCov]
      · rw [List.map_map]
        refine pot_cast hr (fun m => (x m).2) j w u
          (fun m hm => sameLevel_of_supp selFn ctrlFn h _ a hsub2 (hgood m hm).post hw hu hsep) _ _
          (fun m hm => ?_) (fun m hm => ?_) _ ?_
        · have := ((supp_facts selFn ctrlFn _ (hgood m hm).post).1 (some j) w hw).1
          rwa [selH_append] at this
        · have := ((supp_facts selFn ctrlFn _ (hgood m hm).post).1 (some j) w hw).2
          rwa [selH_append] at this
        · intro B m hm
          have ho := (hgood m hm).obs
          rw [← ho.postClass, ← ho.postRival, ← ho.postCov]
  · have : vertexWeight a.toArrival i = ((ratVertexWeight a i : ℚ) : ℝ) := by cases i <;> simp [vertexWeight, ratVertexWeight, RatArrival.toArrival]
    rw [this, appEGamma]; push_cast; ring

/-- On good samples the estimator is the cast of its discrete version. -/
lemma ghat_cast {h : CHist n} {a : RatArrival n} {c : Choice n} {B : ℕ} {w : ℝ} {u : ℚ}
    (hw : 0 < w) (hu : 0 < u) (hsep : ∀ x ∈ offers h a, (w ≤ (x : ℝ) ↔ u ≤ x))
    (k : Fin (gradEstL n B + 1)) (reps : ℕ → ReplayStepOmega (selH selFn ctrlFn h))
    (x : ℕ → SimState n × SimState n)
    (hgood : ∀ m < 2 ^ k.val, GoodReplay selFn ctrlFn h a c (reps m) (x m)) (i : Option (Fin n)) :
    gradEstimator paperCostTable appEGamma (selH selFn ctrlFn h) a.toArrival
      (selAct selFn ctrlFn c) B (w, k, reps) i =
      (ghatQ h a (gradEstL n B) k u ((List.range (2 ^ k.val)).map x) i : ℝ) := by
  have htake : ∀ r ≤ 2 ^ k.val, ((List.range (2 ^ k.val)).map x).take r = (List.range r).map x := by
    intro r hr; rw [← List.map_take, List.take_range, min_eq_left hr]
  have hY : ∀ r, 0 < r → r ≤ 2 ^ k.val → empGradLevelIntegrand paperCostTable appEGamma
      (selH selFn ctrlFn h) a.toArrival (selAct selFn ctrlFn c) r reps i w =
      (YQ h a u (((List.range (2 ^ k.val)).map x).take r) i : ℝ) := fun r h0 h1 => by
    rw [htake r h1]
    exact Y_cast selFn ctrlFn hw hu hsep h0 reps x (fun m hm => hgood m (hm.trans_le h1)) i
  unfold gradEstimator ghatQ
  dsimp only
  split_ifs with hk
  · rw [hY 1 one_pos Nat.one_le_two_pow, gradEstKProb_cast]; push_cast; rfl
  · rw [hY _ (by positivity) le_rfl,
      hY _ (by positivity) (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)),
      gradEstKProb_cast]
    push_cast; rfl

end

end UL.Proof_clm_e_impl
