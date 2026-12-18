import UL.Proof.clm_v5.SoundCore
import UL.Proof.clm_v5.SoundAtoms
import UL.Proof.clm_v5.SoundConcave
import UL.Proof.clm_v5.SoundTransport
import UL.Proof.clm_a3_bernstein_cell
import UL.Proof.clm_a2_lower_poly
import UL.Proof.clm_a2_exposure_strips
import UL.Proof.clm_a1_tilted_old_rival
import UL.Proof.clm_a3_envelope_split
import UL.Proof.clm_v1
import UL.Proof.lem_4_2
import UL.Proof.lem_5_1
import UL.Proof.lem_7_1
import UL.Proof.clm_t1
import UL.Proof.cit_t2
import UL.Proof.clm_4_1
set_option autoImplicit false

/-!
# Soundness of one law: `LawCert ⇒ CoreConclusion`

For `t` in the law's segment and an exposure `q`, take the cell `C` of the certificate containing
`(t, q)` and apply Claim A.3.2 (`S_clm_a3_bernstein_cell`) on `V = Option (Fin m)` with the
profiles `lawProfile` at the cell endpoints, the tilted old-rival distributions at the cell
endpoints, and the duals of the two faces.  The premise of A.3.2 on `Γ₁ + Γ₂` is obtained from
`FaceValid` by grouping the permanent orders into atoms (`SoundAtoms`), and transporting the atoms
to the arcs (`SoundTransport`, `SoundConcave`).
-/

namespace UL.Proof_clm_v5

open UL MeasureTheory

namespace Cell

/-! ## 1. Law algebra -/

theorem interp_affine (L : LawQ) (w : ℚ × ℚ) (s t lam : ℝ) :
    L.interp w ((1 - lam) * s + lam * t) = (1 - lam) * L.interp w s + lam * L.interp w t := by
  unfold LawQ.interp; ring

theorem interp_lo (L : LawQ) (w : ℚ × ℚ) : L.interp w (L.lo : ℝ) = (w.1 : ℝ) := by
  unfold LawQ.interp; simp

theorem interp_hi (L : LawQ) (hlt : L.lo < L.hi) (w : ℚ × ℚ) :
    L.interp w (L.hi : ℝ) = (w.2 : ℝ) := by
  have h : (L.hi : ℝ) - (L.lo : ℝ) ≠ 0 := by
    have : (L.lo : ℝ) < (L.hi : ℝ) := by exact_mod_cast hlt
    linarith
  unfold LawQ.interp
  rw [div_self h]; ring

/-- For `t ∈ [lo, hi]`, interpolation is a convex combination of the endpoint values. -/
theorem interp_convex (L : LawQ) (hlt : L.lo < L.hi) {t : ℝ}
    (h0 : (L.lo : ℝ) ≤ t) (h1 : t ≤ (L.hi : ℝ)) :
    ∃ mu : ℝ, 0 ≤ mu ∧ mu ≤ 1 ∧
      ∀ w : ℚ × ℚ, L.interp w t = (1 - mu) * (w.1 : ℝ) + mu * (w.2 : ℝ) := by
  have hD : (0 : ℝ) < (L.hi : ℝ) - (L.lo : ℝ) := by
    have : (L.lo : ℝ) < (L.hi : ℝ) := by exact_mod_cast hlt
    linarith
  refine ⟨(t - L.lo) / (L.hi - L.lo), div_nonneg (by linarith) hD.le,
    (div_le_one hD).mpr (by linarith), fun w => ?_⟩
  unfold LawQ.interp; ring

theorem interp_sum {ι : Type*} (L : LawQ) (s : Finset ι) (f : ι → ℚ × ℚ) (t : ℝ) :
    ∑ i ∈ s, L.interp (f i) t = L.interp (∑ i ∈ s, (f i).1, ∑ i ∈ s, (f i).2) t := by
  unfold LawQ.interp
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  push_cast
  rw [Finset.sum_sub_distrib]

theorem sum_get (l : List (ℚ × ℚ)) (f : ℚ × ℚ → ℚ) :
    ∑ j : Fin l.length, f (l.get j) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_get <;> simp

variable {L : LawQ}

theorem lo_lt_hi (hW : L.WellFormed) : L.lo < L.hi := hW.2.1

theorem widthAt_nonneg (hW : L.WellFormed) {t : ℝ} (h0 : (L.lo : ℝ) ≤ t) (h1 : t ≤ (L.hi : ℝ))
    (j : Fin L.n) : 0 ≤ L.widthAt j t := by
  obtain ⟨mu, hm0, hm1, hmu⟩ := interp_convex L (lo_lt_hi hW) h0 h1
  have hw := hW.2.2.2.1 (L.widths.get j) (List.get_mem _ _)
  unfold LawQ.widthAt
  rw [hmu]
  have h1' : (0 : ℝ) ≤ ((L.widths.get j).1 : ℝ) := by exact_mod_cast hw.1
  have h2' : (0 : ℝ) ≤ ((L.widths.get j).2 : ℝ) := by exact_mod_cast hw.2
  nlinarith [mul_nonneg (sub_nonneg.mpr hm1) h1', mul_nonneg hm0 h2']

theorem sum_widthAt (hW : L.WellFormed) (t : ℝ) :
    ∑ j : Fin L.n, L.widthAt j t = 1 - t := by
  unfold LawQ.widthAt
  rw [interp_sum]
  have e1 : ∑ j : Fin L.n, (L.widths.get j).1 = 1 - L.lo := by
    rw [← hW.2.2.2.2.1]; exact sum_get L.widths Prod.fst
  have e2 : ∑ j : Fin L.n, (L.widths.get j).2 = 1 - L.hi := by
    rw [← hW.2.2.2.2.2.1]; exact sum_get L.widths Prod.snd
  rw [e1, e2]
  have hD : (L.hi : ℝ) - (L.lo : ℝ) ≠ 0 := by
    have : (L.lo : ℝ) < (L.hi : ℝ) := by exact_mod_cast lo_lt_hi hW
    linarith
  unfold LawQ.interp
  push_cast
  field_simp
  ring

theorem price_mem (hW : L.WellFormed) {t : ℝ} (h0 : (L.lo : ℝ) ≤ t) (h1 : t ≤ (L.hi : ℝ)) :
    L.price t ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨mu, hm0, hm1, hmu⟩ := interp_convex L (lo_lt_hi hW) h0 h1
  obtain ⟨_, _, _, _, _, _, _, _, _, hp0, hp0', hp1, hp1', _⟩ := hW
  unfold LawQ.price
  rw [hmu]
  have a0 : (0 : ℝ) ≤ (L.p0 : ℝ) := by exact_mod_cast hp0
  have a1 : (L.p0 : ℝ) ≤ 1 := by exact_mod_cast hp0'
  have b0 : (0 : ℝ) ≤ (L.p1 : ℝ) := by exact_mod_cast hp1
  have b1 : (L.p1 : ℝ) ≤ 1 := by exact_mod_cast hp1'
  constructor <;> simp only <;> nlinarith

theorem lo_nonneg_real (hW : L.WellFormed) : (0 : ℝ) ≤ (L.lo : ℝ) := by exact_mod_cast hW.1

theorem hi_le_real (hW : L.WellFormed) : (L.hi : ℝ) ≤ 66 / 100 := by
  have h : ((L.hi : ℚ) : ℝ) ≤ ((66 / 100 : ℚ) : ℝ) := by exact_mod_cast hW.2.2.1
  norm_num at h ⊢; linarith

/-- A path with admissible endpoints stays admissible at interior points. -/
theorem pathAt_mem (hW : L.WellFormed) {x y : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 - L.lo)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1 - L.hi) {t : ℝ} (h0 : (L.lo : ℝ) ≤ t) (h1 : t ≤ (L.hi : ℝ)) :
    pathAt L x y t ∈ Set.Icc (0 : ℝ) (1 - t) := by
  obtain ⟨mu, hm0, hm1, hmu⟩ := interp_convex L (lo_lt_hi hW) h0 h1
  have ht : t = (1 - mu) * (L.lo : ℝ) + mu * (L.hi : ℝ) := by
    have := hmu (L.lo, L.hi)
    have h2 : L.interp (L.lo, L.hi) t = t := by
      have hD : (L.hi : ℝ) - (L.lo : ℝ) ≠ 0 := by
        have : (L.lo : ℝ) < (L.hi : ℝ) := by exact_mod_cast lo_lt_hi hW
        linarith
      unfold LawQ.interp; field_simp; ring
    rw [h2] at this; simpa using this
  unfold pathAt
  rw [hmu]
  have a0 : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0
  have a1 : (x : ℝ) ≤ 1 - (L.lo : ℝ) := by exact_mod_cast hx1
  have b0 : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy0
  have b1 : (y : ℝ) ≤ 1 - (L.hi : ℝ) := by exact_mod_cast hy1
  have m1 := mul_le_mul_of_nonneg_left a1 (sub_nonneg.mpr hm1)
  have m2 := mul_le_mul_of_nonneg_left b1 hm0
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hm1) a0, mul_nonneg hm0 b0]
  · rw [ht]; simp only; nlinarith

/-! ## 2. The placed profile -/

theorem lawProfile_some (L : LawQ) (m : ℕ) (ι : Fin L.n → Fin m) (t : ℝ) (v : Fin m) :
    lawProfile L m ι t (some v) = ∑ j : Fin L.n, if ι j = v then L.widthAt j t else 0 := rfl

theorem lawProfile_nonneg (hW : L.WellFormed) (m : ℕ) (ι : Fin L.n → Fin m) {t : ℝ}
    (h0 : (L.lo : ℝ) ≤ t) (h1 : t ≤ (L.hi : ℝ)) (u : Option (Fin m)) :
    0 ≤ lawProfile L m ι t u := by
  cases u with
  | none => exact (lo_nonneg_real hW).trans h0
  | some v =>
    rw [lawProfile_some]
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact widthAt_nonneg hW h0 h1 j
    · exact le_rfl

theorem sum_some_lawProfile (L : LawQ) (m : ℕ) (ι : Fin L.n → Fin m) (t : ℝ) (g : Fin m → ℝ) :
    ∑ v : Fin m, lawProfile L m ι t (some v) * g v =
      ∑ j : Fin L.n, L.widthAt j t * g (ι j) := by
  simp only [lawProfile_some, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (ι j)]
  · simp
  · intro v _ hv; simp [Ne.symm hv]
  · simp

theorem sum_lawProfile (hW : L.WellFormed) (m : ℕ) (ι : Fin L.n → Fin m) (t : ℝ) :
    ∑ v : Fin m, lawProfile L m ι t (some v) = 1 - t := by
  have := sum_some_lawProfile L m ι t (fun _ => 1)
  simpa [sum_widthAt hW t] using this

theorem lawProfile_mem_stdSimplex (hW : L.WellFormed) (m : ℕ) (ι : Fin L.n → Fin m) {t : ℝ}
    (h0 : (L.lo : ℝ) ≤ t) (h1 : t ≤ (L.hi : ℝ)) :
    lawProfile L m ι t ∈ stdSimplex ℝ (Option (Fin m)) := by
  refine ⟨lawProfile_nonneg hW m ι h0 h1, ?_⟩
  rw [Fintype.sum_option, sum_lawProfile hW]
  show t + (1 - t) = 1
  ring

theorem lawProfile_interp (L : LawQ) (m : ℕ) (ι : Fin L.n → Fin m) (a b lam : ℝ) :
    (fun u => (1 - lam) * lawProfile L m ι a u + lam * lawProfile L m ι b u) =
      lawProfile L m ι ((1 - lam) * a + lam * b) := by
  funext u
  cases u with
  | none => rfl
  | some v =>
    simp only [lawProfile_some]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · unfold LawQ.widthAt; rw [interp_affine]
    · ring

/-! ## 3. Predecessor masses and the tilted old cost at an extended order -/

theorem baseOrderOfExt_lt_iff {V : Type*} [Fintype V]
    (πExt : PermanentOrder (WithPhantom V)) (u v : V) :
    (ClmA3BernsteinCell.baseOrderOfExt πExt).rank u <
      (ClmA3BernsteinCell.baseOrderOfExt πExt).rank v ↔
      πExt.rank (.base u) < πExt.rank (.base v) := by
  let f : V → Fin (Fintype.card (WithPhantom V)) := fun w => πExt.rank (.base w)
  have hInj : Function.Injective f := fun _ _ hab => by
    have := πExt.rank.injective hab
    cases this
    rfl
  letI : LinearOrder V := LinearOrder.lift' f hInj
  exact (monoEquivOfFin V rfl).symm.lt_iff_lt

theorem sum_withPhantom_option {m : ℕ} (f : WithPhantom (Option (Fin m)) → ℝ) :
    ∑ A, f A = f (.base none) + ∑ v : Fin m, f (.base (some v)) + f .phantom := by
  rw [← (WithPhantom.equivOption (Option (Fin m))).symm.sum_comp f, Fintype.sum_option,
    Fintype.sum_option]
  simp only [WithPhantom.equivOption, Equiv.symm]
  simp only [Equiv.coe_fn_mk]
  ring

/-- Indicator (real) that `A` precedes the tested vertex `none` in `πExt`. -/
noncomputable def predInd {m : ℕ} (πExt : PermanentOrder (WithPhantom (Option (Fin m))))
    (A : WithPhantom (Option (Fin m))) : ℝ :=
  open Classical in if πExt.precedes A (.base none) then 1 else 0

/-- Predecessor mass of the tested vertex `none` at a base order extracted from `πExt`. -/
theorem alg1PredMass_base {m : ℕ} (d : Option (Fin m) → ℝ)
    (πExt : PermanentOrder (WithPhantom (Option (Fin m)))) :
    alg1PredMass d (ClmA3BernsteinCell.baseOrderOfExt πExt) none =
      ∑ v : Fin m, d (some v) * predInd πExt (.base (some v)) := by
  classical
  unfold alg1PredMass
  rw [Fintype.sum_option]
  simp only [baseOrderOfExt_lt_iff, lt_irrefl, if_false, zero_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold predInd PermanentOrder.precedes
  split_ifs <;> simp

theorem extRivalBit_eq {m : ℕ} (πExt : PermanentOrder (WithPhantom (Option (Fin m))))
    (A : WithPhantom (Option (Fin m))) (F : Fin 2 → ℝ) :
    F (ClmA3BernsteinCell.extRivalBit none πExt A) =
      F 0 + predInd πExt A * (F 1 - F 0) := by
  unfold ClmA3BernsteinCell.extRivalBit predInd
  split_ifs <;> ring

/-- The tilted old-rival distribution gives the tilted old cost (eq. (29)) at every order. -/
theorem sum_tiltedWeight {m : ℕ} (d : Option (Fin m) → ℝ) {t c : ℝ}
    (hd : ∑ v : Fin m, d (some v) = 1 - t)
    (B : WithPhantom (Option (Fin m))) (hB : B ∈ rivalsOf (none : Option (Fin m)))
    (πExt : PermanentOrder (WithPhantom (Option (Fin m)))) (F : Fin 2 → ℝ) :
    ∑ A ∈ rivalsOf (none : Option (Fin m)),
      ClmA1TiltedOldRival.tiltedWeight (rivalsOf none) (extendSelectionWithPhantom d) t c B A *
        F (ClmA3BernsteinCell.extRivalBit none πExt A) =
      (1 - c * t * (1 - t)) * F (ClmA3BernsteinCell.extRivalBit none πExt B) +
        c * t * alg1PredMass d (ClmA3BernsteinCell.baseOrderOfExt πExt) none * F 1 +
        c * t * (1 - t - alg1PredMass d (ClmA3BernsteinCell.baseOrderOfExt πExt) none) * F 0 := by
  classical
  have hsplit : ∀ A ∈ rivalsOf (none : Option (Fin m)),
      ClmA1TiltedOldRival.tiltedWeight (rivalsOf none) (extendSelectionWithPhantom d) t c B A *
        F (ClmA3BernsteinCell.extRivalBit none πExt A) =
      c * t * (extendSelectionWithPhantom d A * F (ClmA3BernsteinCell.extRivalBit none πExt A)) +
        (if A = B then (1 - c * t * (1 - t)) * F (ClmA3BernsteinCell.extRivalBit none πExt A)
          else 0) := by
    intro A hA
    unfold ClmA1TiltedOldRival.tiltedWeight
    rw [if_pos hA]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq' , if_pos hB]
  have hsum : ∑ A ∈ rivalsOf (none : Option (Fin m)),
      extendSelectionWithPhantom d A * F (ClmA3BernsteinCell.extRivalBit none πExt A) =
      (1 - t) * F 0 + alg1PredMass d (ClmA3BernsteinCell.baseOrderOfExt πExt) none * (F 1 - F 0) := by
    unfold rivalsOf
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), sum_withPhantom_option]
    simp only [extendSelectionWithPhantom, zero_mul, add_zero]
    rw [add_sub_cancel_left, alg1PredMass_base]
    simp only [extRivalBit_eq πExt _ F]
    rw [← hd, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsum]
  ring

/-! ## 4. The polynomial terms of Claim A.3.2 at an atom -/

/-- The predecessor set of an atom, as a finset of listed rivals. -/
noncomputable def atomSet {m n : ℕ} (ι : Fin n → Fin m)
    (πExt : PermanentOrder (WithPhantom (Option (Fin m)))) : Finset (Fin n) :=
  open Classical in
  Finset.univ.filter (fun j => πExt.precedes (.base (some (ι j))) (.base none))

theorem atomOf_fst {m n : ℕ} (ι : Fin n → Fin m) (B : WithPhantom (Option (Fin m)))
    (πExt : PermanentOrder (WithPhantom (Option (Fin m)))) :
    (atomOf ι B πExt).1 = atomSet ι πExt := rfl

theorem predMass_eq_pathAt (L : LawQ) {m : ℕ} (ι : Fin L.n → Fin m)
    (πExt : PermanentOrder (WithPhantom (Option (Fin m)))) (t : ℝ) :
    alg1PredMass (lawProfile L m ι t) (ClmA3BernsteinCell.baseOrderOfExt πExt) none =
      pathAt L (L.pathOf (atomSet ι πExt)).1 (L.pathOf (atomSet ι πExt)).2 t := by
  classical
  rw [alg1PredMass_base, sum_some_lawProfile L m ι t (fun v => predInd πExt (.base (some v)))]
  have h1 : ∑ j : Fin L.n, L.widthAt j t * predInd πExt (.base (some (ι j))) =
      ∑ j ∈ atomSet ι πExt, L.widthAt j t := by
    unfold atomSet predInd
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [h1]
  unfold LawQ.widthAt pathAt LawQ.pathOf
  rw [interp_sum]

/-- The old-rival distributions of the cell: tilted at the two cell endpoints. -/
noncomputable def wOldOf (L : LawQ) (m : ℕ) (ι : Fin L.n → Fin m) (C : CellQ)
    (B : WithPhantom (Option (Fin m))) (i : Fin 2) (A : WithPhantom (Option (Fin m))) : ℝ :=
  ClmA1TiltedOldRival.tiltedWeight (rivalsOf none)
    (extendSelectionWithPhantom (lawProfile L m ι (C.tEnd i : ℝ))) (C.tEnd i : ℝ) (L.tilt : ℝ) B A

/-- The exposure corners of the cell as reals. -/
noncomputable def qCornerR (C : CellQ) (i r : Fin 2) : ℝ := ((C.qCorner i r : ℚ) : ℝ)

theorem qCornerR_eq (C : CellQ) (i r : Fin 2) :
    qCornerR C i r = (C.edge r).eval (C.tEnd i : ℝ) := by
  unfold qCornerR CellQ.qCorner PhaseQ.evalQ PhaseQ.eval; push_cast; ring

theorem endpt_profile (L : LawQ) (m : ℕ) (ι : Fin L.n → Fin m) (C : CellQ) (i : Fin 2) :
    ClmA3BernsteinCell.endpt (lawProfile L m ι (C.a : ℝ)) (lawProfile L m ι (C.b : ℝ)) i =
      lawProfile L m ι (C.tEnd i : ℝ) := by
  unfold ClmA3BernsteinCell.endpt CellQ.tEnd; split_ifs <;> rfl

theorem endpt_tEnd (C : CellQ) (i : Fin 2) :
    ClmA3BernsteinCell.endpt (C.a : ℝ) (C.b : ℝ) i = (C.tEnd i : ℝ) := by
  unfold ClmA3BernsteinCell.endpt CellQ.tEnd; split_ifs <;> rfl

theorem endpt_price (L : LawQ) (C : CellQ) (r : Fin 2) :
    ClmA3BernsteinCell.endpt (L.price (C.a : ℝ)) (L.price (C.b : ℝ)) r =
      L.price (C.tEnd r : ℝ) := by
  unfold ClmA3BernsteinCell.endpt CellQ.tEnd; split_ifs <;> rfl

theorem polyTermY_eq (T : CostTable) (hW : L.WellFormed) {m : ℕ} (ι : Fin L.n → Fin m)
    (C : CellQ) (B : WithPhantom (Option (Fin m))) (hB : B ∈ rivalsOf (none : Option (Fin m)))
    (πExt : PermanentOrder (WithPhantom (Option (Fin m)))) (edge i j r : Fin 2) (v : ℝ) :
    ClmA3BernsteinCell.polyTermY T none (L.eta : ℝ) (lawProfile L m ι (C.a : ℝ))
      (lawProfile L m ι (C.b : ℝ)) (L.price (C.a : ℝ)) (L.price (C.b : ℝ)) (qCornerR C) B
      (wOldOf L m ι C B) edge πExt i j r v =
    yTerm T L C (C.edge edge) (L.pathOf (atomSet ι πExt)).1 (L.pathOf (atomSet ι πExt)).2
      (πExt.keyClass (.base none)) (ClmA3BernsteinCell.extRivalBit none πExt B) i j r v := by
  unfold ClmA3BernsteinCell.polyTermY ClmA3BernsteinCell.qPostCorner yTerm
  simp only [endpt_profile, endpt_price, qCornerR_eq]
  have hnone : ∀ t : ℝ, lawProfile L m ι t none = t := fun _ => rfl
  have hend : ClmA3BernsteinCell.endpt (lawProfile L m ι (C.a : ℝ) none)
      (lawProfile L m ι (C.b : ℝ) none) j = (C.tEnd j : ℝ) := by
    rw [hnone, hnone, endpt_tEnd]
  rw [hend]
  simp only [hnone, predMass_eq_pathAt]
  have hold := sum_tiltedWeight (lawProfile L m ι (C.tEnd i : ℝ)) (t := (C.tEnd i : ℝ))
    (c := (L.tilt : ℝ)) (sum_lawProfile hW m ι _) B hB πExt
    (fun e => T.eval (πExt.keyClass (.base none)) e ((C.edge edge).eval (C.tEnd j : ℝ)) v)
  rw [predMass_eq_pathAt] at hold
  unfold wOldOf
  rw [hold]
  unfold tiltedOld
  rfl

theorem polyY_eq (T : CostTable) (hW : L.WellFormed) {m : ℕ} (ι : Fin L.n → Fin m)
    (C : CellQ) (B : WithPhantom (Option (Fin m))) (hB : B ∈ rivalsOf (none : Option (Fin m)))
    (πExt : PermanentOrder (WithPhantom (Option (Fin m)))) (edge : Fin 2) (k : Fin 4) (v : ℝ) :
    ClmA3BernsteinCell.polyY T none (L.eta : ℝ) (lawProfile L m ι (C.a : ℝ))
      (lawProfile L m ι (C.b : ℝ)) (L.price (C.a : ℝ)) (L.price (C.b : ℝ)) (qCornerR C) B
      (wOldOf L m ι C B) k edge πExt v =
    yK T L C (C.edge edge) (L.pathOf (atomSet ι πExt)).1 (L.pathOf (atomSet ι πExt)).2
      (πExt.keyClass (.base none)) (ClmA3BernsteinCell.extRivalBit none πExt B) k v := by
  unfold ClmA3BernsteinCell.polyY yK tripleSum
  simp only [polyTermY_eq T hW ι C B hB πExt edge]

theorem polyA_eq (γ : ℝ) (T : CostTable) {m : ℕ} (ι : Fin L.n → Fin m) (C : CellQ)
    (edge : Fin 2) (k : Fin 4) (X : ℝ) :
    ClmA3BernsteinCell.polyA γ (L.fee : ℝ) T (none : Option (Fin m)) (lawProfile L m ι (C.a : ℝ))
      (lawProfile L m ι (C.b : ℝ)) (L.price (C.a : ℝ)) (L.price (C.b : ℝ)) (qCornerR C) k edge X =
    aK γ T L C (C.edge edge) k X := by
  unfold ClmA3BernsteinCell.polyA aK tripleSum
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun r _ => ?_
  split_ifs with h
  · unfold ClmA3BernsteinCell.polyTermA ClmA3BernsteinCell.qPostCorner aTerm
    simp only [endpt_price, qCornerR_eq]
    have hnone : ∀ t : ℝ, lawProfile L m ι t none = t := fun _ => rfl
    simp only [hnone, endpt_tEnd]
    ring
  · rfl

/-! ## 5. The score along real paths: concavity and the `-3` bound -/

/-- `yTerm` as a function of a real path `(x(lo), x(hi))`. -/
noncomputable def yR (T : CostTable) (L : LawQ) (C : CellQ) (φ : PhaseQ) (τ : Fin 4) (e : Fin 2)
    (i j r : Fin 2) (v : ℝ) (z : ℝ × ℝ) : ℝ :=
  yFun T (L.eta : ℝ) (L.tilt : ℝ) (1 - L.price (C.tEnd r : ℝ)) (C.tEnd i : ℝ)
    (φ.eval (C.tEnd j : ℝ)) (exposureUpdate (φ.eval (C.tEnd j : ℝ)) (C.tEnd j : ℝ) 1) τ e v
    (z.1 + ((C.tEnd i : ℝ) - (L.lo : ℝ)) / ((L.hi : ℝ) - (L.lo : ℝ)) * (z.2 - z.1))

/-- `yK` as a function of a real path. -/
noncomputable def yKR (T : CostTable) (L : LawQ) (C : CellQ) (φ : PhaseQ) (k : Fin 4)
    (c : Fin 4 × Fin 2) (z : ℝ × ℝ) (v : ℝ) : ℝ :=
  tripleSum k (fun i j r => yR T L C φ c.1 c.2 i j r v z)

theorem yK_eq_yKR (T : CostTable) (L : LawQ) (C : CellQ) (φ : PhaseQ) (x y : ℚ) (τ : Fin 4)
    (e : Fin 2) (k : Fin 4) (v : ℝ) :
    yK T L C φ x y τ e k v = yKR T L C φ k (τ, e) ((x : ℝ), (y : ℝ)) v := rfl

/-- Facts about a cell of a law that are used throughout. -/
structure CellIn (L : LawQ) (C : CellQ) : Prop where
  lo_le : L.lo ≤ C.a
  lt : C.a < C.b
  le_hi : C.b ≤ L.hi
  strip : StripOK C

theorem CellIn.tEnd_mem {C : CellQ} (h : CellIn L C) (i : Fin 2) :
    (L.lo : ℝ) ≤ (C.tEnd i : ℝ) ∧ (C.tEnd i : ℝ) ≤ (L.hi : ℝ) := by
  have h1 : L.lo ≤ C.tEnd i := by
    unfold CellQ.tEnd; split_ifs
    · exact h.lo_le
    · exact h.lo_le.trans h.lt.le
  have h2 : C.tEnd i ≤ L.hi := by
    unfold CellQ.tEnd; split_ifs
    · exact h.lt.le.trans h.le_hi
    · exact h.le_hi
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem edge_eval_mem {C : CellQ} (h : StripOK C) (r j : Fin 2) :
    (C.edge r).eval (C.tEnd j : ℝ) ∈ Set.Icc (0 : ℝ) maxExposure := by
  have hm : maxExposure = 7 / 2 := by norm_num [maxExposure, maxExposureQ, exposureKnotsQ]
  obtain ⟨h0, h1⟩ := h.2.2.1 j r
  rw [← qCornerR_eq, hm]
  unfold qCornerR
  constructor
  · exact_mod_cast h0
  · have : ((C.qCorner j r : ℚ) : ℝ) ≤ ((7 / 2 : ℚ) : ℝ) := by exact_mod_cast h1
    push_cast at this; linarith

theorem exposureUpdate_mem {q t : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) maxExposure) (ht : 0 ≤ t) :
    exposureUpdate q t 1 ∈ Set.Icc (0 : ℝ) maxExposure := by
  have hm : maxExposure = exposureCap := by
    norm_num [maxExposure, maxExposureQ, exposureKnotsQ, exposureCap]
  unfold exposureUpdate
  rw [hm]
  refine ⟨le_min ?_ (by have := hq.1; linarith), min_le_left _ _⟩
  unfold exposureCap; norm_num

theorem yR_conc_low (hT : paperCostTable.Valid) (hW : L.WellFormed) {C : CellQ}
    (hC : CellIn L C) (edge : Fin 2) (τ : Fin 4) (e i j r : Fin 2) {m : ℕ} (hm : m ≤ meshN) :
    let Dom : Set (ℝ × ℝ) :=
      {z | 0 ≤ z.1 ∧ z.1 ≤ 1 - (L.lo : ℝ) ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 - (L.hi : ℝ)}
    ConcaveOn ℝ Dom (yR paperCostTable L C (C.edge edge) τ e i j r (meshPoint m)) ∧
      ∀ z ∈ Dom, -1 ≤ yR paperCostTable L C (C.edge edge) τ e i j r (meshPoint m) z := by
  intro Dom
  obtain ⟨ht0, ht1⟩ := hC.tEnd_mem i
  obtain ⟨hr0, hr1⟩ := hC.tEnd_mem r
  obtain ⟨hj0, hj1⟩ := hC.tEnd_mem j
  have hlo := lo_nonneg_real hW
  have hhi := hi_le_real hW
  have hp := price_mem hW hr0 hr1
  have hq := edge_eval_mem hC.strip edge j
  have hq' := exposureUpdate_mem hq (hlo.trans hj0)
  have hη : (0 : ℝ) ≤ (L.eta : ℝ) := by
    rcases hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h | h | h | h <;> rw [h] <;> norm_num
  have hc0 : (0 : ℝ) ≤ (L.tilt : ℝ) := by exact_mod_cast hW.2.2.2.2.2.2.1
  have hc4 : (L.tilt : ℝ) ≤ 4 := by exact_mod_cast hW.2.2.2.2.2.2.2.1
  have hmap : ∀ z ∈ Dom, z.1 + ((C.tEnd i : ℝ) - (L.lo : ℝ)) / ((L.hi : ℝ) - (L.lo : ℝ)) *
      (z.2 - z.1) ∈ Set.Icc (0 : ℝ) (1 - (C.tEnd i : ℝ)) := by
    intro z hz
    obtain ⟨mu, hm0, hm1, hmu⟩ := interp_convex L (lo_lt_hi hW) ht0 ht1
    have hD : (0 : ℝ) < (L.hi : ℝ) - (L.lo : ℝ) := by
      have : (L.lo : ℝ) < (L.hi : ℝ) := by exact_mod_cast lo_lt_hi hW
      linarith
    have hmu_eq : ((C.tEnd i : ℝ) - (L.lo : ℝ)) / ((L.hi : ℝ) - (L.lo : ℝ)) = mu := by
      have := hmu (0, 1)
      unfold LawQ.interp at this
      push_cast at this
      linarith
    have ht : (C.tEnd i : ℝ) = (1 - mu) * (L.lo : ℝ) + mu * (L.hi : ℝ) := by
      rw [← hmu_eq]; field_simp; ring
    rw [hmu_eq]
    obtain ⟨a0, a1, b0, b1⟩ := hz
    have m1 := mul_le_mul_of_nonneg_left a1 (sub_nonneg.mpr hm1)
    have m2 := mul_le_mul_of_nonneg_left b1 hm0
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hm1) a0, mul_nonneg hm0 b0]
    · rw [ht]; nlinarith
  have hconc := yFun_concave hT hη (hlo.trans ht0) (by linarith) hc0 hc4
    (sub_nonneg.mpr hp.2) (by linarith [hp.1]) hq hq' τ e hm
  constructor
  · refine ⟨?_, ?_⟩
    · intro x hx y hy a b ha hb hab
      simp only [Dom, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hx hy ⊢
      obtain ⟨x0, x1, x2, x3⟩ := hx
      obtain ⟨y0, y1, y2, y3⟩ := hy
      refine ⟨by positivity, ?_, by positivity, ?_⟩
      · calc a * x.1 + b * y.1 ≤ a * (1 - L.lo) + b * (1 - L.lo) := by gcongr
          _ = 1 - L.lo := by rw [← add_mul, hab, one_mul]
      · calc a * x.2 + b * y.2 ≤ a * (1 - L.hi) + b * (1 - L.hi) := by gcongr
          _ = 1 - L.hi := by rw [← add_mul, hab, one_mul]
    · intro x hx y hy a b ha hb hab
      have hkey := hconc.2 (hmap x hx) (hmap y hy) ha hb hab
      unfold yR
      refine hkey.trans (le_of_eq ?_)
      congr 1
      simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
      ring
  · intro z hz
    unfold yR
    exact yFun_ge_neg_one hT hη (hlo.trans ht0) (by linarith) hc0 hc4
      (sub_nonneg.mpr hp.2) (by linarith [hp.1]) hq hq' τ e hm (hmap z hz)

theorem concaveOn_finset_sum {κ : Type*} (s : Finset κ) {D : Set (ℝ × ℝ)} (hD : Convex ℝ D)
    {f : κ → ℝ × ℝ → ℝ} (h : ∀ i ∈ s, ConcaveOn ℝ D (f i)) :
    ConcaveOn ℝ D (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using concaveOn_const (0 : ℝ) hD
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact h1.add h2

theorem tripleSum_le {k : Fin 4} {f g : Fin 2 → Fin 2 → Fin 2 → ℝ} (h : ∀ i j r, f i j r ≤ g i j r) :
    tripleSum k f ≤ tripleSum k g := by
  unfold tripleSum
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ => ?_
  split_ifs
  · exact h i j r
  · exact le_rfl

theorem tripleSum_const_neg_one (k : Fin 4) : -3 ≤ tripleSum k (fun _ _ _ => -1) := by
  unfold tripleSum
  fin_cases k <;> simp [Fin.sum_univ_two] <;> norm_num

theorem yKR_conc_low (hT : paperCostTable.Valid) (hW : L.WellFormed) {C : CellQ}
    (hC : CellIn L C) (edge : Fin 2) (k : Fin 4) (c : Fin 4 × Fin 2) (m : Fin 21) :
    let Dom : Set (ℝ × ℝ) :=
      {z | 0 ≤ z.1 ∧ z.1 ≤ 1 - (L.lo : ℝ) ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 - (L.hi : ℝ)}
    ConcaveOn ℝ Dom (fun z => yKR paperCostTable L C (C.edge edge) k c z (meshPoint m.val)) ∧
      ∀ z ∈ Dom, -3 ≤ yKR paperCostTable L C (C.edge edge) k c z (meshPoint m.val) := by
  intro Dom
  have hm : m.val ≤ meshN := Nat.le_of_lt_succ m.isLt
  have hterm := fun i j r => yR_conc_low hT hW hC edge c.1 c.2 i j r hm
  constructor
  · have hD := (hterm 0 0 0).1.1
    unfold yKR tripleSum
    refine concaveOn_finset_sum _ hD fun i _ => concaveOn_finset_sum _ hD fun j _ =>
      concaveOn_finset_sum _ hD fun r _ => ?_
    split_ifs
    · exact (hterm i j r).1
    · exact concaveOn_const 0 hD
  · intro z hz
    refine (tripleSum_const_neg_one k).trans (tripleSum_le fun i j r => ?_)
    exact (hterm i j r).2 z hz

/-! ## 6. Mesh laws as mesh vectors -/

theorem meshPoint_injective : Function.Injective meshPoint := by
  intro a b hab
  unfold meshPoint at hab
  have hN : (meshN : ℝ) ≠ 0 := by norm_num [meshN]
  have h := (div_left_inj' hN).mp hab
  exact_mod_cast h

theorem meshLaw_integral_eq {μ : Measure ℝ} (hμ : IsMeshLaw μ) (h : ℝ → ℝ) :
    ∫ v, h v ∂μ = ∑ k : Fin 21, μ.real {meshPoint k.val} * h (meshPoint k.val) := by
  haveI : IsProbabilityMeasure μ := hμ.1
  have hae : h =ᵐ[μ] fun v =>
      ∑ idx : Fin 21,
        Set.indicator {meshPoint idx.val} (fun _ => h (meshPoint idx.val)) v := by
    filter_upwards [hμ.2] with v hv
    rcases hv with ⟨k, hk, rfl⟩
    symm
    rw [Finset.sum_eq_single (⟨k, Nat.lt_succ_of_le hk⟩ : Fin 21)]
    · simp
    · intro idx _ hne
      have hne' : meshPoint k ≠ meshPoint idx.val := fun heq =>
        hne (Fin.ext (meshPoint_injective heq).symm)
      simp [Set.indicator_of_notMem, hne']
    · simp
  rw [integral_congr_ae hae, integral_finset_sum]
  · refine Finset.sum_congr rfl fun idx _ => ?_
    rw [integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul]
  · intro idx _
    exact (integrable_const _).indicator (measurableSet_singleton _)

theorem meshLaw_weights_sum {μ : Measure ℝ} (hμ : IsMeshLaw μ) :
    ∑ k : Fin 21, μ.real {meshPoint k.val} = 1 := by
  haveI : IsProbabilityMeasure μ := hμ.1
  have h := meshLaw_integral_eq hμ (fun _ => (1 : ℝ))
  simpa using h.symm

theorem meshLaw_vec {μ : Measure ℝ} (hμ : IsMeshLaw μ) {X u : ℝ}
    (hm : (∫ v, v ∂μ) ∈ Set.Icc X u) :
    IsMeshVec X u (fun k => μ.real {meshPoint k.val}) := by
  refine ⟨fun k => measureReal_nonneg, meshLaw_weights_sum hμ, ?_, ?_⟩
  · rw [← meshLaw_integral_eq hμ (fun v => v)]; exact hm.1
  · rw [← meshLaw_integral_eq hμ (fun v => v)]; exact hm.2

/-! ## 7. The zero coefficient at `a = 0` -/

theorem yTerm_zero_left (hW : L.WellFormed) {C : CellQ} (hC : CellIn L C) (ha : C.a = 0)
    (edge : Fin 2) {x y : ℚ} (hx : 0 ≤ pathAt L x y 0) (τ : Fin 4) (e : Fin 2) (v : ℝ) :
    yTerm paperCostTable L C (C.edge edge) x y τ e 0 0 0 v = 0 := by
  have ht : (C.tEnd 0 : ℝ) = 0 := by simp [CellQ.tEnd, ha]
  have hlo : L.lo = 0 := le_antisymm (by have := hC.lo_le; rw [ha] at this; exact this) hW.1
  have hp0 : L.p0 = 0 := hW.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlo
  have hprice : L.price (C.tEnd 0 : ℝ) = 0 := by
    rw [ht]
    unfold LawQ.price LawQ.interp
    rw [hlo, hp0]; simp
  have hq := edge_eval_mem hC.strip edge 0
  rw [ht] at hq
  have hcap : maxExposure = exposureCap := by
    norm_num [maxExposure, maxExposureQ, exposureKnotsQ, exposureCap]
  have hq' : exposureUpdate ((C.edge edge).eval 0) 0 1 = (C.edge edge).eval 0 := by
    unfold exposureUpdate; rw [mul_zero, add_zero, min_eq_right]; rw [← hcap]; exact hq.2
  unfold yTerm
  simp only [ht, hq']
  set x0 := pathAt L x y 0
  have hZ : ∀ r : ℝ, smoothedControl 0 x0 (L.eta : ℝ) r = 0 := by
    intro r
    unfold smoothedControl meshInterp
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k ≤ meshN := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hv : (0 : ℝ) ≤ 1 - (1 - meshPoint k) := by
      unfold meshPoint
      have : (0 : ℝ) ≤ (k : ℝ) / (meshN : ℝ) := by positivity
      linarith
    have hbp : smoothedControlBreakpoint 0 x0 (L.eta : ℝ) (1 - meshPoint k) = 0 := by
      unfold smoothedControlBreakpoint
      have h1 : 0 ≤ x0 * (1 - (1 - meshPoint k)) := mul_nonneg hx hv
      split_ifs with h
      · rw [zero_mul, zero_mul, zero_add, min_eq_left h1]
      · have h2 : 0 ≤ x0 * (1 - meshPoint k) / (L.eta : ℝ) := by
          have hη : (0 : ℝ) ≤ (L.eta : ℝ) := by
            rcases hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h | h | h | h <;> rw [h] <;> norm_num
          have hk1 : (0 : ℝ) ≤ 1 - meshPoint k := by
            unfold meshPoint
            have : (k : ℝ) / (meshN : ℝ) ≤ 1 := by
              rw [div_le_one (by norm_num [meshN])]; exact_mod_cast hk'
            linarith
          positivity
        rw [zero_mul, zero_mul, zero_add, min_eq_left (le_min h1 h2)]
    show smoothedControlBreakpoint 0 x0 (L.eta : ℝ) (1 - meshPoint k) * _ = 0
    rw [hbp, zero_mul]
  have hprice0 : L.price (0 : ℝ) = 0 := by have h := hprice; rwa [ht] at h
  rw [hZ]
  unfold tiltedOld posteriorOp branchCoverage1 branchCoverage0
  simp only [hZ, mul_zero, zero_mul, sub_zero, add_zero, sub_self, zero_add, one_mul]
  rw [hprice0]
  have key : ∀ G : ℝ → ℝ,
      x0 * G (1 - x0 * (1 - v) / x0) + (1 - x0) * G (1 - (1 - x0) * (1 - v) / (1 - x0)) = G v := by
    intro G
    by_cases h0 : x0 = 0
    · rw [h0]; simp
    · by_cases h1 : 1 - x0 = 0
      · rw [h1, mul_div_cancel_left₀ _ h0]
        have : x0 = 1 := by linarith
        rw [this]; simp
      · rw [mul_div_cancel_left₀ _ h0, mul_div_cancel_left₀ _ h1]
        ring_nf
  rw [key (paperCostTable.eval τ e ((C.edge edge).eval 0))]
  ring

/-! ## 8. The exact order-weighted score dominates the face duals -/

theorem pathOf_mem (hW : L.WellFormed) (S : Finset (Fin L.n)) :
    0 ≤ (L.pathOf S).1 ∧ (L.pathOf S).1 ≤ 1 - L.lo ∧ 0 ≤ (L.pathOf S).2 ∧
      (L.pathOf S).2 ≤ 1 - L.hi := by
  have hw := hW.2.2.2.1
  have e1 : ∑ j : Fin L.n, (L.widths.get j).1 = 1 - L.lo := by
    rw [← hW.2.2.2.2.1]; exact sum_get L.widths Prod.fst
  have e2 : ∑ j : Fin L.n, (L.widths.get j).2 = 1 - L.hi := by
    rw [← hW.2.2.2.2.2.1]; exact sum_get L.widths Prod.snd
  have n1 : ∀ j : Fin L.n, 0 ≤ (L.widths.get j).1 := fun j => (hw _ (List.get_mem _ _)).1
  have n2 : ∀ j : Fin L.n, 0 ≤ (L.widths.get j).2 := fun j => (hw _ (List.get_mem _ _)).2
  unfold LawQ.pathOf
  refine ⟨Finset.sum_nonneg fun j _ => n1 j, ?_, Finset.sum_nonneg fun j _ => n2 j, ?_⟩
  · rw [← e1]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ => n1 j
  · rw [← e2]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ => n2 j

theorem key_lower (hT : paperCostTable.Valid) (hW : L.WellFormed) {C : CellQ} (hC : CellIn L C)
    {m : ℕ} (ι : Fin L.n → Fin m) (hι : Function.Injective ι)
    (B : WithPhantom (Option (Fin m))) (hB : B ∈ rivalsOf (none : Option (Fin m)))
    (β : Option (Fin L.n)) (hβ : ∀ j, β = some j ↔ B = .base (some (ι j)))
    {γ : ℝ} {arcs : List ArcQ} {classOf : Fin L.n → ℕ} {outCls : ℕ} {missing : List ℚ}
    (hA : ArcsValid L arcs classOf outCls missing) (edge : Fin 2) (k : Fin 4) {F : FaceQ}
    (hF : FaceValid γ paperCostTable L arcs missing (rivalClass classOf outCls β) C
      (C.edge edge) F)
    {X u : ℝ} (hX : 0 ≤ X) (hXu : X ≤ u) (hu : u ≤ 1)
    (ν : PermanentOrder (WithPhantom (Option (Fin m))) → Measure ℝ)
    (hν : ∀ πExt, IsMeshLaw (ν πExt) ∧ (∫ v, v ∂(ν πExt)) ∈ Set.Icc X u) :
    dualValR (F.dual k) X u ≤
      (∑ πExt : PermanentOrder (WithPhantom (Option (Fin m))),
        ClmA3BernsteinCell.extOrderProb πExt *
          ∫ v : ℝ, ClmA3BernsteinCell.polyY paperCostTable none (L.eta : ℝ)
            (lawProfile L m ι (C.a : ℝ)) (lawProfile L m ι (C.b : ℝ)) (L.price (C.a : ℝ))
            (L.price (C.b : ℝ)) (qCornerR C) B (wOldOf L m ι C B) k edge πExt v ∂(ν πExt)) +
        ClmA3BernsteinCell.polyA γ (L.fee : ℝ) paperCostTable (none : Option (Fin m))
          (lawProfile L m ι (C.a : ℝ)) (lawProfile L m ι (C.b : ℝ)) (L.price (C.a : ℝ))
          (L.price (C.b : ℝ)) (qCornerR C) k edge X := by
  classical
  simp only [polyY_eq paperCostTable hW ι C B hB, polyA_eq]
  obtain ⟨_, hbc, hzero, hdual⟩ := hF
  have hP0 : ∀ πExt : PermanentOrder (WithPhantom (Option (Fin m))),
      0 ≤ ClmA3BernsteinCell.extOrderProb πExt := fun _ => measureReal_nonneg
  by_cases h0 : C.a = 0 ∧ k = 0
  · obtain ⟨ha, rfl⟩ := h0
    have hd := hzero ha
    rw [hd]
    have hY : ∀ (πExt : PermanentOrder (WithPhantom (Option (Fin m)))) (v : ℝ),
        yK paperCostTable L C (C.edge edge) (L.pathOf (atomSet ι πExt)).1
          (L.pathOf (atomSet ι πExt)).2 (πExt.keyClass (.base none))
          (ClmA3BernsteinCell.extRivalBit none πExt B) 0 v = 0 := by
      intro πExt v
      have hpm := pathOf_mem hW (atomSet ι πExt)
      have hx := (pathAt_mem hW hpm.1 hpm.2.1 hpm.2.2.1 hpm.2.2.2
        (t := 0) (by have := (hC.tEnd_mem 0).1; simpa [CellQ.tEnd, ha] using this)
        (by have := (hC.tEnd_mem 0).2; simpa [CellQ.tEnd, ha] using this)).1
      unfold yK tripleSum
      simp [Fin.sum_univ_two, yTerm_zero_left hW hC ha edge hx]
    have hAz : aK γ paperCostTable L C (C.edge edge) 0 X = 0 := by
      have ht : (C.tEnd 0 : ℝ) = 0 := by simp [CellQ.tEnd, ha]
      have hlo : L.lo = 0 :=
        le_antisymm (by have := hC.lo_le; rw [ha] at this; exact this) hW.1
      have hp0 : L.p0 = 0 := hW.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlo
      have hprice : L.price (0 : ℝ) = 0 := by
        unfold LawQ.price LawQ.interp; rw [hlo, hp0]; simp
      have hq := edge_eval_mem hC.strip edge 0
      rw [ht] at hq
      have hcap : maxExposure = exposureCap := by
        norm_num [maxExposure, maxExposureQ, exposureKnotsQ, exposureCap]
      have hq' : exposureUpdate ((C.edge edge).eval 0) 0 1 = (C.edge edge).eval 0 := by
        unfold exposureUpdate; rw [mul_zero, add_zero, min_eq_right]; rw [← hcap]; exact hq.2
      unfold aK tripleSum aTerm
      simp [Fin.sum_univ_two, ht, hprice, hq']
    simp only [hY, hAz]
    simp [dualValR]
  -- main case: transport of atoms to arcs
  have hface := hdual k h0 X u hX hXu hu
  obtain ⟨hpath, hw0, hmiss, ρ, hρ0, hρcls, hρM, hρx, hρy, hρw⟩ := hA β
  set c := rivalClass classOf outCls β with hc
  let Atom := Finset (Fin L.n) × Fin 4 × Fin 2
  let Dom : Set (ℝ × ℝ) :=
    {z | 0 ≤ z.1 ∧ z.1 ≤ 1 - (L.lo : ℝ) ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 - (L.hi : ℝ)}
  let M : Atom → ℝ := fun a => trueMass L.n β a.1 a.2.1 a.2.2
  let fib : Atom → Finset (PermanentOrder (WithPhantom (Option (Fin m)))) := fun a =>
    Finset.univ.filter (fun πExt => atomOf ι B πExt = a)
  have hMfib : ∀ a : Atom, M a = ∑ πExt ∈ fib a, ClmA3BernsteinCell.extOrderProb πExt :=
    fun a => (sum_extOrderProb_atom ι hι B hB β hβ a.1 a.2.1 a.2.2).symm
  have hsumfib : ∀ g : PermanentOrder (WithPhantom (Option (Fin m))) → ℝ,
      ∑ πExt, g πExt = ∑ a : Atom, ∑ πExt ∈ fib a, g πExt :=
    fun g => (Finset.sum_fiberwise Finset.univ (fun πExt => atomOf ι B πExt) g).symm
  let W : Atom → Fin 21 → ℝ := fun a j =>
    ∑ πExt ∈ fib a, ClmA3BernsteinCell.extOrderProb πExt * (ν πExt).real {meshPoint j.val}
  let P : Atom → ℝ × ℝ := fun a => (((L.pathOf a.1).1 : ℝ), ((L.pathOf a.1).2 : ℝ))
  let Q : Fin arcs.length → ℝ × ℝ := fun g => (((arcs.get g).x : ℝ), ((arcs.get g).y : ℝ))
  let Fs : Fin 4 × Fin 2 → ℝ × ℝ → Fin 21 → ℝ := fun c' z j =>
    yKR paperCostTable L C (C.edge edge) k c' z (meshPoint j.val)
  have hcast : ∀ x : ℚ, (0 : ℝ) ≤ (x : ℝ) ↔ 0 ≤ x := fun x => by exact_mod_cast Iff.rfl
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, IsMeshVec X u p₀ := by
    obtain ⟨πExt₀⟩ := (inferInstance : Nonempty (PermanentOrder (WithPhantom (Option (Fin m)))))
    exact ⟨_, meshLaw_vec (hν πExt₀).1 (hν πExt₀).2⟩
  obtain ⟨p, hp, hpineq⟩ := transport_lower hX hXu hu p₀ hp₀ M
    (fun a => by rw [hMfib a]; exact Finset.sum_nonneg fun πExt _ => hP0 πExt)
    (by
      rw [← sum_extOrderProb m, hsumfib]
      exact Finset.sum_congr rfl fun a _ => hMfib a)
    W (fun a j => Finset.sum_nonneg fun πExt _ => mul_nonneg (hP0 πExt) measureReal_nonneg)
    (fun a => by
      rw [hMfib a]
      simp only [W]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun πExt _ => ?_
      rw [← Finset.mul_sum, meshLaw_weights_sum (hν πExt).1, mul_one])
    (fun a => by
      have hmean : ∑ j : Fin 21, W a j * meshPoint j.val =
          ∑ πExt ∈ fib a, ClmA3BernsteinCell.extOrderProb πExt * ∫ v, v ∂(ν πExt) := by
        simp only [W, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun πExt _ => ?_
        rw [meshLaw_integral_eq (hν πExt).1 (fun v => v), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmean, hMfib a, Finset.mul_sum, Finset.mul_sum]
      constructor
      · refine Finset.sum_le_sum fun πExt _ => ?_
        rw [mul_comm X]
        exact mul_le_mul_of_nonneg_left (hν πExt).2.1 (hP0 πExt)
      · refine Finset.sum_le_sum fun πExt _ => ?_
        rw [mul_comm u]
        exact mul_le_mul_of_nonneg_left (hν πExt).2.2 (hP0 πExt))
    P (fun a => a.2) Q (fun g => ((arcs.get g).cls, (arcs.get g).bit))
    (fun g => (((arcs.get g).wt.getD c 0 : ℚ) : ℝ))
    (fun g => by
      show (0 : ℝ) ≤ (((arcs.get g).wt.getD c 0 : ℚ) : ℝ)
      exact_mod_cast hw0 g)
    (((missing.getD c 0 : ℚ) : ℝ))
    (by
      show (1 : ℝ) - ∑ g, (((arcs.get g).wt.getD c 0 : ℚ) : ℝ) ≤ ((missing.getD c 0 : ℚ) : ℝ)
      exact_mod_cast hmiss)
    Dom (yKR_conc_low hT hW hC edge k (0, 0) 0).1.1 Fs
    (fun c' j => (yKR_conc_low hT hW hC edge k c' j).1)
    (fun c' z j hz => (yKR_conc_low hT hW hC edge k c' j).2 z hz)
    (fun a => by
      have hpm := pathOf_mem hW a.1
      show (0 : ℝ) ≤ ((L.pathOf a.1).1 : ℝ) ∧ ((L.pathOf a.1).1 : ℝ) ≤ 1 - (L.lo : ℝ) ∧
        (0 : ℝ) ≤ ((L.pathOf a.1).2 : ℝ) ∧ ((L.pathOf a.1).2 : ℝ) ≤ 1 - (L.hi : ℝ)
      exact_mod_cast hpm)
    (fun g => by
      have hpg := hpath g
      show (0 : ℝ) ≤ ((arcs.get g).x : ℝ) ∧ ((arcs.get g).x : ℝ) ≤ 1 - (L.lo : ℝ) ∧
        (0 : ℝ) ≤ ((arcs.get g).y : ℝ) ∧ ((arcs.get g).y : ℝ) ≤ 1 - (L.hi : ℝ)
      exact_mod_cast hpg)
    (fun a g => ρ a.1 a.2.1 a.2.2 g)
    (fun a g => hρ0 _ _ _ g)
    (fun a g h => by
      obtain ⟨h1, h2⟩ := hρcls _ _ _ g h
      exact Prod.ext h1 h2)
    (fun a => hρM a.1 a.2.1 a.2.2)
    (fun a => by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, P, Q]
        exact hρx a.1 a.2.1 a.2.2
      · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, P, Q]
        exact hρy a.1 a.2.1 a.2.2)
    (fun g => by
      refine (hρw g).trans (le_of_eq ?_)
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Fintype.sum_prod_type])
  have hfaceineq := hface p hp
  -- the arc side of FaceValid is the transport lower bound
  have hR : ∑ a : Atom, ∑ j : Fin 21, W a j * Fs a.2 (P a) j =
      ∑ πExt, ClmA3BernsteinCell.extOrderProb πExt *
        ∫ v, yK paperCostTable L C (C.edge edge) (L.pathOf (atomSet ι πExt)).1
          (L.pathOf (atomSet ι πExt)).2 (πExt.keyClass (.base none))
          (ClmA3BernsteinCell.extRivalBit none πExt B) k v ∂(ν πExt) := by
    rw [hsumfib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [W, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun πExt hmem => ?_
    have hat : atomOf ι B πExt = a := (Finset.mem_filter.mp hmem).2
    rw [meshLaw_integral_eq (hν πExt).1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    subst hat
    show ClmA3BernsteinCell.extOrderProb πExt * (ν πExt).real {meshPoint j.val} *
        yKR paperCostTable L C (C.edge edge) k
          (πExt.keyClass (.base none), ClmA3BernsteinCell.extRivalBit none πExt B)
          (((L.pathOf (atomSet ι πExt)).1 : ℝ), ((L.pathOf (atomSet ι πExt)).2 : ℝ))
          (meshPoint j.val) = _
    rw [yK_eq_yKR]
    ring
  rw [← hR]
  refine hfaceineq.trans ?_
  have hle : (∑ g : Fin arcs.length, (((arcs.get g).wt.getD c 0 : ℚ) : ℝ) *
      ∑ m_1 : Fin 21, p g m_1 * yK paperCostTable L C (C.edge edge) (arcs.get g).x (arcs.get g).y
        (arcs.get g).cls (arcs.get g).bit k (meshPoint m_1.val)) -
      3 * ((missing.getD c 0 : ℚ) : ℝ) ≤
      ∑ a : Atom, ∑ j : Fin 21, W a j * Fs a.2 (P a) j := hpineq
  linarith

/-! ## 9. Assembly through Claim A.3.2 -/

theorem a3_bernstein_cell : S_clm_a3_bernstein_cell.{0} :=
  P_clm_a3_bernstein_cell.{0,0,0,0,0}
    (P_lem_5_1.{0} P_clm_4_1.{0} (P_lem_4_2.{0} P_clm_4_1.{0})) P_clm_a2_exposure_strips
    (P_clm_a2_lower_poly.{0,0,0,0,0,0,0,0,0,0,0,0,0} (P_lem_4_2.{0} P_clm_4_1.{0})
      (P_lem_7_1.{0,0} P_clm_t1.{0} P_cit_t2 (P_lem_4_2.{0} P_clm_4_1.{0}))
      P_clm_a1_tilted_old_rival.{0,0,0,0,0,0,0,0} P_clm_a2_exposure_strips)
    P_clm_a3_envelope_split

theorem wOldOf_dist (hW : L.WellFormed) {C : CellQ} (hC : CellIn L C) {m : ℕ}
    (ι : Fin L.n → Fin m) (B : WithPhantom (Option (Fin m)))
    (hB : B ∈ rivalsOf (none : Option (Fin m))) (i : Fin 2) :
    (∀ A ∈ rivalsOf (none : Option (Fin m)), 0 ≤ wOldOf L m ι C B i A) ∧
      ∑ A ∈ rivalsOf (none : Option (Fin m)), wOldOf L m ι C B i A = 1 := by
  classical
  obtain ⟨ht0, ht1⟩ := hC.tEnd_mem i
  have hlo := lo_nonneg_real hW
  have hhi := hi_le_real hW
  set t : ℝ := (C.tEnd i : ℝ)
  have hc0 : (0 : ℝ) ≤ (L.tilt : ℝ) := by exact_mod_cast hW.2.2.2.2.2.2.1
  have hc4 : (L.tilt : ℝ) ≤ 4 := by exact_mod_cast hW.2.2.2.2.2.2.2.1
  have hct : (L.tilt : ℝ) * t * (1 - t) ≤ 1 := by
    have h1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * t - 1)]
    have h2 : 0 ≤ t * (1 - t) := mul_nonneg (hlo.trans ht0) (by linarith)
    calc (L.tilt : ℝ) * t * (1 - t) = (L.tilt : ℝ) * (t * (1 - t)) := by ring
      _ ≤ 4 * (1 / 4) := by
        exact mul_le_mul hc4 h1 h2 (by norm_num)
      _ = 1 := by norm_num
  constructor
  · intro A hA
    unfold wOldOf ClmA1TiltedOldRival.tiltedWeight
    rw [if_pos hA]
    have hd : 0 ≤ extendSelectionWithPhantom (lawProfile L m ι t) A := by
      cases A with
      | base u => exact lawProfile_nonneg hW m ι ht0 ht1 u
      | phantom => exact le_rfl
    refine add_nonneg (mul_nonneg (mul_nonneg hc0 (hlo.trans ht0)) hd) ?_
    split_ifs
    · linarith
    · exact le_rfl
  · obtain ⟨πExt⟩ := (inferInstance : Nonempty (PermanentOrder (WithPhantom (Option (Fin m)))))
    have h := sum_tiltedWeight (lawProfile L m ι t) (t := t) (c := (L.tilt : ℝ))
      (sum_lawProfile hW m ι t) B hB πExt (fun _ => 1)
    simp only [mul_one] at h
    unfold wOldOf
    rw [h]; ring

theorem coreConclusion_of_lawCert {γ : ℝ} (hW : L.WellFormed)
    (hcert : LawCert γ paperCostTable L) : CoreConclusion γ L := by
  classical
  have hT : paperCostTable.Valid := P_clm_v1
  have hmaxE : maxExposure = 7 / 2 := by norm_num [maxExposure, maxExposureQ, exposureKnotsQ]
  have hcapE : exposureCap = 7 / 2 := rfl
  intro t ht0 ht1 htpos m ι hι q hq X hX ν hν B hB
  obtain ⟨arcs, classOf, outCls, missing, hA, hcover⟩ := hcert
  obtain ⟨C, hla, hbh, hstrip, hat, htb, hql, hqh, hfaces⟩ :=
    hcover t ht0 ht1 q hq.1 (by rw [← hcapE]; exact hq.2)
  have hC : CellIn L C := ⟨hla, hstrip.1, hbh, hstrip⟩
  -- the new-rival class
  obtain ⟨β, hβ⟩ : ∃ β : Option (Fin L.n), ∀ j, β = some j ↔ B = .base (some (ι j)) := by
    by_cases h : ∃ j, B = .base (some (ι j))
    · obtain ⟨j0, hj0⟩ := h
      refine ⟨some j0, fun j => ⟨fun h => ?_, fun h => ?_⟩⟩
      · rw [← Option.some.inj h]; exact hj0
      · rw [hj0] at h
        have : ι j0 = ι j := by simpa using h
        rw [hι this]
    · refine ⟨none, fun j => ⟨fun h' => (by simp at h'), fun h' => (h ⟨j, h'⟩).elim⟩⟩
  obtain ⟨F0, F1, hF0, hF1, hpass⟩ := hfaces β
  let face : Fin 2 → FaceQ := fun r => if r = 0 then F0 else F1
  have hface : ∀ r, FaceValid γ paperCostTable L arcs missing (rivalClass classOf outCls β) C
      (C.edge r) (face r) := by
    intro r
    fin_cases r
    · exact hF0
    · exact hF1
  -- geometry of the cell
  have haR : (C.a : ℝ) < (C.b : ℝ) := by exact_mod_cast hstrip.1
  obtain ⟨ha0, ha1⟩ := hC.tEnd_mem 0
  obtain ⟨hb0, hb1⟩ := hC.tEnd_mem 1
  have hta : (C.tEnd 0 : ℝ) = (C.a : ℝ) := rfl
  have htb' : (C.tEnd 1 : ℝ) = (C.b : ℝ) := rfl
  rw [hta] at ha0 ha1
  rw [htb'] at hb0 hb1
  set lam : ℝ := (t - C.a) / (C.b - C.a)
  have hlam : lam ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hteq : (1 - lam) * (C.a : ℝ) + lam * (C.b : ℝ) = t := by
    have : (C.b : ℝ) - (C.a : ℝ) ≠ 0 := by linarith
    simp only [lam]; field_simp; ring
  have heval : ∀ (φ : PhaseQ), φ.eval t = (1 - lam) * φ.eval (C.a : ℝ) + lam * φ.eval (C.b : ℝ) := by
    intro φ
    rw [← hteq]; unfold PhaseQ.eval; ring
  obtain ⟨xi, hxi, hxieq⟩ : ∃ xi ∈ Set.Icc (0 : ℝ) 1,
      (1 - xi) * C.lo.eval t + xi * C.hi.eval t = q := by
    rcases eq_or_lt_of_le (hql.trans hqh) with heq | hlt
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [sub_zero, one_mul, zero_mul, add_zero]; linarith⟩
    · refine ⟨(q - C.lo.eval t) / (C.hi.eval t - C.lo.eval t),
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      have : C.hi.eval t - C.lo.eval t ≠ 0 := by linarith
      field_simp; ring
  have hqcell : ClmA3BernsteinCell.cellInterp (qCornerR C) lam xi = q := by
    unfold ClmA3BernsteinCell.cellInterp ClmA3BernsteinCell.psi
    simp only [Fin.sum_univ_two, qCornerR_eq, CellQ.edge, CellQ.tEnd]
    simp only [Fin.isValue, if_true, one_ne_zero, if_false, Fin.val_zero, Fin.val_one, pow_zero,
      pow_one, Nat.sub_zero, Nat.sub_self]
    rw [← hxieq, heval C.lo, heval C.hi]; ring
  -- apply Claim A.3.2
  have hη : (0 : ℝ) ≤ (L.eta : ℝ) := by
    rcases hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h | h | h | h <;> rw [h] <;> norm_num
  have hnone : ∀ s : ℝ, lawProfile L m ι s none = s := fun _ => rfl
  have hA3 := a3_bernstein_cell (V := Option (Fin m)) none paperCostTable γ (L.fee : ℝ)
    (L.eta : ℝ) (lawProfile L m ι (C.a : ℝ)) (lawProfile L m ι (C.b : ℝ)) (L.price (C.a : ℝ))
    (L.price (C.b : ℝ)) (qCornerR C) B (wOldOf L m ι C B) hT hη
    (lawProfile_mem_stdSimplex hW m ι ha0 ha1) (lawProfile_mem_stdSimplex hW m ι hb0 hb1)
    (price_mem hW ha0 ha1) (price_mem hW hb0 hb1)
    (by
      obtain ⟨m₀, hm₀⟩ := hstrip.2.2.2.1
      refine ⟨m₀, fun i r => ?_⟩
      unfold qCornerR exposureKnot
      exact ⟨by exact_mod_cast (hm₀ i r).1, by exact_mod_cast (hm₀ i r).2⟩)
    (by
      obtain ⟨m₁, hm₁⟩ := hstrip.2.2.2.2.1
      refine ⟨m₁, fun i r => ?_⟩
      unfold ClmA3BernsteinCell.qPostCorner exposureUpdate qCornerR exposureKnot
      rw [hnone, hnone, endpt_tEnd, hcapE, one_mul]
      have h := hm₁ i r
      refine ⟨?_, ?_⟩
      · have h' : ((exposureKnotsQ m₁.castSucc : ℚ) : ℝ) ≤
            ((min (7 / 2) (C.qCorner i r + C.tEnd i) : ℚ) : ℝ) := by exact_mod_cast h.1
        push_cast at h'; exact h'
      · have h' : ((min (7 / 2) (C.qCorner i r + C.tEnd i) : ℚ) : ℝ) ≤
            ((exposureKnotsQ m₁.succ : ℚ) : ℝ) := by exact_mod_cast h.2
        push_cast at h'; exact h')
    (by
      rw [hmaxE]
      simp only [hnone, endpt_tEnd]
      rcases hstrip.2.2.2.2.2 with h | h
      · left; intro i r
        have h' : ((C.qCorner i r + C.tEnd i : ℚ) : ℝ) ≤ ((7 / 2 : ℚ) : ℝ) := by
          exact_mod_cast h i r
        push_cast at h'; unfold qCornerR; linarith
      · right; intro i r
        have h' : ((7 / 2 : ℚ) : ℝ) ≤ ((C.qCorner i r + C.tEnd i : ℚ) : ℝ) := by
          exact_mod_cast h i r
        push_cast at h'; unfold qCornerR; linarith)
    hB (fun i => wOldOf_dist hW hC ι B hB i)
  obtain ⟨hmin, hmain⟩ := hA3
  choose jstar hjstar using hmin
  obtain ⟨hΓ, _, hcellpart⟩ := hmain jstar hjstar
  obtain ⟨_, hcell⟩ := hcellpart (fun i r => (((face r).l i : ℚ) : ℝ))
    (fun i r => (((face r).u i : ℚ) : ℝ)) (fun i r => by
      have h := (hface r).1 i
      rw [qCornerR_eq]; exact h)
  have hfin := hcell (fun k j => (((face j).dual k).1 : ℝ)) (fun k j => (((face j).dual k).2.1 : ℝ))
    (fun k j => (((face j).dual k).2.2 : ℝ))
    (fun k j => by
      obtain ⟨hb, hc⟩ := (hface j).2.1 k
      refine ⟨?_, ?_, fun X' uq hX' hXu hu => ?_⟩
      · show (0 : ℝ) ≤ (((face j).dual k).2.1 : ℝ)
        exact_mod_cast hb
      · show (((face j).dual k).2.2 : ℝ) ≤ 0
        exact_mod_cast hc
      obtain ⟨⟨ν', hν', heq⟩, _⟩ := (hΓ k j).2.2.2.2.2.2.2 X' uq hX' hXu hu
      rw [heq]
      exact key_lower hT hW hC ι hι B hB β hβ hA j k (hface j) hX' hXu hu ν' hν')
    (fun kSum jSum => by
      have h := hpass kSum jSum
      have h' := (Rat.cast_le (K := ℝ)).mpr h
      rw [Rat.cast_zero] at h'
      refine h'.trans_eq ?_
      unfold ClmA3BernsteinCell.cellBernsteinSum dualVal
      push_cast
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
      simp only [face]
      split_ifs <;> push_cast <;> rfl)
    lam hlam xi hxi
  rw [hqcell] at hfin
  have hfinX := hfin.2 X hX ν hν
  -- identify the interpolated data with the data at `t`
  have hdLam : (fun v => ClmA3BernsteinCell.segInterp (lawProfile L m ι (C.a : ℝ) v)
      (lawProfile L m ι (C.b : ℝ) v) lam) = lawProfile L m ι t := by
    unfold ClmA3BernsteinCell.segInterp
    rw [lawProfile_interp, hteq]
  have hbLam : ClmA3BernsteinCell.segInterp (L.price (C.a : ℝ)) (L.price (C.b : ℝ)) lam =
      L.price t := by
    unfold ClmA3BernsteinCell.segInterp LawQ.price
    rw [← interp_affine, hteq]
  have hsegt : ClmA3BernsteinCell.segInterp (C.a : ℝ) (C.b : ℝ) lam = t := hteq
  simp only [hdLam, hbLam, hnone, hsegt] at hfinX
  exact hfinX

end Cell

/-- **Soundness of one law.** A well-formed law with a valid certificate at target `γ` passes the
marked continuation test with allowance at `γ` for every `t` in its segment and every placement of
its rivals (App. A–C). -/
theorem coreConclusion_of_lawCert {γ : ℝ} {L : LawQ} (hW : L.WellFormed)
    (hcert : LawCert γ paperCostTable L) : CoreConclusion γ L :=
  Cell.coreConclusion_of_lawCert hW hcert

end UL.Proof_clm_v5
