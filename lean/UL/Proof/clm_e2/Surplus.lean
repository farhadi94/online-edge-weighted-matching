import UL.Proof.clm_e2.SwarSound

set_option autoImplicit false

/-! # The marked (E2) certificate at a larger target `γ = 3/5 + g / 10⁹`

Raising `γ` lowers the marked score by the constant `(γ - 3/5) b`.  The supporting lines of the
certificate at `3/5` therefore stay valid after their intercept is lowered by
`(γ - 3/5) b` (rounded up), and only the final nonnegativity of the Bernstein coefficients has to
be checked again, with the lowered intercepts (`checkMarkedSegHi`). -/

namespace UL.Proof_clm_e2

/-! ### The checker -/

/-- `⌈den · 2²⁸ · (g / 10⁹) · (R / 200) · (n / D)⌉`. -/
def surplusNat (g R D n den : Nat) : Nat :=
  Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.mul (Nat.mul den swarSCALE) g) R) n)
    (Nat.sub (Nat.mul 200000000000 D) 1)) (Nat.mul 200000000000 D)

def lowerAff (g R D n den : Nat) (a : AffZ) : AffZ :=
  ⟨a.A - Int.ofNat (surplusNat g R D n den), a.Bl, a.Bu⟩

def lowerOpp (two : Bool) (g R D n : Nat) (o : OppAff) : OppAff :=
  ⟨lowerAff g R D n (arcDen two 0) o.o0, lowerAff g R D n (arcDen two 1) o.o1,
   lowerAff g R D n (arcDen two 2) o.o2⟩

/-- Lower the four supporting lines of an edge: `b` contributes `b₀, 2b₀+b₁, b₀+2b₁, b₁`. -/
def lowerOut (two : Bool) (g R D T0 T1 : Nat) (o : MarkedEdgeOut) : MarkedEdgeOut :=
  ⟨o.qn0, o.qn1, o.l0, o.u0, o.l1, o.u1,
   lowerOpp two g R D T0 o.d0, lowerOpp two g R D (Nat.add (Nat.mul 2 T0) T1) o.d1,
   lowerOpp two g R D (Nat.add T0 (Nat.mul 2 T1)) o.d2, lowerOpp two g R D T1 o.d3⟩

def checkMarkedChainHi (g R : Nat) (two : Bool) (D T0 T1 qMul tq0 tq1 : Nat) (e0 e1 : MarkedEnd)
    (prev : MarkedEdgeOut) : List MarkedStep → Bool
  | [] => true
  | st :: rest =>
    let o := lowerOut two g R D T0 T1 (evalMarkedEdge two D qMul tq0 tq1 e0 e1 st.edge).2
    checkMarkedCell two qMul tq0 tq1 st.m0 st.m1 prev o &&
      checkMarkedChainHi g R two D T0 T1 qMul tq0 tq1 e0 e1 o rest

/-- Extra check making a segment certified by `checkMarkedSeg` valid at `3/5 + g / 10⁹`. -/
def checkMarkedSegHi (g : Nat) (two : Bool) (R : Nat) (seg : MarkedSeg) : Bool :=
  let D := seg.D; let T0 := seg.T0; let T1 := seg.T1; let qMul := seg.qMul
  let qf := Nat.div (Nat.mul 1000 qMul) D
  let tq0 := Nat.mul T0 qf
  let tq1 := Nat.mul T1 qf
  let e0 := mkMarkedEnd two R D T0
  let e1 := mkMarkedEnd two R D T1
  checkMarkedChainHi g R two D T0 T1 qMul tq0 tq1 e0 e1
    (lowerOut two g R D T0 T1 (evalMarkedEdge two D qMul tq0 tq1 e0 e1 seg.first).2) seg.steps

/-! ### Soundness -/

/-- The target certified by the surplus `g`. -/
noncomputable def gammaOf (g : Nat) : ℝ := 3 / 5 + (g : ℝ) / 1000000000

lemma isEdgeSupport_lower {two : Bool} {opp : Fin 3} {Y Y' : Fin 32 → Fin 21 → ℝ} {C : ℝ → ℝ}
    {S : ℝ} {d : AffBound} (h : IsEdgeSupport two opp Y C S d) {κ δ : ℝ}
    (hY : ∀ a j, Y' a j = Y a j - κ) (hδ : S * ((arcDen two opp : ℝ) * κ) ≤ δ) :
    IsEdgeSupport two opp Y' C S ⟨d.A - δ, d.Bl, d.Bu⟩ := by
  refine ⟨h.1, h.2.1, fun X u hX hXu hu p hp => ?_⟩
  have h0 := h.2.2 X u hX hXu hu p hp
  have hsum : (∑ a : Fin 32, (arcWeight two opp a : ℝ) * ∑ j : Fin 21, p a j * Y' a j) =
      (∑ a : Fin 32, (arcWeight two opp a : ℝ) * ∑ j : Fin 21, p a j * Y a j) -
        (arcDen two opp : ℝ) * κ := by
    have h1 : ∀ a : Fin 32, ∑ j : Fin 21, p a j * Y' a j = (∑ j : Fin 21, p a j * Y a j) - κ := by
      intro a
      simp_rw [hY, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hp a).2.1, one_mul]
    simp_rw [h1, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← Nat.cast_sum, arcWeight_sum]
  rw [hsum]
  have e1 : (⟨d.A - δ, d.Bl, d.Bu⟩ : AffBound).eval (20 * X) (20 * u) =
      d.eval (20 * X) (20 * u) - δ := by
    simp only [AffBound.eval]; ring
  rw [e1]
  have e2 : S * (((∑ a : Fin 32, (arcWeight two opp a : ℝ) * ∑ j : Fin 21, p a j * Y a j) -
      (arcDen two opp : ℝ) * κ) + (arcDen two opp : ℝ) * C X) =
      S * ((∑ a : Fin 32, (arcWeight two opp a : ℝ) * ∑ j : Fin 21, p a j * Y a j) +
        (arcDen two opp : ℝ) * C X) - S * ((arcDen two opp : ℝ) * κ) := by ring
  rw [e2]
  linarith

lemma markedYTripleG_shift (γ : ℝ) (two : Bool) (ratio : ℝ) (ts qs : Fin 2 → ℝ)
    (i a c : Fin 2) (arc : Fin 32) (j : Fin 21) :
    markedYTripleG γ two ratio ts qs i a c arc j =
      markedYTripleG (3 / 5) two ratio ts qs i a c arc j - (γ - 3 / 5) * (ratio * ts i) := by
  simp only [markedYTripleG]
  ring

/-- `t₀, 2t₀+t₁, t₀+2t₁, t₁`. -/
def tMix {α : Type*} [Semiring α] (t0 t1 : α) : Fin 4 → α
  | 0 => t0
  | 1 => 2 * t0 + t1
  | 2 => t0 + 2 * t1
  | 3 => t1

lemma markedYMG_shift (γ : ℝ) (two : Bool) (ratio : ℝ) (ts qs : Fin 2 → ℝ) (m : Fin 4)
    (arc : Fin 32) (j : Fin 21) :
    markedYMG γ two ratio ts qs m arc j =
      markedYMG (3 / 5) two ratio ts qs m arc j -
        (γ - 3 / 5) * (ratio * tMix (ts 0) (ts 1) m) := by
  have hg := sum_triples_fin2 (fun i a c => markedYTripleG γ two ratio ts qs i a c arc j)
  have h3 := sum_triples_fin2 (fun i a c => markedYTripleG (3 / 5) two ratio ts qs i a c arc j)
  have s := fun i a c => markedYTripleG_shift γ two ratio ts qs i a c arc j
  unfold markedYMG
  match m with
  | 0 => rw [show ((0 : Fin 4).val) = 0 from rfl, hg.1, h3.1, s]; simp only [tMix]
  | 1 =>
    rw [show ((1 : Fin 4).val) = 1 from rfl, hg.2.1, h3.2.1, s, s, s]; simp only [tMix]; ring
  | 2 =>
    rw [show ((2 : Fin 4).val) = 2 from rfl, hg.2.2.1, h3.2.2.1, s, s, s]; simp only [tMix]; ring
  | 3 => rw [show ((3 : Fin 4).val) = 3 from rfl, hg.2.2.2, h3.2.2.2, s]; simp only [tMix]

lemma le_ceilDiv_mul (a k : Nat) (hk : 0 < k) : a ≤ (a + (k - 1)) / k * k := by
  have h := Nat.div_add_mod (a + (k - 1)) k
  have h2 := Nat.mod_lt (a + (k - 1)) hk
  rw [Nat.mul_comm] at h
  omega

lemma surplusNat_ge (g R D n den : Nat) (hD : 0 < D) :
    (swarSCALE : ℝ) * ((den : ℝ) * ((gammaOf g - 3 / 5) * ((R : ℝ) / 200 * ((n : ℝ) / D)))) ≤
      (surplusNat g R D n den : ℝ) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hk : 0 < 200000000000 * D := by omega
  have hN : den * swarSCALE * g * R * n ≤ surplusNat g R D n den * (200000000000 * D) :=
    le_ceilDiv_mul _ _ hk
  have hR : (den : ℝ) * swarSCALE * g * R * n ≤
      (surplusNat g R D n den : ℝ) * (200000000000 * D) := by exact_mod_cast hN
  have e : (swarSCALE : ℝ) * ((den : ℝ) * ((gammaOf g - 3 / 5) * ((R : ℝ) / 200 * ((n : ℝ) / D)))) =
      ((den : ℝ) * swarSCALE * g * R * n) / (200000000000 * D) := by
    unfold gammaOf; field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  exact hR

lemma lowerOpp_get (two : Bool) (g R D n : Nat) (o : OppAff) (opp : Fin 3) :
    (lowerOpp two g R D n o).get opp = lowerAff g R D n (arcDen two opp) (o.get opp) := by
  fin_cases opp <;> rfl

lemma lowerOut_getD (two : Bool) (g R D T0 T1 : Nat) (o : MarkedEdgeOut) (m : Fin 4) :
    (lowerOut two g R D T0 T1 o).getD m = lowerOpp two g R D (tMix T0 T1 m) (o.getD m) := by
  fin_cases m <;> rfl

lemma markedEdgeValid_lower {two : Bool} {g R D T0 T1 qMul : Nat} (hD : 0 < D)
    {o : MarkedEdgeOut} (h : MarkedEdgeValid (3 / 5) two R D T0 T1 qMul o) :
    MarkedEdgeValid (gammaOf g) two R D T0 T1 qMul (lowerOut two g R D T0 T1 o) := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun m opp hopp => ?_⟩
  have h0 := h.2.2.2.2 m opp hopp
  rw [lowerOut_getD, lowerOpp_get]
  have e : (lowerAff g R D (tMix T0 T1 m) (arcDen two opp) ((o.getD m).get opp)).toReal =
      ⟨((o.getD m).get opp).toReal.A - (surplusNat g R D (tMix T0 T1 m) (arcDen two opp) : ℝ),
        ((o.getD m).get opp).toReal.Bl, ((o.getD m).get opp).toReal.Bu⟩ := by
    simp only [lowerAff, AffZ.toReal, Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_natCast]
  rw [e]
  refine isEdgeSupport_lower h0 (fun a j => markedYMG_shift (gammaOf g) two _ _ _ m a j) ?_
  have hmix : tMix ((T0 : ℝ) / D) ((T1 : ℝ) / D) m = ((tMix T0 T1 m : Nat) : ℝ) / D := by
    fin_cases m <;> simp only [tMix] <;> push_cast <;> ring
  refine le_trans (le_of_eq ?_) (surplusNat_ge g R D (tMix T0 T1 m) (arcDen two opp) hD)
  simp only [↓reduceIte, one_ne_zero, hmix]

private lemma chainHi_sound (g : Nat) (two : Bool) (R D T0 T1 qMul : Nat)
    (hD : 0 < D) (hD50 : D % 50 = 0) (hqm : 0 < qMul)
    (hqdD : (1000 * qMul) % D = 0)
    (hTle : T0 ≤ T1) (hT1 : T1 ≤ if two then 17 * (D / 50) else D)
    (hR : R ≤ 200) (hRT1 : R * T1 ≤ 200 * D) :
    ∀ (steps : List MarkedStep) (prev prev' : MarkedEdgeOut),
      steps ≠ [] →
      prev' = lowerOut two g R D T0 T1 prev →
      MarkedEdgeValid (gammaOf g) two R D T0 T1 qMul prev' →
      checkMarkedChain two D qMul (T0 * (1000 * qMul / D)) (T1 * (1000 * qMul / D))
        (mkMarkedEnd two R D T0) (mkMarkedEnd two R D T1) prev steps = true →
      checkMarkedChainHi g R two D T0 T1 qMul (T0 * (1000 * qMul / D)) (T1 * (1000 * qMul / D))
        (mkMarkedEnd two R D T0) (mkMarkedEnd two R D T1) prev' steps = true →
      prev.qn0 ≤ 3500 * qMul ∧ prev.qn1 ≤ 3500 * qMul ∧
      TrapOKG (gammaOf g) two true ((R : ℝ) / 200) ((T0 : ℝ) / D) ((T1 : ℝ) / D)
        ((prev.qn0 : ℝ) / (1000 * (qMul : ℝ))) ((prev.qn1 : ℝ) / (1000 * (qMul : ℝ)))
        (7 / 2) (7 / 2)
  | [], _, _, hne, _, _, _, _ => absurd rfl hne
  | st :: rest, prev, prev', _, hpe, hprev, hchk, hhi => by
    simp only [checkMarkedChain, Bool.and_eq_true] at hchk
    simp only [checkMarkedChainHi, Bool.and_eq_true] at hhi
    rcases hchk with ⟨⟨hres, _⟩, hrest⟩
    rcases hhi with ⟨hcell, hrestHi⟩
    have hT0 := hTle.trans hT1
    have hnext := markedEdgeValid_lower (g := g) hD
      (evalMarkedEdge_sound two R D T0 T1 qMul hD hD50 hqm hqdD hT0 hT1 hR st.edge hres)
    obtain ⟨hle0, hle1, htrap⟩ := checkMarkedCell_sound two R D T0 T1 qMul st.m0 st.m1
      hD hD50 hqm hqdD hTle hT1 hRT1 prev' _ hprev hnext hcell
    have hp0 : prev'.qn0 = prev.qn0 := by rw [hpe]; rfl
    have hp1 : prev'.qn1 = prev.qn1 := by rw [hpe]; rfl
    rw [hp0, hp1] at htrap
    rw [hp0] at hle0
    rw [hp1] at hle1
    have hqmR : (0 : ℝ) < (qMul : ℝ) := by exact_mod_cast hqm
    have hqdR : (0 : ℝ) < 1000 * (qMul : ℝ) := by positivity
    have hcap : ((3500 * qMul : Nat) : ℝ) / (1000 * (qMul : ℝ)) = 7 / 2 := by
      push_cast; field_simp [hqmR.ne']; norm_num
    cases rest with
    | nil =>
      simp only [checkMarkedChain, Bool.and_eq_true, Nat.mul_eq] at hrest
      have he0 := nat_beq_true hrest.1
      have he1 := nat_beq_true hrest.2
      simp only [lowerOut] at htrap hle0 hle1
      rw [he0, he1, hcap] at htrap
      exact ⟨he0 ▸ hle0, he1 ▸ hle1, htrap⟩
    | cons st' rest' =>
      obtain ⟨hr0, hr1, htrapR⟩ := chainHi_sound g two R D T0 T1 qMul
        hD hD50 hqm hqdD hTle hT1 hR hRT1 (st' :: rest') _ _ (List.cons_ne_nil _ _) rfl hnext
        hrest hrestHi
      refine ⟨hle0.trans hr0, hle1.trans hr1, ?_⟩
      refine trapOK_split_q
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle0) hqdR.le)
        ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hr0) hqdR.le).trans_eq hcap)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle1) hqdR.le)
        ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hr1) hqdR.le).trans_eq hcap)
        htrap htrapR

theorem checkMarkedSegHi_sound {g : Nat} {two : Bool} {R : Nat} {seg : MarkedSeg}
    (h : checkMarkedSeg two R seg = true) (hhi : checkMarkedSegHi g two R seg = true) :
    DiscreteRangeOKG (gammaOf g) two true ((R : ℝ) / 200)
      ((seg.T0 : ℝ) / (seg.D : ℝ)) ((seg.T1 : ℝ) / (seg.D : ℝ)) := by
  unfold checkMarkedSeg at h
  dsimp only at h
  simp only [Bool.and_eq_true, Nat.mul_eq, nat_mod_eq, nat_div_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD1, hD50⟩, hqm1⟩, hqdD⟩, hTle⟩, hT1⟩, hR⟩, hRT1⟩, hz0⟩, hz1⟩, hr0⟩, hch⟩
  unfold checkMarkedSegHi at hhi
  dsimp only at hhi
  simp only [Nat.mul_eq, nat_div_eq] at hhi
  have hD : 0 < seg.D := nat_ble_true hD1
  have hD50' : seg.D % 50 = 0 := nat_beq_true hD50
  have hqm : 0 < seg.qMul := nat_ble_true hqm1
  have hqdD' : (1000 * seg.qMul) % seg.D = 0 := nat_beq_true hqdD
  have hTle' : seg.T0 ≤ seg.T1 := nat_ble_true hTle
  have hT1' : seg.T1 ≤ if two then 17 * (seg.D / 50) else seg.D := by
    have := nat_ble_true hT1; cases two <;> simpa using this
  have hR' : R ≤ 200 := nat_ble_true hR
  have hRT1' : R * seg.T1 ≤ 200 * seg.D := nat_ble_true hRT1
  have hz0' := nat_beq_true hz0
  have hz1' := nat_beq_true hz1
  have hne : seg.steps ≠ [] := by
    intro hnil
    rw [hnil] at hch
    simp only [checkMarkedChain, Bool.and_eq_true, Nat.mul_eq] at hch
    have := nat_beq_true hch.1
    omega
  have hfirst := markedEdgeValid_lower (g := g) hD
    (evalMarkedEdge_sound two R seg.D seg.T0 seg.T1 seg.qMul
      hD hD50' hqm hqdD' (hTle'.trans hT1') hT1' hR' seg.first hr0)
  obtain ⟨_, _, htrap⟩ := chainHi_sound g two R seg.D seg.T0 seg.T1 seg.qMul
    hD hD50' hqm hqdD' hTle' hT1' hR' hRT1' seg.steps _ _ hne rfl hfirst hch hhi
  rw [hz0', hz1'] at htrap
  simp only [Nat.cast_zero, zero_div] at htrap
  exact discreteRangeOK_of_trapOK htrap

theorem markedSegHi_range {g : Nat} {two : Bool} {R D T0 T1 : Nat} {seg : MarkedSeg}
    {ratio lo hi : ℝ}
    (hok : checkMarkedSeg two R seg = true) (hhi : checkMarkedSegHi g two R seg = true)
    (hhdr : seg.D = D ∧ seg.T0 = T0 ∧ seg.T1 = T1)
    (hr : ratio = (R : ℝ) / 200)
    (hlo : lo = (T0 : ℝ) / (D : ℝ)) (hhi' : hi = (T1 : ℝ) / (D : ℝ)) :
    DiscreteRangeOKG (gammaOf g) two true ratio lo hi := by
  have h := checkMarkedSegHi_sound hok hhi
  rw [hhdr.1, hhdr.2.1, hhdr.2.2, ← hr, ← hlo, ← hhi'] at h
  exact h

end UL.Proof_clm_e2
