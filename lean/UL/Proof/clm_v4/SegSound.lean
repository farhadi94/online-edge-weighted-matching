import UL.Proof.clm_v4.AlgebraSound
set_option autoImplicit false

/-! Soundness of `checkSeries`, `checkRow`, `checkRun`, `checkChunkRuns`, `checkAllMasks`,
and `commonGridNat` / `IsCommonGridSeg` for `clm_v4`. -/

namespace UL.Proof_clm_v4

open UL UL.ClmV4

/-! ### `commonGridNat` and `IsCommonGridSeg` -/

lemma commonGridNat_eq :
    commonGridNat = (List.range 68).map (fun m => gridTau m * 500000) := by
  decide +kernel

lemma isCommonGridSeg_of_lt {m : Nat} (hm : m < 67) :
    IsCommonGridSeg (gridTau m * 500000) (gridTau (m + 1) * 500000) := by
  unfold IsCommonGridSeg commonGridPairs
  rw [commonGridNat_eq]
  have hmem : (gridTau m * 500000, gridTau (m + 1) * 500000) =
      (((List.range 68).map (fun k => gridTau k * 500000)).zip
        ((List.range 68).map (fun k => gridTau k * 500000)).tail)[m]'(by simp; omega) := by
    simp [List.getElem_zip, List.getElem_tail]
  rw [hmem]
  exact List.getElem_mem _

lemma exists_grid_Ioc {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 66000000) :
    ∃ m < 67, ((gridTau m * 500000 : Nat) : ℝ) < x ∧
      x ≤ ((gridTau (m + 1) * 500000 : Nat) : ℝ) := by
  have haux : ∀ n : Nat, ((gridTau 0 * 500000 : Nat) : ℝ) < x →
      x ≤ ((gridTau n * 500000 : Nat) : ℝ) →
      ∃ m < n, ((gridTau m * 500000 : Nat) : ℝ) < x ∧
        x ≤ ((gridTau (m + 1) * 500000 : Nat) : ℝ) := by
    intro n
    induction n with
    | zero => intro a b; linarith
    | succ n ih =>
      intro a b
      by_cases hc : x ≤ ((gridTau n * 500000 : Nat) : ℝ)
      · obtain ⟨m, hm, h1', h2'⟩ := ih a hc
        exact ⟨m, by omega, h1', h2'⟩
      · exact ⟨n, Nat.lt_succ_self n, lt_of_not_ge hc, b⟩
  apply haux 67
  · have : gridTau 0 = 0 := by decide
    simp [this, h0]
  · have : gridTau 67 = 132 := by decide
    rw [this]; norm_num; exact h1

lemma exists_grid_Ico {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 66000000) :
    ∃ m < 67, ((gridTau m * 500000 : Nat) : ℝ) ≤ x ∧
      x < ((gridTau (m + 1) * 500000 : Nat) : ℝ) := by
  have haux : ∀ n : Nat, ((gridTau 0 * 500000 : Nat) : ℝ) ≤ x →
      x < ((gridTau n * 500000 : Nat) : ℝ) →
      ∃ m < n, ((gridTau m * 500000 : Nat) : ℝ) ≤ x ∧
        x < ((gridTau (m + 1) * 500000 : Nat) : ℝ) := by
    intro n
    induction n with
    | zero => intro a b; linarith
    | succ n ih =>
      intro a b
      by_cases hc : x < ((gridTau n * 500000 : Nat) : ℝ)
      · obtain ⟨m, hm, h1', h2'⟩ := ih a hc
        exact ⟨m, by omega, h1', h2'⟩
      · exact ⟨n, Nat.lt_succ_self n, le_of_not_gt hc, b⟩
  apply haux 67
  · have : gridTau 0 = 0 := by decide
    simp [this, h0]
  · have : gridTau 67 = 132 := by decide
    rw [this]; norm_num; exact h1

/-! ### `checkSeries` soundness -/

structure SeriesValid (fp : FamP) (s : Series) : Prop where
  j_lt : s.j < 4
  gLo_lt : s.gLo < s.gHi
  gHi_le : s.gHi ≤ 67
  i_ge : 32 ≤ s.i
  i_le : s.i ≤ 1200
  k_le : s.k ≤ 400
  K_le : kOf fp s.j s.i s.k ≤ 4000000
  k_ge : s.j = 3 ∨ 32 ≤ s.k
  ceil_le : (s.k + 31) / 32 * 32 ≤ s.i
  zero_ok : s.gLo = 0 → s.j = 0 ∧ lane s.p0v 0 = 0
  p0_bd : s.p0v < 2 ^ (67 * 128) ∧ ∀ m < 67, lane s.p0v m < 2 ^ 40
  p1_bd : s.p1v < 2 ^ (67 * 128) ∧ ∀ m < 67, lane s.p1v m < 2 ^ 40
  dp0_bd : s.dp0v < 2 ^ (67 * 128) ∧ ∀ m < 67, lane s.dp0v m < 2 ^ 56
  dp1_bd : s.dp1v < 2 ^ (67 * 128) ∧ ∀ m < 67, lane s.dp1v m < 2 ^ 56
  f0_bd : s.f0v < 2 ^ (67 * 128) ∧ ∀ m < 67, lane s.f0v m < 2 ^ 40
  f1_bd : s.f1v < 2 ^ (67 * 128) ∧ ∀ m < 67, lane s.f1v m < 2 ^ 40
  rv_lo : dTau fp s.j (gridTau s.gLo) * wRest fp s.i s.k ≤
            (200 - gridTau s.gLo) * kOf fp s.j s.i s.k
  rv_hi : dTau fp s.j (gridTau s.gHi) * wRest fp s.i s.k ≤
            (200 - gridTau s.gHi) * kOf fp s.j s.i s.k
  price_le : ∀ m, s.gLo ≤ m → m < s.gHi →
    132 * lane s.p0v m ≤ gridTau m * 1000000000000 ∧
    132 * lane s.p1v m ≤ gridTau (m + 1) * 1000000000000

lemma checkSeries_sound {fp : FamP} {s : Series}
    (h : checkSeries swarC fp s = true) : SeriesValid fp s := by
  unfold checkSeries at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, swarC] at h
  rcases h with ⟨hj, hg1, hg2, hi1, hi2, hk1, hK, hk2, hceil, hzero,
    hp0, hp1, hdp0, hdp1, hf0, hf1, hrv0, hrv1, hpr⟩
  have hp0b := land_mask_sound (by omega : 40 ≤ 128) (cMask40_spec ▸ hp0)
  have hp1b := land_mask_sound (by omega : 40 ≤ 128) (cMask40_spec ▸ hp1)
  have hdp0b := land_mask_sound (by omega : 56 ≤ 128) (cMask56_spec ▸ hdp0)
  have hdp1b := land_mask_sound (by omega : 56 ≤ 128) (cMask56_spec ▸ hdp1)
  have hf0b := land_mask_sound (by omega : 40 ≤ 128) (cMask40_spec ▸ hf0)
  have hf1b := land_mask_sound (by omega : 40 ≤ 128) (cMask40_spec ▸ hf1)
  refine ⟨hj, hg1, hg2, hi1, hi2, hk1, hK, hk2, hceil, ?_,
    hp0b, hp1b, hdp0b, hdp1b, hf0b, hf1b, hrv0, hrv1, ?_⟩
  · intro hg0
    rcases hzero with hne | ⟨hj0, hp00⟩
    · exact absurd hg0 hne
    · refine ⟨hj0, ?_⟩
      unfold lane laneAt
      simpa [nat_shr_eq] using hp00
  · intro m hm1 hm2
    have hrm := testBit_rangeSign hm1 hm2 hg2
    have ht := land_eq_self_testBit hpr hrm
    simp only [nat_land_eq, Nat.testBit_and, Bool.and_eq_true] at ht
    rcases ht with ⟨ht0, ht1⟩
    have hm : m < 67 := by omega
    have hrw0 : Nat.mul 132 s.p0v = packN (fun k => 132 * lane s.p0v k) 67 := by
      change 132 * s.p0v = _
      conv_lhs => rw [eq_packN_lane hp0b.1]
      exact packN_mul _ _ _
    have hrw1 : Nat.mul 132 s.p1v = packN (fun k => 132 * lane s.p1v k) 67 := by
      change 132 * s.p1v = _
      conv_lhs => rw [eq_packN_lane hp1b.1]
      exact packN_mul _ _ _
    simp only [nat_add_eq, nat_sub_eq, cVTau0P_spec, cVTau1P_spec, cSign67_spec, hrw0, hrw1] at ht0 ht1
    constructor
    · exact swar_le_of_testBit hm
        (fun k hk => by have := hp0b.2 k hk; omega)
        (fun k hk => by have := gridTau_le_132 (by omega : k ≤ 67); omega) ht0
    · exact swar_le_of_testBit hm
        (fun k hk => by have := hp1b.2 k hk; omega)
        (fun k hk => by have := gridTau_le_132 (by omega : k + 1 ≤ 67); omega) ht1

/-! ### `checkRow`, `checkRun`, `checkChunkRuns`, `checkAllMasks` -/

/-- A `SegRow` matches series `s` at grid-segment index `gi` (including all 6 SWAR lanes). -/
structure SegMatchesSeries (fp : FamP) (s : Series) (gi : Nat) (seg : SegRow) : Prop where
  h_eq : seg.h = s.h
  j_eq : seg.j = s.j
  i_eq : seg.i = s.i
  k_eq : seg.k = s.k
  gi_lt : gi < 67
  gi_lo : s.gLo ≤ gi
  gi_hi : gi < s.gHi
  t0_eq : seg.t0 = gridTau gi * 500000
  t1_eq : seg.t1 = gridTau (gi + 1) * 500000
  p0_eq : lane s.p0v gi = seg.p0
  p1_eq : lane s.p1v gi = seg.p1
  dp0_eq : lane s.dp0v gi = dTau fp s.j (gridTau gi) * seg.p0
  dp1_eq : lane s.dp1v gi = dTau fp s.j (gridTau gi) * seg.p1
  f0_eq : lane s.f0v gi = s2Tau (gridTau (gi + 1)) * gridTau gi * seg.fee
  f1_eq : lane s.f1v gi = s2Tau (gridTau (gi + 1)) * gridTau (gi + 1) * seg.fee

lemma unpackSeg_hjik (code : Nat) :
    let c1 := code / 1000
    let c2 := c1 / 1000000
    let c3 := c2 / 1000000000000
    let c4 := c3 / 1000000000000
    let c5 := c4 / 100000000
    let c6 := c5 / 100000000
    let r := unpackSeg code
    r.fee = c1 % 1000000 ∧ r.p1 = c2 % 1000000000000 ∧ r.p0 = c3 % 1000000000000 ∧
    r.t1 = c4 % 100000000 ∧ r.t0 = c5 % 100000000 ∧
    r.k = c6 % 1000 ∧ r.i = (c6 / 1000) % 10000 ∧
    r.j = (c6 / 1000 / 10000) % 10 ∧ r.h = c6 / 1000 / 10000 / 10 ∧
    mkHjik r.h r.j r.i r.k = c6 := by
  dsimp only [unpackSeg, mkHjik, nat_add_eq, nat_mul_eq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  set c6 := code / 1000 / 1000000 / 1000000000000 / 1000000000000 / 100000000 / 100000000
  omega

lemma checkRow_sound {fp : FamP} {s : Series} {code rm rm' : Nat}
    (hs : SeriesValid fp s)
    (h : checkRow fp s s.hjik code rm = some rm') :
    ∃ gi : Nat,
      SegMatchesSeries fp s gi (unpackSeg code) ∧
      rm.testBit gi = false ∧
      rm' = rm ||| (1 <<< gi) := by
  unfold checkRow at h
  dsimp only at h
  split_ifs at h with hc
  · cases h
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq,
      nat_div_eq, nat_mod_eq, nat_add_eq, nat_mul_eq] at hc
    rcases hc with ⟨hc6, hgi_lt, ht0, ht1, hglo, hghi, hdisj, hp0, hp1, hdp0, hdp1, hf0, hf1⟩
    have hu := unpackSeg_hjik code
    dsimp only at hu
    rcases hu with ⟨ufee, up1, up0, ut1, ut0, uk, ui, uj, uh, uhjik⟩
    have hinj := mkHjik_inj
      (by omega : (unpackSeg code).j < 10)
      (by omega : (unpackSeg code).i < 10000)
      (by omega : (unpackSeg code).k < 1000)
      (by have := hs.j_lt; omega)
      (by have := hs.i_le; omega)
      (by have := hs.k_le; omega)
      (uhjik.trans hc6)
    set gi := bisectLo (code / 1000 / 1000000 / 1000000000000 / 1000000000000 / 100000000 % 100000000)
    have htb : rm.testBit gi = false := by
      have ht := congrArg (fun t => t.testBit gi) hdisj
      change (rm &&& (1 <<< gi)).testBit gi = (0 : Nat).testBit gi at ht
      rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self,
          Nat.zero_testBit, Bool.and_true] at ht
      exact ht
    refine ⟨gi, ⟨hinj.1, hinj.2.1, hinj.2.2.1, hinj.2.2.2, hgi_lt, hglo, hghi,
      ut0.trans ht0, ut1.trans ht1,
      hp0.trans up0.symm, hp1.trans up1.symm,
      up0 ▸ hdp0, up1 ▸ hdp1, ufee ▸ hf0, ufee ▸ hf1⟩, htb, rfl⟩

/-- A list of codes `cs` has a witnessed list of `(sid, gi)` slots matching `tree`,
with all slots `sid * 67 + gi` pairwise distinct and equal to the set of 1-bits of `mask`. -/
def CodesLinked (d : Nat) (tree : BTree Series) (fp : FamP)
    (cs : List Nat) (mask : Nat) : Prop :=
  ∃ slots : List (Nat × Nat),
    List.Forall₂ (fun code sl =>
      ∃ s, BTree.getAt d tree sl.1 = some s ∧ SegMatchesSeries fp s sl.2 (unpackSeg code)) cs slots ∧
    (slots.map fun sl => sl.1 * 67 + sl.2).Nodup ∧
    ∀ b : Nat, mask.testBit b = true ↔ b ∈ slots.map (fun sl => sl.1 * 67 + sl.2)

lemma testBit_or_disjoint {a b : Nat} (h : Nat.land a b = 0) (k : Nat) :
    ¬ (a.testBit k = true ∧ b.testBit k = true) := by
  rintro ⟨ha, hb⟩
  have ht := congrArg (fun t => t.testBit k) h
  change (a &&& b).testBit k = (0 : Nat).testBit k at ht
  rw [Nat.testBit_and, ha, hb, Nat.zero_testBit] at ht
  cases ht

lemma forall₂_append {α β : Type*} {R : α → β → Prop} {l1 l2 : List α} {r1 r2 : List β}
    (h1 : List.Forall₂ R l1 r1) (h2 : List.Forall₂ R l2 r2) :
    List.Forall₂ R (l1 ++ l2) (r1 ++ r2) := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact List.Forall₂.cons h ih

lemma forall₂_getElem {α β : Type*} {R : α → β → Prop} {l : List α} {r : List β}
    (h : List.Forall₂ R l r) (i : Nat) (hl : i < l.length) (hr : i < r.length) :
    R l[i] r[i] := by
  induction h generalizing i with
  | nil => contradiction
  | cons h _ ih =>
    cases i with
    | zero => exact h
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hl) (Nat.lt_of_succ_lt_succ hr)

lemma land_right_of_lor_land_zero {a b c : Nat} (h : Nat.land (Nat.lor a b) c = 0) :
    Nat.land b c = 0 := by
  change b &&& c = 0
  change (a ||| b) &&& c = 0 at h
  apply Nat.eq_of_testBit_eq; intro k
  have t := congrArg (fun x => x.testBit k) h
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at t ⊢
  revert t
  cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> decide

lemma land_lor_of_land_zero {a b c : Nat}
    (h1 : Nat.land a b = 0) (h2 : Nat.land (Nat.lor a b) c = 0) :
    Nat.land a (Nat.lor b c) = 0 := by
  change a &&& (b ||| c) = 0
  change a &&& b = 0 at h1
  change (a ||| b) &&& c = 0 at h2
  apply Nat.eq_of_testBit_eq; intro k
  have t1 := congrArg (fun x => x.testBit k) h1
  have t2 := congrArg (fun x => x.testBit k) h2
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at t1 t2 ⊢
  revert t1 t2
  cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> decide

lemma codesLinked_nil (d : Nat) (tree : BTree Series) (fp : FamP) :
    CodesLinked d tree fp [] 0 :=
  ⟨[], List.Forall₂.nil, List.nodup_nil, fun b => by simp⟩

lemma codesLinked_append {d : Nat} {tree : BTree Series} {fp : FamP}
    {cs1 cs2 : List Nat} {m1 m2 : Nat}
    (h1 : CodesLinked d tree fp cs1 m1) (h2 : CodesLinked d tree fp cs2 m2)
    (hdisj : Nat.land m1 m2 = 0) :
    CodesLinked d tree fp (cs1 ++ cs2) (Nat.lor m1 m2) := by
  rcases h1 with ⟨sl1, hf1, hn1, hm1⟩
  rcases h2 with ⟨sl2, hf2, hn2, hm2⟩
  refine ⟨sl1 ++ sl2, forall₂_append hf1 hf2, ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hn1, hn2, fun x hx1 y hy2 hxy => ?_⟩
    subst hxy
    exact testBit_or_disjoint hdisj x ⟨(hm1 x).mpr hx1, (hm2 x).mpr hy2⟩
  · intro b
    change (m1 ||| m2).testBit b = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, hm1, hm2, List.map_append, List.mem_append]

lemma checkRun_sound {fp : FamP} {s : Series} (hs : SeriesValid fp s) :
    ∀ (cnt : Nat) (codes rest : List Nat) (rm rm' : Nat),
      checkRun fp s s.hjik cnt codes rm = some (rest, rm') →
      ∃ pref : List Nat, ∃ gis : List Nat,
        codes = pref ++ rest ∧
        List.Forall₂ (fun code gi => SegMatchesSeries fp s gi (unpackSeg code)) pref gis ∧
        gis.Nodup ∧
        (∀ g ∈ gis, rm.testBit g = false) ∧
        (∀ b : Nat, rm'.testBit b = true ↔ rm.testBit b = true ∨ b ∈ gis)
  | 0, codes, rest, rm, rm', h => by
    simp only [checkRun, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], [], rfl, List.Forall₂.nil, List.nodup_nil, by simp, by simp⟩
  | n + 1, [], _, _, _, h => by simp [checkRun] at h
  | n + 1, code :: codes, rest, rm, rm', h => by
    simp only [checkRun] at h
    cases hr : checkRow fp s s.hjik code rm with
    | none => simp [hr] at h
    | some rm1 =>
      simp only [hr] at h
      obtain ⟨gi, hmatch, htb, rfl⟩ := checkRow_sound hs hr
      obtain ⟨pref, gis, hcodes, hfa, hnd, hfresh, hbits⟩ :=
        checkRun_sound hs n codes rest _ rm' h
      have hgi_not : gi ∉ gis := by
        intro hmem
        have hf := hfresh gi hmem
        rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self, Bool.or_true] at hf
        cases hf
      refine ⟨code :: pref, gi :: gis, by simp [hcodes],
        List.Forall₂.cons hmatch hfa, List.nodup_cons.mpr ⟨hgi_not, hnd⟩, ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact htb
        · have hf := hfresh g hg'
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at hf
          exact hf.1
      · intro b
        rw [hbits b, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
            Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons]
        constructor
        · rintro ((h1 | h2) | h3)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2.symm)
          · exact Or.inr (Or.inr h3)
        · rintro (h1 | h2 | h3)
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2.symm)
          · exact Or.inr h3

lemma checkChunkRuns_sound {d : Nat} {tree : BTree Series} {fp : FamP}
    (htree : ∀ sid s, BTree.getAt d tree sid = some s → SeriesValid fp s) :
    ∀ (rs : List RunW) (codes : List Nat) (acc out : Nat),
      checkChunkRuns d tree fp rs codes = true →
      foldRunMasks rs acc = some out →
      ∃ m : Nat, Nat.land acc m = 0 ∧ out = Nat.lor acc m ∧ CodesLinked d tree fp codes m
  | [], [], acc, out, _, hf => by
    simp only [foldRunMasks, Option.some.injEq] at hf
    subst hf
    exact ⟨0, by change acc &&& 0 = 0; simp, by change acc = acc ||| 0; simp,
      codesLinked_nil d tree fp⟩
  | [], _ :: _, _, _, hc, _ => by simp [checkChunkRuns] at hc
  | r :: rs, codes, acc, out, hc, hf => by
    simp only [checkChunkRuns] at hc
    cases hg : BTree.getAt d tree r.sid with
    | none => simp [hg] at hc
    | some s =>
      simp only [hg] at hc
      cases hr : checkRun fp s s.hjik r.cnt codes 0 with
      | none => simp [hr] at hc
      | some p =>
        rcases p with ⟨rest, rm⟩
        simp only [hr] at hc
        split_ifs at hc with hrm
        · have hrm_eq : rm = r.rm := Nat.eq_of_beq_eq_true hrm
          subst hrm_eq
          simp only [foldRunMasks] at hf
          set sh := Nat.shiftLeft r.rm (Nat.mul r.sid 67)
          split_ifs at hf with hd
          · have hd' : Nat.land acc sh = 0 := Nat.eq_of_beq_eq_true hd
            obtain ⟨m2, hdm2, hout, hlink2⟩ :=
              checkChunkRuns_sound htree rs rest (Nat.lor acc sh) out hc hf
            obtain ⟨pref, gis, hcodes, hfa, hnd, _, hbits⟩ :=
              checkRun_sound (htree r.sid s hg) r.cnt codes rest 0 r.rm hr
            have hlink1 : CodesLinked d tree fp pref sh := by
              refine ⟨gis.map (fun gi => (r.sid, gi)), ?_, ?_, ?_⟩
              · exact List.forall₂_map_right_iff.mpr (hfa.imp fun _ _ hm => ⟨s, hg, hm⟩)
              · rw [List.map_map]
                apply hnd.map
                intro g1 g2 heq
                dsimp at heq; omega
              · intro b
                rw [List.map_map, List.mem_map]
                change (r.rm <<< (r.sid * 67)).testBit b = true ↔ _
                rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
                constructor
                · rintro ⟨hge, htb⟩
                  rcases (hbits (b - r.sid * 67)).mp htb with hz | hmem
                  · simp at hz
                  · exact ⟨b - r.sid * 67, hmem, by dsimp; omega⟩
                · rintro ⟨g, hg', rfl⟩
                  dsimp
                  refine ⟨by omega, (hbits _).mpr (Or.inr ?_)⟩
                  simpa [Nat.add_sub_cancel_left] using hg'
            have hsh_m2 : Nat.land sh m2 = 0 := land_right_of_lor_land_zero hdm2
            have hacc_m : Nat.land acc (Nat.lor sh m2) = 0 := land_lor_of_land_zero hd' hdm2
            refine ⟨Nat.lor sh m2, hacc_m, ?_, ?_⟩
            · change out = acc ||| (sh ||| m2)
              change out = (acc ||| sh) ||| m2 at hout
              rw [hout, Nat.or_assoc]
            · rw [hcodes]
              exact codesLinked_append hlink1 hlink2 hsh_m2

lemma foldChunkMasks_sound {d : Nat} {tree : BTree Series} {fp : FamP}
    (htree : ∀ sid s, BTree.getAt d tree sid = some s → SeriesValid fp s) :
    ∀ (rss : List (List RunW)) (css : List (List Nat)) (acc out : Nat),
      List.Forall₂ (fun rs cs => checkChunkRuns d tree fp rs cs = true) rss css →
      foldChunkMasks rss acc = some out →
      ∃ m : Nat, Nat.land acc m = 0 ∧ out = Nat.lor acc m ∧ CodesLinked d tree fp css.flatten m
  | [], [], acc, out, _, hf => by
    simp only [foldChunkMasks, Option.some.injEq] at hf
    subst hf
    exact ⟨0, by change acc &&& 0 = 0; simp, by change acc = acc ||| 0; simp,
      codesLinked_nil d tree fp⟩
  | rs :: rss, cs :: css, acc, out, hfa, hf => by
    cases hfa with
    | cons hc hrest =>
      simp only [foldChunkMasks] at hf
      cases hfr : foldRunMasks rs 0 with
      | none => simp [hfr] at hf
      | some m1 =>
        simp only [hfr] at hf
        split_ifs at hf with hd
        · have hd' : Nat.land acc m1 = 0 := Nat.eq_of_beq_eq_true hd
          obtain ⟨m1', _, hm1eq, hlink1⟩ := checkChunkRuns_sound htree rs cs 0 m1 hc hfr
          have : m1 = m1' := by simpa [show Nat.lor 0 m1' = m1' from Nat.zero_or m1'] using hm1eq
          subst this
          obtain ⟨m2, hdm2, hout, hlink2⟩ :=
            foldChunkMasks_sound htree rss css (Nat.lor acc m1) out hrest hf
          have hm12 : Nat.land m1 m2 = 0 := land_right_of_lor_land_zero hdm2
          have hacc : Nat.land acc (Nat.lor m1 m2) = 0 := land_lor_of_land_zero hd' hdm2
          refine ⟨Nat.lor m1 m2, hacc, ?_, ?_⟩
          · change out = acc ||| (m1 ||| m2)
            change out = (acc ||| m1) ||| m2 at hout
            rw [hout, Nat.or_assoc]
          · rw [List.flatten_cons]
            exact codesLinked_append hlink1 hlink2 hm12

/-- Bundled soundness specification of a family's linked segment table. -/
structure SegTableSpec (fam : Family) (d : Nat) (tree : BTree Series) (segs : List SegRow) : Prop where
  series_valid : ∀ sid s, BTree.getAt d tree sid = some s → SeriesValid (famP fam) s
  keys_nodup : (segs.map SegRow.key).Nodup
  seg_to_series : ∀ seg ∈ segs, ∃ sid s gi,
    BTree.getAt d tree sid = some s ∧ SegMatchesSeries (famP fam) s gi seg
  series_to_seg : ∀ sid s gi,
    BTree.getAt d tree sid = some s → s.gLo ≤ gi → gi < s.gHi →
    ∃ seg ∈ segs, SegMatchesSeries (famP fam) s gi seg

lemma segTableSpec_of_checks (fam : Family) {d out : Nat} {tree : BTree Series}
    {rss : List (List RunW)} {css : List (List Nat)}
    (htree_ok : checkSeriesTree (checkSeries swarC (famP fam)) tree 0 = some out)
    (hchunks : List.Forall₂ (fun rs cs => checkChunkRuns d tree (famP fam) rs cs = true) rss css)
    (hmasks : checkAllMasks rss (treeMask d tree) = true) :
    SegTableSpec fam d tree (css.flatten.map unpackSeg) := by
  have hvalid : ∀ sid s, BTree.getAt d tree sid = some s → SeriesValid (famP fam) s :=
    fun sid s hg => checkSeries_sound (checkSeriesTree_getAt d tree 0 out sid s htree_ok hg).1
  unfold checkAllMasks at hmasks
  cases hfc : foldChunkMasks rss 0 with
  | none => simp [hfc] at hmasks
  | some m =>
    simp only [hfc] at hmasks
    have hm_eq : m = treeMask d tree := Nat.eq_of_beq_eq_true hmasks
    subst hm_eq
    obtain ⟨m', _, hm'eq, hlink⟩ := foldChunkMasks_sound hvalid rss css 0 (treeMask d tree) hchunks hfc
    have hm' : treeMask d tree = m' := by
      simpa [show Nat.lor 0 m' = m' from Nat.zero_or m'] using hm'eq
    rw [← hm'] at hlink
    rcases hlink with ⟨slots, hfa, hnd, hbits⟩
    have hkey_inj : ∀ (c1 c2 : Nat) (sl1 sl2 : Nat × Nat),
        (∃ s, BTree.getAt d tree sl1.1 = some s ∧ SegMatchesSeries (famP fam) s sl1.2 (unpackSeg c1)) →
        (∃ s, BTree.getAt d tree sl2.1 = some s ∧ SegMatchesSeries (famP fam) s sl2.2 (unpackSeg c2)) →
        (unpackSeg c1).key = (unpackSeg c2).key →
        sl1.1 * 67 + sl1.2 = sl2.1 * 67 + sl2.2 := by
      rintro c1 c2 ⟨sid1, gi1⟩ ⟨sid2, gi2⟩ ⟨s1, hg1, hm1⟩ ⟨s2, hg2, hm2⟩ hkeq
      dsimp only at hg1 hm1 hg2 hm2
      simp only [SegRow.key, Prod.mk.injEq] at hkeq
      rcases hkeq with ⟨hh, hj, hi, hk, ht0, _⟩
      have hhjik : s1.hjik = s2.hjik := by
        simp only [Series.hjik, ← hm1.h_eq, ← hm1.j_eq, ← hm1.i_eq, ← hm1.k_eq,
          ← hm2.h_eq, ← hm2.j_eq, ← hm2.i_eq, ← hm2.k_eq, hh, hj, hi, hk]
      have hsid : sid1 = sid2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd hhjik (ne_of_lt (checkSeriesTree_strictMono d tree 0 out sid1 sid2 s1 s2 htree_ok hg1 hg2 hlt))
        · exact absurd hhjik.symm (ne_of_lt (checkSeriesTree_strictMono d tree 0 out sid2 sid1 s2 s1 htree_ok hg2 hg1 hgt))
      have hgi : gi1 = gi2 := by
        have htau : gridTau gi1 = gridTau gi2 := by
          have := hm1.t0_eq.symm.trans (ht0.trans hm2.t0_eq); omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd htau (ne_of_lt (gridTau_strictMono hlt))
        · exact absurd htau.symm (ne_of_lt (gridTau_strictMono hgt))
      simp [hsid, hgi]
    refine ⟨hvalid, ?_, ?_, ?_⟩
    · rw [List.map_map, List.nodup_iff_injective_getElem]
      intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      simp only [List.length_map] at ha hb
      have hlen := hfa.length_eq
      have hfa_a := forall₂_getElem hfa a ha (hlen ▸ ha)
      have hfa_b := forall₂_getElem hfa b hb (hlen ▸ hb)
      simp only [List.getElem_map, Function.comp_apply] at hab
      have hsl := hkey_inj _ _ _ _ hfa_a hfa_b hab
      have hnd_inj := List.nodup_iff_injective_getElem.mp hnd
      have hab' : (⟨a, by rw [List.length_map, ← hlen]; exact ha⟩ : Fin (slots.map fun sl => sl.1 * 67 + sl.2).length) =
          ⟨b, by rw [List.length_map, ← hlen]; exact hb⟩ := by
        apply hnd_inj
        simpa [List.getElem_map] using hsl
      exact Fin.ext (Fin.mk.inj hab')
    · intro seg hseg
      rcases List.mem_map.mp hseg with ⟨code, hcode, rfl⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hcode
      have hlen := hfa.length_eq
      obtain ⟨s, hg, hm⟩ := forall₂_getElem hfa idx hidx (hlen ▸ hidx)
      exact ⟨(slots[idx]'(hlen ▸ hidx)).1, s, (slots[idx]'(hlen ▸ hidx)).2, hg, hm⟩
    · intro sid s gi hg hlo hhi
      have htb := treeMask_testBit_of_getAt d tree sid gi s hg hlo hhi
      have hmem := (hbits (sid * 67 + gi)).mp htb
      rcases List.mem_map.mp hmem with ⟨sl, hsl, hsleq⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hsl
      have hlen := hfa.length_eq
      obtain ⟨s', hg', hm'⟩ := forall₂_getElem hfa idx (hlen.symm ▸ hidx) hidx
      have hgi_lt : gi < 67 := lt_of_lt_of_le hhi (hvalid sid s hg).gHi_le
      have hgi'_lt : (slots[idx]'hidx).2 < 67 := hm'.gi_lt
      have hsid_eq : (slots[idx]'hidx).1 = sid := by omega
      have hgi_eq : (slots[idx]'hidx).2 = gi := by omega
      rw [hsid_eq, hg] at hg'
      cases hg'
      rw [hgi_eq] at hm'
      exact ⟨unpackSeg (css.flatten[idx]'(hlen.symm ▸ hidx)),
        List.mem_map_of_mem (List.getElem_mem _), hm'⟩

/-- Uniqueness: if `seg ∈ segs` matches `(s.h, caseOfNat s.j, (s.i/32, s.k/32), t0, t1)` and
`s` is in `tree` with `gi ∈ [s.gLo, s.gHi)`, then `SegMatchesSeries fp s gi seg`. -/
lemma SegTableSpec.unique_match {fam : Family} {d : Nat} {tree : BTree Series} {segs : List SegRow}
    (spec : SegTableSpec fam d tree segs) {sid gi : Nat} {s : Series} {seg : SegRow}
    (hg : BTree.getAt d tree sid = some s) (hlo : s.gLo ≤ gi) (hhi : gi < s.gHi)
    (hseg : seg ∈ segs)
    (hm : seg.matchesKey s.h (caseOfNat s.j) ((s.i : ℝ) / 32, (s.k : ℝ) / 32)
      (gridTau gi * 500000) (gridTau (gi + 1) * 500000)) :
    SegMatchesSeries (famP fam) s gi seg := by
  obtain ⟨seg', hseg', hm'⟩ := spec.series_to_seg sid s gi hg hlo hhi
  have hs := spec.series_valid sid s hg
  rcases hm with ⟨hh, hjlt, hrc, hkp, ht0, ht1⟩
  have hj : seg.j = s.j := by
    rw [segRow_roundedCase_eq] at hrc
    have := congrArg natOfCase hrc
    rwa [natOfCase_caseOfNat hjlt, natOfCase_caseOfNat hs.j_lt] at this
  have hik : seg.i = s.i ∧ seg.k = s.k := by
    simp only [SegRow.kPair, countDenom, Prod.mk.injEq] at hkp
    constructor
    · have : (seg.i : ℝ) = (s.i : ℝ) := by push_cast at hkp; linarith [hkp.1]
      exact_mod_cast this
    · have : (seg.k : ℝ) = (s.k : ℝ) := by push_cast at hkp; linarith [hkp.2]
      exact_mod_cast this
  have hkey : seg.key = seg'.key := by
    simp [SegRow.key, hh, hj, hik.1, hik.2, ht0, ht1,
      hm'.h_eq, hm'.j_eq, hm'.i_eq, hm'.k_eq, hm'.t0_eq, hm'.t1_eq]
  have heq : seg = seg' := by
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hseg
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hseg'
    have hinj := List.nodup_iff_injective_getElem.mp spec.keys_nodup
    have hab : (⟨a, by simp [ha]⟩ : Fin (segs.map SegRow.key).length) = ⟨b, by simp [hb]⟩ := by
      apply hinj; simpa [List.getElem_map] using hkey
    simp [Fin.mk.inj hab]
  exact heq ▸ hm'

/-- Conjunct (2) of `S_clm_v4` from `SegTableSpec`. -/
lemma SegTableSpec.all_segs_valid {fam : Family} {d : Nat} {tree : BTree Series} {segs : List SegRow}
    (spec : SegTableSpec fam d tree segs) :
    ∀ seg ∈ segs,
      seg.j < 4 ∧
      IsCommonGridSeg seg.t0 seg.t1 ∧
      ValidAuxAllowance seg.feeReal ∧
      (seg.t0 = 0 → seg.j = 0 ∧ seg.p0 = 0) ∧
      countDenom ≤ seg.i ∧
      (seg.j = 3 ∨ countDenom ≤ seg.k) ∧
      (Nat.ceil ((seg.k : ℝ) / (countDenom : ℝ)) : ℝ) ≤ (seg.i : ℝ) / (countDenom : ℝ) ∧
      ∀ t ∈ Set.Icc seg.tLoReal seg.tHiReal,
        0 < roundedH fam.triple.g fam.triple.ν fam.triple.wbar seg.roundedCase seg.kPair t ∧
        ValidAuxPrice t (seg.priceAt t) ∧
        ∀ w ∈ roundedRList fam.triple.g fam.triple.ν fam.triple.wbar seg.roundedCase seg.kPair t,
          0 ≤ w := by
  intro seg hseg
  obtain ⟨sid, s, gi, hg, hm⟩ := spec.seg_to_series seg hseg
  have hs := spec.series_valid sid s hg
  refine ⟨hm.j_eq ▸ hs.j_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm.t0_eq, hm.t1_eq]; exact isCommonGridSeg_of_lt hm.gi_lt
  · unfold ValidAuxAllowance SegRow.feeReal spendDenom; positivity
  · intro ht0
    have hgt0 : gridTau gi = 0 := by have := hm.t0_eq.symm.trans ht0; omega
    have hgi0 : gi = 0 := by
      by_contra hne
      have := gridTau_strictMono (Nat.pos_of_ne_zero hne)
      omega
    have hglo0 : s.gLo = 0 := by have := hm.gi_lo; omega
    obtain ⟨hj0, hp00⟩ := hs.zero_ok hglo0
    exact ⟨hm.j_eq.trans hj0, by rw [← hm.p0_eq, hgi0, hp00]⟩
  · change 32 ≤ seg.i; rw [hm.i_eq]; exact hs.i_ge
  · change seg.j = 3 ∨ 32 ≤ seg.k; rw [hm.j_eq, hm.k_eq]; exact hs.k_ge
  · change (Nat.ceil ((seg.k : ℝ) / (32 : Nat)) : ℝ) ≤ (seg.i : ℝ) / (32 : Nat)
    push_cast
    rw [nat_ceil_div_32, hm.k_eq, hm.i_eq]
    have : (((s.k + 31) / 32 * 32 : Nat) : ℝ) ≤ (s.i : ℝ) := by exact_mod_cast hs.ceil_le
    push_cast at this
    linarith
  · intro t ⟨ht0, ht1⟩
    have hτlt : gridTau gi < gridTau (gi + 1) := gridTau_strictMono (Nat.lt_succ_self gi)
    have htlt : gridTau gi * 500000 < gridTau (gi + 1) * 500000 := by omega
    have ht0' : ((gridTau gi * 500000 : Nat) : ℝ) / 10 ^ 8 ≤ t := by
      rwa [SegRow.tLoReal, hm.t0_eq, show (spendDenom : ℝ) = 10 ^ 8 by norm_num [spendDenom]] at ht0
    have ht1' : t ≤ ((gridTau (gi + 1) * 500000 : Nat) : ℝ) / 10 ^ 8 := by
      rwa [SegRow.tHiReal, hm.t1_eq, show (spendDenom : ℝ) = 10 ^ 8 by norm_num [spendDenom]] at ht1
    have hlo_t : (gridTau s.gLo : ℝ) / 200 ≤ t := by
      have h1 : (gridTau s.gLo : ℝ) ≤ (gridTau gi : ℝ) := by exact_mod_cast gridTau_mono hm.gi_lo
      push_cast at ht0'; linarith
    have hhi_t : t ≤ (gridTau s.gHi : ℝ) / 200 := by
      have h1 : (gridTau (gi + 1) : ℝ) ≤ (gridTau s.gHi : ℝ) := by
        exact_mod_cast gridTau_mono (by have := hm.gi_hi; omega)
      push_cast at ht1'; linarith
    obtain ⟨hHpos, hrnn⟩ := roundedRList_valid fam hs.j_lt (by have := hs.i_ge; omega)
      (gridTau_mono hs.gLo_lt.le) (gridTau_le_132 hs.gHi_le) hs.rv_lo hs.rv_hi hlo_t hhi_t
    have hrc : seg.roundedCase = caseOfNat s.j := by rw [segRow_roundedCase_eq, hm.j_eq]
    have hkp : seg.kPair = ((s.i : ℝ) / 32, (s.k : ℝ) / 32) := by
      simp [SegRow.kPair, countDenom, hm.i_eq, hm.k_eq]
    refine ⟨hrc ▸ hkp ▸ hHpos, ?_, hrc ▸ hkp ▸ hrnn⟩
    unfold ValidAuxPrice
    have hpi := seg_priceAt_interp seg hm.t0_eq hm.t1_eq htlt t
    dsimp only at hpi
    have hdiff : (0 : ℝ) < ((gridTau (gi + 1) * 500000 : Nat) : ℝ) / 10 ^ 8 -
        ((gridTau gi * 500000 : Nat) : ℝ) / 10 ^ 8 := by
      have : ((gridTau gi * 500000 : Nat) : ℝ) < ((gridTau (gi + 1) * 500000 : Nat) : ℝ) := by
        exact_mod_cast htlt
      linarith
    set lam : ℝ := (t - ((gridTau gi * 500000 : Nat) : ℝ) / 10 ^ 8) /
      (((gridTau (gi + 1) * 500000 : Nat) : ℝ) / 10 ^ 8 - ((gridTau gi * 500000 : Nat) : ℝ) / 10 ^ 8)
    have hl0 : 0 ≤ lam := div_nonneg (by linarith) hdiff.le
    have hl1 : 0 ≤ 1 - lam := by
      have : lam ≤ 1 := (div_le_one hdiff).mpr (by linarith); linarith
    have ht_eq : (1 - lam) * (gridTau gi : ℝ) + lam * (gridTau (gi + 1) : ℝ) = 200 * t := by
      have h1 : t = (1 - lam) * (((gridTau gi * 500000 : Nat) : ℝ) / 10 ^ 8) +
          lam * (((gridTau (gi + 1) * 500000 : Nat) : ℝ) / 10 ^ 8) :=
        affine_interp_eq (by linarith only [hdiff])
      rw [h1]; push_cast; ring
    obtain ⟨hp0_le, hp1_le⟩ := hs.price_le gi hm.gi_lo hm.gi_hi
    rw [hm.p0_eq] at hp0_le
    rw [hm.p1_eq] at hp1_le
    have hp0r : 132 * (seg.p0 : ℝ) ≤ (gridTau gi : ℝ) * 10 ^ 12 := by exact_mod_cast hp0_le
    have hp1r : 132 * (seg.p1 : ℝ) ≤ (gridTau (gi + 1) : ℝ) * 10 ^ 12 := by exact_mod_cast hp1_le
    rw [hpi]
    constructor
    · positivity
    · have hM : sec7M = 66 / 100 := by simp [sec7M, sec7MQ]
      rw [hM]
      have hc0 := mul_le_mul_of_nonneg_left hp0r hl1
      have hc1 := mul_le_mul_of_nonneg_left hp1r hl0
      linarith

end UL.Proof_clm_v4
