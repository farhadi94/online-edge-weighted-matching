import UL.Proof.clm_v5.SoundBridge
import UL.Proof.clm_v5.SoundAux
import UL.Proof.clm_v5.SoundBox
import UL.Proof.clm_v5.BridgeSort
set_option autoImplicit false

/-!
# The port builds exactly the laws of the certificate

* `checkRecord_data`: a successful `checkRecord` builds the law `auxLawQ` and verifies it, and the
  record assertions give `AuxRowOK`;
* `checkFixedBox_data`: a successful `checkFixedBox` builds every law of `boxLawsQ` and verifies it.

Integer widths are in units `1/(E K)`, selection probabilities in `1/E`, prices in `1/P`.
-/

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace BD

theorem etaQ_etaOf (z : Int) : etaQ (etaOf z) = etaOfHi (qE z) := by
  unfold etaOf etaOfHi qE
  have c1 : (z : ℚ) / 100000000 ≤ 2 / 100 ↔ z ≤ 2000000 := by
    rw [div_le_iff₀ (by norm_num)]; norm_num; exact_mod_cast Iff.rfl
  have c2 : (z : ℚ) / 100000000 ≤ 5 / 100 ↔ z ≤ 5000000 := by
    rw [div_le_iff₀ (by norm_num)]; norm_num; exact_mod_cast Iff.rfl
  have c3 : (z : ℚ) / 100000000 ≤ 8 / 100 ↔ z ≤ 8000000 := by
    rw [div_le_iff₀ (by norm_num)]; norm_num; exact_mod_cast Iff.rfl
  simp only [c1, c2, c3]
  split_ifs <;> simp [etaQ]

/-! ## Records -/

/-- The `s`-th non-leading integer width of a record. -/
def recEntry (r : Record) (small : Bool) (s : ℕ) : Width :=
  (((if small then 30 else 23) * min 32 (disp (r.i - 32 * (s : Int))) +
      (100 - (if small then 30 else 23)) * min 32 (disp (r.k - 32 * (s : Int)))) * r.scalar small r.a,
   ((if small then 30 else 23) * min 32 (disp (r.i - 32 * (s : Int))) +
      (100 - (if small then 30 else 23)) * min 32 (disp (r.k - 32 * (s : Int)))) * r.scalar small r.b)

theorem foldl_widths (e : ℕ → Width) (l : List ℕ) (p : Width) (t : List Width) :
    (l.foldl (fun (ws : Array Width) s =>
      (ws.set! 0 (ws[0]!.1 - (e s).1, ws[0]!.2 - (e s).2)).push (e s)) (p :: t).toArray).toList =
      (p.1 - ((l.map e).map Prod.fst).sum, p.2 - ((l.map e).map Prod.snd).sum) :: (t ++ l.map e) := by
  induction l generalizing p t with
  | nil => simp
  | cons s l ih =>
    rw [List.foldl_cons]
    have : (((p :: t).toArray.set! 0 ((p :: t).toArray[0]!.1 - (e s).1, (p :: t).toArray[0]!.2 - (e s).2)).push (e s))
        = ((p.1 - (e s).1, p.2 - (e s).2) :: (t ++ [e s])).toArray := by
      simp
    rw [this, ih]
    simp [sub_sub]

theorem record_widths_toList (r : Record) (small : Bool) :
    (r.widths small).toList =
      let l := (List.range' 1 ((r.i - 1) / 32).toNat).map (recEntry r small)
      ((E - r.a) * r.unitK small - (l.map Prod.fst).sum,
        (E - r.b) * r.unitK small - (l.map Prod.snd).sum) :: l := by
  have h := foldl_widths (recEntry r small) (List.range' 1 ((r.i - 1) / 32).toNat)
    ((E - r.a) * r.unitK small, (E - r.b) * r.unitK small) []
  simp only [List.nil_append] at h
  rw [← h]
  unfold Record.widths
  simp only [Std.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, Std.Range.size,
    Nat.add_sub_cancel, Nat.div_one, bind_pure_comp, map_pure]
  rfl

theorem toRecord_unitK (small : Bool) (seg : ClmV5.AuxSeg) :
    (toRecord seg).unitK small =
      (auxK small (UL.Proof_clm_v5.caseIdx seg.case) seg.k0Num seg.k1Num : Int) := by
  rcases seg with ⟨_, c, i, k, _, _, _, _, _, _⟩
  cases c <;> cases small <;>
    simp [toRecord, Record.unitK, auxK, UL.ClmV5Check.caseIdx, UL.Proof_clm_v5.caseIdx] 

theorem toRecord_scalar (small : Bool) (seg : ClmV5.AuxSeg) (z : Int) :
    (((toRecord seg).scalar small z : Int) : ℚ) =
      100000000 * auxScalar small (UL.Proof_clm_v5.caseIdx seg.case) (qE z) := by
  rcases seg with ⟨_, c, i, k, _, _, _, _, _, _⟩
  cases c <;> cases small <;>
    simp [toRecord, Record.scalar, auxScalar, UL.ClmV5Check.caseIdx, UL.Proof_clm_v5.caseIdx, qE, E] <;>
    ring

theorem min_disp (i s : ℕ) : min (32 : Int) (disp ((i : Int) - 32 * (s : Int))) =
    ((min 32 (i - 32 * s) : ℕ) : Int) := by
  unfold disp; omega

theorem recEntry_fst (small : Bool) (seg : ClmV5.AuxSeg) (s : ℕ) :
    (((recEntry (toRecord seg) small s).1 : Int) : ℚ) =
      (auxMult small seg.k0Num seg.k1Num (32 * s) : ℚ) * (100000000 *
        auxScalar small (UL.Proof_clm_v5.caseIdx seg.case) (qE seg.t0Num)) ∧
    (((recEntry (toRecord seg) small s).2 : Int) : ℚ) =
      (auxMult small seg.k0Num seg.k1Num (32 * s) : ℚ) * (100000000 *
        auxScalar small (UL.Proof_clm_v5.caseIdx seg.case) (qE seg.t1Num)) := by
  rw [← toRecord_scalar, ← toRecord_scalar]
  have hm : (if small then (30 : Int) else 23) * min 32 (disp ((toRecord seg).i - 32 * (s : Int))) +
      (100 - (if small then 30 else 23)) * min 32 (disp ((toRecord seg).k - 32 * (s : Int))) =
      (auxMult small seg.k0Num seg.k1Num (32 * s) : ℕ) := by
    have e1 : (toRecord seg).i = (seg.k0Num : Int) := rfl
    have e2 : (toRecord seg).k = (seg.k1Num : Int) := rfl
    rw [e1, e2, min_disp, min_disp]
    unfold auxMult
    cases small <;> simp
  unfold recEntry
  rw [hm]
  constructor <;> push_cast <;> rfl

theorem recordOK (seg : ClmV5.AuxSeg) (h : (toRecord seg).ok = true) : AuxRowOK seg := by
  rcases seg with ⟨_, c, i, k, _, _, _, _, _, _⟩
  unfold Record.ok toRecord at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold AuxRowOK
  cases c <;> simp [UL.ClmV5Check.caseIdx] at h ⊢ <;> omega

theorem lawQ_aux (small : Bool) (seg : ClmV5.AuxSeg) (hK : 0 < (toRecord seg).unitK small)
    (law : Law) (h1 : law.lo = (toRecord seg).a) (h2 : law.hi = (toRecord seg).b)
    (h3 : law.K = (toRecord seg).unitK small) (h4 : law.p0 = (toRecord seg).pa)
    (h5 : law.p1 = (toRecord seg).pb) (h6 : law.rate = (toRecord seg).fee)
    (h7 : law.tilt = (toRecord seg).c) (h8 : law.eta = etaOf law.hi) :
    lawQ law ((toRecord seg).widths small).toList = auxLawQ small seg := by
  have hKQ : ((toRecord seg).unitK small : ℚ) ≠ 0 := by exact_mod_cast hK.ne'
  have hw : (lawQ law ((toRecord seg).widths small).toList).widths = (auxLawQ small seg).widths := by
    rw [auxLawQ_widths, auxTail_eq, record_widths_toList]
    have e1 : (auxLawQ small seg).lo = qE seg.t0Num := by unfold qE; rfl
    have e2 : (auxLawQ small seg).hi = qE seg.t1Num := by unfold qE; rfl
    have hc : ((((toRecord seg).i - 1) / 32).toNat) = (seg.k0Num - 1) / 32 := by
      have : (toRecord seg).i = (seg.k0Num : Int) := rfl
      rw [this]; omega
    have hent : ∀ s, (((recEntry (toRecord seg) small s).1 : ℚ) / (100000000 * (law.K : ℚ)),
        ((recEntry (toRecord seg) small s).2 : ℚ) / (100000000 * (law.K : ℚ))) =
        auxTailEntry small seg s := by
      intro s
      rw [(recEntry_fst small seg s).1, (recEntry_fst small seg s).2, h3]
      unfold auxTailEntry
      have hK' := toRecord_unitK small seg
      have : (((auxK small (UL.Proof_clm_v5.caseIdx seg.case) seg.k0Num seg.k1Num : ℕ) : ℚ)) =
          ((toRecord seg).unitK small : ℚ) := by rw [hK']; push_cast; rfl
      rw [this, e1, e2]
      ext <;> simp only <;> field_simp
    rw [hc]
    unfold lawQ
    simp only [List.map_cons, List.map_map]
    congr 1
    · rw [e1, e2, h3]
      have hs1 : ∀ l : List ℕ, ((l.map (Prod.fst ∘ recEntry (toRecord seg) small)).sum : ℚ) =
          (100000000 * (law.K : ℚ)) * (l.map (Prod.fst ∘ auxTailEntry small seg)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons s l ih =>
          simp only [List.map_cons, List.sum_cons, Function.comp, Int.cast_add] at ih ⊢
          rw [ih, ← hent, h3]; field_simp
      have hs2 : ∀ l : List ℕ, ((l.map (Prod.snd ∘ recEntry (toRecord seg) small)).sum : ℚ) =
          (100000000 * (law.K : ℚ)) * (l.map (Prod.snd ∘ auxTailEntry small seg)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons s l ih =>
          simp only [List.map_cons, List.sum_cons, Function.comp, Int.cast_add] at ih ⊢
          rw [ih, ← hent, h3]; field_simp
      have ea : (toRecord seg).a = (seg.t0Num : Int) := rfl
      have eb : (toRecord seg).b = (seg.t1Num : Int) := rfl
      ext
      · simp only [Int.cast_sub, Int.cast_mul]
        rw [hs1, h3, ea]; unfold qE E; push_cast; field_simp
      · simp only [Int.cast_sub, Int.cast_mul]
        rw [hs2, h3, eb]; unfold qE E; push_cast; field_simp
    · apply List.map_congr_left
      intro s _
      exact hent s
  have hlo : (lawQ law ((toRecord seg).widths small).toList).lo = (auxLawQ small seg).lo := by
    change qE law.lo = _; rw [h1]; unfold qE; rfl
  have hhi : (lawQ law ((toRecord seg).widths small).toList).hi = (auxLawQ small seg).hi := by
    change qE law.hi = _; rw [h2]; unfold qE; rfl
  have hp0 : (lawQ law ((toRecord seg).widths small).toList).p0 = (auxLawQ small seg).p0 := by
    change qP law.p0 = _; rw [h4]; unfold qP; rfl
  have hp1 : (lawQ law ((toRecord seg).widths small).toList).p1 = (auxLawQ small seg).p1 := by
    change qP law.p1 = _; rw [h5]; unfold qP; rfl
  have hfee : (lawQ law ((toRecord seg).widths small).toList).fee = (auxLawQ small seg).fee := by
    change qE law.rate = _; rw [h6]; unfold qE; rfl
  have htilt : (lawQ law ((toRecord seg).widths small).toList).tilt = (auxLawQ small seg).tilt := by
    change (law.tilt : ℚ) / 100 = _; rw [h7]; rfl
  have heta : (lawQ law ((toRecord seg).widths small).toList).eta = (auxLawQ small seg).eta := by
    change etaQ law.eta = etaOfHi (auxLawQ small seg).hi; rw [h8, etaQ_etaOf, ← hhi]; rfl
  generalize lawQ law ((toRecord seg).widths small).toList = A at *
  generalize auxLawQ small seg = B at *
  cases A; cases B; simp_all

end BD

/-- 1. A successful record check builds exactly the auxiliary law `auxLawQ` and verifies it. -/
theorem checkRecord_data (small : Bool) (seg : ClmV5.AuxSeg) (grid : Nat)
    (h : checkRecord paperCtx (toRecord seg) grid small = true) :
    AuxRowOK seg ∧ ∃ law : Law,
      buildLaw paperCtx (toRecord seg).a (toRecord seg).b ((toRecord seg).unitK small)
        (toRecord seg).pa (toRecord seg).pb (toRecord seg).fee (toRecord seg).c
        ((toRecord seg).widths small) grid = some law ∧
      verifyLaw paperCtx law = true ∧
      (law.lo = (toRecord seg).a → law.hi = (toRecord seg).b →
        law.K = (toRecord seg).unitK small → law.p0 = (toRecord seg).pa →
        law.p1 = (toRecord seg).pb → law.rate = (toRecord seg).fee →
        law.tilt = (toRecord seg).c → law.eta = etaOf law.hi →
        lawQ law ((toRecord seg).widths small).toList = auxLawQ small seg) := by
  unfold checkRecord at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hok, -⟩, h⟩ := h
  have hrow := BD.recordOK seg hok
  refine ⟨hrow, ?_⟩
  split at h
  · rename_i law hl
    refine ⟨law, hl, h, fun h1 h2 h3 h4 h5 h6 h7 h8 =>
      BD.lawQ_aux small seg ?_ law h1 h2 h3 h4 h5 h6 h7 h8⟩
    rw [BD.toRecord_unitK]
    have h32 := hrow.1
    have : 0 < auxK small (UL.Proof_clm_v5.caseIdx seg.case) seg.k0Num seg.k1Num := by
      unfold auxK
      cases small <;> simp only [if_true, if_false, Bool.false_eq_true] <;> split_ifs <;> omega
    exact_mod_cast this
  · cases h

/-! ## Fixed boxes -/

namespace BD

/-- Every field of the rational box is the integer field divided by `E`. -/
structure BoxEq (b : ClmV3.FixedBox) (bx : Box) : Prop where
  h : b.h = qE bx.h
  H : b.H = qE bx.H
  Hlo : b.H_minus = qE bx.Hlo
  l : b.l = qE bx.l
  m : b.m = qE bx.m
  U : b.U = qE bx.U
  V : b.V = qE bx.V
  al : b.alpha = qE bx.al
  be : b.beta = qE bx.be

theorem scaleE_eq {q : ℚ} {z : Int} (h : scaleE q = some z) : q = qE z := by
  unfold scaleE at h
  simp only [beq_iff_eq] at h
  split_ifs at h with hd
  have hz : (q * 100000000).num = z := by simpa using h
  have := Rat.coe_int_num_of_den_eq_one hd
  rw [hz] at this
  unfold qE
  rw [this]; norm_num

theorem toBox_eq {b : ClmV3.FixedBox} {bx : Box} (h : toBox b = some bx) : BoxEq b bx := by
  unfold toBox at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨_, h1, _, h2, _, h3, _, h4, _, h5, _, h6, _, h7, _, h8, _, h9, rfl⟩ := h
  exact ⟨scaleE_eq h1, scaleE_eq h2, scaleE_eq h3, scaleE_eq h4, scaleE_eq h5, scaleE_eq h6,
    scaleE_eq h7, scaleE_eq h8, scaleE_eq h9⟩

/-! ### Casts through `qE` -/

theorem qE_inj {x y : Int} : qE x = qE y ↔ x = y := by
  unfold qE
  rw [div_left_inj' (by norm_num)]; exact Int.cast_inj

theorem qE_le {x y : Int} : qE x ≤ qE y ↔ x ≤ y := by
  unfold qE
  rw [div_le_div_iff_of_pos_right (by norm_num)]; exact Int.cast_le

theorem qE_lt {x y : Int} : qE x < qE y ↔ x < y := by
  unfold qE
  rw [div_lt_div_iff_of_pos_right (by norm_num)]; exact Int.cast_lt

theorem qE_mono : Monotone qE := fun _ _ h => qE_le.2 h

theorem qE_zero : qE 0 = 0 := by unfold qE; simp
theorem qE_E : qE E = 1 := by unfold qE E; norm_num
theorem qE_sub (x y : Int) : qE (x - y) = qE x - qE y := by unfold qE; push_cast; ring
theorem qE_add (x y : Int) : qE (x + y) = qE x + qE y := by unfold qE; push_cast; ring
theorem qE_mul (x y : Int) : qE (x * y) = x * qE y := by unfold qE; push_cast; ring
theorem qE_min (x y : Int) : qE (min x y) = min (qE x) (qE y) := qE_mono.map_min
theorem qE_max (x y : Int) : qE (max x y) = max (qE x) (qE y) := qE_mono.map_max
theorem qE_disp (x : Int) : qE (disp x) = max (qE x) 0 := by
  unfold disp; rw [qE_max, qE_zero, max_comm]

/-! ### The partial sums -/

/-- `D_k(t)` in integers, `0` at `k = 0`. -/
def PI (bx : Box) (t : Int) (k : ℕ) : Int := if k = 0 then 0 else bx.partial t k

theorem PI_cast {b : ClmV3.FixedBox} {bx : Box} (hb : BoxEq b bx) (t : Int) (k : ℕ) :
    boxPartial b (qE t) k = qE (PI bx t k) := by
  unfold boxPartial PI
  split_ifs
  · exact qE_zero.symm
  · unfold Box.partial
    simp only [qE_min, qE_sub, qE_add, qE_mul, qE_disp, qE_E, hb.h, hb.H, hb.U, hb.V]
    push_cast; rfl

theorem PI_le (bx : Box) (t : Int) (k : ℕ) (hk : k ≠ 0) : PI bx t k ≤ E - t := by
  unfold PI; rw [if_neg hk]; exact min_le_left _ _

theorem PI_mono (bx : Box) (hh : 0 ≤ bx.h) (hH : 0 ≤ bx.H) (t : Int) (m k : ℕ) (hm : m ≠ 0)
    (hmk : m ≤ k) : PI bx t m ≤ PI bx t k := by
  unfold PI; rw [if_neg hm, if_neg (by omega)]
  have hc : (m : Int) ≤ k := by exact_mod_cast hmk
  have h1 := mul_le_mul_of_nonneg_right hc hh
  have h2 := mul_le_mul_of_nonneg_right hc hH
  exact min_le_min le_rfl (min_le_min (by omega) (by omega))

/-- The integer increments. -/
def incZ (bx : Box) (a b : Int) (k : ℕ) : Width :=
  (PI bx a (k + 1) - PI bx a k, PI bx b (k + 1) - PI bx b k)

def varyF (l : List Width) : List Width := l.filter (fun w => decide (w.1 ≠ w.2))
def constF (l : List Width) : List Width := l.filter (fun w => decide (w.1 = w.2 ∧ w.1 ≠ 0))

theorem boxWidths_spec (bx : Box) (a b : Int) :
    ∀ (fuel n : ℕ) (w0 : Width) (rest : List Width) (res : Array Width),
      UL.ClmV5Check.boxWidths bx a b fuel ((n : Int) + 1) (PI bx a n) (PI bx b n) (w0 :: rest).toArray
        = some res →
      ∃ (m : ℕ) (h : Width), n ≤ m ∧ (m = n ∨ m < 370) ∧ PI bx a m = E - a ∧ PI bx b m = E - b ∧
        res.toList = h :: (rest ++ constF ((List.range' n (m - n)).map (incZ bx a b))) ∧
        ((w0.1 = 0 ∧ varyF ((List.range' n (m - n)).map (incZ bx a b)) = [h]) ∨
          (varyF ((List.range' n (m - n)).map (incZ bx a b)) = [] ∧ h = w0)) := by
  intro fuel
  induction fuel with
  | zero => intro n w0 rest res h; simp [UL.ClmV5Check.boxWidths] at h
  | succ fuel ih =>
    intro n w0 rest res h
    rw [UL.ClmV5Check.boxWidths] at h
    split_ifs at h with hstop hNB
    · simp only [Bool.and_eq_true, beq_iff_eq] at hstop
      refine ⟨n, w0, le_rfl, Or.inl rfl, hstop.1, hstop.2, ?_, Or.inr ⟨?_, rfl⟩⟩
      · rw [← Option.some.inj h]; simp [constF]
      · simp [varyF]
    · have hn : n + 1 < 370 := by
        have : ¬ ((n : Int) + 1 ≥ (370 : ℕ)) := hNB
        push_cast at this; omega
      have ea : bx.partial a ((n : Int) + 1) = PI bx a (n + 1) := by
        unfold PI; rw [if_neg (Nat.succ_ne_zero n)]; push_cast; rfl
      have eb : bx.partial b ((n : Int) + 1) = PI bx b (n + 1) := by
        unfold PI; rw [if_neg (Nat.succ_ne_zero n)]; push_cast; rfl
      have ej : (n : Int) + 1 + 1 = ((n + 1 : ℕ) : Int) + 1 := by push_cast; ring
      simp only [ea, eb, ej] at h
      -- common step
      have hrange : ∀ m, n + 1 ≤ m → List.range' n (m - n) = n :: List.range' (n + 1) (m - (n + 1)) := by
        intro m hm
        obtain ⟨k, hk⟩ : ∃ k, m - n = k + 1 := ⟨m - n - 1, by omega⟩
        rw [hk, List.range'_succ]; congr 2; omega
      split_ifs at h with hpq hne hset hp0
      · -- varying
        simp only [Bool.and_eq_true, beq_iff_eq] at hset
        have hw0 : w0.1 = 0 := by simpa using hset.1
        have harr : ((w0 :: rest).toArray.set! 0
            (PI bx a (n + 1) - PI bx a n, PI bx b (n + 1) - PI bx b n)) =
            (incZ bx a b n :: rest).toArray := by simp [incZ]
        rw [harr] at h
        obtain ⟨m, hd, hm, hm', hA, hB, hres, hor⟩ := ih (n + 1) _ _ _ h
        have hvne : (incZ bx a b n).1 ≠ (incZ bx a b n).2 := by simpa [incZ] using hne
        have hpos : (incZ bx a b n).1 ≠ 0 := by
          simp only [Bool.not_eq_true', Bool.and_eq_true,
            decide_eq_true_eq, Bool.not_eq_false] at hpq
          simp only [incZ] at hvne ⊢; omega
        rcases hor with ⟨h0, -⟩ | ⟨hv, hhd⟩
        · exact absurd h0 hpos
        · refine ⟨m, hd, by omega, by omega, hA, hB, ?_, Or.inl ⟨hw0, ?_⟩⟩
          · rw [hres, hrange m hm]
            simp [constF, hvne]
          · rw [hrange m hm, hhd]
            simp only [List.map_cons, varyF, List.filter_cons]
            rw [if_pos (by simpa using hvne)]
            unfold varyF at hv; rw [hv]
      · -- constant, nonzero
        have hceq : (incZ bx a b n).1 = (incZ bx a b n).2 := by simpa [incZ] using hne
        have hpos : (incZ bx a b n).1 ≠ 0 := by simpa [incZ] using hp0
        have harr : ((w0 :: rest).toArray.push
            (PI bx a (n + 1) - PI bx a n, PI bx b (n + 1) - PI bx b n)) =
            (w0 :: (rest ++ [incZ bx a b n])).toArray := by simp [incZ]
        rw [harr] at h
        obtain ⟨m, hd, hm, hm', hA, hB, hres, hor⟩ := ih (n + 1) _ _ _ h
        have hvf : varyF ((List.range' n (m - n)).map (incZ bx a b)) =
            varyF ((List.range' (n + 1) (m - (n + 1))).map (incZ bx a b)) := by
          rw [hrange m hm]; simp [varyF, hceq]
        have hcf : constF ((List.range' n (m - n)).map (incZ bx a b)) = incZ bx a b n ::
            constF ((List.range' (n + 1) (m - (n + 1))).map (incZ bx a b)) := by
          rw [hrange m hm]
          simp only [List.map_cons, constF, List.filter_cons]
          rw [if_pos (by simpa using ⟨hceq, hpos⟩)]
        refine ⟨m, hd, by omega, by omega, hA, hB, ?_, ?_⟩
        · rw [hres, hcf]; simp
        · rw [hvf]; exact hor
      · have hceq : (incZ bx a b n).1 = (incZ bx a b n).2 := by simpa [incZ] using hne
        have hpos : (incZ bx a b n).1 = 0 := by simpa [incZ] using hp0
        obtain ⟨m, hd, hm, hm', hA, hB, hres, hor⟩ := ih (n + 1) _ _ _ h
        have hvf : varyF ((List.range' n (m - n)).map (incZ bx a b)) =
            varyF ((List.range' (n + 1) (m - (n + 1))).map (incZ bx a b)) := by
          rw [hrange m hm]; simp [varyF, hceq]
        have hcf : constF ((List.range' n (m - n)).map (incZ bx a b)) =
            constF ((List.range' (n + 1) (m - (n + 1))).map (incZ bx a b)) := by
          rw [hrange m hm]
          simp [constF, hpos]
        refine ⟨m, hd, by omega, by omega, hA, hB, ?_, ?_⟩
        · rw [hres, hcf]
        · rw [hvf]; exact hor

/-- The widths of the port are the rational widths of `SoundSpec`. -/
theorem boxWidths_toList {b : ClmV3.FixedBox} {bx : Box} (hb : BoxEq b bx) (hh : 0 ≤ bx.h)
    (hH : 0 ≤ bx.H) (a c : Int) (r : Array Width)
    (h : UL.ClmV5Check.boxWidths bx a c (NB + 2) 1 0 0 #[(0, 0)] = some r) (h0 : r[0]!.1 ≠ 0) :
    r.toList.map (fun w => ((w.1 : ℚ) / (100000000 * ((1 : Int) : ℚ)),
      (w.2 : ℚ) / (100000000 * ((1 : Int) : ℚ)))) =
      UL.Proof_clm_v5.boxWidths b (qE a) (qE c) := by
  obtain ⟨m, hd, -, hm', hA, hB, hres, hor⟩ := boxWidths_spec bx a c (NB + 2) 0 (0, 0) [] r h
  simp only [Nat.sub_zero, ← List.range_eq_range', List.nil_append] at hres hor
  have hr0 : r[0]! = hd := by
    have : r = r.toList.toArray := by simp
    rw [this, hres]; simp
  have hv : varyF ((List.range m).map (incZ bx a c)) = [hd] := by
    rcases hor with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · rw [hr0, h] at h0; exact absurd rfl h0
  have hm0 : m ≠ 0 := by rintro rfl; simp [varyF] at hv
  have hmle : m ≤ 370 := by omega
  have hzero : ∀ k, m ≤ k → incZ bx a c k = (0, 0) := by
    intro k hk
    have key : ∀ t, PI bx t m = E - t → ∀ k, m ≤ k → PI bx t k = E - t := fun t ht k hk =>
      le_antisymm (PI_le bx t k (by omega)) (ht ▸ PI_mono bx hh hH t m k hm0 hk)
    unfold incZ
    rw [key a hA k hk, key a hA (k + 1) (by omega), key c hB k hk, key c hB (k + 1) (by omega)]
    simp
  have hl : (List.range 370).map (incZ bx a c) =
      (List.range m).map (incZ bx a c) ++ List.replicate (370 - m) (0, 0) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmle
    rw [hd, List.range_add, List.map_append, List.map_map, Nat.add_sub_cancel_left]
    congr 1
    rw [List.eq_replicate_iff]
    refine ⟨by simp, ?_⟩
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact hzero _ (Nat.le_add_right _ _)
  have hv' : varyF ((List.range 370).map (incZ bx a c)) = [hd] := by
    rw [hl]; unfold varyF at hv ⊢; rw [List.filter_append, hv]; simp
  have hc' : constF ((List.range 370).map (incZ bx a c)) = constF ((List.range m).map (incZ bx a c)) := by
    rw [hl]; unfold constF; rw [List.filter_append]; simp
  have hfin : r.toList = varyF ((List.range 370).map (incZ bx a c)) ++
      constF ((List.range 370).map (incZ bx a c)) := by
    rw [hv', hc', hres]; rfl
  have hq : ∀ z : Int, (z : ℚ) / (100000000 * ((1 : Int) : ℚ)) = qE z := by
    intro z; unfold qE; simp
  have hinc : SB.incs b (qE a) (qE c) =
      ((List.range 370).map (incZ bx a c)).map (fun w => (qE w.1, qE w.2)) := by
    unfold SB.incs
    rw [List.map_map]
    apply List.map_congr_left
    intro k _
    unfold SB.incPair
    simp only [Function.comp, incZ, PI_cast hb, qE_sub]
  simp only [hq]
  rw [hfin, SB.boxWidths_eq, hinc, List.map_append]
  unfold varyF constF
  generalize (List.range 370).map (incZ bx a c) = l
  congr 1
  · rw [List.filter_map]; congr 1
    apply List.filter_congr; intro w _; simp [qE_inj]
  · rw [List.filter_map]; congr 1
    apply List.filter_congr; intro w _
    have : qE w.1 = 0 ↔ w.1 = 0 := by rw [← qE_zero, qE_inj]
    simp [qE_inj, this]

/-! ### Prices -/

theorem up_ceil (a b : Int) (hb : 0 < b) : up a b = ⌈(a : ℚ) / b⌉ := by
  have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
  symm
  rw [Int.ceil_eq_iff, lt_div_iff₀ hbQ, div_le_iff₀ hbQ]
  unfold up
  have h1 := Int.emod_add_mul_ediv (a + (b - 1)) b
  have h2 := Int.emod_nonneg (a + (b - 1)) hb.ne'
  have h3 := Int.emod_lt_of_pos (a + (b - 1)) hb
  set q := (a + (b - 1)) / b
  have h4 : (q - 1) * b < a := by nlinarith
  have h5 : a ≤ q * b := by nlinarith
  exact ⟨by exact_mod_cast h4, by exact_mod_cast h5⟩

theorem box_p_eq {b : ClmV3.FixedBox} {bx : Box} (hb : BoxEq b bx) (t p : Int)
    (h : bx.p t = some p) : qP p = roundUp12Q (boxPriceQ b (qE t)) := by
  unfold Box.p at h
  simp only at h
  split_ifs at h
  have h' := (Option.some.inj h).symm
  rw [up_ceil _ _ (by unfold E; norm_num)] at h'
  unfold qP roundUp12Q PQ
  rw [h']
  congr 3
  unfold boxPriceQ
  rw [hb.h, hb.al, hb.be, hb.l, hb.m, hb.Hlo]
  simp only [← qE_sub, ← qE_disp]
  have hz : ∀ u v : ℚ, max u v * 1000000000000 = max (v * 1000000000000) (u * 1000000000000) := by
    intro u v; rw [max_comm, max_mul_of_nonneg _ _ (by norm_num)]
  rw [hz]
  push_cast
  rw [max_mul_of_nonneg _ _ (by unfold P; norm_num), ← max_div_div_right (by unfold E; norm_num)]
  congr 1
  · unfold qE E P; push_cast; ring
  · unfold qE E P low; push_cast; ring

/-! ### The grid -/

def addG (top : Int) (g : Array Int) (v : Int) : Array Int := if 0 < v && v < top then g.push v else g

theorem mem_addG (top : Int) (g : Array Int) (v x : Int) :
    x ∈ addG top g v ↔ x ∈ g ∨ (x = v ∧ 0 < x ∧ x < top) := by
  unfold addG
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Array.mem_push]
    constructor
    · rintro (h1 | rfl)
      · exact Or.inl h1
      · exact Or.inr ⟨rfl, h⟩
    · rintro (h1 | ⟨h1, -⟩)
      · exact Or.inl h1
      · exact Or.inr h1
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    constructor
    · exact Or.inl
    · rintro (h1 | ⟨rfl, h1⟩)
      · exact h1
      · exact absurd h1 h

def gridStep (bx : Box) (top : Int) (g : Array Int) (jj : ℕ) : Array Int :=
  if (jj : Int) * bx.h < E then
    addG top (addG top (addG top g (E - jj * bx.h - bx.U)) (E - jj * bx.H - bx.V))
      ((jj + 1) * bx.h + bx.U - jj * bx.H - bx.V)
  else g

def gridCand (bx : Box) (j : ℕ) (x : Int) : Prop :=
  x = E - j * bx.h - bx.U ∨ x = E - j * bx.H - bx.V ∨ x = (j + 1) * bx.h + bx.U - j * bx.H - bx.V

theorem mem_gridFold (bx : Box) (top : Int) (l : List ℕ) (g : Array Int) (x : Int) :
    x ∈ l.foldl (gridStep bx top) g ↔
      x ∈ g ∨ ((∃ j ∈ l, (j : Int) * bx.h < E ∧ gridCand bx j x) ∧ 0 < x ∧ x < top) := by
  induction l generalizing g with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons, ih]
    have hs : x ∈ gridStep bx top g j ↔
        x ∈ g ∨ (((j : Int) * bx.h < E ∧ gridCand bx j x) ∧ 0 < x ∧ x < top) := by
      unfold gridStep gridCand
      split_ifs with h
      · simp only [mem_addG]; tauto
      · simp only [h, false_and, or_false]
    rw [hs]
    simp only [List.exists_mem_cons_iff]
    tauto

def grid0 (bx : Box) (top : Int) : Array Int :=
  addG top (addG top (addG top (addG top (addG top (addG top #[0, top] bx.h) bx.H) bx.Hlo) 2000000)
    5000000) 8000000

def uniqStep (out : Array Int) (v : Int) : Array Int :=
  if out.isEmpty || out.back! != v then out.push v else out

def gridOf (bx : Box) (n : ℕ) : Array Int :=
  (((List.range' 1 n).foldl (gridStep bx bx.top) (grid0 bx bx.top)).qsort (· < ·)).toList.foldl
    uniqStep #[]

theorem gridOf_eq (bx : Box) (n : ℕ) : (Id.run do
    let top := bx.top
    let mut g : Array Int := #[0, top]
    let add := fun (g : Array Int) (v : Int) => if 0 < v && v < top then g.push v else g
    g := add g bx.h
    g := add g bx.H
    g := add g bx.Hlo
    g := add g 2000000
    g := add g 5000000
    g := add g 8000000
    for jj in [1:n + 1] do
      let j : Int := jj
      if j * bx.h < E then
        g := add g (E - j * bx.h - bx.U)
        g := add g (E - j * bx.H - bx.V)
        g := add g ((j + 1) * bx.h + bx.U - j * bx.H - bx.V)
    let sorted := g.qsort (· < ·)
    let mut out : Array Int := #[]
    for v in sorted do
      if out.isEmpty || out.back! != v then out := out.push v
    return out) = gridOf bx n := by
  have e1 : ∀ (g : Array Int) (l : List ℕ), (forIn l g (fun (jj : ℕ) (g : Array Int) =>
      if (jj : Int) * bx.h < E then
        (pure (ForInStep.yield (addG bx.top (addG bx.top (addG bx.top g (E - jj * bx.h - bx.U))
          (E - jj * bx.H - bx.V)) ((jj + 1) * bx.h + bx.U - jj * bx.H - bx.V))) : Id _)
      else pure (ForInStep.yield g)) : Id (Array Int)) = pure (l.foldl (gridStep bx bx.top) g) := by
    intro g l
    rw [← List.forIn_pure_yield_eq_foldl]
    congr 1
    funext jj g
    unfold gridStep; split_ifs <;> rfl
  have e2 : ∀ (g : Array Int), (forIn g #[] (fun v out =>
      if out.isEmpty || out.back! != v then
        (pure (ForInStep.yield (out.push v)) : Id _)
      else pure (ForInStep.yield out)) : Id (Array Int)) = pure (g.toList.foldl uniqStep #[]) := by
    intro g
    rw [← Array.forIn_toList, ← List.forIn_pure_yield_eq_foldl]
    congr 1
    funext v out
    unfold uniqStep; split_ifs <;> rfl
  have hsz : ([1:n + 1] : Std.Range).size = n := by simp [Std.Range.size]
  have h1 := e1 (grid0 bx bx.top) (List.range' 1 n)
  rw [← congrArg (fun k => List.range' 1 k 1) hsz,
    ← Std.Range.forIn_eq_forIn_range' [1:n + 1]] at h1
  simp only [hsz] at h1
  have h2 := e2 (((List.range' 1 n).foldl (gridStep bx bx.top) (grid0 bx bx.top)).qsort (· < ·))
  exact (congrArg (fun m : Id (Array Int) => Id.run (m >>= fun g =>
    forIn (g.qsort (· < ·)) #[] (fun v out =>
      if out.isEmpty || out.back! != v then
        (pure (ForInStep.yield (out.push v)) : Id _)
      else pure (ForInStep.yield out)))) h1).trans h2

theorem boxGrid_eq (bx : Box) : boxGrid bx = gridOf bx NB := gridOf_eq bx NB

/-- `unique` on a sorted list: strictly sorted, same elements. -/
theorem uniq_spec (l : List Int) : ∀ out : Array Int, out.toList.Pairwise (· < ·) →
    (∀ x ∈ out.toList, ∀ y ∈ l, x ≤ y) → l.Pairwise (· ≤ ·) →
    (l.foldl uniqStep out).toList.Pairwise (· < ·) ∧
      ∀ x, x ∈ (l.foldl uniqStep out).toList ↔ x ∈ out.toList ∨ x ∈ l := by
  induction l with
  | nil => intro out h1 _ _; exact ⟨h1, by simp⟩
  | cons v l ih =>
    intro out h1 h2 h3
    rw [List.pairwise_cons] at h3
    rw [List.foldl_cons, uniqStep]
    split_ifs with hc
    · have hlt : ∀ x ∈ out.toList, x < v := by
        intro x hx
        have hne : out.toList ≠ [] := List.ne_nil_of_mem hx
        have hemp : out.isEmpty = false := by
          rw [← Bool.not_eq_true, Array.isEmpty_iff]; rintro rfl; simp at hne
        rw [hemp, Bool.false_or, bne_iff_ne] at hc
        have hb : out.back! = out.toList.getLast hne := by
          rw [Array.back!_eq_back?, ← Array.getLast?_toList] 
          rw [List.getLast?_eq_some_getLast hne]; rfl
        rw [hb] at hc
        have hlast : out.toList.getLast hne ≤ v := h2 _ (List.getLast_mem hne) v (by simp)
        have hlast' : out.toList.getLast hne < v := lt_of_le_of_ne hlast hc
        have hxl : x ≤ out.toList.getLast hne := by
          rw [← List.dropLast_append_getLast hne] at hx h1
          rw [List.pairwise_append] at h1
          rcases List.mem_append.1 hx with hx | hx
          · exact (h1.2.2 x hx _ (by simp)).le
          · exact (List.mem_singleton.1 hx).le
        omega
      obtain ⟨i1, i2⟩ := ih (out.push v) (by
          rw [Array.toList_push, List.pairwise_append]
          exact ⟨h1, by simp, fun x hx y hy => by rw [List.mem_singleton.1 hy]; exact hlt x hx⟩)
        (by
          intro x hx y hy
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact h2 x hx y (List.mem_cons_of_mem _ hy)
          · exact h3.1 y hy) h3.2
      refine ⟨i1, fun x => ?_⟩
      rw [i2]; simp [or_assoc]
    · have hv : v ∈ out.toList := by
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, bne_eq_false_iff_eq] at hc
        obtain ⟨hemp, hb⟩ := hc
        have hne : out.toList ≠ [] := by
          intro h0; have : out = #[] := by simpa using h0
          subst this; simp at hemp
        rw [Array.back!_eq_back?, ← Array.getLast?_toList,
          List.getLast?_eq_some_getLast hne] at hb
        rw [← hb]; exact List.getLast_mem hne
      obtain ⟨i1, i2⟩ := ih out h1 (fun x hx y hy => h2 x hx y (List.mem_cons_of_mem _ hy)) h3.2
      refine ⟨i1, fun x => ?_⟩
      rw [i2, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hv
        · exact Or.inr h

theorem boxGrid_sorted (bx : Box) : (boxGrid bx).toList.Pairwise (· < ·) := by
  rw [boxGrid_eq]
  exact (uniq_spec _ #[] (by simp) (by simp) (Sort.qsort_int_sorted _)).1

theorem mem_boxGrid (bx : Box) (x : Int) : x ∈ (boxGrid bx).toList ↔
    x = 0 ∨ x = bx.top ∨ ((x = bx.h ∨ x = bx.H ∨ x = bx.Hlo ∨ x = 2000000 ∨ x = 5000000 ∨ x = 8000000 ∨
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 370 ∧ (j : Int) * bx.h < E ∧ gridCand bx j x) ∧ 0 < x ∧ x < bx.top) := by
  rw [boxGrid_eq]
  unfold gridOf
  rw [(uniq_spec _ #[] (by simp) (by simp) (Sort.qsort_int_sorted _)).2,
    (Sort.qsort_int_perm _).mem_iff, Array.mem_toList_iff]
  rw [Array.mem_toList_iff, mem_gridFold]
  have h0 : x ∈ grid0 bx bx.top ↔ x = 0 ∨ x = bx.top ∨ ((x = bx.h ∨ x = bx.H ∨ x = bx.Hlo ∨
      x = 2000000 ∨ x = 5000000 ∨ x = 8000000) ∧ 0 < x ∧ x < bx.top) := by
    unfold grid0
    simp only [mem_addG]
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false, or_and_right, or_assoc]
  have h1 : (∃ j ∈ List.range' 1 NB, (j : Int) * bx.h < E ∧ gridCand bx j x) ↔
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 370 ∧ (j : Int) * bx.h < E ∧ gridCand bx j x := by
    have : ∀ n : ℕ, (∃ j ∈ List.range' 1 n, (j : Int) * bx.h < E ∧ gridCand bx j x) ↔
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ (j : Int) * bx.h < E ∧ gridCand bx j x := by
      intro n
      simp only [List.mem_range'_1]
      constructor
      · rintro ⟨j, ⟨a, b⟩, c⟩; exact ⟨j, a, by omega, c⟩
      · rintro ⟨j, a, b, c⟩; exact ⟨j, ⟨a, by omega⟩, c⟩
    exact this 370
  rw [h0, h1]
  simp only [Array.not_mem_empty, false_or, or_and_right, or_assoc]

theorem top_cast {b : ClmV3.FixedBox} {bx : Box} (hb : BoxEq b bx) : boxTop b = qE bx.top := by
  unfold boxTop Box.top
  rw [qE_min, qE_min, qE_add, qE_add, hb.h, hb.U, hb.H, hb.V]
  congr 1
  unfold qE M; norm_num

theorem gridCand_cast {b : ClmV3.FixedBox} {bx : Box} (hb : BoxEq b bx) (j : ℕ) (x : Int) :
    qE x ∈ [1 - j * b.h - b.U, 1 - j * b.H - b.V, (j + 1) * b.h + b.U - j * b.H - b.V] ↔
      gridCand bx j x := by
  unfold gridCand
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  have e1 : 1 - j * b.h - b.U = qE (E - j * bx.h - bx.U) := by
    rw [qE_sub, qE_sub, qE_mul, qE_E, hb.h, hb.U]; push_cast; rfl
  have e2 : 1 - j * b.H - b.V = qE (E - j * bx.H - bx.V) := by
    rw [qE_sub, qE_sub, qE_mul, qE_E, hb.H, hb.V]; push_cast; rfl
  have e3 : (j + 1) * b.h + b.U - j * b.H - b.V = qE ((j + 1) * bx.h + bx.U - j * bx.H - bx.V) := by
    rw [qE_sub, qE_sub, qE_add, qE_mul, qE_mul, hb.h, hb.U, hb.H, hb.V]; push_cast; rfl
  rw [e1, e2, e3, qE_inj, qE_inj, qE_inj]

theorem mem_castRange (n : ℕ) (p : ℚ → Bool) (q : ℚ) :
    q ∈ List.filter p (do let a ← List.range n; pure ((a : ℕ) : ℚ)) ↔
      ∃ j : ℕ, q = j ∧ j < n ∧ p (j : ℚ) = true := by
  rw [List.mem_filter]
  simp only [List.bind_eq_flatMap, List.mem_flatMap, List.mem_range, List.pure_def,
    List.mem_singleton]
  constructor
  · rintro ⟨⟨j, h1, rfl⟩, h2⟩; exact ⟨j, rfl, h1, h2⟩
  · rintro ⟨j, rfl, h1, h2⟩; exact ⟨⟨j, h1, rfl⟩, h2⟩

theorem boxCuts_eq {b : ClmV3.FixedBox} {bx : Box} (hb : BoxEq b bx) (hh : 300000 ≤ bx.h) :
    boxCuts b = (boxGrid bx).toList.map qE := by
  have hs : ((boxGrid bx).toList.map qE).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (boxGrid_sorted bx).imp (fun h => qE_lt.2 h)
  have hbpos : 0 < b.h := by rw [hb.h, ← qE_zero, qE_lt]; omega
  -- every cut is a cast
  have hcast : ∀ y ∈ boxCuts b, ∃ x, y = qE x := by
    intro y hy
    rcases (SB.mem_boxCuts b y).1 hy with rfl | rfl | ⟨h, -, -⟩
    · exact ⟨0, qE_zero.symm⟩
    · exact ⟨_, top_cast hb⟩
    · rcases List.mem_append.1 h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨_, hb.h⟩
        · exact ⟨_, hb.H⟩
        · exact ⟨_, hb.Hlo⟩
        · exact ⟨2000000, by unfold qE; norm_num⟩
        · exact ⟨5000000, by unfold qE; norm_num⟩
        · exact ⟨8000000, by unfold qE; norm_num⟩
      · obtain ⟨q, hq, h⟩ := List.mem_flatMap.1 h
        obtain ⟨j, rfl, -, -⟩ := (mem_castRange _ _ _).1 hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact ⟨E - j * bx.h - bx.U, by rw [qE_sub, qE_sub, qE_mul, qE_E, hb.h, hb.U]; push_cast; rfl⟩
        · exact ⟨E - j * bx.H - bx.V, by rw [qE_sub, qE_sub, qE_mul, qE_E, hb.H, hb.V]; push_cast; rfl⟩
        · exact ⟨(j + 1) * bx.h + bx.U - j * bx.H - bx.V, by
            rw [qE_sub, qE_sub, qE_add, qE_mul, qE_mul, hb.h, hb.U, hb.H, hb.V]; push_cast; rfl⟩
  have hmem : ∀ x : Int, qE x ∈ boxCuts b ↔ x ∈ (boxGrid bx).toList := by
    intro x
    rw [SB.mem_boxCuts, mem_boxGrid, List.mem_append, List.mem_flatMap, top_cast hb, qE_inj, qE_lt]
    have e0 : qE x = 0 ↔ x = 0 := by rw [← qE_zero, qE_inj]
    have e0' : 0 < qE x ↔ 0 < x := by rw [← qE_zero, qE_lt]
    have e1 : qE x ∈ [b.h, b.H, b.H_minus, 2 / 100, 5 / 100, 8 / 100] ↔
        (x = bx.h ∨ x = bx.H ∨ x = bx.Hlo ∨ x = 2000000 ∨ x = 5000000 ∨ x = 8000000) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rw [hb.h, hb.H, hb.Hlo, show (2 / 100 : ℚ) = qE 2000000 by unfold qE; norm_num,
        show (5 / 100 : ℚ) = qE 5000000 by unfold qE; norm_num,
        show (8 / 100 : ℚ) = qE 8000000 by unfold qE; norm_num]
      simp only [qE_inj]
    have e2 : (∃ j ∈ List.filter (fun j : ℚ => decide (1 ≤ j ∧ j * b.h < 1))
          (do let a ← List.range (Nat.ceil (1 / b.h) + 1); pure ((a : ℕ) : ℚ)),
          qE x ∈ [1 - j * b.h - b.U, 1 - j * b.H - b.V, (j + 1) * b.h + b.U - j * b.H - b.V]) ↔
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ 370 ∧ (j : Int) * bx.h < E ∧ gridCand bx j x := by
      have hj : ∀ j : ℕ, (j : ℚ) * b.h < 1 ↔ (j : Int) * bx.h < E := by
        intro j
        rw [hb.h, ← qE_lt, qE_E, qE_mul]; push_cast; rfl
      constructor
      · rintro ⟨q, hj1, hj2⟩
        obtain ⟨j, rfl, -, hj3⟩ := (mem_castRange _ _ _).1 hj1
        rw [decide_eq_true_eq] at hj3
        obtain ⟨h1, h2⟩ := hj3
        have h2' := (hj j).1 h2
        refine ⟨j, by exact_mod_cast h1, ?_, h2', (gridCand_cast hb j x).1 hj2⟩
        unfold E at h2'
        have : (j : Int) * 300000 ≤ j * bx.h := mul_le_mul_of_nonneg_left hh (by omega)
        omega
      · rintro ⟨j, h1, -, h2, h3⟩
        refine ⟨(j : ℚ), (mem_castRange _ _ _).2 ⟨j, rfl, ?_, ?_⟩, (gridCand_cast hb j x).2 h3⟩
        swap
        · rw [decide_eq_true_eq]; exact ⟨by exact_mod_cast h1, (hj j).2 h2⟩
        have h2' := (hj j).2 h2
        have : (j : ℚ) < 1 / b.h := by rw [lt_div_iff₀ hbpos]; exact h2'
        have := this.trans_le (Nat.le_ceil _)
        have : j < Nat.ceil (1 / b.h) := by exact_mod_cast this
        omega
    rw [e0, e0', e1, e2]
    simp only [or_assoc]
  have hperm := (List.perm_ext_iff_of_nodup (SB.boxCuts_pairwise b).nodup hs.nodup).2 (fun y => by
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := hcast y hy
      exact List.mem_map_of_mem ((hmem x).1 hy)
    · intro hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact (hmem x).2 hx)
  exact hperm.eq_of_pairwise (fun a b _ _ h h' => le_antisymm h h')
    ((SB.boxCuts_pairwise b).imp le_of_lt) (hs.imp le_of_lt)

theorem lawQ_box {b : ClmV3.FixedBox} {bx : Box} (hb : BoxEq b bx) (hh : 0 ≤ bx.h) (hH : 0 ≤ bx.H)
    (a c pa pb : Int) (r : Array Width)
    (hr : UL.ClmV5Check.boxWidths bx a c (NB + 2) 1 0 0 #[(0, 0)] = some r) (h0 : r[0]!.1 ≠ 0)
    (hpa : bx.p a = some pa) (hpb : bx.p c = some pb)
    (law : Law) (h1 : law.lo = a) (h2 : law.hi = c) (h3 : law.K = 1) (h4 : law.p0 = pa)
    (h5 : law.p1 = pb) (h6 : law.rate = 0) (h7 : law.tilt = 330) (h8 : law.eta = etaOf law.hi) :
    lawQ law r.toList = boxLawQ b (qE a) (qE c) := by
  unfold lawQ boxLawQ
  rw [h8, etaQ_etaOf, h1, h2, h3, h4, h5, h6, h7, box_p_eq hb _ _ hpa, box_p_eq hb _ _ hpb,
    boxWidths_toList hb hh hH a c r hr h0, qE_zero]
  congr 1
  norm_num

end BD

/-- 2. A successful box check builds, for every law of `boxLawsQ b`, exactly that law and verifies it. -/
theorem checkFixedBox_data (b : ClmV3.FixedBox) (h : checkFixedBox b = true) :
    ∀ L ∈ boxLawsQ b, ∃ (law : Law) (r : Array (Int × Int)) (a c K pa pb fee tilt : Int) (grid : Nat),
      buildLaw paperCtx a c K pa pb fee tilt r grid = some law ∧ verifyLaw paperCtx law = true ∧
      (law.lo = a → law.hi = c → law.K = K → law.p0 = pa → law.p1 = pb → law.rate = fee →
        law.tilt = tilt → law.eta = etaOf law.hi → lawQ law r.toList = L) := by
  unfold checkFixedBox at h
  split at h
  swap
  · cases h
  rename_i bx hbx
  have hb := BD.toBox_eq hbx
  unfold checkBox at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hok, h⟩ := h
  have hok' := hok
  unfold Box.ok at hok'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
  have hh : 300000 ≤ bx.h := by omega
  have hH : 0 ≤ bx.H := by omega
  intro L hL
  unfold boxLawsQ at hL
  rw [BD.boxCuts_eq hb hh] at hL
  simp only [List.mem_map] at hL
  obtain ⟨p, hp, rfl⟩ := hL
  rw [← List.map_tail, List.zip_map, List.mem_map] at hp
  obtain ⟨⟨a, c⟩, hac, rfl⟩ := hp
  rw [List.mem_iff_getElem] at hac
  obtain ⟨i, hi, hac⟩ := hac
  have hi' : i + 1 < (boxGrid bx).size := by
    simp only [List.length_zip, List.length_tail, Array.length_toList] at hi; omega
  simp only [List.getElem_zip, List.getElem_tail, Array.getElem_toList, Prod.mk.injEq] at hac
  rw [List.all_eq_true] at h
  have hs := h i (by rw [List.mem_range]; omega)
  rw [getElem!_pos _ i (by omega), getElem!_pos _ (i + 1) hi', hac.1, hac.2] at hs
  unfold checkBoxStrip at hs
  split at hs
  · cases hs
  rename_i r hr
  rw [Bool.and_eq_true, bne_iff_ne] at hs
  obtain ⟨h0, hs⟩ := hs
  split at hs
  swap
  · cases hs
  rename_i pa pb hpa hpb
  split at hs
  swap
  · cases hs
  rename_i law hlaw
  exact ⟨law, r, a, c, 1, pa, pb, 0, 330, 80, hlaw, hs, fun h1 h2 h3 h4 h5 h6 h7 h8 =>
    BD.lawQ_box hb (by omega) hH a c pa pb r hr h0 hpa hpb law h1 h2 h3 h4 h5 h6 h7 h8⟩

end UL.Proof_clm_v5
