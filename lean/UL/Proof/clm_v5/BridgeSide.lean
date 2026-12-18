import UL.Proof.clm_v5.BridgeData
set_option autoImplicit false

/-!
# The side conditions `BoxSegOK` for all boxes of `tail.txt` and `bridge.txt`

`sideZ` is a loop-free integer test on the parameters of one box that implies `BoxSegOK b L` for
every law `L ∈ boxLawsQ b` (`BD.sideZ_sound`).  It is evaluated on the 284 boxes by the kernel.
-/

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace BD

/-- At `T` neither `f_k(t) = k h + U - (t-h)_+ - (1-t)` nor `g_k(t) = k H + V - (t-H)_+ - (1-t)`
reaches `0` from below while the other one is nonnegative. -/
def sideT (bx : Box) (T : Int) : Bool :=
  (decide (bx.h < T) || decide ((E - bx.U - T) % bx.h ≠ 0)) &&
  (decide (bx.H < T) || decide ((E - bx.V - T) % bx.H ≠ 0) ||
    decide ((E - bx.V - T) / bx.H * bx.h + bx.U - disp (T - bx.h) - E + T < 0))

/-- `v = 0` or `v ≥ 100` (units `10^{-8}`). -/
def gap (v : Int) : Bool := decide (v = 0) || decide (100 ≤ v)

/-- Integer side test of one box. -/
def sideZ (bx : Box) : Bool :=
  decide (300000 ≤ bx.h) && decide (300000 ≤ bx.Hlo) && decide (bx.h + 100 ≤ bx.H) &&
  decide (0 ≤ bx.U) && decide (0 ≤ bx.V) && decide (0 ≤ bx.al) && decide (0 ≤ bx.be) &&
  decide (bx.al * bx.l + bx.be * bx.m ≤ 5100000000000000) &&
  gap ((E - bx.U) % bx.h) && gap ((E - bx.V) % bx.H) && gap ((bx.h + bx.U - bx.V) % (bx.H - bx.h)) &&
  sideT bx bx.top && sideT bx 2000000 && sideT bx 5000000 && sideT bx 8000000

/-- The rational box of integer parameters. -/
def ofBox (x : Box) : ClmV3.FixedBox := ClmV3.mkBox x.h x.H x.Hlo x.l x.m x.U x.V x.al x.be

theorem ofBox_eq (x : Box) : BoxEq (ofBox x) x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open Lean Meta Elab Term in
/-- `box_data% l` is the list `l : List ClmV3.FixedBox` with every `ClmV3.mkBox` replaced by the
integer structure `Box.mk`; correctness is not assumed but checked by `rfl` below. -/
elab "box_data% " id:ident : term => do
  let n ← realizeGlobalConstNoOverload id
  let v ← getConstInfoDefn n
  return v.value.replace fun e =>
    if e.isAppOfArity ``ClmV3.mkBox 9 then some (mkAppN (mkConst ``Box.mk) e.getAppArgs)
    else if e.isConstOf ``ClmV3.FixedBox then some (mkConst ``Box)
    else none

def tailZ : List Box := box_data% ClmV3.tailBoxes
def bridgeZ : List Box := box_data% ClmV3.bridgeBoxes

set_option maxRecDepth 100000

theorem tailZ_eq : ClmV3.tailBoxes = tailZ.map ofBox := by exact rfl
theorem bridgeZ_eq : ClmV3.bridgeBoxes = bridgeZ.map ofBox := by exact rfl

theorem side_tail : tailZ.all sideZ = true := by decide +kernel
theorem side_bridge : bridgeZ.all sideZ = true := by decide +kernel


/-! ## Soundness of the integer test -/

structure SideFacts (bx : Box) : Prop where
  h : 300000 ≤ bx.h
  Hlo : 300000 ≤ bx.Hlo
  H : bx.h + 100 ≤ bx.H
  U : 0 ≤ bx.U
  V : 0 ≤ bx.V
  al : 0 ≤ bx.al
  be : 0 ≤ bx.be
  slope : bx.al * bx.l + bx.be * bx.m ≤ 5100000000000000
  g1 : gap ((E - bx.U) % bx.h) = true
  g2 : gap ((E - bx.V) % bx.H) = true
  g3 : gap ((bx.h + bx.U - bx.V) % (bx.H - bx.h)) = true
  sT : ∀ T, T = bx.top ∨ T = 2000000 ∨ T = 5000000 ∨ T = 8000000 → sideT bx T = true

theorem sideZ_facts {bx : Box} (h : sideZ bx = true) : SideFacts bx := by
  unfold sideZ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, a12⟩, a13⟩, a14⟩, a15⟩ := h
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, ?_⟩
  rintro T (rfl | rfl | rfl | rfl) <;> assumption

theorem gap_of {z m k v : Int} (hm : 100 ≤ m) (hg : gap (z % m) = true) (hv : v = z - k * m)
    (h0 : 0 < v) : 100 ≤ v := by
  by_contra hc
  have : z % m = v := by
    rw [show z = v + m * k by rw [hv]; ring, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt h0.le (by omega)
  rw [this] at hg
  unfold gap at hg
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hg
  omega

/-- Every positive cut is at least `100` (i.e. `10^{-6}`). -/
theorem grid_gap {bx : Box} (hf : SideFacts bx) {x : Int} (hx : x ∈ (boxGrid bx).toList) :
    x = 0 ∨ 100 ≤ x := by
  have h1 := hf.h
  have h2 := hf.Hlo
  have h3 := hf.H
  have h4 := hf.U
  have h5 := hf.V
  rcases (mem_boxGrid bx x).1 hx with h | h | ⟨h, h0, -⟩
  · exact Or.inl h
  · right; rw [h]; unfold Box.top M
    refine le_min (by norm_num) (le_min (by omega) (by omega))
  · right
    rcases h with h | h | h | h | h | h | ⟨j, -, -, -, h⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases h with h | h | h
      · exact gap_of (by omega) hf.g1 (k := j) (by rw [h]; ring) h0
      · exact gap_of (by omega) hf.g2 (k := j) (by rw [h]; ring) h0
      · exact gap_of (by omega) hf.g3 (k := j) (by rw [h]; ring) h0

/-- The core of the width condition: if `D_k` has reached its cap at `T`, it has at the previous cut. -/
theorem cap_back {bx : Box} (hf : SideFacts bx) {a T : Int} (haT : a < T) (ha : 0 ≤ a)
    (hT : T ≤ bx.top) (hbet : ∀ x ∈ (boxGrid bx).toList, x ≤ a ∨ T ≤ x)
    (hs : sideT bx T = true) (k : ℕ) (hk : 1 ≤ k) (hcap : PI bx T k = E - T) :
    PI bx a k = E - a := by
  have h1 := hf.h
  have h3 := hf.H
  have h4 := hf.U
  have h5 := hf.V
  have hk0 : k ≠ 0 := by omega
  have hkI : (1 : Int) ≤ k := by exact_mod_cast hk
  unfold PI Box.partial at hcap ⊢
  rw [if_neg hk0] at hcap ⊢
  have hf1 : E - T ≤ k * bx.h + bx.U - disp (T - bx.h) := by
    rw [← hcap]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hg1 : E - T ≤ k * bx.H + bx.V - disp (T - bx.H) := by
    rw [← hcap]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hkh : (k : Int) * bx.h ≤ k * bx.H := mul_le_mul_of_nonneg_left (by omega) (by omega)
  -- cuts have small index
  have hidx : (k : Int) * bx.h < E → k ≤ 370 := by
    intro h
    have : (k : Int) * 300000 ≤ k * bx.h := mul_le_mul_of_nonneg_left h1 (by omega)
    unfold E at h; omega
  unfold sideT at hs
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
  obtain ⟨hs1, hs2⟩ := hs
  refine min_eq_left (le_min ?_ ?_)
  · by_contra hc
    push_neg at hc
    have hah : a < bx.h := by
      by_contra hah
      unfold disp at hf1 hc; omega
    have hTh : T ≤ bx.h := by
      by_cases htop : bx.h < bx.top
      · have := hbet bx.h ((mem_boxGrid bx _).2 (Or.inr (Or.inr ⟨Or.inl rfl, by omega, htop⟩)))
        omega
      · omega
    have hd1 : disp (T - bx.h) = 0 := by unfold disp; omega
    have hd2 : disp (a - bx.h) = 0 := by unfold disp; omega
    rw [hd1] at hf1; rw [hd2] at hc
    have hx : a < E - k * bx.h - bx.U := by omega
    by_cases hxT : E - k * bx.h - bx.U = T
    · have : (E - bx.U - T) % bx.h = 0 := by
        rw [show E - bx.U - T = bx.h * k by rw [← hxT]; ring]; exact Int.mul_emod_right _ _
      rcases hs1 with hs1 | hs1
      · omega
      · exact hs1 this
    · have hlt : (k : Int) * bx.h < E := by omega
      have := hbet _ ((mem_boxGrid bx (E - k * bx.h - bx.U)).2 (Or.inr (Or.inr
        ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, hidx hlt, hlt, Or.inl rfl⟩))))),
          by omega, by omega⟩)))
      omega
  · by_contra hc
    push_neg at hc
    have hah : a < bx.H := by
      by_contra hah
      unfold disp at hg1 hc; omega
    have hTh : T ≤ bx.H := by
      by_cases htop : bx.H < bx.top
      · have := hbet bx.H ((mem_boxGrid bx _).2 (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), by omega, htop⟩)))
        omega
      · omega
    have hd1 : disp (T - bx.H) = 0 := by unfold disp; omega
    have hd2 : disp (a - bx.H) = 0 := by unfold disp; omega
    rw [hd1] at hg1; rw [hd2] at hc
    have hx : a < E - k * bx.H - bx.V := by omega
    by_cases hxT : E - k * bx.H - bx.V = T
    · have e : E - bx.V - T = bx.H * k := by rw [← hxT]; ring
      have e1 : (E - bx.V - T) % bx.H = 0 := by rw [e]; exact Int.mul_emod_right _ _
      have e2 : (E - bx.V - T) / bx.H = k := by rw [e]; exact Int.mul_ediv_cancel_left _ (by omega)
      rcases hs2 with (hs2 | hs2) | hs2
      · omega
      · exact hs2 e1
      · rw [e2] at hs2; omega
    · have hlt : (k : Int) * bx.h < E := by omega
      have := hbet _ ((mem_boxGrid bx (E - k * bx.H - bx.V)).2 (Or.inr (Or.inr
        ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, hidx hlt, hlt, Or.inr (Or.inl rfl)⟩))))),
          by omega, by omega⟩)))
      omega

/-- All widths are positive at a critical right endpoint. -/
theorem width_pos {bx : Box} (hf : SideFacts bx) {a T : Int} (haT : a < T) (ha : 0 ≤ a)
    (hT : T ≤ bx.top) (hbet : ∀ x ∈ (boxGrid bx).toList, x ≤ a ∨ T ≤ x)
    (hs : sideT bx T = true) (k : ℕ)
    (hne : ¬ (PI bx a (k + 1) - PI bx a k = 0 ∧ PI bx T (k + 1) - PI bx T k = 0)) :
    0 < PI bx T (k + 1) - PI bx T k := by
  have h1 := hf.h
  have h3 := hf.H
  have h4 := hf.U
  have h5 := hf.V
  have htop : T ≤ 66000000 ∧ T ≤ bx.h + bx.U ∧ T ≤ bx.H + bx.V := by
    unfold Box.top M at hT; omega
  by_contra hc
  push_neg at hc
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : 0 < PI bx T 1 := by
      unfold PI Box.partial; rw [if_neg one_ne_zero]
      unfold E disp; push_cast
      refine lt_min (by omega) (lt_min (by omega) (by omega))
    have h0 : PI bx T 0 = 0 := rfl
    rw [h0] at hc; simp only [Nat.zero_add] at hc; omega
  · have hcap : PI bx T k = E - T := by
      unfold PI Box.partial at hc ⊢
      rw [if_neg (by omega), if_neg (by omega)] at hc
      rw [if_neg (by omega)]
      push_cast at hc
      rw [add_mul, add_mul, one_mul, one_mul] at hc
      generalize (k : Int) * bx.h = F at *
      generalize (k : Int) * bx.H = G at *
      omega
    have hb := cap_back hf haT ha hT hbet hs k hk hcap
    have m1 := PI_mono bx (by omega) (by omega) T k (k + 1) (by omega) (by omega)
    have m2 := PI_mono bx (by omega) (by omega) a k (k + 1) (by omega) (by omega)
    have l1 := PI_le bx T (k + 1) (by omega)
    have l2 := PI_le bx a (k + 1) (by omega)
    exact hne ⟨by omega, by omega⟩

theorem sideZ_sound {b : ClmV3.FixedBox} {bx : Box} (hb : BoxEq b bx) (hz : sideZ bx = true) :
    ∀ L ∈ boxLawsQ b, BoxSegOK b L := by
  have hf := sideZ_facts hz
  intro L hL
  unfold boxLawsQ at hL
  simp only [List.mem_map] at hL
  obtain ⟨⟨qa, qc⟩, hp, rfl⟩ := hL
  have hbetQ := SB.zip_between _ (SB.boxCuts_pairwise b) _ hp
  have hltQ := SB.zip_mem_fst hp
  have hcQ := SB.zip_mem_snd hp
  have hlt : qa < qc := by
    have hpw := SB.boxCuts_pairwise b
    generalize boxCuts b = l at hp hpw
    clear hbetQ hltQ hcQ
    induction l with
    | nil => simp at hp
    | cons x l ih =>
      cases l with
      | nil => simp at hp
      | cons y l =>
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩ | hp
        · exact (List.pairwise_cons.1 hpw).1 _ (by simp)
        · exact ih hp (List.pairwise_cons.1 hpw).2
  simp only at hbetQ hltQ hcQ
  rw [boxCuts_eq hb hf.h] at hbetQ hltQ hcQ
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hltQ
  obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hcQ
  rw [qE_lt] at hlt
  have hbet : ∀ x ∈ (boxGrid bx).toList, x ≤ a ∨ T ≤ x := by
    intro x hx
    have := hbetQ (qE x) (List.mem_map_of_mem hx)
    rwa [qE_le, qE_le] at this
  have hga := grid_gap hf ha
  have hgT := grid_gap hf hT
  have ha0 : 0 ≤ a := by omega
  have htop0 : 0 < bx.top := by
    have h1 := hf.h
    have h3 := hf.H
    have h4 := hf.U
    have h5 := hf.V
    unfold Box.top M; exact lt_min (by norm_num) (lt_min (by omega) (by omega))
  have hTtop : T ≤ bx.top := by
    rcases (mem_boxGrid bx T).1 hT with h | h | ⟨-, -, h⟩ <;> omega
  refine ⟨?_, Or.inl ?_, ?_, ?_⟩
  · intro hcrit w hw
    have hcrit' : sideT bx T = true := by
      apply hf.sT
      change qE T = _ ∨ qE T = _ ∨ qE T = _ ∨ qE T = _ at hcrit
      rw [top_cast hb, show (2 / 100 : ℚ) = qE 2000000 by unfold qE; norm_num,
        show (5 / 100 : ℚ) = qE 5000000 by unfold qE; norm_num,
        show (8 / 100 : ℚ) = qE 8000000 by unfold qE; norm_num] at hcrit
      simpa only [qE_inj] using hcrit
    obtain ⟨⟨k, rfl⟩, hk⟩ := SB.mem_boxWidths b (qE a) (qE T) w hw
    have z0 : ∀ z : Int, qE z = 0 ↔ z = 0 := fun z => by rw [← qE_zero, qE_inj]
    unfold SB.incPair at hk ⊢
    simp only [PI_cast hb, ← qE_sub, z0] at hk ⊢
    rw [← qE_zero, qE_lt]
    exact width_pos hf hlt ha0 hTtop hbet hcrit' k hk
  · have key : ∀ t : Int, 0 ≤ t → 49 / 100 * qE t ≤
        qE t + b.alpha * (max (qE t - b.h) 0 - b.l * qE t) +
          b.beta * (max (qE t - b.H_minus) 0 - b.m * qE t) := by
      intro t ht
      have ht' : 0 ≤ qE t := by rw [← qE_zero, qE_le]; exact ht
      have h1 : 0 ≤ b.alpha := by rw [hb.al, ← qE_zero, qE_le]; exact hf.al
      have h2 : 0 ≤ b.beta := by rw [hb.be, ← qE_zero, qE_le]; exact hf.be
      have h3 : b.alpha * b.l + b.beta * b.m ≤ 51 / 100 := by
        rw [hb.al, hb.be, hb.l, hb.m]
        have : ((bx.al * bx.l + bx.be * bx.m : Int) : ℚ) ≤ ((5100000000000000 : Int) : ℚ) :=
          Int.cast_le.2 hf.slope
        push_cast at this
        unfold qE
        linarith
      have h4 := mul_nonneg h1 (le_max_right (qE t - b.h) 0)
      have h5 := mul_nonneg h2 (le_max_right (qE t - b.H_minus) 0)
      have h6 := mul_le_mul_of_nonneg_right h3 ht'
      nlinarith
    exact ⟨key a ha0, key T (by omega)⟩
  · change qE a = 0 ∨ 1 / 1000000 ≤ qE a
    rw [← qE_zero, qE_inj, show (1 / 1000000 : ℚ) = qE 100 by unfold qE; norm_num, qE_le]
    exact hga
  · change 1 / 1000000 ≤ qE T
    rw [show (1 / 1000000 : ℚ) = qE 100 by unfold qE; norm_num, qE_le]
    omega

end BD

/-- 3. The side conditions for every box of the two data lists. -/
theorem boxSegOK_all (b : ClmV3.FixedBox) (hb : b ∈ ClmV3.tailBoxes ++ ClmV3.bridgeBoxes) :
    ∀ L ∈ boxLawsQ b, BoxSegOK b L := by
  have key : ∃ x : Box, BD.ofBox x = b ∧ BD.sideZ x = true := by
    rw [BD.tailZ_eq, BD.bridgeZ_eq, List.mem_append, List.mem_map, List.mem_map] at hb
    rcases hb with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨x, rfl, List.all_eq_true.1 BD.side_tail x hx⟩
    · exact ⟨x, rfl, List.all_eq_true.1 BD.side_bridge x hx⟩
  obtain ⟨x, rfl, hx⟩ := key
  exact BD.sideZ_sound (BD.ofBox_eq x) hx

end UL.Proof_clm_v5
