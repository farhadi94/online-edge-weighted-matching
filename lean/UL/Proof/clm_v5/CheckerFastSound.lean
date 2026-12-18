import Mathlib
import UL.Proof.clm_v5.CheckerFast
set_option autoImplicit false

/-!
# The fast (V5) checker equals the reference checker

`CheckerFast.lean` recomputes the arc loop of `evaluate` in small-limb `Nat` arithmetic.  Here we
prove `arcsX = arcsSlow`, hence the plain equalities `checkBoxX_eq : checkBoxX = checkBox` and
`checkRecordX_eq : checkRecordX = checkRecord` (no `native_decide`, standard axioms only).

Outline: limb arithmetic is exact (`mulDn_eq`, `mulUp_eq`, `avgUp_eq`); the fast mesh data and row
values are the reference ones plus `OFF` (`meshEnd_nat`, `rowV_int`); the hull stack is the
reference hull (`lowerHull_keys`); both `Spline.add` and the emitted rows have the closed form
`envH`/`envG` (`add_spOf`, `emitRow_spec`); the split dot product is the weighted sum
(`dotLoop_spec`, `mkSpline_spec`); finally both arc loops are folded together (`groups_rel`).
-/

namespace UL.ClmV5Check

/-! ## Limb arithmetic -/

theorem mulDn_eq (a b : Nat) : mulDn a b = a * b / 17592186044416 := by
  unfold mulDn
  have hb : b = b / 1073741824 * 1073741824 + b / 32768 % 32768 * 32768 + b % 32768 := by omega
  generalize b / 1073741824 = b2 at *
  generalize b / 32768 % 32768 = b1 at *
  generalize b % 32768 = b0 at *
  subst hb
  have : a * (b2 * 1073741824 + b1 * 32768 + b0) =
    a * b2 * 1073741824 + a * b1 * 32768 + a * b0 := by ring
  rw [this]
  omega

theorem mulUp_eq (a b : Nat) : mulUp a b = (a * b + 17592186044415) / 17592186044416 := by
  unfold mulUp
  have hb : b = b / 1073741824 * 1073741824 + b / 32768 % 32768 * 32768 + b % 32768 := by omega
  generalize b / 1073741824 = b2 at *
  generalize b / 32768 % 32768 = b1 at *
  generalize b % 32768 = b0 at *
  subst hb
  have : a * (b2 * 1073741824 + b1 * 32768 + b0) =
    a * b2 * 1073741824 + a * b1 * 32768 + a * b0 := by ring
  rw [this]
  omega

theorem nd_map (f : Nat → Nat) (hf : f 0 = 0) (a : Array Nat) (i : Nat) :
    nd (a.map f) i = f (nd a i) := by
  unfold nd
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[i]? <;> simp [hf]

/-- One step of long division. -/
theorem div_step (den B s t : Nat) (hd : 0 < den) :
    (s * B + t) / den = s / den * B + (s % den * B + t) / den ∧
    (s * B + t) % den = (s % den * B + t) % den := by
  have h : s * B + t = (s % den * B + t) + den * (s / den * B) := by
    conv_lhs => rw [← Nat.div_add_mod s den]
    ring
  rw [h]
  constructor
  · rw [Nat.add_mul_div_left _ _ hd]; ring
  · rw [Nat.add_mul_mod_self_left]

theorem avgUp_eq (wide : Bool) (f : Array Nat) (den c1 c2 c3 c4 i j : Nat) (hd : 0 < den) :
    avgUp (mkLimbs wide f) den c1 c2 c3 c4 i j =
      (comb4 f c1 c2 c3 c4 i j + (den - 1)) / den := by
  unfold avgUp
  cases wide
  · have hc : comb4 f c1 c2 c3 c4 i j =
        (((comb4 (f.map (· / 68719476736)) c1 c2 c3 c4 i j * 512 +
          comb4 (f.map (· / 134217728 % 512)) c1 c2 c3 c4 i j) * 512 +
          comb4 (f.map (· / 262144 % 512)) c1 c2 c3 c4 i j) * 512 +
          comb4 (f.map (· / 512 % 512)) c1 c2 c3 c4 i j) * 512 +
          comb4 (f.map (· % 512)) c1 c2 c3 c4 i j := by
      have h : ∀ x : Nat, x = (((x / 68719476736 * 512 + x / 134217728 % 512) * 512 +
          x / 262144 % 512) * 512 + x / 512 % 512) * 512 + x % 512 := by intro x; omega
      unfold comb4
      simp only [nd_map (· / 68719476736) rfl, nd_map (· / 134217728 % 512) rfl,
        nd_map (· / 262144 % 512) rfl, nd_map (· / 512 % 512) rfl, nd_map (· % 512) rfl]
      conv_lhs => rw [h (nd f i), h (nd f (i + 1)), h (nd f j), h (nd f (j + 1))]
      ring
    rw [hc]
    simp only [mkLimbs, Bool.false_eq_true, if_false]
    generalize comb4 (f.map (· / 68719476736)) c1 c2 c3 c4 i j = s4
    generalize comb4 (f.map (· / 134217728 % 512)) c1 c2 c3 c4 i j = s3
    generalize comb4 (f.map (· / 262144 % 512)) c1 c2 c3 c4 i j = s2
    generalize comb4 (f.map (· / 512 % 512)) c1 c2 c3 c4 i j = s1
    generalize comb4 (f.map (· % 512)) c1 c2 c3 c4 i j = s0
    have e3 := div_step den 512 s4 s3 hd
    have e2 := div_step den 512 (s4 * 512 + s3) s2 hd
    have e1 := div_step den 512 ((s4 * 512 + s3) * 512 + s2) s1 hd
    have e0 := div_step den 512 (((s4 * 512 + s3) * 512 + s2) * 512 + s1) (s0 + (den - 1)) hd
    rw [← add_assoc] at e0
    rw [e0.1, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
    simp only [add_assoc]
  · have hc : comb4 f c1 c2 c3 c4 i j =
        comb4 (f.map (· / 1073741824)) c1 c2 c3 c4 i j * 1073741824 +
          comb4 (f.map (· % 1073741824)) c1 c2 c3 c4 i j := by
      have h : ∀ x : Nat, x = x / 1073741824 * 1073741824 + x % 1073741824 := by intro x; omega
      unfold comb4
      simp only [nd_map (· / 1073741824) rfl, nd_map (· % 1073741824) rfl]
      conv_lhs => rw [h (nd f i), h (nd f (i + 1)), h (nd f j), h (nd f (j + 1))]
      ring
    rw [hc]
    simp only [mkLimbs, if_true]
    generalize comb4 (f.map (· / 1073741824)) c1 c2 c3 c4 i j = s1
    generalize comb4 (f.map (· % 1073741824)) c1 c2 c3 c4 i j = s0
    have e0 := div_step den 1073741824 s1 (s0 + (den - 1)) hd
    rw [← add_assoc] at e0
    rw [e0.1]
    simp only [add_assoc]

theorem mulDn_int (a b : Nat) : ((mulDn a b : Nat) : Int) = mul a b := by
  rw [mulDn_eq]; unfold mul D; push_cast; rfl

theorem mulUp_int (a b : Nat) : ((mulUp a b : Nat) : Int) = mulup a b := by
  rw [mulUp_eq]; unfold mulup D; push_cast; norm_num

/-- The tilted old rival. -/
theorem tiltOld_int (g raw fl : Nat) (hg : g < 17592186044416) :
    ((tiltOld g raw fl : Nat) : Int) =
      (raw : Int) + mul ((g : Int) + (if (fl : Int) - raw < 0 then 1 else 0)) ((fl : Int) - raw) := by
  unfold tiltOld
  split_ifs with h1 h2 h2
  · omega
  · push_cast [mulDn_int]
    rw [Nat.cast_sub h1]; simp
  · have hlt : fl < raw := by omega
    have hle : mulUp (g + 1) (raw - fl) ≤ raw := by
      rw [mulUp_eq]
      have : (g + 1) * (raw - fl) ≤ 17592186044416 * (raw - fl) := Nat.mul_le_mul_right _ hg
      omega
    rw [Nat.cast_sub hle, mulUp_int, Nat.cast_sub hlt.le]
    unfold mulup mul D
    push_cast
    have : ((g : Int) + 1) * ((fl : Int) - raw) = -(((g : Int) + 1) * ((raw : Int) - fl)) := by ring
    rw [this]
    generalize ((g : Int) + 1) * ((raw : Int) - fl) = y
    omega
  · omega


/-! ## Mesh data -/

theorem mkBranch_nat (mass index : Nat) (h : index ≤ 20 * mass) :
    mkBranch (mass : Int) (index : Int) =
      some ⟨mass, ((branchN mass index).2.1 : Nat), (branchN mass index).2.2,
        ((branchN mass index).1 : Nat)⟩ := by
  unfold mkBranch branchN N
  rcases Nat.eq_zero_or_pos mass with h0 | h0
  · subst h0
    have : index = 0 := by omega
    subst this; simp
  · have hne : (mass : Int) ≠ 0 := by omega
    have hj : min (((20 : Nat) : Int) - 1) ((index : Int) / mass) = ((min 19 (index / mass) : Nat) : Int) := by
      push_cast; norm_num
    have hle : mass * min 19 (index / mass) ≤ index :=
      (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _)
    have hr : index - mass * min 19 (index / mass) ≤ mass := by
      rcases le_total 19 (index / mass) with h1 | h1
      · rw [min_eq_left h1]; omega
      · rw [min_eq_right h1]
        have := Nat.div_add_mod index mass
        have := Nat.mod_lt index h0
        omega
    simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, if_true, hj, Nat.pos_iff_ne_zero.mp h0, if_false]
    generalize min 19 (index / mass) = j at *
    have hc : (index : Int) - mass * j = ((index - mass * j : Nat) : Int) := by
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [hc]
    generalize index - mass * j = r at *
    have : (mass : Int) - r = ((mass - r : Nat) : Int) := by omega
    have hcond : (decide ((0 : Int) ≤ r) && decide ((r : Int) ≤ mass)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    rw [if_pos hcond, this, Int.toNat_natCast]

/-- The reference mesh data of a fast mesh entry. -/
def Mesh.toEnd (m : Mesh) (tot x : Nat) : MeshEnd :=
  ⟨(m.Z : Nat), ⟨((9 * x : Nat) : Int), (m.a2 : Nat), m.ja, (m.a1 : Nat)⟩,
    ⟨((9 * (tot - x) : Nat) : Int), (m.b2 : Nat), m.jb, (m.b1 : Nat)⟩⟩

theorem meshEnd_nat (law : Law) (eta tot x d v : Nat) (heta : law.eta = eta)
    (htot : E * law.K = (tot : Int)) (hxd : x + d ≤ tot) (hv : v ≤ 20) :
    meshEnd law (x : Int) (d : Int) v = some ((mkMesh eta tot x d v).toEnd tot x) := by
  have hv' : (((20 : Nat) : Int) - v) = ((20 - v : Nat) : Int) := by omega
  have hx' : ((tot : Int) - x) = ((tot - x : Nat) : Int) := by omega
  set e0 : Nat := 9 * min (x * (20 - v)) (d * v) with he0
  set e : Nat := if eta = 0 then e0 else min e0 (eta * x * v) with he
  have hee : e ≤ 9 * (x * (20 - v)) := by
    have h1 : e ≤ e0 := by rw [he]; split_ifs <;> simp
    have h2 : e0 ≤ 9 * (x * (20 - v)) := Nat.mul_le_mul_left _ (min_le_left _ _)
    exact h1.trans h2
  have hA : 9 * x * v + e ≤ 20 * (9 * x) := by
    have : 20 * (9 * x) = 9 * x * v + 9 * (x * (20 - v)) := by
      obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hv
      have : 20 - v = w := by omega
      rw [this, hw]; ring
    omega
  have hB : 9 * ((tot - x) * v + d * (20 - v)) ≤ 20 * (9 * (tot - x)) := by
    have h1 : d * (20 - v) ≤ (tot - x) * (20 - v) := Nat.mul_le_mul_right _ (by omega)
    have : 20 * (9 * (tot - x)) = 9 * ((tot - x) * v + (tot - x) * (20 - v)) := by
      obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hv
      have : 20 - v = w := by omega
      rw [this, hw]; ring
    omega
  have hextra : (if (law.eta != 0) = true then
      min (9 * min ((x : Int) * (((20 : Nat) : Int) - v)) ((d : Int) * v)) (law.eta * x * v)
      else 9 * min ((x : Int) * (((20 : Nat) : Int) - v)) ((d : Int) * v)) = ((e : Nat) : Int) := by
    rw [hv', heta, he, he0]
    by_cases h : eta = 0
    · simp [h]
    · have : ((eta : Int) != 0) = true := by simpa using h
      rw [if_pos this, if_neg h]; push_cast; rfl
  unfold meshEnd N
  simp only [htot]
  rw [hextra, hv', hx']
  have a1 : (9 * (x : Int)) = ((9 * x : Nat) : Int) := by push_cast; rfl
  have a2 : ((9 * x : Nat) : Int) * v + (e : Int) = ((9 * x * v + e : Nat) : Int) := by push_cast; rfl
  have a3 : (9 * ((tot - x : Nat) : Int)) = ((9 * (tot - x) : Nat) : Int) := by push_cast; rfl
  have a4 : 9 * (((tot - x : Nat) : Int) * v + (d : Int) * ((20 - v : Nat) : Int)) =
      ((9 * ((tot - x) * v + d * (20 - v)) : Nat) : Int) := by push_cast; rfl
  rw [a1, a2, a3, a4, mkBranch_nat _ _ hA, mkBranch_nat _ _ hB]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  unfold Mesh.toEnd mkMesh
  simp only [← he0, ← he]
  congr 1

/-! ## Row values -/

theorem rd_toNats (a : Array Int) (ha : a.all (0 ≤ ·) = true) (i : Nat) :
    ((nd (toNats a) i : Nat) : Int) = rd a i := by
  unfold nd rd toNats
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases h : a[i]? with
  | none => simp
  | some x =>
    have hx : x ∈ a := Array.mem_of_getElem? h
    have := (Array.all_eq_true_iff_forall_mem.mp ha) x hx
    simp only [decide_eq_true_eq] at this
    simp [this]

/-- The data of a face evaluation used by the fast loop. -/
def fdOf (wide : Bool) (den : Nat) (e0 e1 : EndData) : FaceData :=
  { F0 := toNats e0.F.f, F1 := toNats e1.F.f, G0 := mkLimbs wide (toNats e0.G.f),
    G1 := mkLimbs wide (toNats e1.G.f), dpl0 := e0.dpl.toNat, dpl1 := e1.dpl.toNat, den := den }

/-- The side conditions on the endpoint data checked by `fastArcs`. -/
structure EndOK (e : EndData) : Prop where
  F : e.F.f.all (0 ≤ ·) = true
  G : e.G.f.all (0 ≤ ·) = true
  dpl : 0 ≤ e.dpl

/-- The four offset row values computed by `rowStep`. -/
def rowV (fd : FaceData) (ms0 ms1 : Mesh) (k g0 g1 v : Nat) : Nat × Nat × Nat × Nat :=
  let c := k * 21
  let c' := (k ^^^ 1) * 21
  let p00 := avgUp fd.G0 fd.den ms0.a1 ms0.a2 ms0.b1 ms0.b2 (c + ms0.ja) (c + ms0.jb)
  let p01 := avgUp fd.G1 fd.den ms0.a1 ms0.a2 ms0.b1 ms0.b2 (c + ms0.ja) (c + ms0.jb)
  let p10 := avgUp fd.G0 fd.den ms1.a1 ms1.a2 ms1.b1 ms1.b2 (c + ms1.ja) (c + ms1.jb)
  let p11 := avgUp fd.G1 fd.den ms1.a1 ms1.a2 ms1.b1 ms1.b2 (c + ms1.ja) (c + ms1.jb)
  let raw0 := nd fd.F0 (c + v)
  let raw1 := nd fd.F1 (c + v)
  let fl0 := nd fd.F0 (c' + v)
  let fl1 := nd fd.F1 (c' + v)
  let o00 := tiltOld g0 raw0 fl0
  let o01 := tiltOld g0 raw1 fl1
  let o10 := tiltOld g1 raw0 fl0
  let o11 := tiltOld g1 raw1 fl1
  let cross := p01 + p10
  let sum := o01 + o10
  (OFF + ms0.Z + o00 - mulUp fd.dpl0 p00,
   OFF + 2 * ms0.Z + ms1.Z + o00 + sum - (mulUp fd.dpl1 p00 + mulUp fd.dpl0 cross),
   OFF + 2 * ms1.Z + ms0.Z + o11 + sum - (mulUp fd.dpl0 p11 + mulUp fd.dpl1 cross),
   OFF + ms1.Z + o11 - mulUp fd.dpl1 p11)

theorem rowStep_eq (fd : FaceData) (ms0 ms1 : Mesh) (k g0 g1 v : Nat) (st : RowSt) :
    rowStep fd ms0 ms1 k g0 g1 v st =
      let r := rowV fd ms0 ms1 k g0 g1 v
      ⟨st.s0.push v r.1, st.s1.push v r.2.1, st.s2.push v r.2.2.1, st.s3.push v r.2.2.2,
        min st.m0 r.1, min st.m1 r.2.1, min st.m2 r.2.2.1, min st.m3 r.2.2.2⟩ := rfl

theorem p1_int (wide : Bool) (den tot x k : Nat) (hd : 0 < den) (m : Mesh) (G : Values)
    (hG : G.f.all (0 ≤ ·) = true) :
    ((avgUp (mkLimbs wide (toNats G.f)) den m.a1 m.a2 m.b1 m.b2 (k * 21 + m.ja) (k * 21 + m.jb)
      : Nat) : Int) =
      ((m.toEnd tot x).A.value G k + (m.toEnd tot x).B.value G k + ((den : Int) - 1)) / den := by
  rw [avgUp_eq _ _ _ _ _ _ _ _ _ hd]
  have h1 : ((den - 1 : Nat) : Int) = (den : Int) - 1 := by omega
  unfold comb4 Mesh.toEnd Branch.value Values.at N
  push_cast [h1, rd_toNats _ hG]
  simp only [add_assoc]

theorem rowV_int (wide : Bool) (den tot x0 x1 k g0 g1 v : Nat) (hd : 0 < den) (e0 e1 : EndData)
    (h0 : EndOK e0) (h1 : EndOK e1) (hg0 : g0 < 17592186044416) (hg1 : g1 < 17592186044416)
    (m0 m1 : Mesh) :
    let r := rowV (fdOf wide den e0 e1) m0 m1 k g0 g1 v
    let a := arcVals e0 e1 ((den : Int) - 1) den k (m0.toEnd tot x0) (m1.toEnd tot x1) g0 g1 v
    (0 < r.1 → (r.1 : Int) = OFF + a.1) ∧ (0 < r.2.1 → (r.2.1 : Int) = OFF + a.2.1) ∧
    (0 < r.2.2.1 → (r.2.2.1 : Int) = OFF + a.2.2.1) ∧
    (0 < r.2.2.2 → (r.2.2.2 : Int) = OFF + a.2.2.2) := by
  have d0 : ((e0.dpl.toNat : Nat) : Int) = e0.dpl := Int.toNat_of_nonneg h0.dpl
  have d1 : ((e1.dpl.toNat : Nat) : Int) = e1.dpl := Int.toNat_of_nonneg h1.dpl
  have p00 := p1_int wide den tot x0 k hd m0 e0.G h0.G
  have p01 := p1_int wide den tot x0 k hd m0 e1.G h1.G
  have p10 := p1_int wide den tot x1 k hd m1 e0.G h0.G
  have p11 := p1_int wide den tot x1 k hd m1 e1.G h1.G
  have r0 := rd_toNats _ h0.F (k * 21 + v)
  have r1 := rd_toNats _ h1.F (k * 21 + v)
  have f0 := rd_toNats _ h0.F ((k ^^^ 1) * 21 + v)
  have f1 := rd_toNats _ h1.F ((k ^^^ 1) * 21 + v)
  have z0 : (m0.toEnd tot x0).Z = (m0.Z : Int) := rfl
  have z1 : (m1.toEnd tot x1).Z = (m1.Z : Int) := rfl
  simp only [rowV, arcVals, fdOf, Values.at, N, Nat.reduceAdd, ← p00, ← p01, ← p10, ← p11, ← r0, ← r1, ← f0, ← f1, z0, z1]
  rw [← tiltOld_int _ _ _ hg0, ← tiltOld_int _ _ _ hg0, ← tiltOld_int _ _ _ hg1,
    ← tiltOld_int _ _ _ hg1]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · rw [Nat.cast_sub (by omega)]
    push_cast [mulUp_int, d0, d1]
    ring


/-! ## Hulls: the stack and the array version agree -/

/-- Keys of a stack, top first. -/
def Stk.keys : Stk → List Nat
  | .nil => []
  | .cons k _ t => k :: t.keys

/-- All values of the stack are `f` of their keys. -/
def Stk.Good (f : Nat → Nat) : Stk → Prop
  | .nil => True
  | .cons k v t => v = f k ∧ t.Good f

/-- The hull stack of the points `(k, f k)`, `k < n`. -/
def hullStk (f : Nat → Nat) : Nat → Stk
  | 0 => .nil
  | n + 1 => (hullStk f n).push n (f n)

theorem Stk.popTo_good (f : Nat → Nat) (k x : Nat) (s : Stk) (h : s.Good f) :
    (s.popTo k x).Good f := by
  induction s with
  | nil => simpa [popTo] using h
  | cons p vp t ih =>
    cases t with
    | nil => simpa [popTo] using h
    | cons i vi t =>
      rw [popTo]
      split_ifs
      · exact h
      · exact ih h.2

/-- Keys strictly decrease and the bottom key is `0`. -/
def Desc0 : List Nat → Prop
  | [] => False
  | [k] => k = 0
  | p :: i :: t => i < p ∧ Desc0 (i :: t)

theorem Stk.popTo_desc (k x : Nat) (s : Stk) (h : Desc0 s.keys) :
    Desc0 (s.popTo k x).keys ∧ (s.popTo k x).keys.headD 0 ≤ s.keys.headD 0 := by
  induction s with
  | nil => exact absurd h (by simp [keys, Desc0])
  | cons p vp t ih =>
    cases t with
    | nil => simpa [popTo] using h
    | cons i vi t =>
      rw [popTo]
      have h' : i < p ∧ Desc0 (i :: t.keys) := h
      split_ifs
      · exact ⟨h, le_rfl⟩
      · have := ih h'.2
        refine ⟨this.1, this.2.trans ?_⟩
        simp only [keys, List.headD_cons]; omega

theorem hullStk_good (f : Nat → Nat) (n : Nat) : (hullStk f n).Good f := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨rfl, Stk.popTo_good _ _ _ _ ih⟩

theorem hullStk_desc (f : Nat → Nat) (n : Nat) :
    Desc0 (hullStk f (n + 1)).keys ∧ (hullStk f (n + 1)).keys.headD 0 = n := by
  induction n with
  | zero => simp [hullStk, Stk.push, Stk.popTo, Stk.keys, Desc0]
  | succ n ih =>
    have h := Stk.popTo_desc (n + 1) (f (n + 1)) _ ih.1
    refine ⟨?_, rfl⟩
    change Desc0 ((n + 1) :: ((hullStk f (n + 1)).popTo (n + 1) (f (n + 1))).keys)
    generalize ((hullStk f (n + 1)).popTo (n + 1) (f (n + 1))).keys = l at h
    cases l with
    | nil => exact absurd h.1 (by simp [Desc0])
    | cons a l =>
      refine ⟨?_, h.1⟩
      have := h.2; rw [ih.2] at this; simp only [List.headD_cons] at this; omega

theorem getElem!_append_two (l : List Nat) (i p : Nat) :
    (l ++ [i, p]).toArray[(l ++ [i, p]).toArray.size - 2]! = i ∧
    (l ++ [i, p]).toArray[(l ++ [i, p]).toArray.size - 1]! = p := by
  constructor <;> simp

/-- `hullPop` on the reversed keys is `popTo`. -/
theorem hullPop_keys (v : Array Int) (f : Nat → Nat) (c : Int) (k : Nat)
    (hk : rd v k = (f k : Int) - c) (s : Stk) (hg : s.Good f) (hd : Desc0 s.keys)
    (hlt : s.keys.headD 0 < k) (hv : ∀ i, i < k → rd v i = (f i : Int) - c) (fuel : Nat)
    (hf : s.keys.length ≤ fuel) :
    hullPop v k fuel s.keys.reverse.toArray = (s.popTo k (f k)).keys.reverse.toArray := by
  induction s generalizing fuel with
  | nil => exact absurd hd (by simp [Stk.keys, Desc0])
  | cons p vp t ih =>
    cases t with
    | nil => cases fuel <;> simp [hullPop, Stk.popTo, Stk.keys]
    | cons i vi t =>
      cases fuel with
      | zero => simp [Stk.keys] at hf
      | succ fuel =>
        have hd' : i < p ∧ Desc0 (i :: t.keys) := hd
        have hp : p < k := hlt
        obtain ⟨hvp, hvi, hg'⟩ := hg
        have hrev : (Stk.cons p vp (.cons i vi t)).keys.reverse = t.keys.reverse ++ [i, p] := by
          simp [Stk.keys]
        rw [hrev, hullPop, Stk.popTo]
        have hsz : (t.keys.reverse ++ [i, p]).toArray.size ≥ 2 := by simp
        rw [if_pos hsz]
        simp only [(getElem!_append_two t.keys.reverse i p).1,
          (getElem!_append_two t.keys.reverse i p).2]
        have hcond : ((rd v p - rd v i) * ((k : Int) - p) < (rd v k - rd v p) * ((p : Int) - i)) ↔
            vp * (k - i) < f k * (p - i) + vi * (k - p) := by
          rw [hk, hv p hp, hv i (hd'.1.trans hp), hvp, hvi]
          rw [← Int.ofNat_lt]
          push_cast [Nat.cast_sub (hd'.1.trans hp).le, Nat.cast_sub hd'.1.le, Nat.cast_sub hp.le]
          constructor <;> intro h <;> nlinarith
        by_cases hc : vp * (k - i) < f k * (p - i) + vi * (k - p)
        · rw [if_pos (hcond.mpr hc), if_pos hc, hrev]
        · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]
          have hpop : (t.keys.reverse ++ [i, p]).toArray.pop =
              (Stk.cons i vi t).keys.reverse.toArray := by
            simp [Stk.keys, List.dropLast_append_of_ne_nil]
          rw [hpop]
          exact ih ⟨hvi, hg'⟩ hd'.2 (hd'.1.trans hp) fuel (by simpa [Stk.keys] using hf)

theorem lowerHull_keys (v : Array Int) (f : Nat → Nat) (c : Int)
    (hv : ∀ i, i < 21 → rd v i = (f i : Int) - c) :
    lowerHull v = (hullStk f 21).keys.reverse.toArray := by
  unfold lowerHull N
  have key : ∀ n ≤ 21, (List.range n).foldl (fun st k => (hullPop v k st.size st).push k) #[] =
      (hullStk f n).keys.reverse.toArray := by
    intro n hn
    induction n with
    | zero => simp [hullStk, Stk.keys]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      have hpush : (hullStk f (n + 1)).keys = n :: ((hullStk f n).popTo n (f n)).keys := rfl
      cases n with
      | zero => simp [hullStk, Stk.keys, Stk.push, Stk.popTo, hullPop]
      | succ n =>
        have hd := hullStk_desc f n
        rw [hullPop_keys v f c (n + 1) (hv _ (by omega)) _ (hullStk_good f _) hd.1
          (by rw [hd.2]; omega) (fun i hi => hv i (by omega)) _ (by simp), hpush]
        simp
  exact key 21 le_rfl

/-! ## The envelope values -/

/-- Contribution of the hull edges (keys listed from the right) to `h` at mesh point `j`. -/
def edgesH (v : Array Int) (least : Int) (j : Nat) : List Nat → Int
  | e :: i :: t =>
    edgesH v least j (i :: t) +
      (if i ≤ j ∧ j < e then
        (if 0 ≤ down (rd v e - rd v i) ((e : Int) - i) then
          rd v i + down (rd v e - rd v i) ((e : Int) - i) * ((j : Int) - i) else least) else 0)
  | _ => 0

/-- Contribution of the hull edges to `g` at mesh point `j`. -/
def edgesG (v : Array Int) (least : Int) (j : Nat) : List Nat → Int
  | e :: i :: t =>
    edgesG v least j (i :: t) +
      (if i ≤ j ∧ j < e then
        (if 0 ≤ down (rd v e - rd v i) ((e : Int) - i) then 0 else
          rd v i + down (rd v e - rd v i) ((e : Int) - i) * ((j : Int) - i) - least) else 0)
  | _ => 0

/-- `h`-value of the split envelope of `v` at `j`. -/
def envH (v : Array Int) (j : Nat) : Int :=
  edgesH v (minVal v) j (lowerHull v).toList.reverse + (if j = 20 then rd v 20 else 0)

/-- `g`-value of the split envelope of `v` at `j`. -/
def envG (v : Array Int) (j : Nat) : Int := edgesG v (minVal v) j (lowerHull v).toList.reverse

/-! ## `Spline.add` on tabulated accumulators -/

/-- Tabulated accumulators. -/
def spOf (J : Nat) (H G : Nat → Nat → Int) : Spline :=
  { h := (Array.range (21 * J)).map fun i => H (i / J) (i % J)
    g := (Array.range (21 * J)).map fun i => G (i / J) (i % J) }

/-- Tabulated array. -/
def tab (J : Nat) (H : Nat → Nat → Int) : Array Int :=
  (Array.range (21 * J)).map fun i => H (i / J) (i % J)

theorem rd_tab (J : Nat) (H : Nat → Nat → Int) (k l : Nat) (hk : k < 21) (hl : l < J) :
    rd (tab J H) (k * J + l) = H k l := by
  have hJ : 0 < J := by omega
  have hi : k * J + l < 21 * J := by nlinarith
  unfold rd tab
  rw [Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_map, Array.getElem?_range, if_pos hi, Option.map_some, Option.getD_some]
  rw [show k * J + l = l + J * k by ring, Nat.add_mul_div_left _ _ hJ, Nat.div_eq_of_lt hl,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.zero_add]

theorem tab_congr (J : Nat) (H H' : Nat → Nat → Int)
    (h : ∀ k l, k < 21 → l < J → H k l = H' k l) : tab J H = tab J H' := by
  unfold tab
  apply Array.map_congr_left
  intro i hi
  have hi : i < 21 * J := by simpa using hi
  have hJ : 0 < J := by rcases Nat.eq_zero_or_pos J with h | h <;> [(subst h; omega); exact h]
  exact h _ _ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)) (Nat.mod_lt _ hJ)

theorem set_tab (J : Nat) (H : Nat → Nat → Int) (k l : Nat) (hk : k < 21) (hl : l < J) (x : Int) :
    (tab J H).set! (k * J + l) x =
      tab J (fun k' l' => if k' = k ∧ l' = l then x else H k' l') := by
  have hJ : 0 < J := by omega
  apply Array.ext_getElem?
  intro i
  have hsz : (tab J H).size = 21 * J := by simp [tab]
  have hkl : k * J + l < 21 * J := by nlinarith
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hsz]
  unfold tab
  rw [Array.getElem?_map, Array.getElem?_map, Array.getElem?_range]
  by_cases hi : i < 21 * J
  swap
  · have : k * J + l ≠ i := by omega
    simp [hi, this]
  · have e : (k * J + l = i) ↔ (i / J = k ∧ i % J = l) := by
      constructor
      · rintro rfl
        rw [show k * J + l = l + J * k by ring, Nat.add_mul_div_left _ _ hJ, Nat.div_eq_of_lt hl,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.zero_add]
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        rw [Nat.mul_comm]; exact Nat.div_add_mod i J
    by_cases h : k * J + l = i
    · have h' := e.mp h
      simp [hi, h, h']
    · have h' : ¬ (i / J = k ∧ i % J = l) := fun h' => h (e.mpr h')
      simp [hi, h, h']

/-- The inner accumulation loop over the groups. -/
theorem accLoop (J : Nat) (wt : Array Int) (k : Nat) (hk : k < 21) (x : Int) (H : Nat → Nat → Int) :
    (List.range J).foldl (fun h l => h.set! (k * J + l) (rd h (k * J + l) + rd wt l * x)) (tab J H) =
      tab J (fun k' l' => H k' l' + rd wt l' * (if k' = k then x else 0)) := by
  have key : ∀ n ≤ J, (List.range n).foldl
      (fun h l => h.set! (k * J + l) (rd h (k * J + l) + rd wt l * x)) (tab J H) =
      tab J (fun k' l' => H k' l' + rd wt l' * (if k' = k ∧ l' < n then x else 0)) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [rd_tab J _ k n hk (by omega), set_tab J _ k n hk (by omega)]
      apply tab_congr
      intro k' l' _ _
      by_cases h1 : k' = k <;> by_cases h2 : l' = n
      · subst h1; subst h2; simp
      · have : (l' < n + 1) ↔ (l' < n) := by omega
        simp [h1, h2, this]
      · simp [h1]
      · simp [h1]
  rw [key J le_rfl]
  apply tab_congr
  intro k' l' _ hl'
  simp [hl']


/-! ## Loop rules -/

/-- Invariant rule for a `for` loop over an index range without early exit. -/
theorem forIn_range'_inv {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type} (s n : Nat)
    (f : Nat → β → m (ForInStep β)) (st : Nat → β)
    (h : ∀ i, i < n → f (s + i) (st i) = pure (ForInStep.yield (st (i + 1)))) :
    forIn (List.range' s n) (st 0) f = pure (st n) := by
  induction n generalizing s st with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.forIn_cons]
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0]
    simp only [pure_bind]
    exact ih (s + 1) (fun i => st (i + 1)) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show s + (i + 1) = s + 1 + i by ring] at this)

/-- The accumulation loop as a monadic loop. -/
theorem accLoopM (J : Nat) (wt : Array Int) (k : Nat) (hk : k < 21) (x : Int) (H : Nat → Nat → Int) :
    (forIn (List.range' 0 J) (tab J H) fun l r =>
      (pure (ForInStep.yield (r.set! (k * J + l) (rd r (k * J + l) + rd wt l * x))) :
        Id (ForInStep (Array Int)))) =
      pure (tab J (fun k' l' => H k' l' + rd wt l' * (if k' = k then x else 0))) := by
  rw [← accLoop J wt k hk x H, ← List.range_eq_range']
  exact List.forIn_pure_yield_eq_foldl ..

/-- The double accumulation loop. -/
theorem accLoopM2 (J : Nat) (wt : Array Int) (k : Nat) (hk : k < 21) (x y : Int)
    (H G : Nat → Nat → Int) :
    (forIn (List.range' 0 J) (⟨tab J G, tab J H⟩ : MProd (Array Int) (Array Int)) fun l r =>
      (pure (ForInStep.yield ⟨r.fst.set! (k * J + l) (rd r.fst (k * J + l) + rd wt l * y),
        r.snd.set! (k * J + l) (rd r.snd (k * J + l) + rd wt l * x)⟩) :
        Id (ForInStep (MProd (Array Int) (Array Int))))) =
      pure ⟨tab J (fun k' l' => G k' l' + rd wt l' * (if k' = k then y else 0)),
        tab J (fun k' l' => H k' l' + rd wt l' * (if k' = k then x else 0))⟩ := by
  rw [← accLoop J wt k hk x H, ← accLoop J wt k hk y G, ← List.range_eq_range']
  rw [List.forIn_pure_yield_eq_foldl]
  congr 1
  generalize tab J G = g0
  generalize tab J H = h0
  induction (List.range J) generalizing g0 h0 with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons]; exact ih _ _

theorem spOf_eq (J : Nat) (H G : Nat → Nat → Int) : spOf J H G = ⟨tab J H, tab J G⟩ := rfl

/-- Value added to `h` on the edge `[i, e)` with rounded slope `r`. -/
def xH (least vi r : Int) (i k : Nat) : Int := if 0 ≤ r then vi + r * ((k : Int) - i) else least
/-- Value added to `g` on the edge `[i, e)` with rounded slope `r`. -/
def xG (least vi r : Int) (i k : Nat) : Int :=
  if 0 ≤ r then 0 else vi + r * ((k : Int) - i) - least

theorem tab_step (J : Nat) (wt : Array Int) (A : Nat → Nat → Int) (x : Nat → Int) (i n : Nat) :
    tab J (fun k l => A k l + rd wt l * (if i ≤ k ∧ k < i + (n + 1) then x k else 0)) =
      tab J (fun k l => A k l + rd wt l * (if i ≤ k ∧ k < i + n then x k else 0) +
        rd wt l * (if k = i + n then x (i + n) else 0)) := by
  apply tab_congr
  intro k l _ _
  by_cases h1 : k = i + n
  · subst h1
    have a1 : i ≤ i + n ∧ i + n < i + (n + 1) := by omega
    have a2 : ¬ (i ≤ i + n ∧ i + n < i + n) := by omega
    rw [if_pos a1, if_neg a2, if_pos rfl]; ring
  · have : (i ≤ k ∧ k < i + (n + 1)) ↔ (i ≤ k ∧ k < i + n) := by omega
    simp only [this, if_neg h1]; ring

/-- State of the loop over one hull edge after `n` mesh points. -/
def edgeSt (J : Nat) (wt : Array Int) (least vi r : Int) (i : Nat) (H G : Nat → Nat → Int) (n : Nat) :
    MProd (Array Int) (Array Int) :=
  ⟨tab J (fun k l => G k l + rd wt l * (if i ≤ k ∧ k < i + n then xG least vi r i k else 0)),
    tab J (fun k l => H k l + rd wt l * (if i ≤ k ∧ k < i + n then xH least vi r i k else 0))⟩

/-- The loop over one hull edge. -/
theorem edgeLoop (J : Nat) (wt : Array Int) (least vi r : Int) (i e : Nat) (he : e ≤ 21)
    (H G : Nat → Nat → Int) :
    (forIn (List.range' i (e - i)) (⟨tab J G, tab J H⟩ : MProd (Array Int) (Array Int))
      fun k (s : MProd (Array Int) (Array Int)) =>
        if r ≥ 0 then
          (fun a => ForInStep.yield ⟨s.fst, a⟩) <$>
            forIn (List.range' 0 J) s.snd fun l s' =>
              pure (ForInStep.yield (s'.set! (k * J + l)
                (rd s' (k * J + l) + rd wt l * (vi + r * ((k : Int) - i)))))
        else
          (fun a => ForInStep.yield ⟨a.fst, a.snd⟩) <$>
            forIn (List.range' 0 J) (⟨s.fst, s.snd⟩ : MProd (Array Int) (Array Int)) fun l s' =>
              pure (ForInStep.yield
                ⟨s'.fst.set! (k * J + l)
                    (rd s'.fst (k * J + l) + rd wt l * (vi + r * ((k : Int) - i) - least)),
                  s'.snd.set! (k * J + l) (rd s'.snd (k * J + l) + rd wt l * least)⟩) :
        Id (MProd (Array Int) (Array Int))) =
      pure ⟨tab J (fun k l => G k l + rd wt l * (if i ≤ k ∧ k < e then xG least vi r i k else 0)),
        tab J (fun k l => H k l + rd wt l * (if i ≤ k ∧ k < e then xH least vi r i k else 0))⟩ := by
  have h0 : (⟨tab J G, tab J H⟩ : MProd (Array Int) (Array Int)) =
      edgeSt J wt least vi r i H G 0 := by
    have : ∀ k, ¬ (i ≤ k ∧ k < i) := by intro k; omega
    simp [edgeSt, this]
  rw [h0, forIn_range'_inv (m := Id)]
  · have hiff : ∀ k, (i ≤ k ∧ k < i + (e - i)) ↔ (i ≤ k ∧ k < e) := by intro k; omega
    simp only [edgeSt, hiff]
  · intro n hn
    have hk : i + n < 21 := by omega
    unfold edgeSt
    by_cases hr : 0 ≤ r
    · rw [if_pos (show r ≥ 0 from hr)]
      simp only []
      rw [accLoopM J wt (i + n) hk, map_pure]
      simp only [tab_step]
      have e1 : tab J (fun k l => G k l + rd wt l * (if i ≤ k ∧ k < i + n then xG least vi r i k else 0) +
          rd wt l * (if k = i + n then xG least vi r i (i + n) else 0)) =
          tab J (fun k l => G k l + rd wt l * (if i ≤ k ∧ k < i + n then xG least vi r i k else 0)) := by
        apply tab_congr; intro k l _ _; simp [xG, hr]
      rw [e1]
      simp only [xH, hr, if_true]
    · rw [if_neg (show ¬ r ≥ 0 from hr)]
      simp only []
      rw [accLoopM2 J wt (i + n) hk, map_pure]
      simp only [tab_step]
      simp only [xH, xG, hr, if_false]

theorem edgesH_cons (v : Array Int) (least : Int) (j e i : Nat) (t : List Nat) :
    edgesH v least j (e :: i :: t) = edgesH v least j (i :: t) +
      (if i ≤ j ∧ j < e then xH least (rd v i) (down (rd v e - rd v i) ((e : Int) - i)) i j else 0) := by
  simp only [edgesH, xH]

theorem edgesG_cons (v : Array Int) (least : Int) (j e i : Nat) (t : List Nat) :
    edgesG v least j (e :: i :: t) = edgesG v least j (i :: t) +
      (if i ≤ j ∧ j < e then xG least (rd v i) (down (rd v e - rd v i) ((e : Int) - i)) i j else 0) := by
  simp only [edgesG, xG]

/-- State of the outer loop of `Spline.add` after `m` edges. -/
def addSt (v wt : Array Int) (J : Nat) (H G : Nat → Nat → Int) (least : Int) (hl : List Nat)
    (m : Nat) : MProd (Array Int) (Array Int) :=
  ⟨tab J (fun k l => G k l + rd wt l * edgesG v least k (hl.take (m + 1)).reverse),
    tab J (fun k l => H k l + rd wt l * edgesH v least k (hl.take (m + 1)).reverse)⟩

theorem addSt_zero (v wt : Array Int) (J : Nat) (H G : Nat → Nat → Int) (least : Int) (hl : List Nat) :
    (⟨tab J G, tab J H⟩ : MProd (Array Int) (Array Int)) = addSt v wt J H G least hl 0 := by
  have : ∀ k, edgesH v least k (hl.take (0 + 1)).reverse = 0 ∧
      edgesG v least k (hl.take (0 + 1)).reverse = 0 := by
    intro k; cases hl <;> simp [edgesH, edgesG]
  unfold addSt
  simp only [(this _).1, (this _).2, mul_zero, add_zero]

theorem add_spOf (v wt : Array Int) (J : Nat) (H G : Nat → Nat → Int)
    (hb : ∀ x ∈ (lowerHull v).toList, x < 21) :
    (spOf J H G).add v wt J =
      spOf J (fun k l => H k l + rd wt l * envH v k) (fun k l => G k l + rd wt l * envG v k) := by
  unfold Spline.add
  simp only [Std.Range.forIn_eq_forIn_range', Std.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, Id.run, bind_pure_comp, map_pure, spOf_eq]
  unfold envH envG
  generalize minVal v = least
  generalize lowerHull v = hull at *
  rw [addSt_zero v wt J H G least hull.toList, forIn_range'_inv (m := Id)]
  · simp only [pure_bind]
    have htake : hull.toList.take (hull.size - 1 + 1) = hull.toList := by
      apply List.take_of_length_le
      simp only [Array.length_toList]; omega
    unfold addSt
    simp only [htake]
    rw [show N = 20 from rfl, accLoopM J wt 20 (by omega)]
    simp only [map_pure]
    change (⟨_, _⟩ : Spline) = _
    congr 1
    apply tab_congr
    intro k l _ _
    by_cases h : k = 20
    · subst h; simp; ring
    · simp [h]
  · intro m hm
    have hm1 : m < hull.toList.length := by simp only [Array.length_toList]; omega
    have hm2 : m + 1 < hull.toList.length := by simp only [Array.length_toList]; omega
    have hgi : hull[1 + m - 1]! = hull.toList[m] := by
      have : 1 + m - 1 = m := by omega
      rw [this, getElem!_pos hull m (by simpa using hm1)]; simp
    have hge : hull[1 + m]! = hull.toList[m + 1] := by
      have : 1 + m = m + 1 := by omega
      rw [this, getElem!_pos hull (m + 1) (by simpa using hm2)]; simp
    have he21 : hull.toList[m + 1] < 21 := hb _ (List.getElem_mem _)
    have hrev : (hull.toList.take (m + 1 + 1)).reverse =
        hull.toList[m + 1] :: hull.toList[m] :: (hull.toList.take m).reverse := by
      rw [List.take_succ_eq_append_getElem hm2, List.take_succ_eq_append_getElem hm1]; simp
    have hrev' : (hull.toList.take (m + 1)).reverse =
        hull.toList[m] :: (hull.toList.take m).reverse := by
      rw [List.take_succ_eq_append_getElem hm1]; simp
    simp only [hgi, hge]
    unfold addSt
    simp only [hrev, hrev']
    rw [edgeLoop J wt least _ _ _ _ he21.le]
    simp only [map_pure, edgesH_cons, edgesG_cons, mul_add, add_assoc]


/-! ## Minima -/

/-- Running minimum of `f` on `[0, n)`, starting from `BIG`. -/
def minN (f : Nat → Nat) : Nat → Nat
  | 0 => BIG
  | n + 1 => min (minN f n) (f n)

theorem minN_le (f : Nat → Nat) (n i : Nat) (h : i < n) : minN f n ≤ f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact (min_le_left _ _).trans (ih h)
    · exact min_le_right _ _

theorem minN_attained (f : Nat → Nat) (n : Nat) (h : minN f n < BIG) : ∃ i, i < n ∧ minN f n = f i := by
  induction n with
  | zero => exact absurd h (lt_irrefl _)
  | succ n ih =>
    rw [minN] at h ⊢
    rcases le_total (minN f n) (f n) with h1 | h1
    · rw [min_eq_left h1] at h ⊢
      obtain ⟨i, hi, e⟩ := ih h
      exact ⟨i, by omega, e⟩
    · exact ⟨n, by omega, min_eq_right h1⟩

theorem foldl_min_spec (v : Array Int) (l : List Nat) (m : Int) :
    let r := l.foldl (fun m k => min m (rd v k)) m
    (r ≤ m) ∧ (∀ k ∈ l, r ≤ rd v k) ∧ (r = m ∨ ∃ k ∈ l, r = rd v k) := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (min m (rd v a))
    refine ⟨h1.trans (min_le_left _ _), ?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact h1.trans (min_le_right _ _)
      · exact h2 k hk
    · rcases h3 with h3 | ⟨k, hk, h3⟩
      · rcases le_total m (rd v a) with h | h
        · left; rw [h3, min_eq_left h]
        · right; exact ⟨a, by simp, by rw [h3, min_eq_right h]⟩
      · right; exact ⟨k, by simp [hk], h3⟩

theorem minVal_eq (v : Array Int) (f : Nat → Nat) (c : Int)
    (hv : ∀ i, i < 21 → rd v i = (f i : Int) - c) (hm : minN f 21 < BIG) :
    minVal v = (minN f 21 : Int) - c := by
  unfold minVal N
  obtain ⟨_, h2, h3⟩ := foldl_min_spec v (List.range (20 + 1)) (rd v 0)
  obtain ⟨i, hi, e⟩ := minN_attained f 21 hm
  apply le_antisymm
  · rw [e, ← hv i hi]; exact h2 i (List.mem_range.mpr hi)
  · rcases h3 with h3 | ⟨k, hk, h3⟩
    · rw [h3, hv 0 (by omega)]
      have := minN_le f 21 0 (by omega); omega
    · have hk := List.mem_range.mp hk
      rw [h3, hv k hk]
      have := minN_le f 21 k hk; omega

/-! ## Emission of the rows -/

theorem range_succ_reverse (n : Nat) : (List.range (n + 1)).reverse = n :: (List.range n).reverse := by
  rw [List.range_succ, List.reverse_append]; rfl

theorem emitUp_spec (vi r cnt : Nat) (o : Rows) :
    (emitUp vi r cnt o).h.toList = o.h.toList ++ (List.range cnt).reverse.map (fun m => vi + r * m) ∧
    (emitUp vi r cnt o).g.toList = o.g.toList ++ (List.range cnt).reverse.map (fun _ => 32) := by
  induction cnt generalizing o with
  | zero => simp [emitUp]
  | succ n ih =>
    obtain ⟨h, g⟩ := o
    rw [emitUp, (ih _).1, (ih _).2, range_succ_reverse]
    simp

theorem emitDn_spec (least vi r cnt : Nat) (o : Rows) :
    (emitDn least vi r cnt o).h.toList = o.h.toList ++ (List.range cnt).reverse.map (fun _ => least) ∧
    (emitDn least vi r cnt o).g.toList = o.g.toList ++
      (List.range cnt).reverse.map (fun m => vi + 32 - (r * m + least)) := by
  induction cnt generalizing o with
  | zero => simp [emitDn]
  | succ n ih =>
    obtain ⟨h, g⟩ := o
    rw [emitDn, (ih _).1, (ih _).2, range_succ_reverse]
    simp

/-- Beyond the top key the edge sums vanish. -/
theorem edges_zero (v : Array Int) (L : Int) (j : Nat) (l : List Nat) (hd : Desc0 l)
    (hj : l.headD 0 ≤ j) : edgesH v L j l = 0 ∧ edgesG v L j l = 0 := by
  induction l with
  | nil => simp [edgesH, edgesG]
  | cons e t ih =>
    cases t with
    | nil => simp [edgesH, edgesG]
    | cons i t =>
      have hd' : i < e ∧ Desc0 (i :: t) := hd
      simp only [List.headD_cons] at hj
      have := ih hd'.2 (by simp only [List.headD_cons]; omega)
      have h1 : ¬ (i ≤ j ∧ j < e) := by omega
      rw [edgesH_cons, edgesG_cons, this.1, this.2, if_neg h1, if_neg h1]; simp

theorem emitHull_spec (v : Array Int) (f : Nat → Nat) (least : Nat)
    (hv : ∀ i, i < 21 → rd v i = (f i : Int) - OFF) (hl : ∀ i, i < 21 → least ≤ f i)
    (s : Stk) (hg : s.Good f) (hd : Desc0 s.keys) (h20 : s.keys.headD 0 ≤ 20) (o : Rows) :
    (emitHull least s o).h.toList = o.h.toList ++ (List.range (s.keys.headD 0)).reverse.map
      (fun j => (edgesH v ((least : Int) - OFF) j s.keys + OFF).toNat) ∧
    (emitHull least s o).g.toList = o.g.toList ++ (List.range (s.keys.headD 0)).reverse.map
      (fun j => (edgesG v ((least : Int) - OFF) j s.keys + 32).toNat) := by
  induction s generalizing o with
  | nil => exact absurd hd (by simp [Stk.keys, Desc0])
  | cons e ve t ih =>
    cases t with
    | nil =>
      have : e = 0 := hd
      subst this
      simp [emitHull, Stk.keys]
    | cons i vi t =>
      have hd' : i < e ∧ Desc0 (i :: t.keys) := hd
      obtain ⟨hie, hdt⟩ := hd'
      obtain ⟨hve, hvi, hgt⟩ := hg
      have he20 : e ≤ 20 := h20
      have hrdi := hv i (by omega)
      have hrde := hv e (by omega)
      rw [← hvi] at hrdi
      rw [← hve] at hrde
      have hle : least ≤ ve := by rw [hve]; exact hl e (by omega)
      have ih' := fun o => ih ⟨hvi, hgt⟩ hdt (by simp only [Stk.keys, List.headD_cons]; omega) o
      have hk : (Stk.cons e ve (.cons i vi t)).keys = e :: i :: t.keys := rfl
      have hk' : (Stk.cons i vi t).keys = i :: t.keys := rfl
      rw [emitHull, (ih' _).1, (ih' _).2, hk, hk']
      simp only [List.headD_cons]
      have hsplit : (List.range e).reverse =
          ((List.range (e - i)).reverse.map (i + ·)) ++ (List.range i).reverse := by
        conv_lhs => rw [show e = i + (e - i) by omega, List.range_add]
        simp
      -- the part left of `i` is unchanged
      have hlow : ∀ j ∈ (List.range i).reverse,
          edgesH v ((least : Int) - OFF) j (e :: i :: t.keys) = edgesH v ((least : Int) - OFF) j (i :: t.keys) ∧
          edgesG v ((least : Int) - OFF) j (e :: i :: t.keys) = edgesG v ((least : Int) - OFF) j (i :: t.keys) := by
        intro j hj
        have hj : j < i := by simpa using hj
        have h1 : ¬ (i ≤ j ∧ j < e) := by omega
        rw [edgesH_cons, edgesG_cons, if_neg h1, if_neg h1]; simp
      have hhigh : ∀ m, m < e - i →
          edgesH v ((least : Int) - OFF) (i + m) (e :: i :: t.keys) =
            xH ((least : Int) - OFF) (rd v i) (down (rd v e - rd v i) ((e : Int) - i)) i (i + m) ∧
          edgesG v ((least : Int) - OFF) (i + m) (e :: i :: t.keys) =
            xG ((least : Int) - OFF) (rd v i) (down (rd v e - rd v i) ((e : Int) - i)) i (i + m) := by
        intro m hm
        have h1 : i ≤ i + m ∧ i + m < e := by omega
        have h0 := edges_zero v ((least : Int) - OFF) (i + m) (i :: t.keys) hdt
          (by simp only [List.headD_cons]; omega)
        rw [edgesH_cons, edgesG_cons, if_pos h1, if_pos h1, h0.1, h0.2]; simp
      have hdiff : rd v e - rd v i = (ve : Int) - vi := by rw [hrde, hrdi]; ring
      have hlen : ((e : Int) - i) = ((e - i : Nat) : Int) := by omega
      have hpos : 0 < e - i := by omega
      rw [hsplit]
      simp only [List.map_append, List.map_map, ← List.append_assoc]
      constructor
      · congr 1
        · by_cases hc : vi ≤ ve
          · rw [if_pos hc, (emitUp_spec _ _ _ _).1]
            congr 1
            apply List.map_congr_left
            intro m hm
            have hm : m < e - i := by simpa using hm
            have hr : down (rd v e - rd v i) ((e : Int) - i) = (((ve - vi) / (e - i) : Nat) : Int) := by
              rw [hdiff, hlen]; unfold down; push_cast [Nat.cast_sub hc]; rfl
            simp only [Function.comp, (hhigh m hm).1, hr, xH]
            rw [if_pos (by positivity), hrdi]
            have : ((vi : Int) - OFF + (((ve - vi) / (e - i) : Nat) : Int) * (((i + m : Nat) : Int) - i) + OFF) =
                ((vi + (ve - vi) / (e - i) * m : Nat) : Int) := by push_cast; ring
            rw [this, Int.toNat_natCast]
          · rw [if_neg hc, (emitDn_spec _ _ _ _ _).1]
            congr 1
            apply List.map_congr_left
            intro m hm
            have hm : m < e - i := by simpa using hm
            have hr : ¬ 0 ≤ down (rd v e - rd v i) ((e : Int) - i) := by
              rw [hdiff, hlen]; unfold down
              have := Int.ediv_neg_of_neg_of_pos (a := (ve : Int) - vi) (b := ((e - i : Nat) : Int)) (by omega) (by omega)
              omega
            simp only [Function.comp, (hhigh m hm).1, xH, if_neg hr]
            have : ((least : Int) - OFF + OFF) = (least : Int) := by ring
            rw [this, Int.toNat_natCast]
        · apply List.map_congr_left
          intro j hj; rw [(hlow j hj).1]
      · congr 1
        · by_cases hc : vi ≤ ve
          · rw [if_pos hc, (emitUp_spec _ _ _ _).2]
            congr 1
            apply List.map_congr_left
            intro m hm
            have hm : m < e - i := by simpa using hm
            have hr : 0 ≤ down (rd v e - rd v i) ((e : Int) - i) := by
              rw [hdiff, hlen]; unfold down; exact Int.ediv_nonneg (by omega) (by omega)
            simp only [Function.comp, (hhigh m hm).2, xG, if_pos hr]; rfl
          · rw [if_neg hc, (emitDn_spec _ _ _ _ _).2]
            congr 1
            apply List.map_congr_left
            intro m hm
            have hm : m < e - i := by simpa using hm
            generalize hd1 : e - i = d at *
            set rr := (vi - ve + (d - 1)) / d with hrr
            have hr1 : down (rd v e - rd v i) ((e : Int) - i) = -(rr : Int) := by
              rw [hdiff, hlen]; unfold down
              rw [hrr]; push_cast [Nat.cast_sub (show ve ≤ vi by omega), Nat.cast_sub (show 1 ≤ d by omega)]
              have hd0 : (0 : Int) < d := by omega
              have h3 := Int.emod_add_mul_ediv ((vi : Int) - ve + (d - 1)) d
              have h4 := Int.emod_nonneg ((vi : Int) - ve + (d - 1)) hd0.ne'
              have h5 := Int.emod_lt_of_pos ((vi : Int) - ve + (d - 1)) hd0
              generalize ((vi : Int) - ve + (d - 1)) / d = q at *
              rw [Int.ediv_eq_iff_of_pos hd0]
              constructor <;> nlinarith
            have hrpos : 0 < rr := Nat.div_pos (by omega) hpos
            have hr : ¬ 0 ≤ down (rd v e - rd v i) ((e : Int) - i) := by rw [hr1]; omega
            have hbound : rr * m + least ≤ vi + 32 := by
              have h3 : rr * d ≤ vi - ve + (d - 1) := Nat.div_mul_le_self _ _
              have h4 : rr * m ≤ rr * d := Nat.mul_le_mul_left _ hm.le
              omega
            simp only [Function.comp, (hhigh m hm).2, xG, if_neg hr]
            rw [hr1, hrdi]
            have : ((vi : Int) - OFF + -(rr : Int) * (((i + m : Nat) : Int) - i) - ((least : Int) - OFF) + 32) =
                ((vi + 32 - (rr * m + least) : Nat) : Int) := by
              rw [Nat.cast_sub hbound]; push_cast; ring
            rw [this, Int.toNat_natCast]
        · apply List.map_congr_left
          intro j hj; rw [(hlow j hj).2]


/-! ## Whole rows -/

/-- A row of 21 values in emission order (mesh point `20` first). -/
def rowList (e : Nat → Nat) : List Nat := (List.range 21).reverse.map e

theorem rowList_eq (e : Nat → Nat) : rowList e = e 20 :: (List.range 20).reverse.map e := by
  have h := congrArg (List.map e) (range_succ_reverse 20)
  simpa only [List.map_cons] using h

theorem hullStk_succ (f : Nat → Nat) (n : Nat) :
    hullStk f (n + 1) = .cons n (f n) ((hullStk f n).popTo n (f n)) := rfl

theorem minN_succ (f : Nat → Nat) (n : Nat) : minN f (n + 1) = min (minN f n) (f n) := rfl
theorem minN_zero (f : Nat → Nat) : minN f 0 = BIG := rfl
theorem hullStk_push (f : Nat → Nat) (n : Nat) : hullStk f (n + 1) = (hullStk f n).push n (f n) := rfl
theorem hullStk_zero (f : Nat → Nat) : hullStk f 0 = .nil := rfl

attribute [local irreducible] hullStk minN

/-- Facts about a reference row needed for the matrix representation. -/
structure GoodRow (v : Array Int) : Prop where
  hull : ∀ x ∈ (lowerHull v).toList, x < 21
  h : ∀ j, 0 ≤ envH v j + OFF
  g : ∀ j, 0 ≤ envG v j + 32

/-- The row matrices `r` hold the split envelopes of the rows `vs`. -/
structure RowsRel (r : Rows) (vs : List (Array Int)) : Prop where
  h : r.h.toList = vs.flatMap fun v => rowList fun j => (envH v j + OFF).toNat
  g : r.g.toList = vs.flatMap fun v => rowList fun j => (envG v j + 32).toNat
  good : ∀ v ∈ vs, GoodRow v

theorem edges_nonneg (v : Array Int) (f : Nat → Nat) (least : Nat)
    (hv : ∀ i, i < 21 → rd v i = (f i : Int) - OFF) (hl : ∀ i, i < 21 → least ≤ f i)
    (l : List Nat) (hd : Desc0 l) (h20 : l.headD 0 ≤ 20) (j : Nat) :
    0 ≤ edgesH v ((least : Int) - OFF) j l + OFF ∧ 0 ≤ edgesG v ((least : Int) - OFF) j l + 32 := by
  induction l with
  | nil => exact absurd hd (by simp [Desc0])
  | cons e t ih =>
    cases t with
    | nil => simp [edgesH, edgesG, OFF]
    | cons i t =>
      have hd' : i < e ∧ Desc0 (i :: t) := hd
      have he20 : e ≤ 20 := h20
      have ih' := ih hd'.2 (by simp only [List.headD_cons]; omega)
      rw [edgesH_cons, edgesG_cons]
      by_cases h1 : i ≤ j ∧ j < e
      · have h0 := edges_zero v ((least : Int) - OFF) j (i :: t) hd'.2 (by simpa using h1.1)
        rw [if_pos h1, if_pos h1, h0.1, h0.2, hv i (by omega), hv e (by omega)]
        have hle := hl e (by omega)
        have hle' := hl i (by omega)
        unfold xH xG down
        have hd0 : (0 : Int) < (e : Int) - i := by omega
        have h3 := Int.emod_add_mul_ediv ((f e : Int) - OFF - ((f i : Int) - OFF)) ((e : Int) - i)
        have h5 := Int.emod_lt_of_pos ((f e : Int) - OFF - ((f i : Int) - OFF)) hd0
        generalize ((f e : Int) - OFF - ((f i : Int) - OFF)) / ((e : Int) - i) = r at *
        have hj : (0 : Int) ≤ (j : Int) - i := by omega
        have hj' : (j : Int) - i ≤ (e : Int) - i := by omega
        constructor
        · split_ifs with hr
          · have := mul_nonneg hr hj; omega
          · omega
        · split_ifs with hr
          · omega
          · have : r * ((e : Int) - i) ≤ r * ((j : Int) - i) := by nlinarith
            have h6 : ((e : Int) - i) * r = r * ((e : Int) - i) := by ring
            omega
      · rw [if_neg h1, if_neg h1, add_zero, add_zero]; exact ih'

theorem keys_lt (s : List Nat) (hd : Desc0 s) : ∀ x ∈ s, x ≤ s.headD 0 := by
  induction s with
  | nil => simp
  | cons e t ih =>
    cases t with
    | nil => simp
    | cons i t =>
      have hd' : i < e ∧ Desc0 (i :: t) := hd
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · have := ih hd'.2 x hx
        simp only [List.headD_cons] at this ⊢; omega

theorem emitRow_aux (v : Array Int) (f : Nat → Nat) (least : Nat) (s : Stk) (t : Stk)
    (hst : s = .cons 20 (f 20) t) (hv : ∀ i, i < 21 → rd v i = (f i : Int) - OFF)
    (hmin : minVal v = (least : Int) - OFF) (hle : ∀ i, i < 21 → least ≤ f i)
    (hd : Desc0 s.keys) (hgood : s.Good f) (hkeys : (lowerHull v).toList.reverse = s.keys)
    (r : Rows) (vs : List (Array Int)) (hr : RowsRel r vs) :
    RowsRel (emitRow least s r) (vs ++ [v]) := by
  have hhead : s.keys.headD 0 = 20 := by rw [hst]; rfl
  have hnn := edges_nonneg v f least hv hle _ hd hhead.le
  have hv20 := hv 20 (by omega)
  have eH : ∀ j, envH v j = edgesH v ((least : Int) - OFF) j s.keys +
      (if j = 20 then rd v 20 else 0) := by intro j; unfold envH; rw [hkeys, hmin]
  have eG : ∀ j, envG v j = edgesG v ((least : Int) - OFF) j s.keys := by
    intro j; unfold envG; rw [hkeys, hmin]
  have z20 := edges_zero v ((least : Int) - OFF) 20 _ hd hhead.le
  have hout := emitHull_spec v f least hv hle s hgood hd hhead.le ⟨r.h.push (f 20), r.g.push 32⟩
  have hem : emitRow least s r = emitHull least s ⟨r.h.push (f 20), r.g.push 32⟩ := by
    rw [hst]; obtain ⟨h, g⟩ := r; rfl
  rw [hem]
  rw [hhead] at hout
  generalize emitHull least s ⟨r.h.push (f 20), r.g.push 32⟩ = out at *
  refine ⟨?_, ?_, ?_⟩
  · rw [hout.1, List.flatMap_append, ← hr.h]
    simp only [Array.toList_push, List.append_assoc, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    refine congrArg (r.h.toList ++ ·) ?_
    rw [rowList_eq, eH 20, z20.1, if_pos rfl, hv20]
    have : (0 + ((f 20 : Int) - OFF) + OFF) = (f 20 : Int) := by ring
    rw [this, Int.toNat_natCast]
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro j hj
    have hj : j < 20 := by simpa using hj
    rw [eH j, if_neg (by omega), add_zero]
  · rw [hout.2, List.flatMap_append, ← hr.g]
    simp only [Array.toList_push, List.append_assoc, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    refine congrArg (r.g.toList ++ ·) ?_
    rw [rowList_eq, eG 20, z20.2]
    simp only [List.cons_append, List.nil_append, eG, zero_add]
    rfl
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hr.good w hw
    · have : w = v := by simpa using hw
      subst this
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        have hx' : x ∈ s.keys := by rw [← hkeys]; simpa using hx
        have := keys_lt _ hd x hx'
        rw [hhead] at this; omega
      · intro j
        rw [eH j]
        by_cases h : j = 20
        · subst h; rw [z20.1, if_pos rfl, hv20]; omega
        · rw [if_neg h, add_zero]; exact (hnn j).1
      · intro j; rw [eG j]; exact (hnn j).2

theorem hullStk_facts (v : Array Int) (f : Nat → Nat)
    (hv : ∀ i, i < 21 → rd v i = (f i : Int) - OFF) (s : Stk) (hs : hullStk f 21 = s) :
    (lowerHull v).toList.reverse = s.keys ∧ (∃ t, s = .cons 20 (f 20) t) ∧ Desc0 s.keys ∧
      s.Good f := by
  have h1 := lowerHull_keys v f OFF hv
  have h2 := hullStk_good f 21
  have h3 : hullStk f 21 = _ := hullStk_succ f 20
  have h4 : Desc0 (hullStk f 21).keys := (hullStk_desc f 20).1
  rw [hs] at h1 h2 h3 h4
  exact ⟨by rw [h1]; simp, ⟨_, h3⟩, h4, h2⟩

theorem emitRow_spec (v : Array Int) (f : Nat → Nat) (hv : ∀ i, i < 21 → rd v i = (f i : Int) - OFF)
    (least : Nat) (hl : minN f 21 = least) (s : Stk) (hs : hullStk f 21 = s)
    (hm : least < BIG) (r : Rows) (vs : List (Array Int)) (hr : RowsRel r vs) :
    RowsRel (emitRow least s r) (vs ++ [v]) := by
  have hmin := minVal_eq v f OFF hv (by rw [hl]; exact hm)
  have hle := fun i hi => minN_le f 21 i hi
  rw [hl] at hmin hle
  obtain ⟨hk, ⟨t, hst⟩, hd, hg⟩ := hullStk_facts v f hv s hs
  exact emitRow_aux v f least s t hst hv hmin hle hd hg hk r vs hr

/-! ## Weighted sums -/

theorem dotLoop_spec (w1 w0 es : Array Nat) (n g p a b c d : Nat) :
    dotLoop w1 w0 es n g p a b c d =
      a * 2251799813685248 + b * 134217728 + c * 16777216 + d +
        ((List.range n).map fun t =>
          (nd w1 (g + t) * 134217728 + nd w0 (g + t)) * nd es (p + 21 * t)).sum := by
  induction n generalizing g p a b c d with
  | zero => simp [dotLoop]
  | succ n ih =>
    rw [dotLoop, ih, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    have he : nd es p = nd es p / 16777216 * 16777216 + nd es p % 16777216 := by omega
    have hf : ((fun t => (nd w1 (g + t) * 134217728 + nd w0 (g + t)) * nd es (p + 21 * t)) ∘ Nat.succ) =
        fun t => (nd w1 (g + 1 + t) * 134217728 + nd w0 (g + 1 + t)) * nd es (p + 21 + 21 * t) := by
      funext t
      simp only [Function.comp, Nat.succ_eq_add_one]
      rw [show g + (t + 1) = g + 1 + t by ring, show p + 21 * (t + 1) = p + 21 + 21 * t by ring]
    rw [hf]
    simp only [Nat.add_zero, Nat.mul_zero]
    conv_rhs => rw [he]
    ring

theorem nd_flat (vs : List (Array Int)) (E : Array Int → Nat → Nat) (es : Array Nat)
    (h : es.toList = vs.flatMap fun v => rowList (E v)) (t j : Nat) (ht : t < vs.length)
    (hj : j < 21) : nd es (20 - j + 21 * t) = E vs[t] j := by
  have hnd : ∀ i, nd es i = es.toList.getD i 0 := by
    intro i; unfold nd; rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  rw [hnd, h]
  clear h hnd
  induction vs generalizing t with
  | nil => simp at ht
  | cons v vs ih =>
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD]
    have hlen : (rowList (E v)).length = 21 := by simp [rowList]
    cases t with
    | zero =>
      rw [List.getElem?_append_left (by rw [hlen]; omega)]
      unfold rowList
      rw [List.getElem?_map, List.getElem?_reverse (by simp; omega), List.length_range]
      have : 21 - 1 - (20 - j + 21 * 0) = j := by omega
      rw [this, List.getElem?_range hj]; rfl
    | succ t =>
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen,
        show 20 - j + 21 * (t + 1) - 21 = 20 - j + 21 * t by omega, ← List.getD_eq_getElem?_getD]
      rw [ih t (by simpa using ht)]
      simp

/-- Processed arcs: their four reference rows and their weights. -/
abbrev ArcL := List ((Nat → Array Int) × Array Int)

/-- Accumulated spline of Bernstein index `i`. -/
def sumSp (J : Nat) (L : ArcL) (i : Nat) : Spline :=
  spOf J (fun k l => (L.map fun a => rd a.2 l * envH (a.1 i) k).sum)
    (fun k l => (L.map fun a => rd a.2 l * envG (a.1 i) k).sum)

theorem sum_range_getElem {α : Type} (L : List α) (f : α → Int) (g : Nat → Int)
    (h : ∀ t (ht : t < L.length), g t = f L[t]) :
    ((List.range L.length).map g).sum = (L.map f).sum := by
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact h i (by simpa using h2)

/-- The transposed weights of `mkFLaw`, for a list of weight vectors. -/
structure WtsRel (fl : FLaw) (J : Nat) (ws : List (Array Int)) : Prop where
  n : fl.nArcs = ws.length
  w : ∀ l, l < J → ∀ t (ht : t < ws.length),
    ((nd (fl.w1.getD l #[]) t * 134217728 + nd (fl.w0.getD l #[]) t : Nat) : Int) = rd ws[t] l
  s : ∀ l, l < J → ((nd fl.sumW l : Nat) : Int) = (ws.map fun wt => rd wt l).sum

theorem col_spec (fl : FLaw) (J l j : Nat) (hl : l < J) (hj : j < 21) (L : ArcL) (i off : Nat)
    (hw : WtsRel fl J (L.map (·.2))) (m : Array Nat) (E : Array Int → Nat → Int)
    (hE : ∀ a ∈ L, 0 ≤ E (a.1 i) j + off)
    (hm : m.toList = (L.map (·.1 i)).flatMap fun v => rowList fun j => (E v j + off).toNat) :
    ((dotLoop (fl.w1.getD l #[]) (fl.w0.getD l #[]) m fl.nArcs 0 (20 - j) 0 0 0 0 : Nat) : Int) -
        ((off * nd fl.sumW l : Nat) : Int) =
      (L.map fun a => rd a.2 l * E (a.1 i) j).sum := by
  have hn : fl.nArcs = L.length := by rw [hw.n]; simp
  rw [dotLoop_spec, hn]
  push_cast [hw.s l hl]
  simp only [zero_add, List.map_map]
  have h1 : ((List.range L.length).map (Nat.cast ∘ fun t =>
      (nd (fl.w1.getD l #[]) t * 134217728 + nd (fl.w0.getD l #[]) t) * nd m (20 - j + 21 * t)) :
      List Int).sum = (L.map fun a => rd a.2 l * (E (a.1 i) j + off)).sum := by
    apply sum_range_getElem
    intro t ht
    have h2 := hw.w l hl t (by simpa using ht)
    have h3 := nd_flat (L.map (·.1 i)) (fun v j => (E v j + off).toNat) m hm t j (by simpa using ht) hj
    simp only [Function.comp]
    rw [h3]
    push_cast at h2 ⊢
    rw [h2]
    simp only [List.getElem_map]
    rw [Int.toNat_of_nonneg (hE _ (List.getElem_mem _))]
  rw [h1]
  clear h1 hm hE hw hn
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp] at ih ⊢
    rw [← ih]; ring

theorem mkSpline_spec (fl : FLaw) (J : Nat) (hJ : 0 < J) (L : ArcL) (i : Nat)
    (hw : WtsRel fl J (L.map (·.2))) (rw : Rows) (hr : RowsRel rw (L.map (·.1 i))) :
    mkSpline fl J rw = sumSp J L i := by
  have hgood : ∀ a ∈ L, GoodRow (a.1 i) := fun a ha => hr.good _ (List.mem_map_of_mem (f := (·.1 i)) ha)
  unfold mkSpline sumSp spOf
  simp only []
  congr 1
  · apply Array.map_congr_left
    intro x hx
    have hx : x < 21 * J := by simpa using hx
    exact col_spec fl J (x % J) (x / J) (Nat.mod_lt _ hJ)
      (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hx)) L i OFF hw rw.h envH
      (fun a ha => (hgood a ha).h _) hr.h
  · apply Array.map_congr_left
    intro x hx
    have hx : x < 21 * J := by simpa using hx
    exact col_spec fl J (x % J) (x / J) (Nat.mod_lt _ hJ)
      (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hx)) L i 32 hw rw.g envG
      (fun a ha => (hgood a ha).g _) hr.g



/-! ## The rows of one arc -/

/-- Components of a quadruple. -/
def q4 {α : Type} (q : α × α × α × α) : Nat → α
  | 0 => q.1
  | 1 => q.2.1
  | 2 => q.2.2.1
  | _ => q.2.2.2

/-- The four reference rows of an arc. -/
def refRow (e0 e1 : EndData) (den : Int) (k : Nat) (M0 M1 : Nat → MeshEnd) (g0 g1 : Int)
    (i : Nat) : Array Int :=
  (Array.range 21).map fun v => q4 (arcVals e0 e1 (den - 1) den k (M0 v) (M1 v) g0 g1 v) i

/-- The four fast rows of an arc. -/
def fastRow (fd : FaceData) (ms0 ms1 : Array Mesh) (k g0 g1 i v : Nat) : Nat :=
  q4 (rowV fd (ms0.getD v default) (ms1.getD v default) k g0 g1 v) i

/-- Loop state after the mesh points `[0, n)`. -/
def rowStN (F : Nat → Nat → Nat) (n : Nat) : RowSt :=
  ⟨hullStk (F 0) n, hullStk (F 1) n, hullStk (F 2) n, hullStk (F 3) n,
    minN (F 0) n, minN (F 1) n, minN (F 2) n, minN (F 3) n⟩

theorem rowStN_step (F : Nat → Nat → Nat) (m : Nat) (r : Nat × Nat × Nat × Nat)
    (h0 : F 0 m = q4 r 0) (h1 : F 1 m = q4 r 1) (h2 : F 2 m = q4 r 2) (h3 : F 3 m = q4 r 3) :
    (⟨(rowStN F m).s0.push m r.1, (rowStN F m).s1.push m r.2.1, (rowStN F m).s2.push m r.2.2.1,
      (rowStN F m).s3.push m r.2.2.2, min (rowStN F m).m0 r.1, min (rowStN F m).m1 r.2.1,
      min (rowStN F m).m2 r.2.2.1, min (rowStN F m).m3 r.2.2.2⟩ : RowSt) = rowStN F (m + 1) := by
  simp only [rowStN, minN_succ, hullStk_push, h0, h1, h2, h3, q4]

theorem rowStep_eq' (fd : FaceData) (ms0 ms1 : Mesh) (k g0 g1 v : Nat) (st : RowSt)
    (r : Nat × Nat × Nat × Nat) (hr : r = rowV fd ms0 ms1 k g0 g1 v) :
    rowStep fd ms0 ms1 k g0 g1 v st =
      ⟨st.s0.push v r.1, st.s1.push v r.2.1, st.s2.push v r.2.2.1, st.s3.push v r.2.2.2,
        min st.m0 r.1, min st.m1 r.2.1, min st.m2 r.2.2.1, min st.m3 r.2.2.2⟩ := by
  subst hr; exact rowStep_eq ..

theorem rowLoop_spec (fd : FaceData) (ms0 ms1 : Array Mesh) (k g0 g1 T : Nat) (hT : T = 21) (n m : Nat)
    (hn : m + n = T) (F : Nat → Nat → Nat) (hF : ∀ i v, F i v = fastRow fd ms0 ms1 k g0 g1 i v) :
    rowLoop fd ms0 ms1 k g0 g1 n (rowStN F m) = rowStN F T := by
  induction n generalizing m with
  | zero => rw [rowLoop, ← hn, Nat.add_zero]
  | succ n ih =>
    have hm : 20 - n = m := by omega
    rw [rowLoop, hm, ← ih (m + 1) (by omega)]
    obtain ⟨r, hr⟩ : ∃ r, r = rowV fd (ms0.getD m default) (ms1.getD m default) k g0 g1 m := ⟨_, rfl⟩
    have hFr : ∀ i, F i m = q4 r i := by intro i; rw [hF, hr, fastRow]
    rw [rowStep_eq' _ _ _ _ _ _ _ _ r hr, rowStN_step F m r (hFr 0) (hFr 1) (hFr 2) (hFr 3)]

theorem arcStep_eq (fd : FaceData) (ms0 ms1 : Array Mesh) (k g0 g1 : Nat) (o : Mats) (T : Nat)
    (hT : T = 21) (F : Nat → Nat → Nat) (hF : ∀ i v, F i v = fastRow fd ms0 ms1 k g0 g1 i v) :
    arcStep fd ms0 ms1 k g0 g1 o =
      ⟨emitRow (minN (F 0) T) (hullStk (F 0) T) o.r0, emitRow (minN (F 1) T) (hullStk (F 1) T) o.r1,
        emitRow (minN (F 2) T) (hullStk (F 2) T) o.r2, emitRow (minN (F 3) T) (hullStk (F 3) T) o.r3,
        o.ok && 0 < minN (F 0) T && 0 < minN (F 1) T && 0 < minN (F 2) T && 0 < minN (F 3) T &&
          minN (F 0) T < BIG && minN (F 1) T < BIG && minN (F 2) T < BIG && minN (F 3) T < BIG⟩ := by
  have h := rowLoop_spec fd ms0 ms1 k g0 g1 T hT T 0 (Nat.zero_add T) F hF
  have h0 : rowStN F 0 =
      ⟨.nil, .nil, .nil, .nil, BIG, BIG, BIG, BIG⟩ := by
    simp only [rowStN, minN_zero, hullStk_zero]
  rw [h0] at h
  unfold arcStep
  rw [← hT, h]
  simp only [rowStN]

theorem arcStep_ok (fd : FaceData) (ms0 ms1 : Array Mesh) (k g0 g1 : Nat) (o : Mats)
    (h : (arcStep fd ms0 ms1 k g0 g1 o).ok = true) : o.ok = true := by
  obtain ⟨T, hT⟩ : ∃ T : Nat, 21 = T := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Nat → Nat → Nat, ∀ i v, F i v = fastRow fd ms0 ms1 k g0 g1 i v :=
    ⟨_, fun _ _ => rfl⟩
  rw [arcStep_eq _ _ _ _ _ _ _ T hT.symm F hF] at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1

theorem foldl_ok {α : Type} (step : Mats → α → Mats) (hs : ∀ o a, (step o a).ok = true → o.ok = true)
    (as : List α) (o : Mats) (h : (as.foldl step o).ok = true) : o.ok = true := by
  induction as generalizing o with
  | nil => exact h
  | cons a as ih => exact hs _ _ (ih _ h)

/-- All four matrices represent the rows of the arcs `L`. -/
structure Rel4 (o : Mats) (L : ArcL) : Prop where
  r0 : RowsRel o.r0 (L.map (·.1 0))
  r1 : RowsRel o.r1 (L.map (·.1 1))
  r2 : RowsRel o.r2 (L.map (·.1 2))
  r3 : RowsRel o.r3 (L.map (·.1 3))

theorem rd_range_map (f : Nat → Int) (v : Nat) (hv : v < 21) : rd ((Array.range 21).map f) v = f v := by
  unfold rd
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, if_pos hv]; rfl

theorem getD_range_map {α : Type} (f : Nat → α) (d : α) (v : Nat) (hv : v < 21) :
    ((Array.range 21).map f).getD v d = f v := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, if_pos hv]; rfl

theorem rowV_int' (wide : Bool) (den tot x0 x1 k g0 g1 v : Nat) (hd : 0 < den) (e0 e1 : EndData)
    (h0 : EndOK e0) (h1 : EndOK e1) (hg0 : g0 < 17592186044416) (hg1 : g1 < 17592186044416)
    (m0 m1 : Mesh) (r : Nat × Nat × Nat × Nat) (hr : rowV (fdOf wide den e0 e1) m0 m1 k g0 g1 v = r)
    (a : Int × Int × Int × Int)
    (ha : arcVals e0 e1 ((den : Int) - 1) den k (m0.toEnd tot x0) (m1.toEnd tot x1) g0 g1 v = a)
    (i : Nat) (hi : i < 4) (hp : 0 < q4 r i) : q4 a i = ((q4 r i : Nat) : Int) - OFF := by
  have h := rowV_int wide den tot x0 x1 k g0 g1 v hd e0 e1 h0 h1 hg0 hg1 m0 m1
  simp only [hr, ha] at h
  clear hr ha
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨r0, r1, r2, r3⟩ := r
  simp only at h
  obtain ⟨c0, c1, c2, c3⟩ := h
  interval_cases i <;> simp only [q4] at hp ⊢
  · have := c0 hp; omega
  · have := c1 hp; omega
  · have := c2 hp; omega
  · have := c3 hp; omega

theorem arcStep_rel (wide : Bool) (den tot x0 x1 k g0 g1 : Nat) (hd : 0 < den) (e0 e1 : EndData)
    (h0 : EndOK e0) (h1 : EndOK e1) (hg0 : g0 < 17592186044416) (hg1 : g1 < 17592186044416)
    (m0 m1 : Nat → Mesh) (o : Mats) (L : ArcL) (wt : Array Int) (hr : Rel4 o L)
    (hok : (arcStep (fdOf wide den e0 e1) ((Array.range 21).map m0) ((Array.range 21).map m1) k g0 g1 o).ok = true) :
    o.ok = true ∧
    Rel4 (arcStep (fdOf wide den e0 e1) ((Array.range 21).map m0) ((Array.range 21).map m1) k g0 g1 o)
      (L ++ [(refRow e0 e1 den k (fun v => (m0 v).toEnd tot x0) (fun v => (m1 v).toEnd tot x1) g0 g1, wt)]) := by
  obtain ⟨T, hT⟩ : ∃ T : Nat, 21 = T := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Nat → Nat → Nat, ∀ i v, F i v = fastRow (fdOf wide den e0 e1)
    ((Array.range 21).map m0) ((Array.range 21).map m1) k g0 g1 i v := ⟨_, fun _ _ => rfl⟩
  rw [arcStep_eq _ _ _ _ _ _ _ T hT.symm F hF] at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hk, p0⟩, p1⟩, p2⟩, p3⟩, b0⟩, b1⟩, b2⟩, b3⟩ := hok
  have hF' : ∀ i v, v < 21 → F i v = q4 (rowV (fdOf wide den e0 e1) (m0 v) (m1 v) k g0 g1 v) i := by
    intro i v hv
    rw [hF]; unfold fastRow
    rw [getD_range_map _ _ v hv, getD_range_map _ _ v hv]
  have hrow : ∀ i, i < 4 → 0 < minN (F i) T → ∀ v, v < 21 →
      rd (refRow e0 e1 den k (fun v => (m0 v).toEnd tot x0) (fun v => (m1 v).toEnd tot x1) g0 g1 i) v =
        (F i v : Int) - OFF := by
    intro i hi hp v hv
    rw [refRow, rd_range_map _ v hv, hF' i v hv]
    refine rowV_int' wide den tot x0 x1 k g0 g1 v hd e0 e1 h0 h1 hg0 hg1 (m0 v) (m1 v) _ rfl _ rfl i hi ?_
    rw [← hF' i v hv]; exact lt_of_lt_of_le hp (minN_le _ T v (by omega))
  refine ⟨hk, ?_, ?_, ?_, ?_⟩
  · rw [List.map_append]
    exact emitRow_spec _ _ (hrow 0 (by omega) p0) _ (by rw [hT]) _ (by rw [hT]) b0 _ _ hr.r0
  · rw [List.map_append]
    exact emitRow_spec _ _ (hrow 1 (by omega) p1) _ (by rw [hT]) _ (by rw [hT]) b1 _ _ hr.r1
  · rw [List.map_append]
    exact emitRow_spec _ _ (hrow 2 (by omega) p2) _ (by rw [hT]) _ (by rw [hT]) b2 _ _ hr.r2
  · rw [List.map_append]
    exact emitRow_spec _ _ (hrow 3 (by omega) p3) _ (by rw [hT]) _ (by rw [hT]) b3 _ _ hr.r3

/-! ## The reference loop over the arcs -/

/-- The accumulators of the reference loop after the arcs `L`. -/
def arrS (J first : Nat) (L : ArcL) : Array Spline :=
  #[if first = 0 then sumSp J L 0 else Spline.empty J, sumSp J L 1, sumSp J L 2, sumSp J L 3]

theorem sumSp_add (J : Nat) (L : ArcL) (R : Nat → Array Int) (wt : Array Int) (i : Nat)
    (hb : ∀ x ∈ (lowerHull (R i)).toList, x < 21) :
    (sumSp J L i).add (R i) wt J = sumSp J (L ++ [(R, wt)]) i := by
  unfold sumSp
  rw [add_spOf _ _ _ _ _ hb]
  congr 1 <;> · funext k l; simp

theorem sumSp_nil (J i : Nat) : sumSp J [] i = Spline.empty J := by
  unfold sumSp spOf Spline.empty N
  simp only [List.map_nil, List.sum_nil]
  have : (Array.range (21 * J)).map (fun _ => (0 : Int)) = Array.replicate ((20 + 1) * J) 0 := by
    apply Array.ext <;> simp
  rw [this]

theorem arrS_nil (J first : Nat) : arrS J first [] = Array.replicate 4 (Spline.empty J) := by
  unfold arrS
  simp only [sumSp_nil, ite_self]; rfl

theorem modLoop (J first : Nat) (hf : first ≤ 1) (L : ArcL) (R : Nat → Array Int) (wt : Array Int)
    (hb : ∀ i, i < 4 → ∀ x ∈ (lowerHull (R i)).toList, x < 21) :
    (forIn (List.range' first (4 - first)) (arrS J first L) fun i r =>
      (pure (ForInStep.yield (r.modify i fun sp => sp.add #[R 0, R 1, R 2, R 3][i]! wt J)) :
        Option (ForInStep (Array Spline)))) = pure (arrS J first (L ++ [(R, wt)])) := by
  have s0 := sumSp_add J L R wt 0 (hb 0 (by omega))
  have s1 := sumSp_add J L R wt 1 (hb 1 (by omega))
  have s2 := sumSp_add J L R wt 2 (hb 2 (by omega))
  have s3 := sumSp_add J L R wt 3 (hb 3 (by omega))
  rw [List.forIn_pure_yield_eq_foldl]
  congr 1
  unfold arrS
  interval_cases first
  · simp only [if_true, ← s0, ← s1, ← s2, ← s3]
    simp [List.range', Array.modify, Array.modifyM]
  · simp only [one_ne_zero, if_false, ← s1, ← s2, ← s3]
    simp [List.range', Array.modify, Array.modifyM]

theorem forIn_arcs {α : Type} (J first : Nat) (as : List α) (R : α → Nat → Array Int)
    (w : α → Array Int) (f : α → Array Spline → Option (ForInStep (Array Spline)))
    (h : ∀ a ∈ as, ∀ L, f a (arrS J first L) = some (.yield (arrS J first (L ++ [(R a, w a)]))))
    (L : ArcL) :
    forIn as (arrS J first L) f = some (arrS J first (L ++ as.map fun a => (R a, w a))) := by
  induction as generalizing L with
  | nil => simp
  | cons a as ih =>
    rw [List.forIn_cons, h a (by simp) L]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ih (fun b hb => h b (by simp [hb]))]
    simp

/-- Tilt angles of a column at one end. -/
def angOf (law : Law) (t x : Int) (k : Nat) : Int :=
  angI law t (if (k % 2 == 1) = true then E * law.K - x - t * law.K else x)

theorem range_map_succ {α : Type} (f : Nat → α) (n : Nat) :
    (Array.range (n + 1)).map f = ((Array.range n).map f).push (f n) := by
  rw [Array.range_succ, Array.map_append]; simp

theorem addArcGroup_eq (law : Law) (e0 e1 : EndData) (first : Nat) (hf : first ≤ 1) (grp : ArcGroup)
    (x0 x1 : Int) (hp0 : law.pos grp.x grp.y e0.t = some x0) (hp1 : law.pos grp.x grp.y e1.t = some x1)
    (hc : 0 ≤ x0 ∧ x0 + e0.t * law.K ≤ E * law.K ∧ 0 ≤ x1 ∧ x1 + e1.t * law.K ≤ E * law.K)
    (M0 M1 : Nat → MeshEnd)
    (hm0 : ∀ v, v < 21 → meshEnd law x0 (e0.t * law.K) v = some (M0 v))
    (hm1 : ∀ v, v < 21 → meshEnd law x1 (e1.t * law.K) v = some (M1 v))
    (hang : ∀ a ∈ grp.arcs.toList, (0 ≤ angOf law e0.t x0 a.1 ∧ angOf law e0.t x0 a.1 ≤ D) ∧
      0 ≤ angOf law e1.t x1 a.1 ∧ angOf law e1.t x1 a.1 ≤ D)
    (hb : ∀ a ∈ grp.arcs.toList, ∀ i, i < 4 → ∀ x ∈ (lowerHull (refRow e0 e1 (9 * (E * law.K)) a.1 M0 M1
      (angOf law e0.t x0 a.1) (angOf law e1.t x1 a.1) i)).toList, x < 21) (L : ArcL) :
    addArcGroup law e0 e1 first (arrS law.J first L) grp =
      some (arrS law.J first (L ++ grp.arcs.toList.map fun a =>
        (refRow e0 e1 (9 * (E * law.K)) a.1 M0 M1 (angOf law e0.t x0 a.1) (angOf law e1.t x1 a.1), a.2))) := by
  unfold addArcGroup
  simp only [Std.Range.forIn_eq_forIn_range', Std.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, bind_pure_comp, map_pure, ← Array.forIn_toList, hp0, hp1, Option.bind_eq_bind,
    Option.bind_some]
  have hcond : (decide (0 ≤ x0) && decide (x0 + e0.t * law.K ≤ E * law.K) && decide (0 ≤ x1) &&
      decide (x1 + e1.t * law.K ≤ E * law.K)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; tauto
  rw [if_pos hcond]
  have hmesh := forIn_range'_inv (m := Option) 0 (N + 1)
    (fun v (r : MProd (Array MeshEnd) (Array MeshEnd)) =>
      (meshEnd law x0 (e0.t * law.K) v).bind fun a =>
        (fun b => ForInStep.yield (⟨r.fst.push a, r.snd.push b⟩ : MProd (Array MeshEnd) (Array MeshEnd))) <$>
          meshEnd law x1 (e1.t * law.K) v)
    (fun n => ⟨(Array.range n).map M0, (Array.range n).map M1⟩)
    (by
      intro i hi
      have hi : i < 21 := hi
      simp only [Nat.zero_add, hm0 i hi, hm1 i hi, Option.bind_some, range_map_succ]; rfl)
  have hempty : (⟨(Array.range 0).map M0, (Array.range 0).map M1⟩ : MProd (Array MeshEnd) (Array MeshEnd)) =
      ⟨Array.mkEmpty (N + 1), Array.mkEmpty (N + 1)⟩ := by simp
  simp only [hempty] at hmesh
  simp only [pure, Option.bind_some] at hmesh ⊢
  rw [hmesh]
  simp only [Option.bind_some]
  rw [forIn_arcs law.J first grp.arcs.toList
    (fun a => refRow e0 e1 (9 * (E * law.K)) a.1 M0 M1 (angOf law e0.t x0 a.1) (angOf law e1.t x1 a.1))
    (fun a => a.2)]
  · rfl
  intro a ha L
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hang a ha
  have hb' := hb a ha
  unfold angOf angI at a1 a2 a3 a4 hb' ⊢
  rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩)]
  generalize law.tilt * D * e0.t * (if (a.1 % 2 == 1) = true then E * law.K - x0 - e0.t * law.K else x0) /
    (100 * E * (E * law.K)) = g0 at *
  generalize law.tilt * D * e1.t * (if (a.1 % 2 == 1) = true then E * law.K - x1 - e1.t * law.K else x1) /
    (100 * E * (E * law.K)) = g1 at *
  set R := refRow e0 e1 (9 * (E * law.K)) a.1 M0 M1 g0 g1 with hR
  have hrows := forIn_range'_inv (m := Option) 0 (N + 1)
    (fun v (r : MProd (Array Int) (MProd (Array Int) (MProd (Array Int) (Array Int)))) =>
      let q := arcVals e0 e1 (9 * (E * law.K) - 1) (9 * (E * law.K)) a.1
        ((Array.range (N + 1)).map M0)[v]! ((Array.range (N + 1)).map M1)[v]! g0 g1 v
      (some (ForInStep.yield ⟨r.fst.push q.1, r.snd.fst.push q.2.1, r.snd.snd.fst.push q.2.2.1,
        r.snd.snd.snd.push q.2.2.2⟩)))
    (fun n =>
      let f := fun i v => q4 (arcVals e0 e1 (9 * (E * law.K) - 1) (9 * (E * law.K)) a.1 (M0 v) (M1 v) g0 g1 v) i
      ⟨(Array.range n).map (f 0), (Array.range n).map (f 1), (Array.range n).map (f 2),
        (Array.range n).map (f 3)⟩)
    (by
      intro i hi
      have hi : i < 21 := hi
      have g : ∀ M : Nat → MeshEnd, ((Array.range (N + 1)).map M)[i]! = M i := by
        intro M
        rw [getElem!_pos _ i (by simp [N]; omega)]; simp
      simp only [Nat.zero_add, g]
      simp only [range_map_succ, q4]; rfl)
  have h00 : ∀ f : Nat → Int, (Array.range 0).map f = #[] := by intro f; simp
  simp only [h00, pure] at hrows
  rw [show (Array.mkEmpty (N + 1) : Array Int) = #[] from rfl, hrows]
  simp only [Option.bind_some]
  have hmod := modLoop law.J first hf L R a.2 hb'
  simp only [pure] at hmod
  have hR' : ∀ i, (Array.range (N + 1)).map (fun v => q4 (arcVals e0 e1 (9 * (E * law.K) - 1)
      (9 * (E * law.K)) a.1 (M0 v) (M1 v) g0 g1 v) i) = R i := by intro i; rw [hR]; rfl
  simp only [hR']
  rw [hmod]; rfl


/-! ## The fast loop over the arcs -/

theorem arcs_rel (wide : Bool) (den tot x0 x1 : Nat) (hd : 0 < den) (e0 e1 : EndData)
    (h0 : EndOK e0) (h1 : EndOK e1) (G0 G1 : Nat → Nat) (m0 m1 : Nat → Mesh)
    (as : List (Nat × Array Int))
    (hg : ∀ a ∈ as, G0 a.1 < 17592186044416 ∧ G1 a.1 < 17592186044416) (o : Mats) (L : ArcL)
    (hr : Rel4 o L)
    (hok : (as.foldl (fun o a => arcStep (fdOf wide den e0 e1) ((Array.range 21).map m0)
      ((Array.range 21).map m1) a.1 (G0 a.1) (G1 a.1) o) o).ok = true) :
    o.ok = true ∧
    Rel4 (as.foldl (fun o a => arcStep (fdOf wide den e0 e1) ((Array.range 21).map m0)
      ((Array.range 21).map m1) a.1 (G0 a.1) (G1 a.1) o) o)
      (L ++ as.map fun a => (refRow e0 e1 den a.1 (fun v => (m0 v).toEnd tot x0)
        (fun v => (m1 v).toEnd tot x1) (G0 a.1) (G1 a.1), a.2)) := by
  induction as generalizing o L with
  | nil => simpa using ⟨hok, hr⟩
  | cons a as ih =>
    simp only [List.foldl_cons] at hok ⊢
    have h1ok := foldl_ok _ (fun o a h => arcStep_ok _ _ _ _ _ _ _ h) as _ hok
    have hga := hg a (by simp)
    have hstep := arcStep_rel wide den tot x0 x1 a.1 (G0 a.1) (G1 a.1) hd e0 e1 h0 h1 hga.1 hga.2
      m0 m1 o L a.2 hr h1ok
    have := ih (fun b hb => hg b (by simp [hb])) _ _ hstep.2 hok
    refine ⟨hstep.1, ?_⟩
    simpa using this.2

theorem groupStep_rel (law : Law) (e0 e1 : EndData) (first : Nat) (hf : first ≤ 1) (wide : Bool)
    (den : Nat) (hden : den = 9 * (E * law.K).toNat) (h0 : EndOK e0) (h1 : EndOK e1)
    (hK : 0 < law.K) (heta : 0 ≤ law.eta) (ht0 : 0 ≤ e0.t) (ht1 : 0 ≤ e1.t)
    (o : Mats) (L : ArcL) (hr : Rel4 o L) (grp : ArcGroup)
    (hok : (groupStep law (fdOf wide den e0 e1) e0.t e1.t o grp).ok = true) :
    ∃ L' : ArcL, L'.map (·.2) = L.map (·.2) ++ grp.arcs.toList.map (·.2) ∧
      Rel4 (groupStep law (fdOf wide den e0 e1) e0.t e1.t o grp) L' ∧ o.ok = true ∧
      addArcGroup law e0 e1 first (arrS law.J first L) grp = some (arrS law.J first L') := by
  have hEK : 0 < E * law.K := mul_pos (by norm_num [E]) hK
  obtain ⟨tot, htot⟩ : ∃ tot : Nat, E * law.K = tot := ⟨(E * law.K).toNat, (Int.toNat_of_nonneg hEK.le).symm⟩
  have hd : 0 < den := by rw [hden, htot]; simp only [Int.toNat_natCast]; omega
  have hdenI : (den : Int) = 9 * (E * law.K) := by rw [hden, htot]; simp
  unfold groupStep at hok ⊢
  cases hp0 : law.pos grp.x grp.y e0.t with
  | none => rw [hp0] at hok; simp at hok
  | some y0 =>
  cases hp1 : law.pos grp.x grp.y e1.t with
  | none => rw [hp0, hp1] at hok; simp at hok
  | some y1 =>
  rw [hp0, hp1] at hok
  simp only [] at hok ⊢
  -- natural-number versions
  set G0 : Nat → Nat := fun k => (angOf law e0.t y0 k).toNat with hG0
  set G1 : Nat → Nat := fun k => (angOf law e1.t y1 k).toNat with hG1
  set m0 : Nat → Mesh := mkMesh law.eta.toNat (E * law.K).toNat y0.toNat (e0.t * law.K).toNat with hm0
  set m1 : Nat → Mesh := mkMesh law.eta.toNat (E * law.K).toNat y1.toNat (e1.t * law.K).toNat with hm1
  have hbody : (fun (o : Mats) (a : Nat × Array Int) =>
      if (a.1 % 2 == 1) = true then
        arcStep (fdOf wide den e0 e1) ((Array.range 21).map m0) ((Array.range 21).map m1) a.1
          (angI law e0.t (E * law.K - y0 - e0.t * law.K)).toNat
          (angI law e1.t (E * law.K - y1 - e1.t * law.K)).toNat o
      else arcStep (fdOf wide den e0 e1) ((Array.range 21).map m0) ((Array.range 21).map m1) a.1
          (angI law e0.t y0).toNat (angI law e1.t y1).toNat o) =
      fun o a => arcStep (fdOf wide den e0 e1) ((Array.range 21).map m0) ((Array.range 21).map m1) a.1
        (G0 a.1) (G1 a.1) o := by
    funext o a
    simp only [hG0, hG1, angOf]
    by_cases h : (a.1 % 2 == 1) = true <;> simp only [h, if_true, if_false, Bool.false_eq_true]
  rw [hbody] at hok ⊢
  -- the checks
  have hr' : ∀ b, Rel4 { o with ok := b } L := fun b => ⟨hr.r0, hr.r1, hr.r2, hr.r3⟩
  have hmono := fun hg => arcs_rel wide den tot y0.toNat y1.toNat hd e0 e1 h0 h1 G0 G1 m0 m1
    grp.arcs.toList hg _ L (hr' _) hok
  have hc := foldl_ok _ (fun o a h => arcStep_ok _ _ _ _ _ _ _ h) _ _ hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hook, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := hc
  have hD : (D : Int) = 17592186044416 := rfl
  have ang0 : ∀ k, 0 ≤ angOf law e0.t y0 k ∧ angOf law e0.t y0 k < D := by
    intro k; unfold angOf; split_ifs
    · exact ⟨a3, a4⟩
    · exact ⟨a1, a2⟩
  have ang1 : ∀ k, 0 ≤ angOf law e1.t y1 k ∧ angOf law e1.t y1 k < D := by
    intro k; unfold angOf; split_ifs
    · exact ⟨a7, a8⟩
    · exact ⟨a5, a6⟩
  have hg : ∀ a ∈ grp.arcs.toList, G0 a.1 < 17592186044416 ∧ G1 a.1 < 17592186044416 := by
    intro a _
    have := ang0 a.1; have := ang1 a.1
    simp only [hG0, hG1]; omega
  have hrel := (hmono hg).2
  have hdt0 : 0 ≤ e0.t * law.K := mul_nonneg ht0 hK.le
  have hdt1 : 0 ≤ e1.t * law.K := mul_nonneg ht1 hK.le
  have hmesh : ∀ (y t : Int), 0 ≤ y → 0 ≤ t * law.K → y + t * law.K ≤ E * law.K → ∀ v, v < 21 →
      meshEnd law y (t * law.K) v =
        some ((mkMesh law.eta.toNat (E * law.K).toNat y.toNat (t * law.K).toNat v).toEnd tot y.toNat) := by
    intro y t hy ht hyt v hv
    have e1 : (E * law.K).toNat = tot := by rw [htot]; simp
    have := meshEnd_nat law law.eta.toNat tot y.toNat (t * law.K).toNat v
      (Int.toNat_of_nonneg heta).symm htot (by omega) (by omega)
    rw [Int.toNat_of_nonneg hy, Int.toNat_of_nonneg ht] at this
    rw [this, e1]
  refine ⟨_, ?_, hrel, hook, ?_⟩
  · simp
  · have c0 : ∀ k, ((G0 k : Nat) : Int) = angOf law e0.t y0 k := fun k => Int.toNat_of_nonneg (ang0 k).1
    have c0' : ∀ k, ((G1 k : Nat) : Int) = angOf law e1.t y1 k := fun k => Int.toNat_of_nonneg (ang1 k).1
    have hgood : ∀ a ∈ grp.arcs.toList, ∀ i, i < 4 → GoodRow (refRow e0 e1 den a.1
        (fun v => (m0 v).toEnd tot y0.toNat) (fun v => (m1 v).toEnd tot y1.toNat) (G0 a.1) (G1 a.1) i) := by
      intro a ha i hi
      have hmem : ∀ i, refRow e0 e1 den a.1 (fun v => (m0 v).toEnd tot y0.toNat)
          (fun v => (m1 v).toEnd tot y1.toNat) (G0 a.1) (G1 a.1) i ∈
          (L ++ grp.arcs.toList.map fun a => (refRow e0 e1 den a.1 (fun v => (m0 v).toEnd tot y0.toNat)
            (fun v => (m1 v).toEnd tot y1.toNat) (G0 a.1) (G1 a.1), a.2)).map (·.1 i) := by
        intro i
        simp only [List.map_append, List.map_map, List.mem_append]
        right
        exact List.mem_map_of_mem (f := _) ha
      interval_cases i
      · exact hrel.r0.good _ (hmem 0)
      · exact hrel.r1.good _ (hmem 1)
      · exact hrel.r2.good _ (hmem 2)
      · exact hrel.r3.good _ (hmem 3)
    simp only [c0, c0', hdenI] at hgood ⊢
    exact addArcGroup_eq law e0 e1 first hf grp y0 y1 hp0 hp1 ⟨c1, c2, c3, c4⟩ _ _
      (hmesh y0 e0.t c1 hdt0 c2) (hmesh y1 e1.t c3 hdt1 c4)
      (fun a _ => ⟨⟨(ang0 a.1).1, (ang0 a.1).2.le⟩, (ang1 a.1).1, (ang1 a.1).2.le⟩)
      (fun a ha i hi => (hgood a ha i hi).hull) L

theorem groupStep_ok (law : Law) (fd : FaceData) (t0 t1 : Int) (o : Mats) (b : ArcGroup)
    (h : (groupStep law fd t0 t1 o b).ok = true) : o.ok = true := by
  unfold groupStep at h
  cases hp0 : law.pos b.x b.y t0 with
  | none => rw [hp0] at h; simp at h
  | some y0 =>
  cases hp1 : law.pos b.x b.y t1 with
  | none => rw [hp0, hp1] at h; simp at h
  | some y1 =>
  rw [hp0, hp1] at h
  have h' := foldl_ok _ (by
    intro o a h
    split_ifs at h <;> exact arcStep_ok _ _ _ _ _ _ _ h) _ _ h
  simp only [Bool.and_eq_true] at h'
  exact h'.1

theorem groups_rel (law : Law) (e0 e1 : EndData) (first : Nat) (hf : first ≤ 1) (wide : Bool)
    (den : Nat) (hden : den = 9 * (E * law.K).toNat) (h0 : EndOK e0) (h1 : EndOK e1)
    (hK : 0 < law.K) (heta : 0 ≤ law.eta) (ht0 : 0 ≤ e0.t) (ht1 : 0 ≤ e1.t)
    (gs : List ArcGroup) (o : Mats) (L : ArcL) (hr : Rel4 o L)
    (hok : (gs.foldl (groupStep law (fdOf wide den e0 e1) e0.t e1.t) o).ok = true) :
    ∃ L' : ArcL, L'.map (·.2) = L.map (·.2) ++ flatWts gs ∧
      Rel4 (gs.foldl (groupStep law (fdOf wide den e0 e1) e0.t e1.t) o) L' ∧ o.ok = true ∧
      (forIn gs (arrS law.J first L) fun grp r =>
        ForInStep.yield <$> addArcGroup law e0 e1 first r grp) = some (arrS law.J first L') := by
  induction gs generalizing o L with
  | nil => exact ⟨L, by simp [flatWts], hr, hok, by simp⟩
  | cons g gs ih =>
    simp only [List.foldl_cons] at hok ⊢
    obtain ⟨L1, hw1, hr1, hok1, hs1⟩ := groupStep_rel law e0 e1 first hf wide den hden h0 h1 hK heta
      ht0 ht1 o L hr g (foldl_ok _ (groupStep_ok _ _ _ _) gs _ hok)
    obtain ⟨L2, hw2, hr2, _, hs2⟩ := ih _ L1 hr1 hok
    refine ⟨L2, ?_, hr2, hok1, ?_⟩
    · rw [hw2, hw1]; simp [flatWts]
    · rw [List.forIn_cons, hs1]
      simp only [Option.map_eq_map, Option.map_some, Option.bind_eq_bind, Option.bind_some]
      exact hs2

/-! ## The transposed weights -/

theorem foldl_add_sum (l : List Nat) (s : Nat) : l.foldl (· + ·) s = s + l.sum := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, List.sum_cons, ih]; ring

theorem mkFLaw_wts (law : Law) (hok : (mkFLaw law).ok = true) :
    0 < law.J ∧ WtsRel (mkFLaw law) law.J (flatWts law.arcs.toList) := by
  unfold mkFLaw at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hJ, hall⟩ := hok
  generalize hws : flatWts law.arcs.toList = ws at *
  have hnn : ∀ t (ht : t < ws.length) l, 0 ≤ rd ws[t] l := by
    intro t ht l
    have h1 := Array.all_eq_true_iff_forall_mem.mp hall ws[t] (by simp)
    unfold rd
    rw [Array.getD_eq_getD_getElem?]
    cases h : ws[t][l]? with
    | none => simp
    | some x =>
      have := Array.all_eq_true_iff_forall_mem.mp h1 x (Array.mem_of_getElem? h)
      simpa using this
  have hcol : ∀ {α : Type} (f : Nat → Array α) (l : Nat), l < law.J →
      ((Array.range law.J).map f).getD l #[] = f l := by
    intro α f l hl
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, if_pos hl]; rfl
  refine ⟨hJ, ?_, ?_, ?_⟩
  · unfold mkFLaw; rw [hws]; simp
  · intro l hl t ht
    unfold mkFLaw
    simp only [hws]
    rw [hcol _ l hl, hcol _ l hl, nd_map _ rfl, nd_map _ rfl]
    have : nd (ws.toArray.map fun wt => (rd wt l).toNat) t = (rd ws[t] l).toNat := by
      unfold nd
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_map]
      simp [ht]
    rw [this]
    have h2 : (rd ws[t] l).toNat / 134217728 * 134217728 + (rd ws[t] l).toNat % 134217728 =
        (rd ws[t] l).toNat := by omega
    rw [h2, Int.toNat_of_nonneg (hnn t ht l)]
  · intro l hl
    unfold mkFLaw
    simp only [hws]
    have : nd ((Array.range law.J).map fun l =>
        (ws.toArray.map fun wt => (rd wt l).toNat).foldl (· + ·) 0) l =
        (ws.toArray.map fun wt => (rd wt l).toNat).foldl (· + ·) 0 := by
      unfold nd
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, if_pos hl]; rfl
    rw [this, ← Array.foldl_toList, foldl_add_sum]
    simp only [Array.toList_map, zero_add]
    clear this hall hws
    induction ws with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.cast_add, ih (fun t ht l => by simpa using hnn (t + 1) (by simpa using ht) l),
        Int.toNat_of_nonneg (by simpa using hnn 0 (by simp) l)]

/-! ## The arc loops agree -/

theorem rel4_empty (cap : Nat) : Rel4 ⟨⟨Array.mkEmpty cap, Array.mkEmpty cap⟩,
    ⟨Array.mkEmpty cap, Array.mkEmpty cap⟩, ⟨Array.mkEmpty cap, Array.mkEmpty cap⟩,
    ⟨Array.mkEmpty cap, Array.mkEmpty cap⟩, true⟩ [] := by
  constructor <;> exact ⟨by simp, by simp, by simp⟩

theorem fastArcs_eq (law : Law) (e0 e1 : EndData) (first : Nat) (hf : first ≤ 1) (arr : Array Spline)
    (h : fastArcs law (mkFLaw law) e0 e1 first = some arr) : arcsSlow law e0 e1 first = some arr := by
  unfold fastArcs at h
  simp only [Option.ite_none_right_eq_some] at h
  obtain ⟨hc, hok, h⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfl, hK⟩, heta⟩, ht0⟩, ht1⟩, _⟩, _⟩, d0⟩, d1⟩, f0⟩, f1⟩, g0⟩, g1⟩ := hc
  obtain ⟨hJ, hw⟩ := mkFLaw_wts law hfl
  obtain ⟨L, hL, hrel, _, hcore⟩ := groups_rel law e0 e1 first hf _ _ rfl ⟨f0, g0, d0⟩ ⟨f1, g1, d1⟩ hK heta
    ht0 ht1 law.arcs.toList _ [] (rel4_empty _) hok
  rw [← show L.map (·.2) = flatWts law.arcs.toList by rw [hL]; simp] at hw
  have e0' := mkSpline_spec _ _ hJ L 0 hw _ hrel.r0
  have e1' := mkSpline_spec _ _ hJ L 1 hw _ hrel.r1
  have e2' := mkSpline_spec _ _ hJ L 2 hw _ hrel.r2
  have e3' := mkSpline_spec _ _ hJ L 3 hw _ hrel.r3
  unfold arcsSlow
  simp only [bind_pure_comp, map_pure, ← Array.forIn_toList]
  rw [← arrS_nil law.J first, hcore]
  rw [← Option.some.inj h]
  simp only [fdOf] at e0' e1' e2' e3'
  unfold arrS
  rw [← e0', ← e1', ← e2', ← e3']
  rfl

theorem arcsX_eq (law : Law) (e0 e1 : EndData) (first : Nat) (hf : first ≤ 1) :
    arcsX law (mkFLaw law) e0 e1 first = arcsSlow law e0 e1 first := by
  unfold arcsX
  cases h : fastArcs law (mkFLaw law) e0 e1 first with
  | none => rfl
  | some arr => exact (fastArcs_eq law e0 e1 first hf arr h).symm

/-! ## The drivers agree -/

theorem evaluateX_eq (c : Ctx) (law : Law) (a b : Int) (ph : Phase) :
    evaluateX c law (mkFLaw law) a b ph = evaluate c law a b ph := by
  unfold evaluateX evaluate
  have hf : (if (a == 0) = true then 1 else 0) ≤ 1 := by split_ifs <;> simp
  simp only [arcsX_eq law _ _ _ hf, arcsSlow, bind_assoc, pure_bind]

theorem goodX_eq (c : Ctx) (law : Law) (a b : Int) (fuel : Nat) (l h : Phase) (x y : Array Face) :
    goodX c law (mkFLaw law) a b fuel l h x y = good c law a b fuel l h x y := by
  induction fuel generalizing l h x y with
  | zero => unfold goodX good; rfl
  | succ n ih => unfold goodX good; simp only [evaluateX_eq, ih]; rfl

theorem badBandsX_eq (c : Ctx) (law : Law) (a b : Int) (rows : Array Band) :
    badBandsX c law (mkFLaw law) a b rows = badBands c law a b rows := by
  unfold badBandsX badBands; simp only [evaluateX_eq, goodX_eq]

theorem verifyX_eq (c : Ctx) (law : Law) (fuel : Nat) (a b : Int) (rows : Array Band) :
    verifyX c law (mkFLaw law) fuel a b rows = verify c law fuel a b rows := by
  induction fuel generalizing a b rows with
  | zero => unfold verifyX verify; simp only [badBandsX_eq]; rfl
  | succ n ih => unfold verifyX verify; simp only [badBandsX_eq, ih]; rfl

theorem verifyLawX_eq (c : Ctx) (law : Law) : verifyLawX c law = verifyLaw c law := by
  unfold verifyLawX verifyLaw; simp only [verifyX_eq]

theorem checkBoxStripX_eq (c : Ctx) (bx : Box) (grid : Nat) (a b : Int) :
    checkBoxStripX c bx grid a b = checkBoxStrip c bx grid a b := by
  unfold checkBoxStripX checkBoxStrip; simp only [verifyLawX_eq]; rfl

/-- The fast box check equals the reference check. -/
theorem checkBoxX_eq (c : Ctx) (bx : Box) (grid : Nat) : checkBoxX c bx grid = checkBox c bx grid := by
  unfold checkBoxX checkBox; simp only [checkBoxStripX_eq]

/-- The fast record check equals the reference check. -/
theorem checkRecordX_eq (c : Ctx) (r : Record) (grid : Nat) (small : Bool) :
    checkRecordX c r grid small = checkRecord c r grid small := by
  unfold checkRecordX checkRecord; simp only [verifyLawX_eq]; rfl

end UL.ClmV5Check
