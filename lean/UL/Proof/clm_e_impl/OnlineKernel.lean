import UL.Proof.clm_e_impl.PlanRP
set_option autoImplicit false

/-! One online step as a polynomial-cost kernel on the memory, and its law. -/

namespace UL.Proof_clm_e_impl

open UL.CostModel hiding RatArrival
open UL.ClmETrajectory (SimState RatArrival RatAction ratVertexWeight simRun simStep simSampleWinner
  simUpdateState)
open UL.Proof_clm_d_finite_lp.Race4

/-! ### Random branching -/

lemma RP.cond {a b : Ty} [PEnc a.denote] [Aligned a] {t : a.denote → Bool} (ht : Poly t)
    {D₁ D₂ : a.denote → Prop} {K₁ K₂ : a.denote → PMF b.denote} (h₁ : RP D₁ K₁) (h₂ : RP D₂ K₂) :
    RP (fun x => if t x then D₁ x else D₂ x) fun x => if t x then K₁ x else K₂ x := by
  obtain ⟨p₁, C₁, k₁, hp₁⟩ := h₁
  obtain ⟨p₂, C₂, k₂, hp₂⟩ := h₂
  have hbr : RP (a := .prod .bool a) (b := b) (fun q => if q.1 then D₁ q.2 else D₂ q.2)
      fun q => if q.1 then K₁ q.2 else K₂ q.2 := by
    refine ⟨Prog.ite p₁ p₂, C₁ + C₂ + 1, k₁ + k₂, fun q hq => ?_⟩
    obtain ⟨c, x⟩ := q
    have key : ∀ (C k : ℕ), C ≤ C₁ + C₂ → k ≤ k₁ + k₂ →
        1 + pb C k (a.size x) ≤ pb (C₁ + C₂ + 1) (k₁ + k₂) ((Ty.prod .bool a).size (c, x)) := by
      intro C k hC hk
      have e1 : a.size x ≤ (Ty.prod .bool a).size (c, x) := Nat.le_add_left _ _
      have e2 := pb_mono hC hk e1
      have e3 : pb (C₁ + C₂ + 1) (k₁ + k₂) ((Ty.prod .bool a).size (c, x)) =
          pb (C₁ + C₂) (k₁ + k₂) ((Ty.prod .bool a).size (c, x)) +
            ((Ty.prod .bool a).size (c, x) + 1) ^ (k₁ + k₂) := by unfold pb; ring
      have e4 : 1 ≤ ((Ty.prod .bool a).size (c, x) + 1) ^ (k₁ + k₂) :=
        Nat.one_le_pow _ _ (by omega)
      omega
    cases c with
    | true =>
      have hq' : D₁ x := by simpa using hq
      obtain ⟨hl, hb⟩ := hp₁ x hq'
      have hk := key C₁ k₁ (by omega) (by omega)
      constructor
      · change (CostDist.charge 1 (p₁.run x) _root_.id).law = _
        rw [law_charge, PMF.map_id, hl]; rfl
      · change Bnd (CostDist.charge 1 (p₁.run x) _root_.id) _ _
        exact (Bnd.charge (c := 1) (g := _root_.id)
          (Q := fun y => b.size y ≤ pb C₁ k₁ (a.size x)) hb).mono hk fun y hy => hy.trans (by omega)
    | false =>
      have hq' : D₂ x := by simpa using hq
      obtain ⟨hl, hb⟩ := hp₂ x hq'
      have hk := key C₂ k₂ (by omega) (by omega)
      constructor
      · change (CostDist.charge 1 (p₂.run x) _root_.id).law = _
        rw [law_charge, PMF.map_id, hl]; rfl
      · change Bnd (CostDist.charge 1 (p₂.run x) _root_.id) _ _
        exact (Bnd.charge (c := 1) (g := _root_.id)
          (Q := fun y => b.size y ≤ pb C₂ k₂ (a.size x)) hb).mono hk fun y hy => hy.trans (by omega)
  exact hbr.pre (a := a) (b := .prod .bool a) (ht.prod_mk Poly.id)

/-! ### Parameters from the memory -/

/-- Memory: `m` and `n` in unary, the real simulated state, the planner's history. -/
abbrev tMem : Ty := .prod tU (.prod tU (.prod tSim (.list tArr)))
abbrev tOn : Ty := .prod tMem tL

/-- Product of unary numbers. -/
def umul (a b : List Unit) : List Unit := a.flatMap fun _ => b

lemma umul_length (a b : List Unit) : (umul a b).length = a.length * b.length := by
  unfold umul; induction a with
  | nil => simp
  | cons _ a ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; ring

lemma poly_umul {α : Type} [PEnc α] {a b : α → List Unit} (ha : Poly a) (hb : Poly b) :
    Poly fun x => umul (a x) (b x) :=
  Poly.flatMap (f := fun p : α × Unit => b p.1) (hb.comp Poly.fst) ha

/-- Arrival index. -/
def jOf (x : tOn.denote) : ℕ := List.length (α := tArr.denote) x.1.2.2.2 + 1
/-- The parameter `B`. -/
def bOf (x : tOn.denote) : ℕ :=
  12 * jOf x * ((1 + ((jOf x).size - 1)) * (1 + ((jOf x).size - 1))) * List.length (α := Unit) x.1.1

/-- Unary upper bound on `B`. -/
def ubOf (x : tOn.denote) : List Unit :=
  umul (umul (umul (units 12) (() :: (x.1.2.2.2.map fun _ => ())))
    (umul (() :: () :: (x.1.2.2.2.map fun _ => ())) (() :: () :: (x.1.2.2.2.map fun _ => ())))) x.1.1
/-- Unary upper bound on `H`. -/
def uhOf (x : tOn.denote) : List Unit := umul (units 4) x.1.2.1 ++ units 10
/-- Unary upper bound on the loop lengths. -/
def wOf (x : tOn.denote) : List Unit :=
  umul (units 32) (umul (umul (uhOf x) (umul (uhOf x) (uhOf x)))
    (umul (umul (ubOf x) (ubOf x)) (umul (ubOf x) (ubOf x))))

/-- Planner input of a step. -/
def plIn (x : tOn.denote) : tPl.denote :=
  (((x.1.2.1, x.1.2.2.2), (0 : ℚ) :: x.2), (bOf x, wOf x))

/-- Largest offered weight of a step. -/
def vOf (x : tOn.denote) : ℚ :=
  VL ((x.1.2.1, x.1.2.2.2), ((0 : ℚ) :: x.2, (([] : List ℚ), ([] : List ℚ))))

/-- Trial arrival from the planner's choice and the oracle's answer. -/
def arrOf (x : tOn.denote) (y ds : List ℚ) : tArr.denote :=
  ((0 : ℚ) :: x.2, (y, if y.isEmpty then
    (List.range (List.length (α := Unit) x.1.2.1 + 1)).map fun k => if k = 0 then 1 else 0
    else dVec (List.length (α := Unit) x.1.2.1) ds))

section
variable (selFn : SelFn) (ctrlFn : CtrlFn)

/-- The planner's choice. -/
noncomputable def choiceD (x : tOn.denote) : PMF (List ℚ) :=
  if decide (0 < vOf x) then planD selFn ctrlFn (plIn x) else PMF.pure []

/-- Arrival data with the planner's choice. -/
noncomputable def trialD (x : tOn.denote) (y : List ℚ) : tArr.denote :=
  arrOf x y (selFn (List.length (α := Unit) x.1.2.1, y))

/-- One online step on data. -/
noncomputable def onlineD (x : tOn.denote) : PMF (ℕ × tMem.denote) :=
  (choiceD selFn ctrlFn x).bind fun y =>
    (stepD ctrlFn ((List.length (α := Unit) x.1.2.1, x.1.2.2.1), trialD selFn x y)).map fun q =>
      (q.1, (x.1.1, (x.1.2.1, (q.2, x.1.2.2.2 ++ [trialD selFn x y]))))

/-! ### Law -/

/-- Encoded configuration. -/
noncomputable def encC (m : ℕ) {n : ℕ} (x : Cfg n) : tMem.denote :=
  (units m, (units n, (encS x.2, encH selFn ctrlFn x.1)))

lemma log_eq_size {j : ℕ} (hj : 0 < j) : Nat.log 2 j = j.size - 1 := by
  have h1 : 0 < j.size := Nat.size_pos.2 hj
  obtain ⟨h2, h3⟩ := (size_eq_iff (r := j) h1).1 rfl
  refine le_antisymm ?_ (Nat.le_log_of_pow_le (by norm_num) h2)
  have := Nat.log_lt_of_lt_pow (b := 2) hj.ne' h3
  omega

variable {n : ℕ} (m : ℕ) (x : Cfg n) (a : CostModel.RatArrival n)

/-- Step input of a configuration. -/
noncomputable def inC : tOn.denote := (encC selFn ctrlFn m x, a.weights)

lemma ws_eq : ((0 : ℚ) :: a.weights) = wsL (toT a) := by
  simp [CostModel.RatArrival.weights, wsL, verts, List.map_ofFn, Function.comp_def, ratVertexWeight,
    toT]

lemma inC_n : List.length (α := Unit) (inC selFn ctrlFn m x a).1.2.1 = n := List.length_replicate
lemma inC_m : List.length (α := Unit) (inC selFn ctrlFn m x a).1.1 = m := List.length_replicate
lemma inC_j : jOf (inC selFn ctrlFn m x a) = x.1.length + 1 := by
  change List.length (encH selFn ctrlFn x.1) + 1 = _
  unfold encH; rw [List.length_map]

lemma bOf_eq : bOf (inC selFn ctrlFn m x a) = Bm m (x.1.length + 1) := by
  unfold bOf Bm
  rw [inC_j, inC_m, log_eq_size (Nat.succ_pos _), pow_two]

lemma vOf_eq : vOf (inC selFn ctrlFn m x a) = VQ x.1 (toT a) := by
  rw [← VL_eq selFn ctrlFn x.1 (toT a) none]
  unfold vOf VL
  congr 1
  unfold offL
  change (encH selFn ctrlFn x.1 ++ [((0 : ℚ) :: a.weights, _)]).flatMap _ =
    (encH selFn ctrlFn x.1 ++ [encA selFn ctrlFn (toT a, none)]).flatMap _
  rw [List.flatMap_append, List.flatMap_append]
  congr 1
  change List.tail (α := ℚ) ((0 : ℚ) :: a.weights) ++ [] = List.tail (α := ℚ) (wsL (toT a)) ++ []
  rw [ws_eq]

lemma ub_len : List.length (ubOf (inC selFn ctrlFn m x a)) =
    12 * (x.1.length + 1) * ((x.1.length + 2) * (x.1.length + 2)) * m := by
  have h1 : List.length (List.map (fun _ => ()) (inC selFn ctrlFn m x a).1.2.2.2) = x.1.length := by
    rw [List.length_map]
    change List.length (encH selFn ctrlFn x.1) = _
    unfold encH; rw [List.length_map]
  unfold ubOf
  simp only [umul_length, List.length_cons, h1, List.length_replicate, inC_m]

lemma b_le : bOf (inC selFn ctrlFn m x a) ≤ List.length (ubOf (inC selFn ctrlFn m x a)) := by
  rw [ub_len]
  unfold bOf
  rw [inC_j, inC_m]
  have h1 : (x.1.length + 1).size ≤ x.1.length + 1 := Nat.size_le.2 Nat.lt_two_pow_self
  have h2 : 1 + ((x.1.length + 1).size - 1) ≤ x.1.length + 2 := by omega
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h2))

lemma h_le : gradEstH n ≤ List.length (uhOf (inC selFn ctrlFn m x a)) := by
  rw [← HN_eq]
  unfold uhOf HN
  rw [List.length_append, umul_length, inC_n]
  have : (4 * (n + 1) - 1).size ≤ 4 * (n + 1) - 1 := Nat.size_le.2 Nat.lt_two_pow_self
  simp only [List.length_replicate]; omega

lemma w_bounds (hm : 0 < m) : 2 ^ gradEstL n (Bm m (x.1.length + 1)) ≤
      List.length (wOf (inC selFn ctrlFn m x a)) ∧
    mwSteps n (Bm m (x.1.length + 1)) ≤ List.length (wOf (inC selFn ctrlFn m x a)) ∧
    0 < Bm m (x.1.length + 1) := by
  have hb := b_le selFn ctrlFn m x a
  have hh := h_le selFn ctrlFn m x a
  rw [bOf_eq] at hb
  set B := Bm m (x.1.length + 1)
  have hB : 0 < B := by
    have : 0 < 12 * (x.1.length + 1) * (1 + Nat.log 2 (x.1.length + 1)) ^ 2 * m := by positivity
    exact this
  set b := List.length (ubOf (inC selFn ctrlFn m x a))
  set q := List.length (uhOf (inC selFn ctrlFn m x a))
  set H := gradEstH n
  have hH : 0 < H := by simp only [H, gradEstH]; omega
  have hW : List.length (wOf (inC selFn ctrlFn m x a)) =
      32 * ((q * (q * q)) * ((b * b) * (b * b))) := by
    unfold wOf; simp only [umul_length, List.length_replicate]; rfl
  have hL : gradEstL n B = (H * B ^ 2 - 1).size := by
    rw [← LN_eq n hB]; unfold LN; rw [HN_eq]
  set Y := H * B ^ 2 with hY
  have hY1 : 1 ≤ Y := Nat.mul_pos hH (pow_pos hB 2)
  have h2L : 2 ^ gradEstL n B ≤ 2 * Y := by
    rw [hL]
    rcases Nat.eq_zero_or_pos (Y - 1) with h0 | h0
    · rw [h0]; simp; omega
    · have h1 : 0 < (Y - 1).size := Nat.size_pos.2 h0
      obtain ⟨h3, -⟩ := (size_eq_iff (r := Y - 1) h1).1 rfl
      have : 2 ^ (Y - 1).size = 2 * 2 ^ ((Y - 1).size - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
  have hLY : gradEstL n B + 1 ≤ 2 * Y := by
    rw [hL]
    have : (Y - 1).size ≤ Y - 1 := Nat.size_le.2 Nat.lt_two_pow_self
    omega
  have hBB : B ^ 2 ≤ b * b := by rw [pow_two]; exact Nat.mul_le_mul hb hb
  have hbb1 : 1 ≤ b * b := (Nat.one_le_pow _ _ hB).trans hBB
  have hq1 : 1 ≤ q := Nat.lt_of_lt_of_le hH hh
  have hYb : Y ≤ q * (b * b) := Nat.mul_le_mul hh hBB
  have hqq : 1 ≤ q * q := Nat.mul_pos hq1 hq1
  refine ⟨?_, ?_, hB⟩
  · rw [hW]
    refine h2L.trans ?_
    have : q * (b * b) ≤ (q * (q * q)) * ((b * b) * (b * b)) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hqq) (Nat.le_mul_of_pos_right _ hbb1)
    omega
  · rw [hW]
    have e1 : mwSteps n B = 16 * ((H * H) * (gradEstL n B + 1) * B ^ 2) := by
      unfold mwSteps gradEstC; ring
    have e2 : (H * H) * (gradEstL n B + 1) * B ^ 2 ≤ (q * q) * (2 * (q * (b * b))) * (b * b) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hh hh)
        (hLY.trans (Nat.mul_le_mul_left 2 hYb))) hBB
    have e3 : (q * q) * (2 * (q * (b * b))) * (b * b) =
        2 * ((q * (q * q)) * ((b * b) * (b * b))) := by ring
    rw [e1]; omega

/-- A choice the planner makes by arrival `N`. -/
def OkChoice (m N : ℕ) : Choice n → Prop
  | none => True
  | some y => ∃ j, 1 ≤ j ∧ j ≤ N ∧ ∃ Wt : Option (Fin n) → ℚ, (∀ v, 0 < Wt v) ∧ y = yOf (Bm m j) Wt

lemma Bm_pos {m j : ℕ} (hm : 0 < m) (hj : 1 ≤ j) : 0 < Bm m j := by
  unfold Bm; have : 0 < j := hj; positivity

lemma OkChoice.valid {m N : ℕ} (hm : 0 < m) {c : Choice n} (h : OkChoice m N c) : ValidChoice c := by
  cases c with
  | none => trivial
  | some y =>
    obtain ⟨j, hj, -, Wt, hW, rfl⟩ := h
    exact yOf_valid (Bm_pos hm hj) hW

lemma planPMF_ok {h : CHist n} {a : RatArrival n} {c : Choice n}
    (hc : c ∈ (planPMF selFn ctrlFn m h a).support) : OkChoice m (h.length + 1) c := by
  unfold planPMF at hc
  split_ifs at hc
  · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hc
    obtain ⟨t, -, Wt, hWt, rfl⟩ := hc
    exact ⟨h.length + 1, by omega, le_rfl, Wt, weights_pos selFn ctrlFn h a _ t Wt hWt, rfl⟩
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hc; subst hc; trivial

lemma plIn_eq : plIn (inC selFn ctrlFn m x a) =
    encPl selFn ctrlFn x.1 (toT a) (Bm m (x.1.length + 1)) (wOf (inC selFn ctrlFn m x a)) := by
  unfold plIn encPl
  rw [bOf_eq]
  exact congrArg (fun w => (((units n, encH selFn ctrlFn x.1), w),
    (Bm m (x.1.length + 1), wOf (inC selFn ctrlFn m x a)))) (ws_eq a)

lemma choiceD_law (hspec : ClmDAppE.OracleSpec selFn ctrlFn) (hm : 0 < m) (hv : ValidHist x.1) :
    choiceD selFn ctrlFn (inC selFn ctrlFn m x a) =
      (planPMF selFn ctrlFn m x.1 (toT a)).map yL := by
  obtain ⟨h1, h2, h3⟩ := w_bounds selFn ctrlFn m x a hm
  unfold choiceD planPMF
  rw [vOf_eq]
  by_cases hV : 0 < VQ x.1 (toT a)
  · rw [decide_eq_true hV, if_pos rfl, if_pos hV, plIn_eq,
      planD_law selFn ctrlFn hspec hv (toT a) hV h3 h1 h2, PMF.map_bind]
    congr 1; funext t
    rw [PMF.map_comp]
    congr 1; funext Wt
    exact (vecToList_eq _).symm
  · rw [decide_eq_false hV, if_neg hV, if_neg (by simp), PMF.pure_map]; rfl

lemma trialD_eq (hspec : ClmDAppE.OracleSpec selFn ctrlFn) {c : Choice n} (hc : ValidChoice c) :
    trialD selFn (inC selFn ctrlFn m x a) (yL c) = encA selFn ctrlFn (toT a, c) := by
  unfold trialD arrOf
  rw [inC_n]
  cases c with
  | none =>
    have h1 : ((List.range (n + 1)).map fun k => if k = 0 then (1 : ℚ) else 0) =
        dL selFn ctrlFn (none : Choice n) := by
      rw [range_verts, List.map_map]
      unfold dL
      refine List.map_congr_left fun v _ => ?_
      cases v with
      | none => simp [vix, ClmDAppE.vertexIndex, ratAct, dummyRat]
      | some i => simp [vix, ClmDAppE.vertexIndex, ratAct, dummyRat]
    have h2 : (yL (none : Choice n)).isEmpty = true := rfl
    rw [h2, if_pos rfl, h1]
    exact congrArg (fun w => (w, (([] : List ℚ), dL selFn ctrlFn (none : Choice n)))) (ws_eq a)
  | some y =>
    have h2 : (yL (some y)).isEmpty = false := rfl
    have h3 : dVec n (selFn (n, yL (some y))) = dL selFn ctrlFn (some y) := by
      have e1 : dL selFn ctrlFn (some y) = gL (ratOracle selFn ctrlFn y).d := rfl
      rw [dVec_eq, e1, (ratOracle_Z selFn ctrlFn hspec hc).2]; rfl
    rw [h2, if_neg (by simp), h3]
    exact congrArg (fun w => (w, (yL (some y), dL selFn ctrlFn (some y)))) (ws_eq a)

/-- Law of the online step on encoded configurations. -/
theorem onlineD_law (hspec : ClmDAppE.OracleSpec selFn ctrlFn) (hm : 0 < m) (hv : ValidHist x.1)
    (hs : x.2 ∈ (simRun n (ratH selFn ctrlFn x.1)).support) :
    onlineD selFn ctrlFn (inC selFn ctrlFn m x a) =
      (stepPMF selFn ctrlFn m x (toT a)).map fun r => (encW r.1, encC selFn ctrlFn m r.2) := by
  unfold onlineD stepPMF
  rw [choiceD_law selFn ctrlFn m x a hspec hm hv, PMF.bind_map, PMF.map_bind]
  refine PMF.ext fun z => ?_
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun c => ?_
  by_cases hc : c ∈ (planPMF selFn ctrlFn m x.1 (toT a)).support
  swap
  · rw [(PMF.apply_eq_zero_iff _ _).2 hc, zero_mul, zero_mul]
  congr 1
  have hc' := (planPMF_ok selFn ctrlFn m hc).valid hm
  simp only [Function.comp]
  rw [trialD_eq selFn ctrlFn m x a hspec hc', inC_n]
  change ((stepD ctrlFn ((n, encS x.2), encA selFn ctrlFn (toT a, c))).map _) z = _
  rw [stepD_law selFn ctrlFn hspec hs (toT a) hc', PMF.map_comp, PMF.map_comp]
  congr 2; funext J
  simp only [Function.comp, encC]
  have : encH selFn ctrlFn (x.1 ++ [(toT a, c)]) =
      encH selFn ctrlFn x.1 ++ [encA selFn ctrlFn (toT a, c)] := by simp [encH]
  rw [this]; rfl

end

end UL.Proof_clm_e_impl
