import UL.Proof.clm_e_impl.EstCost
import UL.Proof.clm_e_poly_time.Ratio
set_option autoImplicit false

/-! Rounding and weight update of the multiplicative-weights planner on lists, with correctness and
size bounds. -/

namespace UL.Proof_clm_e_impl

open UL.CostModel hiding RatArrival
open UL.ClmETrajectory (SimState RatArrival ratVertexWeight simRun simStep)
open UL.Proof_clm_d_finite_lp.Race4

/-- Natural floor of a nonnegative rational. -/
def flQ (q : ℚ) : ℕ := q.num.natAbs / q.den

/-- Rounded benchmark vector (dummy first) of a weight vector (dummy first). -/
def yLst (nB : ℕ) (Wt : List ℚ) : List ℚ :=
  (1 - ((Wt.tail.map fun w => ((flQ ((nB : ℚ) * (w / Wt.sum)) : ℕ) : ℚ) / (nB : ℚ)).sum)) ::
    Wt.tail.map fun w => ((flQ ((nB : ℚ) * (w / Wt.sum)) : ℕ) : ℚ) / (nB : ℚ)

/-- Update factor. -/
def facQ (n B : ℕ) (g : ℚ) : ℚ := 1 - mwEtaQ n B * g + mwEtaQ n B ^ 2 * g ^ 2

/-- Updated weights. -/
def updLst (n B : ℕ) (Wt g : List ℚ) : List ℚ := List.zipWith (fun w x => w * facQ n B x) Wt g

/-- Selection vector as a full list from the oracle output. -/
def dVec (n : ℕ) (xs : List ℚ) : List ℚ := (List.range (n + 1)).map fun k => xs.getD k 0

lemma flQ_eq {q : ℚ} (hq : 0 ≤ q) : flQ q = Nat.floor (q : ℝ) := by
  have h1 : 0 ≤ q.num := Rat.num_nonneg.2 hq
  symm
  rw [Nat.floor_eq_iff (by exact_mod_cast hq)]
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have e1 : (q : ℝ) * q.den = (q.num.natAbs : ℝ) := by
    have : (q : ℝ) * q.den = (q.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
    rw [this]
    have h2 : ((q.num.natAbs : ℕ) : ℤ) = q.num := Int.natAbs_of_nonneg h1
    have h5 : (((q.num.natAbs : ℕ) : ℤ) : ℝ) = (q.num : ℝ) := by rw [h2]
    rw [← h5, Int.cast_natCast]
  have h3 : ((flQ q * q.den : ℕ) : ℝ) ≤ q.num.natAbs := by
    exact_mod_cast Nat.div_mul_le_self q.num.natAbs q.den
  have h4 : ((q.num.natAbs : ℕ) : ℝ) < ((flQ q + 1) * q.den : ℕ) := by
    have := Nat.lt_div_mul_add (a := q.num.natAbs) (b := q.den) q.den_pos
    have h5 : q.num.natAbs < (flQ q + 1) * q.den := by rw [add_mul, one_mul]; exact this
    exact_mod_cast h5
  push_cast at h3 h4
  constructor
  · rw [← e1] at h3; exact le_of_mul_le_mul_right h3 hd
  · rw [← e1] at h4; exact lt_of_mul_lt_mul_right h4 hd.le

section
variable {n : ℕ}

lemma gL_tail (g : Option (Fin n) → ℚ) : (gL g).tail = List.ofFn fun i => g (some i) := by
  simp [gL, verts, List.map_ofFn, Function.comp_def]

lemma vecToList_eq (y : Option (Fin n) → ℚ) : ClmDAppE.vecToList y = gL y := by
  simp [ClmDAppE.vecToList, gL, verts, List.map_ofFn, Function.comp_def]

lemma gL_sum (g : Option (Fin n) → ℚ) : (gL g).sum = ∑ v, g v := sum_verts g

lemma yLst_eq {B : ℕ} {W : Option (Fin n) → ℚ} (hW : ∀ v, 0 < W v) :
    yLst (n * B) (gL W) = gL (yOf B W) := by
  have hS : 0 < ∑ v, W v := Finset.sum_pos (fun v _ => hW v) ⟨none, Finset.mem_univ _⟩
  have hent : ∀ i : Fin n, ((flQ (((n * B : ℕ) : ℚ) * (W (some i) / (gL W).sum)) : ℕ) : ℚ) /
      ((n * B : ℕ) : ℚ) = yOf B W (some i) := by
    intro i
    rw [gL_sum]
    have h0 : 0 ≤ ((n * B : ℕ) : ℚ) * (W (some i) / ∑ v, W v) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hW _).le hS.le)
    rw [flQ_eq h0]
    unfold yOf mwRoundVecQ mwNormalize
    push_cast; rfl
  have htail : ((gL W).tail.map fun w => ((flQ (((n * B : ℕ) : ℚ) * (w / (gL W).sum)) : ℕ) : ℚ) /
      ((n * B : ℕ) : ℚ)) = List.ofFn fun i => yOf B W (some i) := by
    rw [gL_tail, List.map_ofFn]
    congr 1; funext i; exact hent i
  unfold yLst
  rw [htail, ← vecToList_eq]
  unfold ClmDAppE.vecToList
  congr 1
  rw [List.sum_ofFn]; rfl

lemma updLst_eq (B : ℕ) (W g : Option (Fin n) → ℚ) :
    updLst n B (gL W) (gL g) = gL (updQ B W g) := by
  unfold updLst gL
  induction verts n with
  | nil => rfl
  | cons v l ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]; rfl

lemma dVec_eq (xs : List ℚ) : dVec n xs = gL (ClmDAppE.listToVec n xs) := by
  unfold dVec gL
  rw [range_verts, List.map_map]
  exact List.map_congr_left fun v _ => by cases v <;> rfl

lemma facQ_pos (B : ℕ) (g : ℚ) : 0 < facQ n B g := by
  unfold facQ
  nlinarith [sq_nonneg (mwEtaQ n B * g - 1 / 2)]

lemma updQ_pos {B : ℕ} {W : Option (Fin n) → ℚ} (hW : ∀ v, 0 < W v) (g : Option (Fin n) → ℚ) :
    ∀ v, 0 < updQ B W g v := fun v => mul_pos (hW v) (facQ_pos B (g v))

lemma yOf_valid {B : ℕ} (hB : 0 < B) {W : Option (Fin n) → ℚ} (hW : ∀ v, 0 < W v) :
    ValidChoice (some (yOf B W)) := by
  have hS : (0 : ℝ) < ∑ v, (W v : ℝ) :=
    Finset.sum_pos (fun v _ => by exact_mod_cast hW v) ⟨none, Finset.mem_univ _⟩
  refine Proof_clm_e_poly_time.PayoffInfra.mwRoundVecQ_simplex hB ⟨fun v => ?_, ?_⟩
  · have h0 : (0 : ℝ) ≤ (W v : ℝ) := by exact_mod_cast (hW v).le
    exact div_nonneg h0 hS.le
  · unfold mwNormalize; rw [← Finset.sum_div]; exact div_self hS.ne'

end

/-! ### Sizes -/

lemma ratBits_mul_le (x y : ℚ) : ratBits (x * y) ≤ ratBits x + ratBits y := by
  have hn : (x * y).num.natAbs ≤ x.num.natAbs * y.num.natAbs := by
    rw [Rat.mul_num, Int.natAbs_ediv_of_dvd (by
      exact Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)), Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.div_le_self _ _
  have hd : (x * y).den ≤ x.den * y.den := by
    rw [Rat.mul_den]; exact Nat.div_le_self _ _
  have h1 := log2_mono' hn; have h2 := log2_mono' hd
  have h3 := log2_mul_le x.num.natAbs y.num.natAbs; have h4 := log2_mul_le x.den y.den
  unfold ratBits; omega

section
variable {α : Type} [PEnc α]

lemma poly_flQ {q : α → ℚ} (hq : Poly q) : Poly fun a => flQ (q a) :=
  hq.rat_num.int_natAbs.nat_div hq.rat_den

lemma poly_yLst {nB : α → ℕ} {W : α → List ℚ} (hn : Poly nB) (hW : Poly W) :
    Poly fun a => yLst (nB a) (W a) := by
  have hf : Poly fun p : α × ℚ =>
      ((flQ ((nB p.1 : ℚ) * (p.2 / (W p.1).sum)) : ℕ) : ℚ) / (nB p.1 : ℚ) :=
    (poly_flQ ((hn.comp Poly.fst).rat_ofNat.rat_mul
      (Poly.snd.rat_div (hW.comp Poly.fst).rat_sum))).rat_ofNat.rat_div (hn.comp Poly.fst).rat_ofNat
  have hl := pmapL hf hW.tail'
  exact ((pconst (1 : ℚ)).rat_sub hl.rat_sum).cons' hl

/-- `C = 16 H (L + 1)`. -/
def CN (n B : ℕ) : ℕ := 16 * HN n * ((LN n B).size + 1)

lemma CN_eq (n : ℕ) {B : ℕ} (hB : 0 < B) : CN n B = gradEstC n B := by
  unfold CN gradEstC; rw [HN_eq, LN_eq n hB]

lemma poly_CN {n B : α → ℕ} (hn : Poly n) (hB : Poly B) : Poly fun a => CN (n a) (B a) :=
  ((pconst 16).nat_mul (poly_HN hn)).nat_mul ((Poly.p_size (poly_LN hn hB)).nat_add (pconst 1))

/-- Update factor computed from `C`. -/
def facN (n B : ℕ) (g : ℚ) : ℚ :=
  1 - 1 / ((CN n B * B : ℕ) : ℚ) * g +
    1 / ((CN n B * B : ℕ) : ℚ) * g * (1 / ((CN n B * B : ℕ) : ℚ) * g)

lemma facN_eq (n : ℕ) {B : ℕ} (hB : 0 < B) (g : ℚ) : facN n B g = facQ n B g := by
  unfold facN facQ mwEtaQ; rw [CN_eq n hB]; push_cast; ring

lemma poly_facN {n B : α → ℕ} {g : α → ℚ} (hn : Poly n) (hB : Poly B) (hg : Poly g) :
    Poly fun a => facN (n a) (B a) (g a) := by
  have h1 := ((pconst (1 : ℚ)).rat_div ((poly_CN hn hB).nat_mul hB).rat_ofNat).rat_mul hg
  exact ((pconst (1 : ℚ)).rat_sub h1).rat_add (h1.rat_mul h1)

/-- Updated weights computed from `C`. -/
def updN (n B : ℕ) (Wt g : List ℚ) : List ℚ := List.zipWith (fun w x => w * facN n B x) Wt g

lemma updN_eq (n : ℕ) {B : ℕ} (hB : 0 < B) (Wt g : List ℚ) : updN n B Wt g = updLst n B Wt g := by
  unfold updN updLst; congr 1; funext w x; rw [facN_eq n hB]

lemma poly_updN {n B : α → ℕ} {W g : α → List ℚ} (hn : Poly n) (hB : Poly B) (hW : Poly W)
    (hg : Poly g) : Poly fun a => updN (n a) (B a) (W a) (g a) :=
  Poly.zipWith (f := fun p : α × (ℚ × ℚ) => p.2.1 * facN (n p.1) (B p.1) p.2.2)
    (Poly.snd.fst'.rat_mul (poly_facN (hn.comp Poly.fst) (hB.comp Poly.fst) Poly.snd.snd')) hW hg

lemma poly_dVec {u : α → List Unit} {xs : α → List ℚ} (hu : Poly u) (hx : Poly xs) :
    Poly fun a => dVec (u a).length (xs a) :=
  pmapL (f := fun p : α × ℕ => (xs p.1).getD p.2 0)
    ((hx.comp Poly.fst).list_getD Poly.snd (pconst 0)) (Poly.range_add_const hu 1)

end

end UL.Proof_clm_e_impl
