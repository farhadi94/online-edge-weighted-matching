import UL.Proof.clm_e_impl.EstNumbers
set_option autoImplicit false

/-! The gradient estimator as a polynomial-cost kernel on data, and its law. -/

namespace UL.Proof_clm_e_impl

open UL.CostModel hiding RatArrival
open UL.ClmETrajectory (SimState RatArrival ratVertexWeight simRun simStep)
open UL.Proof_clm_d_finite_lp.Race4
open scoped ENNReal

/-- `((n, history), trial arrival)`. -/
abbrev tTr : Ty := .prod tRun tArr
abbrev tPair : Ty := .prod tSim tSim
/-- Estimator input: `(trial, (B, unary bound on 2^L))`. -/
abbrev tG : Ty := .prod tTr (.prod .nat tU)

/-! ### Offers on data -/

def offL (x : tTr.denote) : List ℚ :=
  (x.1.2 ++ [x.2]).flatMap fun p => List.tail (α := ℚ) p.1

def VL (x : tTr.denote) : ℚ := maxFrom 0 (offL x)
def denL (x : tTr.denote) : ℕ := ((offL x).map Rat.den).prod
def minFrom (x : ℚ) (l : List ℚ) : ℚ := -maxFrom (-x) (l.map fun y => -y)
def levL (x : tTr.denote) (r : ℕ) : ℚ :=
  minFrom (VL x) ((offL x).filter fun u => decide ((r : ℚ) < denL x * u))
def levN (x : tTr.denote) : ℕ := ((denL x : ℚ) * VL x).num.natAbs

/-! ### The estimator on data -/

/-- Empirical gradient integrand of vertex `i`. -/
def YL (x : tTr.denote) (u : ℚ) (l : List (SimD × SimD)) (i : ℕ) : ℚ :=
  max (potL (x.1.1.length + 2) (l.map Prod.fst) i u)
    (potL (x.1.1.length + 2) (l.map Prod.snd) i u) -
    appEGammaQ * List.getD (α := ℚ) x.2.1 i 0 / VL x

/-- Number of replays for the draw `r`. -/
def repN (x : tG.denote) (r : ℕ) : ℕ := 2 ^ (LN x.1.1.1.length x.2.1).size / 2 ^ r.size

def ghatL (x : tG.denote) (u : ℚ) (r : ℕ) (l : List (SimD × SimD)) : List ℚ :=
  (List.range (x.1.1.1.length + 1)).map fun i =>
    (if repN x r = 1 then YL x.1 u (l.take 1) i
      else YL x.1 u (l.take (repN x r)) i - YL x.1 u (l.take (repN x r / 2)) i) /
      (if r = 0 then 1 / (repN x r : ℚ) else 1 / ((2 * repN x r : ℕ) : ℚ))

/-! ### Correctness of the pieces -/

section
variable (selFn : SelFn) (ctrlFn : CtrlFn) {n : ℕ} (h : CHist n) (a : RatArrival n) (c : Choice n)

/-- Encoded trial. -/
noncomputable def encT : tTr.denote := ((units n, encH selFn ctrlFn h), encA selFn ctrlFn (a, c))

lemma offL_eq : offL (encT selFn ctrlFn h a c) = offers h a := by
  have hw : ∀ p : RatArrival n × Choice n,
      List.tail (α := ℚ) (encA selFn ctrlFn p).1 = List.ofFn p.1.weight := by
    intro p; simp [encA, wsL, verts, List.map_ofFn, Function.comp_def, ratVertexWeight]
  have h1 : encH selFn ctrlFn h ++ [encA selFn ctrlFn (a, c)] =
      (h ++ [(a, c)]).map (encA selFn ctrlFn) := by simp [encH]
  unfold offL offers encT
  change (encH selFn ctrlFn h ++ [encA selFn ctrlFn (a, c)]).flatMap _ = _
  rw [h1, List.flatMap_map]
  have h2 : h.map Prod.fst ++ [a] = (h ++ [(a, c)]).map Prod.fst := by simp
  rw [h2, List.flatMap_map]
  congr 1; funext p; exact hw p

lemma maxFrom_zero (l : List ℚ) : maxFrom 0 l = l.foldr max 0 := by
  obtain ⟨⟨a1, a2⟩, a3⟩ := maxFrom_spec l 0
  obtain ⟨b1, b2, b3⟩ := foldr_max_spec l
  refine le_antisymm ?_ ?_
  · rcases a3 with h | h
    · rw [h]; exact b1
    · exact b2 _ h
  · rcases b3 with h | h
    · rw [h]; exact a1
    · exact a2 _ h

lemma minFrom_eq (V : ℚ) (l : List ℚ) : minFrom V l = l.foldr min V := by
  obtain ⟨⟨a1, a2⟩, a3⟩ := maxFrom_spec (l.map fun y => -y) (-V)
  obtain ⟨b1, b2, b3⟩ := foldr_min_spec V l
  unfold minFrom
  refine le_antisymm ?_ ?_
  · rcases b3 with h | h
    · rw [h]; linarith
    · have := a2 _ (List.mem_map_of_mem (f := fun y : ℚ => -y) h); linarith
  · rcases a3 with h | h
    · rw [h]; linarith
    · obtain ⟨y, hy, he⟩ := List.mem_map.1 h
      rw [← he]; have := b1 y hy; linarith

lemma VL_eq : VL (encT selFn ctrlFn h a c) = VQ h a := by
  unfold VL VQ; rw [offL_eq, maxFrom_zero]

lemma denL_eq : denL (encT selFn ctrlFn h a c) = offerDen h a := by
  unfold denL offerDen; rw [offL_eq]

lemma levL_eq (r : ℕ) : levL (encT selFn ctrlFn h a c) r = levelOf h a r := by
  unfold levL levelOf; rw [offL_eq, VL_eq, denL_eq, minFrom_eq]

lemma levN_eq (hV : 0 < VQ h a) :
    levN (encT selFn ctrlFn h a c) = ((offerDen h a : ℚ) * VQ h a).num.toNat := by
  unfold levN; rw [denL_eq, VL_eq]
  have : 0 ≤ ((offerDen h a : ℚ) * VQ h a).num :=
    Rat.num_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) hV.le)
  omega

/-- Encoded pair of states. -/
noncomputable def encP (q : SimState n × SimState n) : tPair.denote := (encS q.1, encS q.2)

lemma YL_eq {u : ℚ} (hu : 0 < u) (l : List (SimState n × SimState n)) (i : Option (Fin n)) :
    YL (encT selFn ctrlFn h a c) u (l.map encP) (vix i) = YQ h a u l i := by
  have e1 : (l.map (encP (n := n))).map Prod.fst = (l.map Prod.fst).map encS := by
    rw [List.map_map, List.map_map]; rfl
  have e2 : (l.map (encP (n := n))).map Prod.snd = (l.map Prod.snd).map encS := by
    rw [List.map_map, List.map_map]; rfl
  have e3 : List.getD (α := ℚ) (encT selFn ctrlFn h a c).2.1 (vix i) 0 = ratVertexWeight a i := by
    change (wsL a).getD (vix i) 0 = _
    unfold wsL
    rw [List.getD_eq_getElem?_getD]; simp [List.getElem?_map, verts_getElem]
  have e4 : List.length (α := Unit) (encT selFn ctrlFn h a c).1.1 = n := List.length_replicate
  unfold YL YQ
  rw [e3, VL_eq, e4]
  have p1 := potL_eq (l.map Prod.fst) i hu
  have p2 := potL_eq (l.map Prod.snd) i hu
  rw [← e1] at p1; rw [← e2] at p2
  exact congrArg₂ (fun x y => max x y - appEGammaQ * ratVertexWeight a i / VQ h a) p1 p2

/-- Vector over the vertices as a list. -/
def gL (g : Option (Fin n) → ℚ) : List ℚ := (verts n).map g

/-- Estimator input for parameter `B`. -/
noncomputable def encG (B : ℕ) (W : List Unit) : tG.denote := (encT selFn ctrlFn h a c, (B, W))

lemma repN_eq {B : ℕ} (hB : 0 < B) (W : List Unit) {r : ℕ} (hr : r < 2 ^ gradEstL n B) :
    repN (encG selFn ctrlFn h a c B W) r = 2 ^ (gradEstL n B - r.size) := by
  have e4 : List.length (α := Unit) (encT selFn ctrlFn h a c).1.1 = n := List.length_replicate
  unfold repN
  change 2 ^ (LN (List.length (α := Unit) (encT selFn ctrlFn h a c).1.1) B).size / _ = _
  rw [e4, LN_eq n hB, Nat.pow_div (Nat.size_le.2 hr) (by norm_num)]

lemma ghatL_eq {B : ℕ} (hB : 0 < B) (W : List Unit) {r : ℕ} (hr : r < 2 ^ gradEstL n B)
    {u : ℚ} (hu : 0 < u) (l : List (SimState n × SimState n)) :
    ghatL (encG selFn ctrlFn h a c B W) u r (l.map encP) =
      gL (ghatQ h a (gradEstL n B) ⟨gradEstL n B - r.size, by omega⟩ u l) := by
  have e4 : List.length (α := Unit) (encT selFn ctrlFn h a c).1.1 = n := List.length_replicate
  unfold ghatL gL
  rw [repN_eq selFn ctrlFn h a c hB W hr]
  change (List.range (List.length (α := Unit) (encT selFn ctrlFn h a c).1.1 + 1)).map _ = _
  rw [e4, range_verts, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  set L := gradEstL n B
  have hrs : r.size ≤ L := Nat.size_le.2 hr
  have hY : ∀ k, YL (encG selFn ctrlFn h a c B W).1 u ((l.map encP).take k) (vix i) =
      YQ h a u (l.take k) i := fun k => by
    rw [← List.map_take]; exact YL_eq selFn ctrlFn h a c hu _ i
  simp only [Function.comp, hY]
  unfold ghatQ
  have hq : (if r = 0 then 1 / ((2 ^ (L - r.size) : ℕ) : ℚ)
      else 1 / ((2 * 2 ^ (L - r.size) : ℕ) : ℚ)) =
        gradEstKProbQ L ⟨L - r.size, by omega⟩ := by
    unfold gradEstKProbQ
    by_cases h0 : r = 0
    · subst h0; simp
    · have : 0 < r.size := Nat.size_pos.2 (Nat.pos_of_ne_zero h0)
      rw [if_neg h0, if_pos (by simp only; omega)]
      rw [one_div_pow, pow_succ']; push_cast; rfl
  rw [hq]
  by_cases hk : L - r.size = 0
  · rw [if_pos (by rw [hk]; rfl), if_pos hk]
  · rw [if_neg (by intro h1; exact hk ((Nat.pow_eq_one.1 h1).resolve_left (by norm_num))),
      if_neg hk]
    have : 2 ^ (L - r.size) / 2 = 2 ^ (L - r.size - 1) := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [hj, pow_succ]; simp
    rw [this]

end

/-! ### The kernel -/

section
variable (ctrlFn : CtrlFn)

/-- One replay pair on data. -/
noncomputable def pairD (x : tTr.denote) : PMF (SimD × SimD) :=
  (runD ctrlFn x.1).bind fun st =>
    (stepD ctrlFn ((x.1.1.length, st), x.2)).map fun q => (st, q.2)

/-- The estimator on data. -/
noncomputable def estD (x : tG.denote) : PMF (List ℚ) :=
  ((CostModel.uniformNat (levN x.1)).map (levL x.1)).bind fun u =>
    (CostModel.uniformNat (2 ^ (LN x.1.1.1.length x.2.1).size)).bind fun r =>
      (iidList (pairD ctrlFn x.1) (unary x.2.2 (repN x r)).length).map fun l => ghatL x u r l

variable (selFn : SelFn)

/-- Valid trial inputs with a positive offer. -/
def TrDom (x : tTr.denote) : Prop :=
  ∃ (n : ℕ) (h : CHist n) (a : RatArrival n) (c : Choice n), ValidHist h ∧ ValidChoice c ∧
    x = encT selFn ctrlFn h a c

lemma pairD_law (hspec : ClmDAppE.OracleSpec selFn ctrlFn) {n : ℕ} {h : CHist n} (hv : ValidHist h)
    (a : RatArrival n) {c : Choice n} (hc : ValidChoice c) :
    pairD ctrlFn (encT selFn ctrlFn h a c) = (replayPMF selFn ctrlFn h a c).map encP := by
  have e4 : List.length (α := Unit) (encT selFn ctrlFn h a c).1.1 = n := List.length_replicate
  unfold pairD
  rw [e4]
  change (runD ctrlFn (units n, encH selFn ctrlFn h)).bind _ = _
  rw [runD_law selFn ctrlFn hspec hv, PMF.bind_map]
  unfold replayPMF
  rw [PMF.map_bind]
  refine PMF.ext fun z => ?_
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun s => ?_
  by_cases hs : s ∈ (simRun n (ratH selFn ctrlFn h)).support
  · congr 1
    simp only [Function.comp]
    change ((stepD ctrlFn ((n, encS s), encA selFn ctrlFn (a, c))).map _) z = _
    rw [stepD_law selFn ctrlFn hspec hs a hc, PMF.map_comp, PMF.map_comp]
    unfold simStep; rw [PMF.map_comp]; rfl
  · rw [(PMF.apply_eq_zero_iff _ _).2 hs, zero_mul, zero_mul]

lemma iidList_map {α β : Type} (p : PMF α) (f : α → β) : ∀ r,
    iidList (p.map f) r = (iidList p r).map (List.map f)
  | 0 => by simp [iidList, PMF.pure_map]
  | r + 1 => by
      rw [iidList, iidList, iidList_map p f r, PMF.bind_map, PMF.map_bind]
      congr 1; funext l
      simp only [Function.comp]
      rw [PMF.map_comp, PMF.map_comp]
      congr 1; funext x; simp

theorem estD_law (hspec : ClmDAppE.OracleSpec selFn ctrlFn) {n : ℕ} {h : CHist n} (hv : ValidHist h)
    (a : RatArrival n) {c : Choice n} (hc : ValidChoice c) (hV : 0 < VQ h a) {B : ℕ} (hB : 0 < B)
    {W : List Unit} (hW : 2 ^ gradEstL n B ≤ W.length) :
    estD ctrlFn (encG selFn ctrlFn h a c B W) = (ghatPMF selFn ctrlFn h a B c).map gL := by
  have e4 : List.length (α := Unit) (encT selFn ctrlFn h a c).1.1 = n := List.length_replicate
  set L := gradEstL n B with hL
  have hlev : (CostModel.uniformNat (levN (encT selFn ctrlFn h a c))).map
      (levL (encT selFn ctrlFn h a c)) = levelPMF h a := by
    unfold levelPMF
    rw [levN_eq selFn ctrlFn h a c hV]
    congr 1; funext r; exact levL_eq selFn ctrlFn h a c r
  unfold estD ghatPMF
  change ((CostModel.uniformNat (levN (encT selFn ctrlFn h a c))).map
    (levL (encT selFn ctrlFn h a c))).bind _ = _
  rw [hlev, PMF.map_bind]
  refine PMF.ext fun z => ?_
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun u => ?_
  by_cases hu : u ∈ (levelPMF h a).support
  swap
  · rw [(PMF.apply_eq_zero_iff _ _).2 hu, zero_mul, zero_mul]
  have hupos : 0 < u := by
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    obtain ⟨-, -, h3⟩ := foldr_min_spec (VQ h a)
      ((offers h a).filter fun u => decide ((r : ℚ) < offerDen h a * u))
    unfold levelOf
    rcases h3 with h3 | h3
    · rw [h3]; exact hV
    · have h4 := of_decide_eq_true (List.mem_filter.1 h3).2
      have h5 : (0 : ℚ) < offerDen h a := by exact_mod_cast offerDen_pos h a
      have h6 : (0 : ℚ) ≤ r := Nat.cast_nonneg r
      by_contra hn; push_neg at hn
      nlinarith
  congr 2
  have hLN : (LN (List.length (α := Unit) (encT selFn ctrlFn h a c).1.1) B).size = L := by
    rw [e4]; exact LN_eq n hB
  change (CostModel.uniformNat (2 ^ (LN (List.length (α := Unit)
    (encT selFn ctrlFn h a c).1.1) B).size)).bind _ = _
  rw [hLN, PMF.map_bind]
  -- the truncation level
  let F : ℕ → PMF (List ℚ) := fun k =>
    if hk : k < L + 1 then (iidList (replayPMF selFn ctrlFn h a c) (2 ^ k)).map fun l =>
      gL (ghatQ h a L ⟨k, hk⟩ u l)
    else PMF.pure []
  have hR : ((gradEstKPMF L).bind fun k => ((iidList (replayPMF selFn ctrlFn h a c) (2 ^ k.val)).map
      fun l => ghatQ h a L k u l).map gL) = ((gradEstKPMF L).map Fin.val).bind F := by
    rw [PMF.bind_map]
    congr 1; funext k
    simp only [Function.comp, F, dif_pos k.isLt, PMF.map_comp]; rfl
  refine Eq.trans ?_ hR.symm
  rw [← kDraw_law, PMF.bind_map]
  refine PMF.ext fun w => ?_
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun r => ?_
  rw [uniformNat_apply (by positivity)]
  by_cases hr : r < 2 ^ L
  swap
  · rw [if_neg hr, zero_mul, zero_mul]
  congr 1
  have hrep : (unary W (repN (encG selFn ctrlFn h a c B W) r)).length = 2 ^ (L - r.size) := by
    rw [repN_eq selFn ctrlFn h a c hB W hr, unary_eq, List.length_replicate]
    exact (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)).trans hW
  simp only [Function.comp, F, dif_pos (show L - r.size < L + 1 by omega)]
  change ((iidList (pairD ctrlFn (encT selFn ctrlFn h a c))
    (unary W (repN (encG selFn ctrlFn h a c B W) r)).length).map _) w = _
  rw [hrep, pairD_law ctrlFn selFn hspec hv a hc, iidList_map, PMF.map_comp]
  congr 2; funext l
  exact ghatL_eq selFn ctrlFn h a c hB W hr hupos l

/-! ### Cost -/

variable {ctrlFn selFn}
variable {ctrl : Prog ClmDAppE.ctrlInTy (.list .rat)} {Cd kd : ℕ}

lemma rp_pairD (hspec : ClmDAppE.OracleSpec selFn ctrlFn)
    (hctrl : ctrl.Computes ctrlFn fun s => Cd * (s + 1) ^ kd) :
    RP (a := tTr) (b := tPair) (TrDom ctrlFn selFn) (pairD ctrlFn) := by
  have h1 : RP (a := tTr) (b := tSim) (TrDom ctrlFn selFn) fun x => runD ctrlFn x.1 :=
    ((rp_runD hspec hctrl).pre (a := tTr) (b := tRun) Poly.fst).mono (by
      rintro x ⟨n, h, a, c, hv, hc, rfl⟩; exact ⟨n, h, hv, rfl⟩)
  let tE : Ty := .prod tTr tSim
  have h2 : RP (a := tE) (b := .prod .nat tSim) (fun _ => True)
      fun q => stepD ctrlFn ((q.1.1.1.length, q.2), q.1.2) :=
    (rp_stepD hctrl).pre (a := tE) (b := tStepIn)
      ((Poly.fst.fst'.fst'.list_length.prod_mk Poly.snd).prod_mk Poly.fst.snd')
  have h3 := RP.mapC (a := tE) (b := .prod .nat tSim) (c := tPair) h2
    (f := fun q => (q.1.2, q.2.2)) (Poly.fst.snd'.prod_mk Poly.snd.snd')
  exact RP.bindC (a := tTr) (b := tSim) (c := tPair) h1 h3 fun _ _ _ _ => trivial

lemma poly_offL : Poly (offL : tTr.denote → List ℚ) :=
  Poly.flatMap (f := fun p : tTr.denote × tArr.denote => List.tail (α := ℚ) p.2.1)
    Poly.snd.fst'.tail' (Poly.fst.snd'.append' Poly.snd.singleton)

lemma poly_VL : Poly (VL : tTr.denote → ℚ) := Poly.p_maxFrom (pconst 0) poly_offL

lemma poly_denL : Poly (denL : tTr.denote → ℕ) :=
  Poly.p_natProd (pmapL (f := fun p : tTr.denote × ℚ => p.2.den) Poly.snd.rat_den poly_offL)

lemma poly_levL : Poly fun q : tTr.denote × ℕ => levL q.1 q.2 := by
  have hf := Poly.filter (p := fun p : (tTr.denote × ℕ) × ℚ =>
      decide ((p.1.2 : ℚ) < denL p.1.1 * p.2))
    (Poly.fst.snd'.rat_ofNat.rat_lt ((poly_denL.comp Poly.fst.fst').rat_ofNat.rat_mul Poly.snd))
    (poly_offL.comp (Poly.fst (α := tTr.denote) (β := ℕ)))
  exact (Poly.p_maxFrom (poly_VL.comp Poly.fst).rat_neg
    (pmapL (f := fun p : (tTr.denote × ℕ) × ℚ => -p.2) Poly.snd.rat_neg hf)).rat_neg

lemma poly_levN : Poly (levN : tTr.denote → ℕ) :=
  (poly_denL.rat_ofNat.rat_mul poly_VL).rat_num.int_natAbs

lemma poly_repN : Poly fun q : tG.denote × ℕ => repN q.1 q.2 :=
  (Poly.p_twoPowSize (poly_LN Poly.fst.fst'.fst'.fst'.list_length Poly.fst.snd'.fst')).nat_div
    (Poly.p_twoPowSize Poly.snd)

lemma poly_YL {α : Type} [PEnc α] {x : α → tTr.denote} {u : α → ℚ} {l : α → List (SimD × SimD)}
    {i : α → ℕ} (hx : Poly x) (hu : Poly u) (hl : Poly l) (hi : Poly i) :
    Poly fun a => YL (x a) (u a) (l a) (i a) := by
  have h1 := Poly.p_potL hx.fst'.fst' (pmapL (f := fun p : α × (SimD × SimD) => p.2.1)
    Poly.snd.fst' hl) hi hu
  have h2 := Poly.p_potL hx.fst'.fst' (pmapL (f := fun p : α × (SimD × SimD) => p.2.2)
    Poly.snd.snd' hl) hi hu
  exact (h1.rat_max h2).rat_sub (((pconst appEGammaQ).rat_mul
    (hx.snd'.fst'.list_getD hi (pconst 0))).rat_div (poly_VL.comp hx))

end

end UL.Proof_clm_e_impl
