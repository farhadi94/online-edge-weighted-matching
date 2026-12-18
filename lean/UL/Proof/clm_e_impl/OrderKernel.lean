import UL.Proof.clm_e_impl.SimSize
set_option autoImplicit false

/-! Polynomial-cost kernels for the initial order, a whole simulated trajectory, a replay pair, and
lists of independent samples. -/

namespace UL.Proof_clm_e_impl

open UL.CostModel
open UL.Proof_clm_d_finite_lp.Race4

/-- `k` in unary. -/
abbrev units (k : ℕ) : List Unit := List.replicate k ()

abbrev tU : Ty := .list .unit
abbrev tPairs : Ty := .list (.prod .nat .nat)

lemma size_units (k : ℕ) : tU.size (units k) = 2 * k + 1 := by
  simp only [Ty.size, List.map_replicate, List.sum_replicate, List.length_replicate, smul_eq_mul,
    mul_one]
  omega

lemma len_tU (u : List Unit) : u.length + 1 ≤ tU.size u := length_le_size .unit u

lemma eq_units (l : List Unit) : l = units l.length :=
  List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩

/-! ### Independent samples -/

lemma iidList_fold {α : Type} (p : PMF α) : ∀ r,
    iidList p r = foldK (fun (l : List α) (_ : Unit) => p.map fun x => l ++ [x]) [] (units r)
  | 0 => rfl
  | r + 1 => by
      rw [units, List.replicate_succ', foldK_append, ← iidList_fold p r]; rfl

/-- Lists of independent samples of a kernel, the number of samples being given in unary. -/
theorem RP.iid {a b : Ty} [PEnc a.denote] [PEnc b.denote] [Aligned a] [Aligned b]
    {D : a.denote → Prop} {K : a.denote → PMF b.denote} (h : RP D K) :
    RP (a := .prod tU a) (b := .list b) (fun x => D x.2) fun x => iidList (K x.2) x.1.length := by
  obtain ⟨p, C, k, hp⟩ := h
  have hK : RP D K := ⟨p, C, k, hp⟩
  let tE : Ty := .prod (.prod (.prod tU a) (.list b)) .unit
  have hbody : RP (a := tE) (b := .list b) (fun q => D q.1.1.2)
      fun q => (K q.1.1.2).map fun y => q.1.2 ++ [y] :=
    RP.mapC (a := tE) (b := b) (c := .list b)
      (hK.pre (a := tE) (b := a) Poly.fst.fst'.snd') (f := fun q => q.1.1.2 ++ [q.2])
      (Poly.fst.fst'.snd'.append' Poly.snd.singleton)
  refine (RP.foldC (a := .prod tU a) (s := .list b) (e := .unit) hbody (s₀ := fun _ => [])
    (l := fun x => x.1) (pconst []) Poly.fst (fun x => D x.2)
    (fun x ys st => st.length + ys.length = x.1.length ∧
      ∀ y ∈ st, b.size y ≤ pb C k (a.size x.2)) (fun x _ => ⟨by simp, by simp⟩)
    (fun x hx y ys st hst => ⟨hx, fun st' hst' => ?_⟩) ⟨C + 2, k + 1, fun x _ ys st hst => ?_⟩).congr
      fun x _ => ?_
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hst'
    refine ⟨by have := hst.1; simp only [List.length_append, List.length_cons, List.length_nil] at *; omega, ?_⟩
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact hst.2 w hw
    · rw [List.mem_singleton.1 hw]
      obtain ⟨hl, hb⟩ := hp x.2 hx
      rw [← hl] at hz
      obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
      exact (hb o ho).2
  · refine (size_list_le b st _ hst.2).trans ?_
    have hs1 : x.1.length ≤ (Ty.prod tU a).size x := by
      have h0 : x.1.length + 1 ≤ tU.size x.1 := len_tU x.1
      exact (Nat.le_succ _).trans (h0.trans (Nat.le_add_right _ _))
    have hs2 : a.size x.2 ≤ (Ty.prod tU a).size x := Nat.le_add_left _ _
    set N := (Ty.prod tU a).size x
    have h1 : pb C k (a.size x.2) ≤ C * (N + 1) ^ k := pb_mono le_rfl le_rfl hs2
    have h2 : 1 ≤ (N + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    have h3 : st.length * (pb C k (a.size x.2) + 1) ≤ (N + 1) * ((C + 1) * (N + 1) ^ k) := by
      refine Nat.mul_le_mul (by have := hst.1; omega) ?_
      rw [add_mul]; omega
    have h4 : pb (C + 2) (k + 1) N = (N + 1) * ((C + 1) * (N + 1) ^ k) + (N + 1) * (N + 1) ^ k := by
      unfold pb; ring
    have h5 : 1 ≤ (N + 1) * (N + 1) ^ k := Nat.mul_pos (by omega) h2
    omega
  · rw [iidList_fold]
    exact congrArg (foldK _ []) (eq_units x.1)

/-! ### Initial order -/

lemma poly_cnt {α : Type} [PEnc α] {c : α → ℕ} {S : α → List (ℕ × ℕ)} (hc : Poly c) (hS : Poly S) :
    Poly fun x => cnt (c x) (S x) :=
  (Poly.filter (p := fun p : α × (ℕ × ℕ) => decide (p.2.1 = c p.1))
    (Poly.snd.fst'.nat_eq (hc.comp Poly.fst)) hS).list_length

lemma poly_clsOf {α : Type} [PEnc α] {x : α → ℕ} (hx : Poly x) : Poly fun a => clsOf (x a) :=
  Poly.ite_prop (hx.nat_lt (pconst 9)) (pconst 0) (Poly.ite_prop (hx.nat_lt (pconst 24)) (pconst 1)
    (Poly.ite_prop (hx.nat_lt (pconst 50)) (pconst 2) (pconst 3)))

lemma rp_ordK : RP (a := .prod (.prod tU tPairs) .unit) (b := tPairs) (fun _ => True)
    fun q => ordK q.1.2 q.2 := by
  let tE : Ty := .prod (.prod tU tPairs) .unit
  have h1 : RP (a := tE) (b := .nat) (fun _ => True)
      fun q => (CostModel.uniformNat 100).map fun r => r :=
    RP.unif (a := tE) (c := .nat) (N := fun _ => 100) (f := fun q => q.2) (pconst 100) Poly.snd _
  have hbump : Poly fun q : (tE.denote × ℕ) × ℕ =>
      q.1.1.1.2.map (bump (clsOf q.1.2) q.2) ++ [(clsOf q.1.2, q.2)] := by
    refine (pmapL (f := fun p : ((tE.denote × ℕ) × ℕ) × (ℕ × ℕ) =>
      bump (clsOf p.1.1.2) p.1.2 p.2) ?_ Poly.fst.fst'.fst'.snd').append'
      ((poly_clsOf Poly.fst.snd').prod_mk Poly.snd).singleton
    refine Poly.ite_prop ((((Poly.snd.fst').nat_eq (poly_clsOf Poly.fst.fst'.snd')).bool_and
      (Poly.fst.snd'.nat_le Poly.snd.snd')).congr fun p => ?_)
      (Poly.snd.fst'.prod_mk (Poly.snd.snd'.nat_add (pconst 1))) Poly.snd
    simp
  have h2 : RP (a := .prod tE .nat) (b := tPairs) (fun _ => True) fun q =>
      (CostModel.uniformNat (cnt (clsOf q.2) q.1.1.2 + 1)).map fun i =>
        q.1.1.2.map (bump (clsOf q.2) i) ++ [(clsOf q.2, i)] :=
    RP.unif (a := .prod tE .nat) (c := tPairs)
      (N := fun q => cnt (clsOf q.2) q.1.1.2 + 1)
      (f := fun q => q.1.1.1.2.map (bump (clsOf q.1.2) q.2) ++ [(clsOf q.1.2, q.2)])
      ((poly_cnt (poly_clsOf Poly.snd) Poly.fst.fst'.snd').nat_add (pconst 1)) hbump _
  refine (RP.bindC (a := tE) (b := .nat) (c := tPairs) h1 h2 fun _ _ _ _ => trivial).congr
    fun q _ => ?_
  unfold ordK; rw [PMF.bind_map]; rfl

/-- Entries of a partial order list are small. -/
def OrdSmall (st : List (ℕ × ℕ)) : Prop := ∀ x ∈ st, x.1 < 4 ∧ x.2 < st.length

lemma ordK_small {st st' : List (ℕ × ℕ)} (hb : OrdSmall st) (h : st' ∈ (ordK st ()).support) :
    st'.length = st.length + 1 ∧ OrdSmall st' := by
  simp only [ordK, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨x, -, i, hi, rfl⟩ := h
  have hcnt : cnt (clsOf x) st ≤ st.length := List.length_filter_le _ _
  have hi' : i ≤ cnt (clsOf x) st := by
    by_contra hn
    have := uniformNat_apply (N := cnt (clsOf x) st + 1) (by omega) i
    rw [if_neg (by omega)] at this
    exact (PMF.mem_support_iff _ _).1 hi this
  have hlen : (st.map (bump (clsOf x) i) ++ [(clsOf x, i)]).length = st.length + 1 := by simp
  refine ⟨hlen, fun z hz => ?_⟩
  rw [hlen]
  rcases List.mem_append.1 hz with hz | hz
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    obtain ⟨h1, h2⟩ := hb w hw
    unfold bump; split_ifs
    · exact ⟨h1, Nat.succ_lt_succ h2⟩
    · exact ⟨h1, Nat.lt_succ_of_lt h2⟩
  · rw [List.mem_singleton.1 hz]
    refine ⟨?_, Nat.lt_succ_of_le (hi'.trans hcnt)⟩
    unfold clsOf; split_ifs <;> simp

lemma ord_size {st : List (ℕ × ℕ)} (hb : OrdSmall st) {u : List Unit}
    (hl : st.length ≤ u.length + 2) : tPairs.size st ≤ pb 40 2 (tU.size u) := by
  have h1 : tPairs.size st ≤ st.length * (u.length + 10 + 1) + 1 :=
    size_list_le (.prod .nat .nat) st (u.length + 10) fun x hx => by
      obtain ⟨a1, a2⟩ := hb x hx
      have h3 : Nat.size x.1 ≤ x.1 := Nat.size_le.2 Nat.lt_two_pow_self
      have h4 : Nat.size x.2 ≤ x.2 := Nat.size_le.2 Nat.lt_two_pow_self
      have h5 : (Nat.size x.1 + 1) + (Nat.size x.2 + 1) ≤ u.length + 10 := by
        have := a2.trans_le hl; omega
      exact h5
  have h5 : st.length * (u.length + 10 + 1) ≤ (u.length + 2) * (u.length + 11) :=
    Nat.mul_le_mul hl le_rfl
  have h6 := len_tU u
  have h7 : (u.length + 2) ^ 2 ≤ (tU.size u + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  refine h1.trans ?_
  unfold pb; nlinarith

lemma poly_convO {α : Type} [PEnc α] {S : α → List (ℕ × ℕ)} (hS : Poly S) :
    Poly fun a => convO (S a) := by
  have hp : Poly fun r : (α × (ℕ × ℕ)) × (ℕ × ℕ) =>
      decide (r.2.1 < r.1.2.1 ∨ (r.2.1 = r.1.2.1 ∧ r.2.2 < r.1.2.2)) :=
    ((Poly.snd.fst'.nat_lt Poly.fst.snd'.fst').bool_or
      ((Poly.snd.fst'.nat_eq Poly.fst.snd'.fst').bool_and
        (Poly.snd.snd'.nat_lt Poly.fst.snd'.snd'))).congr fun r => by simp
  have hf : Poly fun p : α × (ℕ × ℕ) =>
      (((S p.1).filter fun y => decide (y.1 < p.2.1 ∨ (y.1 = p.2.1 ∧ y.2 < p.2.2))).length,
        p.2.1) :=
    (Poly.filter hp (hS.comp Poly.fst)).list_length.prod_mk Poly.snd.fst'
  exact pmapL hf hS

lemma poly_initOf {α : Type} [PEnc α] {S : α → List (ℕ × ℕ)} {u : α → List Unit} (hS : Poly S)
    (hu : Poly u) : Poly fun a => initOf (S a) ((u a).length + 1) :=
  (poly_convO hS).prod_mk (pmapL (f := fun _ : α × ℕ => ((0, []) : VertD)) (pconst _)
    (Poly.range_add_const hu 1))

/-- Initial simulation data from `n` in unary. -/
noncomputable def initD (u : List Unit) : PMF SimD :=
  (ordPMF (u.length + 2)).map fun S => initOf S (u.length + 1)

theorem rp_initD : RP (a := tU) (b := tSim) (fun _ => True) initD := by
  have hunits : Poly fun u : List Unit => () :: () :: u :=
    (pconst ()).cons' ((pconst ()).cons' Poly.id)
  have hfold := RP.foldC (a := tU) (s := tPairs) (e := .unit) rp_ordK
    (s₀ := fun _ => []) (l := fun u => () :: () :: u) (pconst []) hunits (fun _ => True)
    (fun u ys st => List.length (α := ℕ × ℕ) st + List.length (α := Unit) ys =
      List.length (α := Unit) u + 2 ∧ OrdSmall st)
    (fun u _ => ⟨by simp, fun x hx => by simp at hx⟩)
    (fun u _ y ys st hst => ⟨trivial, fun st' hst' => by
      obtain ⟨hl, hb⟩ := hst
      obtain ⟨e1, e2⟩ := ordK_small hb hst'
      refine ⟨?_, e2⟩
      rw [e1, ← hl, List.length_cons]; ring⟩)
    ⟨40, 2, fun u _ ys st hst => ord_size hst.2 (by rw [← hst.1]; exact Nat.le_add_right _ _)⟩
  have hconv : Poly fun q : List Unit × List (ℕ × ℕ) => initOf q.2 (q.1.length + 1) :=
    poly_initOf Poly.snd Poly.fst
  refine (RP.mapC (a := tU) (b := tPairs) (c := tSim) hfold hconv).congr fun u _ => ?_
  unfold initD
  rw [ordPMF_fold]
  have hu : (() :: () :: u : List Unit) = List.replicate (List.length (α := Unit) u + 2) () :=
    congrArg (fun l => () :: () :: l) (eq_units u)
  exact congrArg (fun l => (foldK ordK [] l).map fun S =>
    initOf S (List.length (α := Unit) u + 1)) hu

end UL.Proof_clm_e_impl
