import UL.Proof.clm_e_impl.StepKernel
import UL.Proof.clm_e_impl.OrderLaw
set_option autoImplicit false

/-! The data-level selection step and the order sampler have the laws of `simStep` and `simInit` on
encoded states. -/

namespace UL.Proof_clm_e_impl

open UL.ClmETrajectory

variable (selFn : SelFn) (ctrlFn : CtrlFn) {n : ℕ}

/-- Weights of an arrival, dummy first. -/
def wsL (a : RatArrival n) : List ℚ := (verts n).map (ratVertexWeight a)

/-- A choice as data: `[]` for the dummy action. -/
def yL : Choice n → List ℚ
  | none => []
  | some y => ClmDAppE.vecToList y

/-- Selection vector of a choice as data. -/
noncomputable def dL (c : Choice n) : List ℚ := (verts n).map (ratAct selFn ctrlFn c).d

/-- A choice the planner can make: the dummy, or a vector of the simplex. -/
def ValidChoice : Choice n → Prop
  | none => True
  | some y => (∀ v, 0 ≤ y v) ∧ ∑ v, y v = 1

/-- Encoded arrival with its choice. -/
noncomputable def encA (p : RatArrival n × Choice n) : tArr.denote :=
  (wsL p.1, (yL p.2, dL selFn ctrlFn p.2))

lemma restO_eq (π : PermanentOrder (OfflineWithPhantom n)) :
    restO n (encO π) = ClmDAppE.orderToList (restrictOrder π) := by
  classical
  have htake : (encO π).take (n + 1) =
      (verts n).map fun v => ((π.rank (.base v)).val, (π.keyClass (.base v)).val) := by
    unfold encO vertsP
    rw [List.map_append, List.take_append_of_le_length (by simp [verts_length]),
      List.take_of_length_le (by simp [verts_length]), List.map_map]
    rfl
  unfold restO
  rw [htake, List.map_map]
  change _ = (verts n).map _
  refine List.map_congr_left fun v _ => ?_
  refine Prod.ext ?_ rfl
  simp only [Function.comp]
  change _ = (Finset.univ.filter fun u : Option (Fin n) =>
    π.rank (.base u) < π.rank (.base v)).card
  rw [List.filter_map, List.length_map]
  have h1 : ((verts n).filter ((fun y : ℕ × ℕ => decide (y.1 < (π.rank (.base v)).val)) ∘
      fun v => ((π.rank (.base v)).val, (π.keyClass (.base v)).val))).toFinset =
      Finset.univ.filter fun u : Option (Fin n) => π.rank (.base u) < π.rank (.base v) := by
    ext u
    simp only [List.mem_toFinset, List.mem_filter, mem_verts, true_and, Function.comp,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
    exact Iff.rfl
  rw [← h1, List.toFinset_card_of_nodup ((verts_nodup n).filter _)]

lemma ofFn_21 (f : Fin 21 → ℚ) (g : ℕ → ℚ) (h : ∀ k : Fin 21, f k = g k.val) :
    List.ofFn f = (List.range 21).map g := by
  refine List.ext_getElem (by rw [List.length_ofFn, List.length_map, List.length_range])
    fun k h1 h2 => ?_
  rw [List.getElem_ofFn, List.getElem_map, List.getElem_range, h]

lemma dummyZ_eq (v : Option (Fin n)) (π : PermanentOrder (Option (Fin n))) :
    dummyZ (vix v) = List.ofFn ((dummyRat n).Z v π) := by
  unfold dummyZ
  cases v with
  | none =>
    rw [if_pos (show vix (none : Option (Fin n)) = 0 from rfl)]
    exact (ofFn_21 _ (fun k : ℕ => (k : ℚ) / 20) fun k => by simp [dummyRat]).symm
  | some i =>
    rw [if_neg (by simp [vix, ClmDAppE.vertexIndex])]
    exact (ofFn_21 _ (fun _ : ℕ => 0) fun k => by simp [dummyRat]).symm

lemma ratOracle_Z (hspec : ClmDAppE.OracleSpec selFn ctrlFn) {y : Option (Fin n) → ℚ}
    (hy : ValidChoice (some y)) :
    (ratOracle selFn ctrlFn y).Z = (fun v π => ClmDMain.ctrlOfList
        (ctrlFn ((n, ClmDAppE.vecToList y), (ClmDAppE.vertexIndex v, ClmDAppE.orderToList π)))) ∧
      (ratOracle selFn ctrlFn y).d = ClmDAppE.listToVec n (selFn (n, ClmDAppE.vecToList y)) := by
  unfold ratOracle
  rw [dif_pos (hspec n y hy.1 hy.2)]
  exact ⟨rfl, rfl⟩

lemma zsOf_eq (hspec : ClmDAppE.OracleSpec selFn ctrlFn) (s : SimState n) (a : RatArrival n)
    {c : Choice n} (hc : ValidChoice c) :
    zsOf ctrlFn ((n, encS s), encA selFn ctrlFn (a, c)) =
      (verts n).map fun v => List.ofFn ((ratAct selFn ctrlFn c).Z v (restrictOrder s.order)) := by
  unfold zsOf
  have hlen : (encS s).2.length = n + 1 := by simp [encS, verts_length]
  change (List.range (encS s).2.length).map _ = _
  rw [hlen, range_verts, List.map_map]
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp, zOf, encA]
  cases c with
  | none =>
    simp only [yL, List.isEmpty_nil, if_true]
    exact dummyZ_eq v _
  | some y =>
    have hne : (yL (some y)).isEmpty = false := rfl
    rw [hne, if_neg (by simp)]
    simp only [ratAct, (ratOracle_Z selFn ctrlFn hspec hc).1]
    unfold pad21 ctrlArg
    have hr : restO n (encS s).1 = ClmDAppE.orderToList (restrictOrder s.order) := restO_eq s.order
    simp only [yL, hr]
    exact (ofFn_21 _ _ fun k => rfl).symm

/-- Law of the data-level step on encoded states. -/
theorem stepD_law (hspec : ClmDAppE.OracleSpec selFn ctrlFn)
    {h : List (RatArrival n × RatAction n)} {s : SimState n} (hs : s ∈ (simRun n h).support)
    (a : RatArrival n) {c : Choice n} (hc : ValidChoice c) :
    stepD ctrlFn ((n, encS s), encA selFn ctrlFn (a, c)) =
      (simSampleWinner s (ratAct selFn ctrlFn c)).map fun J =>
        (encW J, encS (simUpdateState s a (ratAct selFn ctrlFn c) J)) := by
  have hrows : rowsD ctrlFn ((n, encS s), encA selFn ctrlFn (a, c)) =
      (verts n).map (rowOf s (ratVertexWeight a) (ratAct selFn ctrlFn c)) := by
    unfold rowsD
    rw [zsOf_eq selFn ctrlFn hspec s a hc]
    exact mkRows_eq s (ratVertexWeight a) (ratAct selFn ctrlFn c)
  unfold stepD
  rw [hrows, scan_law hs, PMF.map_comp]
  congr 1; funext J
  simp only [Function.comp]
  have hup : updAll ((verts n).map (rowOf s (ratVertexWeight a) (ratAct selFn ctrlFn c))) (encW J) =
      (verts n).map fun v =>
        encV ((simUpdateState s a (ratAct selFn ctrlFn c) J).vertex v) := by
    unfold updAll
    rw [List.map_map]
    exact List.map_congr_left fun v _ => updL_eq (goodState_of_supp hs) a _ J v
  exact congrArg (fun l => (encW J, ((encS s).1, l))) hup

/-! ### Initial state -/

lemma foldK_append {S X : Type} (K : S → X → PMF S) : ∀ (l : List X) (st : S) (x : X),
    foldK K st (l ++ [x]) = (foldK K st l).bind fun st' => K st' x
  | [], st, x => by simp [foldK]
  | y :: l, st, x => by
      simp only [List.cons_append, foldK, PMF.bind_bind]
      congr 1; funext st'; exact foldK_append K l st' x

lemma ordPMF_fold : ∀ N, ordPMF N = foldK ordK [] (List.replicate N ())
  | 0 => rfl
  | N + 1 => by rw [List.replicate_succ', foldK_append, ← ordPMF_fold N]; rfl

/-- Initial data of a simulation with `n + 1` vertices. -/
def initOf (S : List (ℕ × ℕ)) (k : ℕ) : SimD := (convO S, (List.range k).map fun _ => (0, []))

theorem initOf_law (n : ℕ) :
    (ordPMF (n + 2)).map (fun S => initOf S (n + 1)) = (simInit n).map encS := by
  have h := congrArg (PMF.map fun o : OrdD => ((o, (List.range (n + 1)).map fun _ => (0, [])) : SimD))
    (order_law n)
  rw [PMF.map_comp, PMF.map_comp] at h
  unfold simInit
  rw [PMF.map_comp]
  refine h.trans ?_
  congr 1; funext π
  refine Prod.ext rfl ?_
  simp only [Function.comp, encS, simInitOfOrder]
  rw [range_verts, List.map_map]; rfl

end UL.Proof_clm_e_impl
