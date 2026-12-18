import UL.Proof.clm_e_impl.ExtBridge
import UL.Proof.clm_e_impl.CostCalculus
import UL.Proof.clm_e_impl.Law
set_option autoImplicit false

/-! Randomized polynomial-cost kernels. `RP D K` says that some cost-language program realizes the
kernel `K` on the domain `D` with cost and output size polynomial in the input size. The class is
closed under deterministic `Poly` functions, composition, keeping a context, uniform draws,
oracle programs, and folds whose reachable states have polynomially bounded size. -/

namespace UL.Proof_clm_e_impl

open UL.CostModel
open UL.Proof_clm_d_finite_lp.Race4

/-- Polynomially bounded quantity: `f x ≤ C (g x + 1)^k`. -/
abbrev pb (C k s : ℕ) : ℕ := C * (s + 1) ^ k

lemma pb_mono {C C' k k' s s' : ℕ} (hC : C ≤ C') (hk : k ≤ k') (hs : s ≤ s') :
    pb C k s ≤ pb C' k' s' :=
  Nat.mul_le_mul hC ((Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) hk))

/-- Composition of polynomial bounds. -/
lemma pb_comp (C k C' k' : ℕ) : ∃ C'' k'', ∀ s, pb C' k' (pb C k s) ≤ pb C'' k'' s := by
  refine ⟨C' * (C + 1) ^ k', k * k', fun s => ?_⟩
  have h1 : pb C k s + 1 ≤ (C + 1) * (s + 1) ^ k := by
    have : 1 ≤ (s + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    unfold pb; rw [add_mul, one_mul]; omega
  calc C' * (pb C k s + 1) ^ k' ≤ C' * ((C + 1) * (s + 1) ^ k) ^ k' :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = C' * (C + 1) ^ k' * (s + 1) ^ (k * k') := by rw [mul_pow, pow_mul, mul_assoc]

lemma pb_add (C k C' k' s : ℕ) : pb C k s + pb C' k' s ≤ pb (C + C') (k + k') s := by
  have h1 : (s + 1) ^ k ≤ (s + 1) ^ (k + k') := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (s + 1) ^ k' ≤ (s + 1) ^ (k + k') := Nat.pow_le_pow_right (by omega) (by omega)
  unfold pb; rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)

lemma le_pb (s : ℕ) : s ≤ pb 1 1 s := by unfold pb; rw [pow_one]; omega
lemma const_le_pb (c s : ℕ) : c ≤ pb c 0 s := by unfold pb; simp

/-- The program `p` realizes `K` on `D` within the bound `C (size + 1)^k`. -/
def Realizes {a b : Ty} (p : Prog a b) (D : a.denote → Prop) (K : a.denote → PMF b.denote)
    (C k : ℕ) : Prop :=
  ∀ x, D x → (p.run x).law = K x ∧
    Bnd (p.run x) (pb C k (a.size x)) fun y => b.size y ≤ pb C k (a.size x)

/-- Randomized polynomial-cost kernel on the domain `D`. -/
def RP {a b : Ty} (D : a.denote → Prop) (K : a.denote → PMF b.denote) : Prop :=
  ∃ (p : Prog a b) (C k : ℕ), Realizes p D K C k

variable {a b c s e : Ty}

lemma Realizes.mono {p : Prog a b} {D D' : a.denote → Prop} {K : a.denote → PMF b.denote}
    {C k C' k' : ℕ} (h : Realizes p D K C k) (hD : ∀ x, D' x → D x) (hC : C ≤ C') (hk : k ≤ k') :
    Realizes p D' K C' k' := fun x hx =>
  ⟨(h x (hD x hx)).1, (h x (hD x hx)).2.mono (pb_mono hC hk le_rfl) fun _ hy =>
    hy.trans (pb_mono hC hk le_rfl)⟩

lemma RP.mono {D D' : a.denote → Prop} {K : a.denote → PMF b.denote} (h : RP D K)
    (hD : ∀ x, D' x → D x) : RP D' K := by
  obtain ⟨p, C, k, hp⟩ := h; exact ⟨p, C, k, hp.mono hD le_rfl le_rfl⟩

lemma RP.congr {D : a.denote → Prop} {K K' : a.denote → PMF b.denote} (h : RP D K)
    (hK : ∀ x, D x → K x = K' x) : RP D K' := by
  obtain ⟨p, C, k, hp⟩ := h
  exact ⟨p, C, k, fun x hx => ⟨(hp x hx).1.trans (hK x hx), (hp x hx).2⟩⟩

lemma RP.of_computes {p : Prog a b} {f : a.denote → b.denote} {C k : ℕ}
    (h : p.Computes f fun s => C * (s + 1) ^ k) (D : a.denote → Prop) :
    RP D fun x => PMF.pure (f x) := by
  refine ⟨p, C, k, fun x _ => ⟨?_, (Bnd.of_computes h x).mono le_rfl fun y hy => hy.2⟩⟩
  obtain ⟨c, hrun, -⟩ := h x
  rw [hrun]; unfold CostDist.law; rw [PMF.pure_map]

lemma RP.det [PEnc a.denote] [PEnc b.denote] [Aligned a] [Aligned b] {f : a.denote → b.denote}
    (hf : Poly f) (D : a.denote → Prop) : RP D fun x => PMF.pure (f x) := by
  obtain ⟨p, C, k, hp⟩ := poly_computes f hf; exact RP.of_computes hp D

lemma mem_supp_law {α : Type} {p : CostDist α} {x : α × ℕ} (hx : x ∈ p.support) :
    x.1 ∈ p.law.support := by
  unfold CostDist.law; exact (PMF.mem_support_map_iff _ _ _).2 ⟨x, hx, rfl⟩

lemma Bnd.with_law {α : Type} {p : CostDist α} {B : ℕ} {Q : α → Prop} (h : Bnd p B Q) :
    Bnd p B fun y => Q y ∧ y ∈ p.law.support :=
  fun x hx => ⟨(h x hx).1, (h x hx).2, mem_supp_law hx⟩

/-- Sequential composition. -/
lemma RP.comp {D : a.denote → Prop} {K : a.denote → PMF b.denote} {D' : b.denote → Prop}
    {K' : b.denote → PMF c.denote} (h : RP D K) (h' : RP D' K')
    (hD : ∀ x, D x → ∀ y ∈ (K x).support, D' y) : RP D fun x => (K x).bind K' := by
  obtain ⟨p, C, k, hp⟩ := h
  obtain ⟨q, C', k', hq⟩ := h'
  obtain ⟨C₂, k₂, hcomp⟩ := pb_comp C k C' k'
  refine ⟨p.comp q, C + C₂ + 1, k + k₂, fun x hx => ?_⟩
  obtain ⟨hl, hb⟩ := hp x hx
  have hb' := hb.with_law; rw [hl] at hb'
  have hbound : pb C k (a.size x) + (1 + pb C₂ k₂ (a.size x)) ≤
      pb (C + C₂ + 1) (k + k₂) (a.size x) := by
    have h1 := pb_add C k C₂ k₂ (a.size x)
    have h2 : 1 ≤ (a.size x + 1) ^ (k + k₂) := Nat.one_le_pow _ _ (by omega)
    have h3 : pb (C + C₂ + 1) (k + k₂) (a.size x) =
        pb (C + C₂) (k + k₂) (a.size x) + (a.size x + 1) ^ (k + k₂) := by unfold pb; ring
    omega
  constructor
  · change (CostDist.bind (p.run x) fun y => CostDist.charge 1 (q.run y) _root_.id).law = _
    rw [law_bind, hl]
    refine PMF.ext fun z => ?_
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun y => ?_
    by_cases hy : y ∈ (K x).support
    · rw [law_charge, PMF.map_id, (hq y (hD x hx y hy)).1]
    · rw [(PMF.apply_eq_zero_iff _ _).2 hy, zero_mul, zero_mul]
  · refine Bnd.mono (Bnd.bind hb' fun y hy => Bnd.charge (c := 1) (g := _root_.id)
      (Q := fun z => c.size z ≤ pb C₂ k₂ (a.size x)) ?_) hbound fun z hz => hz.trans (by omega)
    have h1 := (hq y (hD x hx y hy.2)).2
    have h2 : pb C' k' (b.size y) ≤ pb C₂ k₂ (a.size x) :=
      (pb_mono le_rfl le_rfl hy.1).trans (hcomp _)
    exact h1.mono h2 fun z hz => hz.trans h2

/-- Keep the input as context. -/
lemma RP.keep {D : a.denote → Prop} {K : a.denote → PMF b.denote} (h : RP D K) :
    RP (b := .prod a b) D fun x => (K x).map fun y => (x, y) := by
  obtain ⟨p, C, k, hp⟩ := h
  refine ⟨Prog.pair Prog.id p, C + 2, k + 1, fun x hx => ?_⟩
  obtain ⟨hl, hb⟩ := hp x hx
  have hs : pb C k (a.size x) + 2 + a.size x ≤ pb (C + 2) (k + 1) (a.size x) := by
    have h1 : pb C k (a.size x) ≤ pb C (k + 1) (a.size x) := pb_mono le_rfl (by omega) le_rfl
    have h2 : a.size x + 1 ≤ (a.size x + 1) ^ (k + 1) := by
      calc a.size x + 1 = (a.size x + 1) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : pb (C + 2) (k + 1) (a.size x) =
        pb C (k + 1) (a.size x) + 2 * (a.size x + 1) ^ (k + 1) := by unfold pb; ring
    omega
  constructor
  · change (CostDist.bind (CostDist.ret x 1) fun y =>
      CostDist.charge 1 (p.run x) fun z => (y, z)).law = _
    rw [law_bind, law_ret, PMF.pure_bind, law_charge, hl]
  · have h1 : Bnd (CostDist.ret x 1) 1 fun y => y = x := Bnd.ret le_rfl rfl
    refine Bnd.mono (Bnd.bind h1 fun y hy => Bnd.charge (c := 1) (g := fun z => (y, z))
      (Q := fun w : a.denote × b.denote => (Ty.prod a b).size w ≤
        a.size x + pb C k (a.size x)) ?_) (K := 1 + (1 + pb C k (a.size x))) (by omega)
      fun w hw => hw.trans (by omega)
    subst hy
    exact hb.mono le_rfl fun z hz => Nat.add_le_add_left hz _

/-- Precomposition with a deterministic function. -/
lemma RP.pre [PEnc a.denote] [PEnc b.denote] [Aligned a] [Aligned b] {f : a.denote → b.denote}
    (hf : Poly f) {D : b.denote → Prop} {K : b.denote → PMF c.denote} (h : RP D K) :
    RP (fun x => D (f x)) fun x => K (f x) := by
  refine ((RP.det hf fun x => D (f x)).comp h fun x hx y hy => ?_).congr fun x _ => ?_
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy; exact hx
  · rw [PMF.pure_bind]

/-- Postcomposition with a deterministic function. -/
lemma RP.post [PEnc b.denote] [PEnc c.denote] [Aligned b] [Aligned c] {f : b.denote → c.denote}
    (hf : Poly f) {D : a.denote → Prop} {K : a.denote → PMF b.denote} (h : RP D K) :
    RP D fun x => (K x).map f :=
  (h.comp (RP.det hf fun _ => True) fun _ _ _ _ => trivial).congr fun x _ => by
    rw [← PMF.bind_pure_comp]; rfl

/-- Uniform draw. -/
lemma RP.uniform : RP (a := .nat) (b := .nat) (fun _ => True) CostModel.uniformNat := by
  refine ⟨Prog.uniform, 1, 2, fun k _ => ⟨?_, ?_⟩⟩
  · change (PMF.map (fun m : ℕ => (m, (Nat.size k + 1) ^ 2)) (CostModel.uniformNat k)).map Prod.fst = _
    rw [PMF.map_comp]; exact PMF.map_id _
  · intro x hx
    change x ∈ (PMF.map (fun m : ℕ => (m, (Nat.size k + 1) ^ 2)) (CostModel.uniformNat k)).support at hx
    obtain ⟨m, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    have hmk : m ≤ k := by
      unfold CostModel.uniformNat at hm
      split_ifs at hm with h
      · obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hm; exact i.isLt.le
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hm; omega
    have h1 : (Nat.size k + 1) ^ 2 ≤ pb 1 2 (Ty.nat.size k) := by
      unfold pb; rw [one_mul]; exact Nat.pow_le_pow_left (by simp [Ty.size]) 2
    have h2 := Nat.size_le_size hmk
    refine ⟨h1, le_trans ?_ h1⟩
    change Nat.size m + 1 ≤ _
    nlinarith

/-! ### Folds -/

/-- Fold of a random step. -/
noncomputable def foldK {S X : Type} (K : S → X → PMF S) : S → List X → PMF S
  | st, [] => PMF.pure st
  | st, x :: xs => (K st x).bind fun st' => foldK K st' xs

/-- Fold of a kernel over a list, with a constant context. `Inv` is an invariant relative to the
initial data `x₀` and the remaining list; it must guarantee the domain of the step and a
polynomial size bound on the state. -/
theorem RP.fold {DK : ((c.denote × s.denote) × e.denote) → Prop}
    {K : ((c.denote × s.denote) × e.denote) → PMF s.denote}
    (h : RP (a := .prod (.prod c s) e) (b := s) DK K)
    (D : ((c.denote × s.denote) × List e.denote) → Prop)
    (Inv : ((c.denote × s.denote) × List e.denote) → List e.denote → s.denote → Prop)
    (hinit : ∀ x, D x → Inv x x.2 x.1.2)
    (hstep : ∀ x, D x → ∀ y ys st, Inv x (y :: ys) st → DK ((x.1.1, st), y) ∧
      ∀ st' ∈ (K ((x.1.1, st), y)).support, Inv x ys st')
    (hsize : ∃ C k : ℕ, ∀ x, D x → ∀ ys st, Inv x ys st →
      s.size st ≤ pb C k ((Ty.prod (.prod c s) (.list e)).size x)) :
    RP (a := .prod (.prod c s) (.list e)) (b := s) D
      fun x => foldK (fun st y => K ((x.1.1, st), y)) x.1.2 x.2 := by
  classical
  obtain ⟨p, Cp, kp, hp⟩ := h
  obtain ⟨Cs, ks, hs⟩ := hsize
  -- body keeping the context: `((c, s), e) ↦ (c, s')`
  let body : Prog (.prod (.prod c s) e) (.prod c s) := Prog.pair (Prog.comp Prog.fst Prog.fst) p
  let prog : Prog (.prod (.prod c s) (.list e)) s := Prog.comp (Prog.foldl body) Prog.snd
  let N : ((c.denote × s.denote) × List e.denote) → ℕ := (Ty.prod (.prod c s) (.list e)).size
  -- uniform bound for one body call
  obtain ⟨C₁, k₁, h₁⟩ := pb_comp (Cs + 2) (ks + 1) Cp kp
  refine ⟨prog, 2 * (C₁ + 8) + Cs, k₁ + 1 + ks, fun x hx => ?_⟩
  have hlist : ∀ y ∈ x.2, e.size y ≤ N x := by
    intro y hy
    have h1 := List.single_le_sum (fun _ _ => Nat.zero_le _) (e.size y)
      (List.mem_map_of_mem (f := e.size) hy)
    simp only [N, Ty.size]; omega
  have hlen : x.2.length ≤ N x := by simp only [N, Ty.size]; omega
  have hc : c.size x.1.1 ≤ N x := by simp only [N, Ty.size]; omega
  have hbodysz : ∀ st y, s.size st ≤ pb Cs ks (N x) → e.size y ≤ N x →
      (Ty.prod (.prod c s) e).size ((x.1.1, st), y) ≤ pb (Cs + 2) (ks + 1) (N x) := by
    intro st y h1 h2
    have h3 : pb Cs ks (N x) ≤ pb Cs (ks + 1) (N x) := pb_mono le_rfl (by omega) le_rfl
    have h4 : N x + 1 ≤ (N x + 1) ^ (ks + 1) := by
      calc N x + 1 = (N x + 1) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : pb (Cs + 2) (ks + 1) (N x) = pb Cs (ks + 1) (N x) + 2 * (N x + 1) ^ (ks + 1) := by
      unfold pb; ring
    simp only [Ty.size]; omega
  -- generalize over the remaining list
  let B := pb C₁ k₁ (N x) + 5
  have main : ∀ (ys : List e.denote) (st : s.denote), (∀ y ∈ ys, y ∈ x.2) → Inv x ys st →
      (runFoldl (fun z => body.run z) (x.1.1, st) ys).law =
        (foldK (fun st y => K ((x.1.1, st), y)) st ys).map (fun st' => (x.1.1, st')) ∧
      Bnd (runFoldl (fun z => body.run z) (x.1.1, st) ys) (ys.length * (B + 1) + 1)
        fun z => z.1 = x.1.1 ∧ Inv x [] z.2 := by
    intro ys
    induction ys with
    | nil =>
      intro st _ hst
      exact ⟨by rw [runFoldl, law_ret, foldK, PMF.pure_map], Bnd.ret (by simp) ⟨rfl, hst⟩⟩
    | cons y ys ih =>
      intro st hmem hst
      obtain ⟨hdk, hnext⟩ := hstep x hx y ys st hst
      obtain ⟨hl, hb⟩ := hp ((x.1.1, st), y) hdk
      have hbl := hb.with_law; rw [hl] at hbl
      have hcost : pb Cp kp ((Ty.prod (.prod c s) e).size ((x.1.1, st), y)) ≤ pb C₁ k₁ (N x) :=
        (pb_mono le_rfl le_rfl (hbodysz st y (hs x hx _ st hst) (hlist y (hmem y (by simp))))).trans
          (h₁ _)
      have hlawbody : (body.run ((x.1.1, st), y)).law =
          (K ((x.1.1, st), y)).map fun st' => (x.1.1, st') := by
        change (CostDist.bind (CostDist.bind (CostDist.ret (x.1.1, st) 1) fun z =>
          CostDist.charge 1 (CostDist.ret z.1 1) _root_.id) fun w =>
            CostDist.charge 1 (p.run ((x.1.1, st), y)) fun z => (w, z)).law = _
        rw [law_bind, law_bind, law_ret, PMF.pure_bind, law_charge, law_ret, PMF.map_id,
          PMF.pure_bind, law_charge, hl]
      have hbbody : Bnd (body.run ((x.1.1, st), y)) B fun z => z.1 = x.1.1 ∧ Inv x ys z.2 := by
        have e1 : Bnd (CostDist.bind (CostDist.ret (x.1.1, st) 1) fun z =>
            CostDist.charge 1 (CostDist.ret z.1 1) _root_.id) (1 + (1 + 1)) fun w => w = x.1.1 := by
          refine Bnd.bind (Q := fun z => z = (x.1.1, st)) (Bnd.ret le_rfl rfl) fun z hz => ?_
          subst hz; exact Bnd.charge (Bnd.ret le_rfl rfl)
        refine Bnd.mono (Bnd.bind e1 fun w hw => Bnd.charge (c := 1) (g := fun z => (w, z))
          (Q := fun z : c.denote × s.denote => z.1 = x.1.1 ∧ Inv x ys z.2)
          (hbl.mono hcost fun st' hst' => ⟨hw, hnext st' hst'.2⟩)) (by omega) fun _ h => h
      constructor
      · rw [runFoldl, law_bind, hlawbody, foldK, PMF.bind_map, PMF.map_bind]
        refine PMF.ext fun z => ?_
        rw [PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun st' => ?_
        by_cases hst' : st' ∈ (K ((x.1.1, st), y)).support
        · congr 1
          have := (ih st' (fun y hy => hmem y (by simp [hy])) (hnext st' hst')).1
          simp only [Function.comp, law_charge, PMF.map_id, this]
        · rw [(PMF.apply_eq_zero_iff _ _).2 hst', zero_mul, zero_mul]
      · rw [runFoldl]
        refine Bnd.mono (Bnd.bind (L := 1 + (ys.length * (B + 1) + 1)) hbbody fun z hz =>
          Bnd.charge (c := 1) (g := _root_.id)
          (Q := fun z : c.denote × s.denote => z.1 = x.1.1 ∧ Inv x [] z.2) ?_)
          (by simp only [List.length_cons, add_mul, one_mul]; omega) fun _ h => h
        have := (ih z.2 (fun y hy => hmem y (by simp [hy])) hz.2).2
        rw [← hz.1] at this ⊢
        exact this
  obtain ⟨hl, hb⟩ := main x.2 x.1.2 (fun _ h => h) (hinit x hx)
  have hfin : x.2.length * (B + 1) + 1 + (1 + 1) + pb Cs ks (N x) ≤
      pb (2 * (C₁ + 8) + Cs) (k₁ + 1 + ks) (N x) := by
    set M := N x + 1 with hM
    have hB : B + 1 ≤ (C₁ + 6) * M ^ k₁ := by
      have : 1 ≤ M ^ k₁ := Nat.one_le_pow _ _ (by omega)
      simp only [B, pb]; rw [← hM, add_mul]; omega
    have a1 : x.2.length * (B + 1) ≤ M * ((C₁ + 6) * M ^ k₁) := Nat.mul_le_mul (by omega) hB
    have a2 : M * ((C₁ + 6) * M ^ k₁) = (C₁ + 6) * M ^ (k₁ + 1) := by ring
    have a3 : M ^ (k₁ + 1) ≤ M ^ (k₁ + 1 + ks) := Nat.pow_le_pow_right (by omega) (by omega)
    have a4 : M ^ ks ≤ M ^ (k₁ + 1 + ks) := Nat.pow_le_pow_right (by omega) (by omega)
    have a5 : 1 ≤ M ^ (k₁ + 1 + ks) := Nat.one_le_pow _ _ (by omega)
    have a6 : pb (2 * (C₁ + 8) + Cs) (k₁ + 1 + ks) (N x) =
        (C₁ + 6) * M ^ (k₁ + 1 + ks) + (C₁ + 10) * M ^ (k₁ + 1 + ks) + Cs * M ^ (k₁ + 1 + ks) := by
      unfold pb; rw [← hM]; ring
    have a7 : pb Cs ks (N x) ≤ Cs * M ^ (k₁ + 1 + ks) := Nat.mul_le_mul_left _ a4
    have a8 : (C₁ + 6) * M ^ (k₁ + 1) ≤ (C₁ + 6) * M ^ (k₁ + 1 + ks) := Nat.mul_le_mul_left _ a3
    have a9 : 10 * 1 ≤ (C₁ + 10) * M ^ (k₁ + 1 + ks) := Nat.mul_le_mul (by omega) a5
    omega
  constructor
  · change (CostDist.bind (runFoldl (fun z => body.run z) x.1 x.2) fun y =>
      CostDist.charge 1 (CostDist.ret y.2 1) _root_.id).law = _
    have hl' : (runFoldl (fun z => body.run z) x.1 x.2).law = _ := hl
    rw [law_bind, hl', PMF.bind_map]
    simp only [Function.comp_def, law_charge, law_ret, PMF.map_id]
    exact PMF.bind_pure _
  · change Bnd (CostDist.bind (runFoldl (fun z => body.run z) x.1 x.2) fun y =>
      CostDist.charge 1 (CostDist.ret y.2 1) _root_.id)
      (pb (2 * (C₁ + 8) + Cs) (k₁ + 1 + ks) (N x))
      fun y => s.size y ≤ pb (2 * (C₁ + 8) + Cs) (k₁ + 1 + ks) (N x)
    have hb' : Bnd (runFoldl (fun z => body.run z) x.1 x.2) (x.2.length * (B + 1) + 1)
        fun z => z.1 = x.1.1 ∧ Inv x [] z.2 := hb
    refine Bnd.mono (Bnd.bind hb' fun z hz => Bnd.charge (c := 1) (g := _root_.id)
      (Q := fun y => s.size y ≤ pb Cs ks (N x)) (Bnd.ret (K := 1) le_rfl (hs x hx _ _ hz.2)))
      (by omega) fun y hy => hy.trans (by omega)

end UL.Proof_clm_e_impl
