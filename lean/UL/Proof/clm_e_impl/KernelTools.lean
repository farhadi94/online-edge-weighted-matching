import UL.Proof.clm_e_impl.KernelCalculus
set_option autoImplicit false

/-! Derived combinators of the kernel calculus: binding with context, uniform draws, folds with the
whole input as context. -/

namespace UL.Proof_clm_e_impl

open UL.CostModel
open UL.Proof_clm_d_finite_lp.Race4

/-- Unambiguous names for two combinators that clash with Mathlib's `Poly`. -/
lemma pconst {α β : Type} [PEnc α] [PEnc β] (x : β) :
    Proof_clm_d_finite_lp.Race4.Poly (fun _ : α => x) :=
  Proof_clm_d_finite_lp.Race4.Poly.const x

lemma pmapL {α β γ : Type} [PEnc α] [PEnc β] [PEnc γ] {f : α × β → γ}
    (hf : Proof_clm_d_finite_lp.Race4.Poly f) {xs : α → List β}
    (hxs : Proof_clm_d_finite_lp.Race4.Poly xs) :
    Proof_clm_d_finite_lp.Race4.Poly fun a => (xs a).map fun b => f (a, b) :=
  Proof_clm_d_finite_lp.Race4.Poly.map hf hxs

variable {a b c s e : Ty}

/-- Bind a second kernel that also sees the input. -/
lemma RP.bindC {D : a.denote → Prop} {K : a.denote → PMF b.denote}
    {D' : a.denote × b.denote → Prop} {K' : a.denote × b.denote → PMF c.denote} (h : RP D K)
    (h' : RP (a := .prod a b) D' K') (hD : ∀ x, D x → ∀ y ∈ (K x).support, D' (x, y)) :
    RP D fun x => (K x).bind fun y => K' (x, y) := by
  refine (h.keep.comp h' fun x hx z hz => ?_).congr fun x _ => ?_
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz; exact hD x hx y hy
  · rw [PMF.bind_map]; rfl

variable [PEnc a.denote] [PEnc b.denote] [PEnc c.denote] [PEnc s.denote] [PEnc e.denote]
variable [Aligned a] [Aligned b] [Aligned c] [Aligned s] [Aligned e]

/-- Deterministic postprocessing that also sees the input. -/
lemma RP.mapC {D : a.denote → Prop} {K : a.denote → PMF b.denote} (h : RP D K)
    {f : a.denote × b.denote → c.denote} (hf : Poly f) :
    RP D fun x => (K x).map fun y => f (x, y) :=
  (h.keep.post (b := .prod a b) hf).congr fun x _ => by rw [PMF.map_comp]; rfl

/-- A deterministic function of a uniform draw. -/
lemma RP.unif {N : a.denote → ℕ} (hN : Poly N) {f : a.denote × ℕ → c.denote} (hf : Poly f)
    (D : a.denote → Prop) : RP D fun x => (CostModel.uniformNat (N x)).map fun r => f (x, r) :=
  RP.mapC (b := .nat) ((RP.uniform.pre (a := a) (b := .nat) hN).mono fun _ _ => trivial) hf

/-- Fold with the input as context. -/
theorem RP.foldC {DK : (a.denote × s.denote) × e.denote → Prop}
    {K : (a.denote × s.denote) × e.denote → PMF s.denote}
    (h : RP (a := .prod (.prod a s) e) (b := s) DK K) {s₀ : a.denote → s.denote}
    {l : a.denote → List e.denote} (hs : Poly s₀) (hl : Poly l) (D : a.denote → Prop)
    (Inv : a.denote → List e.denote → s.denote → Prop) (hinit : ∀ x, D x → Inv x (l x) (s₀ x))
    (hstep : ∀ x, D x → ∀ y ys st, Inv x (y :: ys) st → DK ((x, st), y) ∧
      ∀ st' ∈ (K ((x, st), y)).support, Inv x ys st')
    (hsize : ∃ C k : ℕ, ∀ x, D x → ∀ ys st, Inv x ys st → s.size st ≤ pb C k (a.size x)) :
    RP D fun x => foldK (fun st y => K ((x, st), y)) (s₀ x) (l x) := by
  obtain ⟨C, k, hsz⟩ := hsize
  have hf := RP.fold (c := a) h (fun z => D z.1.1 ∧ z.1.2 = s₀ z.1.1 ∧ z.2 = l z.1.1)
    (fun z ys st => Inv z.1.1 ys st)
    (fun z hz => by rw [hz.2.1, hz.2.2]; exact hinit _ hz.1)
    (fun z hz y ys st hst => hstep _ hz.1 y ys st hst)
    ⟨C, k, fun z hz ys st hst => (hsz _ hz.1 ys st hst).trans
      (pb_mono le_rfl le_rfl (by simp only [Ty.size]; omega))⟩
  have hpre : Poly fun x : a.denote => ((x, s₀ x), l x) := (Poly.id.prod_mk hs).prod_mk hl
  exact (hf.pre (a := a) (b := .prod (.prod a s) (.list e)) hpre).mono fun x hx => ⟨hx, rfl, rfl⟩

/-- Size of a list in terms of a uniform bound on its entries. -/
lemma size_list_le (t : Ty) (l : List t.denote) (B : ℕ) (h : ∀ x ∈ l, t.size x ≤ B) :
    (Ty.list t).size l ≤ l.length * (B + 1) + 1 := by
  have : (l.map t.size).sum ≤ l.length * B := by
    have := List.sum_le_card_nsmul (l.map t.size) B (by
      intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact h x hx)
    simpa using this
  simp only [Ty.size]; rw [mul_add, mul_one]; omega

lemma size_mem_le (t : Ty) {l : List t.denote} {x : t.denote} (hx : x ∈ l) :
    t.size x + 1 ≤ (Ty.list t).size l := by
  have h1 := List.single_le_sum (fun _ _ => Nat.zero_le _) (t.size x)
    (List.mem_map_of_mem (f := t.size) hx)
  simp only [Ty.size]; omega

lemma length_le_size (t : Ty) (l : List t.denote) : l.length + 1 ≤ (Ty.list t).size l := by
  simp only [Ty.size]; omega

/-- A `Poly` function has polynomially bounded output size. -/
lemma Poly.size_pb {f : a.denote → b.denote} (hf : Poly f) :
    ∃ C k, ∀ x, b.size (f x) ≤ pb C k (a.size x) := by
  obtain ⟨p, C, k, hp⟩ := poly_computes (a := a) (b := b) f hf
  refine ⟨C, k, fun x => ?_⟩
  obtain ⟨_, -, -, h⟩ := hp x; exact h

/-- Products of polynomial bounds. -/
lemma pb_mul (C k C' k' s : ℕ) : pb C k s * pb C' k' s = pb (C * C') (k + k') s := by
  unfold pb; rw [pow_add]; ring

end UL.Proof_clm_e_impl
