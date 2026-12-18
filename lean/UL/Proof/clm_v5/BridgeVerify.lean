import UL.Proof.clm_v5.SoundBridge
import UL.Proof.clm_v5.BridgeSort
set_option autoImplicit false

/-!
# `verifyLaw = true` gives the cell cover of `LawCert`

The main result `verifyLaw_sound` is the hypothesis `hcover` of `lawCert_of_buildLaw`
(`BridgeBuild.lean`), given the soundness `hEval` of `evaluate` (`BridgeEval.lean`).

Structure: integer geometry of a band (`BandOK`), the test of one cell (`CellTest`), the
subdivision loops (`good_sound`, `badBands_sound`, `verify_sound`), the strips and phase lines
(`noBreak_of_strips`, `phaseRows_sound`), and the conversion to rational cells.
-/

namespace UL.Proof_clm_v5

open UL UL.ClmV5Check

namespace Verify

/-! ## Generic loops -/

theorem list_forIn_early {α β : Type} (f : α → β → Option (ForInStep β))
    (I : List α → β → Prop) (Dn : β → Prop) :
    ∀ (l l0 : List α) (b s : β), I l0 b →
      (∀ p x s r, x ∈ l → I p s → f x s = some r →
        (∃ s', r = ForInStep.done s' ∧ Dn s') ∨ (∃ s', r = ForInStep.yield s' ∧ I (p ++ [x]) s')) →
      forIn l b f = some s → Dn s ∨ I (l0 ++ l) s := by
  intro l
  induction l with
  | nil =>
    intro l0 b s h0 _ h
    simp at h
    subst h; right; simpa using h0
  | cons x l ih =>
    intro l0 b s h0 hs h
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    rcases hs l0 x b r (by simp) h0 hr with ⟨s', rfl, hs'⟩ | ⟨s', rfl, hs'⟩
    · left
      have : s' = s := by simpa using h
      exact this ▸ hs'
    · have := ih (l0 ++ [x]) s' s hs'
        (fun p y s r hy => hs p y s r (List.mem_cons_of_mem _ hy)) h
      simpa using this

theorem foldl_mem {α β : Type} (g : Array β → α → Array β) (Q : α → β → Prop)
    (hg : ∀ s x e, e ∈ g s x ↔ e ∈ s ∨ Q x e) (l : List α) (s : Array β) (e : β) :
    e ∈ l.foldl g s ↔ e ∈ s ∨ ∃ x ∈ l, Q x e := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, hg]; simp [or_assoc]

/-! ## Knots -/

/-- The `j`-th exposure knot in phase units. -/
def kn (j : ℕ) : Int := rd paperCtx.knots j

theorem kn_eq (j : ℕ) : kn j = rd paperKnotsFile j * 10240000 := by
  have h : paperCtx.knots = paperKnotsFile.map (· * (R / 10000)) := rfl
  unfold kn
  rw [h]
  unfold rd
  by_cases hj : j < paperKnotsFile.size
  · simp [Array.getD, hj, R]
  · simp [Array.getD, hj]

theorem kn_zero : kn 0 = 0 := by rw [kn_eq]; rfl
theorem kn_top : kn 11 = 358400000000 := by rw [kn_eq]; rfl

theorem kn_le_top {j : ℕ} (h : j ≤ 11) : kn j ≤ kn 11 := by
  rw [kn_eq, kn_eq]
  interval_cases j <;> decide

theorem kn_nonneg {j : ℕ} (h : j ≤ 11) : 0 ≤ kn j := by
  rw [kn_eq]
  interval_cases j <;> decide

theorem kn_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ 11) : kn i ≤ kn j := by
  rw [kn_eq, kn_eq]
  interval_cases j <;> interval_cases i <;> decide

theorem kn_Q (j : Fin 12) : qR (kn j.val) = exposureKnotsQ j := by
  have h := paperKnotsFile_eq j
  rw [kn_eq]
  unfold qR rd
  push_cast
  rw [h]; ring

/-! ## Bands -/

/-- Integer geometry of a band `[l, h]` on the strip `[a, b]`: the lines are ordered, lie in one
knot interval, and after the update `q ↦ q + t` either exceed the top knot or lie in one knot
interval. -/
def BandOK (a b : Int) (l h : Phase) : Prop :=
  (∀ T : Int, a ≤ T → T ≤ b → l.at T ≤ h.at T) ∧
  (∃ m < 11, ∀ T : Int, a ≤ T → T ≤ b → kn m ≤ l.at T ∧ h.at T ≤ kn (m + 1)) ∧
  ((∀ T : Int, a ≤ T → T ≤ b → kn 11 ≤ l.at T + 1024 * T) ∨
    ∃ m < 11, ∀ T : Int, a ≤ T → T ≤ b →
      kn m ≤ l.at T + 1024 * T ∧ h.at T + 1024 * T ≤ kn (m + 1))

theorem BandOK.sub {a b a' b' : Int} {l h : Phase} (H : BandOK a b l h) (ha : a ≤ a')
    (hb : b' ≤ b) : BandOK a' b' l h := by
  obtain ⟨h1, ⟨m, hm, h2⟩, h3⟩ := H
  refine ⟨fun T t1 t2 => h1 T (by omega) (by omega),
    ⟨m, hm, fun T t1 t2 => h2 T (by omega) (by omega)⟩, ?_⟩
  rcases h3 with h3 | ⟨m', hm', h3⟩
  · exact .inl fun T t1 t2 => h3 T (by omega) (by omega)
  · exact .inr ⟨m', hm', fun T t1 t2 => h3 T (by omega) (by omega)⟩

/-- The midpoint line. -/
def mid (l h : Phase) : Phase := ⟨(l.base + h.base) / 2, (l.rate + h.rate) / 2⟩

theorem mid_at {l h : Phase} (h1 : (l.base + h.base) % 2 = 0) (h2 : (l.rate + h.rate) % 2 = 0)
    (T : Int) : 2 * (mid l h).at T = l.at T + h.at T := by
  unfold mid Phase.at
  obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero h1
  obtain ⟨v, hv⟩ := Int.dvd_of_emod_eq_zero h2
  simp only [hu, hv]
  rw [Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  linear_combination -hu + T * hv

theorem BandOK.split {a b : Int} {l h : Phase} (H : BandOK a b l h)
    (h1 : (l.base + h.base) % 2 = 0) (h2 : (l.rate + h.rate) % 2 = 0) :
    BandOK a b l (mid l h) ∧ BandOK a b (mid l h) h := by
  have M := mid_at h1 h2
  obtain ⟨o, ⟨m, hm, i⟩, u⟩ := H
  refine ⟨⟨fun T t1 t2 => ?_, ⟨m, hm, fun T t1 t2 => ?_⟩, ?_⟩,
    ⟨fun T t1 t2 => ?_, ⟨m, hm, fun T t1 t2 => ?_⟩, ?_⟩⟩
  · have := o T t1 t2; have := M T; omega
  · have := o T t1 t2; have := M T; have := i T t1 t2; omega
  · rcases u with u | ⟨m', hm', u⟩
    · exact .inl u
    · refine .inr ⟨m', hm', fun T t1 t2 => ?_⟩
      have := o T t1 t2; have := M T; have := u T t1 t2; omega
  · have := o T t1 t2; have := M T; omega
  · have := o T t1 t2; have := M T; have := i T t1 t2; omega
  · rcases u with u | ⟨m', hm', u⟩
    · refine .inl fun T t1 t2 => ?_
      have := o T t1 t2; have := M T; have := u T t1 t2; omega
    · refine .inr ⟨m', hm', fun T t1 t2 => ?_⟩
      have := o T t1 t2; have := M T; have := u T t1 t2; omega

/-! ## Tested cells and their cover -/

/-- The faces at the two edges of the cell are computed and pass for all groups. -/
def CellTest (law : Law) (a b : Int) (l h : Phase) : Prop :=
  ∃ x y, evaluate paperCtx law a b l = some x ∧ evaluate paperCtx law a b h = some y ∧
    ∀ d < law.J, facePass x[d]! = true ∧ facePass y[d]! = true ∧ crossPass x[d]! y[d]! = true

/-- Real value of a phase line at a real spend `s` (port units). -/
def lv (ph : Phase) (s : ℝ) : ℝ := (ph.base : ℝ) - (ph.rate : ℝ) * s

/-- `(s, p)` lies in a tested cell inside the strip `[a, b]`. -/
def Cov (law : Law) (a b : Int) (s p : ℝ) : Prop :=
  ∃ (a' b' : Int) (l h : Phase), a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ BandOK a' b' l h ∧
    (a' : ℝ) ≤ s ∧ s ≤ (b' : ℝ) ∧ lv l s ≤ p ∧ p ≤ lv h s ∧ CellTest law a' b' l h

theorem Cov.mono {law : Law} {a b a' b' : Int} {s p : ℝ} (H : Cov law a' b' s p) (h1 : a ≤ a')
    (h2 : b' ≤ b) : Cov law a b s p := by
  obtain ⟨u, v, l, h, c1, c2, c3, c⟩ := H
  exact ⟨u, v, l, h, h1.trans c1, c2, c3.trans h2, c⟩

theorem mid_lv {l h : Phase} (h1 : (l.base + h.base) % 2 = 0) (h2 : (l.rate + h.rate) % 2 = 0)
    (s : ℝ) : 2 * lv (mid l h) s = lv l s + lv h s := by
  unfold mid lv
  obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero h1
  obtain ⟨v, hv⟩ := Int.dvd_of_emod_eq_zero h2
  simp only [hu, hv]
  rw [Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  have hu' : (l.base : ℝ) + h.base = 2 * u := by exact_mod_cast hu
  have hv' : (l.rate : ℝ) + h.rate = 2 * v := by exact_mod_cast hv
  linear_combination -hu' + s * hv'

/-- The test loop at the head of `good`. -/
theorem goodLoop_sound {n : ℕ} {fp cp : ℕ → Bool}
    {f : ℕ → MProd (Option Bool) Bool → Option (ForInStep (MProd (Option Bool) Bool))}
    (hf : ∀ d s, f d s = if fp d = true then some (ForInStep.done ⟨some false, s.2⟩) else
      if cp d = true then some (ForInStep.yield ⟨none, false⟩) else
        some (ForInStep.yield ⟨none, s.2⟩))
    {r : MProd (Option Bool) Bool} (h : forIn [:n] ⟨none, true⟩ f = some r) :
    r.1 = some false ∨ (r.1 = none ∧ ∀ d < n, fp d = false ∧ (r.2 = true → cp d = false)) := by
  rw [Std.Range.forIn_eq_forIn_range'] at h
  have := list_forIn_early f
    (fun p s => s.1 = none ∧ ∀ d ∈ p, fp d = false ∧ (s.2 = true → cp d = false))
    (fun s => s.1 = some false) _ [] _ _ (by simp) ?_ h
  · rcases this with h | ⟨h1, h2⟩
    · exact .inl h
    · refine .inr ⟨h1, fun d hd => h2 d ?_⟩
      simp [Std.Range.size, hd]
  · rintro p x s r - ⟨i1, i2⟩ e
    rw [hf] at e
    by_cases c1 : fp x = true
    · rw [if_pos c1] at e
      exact .inl ⟨_, (Option.some.inj e).symm, rfl⟩
    · rw [if_neg c1] at e
      right
      by_cases c2 : cp x = true
      · rw [if_pos c2] at e
        refine ⟨_, (Option.some.inj e).symm, rfl, ?_⟩
        intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact ⟨(i2 d hd).1, by simp⟩
        · rw [List.mem_singleton.mp hd]; exact ⟨by simpa using c1, by simp⟩
      · rw [if_neg c2] at e
        refine ⟨_, (Option.some.inj e).symm, rfl, ?_⟩
        intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact i2 d hd
        · rw [List.mem_singleton.mp hd]; exact ⟨by simpa using c1, fun _ => by simpa using c2⟩

/-- The phase recursion `good`. -/
theorem good_sound {law : Law} {a b : Int} (hab : a < b) :
    ∀ (fuel : ℕ) (l h : Phase) (x y : Array Face), BandOK a b l h →
      evaluate paperCtx law a b l = some x → evaluate paperCtx law a b h = some y →
      good paperCtx law a b fuel l h x y = some true →
      ∀ s p : ℝ, (a : ℝ) ≤ s → s ≤ (b : ℝ) → lv l s ≤ p → p ≤ lv h s → Cov law a b s p := by
  intro fuel
  have pass : ∀ (l h : Phase) (x y : Array Face), BandOK a b l h →
      evaluate paperCtx law a b l = some x → evaluate paperCtx law a b h = some y →
      (∀ d < law.J, (!facePass x[d]! || !facePass y[d]!) = false ∧
        (true = true → (!crossPass x[d]! y[d]!) = false)) →
      ∀ s p : ℝ, (a : ℝ) ≤ s → s ≤ (b : ℝ) → lv l s ≤ p → p ≤ lv h s → Cov law a b s p := by
    intro l h x y hB hx hy hd s p s1 s2 p1 p2
    refine ⟨a, b, l, h, le_rfl, hab, le_rfl, hB, s1, s2, p1, p2, x, y, hx, hy, fun d hd' => ?_⟩
    have := hd d hd'
    simpa [and_assoc] using this
  induction fuel with
  | zero =>
    intro l h x y hB hx hy hg
    rw [good] at hg
    obtain ⟨r, hr, hg⟩ := Option.bind_eq_some_iff.mp hg
    have L := goodLoop_sound (fp := fun d => !facePass x[d]! || !facePass y[d]!)
      (cp := fun d => !crossPass x[d]! y[d]!) (fun d s => rfl) hr
    obtain ⟨r1, r2⟩ := r
    rcases L with e | ⟨e, L⟩ <;> dsimp only at e <;> subst e
    · simp at hg
    · cases r2
      · simp at hg
      · exact pass l h x y hB hx hy L
  | succ fuel ih =>
    intro l h x y hB hx hy hg
    rw [good] at hg
    obtain ⟨r, hr, hg⟩ := Option.bind_eq_some_iff.mp hg
    have L := goodLoop_sound (fp := fun d => !facePass x[d]! || !facePass y[d]!)
      (cp := fun d => !crossPass x[d]! y[d]!) (fun d s => rfl) hr
    obtain ⟨r1, r2⟩ := r
    rcases L with e | ⟨e, L⟩ <;> dsimp only at e <;> subst e
    · simp at hg
    · cases r2
      swap
      · exact pass l h x y hB hx hy L
      · by_cases hc : (l.base + h.base) % 2 = 0 ∧ (l.rate + h.rate) % 2 = 0
        swap
        · exfalso
          have : ((l.base + h.base) % 2 == 0 && (l.rate + h.rate) % 2 == 0) = false := by
            simpa using hc
          simp [this] at hg
        · obtain ⟨c1, c2⟩ := hc
          simp only [c1, c2, beq_self_eq_true, Bool.and_self, if_true, Bool.false_eq_true,
            if_false, pure_bind] at hg
          obtain ⟨z, hz, hg⟩ := Option.bind_eq_some_iff.mp hg
          obtain ⟨g1, hg1, hg⟩ := Option.bind_eq_some_iff.mp hg
          cases g1
          · simp at hg
          · simp only [Bool.not_true, Bool.false_eq_true, if_false] at hg
            obtain ⟨B1, B2⟩ := hB.split c1 c2
            intro s p s1 s2 p1 p2
            have M := mid_lv c1 c2 s
            rcases le_total p (lv (mid l h) s) with q | q
            · exact ih l (mid l h) x z B1 hx hz hg1 s p s1 s2 p1 q
            · exact ih (mid l h) h z y B2 hz hy hg s p s1 s2 q p2

theorem phase_eq_of_beq {l h : Phase} (e : (l == h) = true) : l = h := by
  cases l; cases h
  simpa [BEq.beq, instBEqPhase.beq] using e

/-- `badBands`: every band is either returned or covered. -/
theorem badBands_sound {law : Law} {a b : Int} (hab : a < b) {rows bad : Array Band}
    (hB : ∀ r ∈ rows, BandOK a b r.1 r.2) (h : badBands paperCtx law a b rows = some bad) :
    (∀ r ∈ bad, r ∈ rows) ∧ ∀ r ∈ rows, r ∈ bad ∨
      ∀ s p : ℝ, (a : ℝ) ≤ s → s ≤ (b : ℝ) → lv r.1 s ≤ p → p ≤ lv r.2 s → Cov law a b s p := by
  unfold badBands at h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  rw [← Array.forIn_toList] at hr
  have L := list_forIn_early _
    (fun p (s : MProd (Array Band) (MProd (Array Face) Phase)) =>
      (s.2.2 = ⟨-1, 0⟩ ∨ evaluate paperCtx law a b s.2.2 = some s.2.1) ∧
      (∀ r ∈ s.1, r ∈ p) ∧ ∀ r ∈ p, r ∈ s.1 ∨
      ∀ s p : ℝ, (a : ℝ) ≤ s → s ≤ (b : ℝ) → lv r.1 s ≤ p → p ≤ lv r.2 s → Cov law a b s p)
    (fun _ => False) _ [] _ _ (by simp) ?_ hr
  · obtain ⟨b0, l0, p0⟩ := r
    have e : b0 = bad := by simpa using h
    subst e
    simpa using (L.resolve_left id).2
  · rintro p ⟨l, h⟩ ⟨b0, last, prev⟩ r hx ⟨i1, i2, i3⟩ e
    have hBx := hB (l, h) (by simpa using hx)
    right
    dsimp only at e i1 i2 i3 hBx
    obtain ⟨x, ex, e⟩ : ∃ x, evaluate paperCtx law a b l = some x ∧
        (evaluate paperCtx law a b h >>= fun last => good paperCtx law a b 10 l h x last >>=
          fun ok => if (!ok) = true then some (ForInStep.yield (⟨b0.push (l, h), last, h⟩ :
            MProd (Array Band) (MProd (Array Face) Phase)))
            else some (ForInStep.yield ⟨b0, last, h⟩)) = some r := by
      by_cases c : (l == prev) = true
      · rw [if_pos c] at e
        refine ⟨last, ?_, e⟩
        have c := phase_eq_of_beq c
        rcases i1 with i1 | i1
        · exfalso
          obtain ⟨-, ⟨m, hm, i⟩, -⟩ := hBx
          have := (i a le_rfl hab.le).1
          rw [c, i1] at this
          have := kn_nonneg (j := m) (by omega)
          simp [Phase.at] at *
          omega
        · rw [c]; exact i1
      · rw [if_neg c] at e
        obtain ⟨x, ex, e⟩ := Option.bind_eq_some_iff.mp e
        exact ⟨x, ex, e⟩
    obtain ⟨y, ey, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨ok, eok, e⟩ := Option.bind_eq_some_iff.mp e
    cases ok
    · simp only [Bool.not_false, if_true] at e
      refine ⟨_, (Option.some.inj e).symm, .inr ey, ?_, ?_⟩
      · intro r hr
        rcases Array.mem_push.mp hr with hr | hr
        · exact List.mem_append_left _ (i2 r hr)
        · simp [hr]
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · rcases i3 r hr with k | k
          · exact .inl (Array.mem_push.mpr (.inl k))
          · exact .inr k
        · exact .inl (Array.mem_push.mpr (.inr (by simpa using hr)))
    · simp only [Bool.not_true, Bool.false_eq_true, if_false] at e
      refine ⟨_, (Option.some.inj e).symm, .inr ey, ?_, ?_⟩
      · intro r hr
        exact List.mem_append_left _ (i2 r hr)
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact i3 r hr
        · rw [List.mem_singleton.mp hr]
          exact .inr (good_sound hab 10 l h x y hBx ex ey eok)

/-- The spend recursion `verify`. -/
theorem verify_sound {law : Law} :
    ∀ (fuel : ℕ) (a b : Int) (rows : Array Band), a < b → (∀ r ∈ rows, BandOK a b r.1 r.2) →
      verify paperCtx law fuel a b rows = true →
      ∀ r ∈ rows, ∀ s p : ℝ, (a : ℝ) ≤ s → s ≤ (b : ℝ) → lv r.1 s ≤ p → p ≤ lv r.2 s →
        Cov law a b s p := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b rows hab hB hv r hr
    rw [verify] at hv
    cases hb : badBands paperCtx law a b rows with
    | none => simp [hb] at hv
    | some bad =>
      obtain ⟨-, S⟩ := badBands_sound hab hB hb
      by_cases he : bad.isEmpty = true
      · have : bad = #[] := by simpa using he
        subst this
        rcases S r hr with k | k
        · simp at k
        · exact k
      · simp [hb, he] at hv
  | succ fuel ih =>
    intro a b rows hab hB hv r hr
    rw [verify] at hv
    cases hb : badBands paperCtx law a b rows with
    | none => simp [hb] at hv
    | some bad =>
      obtain ⟨S0, S⟩ := badBands_sound hab hB hb
      rcases S r hr with k | k
      swap
      · exact k
      have he : bad.isEmpty = false := by
        by_contra hc
        have : bad = #[] := by simpa using hc
        subst this; simp at k
      by_cases h1 : b - a ≤ 1
      · simp [hb, he, h1] at hv
      · simp only [hb, he, h1, Bool.false_eq_true, if_false, Bool.and_eq_true] at hv
        have m1 : a < (a + b) / 2 := by omega
        have m2 : (a + b) / 2 < b := by omega
        obtain ⟨v1, v2⟩ := hv
        intro s p s1 s2 p1 p2
        rcases le_total s (((a + b) / 2 : Int) : ℝ) with q | q
        · exact (ih a _ bad m1 (fun r hr => (hB r (S0 r hr)).sub le_rfl m2.le) v1 r k s p s1 q
            p1 p2).mono le_rfl m2.le
        · exact (ih _ b bad m2 (fun r hr => (hB r (S0 r hr)).sub m1.le le_rfl) v2 r k s p q s2
            p1 p2).mono m1.le le_rfl

/-! ## Strips and phase lines -/

/-- No knot difference lies strictly inside the strip. -/
def NoBreak (a b : Int) : Prop :=
  ∀ i ≤ 11, ∀ j ≤ 11, kn j - kn i ≤ 1024 * a ∨ 1024 * b ≤ kn j - kn i

/-- The phase lines available on a strip with right end `b`. -/
def Line (b : Int) (ph : Phase) : Prop :=
  ∃ j ≤ 11, ph = ⟨kn j, 0⟩ ∨ (1024 * b ≤ kn j ∧ ph = ⟨kn j, 1024⟩)

theorem Line.bounds {a b : Int} {e : Phase} (h : Line b e) (ha : 0 ≤ a) (T : Int) (h1 : a ≤ T)
    (h2 : T ≤ b) : 0 ≤ e.at T ∧ e.at T ≤ kn 11 := by
  obtain ⟨j, hj, rfl | ⟨hb, rfl⟩⟩ := h
  · have := kn_nonneg hj; have := kn_le_top hj
    simp only [Phase.at]; omega
  · have := kn_nonneg hj; have := kn_le_top hj
    simp only [Phase.at]; omega

/-- Lines sorted by `q(a) + q(b)` are ordered on the whole strip. -/
theorem Line.order {a b : Int} (hab : a < b) (N : NoBreak a b) {e f : Phase} (he : Line b e)
    (hf : Line b f) (hS : e.at a + e.at b ≤ f.at a + f.at b) (T : Int) (h1 : a ≤ T) (h2 : T ≤ b) :
    e.at T ≤ f.at T := by
  obtain ⟨i, hi, rfl | ⟨hb, rfl⟩⟩ := he <;> obtain ⟨j, hj, rfl | ⟨hb', rfl⟩⟩ := hf <;>
    simp only [Phase.at] at hS ⊢
  · omega
  · have := N i hi j hj; omega
  · have := N j hj i hi; omega
  · omega

theorem pick (P : ℕ → Prop) (h0 : P 0) (n : ℕ) : P n ∨ ∃ m < n, P m ∧ ¬ P (m + 1) := by
  induction n with
  | zero => exact .inl h0
  | succ n ih =>
    rcases ih with ih | ⟨m, hm, h⟩
    · by_cases h : P (n + 1)
      · exact .inl h
      · exact .inr ⟨n, by omega, ih, h⟩
    · exact .inr ⟨m, by omega, h⟩

/-- A band between adjacent lines satisfies the strip conditions. -/
theorem bandOK_adjacent {a b : Int} (ha : 0 ≤ a) (N : NoBreak a b) {l h : Phase}
    (hl : Line b l) (hh : Line b h) (hlh : ∀ T : Int, a ≤ T → T ≤ b → l.at T ≤ h.at T)
    (adj : ∀ e, Line b e → (∀ T : Int, a ≤ T → T ≤ b → e.at T ≤ l.at T) ∨
      (∀ T : Int, a ≤ T → T ≤ b → h.at T ≤ e.at T)) : BandOK a b l h := by
  refine ⟨hlh, ?_, ?_⟩
  · rcases pick (fun m => ∀ T : Int, a ≤ T → T ≤ b → kn m ≤ l.at T)
      (fun T t1 t2 => by rw [kn_zero]; exact (hl.bounds ha T t1 t2).1) 11 with c | ⟨m, hm, c1, c2⟩
    · refine ⟨10, by norm_num, fun T t1 t2 => ⟨?_, (hh.bounds ha T t1 t2).2⟩⟩
      exact (kn_le_top (by norm_num)).trans (c T t1 t2)
    · refine ⟨m, hm, fun T t1 t2 => ⟨c1 T t1 t2, ?_⟩⟩
      rcases adj ⟨kn (m + 1), 0⟩ ⟨m + 1, by omega, .inl rfl⟩ with k | k
      · exact absurd (fun T t1 t2 => by simpa [Phase.at] using k T t1 t2) c2
      · simpa [Phase.at] using k T t1 t2
  · rcases pick (fun m => ∀ T : Int, a ≤ T → T ≤ b → kn m ≤ l.at T + 1024 * T)
      (fun T t1 t2 => by have := (hl.bounds ha T t1 t2).1; rw [kn_zero]; omega) 11
      with c | ⟨m, hm, c1, c2⟩
    · exact .inl c
    · refine .inr ⟨m, hm, fun T t1 t2 => ⟨c1 T t1 t2, ?_⟩⟩
      by_cases hb : 1024 * b ≤ kn (m + 1)
      · rcases adj ⟨kn (m + 1), 1024⟩ ⟨m + 1, by omega, .inr ⟨hb, rfl⟩⟩ with k | k
        · refine absurd (fun T t1 t2 => ?_) c2
          have := k T t1 t2
          simp only [Phase.at] at this ⊢; omega
        · have := k T t1 t2
          simp only [Phase.at] at this ⊢; omega
      · refine absurd (fun T t1 t2 => ?_) c2
        have n := N 0 (by norm_num) (m + 1) (by omega)
        have := (hl.bounds ha T t1 t2).1
        rw [kn_zero] at n
        omega

theorem forIn_range_foldl {β : Type} {m n : ℕ} {b : β} {f : ℕ → β → Id (ForInStep β)}
    (g : β → ℕ → β) (hf : ∀ i s, f i s = pure (ForInStep.yield (g s i))) :
    (forIn [m:n] b f : Id β) = pure ((List.range' m (n - m)).foldl g b) := by
  rw [Std.Range.forIn_eq_forIn_range']
  have : f = fun i s => pure (ForInStep.yield (g s i)) := by funext i s; exact hf i s
  subst this
  simp only [List.forIn_pure_yield_eq_foldl, Std.Range.size, Nat.add_sub_cancel, Nat.div_one]

/-- The array of phase lines before sorting. -/
def lines (b : Int) : Array Phase :=
  (List.range' 0 12).foldl (fun ps j =>
    if kn j ≥ 1024 * b then (ps.push ⟨kn j, 0⟩).push ⟨kn j, 1024⟩ else ps.push ⟨kn j, 0⟩) #[]

theorem mem_lines (b : Int) (e : Phase) : e ∈ lines b ↔ Line b e := by
  unfold lines
  rw [foldl_mem _ (fun j e => e = ⟨kn j, 0⟩ ∨ (1024 * b ≤ kn j ∧ e = ⟨kn j, 1024⟩))]
  · unfold Line
    simp [Nat.lt_succ_iff]
  · intro s x e
    split_ifs with hc
    · simp [or_assoc, hc]
    · simp [hc]

/-- The sorted phase lines. -/
def sortedLines (a b : Int) : Array Phase :=
  (lines b).qsort (fun l h => l.at a + l.at b < h.at a + h.at b)

theorem phaseRows_eq (a b : Int) : phaseRows paperCtx a b =
    (List.range' 1 ((sortedLines a b).size - 1)).foldl
      (fun rows k => rows.push ((sortedLines a b)[k - 1]!, (sortedLines a b)[k]!)) #[] := by
  unfold phaseRows
  dsimp only
  rw [forIn_range_foldl (m := 0) (fun ps j =>
    if kn j ≥ 1024 * b then (ps.push ⟨kn j, 0⟩).push ⟨kn j, 1024⟩ else ps.push ⟨kn j, 0⟩)
    (fun i s => by
      change (if kn i ≥ 1024 * b then _ else _) =
        pure (ForInStep.yield (if kn i ≥ 1024 * b then _ else _))
      split_ifs <;> rfl)]
  rw [pure_bind]
  exact congrArg (fun z : Id (Array Band) => Id.run (z >>= pure))
    (forIn_range_foldl (m := 1) (n := (sortedLines a b).size) (b := #[])
      (f := fun k r => pure (ForInStep.yield
        (r.push ((sortedLines a b)[k - 1]!, (sortedLines a b)[k]!))))
      (fun rows k => rows.push ((sortedLines a b)[k - 1]!, (sortedLines a b)[k]!))
      (fun i s => rfl))

theorem mem_phaseRows (a b : Int) (r : Band) : r ∈ phaseRows paperCtx a b ↔
    ∃ k, ∃ h : k + 1 < (sortedLines a b).toList.length,
      r = ((sortedLines a b).toList[k], (sortedLines a b).toList[k + 1]) := by
  rw [phaseRows_eq, foldl_mem _ (fun k r => r = ((sortedLines a b)[k - 1]!, (sortedLines a b)[k]!))
    (fun s x e => by simp)]
  simp only [List.mem_range'_1, Array.length_toList, Array.getElem_toList]
  constructor
  · rintro (h | ⟨k, ⟨h1, h2⟩, rfl⟩)
    · simp at h
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      refine ⟨k, by omega, ?_⟩
      rw [Nat.add_sub_cancel, getElem!_pos _ k (by omega), getElem!_pos _ (k + 1) (by omega)]
  · rintro ⟨k, h, rfl⟩
    refine .inr ⟨k + 1, by omega, ?_⟩
    rw [Nat.add_sub_cancel, getElem!_pos _ k (by omega), getElem!_pos _ (k + 1) (by omega)]

theorem mem_sortedLines (a b : Int) (e : Phase) : e ∈ (sortedLines a b).toList ↔ Line b e := by
  unfold sortedLines
  rw [(Sort.qsort_perm_key (fun l : Phase => l.at a + l.at b) _ (fun _ _ => rfl) _).mem_iff,
    Array.mem_toList_iff, mem_lines]

theorem sorted_sortedLines (a b : Int) :
    (sortedLines a b).toList.Pairwise (fun x y => x.at a + x.at b ≤ y.at a + y.at b) :=
  Sort.qsort_sorted_key (fun l : Phase => l.at a + l.at b) _ (fun _ _ => rfl) _

theorem lv_le {a b : Int} {ph : Phase} {c : Int} (h1 : ph.at a ≤ c) (h2 : ph.at b ≤ c) {s : ℝ}
    (s1 : (a : ℝ) ≤ s) (s2 : s ≤ (b : ℝ)) : lv ph s ≤ c := by
  unfold Phase.at at h1 h2
  unfold lv
  have h1' : (ph.base : ℝ) - ph.rate * a ≤ c := by exact_mod_cast h1
  have h2' : (ph.base : ℝ) - ph.rate * b ≤ c := by exact_mod_cast h2
  rcases le_total (0 : ℝ) (ph.rate : ℝ) with k | k
  · nlinarith [mul_le_mul_of_nonneg_left s1 k]
  · nlinarith [mul_le_mul_of_nonpos_left s2 k]

/-- The phase rows of a break-free strip satisfy the strip conditions and cover `[0, Q]`. -/
theorem phaseRows_sound {a b : Int} (ha : 0 ≤ a) (hab : a < b) (N : NoBreak a b) :
    (∀ r ∈ phaseRows paperCtx a b, BandOK a b r.1 r.2) ∧
    ∀ s p : ℝ, (a : ℝ) ≤ s → s ≤ (b : ℝ) → 0 ≤ p → p ≤ (kn 11 : ℝ) →
      ∃ r ∈ phaseRows paperCtx a b, lv r.1 s ≤ p ∧ p ≤ lv r.2 s := by
  have S := List.pairwise_iff_getElem.mp (sorted_sortedLines a b)
  have M : ∀ k (h : k < (sortedLines a b).toList.length), Line b (sortedLines a b).toList[k] :=
    fun k h => (mem_sortedLines a b _).mp (List.getElem_mem h)
  have S' : ∀ i j (hi : i < (sortedLines a b).toList.length)
      (hj : j < (sortedLines a b).toList.length), i ≤ j → ∀ T : Int, a ≤ T → T ≤ b →
      (sortedLines a b).toList[i].at T ≤ (sortedLines a b).toList[j].at T := by
    intro i j hi hj hij T t1 t2
    rcases Nat.eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · exact (M i hi).order hab N (M j hj) (S i j hi hj hij) T t1 t2
  constructor
  · intro r hr
    obtain ⟨k, hk, rfl⟩ := (mem_phaseRows a b r).mp hr
    refine bandOK_adjacent ha N (M k (by omega)) (M (k + 1) hk)
      (S' k (k + 1) (by omega) hk (by omega)) ?_
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((mem_sortedLines a b e).mpr he)
    by_cases hjk : j ≤ k
    · exact .inl (S' j k hj (by omega) hjk)
    · exact .inr (S' (k + 1) j hk hj (by omega))
  · intro s p s1 s2 p1 p2
    obtain ⟨i0, hi0, e0⟩ := List.mem_iff_getElem.mp
      ((mem_sortedLines a b ⟨kn 0, 0⟩).mpr ⟨0, by norm_num, .inl rfl⟩)
    obtain ⟨i1, hi1, e1⟩ := List.mem_iff_getElem.mp
      ((mem_sortedLines a b ⟨kn 11, 0⟩).mpr ⟨11, le_rfl, .inl rfl⟩)
    have hpos : 1 ≤ i1 := by
      by_contra hc
      have := S' i1 i0 hi1 hi0 (by omega) a le_rfl hab.le
      rw [e0, e1] at this
      simp only [Phase.at, kn_zero, kn_top] at this
      omega
    have ex : ∃ j, 1 ≤ j ∧ ∃ hj : j < (sortedLines a b).toList.length,
        p ≤ lv (sortedLines a b).toList[j] s :=
      ⟨i1, hpos, hi1, by rw [e1]; simpa [lv] using p2⟩
    classical
    obtain ⟨j1, hj, j2⟩ := Nat.find_spec ex
    have jm := fun m => Nat.find_min ex (m := m)
    generalize Nat.find ex = j at j1 hj j2 jm
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    refine ⟨_, (mem_phaseRows a b _).mpr ⟨k, hj, rfl⟩, ?_, j2⟩
    have jm := jm k (by omega)
    by_cases hk : k = 0
    · subst hk
      refine le_trans ?_ p1
      have z : ∀ T : Int, a ≤ T → T ≤ b → (sortedLines a b).toList[0].at T ≤ 0 := by
        intro T t1 t2
        have := S' 0 i0 (by omega) hi0 (by omega) T t1 t2
        rw [e0] at this
        simpa [Phase.at, kn_zero] using this
      simpa using lv_le (z a le_rfl hab.le) (z b hab.le le_rfl) s1 s2
    · by_contra hc
      exact jm ⟨by omega, by omega, (not_le.mp hc).le⟩

/-- The inner loop of `strips`. -/
def innerStep (lo hi : Int) (i : ℕ) (g : Array Int) (j : ℕ) : Array Int :=
  if (decide (lo < (kn j - kn i) / 1024) && decide ((kn j - kn i) / 1024 < hi)) = true then
    g.push ((kn j - kn i) / 1024) else g

theorem strips_eq (lo hi : Int) : strips paperCtx lo hi =
    ((List.range' 0 11).foldl
      (fun g i => (List.range' (i + 1) (12 - (i + 1))).foldl (innerStep lo hi i) g)
      #[lo, hi]).qsort (· < ·) := by
  unfold strips
  dsimp only
  rw [forIn_range_foldl (m := 0)
    (fun g i => (List.range' (i + 1) (12 - (i + 1))).foldl (innerStep lo hi i) g)
    (fun i s => by
      rw [forIn_range_foldl (m := i + 1) (innerStep lo hi i) (fun j s => by
        unfold innerStep
        change (if (decide (lo < (kn j - kn i) / 1024) &&
          decide ((kn j - kn i) / 1024 < hi)) = true then _ else _) = _
        split_ifs <;> rfl)]
      rfl)]
  rfl

theorem mem_strips (lo hi e : Int) : e ∈ (strips paperCtx lo hi).toList ↔ (e = lo ∨ e = hi) ∨
    ∃ i j, i < j ∧ j ≤ 11 ∧ lo < e ∧ e < hi ∧ e = (kn j - kn i) / 1024 := by
  rw [strips_eq, (Sort.qsort_int_perm _).mem_iff, Array.mem_toList_iff,
    foldl_mem _ (fun i e => ∃ j, i < j ∧ j ≤ 11 ∧ lo < e ∧ e < hi ∧ e = (kn j - kn i) / 1024)]
  · simp only [List.mem_range'_1]
    constructor
    · rintro (h | ⟨i, -, j, h⟩)
      · exact .inl (by simpa using h)
      · exact .inr ⟨i, j, h⟩
    · rintro (h | ⟨i, j, h⟩)
      · exact .inl (by simpa using h)
      · exact .inr ⟨i, by omega, j, h⟩
  · intro s i e
    rw [foldl_mem _ (fun j e => lo < e ∧ e < hi ∧ e = (kn j - kn i) / 1024)]
    · simp only [List.mem_range'_1]
      constructor
      · rintro (h | ⟨j, hj, h⟩)
        · exact .inl h
        · exact .inr ⟨j, by omega, by omega, h⟩
      · rintro (h | ⟨j, h1, h2, h⟩)
        · exact .inl h
        · exact .inr ⟨j, by omega, h⟩
    · intro s j e
      unfold innerStep
      split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rw [Array.mem_push]
        constructor
        · rintro (h | rfl)
          · exact .inl h
          · exact .inr ⟨hc.1, hc.2, rfl⟩
        · rintro (h | ⟨-, -, h⟩)
          · exact .inl h
          · exact .inr h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        constructor
        · exact .inl
        · rintro (h | ⟨h1, h2, rfl⟩)
          · exact h
          · exact absurd ⟨h1, h2⟩ hc

theorem strips_core {lo hi : Int} (h0 : 0 ≤ lo) (hlh : lo < hi) {s : ℝ} (s1 : (lo : ℝ) ≤ s)
    (s2 : s ≤ (hi : ℝ)) (G : List Int) (S : G.Pairwise (fun x y => x ≤ y))
    (M : ∀ e, e ∈ G ↔ (e = lo ∨ e = hi) ∨
      ∃ i j, i < j ∧ j ≤ 11 ∧ lo < e ∧ e < hi ∧ e = (kn j - kn i) / 1024) :
    ∃ k, ∃ h : k + 1 < G.length, lo ≤ G[k] ∧ G[k] < G[k + 1] ∧ G[k + 1] ≤ hi ∧ (G[k] : ℝ) ≤ s ∧
      s ≤ (G[k + 1] : ℝ) ∧ NoBreak G[k] G[k + 1] := by
  have S := List.pairwise_iff_getElem.mp S
  have S' : ∀ i j (hi : i < G.length) (hj : j < G.length), i ≤ j → G[i] ≤ G[j] := by
    intro i j hi hj hij
    rcases Nat.eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · exact S i j hi hj hij
  have B : ∀ i (h : i < G.length), lo ≤ G[i] ∧ G[i] ≤ hi := by
    intro i h
    rcases (M _).mp (List.getElem_mem h) with (e | e) | ⟨_, _, _, _, e1, e2, _⟩ <;> omega
  obtain ⟨i0, hi0, e0⟩ := List.mem_iff_getElem.mp ((M lo).mpr (.inl (.inl rfl)))
  obtain ⟨i1, hi1, e1⟩ := List.mem_iff_getElem.mp ((M hi).mpr (.inl (.inr rfl)))
  have ex : ∃ j, ∃ hj : j < G.length, lo < G[j] ∧ s ≤ (G[j] : ℝ) := ⟨i1, hi1, by rw [e1]; exact ⟨hlh, s2⟩⟩
  classical
  obtain ⟨hj, j1, j2⟩ := Nat.find_spec ex
  have jm := fun m => Nat.find_min ex (m := m)
  generalize Nat.find ex = j at hj j1 j2 jm
  have hj0 : j ≠ 0 := by
    rintro rfl
    have := S' 0 i0 hj hi0 (by omega)
    omega
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hk : k < G.length := by omega
  have jm := jm k (by omega)
  have c : (G[k] : ℝ) ≤ s ∧ G[k] < G[k + 1] := by
    by_cases c : lo < G[k]
    · have c' : (G[k] : ℝ) < s := by
        by_contra hc
        exact jm ⟨hk, c, not_lt.mp hc⟩
      exact ⟨c'.le, by exact_mod_cast c'.trans_le j2⟩
    · have : G[k] = lo := le_antisymm (not_lt.mp c) (B k hk).1
      rw [this]; exact ⟨s1, j1⟩
  refine ⟨k, hj, (B k hk).1, c.2, (B _ hj).2, c.1, j2, ?_⟩
  intro i hi' j hj'
  have b1 := (B k hk).1
  have b2 := (B _ hj).2
  by_cases hij : i < j
  · have d : kn j - kn i = 1024 * ((kn j - kn i) / 1024) := by
      rw [kn_eq, kn_eq]; omega
    by_cases l1 : lo < (kn j - kn i) / 1024
    · by_cases l2 : (kn j - kn i) / 1024 < hi
      · obtain ⟨m, hm, e⟩ := List.mem_iff_getElem.mp
          ((M _).mpr (.inr ⟨i, j, hij, hj', l1, l2, rfl⟩))
        by_cases hmk : m ≤ k
        · have := S' m k hm hk hmk; left; omega
        · have := S' (k + 1) m hj hm (by omega); right; omega
      · right; omega
    · left; omega
  · have := kn_mono (not_lt.mp hij) hi'
    left; omega

/-- Every spend lies in a nondegenerate break-free strip between consecutive grid points. -/
theorem strips_sound {lo hi : Int} (h0 : 0 ≤ lo) (hlh : lo < hi) {s : ℝ} (s1 : (lo : ℝ) ≤ s)
    (s2 : s ≤ (hi : ℝ)) :
    ∃ i, i < (strips paperCtx lo hi).size - 1 ∧ ∃ a b,
      (strips paperCtx lo hi)[i]! = a ∧ (strips paperCtx lo hi)[i + 1]! = b ∧
      lo ≤ a ∧ a < b ∧ b ≤ hi ∧ (a : ℝ) ≤ s ∧ s ≤ (b : ℝ) ∧ NoBreak a b := by
  obtain ⟨k, hk, H⟩ := strips_core h0 hlh s1 s2 (strips paperCtx lo hi).toList
    (by rw [strips_eq]; exact Sort.qsort_int_sorted _) (mem_strips lo hi)
  have hk' : k + 1 < (strips paperCtx lo hi).size := by simpa using hk
  refine ⟨k, by omega, _, _, ?_, ?_, H⟩
  · rw [getElem!_pos _ k (by omega)]; simp
  · rw [getElem!_pos _ (k + 1) hk']; simp

/-- `verifyLaw` covers all spends and phases by tested cells (integer units). -/
theorem verifyLaw_cov {law : Law} (h0 : 0 ≤ law.lo) (hlh : law.lo < law.hi)
    (hv : verifyLaw paperCtx law = true) {s p : ℝ} (s1 : (law.lo : ℝ) ≤ s)
    (s2 : s ≤ (law.hi : ℝ)) (p1 : 0 ≤ p) (p2 : p ≤ (kn 11 : ℝ)) :
    Cov law law.lo law.hi s p := by
  obtain ⟨i, hi, a, b, ea, eb, g1, g2, g3, g4, g5, g6⟩ := strips_sound h0 hlh s1 s2
  unfold verifyLaw at hv
  dsimp only at hv
  have hv := List.all_eq_true.mp hv i (List.mem_range.mpr hi)
  rw [ea, eb] at hv
  have hne : (a == b) = false := by simpa using g2.ne
  rw [hne, Bool.false_or] at hv
  obtain ⟨R1, R2⟩ := phaseRows_sound (h0.trans g1) g2 g6
  obtain ⟨r, hr, q1, q2⟩ := R2 s p g4 g5 p1 p2
  exact (verify_sound 64 a b _ g2 R1 hv r hr s p g4 g5 q1 q2).mono g1 g3

/-! ## Conversion to rational cells -/

theorem qR_le {x y : Int} : qR x ≤ qR y ↔ x ≤ y := by
  unfold qR
  rw [div_le_div_iff_of_pos_right (by norm_num)]
  exact_mod_cast Iff.rfl

theorem qE_eq (x : Int) : qE x = qR (1024 * x) := by
  unfold qE qR; push_cast; ring

theorem qR_add (x y : Int) : qR x + qR y = qR (x + y) := by
  unfold qR; push_cast; ring

theorem qR_top : (7 / 2 : ℚ) = qR (kn 11) := by rw [kn_top]; norm_num [qR]

theorem qR_zero : (0 : ℚ) = qR 0 := by norm_num [qR]

theorem qR_min (x y : Int) : min (qR x) (qR y) = qR (min x y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (qR_le.mpr h)]
  · rw [min_eq_right h, min_eq_right (qR_le.mpr h)]

theorem phaseQ_evalQ (ph : Phase) (T : Int) : (phaseQ ph).evalQ (qE T) = qR (ph.at T) := by
  unfold phaseQ PhaseQ.evalQ qE qR Phase.at
  push_cast; ring

theorem knot_lo (m : ℕ) (hm : m < 11) : exposureKnotsQ (Fin.castSucc ⟨m, hm⟩) = qR (kn m) :=
  (kn_Q (Fin.castSucc ⟨m, hm⟩)).symm

theorem knot_hi (m : ℕ) (hm : m < 11) : exposureKnotsQ (Fin.succ ⟨m, hm⟩) = qR (kn (m + 1)) :=
  (kn_Q (Fin.succ ⟨m, hm⟩)).symm

theorem stripOK_cell {a b : Int} {l h : Phase} (hab : a < b) (H : BandOK a b l h) :
    StripOK (cellQ a b l h) := by
  obtain ⟨o, ⟨m, hm, i⟩, u⟩ := H
  have tE : ∀ k : Fin 2, ∃ T, (a ≤ T ∧ T ≤ b) ∧ (cellQ a b l h).tEnd k = qE T := by
    intro k
    fin_cases k
    · exact ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
    · exact ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩
  have qC : ∀ k r : Fin 2, ∃ T x, (a ≤ T ∧ T ≤ b) ∧ (cellQ a b l h).tEnd k = qE T ∧
      (cellQ a b l h).qCorner k r = qR x ∧ l.at T ≤ x ∧ x ≤ h.at T := by
    intro k r
    obtain ⟨T, hT, e⟩ := tE k
    have := o T hT.1 hT.2
    unfold CellQ.qCorner
    rw [e]
    fin_cases r
    · exact ⟨T, l.at T, hT, rfl, phaseQ_evalQ l T, le_rfl, this⟩
    · exact ⟨T, h.at T, hT, rfl, phaseQ_evalQ h T, this, le_rfl⟩
  refine ⟨?_, ?_, ?_, ⟨⟨m, hm⟩, ?_⟩, ?_, ?_⟩
  · change qE a < qE b
    unfold qE
    rw [div_lt_div_iff_of_pos_right (by norm_num)]
    exact_mod_cast hab
  · intro k
    obtain ⟨T, hT, e⟩ := tE k
    rw [e]
    change (phaseQ l).evalQ _ ≤ (phaseQ h).evalQ _
    rw [phaseQ_evalQ, phaseQ_evalQ, qR_le]
    exact o T hT.1 hT.2
  · intro k r
    obtain ⟨T, x, hT, -, e, x1, x2⟩ := qC k r
    have := i T hT.1 hT.2
    have := kn_nonneg (j := m) (by omega)
    have := kn_le_top (j := m + 1) (by omega)
    rw [e, qR_top, qR_zero, qR_le, qR_le]
    omega
  · intro k r
    obtain ⟨T, x, hT, -, e, x1, x2⟩ := qC k r
    have := i T hT.1 hT.2
    rw [e, knot_lo, knot_hi, qR_le, qR_le]
    omega
  · rcases u with u | ⟨m', hm', u⟩
    · refine ⟨⟨10, by norm_num⟩, fun k r => ?_⟩
      obtain ⟨T, x, hT, e', e, x1, x2⟩ := qC k r
      have := u T hT.1 hT.2
      have := kn_le_top (j := 10) (by norm_num)
      rw [e, e', qE_eq, qR_add, qR_top, qR_min, knot_lo, knot_hi, qR_le, qR_le]
      change _ ∧ _ ≤ kn 11
      omega
    · refine ⟨⟨m', hm'⟩, fun k r => ?_⟩
      obtain ⟨T, x, hT, e', e, x1, x2⟩ := qC k r
      have := u T hT.1 hT.2
      have := kn_le_top (j := m' + 1) (by omega)
      have := kn_le_top (j := m') (by omega)
      rw [e, e', qE_eq, qR_add, qR_top, qR_min, knot_lo, knot_hi, qR_le, qR_le]
      omega
  · rcases u with u | ⟨m', hm', u⟩
    · refine .inr fun k r => ?_
      obtain ⟨T, x, hT, e', e, x1, x2⟩ := qC k r
      have := u T hT.1 hT.2
      rw [e, e', qE_eq, qR_add, qR_top, qR_le]
      omega
    · refine .inl fun k r => ?_
      obtain ⟨T, x, hT, e', e, x1, x2⟩ := qC k r
      have := u T hT.1 hT.2
      have := kn_le_top (j := m' + 1) (by omega)
      rw [e, e', qE_eq, qR_add, qR_top, qR_le]
      omega

/-! ## The final coefficient tests -/

theorem mul_le (x y : Int) : qD (mul x y) ≤ qD x * qD y := by
  have h : ((mul x y : Int) : ℚ) ≤ (x * y : Int) / (D : Int) := by
    unfold mul
    rw [le_div_iff₀ (by norm_num [D])]
    exact_mod_cast Int.ediv_mul_le _ (by norm_num [D])
  unfold qD
  rw [div_mul_div_comm, ← div_div, ← Int.cast_mul]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa [D] using h

/-- The port's dual value is a lower bound of the rational one. -/
theorem value_le (z : Dual) (l u : Int) :
    qD (z.value l u) ≤ dualVal (qD z.a, qD z.b, qD z.c) (qD l) (qD u) := by
  have e : qD (z.value l u) = qD z.a + qD (mul z.b l) + qD (mul z.c u) := by
    unfold Dual.value qD; push_cast; ring
  rw [e]
  exact add_le_add (add_le_add le_rfl (mul_le _ _)) (mul_le _ _)

theorem ite_le_ite_right {c : Prop} [Decidable c] {x y : ℚ} (h : x ≤ y) :
    (if c then x else 0) ≤ if c then y else 0 := by
  split_ifs
  · exact h
  · exact le_rfl

theorem qD_nonneg {x : Int} (h : 0 ≤ x) : 0 ≤ qD x := by
  unfold qD; positivity

theorem qD_add (x y : Int) : qD (x + y) = qD x + qD y := by
  unfold qD; push_cast; ring

/-- `facePass`, `crossPass` give the Bernstein coefficient test of the cell. -/
theorem cellPass_of {x y : Face} (h1 : facePass x = true) (h2 : facePass y = true)
    (h3 : crossPass x y = true) : CellPass (faceQ x) (faceQ y) := by
  simp [facePass, Std.Range.forIn_eq_forIn_range', Std.Range.size, List.range', rd, Face.lAt,
    Face.uAt] at h1 h2
  simp [crossPass, Std.Range.forIn_eq_forIn_range', Std.Range.size, List.range', rd, Face.lAt,
    Face.uAt] at h3
  intro k' j'
  have V : ∀ (k : Fin 4) (i j r : Fin 2),
      qD (((if j = 0 then x else y).z[k.val]!).value ((if r = 0 then x else y).lAt i.val)
        ((if r = 0 then x else y).uAt i.val)) ≤
        dualVal ((if j = 0 then faceQ x else faceQ y).dual k)
          ((if r = 0 then faceQ x else faceQ y).l i) ((if r = 0 then faceQ x else faceQ y).u i) := by
    intro k i j r
    have e : ∀ c : Fin 2, (if c = 0 then faceQ x else faceQ y) = faceQ (if c = 0 then x else y) :=
      fun c => by split_ifs <;> rfl
    rw [e, e]
    exact value_le _ _ _
  refine le_trans ?_ (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ =>
      ite_le_ite_right (c := (k : ℕ) + (i : ℕ) = (k' : ℕ) ∧ (j : ℕ) + (r : ℕ) = (j' : ℕ))
        (V k i j r))
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5⟩ := h2
  obtain ⟨c1, c2, c3, c4, c5⟩ := h3
  replace a1 := qD_nonneg a1
  replace a2 := qD_nonneg a2
  replace a3 := qD_nonneg a3
  replace a4 := qD_nonneg a4
  replace a5 := qD_nonneg a5
  replace b1 := qD_nonneg b1
  replace b2 := qD_nonneg b2
  replace b3 := qD_nonneg b3
  replace b4 := qD_nonneg b4
  replace b5 := qD_nonneg b5
  replace c1 := qD_nonneg c1
  replace c2 := qD_nonneg c2
  replace c3 := qD_nonneg c3
  replace c4 := qD_nonneg c4
  replace c5 := qD_nonneg c5
  simp only [qD_add] at a2 a3 a4 b2 b3 b4 c1 c2 c3 c4 c5
  fin_cases k' <;> fin_cases j' <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_two, Face.lAt, Face.uAt] <;> linarith

end Verify

open Verify

theorem verifyLaw_sound {law : Law} {r : List (Int × Int)} (hF : LawFacts law r)
    (hEval : ∀ (a b : Int) (ph : Phase) (faces : Array Face), law.lo ≤ a → a < b → b ≤ law.hi →
      evaluate paperCtx law a b ph = some faces →
      faces.size = law.J ∧ ∀ c < law.J, ∀ C : CellQ, C.a = qE a → C.b = qE b →
        FaceValid gammaChk paperCostTable (lawQ law r) (arcsQ law) (missingQ law) c C (phaseQ ph)
          (faceQ faces[c]!))
    (hv : verifyLaw paperCtx law = true) :
    ∀ t : ℝ, ((lawQ law r).lo : ℝ) ≤ t → t ≤ ((lawQ law r).hi : ℝ) →
      ∀ q : ℝ, 0 ≤ q → q ≤ 7 / 2 →
        ∃ C : CellQ, (lawQ law r).lo ≤ C.a ∧ C.b ≤ (lawQ law r).hi ∧ StripOK C ∧
          (C.a : ℝ) ≤ t ∧ t ≤ (C.b : ℝ) ∧ C.lo.eval t ≤ q ∧ q ≤ C.hi.eval t ∧
          ∀ c < law.J, ∃ F0 F1 : FaceQ,
            FaceValid gammaChk paperCostTable (lawQ law r) (arcsQ law) (missingQ law) c C C.lo F0 ∧
            FaceValid gammaChk paperCostTable (lawQ law r) (arcsQ law) (missingQ law) c C C.hi F1 ∧
            CellPass F0 F1 := by
  intro t t1 t2 q q1 q2
  have cE : ∀ x : Int, ((qE x : ℚ) : ℝ) = (x : ℝ) / 100000000 := fun x => by
    unfold qE; push_cast; ring
  have t1 : (law.lo : ℝ) / 100000000 ≤ t := by rw [← cE]; exact t1
  have t2 : t ≤ (law.hi : ℝ) / 100000000 := by rw [← cE]; exact t2
  obtain ⟨a, b, l, h, c1, c2, c3, hB, s1, s2, p1, p2, x, y, hx, hy, hd⟩ :=
    verifyLaw_cov (s := t * 100000000) (p := q * 102400000000) hF.lo_nonneg hF.lo_lt_hi hv
      (by linarith) (by linarith) (by positivity) (by rw [kn_top]; push_cast; linarith)
  have ev : ∀ ph : Phase, (phaseQ ph).eval t = lv ph (t * 100000000) / 102400000000 := by
    intro ph
    unfold phaseQ PhaseQ.eval lv qR
    push_cast; ring
  have qEm : ∀ {x y : Int}, x ≤ y → qE x ≤ qE y := fun h => by
    unfold qE
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast h
  refine ⟨cellQ a b l h, qEm c1, qEm c3, stripOK_cell c2 hB, ?_, ?_, ?_, ?_, ?_⟩
  · change ((qE a : ℚ) : ℝ) ≤ t
    rw [cE]; linarith
  · change t ≤ ((qE b : ℚ) : ℝ)
    rw [cE]; linarith
  · change (phaseQ l).eval t ≤ q
    rw [ev]; linarith
  · change q ≤ (phaseQ h).eval t
    rw [ev]; linarith
  · intro c hc
    obtain ⟨d1, d2, d3⟩ := hd c hc
    exact ⟨faceQ x[c]!, faceQ y[c]!, (hEval a b l x c1 c2 c3 hx).2 c hc _ rfl rfl,
      (hEval a b h y c1 c2 c3 hy).2 c hc _ rfl rfl, cellPass_of d1 d2 d3⟩

end UL.Proof_clm_v5
