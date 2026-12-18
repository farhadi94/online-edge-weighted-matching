import UL.Proof.clm_v5.SoundBridge
import UL.Proof.clm_v5.SoundCell
set_option autoImplicit false

/-!
# Soundness of the port of `Law::build`

Main results (namespace `UL.Proof_clm_v5`):
* `buildLaw_sound`: `buildLaw … = some law` gives `LawFacts` and `ArcsValid` for the arcs of `law`
  *together with the light arcs that `Law::build` dropped* (`extra`), with the missing masses reduced
  accordingly.  `ArcsValid` for the kept arcs alone is false in general: the split of a path between
  two knots preserves the barycenter only if both knots are kept.
* `FaceValid.extend`: validity of a face for the kept arcs implies validity for kept + dropped arcs
  (each arc score is at least `-3`).
* `lawCert_of_buildLaw`: hence a cell cover stated with exactly `arcsQ law`, `missingQ law`
  gives `LawCert`.

The only hypothesis is the table bound `ProbOK` (proved in `BridgeProb.lean` as `probAt_sound`).
-/

section BBComb

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check
open Finset

namespace Build

/-! ## Mixed radix -/

def place (m : ℕ → ℕ) (l : ℕ) : ℕ := ∏ i ∈ range l, (m i + 1)
def dig (m : ℕ → ℕ) (i l : ℕ) : ℕ := i / place m l % (m l + 1)

theorem place_succ (m : ℕ → ℕ) (l : ℕ) : place m (l + 1) = place m l * (m l + 1) := by
  simp [place, prod_range_succ]

theorem place_zero (m : ℕ → ℕ) : place m 0 = 1 := by simp [place]

theorem place_pos (m : ℕ → ℕ) (l : ℕ) : 0 < place m l :=
  prod_pos fun _ _ => Nat.succ_pos _

theorem place_dvd (m : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : place m a ∣ place m b :=
  prod_dvd_prod_of_subset _ _ _ (range_mono h)

theorem dig_le (m : ℕ → ℕ) (i l : ℕ) : dig m i l ≤ m l :=
  Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _))

def enc (m k : ℕ → ℕ) (g : ℕ) : ℕ := ∑ l ∈ range g, k l * place m l

theorem enc_lt (m k : ℕ → ℕ) (g : ℕ) (h : ∀ l < g, k l ≤ m l) : enc m k g < place m g := by
  induction g with
  | zero => simp [enc, place]
  | succ g ih =>
    have h1 := ih fun l hl => h l (by omega)
    have h2 := h g (by omega)
    rw [place_succ, enc, sum_range_succ]
    change enc m k g + _ < _
    have : k g * place m g ≤ m g * place m g := Nat.mul_le_mul_right _ h2
    nlinarith

theorem enc_mod (m k : ℕ → ℕ) (g : ℕ) (h : ∀ l < g, k l ≤ m l) {a : ℕ} (ha : a ≤ g) :
    enc m k g % place m a = enc m k a := by
  induction g, ha using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (enc_lt m k a h)
  | succ g hg ih =>
    rw [enc, sum_range_succ, ← ih fun l hl => h l (by omega)]
    obtain ⟨c, hc⟩ := place_dvd m hg
    change (enc m k g + _) % _ = _
    rw [hc, show k g * (place m a * c) = place m a * (k g * c) by ring, Nat.add_mul_mod_self_left]

theorem dig_enc (m k : ℕ → ℕ) (g : ℕ) (h : ∀ l < g, k l ≤ m l) {l : ℕ} (hl : l < g) :
    dig m (enc m k g) l = k l := by
  rw [dig, ← Nat.mod_mul_right_div_self, ← place_succ, enc_mod m k g h (by omega : l + 1 ≤ g),
    enc, sum_range_succ]
  change (enc m k l + _) / _ = _
  rw [Nat.add_mul_div_right _ _ (place_pos m l), Nat.div_eq_of_lt
    (enc_lt m k l fun a ha => h a (by omega)), zero_add]

theorem enc_dig (m : ℕ → ℕ) (g i : ℕ) : enc m (dig m i) g = i % place m g := by
  induction g with
  | zero => simp [enc, place, Nat.mod_one]
  | succ g ih =>
    rw [enc, sum_range_succ, place_succ, Nat.mod_mul]
    change enc m (dig m i) g + _ = _
    rw [ih, dig, mul_comm]

theorem dig_sub (m : ℕ → ℕ) {i l : ℕ} (h : dig m i l ≠ 0) :
    place m l ≤ i ∧ dig m (i - place m l) l = dig m i l - 1 := by
  have hp := place_pos m l
  have h1 : i / place m l ≠ 0 := fun h0 => h (by simp [dig, h0])
  have h2 : place m l ≤ i := by
    by_contra hc
    exact h1 (Nat.div_eq_of_lt (by omega))
  refine ⟨h2, ?_⟩
  have h3 : (i - place m l) / place m l = i / place m l - 1 := by
    have := Nat.sub_mul_div i (place m l) 1
    simpa using this
  unfold dig at *
  rw [h3]
  generalize i / place m l = q at *
  have e := Nat.div_add_mod q (m l + 1)
  have e2 := Nat.mod_lt q (Nat.succ_pos (m l))
  conv_lhs => rw [← e]
  have h5 : 1 ≤ q % (m l + 1) := Nat.one_le_iff_ne_zero.mpr h
  rw [Nat.add_sub_assoc h5, Nat.mul_add_mod, Nat.mod_eq_of_lt (by change _ < _ at e2; simp only [Nat.succ_eq_add_one] at e2; omega)]

/-! ## Compositions of predecessor sets -/

section Comp
variable {n : ℕ} (g : ℕ) (cl : Fin n → ℕ)

def cnt (S : Finset (Fin n)) (l : ℕ) : ℕ := (S.filter fun j => cl j = l).card
def mult (l : ℕ) : ℕ := cnt cl univ l
def idx (S : Finset (Fin n)) : ℕ := enc (mult cl) (cnt cl S) g
def fib (i : ℕ) : Finset (Finset (Fin n)) := univ.filter fun S => idx g cl S = i
noncomputable def HH (i : ℕ) : ℝ := ∑ S ∈ fib g cl i, (1 : ℝ) / (n.choose S.card : ℝ)
def tot (i : ℕ) : ℕ := ∑ l ∈ range g, dig (mult cl) i l

variable {g cl}

theorem cnt_le (S : Finset (Fin n)) (l : ℕ) : cnt cl S l ≤ mult cl l :=
  card_le_card (filter_subset_filter _ (subset_univ _))

theorem sum_cnt (hcl : ∀ j, cl j < g) (S : Finset (Fin n)) : ∑ l ∈ range g, cnt cl S l = S.card :=
  (card_eq_sum_card_fiberwise fun j _ => by simpa using hcl j).symm

theorem idx_lt (S : Finset (Fin n)) : idx g cl S < place (mult cl) g :=
  enc_lt _ _ _ fun l _ => cnt_le S l

theorem dig_idx (S : Finset (Fin n)) {l : ℕ} (hl : l < g) : dig (mult cl) (idx g cl S) l = cnt cl S l :=
  dig_enc _ _ _ (fun l _ => cnt_le S l) hl

theorem tot_idx (hcl : ∀ j, cl j < g) (S : Finset (Fin n)) : tot g cl (idx g cl S) = S.card := by
  rw [← sum_cnt hcl S]
  exact sum_congr rfl fun l hl => dig_idx S (mem_range.mp hl)

theorem tot_le (hcl : ∀ j, cl j < g) (i : ℕ) : tot g cl i ≤ n := by
  have := sum_cnt hcl (univ : Finset (Fin n))
  rw [card_univ, Fintype.card_fin] at this
  exact (sum_le_sum fun l _ => dig_le _ _ _).trans this.le

theorem mem_fib {i : ℕ} {S : Finset (Fin n)} : S ∈ fib g cl i ↔ idx g cl S = i := by simp [fib]

theorem cnt_insert {S : Finset (Fin n)} {x : Fin n} (hx : x ∉ S) (l : ℕ) :
    cnt cl (insert x S) l = cnt cl S l + if l = cl x then 1 else 0 := by
  unfold cnt
  rw [filter_insert]
  by_cases h : cl x = l
  · subst h
    rw [if_pos rfl, card_insert_of_notMem (by simp [hx]), if_pos rfl]
  · simp [h, Ne.symm h]

theorem idx_insert (hcl : ∀ j, cl j < g) {S : Finset (Fin n)} {x : Fin n} (hx : x ∉ S) :
    idx g cl (insert x S) = idx g cl S + place (mult cl) (cl x) := by
  unfold idx enc
  simp_rw [cnt_insert hx, add_mul, sum_add_distrib]
  congr 1
  rw [sum_eq_single (cl x)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (mem_range.mpr (hcl x)) h

/-- Double counting of pairs `(S, x ∈ S ∩ G_l)` and `(S \ x, x)`. -/
theorem double_count (hcl : ∀ j, cl j < g) (i l : ℕ) (hp : place (mult cl) l ≤ i) (f : ℕ → ℝ) :
    ∑ S ∈ fib g cl i, (cnt cl S l : ℝ) * f S.card =
      ∑ S ∈ fib g cl (i - place (mult cl) l), ((mult cl l : ℝ) - cnt cl S l) * f (S.card + 1) := by
  have h1 : ∀ S : Finset (Fin n), (cnt cl S l : ℝ) * f S.card =
      ∑ x ∈ S.filter (fun j => cl j = l), f S.card := by
    intro S; rw [sum_const, nsmul_eq_mul]; rfl
  have h2 : ∀ S : Finset (Fin n), ((mult cl l : ℝ) - cnt cl S l) * f (S.card + 1) =
      ∑ x ∈ Sᶜ.filter (fun j => cl j = l), f (S.card + 1) := by
    intro S
    rw [sum_const, nsmul_eq_mul]
    congr 1
    have : mult cl l = cnt cl S l + (Sᶜ.filter (fun j => cl j = l)).card := by
      unfold mult cnt
      rw [← card_union_of_disjoint, ← filter_union, union_compl]
      exact disjoint_filter_filter disjoint_compl_right
    rw [this]; push_cast; ring
  simp_rw [h1, h2]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩) (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, x⟩ h
    simp only [mem_sigma, mem_fib, mem_filter, mem_compl] at h ⊢
    obtain ⟨hS, hx, hl⟩ := h
    have := idx_insert hcl (notMem_erase x S)
    rw [insert_erase hx, hl, hS] at this
    refine ⟨by omega, notMem_erase x S, hl⟩
  · rintro ⟨S, x⟩ h
    simp only [mem_sigma, mem_fib, mem_filter, mem_compl] at h ⊢
    obtain ⟨hS, hx, hl⟩ := h
    have := idx_insert hcl hx
    rw [hl, hS] at this
    exact ⟨by omega, mem_insert_self _ _, hl⟩
  · rintro ⟨S, x⟩ h
    simp only [mem_sigma, mem_filter] at h
    simp [insert_erase h.2.1]
  · rintro ⟨S, x⟩ h
    simp only [mem_sigma, mem_filter, mem_compl] at h
    simp [erase_insert h.2.1]
  · rintro ⟨S, x⟩ h
    simp only [mem_sigma, mem_filter] at h
    simp [card_erase_add_one h.2.1]

theorem cnt_fib {i l : ℕ} (hl : l < g) {S : Finset (Fin n)} (hS : S ∈ fib g cl i) :
    cnt cl S l = dig (mult cl) i l := by
  rw [← mem_fib.mp hS, dig_idx S hl]

theorem card_fib (hcl : ∀ j, cl j < g) {i : ℕ} {S : Finset (Fin n)} (hS : S ∈ fib g cl i) :
    S.card = tot g cl i := by
  rw [← mem_fib.mp hS, tot_idx hcl S]

theorem HH_eq (hcl : ∀ j, cl j < g) (i : ℕ) :
    HH g cl i = (fib g cl i).card / (n.choose (tot g cl i) : ℝ) := by
  unfold HH
  rw [sum_congr rfl fun S hS => by rw [card_fib hcl hS], sum_const, nsmul_eq_mul]
  ring

theorem HH_nonneg (i : ℕ) : 0 ≤ HH g cl i := sum_nonneg fun _ _ => by positivity

theorem HH_zero : 1 ≤ HH g cl 0 := by
  have h : (∅ : Finset (Fin n)) ∈ fib g cl 0 := by
    rw [mem_fib]; simp [idx, enc, cnt]
  have := single_le_sum (f := fun S : Finset (Fin n) => (1 : ℝ) / (n.choose S.card : ℝ))
    (fun _ _ => by positivity) h
  simpa [HH] using this

/-- The recursion for the composition probabilities. -/
theorem HH_rec (hcl : ∀ j, cl j < g) {i : ℕ} (hi : i < place (mult cl) g) (h0 : i ≠ 0) :
    ∑ l ∈ range g, (if dig (mult cl) i l ≠ 0 then
      HH g cl (i - place (mult cl) l) *
        (((mult cl l : ℝ) - dig (mult cl) i l + 1) / ((n : ℝ) - tot g cl i + 1)) else 0) =
      HH g cl i := by
  obtain ⟨j, hj⟩ : ∃ j, j = tot g cl i := ⟨_, rfl⟩
  rw [← hj]
  have hj0 : j ≠ 0 := by
    intro h
    have h1 := enc_dig (mult cl) g i
    rw [Nat.mod_eq_of_lt hi] at h1
    apply h0
    rw [← h1]
    have h2 : ∑ l ∈ range g, dig (mult cl) i l = 0 := hj.symm.trans h
    exact sum_eq_zero fun l hl => by
      rw [(sum_eq_zero_iff.mp h2) l hl, zero_mul]
  have hjn : j ≤ n := hj ▸ tot_le hcl i
  have hcf : ∀ S ∈ fib g cl i, S.card = j := fun S hS => (card_fib hcl hS).trans hj.symm
  have hC : ((n.choose (j - 1) : ℕ) : ℝ) * ((n : ℝ) - j + 1) = (n.choose j : ℝ) * j := by
    obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [hj'] at hjn ⊢
    have := Nat.choose_succ_right_eq n j'
    have h3 : ((n - j' : ℕ) : ℝ) = (n : ℝ) - j' := Nat.cast_sub (by omega)
    have h4 : ((n.choose (j' + 1) * (j' + 1) : ℕ) : ℝ) = ((n.choose j' * (n - j') : ℕ) : ℝ) := by
      rw [this]
    push_cast [h3] at h4 ⊢
    rw [h4]; ring
  have hCj : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hjn
  have hCj1 : (0 : ℝ) < n.choose (j - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have hnj : (0 : ℝ) < (n : ℝ) - j + 1 := by
    have : (j : ℝ) ≤ n := by exact_mod_cast hjn
    linarith
  have hjpos : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj0
  have key : ∀ l ∈ range g, (if dig (mult cl) i l ≠ 0 then
      HH g cl (i - place (mult cl) l) *
        (((mult cl l : ℝ) - dig (mult cl) i l + 1) / ((n : ℝ) - j + 1)) else 0) =
      ∑ S ∈ fib g cl i, (cnt cl S l : ℝ) * (1 / ((n.choose j : ℝ) * j)) := by
    intro l hl
    have hl' := mem_range.mp hl
    split_ifs with hd
    · obtain ⟨hp, hd1⟩ := dig_sub _ hd
      have e1 : ∑ S ∈ fib g cl i, (cnt cl S l : ℝ) * (1 / ((n.choose j : ℝ) * j)) =
          ∑ S ∈ fib g cl i, (cnt cl S l : ℝ) * (fun c : ℕ => 1 / ((n.choose c : ℝ) * c)) S.card :=
        sum_congr rfl fun S hS => by simp only [hcf S hS]
      rw [e1, double_count hcl i l hp fun c => 1 / ((n.choose c : ℝ) * c), HH, sum_mul]
      refine sum_congr rfl fun S hS => ?_
      have hc : cnt cl S l = dig (mult cl) i l - 1 := by rw [cnt_fib hl' hS, hd1]
      have hlt : cnt cl S l < mult cl l := by
        have := dig_le (mult cl) i l
        omega
      obtain ⟨x, hx, hxl⟩ : ∃ x, x ∉ S ∧ cl x = l := by
        by_contra hcon
        push_neg at hcon
        have : mult cl l ≤ cnt cl S l := by
          unfold mult cnt
          refine card_le_card fun x hx => ?_
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          exact ⟨by_contra fun h => hcon x h hx, hx⟩
        omega
      have hcard : S.card + 1 = j := by
        rw [← card_insert_of_notMem hx]
        apply hcf
        rw [mem_fib, idx_insert hcl hx, hxl, mem_fib.mp hS]
        omega
      simp only [hcard]
      rw [show S.card = j - 1 by omega, hc, Nat.cast_sub (by omega), ← hC]
      push_cast
      field_simp
      ring
    · push_neg at hd
      symm
      exact sum_eq_zero fun S hS => by rw [cnt_fib hl' hS, hd]; simp
  rw [sum_congr rfl key, sum_comm, HH]
  refine sum_congr rfl fun S hS => ?_
  rw [← sum_mul, ← Nat.cast_sum, sum_cnt hcl, hcf S hS]
  field_simp

theorem swap_count (i : ℕ) {a b : Fin n} (h : cl a = cl b) :
    ((fib g cl i).filter (fun S => a ∈ S)).card = ((fib g cl i).filter (fun S => b ∈ S)).card := by
  have hcl : ∀ x, cl (Equiv.swap a b x) = cl x := by
    intro x
    rcases eq_or_ne x a with rfl | ha
    · simp [h]
    rcases eq_or_ne x b with rfl | hb
    · simp [h]
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  have hc : ∀ (S : Finset (Fin n)) l, cnt cl (S.map (Equiv.swap a b).toEmbedding) l = cnt cl S l := by
    intro S l
    unfold cnt
    rw [filter_map, card_map]
    congr 1
    ext x; simp [hcl]
  have hi : ∀ S : Finset (Fin n), idx g cl (S.map (Equiv.swap a b).toEmbedding) = idx g cl S := by
    intro S; unfold idx enc; simp [hc]
  refine card_bij' (fun S _ => S.map (Equiv.swap a b).toEmbedding)
    (fun S _ => S.map (Equiv.swap a b).toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_fib, hi, mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right] at hS ⊢
    exact hS
  · intro S hS
    simp only [mem_filter, mem_fib, hi, mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_left] at hS ⊢
    exact hS
  · intro S _
    ext x; simp [mem_map_equiv]
  · intro S _
    ext x; simp [mem_map_equiv]

theorem member_count (hcl : ∀ j, cl j < g) (i : ℕ) (a : Fin n) :
    (((fib g cl i).filter (fun S => a ∈ S)).card : ℝ) * mult cl (cl a) =
      dig (mult cl) i (cl a) * (fib g cl i).card := by
  have h1 : ∑ b ∈ univ.filter (fun b => cl b = cl a), (((fib g cl i).filter (fun S => b ∈ S)).card : ℝ)
      = (((fib g cl i).filter (fun S => a ∈ S)).card : ℝ) * mult cl (cl a) := by
    rw [sum_congr rfl fun b hb => by rw [swap_count i (mem_filter.mp hb).2], sum_const, nsmul_eq_mul,
      mul_comm]
    rfl
  rw [← h1]
  simp_rw [card_filter, Nat.cast_sum]
  rw [sum_comm]
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun S hS => ?_
  rw [← cnt_fib (hcl a) hS, cnt, ← Nat.cast_sum, ← card_filter, filter_filter]
  congr 2
  ext x; simp [and_comm]
end Comp

end Build
end UL.Proof_clm_v5

end BBComb

section BBMass

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check
open Finset

/-- The position-mass table hypothesis (proved by a sibling file BridgeProb.lean as `probAt_sound`). -/
def ProbOK : Prop := ∀ (n j k : ℕ) (hj : j ≤ n) (hn : n ≤ 370) (hk : k < 4),
    0 ≤ paperCtx.probAt n j k ∧
    ((paperCtx.probAt n j k : ℤ) : ℝ) ≤ (2 : ℝ) ^ 54 *
      ∫ θ in keyCutPoint (⟨k, hk⟩ : Fin 4).castSucc..keyCutPoint (⟨k, hk⟩ : Fin 4).succ,
        (n.choose j : ℝ) * θ ^ j * (1 - θ) ^ (n - j)

namespace Build

noncomputable def II (a b : ℕ) (τ : Fin 4) : ℝ :=
  ∫ θ in keyCutPoint τ.castSucc..keyCutPoint τ.succ, θ ^ a * (1 - θ) ^ b

theorem cut_le (τ : Fin 4) : 0 ≤ keyCutPoint τ.castSucc ∧ keyCutPoint τ.castSucc ≤ keyCutPoint τ.succ ∧
    keyCutPoint τ.succ ≤ 1 := by
  fin_cases τ <;> simp [keyCutPoint] <;> norm_num

theorem II_nonneg (a b : ℕ) (τ : Fin 4) : 0 ≤ II a b τ := by
  obtain ⟨h0, h1, h2⟩ := cut_le τ
  refine intervalIntegral.integral_nonneg h1 fun θ hθ => ?_
  have : 0 ≤ θ := h0.trans hθ.1
  have : 0 ≤ 1 - θ := by linarith [hθ.2]
  positivity

theorem probOK_II (hprob : ProbOK) {n j : ℕ} (hj : j ≤ n) (hn : n ≤ 370) (τ : Fin 4) :
    0 ≤ paperCtx.probAt n j τ ∧
    ((paperCtx.probAt n j τ : ℤ) : ℝ) ≤ (2 : ℝ) ^ 54 * ((n.choose j : ℝ) * II j (n - j) τ) := by
  obtain ⟨h1, h2⟩ := hprob n j τ hj hn τ.isLt
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  rfl

theorem trueMass_some {n : ℕ} (a : Fin n) (S : Finset (Fin n)) (τ : Fin 4) (e : Fin 2) :
    trueMass n (some a) S τ e =
      if e = (if a ∈ S then 1 else 0) then II S.card (n - S.card) τ else 0 := by
  unfold trueMass bitFactor II
  simp only
  split_ifs <;> simp

theorem trueMass_none_one {n : ℕ} (S : Finset (Fin n)) (τ : Fin 4) :
    trueMass n none S τ 1 = II (S.card + 1) (n - S.card) τ := by
  unfold trueMass bitFactor II
  congr 1; ext θ; simp; ring

theorem trueMass_none_zero {n : ℕ} (S : Finset (Fin n)) (τ : Fin 4) :
    trueMass n none S τ 0 = II S.card (n - S.card + 1) τ := by
  unfold trueMass bitFactor II
  congr 1; ext θ; simp; ring

theorem trueMass_nonneg {n : ℕ} (β : Option (Fin n)) (S : Finset (Fin n)) (τ : Fin 4) (e : Fin 2) :
    0 ≤ trueMass n β S τ e := by
  rcases β with _ | a
  · fin_cases e
    · exact (trueMass_none_zero S τ).symm ▸ II_nonneg _ _ _
    · exact (trueMass_none_one S τ).symm ▸ II_nonneg _ _ _
  · rw [trueMass_some]; split_ifs
    all_goals first | exact II_nonneg _ _ _ | exact le_rfl

theorem idiv_le {a b : Int} (hb : 0 < b) : ((a / b : Int) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem floor_mul_div {p s a b : Int} {x y : ℝ} (hb : 0 < b) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hx : (p : ℝ) ≤ (2 : ℝ) ^ 54 * x) (hy : (s : ℝ) ≤ (2 : ℝ) ^ 54 * y) :
    0 ≤ p * s / W * a / b ∧ ((p * s / W * a / b : Int) : ℝ) ≤ (2 : ℝ) ^ 54 * (x * y * (a / b)) := by
  have hW : (0 : Int) < W := by decide
  have hWr : ((W : Int) : ℝ) = (2 : ℝ) ^ 54 := by norm_num [W]
  have h0 : 0 ≤ p * s / W := Int.ediv_nonneg (mul_nonneg hp hs) hW.le
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have har : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hpr : (0 : ℝ) ≤ p := by exact_mod_cast hp
  have hsr : (0 : ℝ) ≤ s := by exact_mod_cast hs
  refine ⟨Int.ediv_nonneg (mul_nonneg h0 ha) hb.le, ?_⟩
  have h1 : ((p * s / W : Int) : ℝ) ≤ (p : ℝ) * s / (2 : ℝ) ^ 54 := by
    have := idiv_le (a := p * s) hW
    rw [hWr] at this; push_cast at this; exact this
  have h2 : (p : ℝ) * s / (2 : ℝ) ^ 54 ≤ (2 : ℝ) ^ 54 * (x * y) := by
    rw [div_le_iff₀ (by positivity)]
    calc (p : ℝ) * s ≤ ((2 : ℝ) ^ 54 * x) * ((2 : ℝ) ^ 54 * y) :=
          mul_le_mul hx hy hsr (hpr.trans hx)
      _ = _ := by ring
  calc ((p * s / W * a / b : Int) : ℝ) ≤ ((p * s / W * a : Int) : ℝ) / b := idiv_le hb
    _ = ((p * s / W : Int) : ℝ) * (a / b) := by push_cast; ring
    _ ≤ ((2 : ℝ) ^ 54 * (x * y)) * (a / b) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
    _ = _ := by ring

section
variable {n g : ℕ} {cl : Fin n → ℕ}

noncomputable def MM (g : ℕ) (cl : Fin n → ℕ) (β : Option (Fin n)) (i : ℕ) (τ : Fin 4) (e : Fin 2) : ℝ :=
  ∑ S ∈ fib g cl i, trueMass n β S τ e

theorem MM_some_one (hcl : ∀ j, cl j < g) (a : Fin n) (i : ℕ) (τ : Fin 4) :
    MM g cl (some a) i τ 1 * mult cl (cl a) =
      II (tot g cl i) (n - tot g cl i) τ * (dig (mult cl) i (cl a) * (fib g cl i).card) := by
  have : MM g cl (some a) i τ 1 = ((fib g cl i).filter (fun S => a ∈ S)).card *
      II (tot g cl i) (n - tot g cl i) τ := by
    unfold MM
    rw [card_filter, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun S hS => ?_
    rw [trueMass_some, card_fib hcl hS]
    by_cases h : a ∈ S <;> simp [h]
  rw [this, ← member_count hcl]; ring

theorem MM_some_zero (hcl : ∀ j, cl j < g) (a : Fin n) (i : ℕ) (τ : Fin 4) :
    MM g cl (some a) i τ 0 * mult cl (cl a) =
      II (tot g cl i) (n - tot g cl i) τ *
        (((mult cl (cl a) : ℝ) - dig (mult cl) i (cl a)) * (fib g cl i).card) := by
  have : MM g cl (some a) i τ 0 + MM g cl (some a) i τ 1 = (fib g cl i).card *
      II (tot g cl i) (n - tot g cl i) τ := by
    unfold MM
    rw [← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun S hS => ?_
    rw [trueMass_some, trueMass_some, card_fib hcl hS]
    by_cases h : a ∈ S <;> simp [h]
  have h2 := MM_some_one hcl a i τ
  have h3 : MM g cl (some a) i τ 0 = (fib g cl i).card *
      II (tot g cl i) (n - tot g cl i) τ - MM g cl (some a) i τ 1 := by linarith
  rw [h3, sub_mul, h2]; ring

theorem MM_none_one (hcl : ∀ j, cl j < g) (i : ℕ) (τ : Fin 4) :
    MM g cl none i τ 1 = (fib g cl i).card * II (tot g cl i + 1) (n - tot g cl i) τ := by
  unfold MM
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun S hS => by rw [trueMass_none_one, card_fib hcl hS]

theorem MM_none_zero (hcl : ∀ j, cl j < g) (i : ℕ) (τ : Fin 4) :
    MM g cl none i τ 0 = (fib g cl i).card * II (tot g cl i) (n - tot g cl i + 1) τ := by
  unfold MM
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun S hS => by rw [trueMass_none_zero, card_fib hcl hS]

theorem mult_pos (a : Fin n) : 0 < mult cl (cl a) := by
  unfold mult cnt
  exact card_pos.mpr ⟨a, by simp⟩

variable (hprob : ProbOK) (hn : n < 370) (hcl : ∀ j, cl j < g) {s : Int} {i : ℕ} (hs0 : 0 ≤ s)
  (hs : (s : ℝ) ≤ (2 : ℝ) ^ 54 * HH g cl i)
include hprob hn hcl hs0 hs

theorem wt_some_one (a : Fin n) (τ : Fin 4) :
    let v := paperCtx.probAt n (tot g cl i) τ * s / W * (dig (mult cl) i (cl a) : Int) /
      (mult cl (cl a) : Int)
    0 ≤ v ∧ (v : ℝ) ≤ (2 : ℝ) ^ 54 * MM g cl (some a) i τ 1 := by
  intro v
  have hj := tot_le hcl i
  obtain ⟨p0, p1⟩ := probOK_II hprob hj hn.le τ
  have hm := mult_pos (cl := cl) a
  obtain ⟨h1, h2⟩ := floor_mul_div (b := (mult cl (cl a) : Int)) (a := (dig (mult cl) i (cl a) : Int))
    (by exact_mod_cast hm) p0 hs0 (by positivity) p1 hs
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  congr 1
  have hmr : (0 : ℝ) < mult cl (cl a) := by exact_mod_cast hm
  have hC : (0 : ℝ) < n.choose (tot g cl i) := by exact_mod_cast Nat.choose_pos hj
  rw [← mul_left_inj' hmr.ne', MM_some_one hcl, HH_eq hcl]
  push_cast
  field_simp

theorem wt_some_zero (a : Fin n) (τ : Fin 4) :
    let v := paperCtx.probAt n (tot g cl i) τ * s / W * ((mult cl (cl a) : Int) - dig (mult cl) i (cl a)) /
      (mult cl (cl a) : Int)
    0 ≤ v ∧ (v : ℝ) ≤ (2 : ℝ) ^ 54 * MM g cl (some a) i τ 0 := by
  intro v
  have hj := tot_le hcl i
  obtain ⟨p0, p1⟩ := probOK_II hprob hj hn.le τ
  have hm := mult_pos (cl := cl) a
  obtain ⟨h1, h2⟩ := floor_mul_div (b := (mult cl (cl a) : Int))
    (a := ((mult cl (cl a) : Int) - dig (mult cl) i (cl a)))
    (by exact_mod_cast hm) p0 hs0 (by have := dig_le (mult cl) i (cl a); omega) p1 hs
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  congr 1
  have hmr : (0 : ℝ) < mult cl (cl a) := by exact_mod_cast hm
  have hC : (0 : ℝ) < n.choose (tot g cl i) := by exact_mod_cast Nat.choose_pos hj
  rw [← mul_left_inj' hmr.ne', MM_some_zero hcl, HH_eq hcl]
  push_cast
  field_simp

theorem wt_none_zero (τ : Fin 4) :
    let v := paperCtx.probAt (n + 1) (tot g cl i) τ * s / W * ((n : Int) - (tot g cl i : ℕ) + 1) /
      ((n : Int) + 1)
    0 ≤ v ∧ (v : ℝ) ≤ (2 : ℝ) ^ 54 * MM g cl none i τ 0 := by
  intro v
  have hj := tot_le hcl i
  obtain ⟨p0, p1⟩ := probOK_II hprob (show tot g cl i ≤ n + 1 by omega) (by omega) τ
  obtain ⟨h1, h2⟩ := floor_mul_div (b := (n : Int) + 1)
    (a := (n : Int) - (tot g cl i : ℕ) + 1) (by positivity) p0 hs0 (by omega) p1 hs
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  congr 1
  rw [MM_none_zero hcl, HH_eq hcl]
  generalize tot g cl i = j at *
  have hC : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  have hc : ((n + 1).choose j : ℝ) * ((n : ℝ) - j + 1) = (n.choose j : ℝ) * (n + 1) := by
    have := Nat.choose_mul_succ_eq n j
    have h3 : ((n + 1 - j : ℕ) : ℝ) = (n : ℝ) - j + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← h3]; exact_mod_cast this.symm
  rw [show n + 1 - j = n - j + 1 by omega]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  linear_combination (II j (n - j + 1) τ) * (#(fib g cl i) : ℝ) * hc

theorem wt_none_one (τ : Fin 4) :
    let v := paperCtx.probAt (n + 1) (tot g cl i + 1) τ * s / W * (((tot g cl i : ℕ) : Int) + 1) /
      ((n : Int) + 1)
    0 ≤ v ∧ (v : ℝ) ≤ (2 : ℝ) ^ 54 * MM g cl none i τ 1 := by
  intro v
  have hj := tot_le hcl i
  obtain ⟨p0, p1⟩ := probOK_II hprob (show tot g cl i + 1 ≤ n + 1 by omega) (by omega) τ
  obtain ⟨h1, h2⟩ := floor_mul_div (b := (n : Int) + 1)
    (a := ((tot g cl i : ℕ) : Int) + 1) (by positivity) p0 hs0 (by positivity) p1 hs
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  congr 1
  rw [MM_none_one hcl, HH_eq hcl]
  generalize tot g cl i = j at *
  have hC : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  have hc : ((n + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) = (n.choose j : ℝ) * (n + 1) := by
    have := Nat.add_one_mul_choose_eq n j
    rw [mul_comm (n.choose j : ℝ)]
    exact_mod_cast this.symm
  rw [show n + 1 - (j + 1) = n - j by omega]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  linear_combination (II (j + 1) (n - j) τ) * (#(fib g cl i) : ℝ) * hc
end

end Build
end UL.Proof_clm_v5

end BBMass

section BBLoops

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace Build

/-! ## Loops -/

def loop {β : Type} (g : ℕ → β → β) (b : β) : ℕ → β
  | 0 => b
  | n + 1 => g n (loop g b n)

theorem forIn_range_id {β : Type} {n : ℕ} {b : β} {f : ℕ → β → Id (ForInStep β)} (g : ℕ → β → β)
    (hf : ∀ i s, f i s = pure (ForInStep.yield (g i s))) :
    (forIn [:n] b f : Id β) = pure (loop g b n) := by
  rw [Std.Range.forIn_eq_forIn_range']
  have : f = fun i s => pure (ForInStep.yield (g i s)) := by funext i s; exact hf i s
  subst this
  simp only [List.forIn_pure_yield_eq_foldl, Std.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range'_concat, List.foldl_append, ih]; simp [loop]

theorem loop_inv {β : Type} {n : ℕ} {b : β} {g : ℕ → β → β} (I : ℕ → β → Prop) (h0 : I 0 b)
    (hs : ∀ i < n, ∀ s, I i s → I (i + 1) (g i s)) : I n (loop g b n) := by
  have : ∀ k ≤ n, I k (loop g b k) := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih => intro hk; exact hs k (by omega) _ (ih (by omega))
  exact this n le_rfl

theorem list_forIn_option_inv {α β : Type} (f : α → β → Option (ForInStep β))
    (I : List α → β → Prop) :
    ∀ (l l0 : List α) (b s : β), I l0 b →
      (∀ p x r, (∃ q, l0 ++ l = p ++ x :: q) → ∀ s, I p s → f x s = some r →
        ∃ s', r = ForInStep.yield s' ∧ I (p ++ [x]) s') →
      forIn l b f = some s → I (l0 ++ l) s := by
  intro l
  induction l with
  | nil =>
    intro l0 b s h0 _ h
    simp at h
    subst h; simpa using h0
  | cons x l ih =>
    intro l0 b s h0 hs h
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s', rfl, hs'⟩ := hs l0 x r ⟨l, rfl⟩ b h0 hr
    have := ih (l0 ++ [x]) s' s hs' (fun p y r ⟨q, hq⟩ => hs p y r ⟨q, by simpa using hq⟩) h
    simpa using this

theorem range_forIn_option_inv {β : Type} {n : ℕ} {b s : β} {f : ℕ → β → Option (ForInStep β)}
    (I : ℕ → β → Prop) (h0 : I 0 b)
    (hs : ∀ i < n, ∀ s r, I i s → f i s = some r → ∃ s', r = ForInStep.yield s' ∧ I (i + 1) s')
    (h : forIn [:n] b f = some s) : I n s := by
  rw [Std.Range.forIn_eq_forIn_range'] at h
  simp only [Std.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at h
  have := list_forIn_option_inv f (fun p s => I p.length s) (List.range' 0 n) [] b s h0 ?_ h
  · simpa using this
  · rintro p x r ⟨q, hq⟩ s hI hf
    have hx : x = p.length := by
      have := congrArg (fun l => l[p.length]?) hq
      have hlt : p.length < n := by
        have := congrArg List.length hq
        simp at this; omega
      simpa [hlt] using this.symm
    have hlt : p.length < n := by
      have := congrArg List.length hq
      simp at this; omega
    subst hx
    simpa using hs _ hlt s r hI hf

/-! ## Array reads -/

theorem rd_set (a : Array Int) (i j : ℕ) (v : Int) :
    rd (a.set! i v) j = if i = j ∧ i < a.size then v else rd a j := by
  unfold rd
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h
    by_cases h2 : i < a.size <;> simp [h2]
  · simp [h]

@[simp] theorem size_set (a : Array Int) (i : ℕ) (v : Int) : (a.set! i v).size = a.size := by simp

theorem rd_push (a : Array Int) (v : Int) (j : ℕ) :
    rd (a.push v) j = if j = a.size then v else rd a j := by
  unfold rd
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split_ifs <;> rfl

theorem rd_replicate (n i : ℕ) : rd (Array.replicate n 0) i = 0 := by
  unfold rd
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split_ifs <;> rfl

/-! ## Compression knots -/

def kstep (grid : ℕ) (common : Int) (i : ℕ) (out : Array Int) : Array Int :=
  let mi : Int := min (i : Int) ((grid : Int) - i)
  let p := 2 * mi * mi * common / ((grid : Int) * grid)
  let z := if 2 * (i : Int) ≤ grid then p else common - p
  if (out.isEmpty || decide (z > out.back!)) = true then out.push z else out

theorem compressKnots_eq (grid : ℕ) (common : Int) :
    compressKnots grid common = loop (kstep grid common) #[] (grid + 1) := by
  unfold compressKnots
  simp only
  rw [forIn_range_id (kstep grid common)
    (by intro i s; simp only [kstep]; split_ifs <;> rfl)]
  rfl

theorem compressKnots_mono (grid : ℕ) (common : Int) :
    ∀ i j, i < j → j < (compressKnots grid common).size →
      rd (compressKnots grid common) i < rd (compressKnots grid common) j := by
  rw [compressKnots_eq]
  refine loop_inv (fun _ out => ∀ i j, i < j → j < out.size → rd out i < rd out j) ?_ ?_
  · intro i j _ h; simp at h
  · intro i _ s ih
    simp only [kstep]
    generalize (if 2 * (i : Int) ≤ grid then _ else _ : Int) = z
    split_ifs with h
    · intro a b hab hb
      rw [rd_push, rd_push]
      rw [Array.size_push] at hb
      rw [if_neg (by omega)]
      split_ifs with hb2
      · subst hb2
        have hne : s.isEmpty = false := by
          rw [Array.isEmpty_eq_false_iff]; intro h0; subst h0; simp at hab
        rw [hne, Bool.false_or, decide_eq_true_eq] at h
        have hback : s.back! = rd s (s.size - 1) := by
          have : s.size - 1 < s.size := by omega
          simp [rd, Array.back!, Array.getD_eq_getD_getElem?, this]
        rw [hback] at h
        rcases Nat.lt_or_ge a (s.size - 1) with h3 | h3
        · exact (ih a _ h3 (by omega)).trans h
        · rwa [show a = s.size - 1 by omega]
      · exact ih a b hab (by omega)
    · exact ih

theorem compressKnots_size (grid : ℕ) (common : Int) :
    (compressKnots grid common).size ≤ grid + 1 := by
  rw [compressKnots_eq]
  refine loop_inv (fun i (out : Array Int) => out.size ≤ i) (by simp) ?_
  intro i _ s ih
  simp only [kstep]
  split_ifs <;> first | omega | (rw [Array.size_push]; omega)

theorem upperIdx_spec (ks : Array Int) (v : Int) (hsz : 2 ≤ ks.size) (hsz2 : ks.size ≤ 2 ^ 64)
    (h0 : rd ks 0 ≤ v) (h1 : v ≤ rd ks (ks.size - 1)) :
    1 ≤ upperIdx ks v ∧ upperIdx ks v ≤ ks.size - 1 ∧ rd ks (upperIdx ks v - 1) ≤ v ∧
      v ≤ rd ks (upperIdx ks v) := by
  unfold upperIdx
  simp only
  rw [forIn_range_id (fun _ (s : MProd ℕ ℕ) =>
    if s.2 < s.1 then
      (if rd ks ((s.2 + s.1) / 2) > v then ⟨(s.2 + s.1) / 2, s.2⟩ else ⟨s.1, (s.2 + s.1) / 2 + 1⟩)
    else ⟨s.1, s.2⟩)
    (by intro i s; simp only; split_ifs <;> rfl)]
  change 1 ≤ (loop _ _ _ : MProd ℕ ℕ).2 ∧ (loop _ _ _ : MProd ℕ ℕ).2 ≤ ks.size - 1 ∧
    rd ks ((loop _ _ _ : MProd ℕ ℕ).2 - 1) ≤ v ∧ v ≤ rd ks (loop _ _ _ : MProd ℕ ℕ).2
  have := loop_inv (n := 64) (b := (⟨ks.size - 1, 1⟩ : MProd ℕ ℕ)) (g := fun _ (s : MProd ℕ ℕ) =>
    if s.2 < s.1 then
      (if rd ks ((s.2 + s.1) / 2) > v then (⟨(s.2 + s.1) / 2, s.2⟩ : MProd ℕ ℕ)
        else ⟨s.1, (s.2 + s.1) / 2 + 1⟩)
    else ⟨s.1, s.2⟩)
    (fun i s => 1 ≤ s.2 ∧ s.2 ≤ s.1 ∧ s.1 ≤ ks.size - 1 ∧ rd ks (s.2 - 1) ≤ v ∧ v ≤ rd ks s.1 ∧
      (s.1 - s.2) * 2 ^ i < 2 ^ 64) ⟨le_rfl, by simp only; omega, le_rfl, h0, h1, by simp only [pow_zero, mul_one]; omega⟩ ?_
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := this
    have : (loop _ _ _ : MProd ℕ ℕ).2 = (loop _ _ _ : MProd ℕ ℕ).1 := le_antisymm a2 (by omega)
    exact ⟨a1, a2.trans a3, a4, this ▸ a5⟩
  · rintro i _ ⟨hi, lo⟩ ⟨a1, a2, a3, a4, a5, a6⟩
    simp only at *
    split_ifs with c1 c2
    · refine ⟨a1, by simp only; omega, by simp only; omega, a4, c2.le, ?_⟩
      simp only
      refine lt_of_le_of_lt ?_ a6
      rw [pow_succ', ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    · refine ⟨by simp only; omega, by simp only; omega, a3, by simpa using c2, a5, ?_⟩
      simp only
      refine lt_of_le_of_lt ?_ a6
      rw [pow_succ', ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    · refine ⟨a1, a2, a3, a4, a5, ?_⟩
      simp only
      rw [show hi - lo = 0 by omega]; simp

/-! ## `compWeights` -/

theorem idx_ne {J a b l l' : ℕ} (h : a ≠ b) (hl : l < J) (hl' : l' < J) : a * J + l ≠ b * J + l' := by
  intro h2
  apply h
  have e : ∀ a l, l < J → (a * J + l) / J = a := fun a l hl => by
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hl, zero_add]
  rw [← e a l hl, h2, e b l' hl']

theorem compWeights_spec (c : Ctx) (n j g : ℕ) (m ks : Array ℕ) (sum : Int) :
    ∀ h < 4,
    (∀ l < g,
      rd (compWeights c n j g (g + 1) m ks sum) ((2 * h) * (g + 1) + l) =
        c.probAt n j h * sum / W * (((m.getD l 1 : ℕ) : Int) - (ks.getD l 0 : ℕ)) / (m.getD l 1 : ℕ) ∧
      rd (compWeights c n j g (g + 1) m ks sum) ((2 * h + 1) * (g + 1) + l) =
        c.probAt n j h * sum / W * ((ks.getD l 0 : ℕ) : Int) / (m.getD l 1 : ℕ)) ∧
      rd (compWeights c n j g (g + 1) m ks sum) ((2 * h) * (g + 1) + g) =
        c.probAt (n + 1) j h * sum / W * ((n : Int) - j + 1) / ((n : Int) + 1) ∧
      rd (compWeights c n j g (g + 1) m ks sum) ((2 * h + 1) * (g + 1) + g) =
        c.probAt (n + 1) (j + 1) h * sum / W * ((j : Int) + 1) / ((n : Int) + 1) := by
  let inner : ℕ → ℕ → Array Int → Array Int := fun h l wt =>
    (wt.set! (2 * h * (g + 1) + l) (c.probAt n j h * sum / W * (((m.getD l 1 : ℕ) : Int) - (ks.getD l 0 : ℕ)) / (m.getD l 1 : ℕ))).set!
      ((2 * h + 1) * (g + 1) + l) (c.probAt n j h * sum / W * ((ks.getD l 0 : ℕ) : Int) / (m.getD l 1 : ℕ))
  let outer : ℕ → Array Int → Array Int := fun h wt =>
    ((loop (inner h) wt g).set! (2 * h * (g + 1) + g)
      (c.probAt (n + 1) j h * sum / W * ((n : Int) - j + 1) / ((n : Int) + 1))).set!
      ((2 * h + 1) * (g + 1) + g)
      (c.probAt (n + 1) (j + 1) h * sum / W * ((j : Int) + 1) / ((n : Int) + 1))
  have e : compWeights c n j g (g + 1) m ks sum =
      loop outer (Array.replicate (TT * (g + 1)) 0) 4 := by
    unfold compWeights
    simp only
    rw [forIn_range_id outer]
    · rfl
    · intro h wt
      exact congrArg (fun r : Array Int => (pure (ForInStep.yield
        ((r.set! (2 * h * (g + 1) + g)
      (c.probAt (n + 1) j h * sum / W * ((n : Int) - j + 1) / ((n : Int) + 1))).set!
      ((2 * h + 1) * (g + 1) + g)
      (c.probAt (n + 1) (j + 1) h * sum / W * ((j : Int) + 1) / ((n : Int) + 1)))) : Id (ForInStep (Array Int))))
        (forIn_range_id (n := g) (b := wt) (inner h) (fun l wt => rfl))
  rw [e]
  -- the inner loop
  have hin : ∀ h < 4, ∀ wt : Array Int, wt.size = 8 * (g + 1) →
      (loop (inner h) wt g).size = 8 * (g + 1) ∧
      (∀ l < g, rd (loop (inner h) wt g) ((2 * h) * (g + 1) + l) =
          c.probAt n j h * sum / W * (((m.getD l 1 : ℕ) : Int) - (ks.getD l 0 : ℕ)) / (m.getD l 1 : ℕ) ∧
        rd (loop (inner h) wt g) ((2 * h + 1) * (g + 1) + l) =
          c.probAt n j h * sum / W * ((ks.getD l 0 : ℕ) : Int) / (m.getD l 1 : ℕ)) ∧
      (∀ h' l, h' ≠ 2 * h → h' ≠ 2 * h + 1 → l < g + 1 →
        rd (loop (inner h) wt g) (h' * (g + 1) + l) = rd wt (h' * (g + 1) + l)) := by
    intro h hh wt hwt
    have hb : ∀ l < g, 2 * h * (g + 1) + l < 8 * (g + 1) ∧ (2 * h + 1) * (g + 1) + l < 8 * (g + 1) := by
      intro l hl
      constructor
      · have := Nat.mul_le_mul_right (g + 1) (show 2 * h + 1 ≤ 8 by omega); nlinarith
      · have := Nat.mul_le_mul_right (g + 1) (show 2 * h + 1 + 1 ≤ 8 by omega); nlinarith
    refine loop_inv (n := g) (b := wt) (g := inner h) (fun k s => s.size = 8 * (g + 1) ∧
      (∀ l < k, rd s ((2 * h) * (g + 1) + l) =
          c.probAt n j h * sum / W * (((m.getD l 1 : ℕ) : Int) - (ks.getD l 0 : ℕ)) / (m.getD l 1 : ℕ) ∧
        rd s ((2 * h + 1) * (g + 1) + l) =
          c.probAt n j h * sum / W * ((ks.getD l 0 : ℕ) : Int) / (m.getD l 1 : ℕ)) ∧
      (∀ h' l, h' ≠ 2 * h → h' ≠ 2 * h + 1 → l < g + 1 →
        rd s (h' * (g + 1) + l) = rd wt (h' * (g + 1) + l)))
      ⟨hwt, by intro l hl; omega, fun _ _ _ _ _ => rfl⟩ ?_
    rintro k hk s ⟨s1, s2, s3⟩
    refine ⟨by simp [inner, s1], ?_, ?_⟩
    · intro l hl
      simp only [inner, rd_set, size_set, s1]
      have n1 := idx_ne (J := g + 1) (a := 2 * h + 1) (b := 2 * h) (l := k) (l' := l) (by omega) (by omega) (by omega)
      have n2 := idx_ne (J := g + 1) (a := 2 * h) (b := 2 * h + 1) (l := k) (l' := l) (by omega) (by omega) (by omega)
      have hbk := hb k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h1 | rfl
      · have := s2 l h1
        rw [if_neg (by tauto), if_neg (by omega), if_neg (by omega), if_neg (by tauto)]
        exact this
      · rw [if_neg (by tauto), if_pos ⟨rfl, hbk.1⟩, if_pos ⟨rfl, hbk.2⟩]
        exact ⟨rfl, rfl⟩
    · intro h' l h1 h2 hl
      simp only [inner, rd_set, size_set]
      rw [if_neg fun h => idx_ne (J := g + 1) (Ne.symm h2) (by omega) hl h.1,
        if_neg fun h => idx_ne (J := g + 1) (Ne.symm h1) (by omega) hl h.1]
      exact s3 h' l h1 h2 hl
  have := loop_inv (n := 4) (b := Array.replicate (TT * (g + 1)) (0 : Int)) (g := outer)
    (fun k s => s.size = 8 * (g + 1) ∧ ∀ h < k, (∀ l < g,
      rd s ((2 * h) * (g + 1) + l) =
        c.probAt n j h * sum / W * (((m.getD l 1 : ℕ) : Int) - (ks.getD l 0 : ℕ)) / (m.getD l 1 : ℕ) ∧
      rd s ((2 * h + 1) * (g + 1) + l) =
        c.probAt n j h * sum / W * ((ks.getD l 0 : ℕ) : Int) / (m.getD l 1 : ℕ)) ∧
      rd s ((2 * h) * (g + 1) + g) =
        c.probAt (n + 1) j h * sum / W * ((n : Int) - j + 1) / ((n : Int) + 1) ∧
      rd s ((2 * h + 1) * (g + 1) + g) =
        c.probAt (n + 1) (j + 1) h * sum / W * ((j : Int) + 1) / ((n : Int) + 1))
    ⟨by simp [TT], by intro h hh; omega⟩ ?_
  · exact this.2
  · rintro k hk s ⟨s1, s2⟩
    obtain ⟨t1, t2, t3⟩ := hin k hk s s1
    refine ⟨by simp [outer, t1], ?_⟩
    intro h hh
    have b1 : 2 * k * (g + 1) + g < 8 * (g + 1) := by
      have := Nat.mul_le_mul_right (g + 1) (show 2 * k + 1 ≤ 8 by omega); nlinarith
    have b2 : (2 * k + 1) * (g + 1) + g < 8 * (g + 1) := by
      have := Nat.mul_le_mul_right (g + 1) (show 2 * k + 1 + 1 ≤ 8 by omega); nlinarith
    simp only [outer, rd_set, size_set, t1]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hh with h1 | rfl
    · have ne : ∀ a b l, (a = 2 * k ∨ a = 2 * k + 1) → (b = 2 * h ∨ b = 2 * h + 1) → l < g + 1 →
          ¬ (a * (g + 1) + g = b * (g + 1) + l ∧ a * (g + 1) + g < 8 * (g + 1)) := by
        intro a b l ha hb hl hc
        exact idx_ne (J := g + 1) (by omega) (by omega) hl hc.1
      have T : ∀ b l, (b = 2 * h ∨ b = 2 * h + 1) → l < g + 1 →
          rd (loop (inner k) s g) (b * (g + 1) + l) = rd s (b * (g + 1) + l) := by
        intro b l hb hl
        exact t3 b l (by omega) (by omega) hl
      obtain ⟨u1, u2, u3⟩ := s2 h h1
      refine ⟨fun l hl => ?_, ?_, ?_⟩
      · rw [if_neg (ne _ _ l (by simp) (by simp) (by omega)), if_neg (ne _ _ l (by simp) (by simp) (by omega)),
          if_neg (ne _ _ l (by simp) (by simp) (by omega)), if_neg (ne _ _ l (by simp) (by simp) (by omega)),
          T _ l (by simp) (by omega), T _ l (by simp) (by omega)]
        exact u1 l hl
      · rw [if_neg (ne _ _ g (by simp) (by simp) (by omega)), if_neg (ne _ _ g (by simp) (by simp) (by omega)),
          T _ g (by simp) (by omega)]
        exact u2
      · rw [if_neg (ne _ _ g (by simp) (by simp) (by omega)), if_neg (ne _ _ g (by simp) (by simp) (by omega)),
          T _ g (by simp) (by omega)]
        exact u3
    · have ne : ∀ a b l, l < g →
          ¬ (a * (g + 1) + g = b * (g + 1) + l ∧ a * (g + 1) + g < 8 * (g + 1)) := by
        intro a b l hl hc
        have h3 := congrArg (· % (g + 1)) hc.1
        simp only [Nat.mul_add_mod_self_right] at h3
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
        omega
      have n1 := idx_ne (J := g + 1) (a := 2 * h + 1) (b := 2 * h) (l := g) (l' := g) (by omega) (by omega) (by omega)
      refine ⟨fun l hl => ?_, ?_, ?_⟩
      · rw [if_neg (ne _ _ l hl), if_neg (ne _ _ l hl), if_neg (ne _ _ l hl), if_neg (ne _ _ l hl)]
        exact t2 l hl
      · rw [if_neg (by tauto), if_pos ⟨rfl, b1⟩]
      · rw [if_pos ⟨rfl, b2⟩]

/-! ## Deposits -/

structure MMWF (TJ : ℕ) (mm : MassMap) : Prop where
  size : mm.keys.size = mm.vals.size
  get : ∀ key i, mm.index.get? key = some i ↔ mm.keys[i]? = some key
  vsz : ∀ z ∈ mm.vals.toList, z.size = TJ

/-- Weight of position `key`, column `h`. -/
def mget (mm : MassMap) (key : Width) (h : ℕ) : Int :=
  match mm.index.get? key with
  | some i => rd (mm.vals.getD i #[]) h
  | none => 0

theorem wf_empty (TJ : ℕ) : MMWF TJ {} :=
  ⟨rfl, by intro key i; simp, by simp⟩

theorem mget_empty (key : Width) (h : ℕ) : mget {} key h = 0 := by simp [mget]

def zadd (TJ : ℕ) (f : ℕ → Int) (z : Array Int) : Array Int := loop (fun h z => z.set! h (rd z h + f h)) z TJ
def zset (TJ : ℕ) (f : ℕ → Int) (z : Array Int) : Array Int := loop (fun h z => z.set! h (f h)) z TJ

theorem zadd_spec (TJ : ℕ) (f : ℕ → Int) (z : Array Int) (hz : z.size = TJ) :
    (zadd TJ f z).size = TJ ∧ ∀ h < TJ, rd (zadd TJ f z) h = rd z h + f h := by
  have := loop_inv (n := TJ) (b := z) (g := fun h z => z.set! h (rd z h + f h))
    (fun k s => s.size = TJ ∧ (∀ h < k, rd s h = rd z h + f h) ∧ ∀ h, k ≤ h → rd s h = rd z h)
    ⟨hz, by intro h hh; omega, fun _ _ => rfl⟩ ?_
  · exact ⟨this.1, this.2.1⟩
  · rintro k hk s ⟨s1, s2, s3⟩
    refine ⟨by simp [s1], fun h hh => ?_, fun h hh => ?_⟩
    · rw [rd_set]
      split_ifs with hc
      · rw [← hc.1, s3 k le_rfl]
      · exact s2 h (by omega)
    · rw [rd_set, if_neg (by omega)]
      exact s3 h (by omega)

theorem zset_spec (TJ : ℕ) (f : ℕ → Int) (z : Array Int) (hz : z.size = TJ) :
    (zset TJ f z).size = TJ ∧ ∀ h < TJ, rd (zset TJ f z) h = f h := by
  refine loop_inv (n := TJ) (b := z) (g := fun h z => z.set! h (f h))
    (fun k s => s.size = TJ ∧ (∀ h < k, rd s h = f h))
    ⟨hz, by intro h hh; omega⟩ ?_
  rintro k hk s ⟨s1, s2⟩
  refine ⟨by simp [s1], fun h hh => ?_⟩
  rw [rd_set]
  split_ifs with hc
  · rw [← hc.1]
  · exact s2 h (by omega)

theorem deposit_eq (mm : MassMap) (TJ : ℕ) (wt : Array Int) (key : Width) (num den : Int) :
    mm.deposit TJ wt key num den =
      if num = 0 then mm else
      match mm.index.get? key with
      | some i => { mm with vals := mm.vals.modify i (zadd TJ fun h => rd wt h * num / den) }
      | none => { index := mm.index.insert key mm.vals.size, keys := mm.keys.push key,
                  vals := mm.vals.push (zset TJ (fun h => rd wt h * num / den) (Array.replicate TJ 0)) } := by
  unfold MassMap.deposit
  simp only [beq_iff_eq]
  by_cases h0 : num = 0
  · rw [if_pos h0, if_pos h0]
  rw [if_neg h0, if_neg h0]
  cases mm.index.get? key with
  | some i =>
    simp only
    congr 2
    funext z
    exact forIn_range_id (n := TJ) (b := z)
      (fun h (z : Array Int) => z.set! h (rd z h + rd wt h * num / den)) (fun _ _ => rfl)
  | none =>
    simp only
    congr 2
    exact forIn_range_id (n := TJ) (b := Array.replicate TJ 0)
      (fun h (z : Array Int) => z.set! h (rd wt h * num / den)) (fun _ _ => rfl)

theorem get?_insert' (m : Std.HashMap Width Nat) (key k : Width) (v : ℕ) :
    (m.insert key v).get? k = if key = k then some v else m.get? k := by
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_iff_eq]

theorem deposit_spec {mm : MassMap} {TJ : ℕ} (hw : MMWF TJ mm) (wt : Array Int) (key : Width)
    (num den : Int) :
    MMWF TJ (mm.deposit TJ wt key num den) ∧
    (∀ key', ∀ h < TJ, mget (mm.deposit TJ wt key num den) key' h =
      mget mm key' h + if key = key' then rd wt h * num / den else 0) ∧
    (∀ k, k ∈ (mm.deposit TJ wt key num den).keys.toList ↔ k ∈ mm.keys.toList ∨ (num ≠ 0 ∧ k = key)) := by
  rw [deposit_eq]
  split_ifs with h0
  · subst h0
    exact ⟨hw, by intro key' h _; simp, by simp⟩
  have hmem : ∀ k, k ∈ mm.keys.toList ↔ ∃ i, mm.index.get? k = some i := by
    intro k
    simp only [hw.get, Array.mem_toList_iff, Array.mem_iff_getElem?]
  split
  · rename_i i hi
    have hi2 := (hw.get key i).mp hi
    have hilt : i < mm.vals.size := by
      rw [← hw.size]; exact (Array.getElem?_eq_some_iff.mp hi2).1
    refine ⟨⟨by simp [hw.size], hw.get, ?_⟩, ?_, ?_⟩
    · intro z hz
      rw [Array.mem_toList_iff, Array.mem_iff_getElem?] at hz
      obtain ⟨a, ha⟩ := hz
      rw [Array.getElem?_modify] at ha
      split_ifs at ha with hc
      · obtain ⟨z0, hz0, rfl⟩ := Option.map_eq_some_iff.mp ha
        exact (zadd_spec TJ _ z0 (hw.vsz z0 (by
          rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hz0))).1
      · exact hw.vsz z (by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? ha)
    · intro key' h hh
      unfold mget
      simp only
      by_cases hk : key = key'
      · subst hk
        rw [hi]
        simp only [if_true, Array.getD_eq_getD_getElem?, Array.getElem?_modify,
          Array.getElem?_eq_getElem hilt, Option.map_some, Option.getD_some]
        exact (zadd_spec TJ _ _ (hw.vsz _ (by simp))).2 h hh
      · rw [if_neg hk, add_zero]
        cases hk' : mm.index.get? key' with
        | none => rfl
        | some i' =>
          have hne : i ≠ i' := by
            rintro rfl
            have := (hw.get key' i).mp hk'
            rw [hi2] at this
            exact hk (Option.some.inj this)
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, if_neg hne]
    · intro k
      simp only
      constructor
      · exact Or.inl
      · rintro (h | ⟨_, rfl⟩)
        · exact h
        · exact (hmem _).mpr ⟨i, hi⟩
  · rename_i hi
    refine ⟨⟨by simp [hw.size], ?_, ?_⟩, ?_, ?_⟩
    · intro k i
      simp only [get?_insert']
      rw [Array.getElem?_push, hw.size]
      by_cases hk : key = k
      · subst hk
        simp only [if_true, Option.some.injEq]
        constructor
        · intro h; simp [h]
        · intro h
          split_ifs at h with hc
          · exact hc.symm
          · have := (hw.get key i).mpr h
            rw [hi] at this; cases this
      · rw [if_neg hk, hw.get]
        split_ifs with hc
        · rw [Array.getElem?_eq_none (by rw [hw.size]; omega)]
          simp [hk]
        · rfl
    · intro z hz
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hw.vsz z hz
      · exact (zset_spec TJ _ _ (by simp)).1
    · intro key' h hh
      unfold mget
      simp only [get?_insert']
      by_cases hk : key = key'
      · subst hk
        rw [hi]
        simp only [if_true, Array.getD_eq_getD_getElem?, Array.getElem?_push, Option.getD_some, zero_add]
        exact (zset_spec TJ _ _ (by simp)).2 h hh
      · rw [if_neg hk, if_neg hk, add_zero]
        cases hk' : mm.index.get? key' with
        | none => rfl
        | some i' =>
          have hlt : i' < mm.vals.size := by
            rw [← hw.size]; exact (Array.getElem?_eq_some_iff.mp ((hw.get key' i').mp hk')).1
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, if_neg hlt.ne]
    · intro k
      simp [h0]

theorem wf_nodup {TJ : ℕ} {mm : MassMap} (hw : MMWF TJ mm) : mm.keys.toList.Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hj h
  simp only [Array.getElem?_toList, Array.length_toList] at h hj
  have h1 : mm.keys[j]? = some (mm.keys[j]) := Array.getElem?_eq_getElem hj
  have e1 := (hw.get _ j).mpr h1
  have e2 := (hw.get _ i).mpr (h.trans h1)
  rw [e1] at e2
  cases e2; omega

theorem mget_key {TJ : ℕ} {mm : MassMap} (hw : MMWF TJ mm) {i : ℕ} (hi : i < mm.keys.size) (h : ℕ) :
    mget mm mm.keys[i]! h = rd mm.vals[i]! h := by
  have h1 : mm.keys[i]? = some (mm.keys[i]!) := by
    rw [Array.getElem?_eq_getElem hi, getElem!_pos mm.keys i hi]
  have h2 := (hw.get _ i).mpr h1
  unfold mget
  rw [h2]
  have : i < mm.vals.size := hw.size ▸ hi
  simp [Array.getD_eq_getD_getElem?, this]

end Build
end UL.Proof_clm_v5

end BBLoops

section BBExtract

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace Build

theorem guard_jp {β : Type} {c : Prop} [Decidable c] {f : PUnit → Option β} {x : β}
    (h : (if c then (pure PUnit.unit >>= f) else ((none : Option PUnit) >>= f)) = some x) :
    c ∧ f PUnit.unit = some x := by
  split_ifs at h with hc
  · exact ⟨hc, h⟩
  · cases h

theorem ite_eq_or {β : Type} {c : Prop} [Decidable c] {x y z : β} (h : (if c then x else y) = z) :
    (c ∧ x = z) ∨ (¬ c ∧ y = z) := by
  split_ifs at h with hc
  · exact .inl ⟨hc, h⟩
  · exact .inr ⟨hc, h⟩

theorem forIn_range_opt {β : Type} {n : ℕ} {b : β} {f : ℕ → β → Option (ForInStep β)} (g : ℕ → β → β)
    (hf : ∀ i s, f i s = some (ForInStep.yield (g i s))) :
    (forIn [:n] b f : Option β) = some (loop g b n) := by
  rw [Std.Range.forIn_eq_forIn_range']
  have : f = fun i s => pure (ForInStep.yield (g i s)) := by funext i s; exact hf i s
  subst this
  simp only [List.forIn_pure_yield_eq_foldl, Std.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  change some _ = some _
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range'_concat, List.foldl_append, ih]; simp [loop]

/-- States reachable by a relational loop. -/
def Reach {β : Type} (rel : ℕ → β → β → Prop) (b : β) : ℕ → β → Prop
  | 0, s => s = b
  | n + 1, s' => ∃ s, Reach rel b n s ∧ rel n s s'

theorem Reach.inv {β : Type} {rel : ℕ → β → β → Prop} {b : β} (I : ℕ → β → Prop) (h0 : I 0 b) :
    ∀ {n : ℕ} {s : β}, (∀ i < n, ∀ s s', I i s → rel i s s' → I (i + 1) s') → Reach rel b n s → I n s
  | 0, s, _, h => by cases h; exact h0
  | n + 1, s', hs, ⟨s, h1, h2⟩ =>
    hs n (by omega) s s' (Reach.inv I h0 (fun i hi => hs i (by omega)) h1) h2

theorem reach_of_forIn {β : Type} {n : ℕ} {b s : β} {f : ℕ → β → Option (ForInStep β)}
    (rel : ℕ → β → β → Prop)
    (hs : ∀ i < n, ∀ s r, f i s = some r → ∃ s', r = ForInStep.yield s' ∧ rel i s s')
    (h : forIn [:n] b f = some s) : Reach rel b n s :=
  range_forIn_option_inv (Reach rel b) rfl (fun i hi s r h1 h2 => by
    obtain ⟨s', e, hr⟩ := hs i hi s r h2
    exact ⟨s', e, s, h1, hr⟩) h

/-! ## Relational description of the loops of `buildLaw` -/

abbrev DecSt := MProd ℕ (MProd (Array ℕ) (MProd Int Int))

def decStep (step m : Array ℕ) (w : Array Width) (index l : ℕ) (s : DecSt) : DecSt :=
  ⟨s.1 + index / step[l]! % (m[l]! + 1), s.2.1.push (index / step[l]! % (m[l]! + 1)),
    s.2.2.1 + ((index / step[l]! % (m[l]! + 1) : ℕ) : Int) * w[l]!.1,
    s.2.2.2 + ((index / step[l]! % (m[l]! + 1) : ℕ) : Int) * w[l]!.2⟩

def decode (g : ℕ) (step m : Array ℕ) (w : Array Width) (index : ℕ) : DecSt :=
  loop (decStep step m w index) ⟨0, Array.mkEmpty g, 0, 0⟩ g

def sumStep (n : ℕ) (step m ks : Array ℕ) (j : ℕ) (comp : Array Int) (index l : ℕ) (sum : Int) : Int :=
  if (ks[l]! != 0) = true then
    sum + rd comp (index - step[l]!) * ((m[l]! : Int) - ks[l]! + 1) / ((n : Int) - j + 1)
  else sum

def compSum (n g : ℕ) (step m ks : Array ℕ) (j : ℕ) (comp : Array Int) (index : ℕ) : Int :=
  loop (sumStep n step m ks j comp index) (if (index == 0) = true then W else 0) g

/-- One pass of the main loop. -/
def MainRel (c : Ctx) (n g : ℕ) (step m : Array ℕ) (w : Array Width) (x0 y0 ex ey common : Int)
    (knots0 : Array Int) (index : ℕ) (s s' : MProd (Array Int) MassMap) : Prop :=
  let D := decode g step m w index
  let ks := D.2.1
  let sum := compSum n g step m ks D.1 s.1 index
  let wt := compWeights c n D.1 g (g + 1) m ks sum
  let TJ := TT * (g + 1)
  0 ≤ sum ∧ sum ≤ W ∧ s'.1 = s.1.push sum ∧
  if knots0.isEmpty = true then s'.2 = s.2.deposit TJ wt (D.2.2.1, D.2.2.2) 1 1
  else
    ∃ f d k0 v lk hk : Int, f = ex / common ∧ d = ey / common ∧ k0 = (ks[0]! : ℕ) ∧
      (0 ≤ v ∧ v ≤ common ∧ D.2.2.1 = x0 * k0 + f * v ∧ D.2.2.2 = y0 * k0 + d * v) ∧
      lk = rd knots0 (upperIdx knots0 v - 1) ∧ hk = rd knots0 (upperIdx knots0 v) ∧
      s'.2 = (s.2.deposit TJ wt (x0 * k0 + f * lk, y0 * k0 + d * lk) (hk - v) (hk - lk)).deposit TJ wt
        (x0 * k0 + f * hk, y0 * k0 + d * hk) (v - lk) (hk - lk)

def subStep (J k : ℕ) (items : Array Int) (l : ℕ) (missing : Array Int) : Array Int :=
  missing.set! l (rd missing l - rd items (k * J + l))

def colVec (J k : ℕ) (items : Array Int) : List Int := (List.range J).map fun l => rd items (k * J + l)

def tagStep (J : ℕ) (items : Array Int) (k : ℕ) (s : MProd (Array (ℕ × Array Int)) (Array Int)) :
    MProd (Array (ℕ × Array Int)) (Array Int) :=
  if (colVec J k items).foldl max (rd items (k * J)) < 64 then s
  else ⟨s.1.push (k, (colVec J k items).toArray), loop (subStep J k items) s.2 J⟩

/-- One pass of the final loop. -/
def FinRel (J : ℕ) (mm : MassMap) (i : ℕ) (s s' : MProd (Array ArcGroup) (Array Int)) : Prop :=
  let T := loop (tagStep J mm.vals[i]!) ⟨#[], s.2⟩ TT
  s' = ⟨if (!T.1.isEmpty) = true then s.1.push { x := mm.keys[i]!.1, y := mm.keys[i]!.2, arcs := T.1 }
        else s.1, T.2⟩

def groupStep (x : Width × ℕ) (s : MProd (Array ℕ) ℕ) : Option (ForInStep (MProd (Array ℕ) ℕ)) :=
  if s.2 ≤ 3000000 / (x.2 + 1) then some (ForInStep.yield ⟨s.1.push s.2, s.2 * (x.2 + 1)⟩) else none

theorem buildLaw_extract {c : Ctx} {a b K pa pb fee tilt : Int} {grid : ℕ} {r : Array (Int × Int)}
    {law : Law} (h : buildLaw c a b K pa pb fee tilt r grid = some law) :
    ∃ (x0 y0 ex0 ey0 ex ey common : Int) (groups : List (Width × ℕ)) (w : Array Width) (m step : Array ℕ)
      (sz g : ℕ) (knots0 : Array Int) (comp : Array Int) (mm : MassMap) (arcs : Array ArcGroup)
      (missing : Array Int),
      ((0 ≤ a ∧ a < b ∧ b ≤ M ∧ 0 < K ∧ K ≤ 6000000) ∧
       (0 ≤ pa ∧ 0 ≤ pb ∧ pa ≤ P ∧ pb ≤ P ∧ (a ≠ 0 ∨ pa = 0)) ∧
       (0 ≤ fee ∧ fee ≤ E / 100 ∧ 0 ≤ tilt ∧ tilt ≤ 400) ∧
       (∀ e ∈ [2000000, 5000000, 8000000], e ≤ a ∨ b ≤ e) ∧
       (0 < r.size ∧ r.size < NB) ∧
       (∀ p ∈ r.toList, 0 ≤ p.1 ∧ p.1 ≤ K * E ∧ 0 ≤ p.2 ∧ p.2 ≤ K * E) ∧
       (ex0 = K * (E - a) ∧ ey0 = K * (E - b)) ∧
       g + 1 ≤ GG ∧ grid ≤ 1000) ∧
      (x0 = r[0]!.1 ∧ y0 = r[0]!.2 ∧ ex0 = r.foldl (fun s w => s + w.1) 0 ∧
        ey0 = r.foldl (fun s w => s + w.2) 0 ∧ ex = ex0 - x0 ∧ ey = ey0 - y0 ∧
        common = Int.ofNat (Nat.gcd (Nat.gcd ex.natAbs ey.natAbs) ((ex - ey) / (b - a)).natAbs) ∧
        groups = (List.range (r.size - 1)).foldl (fun gs i => addGroup gs r[i + 1]!) [] ∧
        w = #[(x0, y0)] ++ (groups.map (·.1)).toArray ∧ m = #[1] ++ (groups.map (·.2)).toArray ∧
        g = m.size ∧
        knots0 = if (grid != 0 && decide (common > (grid : Int)) && decide ((sz : Int) > (grid : Int))) = true
          then compressKnots grid common else #[]) ∧
      forIn groups (⟨#[1], 2⟩ : MProd (Array ℕ) ℕ) groupStep = some ⟨step, sz⟩ ∧
      (knots0.isEmpty = true ∨ rd knots0 0 = 0 ∧ knots0.back! = common) ∧
      Reach (MainRel c r.size g step m w x0 y0 ex ey common knots0) ⟨Array.mkEmpty sz, {}⟩ sz ⟨comp, mm⟩ ∧
      Reach (FinRel (g + 1) mm) ⟨#[], Array.replicate (g + 1) W⟩ mm.keys.size ⟨arcs, missing⟩ ∧
      (∀ v ∈ missing.toList, 0 ≤ v ∧ v ≤ 1000000000) ∧
      law = { lo := a, hi := b, K := K, p0 := pa, p1 := pb, rate := fee, eta := etaOf b, tilt := tilt,
              missing := missing, arcs := arcs, J := g + 1, n := r.size } := by
  unfold buildLaw at h
  obtain ⟨h1, h⟩ := guard_jp h
  obtain ⟨h2, h⟩ := guard_jp h
  obtain ⟨h3, h⟩ := guard_jp h
  obtain ⟨h4, h⟩ := guard_jp h
  obtain ⟨h5, h⟩ := guard_jp h
  obtain ⟨h6, h⟩ := guard_jp h
  obtain ⟨h7, h⟩ := guard_jp h
  generalize hr0 : r[0]! = r0 at h
  obtain ⟨x0, y0⟩ := r0
  obtain ⟨h8, h⟩ := guard_jp h
  obtain ⟨⟨step, sz⟩, hstep, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h9, h⟩ := guard_jp h
  obtain ⟨h10, h⟩ := guard_jp h
  obtain ⟨h11, h⟩ := guard_jp h
  obtain ⟨⟨comp, mm⟩, hmain, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨arcs, missing⟩, hfin, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h12, h⟩ := guard_jp h
  replace h := (Option.some.inj h).symm
  refine ⟨x0, y0, _, _, _, _, _, _, _, _, step, sz, _, _, comp, mm, arcs, missing, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, h⟩
  · simpa [and_assoc] using h1
  · simpa [and_assoc] using h2
  · simpa [and_assoc] using h3
  · simpa using h4
  · simpa using h5
  · have h6' := Array.all_eq_true_iff_forall_mem.mp h6
    intro p hp
    simpa [and_assoc] using h6' p (by simpa using hp)
  · simpa using h7
  · simpa using h9
  · rw [← hstep]
    rfl
  · simpa using h11
  · clear * - hmain
    refine reach_of_forIn _ ?_ hmain
    intro i _ s r' hr
    obtain ⟨s1, hs1, hr⟩ := Option.bind_eq_some_iff.mp hr
    have e1 := hs1.symm.trans (forIn_range_opt (decStep _ _ _ i) (fun _ _ => rfl))
    replace e1 := Option.some.inj e1
    obtain ⟨s2, hs2, hr⟩ := Option.bind_eq_some_iff.mp hr
    have e2 := hs2.symm.trans (forIn_range_opt (sumStep _ _ _ _ _ _ i) (fun l s => (apply_ite (fun x => some (ForInStep.yield x)) _ _ _).symm))
    replace e2 := Option.some.inj e2
    obtain ⟨hsum, hr⟩ := guard_jp hr
    subst e1
    subst e2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsum
    obtain ⟨hemp, hr⟩ | ⟨hemp, hr⟩ := ite_eq_or hr
    · cases hr
      refine ⟨_, rfl, hsum.1, hsum.2, rfl, ?_⟩
      rw [if_pos hemp]; rfl
    · obtain ⟨hv, hr⟩ := guard_jp hr
      cases hr
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
      refine ⟨_, rfl, hsum.1, hsum.2, rfl, ?_⟩
      rw [if_neg hemp]
      exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, ⟨hv.1.1.1, hv.1.1.2, hv.1.2, hv.2⟩, rfl, rfl, rfl⟩
  · clear * - hfin
    refine reach_of_forIn _ ?_ hfin
    intro i _ s r' hr
    obtain ⟨s1, hs1, hr⟩ := Option.bind_eq_some_iff.mp hr
    have e1 := hs1.symm.trans (forIn_range_opt (tagStep _ _) (fun k s => by
      unfold tagStep
      refine Eq.trans ?_ (apply_ite (fun x => some (ForInStep.yield x)) _ _ _).symm
      refine if_congr Iff.rfl rfl ?_
      exact congrArg (fun m : Option (Array Int) => m.bind fun m => some (ForInStep.yield
        (⟨s.1.push (k, (colVec _ k _).toArray), m⟩ : MProd (Array (ℕ × Array Int)) (Array Int))))
        (forIn_range_opt (subStep _ k _) (fun _ _ => rfl))))
    replace e1 := Option.some.inj e1
    refine ⟨⟨if (!s1.1.isEmpty) = true then
        s.1.push { x := mm.keys[i]!.1, y := mm.keys[i]!.2, arcs := s1.1 } else s.1, s1.2⟩, ?_, ?_⟩
    · obtain ⟨hemp, hr⟩ | ⟨hemp, hr⟩ := ite_eq_or hr
      · rw [if_pos hemp]
        exact (Option.some.inj hr).symm
      · rw [if_neg hemp]
        exact (Option.some.inj hr).symm
    · rw [e1]; rfl
  · have h' := Array.all_eq_true_iff_forall_mem.mp h12
    intro v hv
    simpa using h' v (by simpa using hv)

end Build
end UL.Proof_clm_v5

end BBExtract

section BBGroups

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace Build

/-! ## Grouping of widths -/

def wlt (a b : Width) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

def cOf (gs : List (Width × ℕ)) (w : Width) : ℕ := (gs.map fun p => if p.1 = w then p.2 else 0).sum

theorem cOf_addGroup (gs : List (Width × ℕ)) (w w' : Width) :
    cOf (addGroup gs w) w' = cOf gs w' + if w = w' then 1 else 0 := by
  induction gs with
  | nil => simp [addGroup, cOf]
  | cons p gs ih =>
    obtain ⟨v, k⟩ := p
    simp only [addGroup, beq_iff_eq]
    split_ifs with h1 h2 h3 h3 h3 h3
    all_goals simp_all [cOf]
    all_goals (try split_ifs)
    all_goals (try omega)

theorem keys_addGroup (gs : List (Width × ℕ)) (w w' : Width) :
    w' ∈ (addGroup gs w).map (·.1) ↔ w' = w ∨ w' ∈ gs.map (·.1) := by
  induction gs with
  | nil => simp [addGroup]
  | cons p gs ih =>
    obtain ⟨v, k⟩ := p
    simp only [addGroup, beq_iff_eq]
    split_ifs with h1 h2
    · subst h1; simp
    · simp
    · rw [List.map_cons, List.mem_cons, ih, List.map_cons, List.mem_cons]; tauto

theorem sorted_addGroup (gs : List (Width × ℕ)) (w : Width) (h : (gs.map (·.1)).Pairwise wlt) :
    ((addGroup gs w).map (·.1)).Pairwise wlt := by
  induction gs with
  | nil => simp [addGroup]
  | cons p gs ih =>
    obtain ⟨v, k⟩ := p
    simp only [addGroup, beq_iff_eq]
    rw [List.map_cons, List.pairwise_cons] at h
    split_ifs with h1 h2
    · rw [List.map_cons, List.pairwise_cons]; exact h
    · have h2' : wlt w v := by
        simpa [wlt] using h2
      rw [List.map_cons, List.map_cons, List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr h⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h2'
      · have := h.1 a ha
        simp only [wlt] at *; omega
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih h.2⟩
      intro a ha
      rcases (keys_addGroup gs w a).mp ha with rfl | ha
      · have h1' : ¬ (v.1 = a.1 ∧ v.2 = a.2) := fun h => h1 (Prod.ext h.1 h.2)
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h2
        simp only [wlt]; omega
      · exact h.1 a ha

theorem pos_addGroup (gs : List (Width × ℕ)) (w : Width) (h : ∀ p ∈ gs, 0 < p.2) :
    ∀ p ∈ addGroup gs w, 0 < p.2 := by
  induction gs with
  | nil => simp [addGroup]
  | cons p gs ih =>
    obtain ⟨v, k⟩ := p
    have h0 := h (v, k) (by simp)
    have ht : ∀ p ∈ gs, 0 < p.2 := fun p hp => h p (by simp [hp])
    simp only [addGroup, beq_iff_eq]
    split_ifs with h1 h2
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · exact ht p hp
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · exact h p hp
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h0
      · exact ih ht p hp

structure GroupsOK (gs : List (Width × ℕ)) (f : ℕ → Width) (N : ℕ) : Prop where
  sorted : (gs.map (·.1)).Pairwise wlt
  keys : ∀ w, w ∈ gs.map (·.1) ↔ ∃ i < N, f i = w
  count : ∀ w, cOf gs w = ((Finset.range N).filter fun i => f i = w).card

theorem groupsOK (f : ℕ → Width) (N : ℕ) :
    GroupsOK ((List.range N).foldl (fun gs i => addGroup gs (f i)) []) f N := by
  induction N with
  | zero => exact ⟨by simp, by simp, by simp [cOf]⟩
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨sorted_addGroup _ _ ih.sorted, fun w => ?_, fun w => ?_⟩
    · rw [keys_addGroup, ih.keys]
      constructor
      · rintro (rfl | ⟨i, hi, h⟩)
        · exact ⟨N, by omega, rfl⟩
        · exact ⟨i, by omega, h⟩
      · rintro ⟨i, hi, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
        · exact .inr ⟨i, h1, h⟩
        · exact .inl h.symm
    · rw [cOf_addGroup, ih.count, Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp

theorem GroupsOK.nodup {gs : List (Width × ℕ)} {f : ℕ → Width} {N : ℕ} (h : GroupsOK gs f N) :
    (gs.map (·.1)).Nodup := by
  refine h.sorted.imp fun {a b} hab => ?_
  rintro rfl
  simp [wlt] at hab

theorem cOf_get {gs : List (Width × ℕ)} (h : (gs.map (·.1)).Nodup) {l : ℕ} (hl : l < gs.length) :
    cOf gs gs[l].1 = gs[l].2 := by
  induction gs generalizing l with
  | nil => simp at hl
  | cons p gs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    cases l with
    | zero =>
      simp only [List.getElem_cons_zero, cOf, List.map_cons, if_true, List.sum_cons]
      rw [List.sum_eq_zero]
      · rfl
      · intro x hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        rw [if_neg]
        intro he
        exact h.1 (List.mem_map.mpr ⟨q, hq, he⟩)
    | succ l =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hl
      have := ih h.2 hl
      simp only [List.getElem_cons_succ]
      rw [cOf, List.map_cons, List.sum_cons, if_neg, zero_add]
      · exact this
      · intro he
        exact h.1 (he ▸ List.mem_map.mpr ⟨gs[l], by simp, rfl⟩)

/-- The class map and its relation to the arrays `w`, `m`, `step` of `buildLaw`. -/
structure ClassOK {n : ℕ} (R : Fin n → Width) (cl : Fin n → ℕ) (g : ℕ) (w : Array Width)
    (m step : Array ℕ) (sz : ℕ) : Prop where
  lt : ∀ j, cl j < g
  w_eq : ∀ j, w[cl j]! = R j
  m_eq : ∀ l < g, m[l]! = mult cl l
  m_eqD : ∀ l < g, m.getD l 1 = mult cl l
  g_pos : 0 < g
  m0 : mult cl 0 = 1
  cl0 : ∀ j : Fin n, (j : ℕ) = 0 → cl j = 0
  step_eq : ∀ l < g, step[l]! = place (mult cl) l
  sz_eq : sz = place (mult cl) g

theorem step_loop {groups : List (Width × ℕ)} {step : Array ℕ} {sz : ℕ}
    (h : forIn groups (⟨#[1], 2⟩ : MProd (Array ℕ) ℕ) groupStep = some ⟨step, sz⟩)
    (mf : ℕ → ℕ) (h0 : mf 0 = 1) (hm : ∀ l (hl : l < groups.length), mf (l + 1) = groups[l].2) :
    (∀ l < groups.length + 1, step[l]! = place mf l) ∧ sz = place mf (groups.length + 1) := by
  have := list_forIn_option_inv groupStep
    (fun p (s : MProd (Array ℕ) ℕ) => s.1.size = p.length + 1 ∧
      (∀ l < p.length + 1, s.1[l]! = place mf l) ∧ s.2 = place mf (p.length + 1))
    groups [] _ _ ?_ ?_ h
  · simpa using this.2
  · refine ⟨rfl, ?_, ?_⟩
    · intro l hl
      have : l = 0 := by simpa using hl
      subst this; simp [place]
    · simp [place, h0]
  · rintro p x r ⟨q, hq⟩ ⟨st, z⟩ ⟨h1, h2, h3⟩ hr
    simp only [List.nil_append] at hq
    simp only at h1 h2 h3
    unfold groupStep at hr
    split_ifs at hr
    cases hr
    refine ⟨_, rfl, by simp [h1], ?_, ?_⟩
    · intro l hl
      simp only [List.length_append, List.length_singleton] at hl
      have hl' : l < (st.push z).size := by rw [Array.size_push]; omega
      rw [getElem!_pos (st.push z) l hl', Array.getElem_push]
      split_ifs with hlt
      · have := h2 l (by omega)
        rwa [getElem!_pos st l hlt] at this
      · rw [h3]; congr 1; omega
    · simp only [List.length_append, List.length_singleton]
      rw [place_succ mf (p.length + 1), h3]
      congr 2
      have hlt : p.length < groups.length := by rw [hq]; simp
      rw [hm _ hlt]
      simp [hq]

theorem classOK {r : Array Width} (hn : 0 < r.size) {groups : List (Width × ℕ)}
    (hg : groups = (List.range (r.size - 1)).foldl (fun gs i => addGroup gs r[i + 1]!) [])
    {w : Array Width} {m step : Array ℕ} {sz g : ℕ} {x0 y0 : Int}
    (hx : x0 = r[0]!.1) (hy : y0 = r[0]!.2)
    (hw : w = #[(x0, y0)] ++ (groups.map (·.1)).toArray)
    (hm : m = #[1] ++ (groups.map (·.2)).toArray) (hgm : g = m.size)
    (hs : forIn groups (⟨#[1], 2⟩ : MProd (Array ℕ) ℕ) groupStep = some ⟨step, sz⟩) :
    ∃ cl : Fin r.size → ℕ, ClassOK (fun j => r[(j : ℕ)]!) cl g w m step sz := by
  have hG := groupsOK (fun i => r[i + 1]!) (r.size - 1)
  rw [← hg] at hG
  have hlen : g = groups.length + 1 := by rw [hgm, hm]; simp [Nat.add_comm]
  let cl : Fin r.size → ℕ := fun j => if (j : ℕ) = 0 then 0 else (groups.map (·.1)).idxOf r[(j : ℕ)]! + 1
  have hin : ∀ j : Fin r.size, (j : ℕ) ≠ 0 → r[(j : ℕ)]! ∈ groups.map (·.1) := by
    intro j hj
    rw [hG.keys]
    exact ⟨j - 1, by have := j.isLt; omega, by
      show r[(j : ℕ) - 1 + 1]! = r[(j : ℕ)]!
      rw [Nat.sub_add_cancel (by omega)]⟩
  have hlt : ∀ j, cl j < g := by
    intro j
    simp only [cl]
    split_ifs with h
    · omega
    · have := List.idxOf_lt_length_of_mem (hin j h)
      rw [List.length_map] at this; omega
  have hcl0 : ∀ j : Fin r.size, cl j = 0 ↔ (j : ℕ) = 0 := by
    intro j; simp only [cl]; split_ifs with h <;> simp [h]
  have hw0 : w[0]! = r[0]! := by rw [hw, hx, hy]; simp
  have hws : ∀ l (hl : l < groups.length), w[l + 1]! = groups[l].1 := by
    intro l hl
    have h1 : l + 1 < w.size := by rw [hw]; simp; omega
    rw [getElem!_pos w (l + 1) h1]
    subst hw
    rw [Array.getElem_append_right (by simp)]
    simp
  have hms : ∀ l (hl : l < groups.length), ∀ h1 : l + 1 < m.size, m[l + 1] = groups[l].2 := by
    intro l hl h1
    subst hm
    rw [Array.getElem_append_right (by simp)]
    simp
  have hm0 : ∀ h1 : 0 < m.size, m[0] = 1 := by intro h1; subst hm; simp
  have hmult0 : mult cl 0 = 1 := by
    unfold mult cnt
    rw [Finset.card_eq_one]
    refine ⟨⟨0, hn⟩, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hcl0, Fin.ext_iff]
  have hmult : ∀ l (hl : l < groups.length), mult cl (l + 1) = groups[l].2 := by
    intro l hl
    rw [← cOf_get hG.nodup hl, hG.count]
    unfold mult cnt
    have hwl : ∀ j : Fin r.size, cl j = l + 1 ↔ (j : ℕ) ≠ 0 ∧ r[(j : ℕ)]! = groups[l].1 := by
      intro j
      simp only [cl]
      split_ifs with h
      · simp [h]
      · simp only [Nat.add_right_cancel_iff, ne_eq, h, not_false_eq_true, true_and]
        constructor
        · intro h2
          have h3 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hin j h))
          rw [← h3]
          simp only [h2, List.getElem_map]
        · intro h2
          rw [h2]
          have := hG.nodup.idxOf_getElem l (by simpa using hl)
          simpa using this
    refine Finset.card_bij (fun j _ => (j : ℕ) - 1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hwl] at hj
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by have := j.isLt; omega, ?_⟩
      rw [Nat.sub_add_cancel (by omega)]; exact hj.2
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hwl] at ha hb
      simp only at hab
      apply Fin.ext; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨⟨i + 1, by omega⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hwl]
      exact ⟨by simp, hi.2⟩
  have hmm : ∀ l < g, ∀ h1 : l < m.size, m[l] = mult cl l := by
    intro l hl h1
    cases l with
    | zero => rw [hm0, hmult0]
    | succ l => rw [hms l (by omega), hmult l (by omega)]
  obtain ⟨hst, hsz⟩ := step_loop hs (mult cl) hmult0 hmult
  refine ⟨cl, hlt, ?_, ?_, ?_, by omega, hmult0, fun j hj => (hcl0 j).mpr hj, ?_, ?_⟩
  · intro j
    by_cases h : (j : ℕ) = 0
    · show w[cl j]! = r[(j : ℕ)]!
      rw [(hcl0 j).mpr h, hw0, h]
    · show w[cl j]! = r[(j : ℕ)]!
      have h2 := List.idxOf_lt_length_of_mem (hin j h)
      have h3 := List.getElem_idxOf h2
      rw [List.length_map] at h2
      have : cl j = (groups.map (·.1)).idxOf r[(j : ℕ)]! + 1 := by simp [cl, h]
      rw [this, hws _ h2]
      simpa only [List.getElem_map] using h3
  · intro l hl
    rw [getElem!_pos m l (hgm ▸ hl)]
    exact hmm l hl _
  · intro l hl
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hgm ▸ hl)]
    exact hmm l hl _
  · rw [hlen]; exact hst
  · rw [hlen]; exact hsz

end Build
end UL.Proof_clm_v5

end BBGroups

section BBMain

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check
open Finset

namespace Build

/-! ## The main loop -/

section
variable {n : ℕ} {R : Fin n → Width} {cl : Fin n → ℕ} {g : ℕ} {w : Array Width}
  {m step : Array ℕ} {sz : ℕ}

/-- Position (integer path) of the composition with index `i`. -/
def posX (cl : Fin n → ℕ) (g : ℕ) (w : Array Width) (i : ℕ) : Int :=
  ∑ l ∈ range g, (dig (mult cl) i l : Int) * w[l]!.1
def posY (cl : Fin n → ℕ) (g : ℕ) (w : Array Width) (i : ℕ) : Int :=
  ∑ l ∈ range g, (dig (mult cl) i l : Int) * w[l]!.2

theorem sum_cnt_mul (hC : ClassOK R cl g w m step sz) (f : Width → Int) (S : Finset (Fin n)) :
    ∑ j ∈ S, f (R j) = ∑ l ∈ range g, (cnt cl S l : Int) * f w[l]! := by
  rw [← sum_fiberwise_of_maps_to (s := S) (t := range g) (g := cl) (f := fun j => f (R j))
    (fun j _ => mem_range.mpr (hC.lt j))]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl (g := fun _ => f w[l]!) fun j hj => by
    rw [← (mem_filter.mp hj).2, hC.w_eq]]
  rw [sum_const, nsmul_eq_mul]; rfl

theorem path_pos (hC : ClassOK R cl g w m step sz) (S : Finset (Fin n)) :
    ∑ j ∈ S, (R j).1 = posX cl g w (idx g cl S) ∧ ∑ j ∈ S, (R j).2 = posY cl g w (idx g cl S) := by
  constructor
  · rw [sum_cnt_mul hC Prod.fst]
    exact sum_congr rfl fun l hl => by rw [dig_idx S (mem_range.mp hl)]
  · rw [sum_cnt_mul hC Prod.snd]
    exact sum_congr rfl fun l hl => by rw [dig_idx S (mem_range.mp hl)]

theorem exists_of_mult {l : ℕ} (h : 0 < mult cl l) : ∃ j, cl j = l := by
  unfold mult cnt at h
  obtain ⟨j, hj⟩ := card_pos.mp h
  exact ⟨j, (mem_filter.mp hj).2⟩

theorem w_nonneg (hC : ClassOK R cl g w m step sz) (hR : ∀ j, 0 ≤ (R j).1 ∧ 0 ≤ (R j).2) {l : ℕ}
    (i : ℕ) (h : dig (mult cl) i l ≠ 0) : 0 ≤ w[l]!.1 ∧ 0 ≤ w[l]!.2 := by
  have h1 : 0 < mult cl l := by have := dig_le (mult cl) i l; omega
  obtain ⟨j, hj⟩ := exists_of_mult h1
  have := hR j
  rw [← hC.w_eq, hj] at this
  exact this

theorem w_nonneg' (hC : ClassOK R cl g w m step sz) (hR : ∀ j, 0 ≤ (R j).1 ∧ 0 ≤ (R j).2) (l : ℕ) :
    mult cl l = 0 ∨ 0 ≤ w[l]!.1 ∧ 0 ≤ w[l]!.2 := by
  rcases Nat.eq_zero_or_pos (mult cl l) with h | h1
  · exact .inl h
  obtain ⟨j, hj⟩ := exists_of_mult h1
  have := hR j
  rw [← hC.w_eq, hj] at this
  exact .inr this

theorem pos_bounds (hC : ClassOK R cl g w m step sz) (hR : ∀ j, 0 ≤ (R j).1 ∧ 0 ≤ (R j).2) (i : ℕ) :
    0 ≤ posX cl g w i ∧ posX cl g w i ≤ ∑ j, (R j).1 ∧
    0 ≤ posY cl g w i ∧ posY cl g w i ≤ ∑ j, (R j).2 := by
  have t : ∀ l, (0 : Int) ≤ dig (mult cl) i l * w[l]!.1 ∧
      (dig (mult cl) i l : Int) * w[l]!.1 ≤ cnt cl univ l * w[l]!.1 ∧
      (0 : Int) ≤ dig (mult cl) i l * w[l]!.2 ∧
      (dig (mult cl) i l : Int) * w[l]!.2 ≤ cnt cl univ l * w[l]!.2 := by
    intro l
    have h1 := dig_le (mult cl) i l
    have h2 : ((dig (mult cl) i l : ℕ) : Int) ≤ cnt cl univ l := by exact_mod_cast h1
    rcases w_nonneg' hC hR l with h | ⟨a, b⟩
    · have h3 : dig (mult cl) i l = 0 := by omega
      have h4 : cnt cl univ l = 0 := h
      rw [h3, h4]; simp
    · exact ⟨by positivity, mul_le_mul_of_nonneg_right h2 a, by positivity,
        mul_le_mul_of_nonneg_right h2 b⟩
  refine ⟨sum_nonneg fun l _ => (t l).1, ?_, sum_nonneg fun l _ => (t l).2.2.1, ?_⟩
  · rw [sum_cnt_mul hC Prod.fst]; exact sum_le_sum fun l _ => (t l).2.1
  · rw [sum_cnt_mul hC Prod.snd]; exact sum_le_sum fun l _ => (t l).2.2.2

theorem decode_spec (hC : ClassOK R cl g w m step sz) (i : ℕ) :
    (decode g step m w i).1 = tot g cl i ∧ (decode g step m w i).2.1.size = g ∧
    (∀ l < g, (decode g step m w i).2.1[l]! = dig (mult cl) i l) ∧
    (decode g step m w i).2.2.1 = posX cl g w i ∧ (decode g step m w i).2.2.2 = posY cl g w i := by
  refine loop_inv (n := g) (b := (⟨0, Array.mkEmpty g, 0, 0⟩ : DecSt)) (g := decStep step m w i)
    (fun k s => s.1 = ∑ l ∈ range k, dig (mult cl) i l ∧ s.2.1.size = k ∧
      (∀ l < k, s.2.1[l]! = dig (mult cl) i l) ∧
      s.2.2.1 = ∑ l ∈ range k, (dig (mult cl) i l : Int) * w[l]!.1 ∧
      s.2.2.2 = ∑ l ∈ range k, (dig (mult cl) i l : Int) * w[l]!.2)
    ⟨by simp, by simp, by simp, by simp, by simp⟩ ?_
  rintro k hk ⟨j, ks, x, y⟩ ⟨h1, h2, h3, h4, h5⟩
  simp only at h1 h2 h3 h4 h5
  have e : i / step[k]! % (m[k]! + 1) = dig (mult cl) i k := by
    rw [hC.step_eq k hk, hC.m_eq k hk]; rfl
  simp only [decStep, e]
  refine ⟨by rw [sum_range_succ, h1], by simp [h2], ?_, by rw [sum_range_succ, h4],
    by rw [sum_range_succ, h5]⟩
  intro l hl
  have hl' : l < (ks.push (dig (mult cl) i k)).size := by rw [Array.size_push]; omega
  rw [getElem!_pos (ks.push (dig (mult cl) i k)) l hl', Array.getElem_push]
  split_ifs with hlt
  · have := h3 l (by omega)
    rwa [getElem!_pos ks l hlt] at this
  · congr 1; omega

theorem compSum_le (hC : ClassOK R cl g w m step sz) {i : ℕ} (hi : i < place (mult cl) g)
    {ks : Array ℕ} (hks : ∀ l < g, ks[l]! = dig (mult cl) i l) {comp : Array Int}
    (hcomp : ∀ i' < i, (rd comp i' : ℝ) ≤ (2 : ℝ) ^ 54 * HH g cl i') :
    ((compSum n g step m ks (tot g cl i) comp i : Int) : ℝ) ≤ (2 : ℝ) ^ 54 * HH g cl i := by
  have hWr : ((W : Int) : ℝ) = (2 : ℝ) ^ 54 := by norm_num [W]
  let T : ℕ → ℝ := fun l => if dig (mult cl) i l ≠ 0 then
      HH g cl (i - place (mult cl) l) *
        (((mult cl l : ℝ) - dig (mult cl) i l + 1) / ((n : ℝ) - tot g cl i + 1)) else 0
  have key : ((compSum n g step m ks (tot g cl i) comp i : Int) : ℝ) ≤
      (((if (i == 0) = true then W else 0 : Int)) : ℝ) + (2 : ℝ) ^ 54 * ∑ l ∈ range g, T l := by
    refine loop_inv (n := g) (b := (if (i == 0) = true then W else 0 : Int))
      (g := sumStep n step m ks (tot g cl i) comp i)
      (fun k s => (s : ℝ) ≤ (((if (i == 0) = true then W else 0 : Int)) : ℝ) +
        (2 : ℝ) ^ 54 * ∑ l ∈ range k, T l) (by simp) ?_
    intro k hk s ih
    rw [sum_range_succ, mul_add, ← add_assoc]
    unfold sumStep
    rw [hks k hk, hC.step_eq k hk, hC.m_eq k hk]
    by_cases hd : dig (mult cl) i k = 0
    · simp only [hd, bne_self_eq_false, Bool.false_eq_true, if_false, T, ne_eq, not_true_eq_false,
        mul_zero, add_zero]
      exact ih
    · have hd' : (dig (mult cl) i k != 0) = true := by simpa using hd
      rw [if_pos hd']
      rw [Int.cast_add]
      refine add_le_add ih ?_
      obtain ⟨hp, -⟩ := dig_sub _ hd
      have hpp := place_pos (mult cl) k
      have hj := tot_le hC.lt i
      have hdl := dig_le (mult cl) i k
      have hden : (0 : Int) < (n : Int) - (tot g cl i : ℕ) + 1 := by omega
      have hnum : (0 : ℝ) ≤ (mult cl k : ℝ) - dig (mult cl) i k + 1 := by
        have : (dig (mult cl) i k : ℝ) ≤ mult cl k := by exact_mod_cast hdl
        linarith
      have hdenr : (0 : ℝ) < (n : ℝ) - (tot g cl i : ℕ) + 1 := by exact_mod_cast hden
      refine (idiv_le hden).trans ?_
      simp only [T, ne_eq, hd, not_false_eq_true, if_true]
      push_cast
      rw [mul_div_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcomp _ (by omega)) (div_nonneg hnum hdenr.le)
  refine key.trans ?_
  by_cases h0 : i = 0
  · subst h0
    have hT : ∑ l ∈ range g, T l = 0 := sum_eq_zero fun l _ => by simp [T, dig]
    rw [hT]
    simp only [beq_self_eq_true, if_true, mul_zero, add_zero, hWr]
    have := HH_zero (g := g) (cl := cl)
    nlinarith
  · rw [HH_rec hC.lt hi h0]
    simp [h0]

/-! ### Weights of one composition -/

theorem tag_eq (τ : Fin 4) (e : Fin 2) : e = 0 ∧ 2 * (τ : ℕ) + (e : ℕ) = 2 * τ ∨ e = 1 ∧ 2 * (τ : ℕ) + (e : ℕ) = 2 * τ + 1 := by
  fin_cases e <;> simp

theorem wt_bound (hprob : ProbOK) (hn : n < 370) (hC : ClassOK R cl g w m step sz) {i : ℕ} {s : Int}
    (hs0 : 0 ≤ s) (hs : (s : ℝ) ≤ (2 : ℝ) ^ 54 * HH g cl i) {ks : Array ℕ}
    (hks : ∀ l < g, ks.getD l 0 = dig (mult cl) i l) (β : Option (Fin n)) (τ : Fin 4) (e : Fin 2) :
    ((rd (compWeights paperCtx n (tot g cl i) g (g + 1) m ks s)
      ((2 * (τ : ℕ) + e) * (g + 1) + rivalClass cl g β) : Int) : ℝ) ≤ (2 : ℝ) ^ 54 * MM g cl β i τ e := by
  obtain ⟨h1, h2, h3⟩ := compWeights_spec paperCtx n (tot g cl i) g m ks s τ τ.isLt
  rcases tag_eq τ e with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> rw [he] <;> cases β with
  | none =>
    simp only [rivalClass]
    first
      | (rw [h2]; exact (wt_none_zero hprob hn hC.lt hs0 hs τ).2)
      | (rw [h3]; exact (wt_none_one hprob hn hC.lt hs0 hs τ).2)
  | some a =>
    simp only [rivalClass]
    obtain ⟨q1, q2⟩ := h1 (cl a) (hC.lt a)
    rw [hC.m_eqD _ (hC.lt a), hks _ (hC.lt a)] at q1 q2
    first
      | (rw [q1]; exact (wt_some_zero hprob hn hC.lt hs0 hs a τ).2)
      | (rw [q2]; exact (wt_some_one hprob hn hC.lt hs0 hs a τ).2)

theorem wt_nonneg (hprob : ProbOK) (hn : n < 370) (hC : ClassOK R cl g w m step sz) {i : ℕ} {s : Int}
    (hs0 : 0 ≤ s) {ks : Array ℕ}
    (hks : ∀ l < g, ks.getD l 0 = dig (mult cl) i l) {h : ℕ} (hh : h < TT * (g + 1)) :
    0 ≤ rd (compWeights paperCtx n (tot g cl i) g (g + 1) m ks s) h := by
  have hJ : 0 < g + 1 := by omega
  have hTT : TT = 8 := rfl
  rw [hTT] at hh
  have hq : h / (g + 1) < 8 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hh)
  have hl : h % (g + 1) < g + 1 := Nat.mod_lt _ hJ
  have hdec : h = (h / (g + 1)) * (g + 1) + h % (g + 1) := by rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
  generalize h / (g + 1) = q at *
  generalize h % (g + 1) = l at *
  subst hdec
  have hτ : q / 2 < 4 := by omega
  obtain ⟨h1, h2, h3⟩ := compWeights_spec paperCtx n (tot g cl i) g m ks s (q / 2) hτ
  have hj := tot_le hC.lt i
  have hW : (0 : Int) ≤ W := by decide
  have p1 := (hprob n (tot g cl i) (q / 2) hj hn.le hτ).1
  have p2 := (hprob (n + 1) (tot g cl i) (q / 2) (by omega) (by omega) hτ).1
  have p3 := (hprob (n + 1) (tot g cl i + 1) (q / 2) (by omega) (by omega) hτ).1
  have hq2 : q = 2 * (q / 2) ∨ q = 2 * (q / 2) + 1 := by omega
  rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
  · obtain ⟨q1, q2⟩ := h1 l hl
    rw [hC.m_eqD _ hl, hks _ hl] at q1 q2
    have hd := dig_le (mult cl) i l
    rcases hq2 with e | e
    · rw [e, q1]
      exact Int.ediv_nonneg (mul_nonneg (Int.ediv_nonneg (mul_nonneg p1 hs0) hW) (by omega)) (by positivity)
    · rw [e, q2]
      exact Int.ediv_nonneg (mul_nonneg (Int.ediv_nonneg (mul_nonneg p1 hs0) hW) (by omega)) (by positivity)
  · subst hl
    rcases hq2 with e | e
    · rw [e, h2]
      exact Int.ediv_nonneg (mul_nonneg (Int.ediv_nonneg (mul_nonneg p2 hs0) hW) (by omega)) (by positivity)
    · rw [e, h3]
      exact Int.ediv_nonneg (mul_nonneg (Int.ediv_nonneg (mul_nonneg p3 hs0) hW) (by omega)) (by positivity)

/-! ### Deposits of one composition -/

/-- Fraction of a composition's mass deposited at `key`. -/
noncomputable def fr (dep : List (Width × ℝ)) (key : Width) : ℝ :=
  (dep.map fun d => if d.1 = key then d.2 else 0).sum

structure DepOK (X Y : Int) (dep : List (Width × ℝ)) : Prop where
  nonneg : ∀ d ∈ dep, 0 ≤ d.2
  total : (dep.map fun d => d.2).sum = 1
  baryX : (dep.map fun d => d.2 * (d.1.1 : ℝ)).sum = X
  baryY : (dep.map fun d => d.2 * (d.1.2 : ℝ)).sum = Y

structure KnotOK (ks : Array Int) (common : Int) : Prop where
  size : 2 ≤ ks.size
  size2 : ks.size ≤ 2 ^ 64
  first : rd ks 0 = 0
  last : rd ks (ks.size - 1) = common
  mono : ∀ i j, i < j → j < ks.size → rd ks i < rd ks j

theorem KnotOK.bracket {ks : Array Int} {common : Int} (h : KnotOK ks common) {v : Int} (h0 : 0 ≤ v)
    (h1 : v ≤ common) :
    0 ≤ rd ks (upperIdx ks v - 1) ∧ rd ks (upperIdx ks v - 1) ≤ v ∧ v ≤ rd ks (upperIdx ks v) ∧
      rd ks (upperIdx ks v) ≤ common ∧ rd ks (upperIdx ks v - 1) < rd ks (upperIdx ks v) := by
  obtain ⟨a1, a2, a3, a4⟩ := upperIdx_spec ks v h.size h.size2 (h.first ▸ h0) (h.last ▸ h1)
  have hs := h.size
  refine ⟨?_, a3, a4, ?_, h.mono _ _ (by omega) (by omega)⟩
  · rcases Nat.eq_zero_or_pos (upperIdx ks v - 1) with h2 | h2
    · rw [h2, h.first]
    · rw [← h.first]; exact (h.mono _ _ h2 (by omega)).le
  · rcases Nat.lt_or_ge (upperIdx ks v) (ks.size - 1) with h2 | h2
    · rw [← h.last]; exact (h.mono _ _ h2 (by omega)).le
    · rw [show upperIdx ks v = ks.size - 1 by omega, h.last]

structure MainInv (cl : Fin n → ℕ) (g : ℕ) (w : Array Width) (X Y : Int) (i : ℕ)
    (s : MProd (Array Int) MassMap) (dep : ℕ → List (Width × ℝ)) : Prop where
  csize : s.1.size = i
  comp : ∀ i' < i, (rd s.1 i' : ℝ) ≤ (2 : ℝ) ^ 54 * HH g cl i'
  wf : MMWF (TT * (g + 1)) s.2
  keys : ∀ k ∈ s.2.keys.toList, 0 ≤ k.1 ∧ k.1 ≤ X ∧ 0 ≤ k.2 ∧ k.2 ≤ Y
  depok : ∀ i' < i, DepOK (posX cl g w i') (posY cl g w i') (dep i')
  supp : ∀ i' < i, ∀ d ∈ dep i', d.2 ≠ 0 → d.1 ∈ s.2.keys.toList
  nonneg : ∀ key, ∀ h < TT * (g + 1), 0 ≤ mget s.2 key h
  le : ∀ key (β : Option (Fin n)) (τ : Fin 4) (e : Fin 2),
    ((mget s.2 key ((2 * (τ : ℕ) + e) * (g + 1) + rivalClass cl g β) : Int) : ℝ) ≤
      (2 : ℝ) ^ 54 * ∑ i' ∈ range i, MM g cl β i' τ e * fr (dep i') key

theorem rivalClass_lt (hC : ClassOK R cl g w m step sz) (β : Option (Fin n)) :
    rivalClass cl g β < g + 1 := by
  cases β with
  | none => exact Nat.lt_succ_self g
  | some a => exact (hC.lt a).trans (Nat.lt_succ_self g)

theorem tagIdx_lt (hC : ClassOK R cl g w m step sz) (β : Option (Fin n)) (τ : Fin 4) (e : Fin 2) :
    (2 * (τ : ℕ) + e) * (g + 1) + rivalClass cl g β < TT * (g + 1) := by
  have h1 := rivalClass_lt hC β
  have h2 : 2 * (τ : ℕ) + e + 1 ≤ 8 := by have := τ.isLt; have := e.isLt; omega
  have h3 := Nat.mul_le_mul_right (g + 1) h2
  have hTT : TT = 8 := rfl
  rw [hTT]; nlinarith

theorem MM_nonneg (β : Option (Fin n)) (i : ℕ) (τ : Fin 4) (e : Fin 2) : 0 ≤ MM g cl β i τ e :=
  sum_nonneg fun _ _ => trueMass_nonneg _ _ _ _

theorem div_dep {v num den : Int} {x : ℝ} (hd : 0 < den) (hn : 0 ≤ num) (hv : (v : ℝ) ≤ x) :
    ((v * num / den : Int) : ℝ) ≤ x * ((num : ℝ) / den) := by
  have hdr : (0 : ℝ) < den := by exact_mod_cast hd
  have hnr : (0 : ℝ) ≤ num := by exact_mod_cast hn
  refine (idiv_le hd).trans ?_
  push_cast
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hv (by positivity)

theorem main_step (hprob : ProbOK) (hn : n < 370) (hC : ClassOK R cl g w m step sz)
    (hR : ∀ j, 0 ≤ (R j).1 ∧ 0 ≤ (R j).2) {x0 y0 ex ey common : Int} {knots0 : Array Int}
    (hx0 : x0 = w[0]!.1) (hy0 : y0 = w[0]!.2)
    (hex : ex = ∑ j, (R j).1 - x0) (hey : ey = ∑ j, (R j).2 - y0)
    (hk : knots0.isEmpty = true ∨
      (KnotOK knots0 common ∧ 0 < common ∧ ex / common * common = ex ∧ ey / common * common = ey))
    {i : ℕ} (hi : i < sz) {s s' : MProd (Array Int) MassMap} {dep : ℕ → List (Width × ℝ)}
    (hI : MainInv cl g w (∑ j, (R j).1) (∑ j, (R j).2) i s dep)
    (hr : MainRel paperCtx n g step m w x0 y0 ex ey common knots0 i s s') :
    ∃ dep', MainInv cl g w (∑ j, (R j).1) (∑ j, (R j).2) (i + 1) s' dep' := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := decode_spec hC i
  unfold MainRel at hr
  simp only [d1, d4, d5] at hr
  generalize hks : (decode g step m w i).2.1 = ks at *
  obtain ⟨h0, -, hs1, hr⟩ := hr
  have hsum := compSum_le hC (hC.sz_eq ▸ hi) d3 hI.comp
  generalize compSum n g step m ks (tot g cl i) s.1 i = sm at *
  have d3' : ∀ l < g, ks.getD l 0 = dig (mult cl) i l := by
    intro l hl
    rw [← d3 l hl, getElem!_pos ks l (d2 ▸ hl), Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (d2 ▸ hl)]
    rfl
  have hwb := fun β τ e => wt_bound hprob hn hC h0 hsum d3' β τ e
  have hwn := fun h (hh : h < TT * (g + 1)) => wt_nonneg hprob hn hC h0 d3' hh
  generalize compWeights paperCtx n (tot g cl i) g (g + 1) m ks sm = wt at *
  -- reduction to the deposits of this composition
  suffices H : ∃ ds : List (Width × ℝ), DepOK (posX cl g w i) (posY cl g w i) ds ∧
      MMWF (TT * (g + 1)) s'.2 ∧
      (∀ k ∈ s'.2.keys.toList, 0 ≤ k.1 ∧ k.1 ≤ ∑ j, (R j).1 ∧ 0 ≤ k.2 ∧ k.2 ≤ ∑ j, (R j).2) ∧
      (∀ k ∈ s.2.keys.toList, k ∈ s'.2.keys.toList) ∧ (∀ d ∈ ds, d.2 ≠ 0 → d.1 ∈ s'.2.keys.toList) ∧
      (∀ key, ∀ h < TT * (g + 1), 0 ≤ mget s'.2 key h ∧
        ∀ x : ℝ, 0 ≤ x → (rd wt h : ℝ) ≤ x → (mget s'.2 key h : ℝ) ≤ mget s.2 key h + x * fr ds key) by
    obtain ⟨ds, k1, k2, k3, k4, k5, k6⟩ := H
    have hupd : ∀ i' < i, (if i' = i then ds else dep i') = dep i' := fun i' h => if_neg h.ne
    refine ⟨fun k => if k = i then ds else dep k, ?_, ?_, k2, k3, ?_, ?_, fun key h hh => (k6 key h hh).1, ?_⟩
    · rw [hs1, Array.size_push, hI.csize]
    · intro i' hi'
      rw [hs1, rd_push, hI.csize]
      split_ifs with h
      · rw [h]; exact hsum
      · exact hI.comp i' (by omega)
    · intro i' hi'
      by_cases h : i' = i
      · simp only [h, if_true]; exact k1
      · simp only [h, if_false]; exact hI.depok i' (by omega)
    · intro i' hi' d hd hd0
      by_cases h : i' = i
      · simp only [h, if_true] at hd; exact k5 d hd hd0
      · simp only [h, if_false] at hd; exact k4 _ (hI.supp i' (by omega) d hd hd0)
    · intro key β τ e
      rw [sum_range_succ, if_pos rfl, sum_congr rfl fun i' hi' => by rw [hupd i' (mem_range.mp hi')],
        mul_add ((2 : ℝ) ^ 54)]
      refine ((k6 key _ (tagIdx_lt hC β τ e)).2 _ (mul_nonneg (by positivity) (MM_nonneg β i τ e))
        (hwb β τ e)).trans ?_
      have := hI.le key β τ e
      rw [← mul_assoc]
      linarith
  have hpb := pos_bounds hC hR i
  split_ifs at hr with hemp
  · obtain ⟨e1, e2, e3⟩ := deposit_spec hI.wf wt (posX cl g w i, posY cl g w i) 1 1
    rw [← hr] at e1 e2 e3
    refine ⟨[((posX cl g w i, posY cl g w i), 1)], ⟨by simp, by simp, by simp, by simp⟩, e1, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rcases (e3 k).mp hk with h | ⟨_, rfl⟩
      · exact hI.keys k h
      · exact hpb
    · intro k hk; exact (e3 k).mpr (.inl hk)
    · intro d hd _
      rw [List.mem_singleton] at hd
      subst hd
      exact (e3 _).mpr (.inr ⟨one_ne_zero, rfl⟩)
    · intro key h hh
      rw [e2 key h hh]
      have a1 := hI.nonneg key h hh
      have a2 := hwn h hh
      constructor
      · split_ifs
        · simpa using add_nonneg a1 a2
        · simpa using a1
      · intro x hx hwx
        simp only [fr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        split_ifs <;> simp [hwx]
  · obtain ⟨hK, hcpos, hexd, heyd⟩ := hk.resolve_left hemp
    obtain ⟨f, d, k0, v, lk, hk', hf, hd, hk0, ⟨v0, v1, vx, vy⟩, hlk, hhk, hr⟩ := hr
    obtain ⟨b1, b2, b3, b4, b5⟩ := hK.bracket v0 v1
    rw [← hlk] at b1 b2 b5
    rw [← hhk] at b3 b4 b5
    have hnum1 : 0 ≤ hk' - v := by omega
    have hnum2 : 0 ≤ v - lk := by omega
    have hden : 0 < hk' - lk := by omega
    have hdenr : (0 : ℝ) < (hk' : ℝ) - lk := by exact_mod_cast hden
    obtain ⟨e1, e2, e3⟩ := deposit_spec hI.wf wt (x0 * k0 + f * lk, y0 * k0 + d * lk) (hk' - v) (hk' - lk)
    obtain ⟨e1', e2', e3'⟩ := deposit_spec e1 wt (x0 * k0 + f * hk', y0 * k0 + d * hk') (v - lk) (hk' - lk)
    rw [← hr] at e1' e2' e3'
    -- geometry
    have hk0b : 0 ≤ k0 ∧ k0 ≤ 1 := by
      rw [hk0, d3 0 hC.g_pos]
      have := dig_le (mult cl) i 0
      rw [hC.m0] at this
      omega
    have hw0 : 0 ≤ x0 ∧ 0 ≤ y0 := by
      rw [hx0, hy0]
      exact (w_nonneg' hC hR 0).resolve_left (by rw [hC.m0]; exact one_ne_zero)
    have hall := pos_bounds hC hR (i := 0)
    have hexn : 0 ≤ ex ∧ 0 ≤ ey := by
      have h1 := sum_cnt_mul hC Prod.fst univ
      have h2 := sum_cnt_mul hC Prod.snd univ
      have t : ∀ l, (0 : Int) ≤ cnt cl univ l * w[l]!.1 ∧ (0 : Int) ≤ cnt cl univ l * w[l]!.2 := by
        intro l
        rcases w_nonneg' hC hR l with h | ⟨a, b⟩
        · have h4 : cnt cl univ l = 0 := h
          rw [h4]; simp
        · exact ⟨by positivity, by positivity⟩
      have hm0 : cnt cl univ 0 = 1 := hC.m0
      have u1 := single_le_sum (fun l _ => (t l).1) (mem_range.mpr hC.g_pos)
      have u2 := single_le_sum (fun l _ => (t l).2) (mem_range.mpr hC.g_pos)
      rw [hm0] at u1 u2
      rw [← h1] at u1
      rw [← h2] at u2
      rw [← hx0] at u1
      rw [← hy0] at u2
      push_cast at u1 u2
      omega
    have hfn : 0 ≤ f := hf ▸ Int.ediv_nonneg hexn.1 hcpos.le
    have hdn : 0 ≤ d := hd ▸ Int.ediv_nonneg hexn.2 hcpos.le
    rw [← hf] at hexd
    rw [← hd] at heyd
    have hbnd : ∀ z, 0 ≤ z → z ≤ common →
        0 ≤ x0 * k0 + f * z ∧ x0 * k0 + f * z ≤ ∑ j, (R j).1 ∧
        0 ≤ y0 * k0 + d * z ∧ y0 * k0 + d * z ≤ ∑ j, (R j).2 := by
      intro z z0 z1
      have a1 := mul_le_mul_of_nonneg_left z1 hfn
      have a2 := mul_le_mul_of_nonneg_left z1 hdn
      have a3 := mul_le_mul_of_nonneg_left hk0b.2 hw0.1
      have a4 := mul_le_mul_of_nonneg_left hk0b.2 hw0.2
      have a5 := mul_nonneg hw0.1 hk0b.1
      have a6 := mul_nonneg hw0.2 hk0b.1
      have a7 := mul_nonneg hfn z0
      have a8 := mul_nonneg hdn z0
      refine ⟨by omega, by linarith, by omega, by linarith⟩
    refine ⟨[((x0 * k0 + f * lk, y0 * k0 + d * lk), ((hk' : ℝ) - v) / (hk' - lk)),
      ((x0 * k0 + f * hk', y0 * k0 + d * hk'), ((v : ℝ) - lk) / (hk' - lk))], ?_, e1', ?_, ?_, ?_, ?_⟩
    · have hn1 : (0 : ℝ) ≤ (hk' : ℝ) - v := by exact_mod_cast hnum1
      have hn2 : (0 : ℝ) ≤ (v : ℝ) - lk := by exact_mod_cast hnum2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> simp only <;> positivity
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        field_simp; ring
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, vx]
        push_cast
        field_simp; ring
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, vy]
        push_cast
        field_simp; ring
    · intro k hk
      rcases (e3' k).mp hk with h | ⟨_, rfl⟩
      · rcases (e3 k).mp h with h | ⟨_, rfl⟩
        · exact hI.keys k h
        · exact hbnd lk b1 (by omega)
      · exact hbnd hk' (by omega) b4
    · intro k hk; exact (e3' k).mpr (.inl ((e3 k).mpr (.inl hk)))
    · intro d hd hd0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · refine (e3' _).mpr (.inl ((e3 _).mpr (.inr ⟨?_, rfl⟩)))
        rintro h
        apply hd0
        have : (hk' : ℝ) - v = 0 := by exact_mod_cast h
        simp [this]
      · refine (e3' _).mpr (.inr ⟨?_, rfl⟩)
        rintro h
        apply hd0
        have : (v : ℝ) - lk = 0 := by exact_mod_cast h
        simp [this]
    · intro key h hh
      rw [e2' key h hh, e2 key h hh]
      have a1 := hI.nonneg key h hh
      have a2 := hwn h hh
      have c1 : 0 ≤ rd wt h * (hk' - v) / (hk' - lk) := Int.ediv_nonneg (mul_nonneg a2 hnum1) hden.le
      have c2 : 0 ≤ rd wt h * (v - lk) / (hk' - lk) := Int.ediv_nonneg (mul_nonneg a2 hnum2) hden.le
      constructor
      · split_ifs <;> omega
      · intro x hx hwx
        have t1 := div_dep hden hnum1 hwx
        have t2 := div_dep hden hnum2 hwx
        push_cast at t1 t2
        simp only [fr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [mul_add]
        split_ifs <;> push_cast <;> linarith

theorem main_inv_zero (X Y : Int) (sz : ℕ) :
    MainInv cl g w X Y 0 ⟨Array.mkEmpty sz, {}⟩ (fun _ => []) where
  csize := by simp
  comp := by simp
  wf := wf_empty _
  keys := by simp
  depok := by simp
  supp := by simp
  nonneg := by intro key h _; rw [mget_empty]
  le := by intro key β τ e; rw [mget_empty]; simp

end

end Build
end UL.Proof_clm_v5

end BBMain

section BBFinal

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace Build

/-! ## The final loop: kept and dropped arcs -/

/-- The rational arc of one position and one column. -/
def arcOf (K : Int) (J : ℕ) (key : Width) (items : Array Int) (k : ℕ) : ArcQ :=
  { x := (key.1 : ℚ) / (100000000 * (K : ℚ))
    y := (key.2 : ℚ) / (100000000 * (K : ℚ))
    cls := Fin.ofNat 4 (k / 2)
    bit := Fin.ofNat 2 (k % 2)
    wt := (colVec J k items).map qW }

def arcG (K : Int) (key : Width) (p : ℕ × Array Int) : ArcQ :=
  { x := (key.1 : ℚ) / (100000000 * (K : ℚ))
    y := (key.2 : ℚ) / (100000000 * (K : ℚ))
    cls := Fin.ofNat 4 (p.1 / 2)
    bit := Fin.ofNat 2 (p.1 % 2)
    wt := p.2.toList.map qW }

def grpArcs (K : Int) (l : List ArcGroup) : List ArcQ :=
  l.flatMap fun grp => grp.arcs.toList.map fun p => arcG K (grp.x, grp.y) p

def wsum (c : ℕ) (l : List ArcQ) : ℚ := (l.map fun a => a.wt.getD c 0).sum

theorem wsum_append (c : ℕ) (l l' : List ArcQ) : wsum c (l ++ l') = wsum c l + wsum c l' := by
  simp [wsum]

theorem colVec_getD (J k : ℕ) (items : Array Int) {c : ℕ} (hc : c < J) :
    ((colVec J k items).map qW).getD c 0 = qW (rd items (k * J + c)) := by
  simp [colVec, hc]

theorem subLoop_spec (J k : ℕ) (items ms : Array Int) (hms : ms.size = J) :
    (loop (subStep J k items) ms J).size = J ∧
    ∀ l < J, rd (loop (subStep J k items) ms J) l = rd ms l - rd items (k * J + l) := by
  have := loop_inv (n := J) (b := ms) (g := subStep J k items)
    (fun t s => s.size = J ∧ (∀ l < t, rd s l = rd ms l - rd items (k * J + l)) ∧
      ∀ l, t ≤ l → rd s l = rd ms l)
    ⟨hms, by intro h hh; omega, fun _ _ => rfl⟩ ?_
  · exact ⟨this.1, this.2.1⟩
  · rintro t ht s ⟨s1, s2, s3⟩
    unfold subStep
    refine ⟨by simp [s1], fun h hh => ?_, fun h hh => ?_⟩
    · rw [rd_set]
      split_ifs with hc
      · rw [← hc.1, s3 t le_rfl]
      · exact s2 h (by omega)
    · rw [rd_set, if_neg (by omega)]
      exact s3 h (by omega)

theorem qW_sub (a b : Int) : qW (a - b) = qW a - qW b := by unfold qW; push_cast; ring

theorem tagLoop_spec (K : Int) (J : ℕ) (key : Width) (items ms : Array Int) (hms : ms.size = J) (N : ℕ) :
    let T := loop (tagStep J items) (⟨#[], ms⟩ : MProd (Array (ℕ × Array Int)) (Array Int)) N
    (∃ ex : List ArcQ, (T.1.toList.map (arcG K key) ++ ex).Perm
      ((List.range N).map (arcOf K J key items))) ∧
    T.2.size = J ∧ (∀ l < J, qW (rd T.2 l) = qW (rd ms l) - wsum l (T.1.toList.map (arcG K key))) ∧
    (∀ p ∈ T.1.toList, p.1 < N ∧ p.2 = (colVec J p.1 items).toArray) := by
  refine loop_inv (n := N) (b := (⟨#[], ms⟩ : MProd (Array (ℕ × Array Int)) (Array Int)))
    (g := tagStep J items) (fun N T => (∃ ex : List ArcQ, (T.1.toList.map (arcG K key) ++ ex).Perm
      ((List.range N).map (arcOf K J key items))) ∧
    T.2.size = J ∧ (∀ l < J, qW (rd T.2 l) = qW (rd ms l) - wsum l (T.1.toList.map (arcG K key))) ∧
    (∀ p ∈ T.1.toList, p.1 < N ∧ p.2 = (colVec J p.1 items).toArray))
    ⟨⟨[], by simp⟩, hms, by simp [wsum], by simp⟩ ?_
  rintro k hk ⟨grp, mis⟩ ⟨⟨ex, h1⟩, h2, h3, h4⟩
  simp only at h1 h2 h3 h4
  unfold tagStep
  split_ifs with hc
  · refine ⟨⟨ex ++ [arcOf K J key items k], ?_⟩, h2, h3, fun p hp => ⟨(h4 p hp).1.trans (by omega), (h4 p hp).2⟩⟩
    rw [List.range_succ, List.map_append, ← List.append_assoc]
    exact h1.append_right _
  · obtain ⟨t1, t2⟩ := subLoop_spec J k items mis h2
    have harc : arcG K key (k, (colVec J k items).toArray) = arcOf K J key items k := by
      simp [arcG, arcOf]
    refine ⟨⟨ex, ?_⟩, t1, ?_, ?_⟩
    · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, harc]
      rw [List.range_succ, List.map_append]
      refine List.Perm.trans ?_ (h1.append_right _)
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    · intro l hl
      simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, harc]
      rw [wsum_append, t2 l hl, qW_sub, h3 l hl]
      have : wsum l [arcOf K J key items k] = qW (rd items (k * J + l)) := by
        simp only [wsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, arcOf]
        exact colVec_getD J k items hl
      rw [this]; ring
    · intro p hp
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact ⟨(h4 p hp).1.trans (by omega), (h4 p hp).2⟩
      · exact ⟨by simp, rfl⟩

def fullArcs (K : Int) (J : ℕ) (mm : MassMap) (N : ℕ) : List ArcQ :=
  (List.range N).flatMap fun i => (List.range 8).map (arcOf K J mm.keys[i]! mm.vals[i]!)

theorem fin_spec (K : Int) (J : ℕ) (mm : MassMap) {N : ℕ} {arcs : Array ArcGroup} {missing : Array Int}
    (h : Reach (FinRel J mm) ⟨#[], Array.replicate J W⟩ N ⟨arcs, missing⟩) :
    (∃ ex : List ArcQ, (grpArcs K arcs.toList ++ ex).Perm (fullArcs K J mm N)) ∧
    missing.size = J ∧ (∀ l < J, qW (rd missing l) = 1 - wsum l (grpArcs K arcs.toList)) ∧
    (∀ grp ∈ arcs.toList, ∃ i < N, grp.x = mm.keys[i]!.1 ∧ grp.y = mm.keys[i]!.2 ∧
      ∀ p ∈ grp.arcs.toList, p.1 < 8 ∧ p.2 = (colVec J p.1 mm.vals[i]!).toArray) := by
  refine Reach.inv (fun N (s : MProd (Array ArcGroup) (Array Int)) =>
    (∃ ex : List ArcQ, (grpArcs K s.1.toList ++ ex).Perm (fullArcs K J mm N)) ∧
    s.2.size = J ∧ (∀ l < J, qW (rd s.2 l) = 1 - wsum l (grpArcs K s.1.toList)) ∧
    (∀ grp ∈ s.1.toList, ∃ i < N, grp.x = mm.keys[i]!.1 ∧ grp.y = mm.keys[i]!.2 ∧
      ∀ p ∈ grp.arcs.toList, p.1 < 8 ∧ p.2 = (colVec J p.1 mm.vals[i]!).toArray)) ?_ ?_ h
  · refine ⟨⟨[], by simp [grpArcs, fullArcs]⟩, by simp, ?_, by simp⟩
    intro l hl
    have : rd (Array.replicate J W) l = W := by
      simp [rd, Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hl]
    rw [this]
    simp [wsum, grpArcs, qW, W]
  · rintro i hi ⟨as, ms⟩ s' ⟨⟨ex, h1⟩, h2, h3, h4⟩ hr
    unfold FinRel at hr
    simp only at h1 h2 h3 h4 hr
    obtain ⟨⟨ex', t1⟩, t2, t3, t4⟩ := tagLoop_spec K J mm.keys[i]! mm.vals[i]! ms h2 TT
    generalize loop (tagStep J mm.vals[i]!) (⟨#[], ms⟩ : MProd (Array (ℕ × Array Int)) (Array Int)) TT = T at *
    have hfull : fullArcs K J mm (i + 1) = fullArcs K J mm i ++
        (List.range 8).map (arcOf K J mm.keys[i]! mm.vals[i]!) := by
      simp [fullArcs, List.range_succ (n := i)]
    have hg : grpArcs K s'.1.toList = grpArcs K as.toList ++ T.1.toList.map (arcG K mm.keys[i]!) := by
      rw [hr]
      simp only
      split_ifs with he
      · simp [grpArcs]
      · have : T.1 = #[] := by simpa using he
        rw [this]; simp
    refine ⟨⟨ex ++ ex', ?_⟩, by rw [hr]; exact t2, ?_, ?_⟩
    · rw [hg, hfull]
      refine List.Perm.trans ?_ (h1.append t1)
      rw [List.append_assoc, List.append_assoc]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    · intro l hl
      rw [hg, wsum_append, hr]
      simp only
      rw [t3 l hl, h3 l hl]; ring
    · intro grp hgrp
      rw [hr] at hgrp
      simp only at hgrp
      split_ifs at hgrp with he
      · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hgrp
        rcases hgrp with hgrp | rfl
        · obtain ⟨i', hi', hh⟩ := h4 grp hgrp
          exact ⟨i', by omega, hh⟩
        · exact ⟨i, by omega, rfl, rfl, t4⟩
      · obtain ⟨i', hi', hh⟩ := h4 grp hgrp
        exact ⟨i', by omega, hh⟩

/-! ## Assembly of the transport -/

open Finset in
theorem sum_get_list {M : Type} [AddCommMonoid M] (l : List ArcQ) (F : ArcQ → M) :
    ∑ g : Fin l.length, F (l.get g) = (l.map F).sum := by
  simpa using Fin.sum_univ_fun_getElem l F

theorem fr_sum (ks : List Width) (hnd : ks.Nodup) (G : Width → ℝ) :
    ∀ dep : List (Width × ℝ), (∀ d ∈ dep, d.2 ≠ 0 → d.1 ∈ ks) →
      (ks.map fun key => fr dep key * G key).sum = (dep.map fun d => d.2 * G d.1).sum := by
  intro dep
  induction dep with
  | nil => intro _; simp [fr]
  | cons d dep ih =>
    intro h
    have h1 : ∀ key, fr (d :: dep) key * G key =
        (if d.1 = key then d.2 * G d.1 else 0) + fr dep key * G key := by
      intro key
      simp only [fr, List.map_cons, List.sum_cons]
      split_ifs with hk
      · rw [hk]; ring
      · ring
    simp_rw [h1]
    rw [List.sum_map_add, ih fun d hd => h d (by simp [hd]), List.map_cons, List.sum_cons]
    congr 1
    by_cases h0 : d.2 = 0
    · simp [h0]
    · have hm := h d (by simp) h0
      rw [← List.sum_toFinset _ hnd, Finset.sum_ite_eq, if_pos (by simpa using hm)]

def unkey (K : Int) (a : ArcQ) : Width := (⌊a.x * (100000000 * (K : ℚ))⌋, ⌊a.y * (100000000 * (K : ℚ))⌋)

theorem unkey_arcOf {K : Int} (hK : 0 < K) (J : ℕ) (key : Width) (items : Array Int) (k : ℕ) :
    unkey K (arcOf K J key items k) = key := by
  have hk : (100000000 * (K : ℚ)) ≠ 0 := by
    have : (0 : ℚ) < K := by exact_mod_cast hK
    positivity
  simp [unkey, arcOf, div_mul_cancel₀ _ hk]

theorem sum_tags (τ : Fin 4) (e : Fin 2) (x : ℝ) :
    ((List.range 8).map fun k => if Fin.ofNat 4 (k / 2) = τ ∧ Fin.ofNat 2 (k % 2) = e then x else 0).sum = x := by
  fin_cases τ <;> fin_cases e <;> simp [List.range_succ] <;> norm_num [Fin.ext_iff]

theorem tag_split {k : ℕ} (hk : k < 8) :
    k = 2 * ((Fin.ofNat 4 (k / 2) : Fin 4) : ℕ) + ((Fin.ofNat 2 (k % 2) : Fin 2) : ℕ) := by
  simp only [Fin.ofNat_eq_cast, Fin.val_natCast]
  omega

theorem range_map_get (a : Array Width) : (List.range a.size).map (fun i => a[i]!) = a.toList := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have : i < a.size := by simpa using h1
    simp [this]

theorem full_sum {M : Type} [AddCommMonoid M] (K : Int) (J : ℕ) (mm : MassMap) (F : ArcQ → M)
    (G : Width → M) (hG : ∀ key items, ((List.range 8).map fun k => F (arcOf K J key items k)).sum = G key) :
    ((fullArcs K J mm mm.keys.size).map F).sum = (mm.keys.toList.map G).sum := by
  rw [← range_map_get, List.map_map, fullArcs, List.map_flatMap, List.flatMap_def, List.sum_flatten,
    List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, List.map_map]
  exact hG _ _

open Finset in
theorem arcsValid_of {L : LawQ} {R : Fin L.n → Width} {cl : Fin L.n → ℕ} {g : ℕ} {w : Array Width}
    {m step : Array ℕ} {sz : ℕ} {K : Int} (hK : 0 < K)
    (hC : ClassOK R cl g w m step sz)
    (hL : ∀ j, L.widths.get j = (((R j).1 : ℚ) / (100000000 * (K : ℚ)), ((R j).2 : ℚ) / (100000000 * (K : ℚ))))
    {X Y : Int} (hX : (X : ℚ) / (100000000 * (K : ℚ)) = 1 - L.lo) (hY : (Y : ℚ) / (100000000 * (K : ℚ)) = 1 - L.hi)
    {s : MProd (Array Int) MassMap} {dep : ℕ → List (Width × ℝ)} (hI : MainInv cl g w X Y sz s dep)
    {A : List ArcQ} (hA : A.Perm (fullArcs K (g + 1) s.2 s.2.keys.size)) :
    (∀ a ∈ A, (0 ≤ a.x ∧ a.x ≤ 1 - L.lo ∧ 0 ≤ a.y ∧ a.y ≤ 1 - L.hi) ∧ ∀ c < g + 1, 0 ≤ a.wt.getD c 0) ∧
    ArcsValid L A cl g ((List.range (g + 1)).map fun c => 1 - wsum c A) := by
  have hKq : (0 : ℚ) < 100000000 * (K : ℚ) := by
    have : (0 : ℚ) < K := by exact_mod_cast hK
    positivity
  have hmem : ∀ a ∈ A, ∃ i < s.2.keys.size, ∃ k < 8, a = arcOf K (g + 1) s.2.keys[i]! s.2.vals[i]! k := by
    intro a ha
    have := hA.mem_iff.mp ha
    simp only [fullArcs, List.mem_flatMap, List.mem_range, List.mem_map] at this
    obtain ⟨i, hi, k, hk, rfl⟩ := this
    exact ⟨i, hi, k, hk, rfl⟩
  have hwt : ∀ i < s.2.keys.size, ∀ k, ∀ c < g + 1,
      (arcOf K (g + 1) s.2.keys[i]! s.2.vals[i]! k).wt.getD c 0 =
        qW (mget s.2 s.2.keys[i]! (k * (g + 1) + c)) := by
    intro i hi k c hc
    rw [mget_key hI.wf hi]
    exact colVec_getD (g + 1) k _ hc
  have hgood : ∀ a ∈ A, (0 ≤ a.x ∧ a.x ≤ 1 - L.lo ∧ 0 ≤ a.y ∧ a.y ≤ 1 - L.hi) ∧
      ∀ c < g + 1, 0 ≤ a.wt.getD c 0 := by
    intro a ha
    obtain ⟨i, hi, k, hk, rfl⟩ := hmem a ha
    constructor
    · have hmm : s.2.keys[i]! ∈ s.2.keys.toList := by
        rw [getElem!_pos s.2.keys i hi]; simp
      obtain ⟨b1, b2, b3, b4⟩ := hI.keys _ hmm
      rw [← hX, ← hY]
      refine ⟨div_nonneg (by exact_mod_cast b1) hKq.le, ?_, div_nonneg (by exact_mod_cast b3) hKq.le, ?_⟩
      · exact div_le_div_of_nonneg_right (by exact_mod_cast b2) hKq.le
      · exact div_le_div_of_nonneg_right (by exact_mod_cast b4) hKq.le
    · intro c hc
      rw [hwt i hi k c hc]
      have hTT : TT = 8 := rfl
      have : k * (g + 1) + c < TT * (g + 1) := by
        have := Nat.mul_le_mul_right (g + 1) (show k + 1 ≤ 8 by omega)
        rw [hTT]; nlinarith
      exact div_nonneg (by exact_mod_cast hI.nonneg _ _ this) (by norm_num)
  refine ⟨hgood, ?_⟩
  intro β
  have hc := rivalClass_lt hC β
  refine ⟨fun g => (hgood _ (List.get_mem _ _)).1, fun g => (hgood _ (List.get_mem _ _)).2 _ hc, ?_, ?_⟩
  · rw [sum_get_list A fun a => a.wt.getD (rivalClass cl g β) 0]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
      Option.getD_some, wsum]
    exact le_rfl
  let ρ : Finset (Fin L.n) → Fin 4 → Fin 2 → ArcQ → ℝ := fun S τ e a =>
    if a.cls = τ ∧ a.bit = e then trueMass L.n β S τ e * fr (dep (idx g cl S)) (unkey K a) else 0
  have hidx : ∀ S : Finset (Fin L.n), idx g cl S < sz := fun S => hC.sz_eq ▸ idx_lt S
  have hfr : ∀ i < sz, ∀ key, 0 ≤ fr (dep i) key := by
    intro i hi key
    refine List.sum_nonneg ?_
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    split_ifs
    · exact (hI.depok i hi).nonneg d hd
    · exact le_rfl
  have hρ0 : ∀ S τ e a, 0 ≤ ρ S τ e a := by
    intro S τ e a
    simp only [ρ]
    split_ifs
    · exact mul_nonneg (trueMass_nonneg _ _ _ _) (hfr _ (hidx S) _)
    · exact le_rfl
  have hsum : ∀ S τ e (G : Width → ℝ) (F : ArcQ → ℝ), (∀ key items k, F (arcOf K (g + 1) key items k) = G key) →
      ∑ q : Fin A.length, ρ S τ e (A.get q) * F (A.get q) =
        trueMass L.n β S τ e * ((dep (idx g cl S)).map fun d => d.2 * G d.1).sum := by
    intro S τ e G F hF
    rw [sum_get_list A fun a => ρ S τ e a * F a, (hA.map _).sum_eq,
      full_sum K (g + 1) s.2 _ (fun key => trueMass L.n β S τ e * (fr (dep (idx g cl S)) key * G key)),
      List.sum_map_mul_left, fr_sum _ (wf_nodup hI.wf) G _ (hI.supp _ (hidx S))]
    intro key items
    rw [← sum_tags τ e (trueMass L.n β S τ e * (fr (dep (idx g cl S)) key * G key))]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    simp only [ρ, unkey_arcOf hK, hF, ite_mul, zero_mul, mul_assoc]
    rfl
  have hone : ∀ S τ e, ∑ q : Fin A.length, ρ S τ e (A.get q) = trueMass L.n β S τ e := by
    intro S τ e
    have := hsum S τ e (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)
    simp only [mul_one] at this
    rw [this, (hI.depok _ (hidx S)).total, mul_one]
  have hpath : ∀ S, (((L.pathOf S).1 : ℚ) : ℝ) = (posX cl g w (idx g cl S) : ℝ) / (100000000 * (K : ℝ)) ∧
      (((L.pathOf S).2 : ℚ) : ℝ) = (posY cl g w (idx g cl S) : ℝ) / (100000000 * (K : ℝ)) := by
    intro S
    obtain ⟨p1, p2⟩ := path_pos hC S
    simp only [LawQ.pathOf, hL]
    rw [← p1, ← p2]
    push_cast
    rw [sum_div, sum_div]
    exact ⟨rfl, rfl⟩
  refine ⟨fun S τ e q => ρ S τ e (A.get q), fun S τ e q => hρ0 S τ e _, ?_, fun S τ e => (hone S τ e).le, ?_, ?_, ?_⟩
  · intro S τ e q h
    by_contra hcon
    exact h (if_neg hcon)
  · intro S τ e
    have := hsum S τ e (fun key => (key.1 : ℝ) / (100000000 * (K : ℝ))) (fun a => (a.x : ℝ))
      (fun key items k => by simp [arcOf])
    rw [this, hone, (hpath S).1, ← (hI.depok _ (hidx S)).baryX]
    simp only [div_eq_mul_inv, ← mul_assoc]
    rw [List.sum_map_mul_right, mul_assoc]
  · intro S τ e
    have := hsum S τ e (fun key => (key.2 : ℝ) / (100000000 * (K : ℝ))) (fun a => (a.y : ℝ))
      (fun key items k => by simp [arcOf])
    rw [this, hone, (hpath S).2, ← (hI.depok _ (hidx S)).baryY]
    simp only [div_eq_mul_inv, ← mul_assoc]
    rw [List.sum_map_mul_right, mul_assoc]
  · intro q
    obtain ⟨i, hi, k, hk, ha⟩ := hmem _ (List.get_mem A q)
    show (((A.get q).wt.getD (rivalClass cl g β) 0 : ℚ) : ℝ) ≤ ∑ S, ∑ τ, ∑ e, ρ S τ e (A.get q)
    rw [ha, hwt i hi k _ hc]
    have hcollapse : ∀ S, ∑ τ, ∑ e, ρ S τ e (arcOf K (g + 1) s.2.keys[i]! s.2.vals[i]! k) =
        trueMass L.n β S (Fin.ofNat 4 (k / 2)) (Fin.ofNat 2 (k % 2)) *
          fr (dep (idx g cl S)) s.2.keys[i]! := by
      intro S
      rw [sum_eq_single (Fin.ofNat 4 (k / 2)), sum_eq_single (Fin.ofNat 2 (k % 2))]
      · simp only [ρ, unkey_arcOf hK]
        rw [if_pos ⟨rfl, rfl⟩]
      · intro e _ he
        exact if_neg fun h => he h.2.symm
      · simp
      · intro τ _ hτ
        exact sum_eq_zero fun e _ => if_neg fun h => hτ h.1.symm
      · simp
    rw [sum_congr rfl fun S _ => hcollapse S]
    have hle := hI.le s.2.keys[i]! β (Fin.ofNat 4 (k / 2)) (Fin.ofNat 2 (k % 2))
    rw [← tag_split hk] at hle
    have hfib : ∑ i' ∈ range sz, MM g cl β i' (Fin.ofNat 4 (k / 2)) (Fin.ofNat 2 (k % 2)) *
        fr (dep i') s.2.keys[i]! =
        ∑ S, trueMass L.n β S (Fin.ofNat 4 (k / 2)) (Fin.ofNat 2 (k % 2)) *
          fr (dep (idx g cl S)) s.2.keys[i]! := by
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := range sz) (g := idx g cl)
        (fun S _ => mem_range.mpr (hidx S))]
      refine sum_congr rfl fun i' _ => ?_
      rw [MM, sum_mul]
      refine sum_congr rfl fun S hS => ?_
      rw [mem_fib.mp hS]
    rw [← hfib]
    unfold qW
    push_cast
    rw [div_le_iff₀ (by norm_num)]
    refine hle.trans (le_of_eq ?_)
    norm_num
    ring

end Build
end UL.Proof_clm_v5

end BBFinal

section BBTop

namespace UL.Proof_clm_v5
open UL UL.ClmV5Check

namespace Build

theorem col_lt {k J c : ℕ} (hk : k < 8) (hc : c < J) : k * J + c < TT * J := by
  have hTT : TT = 8 := rfl
  have := Nat.mul_le_mul_right J (show k + 1 ≤ 8 by omega)
  rw [hTT]; nlinarith

theorem foldl_sum {α : Type} (f : α → Int) (l : List α) (a : Int) :
    l.foldl (fun s w => s + f w) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

theorem sum_fin_array {r : Array Width} {N : ℕ} (hN : r.size = N) (f : Width → Int) :
    ∑ j : Fin N, f r[(j : ℕ)]! = (r.toList.map f).sum := by
  subst hN
  have := Fin.sum_univ_fun_getElem r.toList f
  rw [← this]
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun j => ?_
  simp

theorem knotOK_compress {grid : ℕ} {common : Int} (hgrid : grid ≤ 1000) 
    (hc : (grid : Int) < common) (h0 : rd (compressKnots grid common) 0 = 0)
    (h1 : (compressKnots grid common).back! = common) (hne : (compressKnots grid common).isEmpty ≠ true) :
    KnotOK (compressKnots grid common) common := by
  have hsz := compressKnots_size grid common
  have hmono := compressKnots_mono grid common
  generalize compressKnots grid common = ks at *
  have hpos : 0 < ks.size := by
    rcases Nat.eq_zero_or_pos ks.size with h | h
    · exact absurd (by simpa using h) hne
    · exact h
  have hback : ks.back! = rd ks (ks.size - 1) := by
    have : ks.size - 1 < ks.size := by omega
    simp [rd, Array.back!, Array.getD_eq_getD_getElem?, this]
  rw [hback] at h1
  refine ⟨?_, by omega, h0, h1, hmono⟩
  by_contra hlt
  have : ks.size - 1 = 0 := by omega
  rw [this, h0] at h1
  omega

theorem etaOf_wf (b : Int) :
    (etaQ (etaOf b) = 0 ∨ etaQ (etaOf b) = 3 / 10 ∨ etaQ (etaOf b) = 9 / 20 ∨ etaQ (etaOf b) = 3 / 5) ∧
    (b ≤ 66000000 → etaQ (etaOf b) * qE b ≤ 1 - qE b) := by
  have hq : ∀ z : Int, b ≤ z → qE b ≤ (z : ℚ) / 100000000 := fun z h =>
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
  unfold etaOf
  split_ifs with h1 h2 h3
  · refine ⟨by norm_num [etaQ], fun _ => ?_⟩
    have := hq _ h1; norm_num [etaQ] at this ⊢; linarith
  · refine ⟨by norm_num [etaQ], fun _ => ?_⟩
    have := hq _ h2; norm_num [etaQ] at this ⊢; linarith
  · refine ⟨by norm_num [etaQ], fun _ => ?_⟩
    have := hq _ h3; norm_num [etaQ] at this ⊢; linarith
  · refine ⟨by norm_num [etaQ], fun h => ?_⟩
    have := hq _ h; norm_num [etaQ] at this ⊢; linarith

end Build

open Build

theorem LawFacts.wellFormed {law : Law} {r : List (Int × Int)} (h : LawFacts law r) :
    (lawQ law r).WellFormed := by
  have hK : (0 : ℚ) < law.K := by exact_mod_cast h.K_pos
  have hKq : (0 : ℚ) < 100000000 * (law.K : ℚ) := by positivity
  have sumdiv : ∀ f : Int × Int → Int,
      (r.map fun w => (f w : ℚ) / (100000000 * (law.K : ℚ))).sum = ((r.map f).sum : ℚ) / (100000000 * law.K) := by
    intro f
    simp only [div_eq_mul_inv]
    rw [List.sum_map_mul_right]
    congr 1
    rw [Int.cast_list_sum, List.map_map]; rfl
  obtain ⟨e1, e2⟩ := etaOf_wf law.hi
  refine ⟨div_nonneg (by exact_mod_cast h.lo_nonneg) (by norm_num),
    div_lt_div_of_pos_right (by exact_mod_cast h.lo_lt_hi) (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · have : (law.hi : ℚ) ≤ 66000000 := by exact_mod_cast h.hi_le
    simp only [lawQ, qE]; rw [div_le_iff₀ (by norm_num)]; linarith
  · intro w hw
    simp only [lawQ, List.mem_map] at hw
    obtain ⟨p, hp, rfl⟩ := hw
    obtain ⟨h1, h2⟩ := h.widths_nonneg p hp
    exact ⟨div_nonneg (by exact_mod_cast h1) hKq.le, div_nonneg (by exact_mod_cast h2) hKq.le⟩
  · simp only [lawQ, List.map_map, Function.comp_def]
    rw [sumdiv Prod.fst, h.widths_sum_lo]
    unfold qE; push_cast; field_simp
  · simp only [lawQ, List.map_map, Function.comp_def]
    rw [sumdiv Prod.snd, h.widths_sum_hi]
    unfold qE; push_cast; field_simp
  · exact div_nonneg (by exact_mod_cast h.tilt_nonneg) (by norm_num)
  · have : (law.tilt : ℚ) ≤ 400 := by exact_mod_cast h.tilt_le
    simp only [lawQ]; rw [div_le_iff₀ (by norm_num)]; linarith
  · exact div_nonneg (by exact_mod_cast h.rate_nonneg) (by norm_num)
  · exact div_nonneg (by exact_mod_cast h.p0_nonneg) (by norm_num)
  · have : (law.p0 : ℚ) ≤ 1000000000000 := by exact_mod_cast h.p0_le
    simp only [lawQ, qP]; rw [div_le_iff₀ (by norm_num)]; linarith
  · exact div_nonneg (by exact_mod_cast h.p1_nonneg) (by norm_num)
  · have : (law.p1 : ℚ) ≤ 1000000000000 := by exact_mod_cast h.p1_le
    simp only [lawQ, qP]; rw [div_le_iff₀ (by norm_num)]; linarith
  · intro h0
    have h1 : law.lo = 0 := by
      simp only [lawQ, qE] at h0
      have : (law.lo : ℚ) = 0 := by
        rw [div_eq_zero_iff] at h0; exact h0.resolve_right (by norm_num)
      exact_mod_cast this
    simp [lawQ, qP, h.p0_zero h1]
  · simp only [lawQ, h.eta_eq]; exact e1
  · simp only [lawQ, h.eta_eq]; exact e2 h.hi_le

set_option maxHeartbeats 1000000 in
/-- **Soundness of `Law::build`.**  `arcsQ law` contains only the arcs kept by the port; the light
arcs (all weights `< 64 / W`) that `Law::build` drops are `extra`.  The exact joint law of
(predecessor set, class, bit) is transported (barycenter preserving) onto `arcsQ law ++ extra`,
whose missing masses `missing'` are those of the port minus the dropped weights. -/
theorem buildLaw_sound (hprob : ProbOK) {a b K pa pb fee tilt : Int} {grid : Nat}
    {r : Array (Int × Int)} {law : Law}
    (h : buildLaw paperCtx a b K pa pb fee tilt r grid = some law) :
    LawFacts law r.toList ∧ law.lo = a ∧ law.hi = b ∧ law.K = K ∧ law.p0 = pa ∧ law.p1 = pb ∧
      law.rate = fee ∧ law.tilt = tilt ∧
      ∃ (classOf : Fin (lawQ law r.toList).n → ℕ) (outCls : ℕ) (extra : List ArcQ) (missing' : List ℚ),
        outCls < law.J ∧ (∀ j, classOf j < law.J) ∧
        (∀ c < law.J, missing'.getD c 0 =
          (missingQ law).getD c 0 - (extra.map fun x => x.wt.getD c 0).sum) ∧
        (∀ x ∈ extra, (0 ≤ x.x ∧ x.x ≤ 1 - (lawQ law r.toList).lo ∧
            0 ≤ x.y ∧ x.y ≤ 1 - (lawQ law r.toList).hi) ∧ ∀ c < law.J, 0 ≤ x.wt.getD c 0) ∧
        ArcsValid (lawQ law r.toList) (arcsQ law ++ extra) classOf outCls missing' := by
  obtain ⟨x0, y0, ex0, ey0, ex, ey, common, groups, w, m, step, sz, g, knots0, comp, mm, arcs, missing,
    ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2, c3, c4⟩, hseg, ⟨n1, n2⟩, hw, ⟨s1, s2⟩, hJ, hgrid⟩,
    ⟨hx0, hy0, hex0, hey0, hex, hey, hcom, hgr, hwd, hmd, hgm, hkn⟩, hstep, hkz, hmain, hfin, hmis, hlaw⟩ :=
    buildLaw_extract h
  have hlo : law.lo = a := by rw [hlaw]
  have hhi : law.hi = b := by rw [hlaw]
  have hKK : law.K = K := by rw [hlaw]
  have hJJ : law.J = g + 1 := by rw [hlaw]
  have harcs : law.arcs = arcs := by rw [hlaw]
  have hmiss : law.missing = missing := by rw [hlaw]
  have hlen : r.size = (lawQ law r.toList).n := by simp [lawQ, LawQ.n]
  have hcl : ∀ N, r.size = N → ∃ cl : Fin N → ℕ, ClassOK (fun j => r[(j : ℕ)]!) cl g w m step sz := by
    rintro _ rfl
    exact classOK n1 hgr hx0 hy0 hwd hmd hgm hstep
  obtain ⟨cl, hC⟩ := hcl _ hlen
  have hRnn : ∀ j : Fin (lawQ law r.toList).n, 0 ≤ r[(j : ℕ)]!.1 ∧ 0 ≤ r[(j : ℕ)]!.2 := by
    intro j
    have hj : (j : ℕ) < r.size := lt_of_lt_of_eq j.isLt hlen.symm
    have := hw r[(j : ℕ)]! (by rw [getElem!_pos r (j : ℕ) hj]; simp)
    exact ⟨this.1, this.2.2.1⟩
  have hsX : ex0 = (r.toList.map Prod.fst).sum := by
    rw [hex0, ← Array.foldl_toList, foldl_sum Prod.fst, zero_add]
  have hsY : ey0 = (r.toList.map Prod.snd).sum := by
    rw [hey0, ← Array.foldl_toList, foldl_sum Prod.snd, zero_add]
  have hX := sum_fin_array hlen Prod.fst
  have hY := sum_fin_array hlen Prod.snd
  have hk : knots0.isEmpty = true ∨
      (KnotOK knots0 common ∧ 0 < common ∧ ex / common * common = ex ∧ ey / common * common = ey) := by
    by_cases hemp : knots0.isEmpty = true
    · exact .inl hemp
    right
    obtain ⟨k1, k2⟩ := hkz.resolve_left hemp
    split_ifs at hkn with hcond
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hcond
      subst hkn
      have hcp : 0 < common := by omega
      refine ⟨knotOK_compress hgrid hcond.1.2 k1 k2 hemp, hcp, ?_, ?_⟩
      · apply Int.ediv_mul_cancel
        rw [hcom, Int.ofNat_eq_natCast, Int.natCast_dvd]
        exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
      · apply Int.ediv_mul_cancel
        rw [hcom, Int.ofNat_eq_natCast, Int.natCast_dvd]
        exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    · subst hkn; simp at hemp
  have hw0 : w[0]! = (x0, y0) := by rw [hwd]; simp
  rw [hlen] at hmain
  obtain ⟨dep, hI⟩ := Reach.inv (fun i s => ∃ dep, MainInv cl g w
      (∑ j : Fin (lawQ law r.toList).n, r[(j : ℕ)]!.1) (∑ j : Fin (lawQ law r.toList).n, r[(j : ℕ)]!.2) i s dep)
    ⟨_, main_inv_zero _ _ sz⟩ (fun i hi s s' hi1 hr => by
      obtain ⟨dep, hi1⟩ := hi1
      exact main_step hprob (by rw [← hlen]; exact n2) hC hRnn (by rw [hw0]) (by rw [hw0])
        (by rw [hex, hsX, hX]) (by rw [hey, hsY, hY]) hk hi hi1 hr) hmain
  obtain ⟨⟨extra, hperm⟩, hms, hml, hgroups⟩ := fin_spec K (g + 1) mm hfin
  have hA : arcsQ law = grpArcs K arcs.toList := by
    rw [← hKK, ← harcs]; rfl
  have hKq : (K : ℚ) ≠ 0 := by exact_mod_cast a4.ne'
  obtain ⟨hgood, hvalid⟩ := arcsValid_of (L := lawQ law r.toList) a4 hC (by
      intro j
      have hj : (j : ℕ) < r.size := lt_of_lt_of_eq j.isLt hlen.symm
      simp only [lawQ, hKK, List.get_eq_getElem, List.getElem_map, Array.getElem_toList,
        getElem!_pos r (j : ℕ) hj])
    (X := ∑ j : Fin (lawQ law r.toList).n, r[(j : ℕ)]!.1) (Y := ∑ j : Fin (lawQ law r.toList).n, r[(j : ℕ)]!.2)
    (by rw [hX, ← hsX, s1]; simp only [lawQ, qE, hlo, E]; push_cast; field_simp)
    (by rw [hY, ← hsY, s2]; simp only [lawQ, qE, hhi, E]; push_cast; field_simp) hI hperm
  refine ⟨?_, hlo, hhi, hKK, by rw [hlaw], by rw [hlaw], by rw [hlaw], by rw [hlaw],
    cl, g, extra, (List.range (g + 1)).map fun c => 1 - wsum c (grpArcs K arcs.toList ++ extra),
    by omega, fun j => by rw [hJJ]; exact (hC.lt j).trans (Nat.lt_succ_self g), ?_, ?_, ?_⟩
  · have hgarc : ∀ grp ∈ law.arcs.toList,
        0 ≤ grp.x ∧ grp.x ≤ law.K * (100000000 - law.lo) ∧
        0 ≤ grp.y ∧ grp.y ≤ law.K * (100000000 - law.hi) ∧
        ∀ p ∈ grp.arcs.toList, p.1 < 8 ∧ p.2.size = law.J ∧ ∀ w ∈ p.2.toList, 0 ≤ w := by
      intro grp hgrp
      rw [harcs] at hgrp
      obtain ⟨i, hi, gx, gy, gp⟩ := hgroups grp hgrp
      have hmm : mm.keys[i]! ∈ mm.keys.toList := by rw [getElem!_pos mm.keys i hi]; simp
      obtain ⟨t1, t2, t3, t4⟩ := hI.keys _ hmm
      rw [hX, ← hsX, s1] at t2
      rw [hY, ← hsY, s2] at t4
      rw [gx, gy, hKK, hlo, hhi]
      refine ⟨t1, t2, t3, t4, ?_⟩
      intro p hp
      obtain ⟨p1, p2⟩ := gp p hp
      refine ⟨p1, by rw [p2, hJJ]; simp [colVec], ?_⟩
      intro v hv
      rw [p2] at hv
      simp only [colVec, List.mem_map, List.mem_range] at hv
      obtain ⟨l, hl, rfl⟩ := hv
      rw [← mget_key hI.wf hi]
      exact hI.nonneg _ _ (col_lt p1 hl)
    have hGG : GG = 9 := rfl
    have hP : P = 1000000000000 := rfl
    have hM : M = 66000000 := rfl
    have hEE : E / 100 = 1000000 := rfl
    rw [hGG] at hJ
    rw [hP] at b3 b4
    rw [hM] at a3
    rw [hEE] at c2
    constructor
    case arcs_ok => exact hgarc
    case widths_nonneg => intro p hp; exact ⟨(hw p hp).1, (hw p hp).2.2.1⟩
    case widths_sum_lo => rw [← hsX, s1, hKK, hlo]; rfl
    case widths_sum_hi => rw [← hsY, s2, hKK, hhi]; rfl
    case missing_size => rw [hmiss, hJJ]; exact hms
    case eta_eq => rw [hlaw]
    case eta_seg => rw [hlo, hhi]; exact hseg
    all_goals (rw [hlaw]; simp only)
    all_goals first | assumption | omega
  · intro c hc
    rw [hJJ] at hc
    have hmq : (missingQ law).getD c 0 = qW (rd missing c) := by
      have hc' : c < missing.size := hms ▸ hc
      simp [missingQ, hmiss, rd, Array.getD_eq_getD_getElem?, hc']
    rw [hmq, hml c hc]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
      Option.getD_some]
    rw [wsum_append]
    simp only [wsum, List.getD_eq_getElem?_getD]
    ring
  · intro x hx
    rw [hJJ]
    exact hgood x (List.mem_append.mpr (.inr hx))
  · rw [hA]; exact hvalid

/-! ## Dropped arcs: from `FaceValid` for the kept arcs to `FaceValid` for all arcs -/

/-- If a face is valid for the kept arcs, it is valid for the kept and the dropped arcs, with the
dropped weights removed from the missing masses (each arc score is at least `-3`). -/
theorem FaceValid.extend {γ : ℝ} {L : LawQ} (hW : L.WellFormed) {C : CellQ} (hC : Cell.CellIn L C)
    (edge : Fin 2) {arcs extra : List ArcQ} {missing missing' : List ℚ} {c : ℕ} {F : FaceQ}
    (hm : missing'.getD c 0 = missing.getD c 0 - (extra.map fun x => x.wt.getD c 0).sum)
    (hx : ∀ x ∈ extra, (0 ≤ x.x ∧ x.x ≤ 1 - L.lo ∧ 0 ≤ x.y ∧ x.y ≤ 1 - L.hi) ∧ 0 ≤ x.wt.getD c 0)
    (hF : FaceValid γ paperCostTable L arcs missing c C (C.edge edge) F) :
    FaceValid γ paperCostTable L (arcs ++ extra) missing' c C (C.edge edge) F := by
  obtain ⟨h1, h2, h3, h4⟩ := hF
  refine ⟨h1, h2, h3, fun k hk X u hX hXu hu p hp => ?_⟩
  let e : Fin arcs.length ⊕ Fin extra.length ≃ Fin (arcs ++ extra).length :=
    finSumFinEquiv.trans (finCongr (List.length_append).symm)
  have e1 : ∀ i, (arcs ++ extra).get (e (.inl i)) = arcs.get i := by
    intro i; simp [e]
  have e2 : ∀ i, (arcs ++ extra).get (e (.inr i)) = extra.get i := by
    intro i; simp [e]
  have hk' := h4 k hk X u hX hXu hu (fun g => p (e (.inl g))) (fun g => hp _)
  refine hk'.trans ?_
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp only [e1, e2]
  have hsum : (((extra.map fun x => x.wt.getD c 0).sum : ℚ) : ℝ) =
      ∑ g : Fin extra.length, (((extra.get g).wt.getD c 0 : ℚ) : ℝ) := by
    rw [← sum_get_list extra fun x => x.wt.getD c 0]; push_cast; rfl
  have hlow : ∑ g : Fin extra.length, (((extra.get g).wt.getD c 0 : ℚ) : ℝ) * (-3) ≤
      ∑ g : Fin extra.length, (((extra.get g).wt.getD c 0 : ℚ) : ℝ) *
        ∑ m : Fin 21, p (e (.inr g)) m *
          yK paperCostTable L C (C.edge edge) (extra.get g).x (extra.get g).y (extra.get g).cls
            (extra.get g).bit k (meshPoint m.val) := by
    refine Finset.sum_le_sum fun g _ => ?_
    obtain ⟨⟨x0, x1, y0, y1⟩, hw⟩ := hx _ (List.get_mem extra g)
    refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast hw)
    obtain ⟨q0, q1, -, -⟩ := hp (e (.inr g))
    calc (-3 : ℝ) = ∑ m : Fin 21, p (e (.inr g)) m * (-3) := by rw [← Finset.sum_mul, q1]; ring
      _ ≤ _ := Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
          ((Cell.yKR_conc_low P_clm_v1 hW hC edge k ((extra.get g).cls, (extra.get g).bit) m).2
            (((extra.get g).x : ℝ), ((extra.get g).y : ℝ))
            ⟨by simp only; exact_mod_cast x0, by simp only; exact_mod_cast x1,
              by simp only; exact_mod_cast y0, by simp only; exact_mod_cast y1⟩) (q0 m)
  rw [← Finset.sum_mul, ← hsum] at hlow
  rw [hm]
  push_cast at hlow ⊢
  linarith

/-- **`LawCert` from `buildLaw` and a cell cover for the kept arcs.**  This is the form to combine
with the soundness of `verifyLaw`: the cover is stated with exactly `arcsQ law`, `missingQ law`. -/
theorem lawCert_of_buildLaw (hprob : ProbOK) {γ : ℝ} {a b K pa pb fee tilt : Int} {grid : Nat}
    {r : Array (Int × Int)} {law : Law}
    (h : buildLaw paperCtx a b K pa pb fee tilt r grid = some law)
    (hcover : ∀ t : ℝ, ((lawQ law r.toList).lo : ℝ) ≤ t → t ≤ ((lawQ law r.toList).hi : ℝ) →
      ∀ q : ℝ, 0 ≤ q → q ≤ 7 / 2 →
        ∃ C : CellQ, (lawQ law r.toList).lo ≤ C.a ∧ C.b ≤ (lawQ law r.toList).hi ∧ StripOK C ∧
          (C.a : ℝ) ≤ t ∧ t ≤ (C.b : ℝ) ∧ C.lo.eval t ≤ q ∧ q ≤ C.hi.eval t ∧
          ∀ c < law.J, ∃ F0 F1 : FaceQ,
            FaceValid γ paperCostTable (lawQ law r.toList) (arcsQ law) (missingQ law) c C C.lo F0 ∧
            FaceValid γ paperCostTable (lawQ law r.toList) (arcsQ law) (missingQ law) c C C.hi F1 ∧
            CellPass F0 F1) :
    LawCert γ paperCostTable (lawQ law r.toList) := by
  obtain ⟨hf, -, -, -, -, -, -, -, classOf, outCls, extra, missing', ho, hcl, hm, hx, hA⟩ :=
    buildLaw_sound hprob h
  refine ⟨arcsQ law ++ extra, classOf, outCls, missing', hA, fun t ht0 ht1 q hq0 hq1 => ?_⟩
  obtain ⟨C, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hcover t ht0 ht1 q hq0 hq1
  refine ⟨C, c1, c2, c3, c4, c5, c6, c7, fun β => ?_⟩
  have hc : rivalClass classOf outCls β < law.J := by
    cases β with
    | none => exact ho
    | some j => exact hcl j
  obtain ⟨F0, F1, f0, f1, hp⟩ := c8 _ hc
  have hin : Cell.CellIn (lawQ law r.toList) C := ⟨c1, c3.1, c2, c3⟩
  exact ⟨F0, F1, FaceValid.extend hf.wellFormed hin 0 (hm _ hc) (fun x hxx => ⟨(hx x hxx).1, (hx x hxx).2 _ hc⟩) f0,
    FaceValid.extend hf.wellFormed hin 1 (hm _ hc) (fun x hxx => ⟨(hx x hxx).1, (hx x hxx).2 _ hc⟩) f1, hp⟩

end UL.Proof_clm_v5

end BBTop

