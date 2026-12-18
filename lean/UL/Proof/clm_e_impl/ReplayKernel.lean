import UL.Proof.clm_e_impl.OrderKernel
set_option autoImplicit false

/-! Polynomial-cost kernel for a whole simulated trajectory. -/

namespace UL.Proof_clm_e_impl

open UL.CostModel
open UL.ClmETrajectory (simInit simRun simStep)
open UL.Proof_clm_d_finite_lp.Race4

/-! ### Simulation of a history -/

abbrev tRun : Ty := .prod tU (.list tArr)

section
variable (selFn : SelFn) (ctrlFn : CtrlFn)

/-- Continue a simulation along a list of encoded arrivals. -/
noncomputable def simFold (n : ℕ) (st : SimD) (l : List tArr.denote) : PMF SimD :=
  foldK (fun st x => (stepD ctrlFn ((n, st), x)).map Prod.snd) st l

/-- Simulate an encoded history from scratch. -/
noncomputable def runD (x : tRun.denote) : PMF SimD :=
  (initD x.1).bind fun st => simFold ctrlFn x.1.length st x.2

/-- Encoded valid run inputs. -/
def RunDom (x : tRun.denote) : Prop :=
  ∃ (n : ℕ) (h : CHist n), ValidHist h ∧ x = (units n, encH selFn ctrlFn h)

lemma initD_law (n : ℕ) : initD (units n) = (simInit n).map encS := by
  unfold initD; rw [List.length_replicate]; exact initOf_law n

lemma simFold_law (hspec : ClmDAppE.OracleSpec selFn ctrlFn) {n : ℕ} (h₁ : CHist n) :
    ∀ h₂ : CHist n, ValidHist h₂ → ((simRun n (ratH selFn ctrlFn h₁)).map encS).bind
      (fun st => simFold ctrlFn n st (encH selFn ctrlFn h₂)) =
        (simRun n (ratH selFn ctrlFn (h₁ ++ h₂))).map encS := by
  intro h₂
  induction h₂ using List.reverseRecOn with
  | nil => intro _; simp [simFold, foldK, encH]
  | append_singleton h₂ p ih =>
    intro hv
    obtain ⟨a, c⟩ := p
    have hv2 : ValidHist h₂ := fun q hq => hv q (by simp [hq])
    have hc : ValidChoice c := hv (a, c) (by simp)
    have e1 : ∀ st, simFold ctrlFn n st (encH selFn ctrlFn (h₂ ++ [(a, c)])) =
        (simFold ctrlFn n st (encH selFn ctrlFn h₂)).bind fun st' =>
          (stepD ctrlFn ((n, st'), encA selFn ctrlFn (a, c))).map Prod.snd := by
      intro st; unfold simFold encH
      rw [List.map_append, List.map_singleton, foldK_append]
    simp only [e1]
    rw [← PMF.bind_bind, ih hv2, ← List.append_assoc, ratH_append, simRun_append, PMF.map_bind,
      PMF.bind_map]
    refine PMF.ext fun z => ?_
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun s => ?_
    by_cases hs : s ∈ (simRun n (ratH selFn ctrlFn (h₁ ++ h₂))).support
    · simp only [Function.comp]
      rw [stepD_law selFn ctrlFn hspec hs a hc, PMF.map_comp]
      unfold simStep; rw [PMF.map_comp]; rfl
    · rw [(PMF.apply_eq_zero_iff _ _).2 hs, zero_mul, zero_mul]

theorem runD_law (hspec : ClmDAppE.OracleSpec selFn ctrlFn) {n : ℕ} {h : CHist n}
    (hv : ValidHist h) :
    runD ctrlFn (units n, encH selFn ctrlFn h) = (simRun n (ratH selFn ctrlFn h)).map encS := by
  have h1 := simFold_law selFn ctrlFn hspec ([] : CHist n) h hv
  unfold runD
  rw [initD_law, List.length_replicate]
  simpa [ratH, simRun] using h1

end

variable {selFn : SelFn} {ctrlFn : CtrlFn} {ctrl : Prog ClmDAppE.ctrlInTy (.list .rat)} {Cd kd : ℕ}

theorem rp_runD (hspec : ClmDAppE.OracleSpec selFn ctrlFn)
    (hctrl : ctrl.Computes ctrlFn fun s => Cd * (s + 1) ^ kd) :
    RP (a := tRun) (b := tSim) (RunDom selFn ctrlFn) (runD ctrlFn) := by
  let tC : Ty := .prod tRun tSim
  let tE : Ty := .prod (.prod tC tSim) tArr
  have hbody : RP (a := tE) (b := tSim) (fun _ => True)
      fun q => (stepD ctrlFn ((q.1.1.1.1.length, q.1.2), q.2)).map Prod.snd :=
    RP.post (b := .prod .nat tSim) (c := tSim) Poly.snd
      ((rp_stepD hctrl).pre (a := tE) (b := tStepIn)
        ((Poly.fst.fst'.fst'.fst'.list_length.prod_mk Poly.fst.snd').prod_mk Poly.snd))
  obtain ⟨C, k, hsz⟩ := encS_size selFn ctrlFn hspec hctrl
  have hfold := RP.foldC (a := tC) (s := tSim) (e := tArr) hbody (s₀ := fun x => x.2)
    (l := fun x => x.1.2) Poly.snd Poly.fst.snd'
    (fun x => ∃ (n : ℕ) (h : CHist n), ValidHist h ∧ x.1 = (units n, encH selFn ctrlFn h) ∧
      ∃ s ∈ (simInit n).support, x.2 = encS s)
    (fun x ys st => ∃ (n : ℕ) (h₁ h₂ : CHist n), ValidHist (h₁ ++ h₂) ∧
      x.1 = (units n, encH selFn ctrlFn (h₁ ++ h₂)) ∧ ys = encH selFn ctrlFn h₂ ∧
      ∃ s ∈ (simRun n (ratH selFn ctrlFn h₁)).support, st = encS s)
    (fun x hx => by
      obtain ⟨n, h, hv, hx1, s, hs, hx2⟩ := hx
      exact ⟨n, [], h, hv, hx1, congrArg Prod.snd hx1, s, hs, hx2⟩)
    (fun x _ y ys st hst => ⟨trivial, fun st' hst' => by
      obtain ⟨n, h₁, h₂, hv, hx1, hys, s, hs, rfl⟩ := hst
      cases h₂ with
      | nil => simp [encH] at hys
      | cons p h₂ =>
        obtain ⟨a, c⟩ := p
        simp only [encH, List.map_cons, List.cons.injEq] at hys
        obtain ⟨rfl, rfl⟩ := hys
        have hc : ValidChoice c := hv (a, c) (by simp)
        refine ⟨n, h₁ ++ [(a, c)], h₂, by simpa using hv, by simpa using hx1, rfl, ?_⟩
        have hlen : x.1.1.length = n := by rw [hx1]; simp
        rw [hlen, stepD_law selFn ctrlFn hspec hs a hc, PMF.map_comp,
          PMF.mem_support_map_iff] at hst'
        obtain ⟨J, hJ, rfl⟩ := hst'
        refine ⟨_, ?_, rfl⟩
        rw [ratH_append, simRun_append, PMF.mem_support_bind_iff]
        exact ⟨s, hs, (PMF.mem_support_map_iff _ _ _).2 ⟨J, hJ, rfl⟩⟩⟩)
    ⟨C, k, fun x _ ys st hst => by
      obtain ⟨n, h₁, h₂, hv, hx1, -, s, hs, rfl⟩ := hst
      refine (hsz n h₁ (fun p hp => hv p (by simp [hp])) s hs).trans (pb_mono le_rfl le_rfl ?_)
      have e1 : tU.size x.1.1 = 2 * n + 1 := by rw [hx1]; exact size_units n
      have e2 : (Ty.list tArr).size x.1.2 = (Ty.list tArr).size (encH selFn ctrlFn (h₁ ++ h₂)) := by
        rw [hx1]
      have e3 : (Ty.list tArr).size (encH selFn ctrlFn h₁) ≤
          (Ty.list tArr).size (encH selFn ctrlFn (h₁ ++ h₂)) := by
        unfold encH
        simp only [Ty.size, List.map_append, List.sum_append, List.length_append]; omega
      change n + (Ty.list tArr).size (encH selFn ctrlFn h₁) ≤
        (tU.size x.1.1 + (Ty.list tArr).size x.1.2) + tSim.size x.2
      omega⟩
  have hinit : RP (a := tRun) (b := tSim) (fun _ => True) fun x => initD x.1 :=
    rp_initD.pre (a := tRun) (b := tU) Poly.fst
  refine (RP.bindC (a := tRun) (b := tSim) (c := tSim) (hinit.mono fun _ _ => trivial) hfold ?_)
  rintro x ⟨n, h, hv, rfl⟩ st hst
  have hst' : st ∈ (initD (units n)).support := hst
  rw [initD_law, PMF.mem_support_map_iff] at hst'
  obtain ⟨s, hs, rfl⟩ := hst'
  exact ⟨n, h, hv, rfl, s, hs, rfl⟩

end UL.Proof_clm_e_impl
