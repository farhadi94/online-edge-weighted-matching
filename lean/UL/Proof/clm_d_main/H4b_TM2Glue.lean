import Mathlib
import UL.Proof.clm_d_main.H1_TM2Comb
import UL.Proof.clm_d_main.H3_AlgoSpec

set_option autoImplicit false

namespace UL.Proof_clm_d_main

open Computability

private lemma map_cast_eq {α : Type} (h : α = α) (l : List α) : l.map (cast h) = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- Assemble polynomial-time computability of `selFnOf solveFn` from `sortSimplex`, `solveFn`,
and `unsortVec`. -/
theorem selFnOf_polyTime
    (solveFn : ClmDFiniteLP.SortedSimplexInput → List ℚ)
    (hsolve_len : ∀ s : ClmDFiniteLP.SortedSimplexInput, (solveFn s).length = s.n + 1)
    (hsolve : Nonempty (Turing.TM2ComputableInPolyTime
      ClmDFiniteLP.finEncodingSortedSimplexInput ClmDFiniteLP.finEncodingListRat solveFn))
    (hsort : Nonempty (Turing.TM2ComputableInPolyTime
      ClmDMain.finEncodingSimplexInput ClmDFiniteLP.finEncodingSortedSimplexInput sortSimplex))
    (hunsort : Nonempty (Turing.TM2ComputableInPolyTime
      finEncValidDSorted ClmDMain.finEncodingListRat unsortVec)) :
    Nonempty (Turing.TM2ComputableInPolyTime
      ClmDMain.finEncodingSimplexInput ClmDMain.finEncodingListRat (selFnOf solveFn)) := by
  have h1 : Nonempty (Turing.TM2ComputableInPolyTime
      ClmDMain.finEncodingSimplexInput ClmDFiniteLP.finEncodingListRat
      (fun inp => solveFn (sortSimplex inp))) :=
    tm2_comp hsort hsolve
  have h2 : Nonempty (Turing.TM2ComputableInPolyTime
      ClmDMain.finEncodingSimplexInput finEncDSortedPair
      (fun inp => (solveFn (sortSimplex inp), inp))) :=
    tm2_pairWithInput rfl rfl rfl (fun inp => by simp [finEncDSortedPair,
      ClmDMain.finEncodingOfInj, encodeDSortedPair, ClmDFiniteLP.finEncodingListRat,
      ClmDMain.finEncodingSimplexInput]) h1
  let toValid : ClmDMain.SimplexInput → ValidDSorted := fun inp =>
    ⟨(solveFn (sortSimplex inp), inp), hsolve_len (sortSimplex inp)⟩
  have h3 : Nonempty (Turing.TM2ComputableInPolyTime
      ClmDMain.finEncodingSimplexInput finEncValidDSorted toValid) :=
    tm2_transport (ea := ClmDMain.finEncodingSimplexInput) (eb := finEncDSortedPair)
      (f := fun inp => (solveFn (sortSimplex inp), inp))
      rfl rfl (fun inp => ⟨inp, map_cast_eq _ _, map_cast_eq _ _⟩) h2
  have h4 := tm2_comp h3 hunsort
  exact tm2_congr (fun _ => rfl) h4

/-- Assemble polynomial-time computability of `evalCtrlDispatch r0CtrlEval` over
`finEncCtrlDispatch → ClmDControls.finEncListRat`. -/
theorem evalCtrlDispatch_polyTime
    (r0CtrlEval : ClmDControls.R0EvalInput → List ℚ)
    (hSR : Nonempty (Turing.TM2ComputableInPolyTime
      ClmDControls.finEncSingleRival ClmDControls.finEncListRat ClmDControls.avgSingleRivalList))
    (hR0 : Nonempty (Turing.TM2ComputableInPolyTime
      ClmDControls.finEncR0Eval ClmDControls.finEncListRat r0CtrlEval))
    (hZE : Nonempty (Turing.TM2ComputableInPolyTime
      ClmDControls.finEncZEta ClmDControls.finEncListRat ClmDControls.zEtaList)) :
    Nonempty (Turing.TM2ComputableInPolyTime
      finEncCtrlDispatch ClmDControls.finEncListRat (evalCtrlDispatch r0CtrlEval)) := by
  let eRZ := finEncSumΓ' ClmDControls.finEncR0Eval ClmDControls.finEncZEta rfl rfl
  let eSRZ := finEncSumΓ' ClmDControls.finEncSingleRival eRZ rfl rfl
  let eAll := finEncSumΓ' encUnitΓ' eSRZ rfl rfl
  have hRZ : Nonempty (Turing.TM2ComputableInPolyTime eRZ ClmDControls.finEncListRat
      (Sum.elim r0CtrlEval ClmDControls.zEtaList)) :=
    tm2_sumElim rfl rfl rfl
      (fun a => by simp [eRZ]) (fun b => by simp [eRZ]) hR0 hZE
  have hSRZ : Nonempty (Turing.TM2ComputableInPolyTime eSRZ ClmDControls.finEncListRat
      (Sum.elim ClmDControls.avgSingleRivalList
        (Sum.elim r0CtrlEval ClmDControls.zEtaList))) :=
    tm2_sumElim rfl rfl rfl
      (fun a => by simp [eSRZ]) (fun b => by simp [eSRZ]) hSR hRZ
  have hZero : Nonempty (Turing.TM2ComputableInPolyTime encUnitΓ' ClmDControls.finEncListRat
      (fun _ => List.replicate 21 0)) :=
    tm2_const encUnitΓ' ClmDControls.finEncListRat (List.replicate 21 0)
  have hAll : Nonempty (Turing.TM2ComputableInPolyTime eAll ClmDControls.finEncListRat
      (evalCtrlDispatch r0CtrlEval)) :=
    tm2_sumElim rfl rfl rfl
      (fun a => by simp [eAll]) (fun b => by simp [eAll]) hZero hSRZ
  refine tm2_of_eq_enc (ea := eAll) (eb := ClmDControls.finEncListRat)
    rfl rfl (fun x => ?_) (fun _ => map_cast_eq _ _) hAll
  refine (map_cast_eq (α := Γ') rfl (encodeCtrlDispatch x)).trans ?_
  rcases x with ⟨⟩ | (s | (r | z))
  · exact rfl
  · change Γ'.bit true :: Γ'.bit false :: ClmDControls.encodeSingleRival s =
      Γ'.bit true :: (Γ'.bit false :: (ClmDControls.encodeSingleRival s).map (cast rfl)).map (cast rfl)
    rw [map_cast_eq, map_cast_eq]
  · change Γ'.bit true :: Γ'.bit true :: Γ'.bit false :: ClmDControls.encodeR0Eval r =
      Γ'.bit true :: (Γ'.bit true :: (Γ'.bit false ::
        (ClmDControls.encodeR0Eval r).map (cast rfl)).map (cast rfl)).map (cast rfl)
    rw [map_cast_eq, map_cast_eq, map_cast_eq]
  · change Γ'.bit true :: Γ'.bit true :: Γ'.bit true :: ClmDControls.encodeZEta z =
      Γ'.bit true :: (Γ'.bit true :: (Γ'.bit true ::
        (ClmDControls.encodeZEta z).map (cast rfl)).map (cast rfl)).map (cast rfl)
    rw [map_cast_eq, map_cast_eq, map_cast_eq]

/-- Assemble polynomial-time computability of `ctrlFnOf`. -/
theorem ctrlFnOf_polyTime
    (hbc : BasicControlValid)
    (solveFn : ClmDFiniteLP.SortedSimplexInput → List ℚ)
    (hsolve_simp : ∀ s : ClmDFiniteLP.SortedSimplexInput,
      (fun k : Fin (s.n + 1) => (solveFn s).getD k.1 0) ∈ stdSimplex ℚ (Fin (s.n + 1)))
    (r0CtrlEval : ClmDControls.R0EvalInput → List ℚ)
    (hsel : Nonempty (Turing.TM2ComputableInPolyTime
      ClmDMain.finEncodingSimplexInput ClmDMain.finEncodingListRat (selFnOf solveFn)))
    (hproj : Nonempty (Turing.TM2ComputableInPolyTime
      ClmDMain.finEncodingCtrlInput ClmDMain.finEncodingSimplexInput ClmDMain.CtrlInput.simplex))
    (hprep : Nonempty (Turing.TM2ComputableInPolyTime
      finEncValidDCtrl finEncCtrlDispatch (prepareCtrl hbc)))
    (heval : Nonempty (Turing.TM2ComputableInPolyTime
      finEncCtrlDispatch ClmDControls.finEncListRat (evalCtrlDispatch r0CtrlEval)))
    (hstrip : Nonempty (Turing.TM2ComputableInPolyTime
      ClmDControls.finEncListRat ClmDMain.finEncodingListRat id)) :
    Nonempty (Turing.TM2ComputableInPolyTime
      ClmDMain.finEncodingCtrlInput ClmDMain.finEncodingListRat
      (ctrlFnOf hbc solveFn hsolve_simp r0CtrlEval)) := by
  have h1 : Nonempty (Turing.TM2ComputableInPolyTime
      ClmDMain.finEncodingCtrlInput ClmDMain.finEncodingListRat
      (fun c => selFnOf solveFn c.simplex)) :=
    tm2_comp hproj hsel
  have h2 : Nonempty (Turing.TM2ComputableInPolyTime
      ClmDMain.finEncodingCtrlInput finEncDCtrlPair
      (fun c => (selFnOf solveFn c.simplex, c))) :=
    tm2_pairWithInput rfl rfl rfl (fun c => by simp [finEncDCtrlPair,
      ClmDMain.finEncodingOfInj, encodeDCtrlPair, ClmDMain.finEncodingListRat,
      ClmDMain.finEncodingCtrlInput]) h1
  let toValid : ClmDMain.CtrlInput → ValidDCtrl := fun c =>
    let hsp := selFnOf_simplex_props solveFn c.simplex (hsolve_simp (sortSimplex c.simplex))
    ⟨(selFnOf solveFn c.simplex, c), selFnOf_length solveFn c.simplex, hsp.1, hsp.2⟩
  have h3 : Nonempty (Turing.TM2ComputableInPolyTime
      ClmDMain.finEncodingCtrlInput finEncValidDCtrl toValid) :=
    tm2_transport (ea := ClmDMain.finEncodingCtrlInput) (eb := finEncDCtrlPair)
      (f := fun c => (selFnOf solveFn c.simplex, c))
      rfl rfl (fun c => ⟨c, map_cast_eq _ _, map_cast_eq _ _⟩) h2
  have h4 := tm2_comp (tm2_comp (tm2_comp h3 hprep) heval) hstrip
  exact tm2_congr (fun _ => rfl) h4

end UL.Proof_clm_d_main
