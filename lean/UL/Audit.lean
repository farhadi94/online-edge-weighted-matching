import UL.Final
import UL.FinalPoly
set_option autoImplicit false

/-! Machine-checked summary of what the main results depend on. This file fails to build if a result
starts to depend on `sorry` or on any axiom not listed here. -/

open Lean Elab Command

/-- info: 'UL.T_thm_1_1' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UL.T_thm_1_1

/-- info: 'UL.T_clm_e_poly_time' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UL.T_clm_e_poly_time

/-- info: 'UL.T_clm_sec10_polytime' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UL.T_clm_sec10_polytime

/-! The proof that a successful run of the checker implies check (V5) does not trust the compiler. -/

/-- info: 'UL.Proof_clm_v5.checkV5_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UL.Proof_clm_v5.checkV5_sound

/-! The other numerical checks do not trust the compiler either. -/

/-- info: 'UL.T_clm_v1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UL.T_clm_v1

/-- info: 'UL.T_clm_v2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UL.T_clm_v2

/-- info: 'UL.T_clm_v3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UL.T_clm_v3

/-- info: 'UL.T_clm_v4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UL.T_clm_v4

/-! No file of this project, or of the two third-party proofs it uses, declares an axiom. -/

run_cmd do
  let env ← getEnv
  let mut bad : Array Name := #[]
  for (n, c) in env.constants.map₁.toList do
    if c matches .axiomInfo _ then
      if let some i := env.getModuleIdxFor? n then
        if [`UL, `Vendor, `TraceSqrt].contains env.header.moduleNames[i.toNat]!.getRoot then
          bad := bad.push n
  unless bad.isEmpty do throwError "declared axioms: {bad}"
