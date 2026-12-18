# Lean 4 verification of the 0.6-competitive algorithm

Lean 4 + Mathlib verification of *A 0.6-Competitive Algorithm for Edge-Weighted Online Bipartite
Matching with Free Disposal* (Alireza Farhadi, Mohammad Hajiaghayi).

## Main results

- **Theorem 1.1** (`UL.T_thm_1_1 : UL.S_thm_1_1`, `UL/Final.lean`): for every number `n` of offline
  vertices there is a randomized online algorithm with `E[ALG] >= 0.6 * OPT` on every finite input.
  The statement uses only the definitions in `UL/Def/def_2_problem.lean`.
- **Polynomial time** (`UL.T_clm_e_poly_time`, `UL.T_clm_sec10_polytime`, `UL/FinalPoly.lean`): for
  every rational `eps > 0` there is a program that is `(0.60001 - eps)`-competitive on rational
  inputs, with expected bit cost polynomial in the input size and `1/eps`. In particular, 0.6 is
  achieved in expected polynomial time. Cost is measured in the language of
  `UL/Def/def_cost_model.lean`; its equivalence with Turing-machine time is not formalized.

No file contains `sorry` or declares an axiom.

## What is trusted

Both results depend on the axioms `propext`, `Classical.choice`, `Quot.sound` (standard), and
`Lean.ofReduceBool`, `Lean.trustCompiler` (from `native_decide`). The last two are used only for
check (V5), the marked continuation tests: `checkV5` in `UL/Proof/clm_v5/Checker.lean` is a Lean
port of `marked.cpp`, proved to imply the paper's statement (`checkV5_sound`, standard axioms only)
and evaluated as compiled code in `UL/Proof/clm_v5/Shard*.lean`. The C++ program is not trusted.
All other numerical checks are evaluated by the Lean kernel.

## Build

Install [elan](https://github.com/leanprover/elan), then run in this directory:

```bash
lake exe cache get
lake build UL.Final UL.FinalPoly
```

The build prints the axioms of the main results. The (V5) evaluation takes about 7 CPU-hours;
changing the checker or its data repeats it.

## Layout

- `UL/Def`, `UL/Stmt/<id>.lean`, `UL/Proof/<id>.lean`: definitions, statements, proofs. A proof
  takes the statements it uses as hypotheses; the two `Final` files discharge all of them.
- `UL/Witness/<id>.lean`: the hypotheses of a statement can all hold.
- `*_hi`: the same tests at 0.60001 instead of 0.6, used by the polynomial-time result.
- `V5Main.lean`: `lake exe v5check ../paper/anc/certificate/scan/opponent` runs the Lean port of
  `marked.cpp` on the certificate files.
- `Vendor/FixedPointTheorems`: the Kakutani fixed-point theorem.

## Intermediate statements that differ from the paper

The main theorem is stated exactly as in the paper. These auxiliary statements differ slightly:

- **Conclusion of Section 8** (`clm_sec8_conclusion`): stated under the certificate (V1)-(V5), with
  the condition `pbar <= p* <= t/M` written out.
- **Lemma 5.6** (`lem_5_6`): the original statement, together with a level-by-level version for any
  target ratio.
- **Claim E.2** (`clm_e_q_bounds`): without the existence of a suitable action, which is proved in
  Appendix D.
- **Claim E.6 and Section 10** (`clm_e_poly_time`, `clm_sec10_polytime`): stated in the cost language
  instead of with a Turing machine.

## Third-party proofs

- `Vendor/FixedPointTheorems` is adapted from
  [harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4)
  (MIT license, see `Vendor/FixedPointTheorems/LICENSE`).
- Sion's minimax theorem comes from
  [renatoppl/trace-square-root](https://github.com/renatoppl/trace-square-root), the formalization of
  arXiv:2611.09615. Lake downloads it as a dependency.

## Credits

The first draft of the formalization was produced with UltraLeanifier, which was originally designed
by Mohammad Hajiaghayi.
