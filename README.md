# A 0.6-Competitive Algorithm for Edge-Weighted Online Bipartite Matching with Free Disposal

Paper, verifier and Lean 4 proof by Alireza Farhadi and Mohammad Hajiaghayi.

We give a randomized online algorithm for edge-weighted online bipartite matching with free disposal
whose expected value is at least **0.6** times the weight of a maximum matching on every input. The
proof ends with a finite computation in exact arithmetic. The main theorem, including this
computation, is formally verified in Lean 4.

This branch accompanies the new version of arXiv:2611.06896. The code for the first version
(*Online Edge-Weighted Matching Beyond 0.55*, ratio 0.556195, a different method) is on the
[`main`](https://github.com/farhadi94/online-edge-weighted-matching/tree/main) branch.

| Path | Content |
| --- | --- |
| [`paper/main.pdf`](paper/main.pdf) | The paper |
| [`paper/`](paper/) | LaTeX source |
| [`paper/anc/`](paper/anc/) | Verifier (Python and C++) and certificate data |
| [`lean/`](lean/) | Lean 4 proof |

## Run the verifier

```bash
cd paper/anc
bash certificate/scan/opponent/check.sh
```

This replays every finite check used in the paper and prints `PASS 0.60001` after about 5–6 minutes.
It needs Bash, Python 3.10 or later, and a C++20 compiler with 128-bit integers.

## Check the Lean proof

With [elan](https://github.com/leanprover/elan) installed:

```bash
cd lean
lake exe cache get
lake build
```

This takes about 7 CPU-hours, almost all of it for one numerical check. The main theorem is
`UL.T_thm_1_1` in [`lean/UL/Final.lean`](lean/UL/Final.lean), and its statement uses only the
definitions in [`lean/UL/Def/def_2_problem.lean`](lean/UL/Def/def_2_problem.lean).
[`lean/UL/Audit.lean`](lean/UL/Audit.lean) checks which axioms the results depend on.

The proof uses Lean's three standard axioms, and two more (`Lean.ofReduceBool`,
`Lean.trustCompiler`) because one check runs as compiled Lean code. The Python and C++ programs are
not trusted. The polynomial-time version of the algorithm is also formalized, with running time
measured in a cost model defined in Lean. See [`lean/README.md`](lean/README.md) for details.

## Compile the paper

```bash
cd paper
tectonic -X compile main.tex
```
