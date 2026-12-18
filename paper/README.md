# A 0.6-Competitive Algorithm for Edge-Weighted Online Bipartite Matching with Free Disposal

Alireza Farhadi, Mohammad Hajiaghayi. Replacement for arXiv:2611.06896.

- `main.pdf`: the compiled paper.
- `main.tex`: root file, with one file per section (`sec*.tex`) and appendix (`app*.tex`); `refs.bib`.
- `anc/`: the exact verifier and its data (`anc/README.md`).

Build: `tectonic -X compile main.tex` (BibTeX is run automatically).

Verify: `cd anc && bash certificate/scan/opponent/check.sh` prints `PASS 0.60001` (5–6 minutes).
