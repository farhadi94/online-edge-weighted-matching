# Verifier for "A 0.6-Competitive Algorithm for Edge-Weighted Online Bipartite Matching with Free Disposal"

From this directory run

```sh
bash certificate/scan/opponent/check.sh
```

The script replays every finite check used in the proof and prints `PASS 0.60001` on success
(exit status 0). It needs Bash, Python 3.10 or later (standard library only, assertions enabled)
and a C++20 compiler with signed 128-bit integers (Clang or GCC; set `CXX` to choose one).
No network access, optimization solver or floating-point decision is used. A full run with four
parallel workers takes about 5–6 minutes on a recent laptop. `certificate/scan/opponent/replay.txt`
is a saved transcript of a successful run.

| File | Role (paper section) |
| --- | --- |
| `certificate/algorithm/posterior-opponent.txt` | cost table: 12 exposure knots × 4 key classes × 2 rival bits × 21 mesh points, and baselines (Def. 5.2, App. C) |
| `certificate/algorithm/posterior-opponent.py` | table properties and interval tests (E1)–(E3) (Sec. 7, App. B) |
| `certificate/scan/opponent/tail.txt`, `tail-cover.py` | 269 fixed boxes for dispersed profiles (Sec. 8.2) |
| `certificate/scan/opponent/bridge.txt`, `bridge-cover.py` | 15 fixed boxes for the transition region (Sec. 8.2) |
| `certificate/scan/opponent/{bank,small}.cells`, `{bank,small}.txt`, `layers.py` | count regions, auxiliary lists, price and fee inequalities (Sec. 8.3–8.4, App. A.4) |
| `certificate/scan/opponent/marked.cpp` | marked continuation tests and allowances (App. A, App. C) |
