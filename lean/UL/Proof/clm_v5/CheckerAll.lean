import UL.Proof.clm_v5.ShardTail00
import UL.Proof.clm_v5.ShardTail01
import UL.Proof.clm_v5.ShardTail02
import UL.Proof.clm_v5.ShardTail03
import UL.Proof.clm_v5.ShardTail04
import UL.Proof.clm_v5.ShardTail05
import UL.Proof.clm_v5.ShardTail06
import UL.Proof.clm_v5.ShardTail07
import UL.Proof.clm_v5.ShardTail08
import UL.Proof.clm_v5.ShardTail09
import UL.Proof.clm_v5.ShardTail10
import UL.Proof.clm_v5.ShardTail11
import UL.Proof.clm_v5.ShardTail12
import UL.Proof.clm_v5.ShardTail13
import UL.Proof.clm_v5.ShardTail14
import UL.Proof.clm_v5.ShardTail15
import UL.Proof.clm_v5.ShardTail16
import UL.Proof.clm_v5.ShardTail17
import UL.Proof.clm_v5.ShardTail18
import UL.Proof.clm_v5.ShardBridge00
import UL.Proof.clm_v5.ShardBridge01
import UL.Proof.clm_v5.ShardBank00
import UL.Proof.clm_v5.ShardBank01
import UL.Proof.clm_v5.ShardBank02
import UL.Proof.clm_v5.ShardBank03
import UL.Proof.clm_v5.ShardBank04
import UL.Proof.clm_v5.ShardBank05
import UL.Proof.clm_v5.ShardBank06
import UL.Proof.clm_v5.ShardBank07
import UL.Proof.clm_v5.ShardBank08
import UL.Proof.clm_v5.ShardBank09
import UL.Proof.clm_v5.ShardBank10
import UL.Proof.clm_v5.ShardBank11
import UL.Proof.clm_v5.ShardBank12
import UL.Proof.clm_v5.ShardBank13
import UL.Proof.clm_v5.ShardBank14
import UL.Proof.clm_v5.ShardBank15
import UL.Proof.clm_v5.ShardBank16
import UL.Proof.clm_v5.ShardBank17
import UL.Proof.clm_v5.ShardBank18
import UL.Proof.clm_v5.ShardBank19
import UL.Proof.clm_v5.ShardBank20
import UL.Proof.clm_v5.ShardSmall00
import UL.Proof.clm_v5.ShardSmall01
import UL.Proof.clm_v5.ShardSmall02
import UL.Proof.clm_v5.ShardSmall03
import UL.Proof.clm_v5.ShardSmall04
import UL.Proof.clm_v5.ShardSmall05
import UL.Proof.clm_v5.ShardTable
import UL.Proof.clm_v5.CheckerFastSound
set_option autoImplicit false

/-!
# `checkV5 = true`

Combination of the generated `native_decide` shards `Shard*.lean`.
Building this module evaluates the whole (V5) check.

* Tail: 19 shards, estimated 1.6 h, max 323 s
* Bridge: 2 shards, estimated 0.1 h, max 323 s
* Bank: 21 shards, estimated 1.7 h, max 304 s
* Small: 6 shards, estimated 0.5 h, max 301 s
(estimates: single P-core of an Apple M-series machine)
-/

namespace UL.ClmV5Check

/-- All of `ClmV3.tailBoxes` passes (19 shards). -/
theorem v5_tail_okX : ClmV3.tailBoxes.all checkFixedBoxX = true :=
  have h0 : allRange checkFixedBoxX ClmV3.tailBoxes 0 17 = true := v5_tail_shard_00
  have h1 : allRange checkFixedBoxX ClmV3.tailBoxes 0 34 = true :=
    allRange_append checkFixedBoxX ClmV3.tailBoxes (b := 17) (by omega) (by omega) h0 v5_tail_shard_01
  have h2 : allRange checkFixedBoxX ClmV3.tailBoxes 0 52 = true :=
    allRange_append checkFixedBoxX ClmV3.tailBoxes (b := 34) (by omega) (by omega) h1 v5_tail_shard_02
  have h3 : allRange checkFixedBoxX ClmV3.tailBoxes 0 71 = true :=
    allRange_append checkFixedBoxX ClmV3.tailBoxes (b := 52) (by omega) (by omega) h2 v5_tail_shard_03
  have h4 : allRange checkFixedBoxX ClmV3.tailBoxes 0 86 = true :=
    allRange_append checkFixedBoxX ClmV3.tailBoxes (b := 71) (by omega) (by omega) h3 v5_tail_shard_04
  have h5 : allRange checkFixedBoxX ClmV3.tailBoxes 0 99 = true :=
    allRange_append checkFixedBoxX ClmV3.tailBoxes (b := 86) (by omega) (by omega) h4 v5_tail_shard_05
  have h6 : allRange checkFixedBoxX ClmV3.tailBoxes 0 108 = true :=
    allRange_append checkFixedBoxX ClmV3.tailBoxes (b := 99) (by omega) (by omega) h5 v5_tail_shard_06
  have h7 : allRange checkFixedBoxX ClmV3.tailBoxes 0 125 = true :=
    allRange_append checkFixedBoxX ClmV3.tailBoxes (b := 108) (by omega) (by omega) h6 v5_tail_shard_07
  have h8 : allRange checkFixedBoxX ClmV3.tailBoxes 0 141 = true :=
    allRange_append checkFixedBoxX ClmV3.tailBoxes (b := 125) (by omega) (by omega) h7 v5_tail_shard_08
  have h9 : allRange checkFixedBoxX ClmV3.tailBoxes 0 156 = true :=
    allRange_append checkFixedBoxX ClmV3.tailBoxes (b := 141) (by omega) (by omega) h8 v5_tail_shard_09
  have h10 : allRange checkFixedBoxX ClmV3.tailBoxes 0 172 = true :=
    allRange_append checkFixedBoxX ClmV3.tailBoxes (b := 156) (by omega) (by omega) h9 v5_tail_shard_10
  have h11 : allRange checkFixedBoxX ClmV3.tailBoxes 0 188 = true :=
    allRange_append checkFixedBoxX ClmV3.tailBoxes (b := 172) (by omega) (by omega) h10 v5_tail_shard_11
  have h12 : allRange checkFixedBoxX ClmV3.tailBoxes 0 201 = true :=
    allRange_append checkFixedBoxX ClmV3.tailBoxes (b := 188) (by omega) (by omega) h11 v5_tail_shard_12
  have h13 : allRange checkFixedBoxX ClmV3.tailBoxes 0 214 = true :=
    allRange_append checkFixedBoxX ClmV3.tailBoxes (b := 201) (by omega) (by omega) h12 v5_tail_shard_13
  have h14 : allRange checkFixedBoxX ClmV3.tailBoxes 0 227 = true :=
    allRange_append checkFixedBoxX ClmV3.tailBoxes (b := 214) (by omega) (by omega) h13 v5_tail_shard_14
  have h15 : allRange checkFixedBoxX ClmV3.tailBoxes 0 239 = true :=
    allRange_append checkFixedBoxX ClmV3.tailBoxes (b := 227) (by omega) (by omega) h14 v5_tail_shard_15
  have h16 : allRange checkFixedBoxX ClmV3.tailBoxes 0 251 = true :=
    allRange_append checkFixedBoxX ClmV3.tailBoxes (b := 239) (by omega) (by omega) h15 v5_tail_shard_16
  have h17 : allRange checkFixedBoxX ClmV3.tailBoxes 0 263 = true :=
    allRange_append checkFixedBoxX ClmV3.tailBoxes (b := 251) (by omega) (by omega) h16 v5_tail_shard_17
  all_of_prefix checkFixedBoxX ClmV3.tailBoxes 263 h17 v5_tail_shard_18

/-- All of `ClmV3.bridgeBoxes` passes (2 shards). -/
theorem v5_bridge_okX : ClmV3.bridgeBoxes.all checkFixedBoxX = true :=
  have h0 : allRange checkFixedBoxX ClmV3.bridgeBoxes 0 14 = true := v5_bridge_shard_00
  all_of_prefix checkFixedBoxX ClmV3.bridgeBoxes 14 h0 v5_bridge_shard_01

/-- All of `ClmV5.bankLines` passes (21 shards). -/
theorem v5_bank_okX : ClmV5.bankLines.all checkBankLineX = true :=
  have h0 : allRange checkBankLineX ClmV5.bankLines 0 1003 = true := v5_bank_shard_00
  have h1 : allRange checkBankLineX ClmV5.bankLines 0 1764 = true :=
    allRange_append checkBankLineX ClmV5.bankLines (b := 1003) (by omega) (by omega) h0 v5_bank_shard_01
  have h2 : allRange checkBankLineX ClmV5.bankLines 0 2277 = true :=
    allRange_append checkBankLineX ClmV5.bankLines (b := 1764) (by omega) (by omega) h1 v5_bank_shard_02
  have h3 : allRange checkBankLineX ClmV5.bankLines 0 2798 = true :=
    allRange_append checkBankLineX ClmV5.bankLines (b := 2277) (by omega) (by omega) h2 v5_bank_shard_03
  have h4 : allRange checkBankLineX ClmV5.bankLines 0 3208 = true :=
    allRange_append checkBankLineX ClmV5.bankLines (b := 2798) (by omega) (by omega) h3 v5_bank_shard_04
  have h5 : allRange checkBankLineX ClmV5.bankLines 0 3688 = true :=
    allRange_append checkBankLineX ClmV5.bankLines (b := 3208) (by omega) (by omega) h4 v5_bank_shard_05
  have h6 : allRange checkBankLineX ClmV5.bankLines 0 3884 = true :=
    allRange_append checkBankLineX ClmV5.bankLines (b := 3688) (by omega) (by omega) h5 v5_bank_shard_06
  have h7 : allRange checkBankLineX ClmV5.bankLines 0 4350 = true :=
    allRange_append checkBankLineX ClmV5.bankLines (b := 3884) (by omega) (by omega) h6 v5_bank_shard_07
  have h8 : allRange checkBankLineX ClmV5.bankLines 0 4770 = true :=
    allRange_append checkBankLineX ClmV5.bankLines (b := 4350) (by omega) (by omega) h7 v5_bank_shard_08
  have h9 : allRange checkBankLineX ClmV5.bankLines 0 5474 = true :=
    allRange_append checkBankLineX ClmV5.bankLines (b := 4770) (by omega) (by omega) h8 v5_bank_shard_09
  have h10 : allRange checkBankLineX ClmV5.bankLines 0 6601 = true :=
    allRange_append checkBankLineX ClmV5.bankLines (b := 5474) (by omega) (by omega) h9 v5_bank_shard_10
  have h11 : allRange checkBankLineX ClmV5.bankLines 0 7405 = true :=
    allRange_append checkBankLineX ClmV5.bankLines (b := 6601) (by omega) (by omega) h10 v5_bank_shard_11
  have h12 : allRange checkBankLineX ClmV5.bankLines 0 8078 = true :=
    allRange_append checkBankLineX ClmV5.bankLines (b := 7405) (by omega) (by omega) h11 v5_bank_shard_12
  have h13 : allRange checkBankLineX ClmV5.bankLines 0 8526 = true :=
    allRange_append checkBankLineX ClmV5.bankLines (b := 8078) (by omega) (by omega) h12 v5_bank_shard_13
  have h14 : allRange checkBankLineX ClmV5.bankLines 0 8926 = true :=
    allRange_append checkBankLineX ClmV5.bankLines (b := 8526) (by omega) (by omega) h13 v5_bank_shard_14
  have h15 : allRange checkBankLineX ClmV5.bankLines 0 9678 = true :=
    allRange_append checkBankLineX ClmV5.bankLines (b := 8926) (by omega) (by omega) h14 v5_bank_shard_15
  have h16 : allRange checkBankLineX ClmV5.bankLines 0 10258 = true :=
    allRange_append checkBankLineX ClmV5.bankLines (b := 9678) (by omega) (by omega) h15 v5_bank_shard_16
  have h17 : allRange checkBankLineX ClmV5.bankLines 0 11034 = true :=
    allRange_append checkBankLineX ClmV5.bankLines (b := 10258) (by omega) (by omega) h16 v5_bank_shard_17
  have h18 : allRange checkBankLineX ClmV5.bankLines 0 11520 = true :=
    allRange_append checkBankLineX ClmV5.bankLines (b := 11034) (by omega) (by omega) h17 v5_bank_shard_18
  have h19 : allRange checkBankLineX ClmV5.bankLines 0 12000 = true :=
    allRange_append checkBankLineX ClmV5.bankLines (b := 11520) (by omega) (by omega) h18 v5_bank_shard_19
  all_of_prefix checkBankLineX ClmV5.bankLines 12000 h19 v5_bank_shard_20

/-- All of `ClmV5.smallLines` passes (6 shards). -/
theorem v5_small_okX : ClmV5.smallLines.all checkSmallLineX = true :=
  have h0 : allRange checkSmallLineX ClmV5.smallLines 0 1960 = true := v5_small_shard_00
  have h1 : allRange checkSmallLineX ClmV5.smallLines 0 2903 = true :=
    allRange_append checkSmallLineX ClmV5.smallLines (b := 1960) (by omega) (by omega) h0 v5_small_shard_01
  have h2 : allRange checkSmallLineX ClmV5.smallLines 0 4174 = true :=
    allRange_append checkSmallLineX ClmV5.smallLines (b := 2903) (by omega) (by omega) h1 v5_small_shard_02
  have h3 : allRange checkSmallLineX ClmV5.smallLines 0 5006 = true :=
    allRange_append checkSmallLineX ClmV5.smallLines (b := 4174) (by omega) (by omega) h2 v5_small_shard_03
  have h4 : allRange checkSmallLineX ClmV5.smallLines 0 5650 = true :=
    allRange_append checkSmallLineX ClmV5.smallLines (b := 5006) (by omega) (by omega) h3 v5_small_shard_04
  all_of_prefix checkSmallLineX ClmV5.smallLines 5650 h4 v5_small_shard_05

/-! ## Transfer to the reference checker -/

theorem checkFixedBoxX_eq : checkFixedBoxX = checkFixedBox := by
  funext b; unfold checkFixedBoxX checkFixedBox; simp only [checkBoxX_eq]; rfl

theorem checkBankLineX_eq : checkBankLineX = checkBankLine := by
  funext l; unfold checkBankLineX checkBankLine; simp only [checkRecordX_eq]; rfl

theorem checkSmallLineX_eq : checkSmallLineX = checkSmallLine := by
  funext l; unfold checkSmallLineX checkSmallLine; simp only [checkRecordX_eq]; rfl

/-- Every tail box passes the reference check. -/
theorem v5_tail_ok : ClmV3.tailBoxes.all checkFixedBox = true := checkFixedBoxX_eq ▸ v5_tail_okX
/-- Every bridge box passes the reference check. -/
theorem v5_bridge_ok : ClmV3.bridgeBoxes.all checkFixedBox = true := checkFixedBoxX_eq ▸ v5_bridge_okX
/-- Every `bank.txt` line passes the reference check. -/
theorem v5_bank_ok : ClmV5.bankLines.all checkBankLine = true := checkBankLineX_eq ▸ v5_bank_okX
/-- Every `small.txt` line passes the reference check. -/
theorem v5_small_ok : ClmV5.smallLines.all checkSmallLine = true := checkSmallLineX_eq ▸ v5_small_okX

/-- The full (V5) reference check of `Checker.lean` passes. -/
theorem checkV5_ok : checkV5 = true := by
  simp only [checkV5, v5_table_ok, v5_tail_ok, v5_bridge_ok, v5_bank_ok, v5_small_ok,
    Bool.and_self]

end UL.ClmV5Check

/-! ## Generator (`genshards.py`), kept for reproducibility

```python
#!/usr/bin/env python3
"""Generate UL/Proof/clm_v5/Shard*.lean and CheckerAll.lean: native_decide certificates for (V5).

Usage: genshards.py <lean-06 root> <dir with times_{tail,bridge,bank,small}.txt>
Per-row costs come from an instrumented run of marked.cpp (lines "T row microseconds arcs");
Lean cost is estimated as RATIO[kind] * C++ time; rows are packed greedily into shards of about
TARGET seconds of (single P-core) Lean time.
"""
import os, sys
root, tdir = sys.argv[1], sys.argv[2]
d = os.path.join(root, "UL/Proof/clm_v5")
TARGET = 300.0
RATIO = {"tail": 15.0, "bridge": 15.0, "bank": 14.0, "small": 24.0}
# Unloaded total C++ user seconds per file (4 parallel workers); per-row times are rescaled to these.
CPP_TOTAL = {"tail": 383.0, "bridge": 23.0, "bank": 448.0, "small": 68.0}
parts = [  # (kind, list, check fn, unused, length)
    ("Tail",   "ClmV3.tailBoxes",   "checkFixedBoxX",  "Tail",   269),
    ("Bridge", "ClmV3.bridgeBoxes", "checkFixedBoxX",  "Bridge", 15),
    ("Bank",   "ClmV5.bankLines",   "checkBankLineX",  "Bank",   12437),
    ("Small",  "ClmV5.smallLines",  "checkSmallLineX", "Small",  6034),
]
HDR = """import UL.Proof.clm_v5.CheckerFastData
set_option autoImplicit false

/ -! (V5) certificate shard, generated by `genshards.py` (see `CheckerAll.lean`): `native_decide`
evaluation of the fast port of `marked.cpp` (`CheckerFast.lean`, precompiled library `V5Core`).
Estimated Lean time: {est:.0f} s. - /

namespace UL.ClmV5Check
"""
imports, combine, summary = [], [], []
for kind, lst, fn, pre, length in parts:
    cost = [0.0] * length
    for line in open(os.path.join(tdir, f"times_{kind.lower()}.txt")):
        _, n, us, _ = line.split()
        cost[int(n) - 1] = int(us) * 1e-6
    scale = CPP_TOTAL[kind.lower()] / sum(cost) * RATIO[kind.lower()]
    cost = [c * scale for c in cost]
    bounds, acc, a = [], 0.0, 0
    ests = []
    for i in range(length):
        acc += cost[i]
        if acc >= TARGET and i + 1 < length:
            bounds.append((a, i + 1)); ests.append(acc); a = i + 1; acc = 0.0
    bounds.append((a, None)); ests.append(acc)
    m = len(bounds)
    w = max(2, len(str(m - 1)))
    names = []
    for i, ((a, b), est) in enumerate(zip(bounds, ests)):
        tag = str(i).zfill(w)
        mod, thm = f"Shard{kind}{tag}", f"v5_{kind.lower()}_shard_{tag}"
        with open(os.path.join(d, mod + ".lean"), "w") as f:
            f.write(HDR.format(est=est))
            if b is not None:
                f.write(f"\n/ -- {kind} rows {a + 1}..{b} (1-based) pass. - /\n")
                f.write(f"theorem {thm} : allRange {fn} {lst} {a} {b} = true := by native_decide\n")
            else:
                f.write(f"\n/ -- {kind} rows {a + 1}..{length} (1-based, to the end) pass. - /\n")
                f.write(f"theorem {thm} : ({lst}.drop {a}).all {fn} = true := by native_decide\n")
            f.write("\nend UL.ClmV5Check\n")
        imports.append(f"import UL.Proof.clm_v5.{mod}")
        names.append(thm)
    summary.append(f"{kind}: {m} shards, estimated {sum(ests)/3600:.1f} h, max {max(ests):.0f} s")
    # chain proof: h_i : allRange f l 0 (end of shard i)
    lines = [f"/ -- All of `{lst}` passes ({m} shards). - /",
             f"theorem v5_{kind.lower()}_okX : {lst}.all {fn} = true :="]
    if m == 1:
        lines.append(f"  all_of_prefix {fn} {lst} 0 (by simp [allRange]) {names[0]}")
    else:
        lines.append(f"  have h0 : allRange {fn} {lst} 0 {bounds[0][1]} = true := {names[0]}")
        for i in range(1, m - 1):
            a, b = bounds[i]
            lines.append(f"  have h{i} : allRange {fn} {lst} 0 {b} = true :=")
            lines.append(f"    allRange_append {fn} {lst} (b := {a}) (by omega) (by omega) h{i-1} {names[i]}")
        lines.append(f"  all_of_prefix {fn} {lst} {bounds[-1][0]} h{m-2} {names[-1]}")
    combine.append("\n".join(lines) + "\n")
with open(os.path.join(d, "ShardTable.lean"), "w") as f:
    f.write(HDR.format(est=1))
    f.write("\n/ -- The input assertions of `init` on the cost table. - /\n")
    f.write("theorem v5_table_ok : paperTable.ok = true := by native_decide\n")
    f.write("\nend UL.ClmV5Check\n")
imports.append("import UL.Proof.clm_v5.ShardTable")
imports.append("import UL.Proof.clm_v5.CheckerFastSound")
gen_src = open(__file__).read()
with open(os.path.join(d, "CheckerAll.lean"), "w") as f:
    f.write("\n".join(imports) + "\nset_option autoImplicit false\n\n")
    f.write("/ -!\n# `checkV5 = true`\n\nCombination of the generated `native_decide` shards "
            "`Shard*.lean`.\nBuilding this module evaluates the whole (V5) check.\n\n")
    f.write("\n".join("* " + s for s in summary) + "\n(estimates: single P-core of an Apple M-series machine)\n- /\n\n")
    f.write("namespace UL.ClmV5Check\n\n")
    f.write("\n".join(combine))
    f.write("""
/ -! ## Transfer to the reference checker - /

theorem checkFixedBoxX_eq : checkFixedBoxX = checkFixedBox := by
  funext b; unfold checkFixedBoxX checkFixedBox; simp only [checkBoxX_eq]; rfl

theorem checkBankLineX_eq : checkBankLineX = checkBankLine := by
  funext l; unfold checkBankLineX checkBankLine; simp only [checkRecordX_eq]; rfl

theorem checkSmallLineX_eq : checkSmallLineX = checkSmallLine := by
  funext l; unfold checkSmallLineX checkSmallLine; simp only [checkRecordX_eq]; rfl

/ -- Every tail box passes the reference check. - /
theorem v5_tail_ok : ClmV3.tailBoxes.all checkFixedBox = true := checkFixedBoxX_eq ▸ v5_tail_okX
/ -- Every bridge box passes the reference check. - /
theorem v5_bridge_ok : ClmV3.bridgeBoxes.all checkFixedBox = true := checkFixedBoxX_eq ▸ v5_bridge_okX
/ -- Every `bank.txt` line passes the reference check. - /
theorem v5_bank_ok : ClmV5.bankLines.all checkBankLine = true := checkBankLineX_eq ▸ v5_bank_okX
/ -- Every `small.txt` line passes the reference check. - /
theorem v5_small_ok : ClmV5.smallLines.all checkSmallLine = true := checkSmallLineX_eq ▸ v5_small_okX

/ -- The full (V5) reference check of `Checker.lean` passes. - /
theorem checkV5_ok : checkV5 = true := by
  simp only [checkV5, v5_table_ok, v5_tail_ok, v5_bridge_ok, v5_bank_ok, v5_small_ok,
    Bool.and_self]

end UL.ClmV5Check

/ -! ## Generator (`genshards.py`), kept for reproducibility

```python
""" + gen_src.replace("/ -", "/ -").replace("- /", "- /") + """```
- /
""")
print("\n".join(summary), len(imports), "files")
```
-/
