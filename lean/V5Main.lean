import UL.Proof.clm_v5.CheckerFast

/-!
# `v5check`: run the Lean port of `marked.cpp` on the certificate data files

Usage:
* `v5check <opponent-dir>` — full check of `tail.txt`, `bridge.txt`, `bank.txt`, `small.txt`
  (cost table from `<opponent-dir>/../../algorithm/posterior-opponent.txt`);
* `v5check <opponent-dir> <tail|bridge|bank|small> <first> <last>` — rows `first..last` (1-based).

Rows are checked with the fast drivers of `CheckerFast.lean`, proved equal to the reference ones in
`CheckerFastSound.lean`, in parallel (`Task`s on the Lean thread pool).  `v5check <dir> dump <file>
<row>` prints the laws and some faces of a row, for comparison with an instrumented `marked.cpp`.  This executable reads the data
files at run time; the `native_decide` certificates (`UL/Proof/clm_v5/Shard*.lean`) instead use the
data embedded in `UL.Stmt.clm_v5` / `UL.Stmt.clm_v3` / `UL.Def.def_5_2`.
-/

open UL.ClmV5Check

/-- Parse whitespace-separated (possibly negative) integers. -/
def parseInts (s : String) : Array Int :=
  (((s.replace "\n" " ").replace "\t" " ").replace "\r" " " |>.splitOn " ").foldl
    (fun acc w => if w.isEmpty then acc else match w.toInt? with
      | some v => acc.push v
      | none => acc) #[]

/-- Read `posterior-opponent.txt`. -/
def readTable (path : System.FilePath) : IO TableData := do
  let xs := parseInts (← IO.FS.readFile path)
  let Lf := xs[0]!.toNat
  let Tf := xs[1]!.toNat
  let Nf := xs[2]!.toNat
  unless Lf == 11 && Tf == 4 && Nf == 20 do throw (IO.userError "bad header")
  let mut pos := 3
  let knots := xs.extract pos (pos + 12)
  pos := pos + 12
  let cuts := xs.extract pos (pos + 5)
  pos := pos + 5
  let reserve := xs.extract pos (pos + 12)
  pos := pos + 12
  let mut cost : Array (Array Int) := #[]
  for _ in [0:96] do
    cost := cost.push (xs.extract pos (pos + 21))
    pos := pos + 21
  unless pos == xs.size do throw (IO.userError "bad table length")
  return { knots, cuts, reserve, cost }

/-- One row kind. -/
inductive Kind | box | bank | small
  deriving BEq, Repr

/-- Check one data row. -/
def checkRow (c : Ctx) (kind : Kind) (row : Array Int) : Bool :=
  match kind with
  | .box =>
    row.size == 9 &&
      checkBoxX c ⟨row[0]!, row[1]!, row[2]!, row[3]!, row[4]!, row[5]!, row[6]!, row[7]!,
        row[8]!⟩ 80
  | .bank =>
    row.size == 10 &&
      checkRecordX c ⟨row[0]!, row[1]!, row[2]!, row[3]!, row[4]!, row[5]!, row[6]!, row[7]!,
        row[8]!, row[9]!⟩ 70 false
  | .small =>
    row.size == 10 &&
      checkRecordX c ⟨row[0]!, row[1]!, row[2]!, row[3]!, row[4]!, row[5]!, row[6]!, row[7]!,
        row[8]!, row[9]!⟩ 0 true

/-! ### Debug dump (`v5check <dir> dump <file> <row>`), compared against an instrumented C++ build -/

/-- Laws of a row (one per spend strip for boxes, one for records). -/
def rowLaws (c : Ctx) (kind : Kind) (row : Array Int) : List (Option Law) :=
  match kind with
  | .box =>
    let bx : Box := ⟨row[0]!, row[1]!, row[2]!, row[3]!, row[4]!, row[5]!, row[6]!, row[7]!,
      row[8]!⟩
    let g := boxGrid bx
    (List.range (g.size - 1)).map (fun i => do
      let a := g[i]!
      let b := g[i + 1]!
      let r ← boxWidths bx a b (NB + 2) 1 0 0 #[(0, 0)]
      let pa ← bx.p a
      let pb ← bx.p b
      buildLaw c a b 1 pa pb 0 330 r 80)
  | _ =>
    let small := kind == .small
    let rec_ : Record := ⟨row[0]!, row[1]!, row[2]!, row[3]!, row[4]!, row[5]!, row[6]!,
      row[7]!, row[8]!, row[9]!⟩
    [buildLaw c rec_.a rec_.b (rec_.unitK small) rec_.pa rec_.pb rec_.fee rec_.c
      (rec_.widths small) (if small then 0 else 70)]

def dumpFaces (c : Ctx) (law : Law) (a b : Int) (z : Phase) : String := Id.run do
  let mut out := ""
  match evaluateX c law (mkFLaw law) a b z with
  | none => out := out ++ "FACE none\n"
  | some fs =>
    for d in [0:fs.size] do
      let f := fs[d]!
      out := out ++ s!"FACE {z.base} {z.rate} {d} {f.l0} {f.l1} {f.u0} {f.u1}"
      for k in [0:4] do
        let zk := f.z[k]!
        out := out ++ s!" {zk.a} {zk.b} {zk.c}"
      out := out ++ "\n"
  return out

def dumpLaw (c : Ctx) (law? : Option Law) : String := Id.run do
  match law? with
  | none => return "LAW none\n"
  | some law =>
    let mp : Int := 1000000007
    let mut cs : Int := 0
    let mut cnt := 0
    for grp in law.arcs do
      for (k, wt) in grp.arcs do
        cnt := cnt + 1
        let t := (grp.x % mp + 3 * (grp.y % mp) + 5 * (k : Int)) % mp
        let mut ws : Int := 0
        for l in [0:law.J] do
          ws := (ws + (l + 1 : Int) * (wt[l]! % mp)) % mp
        cs := (cs + t * ws) % mp
    let mut out := s!"LAW {law.lo} {law.hi} {law.K} {law.p0} {law.p1} {law.rate} {law.eta} \
      {law.tilt} {law.J} {cnt} {cs}"
    for l in [0:law.J] do
      out := out ++ s!" {law.missing[l]!}"
    out := out ++ "\n"
    let g := strips c law.lo law.hi
    for i in [1:g.size] do
      let a := g[i - 1]!
      let b := g[i]!
      if a == b then continue
      let rows := phaseRows c a b
      let phases := rows.map (·.1) |>.push rows.back!.2
      out := out ++ s!"STRIP {a} {b} {phases.size}\n"
      out := out ++ dumpFaces c law a b phases[0]!
      out := out ++ dumpFaces c law a b phases.back!
      out := out ++ dumpFaces c law a b phases[phases.size / 2]!
    return out

/-- Result of a chunk: first row, last row, failing rows, milliseconds. -/
structure ChunkResult where
  first : Nat
  last : Nat
  fails : Array Nat
  ms : Nat

/-- Check rows `[first, last]` (1-based) of `rows`, timing the work. -/
def runChunk (c : Ctx) (kind : Kind) (rows : Array (Array Int)) (first last : Nat) :
    IO ChunkResult := do
  let t0 ← IO.monoMsNow
  let mut fails : Array Nat := #[]
  for i in [first:last + 1] do
    if !(checkRow c kind rows[i - 1]!) then fails := fails.push i
  let t1 ← IO.monoMsNow
  let out ← IO.getStdout
  out.putStrLn s!"  done rows {first}-{last} of {repr kind}: {if fails.isEmpty then "pass" else s!"FAIL {fails}"} ({t1 - t0} ms)"
  out.flush
  return { first, last, fails, ms := t1 - t0 }

def fileInfo (name : String) : Kind × Nat :=
  match name with
  | "tail" => (.box, 1)
  | "bridge" => (.box, 1)
  | "bank" => (.bank, 40)
  | _ => (.small, 60)

/-- Check `rows` of `name` in parallel chunks; returns whether all passed. -/
def runFile (c : Ctx) (dir : System.FilePath) (name : String) (first? last? : Option Nat) :
    IO (List (Task (Except IO.Error ChunkResult)) × String × Nat × Nat) := do
  let lines := (← IO.FS.readFile (dir / s!"{name}.txt")).splitOn "\n" |>.filter (!·.isEmpty)
  let rows := lines.toArray.map parseInts
  let (kind, chunk) := fileInfo name
  let first := first?.getD 1
  let last := last?.getD rows.size
  let mut tasks := []
  let mut s := first
  while s ≤ last do
    let e := min last (s + chunk - 1)
    let t ← IO.asTask (runChunk c kind rows s e)
    tasks := tasks ++ [t]
    s := e + 1
  return (tasks, name, first, last)

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "."
  let tab ← readTable (dir / ".." / ".." / "algorithm" / "posterior-opponent.txt")
  unless tab.ok do
    IO.println "FAIL table assertions"
    return 1
  let c := mkCtx tab
  -- force the binomial table before timing
  IO.println s!"prob table checksum {c.prob.foldl (· + ·) 0 % 1000000007}"
  match args with
  | [_, "dump", f, r] =>
    let lines := (← IO.FS.readFile (dir / s!"{f}.txt")).splitOn "\n" |>.filter (!·.isEmpty)
    let row := parseInts lines[r.toNat! - 1]!
    for law in rowLaws c (fileInfo f).1 row do
      IO.print (dumpLaw c law)
    return 0
  | _ => pure ()
  let files : List (String × Option Nat × Option Nat) :=
    match args with
    | [_, f, a, b] => [(f, a.toNat?, b.toNat?)]
    | [_, f] => [(f, none, none)]
    | _ => [("small", none, none), ("bridge", none, none), ("bank", none, none),
            ("tail", none, none)]
  let t0 ← IO.monoMsNow
  let mut jobs := []
  for (f, a, b) in files do
    jobs := jobs ++ [← runFile c dir f a b]
  let mut allOk := true
  for (tasks, name, first, last) in jobs do
    let mut fails : Array Nat := #[]
    let mut cpu := 0
    let mut maxChunk := 0
    for t in tasks do
      match ← IO.wait t with
      | .ok r =>
        fails := fails ++ r.fails
        cpu := cpu + r.ms
        maxChunk := max maxChunk r.ms
      | .error e =>
        IO.println s!"  {name}: error {e}"
        allOk := false
    let now ← IO.monoMsNow
    IO.println s!"{name} rows {first}..{last}: {if fails.isEmpty then "PASS" else "FAIL"} \
      (failures {fails.toList.take 20}); cpu {cpu} ms, max chunk {maxChunk} ms, \
      wall so far {now - t0} ms"
    (← IO.getStdout).flush
    if !fails.isEmpty then allOk := false
  let t1 ← IO.monoMsNow
  IO.println s!"total wall {t1 - t0} ms"
  if allOk then
    IO.println "PASS 0.60001"
    return 0
  else
    IO.println "FAIL"
    return 1
