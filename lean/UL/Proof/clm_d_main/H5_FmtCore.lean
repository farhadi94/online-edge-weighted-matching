import UL.Stmt.clm_v4
import UL.Stmt.clm_v5

set_option autoImplicit false

namespace UL.Proof_clm_d_main.V4V5

/-! Fast unrolled decimal formatter for `ClmV4.unpackSeg` packed codes, together with the
soundness lemma `auxSegPasses_of_fmtStr` connecting `ClmV5.parseLine` to `ClmV4.unpackSeg`. -/

def d0 : Char := '0'
def d1 : Char := '1'
def d2 : Char := '2'
def d3 : Char := '3'
def d4 : Char := '4'
def d5 : Char := '5'
def d6 : Char := '6'
def d7 : Char := '7'
def d8 : Char := '8'
def d9 : Char := '9'
def sp : Char := ' '

def digitChar (n : Nat) : Char :=
  Bool.casesOn (Nat.ble n 4)
    (Bool.casesOn (Nat.ble n 6)
      (Bool.casesOn (Nat.beq n 7) (Bool.casesOn (Nat.beq n 8) d9 d8) d7)
      (Bool.casesOn (Nat.beq n 5) d6 d5))
    (Bool.casesOn (Nat.ble n 2)
      (Bool.casesOn (Nat.beq n 3) d4 d3)
      (Bool.casesOn (Nat.beq n 0) (Bool.casesOn (Nat.beq n 1) d2 d1) d0))

def step1 (f : Nat → List Char → List Char) (n : Nat) (acc : List Char) : List Char :=
  Bool.casesOn (Nat.beq n 0)
    (f (Nat.div n 10) (digitChar (Nat.mod n 10) :: acc))
    acc

def nc0 : Nat → List Char → List Char := fun _ acc => acc
def nc1 := step1 nc0
def nc2 := step1 nc1
def nc3 := step1 nc2
def nc4 := step1 nc3
def nc5 := step1 nc4
def nc6 := step1 nc5
def nc7 := step1 nc6
def nc8 := step1 nc7
def nc9 := step1 nc8
def nc10 := step1 nc9
def nc11 := step1 nc10
def nc12 := step1 nc11

def nz (f : Nat → List Char → List Char) (n : Nat) (acc : List Char) : List Char :=
  Bool.casesOn (Nat.beq n 0) (f n acc) (d0 :: acc)

def fmtCode (code : Nat) : List Char :=
  let h := Nat.div code 1000000000000000000000000000000000000000000000000000000000
  let j := Nat.mod (Nat.div code 100000000000000000000000000000000000000000000000000000000) 10
  let i := Nat.mod (Nat.div code 10000000000000000000000000000000000000000000000000000) 10000
  let k := Nat.mod (Nat.div code 10000000000000000000000000000000000000000000000000) 1000
  let t0 := Nat.mod (Nat.div code 100000000000000000000000000000000000000000) 100000000
  let t1 := Nat.mod (Nat.div code 1000000000000000000000000000000000) 100000000
  let p0 := Nat.mod (Nat.div code 1000000000000000000000) 1000000000000
  let p1 := Nat.mod (Nat.div code 1000000000) 1000000000000
  let fee := Nat.mod (Nat.div code 1000) 1000000
  let tilt := Nat.mod code 1000
  nz nc2 h (sp :: digitChar j :: sp :: nz nc4 i (sp :: nz nc3 k (sp ::
    nz nc8 t0 (sp :: nz nc8 t1 (sp :: nz nc12 p0 (sp :: nz nc12 p1 (sp ::
    nz nc6 fee (sp :: nz nc3 tilt []))))))))

def fmtStr (code : Nat) : String := String.ofList (fmtCode code)

def maxCode : Nat := 99999999999999999999999999999999999999999999999999999999999

def allBounded : List Nat → Bool
  | [] => true
  | c :: cs => Bool.casesOn (Nat.ble c maxCode) false (allBounded cs)

lemma allBounded_iff (cs : List Nat) :
    allBounded cs = true → ∀ c ∈ cs, c ≤ maxCode := by
  induction cs with
  | nil => intro _ _ h; cases h
  | cons a t ih =>
    intro h c hc
    unfold allBounded at h
    cases hb : Nat.ble a maxCode with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h
      rcases List.mem_cons.mp hc with rfl | hct
      · exact Nat.le_of_ble_eq_true hb
      · exact ih h c hct

lemma digitChar_toNat {n : Nat} (hn : n < 10) : (digitChar n).toNat = 48 + n := by
  have : ∀ k : Fin 10, (digitChar k.1).toNat = 48 + k.1 := by decide
  exact this ⟨n, hn⟩

lemma parseNatsGo_digit {d : Nat} (hd : d < 10) (rest : List Char)
    (cur : Nat) (inNum : Bool) (acc : List Nat) :
    ClmV5.parseNatsGo (digitChar d :: rest) cur inNum acc =
      ClmV5.parseNatsGo rest (cur * 10 + d) true acc := by
  conv_lhs => unfold ClmV5.parseNatsGo
  dsimp only
  have hto := digitChar_toNat hd
  have h1 : 48 ≤ (digitChar d).toNat ∧ (digitChar d).toNat ≤ 57 := by omega
  rw [if_pos h1, hto]
  congr 1
  omega

lemma parseNatsGo_sp (rest : List Char) (cur : Nat) (acc : List Nat) :
    ClmV5.parseNatsGo (sp :: rest) cur true acc =
      ClmV5.parseNatsGo rest 0 false (cur :: acc) := by
  conv_lhs => unfold ClmV5.parseNatsGo
  dsimp only
  have hsp : sp.toNat = 32 := rfl
  simp [hsp]

def NcSpec (B : Nat) (f : Nat → List Char → List Char) : Prop :=
  (∀ rest, f 0 rest = rest) ∧
  ∀ n, 0 < n → n < B → ∀ rest acc,
    ClmV5.parseNatsGo (f n rest) 0 false acc =
      ClmV5.parseNatsGo rest n true acc

lemma nc0_spec : NcSpec 1 nc0 :=
  ⟨fun _ => rfl, fun _ h0 h1 => by omega⟩

lemma step1_spec {B : Nat} {f : Nat → List Char → List Char} (hf : NcSpec B f) :
    NcSpec (B * 10) (step1 f) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro n h0 hB rest acc
  unfold step1
  have hne : Nat.beq n 0 = false := by
    cases hb : Nat.beq n 0 with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hb) (by omega)
  rw [hne]
  dsimp only
  have hmod : Nat.mod n 10 < 10 := Nat.mod_lt n (by omega)
  by_cases hlt : n < 10
  · have hdiv0 : Nat.div n 10 = 0 := Nat.div_eq_of_lt hlt
    rw [hdiv0, hf.1, parseNatsGo_digit hmod]
    congr 1
    change 0 * 10 + n % 10 = n
    omega
  · have hdiv_pos : 0 < Nat.div n 10 := Nat.div_pos (by omega) (by omega)
    have hdiv_lt : Nat.div n 10 < B := by change n / 10 < B; omega
    rw [hf.2 (Nat.div n 10) hdiv_pos hdiv_lt, parseNatsGo_digit hmod]
    congr 1
    change n / 10 * 10 + n % 10 = n
    omega

lemma nc1_spec : NcSpec 10 nc1 := step1_spec nc0_spec
lemma nc2_spec : NcSpec 100 nc2 := step1_spec nc1_spec
lemma nc3_spec : NcSpec 1000 nc3 := step1_spec nc2_spec
lemma nc4_spec : NcSpec 10000 nc4 := step1_spec nc3_spec
lemma nc5_spec : NcSpec 100000 nc5 := step1_spec nc4_spec
lemma nc6_spec : NcSpec 1000000 nc6 := step1_spec nc5_spec
lemma nc7_spec : NcSpec 10000000 nc7 := step1_spec nc6_spec
lemma nc8_spec : NcSpec 100000000 nc8 := step1_spec nc7_spec
lemma nc9_spec : NcSpec 1000000000 nc9 := step1_spec nc8_spec
lemma nc10_spec : NcSpec 10000000000 nc10 := step1_spec nc9_spec
lemma nc11_spec : NcSpec 100000000000 nc11 := step1_spec nc10_spec
lemma nc12_spec : NcSpec 1000000000000 nc12 := step1_spec nc11_spec

lemma nz_spec {B : Nat} {f : Nat → List Char → List Char} (hf : NcSpec B f)
    {n : Nat} (hn : n < B) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (nz f n rest) 0 false acc =
      ClmV5.parseNatsGo rest n true acc := by
  unfold nz
  by_cases h0 : n = 0
  · subst h0
    change ClmV5.parseNatsGo (digitChar 0 :: rest) 0 false acc = _
    rw [parseNatsGo_digit (by omega)]
  · have hne : Nat.beq n 0 = false := by
      cases hb : Nat.beq n 0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) h0
    rw [hne]
    exact hf.2 n (Nat.pos_of_ne_zero h0) hn rest acc

lemma parseNatsGo_fmtCode (code : Nat) (hcode : code ≤ maxCode) :
    let r := ClmV4.unpackSeg code
    ClmV5.parseNatsGo (fmtCode code) 0 false [] =
      some [r.h, r.j, r.i, r.k, r.t0, r.t1, r.p0, r.p1, r.fee, r.tilt] := by
  intro r
  unfold fmtCode
  dsimp only
  have hh : Nat.div code 1000000000000000000000000000000000000000000000000000000000 < 100 := by
    change code / 1000000000000000000000000000000000000000000000000000000000 < 100
    unfold maxCode at hcode
    omega
  have hj : Nat.mod (Nat.div code 100000000000000000000000000000000000000000000000000000000) 10 < 10 := Nat.mod_lt _ (by omega)
  have hi : Nat.mod (Nat.div code 10000000000000000000000000000000000000000000000000000) 10000 < 10000 := Nat.mod_lt _ (by omega)
  have hk : Nat.mod (Nat.div code 10000000000000000000000000000000000000000000000000) 1000 < 1000 := Nat.mod_lt _ (by omega)
  have ht0 : Nat.mod (Nat.div code 100000000000000000000000000000000000000000) 100000000 < 100000000 := Nat.mod_lt _ (by omega)
  have ht1 : Nat.mod (Nat.div code 1000000000000000000000000000000000) 100000000 < 100000000 := Nat.mod_lt _ (by omega)
  have hp0 : Nat.mod (Nat.div code 1000000000000000000000) 1000000000000 < 1000000000000 := Nat.mod_lt _ (by omega)
  have hp1 : Nat.mod (Nat.div code 1000000000) 1000000000000 < 1000000000000 := Nat.mod_lt _ (by omega)
  have hfee : Nat.mod (Nat.div code 1000) 1000000 < 1000000 := Nat.mod_lt _ (by omega)
  have htilt : Nat.mod code 1000 < 1000 := Nat.mod_lt _ (by omega)
  rw [nz_spec nc2_spec hh, parseNatsGo_sp,
      parseNatsGo_digit hj, Nat.zero_mul, Nat.zero_add, parseNatsGo_sp,
      nz_spec nc4_spec hi, parseNatsGo_sp,
      nz_spec nc3_spec hk, parseNatsGo_sp,
      nz_spec nc8_spec ht0, parseNatsGo_sp,
      nz_spec nc8_spec ht1, parseNatsGo_sp,
      nz_spec nc12_spec hp0, parseNatsGo_sp,
      nz_spec nc12_spec hp1, parseNatsGo_sp,
      nz_spec nc6_spec hfee, parseNatsGo_sp,
      nz_spec nc3_spec htilt]
  simp only [ClmV5.parseNatsGo, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  simp only [r, ClmV4.unpackSeg, Nat.div_div_eq_div_mul]
  rfl

lemma auxSegPasses_of_fmtStr {tr : LayerTriple} {code : Nat} {seg : ClmV5.AuxSeg}
    (hcode : code ≤ maxCode)
    (hp : ClmV5.parseLine (fmtStr code) = some seg)
    (hpass : ClmV5.auxSegPasses tr seg) :
    let r := ClmV4.unpackSeg code
    ∀ t ∈ Set.Icc r.tLoReal r.tHiReal, 0 < t →
      AuxListTestPassesWithEta paperCostTable (sec7Eta r.tHiReal) t
        (r.priceAt t) r.feeReal
        (roundedRList tr.g tr.ν tr.wbar r.roundedCase r.kPair t) := by
  intro r
  unfold ClmV5.parseLine fmtStr at hp
  rw [String.toList_ofList, parseNatsGo_fmtCode code hcode] at hp
  dsimp only at hp
  cases hpc : ClmV5.parseCase r.j with
  | none => rw [hpc] at hp; cases hp
  | some rc =>
    rw [hpc] at hp
    split_ifs at hp with hcond
    · cases hp
      have hrc : rc = r.roundedCase := by
        unfold ClmV5.parseCase at hpc
        unfold ClmV4.SegRow.roundedCase
        match hj : r.j with
        | 0 => rw [hj] at hpc; cases hpc; rfl
        | 1 => rw [hj] at hpc; cases hpc; rfl
        | 2 => rw [hj] at hpc; cases hpc; rfl
        | 3 => rw [hj] at hpc; cases hpc; rfl
        | _ + 4 => rw [hj] at hpc; cases hpc
      intro t ht ht0
      have h := hpass t ht ht0
      have hprice : ClmV5.segPriceAt
          ⟨r.h, rc, r.i, r.k, r.t0, r.t1, r.p0, r.p1, r.fee, r.tilt⟩ t = r.priceAt t := by
        simp only [ClmV5.segPriceAt, ClmV5.segT0, ClmV5.segT1, ClmV5.segP0, ClmV5.segP1,
          ClmV5.spendScale, ClmV5.priceScale, ClmV4.SegRow.priceAt, ClmV4.SegRow.tLoReal,
          ClmV4.SegRow.tHiReal, ClmV4.SegRow.pLoReal, ClmV4.SegRow.pHiReal,
          ClmV4.spendDenom, ClmV4.priceDenom]
        ring
      rw [hprice] at h
      simpa only [ClmV5.segEta, ClmV5.segT1, ClmV5.segAllowance, ClmV5.segK,
        ClmV5.spendScale, ClmV5.countScale, ClmV4.SegRow.tHiReal, ClmV4.SegRow.feeReal,
        ClmV4.SegRow.kPair, ClmV4.spendDenom, ClmV4.countDenom, hrc] using h

/-- Split a list of length `≤ 250` (in fact any list) into five 50-element slices. -/
lemma list_split5 {α : Type} (xs : List α) :
    xs = xs.take 50 ++ (xs.drop 50).take 50 ++ (xs.drop 100).take 50 ++
      (xs.drop 150).take 50 ++ xs.drop 200 := by
  have h1 : xs.drop 150 = (xs.drop 150).take 50 ++ xs.drop 200 := by
    simpa [List.drop_drop] using (List.take_append_drop 50 (xs.drop 150)).symm
  have h2 : xs.drop 100 = (xs.drop 100).take 50 ++ xs.drop 150 := by
    simpa [List.drop_drop] using (List.take_append_drop 50 (xs.drop 100)).symm
  have h3 : xs.drop 50 = (xs.drop 50).take 50 ++ xs.drop 100 := by
    simpa [List.drop_drop] using (List.take_append_drop 50 (xs.drop 50)).symm
  have h4 : xs = xs.take 50 ++ xs.drop 50 := (List.take_append_drop 50 xs).symm
  calc xs = xs.take 50 ++ xs.drop 50 := h4
    _ = xs.take 50 ++ ((xs.drop 50).take 50 ++ ((xs.drop 100).take 50 ++
          ((xs.drop 150).take 50 ++ xs.drop 200))) := by conv_lhs => rw [h3, h2, h1]
    _ = _ := by simp [List.append_assoc]

/-- Glue ten 50-row equalities into a 500-row equality (2 `ClmV4` chunks = 5 `ClmV5` chunks). -/
lemma glue500 {l0 l1 l2 l3 l4 : List String} {c0 c1 : List Nat}
    (h0 : l0.take 50 = (c0.take 50).map fmtStr)
    (h1 : l0.drop 50 = ((c0.drop 50).take 50).map fmtStr)
    (h2 : l1.take 50 = ((c0.drop 100).take 50).map fmtStr)
    (h3 : l1.drop 50 = ((c0.drop 150).take 50).map fmtStr)
    (h4 : l2.take 50 = (c0.drop 200).map fmtStr)
    (h5 : l2.drop 50 = (c1.take 50).map fmtStr)
    (h6 : l3.take 50 = ((c1.drop 50).take 50).map fmtStr)
    (h7 : l3.drop 50 = ((c1.drop 100).take 50).map fmtStr)
    (h8 : l4.take 50 = ((c1.drop 150).take 50).map fmtStr)
    (h9 : l4.drop 50 = (c1.drop 200).map fmtStr) :
    l0 ++ l1 ++ l2 ++ l3 ++ l4 = c0.map fmtStr ++ c1.map fmtStr := by
  conv_lhs =>
    rw [← List.take_append_drop 50 l0, ← List.take_append_drop 50 l1,
        ← List.take_append_drop 50 l2, ← List.take_append_drop 50 l3,
        ← List.take_append_drop 50 l4]
  conv_rhs =>
    rw [list_split5 c0, list_split5 c1]
  simp only [List.map_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, List.append_assoc]

end UL.Proof_clm_d_main.V4V5
