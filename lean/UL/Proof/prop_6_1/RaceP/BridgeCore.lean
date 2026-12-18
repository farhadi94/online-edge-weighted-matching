import UL.Stmt.clm_v4
import UL.Stmt.clm_v5
import UL.Proof.prop_6_1.RaceP.BridgeFmt
set_option autoImplicit false

namespace UL.Proof_prop_6_1_RaceP

private theorem char_ofNat_toNat_lt {n : Nat} (hn : n < 128) : (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := Or.inl (by omega)
  simp only [Char.ofNat, dif_pos hv, Char.ofNatAux, Char.toNat]
  rfl

private theorem parseNatsGo_digit {d : Nat} (hd : d < 10) (rest : List Char)
    (cur : Nat) (inNum : Bool) (acc : List Nat) :
    ClmV5.parseNatsGo (Char.ofNat (Nat.add (nat_lit 48) d) :: rest) cur inNum acc =
      ClmV5.parseNatsGo rest (cur * 10 + d) true acc := by
  have hc : (Char.ofNat (Nat.add (nat_lit 48) d)).toNat = 48 + d :=
    char_ofNat_toNat_lt (by change 48 + d < 128; omega)
  simp only [ClmV5.parseNatsGo, hc]
  rw [if_pos ⟨by omega, by omega⟩]
  have heq : cur * 10 + (48 + d - 48) = cur * 10 + d := by omega
  rw [heq]

private theorem parseNatsGo_space (rest : List Char) (cur : Nat) (acc : List Nat) :
    ClmV5.parseNatsGo (Char.ofNat (nat_lit 32) :: rest) cur true acc =
      ClmV5.parseNatsGo rest 0 false (cur :: acc) := by
  have hc : (Char.ofNat (nat_lit 32)).toNat = 32 := char_ofNat_toNat_lt (by decide)
  simp [ClmV5.parseNatsGo, hc]

private theorem parseNatsGo_fix1 (n cur : Nat) (inNum : Bool) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (fix1 n rest) cur inNum acc =
      ClmV5.parseNatsGo rest (cur * 10 + n % 10) true acc :=
  parseNatsGo_digit (Nat.mod_lt n (by decide)) rest cur inNum acc

private theorem parseNatsGo_fix2 (n cur : Nat) (inNum : Bool) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (fix2 n rest) cur inNum acc =
      ClmV5.parseNatsGo rest (cur * 100 + n % 100) true acc := by
  change ClmV5.parseNatsGo (Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10)) (nat_lit 10))) :: fix1 n rest) cur inNum acc = _
  have hd : Nat.mod (Nat.div n (nat_lit 10)) (nat_lit 10) < 10 := Nat.mod_lt _ (by decide)
  rw [parseNatsGo_digit hd, parseNatsGo_fix1]
  have heq : (cur * 10 + Nat.mod (Nat.div n (nat_lit 10)) (nat_lit 10)) * 10 + n % 10 = cur * 100 + n % 100 := by
    change (cur * 10 + (n / 10) % 10) * 10 + n % 10 = cur * 100 + n % 100
    omega
  rw [heq]

private theorem parseNatsGo_fix3 (n cur : Nat) (inNum : Bool) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (fix3 n rest) cur inNum acc =
      ClmV5.parseNatsGo rest (cur * 1000 + n % 1000) true acc := by
  change ClmV5.parseNatsGo (Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100)) (nat_lit 10))) :: fix2 n rest) cur inNum acc = _
  have hd : Nat.mod (Nat.div n (nat_lit 100)) (nat_lit 10) < 10 := Nat.mod_lt _ (by decide)
  rw [parseNatsGo_digit hd, parseNatsGo_fix2]
  have heq : (cur * 10 + Nat.mod (Nat.div n (nat_lit 100)) (nat_lit 10)) * 100 + n % 100 = cur * 1000 + n % 1000 := by
    change (cur * 10 + (n / 100) % 10) * 100 + n % 100 = cur * 1000 + n % 1000
    omega
  rw [heq]

private theorem parseNatsGo_fix4 (n cur : Nat) (inNum : Bool) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (fix4 n rest) cur inNum acc =
      ClmV5.parseNatsGo rest (cur * 10000 + n % 10000) true acc := by
  change ClmV5.parseNatsGo (Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000)) (nat_lit 10))) :: fix3 n rest) cur inNum acc = _
  have hd : Nat.mod (Nat.div n (nat_lit 1000)) (nat_lit 10) < 10 := Nat.mod_lt _ (by decide)
  rw [parseNatsGo_digit hd, parseNatsGo_fix3]
  have heq : (cur * 10 + Nat.mod (Nat.div n (nat_lit 1000)) (nat_lit 10)) * 1000 + n % 1000 = cur * 10000 + n % 10000 := by
    change (cur * 10 + (n / 1000) % 10) * 1000 + n % 1000 = cur * 10000 + n % 10000
    omega
  rw [heq]

private theorem parseNatsGo_fix5 (n cur : Nat) (inNum : Bool) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (fix5 n rest) cur inNum acc =
      ClmV5.parseNatsGo rest (cur * 100000 + n % 100000) true acc := by
  change ClmV5.parseNatsGo (Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10000)) (nat_lit 10))) :: fix4 n rest) cur inNum acc = _
  have hd : Nat.mod (Nat.div n (nat_lit 10000)) (nat_lit 10) < 10 := Nat.mod_lt _ (by decide)
  rw [parseNatsGo_digit hd, parseNatsGo_fix4]
  have heq : (cur * 10 + Nat.mod (Nat.div n (nat_lit 10000)) (nat_lit 10)) * 10000 + n % 10000 = cur * 100000 + n % 100000 := by
    change (cur * 10 + (n / 10000) % 10) * 10000 + n % 10000 = cur * 100000 + n % 100000
    omega
  rw [heq]

private theorem parseNatsGo_fix6 (n cur : Nat) (inNum : Bool) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (fix6 n rest) cur inNum acc =
      ClmV5.parseNatsGo rest (cur * 1000000 + n % 1000000) true acc := by
  change ClmV5.parseNatsGo (Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100000)) (nat_lit 10))) :: fix5 n rest) cur inNum acc = _
  have hd : Nat.mod (Nat.div n (nat_lit 100000)) (nat_lit 10) < 10 := Nat.mod_lt _ (by decide)
  rw [parseNatsGo_digit hd, parseNatsGo_fix5]
  have heq : (cur * 10 + Nat.mod (Nat.div n (nat_lit 100000)) (nat_lit 10)) * 100000 + n % 100000 = cur * 1000000 + n % 1000000 := by
    change (cur * 10 + (n / 100000) % 10) * 100000 + n % 100000 = cur * 1000000 + n % 1000000
    omega
  rw [heq]

private theorem parseNatsGo_fix7 (n cur : Nat) (inNum : Bool) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (fix7 n rest) cur inNum acc =
      ClmV5.parseNatsGo rest (cur * 10000000 + n % 10000000) true acc := by
  change ClmV5.parseNatsGo (Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000000)) (nat_lit 10))) :: fix6 n rest) cur inNum acc = _
  have hd : Nat.mod (Nat.div n (nat_lit 1000000)) (nat_lit 10) < 10 := Nat.mod_lt _ (by decide)
  rw [parseNatsGo_digit hd, parseNatsGo_fix6]
  have heq : (cur * 10 + Nat.mod (Nat.div n (nat_lit 1000000)) (nat_lit 10)) * 1000000 + n % 1000000 = cur * 10000000 + n % 10000000 := by
    change (cur * 10 + (n / 1000000) % 10) * 1000000 + n % 1000000 = cur * 10000000 + n % 10000000
    omega
  rw [heq]

private theorem parseNatsGo_fix8 (n cur : Nat) (inNum : Bool) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (fix8 n rest) cur inNum acc =
      ClmV5.parseNatsGo rest (cur * 100000000 + n % 100000000) true acc := by
  change ClmV5.parseNatsGo (Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10000000)) (nat_lit 10))) :: fix7 n rest) cur inNum acc = _
  have hd : Nat.mod (Nat.div n (nat_lit 10000000)) (nat_lit 10) < 10 := Nat.mod_lt _ (by decide)
  rw [parseNatsGo_digit hd, parseNatsGo_fix7]
  have heq : (cur * 10 + Nat.mod (Nat.div n (nat_lit 10000000)) (nat_lit 10)) * 10000000 + n % 10000000 = cur * 100000000 + n % 100000000 := by
    change (cur * 10 + (n / 10000000) % 10) * 10000000 + n % 10000000 = cur * 100000000 + n % 100000000
    omega
  rw [heq]

private theorem parseNatsGo_fix9 (n cur : Nat) (inNum : Bool) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (fix9 n rest) cur inNum acc =
      ClmV5.parseNatsGo rest (cur * 1000000000 + n % 1000000000) true acc := by
  change ClmV5.parseNatsGo (Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100000000)) (nat_lit 10))) :: fix8 n rest) cur inNum acc = _
  have hd : Nat.mod (Nat.div n (nat_lit 100000000)) (nat_lit 10) < 10 := Nat.mod_lt _ (by decide)
  rw [parseNatsGo_digit hd, parseNatsGo_fix8]
  have heq : (cur * 10 + Nat.mod (Nat.div n (nat_lit 100000000)) (nat_lit 10)) * 100000000 + n % 100000000 = cur * 1000000000 + n % 1000000000 := by
    change (cur * 10 + (n / 100000000) % 10) * 100000000 + n % 100000000 = cur * 1000000000 + n % 1000000000
    omega
  rw [heq]

private theorem parseNatsGo_fix10 (n cur : Nat) (inNum : Bool) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (fix10 n rest) cur inNum acc =
      ClmV5.parseNatsGo rest (cur * 10000000000 + n % 10000000000) true acc := by
  change ClmV5.parseNatsGo (Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000000000)) (nat_lit 10))) :: fix9 n rest) cur inNum acc = _
  have hd : Nat.mod (Nat.div n (nat_lit 1000000000)) (nat_lit 10) < 10 := Nat.mod_lt _ (by decide)
  rw [parseNatsGo_digit hd, parseNatsGo_fix9]
  have heq : (cur * 10 + Nat.mod (Nat.div n (nat_lit 1000000000)) (nat_lit 10)) * 1000000000 + n % 1000000000 = cur * 10000000000 + n % 10000000000 := by
    change (cur * 10 + (n / 1000000000) % 10) * 1000000000 + n % 1000000000 = cur * 10000000000 + n % 10000000000
    omega
  rw [heq]

private theorem parseNatsGo_fix11 (n cur : Nat) (inNum : Bool) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (fix11 n rest) cur inNum acc =
      ClmV5.parseNatsGo rest (cur * 100000000000 + n % 100000000000) true acc := by
  change ClmV5.parseNatsGo (Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10000000000)) (nat_lit 10))) :: fix10 n rest) cur inNum acc = _
  have hd : Nat.mod (Nat.div n (nat_lit 10000000000)) (nat_lit 10) < 10 := Nat.mod_lt _ (by decide)
  rw [parseNatsGo_digit hd, parseNatsGo_fix10]
  have heq : (cur * 10 + Nat.mod (Nat.div n (nat_lit 10000000000)) (nat_lit 10)) * 10000000000 + n % 10000000000 = cur * 100000000000 + n % 100000000000 := by
    change (cur * 10 + (n / 10000000000) % 10) * 10000000000 + n % 10000000000 = cur * 100000000000 + n % 100000000000
    omega
  rw [heq]

private theorem parseNatsGo_fix12 (n cur : Nat) (inNum : Bool) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (fix12 n rest) cur inNum acc =
      ClmV5.parseNatsGo rest (cur * 1000000000000 + n % 1000000000000) true acc := by
  change ClmV5.parseNatsGo (Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100000000000)) (nat_lit 10))) :: fix11 n rest) cur inNum acc = _
  have hd : Nat.mod (Nat.div n (nat_lit 100000000000)) (nat_lit 10) < 10 := Nat.mod_lt _ (by decide)
  rw [parseNatsGo_digit hd, parseNatsGo_fix11]
  have heq : (cur * 10 + Nat.mod (Nat.div n (nat_lit 100000000000)) (nat_lit 10)) * 100000000000 + n % 100000000000 = cur * 1000000000000 + n % 1000000000000 := by
    change (cur * 10 + (n / 100000000000) % 10) * 100000000000 + n % 100000000000 = cur * 1000000000000 + n % 1000000000000
    omega
  rw [heq]

private theorem parseNatsGo_push1 {n : Nat} (hn : n < 10) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (push1 n rest) 0 false acc =
      ClmV5.parseNatsGo rest n true acc := by
  change ClmV5.parseNatsGo (fix1 n rest) 0 false acc = _
  rw [parseNatsGo_fix1]
  have heq : 0 * 10 + n % 10 = n := by omega
  rw [heq]

private theorem parseNatsGo_push2 {n : Nat} (hn : n < 100) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (push2 n rest) 0 false acc =
      ClmV5.parseNatsGo rest n true acc := by
  unfold push2
  cases hb : Nat.ble (nat_lit 10) n with
  | false =>
    have hlt : n < 10 := by
      have : ¬ (10 ≤ n) := fun h => by
        have := Nat.ble_eq.mpr h
        change Nat.ble 10 n = false at hb
        rw [this] at hb; cases hb
      omega
    exact parseNatsGo_push1 hlt rest acc
  | true =>
    dsimp only
    rw [parseNatsGo_fix2]
    have heq : 0 * 100 + n % 100 = n := by omega
    rw [heq]

private theorem parseNatsGo_push3 {n : Nat} (hn : n < 1000) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (push3 n rest) 0 false acc =
      ClmV5.parseNatsGo rest n true acc := by
  unfold push3
  cases hb : Nat.ble (nat_lit 100) n with
  | false =>
    have hlt : n < 100 := by
      have : ¬ (100 ≤ n) := fun h => by
        have := Nat.ble_eq.mpr h
        change Nat.ble 100 n = false at hb
        rw [this] at hb; cases hb
      omega
    exact parseNatsGo_push2 hlt rest acc
  | true =>
    dsimp only
    rw [parseNatsGo_fix3]
    have heq : 0 * 1000 + n % 1000 = n := by omega
    rw [heq]

private theorem parseNatsGo_push4 {n : Nat} (hn : n < 10000) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (push4 n rest) 0 false acc =
      ClmV5.parseNatsGo rest n true acc := by
  unfold push4
  cases hb : Nat.ble (nat_lit 1000) n with
  | false =>
    have hlt : n < 1000 := by
      have : ¬ (1000 ≤ n) := fun h => by
        have := Nat.ble_eq.mpr h
        change Nat.ble 1000 n = false at hb
        rw [this] at hb; cases hb
      omega
    exact parseNatsGo_push3 hlt rest acc
  | true =>
    dsimp only
    rw [parseNatsGo_fix4]
    have heq : 0 * 10000 + n % 10000 = n := by omega
    rw [heq]

private theorem parseNatsGo_push5 {n : Nat} (hn : n < 100000) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (push5 n rest) 0 false acc =
      ClmV5.parseNatsGo rest n true acc := by
  unfold push5
  cases hb : Nat.ble (nat_lit 10000) n with
  | false =>
    have hlt : n < 10000 := by
      have : ¬ (10000 ≤ n) := fun h => by
        have := Nat.ble_eq.mpr h
        change Nat.ble 10000 n = false at hb
        rw [this] at hb; cases hb
      omega
    exact parseNatsGo_push4 hlt rest acc
  | true =>
    dsimp only
    rw [parseNatsGo_fix5]
    have heq : 0 * 100000 + n % 100000 = n := by omega
    rw [heq]

private theorem parseNatsGo_push6 {n : Nat} (hn : n < 1000000) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (push6 n rest) 0 false acc =
      ClmV5.parseNatsGo rest n true acc := by
  unfold push6
  cases hb : Nat.ble (nat_lit 100000) n with
  | false =>
    have hlt : n < 100000 := by
      have : ¬ (100000 ≤ n) := fun h => by
        have := Nat.ble_eq.mpr h
        change Nat.ble 100000 n = false at hb
        rw [this] at hb; cases hb
      omega
    exact parseNatsGo_push5 hlt rest acc
  | true =>
    dsimp only
    rw [parseNatsGo_fix6]
    have heq : 0 * 1000000 + n % 1000000 = n := by omega
    rw [heq]

private theorem parseNatsGo_push7 {n : Nat} (hn : n < 10000000) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (push7 n rest) 0 false acc =
      ClmV5.parseNatsGo rest n true acc := by
  unfold push7
  cases hb : Nat.ble (nat_lit 1000000) n with
  | false =>
    have hlt : n < 1000000 := by
      have : ¬ (1000000 ≤ n) := fun h => by
        have := Nat.ble_eq.mpr h
        change Nat.ble 1000000 n = false at hb
        rw [this] at hb; cases hb
      omega
    exact parseNatsGo_push6 hlt rest acc
  | true =>
    dsimp only
    rw [parseNatsGo_fix7]
    have heq : 0 * 10000000 + n % 10000000 = n := by omega
    rw [heq]

private theorem parseNatsGo_push8 {n : Nat} (hn : n < 100000000) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (push8 n rest) 0 false acc =
      ClmV5.parseNatsGo rest n true acc := by
  unfold push8
  cases hb : Nat.ble (nat_lit 10000000) n with
  | false =>
    have hlt : n < 10000000 := by
      have : ¬ (10000000 ≤ n) := fun h => by
        have := Nat.ble_eq.mpr h
        change Nat.ble 10000000 n = false at hb
        rw [this] at hb; cases hb
      omega
    exact parseNatsGo_push7 hlt rest acc
  | true =>
    dsimp only
    rw [parseNatsGo_fix8]
    have heq : 0 * 100000000 + n % 100000000 = n := by omega
    rw [heq]

private theorem parseNatsGo_push9 {n : Nat} (hn : n < 1000000000) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (push9 n rest) 0 false acc =
      ClmV5.parseNatsGo rest n true acc := by
  unfold push9
  cases hb : Nat.ble (nat_lit 100000000) n with
  | false =>
    have hlt : n < 100000000 := by
      have : ¬ (100000000 ≤ n) := fun h => by
        have := Nat.ble_eq.mpr h
        change Nat.ble 100000000 n = false at hb
        rw [this] at hb; cases hb
      omega
    exact parseNatsGo_push8 hlt rest acc
  | true =>
    dsimp only
    rw [parseNatsGo_fix9]
    have heq : 0 * 1000000000 + n % 1000000000 = n := by omega
    rw [heq]

private theorem parseNatsGo_push10 {n : Nat} (hn : n < 10000000000) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (push10 n rest) 0 false acc =
      ClmV5.parseNatsGo rest n true acc := by
  unfold push10
  cases hb : Nat.ble (nat_lit 1000000000) n with
  | false =>
    have hlt : n < 1000000000 := by
      have : ¬ (1000000000 ≤ n) := fun h => by
        have := Nat.ble_eq.mpr h
        change Nat.ble 1000000000 n = false at hb
        rw [this] at hb; cases hb
      omega
    exact parseNatsGo_push9 hlt rest acc
  | true =>
    dsimp only
    rw [parseNatsGo_fix10]
    have heq : 0 * 10000000000 + n % 10000000000 = n := by omega
    rw [heq]

private theorem parseNatsGo_push11 {n : Nat} (hn : n < 100000000000) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (push11 n rest) 0 false acc =
      ClmV5.parseNatsGo rest n true acc := by
  unfold push11
  cases hb : Nat.ble (nat_lit 10000000000) n with
  | false =>
    have hlt : n < 10000000000 := by
      have : ¬ (10000000000 ≤ n) := fun h => by
        have := Nat.ble_eq.mpr h
        change Nat.ble 10000000000 n = false at hb
        rw [this] at hb; cases hb
      omega
    exact parseNatsGo_push10 hlt rest acc
  | true =>
    dsimp only
    rw [parseNatsGo_fix11]
    have heq : 0 * 100000000000 + n % 100000000000 = n := by omega
    rw [heq]

private theorem parseNatsGo_push12 {n : Nat} (hn : n < 1000000000000) (rest : List Char) (acc : List Nat) :
    ClmV5.parseNatsGo (push12 n rest) 0 false acc =
      ClmV5.parseNatsGo rest n true acc := by
  unfold push12
  cases hb : Nat.ble (nat_lit 100000000000) n with
  | false =>
    have hlt : n < 100000000000 := by
      have : ¬ (100000000000 ≤ n) := fun h => by
        have := Nat.ble_eq.mpr h
        change Nat.ble 100000000000 n = false at hb
        rw [this] at hb; cases hb
      omega
    exact parseNatsGo_push11 hlt rest acc
  | true =>
    dsimp only
    rw [parseNatsGo_fix12]
    have heq : 0 * 1000000000000 + n % 1000000000000 = n := by omega
    rw [heq]


theorem parseLine_fmtFlat_eq {code : Nat} {a : ClmV5.AuxSeg}
    (hp : ClmV5.parseLine (fmtFlat code) = some a) :
    let r := ClmV4.unpackSeg code
    a = ⟨r.h, r.roundedCase, r.i, r.k, r.t0, r.t1, r.p0, r.p1, r.fee, r.tilt⟩ := by
  dsimp only
  unfold ClmV5.parseLine fmtFlat at hp
  rw [String.toList_ofList] at hp
  unfold fmtFlatChars at hp
  cases hb : Nat.ble code (nat_lit 99999999999999999999999999999999999999999999999999999999999) with
  | false =>
    rw [hb] at hp
    simp [ClmV5.parseNatsGo] at hp
  | true =>
    rw [hb] at hp
    dsimp only at hp
    have hcode : code ≤ 99999999999999999999999999999999999999999999999999999999999 := Nat.ble_eq.mp hb
    have hh : Nat.div code (nat_lit 1000000000000000000000000000000000000000000000000000000000) < 100 := by
      change code / 1000000000000000000000000000000000000000000000000000000000 < 100; omega
    have hj : Nat.mod (Nat.div code (nat_lit 100000000000000000000000000000000000000000000000000000000)) (nat_lit 10) < 10 := Nat.mod_lt _ (by decide)
    have hi : Nat.mod (Nat.div code (nat_lit 10000000000000000000000000000000000000000000000000000)) (nat_lit 10000) < 10000 := Nat.mod_lt _ (by decide)
    have hk : Nat.mod (Nat.div code (nat_lit 10000000000000000000000000000000000000000000000000)) (nat_lit 1000) < 1000 := Nat.mod_lt _ (by decide)
    have ht0 : Nat.mod (Nat.div code (nat_lit 100000000000000000000000000000000000000000)) (nat_lit 100000000) < 100000000 := Nat.mod_lt _ (by decide)
    have ht1 : Nat.mod (Nat.div code (nat_lit 1000000000000000000000000000000000)) (nat_lit 100000000) < 100000000 := Nat.mod_lt _ (by decide)
    have hp0 : Nat.mod (Nat.div code (nat_lit 1000000000000000000000)) (nat_lit 1000000000000) < 1000000000000 := Nat.mod_lt _ (by decide)
    have hp1 : Nat.mod (Nat.div code (nat_lit 1000000000)) (nat_lit 1000000000000) < 1000000000000 := Nat.mod_lt _ (by decide)
    have hfee : Nat.mod (Nat.div code (nat_lit 1000)) (nat_lit 1000000) < 1000000 := Nat.mod_lt _ (by decide)
    have htilt : Nat.mod code (nat_lit 1000) < 1000 := Nat.mod_lt _ (by decide)
    rw [parseNatsGo_push2 hh, parseNatsGo_space,
        parseNatsGo_push1 hj, parseNatsGo_space,
        parseNatsGo_push4 hi, parseNatsGo_space,
        parseNatsGo_push3 hk, parseNatsGo_space,
        parseNatsGo_push8 ht0, parseNatsGo_space,
        parseNatsGo_push8 ht1, parseNatsGo_space,
        parseNatsGo_push12 hp0, parseNatsGo_space,
        parseNatsGo_push12 hp1, parseNatsGo_space,
        parseNatsGo_push6 hfee, parseNatsGo_space,
        parseNatsGo_push3 htilt] at hp
    simp only [ClmV5.parseNatsGo, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append] at hp
    have h_eq : Nat.div code (nat_lit 1000000000000000000000000000000000000000000000000000000000) = (ClmV4.unpackSeg code).h := by
      simp only [ClmV4.unpackSeg, Nat.div_div_eq_div_mul]; rfl
    have j_eq : Nat.mod (Nat.div code (nat_lit 100000000000000000000000000000000000000000000000000000000)) (nat_lit 10) = (ClmV4.unpackSeg code).j := by
      simp only [ClmV4.unpackSeg, Nat.div_div_eq_div_mul]; rfl
    have i_eq : Nat.mod (Nat.div code (nat_lit 10000000000000000000000000000000000000000000000000000)) (nat_lit 10000) = (ClmV4.unpackSeg code).i := by
      simp only [ClmV4.unpackSeg, Nat.div_div_eq_div_mul]; rfl
    have k_eq : Nat.mod (Nat.div code (nat_lit 10000000000000000000000000000000000000000000000000)) (nat_lit 1000) = (ClmV4.unpackSeg code).k := by
      simp only [ClmV4.unpackSeg, Nat.div_div_eq_div_mul]; rfl
    have t0_eq : Nat.mod (Nat.div code (nat_lit 100000000000000000000000000000000000000000)) (nat_lit 100000000) = (ClmV4.unpackSeg code).t0 := by
      simp only [ClmV4.unpackSeg, Nat.div_div_eq_div_mul]; rfl
    have t1_eq : Nat.mod (Nat.div code (nat_lit 1000000000000000000000000000000000)) (nat_lit 100000000) = (ClmV4.unpackSeg code).t1 := by
      simp only [ClmV4.unpackSeg, Nat.div_div_eq_div_mul]; rfl
    have p0_eq : Nat.mod (Nat.div code (nat_lit 1000000000000000000000)) (nat_lit 1000000000000) = (ClmV4.unpackSeg code).p0 := by
      simp only [ClmV4.unpackSeg, Nat.div_div_eq_div_mul]; rfl
    have p1_eq : Nat.mod (Nat.div code (nat_lit 1000000000)) (nat_lit 1000000000000) = (ClmV4.unpackSeg code).p1 := by
      simp only [ClmV4.unpackSeg, Nat.div_div_eq_div_mul]; rfl
    have fee_eq : Nat.mod (Nat.div code (nat_lit 1000)) (nat_lit 1000000) = (ClmV4.unpackSeg code).fee := rfl
    have tilt_eq : Nat.mod code (nat_lit 1000) = (ClmV4.unpackSeg code).tilt := rfl
    rw [h_eq, j_eq, i_eq, k_eq, t0_eq, t1_eq, p0_eq, p1_eq, fee_eq, tilt_eq] at hp
    cases hpc : ClmV5.parseCase (ClmV4.unpackSeg code).j with
    | none => rw [hpc] at hp; simp at hp
    | some rc =>
      rw [hpc] at hp
      dsimp only at hp
      split at hp
      · cases hp
        have hrc : rc = (ClmV4.unpackSeg code).roundedCase := by
          unfold ClmV5.parseCase at hpc
          unfold ClmV4.SegRow.roundedCase
          generalize (ClmV4.unpackSeg code).j = jv at hpc ⊢
          match jv, hpc with
          | 0, h => cases h; rfl
          | 1, h => cases h; rfl
          | 2, h => cases h; rfl
          | 3, h => cases h; rfl
          | _ + 4, h => cases h
        rw [hrc]
      · cases hp

end UL.Proof_prop_6_1_RaceP
