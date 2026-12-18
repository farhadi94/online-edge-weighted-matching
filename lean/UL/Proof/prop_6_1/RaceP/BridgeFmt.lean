set_option autoImplicit false

namespace UL.Proof_prop_6_1_RaceP

def fix1 (n : Nat) (acc : List Char) : List Char := Char.ofNat (Nat.add (nat_lit 48) (Nat.mod n (nat_lit 10))) :: acc
def fix2 (n : Nat) (acc : List Char) : List Char := Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod n (nat_lit 10))) :: acc
def fix3 (n : Nat) (acc : List Char) : List Char := Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod n (nat_lit 10))) :: acc
def fix4 (n : Nat) (acc : List Char) : List Char := Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod n (nat_lit 10))) :: acc
def fix5 (n : Nat) (acc : List Char) : List Char := Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod n (nat_lit 10))) :: acc
def fix6 (n : Nat) (acc : List Char) : List Char := Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod n (nat_lit 10))) :: acc
def fix7 (n : Nat) (acc : List Char) : List Char := Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod n (nat_lit 10))) :: acc
def fix8 (n : Nat) (acc : List Char) : List Char := Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod n (nat_lit 10))) :: acc
def fix9 (n : Nat) (acc : List Char) : List Char := Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod n (nat_lit 10))) :: acc
def fix10 (n : Nat) (acc : List Char) : List Char := Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod n (nat_lit 10))) :: acc
def fix11 (n : Nat) (acc : List Char) : List Char := Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10000000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod n (nat_lit 10))) :: acc
def fix12 (n : Nat) (acc : List Char) : List Char := Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100000000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10000000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 1000)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 100)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod (Nat.div n (nat_lit 10)) (nat_lit 10))) :: Char.ofNat (Nat.add (nat_lit 48) (Nat.mod n (nat_lit 10))) :: acc

noncomputable def push1 (n : Nat) (acc : List Char) : List Char := fix1 n acc
noncomputable def push2 (n : Nat) (acc : List Char) : List Char := Bool.rec (push1 n acc) (fix2 n acc) (Nat.ble (nat_lit 10) n)
noncomputable def push3 (n : Nat) (acc : List Char) : List Char := Bool.rec (push2 n acc) (fix3 n acc) (Nat.ble (nat_lit 100) n)
noncomputable def push4 (n : Nat) (acc : List Char) : List Char := Bool.rec (push3 n acc) (fix4 n acc) (Nat.ble (nat_lit 1000) n)
noncomputable def push5 (n : Nat) (acc : List Char) : List Char := Bool.rec (push4 n acc) (fix5 n acc) (Nat.ble (nat_lit 10000) n)
noncomputable def push6 (n : Nat) (acc : List Char) : List Char := Bool.rec (push5 n acc) (fix6 n acc) (Nat.ble (nat_lit 100000) n)
noncomputable def push7 (n : Nat) (acc : List Char) : List Char := Bool.rec (push6 n acc) (fix7 n acc) (Nat.ble (nat_lit 1000000) n)
noncomputable def push8 (n : Nat) (acc : List Char) : List Char := Bool.rec (push7 n acc) (fix8 n acc) (Nat.ble (nat_lit 10000000) n)
noncomputable def push9 (n : Nat) (acc : List Char) : List Char := Bool.rec (push8 n acc) (fix9 n acc) (Nat.ble (nat_lit 100000000) n)
noncomputable def push10 (n : Nat) (acc : List Char) : List Char := Bool.rec (push9 n acc) (fix10 n acc) (Nat.ble (nat_lit 1000000000) n)
noncomputable def push11 (n : Nat) (acc : List Char) : List Char := Bool.rec (push10 n acc) (fix11 n acc) (Nat.ble (nat_lit 10000000000) n)
noncomputable def push12 (n : Nat) (acc : List Char) : List Char := Bool.rec (push11 n acc) (fix12 n acc) (Nat.ble (nat_lit 100000000000) n)

noncomputable def fmtFlatChars (code : Nat) : List Char :=
  Bool.rec []
    (push2 (Nat.div code (nat_lit 1000000000000000000000000000000000000000000000000000000000)) (Char.ofNat (nat_lit 32) ::
     push1 (Nat.mod (Nat.div code (nat_lit 100000000000000000000000000000000000000000000000000000000)) (nat_lit 10)) (Char.ofNat (nat_lit 32) ::
     push4 (Nat.mod (Nat.div code (nat_lit 10000000000000000000000000000000000000000000000000000)) (nat_lit 10000)) (Char.ofNat (nat_lit 32) ::
     push3 (Nat.mod (Nat.div code (nat_lit 10000000000000000000000000000000000000000000000000)) (nat_lit 1000)) (Char.ofNat (nat_lit 32) ::
     push8 (Nat.mod (Nat.div code (nat_lit 100000000000000000000000000000000000000000)) (nat_lit 100000000)) (Char.ofNat (nat_lit 32) ::
     push8 (Nat.mod (Nat.div code (nat_lit 1000000000000000000000000000000000)) (nat_lit 100000000)) (Char.ofNat (nat_lit 32) ::
     push12 (Nat.mod (Nat.div code (nat_lit 1000000000000000000000)) (nat_lit 1000000000000)) (Char.ofNat (nat_lit 32) ::
     push12 (Nat.mod (Nat.div code (nat_lit 1000000000)) (nat_lit 1000000000000)) (Char.ofNat (nat_lit 32) ::
     push6 (Nat.mod (Nat.div code (nat_lit 1000)) (nat_lit 1000000)) (Char.ofNat (nat_lit 32) ::
     push3 (Nat.mod code (nat_lit 1000)) []))))))))))
    (Nat.ble code (nat_lit 99999999999999999999999999999999999999999999999999999999999))

noncomputable def fmtFlat (code : Nat) : String :=
  String.ofList (fmtFlatChars code)

noncomputable def fmtList (cs : List Nat) : List String :=
  List.rec [] (fun c _ ih => fmtFlat c :: ih) cs

theorem fmtList_eq_map (cs : List Nat) : fmtList cs = cs.map fmtFlat := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (List.cons (fmtFlat c)) ih

theorem fmtList_append (a b : List Nat) : fmtList (a ++ b) = fmtList a ++ fmtList b := by
  rw [fmtList_eq_map, fmtList_eq_map, fmtList_eq_map, List.map_append]

theorem fmtList_nil : fmtList [] = [] := rfl

theorem list_split_100_200 {α : Type} (c : List α) :
    c = c.take 100 ++ ((c.drop 100).take 100 ++ c.drop 200) := by
  have h1 : c.drop 100 = (c.drop 100).take 100 ++ (c.drop 100).drop 100 :=
    (List.take_append_drop 100 (c.drop 100)).symm
  rw [List.drop_drop] at h1
  exact (List.take_append_drop 100 c).symm.trans (congrArg (c.take 100 ++ ·) h1)

theorem list_split_50_150 {α : Type} (c : List α) :
    c = c.take 50 ++ ((c.drop 50).take 100 ++ c.drop 150) := by
  have h1 : c.drop 50 = (c.drop 50).take 100 ++ (c.drop 50).drop 100 :=
    (List.take_append_drop 100 (c.drop 50)).symm
  rw [List.drop_drop] at h1
  exact (List.take_append_drop 50 c).symm.trans (congrArg (c.take 50 ++ ·) h1)

theorem fmtList_pair {c0 c1 : List Nat} {l0 l1 l2 l3 l4 : List String}
    (h0 : fmtList (c0.take 100) = l0)
    (h1 : fmtList ((c0.drop 100).take 100) = l1)
    (h2 : fmtList (c0.drop 200 ++ c1.take 50) = l2)
    (h3 : fmtList ((c1.drop 50).take 100) = l3)
    (h4 : fmtList (c1.drop 150) = l4) :
    fmtList c0 ++ fmtList c1 = l0 ++ (l1 ++ (l2 ++ (l3 ++ l4))) := by
  have hc0 : fmtList c0 = fmtList (c0.take 100) ++ (fmtList ((c0.drop 100).take 100) ++ fmtList (c0.drop 200)) := by
    conv => lhs; rw [list_split_100_200 c0]
    rw [fmtList_append, fmtList_append]
  have hc1 : fmtList c1 = fmtList (c1.take 50) ++ (fmtList ((c1.drop 50).take 100) ++ fmtList (c1.drop 150)) := by
    conv => lhs; rw [list_split_50_150 c1]
    rw [fmtList_append, fmtList_append]
  rw [fmtList_append] at h2
  rw [hc0, hc1, h0, h1, h3, h4]
  simp only [List.append_assoc]
  rw [← List.append_assoc (fmtList (c0.drop 200)) (fmtList (c1.take 50)), h2]

/-- Step helper to chain `fmtList_pair` across `List.flatten` without unfolding any chunk. -/
theorem fmtList_flatten_step2 {c0 c1 : List Nat} {cs : List (List Nat)}
    {l0 l1 l2 l3 l4 : List String} {ls : List (List String)}
    (hp : fmtList c0 ++ fmtList c1 = l0 ++ (l1 ++ (l2 ++ (l3 ++ l4))))
    (hrest : fmtList cs.flatten = ls.flatten) :
    fmtList (c0 :: c1 :: cs).flatten = (l0 :: l1 :: l2 :: l3 :: l4 :: ls).flatten := by
  simp only [List.flatten_cons, fmtList_append, hrest]
  rw [← List.append_assoc (fmtList c0) (fmtList c1), hp]
  simp only [List.append_assoc]

theorem fmtList_flatten_step1 {c0 : List Nat} {l0 : List String}
    (hp : fmtList c0 = l0) :
    fmtList [c0].flatten = [l0].flatten := by
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, hp]

theorem fmtList_flatten_nil : fmtList ([] : List (List Nat)).flatten = ([] : List (List String)).flatten := rfl

end UL.Proof_prop_6_1_RaceP
