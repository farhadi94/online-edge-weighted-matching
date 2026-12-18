import Lean
set_option autoImplicit false

/-! # Replaying a development at another value of `γ`

`gamma_transfer P => Q` copies the theorem `P` together with every declaration of the project that
`P` depends on and that mentions the paper's target `γ = 0.6`, replacing the constants
`UL.targetGamma`, `UL.targetGammaQ`, `UL.ClmDMain.gammaConst` by `UL.appEGamma`, `UL.appEGammaQ`,
`UL.appEGammaQ` (`γ = 0.60001`).  The copies live in the namespace `UL.AppE`.

This is only a convenience for writing proof terms: every copied declaration is added through
`addDecl`, i.e. it is re-checked by the kernel, and the statement of the result is restated by
hand where it is used.  A proof that used a numerical fact about `0.6` that fails at `0.60001`
is rejected by the kernel; such a lemma must be proved by hand and registered with
`gamma_override old => new`. -/

open Lean Elab Command Meta

namespace UL.GammaTransfer

/-- Registered replacements (constants, and translated declarations). -/
initialize gammaExt : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (a, b) => m.insert a b
    addImportedFn := fun ess =>
      ess.foldl (init := {}) fun m es => es.foldl (init := m) fun m (a, b) => m.insert a b }

/-- Is `n` a declaration of this project? -/
def isProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]!).getRoot == `UL
  | none => true

/-- Does `n` (transitively, inside the project) mention a replaced constant? -/
partial def needs (memo : IO.Ref (NameMap Bool)) (n : Name) : CoreM Bool := do
  let env ← getEnv
  if (gammaExt.getState env).contains n then return true
  if !isProject env n then return false
  if let some b := (← memo.get).find? n then return b
  memo.modify (·.insert n false)
  let some ci := env.find? n | return false
  let mut b := false
  for c in ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
    if ← needs memo c then b := true; break
  memo.modify (·.insert n b)
  return b

/-- Name of the copy. -/
def copyName (n : Name) : Name :=
  let n := (privateToUserName? n).getD n
  `UL.AppE ++ n.replacePrefix `UL .anonymous

partial def copy (memo : IO.Ref (NameMap Bool)) (n : Name) : CoreM Unit := do
  if (gammaExt.getState (← getEnv)).contains n then return
  let some ci := (← getEnv).find? n | throwError "unknown {n}"
  let cs := ci.type.getUsedConstants ++
    ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  for c in cs do
    if c != n then
      if ← needs memo c then copy memo c
  let mut nn := copyName n
  let env ← getEnv
  let mut k := 0
  while env.contains nn do
    k := k + 1
    nn := (copyName n).appendIndexAfter k
  let m := gammaExt.getState env
  let tr (e : Expr) : Expr := e.replace fun
    | .const c us => if c == n then some (.const nn us) else (m.find? c).map (.const · us)
    | _ => none
  let decl ← match ci with
    | .thmInfo v => pure <| Declaration.thmDecl { v with name := nn, type := tr v.type, value := tr v.value, all := [nn] }
    | .defnInfo v => pure <| Declaration.defnDecl { v with name := nn, type := tr v.type, value := tr v.value, all := [nn] }
    | _ => throwError "gamma_transfer: {n} is neither a theorem nor a definition"
  try addDecl decl
  catch ex => throwError "gamma_transfer: kernel rejects the copy of {n}\n{ex.toMessageData}"
  modifyEnv (gammaExt.addEntry · (n, nn))

/-- `gamma_override old => new`: use `new` as the copy of `old`. -/
elab "gamma_override " a:ident " => " b:ident : command => liftTermElabM do
  let a ← realizeGlobalConstNoOverloadWithInfo a
  let b ← realizeGlobalConstNoOverloadWithInfo b
  modifyEnv (gammaExt.addEntry · (a, b))

/-- `gamma_transfer old`: copy `old` and everything below it. -/
elab "gamma_transfer " a:ident : command => liftTermElabM do
  let a ← realizeGlobalConstNoOverloadWithInfo a
  let memo ← IO.mkRef {}
  copy memo a
  let some nn := (gammaExt.getState (← getEnv)).find? a | throwError "failed"
  logInfo m!"{nn}"

end UL.GammaTransfer
