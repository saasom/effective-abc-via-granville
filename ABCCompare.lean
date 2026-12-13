module

import Lean
import all ABCSolution

/-! # Structural comparison

Read the challenge object as data. Compare the theorem types and the types
and bodies of both public definitions without importing the fixture.
-/

open Lean

/-- Check the fixture expression in the solution environment and compare it
with the corresponding solution expression by kernel definitional equality. -/
private meta def compareExpr (env : Environment) (n : Name) (x y : Expr) : MetaM Unit := do
  let .ok _ := Lean.Kernel.check env {} x | throwError "ill-formed challenge expression for {n}"
  unless Lean.Kernel.isDefEqGuarded env {} x y do throwError "mismatch at {n}"

run_meta do
  let env ← getEnv
  if (env.getModuleIdx? `ABCChallenge).isSome then throwError "challenge was imported"
  let path ← findOLean `ABCChallenge
  let parts ← readModuleDataParts #[path, OLeanLevel.server.adjustFileName path,
    OLeanLevel.private.adjustFileName path]
  let mut challenge : NameMap ConstantInfo := {}
  for (part, _) in parts do
    for c in part.constants do challenge := challenge.insert c.name c
  for n in #[``EffectiveABCViaGranville.rad, ``EffectiveABCViaGranville.abcCutoff,
      ``EffectiveABCViaGranville.effective_abc] do
    let some c := challenge.find? n | throwError "missing challenge declaration {n}"
    let some s := env.checked.get.find? n | throwError "missing solution declaration {n}"
    unless c.levelParams == s.levelParams do throwError "universe mismatch at {n}"
    compareExpr env n c.type s.type
    match c, s with
    | .defnInfo d, .defnInfo e =>
      compareExpr env n d.value e.value
      logInfo m!"{n} type and value Kernel.isDefEq=true"
    | .thmInfo _, .thmInfo _ =>
      logInfo m!"{n} type Kernel.isDefEq=true"
    | _, _ => throwError "unexpected declaration kind at {n}"
