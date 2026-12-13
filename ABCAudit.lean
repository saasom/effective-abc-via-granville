module

import Lean
import all ABCSolution

/-! # Proof audit

Recheck each theorem introduced by ABCSolution and enforce the axiom budget
on every declaration in that module, including private helpers.
-/

open Lean

run_meta do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for mod in #[`ABCChallenge, `Challenge, `Solution] do
    if (env.getModuleIdx? mod).isSome then throwError "unexpected import {mod}"
  let some idx := env.getModuleIdx? `ABCSolution | throwError "missing solution"
  let decls := env.header.moduleData[idx.toNat]!.constants
  let mut proofs : Nat := 0
  for c in decls do
    for ax in ← Lean.collectAxioms c.name do
      unless allowed.contains ax do throwError "{c.name} depends on {ax}"
    if let .thmInfo t := c then
      let .ok ty := Lean.Kernel.check env {} t.value | throwError "kernel rejected {t.name}"
      unless Lean.Kernel.isDefEqGuarded env {} ty t.type do throwError "type mismatch {t.name}"
      proofs := proofs + 1
  let root := ``EffectiveABCViaGranville.effective_abc
  let axioms ← Lean.collectAxioms root
  unless axioms == allowed do throwError "unexpected axioms {axioms}"
  logInfo m!"ABCSolution checked {decls.size} declarations and {proofs} proofs. {root} axioms={axioms}"
