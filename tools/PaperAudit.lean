import TwoAxisHelicoidPaper
import Lean.Util.CollectAxioms

/-! Axiom audit of every `TwoAxisHelicoid` declaration imported by the `TwoAxisHelicoidPaper`
entry point (the statements of the final paper and their full dependency closure). -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  -- Visit each module's declarations together, as in `tools/Audit.lean`.
  let other := env.header.modules.size
  let mut groups : Array (Array Name) := Array.replicate (other+1) #[]
  let mut expected := 0
  for (name, _) in env.constants do
    if (`TwoAxisHelicoid).isPrefixOf name then
      let group := (env.getModuleIdxFor? name).map (·.toNat) |>.getD other
      groups := groups.modify group (·.push name)
      expected := expected+1
  let mut checked : Nat := 0
  for group in groups do
    for name in group do
      checked := checked + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "Unapproved axiom {ax} in {name}"
  unless checked == expected do
    throwError "Kernel environment contains {expected} TwoAxisHelicoid declarations, but {checked} were audited"
  if checked == 0 then
    throwError "No TwoAxisHelicoid declarations audited"
  logInfo m!"Axiom audit passed for {checked} TwoAxisHelicoid declarations. Allowed: propext, Classical.choice, Quot.sound."
