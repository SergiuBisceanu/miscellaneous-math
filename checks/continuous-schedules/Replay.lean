import Lean.Replay
import Lean.Util.Path

open Lean

/-- Load the project only to obtain its declarations. Send all of them to
a second kernel environment containing mathlib and no Schedules imports. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `Schedules}] {}
  let base ← importModules #[{module := `Mathlib}] {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for mod in src.header.moduleNames, md in src.header.moduleData do
    if (`Schedules).isPrefixOf mod then
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then
          throw <| IO.userError s!"Cannot replay {ci.name}"
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"Local axiom {ci.name}"
        if base.contains ci.name then
          throw <| IO.userError s!"Already imported {ci.name}"
        cs := cs.insert ci.name ci
  unless cs.contains `Schedules.theorem_A && cs.contains `Schedules.theorem_B &&
      cs.contains `Schedules.Simplex.quotient && cs.contains `Schedules.Simplex.lifts_A &&
      cs.contains `Schedules.Simplex.lifts_B && cs.contains `Schedules.Choice.piece_iff &&
      cs.contains `Schedules.Converse.necessary_cutoff do
    throw <| IO.userError "Incomplete set of declarations"
  let dst ← Lean.Environment.replay cs base
  for (name, _) in cs do
    unless dst.contains name do
      throw <| IO.userError s!"Not replayed {name}"
  IO.println s!"Kernel replay succeeded for {cs.size} distinct declarations."
