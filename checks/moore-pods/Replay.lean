import Lean.Replay
import Lean.Util.Path

open Lean

/-- Replay every declaration of MoorePods into a new kernel environment.
Start with precisely the external imports of the proof modules. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `MoorePods}] {}
  let mut deps : Array Import := #[]
  for mod in src.header.moduleNames, md in src.header.moduleData do
    if (`MoorePods).isPrefixOf mod then
      for dep in md.imports do
        unless (`MoorePods).isPrefixOf dep.module || deps.any (·.module == dep.module) do
          deps := deps.push dep
  let base ← importModules deps {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for mod in src.header.moduleNames, md in src.header.moduleData do
    if (`MoorePods).isPrefixOf mod then
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Cannot replay {ci.name}"
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {ci.name}"
        if base.contains ci.name then throw <| IO.userError s!"Already imported {ci.name}"
        cs := cs.insert ci.name ci
  for root in [`MoorePods.Pod.connected,
      `MoorePods.Pod.rational_disk,
      `MoorePods.Pod.first_contact,
      `MoorePods.Pod.trim,
      `MoorePods.lift_angle,
      `MoorePods.arg_ne_zero,
      `MoorePods.slit_of_boundary,
      `MoorePods.boundary_witnesses,
      `MoorePods.Pod.side,
      `MoorePods.Pod.question,
      `MoorePods.Question.facing_cover,
      `MoorePods.Question.last_spec,
      `MoorePods.Question.first_in_sector,
      `MoorePods.Question.last_ne,
      `MoorePods.Question.countable,
      `MoorePods.chord,
      `MoorePods.Question.firstVisit,
      `MoorePods.Question.last_eq_max_firstVisit,
      `MoorePods.Question.last_sector,
      `MoorePods.Question.stays_in_sector,
      `MoorePods.Question.first_hit,
      `MoorePods.Question.must_hit,
      `MoorePods.Question.same_sector_before,
      `MoorePods.Question.inside_at_first,
      `MoorePods.Question.first_segment,
      `MoorePods.Question.return_segment,
      `MoorePods.Question.earlier_together,
      `MoorePods.Question.earlier_two,
      `MoorePods.Question.last_ne_by_segments,
      `MoorePods.countable_spanning,
      `MoorePods.countable_pods,
      `MoorePods.moore] do
    unless cs.contains root do throw <| IO.userError s!"Missing result {root}"
  let dst ← Lean.Environment.replay cs base
  for (name, _) in cs do
    unless dst.contains name do throw <| IO.userError s!"Failed to replay {name}"
  IO.println s!"Kernel replay succeeded for {cs.size} declarations."
