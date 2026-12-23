import Lean.Replay
import Lean.Util.Path

open Lean

/-- Replay every declaration of GridTower into a new kernel environment.
Start with precisely the external imports of the proof modules. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `GridTower}] {}
  let mut deps : Array Import := #[]
  for mod in src.header.moduleNames, md in src.header.moduleData do
    if (`GridTower).isPrefixOf mod then
      for dep in md.imports do
        unless (`GridTower).isPrefixOf dep.module || deps.any (·.module == dep.module) do
          deps := deps.push dep
  let base ← importModules deps {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for mod in src.header.moduleNames, md in src.header.moduleData do
    if (`GridTower).isPrefixOf mod then
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Cannot replay {ci.name}"
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {ci.name}"
        if base.contains ci.name then throw <| IO.userError s!"Already imported {ci.name}"
        cs := cs.insert ci.name ci
  for root in [`GridTower.eight,
      `GridTower.Planes.finalEquiv,
      `GridTower.binary_facts,
      `GridTower.binary_order,
      `GridTower.four_steps,
      `GridTower.Square.complete_F₃,
      `GridTower.Square.aut_F₁,
      `GridTower.Square.aut_F₂,
      `GridTower.Grid.normalizer_chain,
      `GridTower.Affine.normalizerEquivOfOdd,
      `GridTower.Shears.split,
      `GridTower.Geometry.outer_classification,
      `GridTower.Geometry.stable,
      `GridTower.Simplicity.simple,
      `GridTower.Bridge.stepTwo,
      `GridTower.Units.second,
      `GridTower.Carries.firstStop_iff,
      `GridTower.Carries.sharp_budget,
      `GridTower.Carries.triangle_spectrum,
      `GridTower.Carries.small_spectrum] do
    unless cs.contains root do throw <| IO.userError s!"Missing result {root}"
  let dst ← Lean.Environment.replay cs base
  for (name, _) in cs do
    unless dst.contains name do throw <| IO.userError s!"Failed to replay {name}"
  IO.println s!"Kernel replay succeeded for {cs.size} declarations."
