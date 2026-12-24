import Lean.Replay
import Lean.Util.Path

open Lean

/-- Replay every declaration of RotaPairs into a new kernel environment.
Only Mathlib is already present in the destination. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `RotaPairs}] {}
  let base ← importModules #[{module := `Mathlib}] {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for mod in src.header.moduleNames, md in src.header.moduleData do
    if (`RotaPairs).isPrefixOf mod then
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Cannot replay {ci.name}"
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {ci.name}"
        if base.contains ci.name then throw <| IO.userError s!"Already imported {ci.name}"
        cs := cs.insert ci.name ci
  for root in [`RotaPairs.two_rows,
      `RotaPairs.fixed_pair_weight,
      `RotaPairs.weight_split,
      `RotaPairs.plucker_double,
      `RotaPairs.fix_first,
      `RotaPairs.signed_pair_images,
      `RotaPairs.placement_identity,
      `RotaPairs.sequential_pairs,
      `RotaPairs.sequential_rota,
      `RotaPairs.sequential_regular,
      `RotaPairs.regular_of_pair_weights,
      `RotaPairs.determinant_identity,
      `RotaPairs.matching_identity] do
    unless cs.contains root do throw <| IO.userError s!"Missing result {root}"
  let dst ← Lean.Environment.replay cs base
  for (name, _) in cs do
    unless dst.contains name do throw <| IO.userError s!"Failed to replay {name}"
  IO.println s!"Kernel replay succeeded for {cs.size} declarations."
