import Lean.Replay
import Lean.Util.Path

open Lean

/-- Load the project only to obtain its declarations. Send all of them to
a second kernel environment containing mathlib and no MatrixConvolution imports. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `MatrixConvolution}] {}
  let base ← importModules #[{module := `Mathlib}] {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for mod in src.header.moduleNames, md in src.header.moduleData do
    if (`MatrixConvolution).isPrefixOf mod then
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then
          throw <| IO.userError s!"Cannot replay {ci.name}"
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"Local axiom {ci.name}"
        if base.contains ci.name then
          throw <| IO.userError s!"Already imported {ci.name}"
        cs := cs.insert ci.name ci
  unless cs.contains `MatrixConvolution.Plane.Matrices.matrix_sandwich &&
      cs.contains `MatrixConvolution.Plane.Matrices.block_product &&
      cs.contains `MatrixConvolution.Plane.Matrices.horizontal_product &&
      cs.contains `MatrixConvolution.Plane.Matrices.horizontal_entry &&
      cs.contains `MatrixConvolution.Plane.Frames.lower_bound &&
      cs.contains `MatrixConvolution.Plane.Frames.change_of_coordinates &&
      cs.contains `MatrixConvolution.Plane.Frames.theorem_B &&
      cs.contains `MatrixConvolution.Plane.Exterior.linear_test &&
      cs.contains `MatrixConvolution.Plane.FrameTest.frame_value &&
      cs.contains `MatrixConvolution.Plane.FrameTest.attainable &&
      cs.contains `MatrixConvolution.Plane.FrameTest.theorem_B &&
      cs.contains `MatrixConvolution.two_units &&
      cs.contains `MatrixConvolution.Compression.total_nonneg do
    throw <| IO.userError "Incomplete set of declarations"
  let dst ← Lean.Environment.replay cs base
  for (name, _) in cs do
    unless dst.contains name do
      throw <| IO.userError s!"Not replayed {name}"
  IO.println s!"Kernel replay succeeded for {cs.size} distinct declarations."
