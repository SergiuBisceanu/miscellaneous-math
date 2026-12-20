import MatrixConvolution
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Trace the proof terms from the main statements back to the constructions. -/
run_cmd do
  let env ← getEnv
  let paths : List (Name × List Name) := [
    (`MatrixConvolution.Plane.Matrices.matrix_sandwich,
      [`MatrixConvolution.Plane.Matrices.sandwich,
      `MatrixConvolution.Plane.Matrices.matrix_formula,
      `MatrixConvolution.Plane.Matrices.stack,
      `MatrixConvolution.Plane.Matrices.expand,
      `MatrixConvolution.Plane.full_composite]),
    (`MatrixConvolution.Plane.FrameTest.theorem_B,
      [`MatrixConvolution.Plane.FrameTest.frame_value,
       `MatrixConvolution.Plane.FrameTest.read_output,
       `MatrixConvolution.Plane.FrameTest.surround_frame,
       `MatrixConvolution.Plane.Strips.top_unit,
       `MatrixConvolution.Plane.Strips.bottom_unit,
       `MatrixConvolution.Plane.Frames.theorem_B]),
    (`MatrixConvolution.Plane.FrameTest.attainable,
      [`MatrixConvolution.Plane.Exterior.linear_test,
       `MatrixConvolution.Plane.Exterior.iteration,
       `MatrixConvolution.Plane.cut_formula,
       `MatrixConvolution.Plane.FrameTest.read_output]),
    (`MatrixConvolution.Plane.Frames.theorem_B,
      [`MatrixConvolution.Plane.Frames.onto,
       `MatrixConvolution.Plane.Frames.change_of_coordinates]),
    (`MatrixConvolution.Plane.Frames.change_of_coordinates,
      [`MatrixConvolution.Plane.Frames.recover,
      `MatrixConvolution.Plane.Frames.onto,
      `MatrixConvolution.Plane.Frames.weight_point,
      `MatrixConvolution.Plane.frame_iff]),
    (`MatrixConvolution.Plane.cut_formula,
      [`MatrixConvolution.Plane.read_stack,
      `MatrixConvolution.Plane.bijection,
      `MatrixConvolution.join]),
    (`MatrixConvolution.Plane.Matrices.block_product,
      [`MatrixConvolution.Plane.cut_formula,
      `MatrixConvolution.Plane.Matrices.basisBlock_mul]),
    (`MatrixConvolution.Plane.Matrices.horizontal_product,
      [`MatrixConvolution.Plane.Matrices.block_product]),
    (`MatrixConvolution.Plane.Matrices.horizontal_entry,
      [`MatrixConvolution.Plane.transposed])]
  for (root, deps) in paths do
    let (_, state) := ((CollectAxioms.collect root).run env).run {}
    for dep in deps do
      unless state.visited.contains dep do
        throwError "No dependency from {root} to {dep}"
    logInfo m!"{root} uses {deps}"
