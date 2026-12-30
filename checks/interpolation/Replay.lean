import Lean.Replay
import Lean.Util.Path

open Lean

/-- Replay every declaration of Interpolation into a new kernel environment.
Only Mathlib is already present in the destination. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `Interpolation}] {}
  let base ← importModules #[{module := `Mathlib}] {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for mod in src.header.moduleNames, md in src.header.moduleData do
    if (`Interpolation).isPrefixOf mod then
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Cannot replay {ci.name}"
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {ci.name}"
        if base.contains ci.name then throw <| IO.userError s!"Already imported {ci.name}"
        cs := cs.insert ci.name ci
  for root in #[`Interpolation.Exact.generic,
      `Interpolation.Exact.special,
      `Interpolation.Division.J_subst_L,
      `Interpolation.Division.L_subst_J,
      `Interpolation.Division.division,
      `Interpolation.Division.reduce_E,
      `Interpolation.Division.L_J,
      `Interpolation.Division.J_L,
      `Interpolation.Division.isometry,
      `Interpolation.Division.first_graph,
      `Interpolation.Division.higher_graph,
      `Interpolation.Division.surjective,
      `Interpolation.Conormal.additive_scalar,
      `Interpolation.Conormal.Neighbourhood.frame,
      `Interpolation.Rigidity.rigidity,
      `Interpolation.Detection.closed_zero,
      `Interpolation.Detection.density,
      `Interpolation.Detection.projector,
      `Interpolation.Detection.connectedness,
      `Interpolation.Action.tendsto_act,
      `Interpolation.Action.act_error,
      `Interpolation.Action.act_mem,
      `Interpolation.Action.tendsto_coordinate,
      `Interpolation.Action.coordinate_act,
      `Interpolation.Action.act_mul,
      `Interpolation.Action.act_inverse,
      `Interpolation.Action.act_root,
      `Interpolation.Action.log_act,
      `Interpolation.Action.binomial_hasSum,
      `Interpolation.Action.coordinate_bound,
      `Interpolation.Action.coordinate_summable,
      `Interpolation.Action.coordinate_label,
      `Interpolation.Action.coordinate_comp,
      `Interpolation.Action.coordinate_special,
      `Interpolation.Action.coordinate_L,
      `Interpolation.Coordinate.separation,
      `Interpolation.Coordinate.expansion,
      `Interpolation.Coordinate.injective,
      `Interpolation.Retraction.identity_iff_split,
      `Interpolation.Retraction.surjective_iff_split,
      `Interpolation.Retraction.comparison_isIso,
      `Interpolation.Retraction.nilpotent_vanishing,
      `Interpolation.Retraction.exact_vanishing,
      `Interpolation.Trace.oriented_boundary,
      `Interpolation.Scalar.Diagram.comparisonEquiv,
      `Interpolation.Scalar.integral,
      `Interpolation.Scalar.primitive,
      `Interpolation.Fourier.Calculus.cyclotomicEquivalence,
      `Interpolation.Fourier.Calculus.cartier,
      `Interpolation.Labels.detect] do
    unless cs.contains root do throw <| IO.userError s!"Missing result {root}"
  let dst ← Lean.Environment.replay cs base
  for (name, _) in cs do
    unless dst.contains name do throw <| IO.userError s!"Failed to replay {name}"
  IO.println s!"Kernel replay succeeded for {cs.size} declarations."
