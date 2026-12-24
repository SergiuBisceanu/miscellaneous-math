import Lean.Replay
import Lean.Util.Path

open Lean

/-- Replay every declaration of Pseudo into a new kernel environment.
Only Mathlib is already present in the destination. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `Pseudo}] {}
  let base ← importModules #[{module := `Mathlib}] {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for mod in src.header.moduleNames, md in src.header.moduleData do
    if (`Pseudo).isPrefixOf mod then
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Cannot replay {ci.name}"
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {ci.name}"
        if base.contains ci.name then throw <| IO.userError s!"Already imported {ci.name}"
        cs := cs.insert ci.name ci
  for root in [`Pseudo.basis_difference,
      `Pseudo.kernel_cross_factor,
      `Pseudo.gamma_ratio,
      `Pseudo.Lambda_pos,
      `Pseudo.Lambda_nat,
      `Pseudo.Lambda_neg_nat,
      `Pseudo.square_interpolation,
      `Pseudo.polynomial_nodes,
      `Pseudo.newton_convergence,
      `Pseudo.integral_coeff_eq,
      `Pseudo.series_eq,
      `Pseudo.ulgenes_product,
      `Pseudo.product_eq,
      `Pseudo.finite_product,
      `Pseudo.L_eq,
      `Pseudo.probability_density,
      `Pseudo.derivatives,
      `Pseudo.curvature_integral,
      `Pseudo.curvature,
      `Pseudo.curvature_limit,
      `Pseudo.figure_three,
      `Pseudo.moment_criterion,
      `Pseudo.moment_criterion_on,
      `Pseudo.shifted_gamma,
      `Pseudo.second_interpolant,
      `Pseudo.second_bends_up,
      `Pseudo.third_interpolant,
      `Pseudo.third_bends_down,
      `Pseudo.half_integer_data] do
    unless cs.contains root do throw <| IO.userError s!"Missing result {root}"
  let dst ← Lean.Environment.replay cs base
  for (name, _) in cs do
    unless dst.contains name do throw <| IO.userError s!"Failed to replay {name}"
  IO.println s!"Kernel replay succeeded for {cs.size} declarations."
