import Pseudo
import Lean.Util.CollectAxioms

#print axioms Pseudo.kernel_cross_factor
#print axioms Pseudo.basis_difference
#print axioms Pseudo.gamma_ratio
#print axioms Pseudo.Lambda_pos
#print axioms Pseudo.Lambda_nat
#print axioms Pseudo.Lambda_neg_nat
#print axioms Pseudo.square_interpolation
#print axioms Pseudo.polynomial_nodes
#print axioms Pseudo.newton_convergence
#print axioms Pseudo.integral_coeff_eq
#print axioms Pseudo.series_eq
#print axioms Pseudo.ulgenes_product
#print axioms Pseudo.product_eq
#print axioms Pseudo.finite_product
#print axioms Pseudo.L_eq
#print axioms Pseudo.probability_density
#print axioms Pseudo.derivatives
#print axioms Pseudo.curvature_integral
#print axioms Pseudo.curvature
#print axioms Pseudo.curvature_limit
#print axioms Pseudo.figure_three
#print axioms Pseudo.moment_criterion
#print axioms Pseudo.moment_criterion_on
#print axioms Pseudo.shifted_gamma
#print axioms Pseudo.second_interpolant
#print axioms Pseudo.second_bends_up
#print axioms Pseudo.third_interpolant
#print axioms Pseudo.third_bends_down
#print axioms Pseudo.half_integer_data

open Lean Elab Command

/- Inspect the transitive dependencies of every declaration contributed by this
library, including private helpers. Axioms outside the standard three fail. -/
run_cmd do
  let env ← getEnv
  let mut roots : NameSet := {}
  let mut modules := 0
  let mut thms := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if (`Pseudo).isPrefixOf mod then
      modules := modules + 1
      for c in md.constants do
        if let .axiomInfo _ := c then throwError "Local axiom {c.name}"
        if c.isUnsafe || c.isPartial then throwError "Unsafe or partial constant {c.name}"
        unless roots.contains c.name do
          if let .thmInfo _ := c then thms := thms + 1
          roots := roots.insert c.name
  for root in [`Pseudo.basis_difference,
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
    unless roots.contains root do throwError "Missing result {root}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {roots.toList.length} declarations ({thms} theorem declarations) in {modules} modules"
  logInfo m!"Axioms {state.axioms}"

-- Check that final statements use the infinite product and the interpolation
-- construction rather than assuming either identification.
run_cmd do
  let env ← getEnv
  let paths : List (Name × List Name) := [
    (`Pseudo.half_integer_data, [`Pseudo.frullani, `Pseudo.polynomial_nodes]),
    (`Pseudo.ulgenes_product, [`Pseudo.originalFactor, `Pseudo.reindex_factor, `Pseudo.product_eq]),
    (`Pseudo.figure_three, [`Pseudo.Lambda, `Pseudo.factor, `Pseudo.product_eq,
      `Pseudo.wave_sum, `Pseudo.coeff_eq, `Pseudo.Admissible.fourier, `Pseudo.Admissible.h_anti, `Pseudo.kernel_cross_factor]),
    (`Pseudo.curvature_integral, [`Pseudo.L_eq, `Pseudo.Shape.cos_formula, `Pseudo.derivatives]),
    (`Pseudo.probability_density, [`Pseudo.Shape.mass, `Pseudo.Shape.density_int]),
    (`Pseudo.moment_criterion_on, [`Pseudo.moment_criterion, `Pseudo.Shape.family_converges]),
    (`Pseudo.curvature, [`Pseudo.L_eq, `Pseudo.Shape.cos_formula, `Pseudo.Shape.cos_lt]),
    (`Pseudo.curvature_limit, [`Pseudo.Shape.cos_decay, `Pseudo.L_eq]),
    (`Pseudo.newton_convergence, [`Pseudo.newton_eval, `Pseudo.series_eq]),
    (`Pseudo.square_interpolation, [`Pseudo.eq_interpolant, `Pseudo.newton_data]),
    (`Pseudo.shifted_gamma, [`Pseudo.gammaData_second, `Pseudo.moment_criterion])]
  for (root, deps) in paths do
    let (_, state) := ((CollectAxioms.collect root).run env).run {}
    for dep in deps do
      unless state.visited.contains dep do
        throwError "Missing dependency from {root} to {dep}"
    logInfo m!"{root} uses {deps}"
