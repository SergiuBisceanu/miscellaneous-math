import MagneticTorus
import Lean.Util.CollectAxioms

#print axioms MagneticTorus.ray_zero
#print axioms MagneticTorus.one_component
#print axioms MagneticTorus.height_rigidity
#print axioms MagneticTorus.gradient_flow_zero
#print axioms MagneticTorus.zero_limit_of_exact
#print axioms MagneticTorus.independent_periods
#print axioms MagneticTorus.period_rank
#print axioms MagneticTorus.two_field_rigidity
#print axioms MagneticTorus.shared_orbits
#print axioms MagneticTorus.restrict_flow
#print axioms MagneticTorus.exterior_subset
#print axioms MagneticTorus.two_field_uniqueness
#print axioms MagneticTorus.uniqueness_of_component
#print axioms MagneticTorus.repeat_integral
#print axioms MagneticTorus.hole_flux
#print axioms MagneticTorus.radial_volume
#print axioms MagneticTorus.volume_invariant
#print axioms MagneticTorus.radius_iff
#print axioms MagneticTorus.AreaData.density_integrable
#print axioms MagneticTorus.AreaData.area_asymptotic
#print axioms MagneticTorus.AreaData.area_increment_limit
#print axioms MagneticTorus.AreaData.area_strictMono
#print axioms MagneticTorus.AreaData.area_unbounded
#print axioms MagneticTorus.AreaData.area_increment_strictMono
#print axioms MagneticTorus.AreaData.area_increment_lt
#print axioms MagneticTorus.meridian_sweep
#print axioms MagneticTorus.sweep_coefficient
#print axioms MagneticTorus.weight_zero
#print axioms MagneticTorus.selection
#print axioms MagneticTorus.table_zeros
#print axioms MagneticTorus.gap_change
#print axioms MagneticTorus.robust_iff

open Lean Elab Command

/- Inspect the transitive dependencies of every declaration contributed by this
library, including private helpers. Axioms outside the standard three fail. -/
run_cmd do
  let env ← getEnv
  let mut roots : NameSet := {}
  let mut modules := 0
  let mut thms := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if (`MagneticTorus).isPrefixOf mod then
      modules := modules + 1
      for c in md.constants do
        if let .axiomInfo _ := c then throwError "Local axiom {c.name}"
        if c.isUnsafe || c.isPartial then throwError "Unsafe or partial constant {c.name}"
        unless roots.contains c.name do
          if let .thmInfo _ := c then thms := thms + 1
          roots := roots.insert c.name
  for root in [`MagneticTorus.ray_zero,
      `MagneticTorus.one_component,
      `MagneticTorus.height_rigidity,
      `MagneticTorus.gradient_flow_zero,
      `MagneticTorus.zero_limit_of_exact,
      `MagneticTorus.independent_periods,
      `MagneticTorus.period_rank,
      `MagneticTorus.two_field_rigidity,
      `MagneticTorus.shared_orbits,
      `MagneticTorus.restrict_flow,
      `MagneticTorus.exterior_subset,
      `MagneticTorus.two_field_uniqueness,
      `MagneticTorus.uniqueness_of_component,
      `MagneticTorus.repeat_integral,
      `MagneticTorus.hole_flux,
      `MagneticTorus.radial_volume,
      `MagneticTorus.volume_invariant,
      `MagneticTorus.radius_iff,
      `MagneticTorus.AreaData.density_integrable,
      `MagneticTorus.AreaData.area_asymptotic,
      `MagneticTorus.AreaData.area_increment_limit,
      `MagneticTorus.AreaData.area_strictMono,
      `MagneticTorus.AreaData.area_unbounded,
      `MagneticTorus.AreaData.area_increment_strictMono,
      `MagneticTorus.AreaData.area_increment_lt,
      `MagneticTorus.meridian_sweep,
      `MagneticTorus.sweep_coefficient,
      `MagneticTorus.weight_zero,
      `MagneticTorus.selection,
      `MagneticTorus.table_zeros,
      `MagneticTorus.gap_change,
      `MagneticTorus.robust_iff] do
    unless roots.contains root do throwError "Missing result {root}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {roots.toList.length} declarations ({thms} theorem declarations) in {modules} modules"
  logInfo m!"Axioms {state.axioms}"
