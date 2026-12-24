import Puthoff
import Lean.Util.CollectAxioms

#print axioms Puthoff.logarithmic_equation
#print axioms Puthoff.reciprocal_equation
#print axioms Puthoff.source_conservation
#print axioms Puthoff.source_limit
#print axioms Puthoff.angle_conservation
#print axioms Puthoff.material_conservation
#print axioms Puthoff.currents_in_polar_form
#print axioms Puthoff.polar_field_equations
#print axioms Puthoff.normal_derivatives
#print axioms Puthoff.capacity_comparison
#print axioms Puthoff.Envelope.normalized
#print axioms Puthoff.Envelope.sphere_iff
#print axioms Puthoff.Envelope.interior_minimum
#print axioms Puthoff.Envelope.transition
#print axioms Puthoff.Envelope.sharp_alternative
#print axioms Puthoff.Envelope.match_ratio
#print axioms Puthoff.Envelope.sharp_limit
#print axioms Puthoff.Terminals.positive_iff
#print axioms Puthoff.Terminals.voltage_bound
#print axioms Puthoff.Terminals.pairing_iff
#print axioms Puthoff.Terminals.voltage_of_dirichlet_uniqueness
#print axioms Puthoff.Terminals.unique_preimage
#print axioms Puthoff.Terminals.flux
#print axioms Puthoff.Terminals.secant_response
#print axioms Puthoff.Terminals.kernel_substitution
#print axioms Puthoff.Kepler.oneSMomentum_fourth
#print axioms Puthoff.Kepler.Balances.averaged
#print axioms Puthoff.Kepler.Balances.gap
#print axioms Puthoff.Kepler.Stationary.mean_derivative
#print axioms Puthoff.Kepler.KeplerMotion.balances
#print axioms Puthoff.Kepler.KeplerMotion.incompatible
#print axioms Puthoff.Kepler.DrivenMotion.gap
#print axioms Puthoff.Kepler.DrivenMotion.required_forcing

#print axioms Puthoff.Hinge.mass
#print axioms Puthoff.Hinge.bound
#print axioms Puthoff.Hinge.inner
#print axioms Puthoff.Hinge.outer
#print axioms Puthoff.Hinge.resolvent
#print axioms Puthoff.Sweep.Data.speed_bounds
#print axioms Puthoff.Sweep.Data.nested
#print axioms Puthoff.Sweep.Data.normalized
#print axioms Puthoff.Sweep.Data.recovery
#print axioms Puthoff.Stieltjes.unique
#print axioms Puthoff.Sweep.Data.reconstruct
#print axioms Puthoff.Sweep.Data.admissible
#print axioms Puthoff.Sweep.Data.attain_integral
#print axioms Puthoff.Compare.clock
#print axioms Puthoff.Compare.dominates
#print axioms Puthoff.Compare.optimal
#print axioms Puthoff.Compare.maximum
#print axioms Puthoff.Compare.premium_eq
#print axioms Puthoff.Compare.rigidity

#print axioms Puthoff.Incidence.involution
#print axioms Puthoff.Incidence.eigenlines
#print axioms Puthoff.Incidence.admissible
#print axioms Puthoff.Incidence.contraction
#print axioms Puthoff.Incidence.section_plane
#print axioms Puthoff.Envelope.diameter_gap

open Lean Elab Command

/- Inspect the transitive dependencies of every declaration contributed by this
library, including private helpers. Axioms outside the standard three fail. -/
run_cmd do
  let env ← getEnv
  let mut roots : NameSet := {}
  let mut modules := 0
  let mut thms := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if (`Puthoff).isPrefixOf mod then
      modules := modules + 1
      for c in md.constants do
        if let .axiomInfo _ := c then throwError "Local axiom {c.name}"
        if c.isUnsafe || c.isPartial then throwError "Unsafe or partial constant {c.name}"
        unless roots.contains c.name do
          if let .thmInfo _ := c then thms := thms + 1
          roots := roots.insert c.name
  for root in [`Puthoff.Hinge.mass,
      `Puthoff.Hinge.bound,
      `Puthoff.Hinge.inner,
      `Puthoff.Hinge.outer,
      `Puthoff.Hinge.resolvent,
      `Puthoff.Sweep.Data.speed_bounds,
      `Puthoff.Sweep.Data.nested,
      `Puthoff.Sweep.Data.normalized,
      `Puthoff.Sweep.Data.recovery,
      `Puthoff.Stieltjes.unique,
      `Puthoff.Sweep.Data.reconstruct,
      `Puthoff.Sweep.Data.admissible,
      `Puthoff.Sweep.Data.attain_integral,
      `Puthoff.Compare.clock,
      `Puthoff.Compare.dominates,
      `Puthoff.Compare.optimal,
      `Puthoff.Compare.maximum,
      `Puthoff.Compare.premium_eq,
      `Puthoff.Compare.rigidity,
      `Puthoff.Incidence.involution,
      `Puthoff.Incidence.eigenlines,
      `Puthoff.Incidence.admissible,
      `Puthoff.Incidence.contraction,
      `Puthoff.Incidence.section_plane,
      `Puthoff.Envelope.diameter_gap,
      `Puthoff.logarithmic_equation,
      `Puthoff.reciprocal_equation,
      `Puthoff.source_conservation,
      `Puthoff.source_limit,
      `Puthoff.angle_conservation,
      `Puthoff.material_conservation,
      `Puthoff.currents_in_polar_form,
      `Puthoff.polar_field_equations,
      `Puthoff.normal_derivatives,
      `Puthoff.capacity_comparison,
      `Puthoff.Envelope.normalized,
      `Puthoff.Envelope.sphere_iff,
      `Puthoff.Envelope.interior_minimum,
      `Puthoff.Envelope.transition,
      `Puthoff.Envelope.sharp_alternative,
      `Puthoff.Envelope.match_ratio,
      `Puthoff.Envelope.sharp_limit,
      `Puthoff.Terminals.positive_iff,
      `Puthoff.Terminals.voltage_bound,
      `Puthoff.Terminals.pairing_iff,
      `Puthoff.Terminals.voltage_of_dirichlet_uniqueness,
      `Puthoff.Terminals.unique_preimage,
      `Puthoff.Terminals.flux,
      `Puthoff.Terminals.secant_response,
      `Puthoff.Terminals.kernel_substitution,
      `Puthoff.Kepler.oneSMomentum_fourth,
      `Puthoff.Kepler.Balances.averaged,
      `Puthoff.Kepler.Balances.gap,
      `Puthoff.Kepler.Stationary.mean_derivative,
      `Puthoff.Kepler.KeplerMotion.balances,
      `Puthoff.Kepler.KeplerMotion.incompatible,
      `Puthoff.Kepler.DrivenMotion.gap,
      `Puthoff.Kepler.DrivenMotion.required_forcing] do
    unless roots.contains root do throwError "Missing result {root}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {roots.toList.length} declarations ({thms} theorem declarations) in {modules} modules"
  logInfo m!"Axioms {state.axioms}"
