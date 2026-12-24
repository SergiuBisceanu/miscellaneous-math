import Lean.Replay
import Lean.Util.Path

open Lean

/-- Replay every declaration of Puthoff into a new kernel environment.
Start with precisely the external imports of the proof modules. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `Puthoff}] {}
  let mut deps : Array Import := #[]
  for mod in src.header.moduleNames, md in src.header.moduleData do
    if (`Puthoff).isPrefixOf mod then
      for dep in md.imports do
        unless (`Puthoff).isPrefixOf dep.module || deps.any (·.module == dep.module) do
          deps := deps.push dep
  let base ← importModules deps {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for mod in src.header.moduleNames, md in src.header.moduleData do
    if (`Puthoff).isPrefixOf mod then
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Cannot replay {ci.name}"
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {ci.name}"
        if base.contains ci.name then throw <| IO.userError s!"Already imported {ci.name}"
        cs := cs.insert ci.name ci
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
    unless cs.contains root do throw <| IO.userError s!"Missing result {root}"
  let dst ← Lean.Environment.replay cs base
  for (name, _) in cs do
    unless dst.contains name do throw <| IO.userError s!"Failed to replay {name}"
  IO.println s!"Kernel replay succeeded for {cs.size} declarations."
