import Lean.Replay
import Lean.Util.Path

open Lean

/-- Replay every declaration of MagneticTorus into a new kernel environment.
Only Mathlib is already present in the destination. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `MagneticTorus}] {}
  let base ← importModules #[{module := `Mathlib}] {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for mod in src.header.moduleNames, md in src.header.moduleData do
    if (`MagneticTorus).isPrefixOf mod then
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Cannot replay {ci.name}"
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {ci.name}"
        if base.contains ci.name then throw <| IO.userError s!"Already imported {ci.name}"
        cs := cs.insert ci.name ci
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
    unless cs.contains root do throw <| IO.userError s!"Missing result {root}"
  let dst ← Lean.Environment.replay cs base
  for (name, _) in cs do
    unless dst.contains name do throw <| IO.userError s!"Failed to replay {name}"
  IO.println s!"Kernel replay succeeded for {cs.size} declarations."
