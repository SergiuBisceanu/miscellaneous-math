import Lean.Replay
import Lean.Util.Path

open Lean

/-- Replay every declaration of Clusters into a new kernel environment.
Only Mathlib is already present in the destination. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `Clusters}] {}
  let base ← importModules #[{module := `Mathlib}] {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for mod in src.header.moduleNames, md in src.header.moduleData do
    if (`Clusters).isPrefixOf mod then
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Cannot replay {ci.name}"
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {ci.name}"
        if base.contains ci.name then throw <| IO.userError s!"Already imported {ci.name}"
        cs := cs.insert ci.name ci
  for root in [`Clusters.collision_identity,
      `Clusters.collision_square,
      `Clusters.seed_heron,
      `Clusters.collision_norm_rat,
      `Clusters.heron_collision,
      `Clusters.construction_sub,
      `Clusters.construction_rational_distances,
      `Clusters.star_sides,
      `Clusters.star_reciprocal,
      `Clusters.not_onLine,
      `Clusters.not_onCircle,
      `Clusters.checkLibrary_sound,
      `Clusters.check_sound,
      `Clusters.separated_sound,
      `Clusters.checkAll_sound,
      `Clusters.scored,
      `Clusters.primitive,
      `Clusters.full_list,
      `Clusters.bounded_list,
      `Clusters.triangle_selection,
      `Clusters.paired,
      `Clusters.Hull.two,
      `Clusters.Hull.edge_cycle,
      `Clusters.Hull.exists_height,
      `Clusters.Hull.sum_degrees,
      `Clusters.Hull.plane_iff_general,
      `Clusters.Hull.similar_degree,
      `Clusters.Hull.marked_eq,
      `Clusters.Hull.views,
      `Clusters.Hull.reciprocal_plane,
      `Clusters.Hull.nine,
      `Clusters.Hull.not_similar,
      `Clusters.Hull.outside_pole,
      `Clusters.Hull.finite_parameters,
      `Clusters.Hull.finite_cover] do
    unless cs.contains root do throw <| IO.userError s!"Missing result {root}"
  let dst ← Lean.Environment.replay cs base
  for (name, _) in cs do
    unless dst.contains name do throw <| IO.userError s!"Failed to replay {name}"
  IO.println s!"Kernel replay succeeded for {cs.size} declarations."
