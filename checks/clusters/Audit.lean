import Clusters
import Lean.Util.CollectAxioms

#print axioms Clusters.collision_identity
#print axioms Clusters.collision_square
#print axioms Clusters.seed_heron
#print axioms Clusters.collision_norm_rat
#print axioms Clusters.heron_collision
#print axioms Clusters.construction_sub
#print axioms Clusters.construction_rational_distances
#print axioms Clusters.star_sides
#print axioms Clusters.star_reciprocal
#print axioms Clusters.not_onLine
#print axioms Clusters.not_onCircle
#print axioms Clusters.checkLibrary_sound
#print axioms Clusters.check_sound
#print axioms Clusters.separated_sound
#print axioms Clusters.checkAll_sound
#print axioms Clusters.scored
#print axioms Clusters.primitive
#print axioms Clusters.full_list
#print axioms Clusters.bounded_list
#print axioms Clusters.triangle_selection
#print axioms Clusters.paired
#print axioms Clusters.Hull.two
#print axioms Clusters.Hull.edge_cycle
#print axioms Clusters.Hull.exists_height
#print axioms Clusters.Hull.sum_degrees
#print axioms Clusters.Hull.plane_iff_general
#print axioms Clusters.Hull.similar_degree
#print axioms Clusters.Hull.marked_eq
#print axioms Clusters.Hull.views
#print axioms Clusters.Hull.reciprocal_plane
#print axioms Clusters.Hull.nine
#print axioms Clusters.Hull.not_similar
#print axioms Clusters.Hull.outside_pole
#print axioms Clusters.Hull.finite_parameters
#print axioms Clusters.Hull.finite_cover

open Lean Elab Command

/- Inspect the transitive dependencies of every declaration contributed by this
library, including private helpers. Axioms outside the standard three fail. -/
run_cmd do
  let env ← getEnv
  let mut roots : NameSet := {}
  let mut modules := 0
  let mut thms := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if (`Clusters).isPrefixOf mod then
      modules := modules + 1
      for c in md.constants do
        if let .axiomInfo _ := c then throwError "Local axiom {c.name}"
        if c.isUnsafe || c.isPartial then throwError "Unsafe or partial constant {c.name}"
        unless roots.contains c.name do
          if let .thmInfo _ := c then thms := thms + 1
          roots := roots.insert c.name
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
    unless roots.contains root do throwError "Missing result {root}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {roots.toList.length} declarations ({thms} theorem declarations) in {modules} modules"
  logInfo m!"Axioms {state.axioms}"
