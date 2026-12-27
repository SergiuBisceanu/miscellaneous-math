import MoorePods
import Lean.Util.CollectAxioms

#print MoorePods.Pod
#print MoorePods.Pod.carrier
#print MoorePods.Question
#print MoorePods.Question.Complete
#check MoorePods.Question.last_ne
#check MoorePods.Question.firstVisit
#check MoorePods.Question.last_eq_max_firstVisit
#check MoorePods.Question.last_ne_by_segments
#check MoorePods.countable_spanning
#check MoorePods.countable_pods
#check MoorePods.moore

#print axioms MoorePods.Pod.connected
#print axioms MoorePods.Pod.rational_disk
#print axioms MoorePods.Pod.first_contact
#print axioms MoorePods.Pod.trim
#print axioms MoorePods.lift_angle
#print axioms MoorePods.arg_ne_zero
#print axioms MoorePods.slit_of_boundary
#print axioms MoorePods.boundary_witnesses
#print axioms MoorePods.Pod.side
#print axioms MoorePods.Pod.question
#print axioms MoorePods.Question.facing_cover
#print axioms MoorePods.Question.last_spec
#print axioms MoorePods.Question.first_in_sector
#print axioms MoorePods.Question.last_ne
#print axioms MoorePods.Question.countable
#print axioms MoorePods.chord
#print axioms MoorePods.Question.firstVisit
#print axioms MoorePods.Question.last_eq_max_firstVisit
#print axioms MoorePods.Question.last_sector
#print axioms MoorePods.Question.stays_in_sector
#print axioms MoorePods.Question.first_hit
#print axioms MoorePods.Question.must_hit
#print axioms MoorePods.Question.same_sector_before
#print axioms MoorePods.Question.inside_at_first
#print axioms MoorePods.Question.first_segment
#print axioms MoorePods.Question.return_segment
#print axioms MoorePods.Question.earlier_together
#print axioms MoorePods.Question.earlier_two
#print axioms MoorePods.Question.last_ne_by_segments
#print axioms MoorePods.countable_spanning
#print axioms MoorePods.countable_pods
#print axioms MoorePods.moore

open Lean Elab Command

/- Inspect the transitive dependencies of every declaration contributed by this
library, including private helpers. Axioms outside the standard three fail. -/
run_cmd do
  let env ← getEnv
  let mut roots : NameSet := {}
  let mut modules := 0
  let mut thms := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if (`MoorePods).isPrefixOf mod then
      modules := modules + 1
      for c in md.constants do
        if let .axiomInfo _ := c then throwError "Local axiom {c.name}"
        if c.isUnsafe || c.isPartial then throwError "Unsafe or partial constant {c.name}"
        unless roots.contains c.name do
          if let .thmInfo _ := c then thms := thms + 1
          roots := roots.insert c.name
  for root in [`MoorePods.Pod.connected,
      `MoorePods.Pod.rational_disk,
      `MoorePods.Pod.first_contact,
      `MoorePods.Pod.trim,
      `MoorePods.lift_angle,
      `MoorePods.arg_ne_zero,
      `MoorePods.slit_of_boundary,
      `MoorePods.boundary_witnesses,
      `MoorePods.Pod.side,
      `MoorePods.Pod.question,
      `MoorePods.Question.facing_cover,
      `MoorePods.Question.last_spec,
      `MoorePods.Question.first_in_sector,
      `MoorePods.Question.last_ne,
      `MoorePods.Question.countable,
      `MoorePods.chord,
      `MoorePods.Question.firstVisit,
      `MoorePods.Question.last_eq_max_firstVisit,
      `MoorePods.Question.last_sector,
      `MoorePods.Question.stays_in_sector,
      `MoorePods.Question.first_hit,
      `MoorePods.Question.must_hit,
      `MoorePods.Question.same_sector_before,
      `MoorePods.Question.inside_at_first,
      `MoorePods.Question.first_segment,
      `MoorePods.Question.return_segment,
      `MoorePods.Question.earlier_together,
      `MoorePods.Question.earlier_two,
      `MoorePods.Question.last_ne_by_segments,
      `MoorePods.countable_spanning,
      `MoorePods.countable_pods,
      `MoorePods.moore] do
    unless roots.contains root do throwError "Missing result {root}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {roots.toList.length} declarations ({thms} theorem declarations) in {modules} modules"
  logInfo m!"Axioms {state.axioms}"

/- Check the proof actually used for the planar theorem. The abstract proof
remains available as a separate result. -/
run_cmd do
  let env ← getEnv
  let (_, deps) := ((CollectAxioms.collect `MoorePods.moore).run env).run {}
  for k in [`MoorePods.countable_pods,
      `MoorePods.countable_spanning,
      `MoorePods.chord,
      `MoorePods.Question.firstVisit,
      `MoorePods.Question.last_eq_max_firstVisit,
      `MoorePods.Question.last_sector,
      `MoorePods.Question.stays_in_sector,
      `MoorePods.Question.first_hit,
      `MoorePods.Question.must_hit,
      `MoorePods.Question.same_sector_before,
      `MoorePods.Question.inside_at_first,
      `MoorePods.Question.first_segment,
      `MoorePods.Question.return_segment,
      `MoorePods.Question.earlier_together,
      `MoorePods.Question.earlier_two,
      `MoorePods.Question.last_ne_by_segments,
      `Path.segment] do
    unless deps.visited.contains k do
      throwError "Expected dependency {k} missing from MoorePods.moore"
  for k in [`MoorePods.Question.facing_cover,
      `MoorePods.Question.last_ne,
      `MoorePods.Question.countable] do
    if deps.visited.contains k then
      throwError "Unexpected dependency {k} in the segment proof"
  logInfo "Verified that MoorePods.moore uses the segment proof independently of the abstract proof."
