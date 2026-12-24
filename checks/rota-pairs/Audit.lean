import RotaPairs
import Lean.Util.CollectAxioms

#print axioms RotaPairs.two_rows
#print axioms RotaPairs.fixed_pair_weight
#print axioms RotaPairs.weight_split
#print axioms RotaPairs.plucker_double
#print axioms RotaPairs.fix_first
#print axioms RotaPairs.signed_pair_images
#print axioms RotaPairs.placement_identity
#print axioms RotaPairs.sequential_pairs
#print axioms RotaPairs.sequential_rota
#print axioms RotaPairs.sequential_regular
#print axioms RotaPairs.regular_of_pair_weights
#print axioms RotaPairs.determinant_identity
#print axioms RotaPairs.matching_identity

open Lean Elab Command

/- Inspect the transitive dependencies of every declaration contributed by this
library, including private helpers. Axioms outside the standard three fail. -/
run_cmd do
  let env ← getEnv
  let mut roots : NameSet := {}
  let mut modules := 0
  let mut thms := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if (`RotaPairs).isPrefixOf mod then
      modules := modules + 1
      for c in md.constants do
        if let .axiomInfo _ := c then throwError "Local axiom {c.name}"
        if c.isUnsafe || c.isPartial then throwError "Unsafe or partial constant {c.name}"
        unless roots.contains c.name do
          if let .thmInfo _ := c then thms := thms + 1
          roots := roots.insert c.name
  for root in [`RotaPairs.two_rows,
      `RotaPairs.fixed_pair_weight,
      `RotaPairs.weight_split,
      `RotaPairs.plucker_double,
      `RotaPairs.fix_first,
      `RotaPairs.signed_pair_images,
      `RotaPairs.placement_identity,
      `RotaPairs.sequential_pairs,
      `RotaPairs.sequential_rota,
      `RotaPairs.sequential_regular,
      `RotaPairs.regular_of_pair_weights,
      `RotaPairs.determinant_identity,
      `RotaPairs.matching_identity] do
    unless roots.contains root do throwError "Missing result {root}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {roots.toList.length} declarations ({thms} theorem declarations) in {modules} modules"
  logInfo m!"Axioms {state.axioms}"
