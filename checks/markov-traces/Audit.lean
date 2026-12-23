import MarkovTraces
import Lean.Util.CollectAxioms

#print axioms MarkovTraces.family_regular
#print axioms MarkovTraces.family_overlap
#print axioms MarkovTraces.returns_iff
#print axioms MarkovTraces.completion_iff
#print axioms MarkovTraces.existence_iff
#print axioms MarkovTraces.unique_at_threshold
#print axioms MarkovTraces.uniqueness_iff
#print axioms MarkovTraces.positive_square
#print axioms MarkovTraces.separated_not_unique
#print axioms MarkovTraces.FirstReturn.trace_trace
#print axioms MarkovTraces.FirstReturn.Kernel.compress
#print axioms MarkovTraces.FirstReturn.Kernel.Completion.stochastic
#print axioms MarkovTraces.FirstReturn.Kernel.join_in_class_iff_unique_completion
#print axioms MarkovTraces.Single.exists_singleton_completion
#print axioms MarkovTraces.Blocks.HasTraces.stationary_restrict
#print axioms MarkovTraces.Blocks.HasTraces.stationary_iff
#print axioms MarkovTraces.Blocks.HasTraces.stationary_glue
#print axioms MarkovTraces.Blocks.overlap_mass
#print axioms MarkovTraces.Three.stochastic
#print axioms MarkovTraces.Three.positive
#print axioms MarkovTraces.Three.stationary
#print axioms MarkovTraces.Three.pair_trace
#print axioms MarkovTraces.Three.injective
#print axioms MarkovTraces.Green.pairs_iff_skew
#print axioms MarkovTraces.Green.reconstruct
#print axioms MarkovTraces.Green.schur_projection
#print axioms MarkovTraces.Green.grounded_inverse
#print axioms MarkovTraces.Green.invert_two
#print axioms MarkovTraces.Green.two_family
#print axioms MarkovTraces.Green.admissible
#print axioms MarkovTraces.Skew.count
#print axioms MarkovTraces.Skew.invisible
#print axioms MarkovTraces.Skew.invisible_triples
#print axioms MarkovTraces.Blocks.hasTraces_iff_eq_assemble
#print axioms MarkovTraces.Blocks.stochastic_extension_iff
#print axioms MarkovTraces.Blocks.reconstruction_with_returns
#print axioms MarkovTraces.Blocks.finite_return_test
#print axioms MarkovTraces.Blocks.path_traces_iff_assemble
#print axioms MarkovTraces.Blocks.path_extension_iff
#print axioms MarkovTraces.Exit.exit_series
#print axioms MarkovTraces.finite_test
#print axioms MarkovTraces.uniqueness_test
#print axioms MarkovTraces.completion_component_bound
#print axioms MarkovTraces.Gaps.completion_sharp

open Lean Elab Command

/- Inspect the transitive dependencies of every declaration contributed by this
library, including private helpers. Axioms outside the standard three fail. -/
run_cmd do
  let env ← getEnv
  let mut roots : NameSet := {}
  let mut modules := 0
  let mut thms := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if (`MarkovTraces).isPrefixOf mod then
      modules := modules + 1
      for c in md.constants do
        if let .axiomInfo _ := c then throwError "Local axiom {c.name}"
        if c.isUnsafe || c.isPartial then throwError "Unsafe or partial constant {c.name}"
        unless roots.contains c.name do
          if let .thmInfo _ := c then thms := thms + 1
          roots := roots.insert c.name
  for root in [`MarkovTraces.family_regular,
      `MarkovTraces.family_overlap,
      `MarkovTraces.returns_iff,
      `MarkovTraces.completion_iff,
      `MarkovTraces.existence_iff,
      `MarkovTraces.unique_at_threshold,
      `MarkovTraces.uniqueness_iff,
      `MarkovTraces.positive_square,
      `MarkovTraces.separated_not_unique,
      `MarkovTraces.FirstReturn.trace_trace,
      `MarkovTraces.FirstReturn.Kernel.compress,
      `MarkovTraces.FirstReturn.Kernel.Completion.stochastic,
      `MarkovTraces.FirstReturn.Kernel.join_in_class_iff_unique_completion,
      `MarkovTraces.Single.exists_singleton_completion,
      `MarkovTraces.Blocks.HasTraces.stationary_restrict,
      `MarkovTraces.Blocks.HasTraces.stationary_iff,
      `MarkovTraces.Blocks.HasTraces.stationary_glue,
      `MarkovTraces.Blocks.overlap_mass,
      `MarkovTraces.Three.stochastic,
      `MarkovTraces.Three.positive,
      `MarkovTraces.Three.stationary,
      `MarkovTraces.Three.pair_trace,
      `MarkovTraces.Three.injective,
      `MarkovTraces.Green.pairs_iff_skew,
      `MarkovTraces.Green.reconstruct,
      `MarkovTraces.Green.schur_projection,
      `MarkovTraces.Green.grounded_inverse,
      `MarkovTraces.Green.invert_two,
      `MarkovTraces.Green.two_family,
      `MarkovTraces.Green.admissible,
      `MarkovTraces.Skew.count,
      `MarkovTraces.Skew.invisible,
      `MarkovTraces.Skew.invisible_triples,
      `MarkovTraces.Blocks.hasTraces_iff_eq_assemble,
      `MarkovTraces.Blocks.stochastic_extension_iff,
      `MarkovTraces.Blocks.reconstruction_with_returns,
      `MarkovTraces.Blocks.finite_return_test,
      `MarkovTraces.Blocks.path_traces_iff_assemble,
      `MarkovTraces.Blocks.path_extension_iff,
      `MarkovTraces.Exit.exit_series,
      `MarkovTraces.finite_test,
      `MarkovTraces.uniqueness_test,
      `MarkovTraces.completion_component_bound,
      `MarkovTraces.Gaps.completion_sharp] do
    unless roots.contains root do throwError "Missing result {root}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {roots.toList.length} declarations ({thms} theorem declarations) in {modules} modules"
  logInfo m!"Axioms {state.axioms}"
