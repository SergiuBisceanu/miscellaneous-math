import Lean.Replay
import Lean.Util.Path

open Lean

/-- Replay every declaration of MarkovTraces into a new kernel environment.
Only Mathlib is already present in the destination. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `MarkovTraces}] {}
  let base ← importModules #[{module := `Mathlib}] {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  for mod in src.header.moduleNames, md in src.header.moduleData do
    if (`MarkovTraces).isPrefixOf mod then
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Cannot replay {ci.name}"
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {ci.name}"
        if base.contains ci.name then throw <| IO.userError s!"Already imported {ci.name}"
        cs := cs.insert ci.name ci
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
    unless cs.contains root do throw <| IO.userError s!"Missing result {root}"
  let dst ← Lean.Environment.replay cs base
  for (name, _) in cs do
    unless dst.contains name do throw <| IO.userError s!"Failed to replay {name}"
  IO.println s!"Kernel replay succeeded for {cs.size} declarations."
