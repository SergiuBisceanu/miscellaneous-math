import Schedules
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Trace the proof terms from the main statements back to the constructions. -/
run_cmd do
  let env ← getEnv
  let paths : List (Name × List Name) := [
    (`Schedules.theorem_A, [`Schedules.schedule_lifts, `Schedules.PaperWeights.weights,
      `Schedules.PaperWeights.peak_continuous, `Schedules.PaperWeights.eligible_lf,
      `Schedules.PaperWeights.eligible_fits, `Schedules.Choice.piece_closed,
      `Schedules.Choice.piece_lf, `Schedules.Choice.owner_first, `Schedules.Choice.raw_fits,
      `Schedules.Choice.agree, `Schedules.Choice.continuous_select,
      `Schedules.Converse.necessary_cutoff, `Schedules.Converse.volumeCutoff_lf]),
    (`Schedules.Choice.piece_iff, [`Schedules.Choice.sum_iff, `Schedules.Axis.total]),
    (`Schedules.Simplex.quotient, [`Schedules.Simplex.restore_reduce, `Schedules.Simplex.restore,
      `Schedules.Axis.prefix, `Schedules.closed_inOrder]),
    (`Schedules.Simplex.lifts_A, [`Schedules.schedule_lifts, `Schedules.Simplex.restore_fits,
      `Schedules.Simplex.restore_reduce, `Schedules.EqualAxisLifts.ordered]),
    (`Schedules.Simplex.lifts_B, [`Schedules.theorem_B, `Schedules.Simplex.restore_fits,
      `Schedules.Upper.HasFittingCharts.ordered]),
    (`Schedules.minimax, [`Schedules.theorem_B, `Schedules.Lower.lower_bound,
      `Schedules.Upper.upper_bound, `Schedules.Upper.full_routing, `Schedules.Upper.prescribed_signs,
      `Schedules.Upper.prescribed_margin, `Schedules.Upper.closure_lift, `Schedules.Chart.point,
      `Schedules.schedule_lifts, `Schedules.Lower.chart_obstruction, `Schedules.Lower.dimH_lower])]
  for (root, deps) in paths do
    let (_, state) := ((CollectAxioms.collect root).run env).run {}
    for dep in deps do
      unless state.visited.contains dep do
        throwError "No dependency from {root} to {dep}"
    logInfo m!"{root} uses {deps}"
