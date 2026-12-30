import Interpolation
import Lean.Util.CollectAxioms

/-! Inspect the analytic inputs and the geometric data used for inversion.
Audit every theorem in the public Interpolation namespace, including the
data-valued constructions of the natural isomorphism and of the equivalence. -/

#print Interpolation.Kernel.AdditiveOnUnits
#print Interpolation.Exact.Additive
#check Interpolation.Exact.generic
#check Interpolation.Exact.special
#check Interpolation.Exact.first_layer
#check Interpolation.Exact.lift
#check Interpolation.Logarithm.additive
#check Interpolation.Inverse.log_exp
#check Interpolation.Chart.generic_iff
#check Interpolation.Chart.special_iff
#check Interpolation.Tower.System.restrict_bijective
#check Interpolation.Tower.System.Change.pull_bijective
#check Interpolation.Whittaker.convolution_phase
#check Interpolation.Whittaker.example_locus
#print Interpolation.Fourier.Translation
#print Interpolation.Fourier.Calculus
#print Interpolation.Fourier.Calculus.Character
#check Interpolation.Fourier.Calculus.inversionOfTranslation
#check Interpolation.Fourier.Calculus.cyclotomicEquivalence

#check Interpolation.Labels.detect
#check Interpolation.Labels.refine_denominator
#check Interpolation.Labels.unique_numerator
#check Interpolation.Trace.bockstein
#check Interpolation.Trace.oriented_boundary
#check Interpolation.ProperSupport.excision_isIso
#check Interpolation.ProperSupport.pushforward_isIso
#check Interpolation.ProperSupport.comparison_isIso

#check Interpolation.Division.J_subst_L
#check Interpolation.Division.L_subst_J
#check Interpolation.Division.division
#check Interpolation.Division.reduce_E
#check Interpolation.Division.L_J
#check Interpolation.Division.J_L
#check Interpolation.Division.isometry
#check Interpolation.Division.first_graph
#check Interpolation.Division.higher_graph
#check Interpolation.Division.surjective
#check Interpolation.Conormal.additive_scalar
#check Interpolation.Conormal.Neighbourhood.frame
#check Interpolation.Rigidity.rigidity
#check Interpolation.Detection.closed_zero
#check Interpolation.Detection.density
#check Interpolation.Detection.projector
#check Interpolation.Detection.connectedness
#check Interpolation.Action.tendsto_act
#check Interpolation.Action.act_error
#check Interpolation.Action.act_mem
#check Interpolation.Action.tendsto_coordinate
#check Interpolation.Action.coordinate_act
#check Interpolation.Action.act_mul
#check Interpolation.Action.act_inverse
#check Interpolation.Action.act_root
#check Interpolation.Action.log_act
#check Interpolation.Action.binomial_hasSum
#check Interpolation.Action.coordinate_bound
#check Interpolation.Action.coordinate_summable
#check Interpolation.Action.coordinate_label
#check Interpolation.Action.coordinate_comp
#check Interpolation.Action.coordinate_special
#check Interpolation.Action.coordinate_L
#check Interpolation.Coordinate.separation
#check Interpolation.Coordinate.expansion
#check Interpolation.Coordinate.injective
#check Interpolation.Retraction.identity_iff_split
#check Interpolation.Retraction.surjective_iff_split
#check Interpolation.Retraction.comparison_isIso
#check Interpolation.Retraction.nilpotent_vanishing
#check Interpolation.Retraction.exact_vanishing
#check Interpolation.Scalar.Diagram.comparisonEquiv
#check Interpolation.Scalar.integral
#check Interpolation.Scalar.primitive

#check Interpolation.Fourier.Calculus.squareIso
#check Interpolation.Fourier.Calculus.cartier

open Lean Elab Command

run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut names : Array Name := #[]
  let env ← getEnv
  for (n, ci) in env.constants do
    if (`Interpolation).isPrefixOf n && !n.isInternal then
      if ci.isAxiom then throwError "Unexpected axiom {n}"
      if (getOriginalConstKind? env n == some .thm) || ci.isDefinition then names := names.push n
  let mut thms := 0
  for n in names.qsort (fun x y => x.toString < y.toString) do
    let deps ← collectAxioms n
    for ax in deps do
      unless allowed.contains ax do throwError "{n} depends on {ax}"
    if getOriginalConstKind? env n == some .thm then thms := thms + 1
    logInfo m!"{n}: {deps}"
  unless thms > 0 do throwError "Empty theorem audit"
  logInfo m!"Checked {names.size} declarations, including {thms} theorem declarations."
