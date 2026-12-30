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
