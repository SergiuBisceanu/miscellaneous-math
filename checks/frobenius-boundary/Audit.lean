import FrobeniusBoundary
import Lean.Util.CollectAxioms

/-! Inspect the hypotheses and check every public declaration in the namespace. -/

#print FrobeniusBoundary.Datum
#print FrobeniusBoundary.Reduction
#check FrobeniusBoundary.Datum.short_exact_of_lifts
#check FrobeniusBoundary.Datum.fibre
#check FrobeniusBoundary.Datum.Hom.support_pullback
#check FrobeniusBoundary.Datum.Hom.mapE_comp
#check FrobeniusBoundary.Datum.sum_fibre
#check FrobeniusBoundary.Vertical.truncate_kernel
#check FrobeniusBoundary.Vertical.transition
#check FrobeniusBoundary.Vertical.first_coordinate
#check FrobeniusBoundary.Reduction.exact_representative
#check FrobeniusBoundary.Reduction.divided_lift
#check FrobeniusBoundary.Reduction.same_class
#check FrobeniusBoundary.Reduction.saturation
#check FrobeniusBoundary.propagation
#check FrobeniusBoundary.family_propagation
#check FrobeniusBoundary.compact_primitive_iff
#check FrobeniusBoundary.orbit_descent_iff
#check FrobeniusBoundary.OrbitPhase.mul
#check FrobeniusBoundary.conjugate_orbit_descent_iff
#check FrobeniusBoundary.translateOrbit_phase_iff

#print FrobeniusBoundary.WittDatum
#print FrobeniusBoundary.Datum.Comparison
#print FrobeniusBoundary.Datum.Comparison.OrbitData
#check FrobeniusBoundary.WittDatum.mark_injective
#check FrobeniusBoundary.WittDatum.finite_exact
#check FrobeniusBoundary.WittDatum.proj_witt
#check FrobeniusBoundary.WittDatum.witt_mark
#check FrobeniusBoundary.WittDatum.fromPushout_bijective
#check FrobeniusBoundary.WittDatum.pushoutEquiv_mk
#check FrobeniusBoundary.Datum.Comparison.compare_mk
#check FrobeniusBoundary.Datum.Comparison.equivariant
#check FrobeniusBoundary.Datum.Comparison.Test.fibre_bijective
#check FrobeniusBoundary.Datum.Comparison.OrbitData.periodic_and_pole
#check FrobeniusBoundary.Datum.Comparison.OrbitData.orbit_fibre_bijective

#check FrobeniusBoundary.SimplePole.coordinate_phase
#check FrobeniusBoundary.SimplePole.polarPhase_congr
#check FrobeniusBoundary.SimplePole.polarPhase_mul
#check FrobeniusBoundary.SimplePole.polar_convolution
#check FrobeniusBoundary.SimplePole.polar_equalizer
#check FrobeniusBoundary.SimplePole.fraction_injective
#check FrobeniusBoundary.SimplePole.simple_pole_comparison
#check FrobeniusBoundary.SimplePole.fraction_unweighted

#check FrobeniusBoundary.Digits.Triangular.exists_unique
#check FrobeniusBoundary.Digits.Chart.digits_eq_iff
#check FrobeniusBoundary.Digits.Chart.base_change
#check FrobeniusBoundary.Localization.Filtration.single_layer
#check FrobeniusBoundary.Localization.Filtration.survivor_natural
#check FrobeniusBoundary.Localization.Filtration.concentration
#check FrobeniusBoundary.Vacuum.kronecker
#check FrobeniusBoundary.Vacuum.graded
#check FrobeniusBoundary.Vacuum.compose
#check FrobeniusBoundary.Lattice.preimageQuotient
#check FrobeniusBoundary.Lattice.reduction
#check FrobeniusBoundary.Lattice.coordinates

open Lean Elab Command

run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut names : Array Name := #[]
  let env ← getEnv
  for (n, ci) in env.constants do
    if (`FrobeniusBoundary).isPrefixOf n && !n.isInternal then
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
