import GridTower
import Lean.Util.CollectAxioms

#print GridTower.StopsAt
#print GridTower.Terminal
#print GridTower.Eight
#print axioms GridTower.eight
#print axioms GridTower.Planes.finalEquiv
#print axioms GridTower.binary_facts
#print axioms GridTower.binary_order
#print axioms GridTower.four_steps
#print axioms GridTower.Square.complete_F₃
#print axioms GridTower.Square.aut_F₁
#print axioms GridTower.Square.aut_F₂
#print axioms GridTower.Grid.normalizer_chain
#print axioms GridTower.Affine.normalizerEquivOfOdd
#print axioms GridTower.Shears.split
#print axioms GridTower.Geometry.outer_classification
#print axioms GridTower.Geometry.stable
#print axioms GridTower.Simplicity.simple
#print axioms GridTower.Bridge.stepTwo
#print axioms GridTower.Units.second
#print axioms GridTower.Carries.firstStop_iff
#print axioms GridTower.Carries.sharp_budget
#print axioms GridTower.Carries.triangle_spectrum
#print axioms GridTower.Carries.small_spectrum

open Lean Elab Command

/- Inspect the transitive dependencies of every declaration contributed by this
library, including private helpers. Axioms outside the standard three fail. -/
run_cmd do
  let env ← getEnv
  let mut roots : NameSet := {}
  let mut modules := 0
  let mut thms := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if (`GridTower).isPrefixOf mod then
      modules := modules + 1
      for c in md.constants do
        if let .axiomInfo _ := c then throwError "Local axiom {c.name}"
        if c.isUnsafe || c.isPartial then throwError "Unsafe or partial constant {c.name}"
        unless roots.contains c.name do
          if let .thmInfo _ := c then thms := thms + 1
          roots := roots.insert c.name
  for root in [`GridTower.eight,
      `GridTower.Planes.finalEquiv,
      `GridTower.binary_facts,
      `GridTower.binary_order,
      `GridTower.four_steps,
      `GridTower.Square.complete_F₃,
      `GridTower.Square.aut_F₁,
      `GridTower.Square.aut_F₂,
      `GridTower.Grid.normalizer_chain,
      `GridTower.Affine.normalizerEquivOfOdd,
      `GridTower.Shears.split,
      `GridTower.Geometry.outer_classification,
      `GridTower.Geometry.stable,
      `GridTower.Simplicity.simple,
      `GridTower.Bridge.stepTwo,
      `GridTower.Units.second,
      `GridTower.Carries.firstStop_iff,
      `GridTower.Carries.sharp_budget,
      `GridTower.Carries.triangle_spectrum,
      `GridTower.Carries.small_spectrum] do
    unless roots.contains root do throwError "Missing result {root}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {roots.toList.length} declarations ({thms} theorem declarations) in {modules} modules"
  logInfo m!"Axioms {state.axioms}"
