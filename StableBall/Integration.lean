import StableBall.Uniform
import StableBall.Phase

/-! Average the phase estimate over the canonical probability measure. -/
noncomputable section
namespace StableBall
open MeasureTheory

variable {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    {ν : Measure U} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {L : Forms U X} {ρ : X → ℝ} {d j h : U → ℝ} {b c : ℝ}

theorem integrated_phase (H : HodgeData ν μ L ρ d b c)
    (I : Regularity ν μ L ρ j h) (P : Pole μ b c)
    (base : X → ℝ) (ph : ∀ x, PhaseData (base x) (L.meanCost ν j h x)
       (P.sinSq x) (L.localEnergy ν x)) :
    (∫ x, L.meanCost ν j h x ^ 2 ∂μ) ≤
      (4/3)^2 + 0.0094 * tilt b c + 4.30*(7/50)^2*(1-anisotropy b c)/2 := by
  have it : Integrable P.sinSq μ := (integrable_const 1).sub P.int
  have iq : Integrable (L.localEnergy ν) μ := H.q_int.integral_prod_right
  have i₁ := integrable_const (μ := μ) ((4/3:ℝ)^2)
  have i₂ := it.const_mul (94/10000)
  have i₃ := iq.const_mul (43/10)
  have e := integral_mono I.mean_int ((i₁.add i₂).add i₃) (fun x => phase_pointwise (ph x))
  rw [integral_add' (i₁.add i₂) i₃, integral_add' i₁ i₂,
    integral_const_mul, integral_const_mul, P.mean, H.energy, integral_const] at e
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at e
  linarith only [e]

/-- Orthogonal decomposition and exactness data before averaging the cubic. -/
structure Splitting (ν : Measure U) (μ : Measure X) (L : Forms U X) (b c : ℝ) : Prop where
  cubic : CubicMoments ν μ L b c
  exact_sum : ∀ u, L.v u + L.R u ∈ L.exactForms
  orthogonal : ∀ u, (∫ x, ‖L.v u x‖^2 ∂μ) + (∫ x, ‖L.P u x‖^2 ∂μ) =
      ∫ x, ‖L.Y u x‖^2 ∂μ
  reflection : ∀ u, (∫ x, ‖L.R u x‖^2 ∂μ) = ∫ x, ‖L.v u x‖^2 ∂μ
  q_int : Integrable (Function.uncurry (fun u x => ‖L.Q u x‖^2)) (ν.prod μ)

theorem Splitting.hodge (S : Splitting ν μ L b c)
    (coarea : ∀ u, ∀ ψ ∈ L.exactForms, d u ≤ ∫ x, ‖L.moved u x + ψ x‖ * ρ x ∂μ) :
    HodgeData ν μ L ρ d b c :=
  ⟨S.exact_sum, coarea, S.orthogonal, S.reflection, S.cubic.y_moment, S.cubic.p_moment,
   S.cubic.y_int, S.cubic.p_int, S.q_int⟩

end StableBall
