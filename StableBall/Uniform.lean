import StableBall.Forms
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The uniform moments of the cubic correction

At each point, the law of `t` computes the energy of the unprojected cubic.
In a principal frame the projected energy is a diagonal quadratic form, so
its mean depends only on the three coordinate second moments.
-/

noncomputable section

open MeasureTheory Set

namespace StableBall

variable {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]

/-- The diagonal entries of `(3T−I)/2` in the principal frame of `T`. -/
def cubicEigenvalue (b c : ℝ) : Fin 3 → ℝ :=
  ![(-2 + 2*c)/4, (-2 + 3*b + 2*c)/4, (4 - 3*b - 4*c)/4]

/-- Uniform radial law and the principal-frame formula for the projection. -/
structure CubicMoments (ν : Measure U) (μ : Measure X) (L : Forms U X) (b c : ℝ) : Prop where
  t_measurable : Measurable (Function.uncurry L.t)
  uniform : ∀ x, MeasurePreserving (fun u => L.t u x) ν (volume.restrict (Icc 0 1))
  norm_sq : ∀ u x, ‖L.M u x‖^2 = 2*L.t u x
  principal : ∃ s : Fin 3 → U → ℝ,
    (∀ i, (∫ u, s i u ^ 2 ∂ν) = 1/3) ∧
    ∀ u, (∫ x, ‖L.P u x‖^2 ∂μ) = ∑ i, cubicEigenvalue b c i ^ 2 * s i u ^ 2

namespace CubicMoments

variable {ν : Measure U} {μ : Measure X} {L : Forms U X} {b c : ℝ}

private def cubicProfile (t : ℝ) : ℝ := (2-3*t)^2*(2*t)

private theorem profile_integral : (∫ t in Icc (0:ℝ) 1, cubicProfile t) = 1/2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have he (t : ℝ) : cubicProfile t = 8*t^1 + (-24)*t^2 + 18*t^3 := by unfold cubicProfile; ring
  simp_rw [he]
  repeat rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num [intervalIntegral.integral_const_mul, integral_pow]
  rw [intervalIntegral.integral_const_mul (8:ℝ) (fun t => t), integral_id]
  norm_num

private theorem y_sq (D : CubicMoments ν μ L b c) (u : U) (x : X) :
    ‖L.Y u x‖^2 = cubicProfile (L.t u x) := by
  have h : (2 - 3*(L.t u x : ℂ)) = ((2 - 3*L.t u x : ℝ):ℂ) := by push_cast; rfl
  rw [Forms.Y, norm_mul, h, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, D.norm_sq]
  rfl

/-- Every surface point contributes exactly one half to the direction average. -/
theorem y_section_moment (D : CubicMoments ν μ L b c) (x : X) :
    (∫ u, ‖L.Y u x‖^2 ∂ν) = 1/2 := by
  simp_rw [D.y_sq]
  have h := D.uniform x
  have hc : Continuous cubicProfile := by unfold cubicProfile; fun_prop
  calc
    _ = ∫ t, cubicProfile t ∂(ν.map (fun u => L.t u x)) :=
      (integral_map h.measurable.aemeasurable hc.aestronglyMeasurable).symm
    _ = _ := by rw [h.map_eq, profile_integral]

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

private theorem y_joint (D : CubicMoments ν μ L b c) :
    Integrable (Function.uncurry (fun u x => ‖L.Y u x‖^2)) (ν.prod μ) := by
  have hm : Measurable (Function.uncurry (fun u x => ‖L.Y u x‖^2)) := by
    have h : Function.uncurry (fun u x => ‖L.Y u x‖^2) = cubicProfile ∘ Function.uncurry L.t :=
      funext (fun z => D.y_sq z.1 z.2)
    rw [h]
    apply Measurable.comp _ D.t_measurable
    unfold cubicProfile
    fun_prop
  apply (integrable_prod_iff' hm.aestronglyMeasurable).2
  constructor
  · filter_upwards with x
    exact Integrable.of_integral_ne_zero (show (∫ u, ‖L.Y u x‖^2 ∂ν) ≠ 0 by
      rw [D.y_section_moment]; norm_num)
  · apply (integrable_const (1/2:ℝ)).congr
    filter_upwards with x
    change 1/2 = ∫ u, ‖‖L.Y u x‖^2‖ ∂ν
    simp only [Real.norm_eq_abs, abs_sq, D.y_section_moment]

theorem y_int (D : CubicMoments ν μ L b c) :
    Integrable (fun u => ∫ x, ‖L.Y u x‖^2 ∂μ) ν := D.y_joint.integral_prod_left

theorem y_moment (D : CubicMoments ν μ L b c) :
    (∫ u, ∫ x, ‖L.Y u x‖^2 ∂μ ∂ν) = 1/2 := by
  rw [integral_integral_swap D.y_joint]
  simp [D.y_section_moment]

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem p_int (D : CubicMoments ν μ L b c) :
    Integrable (fun u => ∫ x, ‖L.P u x‖^2 ∂μ) ν := by
  obtain ⟨s, hs, hp⟩ := D.principal
  simp_rw [hp]
  apply integrable_finset_sum
  intro i _
  apply Integrable.const_mul
  exact Integrable.of_integral_ne_zero (by rw [hs]; norm_num)

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem p_moment (D : CubicMoments ν μ L b c) :
    (∫ u, ∫ x, ‖L.P u x‖^2 ∂μ ∂ν) = anisotropy b c / 2 := by
  obtain ⟨s, hs, hp⟩ := D.principal
  have hi (i : Fin 3) : Integrable (fun u => s i u^2) ν :=
    Integrable.of_integral_ne_zero (by rw [hs]; norm_num)
  simp_rw [hp]
  rw [integral_finset_sum _ (fun i _ => (hi i).const_mul ((cubicEigenvalue b c i)^2))]
  simp [integral_const_mul, hs, Fin.sum_univ_succ, cubicEigenvalue, anisotropy]
  ring

end CubicMoments
end StableBall
