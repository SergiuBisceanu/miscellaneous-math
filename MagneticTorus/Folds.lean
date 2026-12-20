import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-! The volume and hole flux of an angularly repeated tube, and the
inversion of the flux for a circular section. -/

namespace MagneticTorus

open Real

/-- Compressing a continuous profile into 1/m of a turn and repeating
it m times preserves its integral. -/
theorem repeat_integral {f : ℝ → ℝ} (hc : Continuous f)
    (hp : Function.Periodic f (2 * π)) {m : ℕ} (hm : 0 < m) :
    (∫ x in (0 : ℝ)..(2 * π), f (m * x)) = ∫ x in (0 : ℝ)..(2 * π), f x := by
  have hn : (m : ℝ) ≠ 0 := by positivity
  have rep := hp.intervalIntegral_add_zsmul_eq (m : ℤ) 0 (hc.intervalIntegrable)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at rep
  rw [intervalIntegral.integral_comp_mul_left f hn, mul_zero, rep, smul_eq_mul,
    inv_mul_cancel_left₀ hn]

/-- The angular integral in Stokes' formula for the hole flux. -/
theorem hole_flux (ε : ℝ) {m : ℕ} (hm : 0 < m) :
    (∫ φ in (0 : ℝ)..(2 * π), ε * cos (m * φ)) = 0 := by
  rw [intervalIntegral.integral_const_mul,
    repeat_integral continuous_cos cos_periodic hm, integral_cos,
    sin_two_pi, sin_zero, sub_zero, mul_zero]

/-- Radial integration of the toroidal Jacobian at a given angle. -/
theorem radial_volume (r θ : ℝ) :
    (∫ x in (0 : ℝ)..r, x * (1 + x * cos θ)) = r^2 / 2 + r^3 * cos θ / 3 := by
  have h : (fun x : ℝ ↦ x * (1 + x * cos θ)) =
      (fun x : ℝ ↦ x ^ 1 + x^2 * cos θ) := by ext; ring
  rw [h, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_mul_const, integral_pow, integral_pow]
  norm_num
  ring

/-- At each meridian angle the volume density has the same integral for
every positive number of folds. Integrate both sides in θ to get V_m. -/
theorem volume_invariant (R : ℝ → ℝ → ℝ) (θ ε : ℝ)
    (h : Continuous fun φ ↦ R θ (ε * cos φ)) {m : ℕ} (hm : 0 < m) :
    (∫ φ in (0 : ℝ)..(2 * π),
      ∫ x in (0 : ℝ)..R θ (ε * cos (m * φ)), x * (1 + x * cos θ)) =
    (∫ u in (0 : ℝ)..(2 * π),
      (R θ (ε * cos u))^2 / 2 + (R θ (ε * cos u))^3 * cos θ / 3) := by
  simp_rw [radial_volume]
  refine repeat_integral (f := fun u ↦
    (R θ (ε * cos u))^2 / 2 + (R θ (ε * cos u))^3 * cos θ / 3) ?_ ?_ hm
  · exact ((h.pow 2).div_const 2).add (((h.pow 3).mul continuous_const).div_const 3)
  · intro u
    simp only [cos_add_two_pi]

/-- Inverting the normalized tube flux. Positivity fixes the root. -/
theorem radius_iff {a R ℓ : ℝ} (ha : 0 < a) (har : a < R) (hl : ℓ ≤ R) :
    ℓ = R - √(R^2 - a^2) ↔ a = √(2 * R * ℓ - ℓ^2) := by
  have h : 0 < R^2 - a^2 := by nlinarith
  constructor
  · rintro rfl
    rw [show 2 * R * (R - √(R^2 - a^2)) - (R - √(R^2 - a^2))^2 = a^2 by
      nlinarith [Real.sq_sqrt h.le], Real.sqrt_sq ha.le]
  · intro e
    by_cases hn : 0 ≤ 2 * R * ℓ - ℓ^2
    · have hsq : a^2 = (√(2 * R * ℓ - ℓ^2))^2 := congrArg (· ^ 2) e
      rw [Real.sq_sqrt hn] at hsq
      rw [show R^2 - a^2 = (R - ℓ)^2 by nlinarith, Real.sqrt_sq (sub_nonneg.mpr hl)]
      ring
    · simp [Real.sqrt_eq_zero_of_nonpos (not_le.mp hn).le] at e
      linarith

end MagneticTorus
