import Mathlib

/-! A direct circular-mean estimate using five cosine moments. -/
namespace StableBall
open Real MeasureTheory

/-- The even circular average of the length of the sum of vectors of lengths `1` and `r`. -/
noncomputable def phaseCircle (r : ℝ) : ℝ :=
  (∫ x in (0:ℝ)..π, √(1+r^2+2*r*cos x)) / π

theorem phaseCircle_nonneg (r : ℝ) : 0 ≤ phaseCircle r :=
  div_nonneg (intervalIntegral.integral_nonneg_of_forall Real.pi_pos.le (fun _ => sqrt_nonneg _)) Real.pi_pos.le

private noncomputable def circlePoly (y : ℝ) := 1+y/2-y^2/8+y^3/16-5*y^4/128+7*y^5/256

private theorem sqrt_le_circlePoly {y : ℝ} (hy : -1 ≤ y) : √(1+y) ≤ circlePoly y := by
  let z := √(1+y)
  have hz : 0 ≤ z := sqrt_nonneg _
  have hz₂ : z^2 = 1+y := Real.sq_sqrt (by linarith)
  have eq : circlePoly (z^2-1)-z = (z-1)^6*(63+122*z+102*z^2+42*z^3+7*z^4)/256 := by
    unfold circlePoly; ring
  have nn : 0 ≤ (z-1)^6*(63+122*z+102*z^2+42*z^3+7*z^4)/256 := by positivity
  have hh : 0 ≤ circlePoly (z^2-1)-z := eq.symm ▸ nn
  rw [show z^2-1=y by linarith] at hh
  exact sub_nonneg.mp hh

private theorem circle_uniform_integral (v : ℝ) :
    (∫ x in (0:ℝ)..π, circlePoly (v*cos x)) = π*(1 - v^2/16 - 15*v^4/1024) := by
  have three : (∫ x in (0:ℝ)..π, cos x ^ 3) = 0 := by
    simp
  have four : (∫ x in (0:ℝ)..π, cos x ^ 4) = 3*π/8 := by
    rw [show (4:ℕ) = 2+2 by decide, integral_cos_pow]; simp; ring
  have five : (∫ x in (0:ℝ)..π, cos x ^ 5) = 0 := by
    rw [show (5:ℕ) = 3+2 by decide, integral_cos_pow]; simp [three]
  have eq (x : ℝ) : circlePoly (v*cos x) = 1 + (v/2)*cos x + (-v^2/8)*cos x^2 +
      (v^3/16)*cos x^3 + (-5*v^4/128)*cos x^4 + (7*v^5/256)*cos x^5 := by unfold circlePoly; ring
  simp_rw [eq]
  repeat rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [intervalIntegral.integral_const_mul, three, four, five]
  ring

private noncomputable def roundCert (z : ℝ) :=
  64*(1+(31/100)*(z^2-1))*z^7-64*z^8+16*(z^2-1)*z^4+15*(z^2-1)^2

/-- Bernstein coefficients on `[1, 3/2]` and `[3/2, 8/5]`, followed by the
Taylor coefficients about `8/5` on the remaining ray. -/
private theorem roundCert_nonneg {z : ℝ} (hz : 1 ≤ z) : 0 ≤ roundCert z := by
  by_cases hb : z ≤ (3/2)
  · have hx : 0 ≤ z-1 := by linarith
    have hy : 0 ≤ (3/2)-z := by linarith
    rw [show roundCert z =
        (49152/25)*(z-1)^1*((3/2)-z)^8 +
        (564736/25)*(z-1)^2*((3/2)-z)^7 +
        (2487552/25)*(z-1)^3*((3/2)-z)^6 +
        (1132384/5)*(z-1)^4*((3/2)-z)^5 +
        (1459424/5)*(z-1)^5*((3/2)-z)^4 +
        (5347008/25)*(z-1)^6*((3/2)-z)^3 +
        (2072064/25)*(z-1)^7*((3/2)-z)^2 +
        (353088/25)*(z-1)^8*((3/2)-z)^1 +
        (4272/5)*(z-1)^9*((3/2)-z)^0 by unfold roundCert; ring]
    positivity
  by_cases hb : z ≤ (8/5)
  · have hx : 0 ≤ z-(3/2) := by linarith
    have hy : 0 ≤ (8/5)-z := by linarith
    rw [show roundCert z =
        1668750000*(z-(3/2))^0*((8/5)-z)^9 +
        12505500000*(z-(3/2))^1*((8/5)-z)^8 +
        40020000000*(z-(3/2))^2*((8/5)-z)^7 +
        70826760000*(z-(3/2))^3*((8/5)-z)^6 +
        74791916000*(z-(3/2))^4*((8/5)-z)^5 +
        47163580000*(z-(3/2))^5*((8/5)-z)^4 +
        16705432320*(z-(3/2))^6*((8/5)-z)^3 +
        2993665280*(z-(3/2))^7*((8/5)-z)^2 +
        (2057928192/5)*(z-(3/2))^8*((8/5)-z)^1 +
        (2704467456/25)*(z-(3/2))^9*((8/5)-z)^0 by unfold roundCert; ring]
    positivity
  have hx : 0 ≤ z-(8/5) := by linarith
  rw [show roundCert z =
      (5282163/48828125)*(z-(8/5))^0 +
      (54885024/9765625)*(z-(8/5))^1 +
      (702229162/1953125)*(z-(8/5))^2 +
      (708139616/390625)*(z-(8/5))^3 +
      (296622803/78125)*(z-(8/5))^4 +
      (66102016/15625)*(z-(8/5))^5 +
      (8591568/3125)*(z-(8/5))^6 +
      (658384/625)*(z-(8/5))^7 +
      (27712/125)*(z-(8/5))^8 +
      (496/25)*(z-(8/5))^9 by unfold roundCert; ring]
  positivity

/-- A direct quadratic majorant for the genuine circular average, using only the
second and fourth even cosine moments and a rational polynomial certificate. -/
theorem phaseCircle_estimates {r : ℝ} (hr : 0 ≤ r) :
    phaseCircle r ≤ 1+(31/100)*r^2 ∧ phaseCircle r ^ 2 ≤ 1+r^2 := by
  let z := √(1+r^2)
  have hz₂ : z^2 = 1+r^2 := Real.sq_sqrt (by positivity)
  have hz₀ : 0 ≤ z := sqrt_nonneg _
  have hz : 1 ≤ z := by nlinarith [sq_nonneg r]
  have hzpos : 0 < z := by linarith
  let v := 2*r/z^2
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hv' : v ≤ 1 := by dsimp [v]; rw [div_le_one₀ (sq_pos_of_pos hzpos), hz₂]; nlinarith [sq_nonneg (r-1)]
  have hh (x : ℝ) : √(1+r^2+2*r*cos x) ≤ z*circlePoly (v*cos x) := by
    have hl := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x) hv
    have hc : -1 ≤ v*cos x := by linarith
    have eq : 1+r^2+2*r*cos x = z^2*(1+v*cos x) := by dsimp [v]; field_simp [hzpos.ne']; nlinarith [hz₂]
    rw [eq, sqrt_mul (sq_nonneg _), sqrt_sq hz₀]
    exact mul_le_mul_of_nonneg_left (sqrt_le_circlePoly hc) hz₀
  have hi := intervalIntegral.integral_mono_on Real.pi_pos.le
    (show IntervalIntegrable (fun x : ℝ => √(1+r^2+2*r*cos x)) volume 0 π by apply Continuous.intervalIntegrable; fun_prop)
    (show IntervalIntegrable (fun x : ℝ => z*circlePoly (v*cos x)) volume 0 π by apply Continuous.intervalIntegrable; unfold circlePoly; fun_prop)
    (fun x _ => hh x)
  rw [intervalIntegral.integral_const_mul, circle_uniform_integral] at hi
  have hpre : phaseCircle r ≤ z*(1-v^2/16-15*v^4/1024) := by
    unfold phaseCircle
    apply (div_le_iff₀ Real.pi_pos).mpr
    exact hi.trans_eq (by ring)
  constructor
  · refine hpre.trans ?_
    have hp := roundCert_nonneg hz
    unfold roundCert at hp
    dsimp [v]
    field_simp [hzpos.ne']
    rw [show r^4=(r^2)^2 by ring, show r^2=z^2-1 by linarith]
    nlinarith only [hp]
  · have hb : phaseCircle r ≤ z := by
      refine hpre.trans ?_
      calc z * (1-v^2/16-15*v^4/1024) ≤ z*1 := by
             apply mul_le_mul_of_nonneg_left _ hz₀
             nlinarith only [sq_nonneg v, pow_nonneg hv 4]
           _ = z := mul_one _
    nlinarith only [mul_self_le_mul_self (phaseCircle_nonneg r) hb,hz₂]

end StableBall
