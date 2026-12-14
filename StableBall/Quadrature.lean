import StableBall.QuadratureChange
import StableBall.QuadratureData

/-! # Verified bounds for the eight Jacobian moments -/
noncomputable section
namespace StableBall.Quadrature
open MeasureTheory Set intervalIntegral
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem eval_den (x : ℝ) : peval qCoeffs x = denominator x := by
  unfold qCoeffs denominator H U V M P center
  norm_num only [peval, Int.cast_ofNat, Int.cast_neg]
  ring

private theorem eval_num0 (x : ℝ) : peval p0 x = numerator 1 0 x := by
  unfold p0 numerator H U V P center
  norm_num [peval]
  ring

private theorem eval_num1 (x : ℝ) : peval p1 x = numerator 1 1 x := by
  unfold p1 numerator H U V P center
  norm_num [peval]
  ring

private theorem eval_num2 (x : ℝ) : peval p2 x = numerator 1 2 x := by
  unfold p2 numerator H U V P center
  norm_num [peval]
  ring

private theorem eval_num3 (x : ℝ) : peval p3 x = numerator 2 0 x := by
  unfold p3 numerator H U V P center
  norm_num [peval]
  ring

private theorem eval_num4 (x : ℝ) : peval p4 x = numerator 2 1 x := by
  unfold p4 numerator H U V P center
  norm_num [peval]
  ring

private theorem eval_num5 (x : ℝ) : peval p5 x = numerator 2 2 x := by
  unfold p5 numerator H U V P center
  norm_num [peval]
  ring

private theorem eval_num6 (x : ℝ) : peval p6 x = numerator 2 3 x := by
  unfold p6 numerator H U V P center
  norm_num [peval]
  ring

private theorem eval_num7 (x : ℝ) : peval p7 x = numerator 2 4 x := by
  unfold p7 numerator H U V P center
  norm_num [peval]
  ring


private theorem certificate_bounds {l k : ℕ} (p c : List ℤ) (lo : ℤ)
    (hl : l=1 ∨ l=2) (hk : k≤2*l) (num : ∀ t, peval p t = numerator l k t)
    (res : mag (residual certScale p qCoeffs c) * errorScale ≤ certScale*denominatorFloor)
    (ml : (lo:ℚ)/100000000+1/(errorScale:ℚ) ≤ polynomialMean c 0/(certScale:ℚ))
    (mh : polynomialMean c 0/(certScale:ℚ) ≤ ((lo+1:ℤ):ℚ)/100000000-1/(errorScale:ℚ)) :
    (lo:ℝ)/100000000 ≤ jacMeridianMoment (meridianWeight l) k ∧
    jacMeridianMoment (meridianWeight l) k ≤ ((lo+1:ℤ):ℝ)/100000000 := by
  have den (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : (denominatorFloor:ℝ) ≤ peval qCoeffs t := by
    rw [eval_den]
    convert denominator_lower t ht using 1
    norm_num [denominatorFloor]
  have h := rational_mean_bound certScale denominatorFloor errorScale p qCoeffs c
    (by decide) (by decide) (by decide) den res
  simp_rw [num, eval_den] at h
  rw [← meridian_change l k hl hk] at h
  have a : (lo:ℝ)/100000000+1/(errorScale:ℝ) ≤ (polynomialMean c 0:ℝ)/(certScale:ℝ) := by exact_mod_cast ml
  have b : (polynomialMean c 0:ℝ)/(certScale:ℝ) ≤ ((lo+1:ℤ):ℝ)/100000000-1/(errorScale:ℝ) := by exact_mod_cast mh
  have hh := abs_le.mp h
  constructor <;> linarith only [hh.1, hh.2, a, b]

end Quadrature
open Quadrature

/-- All eight scalar enclosures, including the change of variables, analytic
remainder bound, and certificate arithmetic. -/
theorem jacobian_moments_verified : JacMomentBounds jacMeridianMoments := by

  have e0 := certificate_bounds (l:=1) (k:=0) p0 c0 142553868 (by decide) (by decide) eval_num0 residual0 meanLo0 meanHi0
  have e1 := certificate_bounds (l:=1) (k:=1) p1 c1 51188022 (by decide) (by decide) eval_num1 residual1 meanLo1 meanHi1
  have e2 := certificate_bounds (l:=1) (k:=2) p2 c2 32137313 (by decide) (by decide) eval_num2 residual2 meanLo2 meanHi2
  have e3 := certificate_bounds (l:=2) (k:=0) p3 c3 155627636 (by decide) (by decide) eval_num3 residual3 meanLo3 meanHi3
  have e4 := certificate_bounds (l:=2) (k:=1) p4 c4 63149757 (by decide) (by decide) eval_num4 residual4 meanLo4 meanHi4
  have e5 := certificate_bounds (l:=2) (k:=2) p5 c5 41711331 (by decide) (by decide) eval_num5 residual5 meanLo5 meanHi5
  have e6 := certificate_bounds (l:=2) (k:=3) p6 c6 31642134 (by decide) (by decide) eval_num6 residual6 meanLo6 meanHi6
  have e7 := certificate_bounds (l:=2) (k:=4) p7 c7 25677073 (by decide) (by decide) eval_num7 residual7 meanLo7 meanHi7
  constructor

  · norm_num [jacMeridianMoments, meridianWeight] at e0 ⊢
    exact e0.1
  · norm_num [jacMeridianMoments, meridianWeight] at e0 ⊢
    exact e0.2
  · norm_num [jacMeridianMoments, meridianWeight] at e1 ⊢
    exact e1.1
  · norm_num [jacMeridianMoments, meridianWeight] at e1 ⊢
    exact e1.2
  · norm_num [jacMeridianMoments, meridianWeight] at e2 ⊢
    exact e2.1
  · norm_num [jacMeridianMoments, meridianWeight] at e2 ⊢
    exact e2.2
  · norm_num [jacMeridianMoments, meridianWeight] at e3 ⊢
    exact e3.1
  · norm_num [jacMeridianMoments, meridianWeight] at e3 ⊢
    exact e3.2
  · norm_num [jacMeridianMoments, meridianWeight] at e4 ⊢
    exact e4.1
  · norm_num [jacMeridianMoments, meridianWeight] at e4 ⊢
    exact e4.2
  · norm_num [jacMeridianMoments, meridianWeight] at e5 ⊢
    exact e5.1
  · norm_num [jacMeridianMoments, meridianWeight] at e5 ⊢
    exact e5.2
  · norm_num [jacMeridianMoments, meridianWeight] at e6 ⊢
    exact e6.1
  · norm_num [jacMeridianMoments, meridianWeight] at e6 ⊢
    exact e6.2
  · norm_num [jacMeridianMoments, meridianWeight] at e7 ⊢
    exact e7.1
  · norm_num [jacMeridianMoments, meridianWeight] at e7 ⊢
    exact e7.2

/-- The integrated Jacobian gain with no quadrature hypothesis. -/
theorem jacobian_gain_verified {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : b+c ≤ 1) :
    jacDeficit b c ≤ jacSphereMean (fun p =>
      gain (jacobianQuartic b c (p.1^2) p.2) (jacAxialJ p.1) (jacAxialH p.1)) :=
  jacobian_gain hb hc ht jacobian_moments_verified

end StableBall
