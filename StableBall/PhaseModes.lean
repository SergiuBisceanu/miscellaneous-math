import Mathlib

/-! Exact polynomial upper enclosure for the four inverse-amplitude moments in §6. -/
namespace StableBall
open Real MeasureTheory

noncomputable def phaseProfile (j : Fin 4) (x : ℝ) : ℝ :=
  let t := x^2
  if j = 0 then 4*t*(2-3*t)^2 else if j = 1 then 4*(1-t)*(1-3*t)^2
  else if j = 2 then 12*t*(1-t)^2 else 12*t^2*(1-t)

/-- The substitution `t = x²` cancels the inverse square-root singularity. -/
noncomputable def phaseModeIntegral (j : Fin 4) : ℝ :=
  ∫ x in (0:ℝ)..1, √2*phaseProfile j x/(72/100+(42/100)*x^2)

private noncomputable def invUpper (x : ℝ) : ℝ :=
  let u := (7/19:ℝ)*(1-x^2)
  (1 + u + u^2 + (19/12)*u^3)/(114/100)

private theorem inverse_positive_remainder {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1 ≤ (72/100+(42/100)*x^2)*invUpper x := by
  have h : 0 ≤ 1-x^2 := sub_nonneg.mpr (pow_le_one₀ hx hx')
  have ident : (72/100+(42/100)*x^2)*invUpper x-1 =
      (7/19:ℝ)^4*(19/12)*x^2*(1-x^2)^3 := by unfold invUpper; ring
  exact sub_nonneg.mp (ident.symm ▸ (by positivity : 0 ≤ (7/19:ℝ)^4*(19/12)*x^2*(1-x^2)^3))

private theorem profile_positive {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (j : Fin 4) :
    0 ≤ phaseProfile j x := by
  have h : 0 ≤ 1-x^2 := sub_nonneg.mpr (pow_le_one₀ hx hx')
  unfold phaseProfile; split_ifs <;> positivity

private theorem modePoly_integral (j : Fin 4) :
    (∫ x in (0:ℝ)..1, (99/70)*phaseProfile j x * invUpper x) ≤ 274/100 := by
  fin_cases j
  · change (∫ x in (0:ℝ)..1, (99/70)*phaseProfile 0 x * invUpper x) ≤ 274/100
    have eq (x : ℝ) : (99/70)*phaseProfile 0 x * invUpper x =
        (220/7)*x^2 +
        (-5363160/48013)*x^4 +
        (6259605/48013)*x^6 +
        (-432025/6859)*x^8 +
        (146685/6859)*x^10 +
        (-24255/6859)*x^12 := by simp (config := {decide := true}) [phaseProfile, invUpper]; ring
    simp_rw [eq]
    repeat rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    norm_num [intervalIntegral.integral_const_mul, integral_pow]
  · change (∫ x in (0:ℝ)..1, (99/70)*phaseProfile 1 x * invUpper x) ≤ 274/100
    have eq (x : ℝ) : (99/70)*phaseProfile 1 x * invUpper x =
        (55/7) +
        (-407110/6859)*x^2 +
        (7210995/48013)*x^4 +
        (-7172440/48013)*x^6 +
        (478225/6859)*x^8 +
        (-154770/6859)*x^10 +
        (24255/6859)*x^12 := by simp (config := {decide := true}) [phaseProfile, invUpper]; ring
    simp_rw [eq]
    repeat rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    norm_num [intervalIntegral.integral_const_mul, integral_pow]
  · change (∫ x in (0:ℝ)..1, (99/70)*phaseProfile 2 x * invUpper x) ≤ 274/100
    have eq (x : ℝ) : (99/70)*phaseProfile 2 x * invUpper x =
        (165/7)*x^2 +
        (-2890635/48013)*x^4 +
        (2652870/48013)*x^6 +
        (-173910/6859)*x^8 +
        (54285/6859)*x^10 +
        (-8085/6859)*x^12 := by simp (config := {decide := true}) [phaseProfile, invUpper]; ring
    simp_rw [eq]
    repeat rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    norm_num [intervalIntegral.integral_const_mul, integral_pow]
  · change (∫ x in (0:ℝ)..1, (99/70)*phaseProfile 3 x * invUpper x) ≤ 274/100
    have eq (x : ℝ) : (99/70)*phaseProfile 3 x * invUpper x =
        (165/7)*x^4 +
        (-1758900/48013)*x^6 +
        (127710/6859)*x^8 +
        (-46200/6859)*x^10 +
        (8085/6859)*x^12 := by simp (config := {decide := true}) [phaseProfile, invUpper]; ring
    simp_rw [eq]
    repeat rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    norm_num [intervalIntegral.integral_const_mul, integral_pow]

/-- All four rational integrals are certified analytically, without sampling. -/
theorem phaseModeIntegral_bound (j : Fin 4) : phaseModeIntegral j ≤ 274/100 := by
  refine le_trans ?_ (modePoly_integral j)
  unfold phaseModeIntegral
  apply intervalIntegral.integral_mono_on (by norm_num)
  · apply Continuous.intervalIntegrable
    unfold phaseProfile
    split_ifs <;> fun_prop (disch := intros; positivity)
  · apply Continuous.intervalIntegrable
    unfold phaseProfile invUpper
    split_ifs <;> fun_prop
  intro x hx
  have P := profile_positive hx.1 hx.2 j
  have hd : 0 < (72/100+(42/100)*x^2 : ℝ) := by positivity
  apply (div_le_iff₀ hd).mpr
  have hroot : √(2:ℝ) ≤ 99/70 := by apply Real.sqrt_le_iff.mpr; norm_num
  have hbig := mul_le_mul_of_nonneg_left (inverse_positive_remainder hx.1 hx.2)
    (show 0 ≤ (99/70:ℝ)*phaseProfile j x by positivity)
  nlinarith only [hbig, mul_le_mul_of_nonneg_right hroot P]

end StableBall
