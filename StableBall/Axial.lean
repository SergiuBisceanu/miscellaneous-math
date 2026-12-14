import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # The axial change of variables

With radial coordinates `R₁,R₂`, the coordinate `z = R₁/(R₁+R₂)` runs from
zero to one. The axial integrand is the derivative of `4z² − 8z³/3`.
-/

noncomputable section

open Set MeasureTheory

namespace StableBall

def axialA (t : ℝ) : ℝ := 0.72 + 0.42 * t
def axialR₁ (t : ℝ) : ℝ := Real.sqrt t * axialA t
def axialR₂ (t : ℝ) : ℝ := Real.sqrt (1 - t) * axialA (1 - t)
def axialH (t : ℝ) : ℝ := (axialR₁ t + axialR₂ t) / Real.sqrt 2
def axialC (t : ℝ) : ℝ := axialA t * axialA (1 - t)
def axialJ (t : ℝ) : ℝ := axialC t * (axialC t + 1.5624 * t * (1 - t))

private theorem axialA_pos {t : ℝ} (ht : 0 ≤ t) : 0 < axialA t := by
  unfold axialA
  linarith

theorem axialJ_pos {t : ℝ} (ht : t ∈ Icc 0 1) : 0 < axialJ t := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hC : 0 < axialC t := mul_pos (axialA_pos ht.1) (axialA_pos ht')
  have := ht.1
  unfold axialJ
  positivity

theorem axialJ_lt {t : ℝ} (ht : t ∈ Icc 0 1) : axialJ t < 1.09 := by
  have hc : 0 < axialC t := mul_pos (axialA_pos ht.1) (axialA_pos (sub_nonneg.mpr ht.2))
  have hquarter : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hC : axialC t ≤ 0.8649 := by unfold axialC axialA; nlinarith only [hquarter]
  have hB : axialC t + 1.5624 * t * (1 - t) ≤ 1.2555 := by nlinarith only [hquarter, hC]
  unfold axialJ
  calc
    _ ≤ 0.8649 * 1.2555 := mul_le_mul hC hB
      (by have := ht.1; have := sub_nonneg.mpr ht.2; positivity) (by norm_num)
    _ < _ := by norm_num

private theorem radialSum_pos {t : ℝ} (ht : t ∈ Icc 0 1) : 0 < axialR₁ t + axialR₂ t := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst t
    norm_num [axialR₁, axialR₂, axialA]
  · apply add_pos_of_pos_of_nonneg
    · exact mul_pos (Real.sqrt_pos.mpr h) (axialA_pos ht.1)
    · exact mul_nonneg (Real.sqrt_nonneg _) (axialA_pos (sub_nonneg.mpr ht.2)).le

theorem axialH_pos {t : ℝ} (ht : t ∈ Icc 0 1) : 0 < axialH t :=
  div_pos (radialSum_pos ht) (by positivity)

private def axialZ (t : ℝ) : ℝ := axialR₁ t / (axialR₁ t + axialR₂ t)
private def primitive (t : ℝ) : ℝ := 4 * axialZ t ^ 2 - 8 * axialZ t ^ 3 / 3

private theorem continuousOn_primitive : ContinuousOn primitive (Icc 0 1) := by
  have h₁ : Continuous axialR₁ := by unfold axialR₁ axialA; fun_prop
  have h₂ : Continuous axialR₂ := by unfold axialR₂ axialA; fun_prop
  have hz : ContinuousOn axialZ (Icc 0 1) := h₁.continuousOn.div (h₁.add h₂).continuousOn
    (fun _ ht => (radialSum_pos ht).ne')
  unfold primitive
  fun_prop

/-- The factor left by differentiating the radial quotient. -/
private theorem radial_det {x y a b t : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hx₂ : x ^ 2 = t) (hy₂ : y ^ 2 = 1 - t) (hab : a + b = 1.86) :
    2 * (x*a) * (y*b) * (((1/(2*x))*a + x*0.42)*(y*b) -
      (x*a)*((-(1/(2*y)))*b + y*(-0.42))) =
        a*b*(a*b + 1.5624*t*(1-t)) := by
  calc
    _ = a*b*(a*b*(x^2+y^2) + 0.84*(a+b)*x^2*y^2) := by field_simp; ring
    _ = _ := by rw [hx₂, hy₂, hab]; ring

private theorem axial_derivative {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt primitive (axialJ t / axialH t ^ 4) t := by
  let x := Real.sqrt t
  let y := Real.sqrt (1-t)
  let a := axialA t
  let b := axialA (1-t)
  let v₁ := (1/(2*x))*a + x*0.42
  let v₂ := (-(1/(2*y)))*b + y*(-0.42)
  have h₀ : 0 < 1 - t := sub_pos.mpr ht.2
  have hx : 0 < x := Real.sqrt_pos.mpr ht.1
  have hy : 0 < y := Real.sqrt_pos.mpr h₀
  have hS : axialR₁ t + axialR₂ t ≠ 0 := (radialSum_pos ⟨ht.1.le, ht.2.le⟩).ne'
  have ha (u : ℝ) : HasDerivAt axialA 0.42 u := by
    simpa only [mul_one] using (((hasDerivAt_id u).const_mul (0.42 : ℝ)).const_add (0.72 : ℝ))
  have hc : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1:ℝ)
  have h₁ : HasDerivAt axialR₁ v₁ t := (Real.hasDerivAt_sqrt ht.1.ne').mul (ha t)
  have h₂ : HasDerivAt axialR₂ v₂ t := by
    convert (hc.sqrt h₀.ne').mul ((ha (1-t)).comp t hc) using 1
    dsimp [v₂, y, b]
    ring
  have hz : HasDerivAt axialZ
      ((v₁ * axialR₂ t - axialR₁ t * v₂)/(axialR₁ t + axialR₂ t)^2) t := by
    convert h₁.div (h₁.add h₂) hS using 1
    dsimp
    ring
  have hh : axialH t ^ 4 = (axialR₁ t + axialR₂ t)^4 / 4 := by
    rw [axialH, div_pow, show (Real.sqrt 2)^4 = 4 by
      rw [show (4:ℕ) = 2*2 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num]
  have hj : 2*axialR₁ t*axialR₂ t*(v₁*axialR₂ t-axialR₁ t*v₂) = axialJ t :=
    radial_det hx.ne' hy.ne' (Real.sq_sqrt ht.1.le) (Real.sq_sqrt h₀.le)
      (show a + b = 1.86 by dsimp [a, b, axialA]; ring)
  convert ((hz.pow 2).const_mul (4:ℝ)).sub (((hz.pow 3).const_mul (8:ℝ)).div_const 3) using 1
  rw [hh, ← hj]
  unfold axialZ
  dsimp
  field_simp [hS]
  ring

/-- The integrated axial Jacobian has exact mass `4/3`. -/
theorem axial_integral : (∫ t in (0:ℝ)..1, axialJ t / axialH t ^ 4) = 4/3 := by
  have hnum : Continuous axialJ := by unfold axialJ axialC axialA; fun_prop
  have hden : Continuous axialH := by unfold axialH axialR₁ axialR₂ axialA; fun_prop
  have hint : ContinuousOn (fun t => axialJ t / axialH t ^ 4) (Icc 0 1) :=
    hnum.continuousOn.div (hden.pow 4).continuousOn (fun _ ht => pow_ne_zero _ (axialH_pos ht).ne')
  calc
    _ = primitive 1 - primitive 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      zero_le_one continuousOn_primitive (fun _ ht => axial_derivative ht)
      (hint.intervalIntegrable_of_Icc zero_le_one)
    _ = _ := by norm_num [primitive, axialZ, axialR₁, axialR₂, axialA]

end StableBall
