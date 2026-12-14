import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
The contour calculation on one twistor line. The generating integral is
computed by Cauchy's formula, with the enclosed root selecting the sign of
the square root. A separate calculation in the ring of power series extracts
the cubic coefficient. A direct Laurent decomposition proves the fourth-order
pole formula independently, avoiding any interchange of sum and integral.
-/

namespace TwoIcosahedra

open Complex Metric
open scoped Real Matrix

noncomputable section

/-- Coefficients of the quadratic obtained by restricting a linear form to
the null conic, in descending order. -/
def quadA (u : Fin 3 → ℂ) : ℂ := -u 0 + I * u 1

def quadB (u : Fin 3 → ℂ) : ℂ := 2 * u 2

def quadC (u : Fin 3 → ℂ) : ℂ := u 0 + I * u 1

def axisQuad (u : Fin 3 → ℂ) (z : ℂ) : ℂ :=
  quadA u * z ^ 2 + quadB u * z + quadC u

theorem axisQuad_conic (u : Fin 3 → ℂ) (z : ℂ) :
    axisQuad u z = u ⬝ᵥ ![1 - z ^ 2, I * (1 + z ^ 2), 2 * z] := by
  simp [axisQuad, quadA, quadB, quadC, dotProduct, Fin.sum_univ_succ]
  ring

theorem axisQuad_discriminant (u : Fin 3 → ℂ) :
    quadB u ^ 2 - 4 * quadA u * quadC u = 4 * (u ⬝ᵥ u) := by
  simp [quadA, quadB, quadC, dotProduct, Fin.sum_univ_succ]
  linear_combination -4 * u 1 ^ 2 * Complex.I_sq

theorem axis_pencil_discriminant (u v : Fin 3 → ℂ)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (s : ℂ) :
    let w := u - s • v
    quadB w ^ 2 - 4 * quadA w * quadC w = 4 * (1 - 2 * s * (u ⬝ᵥ v) + s ^ 2) := by
  intro w
  rw [axisQuad_discriminant]
  simp only [w, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hu, hv, dotProduct_comm v u]
  ring

/-- The derivative at a zero is a signed square root of the discriminant. -/
theorem derivative_sq_at_root (a b c r : ℂ) (hr : a * r ^ 2 + b * r + c = 0) :
    (2 * a * r + b) ^ 2 = b ^ 2 - 4 * a * c := by
  linear_combination 4 * a * hr

/-- Cauchy's formula for a quadratic with one root inside the circle and
the other factor nonzero on the closed disc. This also covers a linear
polynomial when the other root is at infinity. -/
theorem quadratic_circleIntegral (a b c r p : ℂ) (R : ℝ)
    (hr : a * r ^ 2 + b * r + c = 0) (hin : r ∈ ball p R)
    (haway : ∀ z ∈ closedBall p R, a * (z + r) + b ≠ 0) :
    (2 * π * I)⁻¹ * (∮ z in C(p, R), (a * z ^ 2 + b * z + c)⁻¹) =
      (2 * a * r + b)⁻¹ := by
  let f : ℂ → ℂ := fun z => (a * (z + r) + b)⁻¹
  have hd : DifferentiableOn ℂ f (closedBall p R) := by
    exact (((differentiableOn_const a).mul
      (differentiableOn_id.add (differentiableOn_const r))).add
      (differentiableOn_const b)).inv haway
  have he (z : ℂ) : (a * z ^ 2 + b * z + c)⁻¹ = (z - r)⁻¹ • f z := by
    rw [show a * z ^ 2 + b * z + c = (z - r) * (a * (z + r) + b) by
      linear_combination hr, mul_inv, smul_eq_mul]
  have hc := (hd.mono closure_ball_subset_closedBall).diffContOnCl
    |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hin
  simp_rw [he]
  rw [← smul_eq_mul, hc]
  unfold f
  congr 1
  ring

/-- Squaring the normalised generating integral records its branch-free
identity. Keeping the simple-root derivative in the previous formula
also distinguishes the two choices of sign. -/
theorem axis_pencil_circleIntegral (u v : Fin 3 → ℂ)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (s r p : ℂ) (R : ℝ)
    (hr : axisQuad (u - s • v) r = 0) (hin : r ∈ ball p R)
    (haway : ∀ z ∈ closedBall p R, quadA (u - s • v) * (z + r) + quadB (u - s • v) ≠ 0) :
    let g := (2 * π * I)⁻¹ * (∮ z in C(p, R), (axisQuad u z - s * axisQuad v z)⁻¹)
    (2 * g) ^ 2 * (1 - 2 * s * (u ⬝ᵥ v) + s ^ 2) = 1 := by
  intro g
  let w := u - s • v
  have hg : g = (2 * quadA w * r + quadB w)⁻¹ := by
    have he (z : ℂ) : axisQuad u z - s * axisQuad v z = axisQuad w z := by
      simp only [axisQuad, quadA, quadB, quadC, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [g, he]
    exact quadratic_circleIntegral _ _ _ r p R hr hin haway
  have hd : (2 * quadA w * r + quadB w) ^ 2 =
      4 * (1 - 2 * s * (u ⬝ᵥ v) + s ^ 2) :=
    (derivative_sq_at_root _ _ _ _ hr).trans (axis_pencil_discriminant u v hu hv s)
  have hn : 2 * quadA w * r + quadB w ≠ 0 := by
    rw [show 2 * quadA w * r = quadA w * (r + r) by ring]
    exact haway r (ball_subset_closedBall hin)
  rw [hg, mul_pow, inv_pow, mul_comm ((2 : ℂ) ^ 2), mul_assoc,
    show (2 : ℂ) ^ 2 = 4 by norm_num, ← hd, inv_mul_cancel₀ (pow_ne_zero _ hn)]

/-- The selected derivative in the chart is the ordinary complex derivative. -/
theorem axisQuad_hasDerivAt (u : Fin 3 → ℂ) (r : ℂ) :
    HasDerivAt (axisQuad u) (2 * quadA u * r + quadB u) r := by
  have hd := ((((hasDerivAt_id' r).pow 2).const_mul (quadA u)).add
    ((hasDerivAt_id' r).const_mul (quadB u))).add_const (quadC u)
  convert hd using 1
  ring

/-- Continuity of the second factor supplies the allowed radii. -/
theorem axis_pole_radius (u : Fin 3 → ℂ) (r : ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ closedBall r R, 2 + quadA u * (z - r) ≠ 0 := by
  let f : ℂ → ℂ := fun z => 2 + quadA u * (z - r)
  have hc : Continuous f := by
    unfold f
    fun_prop
  have ho : IsOpen {z | f z ≠ 0} := isOpen_ne_fun hc continuous_const
  have hr : r ∈ {z | f z ≠ 0} := by simp [f]
  obtain ⟨R, hR, h⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hr)
  exact ⟨R / 2, half_pos hR, fun _ hz => h (closedBall_subset_ball (half_lt_self hR) hz)⟩

/-- The subtracted terms of orders two through four integrate to zero.
Only the holomorphic numerator of the remaining simple pole contributes. -/
private theorem principal_part (r : ℂ) (R : ℝ) (hR : 0 < R)
    (a b c : ℂ) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (closedBall r R)) :
    (2 * π * I)⁻¹ * (∮ z in C(r, R),
      a * (z - r) ^ (-4 : ℤ) + (b * (z - r) ^ (-3 : ℤ) +
      (c * (z - r) ^ (-2 : ℤ) + (z - r)⁻¹ • f z))) = f r := by
  have hn : ∀ z ∈ sphere r R, z - r ≠ 0 :=
    fun z hz => sub_ne_zero.mpr (ne_of_mem_sphere hz hR.ne')
  have hp (k : ℂ) (n : ℤ) : CircleIntegrable (fun z => k * (z - r) ^ n) r R := by
    exact (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).zpow₀ _
      fun z hz => Or.inl (hn z hz))).circleIntegrable hR.le
  have hi : CircleIntegrable (fun z => (z - r)⁻¹ • f z) r R := by
    exact (((continuousOn_id.sub continuousOn_const).inv₀ hn).smul
      (hf.continuousOn.mono sphere_subset_closedBall)).circleIntegrable hR.le
  have he := (hf.mono closure_ball_subset_closedBall).diffContOnCl
    |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball_self hR)
  have ha := circleIntegral.integral_add (hp a (-4)) ((hp b (-3)).add ((hp c (-2)).add hi))
  have hb := circleIntegral.integral_add (hp b (-3)) ((hp c (-2)).add hi)
  simp only [Pi.add_apply] at ha hb
  rw [ha, hb, circleIntegral.integral_add (hp c (-2)) hi]
  simp only [circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_zpow_of_ne (by decide : (-4 : ℤ) ≠ -1),
    circleIntegral.integral_sub_zpow_of_ne (by decide : (-3 : ℤ) ≠ -1),
    circleIntegral.integral_sub_zpow_of_ne (by decide : (-2 : ℤ) ≠ -1),
    mul_zero, zero_add]
  exact he

/-- After translation by the enclosed root, the denominator is
`t (2 + a t)`. The first three Laurent coefficients leave a simple pole. -/
private theorem translated_residue (a A B C r : ℂ) (R : ℝ) (hR : 0 < R)
    (haway : ∀ z ∈ closedBall r R, 2 + a * (z - r) ≠ 0)
    (hv : B ^ 2 - 4 * A * C = 4) :
    (2 * π * I)⁻¹ * (∮ z in C(r, R),
      (A * (z - r) ^ 2 + B * (z - r) + C) ^ 3 / ((z - r) * (2 + a * (z - r))) ^ 4) =
      (5 * ((B - a * C) / 2) ^ 3 - 3 * ((B - a * C) / 2)) / 4 := by
  let d := C ^ 3 / 16
  let e := (3 * B * C ^ 2 - 2 * a * C ^ 3) / 16
  let f := (6 * C * B ^ 2 + 6 * C ^ 2 * A - 12 * a * B * C ^ 2 + 5 * a ^ 2 * C ^ 3) / 32
  let q₀ := B ^ 3 + 6 * A * B * C - (8 * a ^ 3 * d + 24 * a ^ 2 * e + 32 * a * f)
  let q₁ := 3 * A ^ 2 * C + 3 * A * B ^ 2 - (a ^ 4 * d + 8 * a ^ 3 * e + 24 * a ^ 2 * f)
  let q₂ := 3 * A ^ 2 * B - (a ^ 4 * e + 8 * a ^ 3 * f)
  let q₃ := A ^ 3 - a ^ 4 * f
  let g : ℂ → ℂ := fun z =>
    (q₀ + (z - r) * (q₁ + (z - r) * (q₂ + (z - r) * q₃))) / (2 + a * (z - r)) ^ 4
  have hg : DifferentiableOn ℂ g (closedBall r R) := by
    unfold g
    apply DifferentiableOn.div
    · fun_prop
    · fun_prop
    · exact fun z hz => pow_ne_zero _ (haway z hz)
  have he : g r = (5 * ((B - a * C) / 2) ^ 3 - 3 * ((B - a * C) / 2)) / 4 := by
    simp only [g, sub_self, zero_mul, mul_zero, add_zero, q₀, d, e, f]
    linear_combination -3 * (B - a * C) / 32 * hv
  rw [← he, ← principal_part r R hR d e f g hg]
  congr 1
  apply circleIntegral.integral_congr hR.le
  intro z hz
  have hn := sub_ne_zero.mpr (ne_of_mem_sphere hz hR.ne')
  have hw := haway z (sphere_subset_closedBall hz)
  simp only [g, smul_eq_mul, show (-4 : ℤ) = -↑(4 : ℕ) by decide,
    show (-3 : ℤ) = -↑(3 : ℕ) by decide, show (-2 : ℤ) = -↑(2 : ℕ) by decide,
    zpow_neg, zpow_natCast]
  generalize z - r = t at hn hw ⊢
  generalize hs : 2 + a * t = w at hw ⊢
  field_simp [hw, hn]
  subst w
  simp only [q₀, q₁, q₂, q₃, d, e, f]
  ring

/-- The fourth-order pole gives exactly half the cubic Legendre kernel.
Here r is the root with derivative 2. The condition on R excludes the
second pole from the closed disc. No interchange of a series and an
integral is used. -/
theorem legendre_contour (u v : Fin 3 → ℂ) (hv : v ⬝ᵥ v = 1)
    (r : ℂ) (hr : axisQuad u r = 0) (hd : 2 * quadA u * r + quadB u = 2)
    (R : ℝ) (hR : 0 < R) (haway : ∀ z ∈ closedBall r R, 2 + quadA u * (z - r) ≠ 0) :
    2 * ((2 * π * I)⁻¹ * (∮ z in C(r, R), axisQuad v z ^ 3 / axisQuad u z ^ 4)) =
      (5 * (u ⬝ᵥ v) ^ 3 - 3 * (u ⬝ᵥ v)) / 2 := by
  let B := 2 * quadA v * r + quadB v
  let C := axisQuad v r
  have hpolar : quadB u * quadB v - 2 * (quadA u * quadC v + quadA v * quadC u) =
      4 * (u ⬝ᵥ v) := by
    simp [quadA, quadB, quadC, dotProduct, Fin.sum_univ_succ]
    linear_combination -4 * u 1 * v 1 * Complex.I_sq
  have he : (B - quadA u * C) / 2 = u ⬝ᵥ v := by
    simp only [B, C, axisQuad] at hr ⊢
    linear_combination hpolar / 4 - (2 * quadA v * r + quadB v) / 4 * hd + quadA v / 2 * hr
  have hdv : B ^ 2 - 4 * quadA v * C = 4 := by
    have hh := axisQuad_discriminant v
    rw [hv, mul_one] at hh
    simp only [B, C, axisQuad]
    linear_combination hh
  have hu (z : ℂ) : axisQuad u z = (z - r) * (2 + quadA u * (z - r)) := by
    unfold axisQuad at hr ⊢
    linear_combination hr + (z - r) * hd
  have hw (z : ℂ) : axisQuad v z = quadA v * (z - r) ^ 2 + B * (z - r) + C := by
    simp only [B, C, axisQuad]
    ring
  simp_rw [hu, hw]
  rw [translated_residue _ _ _ _ r R hR haway hdv, he]
  ring

/-- On the harmonic projection of a pure cube the integral is five
quarters of evaluation. -/
theorem contour_evaluation (u v : Fin 3 → ℂ) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (r : ℂ) (hr : axisQuad u r = 0) (hd : 2 * quadA u * r + quadB u = 2)
    (R : ℝ) (hR : 0 < R) (haway : ∀ z ∈ closedBall r R, 2 + quadA u * (z - r) ≠ 0) :
    (2 * π * I)⁻¹ * (∮ z in C(r, R), axisQuad v z ^ 3 / axisQuad u z ^ 4) =
      5 / 4 * ((v ⬝ᵥ u) ^ 3 - 3 / 5 * (v ⬝ᵥ v) * (v ⬝ᵥ u) * (u ⬝ᵥ u)) := by
  rw [hu, hv, dotProduct_comm v u]
  linear_combination legendre_contour u v hv r hr hd R hR haway / 2

section Series

open PowerSeries

/-- The constant term fixes the positive branch formally. Comparing the
first three coefficients gives the linear, quadratic and cubic Legendre
polynomials without any choice of complex square-root function. -/
theorem inverse_sqrt_coefficients (t : ℂ) (G : PowerSeries ℂ)
    (h0 : coeff 0 G = 1) (hg : G ^ 2 * (1 - C (2 * t) * X + X ^ 2) = 1) :
    coeff 1 G = t ∧ coeff 2 G = (3 * t ^ 2 - 1) / 2 ∧
      coeff 3 G = (5 * t ^ 3 - 3 * t) / 2 := by
  have h1 := congrArg (coeff 1) hg
  have h2 := congrArg (coeff 2) hg
  have h3 := congrArg (coeff 3) hg
  rw [sq G] at h1 h2 h3
  norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, coeff_X_pow, coeff_X, coeff_C, coeff_one, h0] at h1 h2 h3
  have he1 : coeff 1 G = t := by linear_combination h1 / 2
  rw [he1] at h2 h3
  have he2 : coeff 2 G = (3 * t ^ 2 - 1) / 2 := by linear_combination h2 / 2
  rw [he2] at h3
  refine ⟨he1, he2, ?_⟩
  linear_combination h3 / 2

end Series

end

end TwoIcosahedra
