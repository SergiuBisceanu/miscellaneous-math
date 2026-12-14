import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # The Bolza harmonic comparison

A nonnegative radial function with the Bolza second and fourth moments has
mean in `[√3/2,1]`. The secant of the inverse fourth power on this interval
bounds the polar volume of the harmonic-cost ball.
-/

noncomputable section

open MeasureTheory Set

namespace StableBall

variable {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]

/-- The two moments of `√(1+p)` follow from a centered projection of variance `1/3`. -/
theorem bolza_projection_moments (μ : Measure X) [IsProbabilityMeasure μ] {p : X → ℝ}
    (hp : ∀ᵐ x ∂μ, -1 ≤ p x) (hi : Integrable p μ)
    (hi₂ : Integrable (fun x => p x ^ 2) μ)
    (h₁ : ∫ x, p x ∂μ = 0) (h₂ : ∫ x, p x ^ 2 ∂μ = 1/3) :
    (∫ x, Real.sqrt (1 + p x) ^ 2 ∂μ) = 1 ∧
      (∫ x, Real.sqrt (1 + p x) ^ 4 ∂μ) = 4/3 := by
  have hsq : ∀ᵐ x ∂μ, Real.sqrt (1 + p x) ^ 2 = 1 + p x := by
    filter_upwards [hp] with x hx using Real.sq_sqrt (by linarith)
  constructor
  · rw [integral_congr_ae hsq, integral_add (integrable_const _) hi, h₁]
    simp
  · have hfour : ∀ᵐ x ∂μ, Real.sqrt (1 + p x) ^ 4 = 1 + 2*p x + p x ^ 2 := by
      filter_upwards [hsq] with x hx
      rw [show (4:ℕ) = 2*2 by decide, pow_mul, hx]
      ring
    have hlin : Integrable (fun x => 1+2*p x) μ := (integrable_const _).add (hi.const_mul 2)
    rw [integral_congr_ae hfour, integral_add hlin hi₂,
      integral_add (integrable_const _) (hi.const_mul 2), integral_const_mul, h₁, h₂]
    norm_num

/-- A unit projection of a centered vector of covariance `I/3` has the
scalar moments used in `bolza_projection_moments`. -/
theorem bolza_isotropic_projection (μ : Measure X) (v : Fin 3 → X → ℝ) (s : Fin 3 → ℝ)
    (hs : ∑ i, s i ^ 2 = 1) (hi : ∀ i, Integrable (v i) μ)
    (hi₂ : ∀ i j, Integrable (fun x => v i x * v j x) μ)
    (hmean : ∀ i, ∫ x, v i x ∂μ = 0)
    (hcov : ∀ i j, (∫ x, v i x * v j x ∂μ) = if i = j then 1/3 else 0) :
    (∫ x, ∑ i, s i * v i x ∂μ) = 0 ∧
      (∫ x, (∑ i, s i * v i x) ^ 2 ∂μ) = 1/3 := by
  let q := fun i j x => (s i * s j) * (v i x * v j x)
  have hq (i j) : Integrable (q i j) μ := (hi₂ i j).const_mul _
  have hex (x : X) : (∑ i, s i * v i x)^2 = ∑ i, ∑ j, q i j x := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [q]
    ring
  constructor
  · rw [integral_finset_sum _ (fun i _ => (hi i).const_mul (s i))]
    simp [integral_const_mul, hmean]
  · simp_rw [hex]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hq i j))]
    simp_rw [integral_finset_sum _ (fun j _ => hq _ j)]
    simp [q, integral_const_mul, hcov, mul_ite, ← sq, ← Finset.sum_mul, hs]

/-- The interpolation inequality at the Bolza moments. The polynomial
`u(u−1)²(u+2)` gives the lower bound without fractional powers in the integral. -/
theorem bolza_mean_interval (μ : Measure X) [IsProbabilityMeasure μ] {r : X → ℝ}
    (hr : ∀ᵐ x ∂μ, 0 ≤ r x) (hi : Integrable r μ)
    (hi₂ : Integrable (fun x => r x ^ 2) μ) (hi₄ : Integrable (fun x => r x ^ 4) μ)
    (h₂ : ∫ x, r x ^ 2 ∂μ = 1) (h₄ : ∫ x, r x ^ 4 ∂μ = 4/3) :
    (∫ x, r x ∂μ) ∈ Icc (Real.sqrt 3 / 2) 1 := by
  let a := Real.sqrt 3 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₂ : a ^ 2 = 3/4 := by dsimp [a]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ha₄ : a ^ 4 = 9/16 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, ha₂]; norm_num
  constructor
  · have h := integral_mono_ae (hi₂.const_mul (3*a^2)) ((hi₄.const_mul (a^4)).add
        (hi.const_mul (2*a))) (show ∀ᵐ x ∂μ, 3*a^2*r x^2 ≤ a^4*r x^4 + 2*a*r x by
          filter_upwards [hr] with x hx
          have hx' : 0 ≤ a * r x := mul_nonneg ha.le hx
          nlinarith only [mul_nonneg (mul_nonneg hx' (sq_nonneg (a*r x-1)))
            (by linarith : 0 ≤ a*r x+2)])
    change (∫ x, 3*a^2*r x^2 ∂μ) ≤ ∫ x, a^4*r x^4 + 2*a*r x ∂μ at h
    rw [integral_add (hi₄.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, h₂, h₄, ha₄, ha₂] at h
    change a ≤ _
    apply le_of_mul_le_mul_left (a := 2*a) _ (by positivity)
    nlinarith only [h, ha₂]
  · have h := integral_mono_ae (hi.const_mul 2) ((integrable_const (1:ℝ)).add hi₂)
        (Filter.Eventually.of_forall (fun x => (show 2*r x ≤ 1 + r x^2 by nlinarith [sq_nonneg (r x-1)])))
    change (∫ x, 2*r x ∂μ) ≤ ∫ x, 1 + r x^2 ∂μ at h
    rw [integral_add (integrable_const _) hi₂, integral_const_mul, h₂] at h
    simp at h
    linarith

private theorem bolza_secant {u : ℝ} (hu : u ∈ Icc (Real.sqrt 3/2) 1) :
    1/u^4 ≤ 1 + ((7/9)/(1-Real.sqrt 3/2))*(1-u) := by
  let a := Real.sqrt 3/2
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a < 1 := by
    change Real.sqrt 3/2 < 1
    have := (Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)).mpr (by norm_num : (3:ℝ) < 2^2)
    linarith
  have hden := sub_pos.mpr ha₁
  let v := (1-u)/(1-a)
  let w := (u-a)/(1-a)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hu.2) hden.le
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hu.1) hden.le
  have hvw : v + w = 1 := by dsimp [v,w]; field_simp; ring
  have hu' : v*a + w = u := by dsimp [v,w]; field_simp; ring
  have h := (convexOn_zpow (-4 : ℤ) (𝕜 := ℝ)).2 (x := a) (y := 1) ha
    (by norm_num : (0:ℝ) < 1) hv hw hvw
  simp only [smul_eq_mul, one_zpow, mul_one, hu'] at h
  have ha₄ : a^4 = 9/16 := by
    dsimp [a]
    rw [div_pow, show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have powRule (q : ℝ) : q ^ (-4:ℤ) = (q ^ (4:ℕ))⁻¹ := by
    rw [show (-4:ℤ) = -((4:ℕ):ℤ) by decide, zpow_neg, zpow_natCast]
  rw [powRule, powRule, ha₄] at h
  norm_num at h
  change 1/u^4 ≤ 1 + ((7/9)/(1-a))*(1-u)
  change (u^4)⁻¹ ≤ v * (16/9) + w at h
  rw [one_div]
  calc
    _ ≤ v*(16/9)+w := h
    _ = 1 + ((7/9)/(1-a))*(1-u) := by dsimp [v,w]; field_simp; ring

/-- The polar mean is bounded by the secant joining the two endpoint costs. -/
theorem bolza_polar_secant (ν : Measure S) [IsProbabilityMeasure ν] {H : S → ℝ}
    (hrange : ∀ s, H s ∈ Icc (Real.sqrt 3/2) 1) (hiH : Integrable H ν)
    (hmean : (∫ s, H s ∂ν) = 2*Real.sqrt 2/3) :
    (∫ s, 1/(H s)^4 ∂ν) ≤ 1 + ((7/9)/(1-Real.sqrt 3/2))*(1-2*Real.sqrt 2/3) := by
  let k := (7/9)/(1-Real.sqrt 3/2)
  have hsec (s : S) : 1/(H s)^4 ≤ 1+k*(1-H s) := bolza_secant (hrange s)
  have hsub : Integrable (fun s => 1 - H s) ν := (integrable_const _).sub hiH
  have hupper : Integrable (fun s => 1+k*(1-H s)) ν := (integrable_const _).add (hsub.const_mul k)
  have hmeas : AEStronglyMeasurable H ν := hiH.aestronglyMeasurable
  have hinv : Integrable (fun s => 1/(H s)^4) ν := by
    apply hupper.mono' ((aemeasurable_const.div (hmeas.aemeasurable.pow_const (4:ℕ))).aestronglyMeasurable)
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hsec s
  have h := integral_mono hinv hupper hsec
  change (∫ s, 1/(H s)^4 ∂ν) ≤ ∫ s, 1+k*(1-H s) ∂ν at h
  rw [integral_add (integrable_const _) (hsub.const_mul k), integral_const_mul,
    integral_sub (integrable_const _) hiH, hmean] at h
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at h
  exact h

/-- The averaged inverse fourth power of the harmonic cost, with no geometric
hypotheses beyond its two radial moments and its spherical mean. -/
theorem bolza_harmonic_polar_bound (μ : Measure X) (ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (r : S → X → ℝ)
    (hr : ∀ s, ∀ᵐ x ∂μ, 0 ≤ r s x) (hi : ∀ s, Integrable (r s) μ)
    (hi₂ : ∀ s, Integrable (fun x => r s x ^ 2) μ)
    (hi₄ : ∀ s, Integrable (fun x => r s x ^ 4) μ)
    (h₂ : ∀ s, ∫ x, r s x ^ 2 ∂μ = 1) (h₄ : ∀ s, ∫ x, r s x ^ 4 ∂μ = 4/3)
    (hiH : Integrable (fun s => ∫ x, r s x ∂μ) ν)
    (hmean : (∫ s, ∫ x, r s x ∂μ ∂ν) = 2*Real.sqrt 2/3) :
    (∫ s, 1/(∫ x, r s x ∂μ)^4 ∂ν) < 1.33202 ∧ (1.33202 : ℝ) < 4/3 := by
  have h := bolza_polar_secant ν
    (fun s => bolza_mean_interval μ (hr s) (hi s) (hi₂ s) (hi₄ s) (h₂ s) (h₄ s)) hiH hmean
  constructor
  · apply lt_of_le_of_lt h
    have h₃ : Real.sqrt 3 < 1.732051 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h₂' : 1.4142135 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hpos : 0 < 1 - Real.sqrt 3/2 := by linarith
    rw [div_mul_eq_mul_div, ← lt_sub_iff_add_lt', div_lt_iff₀ hpos]
    linarith
  · norm_num

end StableBall
