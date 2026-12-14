import StableBall.PhaseCircle
import StableBall.PhaseModes
import StableBall.ScalarMoments
import StableBall.SpectralChange
import StableBall.Cap

/-! Weighted phase estimates for the genus-two stable ball.  All finite decimals in the
paper are represented by rational numbers here. -/

namespace StableBall

open MeasureTheory
open scoped ENNReal NNReal Topology

private theorem abs_sin_frequency (n : ℕ) (θ : ℝ) :
    |Real.sin (n*θ)| ≤ n * |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    calc _ ≤ |Real.sin (n*θ) * Real.cos θ| + |Real.cos (n*θ) * Real.sin θ| := abs_add_le ..
         _ ≤ |Real.sin (n*θ)| * 1 + 1 * |Real.sin θ| := by
           rw [abs_mul, abs_mul]; gcongr <;> apply Real.abs_cos_le_one
         _ ≤ _ := by linarith

/-- The nonnegative great-circle cosine coefficients give the uniform, second-order
estimate at either pole. Here the coefficients include the factor `1 / (j(j+1))`. -/
theorem phase_even_kernel (θ : ℝ) (N : ℕ) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (moment : ∑ k ∈ Finset.range N, a k * (k:ℝ)^2 = 1/8) :
    |∑ k ∈ Finset.range N, a k * (1-Real.cos (2*(k*θ)))| ≤ Real.sin θ ^ 2 / 4 := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (sub_nonneg.mpr (Real.cos_le_one _)))]
  calc _ ≤ ∑ k ∈ Finset.range N, (a k*(k:ℝ)^2)*(2*Real.sin θ^2) := by
          apply Finset.sum_le_sum; intro k _
          rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (ha k)
          have h := mul_self_le_mul_self (abs_nonneg _) (abs_sin_frequency k θ)
          rw [← sq, sq_abs, ← sq, mul_pow, sq_abs] at h
          rw [Real.cos_two_mul]; nlinarith only [Real.sin_sq_add_cos_sq (k*θ), h]
       _ = _ := by rw [← Finset.sum_mul, moment]; ring

/-- The nonconstant Legendre tail, with its coefficients normalized by the square
root of the Dirichlet energy weight `(2j+1)j(j+1)`. -/
structure PhaseSpectrum (F t h₂ w₂ Dh Dw : ℝ) where
  H : ℕ → ℝ
  W : ℕ → ℝ
  kernel : ℕ → ℝ
  angle : ℝ
  t_eq : Real.sin angle ^ 2 = t
  frequencies : ℕ → ℕ
  cosineWeight : ℕ → ℕ → ℝ
  positive_modes : ∀ j k, 0 ≤ cosineWeight j k
  second_moment : ∀ j, ∑ k ∈ Finset.range (frequencies j), cosineWeight j k * (k:ℝ)^2 = 1/8
  kernel_eq : ∀ j, kernel j = -∑ k ∈ Finset.range (frequencies j),
    cosineWeight j k * (1-Real.cos (2*(k*angle)))
  h_bessel : ∀ N, ∑ j ∈ Finset.range N, H j ^ 2 ≤ Dh - 30*h₂^2
  w_bessel : ∀ N, ∑ j ∈ Finset.range N, W j ^ 2 ≤ Dw - 30*w₂^2
  addition : HasSum (fun j => H j * W j * kernel j) (F - 4/3 + 15/2*h₂*w₂*t)

/-- Weighted Cauchy--Schwarz controls the entire tail of the spherical convolution. -/
theorem phase_legendre_tail {F t h₂ w₂ Dh Dw : ℝ} (S : PhaseSpectrum F t h₂ w₂ Dh Dw)
    (ht : 0 ≤ t) : |F - 4/3 + 15/2*h₂*w₂*t| ≤
      t/4 * Real.sqrt ((Dh-30*h₂^2)*(Dw-30*w₂^2)) := by
  have hk (j : ℕ) : |S.kernel j| ≤ t/4 := by
    rw [S.kernel_eq j, abs_neg]
    refine (phase_even_kernel S.angle (S.frequencies j) (S.cosineWeight j)
      (S.positive_modes j) (S.second_moment j)).trans_eq ?_
    exact congrArg (fun z : ℝ => z/4) S.t_eq
  have hD : 0 ≤ Dh-30*h₂^2 := by simpa using S.h_bessel 0
  have h₀ : 0 ≤ t/4 := by positivity
  apply le_of_tendsto' S.addition.tendsto_sum_nat.abs
  intro N
  calc
    |∑ j ∈ Finset.range N, S.H j*S.W j*S.kernel j| ≤
        ∑ j ∈ Finset.range N, |S.H j*S.W j*S.kernel j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range N, t/4*(|S.H j| * |S.W j|) := by
      apply Finset.sum_le_sum; intro j _
      rw [abs_mul, abs_mul, mul_comm (t/4)]
      exact mul_le_mul_of_nonneg_left (hk j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = t/4*∑ j ∈ Finset.range N, |S.H j| * |S.W j| := (Finset.mul_sum ..).symm
    _ ≤ t/4 * (Real.sqrt (∑ j ∈ Finset.range N, (S.H j)^2) *
        Real.sqrt (∑ j ∈ Finset.range N, (S.W j)^2)) := by
      apply mul_le_mul_of_nonneg_left _ h₀
      simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N)
        (fun j => |S.H j|) (fun j => |S.W j|)
    _ ≤ _ := by
      rw [Real.sqrt_mul hD]
      apply mul_le_mul_of_nonneg_left _ h₀
      exact mul_le_mul (Real.sqrt_le_sqrt (S.h_bessel N)) (Real.sqrt_le_sqrt (S.w_bessel N))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Four numerical moment enclosures and the even spherical expansion. We use
`t = 1 - λ²` throughout, so the two poles require no division or limiting argument. -/
structure ConvolutionData (F t : ℝ) where
  h₂ : ℝ
  w₂ : ℝ
  Dh : ℝ
  Dw : ℝ
  t_nonneg : 0 ≤ t
  t_le_one : t ≤ 1
  h₂_error : |h₂ + 80812/10000000| ≤ 2/1000000
  w₂_error : |w₂ + 239277/10000000| ≤ 2/1000000
  Dh_error : |Dh - 429287248/100000000000| ≤ 2/1000000
  Dw_error : |Dw - 17847999279/100000000000| ≤ 2/1000000
  spectrum : PhaseSpectrum F t h₂ w₂ Dh Dw

/-- Propagate the four moment enclosures through the convolution remainder. -/
theorem phase_convolution {F t : ℝ} (D : ConvolutionData F t) :
    1326/1000 ≤ F ∧ F ≤ 4/3 + (35/10000)*t ∧
      F^2 ≤ (4/3:ℝ)^2 + (94/10000)*t := by
  obtain ⟨hl,hu⟩ := abs_le.mp D.h₂_error
  obtain ⟨wl,wu⟩ := abs_le.mp D.w₂_error
  have h₀ : 0 ≤ -D.h₂ := by linarith
  have w₀ : 0 ≤ -D.w₂ := by linarith
  have hh : (80792/10000000:ℝ) ≤ -D.h₂ := by linarith
  have hw : (239257/10000000:ℝ) ≤ -D.w₂ := by linarith
  have hh' : -D.h₂ ≤ (80832/10000000:ℝ) := by linarith
  have hw' : -D.w₂ ≤ (239297/10000000:ℝ) := by linarith
  have a : D.Dh-30*D.h₂^2 ≤ 234/100000 := by
    nlinarith [(abs_le.mp D.Dh_error).2, mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 80792/10000000) hh]
  have b : D.Dw-30*D.w₂^2 ≤ 1614/10000 := by
    nlinarith [(abs_le.mp D.Dw_error).2, mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 239257/10000000) hw]
  have rad := mul_le_mul a b (by simpa using D.spectrum.w_bessel 0) (by norm_num : (0:ℝ) ≤ 234/100000)
  have root : Real.sqrt ((D.Dh-30*D.h₂^2)*(D.Dw-30*D.w₂^2)) ≤ 195/10000 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by linarith⟩
  have prodLo : (193/1000000:ℝ) ≤ D.h₂*D.w₂ := by
    nlinarith [mul_le_mul hh hw (by norm_num : (0:ℝ) ≤ 239257/10000000) h₀]
  have prodHi : D.h₂*D.w₂ ≤ 194/1000000 := by
    nlinarith [mul_le_mul hh' hw' w₀ (by norm_num : (0:ℝ) ≤ 80832/10000000)]
  have err := (abs_le.mp ((phase_legendre_tail D.spectrum D.t_nonneg).trans (mul_le_mul_of_nonneg_left root
    (div_nonneg D.t_nonneg (by norm_num)))))
  have upper : F ≤ 4/3 + (35/10000)*t := by
    nlinarith [err.2, mul_le_mul_of_nonneg_right prodLo D.t_nonneg, D.t_nonneg]
  have lower : 1326/1000 ≤ F := by
    nlinarith [err.1, mul_le_mul_of_nonneg_right prodHi D.t_nonneg, D.t_le_one]
  refine ⟨lower, upper, ?_⟩
  have hs := mul_self_le_mul_self (by linarith : 0 ≤ F) upper
  nlinarith [mul_nonneg D.t_nonneg (sub_nonneg.mpr D.t_le_one), D.t_nonneg]

/-- Joint law of the two radial coordinates and the correction radius. No
independence between these three variables is assumed. -/
abbrev PhaseSample := ℝ × ℝ × ℝ

namespace PhaseSample

noncomputable def amplitude (x : PhaseSample) := capAmplitude x.1
def radius (x : PhaseSample) := x.2.1
noncomputable def polarWeight (x : PhaseSample) := capWeight x.2.2
noncomputable def excess (x : PhaseSample) := max (polarWeight x - 1562/1000) 0
noncomputable def averaged (mean : ℝ → ℝ) (x : PhaseSample) :=
  amplitude x * mean (radius x/amplitude x)

end PhaseSample

open PhaseSample

/-- Scalar moment inputs for a single surface point. `μ` is the pushforward of
spherical probability by (√t, |Q|, √(1−|y|)). -/
structure PhaseData (F F' t s : ℝ) where
  t_nonneg : 0 ≤ t
  t_le_one : t ≤ 1
  spectrum : PhaseSpectrum F t Spectral.h₂ Spectral.w₂ Spectral.Dh Spectral.Dw
  μ : Measure PhaseSample
  s_nonneg : 0 ≤ s
  nonnegative : ∀ᵐ x ∂μ, 0 < amplitude x ∧ 0 ≤ radius x ∧ 0 ≤ polarWeight x
  range : ∀ᵐ x ∂μ, (amplitude x)^2 ≤ 2*(1+7/50:ℝ)^2 ∧ (radius x)^2 ≤ 4*s
  weight_int : Integrable polarWeight μ
  excess_int : Integrable excess μ
  f₂_int : Integrable (fun x => amplitude x ^ 2) μ
  q₂_int : Integrable (fun x => radius x ^ 2) μ
  inverse_int : Integrable (fun x => radius x ^ 2 / amplitude x) μ
  excess_inv_int : Integrable (fun x => excess x / amplitude x) μ
  base_int : Integrable (fun x => polarWeight x * amplitude x) μ
  corrected_int : Integrable (fun x => polarWeight x * averaged phaseCircle x) μ
  base_mean : (∫ x, polarWeight x * amplitude x ∂μ) = F
  corrected_mean : (∫ x, polarWeight x * averaged phaseCircle x ∂μ) = F'
  weight_mean : (∫ x, polarWeight x ∂μ) = Spectral.mass
  amplitude_law : Measure.map Prod.fst μ = capRadialLaw
  polar_law : Measure.map (Prod.snd ∘ Prod.snd) μ = capRadialLaw
  q₂_mean : (∫ x, radius x ^ 2 ∂μ) = s
  modeWeight : Fin 4 → ℝ
  mode_nonneg : ∀ j, 0 ≤ modeWeight j
  mode_sum : ∑ j, modeWeight j = s
  inverse_modes : (∫ x, radius x ^ 2 / amplitude x ∂μ) = ∑ j, modeWeight j * phaseModeIntegral j

namespace PhaseData

variable {F F' t s : ℝ} (D : PhaseData F F' t s)

noncomputable def toConvolutionData : ConvolutionData F t :=
  ⟨Spectral.h₂, Spectral.w₂, Spectral.Dh, Spectral.Dw, D.t_nonneg, D.t_le_one,
    by rw [Spectral.h₂_eq]; exact Spectral.h₂_bounds,
    by rw [Spectral.w₂_eq]; exact Spectral.w₂_bounds,
    by rw [Spectral.Dh_eq]; exact Spectral.Dh_bounds,
    by rw [Spectral.Dw_eq]; exact Spectral.Dw_bounds, D.spectrum⟩

theorem weight_bound : (∫ x, polarWeight x ∂D.μ) ≤ 1456/1000 :=
  (D.weight_mean.trans Spectral.mass_eq).trans_le Spectral.mass_bounds

theorem f₂_bound : (∫ x, amplitude x ^ 2 ∂D.μ) ≤ 1 + (7/50:ℝ)^2/2 :=
  (cap_f₂ measurable_fst D.amplitude_law).le

theorem excess_bound : (∫ x, excess x ∂D.μ) ≤ 23/10000 := by
  have B := (cap_joint_bounds (measurable_snd.comp measurable_snd)
    measurable_fst D.polar_law D.amplitude_law).1
  norm_num [excess, polarWeight, Function.comp_def] at B ⊢
  exact B

theorem excess_inv_bound : (∫ x, excess x/amplitude x ∂D.μ) ≤ 6/100 := by
  have B := (cap_joint_bounds (measurable_snd.comp measurable_snd)
    measurable_fst D.polar_law D.amplitude_law).2
  norm_num [excess, amplitude, polarWeight, Function.comp_def] at B ⊢
  exact B

end PhaseData


theorem PhaseData.inverse_bound {F F' t s : ℝ} (D : PhaseData F F' t s) :
    (∫ x, radius x ^ 2 / amplitude x ∂D.μ) ≤ (274/100)*s := by
  rw [D.inverse_modes]
  calc _ ≤ ∑ j, D.modeWeight j * (274/100) := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (phaseModeIntegral_bound j) (D.mode_nonneg j)
       _ = _ := by rw [← Finset.sum_mul, D.mode_sum, mul_comm]

private theorem weight_le_excess (x : PhaseSample) : polarWeight x ≤ 1562/1000 + excess x := by
  have h := le_max_left (polarWeight x - (1562/1000:ℝ)) 0
  unfold excess
  linarith

private theorem scaled_circle (x : PhaseSample)
    (hf : 0 < amplitude x) (hr : 0 ≤ radius x) :
    0 ≤ averaged phaseCircle x ∧ averaged phaseCircle x ≤ amplitude x + (31/100)*(radius x^2/amplitude x) ∧
      (averaged phaseCircle x)^2 ≤ amplitude x^2 + radius x^2 := by
  let r := radius x/amplitude x
  have hr' : 0 ≤ r := div_nonneg hr hf.le
  have h₁ := mul_le_mul_of_nonneg_left (phaseCircle_estimates hr').1 hf.le
  have h₂ := mul_le_mul_of_nonneg_left (phaseCircle_estimates hr').2 (sq_nonneg (amplitude x))
  change 0 ≤ amplitude x * phaseCircle r ∧ amplitude x * phaseCircle r ≤ _ ∧ (amplitude x * phaseCircle r)^2 ≤ _
  refine ⟨mul_nonneg hf.le (phaseCircle_nonneg r), h₁.trans_eq ?_, ?_⟩
  · dsimp [r]; field_simp [ne_of_gt hf]
  · rw [mul_pow]
    refine h₂.trans_eq ?_
    dsimp [r]; field_simp [ne_of_gt hf]

/-- Integrate the circular majorant before squaring and apply the positive-part
polarWeight estimate only to the correction. -/
theorem phase_linear_bound {F F' t s : ℝ} (D : PhaseData F F' t s) :
    0 ≤ F' ∧ F' ≤ F + (31/100)*(452/100)*s := by
  have hs := D.s_nonneg
  have hh : ∀ᵐ x ∂D.μ, polarWeight x * averaged phaseCircle x ≤ polarWeight x * amplitude x +
      (31/100)*((1562/1000)*(radius x^2/amplitude x) + (4*s)*(excess x/amplitude x)) := by
    filter_upwards [D.nonnegative, D.range] with x hx hq
    have h := scaled_circle x hx.1 hx.2.1
    have hi : 0 ≤ radius x^2/amplitude x := div_nonneg (sq_nonneg _) hx.1.le
    have hG : 0 ≤ excess x := le_max_right _ 0
    have hcor := mul_le_mul_of_nonneg_right (weight_le_excess x) hi
    have htail := mul_le_mul_of_nonneg_left hq.2 (div_nonneg hG hx.1.le)
    have hid : excess x * (radius x ^ 2 / amplitude x) = (excess x/amplitude x)*(radius x^2) := by ring
    have hbase := mul_le_mul_of_nonneg_left h.2.1 hx.2.2
    linarith only [hbase, show polarWeight x*(radius x^2/amplitude x) ≤
      (1562/1000)*(radius x^2/amplitude x)+(4*s)*(excess x/amplitude x) by
        rw [add_mul] at hcor; rw [hid] at hcor; linarith only [hcor, htail]]
  have i₁ := D.inverse_int.const_mul (1562/1000:ℝ)
  have i₂ := D.excess_inv_int.const_mul (4*s)
  have h := integral_mono_ae D.corrected_int (D.base_int.add ((i₁.add i₂).const_mul (31/100:ℝ))) hh
  rw [integral_add' D.base_int ((i₁.add i₂).const_mul (31/100:ℝ)),
    D.base_mean, D.corrected_mean, integral_const_mul, integral_add' i₁ i₂,
    integral_const_mul, integral_const_mul] at h
  have hlo : 0 ≤ F' := by
    rw [← D.corrected_mean]; apply integral_nonneg_of_ae
    filter_upwards [D.nonnegative] with x hx
    exact mul_nonneg hx.2.2 (scaled_circle x hx.1 hx.2.1).1
  refine ⟨hlo, ?_⟩
  nlinarith only [h, D.inverse_bound, mul_le_mul_of_nonneg_left D.excess_inv_bound hs, hs]

/-- The large-correction estimate. Completing the square against the constant
`v = F'/1.456` is weighted Cauchy--Schwarz and does not divide by an unknown moment. -/
theorem phase_quadratic_bound {F F' t s : ℝ} (D : PhaseData F F' t s) :
    F'^2 ≤ (1456/1000)*(1584/1000 + (1572/1000)*s) := by
  let v : ℝ := F'/(1456/1000)
  let C : ℝ := 1562/1000
  let H : ℝ := 2*(1+7/50:ℝ)^2
  have hs := D.s_nonneg
  have hh : ∀ᵐ x ∂D.μ, (2*v)*(polarWeight x * averaged phaseCircle x) ≤
      v^2*polarWeight x + C*(amplitude x)^2 + C*(radius x)^2 + (H+4*s)*excess x := by
    filter_upwards [D.nonnegative, D.range] with x hx hq
    have h := (scaled_circle x hx.1 hx.2.1).2.2
    have hc : 2*v*averaged phaseCircle x ≤ v^2+amplitude x^2+radius x^2 := by
      nlinarith only [h, sq_nonneg (v-averaged phaseCircle x)]
    have h₀ := mul_le_mul_of_nonneg_left hc hx.2.2
    have h₁ := mul_le_mul_of_nonneg_right (weight_le_excess x) (add_nonneg (sq_nonneg (amplitude x)) (sq_nonneg (radius x)))
    have hG : 0 ≤ excess x := le_max_right _ 0
    have h₂ := mul_le_mul_of_nonneg_right (add_le_add hq.1 hq.2) hG
    dsimp [C,H]
    linarith only [h₀,h₁,h₂]
  have i₁ := D.weight_int.const_mul (v^2)
  have i₂ := D.f₂_int.const_mul C
  have i₃ := D.q₂_int.const_mul C
  have i₄ := D.excess_int.const_mul (H+4*s)
  have h := integral_mono_ae (D.corrected_int.const_mul (2*v)) (((i₁.add i₂).add i₃).add i₄) hh
  rw [integral_add' ((i₁.add i₂).add i₃) i₄, integral_add' (i₁.add i₂) i₃,
    integral_add' i₁ i₂, integral_const_mul, D.corrected_mean,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, D.q₂_mean] at h
  have ht := mul_le_mul_of_nonneg_left D.weight_bound (sq_nonneg v)
  have hG := mul_le_mul_of_nonneg_left D.excess_bound (show 0 ≤ H+4*s by dsimp [H]; positivity)
  dsimp [C,H,v] at h ht hG
  nlinarith only [h,ht,hG,D.f₂_bound,hs]

/-- The pointwise excess due to correcting the harmonic representative. The direct
circular bound has coefficient `0.31`; the sharper inverse-mode bound `4.52` and
the switch at `s = 0.273` give the endpoint coefficient `4.30`. -/
theorem phase_excess_bound {F F' t s : ℝ} (D : PhaseData F F' t s) :
    F'^2 ≤ F^2 + (43/10)*s := by
  obtain ⟨hl,hu,_⟩ := phase_convolution D.toConvolutionData
  have hs := D.s_nonneg
  by_cases h : s ≤ 273/1000
  · obtain ⟨hn,hb⟩ := phase_linear_bound D
    have sq := mul_self_le_mul_self hn hb
    have fu : F ≤ 134/100 := by linarith [D.t_le_one]
    nlinarith only [sq, mul_le_mul_of_nonneg_right h hs, mul_le_mul_of_nonneg_right fu hs, hs]
  · have hh := phase_quadratic_bound D
    have fl := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1326/1000) hl
    nlinarith only [hh, fl, lt_of_not_ge h]

/-- The scalar estimate used before integrating over the underlying surface. -/
theorem phase_pointwise {F F' t s : ℝ} (D : PhaseData F F' t s) :
    F'^2 ≤ (4/3:ℝ)^2 + (94/10000:ℝ)*t + (43/10:ℝ)*s :=
  (phase_excess_bound D).trans (add_le_add_right (phase_convolution D.toConvolutionData).2.2 _)

end StableBall
