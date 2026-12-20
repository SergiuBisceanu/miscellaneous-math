import Pseudo.Base

/-! The Fourier coefficients of the sine kernel.

Expanding the kernel geometrically reduces the coefficient calculation to
sine orthogonality.  The remaining moment of the weight is evaluated by
integrating the powers in its definition in the opposite order.
-/

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Pseudo

private lemma kernel_series {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    HasSum (fun j : ℕ => r ^ j * sin (((j : ℝ) + 1) * t)) (K r t) := by
  let z := Complex.exp (t * Complex.I)
  have hz : ‖(r : ℂ) * z‖ < 1 := by
    simpa [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1] using hr.2
  have hs := Complex.imCLM.hasSum ((hasSum_geometric_of_norm_lt_one hz).mul_left z)
  have hterm (j : ℕ) :
      Complex.imCLM (z * ((r : ℂ) * z) ^ j) = r ^ j * sin (((j : ℝ) + 1) * t) := by
    change (z * ((r : ℂ) * z) ^ j).im = _
    rw [mul_pow, mul_left_comm, ← pow_succ', ← Complex.ofReal_pow]
    have hj : z ^ (j+1) = Complex.exp ((((j : ℝ) + 1) * t : ℝ) * Complex.I) := by
      unfold z
      rw [← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_add]
      push_cast
      congr 1
      ring
    rw [hj, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]
    ring
  have hval : Complex.imCLM (z * (1 - (r : ℂ) * z)⁻¹) = K r t := by
    change (z * (1 - (r : ℂ) * z)⁻¹).im = _
    rw [← div_eq_mul_inv, Complex.div_im, ← sub_div, Complex.normSq_apply]
    simp only [z, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.sub_im, Complex.one_im, Complex.mul_im]
    unfold K
    congr 1
    · ring
    · linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
  simpa only [hterm, hval] using hs

private lemma cos_integral_zero (m : ℝ) (hm : m ≠ 0) (hp : sin (m * π) = 0) :
    ∫ t in (0 : ℝ)..π, cos (m * t) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left cos hm, integral_cos]
  simp [hp]

private lemma sine_orthogonality (j n : ℕ) :
    (∫ t in Ioo 0 π, sin (((j : ℝ) + 1) * t) * sin (((n : ℝ) + 1) * t)) =
      if j = n then π / 2 else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le pi_pos.le]
  have hid (t : ℝ) :
      sin (((j : ℝ) + 1) * t) * sin (((n : ℝ) + 1) * t) =
       (cos ((((j : ℝ) + 1) - (n + 1)) * t) - cos ((((j : ℝ) + 1) + (n + 1)) * t)) / 2 := by
    rw [sub_mul, add_mul ((j : ℝ) + 1), Real.cos_sub, Real.cos_add]
    ring
  have hi : ∀ a : ℝ, IntervalIntegrable (fun t => cos (a * t)) volume 0 π :=
    fun a => Continuous.intervalIntegrable (by fun_prop) _ _
  have hp := cos_integral_zero (((j : ℝ) + 1) + (n + 1)) (by positivity)
    (by simpa only [Nat.cast_add, Nat.cast_one] using Real.sin_nat_mul_pi (j+1+(n+1)))
  simp_rw [hid]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hi _) (hi _), hp]
  by_cases h : j = n
  · subst n
    simp
  · have hn := cos_integral_zero (((j : ℝ) + 1) - (n + 1))
      (sub_ne_zero.mpr (by exact_mod_cast (show j+1 ≠ n+1 from by omega)))
      (by simpa only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
        using Real.sin_int_mul_pi (((j : ℤ)+1) - (n+1)))
    rw [hn]
    simp [h]

private lemma kernel_coefficient {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    (∫ t in Ioo 0 π, K r t * sin (((n : ℝ) + 1) * t)) = r ^ n * (π / 2) := by
  let f (j : ℕ) (t : ℝ) :=
    r ^ j * sin (((j : ℝ) + 1) * t) * sin (((n : ℝ) + 1) * t)
  have hf (j : ℕ) : IntegrableOn (f j) (Ioo 0 π) := by
    have hc : Continuous (f j) := by unfold f; fun_prop
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hsum : Summable (fun j => ∫ t in Ioo 0 π, ‖f j t‖) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg (fun _ => norm_nonneg _))
      (f := fun j => π * r ^ j) ?_ ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left π)
    intro j
    calc
      _ ≤ ∫ _t in Ioo 0 π, r ^ j := by
        apply integral_mono (hf j).norm (integrable_const _)
        intro t
        dsimp only [f]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr.1.le j)]
        exact le_trans (mul_le_of_le_one_right (mul_nonneg (pow_nonneg hr.1.le _) (abs_nonneg _))
          (abs_sin_le_one _)) (mul_le_of_le_one_right (pow_nonneg hr.1.le _) (abs_sin_le_one _))
      _ = π * r ^ j := by rw [setIntegral_const, volume_real_Ioo, sub_zero, max_eq_left pi_pos.le, smul_eq_mul]
  have hseries (t : ℝ) : K r t * sin (((n : ℝ) + 1) * t) = ∑' j, f j t :=
    ((kernel_series hr t).mul_right _).tsum_eq.symm
  have hterm (j : ℕ) : (∫ t in Ioo 0 π, f j t) = r ^ j * (if j = n then π / 2 else 0) := by
    simp only [f, mul_assoc]
    rw [integral_const_mul, sine_orthogonality]
  simp_rw [hseries]
  rw [← integral_tsum_of_summable_integral_norm hf hsum, tsum_eq_single n]
  · simp [hterm]
  · intro j hj
    simp [hterm, hj]

/-- A known majorant on an open rectangle suffices for swapping integrals. -/
private lemma swap_bounded {a b C : ℝ} (f : ℝ → ℝ → ℝ)
    (hf : Measurable (Function.uncurry f))
    (hbound : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 b, |f x y| ≤ C) :
    (∫ x in Ioo 0 a, ∫ y in Ioo 0 b, f x y) = (∫ y in Ioo 0 b, ∫ x in Ioo 0 a, f x y) := by
  apply integral_integral_swap
  refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  rw [Real.norm_eq_abs]
  exact hbound _ hp.1 _ hp.2

lemma weight_real_moment {n : ℝ} (hn : 0 ≤ n) :
    (∫ r in Ioo (0 : ℝ) 1, weight r * r ^ n) = log (n + 2) - log (n + 1) := by
  let f (r u : ℝ) := r ^ u * r ^ n
  have hf : Measurable (Function.uncurry f) :=
    (measurable_fst.pow measurable_snd).mul (measurable_fst.pow_const n)
  have hb (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      |f r u| ≤ 1 := by
    rw [show f r u = r ^ (u + n) by rw [rpow_add hr.1],
      abs_of_nonneg (Real.rpow_nonneg hr.1.le _)]
    exact rpow_le_one hr.1.le hr.2.le (add_nonneg hu.1.le hn)
  have hi (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      (∫ r in Ioo (0 : ℝ) 1, f r u) = 1 / (u + (n + 1)) := by
    have hp : 0 < u + n + 1 := by linarith [hu.1, hn]
    calc
      _ = ∫ r in Ioo (0 : ℝ) 1, r ^ (u + n) := by
        refine setIntegral_congr_fun measurableSet_Ioo ?_
        intro r hr
        simp only [f, rpow_add hr.1]
      _ = _ := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow hp.ne', sub_zero, add_assoc]
  calc
    _ = ∫ r in Ioo (0 : ℝ) 1, ∫ u in Ioo (0 : ℝ) 1, f r u := by
      simp only [f, integral_mul_const, weight]
    _ = ∫ u in Ioo (0 : ℝ) 1, ∫ r in Ioo (0 : ℝ) 1, f r u := swap_bounded f hf hb
    _ = ∫ u in Ioo (0 : ℝ) 1, 1 / (u + (n + 1)) :=
      setIntegral_congr_fun measurableSet_Ioo hi
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_add_right (fun v => 1 / v), zero_add,
        show 1 + (n + 1) = n + 2 by ring, integral_one_div_of_pos (by positivity) (by positivity),
        log_div (by positivity) (by positivity)]

theorem weight_moment (n : ℕ) :
    (∫ r in Ioo (0 : ℝ) 1, weight r * r ^ n) = log ((n : ℝ) + 2) - log ((n : ℝ) + 1) := by
  simpa only [rpow_natCast] using weight_real_moment (Nat.cast_nonneg (α := ℝ) n)

private lemma abs_sine_multiple (n : ℕ) {t : ℝ} (ht : 0 ≤ sin t) :
    |sin ((n : ℝ) * t)| ≤ n * sin t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ht, add_mul, one_mul]
    exact add_le_add (le_trans (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)) ih)
      (mul_le_of_le_one_left ht (abs_cos_le_one _))

variable {w : ℝ → ℝ}

/-- The extra sine cancels the corner singularity, so Fubini only needs
a bounded integrand on the product of two finite intervals. -/
private lemma kernel_bound (a : Admissible w) (n : ℕ) {t r : ℝ} (ht : t ∈ Ioo 0 π) (hr : r ∈ Ioo (0 : ℝ) 1) :
    |w r * K r t * sin (((n : ℝ) + 1) * t)| ≤ (n : ℝ) + 1 := by
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hd : sin t ^ 2 ≤ 1 - 2 * r * cos t + r ^ 2 := by
    nlinarith [sq_nonneg (r - cos t), Real.sin_sq_add_cos_sq t]
  have hp := lt_of_lt_of_le (pow_pos hs 2) hd
  have hn := abs_sine_multiple (n + 1) hs.le
  rw [Nat.cast_add, Nat.cast_one] at hn
  rw [mul_assoc, abs_mul]
  have hw : |w r| ≤ 1 := by rw [abs_of_nonneg (a.bounds hr).1]; exact (a.bounds hr).2
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hw) ?_
  unfold K
  rw [abs_mul, abs_div, abs_of_pos hp, abs_of_pos hs, div_mul_eq_mul_div, div_le_iff₀ hp]
  calc
    _ ≤ sin t * (((n : ℝ) + 1) * sin t) := mul_le_mul_of_nonneg_left hn hs.le
    _ = ((n : ℝ) + 1) * sin t ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

/-- The sine coefficients of S are the power moments of the weight. -/
theorem Admissible.fourier (a : Admissible w) (n : ℕ) :
    2 / π * (∫ t in Ioo 0 π, S w t * sin (((n : ℝ) + 1) * t)) =
      ∫ r in Ioo (0 : ℝ) 1, w r * r ^ n := by
  let f (t r : ℝ) := w r * K r t * sin (((n : ℝ) + 1) * t)
  have hw := a.meas
  have hf : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f K
    fun_prop
  have hs : (∫ t in Ioo 0 π, S w t * sin (((n : ℝ) + 1) * t)) =
      (∫ r in Ioo (0 : ℝ) 1, w r * r ^ n) * (π / 2) := by
    calc
      _ = ∫ t in Ioo 0 π, ∫ r in Ioo (0 : ℝ) 1, f t r := by
        simp only [S, f, integral_mul_const]
      _ = ∫ r in Ioo (0 : ℝ) 1, ∫ t in Ioo 0 π, f t r :=
        swap_bounded f hf (fun _ ht _ hr => kernel_bound a n ht hr)
      _ = _ := by
        rw [← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Ioo ?_
        intro r hr
        simp only [f, mul_assoc]
        rw [integral_const_mul, kernel_coefficient hr n]
  rw [hs]
  field_simp [Real.pi_ne_zero]

end Pseudo
