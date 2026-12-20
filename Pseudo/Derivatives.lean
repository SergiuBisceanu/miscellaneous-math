import Pseudo.Base

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Pseudo

/-- The analytic facts about the sine weight used in differentiation and the
curvature argument. They are proved for the explicit kernel in Weight. -/
structure Shape (W : ℝ → ℝ) : Prop where
  bound : ∀ {t}, t ∈ Ioo (0:ℝ) π → 0 < S W t ∧ S W t ≤ (π-t)/2
  anti : StrictAntiOn (h W) (Ioo 0 π)
  left : Tendsto (h W) (𝓝[>] 0) (𝓝 (π/2))
  right : Tendsto (h W) (𝓝[<] π) (𝓝 0)
  smooth : ContDiffOn ℝ 1 (S W) (Ioo 0 π)

variable {W : ℝ → ℝ}

lemma qposI {t : ℝ} (ht : t ∈ Ioo 0 π) : 0 < q t := by
  have hp := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  unfold q
  nlinarith [Real.sin_sq_add_cos_sq t, Real.cos_le_one t]

lemma Shape.hc (s : Shape W) : ContDiffOn ℝ 1 (h W) (Ioo 0 π) := by
  unfold h
  exact ((show ContDiffOn ℝ 1 (fun t : ℝ => t^2) _ from by fun_prop).div
    (by unfold q; fun_prop) (fun _ ht => (qposI ht).ne')).mul s.smooth

lemma Shape.hb (s : Shape W) {t : ℝ} (ht : t ∈ Ioo 0 π) : |h W t| ≤ π/2 := by
  have hn : 0 < h W t := mul_pos (div_pos (sq_pos_of_pos ht.1) (qposI ht)) (s.bound ht).1
  rw [abs_of_pos hn]
  apply ge_of_tendsto s.left
  filter_upwards [Ioo_mem_nhdsGT ht.1] with u hu
  exact (s.anti ⟨hu.1, hu.2.trans ht.2⟩ ht hu.2).le

lemma dsin (x : ℝ) : |sin x - x| ≤ 2*x^2 := by
  rcases le_or_gt |x| 1 with hx|hx
  · have h₁ := Real.sin_bound hx
    have h₂ : |x^3 / 6| = |x|^3 / 6 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    have h₃ : |x| ^ 4 ≤ |x| ^ 2 := pow_le_pow_of_le_one (abs_nonneg _) hx (by decide)
    have h₄ : |x| ^ 3 ≤ |x| ^ 2 := pow_le_pow_of_le_one (abs_nonneg _) hx (by decide)
    have h₅ := abs_sub_le (sin x) (x-x^3/6) x
    rw [show x - x^3/6 - x = -(x^3/6) by ring, abs_neg, h₂] at h₅
    rw [sq_abs] at h₃ h₄
    linarith [sq_nonneg x]
  · have h₁ := abs_sub (sin x) x
    have h₂ := Real.abs_sin_le_abs (x := x)
    nlinarith [sq_abs x]

def dv (x t : ℝ) := (sin t - t * cos (x * t)) / t^2
def v (x t : ℝ) := (x * sin t - sin (x * t)) / t^2

lemma v_est (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 π) : |v x t| ≤ 2*|x|+2*x^2 := by
  rw [v, abs_div, abs_of_pos (sq_pos_of_pos ht.1), div_le_iff₀ (sq_pos_of_pos ht.1)]
  have he := abs_sub_le (x * sin t) (x * t) (sin (x*t))
  rw [← mul_sub, abs_mul, abs_sub_comm (x*t)] at he
  nlinarith [mul_le_mul_of_nonneg_left (dsin t) (abs_nonneg x), dsin (x*t)]

lemma dv_est (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 π) : |dv x t| ≤ 2+π*x^2/2 := by
  rw [dv, abs_div, abs_of_pos (sq_pos_of_pos ht.1), div_le_iff₀ (sq_pos_of_pos ht.1)]
  have he := abs_sub_le (sin t) t (t * cos (x*t))
  rw [show t - t * cos (x*t) = t * (1 - cos (x*t)) by ring, abs_mul,
    abs_of_pos ht.1, abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))] at he
  nlinarith [dsin t, mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x:=x*t)) ht.1.le,
    mul_le_mul_of_nonneg_right ht.2.le (sq_nonneg (x*t))]


lemma Shape.int_mul_h (s : Shape W) {f : ℝ → ℝ} {M : ℝ}
    (hc : ContinuousOn f (Ioo 0 π)) (hb : ∀ t ∈ Ioo 0 π, |f t| ≤ M) :
    IntegrableOn (fun t => f t * h W t) (Ioo 0 π) := by
  refine (integrableOn_const (C:=M*(π/2)) measure_Ioo_lt_top.ne).mono'
    ((hc.mul s.hc.continuousOn).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hb _ ht) (s.hb ht) (abs_nonneg _) ((abs_nonneg _).trans (hb _ ht))

lemma Shape.int_v (s : Shape W) (x : ℝ) :
    IntegrableOn (fun t => v x t * h W t) (Ioo 0 π) := by
  apply s.int_mul_h _ (M:=2*|x|+2*x^2) (fun _ ht => v_est _ ht)
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ ht => (sq_pos_of_pos ht.1).ne')

lemma Shape.int_dv (s : Shape W) (x : ℝ) :
    IntegrableOn (fun t => dv x t * h W t) (Ioo 0 π) := by
  apply s.int_mul_h _ (M:=2+π*x^2/2) (fun _ ht => dv_est _ ht)
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ ht => (sq_pos_of_pos ht.1).ne')

lemma Shape.int_sin (s : Shape W) (x : ℝ) :
    IntegrableOn (fun t => sin (x*t) * h W t) (Ioo 0 π) :=
  s.int_mul_h (M:=1) (by fun_prop) (fun _ _ => abs_sin_le_one _)

lemma vh (x t : ℝ) (ht : t ∈ Ioo 0 π) : v x t * h W t = wave x t * S W t := by
  unfold wave v h
  have hp := ht.1.ne'
  have hq := (qposI ht).ne'
  field_simp

lemma Shape.int_wave (s : Shape W) (x : ℝ) :
    IntegrableOn (fun t => wave x t * S W t) (Ioo 0 π) :=
  (s.int_v x).congr (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    exact vh x t ht)

def H₁ (W : ℝ → ℝ) (x : ℝ) := 2 / π * ∫ t in Ioo 0 π, dv x t * h W t
def H₂ (W : ℝ → ℝ) (x : ℝ) := 2 / π * ∫ t in Ioo 0 π, sin (x*t) * h W t

theorem Shape.deriv_H (s : Shape W) (x : ℝ) : HasDerivAt (H W) (H₁ W x) x := by
  have he : (H W) = fun y => 2 / π * ∫ t in Ioo 0 π, v y t * h W t := by
    funext y
    unfold H
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo (fun t ht => (vh (W:=W) y t ht).symm)
  rw [he]
  refine HasDerivAt.const_mul _ (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun y t => v y t * h W t) (F':=fun y t => dv y t * h W t)
    (bound:=fun _ => (2+π*(1+|x|)^2/2)*(π/2))
    zero_lt_one (.of_forall fun y => (s.int_v y).aestronglyMeasurable)
    (s.int_v x) (s.int_dv x).aestronglyMeasurable ?_
    (integrableOn_const measure_Ioo_lt_top.ne) ?_).2
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hu : |y| ≤ 1 + |x| := by linarith [abs_sub_abs_le_abs_sub y x]
    have hu' : y^2 ≤ (1+|x|)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((dv_est y ht).trans (by gcongr)) (s.hb ht) (abs_nonneg _) (by positivity)
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    intro y _
    apply HasDerivAt.mul_const
    unfold v dv
    apply HasDerivAt.div_const
    simpa only [one_mul, mul_comm (cos (y * t)) t] using (((hasDerivAt_id' y).mul_const (sin t)).sub
      ((hasDerivAt_id' y).mul_const t).sin)

theorem Shape.deriv_H₁ (s : Shape W) (x : ℝ) : HasDerivAt (H₁ W) (H₂ W x) x := by
  unfold H₁ H₂
  refine HasDerivAt.const_mul _ (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun y t => dv y t * h W t) (F':=fun y t => sin (y*t) * h W t)
    (bound:=fun _ => 1 * (π/2)) zero_lt_one
    (.of_forall fun y => (s.int_dv y).aestronglyMeasurable)
    (s.int_dv x) (s.int_sin x).aestronglyMeasurable ?_
    (integrableOn_const measure_Ioo_lt_top.ne) ?_).2
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    intro y _
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_sin_le_one _) (s.hb ht) (abs_nonneg _) zero_le_one
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    intro y _
    apply HasDerivAt.mul_const
    unfold dv
    convert (((((hasDerivAt_id' y).mul_const t).cos.const_mul t).const_sub
      (sin t)).div_const (t^2)) using 1
    have hp := ht.1.ne'
    field_simp

theorem Shape.second (s : Shape W) : deriv (deriv (H W)) = (H₂ W) := by
  rw [show deriv (H W) = (H₁ W) from funext (fun x => (s.deriv_H x).deriv)]
  exact funext fun x => (s.deriv_H₁ x).deriv

end Pseudo
