import Pseudo.WeightBasic

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Pseudo

/-! Increasing weights give more mass to larger radii. The ratio of the two kernels
goes in the opposite direction. Integrating their cross products compares S at
two angles, after normalizing by the unweighted mass. -/

/-- Clearing the denominators in the two kernel products leaves a
difference whose sign on the unit square is the sign of r - u for s < t. -/
lemma kernel_cross_factor (r u s t : ℝ) :
    (1 - 2 * r * cos t + r ^ 2) * (1 - 2 * u * cos s + u ^ 2) -
    (1 - 2 * r * cos s + r ^ 2) * (1 - 2 * u * cos t + u ^ 2) =
    2 * (r - u) * (1 - r*u) * (cos s - cos t) := by
  ring

private lemma wgt_cross {s t r u : ℝ} (hs : s ∈ Ioo 0 π) (ht : t ∈ Ioo 0 π)
    (hst : s < t) (hr : r ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) (hur : u ≤ r) :
    K r t * K u s ≤ K r s * K u t := by
  have hc := cos_lt_cos_of_nonneg_of_le_pi hs.1.le ht.2.le hst
  have hp := sub_nonneg.mpr (mul_le_one₀ hr.2.le hu.1.le hu.2.le)
  have he : (1 - 2 * r * cos s + r ^ 2) * (1 - 2 * u * cos t + u ^ 2) ≤
      (1 - 2 * r * cos t + r ^ 2) * (1 - 2 * u * cos s + u ^ 2) := by
    rw [← sub_nonneg, kernel_cross_factor]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hur)) hp)
      (sub_nonneg.mpr hc.le)
  unfold K
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm (sin t)]
  exact div_le_div_of_nonneg_left (mul_nonneg (sin_pos_of_pos_of_lt_pi hs.1 hs.2).le
    (sin_pos_of_pos_of_lt_pi ht.1 ht.2).le) (mul_pos (wgt_denom hs r) (wgt_denom ht u)) he

variable {w : ℝ → ℝ}

private lemma wgt_integrate (A : Admissible w) {s t : ℝ} (hs : s ∈ Ioo 0 π) (ht : t ∈ Ioo 0 π)
    (a b c d : ℝ) (hp : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ a * K u t - b * K u s -
      (c * (w u * K u t) - d * (w u * K u s))) :
    0 ≤ a * ((π - t) / 2) - b * ((π - s) / 2) - (c * S w t - d * S w s) := by
  have hi := setIntegral_nonneg (μ := volume) measurableSet_Ioo hp
  erw [integral_sub (((wgt_Kint ht).const_mul a).sub ((wgt_Kint hs).const_mul b))
      (((A.wgt_Sint ht).const_mul c).sub ((A.wgt_Sint hs).const_mul d)),
    integral_sub ((wgt_Kint ht).const_mul a) ((wgt_Kint hs).const_mul b),
    integral_sub ((A.wgt_Sint ht).const_mul c) ((A.wgt_Sint hs).const_mul d),
    integral_const_mul a, integral_const_mul b, integral_const_mul c, integral_const_mul d,
    wgt_Kmass hs, wgt_Kmass ht] at hi
  exact hi

lemma Admissible.wgt_ratio (A : Admissible w) {s t : ℝ} (hs : s ∈ Ioo 0 π) (ht : t ∈ Ioo 0 π) (hst : s < t) :
    S w t / ((π - t) / 2) ≤ S w s / ((π - s) / 2) := by
  rw [div_le_div_iff₀ (half_pos (sub_pos.mpr ht.2)) (half_pos (sub_pos.mpr hs.2))]
  have hi : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ S w s * K r t - S w t * K r s -
      (((π - s) / 2) * (w r * K r t) - ((π - t) / 2) * (w r * K r s)) := by
    intro r hr
    have hj := wgt_integrate A hs ht (w r * K r s) (w r * K r t) (K r s) (K r t)
    have hpos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ w r * K r s * K u t - w r * K r t * K u s -
        (K r s * (w u * K u t) - K r t * (w u * K u s)) := by
      intro u hu
      rcases le_total u r with hur | hru
      · have hb := mul_nonneg (sub_nonneg.mpr (A.mono hu hr hur))
          (sub_nonneg.mpr (wgt_cross hs ht hst hr hu hur))
        linarith only [hb]
      · have hb := mul_nonneg (sub_nonneg.mpr (A.mono hr hu hru))
          (sub_nonneg.mpr (wgt_cross hs ht hst hu hr hru))
        linarith only [hb]
    linarith only [hj hpos]
  linarith only [wgt_integrate A hs ht (S w s) (S w t) ((π - s) / 2) ((π - t) / 2) hi]

end Pseudo
