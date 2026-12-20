import Pseudo.Base

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Pseudo

lemma wgt_meas : Measurable weight := by
  have hm : StronglyMeasurable (Function.uncurry (fun r u : ℝ => r ^ u)) :=
    (measurable_fst.pow measurable_snd).stronglyMeasurable
  exact (hm.integral_prod_right (ν := volume.restrict (Ioo (0 : ℝ) 1))).measurable

private lemma wgt_pow_int {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u : ℝ => r ^ u) (Ioo 0 1) :=
  (continuous_const_rpow hr.ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma wgt_mono : MonotoneOn weight (Ioo (0 : ℝ) 1) := by
  intro r hr s hs hrs
  exact setIntegral_mono_on (wgt_pow_int hr.1) (wgt_pow_int hs.1)
    measurableSet_Ioo (fun _ hu => rpow_le_rpow hr.1.le hrs hu.1.le)

lemma wgt_between {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : r ≤ weight r ∧ weight r ≤ 1 := by
  have c (a : ℝ) : ∫ _ in Ioo (0 : ℝ) 1, a = a := by
    rw [setIntegral_const, volume_real_Ioo_of_le zero_le_one]
    simp
  constructor
  · calc
      r = ∫ _ in Ioo (0 : ℝ) 1, r := (c r).symm
      _ ≤ weight r := by
        apply setIntegral_mono_on (integrableOn_const (by simp)) (wgt_pow_int hr.1)
          measurableSet_Ioo
        intro u hu
        simpa using rpow_le_rpow_of_exponent_ge hr.1 hr.2.le hu.2.le
  · calc
      weight r ≤ ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) := by
        apply setIntegral_mono_on (wgt_pow_int hr.1) (integrableOn_const (by simp))
          measurableSet_Ioo
        exact fun _ hu => rpow_le_one hr.1.le hr.2.le hu.1.le
      _ = 1 := c 1

theorem weight_ok : Admissible weight := by
  refine ⟨wgt_meas, wgt_mono, fun {_} hr => ⟨hr.1.le.trans (wgt_between hr).1,
    (wgt_between hr).2⟩, ?_⟩
  have hh : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact (wgt_between hr).1
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact (wgt_between hr).2

variable {w : ℝ → ℝ}

lemma wgt_denom {t : ℝ} (ht : t ∈ Ioo 0 π) (r : ℝ) :
    0 < 1 - 2 * r * cos t + r ^ 2 := by
  have hp := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  nlinarith [sq_pos_of_pos hp, sin_sq_add_cos_sq t, sq_nonneg (r - cos t)]

lemma wgt_Kpos {t : ℝ} (ht : t ∈ Ioo 0 π) (r : ℝ) : 0 < K r t :=
  div_pos (sin_pos_of_pos_of_lt_pi ht.1 ht.2) (wgt_denom ht r)

lemma wgt_Kcont {t : ℝ} (ht : t ∈ Ioo 0 π) : Continuous (fun r => K r t) :=
  continuous_const.div (by fun_prop) (fun r => (wgt_denom ht r).ne')

lemma wgt_Kint {t : ℝ} (ht : t ∈ Ioo 0 π) :
    Integrable (fun r => K r t) (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (wgt_Kcont ht).integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma Admissible.wgt_Sint (a : Admissible w) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    Integrable (fun r => w r * K r t) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  apply (wgt_Kint ht).mono' (a.meas.mul (wgt_Kcont ht).measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hw := a.bounds hr
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw.1 (wgt_Kpos ht r).le)]
  exact mul_le_of_le_one_left (wgt_Kpos ht r).le hw.2

private lemma wgt_atan {t : ℝ} (ht : t ∈ Ioo 0 π) :
    arctan ((1 - cos t) / sin t) = t / 2 := by
  have h₁ := ht.1
  have h₂ := ht.2
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hc := cos_pos_of_mem_Ioo (show t / 2 ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith, by linarith⟩)
  have he : (1 - cos t) / sin t = tan (t / 2) := by
    rw [tan_eq_sin_div_cos, div_eq_div_iff hs.ne' hc.ne']
    have hsin := sin_two_mul (t/2)
    have hcos := cos_two_mul' (t/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hsin hcos
    rw [hsin, hcos, ← sin_sq_add_cos_sq (t / 2)]
    ring
  rw [he, arctan_tan (by linarith) (by linarith)]

lemma wgt_Kmass {t : ℝ} (ht : t ∈ Ioo 0 π) :
    (∫ r in Ioo (0 : ℝ) 1, K r t) = (π - t) / 2 := by
  let F (r : ℝ) := arctan ((r - cos t) / sin t)
  have hd (r : ℝ) : HasDerivAt F (K r t) r := by
    have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have hn := wgt_denom ht r
    have hp : 0 < 1 + ((r - cos t) / sin t) ^ 2 := by positivity
    convert (((hasDerivAt_id' r).sub_const (cos t)).div_const (sin t)).arctan using 1
    unfold K
    rw [show 1 - 2 * r * cos t + r ^ 2 = sin t ^ 2 + (r - cos t) ^ 2
      by nlinarith [sin_sq_add_cos_sq t]]
    field_simp
  have h₁ := ht.1
  have h₂ := ht.2
  have h0 : arctan ((0 - cos t) / sin t) = t - π / 2 := by
    have he : (0 - cos t) / sin t = tan (t - π / 2) := by
      rw [tan_eq_sin_div_cos, sin_sub_pi_div_two, cos_sub_pi_div_two, zero_sub]
    rw [he, arctan_tan (by linarith) (by linarith)]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := F) (fun r _ => hd r) ((wgt_Kcont ht).intervalIntegrable 0 1)]
  unfold F
  rw [wgt_atan ht, h0]
  ring

theorem Admissible.S_bound (a : Admissible w) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    0 < S w t ∧ S w t ≤ (π-t)/2 := by
  constructor
  · have hn : 0 ≤ᶠ[ae (volume.restrict (Ioo (0 : ℝ) 1))] fun r => w r * K r t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact mul_nonneg (a.bounds hr).1 (wgt_Kpos ht r).le
    apply (setIntegral_pos_iff_support_of_nonneg_ae hn (a.wgt_Sint ht)).mpr
    have hpos : ∀ᶠ b in 𝓝[<] (1 : ℝ), b ∈ Ioo (0 : ℝ) 1 ∧ 0 < w b := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1),
        a.limit.eventually (Ioi_mem_nhds zero_lt_one)] with b hb hw
      exact ⟨hb, hw⟩
    obtain ⟨b, hb, hw⟩ := hpos.exists
    apply lt_of_lt_of_le (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hb.2))
    apply measure_mono
    intro r hr
    have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hb.1.trans hr.1, hr.2⟩
    exact ⟨(mul_pos (hw.trans_le (a.mono hb hr' hr.1.le)) (wgt_Kpos ht r)).ne', hr'⟩
  · rw [← wgt_Kmass ht]
    exact setIntegral_mono_on (a.wgt_Sint ht) (wgt_Kint ht) measurableSet_Ioo
      (fun r hr => mul_le_of_le_one_left (wgt_Kpos ht r).le (a.bounds hr).2)

end Pseudo
