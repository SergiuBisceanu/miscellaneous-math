import Pseudo.WeightAnti
import Pseudo.WeightSmooth

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Pseudo

variable {w : ℝ → ℝ}

/-! As t tends to zero, the mass of K concentrates near r = 1.
For r ≤ b the kernel is bounded by sin t / (1 - b)².
For r ≥ b monotonicity gives the lower bound w b for the weight. -/

private lemma wgt_loss (a : Admissible w) {t r b : ℝ} (ht : t ∈ Ioo 0 π)
    (hb : b ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    w b * K r t - sin t / (1 - b) ^ 2 ≤ w r * K r t := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  rcases le_total b r with hbr | hrb
  · exact (sub_le_self _ (div_nonneg hs.le (sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (a.mono hb hr hbr) (wgt_Kpos ht r).le)
  · have hd : (1 - r) ^ 2 ≤ 1 - 2 * r * cos t + r ^ 2 := by
      nlinarith [mul_nonneg hr.1.le (sub_nonneg.mpr (cos_le_one t))]
    have hp := sub_pos.mpr hb.2
    have hu : K r t ≤ sin t / (1 - b) ^ 2 :=
      div_le_div_of_nonneg_left hs.le (sq_pos_of_pos hp)
        ((pow_le_pow_left₀ hp.le (sub_le_sub_left hrb 1) 2).trans hd)
    exact (sub_nonpos.mpr ((mul_le_of_le_one_left (wgt_Kpos ht r).le
      (a.bounds hb).2).trans hu)).trans (mul_nonneg (a.bounds hr).1 (wgt_Kpos ht r).le)

private lemma wgt_lower (a : Admissible w) {t b : ℝ} (ht : t ∈ Ioo 0 π)
    (hb : b ∈ Ioo (0 : ℝ) 1) :
    w b * ((π - t) / 2) - sin t / (1 - b) ^ 2 ≤ S w t := by
  have hi : IntegrableOn (fun _ : ℝ => sin t / (1 - b) ^ 2) (Ioo 0 1) :=
    integrableOn_const (by simp)
  have hp := setIntegral_mono_on
    (((wgt_Kint ht).const_mul (w b)).sub hi.integrable)
    (a.wgt_Sint ht) measurableSet_Ioo (fun r hr => wgt_loss a ht hb hr)
  erw [integral_sub ((wgt_Kint ht).const_mul (w b)) hi.integrable,
    integral_const_mul (w b), wgt_Kmass ht, setIntegral_const,
    volume_real_Ioo_of_le zero_le_one, sub_zero, one_smul] at hp
  exact hp

private lemma wgt_Szero (a : Admissible w) : Tendsto (S w) (𝓝[>] 0) (𝓝 (π/2)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    have hw := a.limit.mul_const (π / 2)
    rw [one_mul] at hw
    have he : ∀ᶠ b in 𝓝[<] (1 : ℝ), b ∈ Ioo (0 : ℝ) 1 ∧ c < w b * (π/2) := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1),
        hw.eventually_const_lt hc] with b hb h₁
      exact ⟨hb, h₁⟩
    obtain ⟨b, hb, hcb⟩ := he.exists
    have h₁ : Continuous (fun t => w b * ((π - t) / 2) - sin t / (1 - b) ^ 2) := by
      fun_prop
    have ha := h₁.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
    simp only [sin_zero, zero_div, sub_zero] at ha
    filter_upwards [Ioo_mem_nhdsGT pi_pos, ha.eventually_const_lt hcb] with t ht hct
    exact hct.trans_le (wgt_lower a ht hb)
  · intro c hc
    have h₂ : Continuous (fun t => (π - t) / 2) := by fun_prop
    have ha := h₂.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
    simp only [sub_zero] at ha
    filter_upwards [Ioo_mem_nhdsGT pi_pos, ha.eventually_lt_const hc] with t ht htc
    exact (a.S_bound ht).2.trans_lt htc

private lemma wgt_Spi (a : Admissible w) : Tendsto (S w) (𝓝[<] π) (𝓝 0) := by
  have hc : Continuous (fun t => (π - t) / 2) := by fun_prop
  have hb := hc.continuousWithinAt (x := π) (s := Iio π) |>.tendsto
  simp only [sub_self, zero_div] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT pi_pos] with t ht
    exact (a.S_bound ht).1.le
  · filter_upwards [Ioo_mem_nhdsLT pi_pos] with t ht
    exact (a.S_bound ht).2

theorem Admissible.h_zero (a : Admissible w) : Tendsto (h w) (𝓝[>] 0) (𝓝 (π/2)) := by
  have hc : Continuous (fun t : ℝ => sinc (t/2)) := continuous_sinc.comp (by fun_prop)
  have hs := hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  simp only [zero_div, sinc_zero] at hs
  have hd := ((hs.pow 2).inv₀ (by norm_num)).mul (wgt_Szero a)
  simp only [one_pow, inv_one, one_mul] at hd
  refine hd.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
  have ht₀ := ht.1
  have hp := sin_pos_of_pos_of_lt_pi (half_pos ht.1) ((half_lt_self ht.1).trans ht.2)
  rw [h, wgt_q, sinc_of_ne_zero (half_pos ht.1).ne']
  field_simp
  ring

theorem Admissible.h_pi (a : Admissible w) : Tendsto (h w) (𝓝[<] π) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ => t ^ 2 / q t) π := by
    apply ContinuousAt.div (by fun_prop) (by unfold q; fun_prop)
    norm_num [q]
  have hd := (hc.continuousWithinAt (s := Iio π)).tendsto.mul (wgt_Spi a)
  rw [mul_zero] at hd
  exact hd

end Pseudo
