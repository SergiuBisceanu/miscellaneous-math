import Pseudo.WeightRatio

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Pseudo

/-! It remains to compare the unweighted mass, multiplied by the correction
factor from the second derivative. Here x denotes half the original angle. -/

private lemma wgt_trig {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) :
    2 * (sin x - x * cos x) ≤ x ^ 2 * sin x := by
  let f (z : ℝ) := (z ^ 2 - 2) * sin z + (2 * z) * cos z
  have hd (z : ℝ) : HasDerivAt f (z ^ 2 * cos z) z := by
    convert ((((hasDerivAt_id' z).fun_pow 2).sub_const 2).fun_mul (hasDerivAt_sin z)).add
      (((hasDerivAt_id' z).const_mul 2).fun_mul (hasDerivAt_cos z)) using 1
    norm_num
    ring
  have hm : MonotoneOn f (Icc 0 (π/2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).hasDerivWithinAt)
    intro z hz
    have hc : z ∈ Icc 0 (π/2) := interior_subset hz
    exact mul_nonneg (sq_nonneg _) (cos_nonneg_of_mem_Icc
      ⟨le_trans (neg_nonpos.mpr (half_pos pi_pos).le) hc.1, hc.2⟩)
  have he := hm (left_mem_Icc.mpr (half_pos pi_pos).le) (Ioo_subset_Icc_self hx) hx.1.le
  simp [f] at he
  linarith only [he]

private def wgt_M (x : ℝ) : ℝ := x ^ 2 * (π/2 - x) / sin x ^ 2

private lemma wgt_sin_half {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (half_lt_self pi_pos))

private lemma wgt_Mpos {x : ℝ} (hx : x ∈ Ioo 0 (π/2)) : 0 < wgt_M x :=
  div_pos (mul_pos (sq_pos_of_pos hx.1) (sub_pos.mpr hx.2)) (sq_pos_of_pos (wgt_sin_half hx))

private lemma wgt_Manti : StrictAntiOn wgt_M (Ioo 0 (π/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun x hx => (sq_pos_of_pos (wgt_sin_half hx)).ne'))
  intro x hh
  have hx : x ∈ Ioo 0 (π/2) := interior_subset hh
  have hx₀ := hx.1
  have hs := wgt_sin_half hx
  have hd : HasDerivAt wgt_M
      ((x * sin x * (2 * (sin x - x * cos x) * (π/2 - x) - x * sin x)) /
        (sin x ^ 2) ^ 2) x := by
    convert ((((hasDerivAt_id' x).fun_pow 2).fun_mul ((hasDerivAt_id' x).const_sub (π/2))).fun_div
      ((hasDerivAt_sin x).fun_pow 2) (sq_pos_of_pos hs).ne') using 1
    norm_num
    ring
  change deriv wgt_M x < 0
  rw [hd.deriv]
  apply div_neg_of_neg_of_pos _ (by positivity)
  apply mul_neg_of_pos_of_neg (mul_pos hx₀ hs)
  apply sub_neg.mpr
  have hlt : x * (π/2 - x) < 1 := by
    nlinarith [sq_nonneg (x - π/4), pi_lt_four, pi_pos]
  calc
    _ ≤ x ^ 2 * sin x * (π/2 - x) := mul_le_mul_of_nonneg_right (wgt_trig hx) (sub_nonneg.mpr hx.2.le)
    _ = x * sin x * (x * (π/2 - x)) := by ring
    _ < x * sin x := mul_lt_of_lt_one_right (mul_pos hx₀ hs) hlt

lemma wgt_q (t : ℝ) : q t = 4 * sin (t/2) ^ 2 := by
  have he := cos_two_mul' (t / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at he
  unfold q
  linarith [sin_sq_add_cos_sq (t / 2)]

private lemma wgt_half {t : ℝ} (ht : t ∈ Ioo 0 π) : t/2 ∈ Ioo 0 (π/2) :=
  ⟨half_pos ht.1, div_lt_div_of_pos_right ht.2 (by norm_num)⟩

variable {w : ℝ → ℝ}

private lemma wgt_decomp {t : ℝ} (ht : t ∈ Ioo 0 π) :
    h w t = wgt_M (t/2) * (S w t / ((π - t) / 2)) := by
  have hs := wgt_sin_half (wgt_half ht)
  have hp := sub_pos.mpr ht.2
  unfold h wgt_M
  rw [wgt_q, ← sub_div]
  field_simp
  ring

theorem Admissible.h_anti (a : Admissible w) : StrictAntiOn (h w) (Ioo 0 π) := by
  intro s hs t ht hst
  rw [wgt_decomp hs, wgt_decomp ht]
  apply lt_of_lt_of_le
  · exact mul_lt_mul_of_pos_right (wgt_Manti (wgt_half hs) (wgt_half ht)
      (div_lt_div_of_pos_right hst (by norm_num)))
      (div_pos (a.S_bound ht).1 (half_pos (sub_pos.mpr ht.2)))
  · exact mul_le_mul_of_nonneg_left (a.wgt_ratio hs ht hst) (wgt_Mpos (wgt_half hs)).le

end Pseudo
