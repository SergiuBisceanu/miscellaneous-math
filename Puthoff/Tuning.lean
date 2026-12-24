import Puthoff.Envelope

/-! Matching the ratio on a family of conductors. The free parameter is
the integrated interior source m. J is the outgoing comparison flux. -/
noncomputable section
namespace Puthoff.Envelope
open Real Set Filter Topology

theorem normalized {a b C t q : ℝ} (hb : 0 < b) (hq : a = q*b)
    (ht : t ∈ Ioo (0:ℝ) (π/2))
    (hf : (1 + sin t ^ 2)*b - 2*sin t*a ≤ cos t*t*C) :
    bound q t ≤ C/b := by
  rw [bound, div_le_div_iff₀ (den_pos ht) hb]
  unfold numerator denominator
  rw [hq] at hf
  linarith

/-- Existence of an exact match uses a continuous response, with no
monotonicity assumption on how the far field varies with the source. -/
theorem match_ratio {q t M C : ℝ} {J : ℝ → ℝ}
    (hq : q ∈ Ioo (0:ℝ) 1) (hd : sin t < q)
    (hM : 0 < M) (hi : (q - sin t) * (cos t * t * C) < numerator q t * M)
    (hc : ContinuousOn J (Icc 0 M))
    (hJ : ∀ m ∈ Icc 0 M, J m ∈ Ioc (0:ℝ) (cos t * t * C)) :
    ∃ m ∈ Ioo (0:ℝ) M, ∃ b : ℝ, 0 < b ∧ m + sin t*b = q*b ∧
      J m = cos t ^ 2*b - 2*sin t*m ∧ b = J m / numerator q t := by
  let f (z : ℝ) := numerator q t*z - (q - sin t)*J z
  have H : ContinuousOn f (Icc 0 M) :=
    (continuousOn_const.mul (continuousOn_id' _)).sub (continuousOn_const.mul hc)
  have hl : f 0 < 0 := by
    have j := (hJ 0 (left_mem_Icc.mpr hM.le)).1
    dsimp [f]
    simpa using mul_pos (sub_pos.mpr hd) j
  have hr : 0 < f M :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_left (hJ M (right_mem_Icc.mpr hM.le)).2
      (sub_nonneg.mpr hd.le)).trans_lt hi)
  obtain ⟨m, hm, he⟩ := intermediate_value_Icc hM.le H ⟨hl.le,hr.le⟩
  have hm0 := hm.1.lt_of_ne (by rintro rfl; exact hl.ne he)
  have hm1 := hm.2.lt_of_ne (by rintro rfl; exact hr.ne he.symm)
  have hn := num_pos hq t
  let b := J m / numerator q t
  have hb : 0 < b := div_pos (hJ m hm).1 hn
  have hj : numerator q t * b = J m := mul_div_cancel₀ _ hn.ne'
  have eq : m = (q - sin t)*b := by
    apply mul_left_cancel₀ hn.ne'
    unfold f at he
    linear_combination he - (q - sin t) * hj
  refine ⟨m, ⟨hm0,hm1⟩, b, hb, by rw [eq]; ring, ?_, rfl⟩
  rw [← hj, eq, Real.cos_sq']
  unfold numerator
  ring

/-- Only pointwise convergence along the chosen exact matches is needed. -/
theorem sharp_limit {t q : ℝ} {C J b : ℕ → ℝ} (ht : t ∈ Ioo (0:ℝ) (π/2))
    (hq : q ∈ Ioo (0:ℝ) 1)
    (hC : Tendsto C atTop (𝓝 1)) (hJ : Tendsto J atTop (𝓝 (cos t * t)))
    (hb : ∀ n : ℕ, b n = J n / numerator q t) :
    Tendsto (fun n => C n / b n) atTop (𝓝 (bound q t)) := by
  have hn := num_pos hq t
  have hp := cos_pos ht
  have ht0 := ht.1
  have H : Tendsto b atTop (𝓝 (cos t*t/numerator q t)) := by
    rw [show b = fun n => J n / numerator q t from funext hb]
    exact hJ.div_const _
  convert hC.div H (by positivity) using 2
  unfold bound denominator
  field_simp


/-- With a bound on the diameter relative to b the Harnack estimate
supplies a fixed k > 0. No choice of potential can then approach the
unrestricted minimum, including angles tending to the right endpoint. -/
theorem diameter_gap {a k z : ℝ} (ha : a ∈ Ioo (0:ℝ) (π/2)) (hk : 0 < k)
    (hz : z ∈ Ioo (0:ℝ) a) (hs : slope (sin a) z = 0)
    (hm : ∀ t ∈ Ioc (0:ℝ) a, bound (sin a) z ≤ bound (sin a) t) :
    ∃ B > bound (sin a) z, ∀ t ∈ Ioc (0:ℝ) a,
      B ≤ bound (sin a) t * exp (k * (sin a - sin t)) := by
  let y := (z+a)/2
  have zy : z < y := by unfold y; linarith [hz.2]
  have ya : y < a := by unfold y; linarith [hz.2]
  have yp := hz.1.trans zy
  have hq := sin_range ha
  have lo : -(π/2) < (0:ℝ) := by linarith [Real.pi_pos]
  have ez := sin_lt_sin_of_lt_of_le_pi_div_two (lo.trans yp).le ha.2.le ya
  have pos : 0 < bound (sin a) z :=
    div_pos (num_pos hq z) (den_pos ⟨hz.1,hz.2.trans ha.2⟩)
  have g : 1 < exp (k*(sin a - sin y)) :=
    one_lt_exp_iff.mpr (mul_pos hk (sub_pos.mpr ez))
  have bg := right ha hq (Ioo_subset_Ioc_self hz) ⟨yp,ya.le⟩ zy hs.ge
  refine ⟨min (bound (sin a) y) (bound (sin a) z * exp (k*(sin a-sin y))),
    lt_min bg (lt_mul_of_one_lt_right pos g), ?_⟩
  intro t ht
  have hp := pos.trans_le (hm t ht)
  rcases le_or_gt t y with h|h
  · apply (min_le_right _ _).trans
    have H := sin_le_sin_of_le_of_le_pi_div_two (lo.trans ht.1).le (ya.trans ha.2).le h
    exact mul_le_mul (hm t ht) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_left H _) hk.le)) (exp_pos _).le hp.le
  · apply (min_le_left _ _).trans
    have H := sin_le_sin_of_le_of_le_pi_div_two (lo.trans ht.1).le ha.2.le ht.2
    have hys := slope_strict ha hq (Ioo_subset_Icc_self hz) ⟨yp.le,ya.le⟩ zy
    have H' := right ha hq ⟨yp,ya.le⟩ ht h (hs.ge.trans hys.le)
    exact H'.le.trans (le_mul_of_one_le_right hp.le
      (one_le_exp_iff.mpr (mul_nonneg hk.le (sub_nonneg.mpr H))))

end Puthoff.Envelope
